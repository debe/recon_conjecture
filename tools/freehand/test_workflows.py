"""Offline workflow tests: execute JS with fake agents, never models or Lean verdicts."""
import json
from pathlib import Path
import shutil
import subprocess

import pytest

ROOT = Path(__file__).resolve().parents[2]
NODE = shutil.which('node')
RUNNER = r'''
const fs = require('fs');
const spec = JSON.parse(fs.readFileSync(0, 'utf8'));
const calls = [];
const agents = [...(spec.agents || [])], flows = [...(spec.workflows || [])];
const AsyncFunction = Object.getPrototypeOf(async function(){}).constructor;
const source = fs.readFileSync(spec.path, 'utf8').replace('export const meta', 'const meta');
const fn = new AsyncFunction('args','agent','workflow','phase','log','parallel','pipeline','Date',source);
// The Workflow runtime has no clock (it would break resume); fail the same way here.
const NoDate = function () { throw new Error('Date.now() / new Date() are unavailable in workflow scripts'); };
NoDate.now = NoDate;
const agent = async (prompt, options) => {
  calls.push({type:'agent', prompt, options});
  if (!agents.length) throw new Error('unexpected agent call');
  return agents.shift();
};
const workflow = async (name, args) => {
  calls.push({type:'workflow', name, args});
  if (!flows.length) throw new Error('unexpected workflow call: '+name);
  const next=flows.shift();
  if (next.name!==name) throw new Error('expected '+next.name+', got '+name);
  return next.result;
};
const parallel = async tasks => Promise.all(tasks.map(task => task()));
const pipeline = async (items,...stages) => Promise.all(items.map(async (item,i) => {
  let value=item;
  for(const stage of stages) value=await stage(value,item,i);
  return value;
}));
(async()=> {
  try { const result=await fn(spec.args,agent,workflow,()=>{},()=>{},parallel,pipeline,NoDate);
    console.log(JSON.stringify({result,calls,unusedAgents:agents.length,unusedWorkflows:flows.length}));
  } catch(e) { console.log(JSON.stringify({error:String(e),calls})); }
})();
'''


def run(name, *, args=None, agents=(), workflows=()):
    if not NODE:
        pytest.skip('Node is needed for offline workflow execution')
    data = {'path': str(ROOT / '.claude/workflows' / f'{name}.js'),
            'args': args or {'step': 'test_step'}, 'agents': agents, 'workflows': workflows}
    p = subprocess.run([NODE, '-e', RUNNER], input=json.dumps(data), text=True,
                       capture_output=True, check=True, timeout=15)
    return json.loads(p.stdout)


def picked(plan='build', blocker=''):
    return {'round': 1, 'picks': [{'step': 'test_step', 'plan': plan, 'sketches': [],
                                'dependencies': ['checked_dependency'], 'consumer': 'target',
                                'blocker_lean': blocker}]}


def failed(n=1):
    return {'accepted': False, 'results': [{'missing_lemmas': [
        {'statement_en': f'helper {i}', 'statement_lean': 'True'} for i in range(n)]}]}


def probe(status='proof_compiled'):
    return {'verdict': 'ready', 'plan_path': 'plan.md', 'probe_file': 'probe.lean',
            'statement_lean': 'True', 'dependencies': [], 'compile_status': status,
            'compile_output': 'mock only', 'blocker_lean': '', 'summary': 'mock artifact'}


def review(reproduced=True, flaw=False):
    return {'has_flaw': flaw, 'flaw': 'mock flaw' if flaw else '',
            'compilation_reproduced': reproduced, 'counterexample': '', 'recommendation': 'build'}


def deep_args(**extra):
    return {'step': 'test_step', 'goal': 'goal', 'phase': 'deep', 'budgetMinutes': 30,
            'lines': [{'slug': 'line', 'title': 'line', 'seed': '',
                       'statement_lean': 'True', 'dependencies': []}], **extra}


def test_all_saved_workflows_parse():
    if not NODE:
        pytest.skip('Node is needed for workflow syntax tests')
    for path in (ROOT / '.claude/workflows').glob('*.js'):
        code = "const A=Object.getPrototypeOf(async function(){}).constructor;new A(process.argv[1].replace('export const meta','const meta'));"
        subprocess.run([NODE, '-e', code, path.read_text()], check=True, capture_output=True, timeout=15)


def test_build_does_not_escalate_by_default():
    out = run('build', agents=[{'verdict': 'GAVE_UP', 'release_reason': 'missing_lemma'}])
    assert len(out['calls']) == 1
    assert not out['result']['accepted']
    assert 'No sketch is required' in out['calls'][0]['prompt']
    assert 'For a proposed root compile locally only' in out['calls'][0]['prompt']


def test_build_explicit_escalation_has_distinct_paths():
    out = run('build', args={'step': 'test_step', 'escalate': True, 'labelPrefix': 'retry_b'},
              agents=[{'verdict': 'GAVE_UP', 'release_reason': 'missing_lemma', 'notes': '', 'file': 'first.lean'},
                      {'verdict': 'GAVE_UP'}, {'verdict': 'ACCEPTED'}])
    assert len(out['calls']) == 3
    assert out['result']['accepted']
    for i,c in enumerate(out['calls'],1):
        assert f'retry_b{i}.lean' in c['prompt']


@pytest.mark.parametrize('status,reproduced,flaw,ready', [
    ('proof_compiled', True, False, True), ('statement_elaborated', True, False, True),
    ('not_run', True, False, False), ('failed', True, False, False),
    ('proof_compiled', False, False, False), ('proof_compiled', True, True, False),
])
def test_think_requires_formal_artifact_and_independent_reproduction(status, reproduced, flaw, ready):
    out = run('think', agents=[probe(status), review(reproduced, flaw)])
    assert bool(out['result']['ready']) == ready
    assert len(out['calls']) == 2


def test_campaign_starts_with_build_without_sketches():
    out = run('campaign', agents=[picked(), 'report'],
              workflows=[{'name': 'build', 'result': {'accepted': True}}])
    calls = [c for c in out['calls'] if c['type'] == 'workflow']
    assert [c['name'] for c in calls] == ['build']
    assert calls[0]['args']['escalate'] is False
    assert calls[0]['args']['sketches'] == []


def test_campaign_only_one_think_retry_and_no_fake_single_helper_reduction():
    out = run('campaign', agents=[picked(), 'report'], workflows=[
        {'name': 'build', 'result': failed()},
        {'name': 'think', 'result': {'ready': [{'path': 'plan.md', 'file': 'probe.lean'}]}},
        {'name': 'build', 'result': failed()},
    ])
    calls = [c for c in out['calls'] if c['type'] == 'workflow']
    assert [c['name'] for c in calls] == ['build', 'think', 'build']
    assert calls[0]['args']['labelPrefix'] != calls[2]['args']['labelPrefix']
    assert calls[2]['args']['drafts'] == ['probe.lean']
    assert not out['unusedWorkflows']


def test_campaign_blocks_unspecified_paper_first_thinking():
    out = run('campaign', agents=[picked('think'), 'report'])
    assert not [c for c in out['calls'] if c['type'] == 'workflow']
    assert out['result']['outcomes'][0]['history'][0]['kind'] == 'blocked'


def test_campaign_routes_two_formal_blockers_to_reduction():
    out = run('campaign', agents=[picked(), 'report'], workflows=[
        {'name': 'build', 'result': failed()},
        {'name': 'think', 'result': {'ready': [{'path': 'plan.md', 'file': 'probe.lean'}]}},
        {'name': 'build', 'result': failed(2)},
        {'name': 'reduce', 'result': {'reduced': False}},
    ])
    assert [c['name'] for c in out['calls'] if c['type'] == 'workflow'] == ['build', 'think', 'build', 'reduce']


@pytest.mark.parametrize('screen', [None, {'any_false': False, 'formal_review_passed': False},
                                    {'any_false': True, 'formal_review_passed': True}])
def test_reduction_fails_closed_without_a_passing_formal_review(screen):
    out = run('reduce', agents=[{'ok': True, 'children': [], 'bundle_path': 'bundle.json'}, screen])
    assert not out['result']['reduced']
    assert len(out['calls']) == 2


def test_deep_requires_explicit_budget_before_any_agent():
    args = deep_args(); del args['budgetMinutes']
    out = run('deepthink', args=args)
    assert 'budgetMinutes' in out['error']
    assert not out['calls']


def test_deep_requires_a_typed_obligation():
    args = deep_args(); del args['lines'][0]['statement_lean']
    out = run('deepthink', args=args)
    assert 'statement_lean' in out['error']
    assert not out['calls']


@pytest.mark.parametrize('status,reproduced,expected', [
    ('proof_compiled', True, 'formal_handoff'), ('statement_elaborated', True, 'formal_handoff'),
    ('failed', True, 'blocked'), ('proof_compiled', False, 'blocked'),
])
def test_deep_stops_on_formal_evidence_not_paper_agreement(status, reproduced, expected):
    sit = {**probe(status), 'file': 'probe.lean', 'next_obligation': ''}
    out = run('deepthink', args=deep_args(), agents=[sit, review(reproduced)])
    assert out['result']['lines'][0]['status'] == expected
    assert len(out['calls']) == 2


def test_deep_handoff_stops_before_a_second_authorized_sitting():
    sit = {**probe(), 'file': 'probe.lean', 'next_obligation': ''}
    out = run('deepthink', args=deep_args(sittings=2), agents=[sit, review()])
    assert out['result']['lines'][0]['status'] == 'formal_handoff'
    assert len(out['calls']) == 2


def test_deep_respects_prior_failed_attempts():
    args = deep_args(); args['lines'][0]['dry'] = 2
    out = run('deepthink', args=args)
    assert out['result']['lines'][0]['status'] == 'dry'
    assert not out['calls']


def test_both_harnesses_share_the_contract_and_role_bodies():
    for path in (ROOT / '.claude/agents').glob('*.md'):
        assert 'docs/lean-first.md' in path.read_text()
        assert (ROOT / '.freehand/agents' / path.name).resolve() == path.resolve()
    for name in ('CLAUDE.md', 'AGENTS.md', '.agents/skills/recon-fleet/SKILL.md',
                 '.freehand/commands/recon.md', '.freehand/commands/recon-deepthink.md'):
        assert 'docs/lean-first.md' in (ROOT / name).read_text()
    text = (ROOT / '.claude/workflows/deepthink.js').read_text()
    for old in ('KEEP GOING', 'verified_this_run', 'goal_reached', '60k output'):
        assert old not in text


def test_campaign_reports_an_empty_builder_result_without_launching_more_agents():
    out = run('campaign', agents=[picked(), 'report'], workflows=[{'name': 'build', 'result': None}])
    assert [c['name'] for c in out['calls'] if c['type'] == 'workflow'] == ['build']
    assert out['result']['outcomes'][0]['history'][0]['r']['error']
