export const meta = {
  name: 'build',
  description: 'Lean first: one direct builder; extra builders only on explicit escalation; the gate decides',
  whenToUse: 'An exact target is ready for formal work; no sketch required. args: {step, target?, sketches?, drafts?, labelPrefix?, escalate?: false}',
  phases: [
    { title: 'Build', detail: 'builder b1 iterates against lake and gate precheck, then gate check' },
    { title: 'Escalate', detail: 'only if explicitly requested after inspecting a failure: two distinct formal approaches' },
  ],
}

const step = args && args.step
if (!step) throw new Error('build: args.step is required')
const target = args.target || step              // `${step}_neg` to refute the step
const sketches = args.sketches || []
const escalate = args.escalate === true
const drafts = args.drafts || []
const prefix = args.labelPrefix || 'b'
if (!/^[a-z][a-z0-9_]*$/.test(prefix)) throw new Error('build: invalid labelPrefix')

// Lease heartbeat: long phases outlive a 120-minute lease. When the caller holds the lease
// (campaign passes args.holder), every long-running worker renews it while it works.
const holder = args && args.holder
const HB = holder
  ? ` Lease heartbeat: holder ${holder} leases step ${step}. Run \`python3 tools/desk.py beat ${step} --holder ${holder} --minutes 120 --note "<what you are doing>"\` ` +
    `when you start, and again whenever about 30 minutes have passed since your last beat (check \`date\`; beat between ` +
    `compile iterations, test runs or sketch sections). If a beat fails because another holder has the lease, stop at once ` +
    `and report that the lease was lost, with what you finished.`
  : ''

const RESULT = {
  type: 'object',
  properties: {
    verdict: { type: 'string', enum: ['ACCEPTED', 'REJECTED', 'GAVE_UP'] },
    file: { type: 'string' },
    gate_output: { type: 'string', description: 'last lines of the gate output' },
    release_reason: { type: 'string', enum: ['none', 'hypothesis_too_weak', 'missing_lemma', 'statement_seems_false', 'does_not_elaborate', 'out_of_time', 'other'] },
    missing_lemmas: {
      type: 'array',
      items: { type: 'object', properties: { statement_en: { type: 'string' }, statement_lean: { type: 'string' } }, required: ['statement_en', 'statement_lean'] },
    },
    notes: { type: 'string', description: 'what was tried, what failed, the closest partial progress' },
  },
  required: ['verdict', 'file', 'gate_output', 'release_reason', 'missing_lemmas', 'notes'],
}

const brief = (label, extra) =>
  `Read docs/lean-first.md. Target ${target} (step ${step}). Write your proof at lean/Recon/Scratch/${step}/${label}.lean. ` +
  (sketches.length ? `Optional sketches, not trusted dependencies: ${sketches.join(', ')}. ` : 'No sketch is required: start from checked declarations and Mathlib. ') +
  (drafts.length ? `Read these formal probes; copy, do not overwrite them: ${drafts.join(', ')}. ` : '') +
  `Read the actual statement and status first; prove small helpers and compile after each meaningful change. ` +
  `For a proposed root compile locally only, report the approval blocker, and do not call either gate command. For a frozen target, ` +
  `Iterate with \`cd lean && lake env lean Recon/Scratch/${step}/${label}.lean\`, then ` +
  `\`python3 tools/gate.py precheck ${target} lean/Recon/Scratch/${step}/${label}.lean\`; when it passes, ` +
  `submit once with \`python3 tools/gate.py check ${target} lean/Recon/Scratch/${step}/${label}.lean --actor ${label}\`. ` +
  `Verdict ACCEPTED only if the gate printed ACCEPTED; this is a submission pending CI/merge, not checked status. ${extra || ''} ` +
  `Stop after 25 compile iterations or the assigned time budget. On failure report the exact Lean goal, fully quantified missing lemmas, imports and last compiler output; do not extend a paper argument.` + HB

phase('Build')
const first = await agent(brief(`${prefix}1`), { label: `builder:${target}:${prefix}1`, phase: 'Build', agentType: 'builder', schema: RESULT })
if (first && first.verdict === 'ACCEPTED') return { step, target, accepted: true, by: `${prefix}1`, results: [first] }

const stop = !escalate || !first || first.release_reason === 'statement_seems_false' || first.release_reason === 'hypothesis_too_weak'
if (stop) return { step, target, accepted: false, results: [first].filter(Boolean) }

phase('Escalate')
const prior = `A first builder failed. Its notes: ${first.notes}. Its file ${first.file} may be a useful start; copy, do not edit it.`
const STRATS = [
  'Decompose aggressively: prove three to six small helper lemmas first, each compiled on its own.',
  'Change representation: work with explicit equivalences or Finset counting instead of the route b1 took; search Mathlib (grep under lean/.lake/packages/mathlib) for existing lemmas.',
]
const more = await parallel(STRATS.map((s, i) => () =>
  agent(brief(`${prefix}${i + 2}`, `${prior} Strategy: ${s}`), { label: `builder:${target}:${prefix}${i + 2}`, phase: 'Escalate', agentType: 'builder', schema: RESULT })))
const results = [first, ...more].filter(Boolean)
const win = results.find(r => r.verdict === 'ACCEPTED')
return { step, target, accepted: !!win, results }
