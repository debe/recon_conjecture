export const meta = {
  name: 'think',
  description: 'One bounded Lean-facing thinking pass on a precise obligation, then independent artifact review',
  whenToUse: 'A build or dependency analysis identified a formal blocker. args: {step, blockers?, angles?, holder?, runId?}',
  phases: [
    { title: 'Probe', detail: 'write and compile a Lean statement/proof probe for the next useful obligation' },
    { title: 'Review', detail: 'independent review of the type, dependencies and compiler evidence' },
  ],
}

const step = args && args.step
if (!step) throw new Error('think: args.step is required')
const holder = args.holder
const HB = holder ? ` Holder ${holder} leases ${step}; beat it at the start and every 30 minutes with desk.py beat. Stop on lease loss.` : ''
const angles = args.angles && args.angles.length ? args.angles.slice(0, 2) : [
  'Use the shortest route from existing checked declarations and Mathlib; prefer explicit equivalences and finite counting.',
]
const PROBE = {
  type: 'object',
  properties: {
    verdict: { type: 'string', enum: ['ready', 'believe_false', 'blocked'] },
    plan_path: { type: 'string' },
    probe_file: { type: 'string' },
    statement_lean: { type: 'string' },
    dependencies: { type: 'array', items: { type: 'string' } },
    compile_status: { type: 'string', enum: ['statement_elaborated', 'proof_compiled', 'failed', 'not_run'] },
    compile_output: { type: 'string' },
    blocker_lean: { type: 'string' },
    summary: { type: 'string' },
  },
  required: ['verdict', 'plan_path', 'probe_file', 'statement_lean', 'dependencies', 'compile_status', 'compile_output', 'blocker_lean', 'summary'],
}
const REVIEW = {
  type: 'object',
  properties: {
    has_flaw: { type: 'boolean' },
    flaw: { type: 'string' },
    compilation_reproduced: { type: 'boolean' },
    counterexample: { type: 'string' },
  },
  required: ['has_flaw', 'flaw', 'compilation_reproduced', 'counterexample'],
}
// No clock in workflow scripts (Date.now breaks resume); the caller names the run.
const stamp = /^[A-Za-z0-9_-]+$/.test(String(args.runId || '')) ? args.runId : 'run'
const results = await pipeline(angles,
  (angle, _item, i) => agent(
    `Read docs/lean-first.md. Step ${step}; angle: ${angle}. ` +
    `Formal blockers from the caller: ${JSON.stringify(args.blockers || [])}. ` +
    `Read the exact statement, checked dependencies and dead ends. Address ONE next useful obligation, not a chain of paper claims. ` +
    `Write lean/Recon/Scratch/${step}/think_${stamp}_${i + 1}.lean and compile it. ` +
    `Write a concise handoff at notes/sketches/${step}/think_${stamp}_${i + 1}.md with the fully quantified Lean statement, ` +
    `actual imports/declarations, intended consumer, compiler command/output and exact next blocker. ` +
    `Distinguish statement elaboration from a complete proof. No added conclusion-as-hypothesis or placeholders. ` +
    `Stop at a formal handoff or after 25 compile iterations / 30 minutes, whichever comes first. ` +
    `Do not invoke the gate for a proposed root; reviews and human approval precede freezing. No extended notebook sitting.` + HB,
    { label: `thinker:${step}:${i + 1}`, phase: 'Probe', agentType: 'thinker', schema: PROBE }),
  async (probe, _item, i) => {
    if (!probe) return { probe: null, review: null }
    const review = await agent(
      `Read docs/lean-first.md. Independently review ${probe.probe_file} and ${probe.plan_path} for ${step}. ` +
      `Check the exact type against its intended meaning, actual imports, circularity, vacuity and hidden hypotheses. ` +
      `Reproduce compilation; distinguish a candidate Prop from its proof. Do not promote a paper lemma to a checked dependency. ` +
      `If falsity is claimed, inspect the concrete evidence. Report a precise flaw or witness, not a ledger refutation. ` +
      `Paper agreement alone must not set compilation_reproduced=true.` + HB,
      { label: `review:${step}:${i + 1}`, phase: 'Review', agentType: 'red-team', schema: REVIEW })
    return { probe, review }
  })
const all = results.filter(r => r && r.probe)
const ready = all.filter(r => r.probe.verdict === 'ready' &&
  ['statement_elaborated', 'proof_compiled'].includes(r.probe.compile_status) &&
  r.review && !r.review.has_flaw && r.review.compilation_reproduced)
return {
  step,
  ready: ready.map(r => ({ path: r.probe.plan_path, file: r.probe.probe_file, statement_lean: r.probe.statement_lean, compile_status: r.probe.compile_status })),
  believe_false: all.filter(r => r.probe.verdict === 'believe_false' && r.review && !r.review.has_flaw && r.review.counterexample),
  blocked: all.filter(r => !ready.includes(r)),
  note: 'Formal development handoffs only, not checked results. A builder must finish and submit the authorized target.',
}
