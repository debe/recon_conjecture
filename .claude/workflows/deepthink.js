export const meta = {
  name: 'deepthink',
  description: 'Budgeted deep work on an exact Lean obligation; stop at a formal handoff rather than chaining paper claims',
  whenToUse: 'The user approved a deep budget after an ordinary formal attempt. args: {step, goal, phase: "ideas"|"deep", budgetMinutes, runId?, context?, holder?, ideators?, ideasPer?, outdir?, lines?: [{slug,title,seed,statement_lean,dependencies,dry?}], sittings?: 1}',
  phases: [
    { title: 'Ideas', detail: 'Opus scouts propose typed first obligations anchored in checked declarations' },
    { title: 'Triage', detail: 'Opus triage ranks useful, near-term formal targets for user selection' },
    { title: 'Deep', detail: 'Fable works in Lean; Opus reproduces and reviews the formal artifact' },
  ],
}
const step = args && args.step
const goal = args && args.goal
if (!step || !goal) throw new Error('deepthink: args.step and args.goal are required')
const ph = args.phase
if (ph !== 'ideas' && ph !== 'deep') throw new Error('deepthink: phase must be ideas or deep')
const budget = args.budgetMinutes
if (!Number.isFinite(budget) || budget <= 0) throw new Error('deepthink: a user-approved positive budgetMinutes is required')
// Workflow scripts have no clock (Date.now breaks resume). The budget is enforced by
// allotment: every agent is told its share, and the shares charged so far may not exceed it.
// The caller passes runId to keep scratch and review file names distinct across runs.
const started = /^[A-Za-z0-9_-]+$/.test(String(args.runId || '')) ? args.runId : 'run'
let spent = 0
const charge = minutes => { spent += minutes }
const expired = () => spent >= budget - 1e-9
const holder = args.holder
const HB = holder ? ` Holder ${holder} leases ${step}; beat at the start and every 30 minutes. Stop on lease loss.` : ''
const context = `Read docs/lean-first.md, the actual statement and its dead ends. Context: ${(args.context || []).join(', ')}. `
const bounds = `This invocation has a user-approved ${budget}-minute budget; stay within the assigned share and return a precise blocker when time expires. `
const NOCOUNT = ' Do not enumerate/sample graphs or report class-size/no-witness tables. A single explicit hand control may test a lemma. This does not forbid Lean finite combinatorics or compiler tests; do not replace formal work with a small-n search for the conjecture.'
const dir = args.outdir || `notes/sketches/${step}/deep`

if (ph === 'ideas') {
  const lenses = [
    'FINITE COUNTING: find the first missing bridge from checked Kelly or finite-bijection results.',
    'EXISTING FORMAL STRUCTURE: reuse checked graph, involution, walk or matrix declarations; avoid importing paper claims.',
    'CARD MAPS: express the next actual card-map obligation with exact hypotheses and existing APIs.',
    'ADVERSARIAL TARGET: find a fidelity issue, a missing hypothesis or a precise candidate counterexample.',
    'LIBRARY GAP: isolate a small reusable theorem whose consumer is explicit, rather than a new theory.',
    'ALTERNATIVE REPRESENTATION: replace the current blocked encoding with an equivalent finite one.',
  ]
  const n = Math.min(Math.max(1, args.ideators || 2), lenses.length)
  const per = Math.min(Math.max(1, args.ideasPer || 3), 5)
  const CANDIDATE = { type: 'object', properties: {
    title: { type: 'string' }, statement_lean: { type: 'string' },
    dependencies: { type: 'array', items: { type: 'string' } }, consumer: { type: 'string' },
  }, required: ['title', 'statement_lean', 'dependencies', 'consumer'] }
  const IDEAS = { type: 'object', properties: {
    path: { type: 'string' }, ideas: { type: 'array', items: CANDIDATE }, probe_file: { type: 'string' }, compile_output: { type: 'string' },
  }, required: ['path', 'ideas', 'probe_file', 'compile_output'] }
  const TRIAGE = { type: 'object', properties: {
    path: { type: 'string' }, ranked: { type: 'array', items: { type: 'object', properties: {
      slug: { type: 'string' }, title: { type: 'string' }, seed: { type: 'string' },
      statement_lean: { type: 'string' }, dependencies: { type: 'array', items: { type: 'string' } }, consumer: { type: 'string' },
    }, required: ['slug', 'title', 'seed', 'statement_lean', 'dependencies', 'consumer'] } },
  }, required: ['path', 'ranked'] }
  phase('Ideas')
  const sets = (await parallel(lenses.slice(0, n).map((lens, i) => () => agent(
    `Step ${step}; goal ${goal}. ${context}${bounds}Your share is at most ${budget / (n + 1)} minutes. ` +
    `Lens: ${lens}. Propose at most ${per} useful FIRST formal obligations, not extended paper routes. ` +
    `Give each a fully quantified Lean Prop, checked/Mathlib dependencies and a downstream consumer. ` +
    `Compile a minimal statement/API probe for the most immediate candidate in lean/Recon/Scratch/${step}/ideas_${started}_${i + 1}.lean. ` +
    `Write a concise handoff to ${dir}/ideas/${started}/i${i + 1}.md with actual compiler output; identify unapproved definitions explicitly.` + NOCOUNT + HB,
    { label: `ideator:${i + 1}`, phase: 'Ideas', agentType: 'thinker', model: 'opus', schema: IDEAS })))).filter(Boolean)
  charge(n * budget / (n + 1))
  if (expired()) return { step, phase: 'ideas', idea_files: sets.map(s => s.path), triage: null, status: 'budget_exhausted' }
  phase('Triage')
  const tri = await agent(
    `Step ${step}; goal ${goal}. ${context}${bounds}Review ${sets.map(s => s.path).join(', ')} and their Lean probes. ` +
    `Rank at most three useful, smallest formal targets by actual checked dependencies and a plausible near-term build. ` +
    `Reject circular, vacuous, unrelated or paper-dependent routes. Do not call statement elaboration a proof. ` +
    `Write ${dir}/ideas/${started}/triage.md and return typed obligations for the USER to select; do not launch deep work.`,
    { label: 'triager', phase: 'Triage', agentType: 'red-team', model: 'opus', schema: TRIAGE })
  return { step, phase: 'ideas', idea_files: sets.map(s => s.path), triage: tri, note: 'User selects a formal obligation before another invocation.' }
}

const lines = args.lines || []
if (!lines.length) throw new Error('deepthink deep: user-selected lines are required')
for (const line of lines) {
  if (!/^[a-z][a-z0-9_]*$/.test(line.slug) || !line.statement_lean || !Array.isArray(line.dependencies))
    throw new Error('deepthink deep: each line needs a safe slug, exact statement_lean and dependencies')
}
const sittings = args.sittings === undefined ? 1 : args.sittings
if (!Number.isInteger(sittings) || sittings < 1 || sittings > 2)
  throw new Error('deepthink: one or two bounded sittings per invocation; ask the user before another invocation')
const SIT = { type: 'object', properties: {
  file: { type: 'string' }, statement_lean: { type: 'string' },
  compile_status: { type: 'string', enum: ['statement_elaborated', 'proof_compiled', 'failed', 'not_run'] },
  compile_output: { type: 'string' }, next_obligation: { type: 'string' }, summary: { type: 'string' },
}, required: ['file', 'statement_lean', 'compile_status', 'compile_output', 'next_obligation', 'summary'] }
const REF = { type: 'object', properties: {
  has_flaw: { type: 'boolean' }, flaw: { type: 'string' }, compilation_reproduced: { type: 'boolean' },
  recommendation: { type: 'string', enum: ['build', 'propose', 'repair', 'stop'] },
}, required: ['has_flaw', 'flaw', 'compilation_reproduced', 'recommendation'] }
const runLine = async line => {
  const notebook = `${dir}/${line.slug}/formal_handoff.md`
  let dry = line.dry || 0
  let status = 'blocked'
  const artifacts = []
  if (dry >= 2) return { slug: line.slug, notebook, dry, status: 'dry', artifacts }
  for (let s = 0; s < sittings; s++) {
    if (expired()) { status = 'budget_exhausted'; break }
    const share = budget / (lines.length * sittings * 2)
    const file = `lean/Recon/Scratch/${step}/deep_${line.slug}_${started}_${s + 1}.lean`
    const sit = await agent(
      `Deep FORMAL sitting on ${line.title}; step ${step}, goal ${goal}. ${context}${bounds}Your share is at most ${share} minutes. ` +
      `Exact first obligation: ${line.statement_lean}. Candidate dependencies: ${JSON.stringify(line.dependencies)}. Seed: ${line.seed}. ` +
      `Confirm dependencies are checked on main or Mathlib. Work in ${file}; compile immediately and after meaningful changes. ` +
      `Stop at one useful formal artifact or an exact blocker. No chains of paper-only lemmas; legacy notebook review sections are sketches, not trusted imports. ` +
      `Write a concise summary to ${notebook}: exact type, dependencies, compiler command/output, statement-only versus complete proof and the next obligation. ` +
      `No placeholders or added conclusion-as-hypothesis. Do not submit a proposed root; new roots need reviews and human approval. ` +
      `Return on budget exhaustion, not context exhaustion; do not keep inventing alternative paper sub-routes.` + NOCOUNT + HB,
      { label: `sit:${line.slug}:${s + 1}`, phase: 'Deep', agentType: 'thinker', effort: 'max', schema: SIT })
    charge(share)
    if (!sit) { status = 'error'; break }
    if (expired()) { artifacts.push({ sitting: sit, review: null }); status = 'budget_exhausted'; break }
    const ref = await agent(
      `Independently review ${sit.file} and ${notebook} against ${line.statement_lean}. ${context}${bounds}Your share is at most ${share} minutes. ` +
      `Reproduce compilation, inspect exact imports/types, hidden hypotheses, circularity and vacuity. ` +
      `A definition of a Prop is not a proof of it. A paper-reviewed dependency is not checked. ` +
      `Write ${dir}/${line.slug}/review_${started}_${s + 1}.md without editing the author's draft. ` +
      `Recommend build/propose only for an actually reproduced useful formal artifact; compilation alone is not ledger acceptance.` + NOCOUNT + HB,
      { label: `ref:${line.slug}:${s + 1}`, phase: 'Deep', agentType: 'red-team', model: 'opus', schema: REF })
    charge(share)
    artifacts.push({ sitting: sit, review: ref })
    if (ref && !ref.has_flaw && ref.compilation_reproduced &&
      ['statement_elaborated', 'proof_compiled'].includes(sit.compile_status) && ['build', 'propose'].includes(ref.recommendation)) {
      status = 'formal_handoff'; break
    }
    dry += 1
    if (!ref || ref.recommendation === 'stop' || dry >= 2) { status = dry >= 2 ? 'dry' : 'blocked'; break }
  }
  return { slug: line.slug, notebook, status, dry, artifacts }
}
phase('Deep')
const results = (await parallel(lines.map(line => () => runLine(line)))).filter(Boolean)
return { step, phase: 'deep', lines: results, note: 'Only formal development artifacts. Next: authorized build or proposed-root reviews; nothing is checked by paper agreement or local compilation.' }
