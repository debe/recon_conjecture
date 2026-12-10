export const meta = {
  name: 'campaign',
  description: 'One Lean-first round: select useful obligations, build first, address one formal blocker, then report',
  whenToUse: 'The default loop for frozen steps. args: {maxSteps?: 1, steps?: string[], round?: number}',
  phases: [
    { title: 'Select', detail: 'select useful formal dependencies and lease the targets' },
    { title: 'Work', detail: 'direct build; one bounded formal thinking pass/retry if blocked' },
    { title: 'Report', detail: 'record actual compiler/gate artifacts and precise remaining obligations' },
  ],
}
const maxSteps = (args && args.maxSteps) || 1
const forced = (args && args.steps) || []
const PICKS = {
  type: 'object',
  properties: {
    round: { type: 'number' },
    picks: { type: 'array', items: { type: 'object', properties: {
      step: { type: 'string' },
      plan: { type: 'string', enum: ['build', 'think', 'redteam', 'reduce'] },
      sketches: { type: 'array', items: { type: 'string' } },
      dependencies: { type: 'array', items: { type: 'string' } },
      consumer: { type: 'string' },
      blocker_lean: { type: 'string' },
    }, required: ['step', 'plan', 'sketches', 'dependencies', 'consumer', 'blocker_lean'] } },
  },
  required: ['round', 'picks'],
}
phase('Select')
const sel = await agent(
  `Read docs/lean-first.md, the desk summary, exact Lean statements and latest round reports. ` +
  (forced.length ? `Work on these requested steps: ${forced.join(', ')}. ` : `Pick at most ${maxSteps} frozen, unleased step(s). `) +
  `Choose the next useful obligation supported by checked/Mathlib declarations; identify its downstream consumer. ` +
  `Default plan=build, even without a sketch. Choose think only for an exact blocker_lean from prior formal work, ` +
  `redteam for concrete falsity/fidelity concerns, or reduce for genuinely smaller obligations. ` +
  `Do not select a speculative chain or farm unrelated easy lemmas. New roots need proposal, fidelity and human approval, not automatic freezing. ` +
  `Lease picks with desk.py lease <id> --holder campaign --minutes 120 --note "<formal target>". ` +
  `round = 1 + the highest notes/rounds/<n>.md number.`,
  { label: 'strategist:select', phase: 'Select', agentType: 'strategist', schema: PICKS })
if (!sel || !sel.picks.length) return { round: sel && sel.round, picks: [], note: 'No eligible target; propose/review a useful bridge if needed, then ask for human approval.' }
const picks = sel.picks.slice(0, Math.max(maxSteps, forced.length))
const run = (name, a) => workflow(name, { ...a, holder: 'campaign' }).then(r => r || { error: 'workflow returned no artifact' }).catch(e => ({ error: String(e) }))
const missing = r => (r && r.results || []).filter(Boolean).flatMap(x => x.missing_lemmas || [])

phase('Work')
const outcomes = []
for (const p of picks) {
  const hist = []
  if (p.plan === 'redteam' || p.plan === 'reduce') {
    hist.push({ kind: p.plan, r: await run(p.plan, { step: p.step }) })
  } else {
    let blockers = []
    let needThink = p.plan === 'think' && !!p.blocker_lean
    if (p.plan === 'think' && !p.blocker_lean) {
      hist.push({ kind: 'blocked', r: { reason: 'think requires a concrete Lean obligation; no paper-first fallback' } })
    } else {
      if (!needThink) {
        const built = await run('build', { step: p.step, sketches: p.sketches, escalate: false, labelPrefix: 'initial_b' })
        hist.push({ kind: 'build', r: built })
        blockers = missing(built)
        needThink = !built.accepted && blockers.length > 0
      } else blockers = [{ statement_lean: p.blocker_lean, statement_en: p.consumer }]
      if (needThink) {
        const thought = await run('think', { step: p.step, blockers })
        hist.push({ kind: 'think', r: thought })
        if (thought.ready && thought.ready.length) {
          const rebuilt = await run('build', {
            step: p.step, sketches: thought.ready.map(x => x.path), drafts: thought.ready.map(x => x.file),
            escalate: false, labelPrefix: 'retry_b',
          })
          hist.push({ kind: 'build', r: rebuilt })
          const hints = missing(rebuilt)
          // One missing bridge is not a license to invent a second, circular child.
          if (!rebuilt.accepted && hints.length >= 2 && hints.length <= 4)
            hist.push({ kind: 'reduce', r: await run('reduce', { step: p.step, hints }) })
        } else if (thought.believe_false && thought.believe_false.length) {
          hist.push({ kind: 'redteam', r: await run('redteam', { step: p.step }) })
        }
      }
    }
  }
  outcomes.push({ step: p.step, history: hist })
}
phase('Report')
const report = await agent(
  `Read docs/lean-first.md. Write notes/rounds/${sel.round}.md for outcomes: ${JSON.stringify(outcomes).slice(0, 60000)}. ` +
  `Inspect actual files and compiler/gate output, not just worker summaries. List exact formal dependencies removed or still missing, ` +
  `Lean paths and compilation evidence. Distinguish statement probes, compiled proofs, local gate submissions and checked results on main after green CI/merge. ` +
  `Local desk status alone does not establish a merge. Paper agreement is never a result. ` +
  `Attach handoff notes through desk.py sketch; --survived only if an independent review actually occurred, never as checked status. ` +
  `Release each still-frozen step with holder campaign and an exact allowed reason. ` +
  `End with 1-3 concrete formal next actions or a proposed-root approval request, not another speculative campaign.`,
  { label: 'strategist:report', phase: 'Report', agentType: 'strategist' })
return { round: sel.round, picks, outcomes, report }
