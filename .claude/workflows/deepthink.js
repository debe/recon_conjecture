export const meta = {
  name: 'deepthink',
  description: 'Deep paper campaign on one goal: many cheap ideas triaged, then chained deep sittings with a referee after each',
  whenToUse: 'A hard lemma resisted ordinary think rounds and the user approved a deep campaign budget. One invocation per phase; the user steers between. args: {step, holder?, phase: "ideas"|"deep", goal, context?: string[], ideators?: 6, ideasPer?: 15, outdir?, lines?: [{slug, title, seed, dry?}], sittings?: 2}',
  phases: [
    { title: 'Ideas', detail: 'Opus ideators, one lens each, write short attack ideas' },
    { title: 'Triage', detail: 'one Opus triager dedupes, kills ideas that hit known ceilings, ranks the top 5' },
    { title: 'Deep', detail: 'per line: a Fable sitting continues the notebook, an Opus referee checks the new claims' },
  ],
}

// Phase 'ideas' produces a ranked list for the user to pick lines from.
// Phase 'deep' runs up to `sittings` sitting+referee rounds per line, in parallel across lines.
// A line stops on a refereed proof, a refereed counterexample, or two sittings in a row
// with no verified new claim (the dry count carries across invocations via lines[].dry).

const step = args && args.step
const goal = args && args.goal
if (!step || !goal) throw new Error('deepthink: args.step and args.goal are required')
const ph = args.phase
if (ph !== 'ideas' && ph !== 'deep') throw new Error('deepthink: args.phase must be "ideas" or "deep"')

const holder = args.holder
const HB = holder
  ? ` Lease heartbeat: holder ${holder} leases step ${step}. Run \`python3 tools/desk.py beat ${step} --holder ${holder} --minutes 120 --note "<what you are doing>"\` ` +
    `when you start, and again whenever about 30 minutes have passed since your last beat (check \`date\`). ` +
    `If a beat fails because another holder has the lease, stop at once and report that the lease was lost.`
  : ''

const NOCOUNT = ' HARD RULE (overrides any instruction in your role file to test on small graphs): do NOT enumerate or sample graphs, do NOT run tools/search/small_graphs.py or any script that counts, classifies or checks graphs for some range of n, and do NOT report class sizes, membership tables or no-witness counts. The conjecture is known for n <= 13, so small-n statistics carry no weight here. Work by paper argument for all n. At most, ONE explicit hand-constructed graph or family may be described as a counterexample to a lemma, with its verification written out on paper.'

const CONTEXT = (args.context && args.context.length)
  ? `\nRead these first: ${args.context.join(', ')}. Also run \`python3 tools/desk.py status ${step}\` and respect its dead_ends.`
  : `\nRun \`python3 tools/desk.py status ${step}\` first and respect its dead_ends.`
const DIR = args.outdir || `notes/sketches/${step}/deep`

if (ph === 'ideas') {
  const LENSES = [
    'CARD MAPS: use the card isomorphisms themselves as maps (Kocay-style partial automorphisms, recognising the deleted vertex inside a card, pseudosimilar coset completion).',
    'ANALOGY TRANSPORT: take a reconstruction setting where the problem is SOLVED and its mechanism is known (Nash-Williams lemma and Lovász/Müller for edge reconstruction, Fourier/representation methods for k-deck reconstruction, regular and disconnected graphs) and transport the mechanism to the goal.',
    'GROUP COHOMOLOGY / CFI: treat the obstruction as a cohomology class or twist (signed graphs, double covers, Cai–Fürer–Immerman) and look for an invariant the cards carry that pairs with it.',
    'MINIMAL COUNTEREXAMPLE / EXTREMAL: assume the goal fails, take a minimal or extremal configuration, and derive structure until a contradiction or an explicit construction.',
    'FIXED POINTS AND PARITY: Kelly counts of τ-invariant sets mod 2 (FPK), mod-p versions, Lefschetz/Burnside-type fixed-point counts for automorphisms shared by G and the hypomorph.',
    'WILDCARD: any approach the other lenses would not try (topological, probabilistic coupling, linear-algebraic over finite fields, model-theoretic), as long as it targets the goal for all n.',
  ]
  const nI = Math.min(args.ideators || LENSES.length, LENSES.length)
  const per = args.ideasPer || 15
  const IDEAS = {
    type: 'object',
    properties: {
      path: { type: 'string' },
      ideas: { type: 'array', items: { type: 'object', properties: { title: { type: 'string' }, first_lemma: { type: 'string' } }, required: ['title', 'first_lemma'] } },
    },
    required: ['path', 'ideas'],
  }
  const TRIAGE = {
    type: 'object',
    properties: {
      path: { type: 'string' },
      killed: { type: 'integer' },
      ranked: {
        type: 'array',
        items: {
          type: 'object',
          properties: {
            slug: { type: 'string', description: 'snake_case line name' },
            title: { type: 'string' },
            seed: { type: 'string', description: 'self-contained seed for a deep notebook: the idea, the first lemma, the kill test' },
            why: { type: 'string' },
          },
          required: ['slug', 'title', 'seed', 'why'],
        },
      },
    },
    required: ['path', 'killed', 'ranked'],
  }

  phase('Ideas')
  const sets = (await parallel(LENSES.slice(0, nI).map((lens, i) => () => agent(
    `Step ${step}. GOAL: ${goal}${CONTEXT}\n\nLens: ${lens}\n\n` +
    `Write about ${per} short, distinct attack ideas on the GOAL through this lens to ${DIR}/ideas/i${i + 1}.md. ` +
    `For each idea give: a one-paragraph description, the FIRST lemma one would have to prove, and a quick kill test ` +
    `(the fastest way to see the idea cannot work). Breadth over depth; do not try to finish any idea. ` +
    `Skip ideas that obviously hit a recorded dead end. Return the list.` + NOCOUNT + HB,
    { label: `ideator:${i + 1}`, phase: 'Ideas', agentType: 'thinker', model: 'opus', schema: IDEAS })))).filter(Boolean)
  log(`${sets.reduce((s, x) => s + x.ideas.length, 0)} ideas from ${sets.length} ideators`)

  phase('Triage')
  const tri = await agent(
    `Step ${step}. GOAL: ${goal}${CONTEXT}\n\nTriage the attack ideas in ${sets.map(s => s.path).join(', ')}. ` +
    `Merge duplicates. Kill every idea that runs into a known ceiling or a recorded dead end: check each one against the ` +
    `step's dead_ends, coset freedom (round 15), Prop AV (round 15 t2 §4.2), and walk-data blindness (round 16). ` +
    `For each kill, state the ceiling in one line. Rank the 5 most promising survivors by (chance of real progress) × ` +
    `(how directly they hit the GOAL). Write the ranking with reasons and the kill list to ${DIR}/ideas/triage.md. ` +
    `Give each ranked line a self-contained seed of about 150–300 words that a deep thinker can start from.` + NOCOUNT + HB,
    { label: 'triager', phase: 'Triage', agentType: 'red-team', model: 'opus', schema: TRIAGE })
  return { step, phase: 'ideas', idea_files: sets.map(s => s.path), triage: tri }
}

// phase === 'deep'
const lines = args.lines || []
if (!lines.length) throw new Error('deepthink deep: args.lines is required (pick from the triage)')
const K = args.sittings || 2
const SIT = {
  type: 'object',
  properties: {
    outcome: { type: 'string', enum: ['proof', 'counterexample', 'progress', 'no_progress'] },
    sitting: { type: 'integer', description: 'the number of the sitting section you appended' },
    new_claims: { type: 'array', items: { type: 'object', properties: { id: { type: 'string' }, statement: { type: 'string' } }, required: ['id', 'statement'] } },
    summary: { type: 'string' },
  },
  required: ['outcome', 'sitting', 'new_claims', 'summary'],
}
const REF = {
  type: 'object',
  properties: {
    verdicts: { type: 'array', items: { type: 'object', properties: { id: { type: 'string' }, verified: { type: 'boolean' }, flaw: { type: 'string' } }, required: ['id', 'verified', 'flaw'] } },
    goal_reached: { type: 'boolean', description: 'a verified claim proves the GOAL itself' },
    counterexample_verified: { type: 'boolean', description: 'a fully hand-verified counterexample to the GOAL' },
    notebook_updated: { type: 'boolean' },
  },
  required: ['verdicts', 'goal_reached', 'counterexample_verified', 'notebook_updated'],
}

const runLine = async (L) => {
  const nb = `${DIR}/${L.slug}/notebook.md`
  let dry = L.dry || 0
  let status = 'continue'
  let verifiedTotal = 0
  let last = ''
  for (let s = 0; s < K; s++) {
    const sit = await agent(
      `Deep sitting on the line "${L.title}" for step ${step}.\nGOAL: ${goal}${CONTEXT}\n\n` +
      `Notebook: ${nb}. Read it completely first. If it does not exist, create it with the sections ` +
      `"## Goal", "## Verified lemmas", "## Open", "## Tried and failed", "## Sittings", seeded from:\n${L.seed}\n\n` +
      `Continue the work from where the notebook stops. Build on the Verified lemmas and do not re-derive them. Do not repeat anything under Tried and failed. ` +
      `KEEP GOING. When you are blocked, write down three alternative sub-routes and pursue the most promising one. Stop only when ` +
      `(a) you have a complete proof of the GOAL, (b) you have an explicit counterexample to the GOAL, completely verified by hand, or ` +
      `(c) your context is nearly full. Neutral prior: a false GOAL is worth as much as a proof. ` +
      `Write to the notebook as you go, in pieces, and keep this sitting's total addition under about 60k output tokens: ` +
      `a sitting that exceeds the 128k output limit is lost. ` +
      `Append a section "### Sitting <k>" under "## Sittings" (k = previous + 1) holding everything new. Label each new claim C<k>.<j> and give it a complete proof. ` +
      `Do NOT edit "## Verified lemmas" or "## Tried and failed": the referee owns them. ` +
      `Return the outcome and the list of new claims (id and statement).` + NOCOUNT + HB,
      { label: `sit:${L.slug}:${s + 1}`, phase: 'Deep', agentType: 'thinker', effort: 'max', schema: SIT })
    if (!sit) { status = 'error'; break }
    last = sit.summary
    const ref = sit.new_claims.length ? await agent(
      `Referee sitting ${sit.sitting} in ${nb} (step ${step}; GOAL: ${goal}).\n` +
      `Claims to check: ${sit.new_claims.map(c => c.id).join(', ')}. Check each proof line by line on paper. ` +
      `Mark a claim verified only if every step holds. Otherwise give the exact failing step. ` +
      `Then edit the notebook: copy each verified claim's statement into "## Verified lemmas" with "(refereed, sitting ${sit.sitting})". ` +
      `Add each flawed one to "## Tried and failed" with its flaw in one or two lines. Leave the sitting section itself unchanged. ` +
      `Set goal_reached only if a verified claim is the GOAL itself. Set counterexample_verified only if a counterexample ` +
      `to the GOAL is completely hand-verified by you.` + NOCOUNT + HB,
      { label: `ref:${L.slug}:${s + 1}`, phase: 'Deep', agentType: 'red-team', model: 'opus', schema: REF }) : null
    const ok = ref ? ref.verdicts.filter(v => v.verified).length : 0
    verifiedTotal += ok
    log(`${L.slug} sitting ${sit.sitting}: ${sit.outcome}, ${sit.new_claims.length} claims, ${ok} verified`)
    if (ref && ref.goal_reached) { status = 'proof'; break }
    if (ref && ref.counterexample_verified) { status = 'counterexample'; break }
    dry = ok ? 0 : dry + 1
    if (dry >= 2) { status = 'dry'; break }
  }
  return { slug: L.slug, notebook: nb, status, dry, verified_this_run: verifiedTotal, last_summary: last }
}

phase('Deep')
const res = (await parallel(lines.map(L => () => runLine(L)))).filter(Boolean)
return { step, phase: 'deep', lines: res, note: 'Pass lines[].dry back in the next deep invocation. Report subagent tokens from the task notification.' }
