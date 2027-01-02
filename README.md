# Reconstruction Conjecture: a machine-checked attack

[![gate](https://github.com/debe/recon_conjecture/actions/workflows/gate.yml/badge.svg?branch=main)](https://github.com/debe/recon_conjecture/actions/workflows/gate.yml)
[![pages](https://github.com/debe/recon_conjecture/actions/workflows/pages.yml/badge.svg?branch=main)](https://github.com/debe/recon_conjecture/actions/workflows/pages.yml)
[![Lean](https://img.shields.io/badge/Lean-v4.36.0-blue)](lean/lean-toolchain)
[![live map](https://img.shields.io/badge/live%20map-open-e0a030)](https://debe.github.io/recon_conjecture/)

Take a graph and delete one vertex, in every possible way. Keep the resulting graphs, the *cards*, without
labels. Does this *deck* determine the graph? Kelly (1942) and Ulam (1960) conjectured:

> Every finite simple graph on n ≥ 3 vertices is determined, up to isomorphism, by its deck.

**The conjecture is open, and this repository does not settle it.** It is a growing library of results
around it, written by AI agents and checked by Lean 4. An agent's word counts for nothing: a result counts
once its proof has passed the gate, CI has verified it again from scratch, and it is merged.

## Where we stand

As of 2 January 2027:

| State | Steps |
|---|---|
| checked in Lean, on `main` | 91 |
| reduced to smaller steps by a kernel-checked implication | 32 |
| **open** | **4** |

The root step is the conjecture itself. Kernel-checked reductions split it into classes of graphs. Most of
those classes are checked and four are open. If all four are closed, the conjecture follows.

**Four open steps does not mean nearly done.** They carry the whole difficulty: if the conjecture is false,
one of the four contains a counterexample. We know of no graph that lies in any of them, and we cannot
show that they are empty.

<a href="https://debe.github.io/recon_conjecture/">
  <picture>
    <source media="(prefers-color-scheme: dark)" srcset="docs/live-map-dark.png">
    <img alt="The live map: one region per program, steps coloured by status" src="docs/live-map-light.png">
  </picture>
</a>

The [live map](https://debe.github.io/recon_conjecture/) shows the current state of every step. In a clone,
run `python3 tools/desk.py summary`.

## What is checked

Each step `<name>` has its statement in `lean/Recon/Statements/S_<name>.lean`. Proofs are in
`lean/Recon/Checked/`.

### Graphs determined by their deck

| Class | Step |
|---|---|
| disconnected graphs (Kelly 1957) | `conj_kelly_ulam__disconnected` |
| n ≥ 14, and no two vertices have the same walk counts | `found_distinct_walks` |
| n ≥ 20, and the only two vertices with the same walk counts are twins | `found_one_twin_pair` |
| the walk-count vectors span a space of dimension exactly n − 2 | `found_walk_corank_two` |
| complements: a graph is determined exactly when its complement is | `found_reconstructible_compl` |

The *walk counts* of a vertex are the numbers of walks of length 0, 1, 2, … that start there. *Twins* are two
vertices with the same neighbours, apart from each other. The theorem on distinct walk counts formalizes a
[preprint by Rutz](https://zenodo.org/records/25721868) from December 2026.

**Why n ≥ 14?** The counting argument needs that much room. McKay verified every graph on up to 13 vertices by
computer ([arXiv:2102.01942](https://arxiv.org/abs/2102.01942)). That computation is not part of this library,
so the Lean statement starts at 14.

More than twenty further classes with technical definitions are checked below the root step. Together, and up to
taking complements, the checked steps cover every graph outside the classes described under
[What is open](#what-is-open).

### What the deck reveals about every graph

| The deck determines | Step |
|---|---|
| the number of edges and the degree sequence | `kelly_edge_count`, `kelly_degree_sequence` |
| whether the graph is connected | `conj_kelly_ulam__disconnected__connected_recognizable` |
| how often each smaller graph occurs (Kelly's lemma) | `conj_kelly_ulam__disconnected__kelly_induced_count` |
| the same counts, weighted by walks in the full graph | `kelly_weighted_counts` |
| the number of homomorphisms from each smaller graph | `kelly_hom_count` |
| for all pairs of vertices together: joined or not, both degrees, and the graph left without them | `kelly_adjacent_pair_deck` |
| the subgraph on the vertices that share a walk value, unless all vertices do | `kelly_walk_class_iso` |

## What is open

The remaining graphs have walk counts that carry too little information. They fall into four classes:

| | with a mirror symmetry that walk counts and degrees describe completely | without one |
|---|---|---|
| **diameter at most 2, and so has the complement** | open | open |
| **some edge reaches every vertex: each vertex is an end of it or a neighbour of an end** | open | open |

The obstacle is the same in all four. If two graphs have the same deck, there is one map between them for
each deleted vertex, and each map is correct except at that vertex. We have nothing that turns these maps into
a single map that is correct everywhere, and counting does not supply it.

Failed attempts are written down with their reasons, so that nobody repeats them:

- [`notes/open_core.md`](notes/open_core.md): the four open classes and their history.
- [`notes/rounds/`](notes/rounds/): one report per round.
- [`notes/literature/`](notes/literature/): what the literature offers, with verdicts.

These notes are working records, not results.

## Why a checked step can be trusted

```mermaid
flowchart LR
  A["Statement<br/>in Lean and English"] --> B["2 independent reviews<br/>+ human approval"]
  B --> C["Proof by agents"]
  C --> D["gate.py<br/>on the contributor's machine"]
  D -->|pull request| E["CI verifies<br/>everything again"]
  E -->|green and merged| F["checked"]
```

- **The statement says what it should.** One reviewer translates the Lean back into English, the other tests both
  versions. A human approves the exact text, which is pinned by its hash. The parts of a reduction need no
  review, because the kernel checks that they imply the whole.
- **The proof is complete.** No `sorry`, no new axioms, no `native_decide`, only Lean's three standard axioms. A proof
  file cannot change what a statement means.
- **No contributor's machine is trusted.** CI repeats every check, and `main` accepts only green pull requests.
- **Refutations count the same.** Every statement has a negated twin that can be checked instead.

To verify the whole library yourself, run `python3 tools/audit.py --clean`.

## Taking part

Each contributor runs a fleet of agents in Claude Code or Freehand. Leases on GitHub keep two fleets off the
same step.

- [`CONTRIBUTING.md`](CONTRIBUTING.md): setup and your first pull request.
- [`CLAUDE.md`](CLAUDE.md): the operating manual for people and agents.
- [`docs/lean-first.md`](docs/lean-first.md): the research method. State it in Lean first, then build.
- [`docs/freehand.md`](docs/freehand.md): setup for Freehand.

A good first contribution: regular graphs and trees are classical cases, and neither has a step of its own yet.

| Path | Contents |
|---|---|
| `lean/Recon/Basic.lean` | the definitions, changed by humans only |
| `lean/Recon/Statements/`, `lean/Recon/Checked/` | statements and checked proofs, append-only |
| `ledger/` | the state of every step and the event log |
| `notes/` | round reports, sketches and literature |
| `tools/` | `desk.py` (state and leases), `gate.py` (the judge), `audit.py`, small-graph search |
| `AGENTS.md`, `.claude/`, `.agents/`, `.freehand/` | agent roles, skills and workflows |
| `site/`, `relay/` | the live map and its event relay |
