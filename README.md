# Written on the Wall II, Conjectures 24 and 25: the counterexample, in Lean 4

Two conjectures of Graffiti.pc from DeLaViña's *Written on the Wall II* bound `b(G)`, the size of
a largest induced bipartite subgraph of a connected graph `G`, from below:

- **#24:** `b(G) ≥ λ(G) + ⌈min_v dist_even(v) / 3⌉`, where `λ(G)` is the largest independence
  number of a vertex neighbourhood;
- **#25:** `b(G) ≥ 2 ⌈(1 + min_v dist_even(v)) / 3⌉`,

where `dist_even(v)` counts the vertices at even distance from `v`. Both are false, and
[Formal Conjectures](https://github.com/google-deepmind/formal-conjectures) states their
negations (`FormalConjectures/WrittenOnTheWallII/GraphConjecture24.lean` and
`GraphConjecture25.lean`). This repository proves both negations:

- `WrittenOnTheWallII.GraphConjecture24.conjecture24`
- `WrittenOnTheWallII.GraphConjecture25.conjecture25`

## The counterexample

This is DeLaViña's counterexample from the WOWII page (May 2004). Take two copies of `K₉` with
vertices `0, …, 8`. Join vertices `3, 4, 5` of one copy to vertices `3, 4, 5` of the other, and
`6, 7, 8` to `6, 7, 8`. The graph has 18 vertices and is connected.

- `b(G) ≤ 4`: three vertices of one copy form a triangle, so an induced bipartite subgraph has at
  most two vertices in each copy.
- `dist_even(v) ≥ 7` for every `v`: each vertex has six vertices at distance exactly two, each
  certified by a common neighbour.
- `λ(G) ≥ 2`: vertex `3` has the non-adjacent neighbours `0` and `12` (vertex `3` of the second
  copy).

So the right-hand side of #24 is at least `2 + ⌈7/3⌉ = 5`, and that of #25 is at least
`2 ⌈8/3⌉ = 6`, while `b(G) ≤ 4`.

The statements quantify over types in an arbitrary universe, so the graph is built on
`ULift (Fin 18)`. The finite facts about `Fin 18` are checked by `decide`.

## Repository map

- `Challenge.lean`: the definitions and statements, copied verbatim from Formal Conjectures. This
  is the file to audit.
- `Solution.lean`: the same statements, proved.
- `W2425/Defs.lean`: the same definitions, for the proof development.
- `W2425/Proof.lean`: the counterexample and the proof.
- `comparator.json`: the declarations that `lake comparator` checks against `Challenge.lean`.
- `formalization.yaml`: provenance, authorship, automation and review information.

## Build and check

```bash
lake exe cache get
lake build
scripts/verify-comparator.sh
```

## Provenance

The counterexample is DeLaViña's. The Lean code was written by an AI agent (Claude Opus 5.5, in
Claude Code) under the direction of the maintainer. It has been checked by the Lean kernel and
Comparator, not reviewed line by line by a human. See `formalization.yaml`.

## Licence

Apache License 2.0. See `LICENSE`.
