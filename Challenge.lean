module

public import Mathlib

@[expose] public section

/-!
# Written on the Wall II, Conjectures 24 and 25

Both conjectures are false; Formal Conjectures states their negations.

The two statements below are copied verbatim from the Formal Conjectures repository,
`FormalConjectures/WrittenOnTheWallII/GraphConjecture24.lean` and `GraphConjecture25.lean` at
commit `f606af160664c5a10952e9a957b100a1cd45bbeb`. The definitions are copied verbatim from its
`FormalConjecturesForMathlib` library at the same commit
(`Combinatorics/SimpleGraph/Induced.lean`, `Independence.lean` and `VertexDistance.lean`;
Copyright The Formal Conjectures Authors, Apache License 2.0).
-/

namespace SimpleGraph

variable {α : Type*} [Fintype α] [DecidableEq α]

/-- `largestInducedBipartiteSubgraphSize G` is the size of a largest induced
bipartite subgraph of `G`. -/
noncomputable def largestInducedBipartiteSubgraphSize (G : SimpleGraph α) : ℕ :=
  sSup { n | ∃ s : Finset α, (G.induce s).IsBipartite ∧ s.card = n }

/-- `b G` is the number of vertices of a largest induced bipartite subgraph of `G`.
Returned as a real number. -/
noncomputable def b (G : SimpleGraph α) : ℝ :=
  (largestInducedBipartiteSubgraphSize G : ℝ)

/-- Independence number of the neighbourhood of `v`. -/
noncomputable def indepNeighborsCard (G : SimpleGraph α) (v : α) : ℕ :=
  (G.induce (G.neighborSet v)).indepNum

/-- `distEven G v` counts the vertices at even distance from `v` in `G`. This is
DeLaVina's `dist_even(v)` invariant appearing in several WOWII conjectures.
Distance zero is even, so `v` itself is always counted. -/
noncomputable def distEven (G : SimpleGraph α) (v : α) : ℕ :=
  (Finset.univ.filter fun w => Even (G.dist v w)).card

end SimpleGraph

namespace WrittenOnTheWallII.GraphConjecture24

open SimpleGraph

/--
WOWII [Conjecture 24](http://cms.uhd.edu/faculty/delavinae/research/wowII/all.html#conj24)
(status F, disproved):

For every finite simple connected graph `G`,
`b(G) ≥ λ(G) + ⌈(min_v dist_even(v)) / 3⌉`
where `b(G)` is the size of a largest induced bipartite subgraph,
`λ(G) := max_v l(v)` is the maximum over all vertices of the independence
number of the open neighbourhood of `v`, and `dist_even(v)` is the number of
vertices at even distance from `v`.
-/
theorem conjecture24 :
    ¬ ∀ {α : Type*} [Fintype α] [DecidableEq α] [Nontrivial α],
      ∀ (G : SimpleGraph α) (_ : G.Connected),
        let maxL := (Finset.univ.image (fun v => indepNeighborsCard G v)).max' (by simp)
        let minDistEven := (Finset.univ.image (distEven G)).min' (by simp)
        (maxL : ℝ) + ⌈(minDistEven : ℝ) / 3⌉ ≤ b G := by
  sorry

end WrittenOnTheWallII.GraphConjecture24

namespace WrittenOnTheWallII.GraphConjecture25

open SimpleGraph

/--
WOWII [Conjecture 25](http://cms.uhd.edu/faculty/delavinae/research/wowII/all.html#conj25)
(status F, disproved):

For every finite simple connected graph $G$,
$b(G) ≥ 2⌈(1 + \min_v \operatorname{dist}_{\mathrm{even}}(v))/3⌉$,
where $b(G)$ is the size of a largest induced bipartite subgraph and
$\operatorname{dist}_{\mathrm{even}}(v)$ counts the vertices at even distance from $v$.

The nontrivial vertex type excludes graphs with fewer than two vertices.
The source gives the same counterexample as for Conjecture 24.
-/
theorem conjecture25 :
    ¬ ∀ {α : Type*} [Fintype α] [DecidableEq α] [Nontrivial α],
      ∀ (G : SimpleGraph α) (_ : G.Connected),
        let minDistEven := (Finset.univ.image (distEven G)).min' (by simp)
        2 * ⌈(1 + (minDistEven : ℝ)) / 3⌉ ≤ (b G : ℝ) := by
  sorry

end WrittenOnTheWallII.GraphConjecture25
