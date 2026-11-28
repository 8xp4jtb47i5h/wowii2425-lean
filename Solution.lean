module

public import W2425

public section

/-! # Proved solution

The statements of `Challenge.lean`, proved in `W2425/Proof.lean`. -/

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
        (maxL : ℝ) + ⌈(minDistEven : ℝ) / 3⌉ ≤ b G :=
  W2425.not_conjecture24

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
        2 * ⌈(1 + (minDistEven : ℝ)) / 3⌉ ≤ (b G : ℝ) :=
  W2425.not_conjecture25

end WrittenOnTheWallII.GraphConjecture25

