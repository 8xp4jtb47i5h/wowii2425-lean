module

public import W2425.Defs

@[expose] public section

/-!
# The counterexample to WOWII Conjectures 24 and 25

Take two copies of `K₉` with vertices `0, …, 8`. Join vertices `3, 4, 5` of one copy to vertices
`3, 4, 5` of the other, and vertices `6, 7, 8` of one copy to vertices `6, 7, 8` of the other
(E. DeLaViña, May 2004). Here vertex `i` of the first copy is `i : Fin 18` and vertex `i` of the
second copy is `9 + i`.

* Every induced bipartite subgraph meets each copy in at most two vertices, so `b(G) ≤ 4`.
* Every vertex has at least six vertices at distance exactly two, so `dist_even(v) ≥ 7`.
* The neighbourhood of vertex `3` contains the non-adjacent vertices `0` and `12`, so
  `λ(G) ≥ 2`.
-/

open SimpleGraph Finset

universe u

namespace W2425

/-- Which copy of `K₉` a vertex lies in. -/
def cp (x : Fin 18) : Bool := decide (x.val < 9)

/-- The group `{0,1,2}`, `{3,4,5}` or `{6,7,8}` of a vertex within its copy. -/
def grp (x : Fin 18) : ℕ := (x.val % 9) / 3

/-- Adjacency of the counterexample, on `Fin 18`. -/
def A (x y : Fin 18) : Bool :=
  decide (x ≠ y ∧ (cp x = cp y ∨ (grp x = grp y ∧ grp x ≠ 0)))

theorem A_symm : ∀ x y : Fin 18, A x y = A y x := by decide

theorem A_irrefl : ∀ x : Fin 18, A x x = false := by decide

/-- The vertex type, lifted to an arbitrary universe. -/
abbrev V : Type u := ULift.{u} (Fin 18)

/-- The counterexample graph. -/
def G : SimpleGraph V.{u} where
  Adj u v := A u.down v.down = true
  symm := ⟨fun u v (h : A u.down v.down = true) => (A_symm v.down u.down).trans h⟩
  loopless := ⟨fun v (h : A v.down v.down = true) => by rw [A_irrefl] at h; exact Bool.false_ne_true h⟩

instance instDecAdj (u v : V.{u}) : Decidable (G.Adj u v) :=
  inferInstanceAs (Decidable (A u.down v.down = true))

theorem adj_iff (u v : V.{u}) : G.Adj u v ↔ A u.down v.down = true := Iff.rfl

/-! ## Connectivity -/

theorem hub : ∀ x : Fin 18, x = 0 ∨ A x 0 = true ∨ x = 12 ∨ A x 12 = true := by decide

theorem reach_zero (x : V.{u}) : G.Reachable x ⟨0⟩ := by
  have h12 : G.Reachable (⟨12⟩ : V.{u}) ⟨0⟩ :=
    (show G.Adj (⟨12⟩ : V.{u}) ⟨3⟩ from by decide).reachable.trans
      (show G.Adj (⟨3⟩ : V.{u}) ⟨0⟩ from by decide).reachable
  rcases hub x.down with h | h | h | h
  · exact (show x = ⟨0⟩ from ULift.ext h) ▸ Reachable.refl _
  · exact (show G.Adj x ⟨0⟩ from h).reachable
  · exact (show x = ⟨12⟩ from ULift.ext h) ▸ h12
  · exact (show G.Adj x ⟨12⟩ from h).reachable.trans h12

theorem connected : G.{u}.Connected :=
  ⟨fun x y => (reach_zero x).trans (reach_zero y).symm⟩

/-! ## The bipartite number -/

theorem no_three_colours : ∀ a b c : Fin 2, a ≠ b → a ≠ c → b ≠ c → False := by decide

theorem triangle : ∀ x y z : Fin 18, x ≠ y → x ≠ z → y ≠ z → cp x = cp y → cp x = cp z →
    A x y = true ∧ A x z = true ∧ A y z = true := by decide

/-- An induced bipartite subgraph has at most two vertices in each copy. -/
theorem card_filter_le (s : Finset V.{u}) (hs : (G.induce (s : Set V.{u})).IsBipartite)
    (t : Bool) : #(s.filter fun x => cp x.down = t) ≤ 2 := by
  obtain ⟨c⟩ := hs
  by_contra hlt
  obtain ⟨x, hx, y, hy, z, hz, hxy, hxz, hyz⟩ := Finset.two_lt_card.1 (lt_of_not_ge hlt)
  simp only [Finset.mem_filter] at hx hy hz
  have hxy' : x.down ≠ y.down := fun h => hxy (ULift.ext h)
  have hxz' : x.down ≠ z.down := fun h => hxz (ULift.ext h)
  have hyz' : y.down ≠ z.down := fun h => hyz (ULift.ext h)
  obtain ⟨h1, h2, h3⟩ := triangle _ _ _ hxy' hxz' hyz' (hx.2.trans hy.2.symm)
    (hx.2.trans hz.2.symm)
  exact no_three_colours (c ⟨x, by simpa using hx.1⟩) (c ⟨y, by simpa using hy.1⟩)
    (c ⟨z, by simpa using hz.1⟩) (c.valid (show G.Adj x y from h1))
    (c.valid (show G.Adj x z from h2)) (c.valid (show G.Adj y z from h3))

theorem card_le_four (s : Finset V.{u}) (hs : (G.induce (s : Set V.{u})).IsBipartite) :
    #s ≤ 4 := by
  have h := Finset.card_filter_add_card_filter_not (s := s) (fun x : V.{u} => cp x.down = true)
  have h1 := card_filter_le s hs true
  have h2 := card_filter_le s hs false
  simp only [Bool.not_eq_true] at h
  omega

theorem b_le : b G.{u} ≤ 4 := by
  unfold b largestInducedBipartiteSubgraphSize
  have : sSup { n | ∃ s : Finset V.{u}, (G.induce (s : Set V.{u})).IsBipartite ∧ s.card = n }
      ≤ 4 := by
    apply csSup_le'
    rintro n ⟨s, hs, rfl⟩
    exact card_le_four s hs
  exact_mod_cast this

/-! ## Vertices at even distance -/

/-- `y` is at distance exactly two from `x`, witnessed by `m`. -/
def two (x y : Fin 18) : Prop := x ≠ y ∧ A x y = false ∧ ∃ m : Fin 18, A x m = true ∧ A y m = true

instance (x y : Fin 18) : Decidable (two x y) := by unfold two; infer_instance

theorem many_two : ∀ x : Fin 18, 7 ≤ #(Finset.univ.filter fun y : Fin 18 => y = x ∨ two x y) := by
  decide

theorem dist_two {x y : V.{u}} (h : two x.down y.down) : G.dist x y = 2 := by
  obtain ⟨hne, hna, m, hm1, hm2⟩ := h
  have hE : G.edist x y = 2 := by
    rw [edist_eq_two_iff]
    refine ⟨fun h => hne (congrArg ULift.down h), fun h => ?_, ⟨⟨m⟩, ?_⟩⟩
    · rw [adj_iff, hna] at h; exact Bool.false_ne_true h
    · exact (G.mem_commonNeighbors).2 ⟨hm1, hm2⟩
  simp [SimpleGraph.dist, hE]

theorem distEven_ge (x : V.{u}) : 7 ≤ distEven G x := by
  unfold distEven
  have hsub : (Finset.univ.filter fun y : Fin 18 => y = x.down ∨ two x.down y).map
      Equiv.ulift.symm.toEmbedding ⊆ Finset.univ.filter fun w => Even (G.dist x w) := by
    intro w hw
    simp only [Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and] at hw ⊢
    obtain ⟨y, hy, rfl⟩ := hw
    rcases hy with rfl | hy
    · simp
    · have h2 := dist_two (x := x) (y := Equiv.ulift.symm y) hy
      simp only [Equiv.toEmbedding_apply]
      rw [h2]; decide
  have := Finset.card_le_card hsub
  rw [Finset.card_map] at this
  exact (many_two x.down).trans this

theorem minDistEven_ge :
    7 ≤ (Finset.univ.image (distEven G.{u})).min' (by simp) := by
  apply Finset.le_min'
  intro y hy
  obtain ⟨x, -, rfl⟩ := Finset.mem_image.1 hy
  exact distEven_ge x

/-! ## Local independence -/

theorem indepNeighborsCard_three : 2 ≤ indepNeighborsCard G.{u} ⟨3⟩ := by
  unfold indepNeighborsCard
  have h0 : (⟨0⟩ : V.{u}) ∈ G.neighborSet ⟨3⟩ := show G.Adj _ _ from by decide
  have h12 : (⟨12⟩ : V.{u}) ∈ G.neighborSet ⟨3⟩ := show G.Adj _ _ from by decide
  let t : Finset (G.neighborSet (⟨3⟩ : V.{u})) := {⟨_, h0⟩, ⟨_, h12⟩}
  have ht : (G.induce (G.neighborSet (⟨3⟩ : V.{u}))).IsIndepSet (t : Set _) := by
    intro p hp q hq hpq
    simp only [t, Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
      Set.mem_singleton_iff] at hp hq
    rcases hp with rfl | rfl <;> rcases hq with rfl | rfl
    · exact absurd rfl hpq
    · exact (by decide : ¬ A 0 12 = true)
    · exact (by decide : ¬ A 12 0 = true)
    · exact absurd rfl hpq
  have hcard : #t = 2 := by
    rw [Finset.card_pair]
    intro h
    have h' := congrArg (fun p : G.neighborSet (⟨3⟩ : V.{u}) => (p : V.{u}).down) h
    have h'' : (0 : Fin 18) = 12 := h'
    exact absurd h'' (by decide)
  exact hcard ▸ ht.card_le_indepNum

theorem maxL_ge :
    2 ≤ (Finset.univ.image (fun v => indepNeighborsCard G.{u} v)).max' (by simp) :=
  (indepNeighborsCard_three).trans
    (Finset.le_max' _ _ (Finset.mem_image.2 ⟨(⟨3⟩ : V.{u}), Finset.mem_univ _, rfl⟩))

/-! ## The two disproofs -/

theorem not_conjecture24 :
    ¬ ∀ {α : Type u} [Fintype α] [DecidableEq α] [Nontrivial α],
      ∀ (G : SimpleGraph α) (_ : G.Connected),
        let maxL := (Finset.univ.image (fun v => indepNeighborsCard G v)).max' (by simp)
        let minDistEven := (Finset.univ.image (distEven G)).min' (by simp)
        (maxL : ℝ) + ⌈(minDistEven : ℝ) / 3⌉ ≤ b G := by
  intro h
  have key := h G.{u} connected
  simp only at key
  have hL := maxL_ge.{u}
  have hm := minDistEven_ge.{u}
  have hb := b_le.{u}
  generalize (Finset.univ.image (fun v => indepNeighborsCard G.{u} v)).max' _ = L at key hL
  generalize (Finset.univ.image (distEven G.{u})).min' _ = m at key hm
  have hm' : (7 : ℝ) ≤ m := by exact_mod_cast hm
  have hc : (3 : ℤ) ≤ ⌈(m : ℝ) / 3⌉ := by rw [Int.le_ceil_iff]; push_cast; linarith
  have hc' : (3 : ℝ) ≤ ((⌈(m : ℝ) / 3⌉ : ℤ) : ℝ) := by exact_mod_cast hc
  have hL' : (2 : ℝ) ≤ L := by exact_mod_cast hL
  linarith

theorem not_conjecture25 :
    ¬ ∀ {α : Type u} [Fintype α] [DecidableEq α] [Nontrivial α],
      ∀ (G : SimpleGraph α) (_ : G.Connected),
        let minDistEven := (Finset.univ.image (distEven G)).min' (by simp)
        2 * ⌈(1 + (minDistEven : ℝ)) / 3⌉ ≤ (b G : ℝ) := by
  intro h
  have key := h G.{u} connected
  simp only at key
  have hm := minDistEven_ge.{u}
  have hb := b_le.{u}
  generalize (Finset.univ.image (distEven G.{u})).min' _ = m at key hm
  have hm' : (7 : ℝ) ≤ m := by exact_mod_cast hm
  have hc : (3 : ℤ) ≤ ⌈(1 + (m : ℝ)) / 3⌉ := by rw [Int.le_ceil_iff]; push_cast; linarith
  have hc' : (3 : ℝ) ≤ ((⌈(1 + (m : ℝ)) / 3⌉ : ℤ) : ℝ) := by exact_mod_cast hc
  linarith

end W2425
