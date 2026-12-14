import OMAReductions.R_opg_caccetta_haggkvist_conjecture_R3

namespace SemicompleteCycle

open OMA.S_opg_caccetta_haggkvist_conjecture

theorem two {V : Type} (G : Digraph V) (loop : ∀ v, ¬ G.Adj v v) (a b : V)
    (h1 : G.Adj a b) (h2 : G.Adj b a) : HasDirectedCycleOfLength G 2 := by
  have ne : a ≠ b := fun h => loop a (h ▸ h1)
  refine ⟨le_rfl, ![a, b], ?_, ?_⟩
  · intro i j h
    fin_cases i <;> fin_cases j <;> simp_all [eq_comm]
  · intro i
    fin_cases i
    · simpa using h1
    · simpa using h2

theorem three {V : Type} (G : Digraph V) (loop : ∀ v, ¬ G.Adj v v) (a b c : V)
    (h1 : G.Adj a b) (h2 : G.Adj b c) (h3 : G.Adj c a) : HasDirectedCycleOfLength G 3 := by
  have ab : a ≠ b := fun h => loop a (h ▸ h1)
  have bc : b ≠ c := fun h => loop b (h ▸ h2)
  have ca : c ≠ a := fun h => loop c (h ▸ h3)
  refine ⟨by omega, ![a, b, c], ?_, ?_⟩
  · intro i j h
    fin_cases i <;> fin_cases j <;> simp_all [eq_comm]
  · intro i
    fin_cases i
    · simpa using h1
    · simpa using h2
    · simpa using h3

end SemicompleteCycle

theorem OMA.solution : OMA.R_opg_caccetta_haggkvist_conjecture_R3.H1 := by
  classical
  intro V _ _ G _ r hr loop deg semi
  have rr : (0 : ℚ) < r := by exact_mod_cast hr
  have lt : ∀ m : ℕ, m * r < Fintype.card V → m + 1 ≤ ⌈(Fintype.card V : ℚ) / r⌉₊ := by
    intro m h
    apply Nat.lt_ceil.2
    rw [lt_div_iff₀ rr]
    exact_mod_cast h
  have rn : ∀ v : V, r < Fintype.card V := by
    intro v
    refine lt_of_le_of_lt (deg v) ?_
    unfold OMA.S_opg_caccetta_haggkvist_conjecture.outdegree
    rw [← Finset.card_univ]
    refine Finset.card_lt_card (Finset.filter_ssubset.2 ⟨v, Finset.mem_univ _, loop v⟩)
  obtain ⟨v0⟩ := (inferInstance : Nonempty V)
  by_cases h2 : ∃ a b, G.Adj a b ∧ G.Adj b a
  · obtain ⟨a, b, x, y⟩ := h2
    exact ⟨2, lt 1 (by rw [one_mul]; exact rn v0), SemicompleteCycle.two G loop a b x y⟩
  have anti : ∀ a b, G.Adj a b → ¬ G.Adj b a := fun a b x y => h2 ⟨a, b, x, y⟩
  let out : V → Finset V := fun v => Finset.univ.filter (fun w => G.Adj v w)
  let inn : V → Finset V := fun v => Finset.univ.filter (fun w => G.Adj w v)
  have od : ∀ v, r ≤ (out v).card := fun v => deg v
  have sumEq : ∑ v, (out v).card = ∑ v, (inn v).card := by
    simp only [out, inn, Finset.card_filter]
    exact Finset.sum_comm
  have big : 2 * r < Fintype.card V := by
    obtain ⟨v, _, hv⟩ : ∃ v ∈ Finset.univ, (inn v).card ≥ r := by
      by_contra h
      have : ∑ v, (inn v).card < ∑ v, (out v).card := by
        apply Finset.sum_lt_sum_of_nonempty ⟨v0, Finset.mem_univ _⟩
        intro v hv
        have h3 : (inn v).card < r := by
          by_contra h4
          exact h ⟨v, hv, by omega⟩
        exact lt_of_lt_of_le h3 (od v)
      omega
    have dis : Disjoint (out v) (inn v) := by
      rw [Finset.disjoint_left]
      intro w x y
      simp only [out, inn, Finset.mem_filter, Finset.mem_univ, true_and] at x y
      exact anti _ _ x y
    have sub : out v ∪ inn v ⊂ Finset.univ := by
      refine ⟨Finset.subset_univ _, fun h => ?_⟩
      have := h (Finset.mem_univ v)
      simp only [out, inn, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and] at this
      rcases this with h | h <;> exact loop v h
    have := Finset.card_lt_card sub
    rw [Finset.card_union_of_disjoint dis, Finset.card_univ] at this
    have := od v
    omega
  refine ⟨3, lt 2 big, ?_⟩
  obtain ⟨v, _, hmin⟩ := Finset.exists_min_image Finset.univ (fun v => (out v).card)
    ⟨v0, Finset.mem_univ _⟩
  obtain ⟨w, hw⟩ : (out v).Nonempty := Finset.card_pos.1 (lt_of_lt_of_le hr (od v))
  have vw : G.Adj v w := by simpa [out] using hw
  by_cases h : ∃ u, G.Adj w u ∧ G.Adj u v
  · obtain ⟨u, x, y⟩ := h
    exact SemicompleteCycle.three G loop v w u vw x y
  exfalso
  have sub : out w ⊂ out v := by
    refine ⟨fun u hu => ?_, fun h' => ?_⟩
    · have wu : G.Adj w u := by simpa [out] using hu
      have uv : u ≠ v := fun e => anti _ _ vw (e ▸ wu)
      rcases semi u v uv with x | x
      · exact absurd ⟨u, wu, x⟩ h
      · simpa [out] using x
    · have := h' hw
      simp only [out, Finset.mem_filter, Finset.mem_univ, true_and] at this
      exact loop w this
  have := Finset.card_lt_card sub
  have := hmin w (Finset.mem_univ _)
  omega
