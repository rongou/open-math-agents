import OMAReductions.R_Erdos101_erdos_101_R1_H2_R4_H2_R3_H1_R1

open MvPolynomial in
theorem OMA.solution : OMA.R_Erdos101_erdos_101_R1_H2_R4_H2_R3_H1_R1.H1 := by
  classical
  intro d ε hε
  refine ⟨ε / ((d : ℝ) + 1) ^ 3, by positivity, ?_⟩
  intro G hG hd A hA n hAn p hzero
  set s := UniqueFactorizationMonoid.factors G with hs
  set S := s.toFinset with hS
  have hprod : Associated s.prod G := UniqueFactorizationMonoid.factors_prod hG
  have hne : ∀ f ∈ s, f ≠ 0 := fun f hf => (UniqueFactorizationMonoid.irreducible_of_factor f hf).ne_zero
  -- card bound
  have key : ∀ t : Multiset (MvPolynomial (Fin 2) ℝ), (∀ f ∈ t, Irreducible f) →
      t.prod ≠ 0 ∧ Multiset.card t ≤ t.prod.totalDegree := by
    intro t
    induction t using Multiset.induction_on with
    | empty => intro _; simp
    | cons a t ih =>
      intro h
      obtain ⟨h1, h2⟩ := ih (fun f hf => h f (Multiset.mem_cons_of_mem hf))
      have ha : Irreducible a := h a (Multiset.mem_cons_self a t)
      have ha0 : a ≠ 0 := ha.ne_zero
      have hdeg : 1 ≤ a.totalDegree := by
        by_contra hc
        have h0 : a.totalDegree = 0 := by omega
        rw [totalDegree_eq_zero_iff_eq_C] at h0
        apply ha.not_isUnit
        rw [h0]
        apply IsUnit.map
        refine isUnit_iff_ne_zero.mpr ?_
        intro hc0
        apply ha0
        rw [h0, hc0, map_zero]
      rw [Multiset.prod_cons, Multiset.card_cons]
      refine ⟨mul_ne_zero ha0 h1, ?_⟩
      rw [totalDegree_mul_of_isDomain ha0 h1]
      omega
  obtain ⟨hp0, hcard⟩ := key s (fun f hf => UniqueFactorizationMonoid.irreducible_of_factor f hf)
  have hdegp : s.prod.totalDegree ≤ G.totalDegree :=
    totalDegree_le_of_dvd_of_isDomain hprod.dvd hG
  have hSd : S.card ≤ d := (Multiset.toFinset_card_le s).trans (by omega)
  -- vanishing factor
  have vanish : ∀ x : Fin 2 → ℝ, eval x G = 0 → ∃ f ∈ S, eval x f = 0 := by
    intro x hx
    obtain ⟨u, hu⟩ := hprod
    rw [← hu, map_mul] at hx
    have hu0 : eval x (u : MvPolynomial (Fin 2) ℝ) ≠ 0 :=
      ((u.isUnit).map (eval x)).ne_zero
    have : eval x s.prod = 0 := by
      rcases mul_eq_zero.mp hx with h | h
      · exact h
      · exact absurd h hu0
    rw [map_multiset_prod, Multiset.prod_eq_zero_iff] at this
    obtain ⟨f, hf, hf0⟩ := Multiset.mem_map.mp this
    exact ⟨f, Multiset.mem_toFinset.mpr hf, hf0⟩
  let g : AffineSubspace ℝ (EuclideanSpace ℝ (Fin 2)) → Fin 3 → MvPolynomial (Fin 2) ℝ := fun L i =>
    if h : ∃ f ∈ S, eval (fun j => p i L j) f = 0 then Classical.choose h else 1
  have gspec : ∀ L ∈ A, ∀ i, g L i ∈ S ∧ eval (fun j => p i L j) (g L i) = 0 := by
    intro L hL i
    have h : ∃ f ∈ S, eval (fun j => p i L j) f = 0 := vanish _ (hzero i L hL)
    simp only [g, dif_pos h]
    exact Classical.choose_spec h
  let t := Fintype.piFinset (fun _ : Fin 3 => S)
  have hmaps : ∀ L ∈ A, g L ∈ t := by
    intro L hL
    exact Fintype.mem_piFinset.mpr (fun i => (gspec L hL i).1)
  obtain ⟨L0, hL0⟩ := hA
  have htne : t.Nonempty := ⟨g L0, hmaps L0 hL0⟩
  have htcard : t.card = S.card ^ 3 := by
    simp [t, Fintype.card_piFinset]
  have hb : t.card • (ε / ((d : ℝ) + 1) ^ 3 * (n : ℝ) ^ 2) ≤ (A.card : ℝ) := by
    rw [nsmul_eq_mul, htcard]
    push_cast
    have h1 : ((S.card : ℝ)) ^ 3 ≤ ((d : ℝ) + 1) ^ 3 := by
      have : (S.card : ℝ) ≤ (d : ℝ) + 1 := by
        have : (S.card : ℝ) ≤ d := by exact_mod_cast hSd
        linarith
      exact pow_le_pow_left₀ (by positivity) this 3
    have hpos : (0 : ℝ) < ((d : ℝ) + 1) ^ 3 := by positivity
    calc (S.card : ℝ) ^ 3 * (ε / ((d : ℝ) + 1) ^ 3 * (n : ℝ) ^ 2)
        ≤ ((d : ℝ) + 1) ^ 3 * (ε / ((d : ℝ) + 1) ^ 3 * (n : ℝ) ^ 2) := by
          apply mul_le_mul_of_nonneg_right h1; positivity
      _ = ε * (n : ℝ) ^ 2 := by field_simp
      _ ≤ A.card := hAn
  obtain ⟨y, hy, hyb⟩ := Finset.exists_le_card_fiber_of_nsmul_le_card_of_maps_to hmaps htne hb
  have hyS : ∀ i, y i ∈ S := fun i => Fintype.mem_piFinset.mp hy i
  refine ⟨y, fun i => ?_, A.filter (fun L => g L = y), Finset.filter_subset _ _, hyb, ?_⟩
  · have hm : y i ∈ s := Multiset.mem_toFinset.mp (hyS i)
    have hdvd : y i ∣ G := UniqueFactorizationMonoid.dvd_of_mem_factors hm
    exact ⟨UniqueFactorizationMonoid.irreducible_of_factor _ hm, hdvd,
      (totalDegree_le_of_dvd_of_isDomain hdvd hG).trans hd⟩
  · intro i L hL
    obtain ⟨hLA, hLy⟩ := Finset.mem_filter.mp hL
    rw [← hLy]
    exact (gspec L hLA i).2
