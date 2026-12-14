import OMAStatements.S_mo_347531

private lemma not_module_finite_rat_complex : ¬ Module.Finite ℚ ℂ := by
  intro hfin
  have hcount : Countable ℂ := by
    let b := Module.Basis.ofVectorSpace ℚ ℂ
    have : Finite (Module.Basis.ofVectorSpaceIndex ℚ ℂ) :=
      Module.Finite.finite_basis b
    have : Countable (Module.Basis.ofVectorSpaceIndex ℚ ℂ → ℚ) :=
      inferInstance
    exact Function.Injective.countable b.equivFun.injective
  have hcountR : Countable ℝ :=
    Function.Injective.countable Complex.ofReal_injective
  exact (not_countable_iff.mpr (inferInstance : Uncountable ℝ)) hcountR

private lemma exists_linearIndependent_rat_complex (n : ℕ) :
    ∃ c : Fin n → ℂ, LinearIndependent ℚ c := by
  induction n with
  | zero =>
    exact ⟨Fin.elim0, linearIndependent_empty_type⟩
  | succ k ih =>
    rcases ih with ⟨c, hc⟩
    have hne : Submodule.span ℚ (Set.range c) ≠ ⊤ := by
      intro htop
      apply not_module_finite_rat_complex
      exact Module.Finite.of_fg_top (htop ▸ Submodule.fg_span (Set.finite_range c))
    have hex : ∃ x : ℂ, x ∉ Submodule.span ℚ (Set.range c) := by
      by_contra h
      push Not at h
      exact hne (eq_top_iff.mpr fun x _ => h x)
    rcases hex with ⟨x, hx⟩
    refine ⟨Fin.cons x c, ?_⟩
    rw [linearIndependent_finCons]
    exact ⟨hc, hx⟩

private lemma prod_X_sub_C_eq_sum_esymm {n : ℕ} (f : Fin n → ℚ) :
    (∏ i : Fin n, (Polynomial.X - Polynomial.C (f i))) =
      ∑ k ∈ Finset.range (n + 1),
        (-1 : Polynomial ℚ) ^ k *
          Polynomial.C (MvPolynomial.eval f (MvPolynomial.esymm (Fin n) ℚ k)) *
          Polynomial.X ^ (n - k) := by
  have h1 : (∏ i : Fin n, (Polynomial.X - Polynomial.C (f i))) =
      ∏ i ∈ (Finset.univ : Finset (Fin n)), (Polynomial.X + (-Polynomial.C (f i))) := by
    apply Finset.prod_congr rfl
    intro i _
    ring
  rw [h1, Finset.prod_add]
  have h2 :
      (∑ s ∈ (Finset.univ : Finset (Fin n)).powerset,
          (∏ i ∈ s, Polynomial.X) * ∏ i ∈ Finset.univ \ s, (-Polynomial.C (f i))) =
        ∑ s ∈ (Finset.univ : Finset (Fin n)).powerset,
          (-1 : Polynomial ℚ) ^ s.card *
            (∏ i ∈ s, Polynomial.C (f i)) * Polynomial.X ^ (n - s.card) := by
    refine Finset.sum_bij (fun s _ => Finset.univ \ s) ?_ ?_ ?_ ?_
    · intro s _
      exact Finset.mem_powerset.mpr (Finset.subset_univ _)
    · intro s₁ _ s₂ _ h
      have hs₁ : s₁ ⊆ Finset.univ := Finset.subset_univ _
      have hs₂ : s₂ ⊆ Finset.univ := Finset.subset_univ _
      rw [← Finset.sdiff_sdiff_eq_self hs₁, ← Finset.sdiff_sdiff_eq_self hs₂, h]
    · intro s _
      refine ⟨Finset.univ \ s, Finset.mem_powerset.mpr (Finset.subset_univ _), ?_⟩
      exact Finset.sdiff_sdiff_eq_self (Finset.subset_univ _)
    · intro s _
      have hsub : s ⊆ Finset.univ := Finset.subset_univ _
      rw [Finset.prod_const, Finset.prod_neg]
      have hcard : n - (Finset.univ \ s).card = s.card := by
        have := Finset.card_sdiff_add_card_eq_card hsub
        simp only [Finset.card_univ, Fintype.card_fin] at this
        omega
      rw [hcard]
      ring
  rw [h2]
  rw [← Finset.sum_fiberwise_of_maps_to (g := Finset.card) (t := Finset.range (n + 1))]
  · apply Finset.sum_congr rfl
    intro k _
    have hfilt :
        Finset.filter (fun s : Finset (Fin n) => s.card = k) Finset.univ.powerset =
          Finset.powersetCard k Finset.univ := by
      ext s
      simp [Finset.mem_powersetCard]
    rw [hfilt]
    have hsum :
        (∑ s ∈ Finset.powersetCard k (Finset.univ : Finset (Fin n)),
            (-1 : Polynomial ℚ) ^ s.card *
              (∏ i ∈ s, Polynomial.C (f i)) * Polynomial.X ^ (n - s.card)) =
          (-1 : Polynomial ℚ) ^ k *
            (∑ s ∈ Finset.powersetCard k (Finset.univ : Finset (Fin n)),
              ∏ i ∈ s, Polynomial.C (f i)) * Polynomial.X ^ (n - k) := by
      rw [Finset.mul_sum, Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro s hs
      rw [(Finset.mem_powersetCard.mp hs).2]
    rw [hsum]
    congr 2
    rw [MvPolynomial.esymm, map_sum, map_sum]
    apply Finset.sum_congr rfl
    intro s _
    simp [map_prod]
  · intro s _
    rw [Finset.mem_range]
    have : s.card ≤ Fintype.card (Fin n) := Finset.card_le_univ s
    simp only [Fintype.card_fin] at this
    omega

private lemma prod_X_sub_C_eq_of_esymm_eq {n : ℕ} (a b : Fin n → ℚ)
    (h : ∀ k : Fin n,
      MvPolynomial.eval a (MvPolynomial.esymm (Fin n) ℚ (k.1 + 1)) =
      MvPolynomial.eval b (MvPolynomial.esymm (Fin n) ℚ (k.1 + 1))) :
    (∏ i : Fin n, (Polynomial.X - Polynomial.C (a i))) =
      ∏ i : Fin n, (Polynomial.X - Polynomial.C (b i)) := by
  rw [prod_X_sub_C_eq_sum_esymm a, prod_X_sub_C_eq_sum_esymm b]
  apply Finset.sum_congr rfl
  intro k hk
  cases k with
  | zero => simp
  | succ m =>
    have hm : m < n := by
      rw [Finset.mem_range] at hk
      omega
    rw [h ⟨m, hm⟩]

private lemma eq_of_strictAnti_of_range_eq {n : ℕ} (a b : Fin n → ℚ)
    (ha : StrictAnti a) (hb : StrictAnti b)
    (hab : ∀ i : Fin n, ∃ j : Fin n, a i = b j)
    (hba : ∀ i : Fin n, ∃ k : Fin n, b i = a k) : a = b := by
  have hord : ∀ (m : ℕ) (hm : m < n), a ⟨m, hm⟩ = b ⟨m, hm⟩ := by
    intro m
    induction m using Nat.strong_induction_on with
    | h m ih =>
      intro hm
      rcases hab ⟨m, hm⟩ with ⟨j, hj⟩
      rcases hba ⟨m, hm⟩ with ⟨k, hk⟩
      have hjge : (⟨m, hm⟩ : Fin n) ≤ j := by
        by_contra hlt
        push Not at hlt
        have h1 : a j = b j := ih j.1 hlt j.2
        exact absurd (ha.injective (hj.trans h1.symm)) (ne_of_gt hlt)
      have hkge : (⟨m, hm⟩ : Fin n) ≤ k := by
        by_contra hlt
        push Not at hlt
        have h1 : a k = b k := ih k.1 hlt k.2
        exact absurd (hb.injective (hk.trans h1)) (ne_of_gt hlt)
      have hle1 : a ⟨m, hm⟩ ≤ b ⟨m, hm⟩ := by
        rw [hj]
        exact hb.antitone hjge
      have hle2 : b ⟨m, hm⟩ ≤ a ⟨m, hm⟩ := by
        rw [hk]
        exact ha.antitone hkge
      exact le_antisymm hle1 hle2
  funext i
  exact hord i.1 i.2

theorem OMA.solution : type_of% @OMA.S_mo_347531.main := by
  intro n
  rcases exists_linearIndependent_rat_complex n with ⟨c, hc⟩
  let P : MvPolynomial (Fin n) ℂ :=
    ∑ k : Fin n, MvPolynomial.C (c k) * MvPolynomial.esymm (Fin n) ℂ (k.1 + 1)
  refine ⟨P, ?_, ?_⟩
  · intro σ
    rw [map_sum]
    apply Finset.sum_congr rfl
    intro k _
    rw [map_mul, MvPolynomial.rename_C, (MvPolynomial.esymm_isSymmetric (Fin n) ℂ (k.1 + 1)) σ]
  · intro a b ha hb heval
    have heval_eq :
        ∑ k : Fin n, (MvPolynomial.eval a (MvPolynomial.esymm (Fin n) ℚ (k.1 + 1))) • c k =
          ∑ k : Fin n, (MvPolynomial.eval b (MvPolynomial.esymm (Fin n) ℚ (k.1 + 1))) • c k := by
      have hterm (f : Fin n → ℚ) :
          MvPolynomial.eval (fun i => (f i : ℂ)) P =
            ∑ k : Fin n, (MvPolynomial.eval f (MvPolynomial.esymm (Fin n) ℚ (k.1 + 1))) • c k := by
        simp only [P, map_sum, map_mul, MvPolynomial.eval_C]
        apply Finset.sum_congr rfl
        intro k _
        rw [Algebra.smul_def, mul_comm]
        congr 1
        simp [MvPolynomial.esymm, map_sum, map_prod]
      rw [← hterm a, ← hterm b, heval]
    have hesymm : ∀ k : Fin n,
        MvPolynomial.eval a (MvPolynomial.esymm (Fin n) ℚ (k.1 + 1)) =
        MvPolynomial.eval b (MvPolynomial.esymm (Fin n) ℚ (k.1 + 1)) := by
      have hsub :
          ∑ k : Fin n,
            (MvPolynomial.eval a (MvPolynomial.esymm (Fin n) ℚ (k.1 + 1)) -
             MvPolynomial.eval b (MvPolynomial.esymm (Fin n) ℚ (k.1 + 1))) • c k = 0 := by
        simp only [sub_smul, Finset.sum_sub_distrib, heval_eq, sub_self]
      have hzero := Fintype.linearIndependent_iff.mp hc _ hsub
      intro k
      exact sub_eq_zero.mp (hzero k)
    have hpoly := prod_X_sub_C_eq_of_esymm_eq a b hesymm
    have hab : ∀ i : Fin n, ∃ j : Fin n, a i = b j := by
      intro i
      have h0 : Polynomial.eval (a i) (∏ j : Fin n, (Polynomial.X - Polynomial.C (b j))) = 0 := by
        rw [← hpoly, Polynomial.eval_prod]
        exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp)
      rw [Polynomial.eval_prod, Finset.prod_eq_zero_iff] at h0
      rcases h0 with ⟨j, _, hj⟩
      exact ⟨j, sub_eq_zero.mp (by simpa using hj)⟩
    have hba : ∀ i : Fin n, ∃ k : Fin n, b i = a k := by
      intro i
      have h0 : Polynomial.eval (b i) (∏ k : Fin n, (Polynomial.X - Polynomial.C (a k))) = 0 := by
        rw [hpoly, Polynomial.eval_prod]
        exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp)
      rw [Polynomial.eval_prod, Finset.prod_eq_zero_iff] at h0
      rcases h0 with ⟨k, _, hk⟩
      exact ⟨k, sub_eq_zero.mp (by simpa using hk)⟩
    exact eq_of_strictAnti_of_range_eq a b ha hb hab hba
