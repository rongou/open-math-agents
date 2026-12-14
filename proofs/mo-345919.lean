import OMAStatements.S_mo_345919
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_345919.main := by
  intro k A _ _ _ L x y hmono h1 hfin hmul hval hx2 hx1 hy3 hy2
  have hfd : ∀ n, 1 ≤ n → FiniteDimensional k (L n) := fun n hn =>
    Module.finite_of_finrank_pos (by rw [hfin n hn]; omega)
  -- L 1 = span {1}
  have hL1 : L 1 = Submodule.span k {(1 : A)} := by
    have := hfd 1 le_rfl
    symm
    apply Submodule.eq_of_le_of_finrank_eq
    · rw [Submodule.span_le]; simpa using h1
    · rw [hfin 1 le_rfl, finrank_span_singleton]
      intro h0
      exact hx1 (by rw [show x = x * 1 by simp, h0, mul_zero]; exact zero_mem _)
  -- monomials of exact order
  have hxpow : ∀ a, 1 ≤ a → x ^ a ∈ L (2 * a) ∧ x ^ a ∉ L (2 * a - 1) := by
    intro a ha
    induction a, ha using Nat.le_induction with
    | base => simpa using ⟨hx2, hx1⟩
    | succ a ha ih =>
      refine ⟨?_, ?_⟩
      · rw [pow_succ, show 2 * (a + 1) = 2 * a + 2 by ring]
        exact hmul _ _ _ _ ih.1 hx2
      · rw [pow_succ, show 2 * (a + 1) - 1 = 2 * a + 2 - 1 by omega]
        exact hval _ _ _ _ (by omega) le_rfl ih.1 ih.2 hx2 hx1
  have hz : ∀ n, 2 ≤ n → ∃ z ∈ Algebra.adjoin k {x, y}, z ∈ L n ∧ z ∉ L (n - 1) := by
    intro n hn
    have hxa : x ∈ Algebra.adjoin k {x, y} := Algebra.subset_adjoin (by simp)
    have hya : y ∈ Algebra.adjoin k {x, y} := Algebra.subset_adjoin (by simp)
    obtain ⟨a, rfl | rfl⟩ := Nat.even_or_odd' n
    · exact ⟨x ^ a, Subalgebra.pow_mem _ hxa _, hxpow a (by omega)⟩
    · rcases Nat.eq_or_lt_of_le (show 1 ≤ a by omega) with rfl | ha
      · exact ⟨y, hya, by simpa using ⟨hy3, hy2⟩⟩
      · obtain ⟨b, rfl⟩ : ∃ b, a = b + 1 := ⟨a - 1, by omega⟩
        refine ⟨x ^ b * y, Subalgebra.mul_mem _ (Subalgebra.pow_mem _ hxa _) hya, ?_, ?_⟩
        · rw [show 2 * (b + 1) + 1 = 2 * b + 3 by ring]
          exact hmul _ _ _ _ (hxpow b (by omega)).1 hy3
        · rw [show 2 * (b + 1) + 1 - 1 = 2 * b + 3 - 1 by omega]
          exact hval _ _ _ _ (by omega) (by norm_num) (hxpow b (by omega)).1
            (hxpow b (by omega)).2 hy3 hy2
  have hle : ∀ n, L n ≤ Subalgebra.toSubmodule (Algebra.adjoin k {x, y}) := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      rcases Nat.lt_or_ge n 2 with hn | hn
      · have : L n ≤ L 1 := hmono (by omega)
        refine this.trans ?_
        rw [hL1, Submodule.span_le]
        simp only [Set.singleton_subset_iff, SetLike.mem_coe, Subalgebra.mem_toSubmodule]
        exact (Algebra.adjoin k {x, y}).one_mem
      · obtain ⟨z, hza, hzn, hzn1⟩ := hz n hn
        have := hfd n (by omega)
        have := hfd (n - 1) (by omega)
        have hsup : L (n - 1) ⊔ Submodule.span k {z} = L n := by
          apply Submodule.eq_of_le_of_finrank_le
          · exact sup_le (hmono (by omega)) (by rw [Submodule.span_le]; simpa using hzn)
          · have hlt : L (n - 1) < L (n - 1) ⊔ Submodule.span k {z} :=
              lt_of_le_of_ne le_sup_left (fun h => hzn1 (h ▸ Submodule.mem_sup_right
                (Submodule.mem_span_singleton_self z)))
            have hle' : L (n - 1) ⊔ Submodule.span k {z} ≤ L n :=
              sup_le (hmono (by omega)) (by rw [Submodule.span_le]; simpa using hzn)
            have : FiniteDimensional k ↥(L (n - 1) ⊔ Submodule.span k {z}) :=
              Submodule.finiteDimensional_of_le hle'
            have := Submodule.finrank_lt_finrank_of_lt hlt
            rw [hfin (n - 1) (by omega)] at this
            rw [hfin n (by omega)]
            omega
        rw [← hsup]
        exact sup_le (ih _ (by omega)) (by rw [Submodule.span_le]; simpa using hza)
  apply le_antisymm (iSup_le hle)
  -- adjoin ≤ ⨆ L n
  have hdir : Directed (· ≤ ·) L := hmono.directed_le
  intro w hw
  simp only [Subalgebra.mem_toSubmodule] at hw
  induction hw using Algebra.adjoin_induction with
  | mem a ha =>
    rcases ha with rfl | h
    · exact Submodule.mem_iSup_of_mem 2 hx2
    · rw [Set.mem_singleton_iff] at h
      subst h
      exact Submodule.mem_iSup_of_mem 3 hy3
  | algebraMap r =>
    apply Submodule.mem_iSup_of_mem 1
    rw [Algebra.algebraMap_eq_smul_one]
    exact Submodule.smul_mem _ r h1
  | add a b _ _ ha hb => exact Submodule.add_mem _ ha hb
  | mul a b _ _ ha hb =>
    rw [Submodule.mem_iSup_of_directed L hdir] at ha hb ⊢
    obtain ⟨m, hm⟩ := ha
    obtain ⟨n, hn⟩ := hb
    exact ⟨m + n, hmul _ _ _ _ hm hn⟩
