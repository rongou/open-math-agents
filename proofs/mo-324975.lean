import OMAStatements.S_mo_324975

open OMA.S_mo_324975

namespace OMA.P_mo_324975

open Finset ComplexConjugate

lemma mem_tabs {w d : ℕ} {h : Fin w → ℕ} {T : Filling w d} : T ∈ tabs d h ↔ Valid h T := by
  unfold tabs; simp

lemma below_mono {d : ℕ} {S S' : Finset (Fin d)} (hS : S ⊆ S') (k : ℕ) :
    below S k ≤ below S' k :=
  card_le_card (filter_subset_filter _ hS)

lemma norm_prod_sub_one_le {ι : Type*} (s : Finset ι) (f : ι → ℂ) (hf : ∀ k, ‖f k‖ = 1) :
    ‖(∏ k ∈ s, f k) - 1‖ ≤ ∑ k ∈ s, ‖f k - 1‖ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [prod_insert ha, sum_insert ha]
    have h1 : f a * ∏ k ∈ s, f k - 1 = f a * ((∏ k ∈ s, f k) - 1) + (f a - 1) := by ring
    rw [h1]
    calc ‖f a * ((∏ k ∈ s, f k) - 1) + (f a - 1)‖
        ≤ ‖f a * ((∏ k ∈ s, f k) - 1)‖ + ‖f a - 1‖ := norm_add_le _ _
      _ = ‖(∏ k ∈ s, f k) - 1‖ + ‖f a - 1‖ := by rw [norm_mul, hf, one_mul]
      _ ≤ _ := by linarith

lemma norm_weight {w d : ℕ} (t : Fin d → ℂ) (ht : ∀ i, ‖t i‖ = 1) (T : Filling w d) :
    ‖weight t T‖ = 1 := by
  unfold weight
  rw [norm_prod]
  refine prod_eq_one (fun c _ => ?_)
  rw [norm_prod]
  exact prod_eq_one (fun x _ => ht x)

lemma re_eq_of_norm_one (z : ℂ) (hz : ‖z‖ = 1) : z.re = 1 - ‖z - 1‖ ^ 2 / 2 := by
  have h1 := Complex.normSq_sub z 1
  rw [Complex.normSq_eq_norm_sq, Complex.normSq_eq_norm_sq, hz] at h1
  simp at h1
  linarith

lemma par (a b : ℂ) (ha : ‖a‖ = 1) (hb : ‖b‖ = 1) : ‖a + b‖ ^ 2 = 4 - ‖a - b‖ ^ 2 := by
  have h1 := Complex.normSq_add a b
  have h2 := Complex.normSq_sub a b
  simp only [Complex.normSq_eq_norm_sq, ha, hb] at h1 h2
  linarith

lemma part1 {w d : ℕ} (h : Fin w → ℕ) (t : Fin d → ℂ) (ht : ∀ i, ‖t i‖ = 1) :
    ‖schur h t‖ ≤ ((tabs d h).card : ℝ) := by
  unfold schur
  calc ‖∑ T ∈ tabs d h, weight t T‖ ≤ ∑ T ∈ tabs d h, ‖weight t T‖ := norm_sum_le _ _
    _ = (tabs d h).card := by simp [norm_weight t ht]

lemma part2 {w d : ℕ} (h : Fin w → ℕ) (t : Fin d → ℂ) (ht : ∀ i, ‖t i‖ = 1) (u : ℝ)
    (hu : 0 ≤ u) (hlt : ∀ i j, ‖t i - t j‖ < u) :
    ((tabs d h).card : ℝ) * (1 - ((∑ c, (h c : ℝ)) * u) ^ 2 / 2) ≤ ‖schur h t‖ := by
  classical
  set n : ℝ := ∑ c, (h c : ℝ) with hn
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · have hw : ∀ T : Filling w 0, weight t T = 1 := by
      intro T
      unfold weight
      exact prod_eq_one (fun c _ => by rw [Finset.eq_empty_of_isEmpty (T c)]; simp)
    have hs : schur h t = ((tabs 0 h).card : ℂ) := by
      unfold schur; simp [hw]
    rw [hs, Complex.norm_natCast]
    have : 0 ≤ (n * u) ^ 2 / 2 := by positivity
    have : (0:ℝ) ≤ (tabs 0 h).card := Nat.cast_nonneg _
    nlinarith
  obtain ⟨t0, ht0, s, hs, hs1, hsu⟩ : ∃ t0 : ℂ, ‖t0‖ = 1 ∧ ∃ s : Fin d → ℂ,
      (∀ x, t x = t0 * s x) ∧ (∀ x, ‖s x‖ = 1) ∧ ∀ x, ‖s x - 1‖ < u := by
    have h0 : t ⟨0, hd⟩ * conj (t ⟨0, hd⟩) = 1 := by
      rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, ht]; simp
    refine ⟨t ⟨0, hd⟩, ht _, fun x => t x * conj (t ⟨0, hd⟩), fun x => ?_, fun x => ?_,
      fun x => ?_⟩
    · linear_combination (-(t x)) * h0
    · simp only []
      rw [norm_mul, Complex.norm_conj, ht, ht, one_mul]
    · have e : t x * conj (t ⟨0, hd⟩) - 1 = (t x - t ⟨0, hd⟩) * conj (t ⟨0, hd⟩) := by
        linear_combination h0
      simp only []
      rw [e, norm_mul, Complex.norm_conj, ht, mul_one]
      exact hlt _ _
  have key : ∀ T ∈ tabs d h, weight t T = t0 ^ (∑ c, h c) * ∏ c, ∏ x ∈ T c, s x := by
    intro T hT
    have hv : Valid h T := mem_tabs.mp hT
    unfold weight
    calc ∏ c, ∏ x ∈ T c, t x = ∏ c, (t0 ^ (T c).card * ∏ x ∈ T c, s x) := by
          refine prod_congr rfl (fun c _ => ?_)
          rw [← prod_const, ← prod_mul_distrib]
          exact prod_congr rfl (fun x _ => hs x)
      _ = _ := by
          rw [prod_mul_distrib, prod_pow_eq_pow_sum]
          simp only [hv.1]
  have bound : ∀ T ∈ tabs d h, 1 - (n * u) ^ 2 / 2 ≤ (∏ c, ∏ x ∈ T c, s x).re := by
    intro T hT
    have hv : Valid h T := mem_tabs.mp hT
    have hP1 : ∀ c, ‖∏ x ∈ T c, s x‖ = 1 := fun c => by
      rw [norm_prod]; exact prod_eq_one (fun x _ => hs1 x)
    have hP : ‖∏ c, ∏ x ∈ T c, s x‖ = 1 := by
      rw [norm_prod]; exact prod_eq_one (fun c _ => hP1 c)
    have hd1 : ‖(∏ c, ∏ x ∈ T c, s x) - 1‖ ≤ n * u := by
      calc _ ≤ ∑ c, ‖(∏ x ∈ T c, s x) - 1‖ := norm_prod_sub_one_le _ _ hP1
        _ ≤ ∑ c, ∑ x ∈ T c, ‖s x - 1‖ :=
            sum_le_sum (fun c _ => norm_prod_sub_one_le _ _ hs1)
        _ ≤ ∑ c, ∑ x ∈ T c, u :=
            sum_le_sum (fun c _ => sum_le_sum (fun x _ => (hsu x).le))
        _ = n * u := by simp [sum_const, nsmul_eq_mul, hv.1, hn, sum_mul]
    rw [re_eq_of_norm_one _ hP]
    have h0 := norm_nonneg ((∏ c, ∏ x ∈ T c, s x) - 1)
    nlinarith [mul_le_mul hd1 hd1 h0 (le_trans h0 hd1)]
  have hsum : schur h t = t0 ^ (∑ c, h c) * ∑ T ∈ tabs d h, ∏ c, ∏ x ∈ T c, s x := by
    unfold schur
    rw [mul_sum]
    exact sum_congr rfl key
  rw [hsum, norm_mul, norm_pow, ht0, one_pow, one_mul]
  calc ((tabs d h).card : ℝ) * (1 - (n * u) ^ 2 / 2)
        = ∑ T ∈ tabs d h, (1 - (n * u) ^ 2 / 2) := by rw [sum_const, nsmul_eq_mul]
    _ ≤ ∑ T ∈ tabs d h, (∏ c, ∏ x ∈ T c, s x).re := sum_le_sum bound
    _ = (∑ T ∈ tabs d h, ∏ c, ∏ x ∈ T c, s x).re := (Complex.re_sum _ _).symm
    _ ≤ _ := Complex.re_le_norm _

lemma part3 {w d : ℕ} (h : Fin w → ℕ) (hh : Antitone h) (t : Fin d → ℂ)
    (ht : ∀ i, ‖t i‖ = 1) (u : ℝ) (hu : 0 ≤ u) (hle : ∀ c, h c ≤ d) (c0 : Fin w)
    (hc0 : 0 < h c0) (hc0' : h c0 < d) (i j : Fin d) (hij : i < j) (hu' : u < ‖t i - t j‖) :
    ‖schur h t‖ ≤ ((tabs d h).card : ℝ) - 2 + Real.sqrt (4 - u ^ 2) := by
  classical
  obtain ⟨m, hm, hm0, hmd⟩ : ∃ m, h c0 = m ∧ 0 < m ∧ m < d := ⟨h c0, rfl, hc0, hc0'⟩
  obtain ⟨cs, hcs, hcs'⟩ : ∃ cs, h cs = m ∧ ∀ e, h e = m → e ≤ cs := by
    have hne : (univ.filter (fun c => h c = m)).Nonempty := ⟨c0, by simp [hm]⟩
    refine ⟨(univ.filter (fun c => h c = m)).max' hne, ?_, ?_⟩
    · have := (univ.filter (fun c => h c = m)).max'_mem hne
      simpa using this
    · intro e he
      exact le_max' _ _ (by simp [he])
  obtain ⟨τ, hτi, hτj⟩ : ∃ τ : Equiv.Perm (Fin d), (τ i).val = m - 1 ∧ (τ j).val = m := by
    let p : Fin d := ⟨m - 1, by omega⟩
    let q : Fin d := ⟨m, hmd⟩
    let τ1 := Equiv.swap i p
    have h1 : τ1 i = p := Equiv.swap_apply_left _ _
    have h2 : τ1 j ≠ p := by
      intro hh2
      exact (ne_of_lt hij) (τ1.injective (hh2.trans h1.symm)).symm
    have hpq : p ≠ q := by
      intro hpq; rw [Fin.ext_iff] at hpq; simp [p, q] at hpq; omega
    refine ⟨(Equiv.swap (τ1 j) q) * τ1, ?_, ?_⟩
    · rw [Equiv.Perm.mul_apply, h1, Equiv.swap_apply_of_ne_of_ne (Ne.symm h2) hpq]
    · rw [Equiv.Perm.mul_apply, Equiv.swap_apply_left]
  let A : ℕ → Finset (Fin d) := fun k => univ.filter (fun x => (τ x).val < k)
  have hA : ∀ k x, x ∈ A k ↔ (τ x).val < k := by intro k x; simp [A]
  have hAcard : ∀ k, k ≤ d → (A k).card = k := by
    intro k hk
    have e : (A k).card = (univ.filter (fun y : Fin d => y.val < k)).card :=
      Finset.card_equiv τ (fun x => by simp [A])
    rw [e, Fin.card_filter_val_lt]
    omega
  have hsub : ∀ a b, a ≤ b → A a ⊆ A b := by
    intro a b hab x hx
    rw [hA] at hx ⊢
    omega
  have hi : i ∈ A m := by rw [hA, hτi]; omega
  have hj : j ∉ A m := by rw [hA, hτj]; omega
  let A' : Finset (Fin d) := insert j ((A m).erase i)
  have hj' : j ∉ (A m).erase i := fun hx => hj (mem_of_mem_erase hx)
  have hA'card : A'.card = m := by
    simp only [A']
    rw [card_insert_of_notMem hj', card_erase_of_mem hi, hAcard m hmd.le]
    omega
  have hbelow : ∀ k, below A' k ≤ below (A m) k := by
    intro k
    unfold below
    refine card_le_card_of_injOn (Equiv.swap i j) ?_ (Equiv.swap i j).injective.injOn
    intro x hx
    simp only [coe_filter, Set.mem_setOf_eq] at hx ⊢
    obtain ⟨hx1, hx2⟩ := hx
    simp only [A', mem_insert, mem_erase] at hx1
    by_cases hxj : x = j
    · rw [hxj, Equiv.swap_apply_right]
      refine ⟨hi, ?_⟩
      rw [hxj] at hx2
      exact lt_trans (Fin.lt_def.mp hij) hx2
    · rcases hx1 with hx1 | ⟨hxi, hx1⟩
      · exact absurd hx1 hxj
      · rw [Equiv.swap_apply_of_ne_of_ne hxi hxj]
        exact ⟨hx1, hx2⟩
  let T : Filling w d := fun c => A (h c)
  let T' : Filling w d := Function.update T cs A'
  have vT : Valid h T := by
    refine ⟨fun c => hAcard _ (hle c), fun c e hce k => ?_⟩
    exact below_mono (hsub _ _ (hh hce.le)) k
  have vT' : Valid h T' := by
    refine ⟨fun c => ?_, fun c e hce k => ?_⟩
    · by_cases hc : c = cs
      · rw [hc]
        simp only [T', Function.update_self]
        rw [hA'card, hcs]
      · simp only [T', Function.update_of_ne hc, T]
        exact hAcard _ (hle c)
    · by_cases hc : c = cs
      · have hce' : cs < e := hc ▸ hce
        have hne : e ≠ cs := ne_of_gt hce'
        rw [hc]
        simp only [T', Function.update_self, Function.update_of_ne hne, T]
        have he : h e < m := by
          have h1 : h e ≤ m := hcs ▸ hh hce'.le
          have h2 : h e ≠ m := fun h2 => absurd (hcs' e h2) (not_le.mpr hce')
          omega
        apply below_mono
        intro x hx
        rw [hA] at hx
        simp only [A', mem_insert, mem_erase]
        right
        refine ⟨?_, ?_⟩
        · intro hxi
          rw [hxi, hτi] at hx
          omega
        · rw [hA]; omega
      · by_cases he : e = cs
        · have hce' : c < cs := he ▸ hce
          rw [he]
          simp only [T', Function.update_self, Function.update_of_ne hc, T]
          have h1 : m ≤ h c := hcs ▸ hh hce'.le
          rcases h1.lt_or_eq with h1 | h1
          · apply below_mono
            intro x hx
            simp only [A', mem_insert, mem_erase] at hx
            rw [hA]
            rcases hx with hx | ⟨_, hx⟩
            · rw [hx, hτj]; exact h1
            · rw [hA] at hx; omega
          · rw [← h1]; exact hbelow k
        · simp only [T', Function.update_of_ne hc, Function.update_of_ne he, T]
          exact below_mono (hsub _ _ (hh hce.le)) k
  have hTT : T ≠ T' := by
    intro heq
    have h1 := congrFun heq cs
    simp only [T', T, Function.update_self, hcs] at h1
    have h2 : i ∈ A' := h1 ▸ hi
    simp only [A', mem_insert, mem_erase] at h2
    rcases h2 with h2 | ⟨h2, _⟩
    · exact (ne_of_lt hij) h2
    · exact h2 rfl
  set R := ∏ c ∈ univ.erase cs, ∏ x ∈ A (h c), t x with hR
  set E := ∏ x ∈ (A m).erase i, t x with hE
  have wT : weight t T = t i * (E * R) := by
    unfold weight
    rw [← mul_prod_erase univ (fun c => ∏ x ∈ T c, t x) (mem_univ cs)]
    have : ∏ x ∈ T cs, t x = t i * E := by
      simp only [T, hcs]
      exact (mul_prod_erase (A m) t hi).symm
    rw [this, mul_assoc]
  have wT' : weight t T' = t j * (E * R) := by
    unfold weight
    rw [← mul_prod_erase univ (fun c => ∏ x ∈ T' c, t x) (mem_univ cs)]
    have h1 : ∏ x ∈ T' cs, t x = t j * E := by
      simp only [T', Function.update_self, A']
      rw [prod_insert hj']
    have h2 : ∏ c ∈ univ.erase cs, ∏ x ∈ T' c, t x = R := by
      refine prod_congr rfl (fun c hc => ?_)
      rw [mem_erase] at hc
      simp only [T', Function.update_of_ne hc.1, T]
    rw [h1, h2, mul_assoc]
  have hER : ‖E * R‖ = 1 := by
    have := norm_weight t ht T
    rw [wT, norm_mul, ht, one_mul] at this
    exact this
  have hTm : T ∈ tabs d h := mem_tabs.mpr vT
  have hT'm : T' ∈ tabs d h := mem_tabs.mpr vT'
  have hT'm2 : T' ∈ (tabs d h).erase T := mem_erase.mpr ⟨Ne.symm hTT, hT'm⟩
  have hc1 := card_erase_add_one hTm
  have hc2 := card_erase_add_one hT'm2
  have hsplit : schur h t = (weight t T + weight t T') +
      ∑ X ∈ ((tabs d h).erase T).erase T', weight t X := by
    unfold schur
    rw [← add_sum_erase _ _ hTm, ← add_sum_erase _ _ hT'm2, add_assoc]
  have hrest : ‖∑ X ∈ ((tabs d h).erase T).erase T', weight t X‖
      ≤ (((tabs d h).erase T).erase T').card := by
    calc _ ≤ ∑ X ∈ ((tabs d h).erase T).erase T', ‖weight t X‖ := norm_sum_le _ _
      _ = _ := by simp [norm_weight t ht]
  have hpair : ‖weight t T + weight t T'‖ ≤ Real.sqrt (4 - u ^ 2) := by
    rw [wT, wT', ← add_mul, norm_mul, hER, mul_one]
    have hp := par (t i) (t j) (ht i) (ht j)
    rw [← Real.sqrt_sq (norm_nonneg (t i + t j)), hp]
    apply Real.sqrt_le_sqrt
    have := norm_nonneg (t i - t j)
    nlinarith
  have hcard : ((((tabs d h).erase T).erase T').card : ℝ) = ((tabs d h).card : ℝ) - 2 := by
    have : (((tabs d h).erase T).erase T').card + 2 = (tabs d h).card := by omega
    rw [← this]; push_cast; ring
  rw [hsplit]
  calc _ ≤ ‖weight t T + weight t T'‖ + ‖∑ X ∈ ((tabs d h).erase T).erase T', weight t X‖ :=
        norm_add_le _ _
    _ ≤ Real.sqrt (4 - u ^ 2) + ((tabs d h).card - 2) := by
        rw [← hcard]; exact add_le_add hpair hrest
    _ = _ := by ring

end OMA.P_mo_324975

theorem OMA.solution : type_of% @OMA.S_mo_324975.main := by
  intro w d h hh t ht u hu D n
  refine ⟨OMA.P_mo_324975.part1 h t ht, fun hlt => OMA.P_mo_324975.part2 h t ht u hu hlt,
    fun hle hc hij => ?_⟩
  obtain ⟨c0, hc0, hc0'⟩ := hc
  obtain ⟨i, j, hij⟩ := hij
  rcases lt_trichotomy i j with h1 | h1 | h1
  · exact OMA.P_mo_324975.part3 h hh t ht u hu hle c0 hc0 hc0' i j h1 hij
  · subst h1
    simp at hij
    linarith
  · exact OMA.P_mo_324975.part3 h hh t ht u hu hle c0 hc0 hc0' j i h1 (by rwa [norm_sub_rev])
