import OMAStatements.S_mo_476233
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

open scoped BigOperators InnerProductSpace Topology
open Filter

namespace OMA.S_mo_476233

private lemma density_copies
    (H : Type) [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (n : ℕ) (V : Fin (n + 1) → H →ₗᵢ[ℂ] H) (ξ : H)
    (obs : Set (H →L[ℂ] H)) (p : Fin (n + 1) → ℝ)
    (hξ : ‖ξ‖ = 1)
    (horth : ∀ i j, i ≠ j → ∀ x y : H, ⟪V i x, V j y⟫_ℂ = 0)
    (hcomm : ∀ i A, A ∈ obs → ∀ x : H, A (V i x) = V i (A x))
    (hp : ∀ i, 0 ≤ p i) (hpsum : (∑ i, p i) = 1) :
    let v := fun i => V i ξ
    let D := finiteDensity v p
    Orthonormal ℂ v ∧
      (∀ i, D (v i) = (p i : ℂ) • v i) ∧
      (∀ x : H, (∀ i, ⟪v i, x⟫_ℂ = 0) → D x = 0) ∧
      (∀ x : H, 0 ≤ (⟪x, D x⟫_ℂ).re) ∧
      (∀ A, A ∈ obs → (∑ i, (p i : ℂ) * ⟪v i, A (v i)⟫_ℂ) = ⟪ξ, A ξ⟫_ℂ) := by
  dsimp only
  let v := fun i => V i ξ
  let D := finiteDensity v p
  have hv : Orthonormal ℂ v := by
    apply orthonormal_iff_ite.mpr
    intro i j
    by_cases hij : i = j
    · subst j
      simp [v, inner_self_eq_norm_sq_to_K, hξ]
    · simp [v, hij, horth i j hij]
  change Orthonormal ℂ v ∧
    (∀ i, D (v i) = (p i : ℂ) • v i) ∧
    (∀ x : H, (∀ i, ⟪v i, x⟫_ℂ = 0) → D x = 0) ∧
    (∀ x : H, 0 ≤ (⟪x, D x⟫_ℂ).re) ∧
    (∀ A, A ∈ obs → (∑ i, (p i : ℂ) * ⟪v i, A (v i)⟫_ℂ) = ⟪ξ, A ξ⟫_ℂ)
  refine ⟨hv, ?_, ?_, ?_, ?_⟩
  · intro i
    simp only [D, finiteDensity, _root_.sum_apply,
      _root_.smul_apply, InnerProductSpace.rankOne_apply, orthonormal_iff_ite.mp hv]
    rw [Finset.sum_eq_single i]
    · simp
    · intro j _ hj
      simp [hj]
    · simp
  · intro x hx
    simp [D, finiteDensity, hx]
  · intro x
    simp only [D, finiteDensity, _root_.sum_apply, _root_.smul_apply,
      InnerProductSpace.rankOne_apply, inner_sum, inner_smul_right, Complex.re_sum]
    apply Finset.sum_nonneg
    intro i _
    rw [← inner_conj_symm (𝕜 := ℂ) x (v i), Complex.mul_conj, ← Complex.ofReal_mul,
      Complex.ofReal_re]
    exact mul_nonneg (hp i) (Complex.normSq_nonneg _)
  · intro A hA
    have hexpect (i : Fin (n + 1)) : ⟪v i, A (v i)⟫_ℂ = ⟪ξ, A ξ⟫_ℂ := by
      dsimp [v]
      rw [hcomm i A hA ξ, LinearIsometry.inner_map_map]
    simp_rw [hexpect]
    rw [← Finset.sum_mul, ← Complex.ofReal_sum, hpsum, Complex.ofReal_one, one_mul]

private lemma uniform_entropy (n : ℕ) :
    (∑ _ : Fin (n + 1), Real.negMulLog (1 / (n + 1 : ℝ))) = Real.log (n + 1 : ℝ) := by
  let d : ℝ := n + 1
  have hd : d ≠ 0 := by dsimp [d]; positivity
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
    Nat.cast_add, Nat.cast_one, Real.negMulLog_def, one_div, Real.log_inv, neg_mul_neg]
  change d * (d⁻¹ * Real.log d) = Real.log d
  rw [← mul_assoc, mul_inv_cancel₀ hd, one_mul]

private lemma mass_pos (k : ℕ) : 0 < blockMass k := by
  unfold blockMass
  apply sub_pos.mpr
  apply one_div_lt_one_div_of_lt
  · positivity
  · linarith

private lemma mass_le_one (k : ℕ) : blockMass k ≤ 1 := by
  unfold blockMass
  have h : 1 / ((k : ℝ) + 1) ≤ 1 := by
    apply (div_le_iff₀ (by positivity)).mpr
    linarith [Nat.cast_nonneg (α := ℝ) k]
  exact (sub_le_self _ (by positivity)).trans h

private lemma mass_telescopes (m : ℕ) :
    ∑ k ∈ Finset.range m, blockMass k = 1 - 1 / ((m : ℝ) + 1) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_range_succ, ih, blockMass, Nat.cast_succ]
    ring_nf

private lemma mass_hasSum : HasSum blockMass (1 : ℝ) := by
  apply (hasSum_iff_tendsto_nat_of_nonneg (fun k => (mass_pos k).le) 1).mpr
  have h := (tendsto_const_div_atTop_nhds_zero_nat (1 : ℝ)).comp (tendsto_add_atTop_nat 1)
  simpa [mass_telescopes, Nat.cast_add] using tendsto_const_nhds.sub h

private lemma weight_nonneg (x : Flag) : 0 ≤ flagWeight x :=
  div_nonneg (mass_pos x.1).le (by positivity)

private lemma weight_le_one (x : Flag) : flagWeight x ≤ 1 := by
  unfold flagWeight
  have hb : 1 ≤ (2 : ℝ) ^ (x.1 + 1) := one_le_pow₀ (by norm_num)
  exact (div_le_iff₀ (by positivity)).mpr (by simpa using (mass_le_one x.1).trans hb)

private lemma weight_block (k : ℕ) :
    (∑' i : Fin (2 ^ (k + 1)), flagWeight ⟨k, i⟩) = blockMass k := by
  rw [tsum_fintype]
  simp [flagWeight, Finset.sum_const, nsmul_eq_mul]
  field_simp

private lemma flags_total : HasSum flagWeight (1 : ℝ) := by
  have hs : Summable flagWeight := (summable_sigma_of_nonneg weight_nonneg).mpr
    ⟨fun _ => (hasSum_fintype _).summable, by simpa only [weight_block] using mass_hasSum.summable⟩
  have htsum : ∑' x, flagWeight x = ∑' k, blockMass k := by
    rw [hs.tsum_sigma', tsum_congr weight_block]
    exact fun _ => (hasSum_fintype _).summable
  rw [mass_hasSum.tsum_eq] at htsum
  simpa only [htsum] using hs.hasSum

private lemma log_block_lower (k : ℕ) :
    Real.log 2 / ((k : ℝ) + 2) ≤
      ∑' i : Fin (2 ^ (k + 1)), Real.negMulLog (flagWeight ⟨k, i⟩) := by
  let a := blockMass k
  let d := (2 : ℝ) ^ (k + 1)
  have ha : 0 < a := mass_pos k
  have hd : 0 < d := by dsimp [d]; positivity
  rw [tsum_fintype]
  simp only [flagWeight, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat]
  change Real.log 2 / ((k : ℝ) + 2) ≤ d * Real.negMulLog (a / d)
  have hblock : d * Real.negMulLog (a / d) = Real.negMulLog a + a * Real.log d := by
    simp only [Real.negMulLog_def, Real.log_div ha.ne' hd.ne']
    field_simp
    ring
  have hterm : a * Real.log d = Real.log 2 / ((k : ℝ) + 2) := by
    rw [show d = (2 : ℝ) ^ (k + 1) from rfl, Real.log_pow, Nat.cast_add, Nat.cast_one]
    dsimp [a, blockMass]
    field_simp
    ring
  rw [hblock, hterm]
  exact le_add_of_nonneg_left (Real.negMulLog_nonneg ha.le (mass_le_one k))

private lemma shifted_harmonic_diverges :
    ¬ Summable (fun k : ℕ => 1 / ((k : ℝ) + 2)) := by
  intro hs
  let f (k : ℕ) := 1 / ((k : ℝ) + 2)
  let F (n : ℕ) := ∑ k ∈ Finset.range n, f k
  have hf (k : ℕ) : 0 ≤ f k := by dsimp [f]; positivity
  have hF : Tendsto F atTop (𝓝 (∑' k, f k)) :=
    (hasSum_iff_tendsto_nat_of_nonneg hf _).mp hs.hasSum
  have hadd : Tendsto (fun n : ℕ => n + n) atTop atTop :=
    tendsto_atTop_mono (fun n => Nat.le_add_right n n) tendsto_id
  have hlim : Tendsto (fun n : ℕ => F (n + n) - F n) atTop (𝓝 (0 : ℝ)) := by
    simpa only [sub_self, Function.comp_apply] using (hF.comp hadd).sub hF
  have hlarge : ∀ᶠ n : ℕ in atTop, (1/3 : ℝ) ≤ F (n + n) - F n := by
    filter_upwards [eventually_ge_atTop (1 : ℕ)] with n hn
    have hpos : (0 : ℝ) < n := by exact_mod_cast (show 0 < n from Nat.zero_lt_one.trans_le hn)
    have hbound (k : ℕ) (hk : k ∈ Finset.range n) : 1 / (3 * (n : ℝ)) ≤ f (n + k) := by
      have hkn : (k : ℝ) + 1 ≤ (n : ℝ) := by
        exact_mod_cast (Nat.succ_le_of_lt (Finset.mem_range.mp hk))
      have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
      unfold f
      rw [Nat.cast_add]
      apply one_div_le_one_div_of_le (by positivity)
      linarith
    dsimp only [F]
    rw [Finset.sum_range_add, add_sub_cancel_left]
    calc
      (1/3 : ℝ) = ∑ _ ∈ Finset.range n, 1 / (3 * (n : ℝ)) := by
        simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
        field_simp
      _ ≤ _ := Finset.sum_le_sum (fun k hk => by simpa [add_comm n k] using hbound k hk)
  have hbad : (1 / 3 : ℝ) ≤ 0 := ge_of_tendsto hlim hlarge
  norm_num at hbad

private lemma flags_infinite_entropy :
    ¬ Summable (fun x : Flag => Real.negMulLog (flagWeight x)) := by
  intro h
  have hblocks := ((summable_sigma_of_nonneg
    (fun x => Real.negMulLog_nonneg (weight_nonneg x) (weight_le_one x))).mp h).2
  have hc : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hdiv : Summable (fun k : ℕ => Real.log 2 / ((k : ℝ) + 2)) :=
    Summable.of_nonneg_of_le (fun k => div_nonneg hc.le (by positivity)) log_block_lower hblocks
  have hunit : Summable (fun k : ℕ => 1 / ((k : ℝ) + 2)) := by
    have heq : (fun k : ℕ => (Real.log 2)⁻¹ * (Real.log 2 / ((k : ℝ) + 2))) =
        (fun k : ℕ => 1 / ((k : ℝ) + 2)) := by
      funext k
      field_simp
    have hh := hdiv.mul_left (Real.log 2)⁻¹
    rw [heq] at hh
    exact hh
  exact shifted_harmonic_diverges hunit

end OMA.S_mo_476233

theorem OMA.solution : type_of% @OMA.S_mo_476233.main :=
  ⟨OMA.S_mo_476233.density_copies, OMA.S_mo_476233.uniform_entropy,
    OMA.S_mo_476233.weight_nonneg, OMA.S_mo_476233.flags_total, OMA.S_mo_476233.flags_infinite_entropy⟩
