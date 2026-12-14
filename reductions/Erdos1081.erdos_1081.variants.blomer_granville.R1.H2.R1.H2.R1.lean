import OMAReductions.R_Erdos1081_erdos_1081_variants_blomer_granville_R1_H2_R1

-- Credit: @FransDevelopment
/-!
Write D for the product of the two cores and W for 2^(omega(n)/3).
The cost W²/D pays for values with W ≥ √D, using only local admissibility.
The cost √D/W pays for the others, with multiplicity allowed. The two
moments are averaged over core pairs to avoid a uniformity assumption
for individual quadratic characters.
-/

namespace OMA.R_Erdos1081_erdos_1081_variants_blomer_granville_R1_H2_R1_H2_R1
open Finset Filter
open scoped Classical

private lemma split_prime (a b c d p : ℕ) (hp : p.Prime)
    (h : p ∣ a^2 * b^3 + c^2 * d^3) (h2 : ¬ p^2 ∣ a^2 * b^3 + c^2 * d^3) :
    ∃ z : ZMod p, z^2 = -((b*d : ℕ) : ZMod p) := by
  let _ : Fact p.Prime := ⟨hp⟩
  have he := (ZMod.natCast_eq_zero_iff _ p).mpr h
  push_cast at he ⊢
  by_cases hb : (b : ZMod p) = 0
  · exact ⟨0, by simp [hb]⟩
  by_cases hd : (d : ZMod p) = 0
  · exact ⟨0, by simp [hd]⟩
  by_cases hc : (c : ZMod p) = 0
  · have ha : (a : ZMod p) = 0 := by
      by_contra hne
      have hab : (a : ZMod p)^2 * (b : ZMod p)^3 = 0 := by simpa [hc] using he
      exact mul_ne_zero (pow_ne_zero _ hne) (pow_ne_zero _ hb) hab
    have ha' := (ZMod.natCast_eq_zero_iff a p).mp ha
    have hc' := (ZMod.natCast_eq_zero_iff c p).mp hc
    exact (h2 (dvd_add (dvd_mul_of_dvd_left (pow_dvd_pow_of_dvd ha' 2) _)
      (dvd_mul_of_dvd_left (pow_dvd_pow_of_dvd hc' 2) _))).elim
  refine ⟨(a : ZMod p) * (b : ZMod p)^2 / ((c : ZMod p) * (d : ZMod p)), ?_⟩
  field_simp
  linear_combination he

private lemma balance {D w : ℝ} (hD : 0 < D) (hw : 0 < w) :
    1 ≤ w^2 / D + Real.sqrt D / w := by
  rcases le_total w (Real.sqrt D) with h | h
  · exact le_add_of_nonneg_of_le (by positivity) ((one_le_div hw).mpr h)
  · refine le_add_of_le_of_nonneg ((one_le_div hD).mpr ?_) (by positivity)
    simpa [Real.sq_sqrt hD.le] using pow_le_pow_left₀ (Real.sqrt_nonneg D) h 2

/-- Distinct represented values on the left, arbitrary collisions on the right. -/
private lemma count_form (U S : Finset ℕ) (R : Finset (ℕ × ℕ)) (f : ℕ × ℕ → ℕ)
    (him : R.image f = U) (hs : U ⊆ S)
    (D : ℝ) (hD : 0 < D) (W : ℕ → ℝ) (hw : ∀ n, 0 < W n) :
    (U.card : ℝ) ≤ (∑ n ∈ S, W n ^ 2 / D) + ∑ u ∈ R, Real.sqrt D / W (f u) := by
  calc
    _ = ∑ _n ∈ U, (1 : ℝ) := by simp
    _ ≤ ∑ n ∈ U, (W n ^ 2 / D + Real.sqrt D / W n) :=
      sum_le_sum fun n _ => balance hD (hw n)
    _ ≤ _ := by
      rw [sum_add_distrib]
      apply add_le_add
      · exact sum_le_sum_of_subset_of_nonneg hs (fun _ _ _ => by positivity)
      · rw [← him]
        exact sum_image_le_of_nonneg (f := fun n => Real.sqrt D / W n)
          (fun n _ => div_nonneg (Real.sqrt_nonneg _) (hw n).le)

/-- Positive moment over the locally admissible values. -/
def H1 : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ᶠ x : ℝ in atTop,
    let T := Icc 1 (Nat.floor (Real.log x ^ 2))
    let W := fun n : ℕ => ((2 : ℝ) ^ ((1 : ℝ)/3)) ^ n.primeFactors.card
    (∑ v ∈ (T ×ˢ T).filter (fun v => ¬ IsSquare (v.1 * v.2)),
      ∑ n ∈ (Icc 1 (Nat.floor x)).filter (fun n =>
        ∀ p : ℕ, p.Prime → p ∣ n → ¬ p^2 ∣ n →
          ∃ z : ZMod p, z^2 = -((v.1 * v.2 : ℕ) : ZMod p)),
        W n ^ 2 / ((v.1 * v.2 : ℕ) : ℝ)) ≤
      x / Real.log x ^ Erdos1081.alpha * Real.log (Real.log x) ^ C

/-- Negative moment over lattice points, counting all representations. -/
def H2 : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ᶠ x : ℝ in atTop,
    let T := Icc 1 (Nat.floor (Real.log x ^ 2))
    let I := Icc 1 (Nat.floor x)
    let W := fun n : ℕ => ((2 : ℝ) ^ ((1 : ℝ)/3)) ^ n.primeFactors.card
    let F := fun v u : ℕ × ℕ => u.1 ^ 2 * v.1 ^ 3 + u.2 ^ 2 * v.2 ^ 3
    (∑ v ∈ (T ×ˢ T).filter (fun v => ¬ IsSquare (v.1 * v.2)),
      ∑ u ∈ (I ×ˢ I).filter (fun u => F v u ≤ Nat.floor x),
        Real.sqrt ((v.1 * v.2 : ℕ) : ℝ) / W (F v u)) ≤
      x / Real.log x ^ Erdos1081.alpha * Real.log (Real.log x) ^ C

theorem main : H1 → H2 → OMA.R_Erdos1081_erdos_1081_variants_blomer_granville_R1_H2_R1.H2 := by
  rintro ⟨A,hA,h₁⟩ ⟨B,hB,h₂⟩
  refine ⟨max A B + 1, by positivity, ?_⟩
  have hlarge : ∀ᶠ x : ℝ in atTop, 2 ≤ Real.log (Real.log x) :=
    (Real.tendsto_log_atTop.comp Real.tendsto_log_atTop).eventually (eventually_ge_atTop 2)
  filter_upwards [h₁,h₂,hlarge,eventually_ge_atTop (1 : ℝ)] with x h₁x h₂x hl hx
  let T := Icc 1 (Nat.floor (Real.log x ^ 2))
  let I := Icc 1 (Nat.floor x)
  let V := (T ×ˢ T).filter (fun v => ¬ IsSquare (v.1 * v.2))
  let F := fun v u : ℕ × ℕ => u.1 ^ 2 * v.1 ^ 3 + u.2 ^ 2 * v.2 ^ 3
  let R := fun v => (I ×ˢ I).filter (fun u => F v u ≤ Nat.floor x)
  let U := fun v => (R v).image (F v)
  let S := fun v : ℕ × ℕ => I.filter (fun n =>
    ∀ p : ℕ, p.Prime → p ∣ n → ¬ p^2 ∣ n →
      ∃ z : ZMod p, z^2 = -((v.1 * v.2 : ℕ) : ZMod p))
  let W := fun n : ℕ => ((2 : ℝ) ^ ((1 : ℝ)/3)) ^ n.primeFactors.card
  have hw (n : ℕ) : 0 < W n := by unfold W; positivity
  have hterm (u v : ℕ) (hu : 0 < u) (hv : 0 < v) : u ≤ u^2 * v^3 := by
    exact (show u ≤ u^2 by nlinarith).trans (Nat.le_mul_of_pos_right _ (by positivity))
  have hcover : {n : ℕ | 0 < n ∧ (n : ℝ) ≤ x ∧
      ∃ a b c d : ℕ, 0 < a ∧ 0 < b ∧ 0 < c ∧ 0 < d ∧
        b ≤ Nat.floor (Real.log x ^ 2) ∧ d ≤ Nat.floor (Real.log x ^ 2) ∧
        ¬ IsSquare (b*d) ∧ n = a^2 * b^3 + c^2 * d^3} ⊆ ↑(V.biUnion U) := by
    rintro n ⟨_,hn,a,b,c,d,ha,hb,hc,hd,hb',hd',hns,rfl⟩
    have he := Nat.le_floor hn
    have ha' := hterm a b ha hb
    have hc' := hterm c d hc hd
    exact mem_biUnion.mpr ⟨(b,d), mem_filter.mpr ⟨mem_product.mpr
      ⟨mem_Icc.mpr ⟨hb,hb'⟩,mem_Icc.mpr ⟨hd,hd'⟩⟩, hns⟩,
      mem_image.mpr ⟨(a,c),mem_filter.mpr ⟨mem_product.mpr
        ⟨mem_Icc.mpr ⟨ha,by omega⟩,mem_Icc.mpr ⟨hc,by omega⟩⟩,he⟩,rfl⟩⟩
  have hsub (v : ℕ × ℕ) (hv : v ∈ V) : U v ⊆ S v := by
    have hv' := mem_product.mp (mem_filter.mp hv).1
    have hb := (mem_Icc.mp hv'.1).1
    intro n hn
    obtain ⟨u,hu,rfl⟩ := mem_image.mp hn
    have hu' := mem_product.mp (mem_filter.mp hu).1
    have ha := (mem_Icc.mp hu'.1).1
    refine mem_filter.mpr ⟨mem_Icc.mpr ⟨?_,(mem_filter.mp hu).2⟩,?_⟩
    · exact ha.trans ((hterm _ _ ha hb).trans (Nat.le_add_right _ _))
    · exact fun p => split_prime u.1 v.1 u.2 v.2 p
  have hsum : (∑ v ∈ V, ((U v).card : ℝ)) ≤
      ∑ v ∈ V, ((∑ n ∈ S v, W n ^ 2 / ((v.1 * v.2 : ℕ) : ℝ)) +
        ∑ u ∈ R v, Real.sqrt ((v.1 * v.2 : ℕ) : ℝ) / W (F v u)) := by
    apply sum_le_sum
    intro v hv
    have hv' := mem_product.mp (mem_filter.mp hv).1
    have hd := Nat.mul_pos (mem_Icc.mp hv'.1).1 (mem_Icc.mp hv'.2).1
    exact count_form (U v) (S v) (R v) (F v) rfl (hsub v hv) _ (by exact_mod_cast hd) W hw
  rw [sum_add_distrib] at hsum
  have hn := Set.ncard_le_ncard hcover (V.biUnion U).finite_toSet
  rw [Set.ncard_coe_finset] at hn
  have hc : ((V.biUnion U).card : ℝ) ≤ ∑ v ∈ V, ((U v).card : ℝ) := by
    exact_mod_cast (card_biUnion_le : (V.biUnion U).card ≤ ∑ v ∈ V, (U v).card)
  refine (Nat.cast_le.mpr hn).trans (hc.trans (hsum.trans ((add_le_add h₁x h₂x).trans ?_)))
  have hlog := Real.log_nonneg hx
  have hll : 1 ≤ Real.log (Real.log x) := by linarith
  have hbase : 0 ≤ x / Real.log x ^ Erdos1081.alpha := by
    exact div_nonneg (by linarith) (Real.rpow_nonneg hlog _)
  rw [← mul_add, Real.rpow_add (by linarith : 0 < Real.log (Real.log x)), Real.rpow_one]
  apply mul_le_mul_of_nonneg_left _ hbase
  have hpow := Real.rpow_nonneg (by linarith : 0 ≤ Real.log (Real.log x)) (max A B)
  exact (add_le_add (Real.rpow_le_rpow_of_exponent_le hll (le_max_left A B))
    (Real.rpow_le_rpow_of_exponent_le hll (le_max_right A B))).trans
    (by rw [← mul_two]; exact mul_le_mul_of_nonneg_left hl hpow)

end OMA.R_Erdos1081_erdos_1081_variants_blomer_granville_R1_H2_R1_H2_R1

