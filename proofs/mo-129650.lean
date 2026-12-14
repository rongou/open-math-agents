import OMAStatements.S_mo_129650
import Mathlib

namespace OMA.W272b

open OMA.S_mo_129650

lemma expand {n : ℕ} (u v w : Fin n → ℝ) (A B C D : ℝ) :
    ∑ i, (A * v i - B * u i) * (C * w i - D * u i) =
      A * C * ∑ i, v i * w i - A * D * ∑ i, v i * u i - B * C * ∑ i, u i * w i
        + B * D * ∑ i, u i * u i := by
  simp only [Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  ring

lemma gram {n : ℕ} (u v w : Fin n → ℝ) (hP : 0 < ∑ i, u i * u i) :
    ((∑ i, u i * u i) * (∑ i, v i * w i) - (∑ i, u i * v i) * (∑ i, u i * w i)) ^ 2 ≤
      ((∑ i, u i * u i) * (∑ i, v i * v i) - (∑ i, u i * v i) ^ 2) *
        ((∑ i, u i * u i) * (∑ i, w i * w i) - (∑ i, u i * w i) ^ 2) := by
  have h := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ
    (fun i => (∑ i, u i * u i) * v i - (∑ i, u i * v i) * u i)
    (fun i => (∑ i, u i * u i) * w i - (∑ i, u i * w i) * u i)
  simp only [sq] at h
  rw [expand, expand, expand] at h
  have hvu : ∑ i, v i * u i = ∑ i, u i * v i := by simp [mul_comm]
  have hwu : ∑ i, w i * u i = ∑ i, u i * w i := by simp [mul_comm]
  rw [hvu, hwu] at h
  generalize ∑ i, u i * u i = P at *
  generalize ∑ i, u i * v i = p at *
  generalize ∑ i, u i * w i = q at *
  generalize ∑ i, v i * w i = r at *
  generalize ∑ i, v i * v i = Q at *
  generalize ∑ i, w i * w i = R at *
  have h2 : P ^ 2 * ((P * r - p * q) ^ 2) ≤ P ^ 2 * ((P * Q - p ^ 2) * (P * R - q ^ 2)) := by
    have e1 : P ^ 2 * ((P * r - p * q) ^ 2) =
        (P * P * r - P * q * p - p * P * q + p * q * P) *
          (P * P * r - P * q * p - p * P * q + p * q * P) := by ring
    have e2 : P ^ 2 * ((P * Q - p ^ 2) * (P * R - q ^ 2)) =
        (P * P * Q - P * p * p - p * P * p + p * p * P) *
          (P * P * R - P * q * q - q * P * q + q * q * P) := by ring
    rw [e1, e2]; exact h
  exact le_of_mul_le_mul_left h2 (by positivity)

lemma alg (P Q R p q r : ℝ) (hP : 0 < P) (hQ : 0 < Q) (hR : 0 < R)
    (hg : (P * r - p * q) ^ 2 ≤ (P * Q - p ^ 2) * (P * R - q ^ 2)) :
    p / Real.sqrt (P * Q) * (q / Real.sqrt (P * R)) -
        Real.sqrt ((1 - (p / Real.sqrt (P * Q)) ^ 2) * (1 - (q / Real.sqrt (P * R)) ^ 2))
        ≤ r / Real.sqrt (Q * R) ∧
      r / Real.sqrt (Q * R) ≤ p / Real.sqrt (P * Q) * (q / Real.sqrt (P * R)) +
        Real.sqrt ((1 - (p / Real.sqrt (P * Q)) ^ 2) * (1 - (q / Real.sqrt (P * R)) ^ 2)) := by
  obtain ⟨s, hs, rfl⟩ : ∃ s, 0 < s ∧ P = s ^ 2 :=
    ⟨Real.sqrt P, Real.sqrt_pos.2 hP, (Real.sq_sqrt hP.le).symm⟩
  obtain ⟨t, ht, rfl⟩ : ∃ t, 0 < t ∧ Q = t ^ 2 :=
    ⟨Real.sqrt Q, Real.sqrt_pos.2 hQ, (Real.sq_sqrt hQ.le).symm⟩
  obtain ⟨u, hu, rfl⟩ : ∃ u, 0 < u ∧ R = u ^ 2 :=
    ⟨Real.sqrt R, Real.sqrt_pos.2 hR, (Real.sq_sqrt hR.le).symm⟩
  have e1 : Real.sqrt (s ^ 2 * t ^ 2) = s * t := by
    rw [← mul_pow, Real.sqrt_sq (by positivity)]
  have e2 : Real.sqrt (s ^ 2 * u ^ 2) = s * u := by
    rw [← mul_pow, Real.sqrt_sq (by positivity)]
  have e3 : Real.sqrt (t ^ 2 * u ^ 2) = t * u := by
    rw [← mul_pow, Real.sqrt_sq (by positivity)]
  rw [e1, e2, e3]
  have key : (r / (t * u) - p / (s * t) * (q / (s * u))) ^ 2 ≤
      (1 - (p / (s * t)) ^ 2) * (1 - (q / (s * u)) ^ 2) := by
    have l1 : (r / (t * u) - p / (s * t) * (q / (s * u))) ^ 2 =
        (s ^ 2 * r - p * q) ^ 2 / (s ^ 4 * t ^ 2 * u ^ 2) := by
      field_simp
    have l2 : (1 - (p / (s * t)) ^ 2) * (1 - (q / (s * u)) ^ 2) =
        (s ^ 2 * t ^ 2 - p ^ 2) * (s ^ 2 * u ^ 2 - q ^ 2) / (s ^ 4 * t ^ 2 * u ^ 2) := by
      field_simp
    rw [l1, l2]
    exact div_le_div_of_nonneg_right hg (by positivity)
  have := abs_le.mp (Real.abs_le_sqrt key)
  constructor <;> linarith [this.1, this.2]

lemma sdev_self_pos {n : ℕ} (x : Fin n → ℝ) (h : Nonconst x) : 0 < sdev x x := by
  obtain ⟨i, j, hij⟩ := h
  unfold sdev
  apply lt_of_le_of_ne (Finset.sum_nonneg (fun k _ => mul_self_nonneg _))
  intro h0
  have h1 := (Finset.sum_eq_zero_iff_of_nonneg (fun k _ => mul_self_nonneg (x k - mean x))).1
    h0.symm
  have hi := h1 i (Finset.mem_univ _)
  have hj := h1 j (Finset.mem_univ _)
  rw [mul_self_eq_zero, sub_eq_zero] at hi hj
  exact hij (hi.trans hj.symm)

lemma nonconst_of {n : ℕ} (x : Fin n → ℝ) (h : sdev x x ≠ 0) : Nonconst x := by
  by_contra hc
  apply h
  unfold Nonconst at hc
  simp only [not_exists, not_not] at hc
  unfold sdev
  apply Finset.sum_eq_zero
  intro i _
  have hn : (n : ℝ) ≠ 0 := by
    have : 0 < n := Fin.pos i
    exact_mod_cast this.ne'
  have hm : mean x = x i := by
    unfold mean
    rw [div_eq_iff hn]
    rw [Finset.sum_congr rfl (fun j _ => hc j i)]
    simp [mul_comm]
  rw [hm, sub_self, zero_mul]

lemma part1 (n : ℕ) (a b : ℝ) : R n a b ⊆
      Set.Icc (a * b - Real.sqrt ((1 - a ^ 2) * (1 - b ^ 2)))
        (a * b + Real.sqrt ((1 - a ^ 2) * (1 - b ^ 2))) := by
  rintro c ⟨x₁, x₂, x₃, h1, h2, h3, ha, hb, hc⟩
  subst ha hb hc
  have hP := sdev_self_pos x₁ h1
  have hQ := sdev_self_pos x₂ h2
  have hR := sdev_self_pos x₃ h3
  have hg := gram (fun i => x₁ i - mean x₁) (fun i => x₂ i - mean x₂)
    (fun i => x₃ i - mean x₃) hP
  have := alg (sdev x₁ x₁) (sdev x₂ x₂) (sdev x₃ x₃) (sdev x₁ x₂) (sdev x₁ x₃) (sdev x₂ x₃)
    hP hQ hR hg
  exact ⟨this.1, this.2⟩

noncomputable def vec {n : ℕ} (α β γ : ℝ) : Fin n → ℝ := fun i =>
  if i.val = 0 then α + β + γ else if i.val = 1 then α - β - γ else
  if i.val = 2 then -α + β - γ else if i.val = 3 then -α - β + γ else 0

lemma vec_sum (m : ℕ) (α β γ : ℝ) : ∑ i, (vec α β γ : Fin (m + 4) → ℝ) i = 0 := by
  simp [Fin.sum_univ_succ, vec]
  ring

lemma vec_mean (m : ℕ) (α β γ : ℝ) : mean (vec α β γ : Fin (m + 4) → ℝ) = 0 := by
  unfold mean; rw [vec_sum, zero_div]

lemma vec_sdev (m : ℕ) (α β γ α' β' γ' : ℝ) :
    sdev (vec α β γ : Fin (m + 4) → ℝ) (vec α' β' γ') = 4 * (α * α' + β * β' + γ * γ') := by
  unfold sdev
  rw [vec_mean, vec_mean]
  simp [Fin.sum_univ_succ, vec]
  ring

lemma cor_eq (m : ℕ) (α β γ α' β' γ' : ℝ) (h1 : α ^ 2 + β ^ 2 + γ ^ 2 = 1)
    (h2 : α' ^ 2 + β' ^ 2 + γ' ^ 2 = 1) :
    cor (vec α β γ : Fin (m + 4) → ℝ) (vec α' β' γ') = α * α' + β * β' + γ * γ' := by
  unfold cor
  rw [vec_sdev, vec_sdev, vec_sdev]
  have e1 : 4 * (α * α + β * β + γ * γ) = 4 := by linear_combination 4 * h1
  have e2 : 4 * (α' * α' + β' * β' + γ' * γ') = 4 := by linear_combination 4 * h2
  rw [e1, e2, Real.sqrt_mul_self (by norm_num)]
  ring

lemma self_ne (m : ℕ) (α β γ : ℝ) (h1 : α ^ 2 + β ^ 2 + γ ^ 2 = 1) :
    Nonconst (vec α β γ : Fin (m + 4) → ℝ) := by
  apply nonconst_of
  rw [vec_sdev]
  have e1 : 4 * (α * α + β * β + γ * γ) = 4 := by linear_combination 4 * h1
  rw [e1]; norm_num

lemma part2 (n : ℕ) (hn : 4 ≤ n) (a : ℝ) (ha : a ∈ Set.Icc (-1 : ℝ) 1) (b : ℝ)
    (hb : b ∈ Set.Icc (-1 : ℝ) 1) :
    Set.Icc (a * b - Real.sqrt ((1 - a ^ 2) * (1 - b ^ 2)))
        (a * b + Real.sqrt ((1 - a ^ 2) * (1 - b ^ 2))) ⊆ R n a b := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 4 := ⟨n - 4, by omega⟩
  intro c hc
  have ha2 : 0 ≤ 1 - a ^ 2 := by nlinarith [ha.1, ha.2]
  have hb2 : 0 ≤ 1 - b ^ 2 := by nlinarith [hb.1, hb.2]
  set sa := Real.sqrt (1 - a ^ 2) with hsa
  set sb := Real.sqrt (1 - b ^ 2) with hsb
  have hsa2 : sa ^ 2 = 1 - a ^ 2 := Real.sq_sqrt ha2
  have hsb2 : sb ^ 2 = 1 - b ^ 2 := Real.sq_sqrt hb2
  have hsq : Real.sqrt ((1 - a ^ 2) * (1 - b ^ 2)) = sa * sb := Real.sqrt_mul ha2 _
  rw [hsq] at hc
  have hpos : 0 ≤ sa * sb := by positivity
  obtain ⟨θ, hθ1, hθ2, hθ⟩ : ∃ θ : ℝ, -1 ≤ θ ∧ θ ≤ 1 ∧ c = a * b + θ * (sa * sb) := by
    by_cases h0 : sa * sb = 0
    · refine ⟨0, by norm_num, by norm_num, ?_⟩
      rw [h0] at hc
      have := hc.1; have := hc.2
      simp only [sub_zero, add_zero] at *
      linarith
    · have hp : 0 < sa * sb := lt_of_le_of_ne hpos (Ne.symm h0)
      refine ⟨(c - a * b) / (sa * sb), ?_, ?_, ?_⟩
      · rw [le_div_iff₀ hp]; linarith [hc.1]
      · rw [div_le_iff₀ hp]; linarith [hc.2]
      · rw [div_mul_cancel₀ _ hp.ne']; ring
  have hτ0 : 0 ≤ 1 - θ ^ 2 := by nlinarith
  set τ := Real.sqrt (1 - θ ^ 2) with hτ
  have hτ2 : τ ^ 2 = 1 - θ ^ 2 := Real.sq_sqrt hτ0
  have n1 : (1:ℝ) ^ 2 + 0 ^ 2 + 0 ^ 2 = 1 := by norm_num
  have n2 : a ^ 2 + sa ^ 2 + 0 ^ 2 = 1 := by rw [hsa2]; ring
  have n3 : b ^ 2 + (sb * θ) ^ 2 + (sb * τ) ^ 2 = 1 := by
    have : b ^ 2 + (sb * θ) ^ 2 + (sb * τ) ^ 2 = b ^ 2 + sb ^ 2 * (θ ^ 2 + τ ^ 2) := by ring
    rw [this, hτ2, hsb2]; ring
  refine ⟨vec 1 0 0, vec a sa 0, vec b (sb * θ) (sb * τ), self_ne m _ _ _ n1,
    self_ne m _ _ _ n2, self_ne m _ _ _ n3, ?_, ?_, ?_⟩
  · rw [cor_eq m _ _ _ _ _ _ n1 n2]; ring
  · rw [cor_eq m _ _ _ _ _ _ n1 n3]; ring
  · rw [cor_eq m _ _ _ _ _ _ n2 n3, hθ]; ring

end OMA.W272b

theorem OMA.solution : type_of% @OMA.S_mo_129650.main := by
  refine ⟨OMA.W272b.part1, ?_⟩
  intro n hn a ha b hb
  exact Set.Subset.antisymm (OMA.W272b.part1 n a b) (OMA.W272b.part2 n hn a ha b hb)
