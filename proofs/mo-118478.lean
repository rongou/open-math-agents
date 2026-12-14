import OMAStatements.S_mo_118478
import Mathlib

namespace OMA.S_mo_118478.Proof

open OMA.S_mo_118478 Matrix
open Fin.NatCast

theorem mulVec_eq {n : ℕ} (d : Fin (n + 1) → ℂ) (v : Fin (n + 1) → ℂ) (i : Fin (n + 1)) :
    ((diagonal d * cyc n) *ᵥ v) i = d i * v (i - 1) := by
  rw [← mulVec_mulVec, mulVec_diagonal]
  congr 1
  simp only [mulVec, dotProduct, cyc, of_apply]
  rw [Finset.sum_eq_single (i - 1)]
  · simp
  · intro j _ hj
    have : i ≠ j + 1 := by
      intro h; apply hj; rw [h]; simp
    simp [this]
  · simp

theorem prop_zero {n : ℕ} (d : Fin (n + 1) → ℂ) (hd : ∀ i, d i ≠ 0) (z : ℂ)
    (v : Fin (n + 1) → ℂ) (hv : ∀ i, d i * v (i - 1) = z * v i) (i : Fin (n + 1))
    (hi : v i = 0) : v = 0 := by
  have step : ∀ j, v j = 0 → v (j + 1) = 0 := by
    intro j hj
    have := hv (j + 1)
    simp only [add_sub_cancel_right, hj, mul_zero] at this
    rcases mul_eq_zero.mp this.symm with h | h
    · subst h
      have h2 := hv (j + 1 + 1)
      rw [add_sub_cancel_right, zero_mul] at h2
      exact (mul_eq_zero.mp h2).resolve_left (hd _)
    · exact h
  have : ∀ k : ℕ, v (i + k) = 0 := by
    intro k
    induction k with
    | zero => simpa using hi
    | succ k ih =>
      have := step _ ih
      simpa [add_assoc] using this
  funext j
  have := this (j - i).val
  simpa using this

theorem spec_eq {n : ℕ} (d : Fin (n + 1) → ℂ) (hd : ∀ i, d i ≠ 0) :
    spec (diagonal d * cyc n) = {z | z ^ (n + 1) = ∏ i, d i} := by
  ext z
  simp only [spec, Set.mem_setOf_eq]
  constructor
  · rintro ⟨v, hv0, hv⟩
    have hv' : ∀ i, d i * v (i - 1) = z * v i := by
      intro i
      have := congrFun hv i
      rw [mulVec_eq] at this
      simpa using this
    have hall : ∀ i, v i ≠ 0 := fun i hi => hv0 (prop_zero d hd z v hv' i hi)
    have hprod := Finset.prod_congr rfl (fun i (_ : i ∈ Finset.univ) => hv' i)
    rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib, Finset.prod_const,
      Finset.card_univ, Fintype.card_fin] at hprod
    have hshift : ∏ i, v (i - 1) = ∏ i, v i :=
      Fintype.prod_equiv (Equiv.subRight 1) _ _ (fun _ => rfl)
    rw [hshift] at hprod
    have hne : ∏ i, v i ≠ 0 := Finset.prod_ne_zero_iff.mpr (fun i _ => hall i)
    exact (mul_right_cancel₀ hne hprod).symm
  · intro hz
    have hP : ∏ i, d i ≠ 0 := Finset.prod_ne_zero_iff.mpr (fun i _ => hd i)
    have hz0 : z ≠ 0 := by
      rintro rfl; apply hP; rw [← hz]; simp
    let f : ℕ → ℂ := fun k => (∏ t ∈ Finset.range k, d ((t + 1 : ℕ) : Fin (n + 1))) / z ^ k
    refine ⟨fun j => f j.val, ?_, ?_⟩
    · intro h
      have := congrFun h 0
      simp [f] at this
    · funext i
      rw [mulVec_eq]
      simp only [Pi.smul_apply, smul_eq_mul]
      by_cases hi : i = 0
      · subst hi
        have hlast : ((0 : Fin (n + 1)) - 1).val = n := by
          rw [Fin.coe_sub_one]; simp
        rw [hlast]
        simp only [f, Fin.val_zero, Finset.range_zero, Finset.prod_empty, pow_zero, div_one,
          mul_one]
        rw [Fin.prod_univ_succ] at hz
        have hr : ∏ i : Fin n, d i.succ = ∏ t ∈ Finset.range n, d ((t + 1 : ℕ) : Fin (n + 1)) := by
          rw [← Fin.prod_univ_eq_prod_range]
          apply Finset.prod_congr rfl
          intro i _
          congr 1
          ext
          simp [Nat.mod_eq_of_lt (Nat.succ_lt_succ i.isLt)]
        rw [hr] at hz
        rw [← mul_div_assoc, ← hz, pow_succ]
        field_simp
      · have hv : (i - 1).val + 1 = i.val := by
          have : i.val ≠ 0 := fun h => hi (Fin.ext h)
          rw [Fin.coe_sub_one, if_neg hi]
          omega
        have hi' : (((i - 1).val + 1 : ℕ) : Fin (n + 1)) = i := by
          rw [hv]; simp
        simp only [f]
        rw [← hv, Finset.prod_range_succ, hi', pow_succ]
        field_simp

theorem roots_eq {n : ℕ} (a w : ℂ) (ha : a ≠ 0) (hw : IsPrimitiveRoot w (n + 1)) :
    {z : ℂ | z ^ (n + 1) = a ^ (n + 1)} = {z | ∃ k ∈ Finset.Icc 1 (n + 1), z = w ^ k * a} := by
  ext z
  simp only [Set.mem_setOf_eq, Finset.mem_Icc]
  constructor
  · intro hz
    have h1 : (z / a) ^ (n + 1) = 1 := by
      rw [div_pow, hz, div_self (pow_ne_zero _ ha)]
    obtain ⟨i, hi, hwi⟩ := hw.eq_pow_of_pow_eq_one h1
    by_cases h0 : i = 0
    · refine ⟨n + 1, ⟨by omega, le_rfl⟩, ?_⟩
      rw [hw.pow_eq_one, one_mul]
      rw [h0, pow_zero] at hwi
      field_simp at hwi
      linear_combination -hwi
    · refine ⟨i, ⟨by omega, hi.le⟩, ?_⟩
      rw [hwi]; field_simp
  · rintro ⟨k, _, rfl⟩
    rw [mul_pow, ← pow_mul, mul_comm k, pow_mul, hw.pow_eq_one, one_pow, one_mul]

end OMA.S_mo_118478.Proof

open OMA.S_mo_118478 OMA.S_mo_118478.Proof Matrix in
theorem OMA.solution : type_of% @OMA.S_mo_118478.main := by
  intro n
  have hw : IsPrimitiveRoot (Complex.exp (2 * Real.pi * Complex.I / ((n + 1 : ℕ) : ℂ))) (n + 1) :=
    Complex.isPrimitiveRoot_exp (n + 1) (by omega)
  ext s
  simp only [Set.mem_setOf_eq]
  constructor
  · rintro ⟨d, hd, rfl⟩
    have hd0 : ∀ i, d i ≠ 0 := fun i h => by simpa [h] using hd i
    set P := ∏ i, d i with hPdef
    have hPn : ‖P‖ = 1 := by rw [hPdef, norm_prod]; simp [hd]
    set a := P ^ (((n + 1 : ℕ) : ℂ)⁻¹) with hadef
    have ha : a ^ (n + 1) = P := Complex.cpow_nat_inv_pow P (by omega)
    have ha1 : ‖a‖ = 1 := by
      have : ‖a‖ ^ (n + 1) = 1 := by rw [← norm_pow, ha, hPn]
      exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) (by omega)).mp this
    have ha0 : a ≠ 0 := by intro h; rw [h] at ha1; simp at ha1
    refine ⟨a, _, ha1, hw, ?_⟩
    rw [spec_eq d hd0, ← roots_eq a _ ha0 hw, ha]
  · rintro ⟨a, w, ha1, hw', rfl⟩
    have ha0 : a ≠ 0 := by intro h; rw [h] at ha1; simp at ha1
    let d : Fin (n + 1) → ℂ := fun i => if i = 0 then a ^ (n + 1) else 1
    refine ⟨d, ?_, ?_⟩
    · intro i; simp only [d]; split_ifs <;> simp [ha1]
    · have hd0 : ∀ i, d i ≠ 0 := by
        intro i; simp only [d]; split_ifs
        · exact pow_ne_zero _ ha0
        · exact one_ne_zero
      rw [spec_eq d hd0, ← roots_eq a w ha0 hw']
      congr 1
      ext z
      simp only [Set.mem_setOf_eq, d]
      rw [Finset.prod_ite_eq']
      simp
