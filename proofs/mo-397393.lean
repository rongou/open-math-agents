import OMAStatements.S_mo_397393
import Mathlib

open Polynomial

namespace OMA.P_mo_397393

section General

variable {K : Type} [Field K]

theorem cube_eq (a b c d : K) (hd : a * d - b * c = 1) :
    !![a, b; c, d] ^ 3 =
      ((a + d) ^ 2 - 1) • !![a, b; c, d] - (a + d) • (1 : Matrix (Fin 2) (Fin 2) K) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [pow_succ, Matrix.mul_apply, Fin.sum_univ_two]
  · linear_combination (-(2 * a + d)) * hd
  · linear_combination (-b) * hd
  · linear_combination (-c) * hd
  · linear_combination (-(a + 2 * d)) * hd

theorem cube_iff (M : Matrix (Fin 2) (Fin 2) K) (hd : M.det = 1) :
    M ^ 3 = 1 ↔ M = 1 ∨ M.trace = -1 := by
  have key : M ^ 3 = (M.trace ^ 2 - 1) • M - M.trace • (1 : Matrix (Fin 2) (Fin 2) K) := by
    have e := Matrix.eta_fin_two M
    rw [e, Matrix.det_fin_two_of] at hd
    rw [e, Matrix.trace_fin_two_of]
    exact cube_eq _ _ _ _ hd
  constructor
  · intro h
    rw [key] at h
    by_cases ht : M.trace = -1
    · exact Or.inr ht
    · left
      have e1 : (M.trace ^ 2 - 1) • M = (M.trace + 1) • (1 : Matrix (Fin 2) (Fin 2) K) := by
        rw [sub_eq_iff_eq_add] at h
        rw [h, add_smul, one_smul, add_comm]
      have e2 : (M.trace + 1) • ((M.trace - 1) • M - 1) = 0 := by
        rw [smul_sub, smul_smul, show (M.trace + 1) * (M.trace - 1) = M.trace ^ 2 - 1 by ring,
          e1, sub_self]
      have ht1 : M.trace + 1 ≠ 0 := fun h0 => ht (eq_neg_of_add_eq_zero_left h0)
      have e3 : (M.trace - 1) • M = 1 := sub_eq_zero.mp ((smul_eq_zero.mp e2).resolve_left ht1)
      have e4 : (M.trace - 1) * M.trace = 2 := by
        have := congrArg Matrix.trace e3
        rw [Matrix.trace_smul, Matrix.trace_one] at this
        simpa using this
      have e5 : M.trace = 2 := by
        have : (M.trace - 2) * (M.trace + 1) = 0 := by linear_combination e4
        rcases mul_eq_zero.mp this with h0 | h0
        · linear_combination h0
        · exact absurd h0 ht1
      rw [e5] at e3
      norm_num at e3
      exact e3
  · rintro (h | h)
    · rw [h, one_pow]
    · rw [key, h]
      norm_num

def fm (x : K × K × K) : Matrix (Fin 2) (Fin 2) K := !![x.1, x.2.1; x.2.2, -1 - x.1]

theorem fm_inj : Function.Injective (fm (K := K)) := by
  intro x y h
  have h00 := congrFun (congrFun h 0) 0
  have h01 := congrFun (congrFun h 0) 1
  have h10 := congrFun (congrFun h 1) 0
  simp [fm] at h00 h01 h10
  exact Prod.ext h00 (Prod.ext h01 h10)

variable [Fintype K] [DecidableEq K]

def Tset : Finset (K × K × K) :=
  Finset.univ.filter (fun x : K × K × K => x.2.1 * x.2.2 = -(x.1 ^ 2 + x.1 + 1))

theorem inner (u : K) :
    ∑ b : K, ∑ c : K, (if b * c = u then 1 else 0 : ℕ) =
      (Fintype.card K - 1) + if u = 0 then Fintype.card K else 0 := by
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (0 : K))]
  have h1 : ∀ b ∈ (Finset.univ : Finset K).erase 0,
      ∑ c : K, (if b * c = u then 1 else 0 : ℕ) = 1 := by
    intro b hb
    have hb0 : b ≠ 0 := Finset.ne_of_mem_erase hb
    rw [Finset.sum_eq_single (u / b)]
    · rw [if_pos (by field_simp)]
    · intro c _ hc
      exact if_neg (fun h => hc (by rw [eq_div_iff hb0, mul_comm]; exact h))
    · intro h
      exact absurd (Finset.mem_univ _) h
  rw [Finset.sum_congr rfl h1, Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ _),
    Finset.card_univ, smul_eq_mul, mul_one]
  by_cases hu : u = 0
  · subst hu
    have : 0 < Fintype.card K := Fintype.card_pos
    simp
    try omega
  · simp [hu, Ne.symm hu]

theorem card_T :
    (Tset (K := K)).card =
      Fintype.card K * (Fintype.card K - 1) +
        Fintype.card K * (Finset.univ.filter (fun a : K => a ^ 2 + a + 1 = 0)).card := by
  rw [Tset, Finset.card_filter, Fintype.sum_prod_type]
  simp only [Fintype.sum_prod_type]
  simp only [inner, neg_eq_zero]
  rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, smul_eq_mul, ← Finset.sum_filter,
    Finset.sum_const, smul_eq_mul]
  ring

theorem card_eq (h3 : (3 : K) ≠ 0) :
    Nat.card {A : Matrix.SpecialLinearGroup (Fin 2) K // A ^ 3 = 1} =
      Fintype.card K * (Fintype.card K - 1) +
        Fintype.card K * (Finset.univ.filter (fun a : K => a ^ 2 + a + 1 = 0)).card + 1 := by
  let S : Set (Matrix (Fin 2) (Fin 2) K) := {M | M.det = 1 ∧ M ^ 3 = 1}
  have hS : ∀ M, M ∈ S ↔ M.det = 1 ∧ M ^ 3 = 1 := fun M => Iff.rfl
  have e1 : {A : Matrix.SpecialLinearGroup (Fin 2) K // A ^ 3 = 1} ≃ S :=
    { toFun := fun A => ⟨A.1.1, (hS _).mpr ⟨A.1.2, by
        have := congrArg
          (fun B : Matrix.SpecialLinearGroup (Fin 2) K => (B : Matrix (Fin 2) (Fin 2) K)) A.2
        simpa [Matrix.SpecialLinearGroup.coe_pow] using this⟩⟩
      invFun := fun M => ⟨⟨M.1, ((hS _).mp M.2).1⟩, by
        apply Subtype.ext
        exact ((hS _).mp M.2).2⟩
      left_inv := fun A => rfl
      right_inv := fun M => rfl }
  have hS2 : S = insert 1 (fm '' (Tset : Finset (K × K × K))) := by
    ext M
    rw [hS, Set.mem_insert_iff, Set.mem_image]
    simp only [Finset.mem_coe, Tset, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨hd, hc⟩
      rcases (cube_iff M hd).mp hc with h | h
      · exact Or.inl h
      · right
        rw [Matrix.trace_fin_two] at h
        rw [Matrix.det_fin_two] at hd
        have h11 : M 1 1 = -1 - M 0 0 := by linear_combination h
        refine ⟨(M 0 0, M 0 1, M 1 0), ?_, ?_⟩
        · show M 0 1 * M 1 0 = -(M 0 0 ^ 2 + M 0 0 + 1)
          linear_combination (-1 : K) * hd + M 0 0 * h
        · ext i j
          fin_cases i <;> fin_cases j <;> simp [fm, h11]
    · rintro (rfl | ⟨x, hx, rfl⟩)
      · exact ⟨Matrix.det_one, one_pow 3⟩
      · have hd : (fm x).det = 1 := by
          simp only [fm, Matrix.det_fin_two_of]
          linear_combination (-1 : K) * hx
        refine ⟨hd, (cube_iff _ hd).mpr (Or.inr ?_)⟩
        simp only [fm, Matrix.trace_fin_two_of]
        ring
  have h1 : (1 : Matrix (Fin 2) (Fin 2) K) ∉ fm '' (Tset : Finset (K × K × K)) := by
    rintro ⟨x, _, hx⟩
    have := congrArg Matrix.trace hx
    rw [Matrix.trace_one, Fintype.card_fin] at this
    simp only [fm, Matrix.trace_fin_two_of] at this
    push_cast at this
    apply h3
    linear_combination (-1 : K) * this
  rw [Nat.card_congr e1, Nat.card_coe_set_eq, hS2, Set.ncard_insert_of_notMem h1,
    Set.ncard_image_of_injective _ fm_inj, Set.ncard_coe_finset, card_T]

end General

theorem three_ne (p : ℕ) [Fact p.Prime] (hp : 3 < p) : (3 : ZMod p) ≠ 0 := by
  intro h
  have h' : ((3 : ℕ) : ZMod p) = 0 := by exact_mod_cast h
  rw [ZMod.natCast_eq_zero_iff] at h'
  have := Nat.le_of_dvd (by norm_num) h'
  omega

theorem count_zmod (p : ℕ) [Fact p.Prime] (hp : 3 < p) :
    (Nat.card {A : Matrix.SpecialLinearGroup (Fin 2) (ZMod p) // A ^ 3 = 1} : ℝ) =
      (p : ℝ) * ((p : ℝ) - 1) +
        (p : ℝ) * ((Finset.univ.filter (fun a : ZMod p => a ^ 2 + a + 1 = 0)).card : ℝ) + 1 := by
  rw [card_eq (three_ne p hp), ZMod.card]
  have : 1 ≤ p := by omega
  push_cast [Nat.cast_sub this]
  try ring

theorem no_root (p : ℕ) [Fact p.Prime] (hp : p % 3 = 2) (a : ZMod p) : a ^ 2 + a + 1 ≠ 0 := by
  haveI : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  intro h
  have ha0 : a ≠ 0 := by
    rintro rfl
    norm_num at h
  have h3 : a ^ 3 = 1 := by linear_combination (a - 1) * h
  have ha1 : a ≠ 1 := by
    rintro rfl
    have h' : ((3 : ℕ) : ZMod p) = 0 := by
      push_cast
      linear_combination h
    rw [ZMod.natCast_eq_zero_iff] at h'
    have := (Nat.prime_dvd_prime_iff_eq (Fact.out : p.Prime) Nat.prime_three).mp h'
    omega
  have ho : orderOf a = 3 := orderOf_eq_prime h3 ha1
  have hd : orderOf a ∣ p - 1 := orderOf_dvd_of_pow_eq_one (ZMod.pow_card_sub_one_eq_one ha0)
  rw [ho] at hd
  omega

theorem has_root (p : ℕ) [Fact p.Prime] (hp : p % 3 = 1) : ∃ a : ZMod p, a ^ 2 + a + 1 = 0 := by
  haveI : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  have hcard : 3 ∣ Fintype.card (ZMod p)ˣ := by
    rw [ZMod.card_units p]
    omega
  obtain ⟨x, hx⟩ := exists_prime_orderOf_dvd_card 3 hcard
  have h3 : (x : ZMod p) ^ 3 = 1 := by
    rw [← Units.val_pow_eq_pow_val, ← hx, pow_orderOf_eq_one, Units.val_one]
  have h1 : (x : ZMod p) ≠ 1 := by
    intro h
    have hx1 : x = 1 := Units.val_eq_one.mp h
    rw [hx1, orderOf_one] at hx
    norm_num at hx
  refine ⟨(x : ZMod p), ?_⟩
  have hm : ((x : ZMod p) - 1) * ((x : ZMod p) ^ 2 + x + 1) = 0 := by
    linear_combination h3
  rcases mul_eq_zero.mp hm with h | h
  · exact absurd (sub_eq_zero.mp h) h1
  · exact h

end OMA.P_mo_397393

open OMA.P_mo_397393 in
theorem OMA.solution : type_of% @OMA.S_mo_397393.main := by
  rintro ⟨P, N, hP⟩
  have h2 : ∀ p : ℕ, p.Prime → N < p → 3 < p → p % 3 = 2 →
      P.eval (p : ℝ) = (p : ℝ) * ((p : ℝ) - 1) + 1 := by
    intro p hp hN h3 hm
    haveI : Fact p.Prime := ⟨hp⟩
    have e := hP (ZMod p) (by rw [ZMod.ringChar_zmod_n]; exact hN)
    rw [ZMod.card, count_zmod p h3] at e
    have hr : (Finset.univ.filter (fun a : ZMod p => a ^ 2 + a + 1 = 0)).card = 0 := by
      rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro a _
      exact no_root p hm a
    rw [hr] at e
    rw [← e]
    simp
  have h1 : ∀ p : ℕ, p.Prime → N < p → 3 < p → p % 3 = 1 →
      P.eval (p : ℝ) ≠ (p : ℝ) * ((p : ℝ) - 1) + 1 := by
    intro p hp hN h3 hm
    haveI : Fact p.Prime := ⟨hp⟩
    have e := hP (ZMod p) (by rw [ZMod.ringChar_zmod_n]; exact hN)
    rw [ZMod.card, count_zmod p h3] at e
    obtain ⟨a, ha⟩ := has_root p hm
    have hr : 0 < (Finset.univ.filter (fun a : ZMod p => a ^ 2 + a + 1 = 0)).card :=
      Finset.card_pos.mpr ⟨a, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ha⟩⟩
    have hr' : (1 : ℝ) ≤
        ((Finset.univ.filter (fun a : ZMod p => a ^ 2 + a + 1 = 0)).card : ℝ) := by
      exact_mod_cast hr
    have hp0 : (0 : ℝ) < p := by exact_mod_cast hp.pos
    rw [← e]
    intro h
    nlinarith
  have hPeq : P = X ^ 2 - X + 1 := by
    apply Polynomial.eq_of_infinite_eval_eq
    apply Set.infinite_of_forall_exists_gt
    intro x
    obtain ⟨n, hn⟩ := exists_nat_gt x
    have hu : IsUnit (2 : ZMod 3) := isUnit_iff_exists_inv.mpr ⟨2, by decide⟩
    obtain ⟨p, hpgt, hp, hpm⟩ := Nat.forall_exists_prime_gt_and_eq_mod hu (n + N + 3)
    have hm : p % 3 = 2 := by
      have h' := (ZMod.natCast_eq_natCast_iff' p 2 3).mp (by simp [hpm])
      omega
    refine ⟨(p : ℝ), ?_, ?_⟩
    · simp only [Set.mem_setOf_eq, eval_add, eval_sub, eval_pow, eval_X, eval_one]
      rw [h2 p hp (by omega) (by omega) hm]
      ring
    · have : (n : ℝ) < p := by exact_mod_cast (show n < p by omega)
      linarith
  obtain ⟨p, hp, hpgt, hpm⟩ := Nat.exists_prime_gt_modEq_one (N + 3) (show (3 : ℕ) ≠ 0 by norm_num)
  have hm : p % 3 = 1 := by
    have := hpm
    unfold Nat.ModEq at this
    omega
  apply h1 p hp (by omega) (by omega) hm
  rw [hPeq]
  simp only [eval_add, eval_sub, eval_pow, eval_X, eval_one]
  ring
