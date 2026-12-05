import OMAStatements.S_mo_397393
import Mathlib

namespace MO397393

lemma cube_iff {K : Type} [Field K] (h3 : (3 : K) ≠ 0) (A : Matrix.SpecialLinearGroup (Fin 2) K) :
    A ^ 3 = 1 ↔ A = 1 ∨ A 0 0 + A 1 1 = -1 := by
  have hdet : A 0 0 * A 1 1 - A 0 1 * A 1 0 = 1 := by
    have := A.det_coe
    rwa [Matrix.det_fin_two] at this
  have h01 : (1 : Matrix (Fin 2) (Fin 2) K) 0 1 = 0 := Matrix.one_apply_ne (by decide)
  have h10 : (1 : Matrix (Fin 2) (Fin 2) K) 1 0 = 0 := Matrix.one_apply_ne (by decide)
  rw [Matrix.SpecialLinearGroup.ext_iff, Matrix.SpecialLinearGroup.ext_iff]
  simp only [Fin.forall_fin_two, pow_succ, pow_zero, one_mul, Matrix.SpecialLinearGroup.coe_mul,
      Matrix.mul_apply, Fin.sum_univ_two, Matrix.SpecialLinearGroup.coe_one, Matrix.one_apply_eq,
      h01, h10]
  generalize A 0 0 = a at *
  generalize A 0 1 = b at *
  generalize A 1 0 = c at *
  generalize A 1 1 = d at *
  constructor
  · rintro ⟨⟨e00, e01⟩, e10, e11⟩
    have ht : (a + d + 1) ^ 2 * (a + d - 2) = 0 := by
      linear_combination e00 + e11 + 3 * (a + d) * hdet
    rcases mul_eq_zero.mp ht with h | h
    · right
      have := pow_eq_zero_iff (two_ne_zero) |>.mp h
      linear_combination this
    · left
      have ha : 3 * (a - 1) = 0 := by
        linear_combination e00 + (2 * a + d) * hdet - ((a + d + 2) * a - 1) * h
      have hb : 3 * b = 0 := by
        linear_combination e01 + b * hdet - b * (a + d + 2) * h
      have hc : 3 * c = 0 := by
        linear_combination e10 + c * hdet - c * (a + d + 2) * h
      have hd : 3 * (d - 1) = 0 := by
        linear_combination e11 + (a + 2 * d) * hdet - ((a + d + 2) * d - 1) * h
      have ha' := (mul_eq_zero.mp ha).resolve_left h3
      have hb' := (mul_eq_zero.mp hb).resolve_left h3
      have hc' := (mul_eq_zero.mp hc).resolve_left h3
      have hd' := (mul_eq_zero.mp hd).resolve_left h3
      exact ⟨⟨sub_eq_zero.mp ha', hb'⟩, hc', sub_eq_zero.mp hd'⟩
  · rintro (⟨⟨rfl, rfl⟩, rfl, rfl⟩ | htr)
    · simp
    · refine ⟨⟨?_, ?_⟩, ?_, ?_⟩
      · linear_combination ((a + d - 1) * a - 1) * htr - (2 * a + d) * hdet
      · linear_combination b * (a + d - 1) * htr - b * hdet
      · linear_combination c * (a + d - 1) * htr - c * hdet
      · linear_combination ((a + d - 1) * d - 1) * htr - (a + 2 * d) * hdet

lemma card_T (K : Type) [Field K] [Finite K] :
    Nat.card {v : K × K × K // v.1 ^ 2 + v.1 + 1 + v.2.1 * v.2.2 = 0} =
      Nat.card K * (Nat.card K - 1) + Nat.card {a : K // a ^ 2 + a + 1 = 0} * Nat.card K := by
  classical
  have e : {v : K × K × K // v.1 ^ 2 + v.1 + 1 + v.2.1 * v.2.2 = 0} ≃
      (K × Kˣ) ⊕ ({a : K // a ^ 2 + a + 1 = 0} × K) :=
    { toFun := fun v => if h : v.1.2.1 = 0 then
          Sum.inr (⟨v.1.1, by have := v.2; rw [h] at this; simpa using this⟩, v.1.2.2)
        else Sum.inl (v.1.1, Units.mk0 v.1.2.1 h)
      invFun := Sum.elim
        (fun x => ⟨(x.1, (x.2 : K), ((x.2⁻¹ : Kˣ) : K) * -(x.1 ^ 2 + x.1 + 1)), by
          simp⟩)
        (fun y => ⟨(y.1.1, 0, y.2), by simpa using y.1.2⟩)
      left_inv := by
        rintro ⟨⟨a, b, c⟩, hv⟩
        by_cases h : b = 0
        · subst h; simp
        · simp only at hv
          simp [h]
          rw [inv_mul_eq_iff_eq_mul₀ h]
          linear_combination -hv
      right_inv := by
        rintro (⟨a, u⟩ | ⟨⟨a, ha⟩, c⟩)
        · simp
        · simp }
  rw [Nat.card_congr e, Nat.card_sum, Nat.card_prod, Nat.card_prod, Nat.card_units]

lemma card_tr (K : Type) [Field K] :
    Nat.card {A : Matrix.SpecialLinearGroup (Fin 2) K // A 0 0 + A 1 1 = -1} =
      Nat.card {v : K × K × K // v.1 ^ 2 + v.1 + 1 + v.2.1 * v.2.2 = 0} := by
  refine Nat.card_congr
    { toFun := fun A => ⟨(A.1 0 0, A.1 0 1, A.1 1 0), by
        have hdet := A.1.det_coe
        rw [Matrix.det_fin_two] at hdet
        have htr := A.2
        simp only
        linear_combination (A.1 0 0) * htr - hdet⟩
      invFun := fun v => ⟨⟨!![v.1.1, v.1.2.1; v.1.2.2, -1 - v.1.1], by
        rw [Matrix.det_fin_two_of]; linear_combination - v.2⟩, by simp⟩
      left_inv := by
        rintro ⟨A, htr⟩
        apply Subtype.ext
        apply Matrix.SpecialLinearGroup.ext
        intro i j
        fin_cases i <;> fin_cases j <;> simp
        linear_combination - htr
      right_inv := by
        rintro ⟨⟨a, b, c⟩, hv⟩
        simp }

lemma card_main (K : Type) [Field K] [Finite K] (h3 : (3 : K) ≠ 0) :
    Nat.card {A : Matrix.SpecialLinearGroup (Fin 2) K // A ^ 3 = 1} + Nat.card K =
      Nat.card K ^ 2 + Nat.card {a : K // a ^ 2 + a + 1 = 0} * Nat.card K + 1 := by
  have h1 : Nat.card {A : Matrix.SpecialLinearGroup (Fin 2) K // A ^ 3 = 1} =
      Nat.card {A : Matrix.SpecialLinearGroup (Fin 2) K // A 0 0 + A 1 1 = -1} + 1 := by
    have hset : {A : Matrix.SpecialLinearGroup (Fin 2) K | A ^ 3 = 1} =
        insert 1 {A : Matrix.SpecialLinearGroup (Fin 2) K | A 0 0 + A 1 1 = -1} := by
      ext A
      simp only [Set.mem_ofPred_eq, Set.mem_insert_iff]
      exact cube_iff h3 A
    have hnot : (1 : Matrix.SpecialLinearGroup (Fin 2) K) ∉
        {A : Matrix.SpecialLinearGroup (Fin 2) K | A 0 0 + A 1 1 = -1} := by
      simp only [Set.mem_ofPred_eq, Matrix.SpecialLinearGroup.coe_one, Matrix.one_apply_eq]
      intro h
      apply h3
      linear_combination h
    have h2 := Set.ncard_insert_of_notMem hnot
    rw [← hset, ← Nat.card_coe_set_eq, ← Nat.card_coe_set_eq] at h2
    exact h2
  rw [h1, card_tr, card_T]
  obtain ⟨m, hm⟩ : ∃ m, Nat.card K = m + 1 := Nat.exists_eq_succ_of_ne_zero Nat.card_pos.ne'
  rw [hm]
  simp only [Nat.add_sub_cancel]
  ring

lemma noRoot (p : ℕ) [Fact p.Prime] (hp : p % 3 = 2) (a : ZMod p) : a ^ 2 + a + 1 ≠ 0 := by
  intro h
  have h3 : a ^ 3 = 1 := by linear_combination (a - 1) * h
  have ha0 : a ≠ 0 := by
    rintro rfl
    simp at h
  have hf := ZMod.pow_card_sub_one_eq_one ha0
  have hk : p - 1 = 3 * (p / 3) + 1 := by omega
  rw [hk, pow_succ, pow_mul, h3, one_pow, one_mul] at hf
  rw [hf] at h
  have h3' : ((3 : ℕ) : ZMod p) = 0 := by
    push_cast
    linear_combination h
  rw [ZMod.natCast_eq_zero_iff] at h3'
  have := Nat.le_of_dvd (by norm_num) h3'
  have hp2 := (Fact.out : p.Prime).two_le
  interval_cases p <;> omega

lemma hasRoot (p : ℕ) [Fact p.Prime] (hp : p % 3 = 1) : ∃ a : ZMod p, a ^ 2 + a + 1 = 0 := by
  have hdvd : 3 ∣ Fintype.card (ZMod p)ˣ := by
    rw [ZMod.card_units]
    omega
  obtain ⟨u, hu⟩ := exists_prime_orderOf_dvd_card 3 hdvd
  have hu3 : u ^ 3 = 1 := by rw [← hu]; exact pow_orderOf_eq_one u
  have hu1 : u ≠ 1 := by
    rintro rfl
    simp at hu
  refine ⟨(u : ZMod p), ?_⟩
  have h3 : ((u : ZMod p)) ^ 3 = 1 := by
    rw [← Units.val_pow_eq_pow_val, hu3, Units.val_one]
  have hne : (u : ZMod p) - 1 ≠ 0 := by
    intro h
    apply hu1
    apply Units.ext
    rw [Units.val_one]
    exact sub_eq_zero.mp h
  have hmul : ((u : ZMod p) - 1) * ((u : ZMod p) ^ 2 + (u : ZMod p) + 1) = 0 := by
    linear_combination h3
  exact (mul_eq_zero.mp hmul).resolve_left hne

lemma three_ne (p : ℕ) [Fact p.Prime] (hp : 3 < p) : (3 : ZMod p) ≠ 0 := by
  intro h
  have h3' : ((3 : ℕ) : ZMod p) = 0 := by
    push_cast
    exact h
  rw [ZMod.natCast_eq_zero_iff] at h3'
  have := Nat.le_of_dvd (by norm_num) h3'
  omega

end MO397393

theorem OMA.solution : type_of% @OMA.S_mo_397393.main := by
  rintro ⟨P, N, h⟩
  have key : ∀ p : ℕ, p.Prime → N < p → 3 < p →
      P.eval (p : ℝ) + p = (p : ℝ) ^ 2 + (Nat.card {a : ZMod p // a ^ 2 + a + 1 = 0} : ℝ) * p + 1 := by
    intro p hp hN h3
    have : Fact p.Prime := ⟨hp⟩
    have h1 := h (ZMod p) (by rw [ZMod.ringChar_zmod_n]; exact hN)
    have h2 := MO397393.card_main (ZMod p) (MO397393.three_ne p h3)
    rw [Nat.card_zmod] at h2
    rw [ZMod.card] at h1
    rw [← h1]
    exact_mod_cast h2
  have hP : P = Polynomial.X ^ 2 - Polynomial.X + 1 := by
    apply Polynomial.eq_of_infinite_eval_eq
    have hinf : Set.Infinite {p : ℕ | p.Prime ∧ p ≡ 2 [MOD 3]} :=
      Nat.infinite_setOfPred_prime_and_modEq (by norm_num) (by norm_num)
    have hinf2 := hinf.sdiff (Set.finite_Iic (max N 3))
    refine ((hinf2.image (Nat.cast_injective (R := ℝ)).injOn).mono ?_ : Set.Infinite _)
    rintro x ⟨p, ⟨⟨hp, hmod⟩, hgt⟩, rfl⟩
    simp only [Set.mem_Iic, not_le, max_lt_iff] at hgt
    have : Fact p.Prime := ⟨hp⟩
    have hk := key p hp hgt.1 hgt.2
    have hempty : IsEmpty {a : ZMod p // a ^ 2 + a + 1 = 0} :=
      ⟨fun a => MO397393.noRoot p hmod a.1 a.2⟩
    rw [Nat.card_of_isEmpty] at hk
    simp only [Set.mem_ofPred_eq, Polynomial.eval_add, Polynomial.eval_sub, Polynomial.eval_pow,
      Polynomial.eval_X, Polynomial.eval_one]
    push_cast at hk
    linarith
  obtain ⟨p, hp, hgt, hmod⟩ := Nat.exists_prime_gt_modEq_one (max N 3) (k := 3) (by norm_num)
  rw [max_lt_iff] at hgt
  have : Fact p.Prime := ⟨hp⟩
  have hk := key p hp hgt.1 hgt.2
  obtain ⟨a, ha⟩ := MO397393.hasRoot p hmod
  have hne : Nonempty {a : ZMod p // a ^ 2 + a + 1 = 0} := ⟨⟨a, ha⟩⟩
  have hpos : 0 < Nat.card {a : ZMod p // a ^ 2 + a + 1 = 0} := Nat.card_pos
  rw [hP] at hk
  simp only [Polynomial.eval_add, Polynomial.eval_sub, Polynomial.eval_pow,
      Polynomial.eval_X, Polynomial.eval_one] at hk
  have hz : (Nat.card {a : ZMod p // a ^ 2 + a + 1 = 0} : ℝ) * p = 0 := by linarith
  have hp0 : (0 : ℝ) < p := by exact_mod_cast hp.pos
  have hr0 : (0 : ℝ) < Nat.card {a : ZMod p // a ^ 2 + a + 1 = 0} := by exact_mod_cast hpos
  have := mul_pos hr0 hp0
  linarith
