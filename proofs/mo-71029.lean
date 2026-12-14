import OMAStatements.S_mo_71029
import Mathlib
-- Credit: @pankajarm

namespace OMA.X191w4B
open OMA.S_mo_71029 AddMonoidAlgebra

variable {K : Type*} [Field K]

abbrev A (K : Type*) [Field K] := AddMonoidAlgebra K (ℚ × ℚ)

theorem dX_single (e : ℚ × ℚ) (c : K) :
    dX (single e c) = single (e.1 - 1, e.2) ((e.1 : K) * c) := by
  unfold dX
  rw [coeff_single, Finsupp.sum_single_index (by simp)]

theorem dY_single (e : ℚ × ℚ) (c : K) :
    dY (single e c) = single (e.1, e.2 - 1) ((e.2 : K) * c) := by
  unfold dY
  rw [coeff_single, Finsupp.sum_single_index (by simp)]

theorem dX_add (F G : A K) : dX (F + G) = dX F + dX G := by
  unfold dX
  rw [coeff_add, Finsupp.sum_add_index' (by simp) (by intros; rw [mul_add, single_add])]

theorem dY_add (F G : A K) : dY (F + G) = dY F + dY G := by
  unfold dY
  rw [coeff_add, Finsupp.sum_add_index' (by simp) (by intros; rw [mul_add, single_add])]

theorem dX_zero : dX (0 : A K) = 0 := by unfold dX; simp
theorem dY_zero : dY (0 : A K) = 0 := by unfold dY; simp

noncomputable def DX : A K →+ A K := { toFun := dX, map_zero' := dX_zero, map_add' := dX_add }
noncomputable def DY : A K →+ A K := { toFun := dY, map_zero' := dY_zero, map_add' := dY_add }

theorem dX_sub (F G : A K) : dX (F - G) = dX F - dX G := map_sub (DX (K := K)) F G
theorem dY_sub (F G : A K) : dY (F - G) = dY F - dY G := map_sub (DY (K := K)) F G

variable [CharZero K]

theorem dX_mul (F G : A K) : dX (F * G) = dX F * G + F * dX G := by
  induction F using AddMonoidAlgebra.induction_linear with
  | zero => simp [dX_zero]
  | add x y hx hy => rw [add_mul, dX_add, hx, hy, dX_add]; ring
  | single a r =>
    induction G using AddMonoidAlgebra.induction_linear with
    | zero => simp [dX_zero]
    | add x y hx hy => rw [mul_add, dX_add, hx, hy, dX_add]; ring
    | single b s =>
      rw [single_mul_single, dX_single, dX_single, dX_single, single_mul_single,
        single_mul_single]
      have e1 : ((a + b).1 - 1, (a + b).2) = (a.1 - 1, a.2) + b := by
        ext <;> simp <;> ring
      have e2 : ((a + b).1 - 1, (a + b).2) = a + (b.1 - 1, b.2) := by
        ext <;> simp <;> ring
      rw [← e1, ← e2, ← single_add]
      congr 1
      simp; ring

theorem dY_mul (F G : A K) : dY (F * G) = dY F * G + F * dY G := by
  induction F using AddMonoidAlgebra.induction_linear with
  | zero => simp [dY_zero]
  | add x y hx hy => rw [add_mul, dY_add, hx, hy, dY_add]; ring
  | single a r =>
    induction G using AddMonoidAlgebra.induction_linear with
    | zero => simp [dY_zero]
    | add x y hx hy => rw [mul_add, dY_add, hx, hy, dY_add]; ring
    | single b s =>
      rw [single_mul_single, dY_single, dY_single, dY_single, single_mul_single,
        single_mul_single]
      have e1 : ((a + b).1, (a + b).2 - 1) = (a.1, a.2 - 1) + b := by
        ext <;> simp <;> ring
      have e2 : ((a + b).1, (a + b).2 - 1) = a + (b.1, b.2 - 1) := by
        ext <;> simp <;> ring
      rw [← e1, ← e2, ← single_add]
      congr 1
      simp; ring

theorem dXdY (F : A K) : dX (dY F) = dY (dX F) := by
  induction F using AddMonoidAlgebra.induction_linear with
  | zero => simp [dX_zero, dY_zero]
  | add x y hx hy => rw [dY_add, dX_add, hx, hy, dX_add, dY_add]
  | single a r =>
    rw [dY_single, dX_single, dX_single, dY_single]
    congr 1
    ring

theorem dX_coeff (F : A K) : (dX F).coeff (-1, -1) = 0 := by
  induction F using AddMonoidAlgebra.induction_linear with
  | zero => simp [dX_zero]
  | add x y hx hy => rw [dX_add, coeff_add, Finsupp.add_apply, hx, hy, add_zero]
  | single a r =>
    rw [dX_single, coeff_single, Finsupp.single_apply]
    split_ifs with h
    · have : a.1 = 0 := by
        have := congrArg Prod.fst h; simp at this; linarith
      simp [this]
    · rfl

theorem dY_coeff (F : A K) : (dY F).coeff (-1, -1) = 0 := by
  induction F using AddMonoidAlgebra.induction_linear with
  | zero => simp [dY_zero]
  | add x y hx hy => rw [dY_add, coeff_add, Finsupp.add_apply, hx, hy, add_zero]
  | single a r =>
    rw [dY_single, coeff_single, Finsupp.single_apply]
    split_ifs with h
    · have : a.2 = 0 := by
        have := congrArg Prod.snd h; simp at this; linarith
      simp [this]
    · rfl

theorem div_id (F G : A K) : jac F G = dX (F * dY G) - dY (F * dX G) := by
  unfold jac
  rw [dX_mul, dY_mul, dXdY]; ring

theorem part1 (F G : A K) (c : K) :
      dX (F * G) = dX F * G + F * dX G ∧
      dY (F * G) = dY F * G + F * dY G ∧
      dX (dY F) = dY (dX F) ∧
      (dX F).coeff (-1, -1) = 0 ∧
      (dY F).coeff (-1, -1) = 0 ∧
      jac F G = dX (F * dY G) - dY (F * dX G) ∧
      (jac F G).coeff (-1, -1) = 0 ∧
      jac F G = -jac G F ∧
      jac (F - AddMonoidAlgebra.single (0, 0) c) G = jac F G := by
  refine ⟨dX_mul F G, dY_mul F G, dXdY F, dX_coeff F, dY_coeff F, div_id F G, ?_, ?_, ?_⟩
  · rw [div_id, coeff_sub, Finsupp.sub_apply, dX_coeff, dY_coeff, sub_zero]
  · unfold jac; ring
  · unfold jac
    rw [dX_sub, dY_sub, dX_single, dY_single]
    simp

theorem part2 (F G P Q : A K) (h : jac F G = 1) (hX : dX Q = P * dX F) (hY : dY Q = P * dY F) :
      P * jac F G = dX (Q * dY G) - dY (Q * dX G) ∧ P.coeff (-1, -1) = 0 := by
  have e : P * jac F G = dX (Q * dY G) - dY (Q * dX G) := by
    rw [dX_mul, dY_mul, dXdY, hX, hY]; unfold jac; ring
  refine ⟨e, ?_⟩
  rw [h, mul_one] at e
  rw [e, coeff_sub, Finsupp.sub_apply, dX_coeff, dY_coeff, sub_zero]

theorem dX_pow (H : A K) (k : ℕ) : dX (H ^ (k + 1)) = ((k + 1 : ℕ) : A K) * H ^ k * dX H := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ, dX_mul, ih]; push_cast; ring

theorem dY_pow (H : A K) (k : ℕ) : dY (H ^ (k + 1)) = ((k + 1 : ℕ) : A K) * H ^ k * dY H := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ, dY_mul, ih]; push_cast; ring

theorem part3 (F G : A K) (h : jac F G = 1) (c : K) (n : ℕ) :
    ((F - AddMonoidAlgebra.single (0, 0) c) ^ n).coeff (-1, -1) = 0 := by
  set H := F - AddMonoidAlgebra.single (0, 0) c
  have hnz : ((n + 1 : ℕ) : K) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero n)
  have hC : (single ((0 : ℚ × ℚ)) (((n + 1 : ℕ) : K))⁻¹ : A K) * ((n + 1 : ℕ) : A K) = 1 := by
    rw [natCast_def, single_mul_single, inv_mul_cancel₀ hnz, add_zero, one_def]
  have hX0 : dX (single ((0 : ℚ × ℚ)) (((n + 1 : ℕ) : K))⁻¹ : A K) = 0 := by
    rw [dX_single]; simp
  have hY0 : dY (single ((0 : ℚ × ℚ)) (((n + 1 : ℕ) : K))⁻¹ : A K) = 0 := by
    rw [dY_single]; simp
  have hXH : dX H = dX F := by
    simp only [H]; rw [dX_sub, dX_single]; simp
  have hYH : dY H = dY F := by
    simp only [H]; rw [dY_sub, dY_single]; simp
  refine (part2 F G (H ^ n) (single 0 (((n + 1 : ℕ) : K))⁻¹ * H ^ (n + 1)) h ?_ ?_).2
  · rw [dX_mul, hX0, dX_pow, hXH, zero_mul, zero_add, ← mul_assoc, ← mul_assoc, hC, one_mul]
  · rw [dY_mul, hY0, dY_pow, hYH, zero_mul, zero_add, ← mul_assoc, ← mul_assoc, hC, one_mul]

theorem dX_coeff_at (G : A K) (e : ℚ × ℚ) :
    (dX G).coeff e = ((e.1 + 1 : ℚ) : K) * G.coeff (e.1 + 1, e.2) := by
  induction G using AddMonoidAlgebra.induction_linear with
  | zero => simp [dX_zero]
  | add x y hx hy => rw [dX_add, coeff_add, Finsupp.add_apply, hx, hy, coeff_add,
      Finsupp.add_apply, mul_add]
  | single a r =>
    rw [dX_single, coeff_single, coeff_single, Finsupp.single_apply, Finsupp.single_apply]
    by_cases h : a = (e.1 + 1, e.2)
    · subst h; simp
    · have h' : ¬ (a.1 - 1, a.2) = e := by
        intro h2; apply h; rw [← h2]; ext <;> simp
      rw [if_neg h, if_neg h', mul_zero]

theorem dY_coeff_at (G : A K) (e : ℚ × ℚ) :
    (dY G).coeff e = ((e.2 + 1 : ℚ) : K) * G.coeff (e.1, e.2 + 1) := by
  induction G using AddMonoidAlgebra.induction_linear with
  | zero => simp [dY_zero]
  | add x y hx hy => rw [dY_add, coeff_add, Finsupp.add_apply, hx, hy, coeff_add,
      Finsupp.add_apply, mul_add]
  | single a r =>
    rw [dY_single, coeff_single, coeff_single, Finsupp.single_apply, Finsupp.single_apply]
    by_cases h : a = (e.1, e.2 + 1)
    · subst h; simp
    · have h' : ¬ (a.1, a.2 - 1) = e := by
        intro h2; apply h; rw [← h2]; ext <;> simp
      rw [if_neg h, if_neg h', mul_zero]

theorem part4 (p q : ℚ) (c : K) (hc : c ≠ 0) (hpq : (p, q) ≠ (0, 0)) :
      ((∃ G : A K, jac (AddMonoidAlgebra.single (p, q) c) G = 1) ↔ p ≠ q) ∧
      (p ≠ q ↔ ∀ a : ℚ, (a * p, a * q) ≠ (-1, -1)) := by
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
  · rintro ⟨G, hG⟩ rfl
    have h1 : (jac (single (p, p) c) G).coeff (0, 0) = (1 : A K).coeff (0, 0) := by rw [hG]
    unfold jac at h1
    rw [dX_single, dY_single, coeff_sub, Finsupp.sub_apply] at h1
    have e1 : ((0 : ℚ), (0 : ℚ)) = ((p, p).1 - 1, (p, p).2) + (1 - p, -p) := by
      ext <;> simp
    have e2 : ((0 : ℚ), (0 : ℚ)) = ((p, p).1, (p, p).2 - 1) + (-p, 1 - p) := by
      ext <;> simp
    rw [show (1 : A K).coeff (0, 0) = 1 from by
      rw [one_def, coeff_single]; exact Finsupp.single_eq_same] at h1
    have c1 : (single ((p, p).1 - 1, (p, p).2) (((p, p).1 : K) * c) * dY G).coeff (0, 0)
        = ((p, p).1 : K) * c * (dY G).coeff (1 - p, -p) := by rw [e1, coeff_single_mul_add]
    have c2 : (single ((p, p).1, (p, p).2 - 1) (((p, p).2 : K) * c) * dX G).coeff (0, 0)
        = ((p, p).2 : K) * c * (dX G).coeff (-p, 1 - p) := by rw [e2, coeff_single_mul_add]
    rw [c1, c2, dY_coeff_at, dX_coeff_at] at h1
    simp at h1
    ring_nf at h1
    simp at h1
  · intro hne
    have hpq' : (p : K) - q ≠ 0 := by
      rw [← Rat.cast_sub]; exact_mod_cast sub_ne_zero.mpr hne
    refine ⟨single (1 - p, 1 - q) (c * ((p : K) - q))⁻¹, ?_⟩
    unfold jac
    rw [dX_single, dY_single, dX_single, dY_single, single_mul_single, single_mul_single]
    have e1 : ((p, q).1 - 1, (p, q).2) + ((1 - p, 1 - q).1, (1 - p, 1 - q).2 - 1) = 0 := by
      ext <;> simp <;> ring
    have e2 : ((p, q).1, (p, q).2 - 1) + ((1 - p, 1 - q).1 - 1, (1 - p, 1 - q).2) = 0 := by
      ext <;> simp <;> ring
    rw [e1, e2, ← single_sub, one_def]
    congr 1
    simp only
    push_cast
    field_simp
    ring
  · intro hne a ha
    simp only [Prod.mk.injEq] at ha
    apply hne
    have ha0 : a ≠ 0 := by rintro rfl; simp at ha
    exact mul_left_cancel₀ ha0 (ha.1.trans ha.2.symm)
  · intro h heq
    subst heq
    have hp : p ≠ 0 := by rintro rfl; exact hpq rfl
    apply h (-1 / p)
    simp only [Prod.mk.injEq]
    constructor <;> field_simp

end OMA.X191w4B

theorem OMA.solution : type_of% @OMA.S_mo_71029.main :=
  ⟨fun F G c => OMA.X191w4B.part1 F G c,
   fun F G P Q h hX hY => OMA.X191w4B.part2 F G P Q h hX hY,
   fun F G h c n => OMA.X191w4B.part3 F G h c n,
   fun p q c hc hpq => OMA.X191w4B.part4 p q c hc hpq⟩
