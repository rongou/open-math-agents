import OMAStatements.S_mo_486776
import Mathlib.RingTheory.PowerSeries.Basic
import Mathlib.RingTheory.PowerSeries.Derivative
import Mathlib.RingTheory.PowerSeries.Inverse
import Mathlib.Algebra.MonoidAlgebra.Basic
import Mathlib.Algebra.MonoidAlgebra.MapDomain
import Mathlib.Algebra.MonoidAlgebra.Module
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

namespace MO486776

open Finset

/-! ## Part 1: TASEP ladder representation of `b` and 2D quadrant walk -/

lemma sum_range_eq_zero_add_Ico {α : Type*} [AddCommMonoid α] (f : ℕ → α) {n : ℕ} (h : 0 < n) :
    ∑ i ∈ Finset.range n, f i = f 0 + ∑ i ∈ Finset.Ico 1 n, f i := by
  rw [Finset.range_eq_Ico, Finset.sum_eq_sum_Ico_succ_bot h]

def stepD (v : ℕ → ℤ) (k : ℕ) : ℤ :=
  if k = 0 then v 0 else v k + v (k - 1)

def stepE (v : ℕ → ℤ) (k : ℕ) : ℤ :=
  v k + v (k + 1)

lemma stepE_stepD (v : ℕ → ℤ) (k : ℕ) :
    stepE (stepD v) k = stepD v k + stepE v k := by
  cases k <;> simp [stepD, stepE] <;> ring

lemma stepE_add (u v : ℕ → ℤ) (k : ℕ) :
    stepE (fun j => u j + v j) k = stepE u k + stepE v k := by
  simp [stepE]; ring

lemma stepE_sum {ι : Type*} (s : Finset ι) (f : ι → ℕ → ℤ) (k : ℕ) :
    stepE (fun j => ∑ i ∈ s, f i j) k = ∑ i ∈ s, stepE (f i) k := by
  simp [stepE, Finset.sum_add_distrib]

lemma stepE_iter_stepD (m : ℕ) (v : ℕ → ℤ) :
    stepE^[m] (stepD v) = fun k => stepD v k + ∑ j ∈ range m, stepE^[j + 1] v k := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Function.iterate_succ_apply', ih]; funext k
    simp only [stepE_add, stepE_stepD, stepE_sum, Finset.sum_range_succ',
      Function.iterate_succ_apply', Function.iterate_zero_apply]
    ring

def vec : ℕ → ℕ → ℤ
  | 0 => fun k => if k = 0 then 1 else 0
  | n + 1 =>
    if (n + 1) % 2 = 0 then stepE (vec ((n + 1) / 2))
    else stepD (vec ((n + 1) / 2))

lemma vec_two_mul (k : ℕ) : vec (2 * k) = stepE (vec k) := by
  rcases k with _ | k
  · funext k; cases k <;> simp [stepE, vec]
  rw [show 2 * (k + 1) = 2 * k + 1 + 1 by ring, vec]
  simp [show (2 * k + 1 + 1) / 2 = k + 1 by omega, show (2 * k + 1 + 1) % 2 = 0 by omega]

lemma vec_two_mul_add_one (k : ℕ) : vec (2 * k + 1) = stepD (vec k) := by
  conv_lhs => unfold vec
  have hmod : (2 * k + 1) % 2 ≠ 0 := by omega
  have hdiv : (2 * k + 1) / 2 = k := by omega
  simp [hmod, hdiv]

lemma vec_pow_two_mul (m k : ℕ) : vec (2 ^ m * k) = stepE^[m] (vec k) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [pow_succ', mul_assoc, vec_two_mul, ih, Function.iterate_succ_apply']

def b (n : ℕ) : ℤ := vec n 0

lemma b_zero : b 0 = 1 := by
  simp [b, vec]

lemma b_rec (m k : ℕ) :
    b (2 ^ m * (2 * k + 1)) = ∑ j ∈ Finset.range (m + 1), b (2 ^ j * k) := by
  simp only [b]
  rw [vec_pow_two_mul, vec_two_mul_add_one, stepE_iter_stepD, Finset.sum_range_succ']
  simp [stepD, vec_pow_two_mul, add_comm]

def walk : ℕ → ℕ → ℕ → ℚ
  | 0, i, j => if i = 0 ∧ j = 0 then 1 else 0
  | n + 1, i, j =>
      (walk n i j + walk n (i + 1) j + walk n i (j + 1) + walk n (i + 1) (j + 1)) +
      (walk n i j + (if i = 0 then 0 else walk n (i - 1) j) +
        (if j = 0 then 0 else walk n i (j - 1)) +
        (if i = 0 ∨ j = 0 then 0 else walk n (i - 1) (j - 1)))

lemma walk_eq_zero_of_lt (n : ℕ) : ∀ i j : ℕ, n < i ∨ n < j → walk n i j = 0 := by
  induction n with
  | zero => intro i j h; simp [walk]; omega
  | succ n ih =>
    intro i j h; rw [walk, ih i j (by omega), ih (i + 1) j (by omega), ih i (j + 1) (by omega),
      ih (i + 1) (j + 1) (by omega)]
    split_ifs <;> simp [ih _ _ (show n < i - 1 ∨ n < j - 1 by omega), ih _ _ (show n < i ∨ n < j - 1 by omega),
      ih _ _ (show n < i - 1 ∨ n < j by omega)]

lemma walk_symm (n : ℕ) : ∀ i j : ℕ, walk n i j = walk n j i := by
  induction n with
  | zero => simp [walk, and_comm]
  | succ n ih => intro i j; simp only [walk, ih, or_comm]; ring

lemma sum_range_two_mul {α : Type*} [AddCommMonoid α] (f : ℕ → α) (m : ℕ) :
    ∑ k ∈ Finset.range (2 * m), f k = ∑ k ∈ Finset.range m, (f (2 * k) + f (2 * k + 1)) := by
  induction m with
  | zero => simp
  | succ m ih => rw [mul_add, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, ih, add_assoc]

lemma sum_vec_mul_eq_walk (n : ℕ) : ∀ i j : ℕ,
    ∑ k ∈ Finset.range (2 ^ n), (vec k i : ℚ) * (vec k j : ℚ) = walk n i j := by
  induction n with
  | zero =>
    intro i j
    simp only [pow_zero, Finset.range_one, Finset.sum_singleton, vec, walk]
    by_cases hi : i = 0 <;> by_cases hj : j = 0 <;> simp [hi, hj]
  | succ n ih =>
    intro i j
    rw [pow_succ', sum_range_two_mul]
    have hterm : ∀ k : ℕ,
        (vec (2 * k) i : ℚ) * (vec (2 * k) j : ℚ) +
        (vec (2 * k + 1) i : ℚ) * (vec (2 * k + 1) j : ℚ) =
        ((vec k i : ℚ) * (vec k j : ℚ) + (vec k (i + 1) : ℚ) * (vec k j : ℚ) +
         (vec k i : ℚ) * (vec k (j + 1) : ℚ) + (vec k (i + 1) : ℚ) * (vec k (j + 1) : ℚ)) +
        ((vec k i : ℚ) * (vec k j : ℚ) +
         (if i = 0 then (0 : ℚ) else (vec k (i - 1) : ℚ) * (vec k j : ℚ)) +
         (if j = 0 then (0 : ℚ) else (vec k i : ℚ) * (vec k (j - 1) : ℚ)) +
         (if i = 0 ∨ j = 0 then (0 : ℚ) else (vec k (i - 1) : ℚ) * (vec k (j - 1) : ℚ))) := by
      intro k
      rw [vec_two_mul, vec_two_mul_add_one]
      simp only [stepE, stepD, Int.cast_add]
      by_cases hi : i = 0 <;> by_cases hj : j = 0 <;> simp [hi, hj] <;> ring
    simp only [hterm, Finset.sum_add_distrib, Finset.sum_ite_irrel, Finset.sum_const_zero, ih, walk]

lemma sum_b_sq_eq_walk (n : ℕ) :
    ∑ i ∈ Finset.range (2 ^ n), (b i : ℚ) ^ 2 = walk n 0 0 := by
  have h := sum_vec_mul_eq_walk n 0 0
  simpa [b, sq] using h

lemma walk_zero_zero_zero : walk 0 0 0 = 1 := by simp [walk]

lemma walk_one_zero_zero : walk 1 0 0 = 2 := by
  simp [walk]
  norm_num

/-! ## Part 2: Laurent polynomial rings `L1`, `L2` and the `S_3` orbit functional equation -/

abbrev L1 := AddMonoidAlgebra ℚ ℤ
abbrev L2 := AddMonoidAlgebra ℚ (ℤ × ℤ)

noncomputable def x1 (k : ℤ) : L1 := AddMonoidAlgebra.single k (1 : ℚ)
noncomputable def xy2 (i j : ℤ) : L2 := AddMonoidAlgebra.single (i, j) (1 : ℚ)

lemma x1_zero : x1 0 = 1 := rfl
lemma x1_mul (a b : ℤ) : x1 a * x1 b = x1 (a + b) := by
  unfold x1
  rw [AddMonoidAlgebra.single_mul_single, one_mul]

lemma xy2_mul (a b c d : ℤ) : xy2 a b * xy2 c d = xy2 (a + c) (b + d) := by
  unfold xy2
  rw [AddMonoidAlgebra.single_mul_single, one_mul]
  rfl

lemma coeff_single_mul {M : Type*} [AddCommGroup M] [DecidableEq M] (m : M) (r : ℚ)
    (f : AddMonoidAlgebra ℚ M) (k : M) :
    (AddMonoidAlgebra.single m r * f).coeff k = r * f.coeff (k - m) := by
  rw [AddMonoidAlgebra.coeff_single_mul_apply, neg_add_eq_sub]

lemma coeff_sum {ι M : Type*} [AddCommGroup M] (s : Finset ι) (f : ι → AddMonoidAlgebra ℚ M)
    (k : M) : (∑ i ∈ s, f i).coeff k = ∑ i ∈ s, (f i).coeff k := by
  simp

def homInl : ℤ →+ ℤ × ℤ where
  toFun i := (i, 0)
  map_zero' := rfl
  map_add' _ _ := by ext <;> simp

def homInr : ℤ →+ ℤ × ℤ where
  toFun j := (0, j)
  map_zero' := rfl
  map_add' _ _ := by ext <;> simp

def homNeg : ℤ →+ ℤ where
  toFun i := -i
  map_zero' := by simp
  map_add' _ _ := by ring

def homPhi : ℤ × ℤ →+ ℤ × ℤ where
  toFun p := (-p.1, p.2 - p.1)
  map_zero' := by ext <;> simp
  map_add' p q := by ext <;> dsimp <;> ring

def homPsi : ℤ × ℤ →+ ℤ × ℤ where
  toFun p := (p.1 - p.2, -p.2)
  map_zero' := by ext <;> simp
  map_add' p q := by ext <;> dsimp <;> ring

noncomputable def embQ1 : ℚ →+* L1 := AddMonoidAlgebra.singleZeroRingHom
noncomputable def embX : L1 →+* L2 := AddMonoidAlgebra.mapDomainRingHom ℚ homInl
noncomputable def embY : L1 →+* L2 := AddMonoidAlgebra.mapDomainRingHom ℚ homInr
noncomputable def invX1 : L1 →+* L1 := AddMonoidAlgebra.mapDomainRingHom ℚ homNeg
noncomputable def phi2 : L2 →+* L2 := AddMonoidAlgebra.mapDomainRingHom ℚ homPhi
noncomputable def psi2 : L2 →+* L2 := AddMonoidAlgebra.mapDomainRingHom ℚ homPsi

noncomputable def embQ1_ps : PowerSeries ℚ →+* PowerSeries L1 := PowerSeries.map embQ1
noncomputable def embX_ps : PowerSeries L1 →+* PowerSeries L2 := PowerSeries.map embX
noncomputable def embY_ps : PowerSeries L1 →+* PowerSeries L2 := PowerSeries.map embY
noncomputable def invX1_ps : PowerSeries L1 →+* PowerSeries L1 := PowerSeries.map invX1
noncomputable def phi2_ps : PowerSeries L2 →+* PowerSeries L2 := PowerSeries.map phi2
noncomputable def psi2_ps : PowerSeries L2 →+* PowerSeries L2 := PowerSeries.map psi2

lemma embX_single (i : ℤ) (r : ℚ) :
    embX (AddMonoidAlgebra.single i r) = AddMonoidAlgebra.single (i, 0) r := by
  rw [embX, AddMonoidAlgebra.mapDomainRingHom_apply, AddMonoidAlgebra.mapDomain_single]
  rfl

lemma embY_single (j : ℤ) (r : ℚ) :
    embY (AddMonoidAlgebra.single j r) = AddMonoidAlgebra.single (0, j) r := by
  rw [embY, AddMonoidAlgebra.mapDomainRingHom_apply, AddMonoidAlgebra.mapDomain_single]
  rfl

lemma invX1_single (i : ℤ) (r : ℚ) :
    invX1 (AddMonoidAlgebra.single i r) = AddMonoidAlgebra.single (-i) r := by
  rw [invX1, AddMonoidAlgebra.mapDomainRingHom_apply, AddMonoidAlgebra.mapDomain_single]
  rfl

lemma phi2_single (i j : ℤ) (r : ℚ) :
    phi2 (AddMonoidAlgebra.single (i, j) r) = AddMonoidAlgebra.single (-i, j - i) r := by
  rw [phi2, AddMonoidAlgebra.mapDomainRingHom_apply, AddMonoidAlgebra.mapDomain_single]
  rfl

lemma psi2_single (i j : ℤ) (r : ℚ) :
    psi2 (AddMonoidAlgebra.single (i, j) r) = AddMonoidAlgebra.single (i - j, -j) r := by
  rw [psi2, AddMonoidAlgebra.mapDomainRingHom_apply, AddMonoidAlgebra.mapDomain_single]
  rfl

lemma embX_x1 (i : ℤ) : embX (x1 i) = xy2 i 0 := embX_single i 1
lemma invX1_x1 (i : ℤ) : invX1 (x1 i) = x1 (-i) := invX1_single i 1
lemma phi2_xy2 (i j : ℤ) : phi2 (xy2 i j) = xy2 (-i) (j - i) := phi2_single i j 1
lemma psi2_xy2 (i j : ℤ) : psi2 (xy2 i j) = xy2 (i - j) (-j) := psi2_single i j 1

lemma invX1_coeff (f : L1) (k : ℤ) : (invX1 f).coeff k = f.coeff (-k) := by
  induction f using AddMonoidAlgebra.induction_linear with
  | zero => simp
  | add f g hf hg => simp [hf, hg]
  | single i r =>
    rw [invX1_single, AddMonoidAlgebra.coeff_single, AddMonoidAlgebra.coeff_single,
      Finsupp.single_apply, Finsupp.single_apply]
    simp [neg_eq_iff_eq_neg]

lemma embX_coeff (f : L1) (a b : ℤ) :
    (embX f).coeff (a, b) = if b = 0 then f.coeff a else 0 := by
  induction f using AddMonoidAlgebra.induction_linear with
  | zero => simp
  | add f g hf hg => simp [hf, hg]; split_ifs <;> simp
  | single i r =>
    rw [embX_single, AddMonoidAlgebra.coeff_single, AddMonoidAlgebra.coeff_single,
      Finsupp.single_apply, Finsupp.single_apply]
    split_ifs <;> simp_all [Prod.ext_iff, eq_comm]

lemma embY_coeff (f : L1) (a b : ℤ) :
    (embY f).coeff (a, b) = if a = 0 then f.coeff b else 0 := by
  induction f using AddMonoidAlgebra.induction_linear with
  | zero => simp
  | add f g hf hg => simp [hf, hg]; split_ifs <;> simp
  | single i r =>
    rw [embY_single, AddMonoidAlgebra.coeff_single, AddMonoidAlgebra.coeff_single,
      Finsupp.single_apply, Finsupp.single_apply]
    split_ifs <;> simp_all [Prod.ext_iff, eq_comm]

lemma embQ1_apply (r : ℚ) : embQ1 r = AddMonoidAlgebra.single 0 r := rfl

lemma embX_smul (q : ℚ) (f : L1) : embX (q • f) = q • embX f := map_rat_smul embX q f

lemma phi2_comp_embY : phi2.comp embY = embY := by
  refine RingHom.ext fun f => ?_
  induction f using AddMonoidAlgebra.induction_linear with
  | zero => simp
  | add f g hf hg =>
    dsimp only [RingHom.comp_apply] at hf hg ⊢
    rw [map_add, map_add, hf, hg]
  | single j r =>
    simp only [RingHom.comp_apply, embY_single, phi2_single, neg_zero, sub_zero]

lemma psi2_comp_embX : psi2.comp embX = embX := by
  refine RingHom.ext fun f => ?_
  induction f using AddMonoidAlgebra.induction_linear with
  | zero => simp
  | add f g hf hg =>
    dsimp only [RingHom.comp_apply] at hf hg ⊢
    rw [map_add, map_add, hf, hg]
  | single i r =>
    simp only [RingHom.comp_apply, embX_single, psi2_single, sub_zero, neg_zero]

lemma phi2_comp_embX_eq_psi2_comp_embY : phi2.comp embX = psi2.comp embY := by
  refine RingHom.ext fun f => ?_
  induction f using AddMonoidAlgebra.induction_linear with
  | zero => simp
  | add f g hf hg =>
    dsimp only [RingHom.comp_apply] at hf hg ⊢
    rw [map_add, map_add, map_add, map_add, hf, hg]
  | single i r =>
    simp only [RingHom.comp_apply, embX_single, embY_single, phi2_single, psi2_single, zero_sub]

lemma phi2_ps_embY (F : PowerSeries L1) : phi2_ps (embY_ps F) = embY_ps F := by
  refine PowerSeries.ext fun n => ?_
  simp only [phi2_ps, embY_ps, PowerSeries.coeff_map]
  exact congrFun (congrArg DFunLike.coe phi2_comp_embY) (PowerSeries.coeff n F)

lemma psi2_ps_embX (F : PowerSeries L1) : psi2_ps (embX_ps F) = embX_ps F := by
  refine PowerSeries.ext fun n => ?_
  simp only [psi2_ps, embX_ps, PowerSeries.coeff_map]
  exact congrFun (congrArg DFunLike.coe psi2_comp_embX) (PowerSeries.coeff n F)

lemma phi2_ps_embX_eq_psi2_ps_embY (F : PowerSeries L1) :
    phi2_ps (embX_ps F) = psi2_ps (embY_ps F) := by
  refine PowerSeries.ext fun n => ?_
  simp only [phi2_ps, psi2_ps, embX_ps, embY_ps, PowerSeries.coeff_map]
  exact congrFun (congrArg DFunLike.coe phi2_comp_embX_eq_psi2_comp_embY) (PowerSeries.coeff n F)

noncomputable def W2_coeff (n : ℕ) : L2 :=
  ∑ i ∈ Finset.range (n + 1), ∑ j ∈ Finset.range (n + 1),
    AddMonoidAlgebra.single ((i : ℤ), (j : ℤ)) (walk n i j)

noncomputable def W1_coeff (n : ℕ) : L1 :=
  ∑ i ∈ Finset.range (n + 1), AddMonoidAlgebra.single (i : ℤ) (walk n i 0)

noncomputable def Wd_coeff (n : ℕ) : L1 :=
  ∑ i ∈ Finset.range (n + 1), AddMonoidAlgebra.single (-(i : ℤ)) (walk n i i)

lemma W2_coeff_apply (n : ℕ) (a b : ℤ) :
    (W2_coeff n).coeff (a, b) =
      if 0 ≤ a ∧ 0 ≤ b then walk n a.toNat b.toNat else 0 := by
  simp only [W2_coeff, coeff_sum, AddMonoidAlgebra.coeff_single, Finsupp.single_apply]
  split_ifs with h
  · obtain ⟨ha, hb⟩ := h
    lift a to ℕ using ha
    lift b to ℕ using hb
    simp only [Prod.mk.injEq, Nat.cast_inj, ite_and, Finset.sum_ite_irrel, Finset.sum_const_zero,
      Finset.sum_ite_eq', Finset.mem_range, Int.toNat_natCast]
    split_ifs <;> first | rfl | exact (walk_eq_zero_of_lt _ _ _ (by omega)).symm
  · exact Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun j _ => if_neg (by simp; omega)

lemma W1_coeff_apply (n : ℕ) (a : ℤ) :
    (W1_coeff n).coeff a = if 0 ≤ a then walk n a.toNat 0 else 0 := by
  simp only [W1_coeff, coeff_sum, AddMonoidAlgebra.coeff_single, Finsupp.single_apply]
  split_ifs with ha
  · lift a to ℕ using ha
    simp only [Nat.cast_inj, Finset.sum_ite_eq', Finset.mem_range, Int.toNat_natCast]
    split_ifs <;> first | rfl | exact (walk_eq_zero_of_lt _ _ _ (by omega)).symm
  · exact Finset.sum_eq_zero fun i _ => if_neg (by omega)

lemma Wd_coeff_apply (n : ℕ) (a : ℤ) :
    (Wd_coeff n).coeff a = if a ≤ 0 then walk n (-a).toNat (-a).toNat else 0 := by
  simp only [Wd_coeff, coeff_sum, AddMonoidAlgebra.coeff_single, Finsupp.single_apply]
  split_ifs with ha
  · obtain ⟨k, rfl⟩ : ∃ k : ℕ, a = -k := ⟨(-a).toNat, by omega⟩
    simp only [neg_inj, neg_neg, Nat.cast_inj, Finset.sum_ite_eq', Finset.mem_range, Int.toNat_natCast]
    split_ifs <;> first | rfl | exact (walk_eq_zero_of_lt _ _ _ (by omega)).symm
  · exact Finset.sum_eq_zero fun i _ => if_neg (by omega)

noncomputable def W2 : PowerSeries L2 := PowerSeries.mk W2_coeff
noncomputable def W1 : PowerSeries L1 := PowerSeries.mk W1_coeff
noncomputable def W0 : PowerSeries ℚ := PowerSeries.mk (fun n => walk n 0 0)
noncomputable def Wd : PowerSeries L1 := PowerSeries.mk Wd_coeff

noncomputable def stepPoly : L2 :=
  (1 + xy2 1 0) * (1 + xy2 0 1) * (1 + xy2 (-1) (-1))

noncomputable def Kr : PowerSeries L2 :=
  1 - PowerSeries.X * PowerSeries.C stepPoly

noncomputable def R1 : PowerSeries L1 :=
  PowerSeries.X * PowerSeries.C (1 + x1 1) * W1 -
    PowerSeries.X * PowerSeries.C (embQ1 (1 / 2 : ℚ)) * embQ1_ps W0

lemma stepPoly_expand :
    stepPoly = 2 * xy2 0 0 + xy2 1 0 + xy2 (-1) 0 + xy2 0 1 + xy2 0 (-1) +
      xy2 1 1 + xy2 (-1) (-1) := by
  unfold stepPoly
  have h1 : (1 : L2) = xy2 0 0 := rfl
  rw [h1]
  simp only [add_mul, mul_add, xy2_mul]
  norm_num
  ring

lemma xy2_11_mul_stepPoly :
    xy2 1 1 * stepPoly =
      xy2 0 0 + xy2 1 0 + xy2 0 1 + xy2 1 1 + xy2 1 1 + xy2 2 1 + xy2 1 2 + xy2 2 2 := by
  rw [stepPoly_expand]
  simp only [mul_add, mul_left_comm (xy2 1 1) (2 : L2), xy2_mul]
  norm_num
  ring

lemma phi2_stepPoly : phi2 stepPoly = stepPoly := by
  rw [stepPoly_expand]
  simp only [map_add, map_mul, map_ofNat, phi2_xy2]
  norm_num
  abel

lemma psi2_stepPoly : psi2 stepPoly = stepPoly := by
  rw [stepPoly_expand]
  simp only [map_add, map_mul, map_ofNat, psi2_xy2]
  norm_num
  abel

lemma phi2_ps_Kr : phi2_ps Kr = Kr := by
  unfold Kr
  simp [phi2_ps, PowerSeries.map_X, PowerSeries.map_C, phi2_stepPoly]

lemma psi2_ps_Kr : psi2_ps Kr = Kr := by
  unfold Kr
  simp [psi2_ps, PowerSeries.map_X, PowerSeries.map_C, psi2_stepPoly]

lemma R1_coeff_zero : PowerSeries.coeff 0 R1 = 0 := by
  unfold R1
  simp [mul_assoc, PowerSeries.coeff_zero_X_mul]

lemma R1_coeff_succ (n : ℕ) :
    PowerSeries.coeff (n + 1) R1 =
      (1 + x1 1) * W1_coeff n - AddMonoidAlgebra.single 0 ((1 / 2 : ℚ) * walk n 0 0) := by
  unfold R1
  rw [map_sub, mul_assoc, mul_assoc, PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_succ_X_mul,
      PowerSeries.coeff_C_mul, PowerSeries.coeff_C_mul]
  simp only [W1, W0, embQ1_ps, PowerSeries.coeff_map, PowerSeries.coeff_mk, embQ1_apply,
    AddMonoidAlgebra.single_mul_single, add_zero]

lemma R1_coeff_succ_apply (n : ℕ) (a : ℤ) :
    (PowerSeries.coeff (n + 1) R1).coeff a =
      (if 0 ≤ a then walk n a.toNat 0 else 0) +
      (if 1 ≤ a then walk n (a - 1).toNat 0 else 0) -
      (if a = 0 then (1 / 2 : ℚ) * walk n 0 0 else 0) := by
  rw [R1_coeff_succ, AddMonoidAlgebra.coeff_sub, Finsupp.sub_apply, add_mul, one_mul,
      AddMonoidAlgebra.coeff_add, Finsupp.add_apply, W1_coeff_apply]
  have hx1 : (x1 1 * W1_coeff n).coeff a = if 1 ≤ a then walk n (a - 1).toNat 0 else 0 := by
    unfold x1
    rw [coeff_single_mul, one_mul, W1_coeff_apply]
    by_cases h : 1 ≤ a
    · have h' : 0 ≤ a - 1 := by omega
      simp [h, h']
    · have h' : ¬(0 ≤ a - 1) := by omega
      simp [h, h']
  rw [hx1, AddMonoidAlgebra.coeff_single, Finsupp.single_apply]
  by_cases ha : a = 0
  · subst ha; simp
  · have hne : (0 : ℤ) ≠ a := fun h => ha h.symm
    simp [ha, hne]

lemma walk_func_eq :
    PowerSeries.C (xy2 1 1) * Kr * W2 =
      PowerSeries.C (xy2 1 1) - embX_ps R1 - embY_ps R1 := by
  refine PowerSeries.ext fun n => ?_
  cases n with
  | zero =>
    have hL : PowerSeries.coeff 0 (PowerSeries.C (xy2 1 1) * Kr * W2) = xy2 1 1 := by
      unfold Kr
      rw [mul_sub, mul_one, sub_mul, map_sub, PowerSeries.coeff_C_mul]
      have h2 : PowerSeries.C (xy2 1 1) * (PowerSeries.X * PowerSeries.C stepPoly) * W2 =
          PowerSeries.X * (PowerSeries.C (xy2 1 1 * stepPoly) * W2) := by
        rw [map_mul]; ring
      rw [h2, PowerSeries.coeff_zero_X_mul, sub_zero]
      simp only [W2, PowerSeries.coeff_mk, W2_coeff]
      simp [walk, xy2]
    have hR : PowerSeries.coeff 0 (PowerSeries.C (xy2 1 1) - embX_ps R1 - embY_ps R1) = xy2 1 1 := by
      simp only [map_sub, PowerSeries.coeff_C, ↓reduceIte, embX_ps, embY_ps, PowerSeries.coeff_map,
        R1_coeff_zero, map_zero, sub_zero]
    rw [hL, hR]
  | succ n =>
    have hL : PowerSeries.coeff (n + 1) (PowerSeries.C (xy2 1 1) * Kr * W2) =
        xy2 1 1 * W2_coeff (n + 1) - (xy2 1 1 * stepPoly) * W2_coeff n := by
      unfold Kr
      rw [mul_sub, mul_one, sub_mul, map_sub, PowerSeries.coeff_C_mul]
      have h2 : PowerSeries.C (xy2 1 1) * (PowerSeries.X * PowerSeries.C stepPoly) * W2 =
          PowerSeries.X * (PowerSeries.C (xy2 1 1 * stepPoly) * W2) := by
        rw [map_mul]; ring
      rw [h2, PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_C_mul]
      simp [W2, PowerSeries.coeff_mk]
    have hR : PowerSeries.coeff (n + 1) (PowerSeries.C (xy2 1 1) - embX_ps R1 - embY_ps R1) =
        -embX (PowerSeries.coeff (n + 1) R1) - embY (PowerSeries.coeff (n + 1) R1) := by
      simp [embX_ps, embY_ps, PowerSeries.coeff_C, PowerSeries.coeff_map]
    rw [hL, hR]
    apply AddMonoidAlgebra.ext
    ext ⟨a, b⟩
    rw [AddMonoidAlgebra.coeff_sub, Finsupp.sub_apply, AddMonoidAlgebra.coeff_sub,
        Finsupp.sub_apply, AddMonoidAlgebra.coeff_neg, Finsupp.neg_apply,
        embX_coeff, embY_coeff, xy2_11_mul_stepPoly]
    simp only [add_mul, AddMonoidAlgebra.coeff_add, Finsupp.add_apply]
    have hm : ∀ i j : ℤ, (xy2 i j * W2_coeff n).coeff (a, b) =
        if 0 ≤ a - i ∧ 0 ≤ b - j then walk n (a - i).toNat (b - j).toNat else 0 := by
      intro i j
      unfold xy2
      rw [coeff_single_mul, one_mul]
      simpa using W2_coeff_apply n (a - i) (b - j)
    have hmain : (xy2 1 1 * W2_coeff (n + 1)).coeff (a, b) =
        if 0 ≤ a - 1 ∧ 0 ≤ b - 1 then walk (n + 1) (a - 1).toNat (b - 1).toNat else 0 := by
      unfold xy2
      rw [coeff_single_mul, one_mul]
      simpa using W2_coeff_apply (n + 1) (a - 1) (b - 1)
    rw [hmain, hm 0 0, hm 1 0, hm 0 1, hm 1 1, hm 2 1, hm 1 2, hm 2 2,
        R1_coeff_succ_apply, R1_coeff_succ_apply]
    by_cases ha0 : a < 0
    · have ha1 : ¬(0 ≤ a) := by omega
      have ha2 : ¬(0 ≤ a - 1) := by omega
      have ha3 : ¬(0 ≤ a - 2) := by omega
      have ha4 : ¬(1 ≤ a) := by omega
      have ha4' : ¬(2 ≤ a) := by omega
      have ha5 : a ≠ 0 := by omega
      simp [sub_zero, ha1, ha2, ha3, ha4, ha4', ha5]
    · by_cases hb0 : b < 0
      · have hb1 : ¬(0 ≤ b) := by omega
        have hb2 : ¬(0 ≤ b - 1) := by omega
        have hb3 : ¬(0 ≤ b - 2) := by omega
        have hb4 : ¬(1 ≤ b) := by omega
        have hb4' : ¬(2 ≤ b) := by omega
        have hb5 : b ≠ 0 := by omega
        simp [sub_zero, hb1, hb2, hb3, hb4, hb4', hb5]
      · by_cases ha : a = 0
        · subst ha
          by_cases hb : b = 0
          · subst hb
            simp only [sub_zero, le_refl, and_self, ↓reduceIte]
            have h1 : ¬(0 ≤ (0 : ℤ) - 1) := by omega
            have h2 : ¬(0 ≤ (0 : ℤ) - 2) := by omega
            have h3 : ¬((1 : ℤ) ≤ 0) := by omega
            simp [h1, h2, h3]
            ring
          · have hbpos : 1 ≤ b := by omega
            have hbn0 : 0 ≤ b := by omega
            have hbm1 : 0 ≤ b - 1 := by omega
            have ha1 : ¬(0 ≤ (0 : ℤ) - 1) := by omega
            have ha2 : ¬(0 ≤ (0 : ℤ) - 2) := by omega
            simp [ha1, ha2, hb, hbpos, hbn0, hbm1, walk_symm]
        · by_cases hb : b = 0
          · subst hb
            have hapos : 1 ≤ a := by omega
            have han0 : 0 ≤ a := by omega
            have ham1 : 0 ≤ a - 1 := by omega
            have hb1 : ¬(0 ≤ (0 : ℤ) - 1) := by omega
            have hb2 : ¬(0 ≤ (0 : ℤ) - 2) := by omega
            simp [hb1, hb2, ha, hapos, han0, ham1]
          · -- Interior case: a ≥ 1, b ≥ 1
            have ha1 : 0 ≤ a - 1 := by omega
            have hb1 : 0 ≤ b - 1 := by omega
            have han0 : 0 ≤ a := by omega
            have hbn0 : 0 ≤ b := by omega
            set i : ℕ := (a - 1).toNat
            set j : ℕ := (b - 1).toNat
            have hi_eq : (i : ℤ) = a - 1 := Int.toNat_of_nonneg ha1
            have hj_eq : (j : ℤ) = b - 1 := Int.toNat_of_nonneg hb1
            have ha_toNat : a.toNat = i + 1 := by omega
            have hb_toNat : b.toNat = j + 1 := by omega
            have ham2_toNat : i ≠ 0 → (a - 2).toNat = i - 1 := fun _ => by omega
            have hbm2_toNat : j ≠ 0 → (b - 2).toNat = j - 1 := fun _ => by omega
            simp only [ha, hb, ha1, hb1, han0, hbn0, sub_zero, and_self, ↓reduceIte,
              ha_toNat, hb_toNat]
            rw [walk]
            by_cases hi0 : i = 0 <;> by_cases hj0 : j = 0
            · have h2a : ¬(0 ≤ a - 2) := by omega
              have h2b : ¬(0 ≤ b - 2) := by omega
              simp only [hi0, hj0, h2a, h2b, and_false, false_and, or_self, ↓reduceIte]
              ring
            · have h2a : ¬(0 ≤ a - 2) := by omega
              have h2b : 0 ≤ b - 2 := by omega
              simp only [hi0, hj0, h2a, h2b, and_self, and_false, false_and, true_or, ↓reduceIte,
                hbm2_toNat hj0]
              ring
            · have h2a : 0 ≤ a - 2 := by omega
              have h2b : ¬(0 ≤ b - 2) := by omega
              simp only [hi0, hj0, h2a, h2b, and_self, and_false, false_and, or_true, ↓reduceIte,
                ham2_toNat hi0]
              ring
            · have h2a : 0 ≤ a - 2 := by omega
              have h2b : 0 ≤ b - 2 := by omega
              simp only [hi0, hj0, h2a, h2b, and_self, or_self, ↓reduceIte,
                ham2_toNat hi0, hbm2_toNat hj0]
              ring

lemma orbit_sum_eq :
    Kr * (PowerSeries.C (xy2 1 1) * W2 - PowerSeries.C (xy2 (-1) 0) * phi2_ps W2 +
      PowerSeries.C (xy2 0 (-1)) * psi2_ps W2) =
    PowerSeries.C (xy2 1 1 - xy2 (-1) 0 + xy2 0 (-1)) - 2 * embX_ps R1 := by
  have h1 := walk_func_eq
  have h2 := congrArg phi2_ps walk_func_eq
  have h3 := congrArg psi2_ps walk_func_eq
  have hphiC : phi2_ps (PowerSeries.C (xy2 1 1)) = PowerSeries.C (xy2 (-1) 0) := by
    simp [phi2_ps, PowerSeries.map_C, phi2_xy2]
  have hpsiC : psi2_ps (PowerSeries.C (xy2 1 1)) = PowerSeries.C (xy2 0 (-1)) := by
    simp [psi2_ps, PowerSeries.map_C, psi2_xy2]
  simp only [map_mul, map_sub, hphiC, hpsiC, phi2_ps_Kr, psi2_ps_Kr,
    phi2_ps_embY, psi2_ps_embX, phi2_ps_embX_eq_psi2_ps_embY] at h2 h3
  simp only [map_add, map_sub]
  linear_combination h1 - h2 + h3

/-! ## Part 3: `[y^0]` extraction `ctY`, central-binomial ODE Lemma A, and `[x^0]` extraction -/

noncomputable def singleL1 (i : ℤ) : ℚ →ₗ[ℚ] L1 where
  toFun r := AddMonoidAlgebra.single i r
  map_add' r s := by
    apply AddMonoidAlgebra.ext; apply Finsupp.ext; intro k
    simp only [AddMonoidAlgebra.coeff_add, Finsupp.add_apply, AddMonoidAlgebra.coeff_single,
      Finsupp.single_apply]
    split_ifs <;> ring
  map_smul' c r := by
    apply AddMonoidAlgebra.ext; apply Finsupp.ext; intro k
    simp only [AddMonoidAlgebra.coeff_smul, Finsupp.smul_apply, AddMonoidAlgebra.coeff_single,
      Finsupp.single_apply, smul_eq_mul, RingHom.id_apply]
    split_ifs <;> ring

noncomputable def ctY2 (f : L2) : L1 :=
  Finsupp.lsum ℚ (fun p : ℤ × ℤ => if p.2 = 0 then singleL1 p.1 else 0) f.coeff

lemma ctY2_zero : ctY2 0 = 0 := by simp [ctY2]

lemma ctY2_add (f g : L2) : ctY2 (f + g) = ctY2 f + ctY2 g := by
  simp [ctY2, AddMonoidAlgebra.coeff_add, map_add]

lemma ctY2_sub (f g : L2) : ctY2 (f - g) = ctY2 f - ctY2 g := by
  simp [ctY2, AddMonoidAlgebra.coeff_sub, map_sub]

lemma ctY2_sum {ι : Type*} (s : Finset ι) (f : ι → L2) :
    ctY2 (∑ i ∈ s, f i) = ∑ i ∈ s, ctY2 (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ctY2_zero
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, ctY2_add, ih, Finset.sum_insert ha]

lemma ctY2_single (i j : ℤ) (r : ℚ) :
    ctY2 (AddMonoidAlgebra.single (i, j) r) =
      if j = 0 then AddMonoidAlgebra.single i r else 0 := by
  unfold ctY2
  rw [AddMonoidAlgebra.coeff_single, Finsupp.lsum_single]
  split_ifs <;> rfl

lemma ctY2_embX_mul (g : L1) (f : L2) : ctY2 (embX g * f) = g * ctY2 f := by
  induction g using AddMonoidAlgebra.induction_linear with
  | zero => simp [ctY2_zero]
  | add g₁ g₂ h₁ h₂ => rw [map_add, add_mul, ctY2_add, h₁, h₂, add_mul]
  | single i r =>
    induction f using AddMonoidAlgebra.induction_linear with
    | zero => simp [ctY2_zero]
    | add f₁ f₂ h₁ h₂ => rw [mul_add, ctY2_add, h₁, h₂, ctY2_add, mul_add]
    | single p s =>
      rcases p with ⟨a, b⟩
      rw [embX_single, AddMonoidAlgebra.single_mul_single, ctY2_single, ctY2_single]
      simp only [Prod.mk_add_mk, zero_add]
      split_ifs with hb
      · rw [AddMonoidAlgebra.single_mul_single]
      · simp

noncomputable def ctY_ps (F : PowerSeries L2) : PowerSeries L1 :=
  PowerSeries.mk (fun n => ctY2 (PowerSeries.coeff n F))

lemma ctY_ps_add (F G : PowerSeries L2) : ctY_ps (F + G) = ctY_ps F + ctY_ps G := by
  refine PowerSeries.ext fun n => ?_; simp [ctY_ps, PowerSeries.coeff_mk, ctY2_add]

lemma ctY_ps_sub (F G : PowerSeries L2) : ctY_ps (F - G) = ctY_ps F - ctY_ps G := by
  refine PowerSeries.ext fun n => ?_; simp [ctY_ps, PowerSeries.coeff_mk, ctY2_sub]

lemma ctY_ps_embX_mul (G : PowerSeries L1) (F : PowerSeries L2) :
    ctY_ps (embX_ps G * F) = G * ctY_ps F := by
  refine PowerSeries.ext fun n => ?_
  simp only [ctY_ps, embX_ps, PowerSeries.coeff_mk, PowerSeries.coeff_mul, PowerSeries.coeff_map]
  rw [ctY2_sum]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [ctY2_embX_mul]

lemma ctY_ps_one : ctY_ps 1 = 1 := by
  refine PowerSeries.ext fun n => ?_
  cases n with
  | zero =>
    simp only [ctY_ps, PowerSeries.coeff_mk, PowerSeries.coeff_zero_eq_constantCoeff, map_one]
    change ctY2 (AddMonoidAlgebra.single (0, 0) 1) = AddMonoidAlgebra.single 0 1
    simp [ctY2_single]
  | succ n =>
    simp [ctY_ps, PowerSeries.coeff_mk, ctY2_zero]

lemma ctY_ps_C_xy11_W2 : ctY_ps (PowerSeries.C (xy2 1 1) * W2) = 0 := by
  refine PowerSeries.ext fun n => ?_
  simp only [ctY_ps, W2, PowerSeries.coeff_mk, PowerSeries.coeff_C_mul, map_zero]
  unfold W2_coeff xy2
  rw [Finset.mul_sum, ctY2_sum]
  refine Finset.sum_eq_zero fun i _ => ?_
  rw [Finset.mul_sum, ctY2_sum]
  refine Finset.sum_eq_zero fun j _ => ?_
  rw [AddMonoidAlgebra.single_mul_single, ctY2_single]
  have hne : (1 : ℤ) + (j : ℤ) ≠ 0 := by omega
  simp [hne]

lemma ctY_ps_C_xy0m1_psiW2 : ctY_ps (PowerSeries.C (xy2 0 (-1)) * psi2_ps W2) = 0 := by
  refine PowerSeries.ext fun n => ?_
  simp only [ctY_ps, psi2_ps, W2, PowerSeries.coeff_mk, PowerSeries.coeff_C_mul,
    PowerSeries.coeff_map, map_zero]
  unfold W2_coeff xy2
  simp_rw [map_sum, psi2_single]
  rw [Finset.mul_sum, ctY2_sum]
  refine Finset.sum_eq_zero fun i _ => ?_
  rw [Finset.mul_sum, ctY2_sum]
  refine Finset.sum_eq_zero fun j _ => ?_
  rw [AddMonoidAlgebra.single_mul_single, ctY2_single]
  have hne : (-1 : ℤ) + -(j : ℤ) ≠ 0 := by omega
  simp [hne]

lemma ctY_ps_C_xym10_phiW2 :
    ctY_ps (PowerSeries.C (xy2 (-1) 0) * phi2_ps W2) = PowerSeries.C (x1 (-1)) * Wd := by
  have h1 : PowerSeries.C (xy2 (-1) 0) = embX_ps (PowerSeries.C (x1 (-1))) := by
    simp [embX_ps, PowerSeries.map_C, embX_x1]
  rw [h1, ctY_ps_embX_mul]
  congr 1
  refine PowerSeries.ext fun n => ?_
  simp only [ctY_ps, phi2_ps, W2, Wd, PowerSeries.coeff_mk, PowerSeries.coeff_map]
  unfold W2_coeff Wd_coeff
  simp_rw [map_sum, phi2_single]
  rw [ctY2_sum]
  refine Finset.sum_congr rfl fun i hi => ?_
  rw [ctY2_sum]
  rw [Finset.sum_eq_single i]
  · rw [ctY2_single]
    simp
  · intro j _ hji
    rw [ctY2_single]
    have hne : (j : ℤ) - (i : ℤ) ≠ 0 := by omega
    simp [hne]
  · intro hmem; exact absurd hi hmem

noncomputable def U_ps : PowerSeries L2 := PowerSeries.mk (fun n => stepPoly ^ n)

lemma Kr_mul_U : Kr * U_ps = 1 := by
  refine PowerSeries.ext fun n => ?_
  unfold Kr U_ps
  rw [sub_mul, one_mul, map_sub]
  cases n with
  | zero =>
    simp [mul_assoc, PowerSeries.coeff_zero_X_mul, PowerSeries.coeff_mk]
  | succ n =>
    rw [mul_assoc, PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_C_mul, PowerSeries.coeff_mk,
        PowerSeries.coeff_mk, pow_succ', sub_self]
    simp

noncomputable def a0 : L1 := 1 + x1 1
noncomputable def c0 : L1 := 1 + x1 (-1)
noncomputable def b0 : L1 := a0 * c0

lemma stepPoly_decomp :
    stepPoly = embX b0 + embX (x1 (-1) * a0) * (xy2 1 1 + xy2 0 (-1)) := by
  unfold b0 a0 c0
  rw [stepPoly_expand]
  simp only [map_mul, map_add, map_one, embX_x1]
  have h1 : (1 : L2) = xy2 0 0 := rfl
  rw [h1]
  simp only [add_mul, mul_add, xy2_mul]
  norm_num
  ring

lemma ctY_Kr_eq :
    (1 - PowerSeries.X * PowerSeries.C b0) * ctY_ps U_ps -
      PowerSeries.X * PowerSeries.C (x1 (-1) * a0) *
        ctY_ps (PowerSeries.C (xy2 1 1 + xy2 0 (-1)) * U_ps) = 1 := by
  have hKr : Kr = embX_ps (1 - PowerSeries.X * PowerSeries.C b0) -
      embX_ps (PowerSeries.X * PowerSeries.C (x1 (-1) * a0)) *
        PowerSeries.C (xy2 1 1 + xy2 0 (-1)) := by
    unfold Kr
    rw [stepPoly_decomp]
    simp only [embX_ps, map_sub, map_add, map_mul, map_one, PowerSeries.map_X, PowerSeries.map_C]
    ring
  have h := congrArg ctY_ps Kr_mul_U
  rw [ctY_ps_one, hKr, sub_mul, ctY_ps_sub, ctY_ps_embX_mul, mul_assoc, ctY_ps_embX_mul] at h
  exact h

lemma orbit_ctY_eq :
    -PowerSeries.X * PowerSeries.C (1 + x1 (-1)) * Wd + PowerSeries.C (x1 1) =
      (PowerSeries.C (x1 1) * (1 - PowerSeries.X * PowerSeries.C b0) -
        PowerSeries.X * PowerSeries.C (1 + x1 (-1)) -
        2 * PowerSeries.X * PowerSeries.C a0 * R1) * ctY_ps U_ps := by
  have h1 := congrArg (fun F => F * U_ps) orbit_sum_eq
  set M := PowerSeries.C (xy2 1 1) * W2 - PowerSeries.C (xy2 (-1) 0) * phi2_ps W2 +
      PowerSeries.C (xy2 0 (-1)) * psi2_ps W2
  have hL : Kr * M * U_ps = M := by
    calc Kr * M * U_ps = (Kr * U_ps) * M := by ring
      _ = M := by rw [Kr_mul_U, one_mul]
  rw [hL] at h1
  have h2 := congrArg ctY_ps h1
  dsimp only [M] at h2
  rw [ctY_ps_add, ctY_ps_sub, ctY_ps_C_xy11_W2, ctY_ps_C_xym10_phiW2, ctY_ps_C_xy0m1_psiW2,
      zero_sub, add_zero] at h2
  have hR_split :
      (PowerSeries.C (xy2 1 1 - xy2 (-1) 0 + xy2 0 (-1)) - 2 * embX_ps R1) * U_ps =
      PowerSeries.C (xy2 1 1 + xy2 0 (-1)) * U_ps -
        embX_ps (PowerSeries.C (x1 (-1)) + 2 * R1) * U_ps := by
    have hx : embX_ps (PowerSeries.C (x1 (-1))) = PowerSeries.C (xy2 (-1) 0) := by
      simp [embX_ps, PowerSeries.map_C, embX_x1]
    simp only [map_add, map_sub, map_mul, map_ofNat, hx]
    ring
  rw [hR_split, ctY_ps_sub, ctY_ps_embX_mul] at h2
  have h3 := congrArg (fun F => PowerSeries.X * PowerSeries.C a0 * F) h2
  have h4 := congrArg (fun F => PowerSeries.C (x1 1) * F) ctY_Kr_eq
  have hcancel : PowerSeries.C (x1 1) * PowerSeries.C (x1 (-1) * a0) = PowerSeries.C a0 := by
    rw [← map_mul, ← mul_assoc, x1_mul]
    simp [x1_zero]
  have hcancel2 : PowerSeries.C a0 * PowerSeries.C (x1 (-1)) = PowerSeries.C (1 + x1 (-1)) := by
    rw [← map_mul]
    unfold a0
    rw [add_mul, one_mul, x1_mul]
    simp [x1_zero, add_comm]
  linear_combination h3 - h4
    - (PowerSeries.X * ctY_ps (PowerSeries.C (xy2 1 1 + xy2 0 (-1)) * U_ps)) * hcancel
    + (PowerSeries.X * (Wd - ctY_ps U_ps)) * hcancel2

/-! ### Lemma A: `(ctY_ps U_ps) ^ 2 * Delta1 = 1` via Legendre ODE -/

lemma ctY2_stepPoly_pow (n : ℕ) :
    ctY2 (stepPoly ^ n) =
      ∑ m ∈ Finset.range (n / 2 + 1),
        ((Nat.choose n (2 * m) * Nat.choose (2 * m) m : ℕ) : ℚ) • (b0 ^ (n - m)) := by
  have hsp : stepPoly = embX b0 + (embX a0 * xy2 0 1 + embX c0 * xy2 0 (-1)) := by
    rw [stepPoly_decomp]
    congr 1
    rw [mul_add]
    have h1 : embX (x1 (-1) * a0) * xy2 1 1 = embX a0 * xy2 0 1 := by
      rw [map_mul, embX_x1]
      have : xy2 (-1) 0 * embX a0 * xy2 1 1 = embX a0 * (xy2 (-1) 0 * xy2 1 1) := by ring
      rw [this, xy2_mul]
      norm_num
    have h2 : embX (x1 (-1) * a0) * xy2 0 (-1) = embX c0 * xy2 0 (-1) := by
      congr 1
      unfold a0 c0
      rw [mul_add, mul_one, x1_mul]
      simp [x1_zero, add_comm]
    rw [h1, h2]
  rw [hsp, add_pow, ctY2_sum]
  have hinner : ∀ k : ℕ,
      ctY2 ((embX a0 * xy2 0 1 + embX c0 * xy2 0 (-1)) ^ k) =
        if k % 2 = 0 then ((Nat.choose k (k / 2) : ℕ) : ℚ) • (b0 ^ (k / 2)) else 0 := by
    intro k
    rw [add_pow, ctY2_sum]
    have hterm : ∀ r ∈ Finset.range (k + 1),
        ctY2 ((embX a0 * xy2 0 1) ^ r * (embX c0 * xy2 0 (-1)) ^ (k - r) *
          (Nat.choose k r : L2)) =
        if 2 * r = k then ((Nat.choose k r : ℕ) : ℚ) • (b0 ^ r) else 0 := by
      intro r hr
      have hrle : r ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)
      have hpow1 : (xy2 0 1) ^ r = xy2 0 (r : ℤ) := by
        clear hr hrle
        induction r with
        | zero => rfl
        | succ r ih => rw [pow_succ, ih, xy2_mul]; push_cast; rfl
      have hpow2 : (xy2 0 (-1)) ^ (k - r) = xy2 0 (-(k - r : ℕ) : ℤ) := by
        clear hr hrle hpow1
        generalize k - r = s
        induction s with
        | zero => rfl
        | succ s ih =>
          rw [pow_succ, ih, xy2_mul]
          push_cast
          congr 1
          ring
      rw [mul_pow, mul_pow, hpow1, hpow2]
      have hrearr : embX a0 ^ r * xy2 0 (r : ℤ) * (embX c0 ^ (k - r) * xy2 0 (-(k - r : ℕ) : ℤ)) *
          (Nat.choose k r : L2) =
          embX (((Nat.choose k r : ℕ) : ℚ) • (a0 ^ r * c0 ^ (k - r))) *
            xy2 0 ((r : ℤ) + -(k - r : ℕ)) := by
        have hnat : ((Nat.choose k r : ℕ) : L2) = embX (((Nat.choose k r : ℕ) : ℚ) • (1 : L1)) := by
          rw [embX_smul, map_one, ← Algebra.algebraMap_eq_smul_one]
          exact (map_natCast (algebraMap ℚ L2) (Nat.choose k r)).symm
        have hxy : xy2 0 (r : ℤ) * xy2 0 (-(k - r : ℕ) : ℤ) = xy2 0 ((r : ℤ) + -(k - r : ℕ)) := by
          rw [xy2_mul]; simp
        rw [hnat, ← map_pow, ← map_pow, embX_smul, embX_smul, map_mul, map_one]
        calc embX (a0 ^ r) * xy2 0 (r : ℤ) * (embX (c0 ^ (k - r)) * xy2 0 (-(k - r : ℕ) : ℤ)) *
              (((Nat.choose k r : ℕ) : ℚ) • (1 : L2))
            = (((Nat.choose k r : ℕ) : ℚ) • (embX (a0 ^ r) * embX (c0 ^ (k - r)))) *
                (xy2 0 (r : ℤ) * xy2 0 (-(k - r : ℕ) : ℤ)) := by
                simp only [mul_smul_comm, smul_mul_assoc, mul_one]; ring
          _ = _ := by rw [hxy]
      rw [hrearr, ctY2_embX_mul]
      unfold xy2
      rw [ctY2_single]
      have hcond : ((r : ℤ) + -(k - r : ℕ) = 0) ↔ 2 * r = k := by omega
      by_cases h2r : 2 * r = k
      · have heq : (r : ℤ) + -(k - r : ℕ) = 0 := hcond.mpr h2r
        have hkr : k - r = r := by omega
        simp only [heq, ↓reduceIte, h2r]
        rw [hkr]
        have hone : AddMonoidAlgebra.single (0 : ℤ) (1 : ℚ) = (1 : L1) := rfl
        rw [hone, mul_one, ← mul_pow]
        rfl
      · have hne : (r : ℤ) + -(k - r : ℕ) ≠ 0 := mt hcond.mp h2r
        simp [hne, h2r]
    rw [Finset.sum_congr rfl hterm]
    by_cases heven : k % 2 = 0
    · simp only [heven, ↓reduceIte]
      rw [Finset.sum_eq_single (k / 2)]
      · have h2 : 2 * (k / 2) = k := by omega
        simp [h2]
      · intro r _ hr
        have hne : 2 * r ≠ k := by omega
        simp [hne]
      · intro hmem
        exact absurd (Finset.mem_range.mpr (by omega)) hmem
    · simp only [heven, ↓reduceIte]
      refine Finset.sum_eq_zero fun r _ => ?_
      have hne : 2 * r ≠ k := by omega
      simp [hne]
  have houter : ∀ k ∈ Finset.range (n + 1),
      ctY2 (embX b0 ^ k * (embX a0 * xy2 0 1 + embX c0 * xy2 0 (-1)) ^ (n - k) *
        (Nat.choose n k : L2)) =
      if (n - k) % 2 = 0 then
        ((Nat.choose n (n - k) * Nat.choose (n - k) ((n - k) / 2) : ℕ) : ℚ) •
          (b0 ^ (n - (n - k) / 2))
      else 0 := by
    intro k hk
    have hkle : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    have hnat : ((Nat.choose n k : ℕ) : L2) = embX (((Nat.choose n k : ℕ) : ℚ) • (1 : L1)) := by
      rw [embX_smul, map_one, ← Algebra.algebraMap_eq_smul_one]
      exact (map_natCast (algebraMap ℚ L2) (Nat.choose n k)).symm
    have hrearr : embX b0 ^ k * (embX a0 * xy2 0 1 + embX c0 * xy2 0 (-1)) ^ (n - k) *
        (Nat.choose n k : L2) =
        embX (((Nat.choose n k : ℕ) : ℚ) • (b0 ^ k)) *
          (embX a0 * xy2 0 1 + embX c0 * xy2 0 (-1)) ^ (n - k) := by
      rw [hnat, ← map_pow, embX_smul, embX_smul, map_one]
      simp only [smul_mul_assoc, mul_smul_comm, mul_one]
    rw [hrearr, ctY2_embX_mul, hinner (n - k)]
    split_ifs with hev
    · rw [smul_mul_assoc, mul_smul_comm, smul_smul, ← pow_add, Nat.choose_symm hkle]
      have hexp : k + (n - k) / 2 = n - (n - k) / 2 := by omega
      rw [hexp]
      push_cast
      rw [mul_comm]
    · rw [mul_zero]
  rw [Finset.sum_congr rfl houter]
  -- Reindex k ↦ m = (n - k) / 2
  symm
  refine Finset.sum_bij_ne_zero (fun m _ _ => n - 2 * m) ?_ ?_ ?_ ?_
  · intro m hm _
    simp only [Finset.mem_range] at hm ⊢
    omega
  · intro m₁ hm₁ _ m₂ hm₂ _ h
    simp only [Finset.mem_range] at hm₁ hm₂
    omega
  · intro k hk hne
    simp only [Finset.mem_range] at hk
    have hev : (n - k) % 2 = 0 := by
      by_contra hodd
      simp [hodd] at hne
    refine ⟨(n - k) / 2, Finset.mem_range.mpr (by omega), ?_, by omega⟩
    have hsub : n - (n - 2 * ((n - k) / 2)) = 2 * ((n - k) / 2) := by omega
    have h2 : 2 * ((n - k) / 2) = n - k := by omega
    rw [h2]
    simpa [hev] using hne
  · intro m hm _
    simp only [Finset.mem_range] at hm
    have hsub : n - (n - 2 * m) = 2 * m := by omega
    have hev : (2 * m) % 2 = 0 := by omega
    have hdiv : (2 * m) / 2 = m := by omega
    simp [hsub, hev, hdiv]

lemma central_binom_legendre_id (n m : ℕ) (hn : 1 ≤ n) :
    ((n + 1 : ℚ) * (Nat.choose (n + 1) (2 * m) * Nat.choose (2 * m) m : ℕ)) -
    ((2 * n + 1 : ℚ) * (Nat.choose n (2 * m) * Nat.choose (2 * m) m : ℕ)) +
    ((n : ℚ) * (Nat.choose (n - 1) (2 * m) * Nat.choose (2 * m) m : ℕ)) -
    (if m = 0 then 0 else
      4 * (n : ℚ) * (Nat.choose (n - 1) (2 * m - 2) * Nat.choose (2 * m - 2) (m - 1) : ℕ)) = 0 := by
  rcases m with _ | k
  · simp; ring
  obtain ⟨j, rfl⟩ : ∃ j, n = j + 1 := ⟨n - 1, by omega⟩
  have F1 := Nat.add_one_mul_choose_eq (j + 1) (2 * k + 1)
  have F2 := Nat.add_one_mul_choose_eq j (2 * k)
  have F3 := Nat.choose_succ_succ' j (2 * k + 1)
  have F4 := Nat.add_one_mul_choose_eq j (2 * k + 1)
  have F5 := Nat.choose_succ_succ' j (2 * k)
  have F6 := Nat.succ_mul_centralBinom_succ k
  simp only [Nat.centralBinom_eq_two_mul_choose, mul_add, mul_one, add_assoc, Nat.reduceAdd,
    Nat.add_sub_cancel, k.succ_ne_zero, if_false] at *
  qify at F1 F2 F3 F4 F5 F6
  push_cast at *
  apply mul_left_cancel₀ (show ((2 * k + 1 : ℚ) * (2 * k + 2)) ≠ 0 by positivity)
  linear_combination -(2 * k + 1) * (j + 2) * ((2 * k + 2).choose (k + 1) : ℚ) * F1 + (2 * k * j + j + 2 * k) * ((2 * k + 2).choose (k + 1) : ℚ) * F2
    - (2 * k + 1) * (j + 1) * (2 * k + 2) * ((2 * k + 2).choose (k + 1) : ℚ) * F3 + (2 * k + 1) * (j + 2) * ((2 * k + 2).choose (k + 1) : ℚ) * F4
    + (2 * k + 1) * ((j + 2) ^ 2 + 2 * k * j + j + 2 * k) * ((2 * k + 2).choose (k + 1) : ℚ) * F5
    + 4 * (j + 1) * (k + 1) * (j.choose (2 * k) : ℚ) * F6

lemma ctY2_stepPoly_rec (n : ℕ) (hn : 1 ≤ n) :
    ((n + 1 : ℚ)) • ctY2 (stepPoly ^ (n + 1)) -
      ((2 * n + 1 : ℚ)) • (b0 * ctY2 (stepPoly ^ n)) +
      ((n : ℚ)) • ((b0 ^ 2 - (4 : ℚ) • b0) * ctY2 (stepPoly ^ (n - 1))) = 0 := by
  rw [ctY2_stepPoly_pow (n + 1), ctY2_stepPoly_pow n, ctY2_stepPoly_pow (n - 1)]
  set K : ℕ := (n + 1) / 2 + 1
  have pad : ∀ k ≤ n + 1,
      ∑ m ∈ Finset.range (k / 2 + 1),
        ((Nat.choose k (2 * m) * Nat.choose (2 * m) m : ℕ) : ℚ) • (b0 ^ (k - m)) =
      ∑ m ∈ Finset.range K,
        ((Nat.choose k (2 * m) * Nat.choose (2 * m) m : ℕ) : ℚ) • (b0 ^ (k - m)) := by
    intro k hk
    refine Finset.sum_subset (Finset.range_mono (by omega)) ?_
    intro m hm hnot
    simp only [Finset.mem_range] at hm hnot
    have hlt : k < 2 * m := by omega
    simp [Nat.choose_eq_zero_of_lt hlt]
  rw [pad n (by omega), pad (n - 1) (by omega)]
  rw [Finset.mul_sum, Finset.mul_sum, Finset.smul_sum, Finset.smul_sum, Finset.smul_sum]
  -- Split the (b0^2 - 4•b0) sum into two sums and reindex the -4•b0 sum by m ↦ m + 1
  have hsplit :
      ∑ m ∈ Finset.range K,
        (n : ℚ) • ((b0 ^ 2 - (4 : ℚ) • b0) *
          (((Nat.choose (n - 1) (2 * m) * Nat.choose (2 * m) m : ℕ) : ℚ) • b0 ^ (n - 1 - m))) =
      ∑ m ∈ Finset.range K,
        ((n : ℚ) * ((Nat.choose (n - 1) (2 * m) * Nat.choose (2 * m) m : ℕ) : ℚ)) •
          b0 ^ (n + 1 - m) -
      ∑ m ∈ Finset.range K,
        (if m = 0 then (0 : ℚ) else
          4 * (n : ℚ) * ((Nat.choose (n - 1) (2 * m - 2) *
            Nat.choose (2 * m - 2) (m - 1) : ℕ) : ℚ)) • b0 ^ (n + 1 - m) := by
    have h1 : ∀ m ∈ Finset.range K,
        (n : ℚ) • ((b0 ^ 2 - (4 : ℚ) • b0) *
          (((Nat.choose (n - 1) (2 * m) * Nat.choose (2 * m) m : ℕ) : ℚ) • b0 ^ (n - 1 - m))) =
        ((n : ℚ) * ((Nat.choose (n - 1) (2 * m) * Nat.choose (2 * m) m : ℕ) : ℚ)) •
          b0 ^ (n + 1 - m) -
        (4 * (n : ℚ) * ((Nat.choose (n - 1) (2 * m) * Nat.choose (2 * m) m : ℕ) : ℚ)) •
          b0 ^ (n - m) := by
      intro m hm
      simp only [Finset.mem_range] at hm
      rw [sub_mul, mul_smul_comm, mul_smul_comm, smul_mul_assoc, smul_smul, smul_sub,
          smul_smul, smul_smul]
      by_cases hle : 2 * m ≤ n - 1
      · have he1 : b0 ^ 2 * b0 ^ (n - 1 - m) = b0 ^ (n + 1 - m) := by
          rw [← pow_add]; congr 1; omega
        have he2 : b0 * b0 ^ (n - 1 - m) = b0 ^ (n - m) := by
          rw [← pow_succ']; congr 1; omega
        rw [he1, he2]
        congr 2; ring
      · have hch : Nat.choose (n - 1) (2 * m) = 0 := Nat.choose_eq_zero_of_lt (by omega)
        simp [hch]
    rw [Finset.sum_congr rfl h1, Finset.sum_sub_distrib]
    congr 1
    -- Reindex second sum: m ↦ m + 1
    have hKpos : 0 < K := by omega
    conv_rhs => rw [sum_range_eq_zero_add_Ico _ hKpos]
    simp only [↓reduceIte, zero_smul, zero_add]
    have hlast : (4 * (n : ℚ) * ((Nat.choose (n - 1) (2 * (K - 1)) *
        Nat.choose (2 * (K - 1)) (K - 1) : ℕ) : ℚ)) • b0 ^ (n - (K - 1)) = 0 := by
      have hlt : n - 1 < 2 * (K - 1) := by omega
      simp [Nat.choose_eq_zero_of_lt hlt]
    conv_lhs =>
      rw [show K = (K - 1) + 1 by omega, Finset.sum_range_succ, hlast, add_zero]
    refine Finset.sum_bij (fun m _ => m + 1) ?_ ?_ ?_ ?_
    · intro m hm
      simp only [Finset.mem_range, Finset.mem_Ico] at hm ⊢
      omega
    · intro m₁ _ m₂ _ h; omega
    · intro m hm
      simp only [Finset.mem_Ico, Finset.mem_range] at hm ⊢
      exact ⟨m - 1, by omega, by omega⟩
    · intro m hm
      simp only [Finset.mem_range] at hm
      have hne : m + 1 ≠ 0 := by omega
      have h2m : 2 * (m + 1) - 2 = 2 * m := by omega
      have hm1 : m + 1 - 1 = m := by omega
      have hexp : n + 1 - (m + 1) = n - m := by omega
      simp [hne, h2m, hm1, hexp]
  rw [hsplit]
  have hmid : ∀ m ∈ Finset.range K,
      (2 * n + 1 : ℚ) • (b0 * (((Nat.choose n (2 * m) * Nat.choose (2 * m) m : ℕ) : ℚ) •
        b0 ^ (n - m))) =
      ((2 * n + 1 : ℚ) * ((Nat.choose n (2 * m) * Nat.choose (2 * m) m : ℕ) : ℚ)) •
        b0 ^ (n + 1 - m) := by
    intro m hm
    simp only [Finset.mem_range] at hm
    rw [mul_smul_comm, smul_smul]
    by_cases hle : 2 * m ≤ n
    · have hexp : b0 * b0 ^ (n - m) = b0 ^ (n + 1 - m) := by
        rw [← pow_succ']; congr 1; omega
      rw [hexp]
    · simp [Nat.choose_eq_zero_of_lt (by omega : n < 2 * m)]
  rw [Finset.sum_congr rfl hmid]
  have hfirst : ∀ m ∈ Finset.range K,
      (n + 1 : ℚ) • (((Nat.choose (n + 1) (2 * m) * Nat.choose (2 * m) m : ℕ) : ℚ) •
        b0 ^ (n + 1 - m)) =
      ((n + 1 : ℚ) * ((Nat.choose (n + 1) (2 * m) * Nat.choose (2 * m) m : ℕ) : ℚ)) •
        b0 ^ (n + 1 - m) := fun _ _ => smul_smul _ _ _
  rw [Finset.sum_congr rfl hfirst]
  rw [← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_eq_zero fun m _ => ?_
  rw [← sub_smul, ← sub_smul, ← add_smul]
  have hcomb :
      ((n + 1 : ℚ) * ↑((n + 1).choose (2 * m) * (2 * m).choose m) -
        (2 * n + 1 : ℚ) * ↑(n.choose (2 * m) * (2 * m).choose m)) +
      ((n : ℚ) * ↑((n - 1).choose (2 * m) * (2 * m).choose m) -
        if m = 0 then (0 : ℚ) else
          4 * (n : ℚ) * ↑((n - 1).choose (2 * m - 2) * (2 * m - 2).choose (m - 1))) = 0 := by
    linear_combination central_binom_legendre_id n m hn
  rw [hcomb, zero_smul]

noncomputable def Delta1 : PowerSeries L1 :=
  (1 - PowerSeries.X * PowerSeries.C b0) ^ 2 - 4 * PowerSeries.X ^ 2 * PowerSeries.C b0

lemma ctY_U_ode :
    Delta1 * PowerSeries.derivative L1 (ctY_ps U_ps) =
      (PowerSeries.C b0 - PowerSeries.X * PowerSeries.C (b0 ^ 2 - (4 : ℚ) • b0)) * ctY_ps U_ps := by
  have hD : Delta1 = 1 - PowerSeries.X * PowerSeries.C ((2 : ℚ) • b0) +
      PowerSeries.X ^ 2 * PowerSeries.C (b0 ^ 2 - (4 : ℚ) • b0) := by
    unfold Delta1
    have h2 : (2 : PowerSeries L1) * PowerSeries.C b0 = PowerSeries.C ((2 : ℚ) • b0) := by
      rw [two_smul, map_add, two_mul]
    have h4 : (4 : PowerSeries L1) * PowerSeries.C b0 = PowerSeries.C ((4 : ℚ) • b0) := by
      have h4' : (4 : ℚ) • b0 = b0 + b0 + b0 + b0 := by
        rw [show (4 : ℚ) = 1 + 1 + 1 + 1 by norm_num]; simp only [add_smul, one_smul]
      rw [h4']; simp only [map_add]; ring
    simp only [map_sub, map_pow]
    linear_combination -PowerSeries.X * h2 - PowerSeries.X ^ 2 * h4
  refine PowerSeries.ext fun n => ?_
  rw [hD]
  have h_coeff : ∀ k : ℕ, PowerSeries.coeff k (ctY_ps U_ps) = ctY2 (stepPoly ^ k) := fun k => by
    simp [ctY_ps, U_ps, PowerSeries.coeff_mk]
  have h_deriv : ∀ k : ℕ, PowerSeries.coeff k (PowerSeries.derivative L1 (ctY_ps U_ps)) =
      ((k + 1 : ℚ)) • ctY2 (stepPoly ^ (k + 1)) := by
    intro k
    rw [PowerSeries.coeff_derivative, h_coeff (k + 1), mul_comm]
    have hcast : ((k : L1) + 1) = algebraMap ℚ L1 ((k : ℚ) + 1) := by
      rw [map_add, map_natCast, map_one]
    rw [hcast, ← Algebra.smul_def]
  cases n with
  | zero =>
    rw [add_mul, sub_mul, one_mul, map_add, map_sub,
        mul_assoc PowerSeries.X, mul_assoc (PowerSeries.X ^ 2),
        pow_two, mul_assoc PowerSeries.X,
        PowerSeries.coeff_zero_X_mul, PowerSeries.coeff_zero_X_mul, sub_zero, add_zero,
        h_deriv 0, sub_mul, map_sub, PowerSeries.coeff_C_mul, mul_assoc PowerSeries.X,
        PowerSeries.coeff_zero_X_mul, sub_zero, h_coeff 0]
    simp only [Nat.cast_zero, zero_add, one_smul]
    rw [ctY2_stepPoly_pow 1, ctY2_stepPoly_pow 0]
    simp
  | succ n =>
    have hL : PowerSeries.coeff (n + 1)
        ((1 - PowerSeries.X * PowerSeries.C ((2 : ℚ) • b0) +
          PowerSeries.X ^ 2 * PowerSeries.C (b0 ^ 2 - (4 : ℚ) • b0)) *
          PowerSeries.derivative L1 (ctY_ps U_ps)) =
        ((n + 2 : ℚ)) • ctY2 (stepPoly ^ (n + 2)) -
        ((2 * (n + 1) : ℚ)) • (b0 * ctY2 (stepPoly ^ (n + 1))) +
        ((n : ℚ)) • ((b0 ^ 2 - (4 : ℚ) • b0) * ctY2 (stepPoly ^ n)) := by
      rw [add_mul, sub_mul, one_mul, map_add, map_sub,
          mul_assoc PowerSeries.X, PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_C_mul,
          h_deriv (n + 1), h_deriv n]
      have hx2 : PowerSeries.coeff (n + 1)
          (PowerSeries.X ^ 2 * PowerSeries.C (b0 ^ 2 - (4 : ℚ) • b0) *
            PowerSeries.derivative L1 (ctY_ps U_ps)) =
          ((n : ℚ)) • ((b0 ^ 2 - (4 : ℚ) • b0) * ctY2 (stepPoly ^ n)) := by
        rw [pow_two, mul_assoc PowerSeries.X, mul_assoc PowerSeries.X,
            PowerSeries.coeff_succ_X_mul, mul_assoc PowerSeries.X]
        cases n with
        | zero =>
          rw [PowerSeries.coeff_zero_X_mul]
          simp
        | succ m =>
          rw [PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_C_mul, h_deriv m]
          rw [mul_smul_comm]
          push_cast
          rfl
      rw [hx2, smul_mul_assoc, mul_smul_comm, smul_smul]
      push_cast
      congr 2; congr 1; ring
    have hR : PowerSeries.coeff (n + 1)
        ((PowerSeries.C b0 - PowerSeries.X * PowerSeries.C (b0 ^ 2 - (4 : ℚ) • b0)) *
          ctY_ps U_ps) =
        b0 * ctY2 (stepPoly ^ (n + 1)) -
          (b0 ^ 2 - (4 : ℚ) • b0) * ctY2 (stepPoly ^ n) := by
      rw [sub_mul, map_sub, PowerSeries.coeff_C_mul, mul_assoc PowerSeries.X,
          PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_C_mul, h_coeff (n + 1), h_coeff n]
    rw [hL, hR]
    have hrec := ctY2_stepPoly_rec (n + 1) (by omega)
    simp only [Nat.add_sub_cancel] at hrec
    have hsub_eq :
        ((n + 2 : ℚ)) • ctY2 (stepPoly ^ (n + 2)) -
        ((2 * (n + 1) : ℚ)) • (b0 * ctY2 (stepPoly ^ (n + 1))) +
        ((n : ℚ)) • ((b0 ^ 2 - (4 : ℚ) • b0) * ctY2 (stepPoly ^ n)) -
        (b0 * ctY2 (stepPoly ^ (n + 1)) -
          (b0 ^ 2 - (4 : ℚ) • b0) * ctY2 (stepPoly ^ n)) = 0 := by
      have hc1 : (2 * ((n + 1 : ℕ) : ℚ) + 1) • (b0 * ctY2 (stepPoly ^ (n + 1))) =
          (2 * (n + 1 : ℚ)) • (b0 * ctY2 (stepPoly ^ (n + 1))) +
            b0 * ctY2 (stepPoly ^ (n + 1)) := by
        push_cast; rw [add_smul, one_smul]
      have hc2 : (((n + 1 : ℕ) : ℚ)) • ((b0 ^ 2 - (4 : ℚ) • b0) * ctY2 (stepPoly ^ n)) =
          (n : ℚ) • ((b0 ^ 2 - (4 : ℚ) • b0) * ctY2 (stepPoly ^ n)) +
            (b0 ^ 2 - (4 : ℚ) • b0) * ctY2 (stepPoly ^ n) := by
        push_cast; rw [add_smul, one_smul]
      have hc0 : (((n + 1 : ℕ) : ℚ) + 1) = (n + 2 : ℚ) := by push_cast; ring
      rw [hc0, hc1, hc2] at hrec
      linear_combination hrec
    exact sub_eq_zero.mp hsub_eq

lemma eq_C_of_derivative_eq_zero {R : Type*} [CommRing R] [Algebra ℚ R]
    (H : PowerSeries R) (h0 : PowerSeries.constantCoeff H = 1)
    (hd : PowerSeries.derivative R H = 0) : H = 1 := by
  refine PowerSeries.ext fun n => ?_
  cases n with
  | zero =>
    rw [PowerSeries.coeff_zero_eq_constantCoeff, h0]
    simp
  | succ n =>
    have h1 : PowerSeries.coeff n (PowerSeries.derivative R H) = 0 := by rw [hd, map_zero]
    rw [PowerSeries.coeff_derivative] at h1
    have hinv : (((n : ℚ) + 1)⁻¹ : ℚ) • (PowerSeries.coeff (n + 1) H * ((n : R) + 1)) = 0 := by
      rw [h1, smul_zero]
    have hnat : ((n : R) + 1) = algebraMap ℚ R ((n : ℚ) + 1) := by
      simp [map_add, map_natCast]
    rw [hnat, mul_comm, ← Algebra.smul_def, smul_smul,
        inv_mul_cancel₀ (by positivity : (n : ℚ) + 1 ≠ 0), one_smul] at hinv
    simpa using hinv

lemma ctY_U_sq_mul_Delta1 : (ctY_ps U_ps) ^ 2 * Delta1 = 1 := by
  apply eq_C_of_derivative_eq_zero
  · simp only [map_mul, map_pow, Delta1, map_sub, map_one, PowerSeries.constantCoeff_X,
      zero_mul, sub_zero, one_pow, zero_pow (by norm_num : 2 ≠ 0), mul_zero]
    rw [← PowerSeries.coeff_zero_eq_constantCoeff]
    simp only [ctY_ps, U_ps, PowerSeries.coeff_mk, pow_zero]
    change (ctY2 (AddMonoidAlgebra.single (0, 0) 1)) ^ 2 * 1 = 1
    simp only [ctY2_single, ↓reduceIte, mul_one]
    exact one_pow 2
  · have hdD : PowerSeries.derivative L1 Delta1 =
        -(2 : PowerSeries L1) * (PowerSeries.C b0 -
          PowerSeries.X * PowerSeries.C (b0 ^ 2 - (4 : ℚ) • b0)) := by
      unfold Delta1
      have h4 : (4 : PowerSeries L1) * PowerSeries.C b0 = PowerSeries.C ((4 : ℚ) • b0) := by
        have h4' : (4 : ℚ) • b0 = b0 + b0 + b0 + b0 := by
          rw [show (4 : ℚ) = 1 + 1 + 1 + 1 by norm_num]; simp only [add_smul, one_smul]
        rw [h4']; simp only [map_add]; ring
      have hd1 : PowerSeries.derivative L1 (1 : PowerSeries L1) = 0 := Derivation.map_one_eq_zero _
      have hd4 : PowerSeries.derivative L1 (4 : PowerSeries L1) = 0 := by
        rw [← map_ofNat PowerSeries.C 4, PowerSeries.derivative_C]
      simp only [map_sub, Derivation.leibniz, PowerSeries.derivative_pow, PowerSeries.derivative_C,
        PowerSeries.derivative_X, hd1, hd4, smul_eq_mul, mul_zero, add_zero, zero_add,
        mul_one, one_mul, Nat.cast_ofNat, Nat.reduceSub, pow_one, map_pow]
      linear_combination -(2 * PowerSeries.X) * h4
    rw [Derivation.leibniz, PowerSeries.derivative_pow, hdD]
    simp only [smul_eq_mul, Nat.cast_ofNat, Nat.reduceSub, pow_one]
    linear_combination (2 * ctY_ps U_ps) * ctY_U_ode

/-! ## Part 4: Rational parametrization `u`, canonical factorization, `[x^0]` extraction, and ODE -/

def uCoeff : ℕ → ℚ
  | 0 => 0
  | n + 1 =>
    (if n = 0 then 1 else 0) +
    2 * (∑ i ∈ Finset.Ico 1 (n + 1),
      (if _ : i ≤ n then uCoeff i else 0) * (if _ : n + 1 - i ≤ n then uCoeff (n + 1 - i) else 0)) -
    (∑ i ∈ Finset.Ico 1 (n + 1), ∑ j ∈ Finset.Ico 1 (n + 1 - i),
      (if _ : i ≤ n then uCoeff i else 0) * (if _ : j ≤ n then uCoeff j else 0) *
        (if _ : n + 1 - i - j ≤ n then uCoeff (n + 1 - i - j) else 0)) +
    2 * (∑ i ∈ Finset.range (n + 1),
      (if _ : i ≤ n then uCoeff i else 0) * (if _ : n - i ≤ n then uCoeff (n - i) else 0)) +
    (∑ i ∈ Finset.range (n + 1), ∑ j ∈ Finset.range (n + 1 - i),
      ∑ k ∈ Finset.range (n + 1 - i - j),
        (if _ : i ≤ n then uCoeff i else 0) * (if _ : j ≤ n then uCoeff j else 0) *
          (if _ : k ≤ n then uCoeff k else 0) *
          (if _ : n - i - j - k ≤ n then uCoeff (n - i - j - k) else 0))
termination_by n => n
decreasing_by all_goals omega

lemma uCoeff_succ (n : ℕ) :
    uCoeff (n + 1) =
    (if n = 0 then 1 else 0) +
    2 * (∑ i ∈ Finset.Ico 1 (n + 1), uCoeff i * uCoeff (n + 1 - i)) -
    (∑ i ∈ Finset.Ico 1 (n + 1), ∑ j ∈ Finset.Ico 1 (n + 1 - i),
      uCoeff i * uCoeff j * uCoeff (n + 1 - i - j)) +
    2 * (∑ i ∈ Finset.range (n + 1), uCoeff i * uCoeff (n - i)) +
    (∑ i ∈ Finset.range (n + 1), ∑ j ∈ Finset.range (n + 1 - i),
      ∑ k ∈ Finset.range (n + 1 - i - j),
        uCoeff i * uCoeff j * uCoeff k * uCoeff (n - i - j - k)) := by
  conv_lhs => rw [uCoeff]
  have h1 : ∑ i ∈ Finset.Ico 1 (n + 1),
      (if _ : i ≤ n then uCoeff i else 0) * (if _ : n + 1 - i ≤ n then uCoeff (n + 1 - i) else 0) =
      ∑ i ∈ Finset.Ico 1 (n + 1), uCoeff i * uCoeff (n + 1 - i) := by
    refine Finset.sum_congr rfl fun i hi => ?_
    have hi' := Finset.mem_Ico.mp hi
    simp [show i ≤ n by omega, show n + 1 - i ≤ n by omega]
  have h2 : ∑ i ∈ Finset.Ico 1 (n + 1), ∑ j ∈ Finset.Ico 1 (n + 1 - i),
      (if _ : i ≤ n then uCoeff i else 0) * (if _ : j ≤ n then uCoeff j else 0) *
        (if _ : n + 1 - i - j ≤ n then uCoeff (n + 1 - i - j) else 0) =
      ∑ i ∈ Finset.Ico 1 (n + 1), ∑ j ∈ Finset.Ico 1 (n + 1 - i),
        uCoeff i * uCoeff j * uCoeff (n + 1 - i - j) := by
    refine Finset.sum_congr rfl fun i hi => Finset.sum_congr rfl fun j hj => ?_
    have hi' := Finset.mem_Ico.mp hi
    have hj' := Finset.mem_Ico.mp hj
    simp [show i ≤ n by omega, show j ≤ n by omega, show n + 1 - i - j ≤ n by omega]
  have h3 : ∑ i ∈ Finset.range (n + 1),
      (if _ : i ≤ n then uCoeff i else 0) * (if _ : n - i ≤ n then uCoeff (n - i) else 0) =
      ∑ i ∈ Finset.range (n + 1), uCoeff i * uCoeff (n - i) := by
    refine Finset.sum_congr rfl fun i hi => ?_
    have hi' := Finset.mem_range.mp hi
    simp [show i ≤ n by omega, show n - i ≤ n by omega]
  have h4 : ∑ i ∈ Finset.range (n + 1), ∑ j ∈ Finset.range (n + 1 - i),
      ∑ k ∈ Finset.range (n + 1 - i - j),
        (if _ : i ≤ n then uCoeff i else 0) * (if _ : j ≤ n then uCoeff j else 0) *
          (if _ : k ≤ n then uCoeff k else 0) *
          (if _ : n - i - j - k ≤ n then uCoeff (n - i - j - k) else 0) =
      ∑ i ∈ Finset.range (n + 1), ∑ j ∈ Finset.range (n + 1 - i),
        ∑ k ∈ Finset.range (n + 1 - i - j),
          uCoeff i * uCoeff j * uCoeff k * uCoeff (n - i - j - k) := by
    refine Finset.sum_congr rfl fun i hi => Finset.sum_congr rfl fun j hj =>
      Finset.sum_congr rfl fun k hk => ?_
    have hi' := Finset.mem_range.mp hi
    have hj' := Finset.mem_range.mp hj
    have hk' := Finset.mem_range.mp hk
    simp [show i ≤ n by omega, show j ≤ n by omega, show k ≤ n by omega,
      show n - i - j - k ≤ n by omega]
  rw [h1, h2, h3, h4]

noncomputable def u_ps : PowerSeries ℚ := PowerSeries.mk uCoeff

lemma u_ps_coeff_zero : PowerSeries.constantCoeff u_ps = 0 := by
  simp [u_ps, PowerSeries.constantCoeff_mk, uCoeff]

lemma coeff_mul_eq_sum_range {R : Type*} [Semiring R] (f g : PowerSeries R) (n : ℕ) :
    PowerSeries.coeff n (f * g) =
      ∑ i ∈ Finset.range (n + 1), PowerSeries.coeff i f * PowerSeries.coeff (n - i) g := by
  rw [PowerSeries.coeff_mul]
  exact Finset.Nat.sum_antidiagonal_eq_sum_range_succ
    (fun i j => PowerSeries.coeff i f * PowerSeries.coeff j g) n

lemma u_ps_sq_coeff (n : ℕ) :
    PowerSeries.coeff n (u_ps ^ 2) =
      ∑ i ∈ Finset.range (n + 1), uCoeff i * uCoeff (n - i) := by
  rw [pow_two, coeff_mul_eq_sum_range]
  simp [u_ps, PowerSeries.coeff_mk]

lemma u_ps_sq_coeff_Ico (n : ℕ) :
    PowerSeries.coeff (n + 1) (u_ps ^ 2) =
      ∑ i ∈ Finset.Ico 1 (n + 1), uCoeff i * uCoeff (n + 1 - i) := by
  rw [u_ps_sq_coeff (n + 1), Finset.sum_range_succ, Nat.sub_self, uCoeff, mul_zero, add_zero,
      sum_range_eq_zero_add_Ico _ (by omega)]
  simp [uCoeff]

lemma u_ps_cube_coeff_Ico (n : ℕ) :
    PowerSeries.coeff (n + 1) (u_ps ^ 3) =
      ∑ i ∈ Finset.Ico 1 (n + 1), ∑ j ∈ Finset.Ico 1 (n + 1 - i),
        uCoeff i * uCoeff j * uCoeff (n + 1 - i - j) := by
  rw [show (3 : ℕ) = 1 + 2 by rfl, pow_add, pow_one, coeff_mul_eq_sum_range]
  simp_rw [u_ps_sq_coeff, u_ps, PowerSeries.coeff_mk, Finset.mul_sum]
  rw [Finset.sum_range_succ, Nat.sub_self]
  have hlast : ∑ j ∈ Finset.range 1, uCoeff (n + 1) * (uCoeff j * uCoeff (0 - j)) = 0 := by
    simp [uCoeff]
  rw [hlast, add_zero, sum_range_eq_zero_add_Ico _ (by omega)]
  have hfirst : ∑ j ∈ Finset.range (n + 1 + 1), uCoeff 0 * (uCoeff j * uCoeff (n + 1 - j)) = 0 := by
    simp [uCoeff]
  simp only [Nat.sub_zero]
  rw [hfirst, zero_add]
  refine Finset.sum_congr rfl fun i hi => ?_
  have hi' := Finset.mem_Ico.mp hi
  have hpos : 0 < n + 1 - i := by omega
  rw [Finset.sum_range_succ, Nat.sub_self, uCoeff, mul_zero, mul_zero, add_zero,
      sum_range_eq_zero_add_Ico _ hpos]
  simp only [uCoeff, zero_mul, mul_zero, zero_add]
  refine Finset.sum_congr rfl fun j _ => by ring

lemma u_ps_pow4_coeff (n : ℕ) :
    PowerSeries.coeff n (u_ps ^ 4) =
      ∑ i ∈ Finset.range (n + 1), ∑ j ∈ Finset.range (n + 1 - i),
        ∑ k ∈ Finset.range (n + 1 - i - j),
          uCoeff i * uCoeff j * uCoeff k * uCoeff (n - i - j - k) := by
  rw [show (4 : ℕ) = 1 + (1 + 2) by rfl, pow_add, pow_one, coeff_mul_eq_sum_range]
  simp_rw [pow_add, pow_one, coeff_mul_eq_sum_range, u_ps_sq_coeff, u_ps, PowerSeries.coeff_mk,
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun i hi => ?_
  have hi' := Finset.mem_range.mp hi
  have hsub1 : n - i + 1 = n + 1 - i := by omega
  rw [hsub1]
  refine Finset.sum_congr rfl fun j hj => ?_
  have hj' := Finset.mem_range.mp hj
  have hsub2 : n - i - j + 1 = n + 1 - i - j := by omega
  rw [hsub2]
  refine Finset.sum_congr rfl fun k _ => by ring

lemma u_ps_eq : u_ps * (1 - u_ps) ^ 2 = PowerSeries.X * (1 + u_ps ^ 2) ^ 2 := by
  refine PowerSeries.ext fun n => ?_
  have hL : u_ps * (1 - u_ps) ^ 2 = u_ps - PowerSeries.C 2 * u_ps ^ 2 + u_ps ^ 3 := by
    rw [map_ofNat]; ring
  have hR : PowerSeries.X * (1 + u_ps ^ 2) ^ 2 =
      PowerSeries.X + PowerSeries.C 2 * (PowerSeries.X * u_ps ^ 2) + PowerSeries.X * u_ps ^ 4 := by
    rw [map_ofNat]; ring
  rw [hL, hR]
  cases n with
  | zero =>
    simp [u_ps, PowerSeries.coeff_mk, uCoeff, PowerSeries.coeff_zero_X_mul, PowerSeries.coeff_C_mul]
  | succ n =>
    simp only [map_add, map_sub, PowerSeries.coeff_C_mul, PowerSeries.coeff_X,
      PowerSeries.coeff_succ_X_mul, u_ps_sq_coeff_Ico, u_ps_cube_coeff_Ico,
      u_ps_sq_coeff, u_ps_pow4_coeff]
    have hcoeff : PowerSeries.coeff (n + 1) u_ps = uCoeff (n + 1) := by
      simp [u_ps, PowerSeries.coeff_mk]
    rw [hcoeff, uCoeff_succ]
    have hif : (if n + 1 = 1 then (1 : ℚ) else 0) = if n = 0 then 1 else 0 := by
      by_cases hn : n = 0 <;> simp [hn]
    rw [hif]
    generalize (if n = 0 then (1 : ℚ) else 0) = c0
    generalize (∑ i ∈ Finset.Ico 1 (n + 1), uCoeff i * uCoeff (n + 1 - i)) = s2
    generalize (∑ i ∈ Finset.Ico 1 (n + 1), ∑ j ∈ Finset.Ico 1 (n + 1 - i),
      uCoeff i * uCoeff j * uCoeff (n + 1 - i - j)) = s3
    generalize (∑ i ∈ Finset.range (n + 1), uCoeff i * uCoeff (n - i)) = t2
    generalize (∑ i ∈ Finset.range (n + 1), ∑ j ∈ Finset.range (n + 1 - i),
      ∑ k ∈ Finset.range (n + 1 - i - j),
        uCoeff i * uCoeff j * uCoeff k * uCoeff (n - i - j - k)) = t4
    ring

-- Unit denominators in `PowerSeries ℚ`
lemma isUnit_one_sub_u : IsUnit (1 - u_ps) := by
  rw [PowerSeries.isUnit_iff_constantCoeff, map_sub, map_one, u_ps_coeff_zero, sub_zero]
  exact isUnit_one

lemma isUnit_one_add_u_sq : IsUnit (1 + u_ps ^ 2) := by
  rw [PowerSeries.isUnit_iff_constantCoeff, map_add, map_one, map_pow, u_ps_coeff_zero]
  norm_num

noncomputable def invOneSubU : PowerSeries ℚ := ((isUnit_one_sub_u.unit⁻¹ : (PowerSeries ℚ)ˣ) : PowerSeries ℚ)
noncomputable def invOneAddUSq : PowerSeries ℚ := ((isUnit_one_add_u_sq.unit⁻¹ : (PowerSeries ℚ)ˣ) : PowerSeries ℚ)

lemma one_sub_u_mul_inv : (1 - u_ps) * invOneSubU = 1 := isUnit_one_sub_u.mul_val_inv
lemma one_add_u_sq_mul_inv : (1 + u_ps ^ 2) * invOneAddUSq = 1 := isUnit_one_add_u_sq.mul_val_inv

noncomputable def sqD0_ps : PowerSeries ℚ := (1 - u_ps) ^ 2 * invOneAddUSq ^ 2
noncomputable def p_ps : PowerSeries ℚ := 2 * u_ps * (1 + u_ps ^ 2) * invOneSubU ^ 2
noncomputable def q_ps : PowerSeries ℚ := u_ps ^ 2

lemma sqD0_const : PowerSeries.constantCoeff sqD0_ps = 1 := by
  have hinv : PowerSeries.constantCoeff invOneAddUSq = 1 := by
    have h := congrArg PowerSeries.constantCoeff one_add_u_sq_mul_inv
    simp [map_mul, map_add, map_pow, u_ps_coeff_zero] at h
    exact h
  simp [sqD0_ps, map_mul, map_pow, map_sub, u_ps_coeff_zero, hinv]

lemma p_ps_const : PowerSeries.constantCoeff p_ps = 0 := by
  simp [p_ps, map_mul, u_ps_coeff_zero]

lemma q_ps_const : PowerSeries.constantCoeff q_ps = 0 := by
  simp [q_ps, map_pow, u_ps_coeff_zero]

noncomputable def A_pos : PowerSeries L1 :=
  1 - embQ1_ps p_ps * PowerSeries.C (x1 1) + embQ1_ps q_ps * PowerSeries.C (x1 2)

noncomputable def A_neg : PowerSeries L1 := invX1_ps A_pos

lemma A_neg_eq :
    A_neg = 1 - embQ1_ps p_ps * PowerSeries.C (x1 (-1)) +
      embQ1_ps q_ps * PowerSeries.C (x1 (-2)) := by
  unfold A_neg A_pos
  have hQ : ∀ F : PowerSeries ℚ, invX1_ps (embQ1_ps F) = embQ1_ps F := by
    intro F; refine PowerSeries.ext fun n => ?_
    simp only [invX1_ps, embQ1_ps, PowerSeries.coeff_map, embQ1_apply, invX1_single, neg_zero]
  have hC1 : invX1_ps (PowerSeries.C (x1 1)) = PowerSeries.C (x1 (-1)) := by
    simp [invX1_ps, PowerSeries.map_C, invX1_x1]
  have hC2 : invX1_ps (PowerSeries.C (x1 2)) = PowerSeries.C (x1 (-2)) := by
    simp [invX1_ps, PowerSeries.map_C, invX1_x1]
  simp only [map_add, map_sub, map_mul, map_one, hQ, hC1, hC2]

lemma Delta1_factorization :
    embQ1_ps (sqD0_ps ^ 2) * A_pos * A_neg = Delta1 := by
  -- Clear denominators by multiplying by the unit embQ1_ps ((1 - u_ps)^4 * (1 + u_ps^2)^4)
  have hu1 : IsUnit (embQ1_ps ((1 - u_ps) ^ 4 * (1 + u_ps ^ 2) ^ 4)) :=
    ((isUnit_one_sub_u.pow 4).mul (isUnit_one_add_u_sq.pow 4)).map embQ1_ps
  apply hu1.mul_left_cancel
  -- Express every factor cleanly in terms of embQ1_ps u_ps and C (x1 ±1, ±2)
  set U : PowerSeries L1 := embQ1_ps u_ps
  have hX : (PowerSeries.X : PowerSeries L1) * (1 + U ^ 2) ^ 2 = U * (1 - U) ^ 2 := by
    have h := congrArg embQ1_ps u_ps_eq
    simp only [map_mul, map_pow, map_sub, map_add, map_one, embQ1_ps, PowerSeries.map_X] at h
    exact h.symm
  have hsqD0 : embQ1_ps sqD0_ps * (1 + U ^ 2) ^ 2 = (1 - U) ^ 2 := by
    have h : sqD0_ps * (1 + u_ps ^ 2) ^ 2 = (1 - u_ps) ^ 2 := by
      unfold sqD0_ps
      calc (1 - u_ps) ^ 2 * invOneAddUSq ^ 2 * (1 + u_ps ^ 2) ^ 2
          = (1 - u_ps) ^ 2 * ((1 + u_ps ^ 2) * invOneAddUSq) ^ 2 := by ring
        _ = (1 - u_ps) ^ 2 := by rw [one_add_u_sq_mul_inv, one_pow, mul_one]
    have hm := congrArg embQ1_ps h
    simpa only [map_mul, map_pow, map_sub, map_add, map_one] using hm
  have hp : embQ1_ps p_ps * (1 - U) ^ 2 = 2 * U * (1 + U ^ 2) := by
    have h : p_ps * (1 - u_ps) ^ 2 = 2 * u_ps * (1 + u_ps ^ 2) := by
      unfold p_ps
      calc 2 * u_ps * (1 + u_ps ^ 2) * invOneSubU ^ 2 * (1 - u_ps) ^ 2
          = 2 * u_ps * (1 + u_ps ^ 2) * ((1 - u_ps) * invOneSubU) ^ 2 := by ring
        _ = 2 * u_ps * (1 + u_ps ^ 2) := by rw [one_sub_u_mul_inv, one_pow, mul_one]
    have hm := congrArg embQ1_ps h
    simpa only [map_mul, map_pow, map_sub, map_add, map_one, map_ofNat] using hm
  have hq : embQ1_ps q_ps = U ^ 2 := by
    simp only [q_ps, map_pow]; rfl
  -- Expand LHS * ((1-U)^4 * (1+U^2)^4)
  have hLHS : embQ1_ps ((1 - u_ps) ^ 4 * (1 + u_ps ^ 2) ^ 4) *
      (embQ1_ps (sqD0_ps ^ 2) * A_pos * A_neg) =
      (1 - U) ^ 4 *
        ((1 - U) ^ 2 - 2 * U * (1 + U ^ 2) * PowerSeries.C (x1 1) +
          U ^ 2 * (1 - U) ^ 2 * PowerSeries.C (x1 2)) *
        ((1 - U) ^ 2 - 2 * U * (1 + U ^ 2) * PowerSeries.C (x1 (-1)) +
          U ^ 2 * (1 - U) ^ 2 * PowerSeries.C (x1 (-2))) := by
    rw [A_pos, A_neg_eq, hq]
    simp only [map_mul, map_pow, map_sub, map_add, map_one]
    have hs1 : (embQ1_ps sqD0_ps * (1 + U ^ 2) ^ 2) ^ 2 = (1 - U) ^ 4 := by
      rw [hsqD0]; ring
    linear_combination
      ((1 - U) ^ 2 - embQ1_ps p_ps * (1 - U) ^ 2 * PowerSeries.C (x1 1) +
        U ^ 2 * (1 - U) ^ 2 * PowerSeries.C (x1 2)) *
      ((1 - U) ^ 2 - embQ1_ps p_ps * (1 - U) ^ 2 * PowerSeries.C (x1 (-1)) +
        U ^ 2 * (1 - U) ^ 2 * PowerSeries.C (x1 (-2))) * hs1
      + (-(1 - U) ^ 4 * PowerSeries.C (x1 1) *
          ((1 - U) ^ 2 - embQ1_ps p_ps * (1 - U) ^ 2 * PowerSeries.C (x1 (-1)) +
            U ^ 2 * (1 - U) ^ 2 * PowerSeries.C (x1 (-2)))) * hp
      + (-(1 - U) ^ 4 * PowerSeries.C (x1 (-1)) *
          ((1 - U) ^ 2 - 2 * U * (1 + U ^ 2) * PowerSeries.C (x1 1) +
            U ^ 2 * (1 - U) ^ 2 * PowerSeries.C (x1 2))) * hp
  -- Expand RHS * ((1-U)^4 * (1+U^2)^4)
  have hRHS : embQ1_ps ((1 - u_ps) ^ 4 * (1 + u_ps ^ 2) ^ 4) * Delta1 =
      (1 - U) ^ 4 *
        (((1 + U ^ 2) ^ 2 - U * (1 - U) ^ 2 * PowerSeries.C b0) ^ 2 -
          4 * U ^ 2 * (1 - U) ^ 4 * PowerSeries.C b0) := by
    unfold Delta1
    simp only [map_mul, map_pow, map_sub, map_add, map_one]
    linear_combination
      (1 - U) ^ 4 * ((1 + U ^ 2) ^ 2 - PowerSeries.X * (1 + U ^ 2) ^ 2 * PowerSeries.C b0 +
        (1 + U ^ 2) ^ 2 - U * (1 - U) ^ 2 * PowerSeries.C b0) * (-PowerSeries.C b0) * hX
      - 4 * (1 - U) ^ 4 * PowerSeries.C b0 *
          (PowerSeries.X * (1 + U ^ 2) ^ 2 + U * (1 - U) ^ 2) * hX
  rw [hLHS, hRHS]
  -- Pure Laurent-polynomial identity in x1 1 and x1 (-1)!
  set X1 : PowerSeries L1 := PowerSeries.C (x1 1)
  set Xm1 : PowerSeries L1 := PowerSeries.C (x1 (-1))
  have hXinv : X1 * Xm1 = 1 := by
    show PowerSeries.C (x1 1) * PowerSeries.C (x1 (-1)) = 1
    rw [← map_mul, x1_mul]; simp [x1_zero]
  have hX2 : PowerSeries.C (x1 2) = X1 ^ 2 := by
    rw [pow_two, ← map_mul, x1_mul]; norm_num
  have hXm2 : PowerSeries.C (x1 (-2)) = Xm1 ^ 2 := by
    rw [pow_two, ← map_mul, x1_mul]; norm_num
  have hb0C : PowerSeries.C b0 = 2 + X1 + Xm1 := by
    unfold b0 a0 c0
    simp only [add_mul, mul_add, one_mul, mul_one, x1_mul, map_add, map_one]
    have h0 : PowerSeries.C (x1 (1 + -1)) = 1 := by simp [x1_zero]
    rw [h0]
    ring
  rw [hX2, hXm2, hb0C]
  -- Reduce every X1 * Xm1 to 1 via linear_combination!
  have hX12 : X1 ^ 2 * Xm1 = X1 := by calc X1 ^ 2 * Xm1 = X1 * (X1 * Xm1) := by ring
    _ = X1 := by rw [hXinv, mul_one]
  have hXm12 : X1 * Xm1 ^ 2 = Xm1 := by calc X1 * Xm1 ^ 2 = (X1 * Xm1) * Xm1 := by ring
    _ = Xm1 := by rw [hXinv, one_mul]
  have hX22 : X1 ^ 2 * Xm1 ^ 2 = 1 := by calc X1 ^ 2 * Xm1 ^ 2 = (X1 * Xm1) ^ 2 := by ring
    _ = 1 := by rw [hXinv, one_pow]
  -- Expand both sides explicitly and reduce products of X1 and Xm1
  linear_combination
    (4 * (1 - U) ^ 4 * U ^ 2 * (1 + U ^ 2) ^ 2 - 2 * (1 - U) ^ 8 * U ^ 2) * hXinv
    + (-2 * (1 - U) ^ 6 * U ^ 3 * (1 + U ^ 2)) * hX12
    + (-2 * (1 - U) ^ 6 * U ^ 3 * (1 + U ^ 2)) * hXm12
    + ((1 - U) ^ 8 * U ^ 4) * hX22

/-! ### Square root of `A_pos` supported on `i ≥ 1` -/

noncomputable def gA_ps : PowerSeries L1 :=
  -embQ1_ps p_ps * PowerSeries.C (x1 1) + embQ1_ps q_ps * PowerSeries.C (x1 2)

lemma A_pos_eq_one_add_gA : A_pos = 1 + gA_ps := by
  unfold A_pos gA_ps; ring

lemma gA_ps_coeff_zero : PowerSeries.coeff 0 gA_ps = 0 := by
  unfold gA_ps
  rw [map_add, PowerSeries.coeff_mul_C, PowerSeries.coeff_mul_C, map_neg,
      PowerSeries.coeff_zero_eq_constantCoeff]
  have hp0 : PowerSeries.constantCoeff (embQ1_ps p_ps) = 0 := by
    rw [← PowerSeries.coeff_zero_eq_constantCoeff, embQ1_ps, PowerSeries.coeff_map,
        PowerSeries.coeff_zero_eq_constantCoeff, p_ps_const, map_zero]
  have hq0 : PowerSeries.constantCoeff (embQ1_ps q_ps) = 0 := by
    rw [← PowerSeries.coeff_zero_eq_constantCoeff, embQ1_ps, PowerSeries.coeff_map,
        PowerSeries.coeff_zero_eq_constantCoeff, q_ps_const, map_zero]
  simp [hp0, hq0]

lemma gA_ps_coeff_apply (n : ℕ) (i : ℤ) :
    (PowerSeries.coeff n gA_ps).coeff i =
      (if i = 1 then -(PowerSeries.coeff n p_ps) else 0) +
      (if i = 2 then PowerSeries.coeff n q_ps else 0) := by
  unfold gA_ps
  rw [map_add, PowerSeries.coeff_mul_C, PowerSeries.coeff_mul_C, map_neg,
      AddMonoidAlgebra.coeff_add, Finsupp.add_apply]
  have h1 : (-(PowerSeries.coeff n (embQ1_ps p_ps)) * x1 1).coeff i =
      if i = 1 then -(PowerSeries.coeff n p_ps) else 0 := by
    rw [neg_mul, AddMonoidAlgebra.coeff_neg, Finsupp.neg_apply]
    simp only [embQ1_ps, PowerSeries.coeff_map, embQ1_apply,
      x1, AddMonoidAlgebra.single_mul_single, zero_add, mul_one, AddMonoidAlgebra.coeff_single,
      Finsupp.single_apply]
    by_cases hi : i = 1
    · subst hi; simp
    · have hne : (1 : ℤ) ≠ i := fun h => hi h.symm
      simp [hi, hne]
  have h2 : (PowerSeries.coeff n (embQ1_ps q_ps) * x1 2).coeff i =
      if i = 2 then PowerSeries.coeff n q_ps else 0 := by
    simp only [embQ1_ps, PowerSeries.coeff_map, embQ1_apply,
      x1, AddMonoidAlgebra.single_mul_single, zero_add, mul_one, AddMonoidAlgebra.coeff_single,
      Finsupp.single_apply]
    by_cases hi : i = 2
    · subst hi; simp
    · have hne : (2 : ℤ) ≠ i := fun h => hi h.symm
      simp [hi, hne]
  rw [h1, h2]

noncomputable def sqACoeff : ℕ → L1
  | 0 => 1
  | n + 1 =>
    (1 / 2 : ℚ) • (PowerSeries.coeff (n + 1) gA_ps -
      ∑ k ∈ Finset.Ico 1 (n + 1),
        (if _ : k ≤ n then sqACoeff k else 0) *
          (if _ : n + 1 - k ≤ n then sqACoeff (n + 1 - k) else 0))
termination_by n => n
decreasing_by all_goals omega

lemma sqACoeff_zero : sqACoeff 0 = 1 := by rw [sqACoeff]

lemma sqACoeff_succ (n : ℕ) :
    sqACoeff (n + 1) =
    (1 / 2 : ℚ) • (PowerSeries.coeff (n + 1) gA_ps -
      ∑ k ∈ Finset.Ico 1 (n + 1), sqACoeff k * sqACoeff (n + 1 - k)) := by
  conv_lhs => rw [sqACoeff]
  congr 2
  refine Finset.sum_congr rfl fun k hk => ?_
  have hk' := Finset.mem_Ico.mp hk
  simp [show k ≤ n by omega, show n + 1 - k ≤ n by omega]

noncomputable def sqA_pos : PowerSeries L1 := PowerSeries.mk sqACoeff
noncomputable def sqA_neg : PowerSeries L1 := invX1_ps sqA_pos

lemma sqA_pos_const : PowerSeries.constantCoeff sqA_pos = 1 := by
  simp [sqA_pos, PowerSeries.constantCoeff_mk, sqACoeff_zero]

lemma sqA_pos_sq : sqA_pos ^ 2 = A_pos := by
  rw [A_pos_eq_one_add_gA]
  refine PowerSeries.ext fun n => ?_
  rw [pow_two, coeff_mul_eq_sum_range]
  simp only [sqA_pos, PowerSeries.coeff_mk, map_add]
  cases n with
  | zero =>
    simp [sqACoeff_zero, gA_ps_coeff_zero]
  | succ n =>
    rw [Finset.sum_range_succ, Nat.sub_self, sum_range_eq_zero_add_Ico _ (by omega)]
    rw [Nat.sub_zero, sqACoeff_zero, one_mul, mul_one,
        show (PowerSeries.coeff (n + 1)) (1 : PowerSeries L1) = 0 by simp, zero_add]
    have hrearr : sqACoeff (n + 1) + ∑ i ∈ Finset.Ico 1 (n + 1), sqACoeff i * sqACoeff (n + 1 - i) +
        sqACoeff (n + 1) =
        (2 : ℚ) • sqACoeff (n + 1) + ∑ i ∈ Finset.Ico 1 (n + 1), sqACoeff i * sqACoeff (n + 1 - i) := by
      rw [two_smul]; abel
    rw [hrearr, sqACoeff_succ, smul_smul]
    norm_num

lemma sqA_neg_sq : sqA_neg ^ 2 = A_neg := by
  unfold sqA_neg A_neg
  rw [← map_pow, sqA_pos_sq]

lemma sqA_neg_const : PowerSeries.constantCoeff sqA_neg = 1 := by
  unfold sqA_neg
  rw [← PowerSeries.coeff_zero_eq_constantCoeff, invX1_ps, PowerSeries.coeff_map,
      PowerSeries.coeff_zero_eq_constantCoeff, sqA_pos_const, map_one]

lemma mul_coeff_eq_zero_of_support {f g : L1} {a b k : ℤ}
    (hf : ∀ i < a, f.coeff i = 0) (hg : ∀ j < b, g.coeff j = 0) (hk : k < a + b) :
    (f * g).coeff k = 0 := by
  rw [AddMonoidAlgebra.coeff_mul]
  unfold Finsupp.sum
  refine Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun j _ => ?_
  dsimp only
  split_ifs with heq
  · by_cases h1 : i < a
    · simp [hf i h1]
    · have h2 : j < b := by omega
      simp [hg j h2]
  · rfl

lemma sqACoeff_support_pos : ∀ n : ℕ, 1 ≤ n → ∀ i : ℤ, i ≤ 0 → (sqACoeff n).coeff i = 0 := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro hn i hi
    cases n with
    | zero => omega
    | succ m =>
      rw [sqACoeff_succ, AddMonoidAlgebra.coeff_smul, Finsupp.smul_apply,
          AddMonoidAlgebra.coeff_sub, Finsupp.sub_apply, gA_ps_coeff_apply, coeff_sum]
      have h1 : (if i = 1 then -(PowerSeries.coeff (m + 1) p_ps) else 0) = 0 := by
        split_ifs <;> [omega; rfl]
      have h2 : (if i = 2 then PowerSeries.coeff (m + 1) q_ps else 0) = 0 := by
        split_ifs <;> [omega; rfl]
      have hsum : ∑ k ∈ Finset.Ico 1 (m + 1), (sqACoeff k * sqACoeff (m + 1 - k)).coeff i = 0 := by
        refine Finset.sum_eq_zero fun k hk => ?_
        have hk' := Finset.mem_Ico.mp hk
        exact mul_coeff_eq_zero_of_support (a := 1) (b := 1)
          (fun r hr => ih k (by omega) (by omega) r (by omega))
          (fun r hr => ih (m + 1 - k) (by omega) (by omega) r (by omega))
          (by omega)
      rw [h1, h2, hsum]
      simp

lemma sqACoeff_support_nonneg (n : ℕ) (i : ℤ) (hi : i < 0) : (sqACoeff n).coeff i = 0 := by
  cases n with
  | zero =>
    rw [sqACoeff_zero]
    change (AddMonoidAlgebra.single (0 : ℤ) (1 : ℚ)).coeff i = 0
    rw [AddMonoidAlgebra.coeff_single, Finsupp.single_apply]
    have hne : (0 : ℤ) ≠ i := by omega
    simp [hne]
  | succ m =>
    exact sqACoeff_support_pos (m + 1) (by omega) i (by omega)

lemma sqA_pos_support_nonneg (n : ℕ) (i : ℤ) (hi : i < 0) :
    (PowerSeries.coeff n sqA_pos).coeff i = 0 := by
  simpa [sqA_pos, PowerSeries.coeff_mk] using sqACoeff_support_nonneg n i hi

lemma sqACoeff_at_zero (n : ℕ) : (sqACoeff n).coeff 0 = if n = 0 then 1 else 0 := by
  cases n with
  | zero =>
    rw [sqACoeff_zero]
    change (AddMonoidAlgebra.single (0 : ℤ) (1 : ℚ)).coeff 0 = if 0 = 0 then 1 else 0
    simp [AddMonoidAlgebra.coeff_single]
  | succ m =>
    simpa using sqACoeff_support_pos (m + 1) (by omega) 0 le_rfl

lemma sqACoeff_at_one (n : ℕ) : (sqACoeff n).coeff 1 = -(1 / 2 : ℚ) * PowerSeries.coeff n p_ps := by
  cases n with
  | zero =>
    rw [PowerSeries.coeff_zero_eq_constantCoeff, p_ps_const, mul_zero, sqACoeff_zero]
    change (AddMonoidAlgebra.single (0 : ℤ) (1 : ℚ)).coeff 1 = 0
    rw [AddMonoidAlgebra.coeff_single, Finsupp.single_apply]
    norm_num
  | succ m =>
    rw [sqACoeff_succ, AddMonoidAlgebra.coeff_smul, Finsupp.smul_apply,
        AddMonoidAlgebra.coeff_sub, Finsupp.sub_apply, gA_ps_coeff_apply, coeff_sum]
    have hsum : ∑ k ∈ Finset.Ico 1 (m + 1), (sqACoeff k * sqACoeff (m + 1 - k)).coeff 1 = 0 := by
      refine Finset.sum_eq_zero fun k hk => ?_
      have hk' := Finset.mem_Ico.mp hk
      exact mul_coeff_eq_zero_of_support (a := 1) (b := 1)
        (fun r hr => sqACoeff_support_pos k (by omega) r (by omega))
        (fun r hr => sqACoeff_support_pos (m + 1 - k) (by omega) r (by omega))
        (by omega)
    rw [hsum]
    norm_num

-- Inverse of `sqA_pos` and its support/low coefficients
lemma isUnit_sqA_pos : IsUnit sqA_pos := by
  rw [PowerSeries.isUnit_iff_constantCoeff, sqA_pos_const]
  exact isUnit_one

noncomputable def invSqA_pos : PowerSeries L1 :=
  ((isUnit_sqA_pos.unit⁻¹ : (PowerSeries L1)ˣ) : PowerSeries L1)

lemma sqA_pos_mul_inv : sqA_pos * invSqA_pos = 1 := isUnit_sqA_pos.mul_val_inv

lemma invSqA_pos_support_nonneg : ∀ n : ℕ, ∀ i : ℤ, i < 0 →
    (PowerSeries.coeff n invSqA_pos).coeff i = 0 := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro i hi
    have hm := congrArg (PowerSeries.coeff n) sqA_pos_mul_inv
    rw [coeff_mul_eq_sum_range] at hm
    cases n with
    | zero =>
      rw [Finset.sum_range_one] at hm
      simp only [Nat.sub_zero, sqA_pos, PowerSeries.coeff_mk, sqACoeff_zero, one_mul,
        PowerSeries.coeff_zero_eq_constantCoeff, map_one] at hm
      rw [PowerSeries.coeff_zero_eq_constantCoeff, hm]
      change (AddMonoidAlgebra.single (0 : ℤ) (1 : ℚ)).coeff i = 0
      rw [AddMonoidAlgebra.coeff_single, Finsupp.single_apply]
      have hne : (0 : ℤ) ≠ i := by omega
      simp [hne]
    | succ m =>
      rw [sum_range_eq_zero_add_Ico _ (by omega)] at hm
      have h0 : PowerSeries.coeff 0 sqA_pos = 1 := by
        simp [sqA_pos, PowerSeries.coeff_mk, sqACoeff_zero]
      rw [h0, Nat.sub_zero, one_mul] at hm
      have h1 : PowerSeries.coeff (m + 1) (1 : PowerSeries L1) = 0 := by simp
      rw [h1] at hm
      have hneg : PowerSeries.coeff (m + 1) invSqA_pos =
          -∑ k ∈ Finset.Ico 1 (m + 2),
            sqACoeff k * PowerSeries.coeff (m + 1 - k) invSqA_pos := by
        have : PowerSeries.coeff (m + 1) invSqA_pos +
            ∑ k ∈ Finset.Ico 1 (m + 2),
              sqACoeff k * PowerSeries.coeff (m + 1 - k) invSqA_pos = 0 := by
          simpa [sqA_pos, PowerSeries.coeff_mk] using hm
        exact eq_neg_of_add_eq_zero_left this
      rw [hneg, AddMonoidAlgebra.coeff_neg, Finsupp.neg_apply, coeff_sum]
      rw [neg_eq_zero]
      refine Finset.sum_eq_zero fun k hk => ?_
      have hk' := Finset.mem_Ico.mp hk
      exact mul_coeff_eq_zero_of_support (a := 1) (b := 0)
        (fun r hr => sqACoeff_support_pos k (by omega) r (by omega))
        (fun r hr => ih (m + 1 - k) (by omega) r hr)
        (by omega)

-- Coefficient extraction `[x^k]` from `PowerSeries L1` to `PowerSeries ℚ`
noncomputable def coeffX_ps (k : ℤ) (F : PowerSeries L1) : PowerSeries ℚ :=
  PowerSeries.mk (fun n => (PowerSeries.coeff n F).coeff k)

lemma coeffX_ps_add (k : ℤ) (F G : PowerSeries L1) :
    coeffX_ps k (F + G) = coeffX_ps k F + coeffX_ps k G := by
  refine PowerSeries.ext fun n => ?_; simp [coeffX_ps, PowerSeries.coeff_mk, AddMonoidAlgebra.coeff_add]

lemma coeffX_ps_neg (k : ℤ) (F : PowerSeries L1) :
    coeffX_ps k (-F) = -coeffX_ps k F := by
  refine PowerSeries.ext fun n => ?_; simp [coeffX_ps, PowerSeries.coeff_mk, AddMonoidAlgebra.coeff_neg]

lemma coeffX_ps_embQ1_mul (k : ℤ) (c : PowerSeries ℚ) (F : PowerSeries L1) :
    coeffX_ps k (embQ1_ps c * F) = c * coeffX_ps k F := by
  refine PowerSeries.ext fun n => ?_
  simp only [coeffX_ps, embQ1_ps, PowerSeries.coeff_mk, coeff_mul_eq_sum_range,
    PowerSeries.coeff_map, embQ1_apply]
  rw [coeff_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [coeff_single_mul, sub_zero]

lemma coeffX_ps_C_x1_mul (k d : ℤ) (F : PowerSeries L1) :
    coeffX_ps k (PowerSeries.C (x1 d) * F) = coeffX_ps (k - d) F := by
  refine PowerSeries.ext fun n => ?_
  simp only [coeffX_ps, PowerSeries.coeff_mk, PowerSeries.coeff_C_mul, x1, coeff_single_mul,
    one_mul]

lemma coeffX_ps_X_mul (k : ℤ) (F : PowerSeries L1) :
    coeffX_ps k (PowerSeries.X * F) = PowerSeries.X * coeffX_ps k F := by
  refine PowerSeries.ext fun n => ?_
  cases n with
  | zero => simp [coeffX_ps, PowerSeries.coeff_mk, PowerSeries.coeff_zero_X_mul]
  | succ n => simp [coeffX_ps, PowerSeries.coeff_mk, PowerSeries.coeff_succ_X_mul]

lemma coeffX_ps_zero_mul_of_nonneg (F G : PowerSeries L1)
    (hF : ∀ n, ∀ i < 0, (PowerSeries.coeff n F).coeff i = 0)
    (hG : ∀ n, ∀ j < 0, (PowerSeries.coeff n G).coeff j = 0) :
    coeffX_ps 0 (F * G) = coeffX_ps 0 F * coeffX_ps 0 G := by
  refine PowerSeries.ext fun n => ?_
  simp only [coeffX_ps, PowerSeries.coeff_mk, coeff_mul_eq_sum_range]
  rw [coeff_sum]
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [AddMonoidAlgebra.coeff_mul]
  have h1 : ∀ a b : ℤ, a + b = 0 →
      (PowerSeries.coeff r F).coeff a * (PowerSeries.coeff (n - r) G).coeff b =
      if a = 0 ∧ b = 0 then
        (PowerSeries.coeff r F).coeff 0 * (PowerSeries.coeff (n - r) G).coeff 0
      else 0 := by
    intro a b hab
    by_cases ha : a = 0
    · have hb : b = 0 := by omega
      simp [ha, hb]
    · by_cases hlt : a < 0
      · simp [ha, hF r a hlt]
      · have hb : b < 0 := by omega
        simp [ha, hG (n - r) b hb]
  rw [Finsupp.sum_eq_single (0 : ℤ)]
  · rw [Finsupp.sum_eq_single (0 : ℤ)]
    · simp
    · intro b _ hb; simp [hb]
    · intro _; simp
  · intro a _ ha
    unfold Finsupp.sum
    refine Finset.sum_eq_zero fun b _ => ?_
    dsimp only
    split_ifs with hab
    · have := h1 a b hab
      simp only [ha, false_and, ↓reduceIte] at this
      exact this
    · rfl
  · intro h0
    unfold Finsupp.sum
    refine Finset.sum_eq_zero fun b _ => ?_
    dsimp only
    split_ifs <;> simp [h0]

lemma coeffX_ps_zero_mul_of_nonpos (F G : PowerSeries L1)
    (hF : ∀ n, ∀ i > 0, (PowerSeries.coeff n F).coeff i = 0)
    (hG : ∀ n, ∀ j > 0, (PowerSeries.coeff n G).coeff j = 0) :
    coeffX_ps 0 (F * G) = coeffX_ps 0 F * coeffX_ps 0 G := by
  have h1 : ∀ H : PowerSeries L1, coeffX_ps 0 (invX1_ps H) = coeffX_ps 0 H := by
    intro H; refine PowerSeries.ext fun n => ?_
    simp [coeffX_ps, invX1_ps, PowerSeries.coeff_mk, PowerSeries.coeff_map, invX1_coeff]
  rw [← h1 (F * G), map_mul]
  rw [coeffX_ps_zero_mul_of_nonneg]
  · rw [h1, h1]
  · intro n i hi
    simp only [invX1_ps, PowerSeries.coeff_map, invX1_coeff]
    exact hF n (-i) (by omega)
  · intro n j hj
    simp only [invX1_ps, PowerSeries.coeff_map, invX1_coeff]
    exact hG n (-j) (by omega)

lemma coeffX_ps_one_mul_of_nonneg (F G : PowerSeries L1)
    (hF : ∀ n, ∀ i < 0, (PowerSeries.coeff n F).coeff i = 0)
    (hG : ∀ n, ∀ j < 0, (PowerSeries.coeff n G).coeff j = 0) :
    coeffX_ps 1 (F * G) =
      coeffX_ps 0 F * coeffX_ps 1 G + coeffX_ps 1 F * coeffX_ps 0 G := by
  refine PowerSeries.ext fun n => ?_
  simp only [coeffX_ps, PowerSeries.coeff_mk, map_add, coeff_mul_eq_sum_range]
  rw [coeff_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [AddMonoidAlgebra.coeff_mul]
  have hsum_inner : ∀ (a : ℤ) (ra : ℚ),
      ((PowerSeries.coeff (n - r) G).coeff.sum fun b rb =>
        if a + b = 1 then ra * rb else 0) =
      ra * (PowerSeries.coeff (n - r) G).coeff (1 - a) := by
    intro a ra
    rw [Finsupp.sum_eq_single (1 - a)]
    · simp
    · intro b _ hb
      have hne : a + b ≠ 1 := by omega
      simp [hne]
    · intro _
      simp
  simp_rw [hsum_inner]
  have hsupp : ∀ a : ℤ, a ≠ 0 → a ≠ 1 →
      (PowerSeries.coeff r F).coeff a * (PowerSeries.coeff (n - r) G).coeff (1 - a) = 0 := by
    intro a ha0 ha1
    by_cases hlt : a < 0
    · simp [hF r a hlt]
    · have hb : 1 - a < 0 := by omega
      simp [hG (n - r) (1 - a) hb]
  unfold Finsupp.sum
  have heq1 : ∑ a ∈ (PowerSeries.coeff r F).coeff.support,
        (PowerSeries.coeff r F).coeff a * (PowerSeries.coeff (n - r) G).coeff (1 - a) =
      ∑ a ∈ ({0, 1} : Finset ℤ),
        (PowerSeries.coeff r F).coeff a * (PowerSeries.coeff (n - r) G).coeff (1 - a) := by
    refine (Finset.sum_subset (s₁ := (PowerSeries.coeff r F).coeff.support)
      (s₂ := (PowerSeries.coeff r F).coeff.support ∪ {0, 1}) Finset.subset_union_left ?_).trans ?_
    · intro a _ hnot
      have h0 : (PowerSeries.coeff r F).coeff a = 0 :=
        Finsupp.notMem_support_iff.mp hnot
      simp [h0]
    · symm
      refine Finset.sum_subset Finset.subset_union_right ?_
      intro a _ hnot
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hnot
      exact hsupp a hnot.1 hnot.2
  rw [heq1, Finset.sum_pair (by norm_num : (0 : ℤ) ≠ 1)]
  norm_num

lemma sqA_pos_coeffX_zero : coeffX_ps 0 sqA_pos = 1 := by
  refine PowerSeries.ext fun n => ?_
  cases n <;> simp [coeffX_ps, sqA_pos, PowerSeries.coeff_mk, sqACoeff_at_zero]

lemma sqA_pos_coeffX_one : coeffX_ps 1 sqA_pos = -(1 / 2 : ℚ) • p_ps := by
  refine PowerSeries.ext fun n => ?_
  simp [coeffX_ps, sqA_pos, PowerSeries.coeff_mk, sqACoeff_at_one]

lemma invSqA_pos_coeffX_zero : coeffX_ps 0 invSqA_pos = 1 := by
  have h := congrArg (coeffX_ps 0) sqA_pos_mul_inv
  rw [coeffX_ps_zero_mul_of_nonneg sqA_pos invSqA_pos sqA_pos_support_nonneg
      invSqA_pos_support_nonneg, sqA_pos_coeffX_zero, one_mul] at h
  have h1 : coeffX_ps 0 (1 : PowerSeries L1) = 1 := by
    refine PowerSeries.ext fun n => ?_
    cases n with
    | zero =>
      simp only [coeffX_ps, PowerSeries.coeff_mk, PowerSeries.coeff_zero_eq_constantCoeff, map_one]
      change (AddMonoidAlgebra.single (0 : ℤ) (1 : ℚ)).coeff 0 = 1
      simp [AddMonoidAlgebra.coeff_single]
    | succ n => simp [coeffX_ps, PowerSeries.coeff_mk]
  rw [h, h1]

lemma invSqA_pos_coeffX_one : coeffX_ps 1 invSqA_pos = (1 / 2 : ℚ) • p_ps := by
  have h := congrArg (coeffX_ps 1) sqA_pos_mul_inv
  rw [coeffX_ps_one_mul_of_nonneg sqA_pos invSqA_pos sqA_pos_support_nonneg
      invSqA_pos_support_nonneg, sqA_pos_coeffX_zero, sqA_pos_coeffX_one,
      invSqA_pos_coeffX_zero, one_mul, mul_one] at h
  have h1 : coeffX_ps 1 (1 : PowerSeries L1) = 0 := by
    refine PowerSeries.ext fun n => ?_
    cases n with
    | zero =>
      simp only [coeffX_ps, PowerSeries.coeff_mk, PowerSeries.coeff_zero_eq_constantCoeff,
        map_one, map_zero]
      change (AddMonoidAlgebra.single (0 : ℤ) (1 : ℚ)).coeff 1 = 0
      rw [AddMonoidAlgebra.coeff_single, Finsupp.single_apply]
      norm_num
    | succ n => simp [coeffX_ps, PowerSeries.coeff_mk]
  rw [h1] at h
  have h2 : coeffX_ps 1 invSqA_pos = -(-(1 / 2 : ℚ) • p_ps) := eq_neg_of_add_eq_zero_left h
  rw [h2, neg_smul, neg_neg]

lemma sqA_neg_support_nonpos (n : ℕ) (i : ℤ) (hi : i > 0) :
    (PowerSeries.coeff n sqA_neg).coeff i = 0 := by
  simp only [sqA_neg, invX1_ps, PowerSeries.coeff_map, invX1_coeff, sqA_pos, PowerSeries.coeff_mk]
  exact sqACoeff_support_nonneg n (-i) (by omega)

lemma sqA_neg_coeffX_zero : coeffX_ps 0 sqA_neg = 1 := by
  refine PowerSeries.ext fun n => ?_
  simp only [coeffX_ps, sqA_neg, invX1_ps, PowerSeries.coeff_mk, PowerSeries.coeff_map,
    invX1_coeff, neg_zero]
  simpa [coeffX_ps, PowerSeries.coeff_mk] using congrArg (PowerSeries.coeff n) sqA_pos_coeffX_zero

lemma sqA_neg_coeffX_neg_one : coeffX_ps (-1) sqA_neg = -(1 / 2 : ℚ) • p_ps := by
  refine PowerSeries.ext fun n => ?_
  simp only [coeffX_ps, sqA_neg, invX1_ps, PowerSeries.coeff_mk, PowerSeries.coeff_map,
    invX1_coeff, neg_neg]
  simpa [coeffX_ps, PowerSeries.coeff_mk] using congrArg (PowerSeries.coeff n) sqA_pos_coeffX_one

-- Uniqueness of square root of 1 with constant term 1 in `PowerSeries L1`
lemma eq_one_of_sq_eq_one (H : PowerSeries L1) (h0 : PowerSeries.constantCoeff H = 1)
    (hsq : H ^ 2 = 1) : H = 1 := by
  refine PowerSeries.ext fun n => ?_
  induction n using Nat.strong_induction_on with
  | h n ih =>
    cases n with
    | zero =>
      rw [PowerSeries.coeff_zero_eq_constantCoeff, h0]; simp
    | succ m =>
      have hm := congrArg (PowerSeries.coeff (m + 1)) hsq
      rw [pow_two, coeff_mul_eq_sum_range, Finset.sum_range_succ, Nat.sub_self,
          sum_range_eq_zero_add_Ico _ (by omega)] at hm
      have h0' : PowerSeries.coeff 0 H = 1 := by
        rw [PowerSeries.coeff_zero_eq_constantCoeff]; exact h0
      rw [h0', Nat.sub_zero, one_mul, mul_one] at hm
      have hmid : ∑ k ∈ Finset.Ico 1 (m + 1),
          PowerSeries.coeff k H * PowerSeries.coeff (m + 1 - k) H = 0 := by
        refine Finset.sum_eq_zero fun k hk => ?_
        have hk' := Finset.mem_Ico.mp hk
        have hzk := ih k (by omega)
        have h1 : PowerSeries.coeff k (1 : PowerSeries L1) = 0 := by
          cases k with | zero => omega | succ _ => simp
        rw [hzk, h1, zero_mul]
      rw [hmid, add_zero] at hm
      have h1 : PowerSeries.coeff (m + 1) (1 : PowerSeries L1) = 0 := by simp
      rw [h1] at hm
      have h2 : (2 : ℚ) • PowerSeries.coeff (m + 1) H = 0 := by
        rw [two_smul]; exact hm
      have h3 : (1 / 2 : ℚ) • ((2 : ℚ) • PowerSeries.coeff (m + 1) H) = 0 := by
        rw [h2, smul_zero]
      rw [smul_smul] at h3
      norm_num at h3
      simpa using h3

lemma ctY_U_mul_sqA_neg :
    ctY_ps U_ps * sqA_neg * embQ1_ps sqD0_ps = invSqA_pos := by
  have hprod_sq : (ctY_ps U_ps * embQ1_ps sqD0_ps * sqA_pos * sqA_neg) ^ 2 = 1 := by
    calc (ctY_ps U_ps * embQ1_ps sqD0_ps * sqA_pos * sqA_neg) ^ 2
        = (ctY_ps U_ps) ^ 2 * (embQ1_ps (sqD0_ps ^ 2) * sqA_pos ^ 2 * sqA_neg ^ 2) := by
            rw [map_pow]; ring
      _ = (ctY_ps U_ps) ^ 2 * Delta1 := by rw [sqA_pos_sq, sqA_neg_sq, Delta1_factorization]
      _ = 1 := ctY_U_sq_mul_Delta1
  have hprod_const :
      PowerSeries.constantCoeff (ctY_ps U_ps * embQ1_ps sqD0_ps * sqA_pos * sqA_neg) = 1 := by
    simp only [map_mul, sqA_pos_const, sqA_neg_const, mul_one]
    have hU0 : PowerSeries.constantCoeff (ctY_ps U_ps) = 1 := by
      rw [← PowerSeries.coeff_zero_eq_constantCoeff]
      simp only [ctY_ps, U_ps, PowerSeries.coeff_mk, pow_zero]
      change ctY2 (AddMonoidAlgebra.single (0, 0) 1) = AddMonoidAlgebra.single 0 1
      simp [ctY2_single]
    have hD0 : PowerSeries.constantCoeff (embQ1_ps sqD0_ps) = 1 := by
      rw [← PowerSeries.coeff_zero_eq_constantCoeff, embQ1_ps, PowerSeries.coeff_map,
          PowerSeries.coeff_zero_eq_constantCoeff, sqD0_const, map_one]
    rw [hU0, hD0, mul_one]
  have hprod : ctY_ps U_ps * embQ1_ps sqD0_ps * sqA_pos * sqA_neg = 1 :=
    eq_one_of_sq_eq_one _ hprod_const hprod_sq
  calc ctY_ps U_ps * sqA_neg * embQ1_ps sqD0_ps
      = ctY_ps U_ps * sqA_neg * embQ1_ps sqD0_ps * (sqA_pos * invSqA_pos) := by
          rw [sqA_pos_mul_inv, mul_one]
    _ = (ctY_ps U_ps * embQ1_ps sqD0_ps * sqA_pos * sqA_neg) * invSqA_pos := by ring
    _ = invSqA_pos := by rw [hprod, one_mul]

lemma two_L1_eq_single : (2 : L1) = AddMonoidAlgebra.single 0 2 := by
  have h1 : (2 : L1) = (1 : L1) + 1 := by ring
  rw [h1]
  change AddMonoidAlgebra.single (0 : ℤ) (1 : ℚ) + AddMonoidAlgebra.single (0 : ℤ) (1 : ℚ) =
    AddMonoidAlgebra.single 0 2
  apply AddMonoidAlgebra.ext
  rw [AddMonoidAlgebra.coeff_add, AddMonoidAlgebra.coeff_single, AddMonoidAlgebra.coeff_single,
      ← Finsupp.single_add]
  norm_num

lemma W0_rational_eq :
    W0 * (1 - u_ps) ^ 4 = (1 + u_ps ^ 2) ^ 2 * (1 - 2 * u_ps - u_ps ^ 2) := by
  have h1 := congrArg (fun F => F * sqA_neg * embQ1_ps sqD0_ps) orbit_ctY_eq
  have hR_simp :
      (PowerSeries.C (x1 1) * (1 - PowerSeries.X * PowerSeries.C b0) -
        PowerSeries.X * PowerSeries.C (1 + x1 (-1)) -
        2 * PowerSeries.X * PowerSeries.C a0 * R1) * ctY_ps U_ps * sqA_neg * embQ1_ps sqD0_ps =
      (-PowerSeries.X * PowerSeries.C (x1 (-1)) +
        (PowerSeries.C (x1 1) - PowerSeries.X * PowerSeries.C (2 + 2 * x1 1 + x1 2) -
          2 * PowerSeries.X * PowerSeries.C a0 * R1)) * invSqA_pos := by
    have hsplit : PowerSeries.C (x1 1) * (1 - PowerSeries.X * PowerSeries.C b0) -
        PowerSeries.X * PowerSeries.C (1 + x1 (-1)) =
        -PowerSeries.X * PowerSeries.C (x1 (-1)) +
          (PowerSeries.C (x1 1) - PowerSeries.X * PowerSeries.C (2 + 2 * x1 1 + x1 2)) := by
      have hxb0 : x1 1 * b0 + (1 + x1 (-1)) = x1 (-1) + (2 + 2 * x1 1 + x1 2) := by
        unfold b0 a0 c0
        have h1' : (1 : L1) = x1 0 := rfl
        rw [h1']
        simp only [add_mul, mul_add, x1_mul]
        norm_num
        rw [x1_zero]
        ring
      have hC := congrArg PowerSeries.C hxb0
      simp only [map_add, map_mul, map_one, map_ofNat] at hC ⊢
      linear_combination -PowerSeries.X * hC
    calc _ = (PowerSeries.C (x1 1) * (1 - PowerSeries.X * PowerSeries.C b0) -
              PowerSeries.X * PowerSeries.C (1 + x1 (-1)) -
              2 * PowerSeries.X * PowerSeries.C a0 * R1) *
            (ctY_ps U_ps * sqA_neg * embQ1_ps sqD0_ps) := by ring
      _ = _ := by rw [ctY_U_mul_sqA_neg, hsplit]; ring
  rw [hR_simp] at h1
  have h0 := congrArg (coeffX_ps 0) h1
  have hLHS0 :
      coeffX_ps 0 ((-PowerSeries.X * PowerSeries.C (1 + x1 (-1)) * Wd + PowerSeries.C (x1 1)) *
        sqA_neg * embQ1_ps sqD0_ps) =
      (-PowerSeries.X * W0 - (1 / 2 : ℚ) • p_ps) * sqD0_ps := by
    rw [mul_comm _ (embQ1_ps sqD0_ps), coeffX_ps_embQ1_mul, add_mul, coeffX_ps_add]
    have hA : coeffX_ps 0 (-PowerSeries.X * PowerSeries.C (1 + x1 (-1)) * Wd * sqA_neg) =
        -PowerSeries.X * W0 := by
      have hre : -PowerSeries.X * PowerSeries.C (1 + x1 (-1)) * Wd * sqA_neg =
          -(PowerSeries.X * ((PowerSeries.C (1 + x1 (-1)) * Wd) * sqA_neg)) := by ring
      rw [hre, coeffX_ps_neg, coeffX_ps_X_mul]
      have hsupp1 : ∀ n, ∀ i > 0,
          (PowerSeries.coeff n (PowerSeries.C (1 + x1 (-1)) * Wd)).coeff i = 0 := by
        intro n i hi
        rw [PowerSeries.coeff_C_mul, add_mul, one_mul, AddMonoidAlgebra.coeff_add,
            Finsupp.add_apply, Wd, PowerSeries.coeff_mk, Wd_coeff_apply]
        unfold x1
        rw [coeff_single_mul, one_mul, Wd_coeff_apply]
        have h1' : ¬(i ≤ 0) := by omega
        have h2' : ¬(i - -1 ≤ 0) := by omega
        rw [if_neg h1', if_neg h2', add_zero]
      rw [coeffX_ps_zero_mul_of_nonpos _ _ hsupp1 sqA_neg_support_nonpos, sqA_neg_coeffX_zero,
          mul_one]
      have hWd0 : coeffX_ps 0 (PowerSeries.C (1 + x1 (-1)) * Wd) = W0 := by
        refine PowerSeries.ext fun n => ?_
        simp only [coeffX_ps, PowerSeries.coeff_mk, PowerSeries.coeff_C_mul, add_mul, one_mul,
          AddMonoidAlgebra.coeff_add, Finsupp.add_apply, Wd, W0, Wd_coeff_apply]
        unfold x1
        rw [coeff_single_mul, one_mul, Wd_coeff_apply]
        norm_num
      rw [hWd0]
      ring
    have hB : coeffX_ps 0 (PowerSeries.C (x1 1) * sqA_neg) = -(1 / 2 : ℚ) • p_ps := by
      rw [coeffX_ps_C_x1_mul]
      simpa using sqA_neg_coeffX_neg_one
    rw [hA, hB, neg_smul]
    ring
  set G_nonneg : PowerSeries L1 :=
    PowerSeries.C (x1 1) - PowerSeries.X * PowerSeries.C (2 + 2 * x1 1 + x1 2) -
      2 * PowerSeries.X * PowerSeries.C a0 * R1
  have hG_supp : ∀ n, ∀ i < 0, (PowerSeries.coeff n G_nonneg).coeff i = 0 := by
    intro n i hi
    unfold G_nonneg
    rw [map_sub, map_sub, AddMonoidAlgebra.coeff_sub, Finsupp.sub_apply,
        AddMonoidAlgebra.coeff_sub, Finsupp.sub_apply]
    have h1' : (PowerSeries.coeff n (PowerSeries.C (x1 1))).coeff i = 0 := by
      rw [PowerSeries.coeff_C]
      split_ifs
      · unfold x1; rw [AddMonoidAlgebra.coeff_single, Finsupp.single_apply]
        have : (1 : ℤ) ≠ i := by omega
        simp [this]
      · simp
    have h2' : (PowerSeries.coeff n (PowerSeries.X * PowerSeries.C (2 + 2 * x1 1 + x1 2))).coeff i = 0 := by
      cases n with
      | zero => rw [PowerSeries.coeff_zero_X_mul]; simp
      | succ m =>
        rw [PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_C]
        split_ifs
        · simp only [AddMonoidAlgebra.coeff_add, Finsupp.add_apply]
          have hc0 : ((2 : L1)).coeff i = 0 := by
            rw [two_L1_eq_single, AddMonoidAlgebra.coeff_single, Finsupp.single_apply]
            have : (0 : ℤ) ≠ i := by omega
            simp [this]
          have hc1 : ((2 : L1) * x1 1).coeff i = 0 := by
            rw [two_L1_eq_single, x1, AddMonoidAlgebra.single_mul_single, zero_add, mul_one,
                AddMonoidAlgebra.coeff_single, Finsupp.single_apply]
            have : (1 : ℤ) ≠ i := by omega
            simp [this]
          have hc2 : (x1 2).coeff i = 0 := by
            unfold x1; rw [AddMonoidAlgebra.coeff_single, Finsupp.single_apply]
            have : (2 : ℤ) ≠ i := by omega
            simp [this]
          rw [hc0, hc1, hc2]; ring
        · simp
    have h3' : (PowerSeries.coeff n (2 * PowerSeries.X * PowerSeries.C a0 * R1)).coeff i = 0 := by
      have hre : 2 * PowerSeries.X * PowerSeries.C a0 * R1 =
          PowerSeries.X * (PowerSeries.C ((2 : ℚ) • a0) * R1) := by
        have h2a : (2 : PowerSeries L1) * PowerSeries.C a0 = PowerSeries.C ((2 : ℚ) • a0) := by
          rw [two_smul, map_add, two_mul]
        linear_combination (PowerSeries.X * R1) * h2a
      rw [hre]
      cases n with
      | zero => rw [PowerSeries.coeff_zero_X_mul]; simp
      | succ m =>
        rw [PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_C_mul]
        cases m with
        | zero => rw [R1_coeff_zero, mul_zero]; simp
        | succ k =>
          rw [smul_mul_assoc, AddMonoidAlgebra.coeff_smul, Finsupp.smul_apply]
          unfold a0
          rw [add_mul, one_mul, AddMonoidAlgebra.coeff_add, Finsupp.add_apply,
              R1_coeff_succ_apply]
          unfold x1
          rw [coeff_single_mul, one_mul, R1_coeff_succ_apply]
          have hni : ¬(0 ≤ i) := by omega
          have hni1 : ¬(1 ≤ i) := by omega
          have hni0 : i ≠ 0 := by omega
          have hnm1 : ¬(0 ≤ i - 1) := by omega
          have hnm2 : ¬(1 ≤ i - 1) := by omega
          have hnm0 : i - 1 ≠ 0 := by omega
          simp [hni, hni1, hni0, hnm1, hnm2, hnm0]
    rw [h1', h2', h3']
    ring
  have hG_at_zero : coeffX_ps 0 G_nonneg = -2 * PowerSeries.X - PowerSeries.X ^ 2 * W0 := by
    refine PowerSeries.ext fun n => ?_
    unfold G_nonneg
    simp only [coeffX_ps, PowerSeries.coeff_mk, map_sub, AddMonoidAlgebra.coeff_sub,
      Finsupp.sub_apply]
    have h1' : (PowerSeries.coeff n (PowerSeries.C (x1 1))).coeff 0 = 0 := by
      rw [PowerSeries.coeff_C]; split_ifs
      · unfold x1; simp [AddMonoidAlgebra.coeff_single]
      · simp
    have h2' : (PowerSeries.coeff n (PowerSeries.X * PowerSeries.C (2 + 2 * x1 1 + x1 2))).coeff 0 =
        if n = 1 then 2 else 0 := by
      cases n with
      | zero => rw [PowerSeries.coeff_zero_X_mul]; simp
      | succ m =>
        rw [PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_C]
        cases m with
        | zero =>
          simp only [↓reduceIte, AddMonoidAlgebra.coeff_add, Finsupp.add_apply]
          have hc0 : ((2 : L1)).coeff 0 = 2 := by
            rw [two_L1_eq_single, AddMonoidAlgebra.coeff_single]; simp
          have hc1 : ((2 : L1) * x1 1).coeff 0 = 0 := by
            rw [two_L1_eq_single, x1, AddMonoidAlgebra.single_mul_single, zero_add, mul_one,
                AddMonoidAlgebra.coeff_single]; simp
          have hc2 : (x1 2).coeff 0 = 0 := by unfold x1; simp [AddMonoidAlgebra.coeff_single]
          rw [hc0, hc1, hc2]; ring
        | succ _ => simp
    have h3' : (PowerSeries.coeff n (2 * PowerSeries.X * PowerSeries.C a0 * R1)).coeff 0 =
        PowerSeries.coeff n (PowerSeries.X ^ 2 * W0) := by
      have hre : 2 * PowerSeries.X * PowerSeries.C a0 * R1 =
          PowerSeries.X * (PowerSeries.C ((2 : ℚ) • a0) * R1) := by
        have h2a : (2 : PowerSeries L1) * PowerSeries.C a0 = PowerSeries.C ((2 : ℚ) • a0) := by
          rw [two_smul, map_add, two_mul]
        linear_combination (PowerSeries.X * R1) * h2a
      rw [hre]
      cases n with
      | zero =>
        rw [PowerSeries.coeff_zero_X_mul, pow_two, mul_assoc, PowerSeries.coeff_zero_X_mul]; simp
      | succ m =>
        rw [PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_C_mul, pow_two, mul_assoc,
            PowerSeries.coeff_succ_X_mul]
        cases m with
        | zero =>
          rw [R1_coeff_zero, mul_zero, PowerSeries.coeff_zero_X_mul]; simp
        | succ k =>
          rw [PowerSeries.coeff_succ_X_mul, smul_mul_assoc, AddMonoidAlgebra.coeff_smul,
              Finsupp.smul_apply]
          unfold a0
          rw [add_mul, one_mul, AddMonoidAlgebra.coeff_add, Finsupp.add_apply,
              R1_coeff_succ_apply]
          unfold x1
          rw [coeff_single_mul, one_mul, R1_coeff_succ_apply]
          simp only [W0, PowerSeries.coeff_mk]
          norm_num
          ring
    rw [h1', h2', h3']
    have hX : PowerSeries.coeff n ((-2 : PowerSeries ℚ) * PowerSeries.X) =
        if n = 1 then -2 else 0 := by
      rw [show (-2 : PowerSeries ℚ) = PowerSeries.C (-2 : ℚ) by rw [map_neg, map_ofNat],
          PowerSeries.coeff_C_mul, PowerSeries.coeff_X]
      split_ifs <;> ring
    rw [hX]
    split_ifs <;> ring
  have hRHS0 :
      coeffX_ps 0 ((-PowerSeries.X * PowerSeries.C (x1 (-1)) + G_nonneg) * invSqA_pos) =
      -(1 / 2 : ℚ) • (PowerSeries.X * p_ps) - 2 * PowerSeries.X - PowerSeries.X ^ 2 * W0 := by
    rw [add_mul, coeffX_ps_add]
    have hA : coeffX_ps 0 (-PowerSeries.X * PowerSeries.C (x1 (-1)) * invSqA_pos) =
        -(1 / 2 : ℚ) • (PowerSeries.X * p_ps) := by
      have hre : -PowerSeries.X * PowerSeries.C (x1 (-1)) * invSqA_pos =
          -(PowerSeries.X * (PowerSeries.C (x1 (-1)) * invSqA_pos)) := by ring
      rw [hre, coeffX_ps_neg, coeffX_ps_X_mul, coeffX_ps_C_x1_mul]
      norm_num
      rw [invSqA_pos_coeffX_one, mul_smul_comm]
    have hB : coeffX_ps 0 (G_nonneg * invSqA_pos) =
        -2 * PowerSeries.X - PowerSeries.X ^ 2 * W0 := by
      rw [coeffX_ps_zero_mul_of_nonneg G_nonneg invSqA_pos hG_supp invSqA_pos_support_nonneg,
          invSqA_pos_coeffX_zero, mul_one, hG_at_zero]
    rw [hA, hB]
    ring
  rw [hLHS0, hRHS0] at h0
  have hsqD0 : sqD0_ps * (1 + u_ps ^ 2) ^ 2 = (1 - u_ps) ^ 2 := by
    unfold sqD0_ps
    calc (1 - u_ps) ^ 2 * invOneAddUSq ^ 2 * (1 + u_ps ^ 2) ^ 2
        = (1 - u_ps) ^ 2 * ((1 + u_ps ^ 2) * invOneAddUSq) ^ 2 := by ring
      _ = (1 - u_ps) ^ 2 := by rw [one_add_u_sq_mul_inv, one_pow, mul_one]
  have hp2 : (1 / 2 : ℚ) • p_ps * (1 - u_ps) ^ 2 = u_ps * (1 + u_ps ^ 2) := by
    have hsm : (1 / 2 : ℚ) • p_ps = u_ps * (1 + u_ps ^ 2) * invOneSubU ^ 2 := by
      unfold p_ps
      rw [Algebra.smul_def]
      have : algebraMap ℚ (PowerSeries ℚ) (1 / 2 : ℚ) * 2 = 1 := by
        rw [← map_ofNat (algebraMap ℚ (PowerSeries ℚ)) 2, ← map_mul]; norm_num
      linear_combination (u_ps * (1 + u_ps ^ 2) * invOneSubU ^ 2) * this
    rw [hsm]
    calc u_ps * (1 + u_ps ^ 2) * invOneSubU ^ 2 * (1 - u_ps) ^ 2
        = u_ps * (1 + u_ps ^ 2) * ((1 - u_ps) * invOneSubU) ^ 2 := by ring
      _ = u_ps * (1 + u_ps ^ 2) := by rw [one_sub_u_mul_inv, one_pow, mul_one]
  have h0_scaled :
      -PowerSeries.X * (1 - u_ps) * (1 + u_ps ^ 2) ^ 2 *
        (W0 * (1 - u_ps) ^ 4 - (1 + u_ps ^ 2) ^ 2 * (1 - 2 * u_ps - u_ps ^ 2)) = 0 := by
    have hsm2 : (-(1 / 2 : ℚ)) • (PowerSeries.X * p_ps) =
        -(PowerSeries.X * ((1 / 2 : ℚ) • p_ps)) := by
      rw [neg_smul, mul_smul_comm]
    rw [hsm2] at h0
    linear_combination
      ((1 - u_ps) ^ 2 * (1 + u_ps ^ 2) ^ 4) * h0
      + (PowerSeries.X * W0 * (1 - u_ps) ^ 2 * (1 + u_ps ^ 2) ^ 2 +
          ((1 / 2 : ℚ) • p_ps) * (1 - u_ps) ^ 2 * (1 + u_ps ^ 2) ^ 2) * hsqD0
      + ((1 - u_ps) ^ 2 * (1 + u_ps ^ 2) ^ 2 - PowerSeries.X * (1 + u_ps ^ 2) ^ 4) * hp2
      - ((1 + u_ps ^ 2) ^ 2 *
          (W0 * PowerSeries.X * (1 - u_ps) ^ 2 + (1 + u_ps ^ 2))) * u_ps_eq.symm
  have hcancelX : ∀ F : PowerSeries ℚ, PowerSeries.X * F = 0 → F = 0 := by
    intro F hF; refine PowerSeries.ext fun n => ?_
    have := congrArg (PowerSeries.coeff (n + 1)) hF
    simpa [PowerSeries.coeff_succ_X_mul] using this
  have hstep1 : (1 - u_ps) * (1 + u_ps ^ 2) ^ 2 *
      (W0 * (1 - u_ps) ^ 4 - (1 + u_ps ^ 2) ^ 2 * (1 - 2 * u_ps - u_ps ^ 2)) = 0 := by
    apply hcancelX
    have hpos : PowerSeries.X * ((1 - u_ps) * (1 + u_ps ^ 2) ^ 2 *
        (W0 * (1 - u_ps) ^ 4 - (1 + u_ps ^ 2) ^ 2 * (1 - 2 * u_ps - u_ps ^ 2))) = 0 := by
      linear_combination -h0_scaled
    exact hpos
  have hunit : IsUnit ((1 - u_ps) * (1 + u_ps ^ 2) ^ 2) :=
    isUnit_one_sub_u.mul (isUnit_one_add_u_sq.pow 2)
  have hstep2 : W0 * (1 - u_ps) ^ 4 - (1 + u_ps ^ 2) ^ 2 * (1 - 2 * u_ps - u_ps ^ 2) = 0 := by
    apply hunit.mul_left_cancel
    rw [mul_zero]; exact hstep1
  exact sub_eq_zero.mp hstep2

/-! ### Implicit differentiation of `W0` to obtain the 2nd-order ODE `L(W0) = 6` -/

lemma W0_ode :
    2 * PowerSeries.X ^ 2 * (1 + PowerSeries.X) * (1 - 8 * PowerSeries.X) *
      PowerSeries.derivative ℚ (PowerSeries.derivative ℚ W0) +
    PowerSeries.X * (9 - 56 * PowerSeries.X - 56 * PowerSeries.X ^ 2) *
      PowerSeries.derivative ℚ W0 +
    6 * (1 - 5 * PowerSeries.X - 4 * PowerSeries.X ^ 2) * W0 = 6 := by
  have hd1 : PowerSeries.derivative ℚ (1 : PowerSeries ℚ) = 0 := Derivation.map_one_eq_zero _
  have hd2 : PowerSeries.derivative ℚ (2 : PowerSeries ℚ) = 0 := by
    rw [← map_ofNat PowerSeries.C 2, PowerSeries.derivative_C]
  have hd4 : PowerSeries.derivative ℚ (4 : PowerSeries ℚ) = 0 := by
    rw [← map_ofNat PowerSeries.C 4, PowerSeries.derivative_C]
  have hd8 : PowerSeries.derivative ℚ (8 : PowerSeries ℚ) = 0 := by
    rw [← map_ofNat PowerSeries.C 8, PowerSeries.derivative_C]
  have hd10 : PowerSeries.derivative ℚ (10 : PowerSeries ℚ) = 0 := by
    rw [← map_ofNat PowerSeries.C 10, PowerSeries.derivative_C]
  have hXu : PowerSeries.X * (1 + u_ps ^ 2) ^ 2 = u_ps * (1 - u_ps) ^ 2 := u_ps_eq.symm
  have hWu : W0 * (1 - u_ps) ^ 4 = (1 + u_ps ^ 2) ^ 2 * (1 - 2 * u_ps - u_ps ^ 2) := W0_rational_eq
  set du := PowerSeries.derivative ℚ u_ps
  set d2u := PowerSeries.derivative ℚ du
  set dW := PowerSeries.derivative ℚ W0
  set d2W := PowerSeries.derivative ℚ dW
  have hdu_raw : (1 + u_ps ^ 2) ^ 2 + 4 * PowerSeries.X * u_ps * (1 + u_ps ^ 2) * du =
      (1 - u_ps) * (1 - 3 * u_ps) * du := by
    have h := congrArg (PowerSeries.derivative ℚ) hXu
    simp only [Derivation.leibniz, PowerSeries.derivative_pow, PowerSeries.derivative_X,
      map_add, map_sub, hd1, smul_eq_mul, mul_zero, zero_add, add_zero, one_mul,
      mul_one, Nat.cast_ofNat, Nat.reduceSub, pow_one] at h
    linear_combination h
  have hdu : (1 - u_ps) * (1 + u_ps) * (1 - 4 * u_ps + u_ps ^ 2) * du = (1 + u_ps ^ 2) ^ 3 := by
    linear_combination -(1 + u_ps ^ 2) * hdu_raw + (4 * u_ps * du) * hXu
  have hd2u :
      (1 - u_ps) * (1 + u_ps) * (1 - 4 * u_ps + u_ps ^ 2) * d2u +
      (-4 + 12 * u_ps ^ 2 - 4 * u_ps ^ 3) * du ^ 2 =
      6 * u_ps * (1 + u_ps ^ 2) ^ 2 * du := by
    have h := congrArg (PowerSeries.derivative ℚ) hdu
    simp only [Derivation.leibniz, PowerSeries.derivative_pow, map_add, map_sub, hd1, hd4,
      smul_eq_mul, mul_zero, zero_add, add_zero, one_mul, mul_one, Nat.cast_ofNat, Nat.reduceSub,
      pow_one] at h
    linear_combination h
  have hdW_raw :
      dW * (1 - u_ps) ^ 4 - 4 * W0 * (1 - u_ps) ^ 3 * du =
      (-2 + 2 * u_ps - 12 * u_ps ^ 2 - 4 * u_ps ^ 3 - 10 * u_ps ^ 4 - 6 * u_ps ^ 5) * du := by
    have h := congrArg (PowerSeries.derivative ℚ) hWu
    simp only [Derivation.leibniz, PowerSeries.derivative_pow, map_add, map_sub, hd1, hd2,
      smul_eq_mul, mul_zero, zero_add, add_zero, one_mul, mul_one, Nat.cast_ofNat, Nat.reduceSub,
      pow_one] at h
    linear_combination h
  have hdW :
      (1 - u_ps) ^ 5 * dW =
      (2 - 4 * u_ps - 10 * u_ps ^ 2 - 8 * u_ps ^ 3 - 10 * u_ps ^ 4 - 4 * u_ps ^ 5 +
        2 * u_ps ^ 6) * du := by
    linear_combination (1 - u_ps) * hdW_raw + (4 * du) * hWu
  have hd2W_raw :
      (1 - u_ps) ^ 5 * d2W - 5 * (1 - u_ps) ^ 4 * dW * du =
      (-4 - 20 * u_ps - 24 * u_ps ^ 2 - 40 * u_ps ^ 3 - 20 * u_ps ^ 4 + 12 * u_ps ^ 5) * du ^ 2 +
      (2 - 4 * u_ps - 10 * u_ps ^ 2 - 8 * u_ps ^ 3 - 10 * u_ps ^ 4 - 4 * u_ps ^ 5 +
        2 * u_ps ^ 6) * d2u := by
    have h := congrArg (PowerSeries.derivative ℚ) hdW
    simp only [Derivation.leibniz, PowerSeries.derivative_pow, map_add, map_sub, hd1, hd2, hd4,
      hd8, hd10, smul_eq_mul, mul_zero, zero_add, add_zero, one_mul, mul_one, Nat.cast_ofNat,
      Nat.reduceSub, pow_one] at h
    linear_combination h
  set u := u_ps
  set X := (PowerSeries.X : PowerSeries ℚ)
  set P : PowerSeries ℚ := (1 - u) * (1 + u) * (1 - 4 * u + u ^ 2)
  have hP_unit : IsUnit P := by
    rw [PowerSeries.isUnit_iff_constantCoeff]
    simp [P, u, map_mul, map_add, map_sub, map_pow, u_ps_coeff_zero]
  have hunit : IsUnit ((1 - u) ^ 6 * (1 + u ^ 2) ^ 8 * P ^ 3) :=
    ((isUnit_one_sub_u.pow 6).mul (isUnit_one_add_u_sq.pow 8)).mul (hP_unit.pow 3)
  apply hunit.mul_left_cancel
  set C1 : PowerSeries ℚ :=
    2 - 4 * u - 10 * u ^ 2 - 8 * u ^ 3 - 10 * u ^ 4 - 4 * u ^ 5 + 2 * u ^ 6
  set C2 : PowerSeries ℚ :=
    -4 - 20 * u - 24 * u ^ 2 - 40 * u ^ 3 - 20 * u ^ 4 + 12 * u ^ 5
  have hd2W_clean :
      (1 - u) ^ 6 * P ^ 3 * d2W =
      (1 + u ^ 2) ^ 6 * ((1 - u) * P * C2 + 5 * P * C1 +
        (1 - u) * C1 * (4 - 12 * u ^ 2 + 4 * u ^ 3)) +
      (1 - u) * C1 * 6 * u * (1 + u ^ 2) ^ 5 * P := by
    have hstep1 : (1 - u) ^ 6 * d2W = (5 * C1 + (1 - u) * C2) * du ^ 2 + (1 - u) * C1 * d2u := by
      linear_combination (1 - u) * hd2W_raw + (5 * du) * hdW
    have hPdu : P * du = (1 + u ^ 2) ^ 3 := hdu
    have hP2du2 : P ^ 2 * du ^ 2 = (1 + u ^ 2) ^ 6 := by
      calc P ^ 2 * du ^ 2 = (P * du) ^ 2 := by ring
        _ = (1 + u ^ 2) ^ 6 := by rw [hPdu]; ring
    have hP3d2u : P ^ 3 * d2u =
        6 * u * (1 + u ^ 2) ^ 5 * P + (4 - 12 * u ^ 2 + 4 * u ^ 3) * (1 + u ^ 2) ^ 6 := by
      linear_combination P ^ 2 * hd2u
        + (6 * u * (1 + u ^ 2) ^ 2 * P) * hPdu
        + (4 - 12 * u ^ 2 + 4 * u ^ 3) * hP2du2
    linear_combination P ^ 3 * hstep1
      + ((5 * C1 + (1 - u) * C2) * P) * hP2du2
      + ((1 - u) * C1) * hP3d2u
  have hdW_clean : (1 - u) ^ 6 * P ^ 3 * dW = (1 - u) * C1 * (1 + u ^ 2) ^ 3 * P ^ 2 := by
    linear_combination ((1 - u) * P ^ 3) * hdW + ((1 - u) * C1 * P ^ 2) * hdu
  have hW_clean : (1 - u) ^ 6 * P ^ 3 * W0 =
      (1 - u) ^ 2 * P ^ 3 * (1 + u ^ 2) ^ 2 * (1 - 2 * u - u ^ 2) := by
    linear_combination ((1 - u) ^ 2 * P ^ 3) * hWu
  have hX2 : X ^ 2 * (1 + u ^ 2) ^ 4 = u ^ 2 * (1 - u) ^ 4 := by
    linear_combination (X * (1 + u ^ 2) ^ 2 + u * (1 - u) ^ 2) * hXu
  have hcoeff2 :
      (1 + u ^ 2) ^ 8 * (2 * X ^ 2 * (1 + X) * (1 - 8 * X)) =
      2 * u ^ 2 * (1 - u) ^ 4 * ((1 + u ^ 2) ^ 2 + u * (1 - u) ^ 2) *
        ((1 + u ^ 2) ^ 2 - 8 * u * (1 - u) ^ 2) := by
    linear_combination 2 * (1 + X) * (1 - 8 * X) * (1 + u ^ 2) ^ 4 * hX2
      + 2 * u ^ 2 * (1 - u) ^ 4 * (1 - 8 * X) * (1 + u ^ 2) ^ 2 * hXu
      - 16 * u ^ 2 * (1 - u) ^ 4 * ((1 + u ^ 2) ^ 2 + u * (1 - u) ^ 2) * hXu
  have hcoeff1 :
      (1 + u ^ 2) ^ 8 * (X * (9 - 56 * X - 56 * X ^ 2)) =
      (1 + u ^ 2) ^ 2 * u * (1 - u) ^ 2 *
        (9 * (1 + u ^ 2) ^ 4 - 56 * u * (1 - u) ^ 2 * (1 + u ^ 2) ^ 2 -
          56 * u ^ 2 * (1 - u) ^ 4) := by
    linear_combination (1 + u ^ 2) ^ 2 * (9 * (1 + u ^ 2) ^ 4 - 56 * (1 + u ^ 2) ^ 2 *
      (X * (1 + u ^ 2) ^ 2 + u * (1 - u) ^ 2) - 56 * (X ^ 2 * (1 + u ^ 2) ^ 4 +
        X * (1 + u ^ 2) ^ 2 * u * (1 - u) ^ 2 + u ^ 2 * (1 - u) ^ 4)) * hXu
  have hcoeff0 :
      (1 + u ^ 2) ^ 8 * (6 * (1 - 5 * X - 4 * X ^ 2)) =
      6 * (1 + u ^ 2) ^ 4 *
        ((1 + u ^ 2) ^ 4 - 5 * u * (1 - u) ^ 2 * (1 + u ^ 2) ^ 2 -
          4 * u ^ 2 * (1 - u) ^ 4) := by
    linear_combination -30 * (1 + u ^ 2) ^ 6 * hXu - 24 * (1 + u ^ 2) ^ 4 * hX2
  have hLHS_rewrite :
      (1 - u) ^ 6 * (1 + u ^ 2) ^ 8 * P ^ 3 *
        (2 * X ^ 2 * (1 + X) * (1 - 8 * X) * d2W +
         X * (9 - 56 * X - 56 * X ^ 2) * dW +
         6 * (1 - 5 * X - 4 * X ^ 2) * W0) =
      ((1 + u ^ 2) ^ 8 * (2 * X ^ 2 * (1 + X) * (1 - 8 * X))) * ((1 - u) ^ 6 * P ^ 3 * d2W) +
      ((1 + u ^ 2) ^ 8 * (X * (9 - 56 * X - 56 * X ^ 2))) * ((1 - u) ^ 6 * P ^ 3 * dW) +
      ((1 + u ^ 2) ^ 8 * (6 * (1 - 5 * X - 4 * X ^ 2))) * ((1 - u) ^ 6 * P ^ 3 * W0) := by
    ring
  rw [hLHS_rewrite, hcoeff2, hcoeff1, hcoeff0, hd2W_clean, hdW_clean, hW_clean]
  simp only [P, C1, C2]
  ring

lemma walk_rec (n : ℕ) :
    ((n + 4 : ℚ) * (2 * n + 7)) * walk (n + 2) 0 0 =
      (2 * (7 * ((n + 2 : ℚ) ^ 2) + 7 * (n + 2 : ℚ) + 1)) * walk (n + 1) 0 0 +
      (8 * (n + 1 : ℚ) * (2 * n + 3)) * walk n 0 0 := by
  have h := congrArg (PowerSeries.coeff (n + 2)) W0_ode
  have hW : ∀ k, PowerSeries.coeff k W0 = walk k 0 0 := fun k => by
    simp [W0, PowerSeries.coeff_mk]
  have hdW : ∀ k, PowerSeries.coeff k (PowerSeries.derivative ℚ W0) =
      ((k : ℚ) + 1) * walk (k + 1) 0 0 := fun k => by
    rw [PowerSeries.coeff_derivative, hW (k + 1)]; ring
  have hd2W : ∀ k, PowerSeries.coeff k (PowerSeries.derivative ℚ (PowerSeries.derivative ℚ W0)) =
      ((k : ℚ) + 1) * ((k : ℚ) + 2) * walk (k + 2) 0 0 := fun k => by
    rw [PowerSeries.coeff_derivative, hdW (k + 1)]; push_cast; ring
  have hRHS : PowerSeries.coeff (n + 2) (6 : PowerSeries ℚ) = 0 := by
    rw [← map_ofNat PowerSeries.C 6, PowerSeries.coeff_C]
    simp
  rw [hRHS] at h
  have hXp : ∀ (k m : ℕ) (f : PowerSeries ℚ),
      PowerSeries.coeff m (PowerSeries.X ^ k * f) =
        if k ≤ m then PowerSeries.coeff (m - k) f else 0 := by
    intro k
    induction k with
    | zero => intro m f; simp
    | succ k ih =>
      intro m f
      rw [pow_succ', mul_assoc]
      cases m with
      | zero => simp [PowerSeries.coeff_zero_X_mul]
      | succ m =>
        rw [PowerSeries.coeff_succ_X_mul, ih m f]
        simp [Nat.succ_sub_succ]
  -- Expand LHS of W0_ode into powers of X times W0, dW, d2W
  have hexp :
      2 * PowerSeries.X ^ 2 * (1 + PowerSeries.X) * (1 - 8 * PowerSeries.X) *
        PowerSeries.derivative ℚ (PowerSeries.derivative ℚ W0) +
      PowerSeries.X * (9 - 56 * PowerSeries.X - 56 * PowerSeries.X ^ 2) *
        PowerSeries.derivative ℚ W0 +
      6 * (1 - 5 * PowerSeries.X - 4 * PowerSeries.X ^ 2) * W0 =
      PowerSeries.C 2 * (PowerSeries.X ^ 2 * PowerSeries.derivative ℚ (PowerSeries.derivative ℚ W0)) -
      PowerSeries.C 14 * (PowerSeries.X ^ 3 * PowerSeries.derivative ℚ (PowerSeries.derivative ℚ W0)) -
      PowerSeries.C 16 * (PowerSeries.X ^ 4 * PowerSeries.derivative ℚ (PowerSeries.derivative ℚ W0)) +
      PowerSeries.C 9 * (PowerSeries.X ^ 1 * PowerSeries.derivative ℚ W0) -
      PowerSeries.C 56 * (PowerSeries.X ^ 2 * PowerSeries.derivative ℚ W0) -
      PowerSeries.C 56 * (PowerSeries.X ^ 3 * PowerSeries.derivative ℚ W0) +
      PowerSeries.C 6 * W0 -
      PowerSeries.C 30 * (PowerSeries.X ^ 1 * W0) -
      PowerSeries.C 24 * (PowerSeries.X ^ 2 * W0) := by
    simp only [map_ofNat]
    ring
  rw [hexp] at h
  simp only [map_add, map_sub, PowerSeries.coeff_C_mul, hXp] at h
  cases n with
  | zero =>
    simp only [hW, hdW, hd2W] at h
    norm_num at h ⊢
    linarith
  | succ m =>
    cases m with
    | zero =>
      simp only [hW, hdW, hd2W] at h
      norm_num at h ⊢
      linarith
    | succ k =>
      have h1 : 1 ≤ k + 1 + 1 + 2 := by omega
      have h2 : 2 ≤ k + 1 + 1 + 2 := by omega
      have h3 : 3 ≤ k + 1 + 1 + 2 := by omega
      have h4 : 4 ≤ k + 1 + 1 + 2 := by omega
      have hs1 : k + 1 + 1 + 2 - 1 = k + 3 := by omega
      have hs2 : k + 1 + 1 + 2 - 2 = k + 2 := by omega
      have hs3 : k + 1 + 1 + 2 - 3 = k + 1 := by omega
      have hs4 : k + 1 + 1 + 2 - 4 = k := by omega
      simp only [h1, h2, h3, h4, ↓reduceIte, hs1, hs2, hs3, hs4, hW, hdW, hd2W] at h
      push_cast at h ⊢
      linarith

/-! ## Part 5: WZ recurrence for `OMA.S_mo_486776.a` and final induction -/

private def denomQ (k : ℕ) : ℚ := (OMA.S_mo_486776.denominator k : ℚ)

private lemma denomQ_pos (k : ℕ) : 0 < denomQ k := by
  unfold denomQ OMA.S_mo_486776.denominator
  exact_mod_cast Nat.mul_pos (Nat.factorial_pos _) (Nat.factorial_pos _)

private lemma denomQ_ne_zero (k : ℕ) : denomQ k ≠ 0 := ne_of_gt (denomQ_pos k)

private lemma denomQ_succ (k : ℕ) :
    denomQ (k + 1) = ((k + 2 : ℚ) * (2 * k + 3) * (2 * k + 2)) * denomQ k := by
  unfold denomQ OMA.S_mo_486776.denominator
  have h1 : (k + 1 + 1).factorial = (k + 2) * (k + 1).factorial := Nat.factorial_succ (k + 1)
  have h2 : (2 * (k + 1) + 1).factorial = (2 * k + 3) * (2 * k + 2) * (2 * k + 1).factorial := by
    have ha : 2 * (k + 1) + 1 = (2 * k + 2) + 1 := by omega
    rw [ha, Nat.factorial_succ, Nat.factorial_succ, mul_assoc]
  rw [h1, h2]
  push_cast
  ring

private def termT (n j : ℕ) : ℚ :=
  if j ≤ n then denomQ n / (denomQ j * denomQ (n - j)) else 0

private lemma a_eq_sum_termT (n : ℕ) :
    OMA.S_mo_486776.a n = ∑ j ∈ Finset.range (n + 1), termT n j := by
  unfold OMA.S_mo_486776.a
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j hj => ?_
  have hle : j ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
  simp only [termT, denomQ, hle, ↓reduceIte, Nat.cast_mul]
  ring

private lemma a_zero : OMA.S_mo_486776.a 0 = 1 := by
  rw [a_eq_sum_termT]
  simp [termT, denomQ, OMA.S_mo_486776.denominator]

private lemma a_one : OMA.S_mo_486776.a 1 = 2 := by
  rw [a_eq_sum_termT]
  simp [Finset.sum_range_succ, termT, denomQ, OMA.S_mo_486776.denominator, Nat.factorial]
  norm_num

private def wzPoly (n j : ℚ) : ℚ :=
  4 * j * (j + 1) * (2 * j + 1) * (n + 1) * (2 * n + 3) *
    (8 * j ^ 3 - 36 * j ^ 2 * n - 84 * j ^ 2 + 54 * j * n ^ 2 + 258 * j * n + 304 * j -
      28 * n ^ 3 - 205 * n ^ 2 - 494 * n - 392)

private def wzG (n j : ℕ) : ℚ :=
  if j ≤ n + 2 then wzPoly n j * denomQ n / (denomQ j * denomQ (n + 2 - j)) else 0

private lemma wzG_zero (n : ℕ) : wzG n 0 = 0 := by
  simp [wzG, wzPoly]

private lemma wzG_top (n : ℕ) : wzG n (n + 3) = 0 := by
  have h : ¬(n + 3 ≤ n + 2) := by omega
  simp [wzG, h]

private lemma wz_step (n j : ℕ) (hj : j ≤ n + 2) :
    ((n + 4 : ℚ) * (2 * n + 7)) * termT (n + 2) j -
      (2 * (7 * ((n + 2 : ℚ) ^ 2) + 7 * (n + 2 : ℚ) + 1)) * termT (n + 1) j -
      (8 * (n + 1 : ℚ) * (2 * n + 3)) * termT n j =
    wzG n (j + 1) - wzG n j := by
  have hd_n : denomQ n ≠ 0 := denomQ_ne_zero n
  have hd_j : denomQ j ≠ 0 := denomQ_ne_zero j
  have hd_n1 : denomQ (n + 1) = ((n + 2 : ℚ) * (2 * n + 3) * (2 * n + 2)) * denomQ n :=
    denomQ_succ n
  have hd_n2 : denomQ (n + 2) =
      ((n + 3 : ℚ) * (2 * n + 5) * (2 * n + 4)) * denomQ (n + 1) := by
    have := denomQ_succ (n + 1)
    convert this using 2; push_cast; ring
  have hd_j_succ : denomQ (j + 1) = ((j + 2 : ℚ) * (2 * j + 3) * (2 * j + 2)) * denomQ j :=
    denomQ_succ j
  by_cases h1 : j ≤ n
  · have h1' : j ≤ n + 1 := by omega
    have h2' : j + 1 ≤ n + 2 := by omega
    have hm1 : n + 1 - j = (n - j) + 1 := by omega
    have hm2 : n + 2 - j = (n - j) + 2 := by omega
    have hm3 : n + 2 - (j + 1) = (n - j) + 1 := by omega
    simp only [termT, wzG, hj, h1, h1', h2', ↓reduceIte, hm1, hm2, hm3]
    set m : ℕ := n - j
    have hmj : (m : ℚ) = (n : ℚ) - (j : ℚ) := by
      have : m + j = n := Nat.sub_add_cancel h1
      exact_mod_cast (by omega : (m : ℤ) = n - j)
    have hdm : denomQ m ≠ 0 := denomQ_ne_zero m
    have hd_m1 : denomQ (m + 1) = ((m + 2 : ℚ) * (2 * m + 3) * (2 * m + 2)) * denomQ m :=
      denomQ_succ m
    have hd_m2 : denomQ (m + 2) =
        ((m + 3 : ℚ) * (2 * m + 5) * (2 * m + 4)) * denomQ (m + 1) := by
      have := denomQ_succ (m + 1)
      convert this using 2; push_cast; ring
    rw [hd_n2, hd_n1, hd_j_succ, hd_m2, hd_m1]
    have hc1 : ((j : ℚ) + 2) ≠ 0 := by positivity
    have hc2 : (2 * (j : ℚ) + 3) ≠ 0 := by positivity
    have hc3 : (2 * (j : ℚ) + 2) ≠ 0 := by positivity
    have hc4 : ((m : ℚ) + 2) ≠ 0 := by positivity
    have hc5 : (2 * (m : ℚ) + 3) ≠ 0 := by positivity
    have hc6 : (2 * (m : ℚ) + 2) ≠ 0 := by positivity
    have hc7 : ((m : ℚ) + 3) ≠ 0 := by positivity
    have hc8 : (2 * (m : ℚ) + 5) ≠ 0 := by positivity
    have hc9 : (2 * (m : ℚ) + 4) ≠ 0 := by positivity
    unfold wzPoly
    push_cast
    field_simp [hd_n, hd_j, hdm, hc1, hc2, hc3, hc4, hc5, hc6, hc7, hc8, hc9]
    rw [hmj]
    ring
  · by_cases h2 : j = n + 1
    · subst h2
      have hna : ¬(n + 1 ≤ n) := by omega
      have hnb : n + 1 ≤ n + 1 := le_rfl
      have hnc : n + 1 + 1 ≤ n + 2 := by omega
      have hm1 : n + 1 - (n + 1) = 0 := by omega
      have hm2 : n + 2 - (n + 1) = 1 := by omega
      have hm3 : n + 2 - (n + 1 + 1) = 0 := by omega
      simp only [termT, wzG, hj, hna, hnb, hnc, ↓reduceIte, hm1, hm2, hm3]
      have hd0 : denomQ 0 = 1 := by simp [denomQ, OMA.S_mo_486776.denominator]
      have hd1 : denomQ 1 = 12 := by
        simp [denomQ, OMA.S_mo_486776.denominator, Nat.factorial]
      rw [hd_n2, hd_n1, hd0, hd1]
      have hc1 : ((n : ℚ) + 2) ≠ 0 := by positivity
      have hc2 : (2 * (n : ℚ) + 3) ≠ 0 := by positivity
      have hc3 : (2 * (n : ℚ) + 2) ≠ 0 := by positivity
      have hc4 : ((n : ℚ) + 3) ≠ 0 := by positivity
      have hc5 : (2 * (n : ℚ) + 5) ≠ 0 := by positivity
      have hc6 : (2 * (n : ℚ) + 4) ≠ 0 := by positivity
      unfold wzPoly
      push_cast
      field_simp [hd_n, hc1, hc2, hc3, hc4, hc5, hc6]
      ring
    · have hj_eq : j = n + 2 := by omega
      subst hj_eq
      have hna : ¬(n + 2 ≤ n) := by omega
      have hnb : ¬(n + 2 ≤ n + 1) := by omega
      have hnc : ¬(n + 2 + 1 ≤ n + 2) := by omega
      have hm1 : n + 2 - (n + 2) = 0 := by omega
      simp only [termT, wzG, hj, hna, hnb, hnc, ↓reduceIte, hm1]
      have hd0 : denomQ 0 = 1 := by simp [denomQ, OMA.S_mo_486776.denominator]
      rw [hd_n2, hd_n1, hd0]
      have hc1 : ((n : ℚ) + 2) ≠ 0 := by positivity
      have hc2 : (2 * (n : ℚ) + 3) ≠ 0 := by positivity
      have hc3 : (2 * (n : ℚ) + 2) ≠ 0 := by positivity
      have hc4 : ((n : ℚ) + 3) ≠ 0 := by positivity
      have hc5 : (2 * (n : ℚ) + 5) ≠ 0 := by positivity
      have hc6 : (2 * (n : ℚ) + 4) ≠ 0 := by positivity
      unfold wzPoly
      push_cast
      field_simp [hd_n, hc1, hc2, hc3, hc4, hc5, hc6]
      ring

lemma a_rec (n : ℕ) :
    ((n + 4 : ℚ) * (2 * n + 7)) * OMA.S_mo_486776.a (n + 2) =
      (2 * (7 * ((n + 2 : ℚ) ^ 2) + 7 * (n + 2 : ℚ) + 1)) * OMA.S_mo_486776.a (n + 1) +
      (8 * (n + 1 : ℚ) * (2 * n + 3)) * OMA.S_mo_486776.a n := by
  have ha2 : OMA.S_mo_486776.a (n + 2) = ∑ j ∈ Finset.range (n + 3), termT (n + 2) j :=
    a_eq_sum_termT (n + 2)
  have ha1 : OMA.S_mo_486776.a (n + 1) = ∑ j ∈ Finset.range (n + 3), termT (n + 1) j := by
    rw [a_eq_sum_termT (n + 1)]
    conv_rhs => rw [Finset.sum_range_succ]
    have : termT (n + 1) (n + 2) = 0 := by simp [termT]
    rw [this, add_zero]
  have ha0 : OMA.S_mo_486776.a n = ∑ j ∈ Finset.range (n + 3), termT n j := by
    rw [a_eq_sum_termT n]
    conv_rhs => rw [Finset.sum_range_succ, Finset.sum_range_succ]
    have h1 : termT n (n + 1) = 0 := by simp [termT]
    have h2 : termT n (n + 2) = 0 := by simp [termT]
    rw [h1, h2, add_zero, add_zero]
  rw [ha2, ha1, ha0]
  have hsum :
      ∑ j ∈ Finset.range (n + 3),
        (((n + 4 : ℚ) * (2 * n + 7)) * termT (n + 2) j -
         (2 * (7 * ((n + 2 : ℚ) ^ 2) + 7 * (n + 2 : ℚ) + 1)) * termT (n + 1) j -
         (8 * (n + 1 : ℚ) * (2 * n + 3)) * termT n j) = 0 := by
    have hcongr : ∀ j ∈ Finset.range (n + 3),
        (((n + 4 : ℚ) * (2 * n + 7)) * termT (n + 2) j -
         (2 * (7 * ((n + 2 : ℚ) ^ 2) + 7 * (n + 2 : ℚ) + 1)) * termT (n + 1) j -
         (8 * (n + 1 : ℚ) * (2 * n + 3)) * termT n j) = wzG n (j + 1) - wzG n j := by
      intro j hj
      exact wz_step n j (by have := Finset.mem_range.mp hj; omega)
    rw [Finset.sum_congr rfl hcongr, Finset.sum_range_sub (wzG n) (n + 3), wzG_top, wzG_zero, sub_self]
  simp only [Finset.sum_sub_distrib, ← Finset.mul_sum] at hsum
  linarith

lemma walk_eq_a (n : ℕ) : walk n 0 0 = OMA.S_mo_486776.a n := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    match n with
    | 0 => rw [walk_zero_zero_zero, a_zero]
    | 1 => rw [walk_one_zero_zero, a_one]
    | m + 2 =>
      have h1 := walk_rec m
      have h2 := a_rec m
      rw [ih (m + 1) (by omega), ih m (by omega)] at h1
      have hne : ((m + 4 : ℚ) * (2 * m + 7)) ≠ 0 := by positivity
      exact mul_left_cancel₀ hne (h1.trans h2.symm)

theorem main_proof :
    ∃ b : ℕ → ℤ, b 0 = 1 ∧
      (∀ m k : ℕ, b (2 ^ m * (2 * k + 1)) = ∑ j ∈ Finset.range (m + 1), b (2 ^ j * k)) ∧
      ∀ n : ℕ, (∑ i ∈ Finset.range (2 ^ n), (b i : ℚ) ^ 2) = OMA.S_mo_486776.a n :=
  ⟨b, b_zero, b_rec, fun n => (sum_b_sq_eq_walk n).trans (walk_eq_a n)⟩

end MO486776

theorem OMA.solution : type_of% @OMA.S_mo_486776.main := MO486776.main_proof

