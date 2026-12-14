import OMAStatements.S_mo_74046
import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.RingTheory.Polynomial.Eisenstein.Basic
import Mathlib.RingTheory.Polynomial.GaussLemma
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Algebra.Order.Round
import Mathlib.Data.Nat.Prime.Int
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

open scoped BigOperators Matrix Polynomial
open Polynomial

namespace MO74046Proof

open OMA.S_mo_74046

private noncomputable def q0 {d : ℕ} (u : Fin d → ℝ) : ℝ := eucDist u 0

private theorem q1 {d : ℕ} (u : Fin d → ℝ) :
    q0 u = Real.sqrt (∑ i, u i ^ 2) := by simp [q0, eucDist]

private theorem q2 {d : ℕ} (u : Fin d → ℝ) :
    q0 u ^ 2 = ∑ i, u i ^ 2 := by rw [q1, Real.sq_sqrt (by positivity)]

private theorem q3 {d : ℕ} (u : Fin d → ℝ) : 0 ≤ q0 u :=
  Real.sqrt_nonneg _

private theorem q4 {d : ℕ} (u v : Fin d → ℝ) :
    eucDist u v = dist (WithLp.toLp 2 u) (WithLp.toLp 2 v) := by
  simp [eucDist, PiLp.dist_eq_of_L2, Real.dist_eq, sq_abs]

private theorem q5 {d : ℕ} (u v w : Fin d → ℝ) :
    eucDist u w ≤ eucDist u v + eucDist v w := by
  simp only [q4]
  exact _root_.dist_triangle _ _ _

private theorem q6 {d : ℕ} (a : ℝ) (u v : Fin d → ℝ) :
    eucDist (a • u) (a • v) = |a| * eucDist u v := by
  simp only [q4, dist_eq_norm, WithLp.toLp_smul, ← smul_sub, norm_smul,
    Real.norm_eq_abs]

private theorem q7 {d : ℕ} (a b : ℝ) (u : Fin d → ℝ) :
    eucDist (a • u) (b • u) = |a - b| * q0 u := by
  unfold q0
  simp only [q4, dist_eq_norm, WithLp.toLp_smul, ← sub_smul,
    norm_smul, Real.norm_eq_abs, WithLp.toLp_zero, sub_zero]

private noncomputable def q8 {d : ℕ} (i j : Fin d) (a : ℝ) :
    Matrix (Fin d) (Fin d) ℝ :=
  fun r => if r = i then Pi.single i (Real.cos a) + Pi.single j (-Real.sin a)
    else if r = j then Pi.single i (Real.sin a) + Pi.single j (Real.cos a)
    else Pi.single r 1

private theorem q9 {d : ℕ} (i j : Fin d) (a : ℝ) (u : Fin d → ℝ) (r : Fin d) :
    (q8 i j a *ᵥ u) r =
      if r = i then Real.cos a * u i - Real.sin a * u j
      else if r = j then Real.sin a * u i + Real.cos a * u j else u r := by
  change (q8 i j a r ⬝ᵥ u) = _
  unfold q8
  split
  · simp [add_dotProduct, single_dotProduct, sub_eq_add_neg]
  · split <;> simp [add_dotProduct, single_dotProduct]

private theorem q10 {d : ℕ} {i j : Fin d} (hij : i ≠ j) :
    q8 i j 0 = 1 := by
  apply Matrix.mulVec_injective
  funext u r
  by_cases hi : r = i
  · subst r
    simp [q9]
  · by_cases hj : r = j
    · subst r
      simp [q9, hij.symm]
    · simp [q9, hi, hj]

private theorem q11 {d : ℕ} {i j : Fin d} (hij : i ≠ j) (a b : ℝ) :
    q8 i j a * q8 i j b = q8 i j (a + b) := by
  apply Matrix.mulVec_injective
  funext u r
  rw [← Matrix.mulVec_mulVec]
  by_cases hi : r = i
  · subst r
    simp [q9, hij.symm, Real.cos_add, Real.sin_add]
    ring
  · by_cases hj : r = j
    · subst r
      simp [q9, hij.symm, Real.cos_add, Real.sin_add]
      ring
    · simp [q9, hi, hj]

private theorem q12 {d : ℕ} {i j : Fin d} (hij : i ≠ j) (a : ℝ) :
    q8 i j a ∈ Matrix.orthogonalGroup (Fin d) ℝ := by
  have ht : (q8 i j a)ᵀ = q8 i j (-a) := by
    ext r c
    by_cases r = i <;> by_cases r = j <;> by_cases c = i <;> by_cases c = j <;>
      subst_vars <;> simp_all [q8, Pi.single_apply, eq_comm]
  rw [Matrix.mem_orthogonalGroup_iff, ht, q11 hij, add_neg_cancel, q10 hij]

private theorem q13 {d : ℕ} {i j : Fin d} (hij : i ≠ j) (a : ℝ) (n : ℕ) :
    q8 i j a ^ n = q8 i j ((n : ℝ) * a) := by
  induction n with
  | zero => simp [q10 hij]
  | succ n ih => rw [pow_succ, ih, q11 hij, Nat.cast_succ, add_mul, one_mul]

private theorem q14 {d : ℕ} (i j : Fin d) (a : ℝ) (m : ℤ) :
    q8 i j (a + (m : ℝ) * (2 * Real.pi)) = q8 i j a := by
  unfold q8
  rw [Real.cos_add_int_mul_two_pi, Real.sin_add_int_mul_two_pi]

private theorem q15 {d : ℕ} {i j : Fin d} (hij : i ≠ j) (f : Fin d → ℝ) :
    ∑ r, f r = (∑ r ∈ (Finset.univ.erase i).erase j, f r) + f j + f i := by
  rw [Finset.sum_erase_add _ _ (Finset.mem_erase.mpr ⟨hij.symm, Finset.mem_univ _⟩),
    Finset.sum_erase_add _ _ (Finset.mem_univ i)]

private theorem q16 {d : ℕ} {i j : Fin d} (hij : i ≠ j) (a : ℝ) (u : Fin d → ℝ) :
    q0 (q8 i j a *ᵥ u) = q0 u := by
  unfold q0 eucDist
  simp only [Pi.zero_apply, sub_zero]
  congr 1
  rw [q15 hij, q15 hij (fun r => u r ^ 2)]
  simp only [q9, if_neg hij.symm, ite_true]
  have he : ∑ r ∈ (Finset.univ.erase i).erase j,
      (if r = i then Real.cos a * u i - Real.sin a * u j
        else if r = j then Real.sin a * u i + Real.cos a * u j else u r) ^ 2 =
      ∑ r ∈ (Finset.univ.erase i).erase j, u r ^ 2 := by
    apply Finset.sum_congr rfl
    intro r hr
    simp [ (Finset.mem_erase.mp (Finset.mem_erase.mp hr).2).1, (Finset.mem_erase.mp hr).1]
  rw [he]
  calc
    _ = (∑ r ∈ (Finset.univ.erase i).erase j, u r ^ 2) +
        (Real.sin a ^ 2 + Real.cos a ^ 2) * (u j ^ 2 + u i ^ 2) := by ring
    _ = _ := by rw [Real.sin_sq_add_cos_sq]; ring

private theorem q17 {d : ℕ} {i j : Fin d} (hij : i ≠ j) (a : ℝ)
    (u v : Fin d → ℝ) :
    eucDist (q8 i j a *ᵥ u) (q8 i j a *ᵥ v) = eucDist u v := by
  have hd (x y : Fin d → ℝ) : eucDist x y = q0 (x - y) := by
    simp [eucDist, q1]
  rw [hd, hd u v, ← Matrix.mulVec_sub, q16 hij]

private theorem q18 {d : ℕ} {i j : Fin d} (hij : i ≠ j) (a b : ℝ)
    (u : Fin d → ℝ) :
    eucDist (q8 i j a *ᵥ u) (q8 i j b *ᵥ u) ≤ |a - b| * q0 u := by
  let c := Real.cos a - Real.cos b
  let s := Real.sin a - Real.sin b
  have hcs : c ^ 2 + s ^ 2 ≤ (a - b) ^ 2 := calc
    _ = 2 - 2 * Real.cos (a - b) := by
      dsimp [c, s]
      rw [Real.cos_sub]
      nlinarith [Real.sin_sq_add_cos_sq a, Real.sin_sq_add_cos_sq b]
    _ = 4 * Real.sin ((a - b) / 2) ^ 2 := by
      rw [show Real.cos (a - b) = 2 * Real.cos ((a - b) / 2) ^ 2 - 1 by
        rw [← Real.cos_two_mul, show 2 * ((a - b) / 2) = a - b by ring]]
      nlinarith [Real.sin_sq_add_cos_sq ((a - b) / 2)]
    _ ≤ _ := by nlinarith [Real.sin_sq_le_sq (x := (a - b) / 2)]
  apply (Real.sqrt_le_iff).2
  refine ⟨mul_nonneg (abs_nonneg _) (q3 _), ?_⟩
  rw [mul_pow, sq_abs, q2]
  change (∑ r, ((q8 i j a *ᵥ u) r - (q8 i j b *ᵥ u) r) ^ 2) ≤ _
  rw [q15 hij]
  have he : ∑ r ∈ (Finset.univ.erase i).erase j,
      ((q8 i j a *ᵥ u) r - (q8 i j b *ᵥ u) r) ^ 2 = 0 := by
    apply Finset.sum_eq_zero
    intro r hr
    simp [q9, (Finset.mem_erase.mp (Finset.mem_erase.mp hr).2).1,
      (Finset.mem_erase.mp hr).1]
  rw [he]
  calc
    _ = (c ^ 2 + s ^ 2) * (u i ^ 2 + u j ^ 2) := by
      simp only [q9, if_neg hij.symm, ite_true, c, s]
      ring
    _ ≤ (a - b) ^ 2 * (u i ^ 2 + u j ^ 2) := mul_le_mul_of_nonneg_right hcs (by positivity)
    _ ≤ _ := by
      apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
      rw [q15 hij]
      have h : 0 ≤ ∑ r ∈ (Finset.univ.erase i).erase j, u r ^ 2 := by positivity
      linarith

-- The rightmost factor rotates coordinates 0 and 1. Each subsequent factor adds one axis.
private def q19 (s : ℕ) (j : Fin s) : Fin (s + 1) :=
  ⟨s - 1 - j.val, by omega⟩

private def q20 (s : ℕ) (j : Fin s) : Fin (s + 1) :=
  ⟨s - j.val, by omega⟩

private theorem q21 (s : ℕ) (j : Fin s) : q19 s j ≠ q20 s j := by
  intro h
  have he := congrArg Fin.val h
  dsimp [q19, q20] at he
  omega

private noncomputable def q22 (s : ℕ) (j : Fin s) :=
  q8 (q19 s j) (q20 s j)

private noncomputable def q23 (s : ℕ) (a : Fin s → ℝ) : Fin (s + 1) → ℝ :=
  (List.ofFn fun j => q22 s j (a j)).prod *ᵥ V (s + 1)

private theorem q24 {d k : ℕ} (i j : Fin k → Fin d) (h : ∀ l, i l ≠ j l)
    (a : Fin k → ℝ) (u : Fin d → ℝ) :
    q0 ((List.ofFn fun l => q8 (i l) (j l) (a l)).prod *ᵥ u) = q0 u := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [List.ofFn_succ, List.prod_cons, ← Matrix.mulVec_mulVec, q16 (h 0)]
    exact ih (i ∘ Fin.succ) (j ∘ Fin.succ) (fun l => h l.succ) (a ∘ Fin.succ)

private theorem q25 (s : ℕ) : q0 (V (s + 1)) = 1 := by
  rw [q1, Fin.sum_univ_succ]
  simp [V]

private theorem q26 (s : ℕ) (a : Fin s → ℝ) : q0 (q23 s a) = 1 := by
  exact (q24 _ _ (q21 s) a (V (s + 1))).trans (q25 s)

private theorem q27 (s : ℕ) (a : Fin s → ℝ) (m : Fin s → ℤ) :
    q23 s (fun j => a j + (m j : ℝ) * (2 * Real.pi)) = q23 s a := by
  simp only [q23, q22, q14]

private theorem q28 {d k : ℕ} (i j : Fin k → Fin d) (h : ∀ l, i l ≠ j l)
    (a b : Fin k → ℝ) (u : Fin d → ℝ) :
    eucDist ((List.ofFn fun l => q8 (i l) (j l) (a l)).prod *ᵥ u)
      ((List.ofFn fun l => q8 (i l) (j l) (b l)).prod *ᵥ u) ≤
      (∑ l, |a l - b l|) * q0 u := by
  induction k with
  | zero => simp [eucDist]
  | succ k ih =>
    simp only [List.ofFn_succ, List.prod_cons, ← Matrix.mulVec_mulVec]
    let v := (List.ofFn fun l : Fin k => q8 (i l.succ) (j l.succ) (a l.succ)).prod *ᵥ u
    let w := (List.ofFn fun l : Fin k => q8 (i l.succ) (j l.succ) (b l.succ)).prod *ᵥ u
    let G := q8 (i 0) (j 0)
    change eucDist (G (a 0) *ᵥ v) (G (b 0) *ᵥ w) ≤ _
    apply (q5 _ (G (b 0) *ᵥ v) _).trans
    rw [q17 (h 0), Fin.sum_univ_succ, add_mul]
    have hv : q0 v = q0 u := q24 _ _ (fun l => h l.succ) _ _
    exact add_le_add ((q18 (h 0) _ _ v).trans_eq (by rw [hv]))
      (ih (i ∘ Fin.succ) (j ∘ Fin.succ) (fun l => h l.succ) (a ∘ Fin.succ) (b ∘ Fin.succ))

private theorem q29 (s : ℕ) (a b : Fin s → ℝ) :
    eucDist (q23 s a) (q23 s b) ≤ ∑ j, |a j - b j| := by
  simpa only [q23, q22, q25, mul_one] using
    q28 (q19 s) (q20 s) (q21 s) a b (V (s + 1))

private theorem q30 {d : ℕ} (i j : Fin d) (a : ℝ) (u : Fin d → ℝ) :
    q8 i.castSucc j.castSucc a *ᵥ Fin.snoc u 0 =
      Fin.snoc (q8 i j a *ᵥ u) 0 := by
  funext r
  refine Fin.lastCases ?_ (fun t => ?_) r
  · simp [q9, i.castSucc_lt_last.ne.symm, j.castSucc_lt_last.ne.symm]
  · simp [q9]

private theorem q31 {d k : ℕ} (i j : Fin k → Fin d) (a : Fin k → ℝ)
    (u : Fin d → ℝ) :
    (List.ofFn fun l => q8 (i l).castSucc (j l).castSucc (a l)).prod *ᵥ Fin.snoc u 0 =
      Fin.snoc ((List.ofFn fun l => q8 (i l) (j l) (a l)).prod *ᵥ u) 0 := by
  induction k with
  | zero => simp
  | succ k ih =>
    simp only [List.ofFn_succ, List.prod_cons, ← Matrix.mulVec_mulVec]
    have he := ih (i ∘ Fin.succ) (j ∘ Fin.succ) (a ∘ Fin.succ)
    simp only [Function.comp_apply] at he
    rw [he, q30]

private theorem q32 (s : ℕ) : V (s + 2) = Fin.snoc (V (s + 1)) 0 := by
  funext i
  refine Fin.lastCases ?_ (fun j => ?_) i <;> simp [V]

private theorem q33 (s : ℕ) (a : Fin (s + 1) → ℝ) :
    q23 (s + 1) a = q8 (Fin.last s).castSucc (Fin.last (s + 1)) (a 0) *ᵥ
      Fin.snoc (q23 s (a ∘ Fin.succ)) 0 := by
  rw [q23, List.ofFn_succ, List.prod_cons, ← Matrix.mulVec_mulVec, q32]
  have hfirst : q19 (s + 1) 0 = (Fin.last s).castSucc := by
    apply Fin.ext
    simp [q19]
  have hsecond : q20 (s + 1) 0 = Fin.last (s + 1) := by
    apply Fin.ext
    simp [q20]
  have htail₁ (j : Fin s) : q19 (s + 1) j.succ = (q19 s j).castSucc := by
    apply Fin.ext
    simp [q19]
    omega
  have htail₂ (j : Fin s) : q20 (s + 1) j.succ = (q20 s j).castSucc := by
    apply Fin.ext
    simp [q20]
  simp only [q22, hfirst, hsecond, htail₁, htail₂]
  congr 1
  exact q31 (q19 s) (q20 s) (a ∘ Fin.succ) _

private theorem q34 (s : ℕ) (hs : 0 < s) (u : Fin (s + 1) → ℝ)
    (hu : q0 u = 1) : ∃ a, q23 s a = u := by
  induction s with
  | zero => omega
  | succ s ih =>
    let i := (Fin.last s).castSucc
    let j := Fin.last (s + 1)
    let z : ℂ := ⟨u i, u j⟩
    let v : Fin (s + 1) → ℝ := Function.update (fun k => u k.castSucc) (Fin.last s) ‖z‖
    have hij : i ≠ j := (Fin.last s).castSucc_lt_last.ne
    have hv : q8 i j z.arg *ᵥ Fin.snoc v 0 = u := by
      have hcos := Complex.norm_mul_cos_arg z
      have hsin := Complex.norm_mul_sin_arg z
      change ‖z‖ * Real.cos z.arg = u i at hcos
      change ‖z‖ * Real.sin z.arg = u j at hsin
      funext k
      refine Fin.lastCases ?_ (fun l => ?_) k
      · simpa [q9, hij.symm, i, j, v, mul_comm] using hsin
      · by_cases hl : l = Fin.last s
        · subst l
          change (q8 i j z.arg *ᵥ Fin.snoc v 0) i = u i
          have hj : (Fin.snoc v 0 : Fin (s + 2) → ℝ) j = 0 := by simp [j]
          have hi : (Fin.snoc v 0 : Fin (s + 2) → ℝ) i = ‖z‖ := by simp [i, v]
          rw [q9, if_pos rfl, hj, hi, mul_zero, sub_zero, mul_comm]
          exact hcos
        · have hj : l.castSucc ≠ j := l.castSucc_lt_last.ne
          simp [q9, i, hl, hj, v]
    have hvnorm : q0 v = 1 := by
      have he : q0 (Fin.snoc v 0) = q0 v := by
        simp [q1, Fin.sum_univ_castSucc]
      rw [← he, ← q16 hij z.arg, hv, hu]
    obtain ⟨a, ha⟩ : ∃ a, q23 s a = v := by
      by_cases hs' : s = 0
      · subst s
        refine ⟨Fin.elim0, ?_⟩
        have hval : 0 ≤ v 0 := by simp [v]
        have hv0 : |v 0| = 1 := by simpa [q1, Real.sqrt_sq_eq_abs] using hvnorm
        funext k
        have hk : k = 0 := Fin.ext (by have := k.isLt; omega)
        subst k
        simpa [q23, V, abs_of_nonneg hval] using hv0.symm
      · exact ih (by omega) v hvnorm
    refine ⟨Fin.cons z.arg a, ?_⟩
    rw [q33]
    simpa [Function.comp_def, i, j, ha] using hv

-- The q36 shift satisfies the Eisenstein polynomial X^d - 2.
private theorem q35 (d : ℕ) (hd : 0 < d) :
    Irreducible ((X : ℚ[X]) ^ d - C 2) := by
  let f : ℤ[X] := X ^ d - C 2
  have hf : f.Monic := monic_X_pow_sub_C 2 hd.ne'
  have hn : f.degree = d := degree_X_pow_sub_C hd 2
  have hp : (Ideal.span ({(2 : ℤ)} : Set ℤ)).IsPrime :=
    (Ideal.span_singleton_prime (by norm_num : (2 : ℤ) ≠ 0)).2
      Int.prime_two
  have h : Irreducible f := by
    apply irreducible_of_eisenstein_criterion hp
    · rw [hf.leadingCoeff, Ideal.mem_span_singleton]
      decide
    · intro n hn'
      rw [hn, Nat.cast_lt] at hn'
      rw [show f.coeff n = -(C (2 : ℤ)).coeff n by
        simp [f, coeff_X_pow, ne_of_lt hn'], coeff_C]
      split <;> simp
    · rw [hn]
      exact_mod_cast hd
    · rw [Ideal.span_singleton_pow, Ideal.mem_span_singleton]
      simp [f, coeff_X_pow, hd.ne'.symm]
    · exact hf.isPrimitive
  simp only [C_ofNat]
  simpa [f] using
    (hf.isPrimitive.irreducible_iff_irreducible_map_fraction_map
      (K := ℚ)).1 h

private def q36 {R : Type*} [Semiring R] (d : ℕ) :
    Matrix (Fin d) (Fin d) R :=
  fun i j => if j.val = (i.val + 1) % d then if i.val + 1 = d then 2 else 1 else 0

private def q37 {R : Type*} [Semiring R] {d : ℕ} (z : Fin d → R)
    (n : ℕ) (i : Fin d) : R :=
  2 ^ ((n + i.val) / d) * z ⟨(n + i.val) % d, Nat.mod_lt _ (i.val.zero_le.trans_lt i.isLt)⟩

private theorem q38 {R : Type*} [Semiring R] {d : ℕ} (z : Fin d → R)
    (i : Fin d) : q36 d *ᵥ z =
      q37 z 1 := by
  funext j
  have hd : 0 < d := i.val.zero_le.trans_lt i.isLt
  let k : Fin d := ⟨(j.val + 1) % d, Nat.mod_lt _ hd⟩
  rw [Matrix.mulVec, dotProduct, Fintype.sum_eq_single k]
  · have hle : j.val + 1 ≤ d := j.isLt
    by_cases h : j.val + 1 = d
    · have h' : 1 + j.val = d := by omega
      simp [q36, q37, k, h, h', Nat.div_self hd]
    · have h' : j.val + 1 < d := by omega
      simp [q36, q37, k, h, Nat.div_eq_of_lt h', Nat.add_comm 1]
  · intro l hl
    have hn : l.val ≠ (j.val + 1) % d := fun he => hl (Fin.ext he)
    simp [q36, hn]

private theorem q39 {R : Type*} [Semiring R] {d : ℕ} (z : Fin d → R)
    (n : ℕ) (i : Fin d) : q37 (q37 z n) 1 i = q37 z (n + 1) i := by
  have hd : 0 < d := i.val.zero_le.trans_lt i.isLt
  by_cases h : 1 + i.val < d
  · simp [q37, Nat.div_eq_of_lt h, Nat.mod_eq_of_lt h, Nat.add_assoc]
  · have he : 1 + i.val = d := by omega
    have he' : n + 1 + i.val = n + d := by omega
    have hd' : (n + d) / d = n / d + 1 := Nat.add_div_right _ hd
    simp [q37, he, he', Nat.div_self hd, hd', pow_succ', mul_assoc]

private theorem q40 {R : Type*} [Semiring R] {d : ℕ} (z : Fin d → R)
    (n : ℕ) : (q36 d ^ n) *ᵥ z = q37 z n := by
  induction n with
  | zero =>
    funext i
    simp [q37, Nat.div_eq_of_lt i.isLt, Nat.mod_eq_of_lt i.isLt]
  | succ n ih =>
    funext i
    rw [pow_succ', ← Matrix.mulVec_mulVec, ih, q38 _ i, q39]

private theorem q41 (d : ℕ) (hd : 0 < d) :
    aeval (q36 d : Matrix (Fin d) (Fin d) ℚ) ((X : ℚ[X]) ^ d - C 2) = 0 := by
  rw [map_sub, aeval_X_pow, aeval_C, sub_eq_zero]
  apply Matrix.mulVec_injective
  funext z i
  rw [q40]
  have hi : i.val < d := i.isLt
  have hdiv : (i.val + d) / d = 1 := by
    rw [Nat.add_div_right _ hd, Nat.div_eq_of_lt hi]
  simp [q37, hdiv, Nat.add_comm d, Nat.mod_eq_of_lt hi,
    Algebra.algebraMap_eq_smul_one, Matrix.smul_mulVec]

-- A dependence in a nonzero q37 would give an annihilator of degree less than d.
private theorem q42 (d : ℕ) (hd : 0 < d) (z : Fin d → ℚ) (hz : z ≠ 0) :
    Matrix.det (fun i j : Fin d => q37 z j.val i) ≠ 0 := by
  let U : Matrix (Fin d) (Fin d) ℚ := fun i j => q37 z j.val i
  apply isUnit_iff_ne_zero.mp
  apply (Matrix.isUnit_iff_isUnit_det U).mp
  apply Matrix.mulVec_injective_iff_isUnit.mp
  rw [Matrix.mulVec_injective_iff, Fintype.linearIndependent_iff]
  intro c hc j
  let g : ℚ[X] := ∑ i : Fin d, monomial i.val (c i)
  have hcoeff (i : Fin d) : g.coeff i.val = c i := by
    simp only [g, finsetSum_coeff, coeff_monomial]
    rw [Fintype.sum_eq_single i]
    · simp
    · intro l hl
      simp [show l.val ≠ i.val from fun h => hl (Fin.ext h)]
  suffices hg : g = 0 by simpa [hg] using (hcoeff j).symm
  by_contra hg
  have hdeg : g.natDegree < d := by
    rw [natDegree_lt_iff_degree_lt hg, degree_lt_iff_coeff_zero]
    intro n hn
    simp only [g, finsetSum_coeff, coeff_monomial]
    exact Finset.sum_eq_zero fun i _ => if_neg (by have := i.isLt; omega)
  let f : ℚ[X] := X ^ d - C 2
  have hcop : IsCoprime f g :=
    (q35 d hd).prime.coprime_iff_not_dvd.mpr fun h =>
      hdeg.not_ge (by simpa [f, natDegree_X_pow_sub_C] using natDegree_le_of_dvd h hg)
  let M : Matrix (Fin d) (Fin d) ℚ := q36 d
  have ha : aeval M g *ᵥ z = 0 := by
    change (∑ i : Fin d, c i • q37 z i.val) = 0 at hc
    simpa [g, aeval_monomial, Matrix.sum_mulVec, Algebra.algebraMap_eq_smul_one,
      Matrix.smul_mulVec, q40, M] using hc
  obtain ⟨a, b, hab⟩ := hcop
  have he := congrArg (fun p : ℚ[X] => aeval M p *ᵥ z) hab
  apply hz
  have hM : aeval M f = 0 := q41 d hd
  simpa only [map_add, map_mul, map_one, hM, mul_zero, zero_add, Matrix.one_mulVec,
    ← Matrix.mulVec_mulVec, ha, Matrix.mulVec_zero] using he.symm

-- Two fractional-part vectors occupy the same box in the grid of side length 1 / H.
private theorem q43 (s H : ℕ) (hH : 0 < H) (v : Fin s → ℝ) :
    ∃ q : ℤ, 1 ≤ q ∧ q ≤ (H ^ s : ℕ) ∧
      ∃ p : Fin s → ℤ, ∀ i, |(p i : ℝ) - (q : ℝ) * v i| ≤ 1 / H := by
  let t (a : Fin (H ^ s + 1)) (i : Fin s) := (a.val : ℝ) * v i
  let box (a : Fin (H ^ s + 1)) (i : Fin s) : Fin H :=
    ⟨⌊Int.fract (t a i) * H⌋₊, by
      apply (Nat.floor_lt (by positivity : 0 ≤ Int.fract (t a i) * H)).2
      exact mul_lt_of_lt_one_left (by positivity) (Int.fract_lt_one _)⟩
  obtain ⟨a, b, hab, he⟩ := Fintype.exists_ne_map_eq_of_card_lt box (by simp)
  obtain ⟨a, b, hab, he⟩ : ∃ a b, a < b ∧ box a = box b := by
    rcases lt_or_gt_of_ne hab with lt | gt
    · exact ⟨a, b, lt, he⟩
    · exact ⟨b, a, gt, he.symm⟩
  let q : ℤ := (b.val : ℤ) - a.val
  have hq1 : 1 ≤ q := by
    have : a.val < b.val := hab
    dsimp [q]
    omega
  have hql : q ≤ ((H ^ s : ℕ) : ℤ) := by
    exact (sub_le_self (b.val : ℤ) (Int.natCast_nonneg a.val)).trans
      (Int.ofNat_le.mpr (Nat.le_of_lt_succ b.isLt))
  refine ⟨q, hq1, hql, fun i => ⌊t b i⌋ - ⌊t a i⌋, ?_⟩
  intro i
  let A := Int.fract (t a i) * H
  let B := Int.fract (t b i) * H
  have hbox : ⌊A⌋₊ = ⌊B⌋₊ := congrArg Fin.val (congrFun he i)
  have hA := Nat.floor_le (show 0 ≤ A from mul_nonneg (Int.fract_nonneg _) (by positivity))
  have hB := Nat.floor_le (show 0 ≤ B from mul_nonneg (Int.fract_nonneg _) (by positivity))
  have hA' := Nat.lt_floor_add_one A
  have hB' := Nat.lt_floor_add_one B
  rw [← hbox] at hB hB'
  rw [show ((⌊t b i⌋ - ⌊t a i⌋ : ℤ) : ℝ) - (q : ℝ) * v i =
      (A - B) / H by
    dsimp [A, B, q, t]
    push_cast
    rw [Int.fract, Int.fract]
    field_simp
    ring]
  rw [abs_div, abs_of_nonneg (by positivity : (0 : ℝ) ≤ H)]
  exact div_le_div_of_nonneg_right (abs_le.2 ⟨by linarith, by linarith⟩) (by positivity)

private theorem q44 (s H : ℕ) (hH : 0 < H) (θ : ℝ)
    (hθ : 1 ≤ θ) (hθd : θ ^ (s + 1) = 2) (y : Fin s → ℝ) :
    ∃ k : ℤ, 1 ≤ k ∧ (k : ℝ) ≤ 4 * (s + 1) * (H : ℝ)^s ∧
      ∃ m : Fin s → ℤ, ∀ i, |(k : ℝ) * θ ^ (i.val + 1) - m i - y i| ≤
        2 * (s + 1) / H := by
  let d := s + 1
  let L : ℝ := (H : ℝ)^s
  have hL : 1 ≤ L := one_le_pow₀ (by exact_mod_cast hH)
  have hHr : (0 : ℝ) < H := by positivity
  have hHinv : 1 / (H : ℝ) ≤ 1 := (div_le_one hHr).2 (by exact_mod_cast hH)
  have hθpos : 0 ≤ θ := by linarith
  obtain ⟨q, hq, hqL, p, hp⟩ := q43 s H hH (fun i => θ ^ (i.val + 1))
  let z : Fin d → ℤ := Fin.cons q p
  have hz : z 0 = q := rfl
  have hqR : 0 ≤ (q : ℝ) := by exact_mod_cast (show 0 ≤ q by omega)
  have hqLR : (q : ℝ) ≤ L := by dsimp [L]; exact_mod_cast hqL
  have hzerr (i : Fin d) : |(z i : ℝ) - (q : ℝ) * θ ^ i.val| ≤ 1 / H := by
    refine Fin.cases ?_ (fun j => ?_) i
    · simp [hz, hHr.le]
    · exact hp j
  have hpow (i : Fin d) : θ ^ i.val ≤ 2 := hθd ▸ pow_le_pow_right₀ hθ i.isLt.le
  let U : Matrix (Fin d) (Fin d) ℤ := fun i j => q37 z j.val i
  have h0 (j : Fin d) : U 0 j = z j := by
    simp [U, q37, Nat.div_eq_of_lt j.isLt, Nat.mod_eq_of_lt j.isLt]
  have hfirst (j : Fin d) : |(U 0 j : ℝ)| ≤ 3 * L := by
    rw [h0, show (z j : ℝ) = ((z j : ℝ) - (q : ℝ) * θ ^ j.val) + (q : ℝ) * θ ^ j.val by ring]
    apply (abs_add_le ..).trans
    rw [abs_of_nonneg (mul_nonneg hqR (pow_nonneg hθpos _))]
    have h := mul_le_mul hqLR (hpow j) (pow_nonneg hθpos _) (by linarith : 0 ≤ L)
    linarith [hzerr j]
  have herr (i j : Fin d) :
      |(U i j : ℝ) - (U 0 j : ℝ) * θ ^ i.val| ≤ 4 / H := by
    let t := (j.val + i.val) / d
    let r : Fin d := ⟨(j.val + i.val) % d, Nat.mod_lt _ (by omega)⟩
    have ht : t ≤ 1 := by
      suffices (j.val + i.val) / d < 2 from by omega
      apply (Nat.div_lt_iff_lt_mul (by omega : 0 < d)).2
      have := i.isLt
      have := j.isLt
      omega
    have hfac : θ ^ (j.val + i.val) = 2 ^ t * θ ^ r.val := by
      have hn : j.val + i.val = d * t + r.val := by
        simpa [t, r, Nat.add_comm] using (Nat.mod_add_div (j.val + i.val) d).symm
      conv_lhs => rw [hn, pow_add, pow_mul, hθd]
    have hmod : |(U i j : ℝ) - (q : ℝ) * θ ^ (j.val + i.val)| ≤ 2 / H := by
      change |((2 ^ t * z r : ℤ) : ℝ) - (q : ℝ) * θ ^ (j.val + i.val)| ≤ 2 / H
      push_cast
      rw [hfac, show (2 : ℝ)^t * (z r : ℝ) - (q : ℝ) * (2 ^ t * θ ^ r.val) =
        2 ^ t * ((z r : ℝ) - (q : ℝ) * θ ^ r.val) by ring, abs_mul, abs_of_nonneg (by positivity)]
      calc
        _ ≤ 2 * (1 / (H : ℝ)) :=
          mul_le_mul (by simpa using pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) ht)
            (hzerr r) (abs_nonneg _) (by positivity)
        _ = _ := by ring
    rw [h0, show (U i j : ℝ) - (z j : ℝ) * θ ^ i.val =
      ((U i j : ℝ) - (q : ℝ) * θ ^ (j.val + i.val)) +
        (-((z j : ℝ) - (q : ℝ) * θ ^ j.val) * θ ^ i.val) by rw [pow_add]; ring]
    apply (abs_add_le ..).trans
    rw [abs_mul, abs_neg, abs_of_nonneg (pow_nonneg hθpos _)]
    have h := mul_le_mul (hzerr j) (hpow i) (pow_nonneg hθpos _) (by positivity)
    simp only [div_eq_mul_inv] at hmod h ⊢
    linarith
  let P : Matrix (Fin d) (Fin d) ℚ := U.map (Int.castRingHom ℚ)
  have hP : P.det ≠ 0 := by
    have hzQ : (fun i => (z i : ℚ)) ≠ 0 := by
      intro h
      have hq' := congrFun h (0 : Fin d)
      simp [hz] at hq'
      omega
    have he : P = fun i j => q37 (fun k => (z k : ℚ)) j.val i := by
      ext i j
      change ((q37 z j.val i : ℤ) : ℚ) = _
      simp [q37]
    rw [he]
    exact q42 d (by omega) _ hzQ
  let T : Matrix (Fin d) (Fin d) ℝ := U.map (Int.castRingHom ℝ)
  have hT : IsUnit T.det := by
    have he : T = P.map (Rat.castHom ℝ) := by
      ext i j
      simp [T, P, Matrix.map_apply]
    rw [he]
    change IsUnit ((Rat.castHom ℝ).mapMatrix P).det
    rw [← RingHom.map_det]
    exact (isUnit_iff_ne_zero.2 hP).map _
  let K : ℝ := 2 * d * L
  -- In the sheared coordinates, the target is (K, -y).
  let target : Fin d → ℝ := Fin.cons K (fun i => K * θ ^ (i.val + 1) - y i)
  let c := T⁻¹ *ᵥ target
  have hc (i : Fin d) : (∑ j, (U i j : ℝ) * c j) = target i := by
    change (T *ᵥ (T⁻¹ *ᵥ target)) i = target i
    rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hT, Matrix.one_mulVec]
  let r (j : Fin d) := round (c j)
  let w (i : Fin d) : ℤ := ∑ j, U i j * r j
  have hr (j : Fin d) : |(r j : ℝ) - c j| ≤ 1 / 2 := by
    rw [abs_sub_comm]
    exact abs_sub_round (c j)
  have hw (i : Fin d) : (w i : ℝ) - target i = ∑ j, (U i j : ℝ) * ((r j : ℝ) - c j) := by
    rw [← hc i]
    simp [w, mul_sub, Finset.sum_sub_distrib]
  have hk : |(w 0 : ℝ) - K| ≤ (3 / 2) * d * L := by
    change |(w 0 : ℝ) - target 0| ≤ _
    rw [hw]
    apply (Finset.abs_sum_le_sum_abs ..).trans
    calc
      _ ≤ ∑ _j : Fin d, (3 * L) * (1 / 2) := by
        apply Finset.sum_le_sum
        intro j _
        rw [abs_mul]
        exact mul_le_mul (hfirst j) (hr j) (abs_nonneg _) (by positivity)
      _ = _ := by simp; ring
  have hdL : 1 ≤ (d : ℝ) * L := one_le_mul_of_one_le_of_one_le (by exact_mod_cast Nat.succ_le_succ (Nat.zero_le s)) hL
  refine ⟨w 0, ?_, ?_, fun i => w i.succ, ?_⟩
  · have h : (0 : ℝ) < w 0 := by dsimp [K] at hk; linarith [(abs_le.mp hk).1]
    have h' : (0 : ℤ) < w 0 := by exact_mod_cast h
    omega
  · dsimp [K] at hk
    have h : (w 0 : ℝ) ≤ 4 * (d : ℝ) * L := by linarith [(abs_le.mp hk).2]
    simpa [d, L] using h
  · intro i
    have he : (w 0 : ℝ) * θ ^ (i.val + 1) - (w i.succ : ℝ) - y i =
        ∑ j, ((U 0 j : ℝ) * θ ^ (i.val + 1) - (U i.succ j : ℝ)) * ((r j : ℝ) - c j) := by
      simp_rw [sub_mul, Finset.sum_sub_distrib, mul_right_comm ((U 0 _ : ℝ)) (θ ^ (i.val + 1)),
        ← Finset.sum_mul, ← hw]
      change (w 0 : ℝ) * θ ^ (i.val + 1) - (w i.succ : ℝ) - y i =
        ((w 0 : ℝ) - K) * θ ^ (i.val + 1) - ((w i.succ : ℝ) - (K * θ ^ (i.val + 1) - y i))
      ring
    rw [he]
    apply (Finset.abs_sum_le_sum_abs ..).trans
    calc
      _ ≤ ∑ _j : Fin d, (4 / (H : ℝ)) * (1 / 2) := by
        apply Finset.sum_le_sum
        intro j _
        rw [abs_mul, abs_sub_comm ((U 0 j : ℝ) * _)]
        exact mul_le_mul (herr i.succ j) (hr j) (abs_nonneg _) (by positivity)
      _ = _ := by simp [d]; ring

private theorem q45 :
    ∃ (k : ℕ) (A : Fin k → Matrix (Fin 1) (Fin 1) ℝ),
      (∀ j, A j ∈ Matrix.orthogonalGroup (Fin 1) ℝ) ∧
      ∃ B : ℝ, ∀ x : Fin 1 → ℝ, ∃ n : ℕ, eucDist x (point A n) ≤ B := by
  let A : Fin 1 → Matrix (Fin 1) (Fin 1) ℝ := fun _ _ _ => -1
  refine ⟨1, A, fun j => ?_, 2, fun x => ?_⟩
  · rw [Matrix.mem_orthogonalGroup_iff]
    ext i j'
    have he : i = j' := Fin.ext (by have := i.isLt; have := j'.isLt; omega)
    rw [Matrix.mul_apply, Fin.sum_univ_one, Matrix.transpose_apply, Matrix.one_apply, if_pos he]
    norm_num [A]
  · have hpow (n : ℕ) : ((A 0) ^ n) 0 0 = (-1 : ℝ) ^ n := by
      induction n with
      | zero => simp
      | succ n ih =>
        rw [pow_succ, Matrix.mul_apply, Fin.sum_univ_one, ih]
        rfl
    have hd (n : ℕ) : eucDist x (point A n) = |x 0 - (n : ℝ) * (-1 : ℝ)^n| := by
      simp [eucDist, point, List.ofFn_succ, Matrix.mulVec, dotProduct, V,
        hpow, Real.sqrt_sq_eq_abs]
    by_cases hx : 0 ≤ x 0
    · let m := ⌊x 0 / 2⌋₊
      have hl : (m : ℝ) ≤ x 0 / 2 := Nat.floor_le (by positivity)
      have hu : x 0 / 2 < (m : ℝ) + 1 := Nat.lt_floor_add_one _
      refine ⟨2 * m, ?_⟩
      rw [hd, pow_mul]
      norm_num
      exact abs_le.2 ⟨by linarith, by linarith⟩
    · let m := ⌊(-x 0) / 2⌋₊
      have hneg : 0 ≤ -x 0 := neg_nonneg.mpr (lt_of_not_ge hx).le
      have hl : (m : ℝ) ≤ (-x 0) / 2 := Nat.floor_le (by positivity)
      have hu : (-x 0) / 2 < (m : ℝ) + 1 := Nat.lt_floor_add_one _
      refine ⟨2 * m + 1, ?_⟩
      rw [hd, pow_succ, pow_mul]
      norm_num
      exact abs_le.2 ⟨by linarith, by linarith⟩

private theorem q46 (s : ℕ) {R ρ : ℝ} (hR : 0 < R) (hρ : 0 ≤ ρ)
    (hl : R ^ (s + 1) ≤ ρ ^ (s + 1))
    (hu : ρ ^ (s + 1) ≤ R ^ (s + 1) + 4 * (s + 1) * R ^ s) :
    R ≤ ρ ∧ ρ ≤ R + 4 := by
  refine ⟨le_of_not_gt (fun h => (pow_lt_pow_left₀ h hρ (by omega)).not_ge hl), ?_⟩
  have hb := one_add_mul_le_pow (show (-2 : ℝ) ≤ 4 / R by
    linarith [show 0 ≤ 4 / R by positivity]) (s + 1)
  have he : (1 + 4 / R) * R = R + 4 := by field_simp
  have h : R ^ (s + 1) + 4 * (s + 1) * R ^ s ≤ (R + 4) ^ (s + 1) := by
    calc
      _ = (1 + ((s + 1 : ℕ) : ℝ) * (4 / R)) * R ^ (s + 1) := by
        rw [pow_succ R, Nat.cast_succ]
        field_simp
      _ ≤ _ := by
        simpa only [← mul_pow, he] using mul_le_mul_of_nonneg_right hb (pow_nonneg hR.le (s + 1))
  exact le_of_not_gt (fun hn => (pow_lt_pow_left₀ hn (by positivity) (by omega)).not_ge (hu.trans h))

theorem q47 :
    ∀ d : ℕ, 1 ≤ d →
      ∃ (k : ℕ) (A : Fin k → Matrix (Fin d) (Fin d) ℝ),
        (∀ j, A j ∈ Matrix.orthogonalGroup (Fin d) ℝ) ∧
        ∃ B : ℝ, ∀ x : Fin d → ℝ, ∃ n : ℕ, eucDist x (point A n) ≤ B := by
  intro d hd
  obtain ⟨s, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : d ≠ 0)
  by_cases hs : s = 0
  · subst s
    exact q45
  let θ : ℝ := (2 : ℝ) ^ (1 / ((s + 1 : ℕ) : ℝ))
  have hθ : 1 ≤ θ := Real.one_le_rpow (by norm_num) (by positivity)
  have hθd : θ ^ (s + 1) = 2 := by
    dsimp only [θ]
    rw [one_div]
    exact Real.rpow_inv_natCast_pow (by norm_num) (by omega)
  let C := 2 * Real.pi
  have hC : 0 < C := by dsimp [C]; positivity
  let A (j : Fin s) := q22 s j (C * θ ^ (j.val + 1))
  let B : ℝ := 4 + 8 * Real.pi * (s + 1) * s + 2
  refine ⟨s, A, fun j => q12 (q21 s j) _, B, fun x => ?_⟩
  let R := q0 x
  by_cases hx : R ≤ 2
  · have hzero : point A 0 = 0 := by
      unfold point
      rw [Nat.cast_zero, Real.zero_rpow (by positivity), zero_smul]
    refine ⟨0, ?_⟩
    rw [hzero]
    change R ≤ B
    have h : 0 ≤ 8 * Real.pi * (s + 1) * s := by positivity
    dsimp [B]
    linarith
  have hR : 0 < R := by linarith
  let H := ⌊R⌋₊
  have hHle : (H : ℝ) ≤ R := Nat.floor_le hR.le
  have hHlt : R < (H : ℝ) + 1 := Nat.lt_floor_add_one R
  have hH : 0 < H := by
    by_contra! hh
    have : H = 0 := by omega
    rw [this, Nat.cast_zero] at hHlt
    linarith
  have hRH : R / 2 ≤ H := by linarith
  have hHr : (0 : ℝ) < H := by positivity
  let N := ⌊R ^ (s + 1)⌋₊
  let u : Fin (s + 1) → ℝ := (1 / R) • x
  have hu : q0 u = 1 := by
    have h := q6 (1 / R) x 0
    rw [smul_zero, abs_of_pos (by positivity)] at h
    change q0 u = (1 / R) * R at h
    rwa [div_mul_cancel₀ _ hR.ne'] at h
  obtain ⟨a, ha⟩ := q34 s (by omega) u hu
  obtain ⟨k, hk, hk', m, hm⟩ := q44 s H hH θ hθ hθd
    (fun i => a i / C - (N : ℝ) * θ ^ (i.val + 1))
  let n := N + k.toNat
  have hn : (n : ℝ) = (N : ℝ) + (k : ℝ) := by
    have hc : (k.toNat : ℝ) = (k : ℝ) := by
      exact_mod_cast Int.toNat_of_nonneg (show 0 ≤ k by omega)
    rw [Nat.cast_add, hc]
  have hnlo : R ^ (s + 1) ≤ (n : ℝ) := by
    rw [hn]
    have h := Nat.lt_floor_add_one (R ^ (s + 1))
    have hkR : (1 : ℝ) ≤ k := by exact_mod_cast hk
    linarith
  have hnhi : (n : ℝ) ≤ R ^ (s + 1) + 4 * (s + 1) * R ^ s := by
    rw [hn]
    apply add_le_add (Nat.floor_le (pow_nonneg hR.le _))
    exact hk'.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hHr.le hHle _) (by positivity))
  let ρ := (n : ℝ) ^ ((1 : ℝ) / ((s + 1 : ℕ) : ℝ))
  have hρ : ρ ^ (s + 1) = n := by
    dsimp only [ρ]
    rw [one_div]
    exact Real.rpow_inv_natCast_pow (by positivity) (by omega)
  have hr := q46 s hR (show 0 ≤ ρ from Real.rpow_nonneg (by positivity) _)
    (by rwa [hρ]) (by rwa [hρ])
  let b (i : Fin s) := (n : ℝ) * (C * θ ^ (i.val + 1))
  let v := q23 s b
  have hp : point A n = ρ • v := by
    have hA (i : Fin s) : A i ^ n = q22 s i (b i) := q13 (q21 s i) _ n
    simp only [point, v, q23, hA]
    rfl
  have hdiff (i : Fin s) : |(a i + (m i : ℝ) * (2 * Real.pi)) - b i| ≤
      C * (2 * (s + 1) / H) := by
    rw [show a i + (m i : ℝ) * (2 * Real.pi) - b i =
        -(C * ((k : ℝ) * θ ^ (i.val + 1) - (m i : ℝ) -
          (a i / C - (N : ℝ) * θ ^ (i.val + 1)))) by
      change a i + (m i : ℝ) * C - (n : ℝ) * (C * θ ^ (i.val + 1)) = _
      rw [hn]
      field_simp
      ring, abs_neg, abs_mul, abs_of_pos hC]
    exact mul_le_mul_of_nonneg_left (hm i) hC.le
  have huv : eucDist u v ≤ (s : ℝ) * (C * (2 * (s + 1) / H)) := by
    rw [← ha, ← q27 s a m]
    apply (q29 s _ _).trans
    simpa using Finset.sum_le_sum (fun i (_ : i ∈ Finset.univ) => hdiff i)
  have hrH : R / (H : ℝ) ≤ 2 := (div_le_iff₀ hHr).2 (by linarith)
  have hangular : eucDist (R • u) (R • v) ≤ 8 * Real.pi * (s + 1) * s := by
    rw [q6, abs_of_pos hR]
    calc
      _ ≤ R * ((s : ℝ) * (C * (2 * (s + 1) / H))) := mul_le_mul_of_nonneg_left huv hR.le
      _ = R / (H : ℝ) * ((s : ℝ) * (C * (2 * (s + 1)))) := by ring
      _ ≤ 2 * ((s : ℝ) * (C * (2 * (s + 1)))) := mul_le_mul_of_nonneg_right hrH (by positivity)
      _ = _ := by dsimp [C]; ring
  have hxR : R • u = x := by
    dsimp only [u]
    rw [smul_smul, mul_one_div, div_self hR.ne', one_smul]
  have hradial : eucDist (R • v) (ρ • v) ≤ 4 := by
    rw [q7, q26, mul_one, abs_of_nonpos (sub_nonpos.mpr hr.1)]
    linarith [hr.2]
  refine ⟨n, ?_⟩
  rw [hp, ← hxR]
  exact (q5 _ (R • v) _).trans (by dsimp [B]; linarith)

end MO74046Proof

theorem OMA.solution : type_of% @OMA.S_mo_74046.main :=
  MO74046Proof.q47
