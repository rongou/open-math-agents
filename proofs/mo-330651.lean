import OMAStatements.S_mo_330651
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination
import Mathlib.Algebra.BigOperators.Fin

namespace SphericalHelper

open OMA.S_mo_330651
open scoped BigOperators

private abbrev ringOf {K : Type} (R : CommRingData K) : CommRing K := by
  letI : Zero K := ⟨R.zero⟩
  letI : Add K := ⟨R.add⟩
  letI : Neg K := ⟨R.neg⟩
  letI : SMul Nat K := ⟨nsmulRec⟩
  exact
    {
      zero := R.zero
      one := R.one
      add := R.add
      mul := R.mul
      neg := R.neg
      add_assoc := R.add_assoc
      zero_add := R.zero_add
      add_zero a := by
        change R.add a R.zero = a
        rw [R.add_comm, R.zero_add]
      add_comm := R.add_comm
      neg_add_cancel a := by
        change R.add (R.neg a) a = R.zero
        rw [R.add_comm, R.add_neg]
      nsmul := nsmulRec
      nsmul_zero _ := rfl
      nsmul_succ _ _ := rfl
      zsmul := zsmulRec
      zsmul_zero' _ := rfl
      zsmul_succ' _ _ := rfl
      zsmul_neg' _ _ := rfl
      mul_assoc := R.mul_assoc
      one_mul := R.one_mul
      mul_one a := by
        change R.mul a R.one = a
        rw [R.mul_comm, R.one_mul]
      mul_comm := R.mul_comm
      left_distrib := R.left_distrib
      right_distrib a b c := by
        change R.mul (R.add a b) c = R.add (R.mul a c) (R.mul b c)
        rw [R.mul_comm, R.left_distrib, R.mul_comm c a, R.mul_comm c b]
      zero_mul a := by
        have h : R.add (R.mul R.zero a) (R.mul R.zero a) = R.mul R.zero a := by
          rw [R.mul_comm, ← R.left_distrib, R.zero_add, R.mul_comm]
        have h' := congrArg (fun t => R.add t (R.neg (R.mul R.zero a))) h
        rw [R.add_assoc, R.add_neg, R.add_comm _ R.zero, R.zero_add] at h'
        exact h'
      mul_zero a := by
        have h : R.add (R.mul a R.zero) (R.mul a R.zero) = R.mul a R.zero := by
          rw [← R.left_distrib, R.zero_add]
        have h' := congrArg (fun t => R.add t (R.neg (R.mul a R.zero))) h
        rw [R.add_assoc, R.add_neg, R.add_comm _ R.zero, R.zero_add] at h'
        exact h'
    }

private lemma asZero {K : Type} (R : CommRingData K) :
    letI := ringOf R
    R.zero = (0 : K) := rfl

private lemma asOne {K : Type} (R : CommRingData K) :
    letI := ringOf R
    R.one = (1 : K) := rfl

private lemma asAdd {K : Type} (R : CommRingData K) (a b : K) :
    letI := ringOf R
    R.add a b = a + b := rfl

private lemma asMul {K : Type} (R : CommRingData K) (a b : K) :
    letI := ringOf R
    R.mul a b = a * b := rfl

private lemma asNeg {K : Type} (R : CommRingData K) (a : K) :
    letI := ringOf R
    R.neg a = -a := rfl

private lemma asSub {K : Type} (R : CommRingData K) (a b : K) :
    letI := ringOf R
    rsub R a b = a - b := by
  letI := ringOf R
  exact (sub_eq_add_neg a b).symm

private lemma asNat {K : Type} (R : CommRingData K) (n : Nat) :
    letI := ringOf R
    natK R n = (n : K) := by
  letI := ringOf R
  induction n with
  | zero => rfl
  | succ n ih =>
    change natK R n + (1 : K) = ((n + 1 : Nat) : K)
    rw [ih, Nat.cast_add, Nat.cast_one]

private lemma asSum {K : Type} (R : CommRingData K) {d : Nat} (f : Fin d → K) :
    letI := ringOf R
    rsum R f = ∑ i, f i := by
  letI := ringOf R
  induction d with
  | zero =>
    change (0 : K) = ∑ i : Fin 0, f i
    simp
  | succ d ih =>
    change rsum R (fun i => f i.castSucc) + f (Fin.last d) = ∑ i, f i
    rw [ih, Fin.sum_univ_castSucc f]

variable {K : Type} [CommRing K] {d : Nat}

private abbrev radius (x : Fin d → K) : K := ∑ i, x i * x i

private abbrev entry (x : Fin d → K) (i j : Fin d) : K :=
  (if i = j then 1 else 0) - x i * x j

private abbrev quadratic (x : Fin d → K) : K :=
  ∑ i, ∑ j, entry x i j * entry x i j

private abbrev ito (h : K) (x : Fin d → K) (i : Fin d) : K :=
  -(h * ((d : K) - 1) * x i)

private abbrev generator (h : K) (x : Fin d → K) : K :=
  (∑ i, (2 * x i) * ito h x i) + quadratic x

private abbrev contraction (x : Fin d → K) (i : Fin d) : K :=
  ∑ j, ∑ k, entry x k j *
    (-((if i = k then 1 else 0) * x j + (if j = k then 1 else 0) * x i))

private abbrev drift (h : K) (x : Fin d → K) (i : Fin d) : K :=
  ito h x i - h * contraction x i

private lemma symmetric (x : Fin d → K) (i j : Fin d) :
    entry x i j = entry x j i := by
  simp only [entry, eq_comm, mul_comm]

private lemma row (x v : Fin d → K) (i : Fin d) :
    ∑ j, entry x i j * v j = v i - x i * ∑ j, x j * v j := by
  simp only [entry, sub_mul, mul_assoc, ite_mul, one_mul, zero_mul,
    Finset.sum_sub_distrib, ← Finset.mul_sum]
  simp

private lemma column (x : Fin d → K) (j : Fin d) :
    ∑ i, x i * entry x i j = (1 - radius x) * x j := by
  calc
    (∑ i, x i * entry x i j) = ∑ i, entry x j i * x i :=
      Finset.sum_congr rfl fun i _ => (mul_comm _ _).trans (congrArg (· * x i) (symmetric x i j))
    _ = _ := by rw [row]; ring

private lemma projection (x : Fin d → K) (i j : Fin d) :
    ∑ k, entry x i k * entry x k j =
      entry x i j + (radius x - 1) * (x i * x j) := by
  rw [row x (fun k => entry x k j), column]
  ring

private lemma trace (x : Fin d → K) :
    ∑ i, entry x i i = (d : K) - radius x := by
  simp [entry, Finset.sum_sub_distrib]

private lemma quadratic_eq (x : Fin d → K) :
    quadratic x = (d : K) - 2 * radius x + radius x * radius x := by
  calc
    quadratic x = ∑ i, ∑ j, entry x i j * entry x j i :=
      Finset.sum_congr rfl fun i _ =>
        Finset.sum_congr rfl fun j _ => congrArg (entry x i j * ·) (symmetric x i j)
    _ = (d : K) - radius x + (radius x - 1) * radius x := by
      simp only [projection, Finset.sum_add_distrib, ← Finset.mul_sum, trace]
    _ = _ := by ring

private lemma diffusion_eq (x : Fin d → K) (j : Fin d) :
    ∑ i, (2 * x i) * entry x i j = (2 * (1 - radius x)) * x j := by
  simp only [mul_assoc, ← Finset.mul_sum, column]

private lemma generator_eq (h : K) (hh : h * 2 = 1) (x : Fin d → K) :
    generator h x = (1 - radius x) * ((d : K) - radius x) := by
  have term (i : Fin d) :
      (2 * x i) * ito h x i = -(h * 2 * ((d : K) - 1)) * (x i * x i) := by
    dsimp only [ito]
    ring
  simp only [generator, term, ← Finset.mul_sum, quadratic_eq, hh]
  ring

private lemma distance_eq (h : K) (hh : h * 2 = 1) (x : Fin d → K) :
    2 * (radius x - 1) * generator h x +
      4 * (∑ j, (∑ i, entry x i j * x i) * (∑ i, entry x i j * x i)) =
      (2 * ((radius x - 1) * (radius x - 1))) * (3 * radius x - (d : K)) := by
  have term (j : Fin d) :
      (∑ i, entry x i j * x i) * (∑ i, entry x i j * x i) =
        (1 - radius x)^2 * (x j * x j) := by
    simp only [mul_comm (entry x _ _) (x _), column]
    ring
  simp only [generator_eq h hh, term, ← Finset.mul_sum]
  ring

private lemma contraction_eq (x : Fin d → K) (i : Fin d) :
    contraction x i = (2 * radius x - (d : K) - 1) * x i := by
  have term (j k : Fin d) :
      entry x k j * (-((if i = k then 1 else 0) * x j + (if j = k then 1 else 0) * x i)) =
      -((if i = k then entry x k j * x j else 0) +
        (if j = k then entry x k j * x i else 0)) := by
    by_cases hik : i = k <;> by_cases hjk : j = k <;> simp [hik, hjk, mul_add]
  have inner (j : Fin d) :
      (∑ k, entry x k j * (-((if i = k then 1 else 0) * x j + (if j = k then 1 else 0) * x i))) =
        -(entry x i j * x j + entry x j j * x i) := by
    simp only [term, Finset.sum_neg_distrib, Finset.sum_add_distrib]
    simp
  simp only [contraction, inner, Finset.sum_neg_distrib, Finset.sum_add_distrib,
    ← Finset.sum_mul, trace, row]
  ring

private lemma drift_eq (h : K) (hh : h * 2 = 1) (x : Fin d → K) (i : Fin d) :
    drift h x i = (1 - radius x) * x i := by
  simp only [drift, ito, contraction_eq]
  linear_combination ((1 - radius x) * x i) * hh

end SphericalHelper

open scoped BigOperators

open SphericalHelper OMA.S_mo_330651 in
theorem OMA.solution : type_of% @OMA.S_mo_330651.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro K R half d x hh
    letI := ringOf R
    have h : half * (2 : K) = 1 := by
      simpa only [asMul, asNat, asOne, Nat.cast_ofNat] using hh
    simp only [dot, itoGenNormSq, itoDrift, sigma, kdelta, asSum, asSub, asNat,
      asAdd, asMul, asNeg, asOne, asZero, Nat.cast_ofNat]
    refine ⟨diffusion_eq x, quadratic_eq x, generator_eq half h x, distance_eq half h x, ?_⟩
    intro hr
    refine ⟨?_, fun j => ?_⟩
    · simpa only [hr, sub_self, zero_mul] using generator_eq half h x
    · simpa only [hr, sub_self, mul_zero, zero_mul] using diffusion_eq x j
  · intro K R half d x hh
    letI := ringOf R
    have h : half * (2 : K) = 1 := by
      simpa only [asMul, asNat, asOne, Nat.cast_ofNat] using hh
    have tangent : ∑ i, x i * drift half x i = (1 - radius x) * radius x := by
      calc
        (∑ i, x i * drift half x i) = ∑ i, (1 - radius x) * (x i * x i) := by
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [drift_eq half h]
          ring
        _ = _ := (Finset.mul_sum _ _ _).symm
    simp only [dot, stratDrift, stratContr, itoDrift, sigma, dsigma, kdelta, asSum,
      asSub, asNat, asAdd, asMul, asNeg, asOne, asZero, Nat.cast_ofNat]
    refine ⟨contraction_eq x, drift_eq half h x, tangent, column x, ?_⟩
    intro hr
    refine ⟨?_, fun j => ?_⟩
    · simpa only [hr, sub_self, zero_mul] using tangent
    · simpa only [hr, sub_self, zero_mul] using column x j
  · intro K R d x
    letI := ringOf R
    simp only [sigma, kdelta, dot, asSum, asSub, asNat, asAdd, asMul, asOne, asZero]
    refine ⟨symmetric x, projection x, ?_, ?_, ?_⟩
    · intro i
      rw [row]
      ring
    · intro v hv i
      rw [row, hv, mul_zero, sub_zero]
    · simpa only [entry, eq_self] using trace x
  · intro K R half hh h10 e z
    letI := ringOf R
    have h : half * (2 : K) = 1 := by
      simpa only [asMul, asNat, asOne, Nat.cast_ofNat] using hh
    have he : radius e = (1 : K) := by
      simp only [radius, Fin.sum_univ_two]
      change (1 : K) * 1 + 0 * 0 = 1
      simp
    have hz : radius z = (0 : K) := by
      simp only [radius, Fin.sum_univ_two]
      change (0 : K) * 0 + 0 * 0 = 0
      simp
    have hg : generator half z = (2 : K) := by
      simpa only [hz, sub_zero, one_mul, Nat.cast_ofNat] using generator_eq half h z
    simp only [dot, itoGenNormSq, stratDrift, stratContr, itoDrift, sigma, dsigma,
      kdelta, asSum, asSub, asNat, asAdd, asMul, asNeg, asOne, asZero, Nat.cast_ofNat]
    change radius e = 1 ∧ generator half e = 0 ∧ (∀ i, drift half e i = 0) ∧
      (∑ i, entry e i i) = 1 ∧ generator half z = 2 ∧ generator half z ≠ 0
    refine ⟨he, ?_, ?_, ?_, hg, ?_⟩
    · simpa only [he, sub_self, zero_mul] using generator_eq half h e
    · intro i
      simpa only [he, sub_self, zero_mul] using drift_eq half h e i
    · rw [trace, he, Nat.cast_ofNat]
      ring
    · rw [hg]
      intro hzero
      apply h10
      change (1 : K) = 0
      rw [hzero, mul_zero] at h
      exact h.symm
