import OMAStatements.S_mo_117552
import Mathlib
namespace OMA.S_mo_117552

section
variable {K : Type*} [CommRing K]
@[simp] theorem st00 (a b : K) : steinbergSec a b 0 0 = a := rfl
@[simp] theorem st01 (a b : K) : steinbergSec a b 0 1 = -b := rfl
@[simp] theorem st02 (a b : K) : steinbergSec a b 0 2 = 1 := rfl
@[simp] theorem st10 (a b : K) : steinbergSec a b 1 0 = 1 := rfl
@[simp] theorem st11 (a b : K) : steinbergSec a b 1 1 = 0 := rfl
@[simp] theorem st12 (a b : K) : steinbergSec a b 1 2 = 0 := rfl
@[simp] theorem st20 (a b : K) : steinbergSec a b 2 0 = 0 := rfl
@[simp] theorem st21 (a b : K) : steinbergSec a b 2 1 = 1 := rfl
@[simp] theorem st22 (a b : K) : steinbergSec a b 2 2 = 0 := rfl
@[simp] theorem pp00 (q : ℕ) (a b : K) : popovMat q a b 0 0 = a := rfl
@[simp] theorem pp01 (q : ℕ) (a b : K) : popovMat q a b 0 1 = -b := rfl
@[simp] theorem pp02 (q : ℕ) (a b : K) : popovMat q a b 0 2 = 1 := rfl
@[simp] theorem pp10 (q : ℕ) (a b : K) : popovMat q a b 1 0 = 1 := rfl
@[simp] theorem pp11 (q : ℕ) (a b : K) : popovMat q a b 1 1 = a ^ q - a := rfl
@[simp] theorem pp12 (q : ℕ) (a b : K) : popovMat q a b 1 2 = 0 := rfl
@[simp] theorem pp20 (q : ℕ) (a b : K) : popovMat q a b 2 0 = 0 := rfl
@[simp] theorem pp21 (q : ℕ) (a b : K) : popovMat q a b 2 1 = 1 := rfl
@[simp] theorem pp22 (q : ℕ) (a b : K) : popovMat q a b 2 2 = 0 := rfl

theorem popov_adj (q : ℕ) (a b : K) : adjQuot (popovMat q a b) = (a ^ q, b + a * (a ^ q - a)) := by
  simp only [adjQuot, matTr, matTr2, pp00, pp01, pp02, pp10, pp11, pp12, pp20, pp21, pp22,
    Prod.mk.injEq]
  constructor <;> ring
end

theorem frob_diff {K : Type*} [Field K] (p : ℕ) (hf : ∀ x y : K, (x - y) ^ p = x ^ p - y ^ p) :
    ∀ k : ℕ, ∀ x y : K, (x - y) ^ (p ^ k) = x ^ (p ^ k) - y ^ (p ^ k) := by
  intro k
  induction k with
  | zero => intro x y; simp
  | succ k ih => intro x y; rw [pow_succ, pow_mul, ih, hf, ← pow_mul, ← pow_mul]

theorem frob_root {K : Type*} [Field K] (p : ℕ) (hr : ∀ y : K, ∃ x : K, x ^ p = y) :
    ∀ k : ℕ, ∀ y : K, ∃ x : K, x ^ (p ^ k) = y := by
  intro k
  induction k with
  | zero => intro y; exact ⟨y, by simp⟩
  | succ k ih =>
    intro y
    obtain ⟨z, hz⟩ := hr y
    obtain ⟨x, hx⟩ := ih z
    exact ⟨x, by rw [pow_succ, pow_mul, hx, hz]⟩

end OMA.S_mo_117552

open OMA.S_mo_117552 in
/-- Direct 3x3 determinant and trace computations, Cayley-Hamilton entrywise, and injectivity/surjectivity of the Popov quotient map from additivity and surjectivity of Frobenius. -/
theorem OMA.solution : type_of% @OMA.S_mo_117552.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro K _ a b
    refine ⟨?_, ?_, ?_⟩
    · simp [matDet]
    · simp only [adjQuot, matTr, matTr2, st00, st01, st02, st10, st11, st12, st20, st21, st22,
        Prod.mk.injEq]
      constructor <;> ring
    · simp [matDet, cyclicBasis, matVec, vecE3]
  · intro K _ M
    constructor
    · intro i j
      fin_cases i <;> fin_cases j <;> simp [matMul, matTr, matTr2, matDet, matId] <;> ring
    · intro hdet v
      constructor
      · simp [matDet, conjMat, cyclicBasis, matVec]; ring
      · simp only [matDet] at hdet
        funext i j
        fin_cases i <;> fin_cases j <;> simp [matMul, conjMat, matVec, matTr, matTr2] <;>
          first
          | ring1
          | linear_combination (v 0) * hdet
          | linear_combination (v 1) * hdet
          | linear_combination (v 2) * hdet
          | linear_combination (-v 0) * hdet
          | linear_combination (-v 1) * hdet
          | linear_combination (-v 2) * hdet
  · intro K _ q a b
    refine ⟨?_, popov_adj q a b, ?_⟩
    · simp [matDet]
    · simp [matDet, cyclicBasis, matVec, vecE3]
  · intro K _ p d hp hd hf hr
    have hN : p ^ d ≠ 0 := pow_ne_zero _ (by omega)
    constructor
    · rintro ⟨a, b⟩ ⟨a', b'⟩ h
      simp only [popov_adj, Prod.mk.injEq] at h
      obtain ⟨h1, h2⟩ := h
      have ha : a = a' := by
        have : (a - a') ^ (p ^ d) = 0 := by rw [frob_diff p hf, h1, sub_self]
        exact sub_eq_zero.mp (pow_eq_zero_iff hN |>.mp this)
      subst ha
      have hb : b = b' := by linear_combination h2
      rw [hb]
    · rintro ⟨u, w⟩
      obtain ⟨a, ha⟩ := frob_root p hr d u
      refine ⟨(a, w - a * (u - a)), ?_⟩
      simp only [popov_adj, ha, Prod.mk.injEq]
      constructor
      · trivial
      · ring
  · intro K _ p d hp hd hpK
    constructor
    · intro g
      have h1 : 1 % p ^ d = 1 := Nat.mod_eq_of_lt (Nat.one_lt_pow (by omega) (by omega))
      simp [compPowCoeff, h1]
    · intro a
      push_cast
      rw [hpK, zero_pow (by omega)]
      simp
