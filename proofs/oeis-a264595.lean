import OMAStatements.S_oeis_a264595
import Mathlib

/-!
# Rogers-Ramanujan identities and the generalized series G[i](q)

The two Rogers-Ramanujan identities are proved as identities of formal power series over Z,
in the form H_c = G[c+1] for c = 0, 1, where H_c = Sum_m q^(m(m+c)) / (q;q)_m. The series H_c
satisfy H_c - H_(c+1) = q^(c+1) H_(c+2) and H_c = 1 + O(q^(c+1)), so G[i] = H_(i-1) = 1 + O(q^i)
for every i >= 1.

Route: the finite Rogers-Ramanujan identities of Andrews and Schur (a finite Gaussian-polynomial
sum equals a finite alternating sum) and the finite Jacobi triple product hold over any field;
they are applied in the fraction field of Z[[q]], pulled back to Z[[q]], and the limit is taken
modulo q^(n+1) for each n, where every Gaussian polynomial [M, k] with k, M - k >= n agrees with
1/(q;q)_n. The product side is Mathlib's generating function of restricted partitions.

Ported part (the sections before namespace RRglue), NOT the work of the submitter. Source:
  https://github.com/xiangyazi24/invitation-to-qseries-lean , commit e8c905a0f6b3e7ddcb32fefeea79f7bf51ef3b10
  (An Invitation to q-Series in Lean 4, formalized by Formally Correct, formallycorrect.com)
  Copyright (c) 2026 Xiang Huang.
  Used under the Apache License, Version 2.0 (http://www.apache.org/licenses/LICENSE-2.0).
  Used from it: Basic, Chapter02, Chapter03 (finite Jacobi triple product, Gaussian binomial
  product formula) and Pending/Chapter08_FiniteRR (EFinite = DFinite for a = 0, 1).
  Changes: modules concatenated in import order, each in its own section; comments and
  declarations not needed here removed; file-level options attached to declarations. No
  mathematical change.

The namespace RRglue (limit argument, transport, assembly) is new.
-/

section

namespace QseriesFormalization
def partitionWeight : List Nat → Nat
  | [] => 0
  | n :: l => n + partitionWeight l
def triangular (n : Nat) : Nat :=
  n * (n + 1) / 2
def pentagonalNumber (k : Nat) : Nat :=
  k * (3 * k - 1) / 2
section CommRing

variable {R : Type*} [CommRing R]

def qPochhammer (q : R) : Nat → R
  | 0 => 1
  | Nat.succ n => qPochhammer q n * (1 - q ^ (Nat.succ n))

def qPoch (a q : R) : Nat → R
  | 0 => 1
  | Nat.succ n => qPoch a q n * (1 - a * q ^ n)

@[simp] theorem qPochhammer_zero (q : R) : qPochhammer q 0 = 1 := rfl

@[simp] theorem qPochhammer_succ (q : R) (n : Nat) :
    qPochhammer q (Nat.succ n) = qPochhammer q n * (1 - q ^ (Nat.succ n)) := rfl

@[simp] theorem qPoch_zero (a q : R) : qPoch a q 0 = 1 := rfl

@[simp] theorem qPoch_succ (a q : R) (n : Nat) :
    qPoch a q (Nat.succ n) = qPoch a q n * (1 - a * q ^ n) := rfl

@[simp] theorem qPoch_q_eq_qPochhammer (q : R) (n : Nat) : qPoch q q n = qPochhammer q n := by
  induction n with
  | zero =>
      rfl
  | succ n ih =>
      rw [qPoch_succ, qPochhammer_succ, ih, pow_succ]
      ring

@[simp] theorem qPochhammer_one_succ (n : Nat) :
    qPochhammer (R := R) 1 (Nat.succ n) = 0 := by
  simp [qPochhammer]
end CommRing

section CommSemiring

variable {R : Type*} [CommSemiring R]

def natSum (f : Nat → R) : Nat → R
  | 0 => f 0
  | Nat.succ n => natSum f n + f (Nat.succ n)

@[simp] theorem natSum_zero (f : Nat → R) : natSum f 0 = f 0 := rfl

@[simp] theorem natSum_succ (f : Nat → R) (n : Nat) :
    natSum f (Nat.succ n) = natSum f n + f (Nat.succ n) := rfl

def bilateralSum (f : Int → R) : Nat → R
  | 0 => f 0
  | Nat.succ n => bilateralSum f n + (f (n + 1 : Int) + f (-(n + 1 : Int)))

@[simp] theorem bilateralSum_zero (f : Int → R) : bilateralSum f 0 = f 0 := rfl

@[simp] theorem bilateralSum_succ (f : Int → R) (n : Nat) :
    bilateralSum f (Nat.succ n) =
      bilateralSum f n + (f (n + 1 : Int) + f (-(n + 1 : Int))) := rfl

theorem bilateralSum_congr {f g : Int → R} :
    ∀ n : Nat, (∀ j : Int, -(n : Int) ≤ j ∧ j ≤ (n : Int) → f j = g j) →
      bilateralSum f n = bilateralSum g n := by
  intro n
  induction n with
  | zero =>
      intro h
      exact h 0 (by omega)
  | succ n ih =>
      intro h
      rw [bilateralSum_succ, bilateralSum_succ]
      have hprev : bilateralSum f n = bilateralSum g n := by
        exact ih (by
          intro j hj
          exact h j (by omega))
      have hpos : f (n + 1 : Int) = g (n + 1 : Int) := h (n + 1 : Int) (by omega)
      have hneg : f (-(n + 1 : Int)) = g (-(n + 1 : Int)) := h (-(n + 1 : Int)) (by omega)
      rw [hprev, hpos, hneg]

def gaussianBinom (q : R) : Nat → Nat → R
  | 0, 0 => 1
  | 0, Nat.succ _ => 0
  | Nat.succ _, 0 => 1
  | Nat.succ n, Nat.succ k =>
      gaussianBinom q n (Nat.succ k) + q ^ (n - k) * gaussianBinom q n k

@[simp] theorem gaussianBinom_zero_right (q : R) (n : Nat) : gaussianBinom q n 0 = 1 := by
  cases n <;> rfl
end CommSemiring

end QseriesFormalization

end

section

namespace QseriesFormalization
namespace PartII
namespace Ch08

section Field

variable {R : Type*} [Field R]

noncomputable def D_partialSum (q : R) (a : Nat) (N : Nat) : R :=
  natSum (fun n => q ^ (n * n + a * n) / qPochhammer q n) N
noncomputable def D_trunc (q : R) (a : Nat) (N : Nat) : R :=
  D_partialSum q a N
end Field

end Ch08
end PartII
end QseriesFormalization

end

section

namespace QseriesFormalization
namespace PartI
namespace Ch02

section Field

variable {R : Type*} [Field R]

def jacobiProductTrunc (q z : R) : Nat → R
  | 0 => 1
  | Nat.succ n =>
      jacobiProductTrunc q z n *
        (1 - q ^ (Nat.succ n)) *
        (1 + z * q ^ n) *
        (1 + (q ^ (Nat.succ n)) / z)

@[simp] theorem jacobiProductTrunc_zero (q z : R) : jacobiProductTrunc q z 0 = 1 := rfl

@[simp] theorem jacobiProductTrunc_succ (q z : R) (n : Nat) :
    jacobiProductTrunc q z (Nat.succ n) =
      jacobiProductTrunc q z n *
        (1 - q ^ (Nat.succ n)) *
        (1 + z * q ^ n) *
        (1 + (q ^ (Nat.succ n)) / z) := rfl

def jacobiSeriesTrunc (q z : R) : Nat → R
  | 0 => 1
  | Nat.succ n =>
      jacobiSeriesTrunc q z n +
        z ^ (Nat.succ n) * q ^ (triangular (Nat.succ n)) +
        (Inv.inv z) ^ (Nat.succ n) * q ^ (triangular (Nat.succ n))

@[simp] theorem jacobiSeriesTrunc_zero (q z : R) : jacobiSeriesTrunc q z 0 = 1 := rfl

@[simp] theorem jacobiSeriesTrunc_succ (q z : R) (n : Nat) :
    jacobiSeriesTrunc q z (Nat.succ n) =
      jacobiSeriesTrunc q z n +
        z ^ (Nat.succ n) * q ^ (triangular (Nat.succ n)) +
        (Inv.inv z) ^ (Nat.succ n) * q ^ (triangular (Nat.succ n)) := rfl
end Field

section InfiniteForms

open Filter
open scoped Topology

noncomputable def jacobiInfiniteProduct (q z : ℂ) : ℂ :=
  ∏' n : ℕ+, (1 - q ^ (2 * n.val)) *
    (1 + z * q ^ (2 * n.val - 1)) *
    (1 + z⁻¹ * q ^ (2 * n.val - 1))

def jacobiProductEvenFactor (q : ℂ) (n : ℕ) : ℂ :=
  1 - q ^ (2 * (n + 1))

def jacobiProductOddFactor (q c : ℂ) (n : ℕ) : ℂ :=
  1 + c * q ^ (2 * (n + 1) - 1)

noncomputable def jacobiProductNatFactor (q z : ℂ) (n : ℕ) : ℂ :=
  jacobiProductEvenFactor q n * jacobiProductOddFactor q z n *
    jacobiProductOddFactor q z⁻¹ n

noncomputable def jacobiProductPartial (q z : ℂ) (N : ℕ) : ℂ :=
  ∏ n ∈ Finset.range N, jacobiProductNatFactor q z n
noncomputable def jacobiInfiniteSeries (q z : ℂ) : ℂ :=
  ∑' n : ℤ, z ^ n * q ^ (n ^ 2)

noncomputable def jacobiSeriesSymmetricPartial (q z : ℂ) (N : ℕ) : ℂ :=
  ∑ n ∈ Finset.Icc (-(N : ℤ)) (N : ℤ), z ^ n * q ^ (n ^ 2)

noncomputable def jacobiSeriesSymmetricPairTerm (q z : ℂ) (n : ℕ) : ℂ :=
  z ^ (-(((n + 1 : ℕ) : ℤ))) * q ^ ((-(((n + 1 : ℕ) : ℤ))) ^ 2) +
    z ^ (((n + 1 : ℕ) : ℤ)) * q ^ ((((n + 1 : ℕ) : ℤ)) ^ 2)
noncomputable def jacobiSeriesSymmetricPairPartial (q z : ℂ) (N : ℕ) : ℂ :=
  ∑ n ∈ Finset.range N, jacobiSeriesSymmetricPairTerm q z n
end InfiniteForms

end Ch02
end PartI
end QseriesFormalization

end

section

namespace QseriesFormalization
namespace PartI
namespace Ch03

section CommRing

variable {R : Type*} [CommRing R]
end CommRing

section CommSemiring

variable {R : Type*} [CommSemiring R]

def qBinomialLHS (q x : R) : Nat → R
  | 0 => 1
  | Nat.succ n => qBinomialLHS q x n * (1 + x * q ^ n)

def qBinomialTerm (q x : R) (n k : Nat) : R :=
  gaussianBinom q n k * q ^ (k * (k - 1) / 2) * x ^ k

def qBinomialRHS (q x : R) (n : Nat) : R :=
  natSum (fun k => qBinomialTerm q x n k) n

@[simp] theorem qBinomialLHS_zero (q x : R) : qBinomialLHS q x 0 = 1 := rfl

@[simp] theorem qBinomialRHS_zero (q x : R) : qBinomialRHS q x 0 = 1 := by
  simp [qBinomialRHS, qBinomialTerm]
lemma natSum_congr_le {f g : Nat → R} :
    ∀ n, (∀ k, k ≤ n → f k = g k) → natSum f n = natSum g n
  | 0, h => by simp [h 0 (by omega)]
  | Nat.succ n, h => by
      rw [natSum_succ, natSum_succ]
      rw [natSum_congr_le n (fun k hk => h k (by omega))]
      rw [h (Nat.succ n) (by omega)]

lemma natSum_add (f g : Nat → R) :
    ∀ n, natSum (fun k => f k + g k) n = natSum f n + natSum g n
  | 0 => by simp
  | Nat.succ n => by
      rw [natSum_succ, natSum_succ, natSum_succ, natSum_add f g n]
      ring

lemma natSum_mul_right (f : Nat → R) (a : R) :
    ∀ n, natSum (fun k => f k * a) n = natSum f n * a
  | 0 => by simp
  | Nat.succ n => by
      rw [natSum_succ, natSum_succ, natSum_mul_right f a n]
      ring

lemma natSum_mul_left (a : R) (f : Nat → R) :
    ∀ n, natSum (fun k => a * f k) n = a * natSum f n
  | 0 => by simp
  | Nat.succ n => by
      rw [natSum_succ, natSum_succ, natSum_mul_left a f n]
      ring

lemma natSum_succ_shift (f : Nat → R) :
    ∀ n, natSum f (Nat.succ n) = f 0 + natSum (fun k => f (Nat.succ k)) n
  | 0 => by simp
  | Nat.succ n => by
      rw [natSum_succ, natSum_succ_shift f n, natSum_succ]
      ring

@[simp] lemma gaussianBinom_eq_zero_of_lt (q : R) :
    ∀ {n k : Nat}, n < k → gaussianBinom q n k = 0
  | 0, 0, h => by omega
  | 0, Nat.succ k, _ => by rfl
  | Nat.succ n, 0, h => by omega
  | Nat.succ n, Nat.succ k, h => by
      simp [gaussianBinom, gaussianBinom_eq_zero_of_lt q (n := n) (k := Nat.succ k) (by omega),
        gaussianBinom_eq_zero_of_lt q (n := n) (k := k) (by omega)]

@[simp] lemma gaussianBinom_self (q : R) :
    ∀ n : Nat, gaussianBinom q n n = 1
  | 0 => by simp
  | Nat.succ n => by
      simp [gaussianBinom, gaussianBinom_self q n]

lemma gaussianBinom_pascal_alt (q : R) :
    ∀ (n k : Nat), k ≤ n →
      gaussianBinom q (Nat.succ n) (Nat.succ k) =
        q ^ Nat.succ k * gaussianBinom q n (Nat.succ k) +
        gaussianBinom q n k
  | 0, 0, _ => by simp [gaussianBinom]
  | 0, Nat.succ k, hk => by omega
  | Nat.succ n, k, hk => by
      rcases Nat.eq_or_lt_of_le hk with rfl | hklt
      · simp [gaussianBinom]
      · have hkn : k ≤ n := by omega
        cases k with
        | zero =>
            calc
              gaussianBinom q (Nat.succ (Nat.succ n)) 1 =
                  gaussianBinom q (Nat.succ n) 1 + q ^ Nat.succ n := by
                simp [gaussianBinom]
              _ = (q * gaussianBinom q n 1 + 1) + q ^ Nat.succ n := by
                rw [gaussianBinom_pascal_alt q n 0 (by omega)]
                simp
              _ = q * (gaussianBinom q n 1 + q ^ n) + 1 := by
                rw [pow_succ]
                ring
              _ = q ^ 1 * gaussianBinom q (Nat.succ n) 1 +
                  gaussianBinom q (Nat.succ n) 0 := by
                simp [gaussianBinom]
        | succ j =>
            have hjn : j ≤ n := by omega
            have hsjn : Nat.succ j ≤ n := by omega
            have hpow_left :
                q ^ (n - j) * q ^ Nat.succ j = q ^ Nat.succ n := by
              rw [← pow_add]
              congr 1
              omega
            have hpow_right :
                q ^ Nat.succ (Nat.succ j) * q ^ (n - Nat.succ j) =
                  q ^ Nat.succ n := by
              rw [mul_comm, ← pow_add]
              congr 1
              omega
            calc
              gaussianBinom q (Nat.succ (Nat.succ n)) (Nat.succ (Nat.succ j)) =
                  gaussianBinom q (Nat.succ n) (Nat.succ (Nat.succ j)) +
                    q ^ (n - j) * gaussianBinom q (Nat.succ n) (Nat.succ j) := by
                simp [gaussianBinom, Nat.succ_sub_succ_eq_sub]
              _ =
                  (q ^ Nat.succ (Nat.succ j) *
                      gaussianBinom q n (Nat.succ (Nat.succ j)) +
                    gaussianBinom q n (Nat.succ j)) +
                    q ^ (n - j) *
                      (q ^ Nat.succ j * gaussianBinom q n (Nat.succ j) +
                        gaussianBinom q n j) := by
                rw [gaussianBinom_pascal_alt q n (Nat.succ j) hsjn]
                rw [gaussianBinom_pascal_alt q n j hjn]
              _ =
                  q ^ Nat.succ (Nat.succ j) *
                    (gaussianBinom q n (Nat.succ (Nat.succ j)) +
                      q ^ (n - Nat.succ j) * gaussianBinom q n (Nat.succ j)) +
                    (gaussianBinom q n (Nat.succ j) +
                  q ^ (n - j) * gaussianBinom q n j) := by
                repeat rw [mul_add]
                repeat rw [← mul_assoc]
                rw [hpow_left, hpow_right]
                ring
              _ =
                  q ^ Nat.succ (Nat.succ j) *
                      gaussianBinom q (Nat.succ n) (Nat.succ (Nat.succ j)) +
                    gaussianBinom q (Nat.succ n) (Nat.succ j) := by
                simp [gaussianBinom]

lemma qBinomialTerm_zero (q x : R) (n : Nat) :
    qBinomialTerm q x n 0 = 1 := by
  simp [qBinomialTerm]

lemma qBinomialTerm_succ_row_succ (q x : R) (n k : Nat) :
    qBinomialTerm q x (Nat.succ n) (Nat.succ k) =
      gaussianBinom q n (Nat.succ k) * q ^ ((Nat.succ k) * k / 2) * x ^ Nat.succ k +
        (q ^ (n - k) * gaussianBinom q n k) * q ^ ((Nat.succ k) * k / 2) *
          x ^ Nat.succ k := by
  simp [qBinomialTerm, gaussianBinom, Nat.succ_eq_add_one]
  ring

lemma qBinomialTerm_succ_eq_shift_part (q x : R) (n k : Nat) :
    gaussianBinom q n (Nat.succ k) * q ^ ((Nat.succ k) * k / 2) * x ^ Nat.succ k =
      qBinomialTerm q x n (Nat.succ k) := by
  simp [qBinomialTerm]

lemma qBinomialTerm_mul_part (q x : R) (n k : Nat) (hk : k ≤ n) :
    (q ^ (n - k) * gaussianBinom q n k) * q ^ ((Nat.succ k) * k / 2) * x ^ Nat.succ k =
      qBinomialTerm q x n k * (x * q ^ n) := by
  have htri : (Nat.succ k) * k / 2 = k * (k - 1) / 2 + k := by
    simpa [Nat.succ_eq_add_one] using Nat.triangle_succ k
  simp [qBinomialTerm, pow_succ, htri]
  rw [pow_add]
  have hn : n - k + k = n := Nat.sub_add_cancel hk
  calc
    q ^ (n - k) * gaussianBinom q n k * (q ^ (k * (k - 1) / 2) * q ^ k) *
          (x ^ k * x) =
        gaussianBinom q n k * q ^ (k * (k - 1) / 2) * x ^ k *
          (x * (q ^ (n - k) * q ^ k)) := by
      ring
    _ = gaussianBinom q n k * q ^ (k * (k - 1) / 2) * x ^ k * (x * q ^ n) := by
      rw [← pow_add, hn]

lemma qBinomialRHS_eq_one_add_shift (q x : R) :
    ∀ n : Nat,
      qBinomialRHS q x n =
        1 + natSum (fun k => qBinomialTerm q x n (Nat.succ k)) n
  | 0 => by
      simp [qBinomialRHS, qBinomialTerm]
  | Nat.succ n => by
      rw [qBinomialRHS, natSum_succ_shift]
      simp [qBinomialTerm]

lemma qBinomialRHS_succ_eq_one_add_shift (q x : R) (n : Nat) :
    qBinomialRHS q x (Nat.succ n) =
      1 + natSum (fun k => qBinomialTerm q x (Nat.succ n) (Nat.succ k)) n := by
  rw [qBinomialRHS, natSum_succ_shift]
  simp [qBinomialTerm_zero]

lemma natSum_shift_qBinomialTerm_eq_tail (q x : R) (n : Nat) :
    natSum (fun k => qBinomialTerm q x n (Nat.succ k)) n =
      natSum (fun k =>
        gaussianBinom q n (Nat.succ k) * q ^ ((Nat.succ k) * k / 2) * x ^ Nat.succ k) n := by
  exact natSum_congr_le n (fun k _ => by rw [qBinomialTerm_succ_eq_shift_part])

lemma qBinomialRHS_succ (q x : R) (n : Nat) :
    qBinomialRHS q x (Nat.succ n) = qBinomialRHS q x n * (1 + x * q ^ n) := by
  rw [qBinomialRHS_succ_eq_one_add_shift q x n]
  rw [natSum_congr_le n (fun k _ => qBinomialTerm_succ_row_succ q x n k)]
  rw [natSum_add]
  rw [← natSum_shift_qBinomialTerm_eq_tail q x n]
  rw [natSum_congr_le n (fun k hk => qBinomialTerm_mul_part q x n k hk)]
  rw [natSum_mul_right]
  change
    1 + (natSum (fun k => qBinomialTerm q x n (Nat.succ k)) n +
      qBinomialRHS q x n * (x * q ^ n)) =
        qBinomialRHS q x n * (1 + x * q ^ n)
  rw [qBinomialRHS_eq_one_add_shift q x n]
  ring

theorem finiteQBinomialTheorem (q x : R) (n : Nat) :
    qBinomialLHS q x n = qBinomialRHS q x n := by
  induction n with
  | zero =>
      simp
  | succ n ih =>
      rw [qBinomialLHS, qBinomialRHS_succ, ih]

end CommSemiring

section CommRing

variable {R : Type*} [CommRing R]

lemma qPochhammer_eq_pred_mul (q : R) {n : Nat} (hn : 0 < n) :
    qPochhammer q n = qPochhammer q (n - 1) * (1 - q ^ n) := by
  cases n with
  | zero => omega
  | succ n =>
      simp

theorem gaussianBinom_mul_qPochhammer_eq (q : R) :
    ∀ n m, m ≤ n →
      gaussianBinom q n m * qPochhammer q m * qPochhammer q (n - m) =
        qPochhammer q n
  | 0, m, hm => by
      have : m = 0 := by omega
      subst m
      simp
  | Nat.succ n, 0, _ => by
      simp
  | Nat.succ n, Nat.succ k, hkm => by
      rcases Nat.eq_or_lt_of_le (Nat.le_of_succ_le_succ hkm) with hk_eq | hk_lt
      · subst k
        simp [gaussianBinom_self]
      · have hskn : Nat.succ k ≤ n := by omega
        have hkn : k ≤ n := by omega
        have hleft := gaussianBinom_mul_qPochhammer_eq q n (Nat.succ k) hskn
        have hright := gaussianBinom_mul_qPochhammer_eq q n k hkn
        have hsub_succ : Nat.succ n - Nat.succ k = n - k := by omega
        have hsub_pred : n - Nat.succ k = n - k - 1 := by omega
        have hpoch_tail :
            qPochhammer q (n - k) =
              qPochhammer q (n - Nat.succ k) * (1 - q ^ (n - k)) := by
          rw [qPochhammer_eq_pred_mul q (n := n - k) (by omega)]
          rw [hsub_pred]
        have hpow :
            q ^ (n - k) * q ^ Nat.succ k = q ^ Nat.succ n := by
          rw [← pow_add]
          congr 1
          omega
        simp only [gaussianBinom, hsub_succ, qPochhammer_succ]
        rw [hpoch_tail]
        calc
          (gaussianBinom q n (Nat.succ k) + q ^ (n - k) * gaussianBinom q n k) *
                (qPochhammer q k * (1 - q ^ Nat.succ k)) *
                (qPochhammer q (n - Nat.succ k) * (1 - q ^ (n - k))) =
              (gaussianBinom q n (Nat.succ k) * qPochhammer q (Nat.succ k) *
                    qPochhammer q (n - Nat.succ k)) * (1 - q ^ (n - k)) +
                q ^ (n - k) *
                  (gaussianBinom q n k * qPochhammer q k * qPochhammer q (n - k)) *
                  (1 - q ^ Nat.succ k) := by
            rw [qPochhammer_succ, hpoch_tail]
            ring
          _ = qPochhammer q n * (1 - q ^ (n - k)) +
                q ^ (n - k) * qPochhammer q n * (1 - q ^ Nat.succ k) := by
            rw [hleft, hright]
          _ = qPochhammer q n * (1 - q ^ Nat.succ n) := by
            calc
              qPochhammer q n * (1 - q ^ (n - k)) +
                    q ^ (n - k) * qPochhammer q n * (1 - q ^ Nat.succ k) =
                  qPochhammer q n * (1 - q ^ (n - k) * q ^ Nat.succ k) := by
                ring
              _ = qPochhammer q n * (1 - q ^ Nat.succ n) := by
                rw [hpow]
          _ = qPochhammer q (Nat.succ n) := by
            rw [qPochhammer_succ]

theorem qPoch_add (q a : R) (m n : Nat) :
    qPoch a q (m + n) = qPoch a q m * qPoch (a * q ^ m) q n := by
  induction n with
  | zero =>
      simp
  | succ n ih =>
      rw [Nat.add_succ, qPoch_succ, ih, qPoch_succ]
      rw [pow_add]
      ring

theorem qPoch_split (q a : R) (n k : Nat) (hk : k ≤ n) :
    qPoch a q n = qPoch a q k * qPoch (a * q ^ k) q (n - k) := by
  have hsum : k + (n - k) = n := by omega
  simpa [hsum] using qPoch_add q a k (n - k)

lemma qBinomialLHS_neg_eq_qPoch (q z : R) :
    ∀ n : Nat, qBinomialLHS q (-z) n = qPoch z q n
  | 0 => by
      simp [qBinomialLHS]
  | Nat.succ n => by
      rw [qBinomialLHS, qPoch_succ, qBinomialLHS_neg_eq_qPoch q z n]
      ring

theorem qBinomialTheorem_chanForm (q z : R) (n : Nat) :
    qPoch z q n =
      natSum (fun k => gaussianBinom q n k * q ^ (k * (k - 1) / 2) * (-1 : R) ^ k * z ^ k) n := by
  have h := finiteQBinomialTheorem q (-z) n
  rw [qBinomialLHS_neg_eq_qPoch q z n] at h
  calc
    qPoch z q n = qBinomialRHS q (-z) n := h
    _ = natSum
        (fun k => gaussianBinom q n k * q ^ (k * (k - 1) / 2) * (-1 : R) ^ k * z ^ k) n := by
      unfold qBinomialRHS qBinomialTerm
      exact natSum_congr_le n (fun k _ => by
        rw [show (-z) ^ k = (-1 : R) ^ k * z ^ k by
          rw [show -z = (-1 : R) * z by ring]
          rw [mul_pow]]
        ring)

end CommRing

section ComplexLimits

open Filter
open scoped Topology

noncomputable def gaussianWeightedPairTerm (q z : ℂ) (N r : ℕ) : ℂ :=
  gaussianBinom (q ^ 2) (2 * N) (N - (r + 1)) *
      z ^ (-(((r + 1 : ℕ) : ℤ))) * q ^ ((-(((r + 1 : ℕ) : ℤ))) ^ 2) +
    gaussianBinom (q ^ 2) (2 * N) (N + (r + 1)) *
      z ^ (((r + 1 : ℕ) : ℤ)) * q ^ ((((r + 1 : ℕ) : ℤ)) ^ 2)

noncomputable def gaussianWeightedPairPartial (q z : ℂ) (N M : ℕ) : ℂ :=
  ∑ r ∈ Finset.range M, gaussianWeightedPairTerm q z N r
end ComplexLimits

section FiniteJTP

open Filter
open scoped Topology

variable {R : Type*} [Field R]

def finiteJTPSummand (q z : R) (n k : Nat) : R :=
  let l : Int := (k : Int) - (n : Int)
  gaussianBinom q (2 * n) k *
    q ^ ((l * (l - 1) / 2).toNat) *
    (-z) ^ l

def finiteJTPRHS (q z : R) (n : Nat) : R :=
  natSum (fun k => finiteJTPSummand q z n k) (2 * n)

lemma triangular_succ_add (n : Nat) :
    triangular (Nat.succ n) = triangular n + Nat.succ n := by
  simpa [triangular, Nat.succ_eq_add_one, Nat.mul_comm, Nat.mul_left_comm,
    Nat.mul_assoc] using Nat.triangle_succ (Nat.succ n)

lemma qPoch_succ_front (a q : R) (n : Nat) :
    qPoch a q (Nat.succ n) = (1 - a) * qPoch (a * q) q n := by
  have h := qPoch_add q a 1 n
  simpa [qPoch, Nat.one_add, pow_one, mul_comm, mul_left_comm, mul_assoc] using h

lemma one_sub_div_qpow_succ (q z : R) (hz : z ≠ 0) (hq : q ≠ 0) (n : Nat) :
    1 - z / q ^ Nat.succ n =
      (-z) * (q ^ Nat.succ n)⁻¹ * (1 - z⁻¹ * q ^ Nat.succ n) := by
  have hqpow : q ^ Nat.succ n ≠ 0 := pow_ne_zero _ hq
  field_simp [hz, hqpow]
  ring

lemma qPoch_substitute_div_qpow (q z : R) (hz : z ≠ 0) (hq : q ≠ 0) :
    ∀ n : Nat,
      qPoch (z / q ^ n) q n =
        (-z) ^ n * (q ^ triangular n)⁻¹ * qPoch (z⁻¹ * q) q n
  | 0 => by
      simp [triangular]
  | Nat.succ n => by
      have hqpow : q ^ n ≠ 0 := pow_ne_zero _ hq
      have hqpow_succ : q ^ Nat.succ n ≠ 0 := pow_ne_zero _ hq
      calc
        qPoch (z / q ^ Nat.succ n) q (Nat.succ n)
            = (1 - z / q ^ Nat.succ n) *
                qPoch ((z / q ^ Nat.succ n) * q) q n := by
              rw [qPoch_succ_front]
        _ = (1 - z / q ^ Nat.succ n) * qPoch (z / q ^ n) q n := by
              have harg : (z / q ^ Nat.succ n) * q = z / q ^ n := by
                rw [pow_succ]
                field_simp [hq, hqpow]
              rw [harg]
        _ = ((-z) * (q ^ Nat.succ n)⁻¹ * (1 - z⁻¹ * q ^ Nat.succ n)) *
              qPoch (z / q ^ n) q n := by
              rw [one_sub_div_qpow_succ q z hz hq n]
        _ = ((-z) * (q ^ Nat.succ n)⁻¹ * (1 - z⁻¹ * q ^ Nat.succ n)) *
              ((-z) ^ n * (q ^ triangular n)⁻¹ * qPoch (z⁻¹ * q) q n) := by
              rw [qPoch_substitute_div_qpow q z hz hq n]
        _ = (-z) ^ Nat.succ n * (q ^ triangular (Nat.succ n))⁻¹ *
              qPoch (z⁻¹ * q) q (Nat.succ n) := by
              rw [qPoch_succ, triangular_succ_add]
              rw [pow_add]
              field_simp [hz, hq, hqpow, hqpow_succ]
              rw [pow_succ (-z) n, pow_succ q n]
              ring_nf

lemma qPoch_substitute_div_qpow_two_mul (q z : R) (hz : z ≠ 0) (hq : q ≠ 0)
    (n : Nat) :
    qPoch (z / q ^ n) q (2 * n) =
      (-z) ^ n * (q ^ triangular n)⁻¹ *
        (qPoch (z⁻¹ * q) q n * qPoch z q n) := by
  have hsplit := qPoch_split q (z / q ^ n) (2 * n) n (by omega)
  have hqpow : q ^ n ≠ 0 := pow_ne_zero _ hq
  have harg : (z / q ^ n) * q ^ n = z := by
    field_simp [hqpow]
  calc
    qPoch (z / q ^ n) q (2 * n)
        = qPoch (z / q ^ n) q n * qPoch ((z / q ^ n) * q ^ n) q (2 * n - n) := hsplit
    _ = qPoch (z / q ^ n) q n * qPoch z q n := by
          rw [harg]
          congr 1
          congr 1
          omega
    _ = (-z) ^ n * (q ^ triangular n)⁻¹ *
          (qPoch (z⁻¹ * q) q n * qPoch z q n) := by
          rw [qPoch_substitute_div_qpow q z hz hq n]
          ring

theorem qPoch_reflection_two_mul_shifted (q z : R) (hq : q ≠ 0) (hz : z ≠ 0)
    (n : Nat) :
    qPoch (z / q ^ n) q (2 * n) * q ^ triangular n =
      (-z) ^ n * qPoch (z⁻¹ * q) q n * qPoch z q n := by
  have hqtri : q ^ triangular n ≠ 0 := pow_ne_zero _ hq
  rw [qPoch_substitute_div_qpow_two_mul q z hz hq n]
  field_simp [hqtri]

private lemma neg_z_zpow_shift (z : R) (hz : z ≠ 0) (n k : Nat) :
    (-z) ^ (n : Nat) * (-z) ^ ((k : Int) - (n : Int)) = (-z) ^ (k : Nat) := by
  have hnz : (-z : R) ≠ 0 := neg_ne_zero.mpr hz
  rw [← zpow_natCast (-z) n, ← zpow_natCast (-z) k, ← zpow_add₀ hnz]
  congr 1
  ring

private lemma int_l_mul_l_sub_one_div_two_nonneg (l : Int) : 0 ≤ l * (l - 1) / 2 := by
  apply Int.ediv_nonneg _ (by omega)
  nlinarith [sq_nonneg (2 * l - 1)]

private lemma int_two_dvd_mul_pred (l : Int) : (2 : Int) ∣ l * (l - 1) := by
  rcases Int.even_or_odd l with ⟨m, hm⟩ | ⟨m, hm⟩
  · exact ⟨m * (l - 1), by rw [hm]; ring⟩
  · exact ⟨l * m, by rw [hm]; ring⟩

private lemma finiteJTP_exponent_shift (n k : Nat) :
    ((((k : Int) - (n : Int)) * (((k : Int) - (n : Int)) - 1) / 2).toNat) + n * k =
      k * (k - 1) / 2 + triangular n := by
  set l : Int := (k : Int) - (n : Int)
  have hl_nn : 0 ≤ l * (l - 1) / 2 := int_l_mul_l_sub_one_div_two_nonneg l
  apply Nat.cast_injective (R := Rat)
  have hE_cast :
      (((((l * (l - 1) / 2 : Int).toNat) : Nat) : Rat) =
        (l : Rat) * ((l : Rat) - 1) / 2) := by
    have hto_int : (((l * (l - 1) / 2 : Int).toNat : Int) = l * (l - 1) / 2) :=
      Int.toNat_of_nonneg hl_nn
    have hto_rat :
        (((((l * (l - 1) / 2 : Int).toNat) : Nat) : Rat) =
          ((l * (l - 1) / 2 : Int) : Rat)) := by
      exact_mod_cast hto_int
    rw [hto_rat]
    rw [Int.cast_div (int_two_dvd_mul_pred l)
      (by norm_num : ((2 : Int) : Rat) ≠ 0)]
    push_cast
    ring
  have hk_cast :
      (((k * (k - 1) / 2 : Nat) : Rat) =
        (k : Rat) * ((k : Rat) - 1) / 2) := by
    rw [← Nat.choose_two_right k]
    rw [Nat.cast_choose_two Rat k]
  have htri_cast :
      ((triangular n : Nat) : Rat) = (n : Rat) * ((n : Rat) + 1) / 2 := by
    rw [show triangular n = Nat.choose (n + 1) 2 by
      rw [Nat.choose_two_right]
      simp [triangular, Nat.mul_comm]]
    rw [Nat.cast_choose_two Rat (n + 1)]
    push_cast
    ring
  simp only [Nat.cast_add, Nat.cast_mul]
  rw [hE_cast, hk_cast, htri_cast]
  subst l
  push_cast
  ring

private lemma summand_shift (q z : R) (hz : z ≠ 0) (hq : q ≠ 0) (n k : Nat) :
    (-z) ^ n * finiteJTPSummand q z n k =
      gaussianBinom q (2 * n) k * q ^ (k * (k - 1) / 2) * (-1) ^ k *
        (z / q ^ n) ^ k * q ^ (triangular n) := by
  simp only [finiteJTPSummand]
  set l : Int := (k : Int) - (n : Int)
  have hqn : q ^ n ≠ 0 := pow_ne_zero _ hq
  have hqnk : q ^ (n * k) ≠ 0 := pow_ne_zero _ hq
  have hqtri : q ^ (triangular n) ≠ 0 := pow_ne_zero _ hq

  have hzpow : (-z) ^ n * (-z) ^ l = (-z) ^ k := neg_z_zpow_shift z hz n k

  have hneg_z_k : (-z : R) ^ k = (-1 : R) ^ k * z ^ k := by
    rw [show (-z : R) = (-1 : R) * z from by ring, mul_pow]

  have hdiv_k : (z / q ^ n) ^ k = z ^ k / q ^ (n * k) := by
    rw [div_pow, ← pow_mul]

  have hexp := finiteJTP_exponent_shift n k

  rw [hdiv_k]
  field_simp [hqn, hqnk, hqtri]
  calc
    (-z) ^ n * gaussianBinom q (2 * n) k * q ^ (l * (l - 1) / 2).toNat *
          (-z) ^ l * q ^ (n * k)
        = gaussianBinom q (2 * n) k * ((-1 : R) ^ k * z ^ k) *
            (q ^ (l * (l - 1) / 2).toNat * q ^ (n * k)) := by
          rw [show (-z) ^ n * gaussianBinom q (2 * n) k *
              q ^ (l * (l - 1) / 2).toNat * (-z) ^ l * q ^ (n * k) =
              gaussianBinom q (2 * n) k * q ^ (l * (l - 1) / 2).toNat *
                ((-z) ^ n * (-z) ^ l) * q ^ (n * k) by ring]
          rw [hzpow, hneg_z_k]
          ring
    _ = gaussianBinom q (2 * n) k * ((-1 : R) ^ k * z ^ k) *
            q ^ ((l * (l - 1) / 2).toNat + n * k) := by
          rw [pow_add]
    _ = gaussianBinom q (2 * n) k * ((-1 : R) ^ k * z ^ k) *
            q ^ (k * (k - 1) / 2 + triangular n) := by
          rw [show (l * (l - 1) / 2).toNat + n * k =
            k * (k - 1) / 2 + triangular n from by simpa [l] using hexp]
    _ = gaussianBinom q (2 * n) k * q ^ (k * (k - 1) / 2) *
          (-1 : R) ^ k * z ^ k * q ^ triangular n := by
          rw [pow_add]
          ring

private lemma finiteJTPRHS_mul_neg_z_pow (q z : R) (hz : z ≠ 0) (hq : q ≠ 0) (n : Nat) :
    (-z) ^ n * finiteJTPRHS q z n =
      qPoch (z / q ^ n) q (2 * n) * q ^ (triangular n) := by
  rw [qBinomialTheorem_chanForm q (z / q ^ n) (2 * n)]
  simp only [finiteJTPRHS]

  rw [← natSum_mul_left ((-z) ^ n)
    (fun k => finiteJTPSummand q z n k) (2 * n)]
  rw [← natSum_mul_right
    (fun k => gaussianBinom q (2 * n) k * q ^ (k * (k - 1) / 2) *
      (-1) ^ k * (z / q ^ n) ^ k) (q ^ triangular n) (2 * n)]
  exact natSum_congr_le (2 * n) fun k _ => summand_shift q z hz hq n k

theorem finite_jacobi_triple_product (q z : R) (hz : z ≠ 0) (hq : q ≠ 0) (n : Nat) :
    qPoch z q n * qPoch (z⁻¹ * q) q n = finiteJTPRHS q z n := by
  have hnz : (-z) ^ n ≠ 0 := pow_ne_zero _ (neg_ne_zero.mpr hz)
  have hrefl := qPoch_reflection_two_mul_shifted q z hq hz n
  have hsum := finiteJTPRHS_mul_neg_z_pow q z hz hq n

  have h : (-z) ^ n * finiteJTPRHS q z n =
      (-z) ^ n * (qPoch z q n * qPoch (z⁻¹ * q) q n) := by
    rw [hsum, hrefl]; ring
  exact (mul_left_cancel₀ hnz h).symm

end FiniteJTP

end Ch03

namespace Ch02

end Ch02

end PartI
end QseriesFormalization

end

section

namespace QseriesFormalization
namespace PartII
namespace Ch08

section Field

variable {R : Type*} [Field R]

noncomputable def EFinite (q : R) (a N : Nat) : R :=
  ∑ j ∈ Finset.range (N + 1), q ^ (j ^ 2 + a * j) * gaussianBinom q (N - j) j

@[simp] theorem EFinite_zero (q : R) (a : Nat) :
    EFinite q a 0 = 1 := by
  simp [EFinite]

@[simp] theorem EFinite_one (q : R) (a : Nat) :
    EFinite q a 1 = 1 := by
  simp [EFinite, Finset.sum_range_succ, gaussianBinom]

private theorem EFinite_termB_eq (q : R) (a N j : Nat) :
    q ^ ((j + 1) ^ 2 + a * (j + 1) + ((N - j) - j)) *
        gaussianBinom q (N - j) j =
      q ^ (N + a + 1) *
        (q ^ (j ^ 2 + a * j) * gaussianBinom q (N - j) j) := by
  by_cases h2j : 2 * j ≤ N
  · have hsub : (N - j) - j = N - 2 * j := by omega
    have hexp :
        (j + 1) ^ 2 + a * (j + 1) + ((N - j) - j) =
          (N + a + 1) + (j ^ 2 + a * j) := by
      rw [hsub]
      ring_nf
      omega
    rw [hexp, pow_add]
    ring
  · have hlt : N - j < j := by omega
    rw [PartI.Ch03.gaussianBinom_eq_zero_of_lt q hlt]
    ring

private theorem EFinite_pascal_term (q : R) (a N j : Nat) (hj : j ≤ N) :
    q ^ ((j + 1) ^ 2 + a * (j + 1)) *
        gaussianBinom q (N + 1 - j) (j + 1) =
      q ^ ((j + 1) ^ 2 + a * (j + 1)) *
          gaussianBinom q (N - j) (j + 1) +
        q ^ (N + a + 1) *
          (q ^ (j ^ 2 + a * j) * gaussianBinom q (N - j) j) := by
  have hN :
      N + 1 - j = (N - j) + 1 := by omega
  rw [hN]
  show q ^ ((j + 1) ^ 2 + a * (j + 1)) *
        (gaussianBinom q (N - j) (j + 1) +
          q ^ ((N - j) - j) * gaussianBinom q (N - j) j) = _
  rw [mul_add]
  congr 1
  rw [← mul_assoc, ← pow_add]
  exact EFinite_termB_eq q a N j

theorem EFinite_recurrence (q : R) (a N : Nat) :
    EFinite q a (N + 2) =
      EFinite q a (N + 1) + q ^ (N + a + 1) * EFinite q a N := by
  rw [EFinite, Finset.sum_range_succ']
  simp only [Nat.sub_zero, gaussianBinom_zero_right]
  rw [Finset.sum_range_succ]
  have h_last_zero :
      q ^ ((N + 1 + 1) ^ 2 + a * (N + 1 + 1)) *
          gaussianBinom q (N + 2 - (N + 1 + 1)) (N + 1 + 1) = 0 := by
    have htop : N + 2 - (N + 1 + 1) = 0 := by omega
    rw [htop]
    rw [PartI.Ch03.gaussianBinom_eq_zero_of_lt q
      (by omega : (0 : Nat) < N + 1 + 1)]
    ring
  rw [h_last_zero, add_zero]
  have h_sum_eq :
      ∑ j ∈ Finset.range (N + 1),
          q ^ ((j + 1) ^ 2 + a * (j + 1)) *
            gaussianBinom q (N + 2 - (j + 1)) (j + 1) =
        (∑ j ∈ Finset.range (N + 1),
          q ^ ((j + 1) ^ 2 + a * (j + 1)) *
            gaussianBinom q (N - j) (j + 1)) +
          q ^ (N + a + 1) *
            (∑ j ∈ Finset.range (N + 1),
              q ^ (j ^ 2 + a * j) * gaussianBinom q (N - j) j) := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j hj => ?_
    have hjN : j ≤ N := by
      simp only [Finset.mem_range] at hj
      omega
    have htop :
        N + 2 - (j + 1) = N + 1 - j := by omega
    rw [htop, EFinite_pascal_term q a N j hjN]
  rw [h_sum_eq]
  have h_E_succ :
      EFinite q a (N + 1) =
        1 + ∑ j ∈ Finset.range (N + 1),
          q ^ ((j + 1) ^ 2 + a * (j + 1)) *
            gaussianBinom q (N - j) (j + 1) := by
    rw [EFinite, Finset.sum_range_succ']
    have h0 :
        q ^ ((0 : Nat) ^ 2 + a * 0) * gaussianBinom q (N + 1 - 0) 0 = 1 := by
      simp
    rw [h0, add_comm]
    congr 1
    refine Finset.sum_congr rfl fun j hj => ?_
    have hjN : j ≤ N := by
      simp only [Finset.mem_range] at hj
      omega
    congr 2
    omega
  have h_E_N :
      EFinite q a N =
        ∑ j ∈ Finset.range (N + 1),
          q ^ (j ^ 2 + a * j) * gaussianBinom q (N - j) j := rfl
  rw [h_E_succ, h_E_N]
  ring

def DFiniteExponent (a : Nat) (j : Int) : Int :=
  (j * (5 * j + 1)) / 2 - 2 * (a : Int) * j

def DFiniteLower (a N : Nat) (j : Int) : Int :=
  ((N : Int) + 3 * (a : Int) - 5 * j) / 2

noncomputable def gaussianBinomIntLower (q : R) (top : Nat) (k : Int) : R :=
  if 0 ≤ k then gaussianBinom q top k.toNat else 0

def DFiniteBound (a N : Nat) : Nat :=
  N + 3 * a + 2

noncomputable def DFiniteTerm (q : R) (a N : Nat) (j : Int) : R :=
  (-1 : R) ^ j * q ^ DFiniteExponent a j *
    gaussianBinomIntLower q (N + a) (DFiniteLower a N j)

noncomputable def DFinite (q : R) (a N : Nat) : R :=
  bilateralSum (DFiniteTerm q a N) (DFiniteBound a N)

@[simp] theorem DFinite_zero_zero (q : R) :
    DFinite q 0 0 = 1 := by
  simp [DFinite, DFiniteTerm, DFiniteBound, DFiniteExponent, DFiniteLower,
    gaussianBinomIntLower, bilateralSum]

@[simp] theorem DFinite_zero_one (q : R) :
    DFinite q 0 1 = 1 := by
  simp [DFinite, DFiniteTerm, DFiniteBound, DFiniteExponent, DFiniteLower,
    gaussianBinomIntLower, bilateralSum]

@[simp] theorem DFinite_one_zero (q : R) :
    DFinite q 1 0 = 1 := by
  simp [DFinite, DFiniteTerm, DFiniteBound, DFiniteExponent, DFiniteLower,
    gaussianBinomIntLower, bilateralSum]

@[simp] theorem DFinite_one_one (q : R) :
    DFinite q 1 1 = 1 := by
  simp [DFinite, DFiniteTerm, DFiniteBound, DFiniteExponent, DFiniteLower,
    gaussianBinomIntLower, bilateralSum]
@[simp] private theorem gaussianBinomIntLower_neg (q : R) (top : Nat) (k : Int)
    (hk : k < 0) : gaussianBinomIntLower q top k = 0 := by
  simp [gaussianBinomIntLower, not_le.mpr hk]

@[simp] private theorem gaussianBinomIntLower_gt (q : R) (top : Nat) (k : Int)
    (hk : (top : Int) < k) : gaussianBinomIntLower q top k = 0 := by
  unfold gaussianBinomIntLower
  by_cases hk0 : 0 ≤ k
  · rw [if_pos hk0]
    rw [PartI.Ch03.gaussianBinom_eq_zero_of_lt q]
    omega
  · rw [if_neg hk0]

private theorem gaussianBinomIntLower_natCast (q : R) (top k : Nat) :
    gaussianBinomIntLower q top (k : Int) = gaussianBinom q top k := by
  simp [gaussianBinomIntLower]

private lemma gaussianBinomIntLower_zero_right (q : R) (top : Nat) :
    gaussianBinomIntLower q top 0 = 1 := by
  simp [gaussianBinomIntLower]

private theorem gaussianBinomIntLower_lower1 (q : R) (top : Nat) (k : Int) :
    gaussianBinomIntLower q (top + 1) k =
      gaussianBinomIntLower q top k +
        q ^ ((top : Int) + 1 - k).toNat * gaussianBinomIntLower q top (k - 1) := by
  rcases lt_trichotomy k 0 with hk | hk | hk
  · rw [gaussianBinomIntLower_neg q (top + 1) k hk,
      gaussianBinomIntLower_neg q top k hk,
      gaussianBinomIntLower_neg q top (k - 1) (by omega)]
    ring
  · subst hk
    rw [gaussianBinomIntLower_zero_right, gaussianBinomIntLower_zero_right,
      gaussianBinomIntLower_neg q top ((0 : Int) - 1) (by norm_num)]
    ring
  · obtain ⟨m, rfl⟩ : ∃ m : Nat, k = (m : Int) :=
      ⟨k.toNat, (Int.toNat_of_nonneg hk.le).symm⟩
    have hm : 1 ≤ m := by exact_mod_cast hk
    obtain ⟨l, rfl⟩ : ∃ l, m = l + 1 := ⟨m - 1, by omega⟩
    rw [show ((l + 1 : Nat) : Int) - 1 = ((l : Nat) : Int) by push_cast; ring,
      gaussianBinomIntLower_natCast, gaussianBinomIntLower_natCast,
      gaussianBinomIntLower_natCast]
    by_cases hltop : l + 1 ≤ top
    · have hrec : gaussianBinom q (top + 1) (l + 1) =
          gaussianBinom q top (l + 1) + q ^ (top - l) * gaussianBinom q top l := rfl
      rw [hrec,
        show ((top : Int) + 1 - ((l + 1 : Nat) : Int)).toNat = top - l by
          push_cast; omega]
    · by_cases htopl : top = l
      · rw [← htopl, PartI.Ch03.gaussianBinom_self, PartI.Ch03.gaussianBinom_self,
          PartI.Ch03.gaussianBinom_eq_zero_of_lt q (Nat.lt_succ_self top),
          show ((top : Int) + 1 - ((top + 1 : Nat) : Int)).toNat = 0 by
            push_cast; omega]
        ring
      · rw [PartI.Ch03.gaussianBinom_eq_zero_of_lt q (show top + 1 < l + 1 by omega),
          PartI.Ch03.gaussianBinom_eq_zero_of_lt q (show top < l + 1 by omega),
          PartI.Ch03.gaussianBinom_eq_zero_of_lt q (show top < l by omega)]
        ring

private theorem gaussianBinomIntLower_upper1 (q : R) (top : Nat) (k : Int) :
    gaussianBinomIntLower q (top + 1) k =
      q ^ k.toNat * gaussianBinomIntLower q top k +
        gaussianBinomIntLower q top (k - 1) := by
  rcases lt_trichotomy k 0 with hk | hk | hk
  · rw [gaussianBinomIntLower_neg q (top + 1) k hk,
      gaussianBinomIntLower_neg q top k hk,
      gaussianBinomIntLower_neg q top (k - 1) (by omega)]
    ring
  · subst hk
    rw [gaussianBinomIntLower_zero_right, gaussianBinomIntLower_zero_right,
      gaussianBinomIntLower_neg q top ((0 : Int) - 1) (by norm_num)]
    simp
  · obtain ⟨m, rfl⟩ : ∃ m : Nat, k = (m : Int) :=
      ⟨k.toNat, (Int.toNat_of_nonneg hk.le).symm⟩
    have hm : 1 ≤ m := by exact_mod_cast hk
    obtain ⟨l, rfl⟩ : ∃ l, m = l + 1 := ⟨m - 1, by omega⟩
    rw [Int.toNat_natCast,
      show ((l + 1 : Nat) : Int) - 1 = ((l : Nat) : Int) by push_cast; ring,
      gaussianBinomIntLower_natCast, gaussianBinomIntLower_natCast,
      gaussianBinomIntLower_natCast]
    by_cases hltop : l + 1 ≤ top
    · exact PartI.Ch03.gaussianBinom_pascal_alt q top l (by omega)
    · by_cases htopl : top = l
      · rw [← htopl, PartI.Ch03.gaussianBinom_self, PartI.Ch03.gaussianBinom_self,
          PartI.Ch03.gaussianBinom_eq_zero_of_lt q (Nat.lt_succ_self top)]
        ring
      · rw [PartI.Ch03.gaussianBinom_eq_zero_of_lt q (show top + 1 < l + 1 by omega),
          PartI.Ch03.gaussianBinom_eq_zero_of_lt q (show top < l + 1 by omega),
          PartI.Ch03.gaussianBinom_eq_zero_of_lt q (show top < l by omega)]
        ring

private theorem gaussianBinomIntLower_even_residual (q : R) (top : Nat) (b : Int) :
    gaussianBinomIntLower q (top + 2) (b + 1) -
        gaussianBinomIntLower q (top + 1) b -
        q ^ (top + 1) * gaussianBinomIntLower q top b =
      q ^ (b + 1).toNat * gaussianBinomIntLower q top (b + 1) := by
  have htop2 : top + 1 + 1 = top + 2 := by omega
  have hup := gaussianBinomIntLower_upper1 q (top + 1) (b + 1)
  rw [htop2, show (b + 1 : Int) - 1 = b from by ring] at hup
  have hlo := gaussianBinomIntLower_lower1 q top (b + 1)
  rw [show (b + 1 : Int) - 1 = b from by ring] at hlo
  have hkill :
      q ^ (b + 1).toNat *
          (q ^ ((top : Int) + 1 - (b + 1)).toNat * gaussianBinomIntLower q top b) =
        q ^ (top + 1) * gaussianBinomIntLower q top b := by
    by_cases hb : 0 ≤ b ∧ b ≤ (top : Int)
    · obtain ⟨hb0, hbtop⟩ := hb
      have he : (b + 1).toNat + ((top : Int) + 1 - (b + 1)).toNat = top + 1 := by
        omega
      rw [← mul_assoc, ← pow_add, he]
    · have hz : gaussianBinomIntLower q top b = 0 := by
        rcases not_and_or.mp hb with h | h
        · exact gaussianBinomIntLower_neg q top b (by omega)
        · exact gaussianBinomIntLower_gt q top b (by omega)
      rw [hz]
      ring
  rw [hup, hlo, mul_add, hkill]
  ring

private theorem gaussianBinomIntLower_odd_residual (q : R) (top : Nat) (b : Int) :
    gaussianBinomIntLower q (top + 2) (b + 1) -
        gaussianBinomIntLower q (top + 1) (b + 1) -
        q ^ (top + 1) * gaussianBinomIntLower q top b =
      q ^ ((top : Int) + 1 - b).toNat * gaussianBinomIntLower q top (b - 1) := by
  have htop2 : top + 1 + 1 = top + 2 := by omega
  have hexp : ((top + 1 : Nat) : Int) + 1 - (b + 1) = (top : Int) + 1 - b := by
    push_cast
    ring
  have hlo2 := gaussianBinomIntLower_lower1 q (top + 1) (b + 1)
  rw [htop2, show (b + 1 : Int) - 1 = b from by ring, hexp] at hlo2
  have hup2 := gaussianBinomIntLower_upper1 q top b
  have hkill :
      q ^ ((top : Int) + 1 - b).toNat *
          (q ^ b.toNat * gaussianBinomIntLower q top b) =
        q ^ (top + 1) * gaussianBinomIntLower q top b := by
    by_cases hb : 0 ≤ b ∧ b ≤ (top : Int)
    · obtain ⟨hb0, hbtop⟩ := hb
      have he : ((top : Int) + 1 - b).toNat + b.toNat = top + 1 := by
        omega
      rw [← mul_assoc, ← pow_add, he]
    · have hz : gaussianBinomIntLower q top b = 0 := by
        rcases not_and_or.mp hb with h | h
        · exact gaussianBinomIntLower_neg q top b (by omega)
        · exact gaussianBinomIntLower_gt q top b (by omega)
      rw [hz]
      ring
  rw [hlo2, hup2, mul_add, hkill]
  ring

private theorem DFiniteExponent_succ (a : Nat) (j : Int) :
    DFiniteExponent a (j + 1) =
      DFiniteExponent a j + (5 * j + 3 - 2 * (a : Int)) := by
  unfold DFiniteExponent
  have hring :
      (j + 1) * (5 * (j + 1) + 1) =
        j * (5 * j + 1) + 2 * (5 * j + 3) := by
    ring
  have hdiv :
      ((j + 1) * (5 * (j + 1) + 1)) / 2 =
        j * (5 * j + 1) / 2 + (5 * j + 3) := by
    rw [hring]
    omega
  rw [hdiv]
  ring

private theorem DFiniteExponent_nonneg_of_le_one (a : Nat) (ha : a ≤ 1) (j : Int) :
    0 ≤ DFiniteExponent a j := by
  have ha_cases : a = 0 ∨ a = 1 := by omega
  rcases ha_cases with rfl | rfl
  · unfold DFiniteExponent
    have hprod : 0 ≤ j * (5 * j + 1) := by
      nlinarith [sq_nonneg j, sq_nonneg (j + 1)]
    omega
  · unfold DFiniteExponent
    norm_num
    have hrewrite :
        j * (5 * j + 1) / 2 - 2 * j =
          j * (5 * j - 3) / 2 := by
      have hring : j * (5 * j + 1) = j * (5 * j - 3) + 2 * (2 * j) := by
        ring
      omega
    have hprod : 0 ≤ j * (5 * j - 3) := by
      by_cases hj0 : j ≤ 0
      · exact mul_nonneg_of_nonpos_of_nonpos hj0 (by omega)
      · have hj1 : 1 ≤ j := by omega
        exact mul_nonneg (by omega) (by omega)
    omega

private theorem DFiniteExponent_nonneg_a2_of_ne_one (j : Int) (hj : j ≠ 1) :
    0 ≤ DFiniteExponent 2 j := by
  unfold DFiniteExponent
  norm_num
  have hcases : j ≤ 0 ∨ 2 ≤ j := by omega
  have hprod : 0 ≤ j * (5 * j - 7) := by
    rcases hcases with hj0 | hj2
    · exact mul_nonneg_of_nonpos_of_nonpos hj0 (by omega)
    · exact mul_nonneg (by omega) (by omega)
  have hrew : j * (5 * j + 1) / 2 = j * (5 * j - 7) / 2 + 4 * j := by
    have hring : j * (5 * j + 1) = j * (5 * j - 7) + 2 * (4 * j) := by
      ring
    omega
  rw [hrew]
  omega

private lemma zpow_eq_pow_toNat_of_nonneg (q : R) {e : Int} (he : 0 ≤ e) :
    q ^ e = q ^ e.toNat := by
  rw [← Int.toNat_of_nonneg he]
  exact zpow_natCast q e.toNat

private lemma DFiniteExponent_shift_pow_of_le_two (q : R) (a N : Nat) (ha : a ≤ 2)
    (j : Int)
    (hpar : ((N : Int) + 3 * (a : Int) - 5 * j) % 2 ≠ 0)
    (hb1 : 1 ≤ DFiniteLower a N j)
    (hb2 : DFiniteLower a N j ≤ (N + a : Int) + 1) :
    q ^ DFiniteExponent a (j + 1) * q ^ (DFiniteLower a N j - 1).toNat =
      q ^ DFiniteExponent a j *
        q ^ (((N + a : Nat) : Int) + 1 - DFiniteLower a N j).toNat := by
  by_cases ha1 : a ≤ 1
  · have hexp :
        (DFiniteExponent a j).toNat +
            (((N + a : Nat) : Int) + 1 - DFiniteLower a N j).toNat =
          (DFiniteExponent a (j + 1)).toNat + (DFiniteLower a N j - 1).toNat := by
      have hnonneg_j := DFiniteExponent_nonneg_of_le_one a ha1 j
      have hnonneg_next := DFiniteExponent_nonneg_of_le_one a ha1 (j + 1)
      have hsucc := DFiniteExponent_succ a j
      simp only [DFiniteExponent, DFiniteLower] at hnonneg_j hnonneg_next hsucc hpar hb1 hb2 ⊢
      omega
    rw [zpow_eq_pow_toNat_of_nonneg q (DFiniteExponent_nonneg_of_le_one a ha1 (j + 1)),
      zpow_eq_pow_toNat_of_nonneg q (DFiniteExponent_nonneg_of_le_one a ha1 j)]
    rw [← pow_add, ← pow_add]
    rw [← hexp]
  · have ha2 : a = 2 := by omega
    subst a
    by_cases hq : q = 0
    · subst q
      by_cases hj0 : j = 0
      · subst j
        have hcpos : 0 < (((N + 2 : Nat) : Int) + 1 - DFiniteLower 2 N 0).toNat := by
          unfold DFiniteLower
          omega
        have hcne : (((N + 2 : Nat) : Int) + 1 - DFiniteLower 2 N 0).toNat ≠ 0 := by
          omega
        simp [DFiniteExponent]
        exact (pow_eq_zero_iff'.mpr ⟨rfl, hcne⟩).symm
      · by_cases hj1 : j = 1
        · subst j
          rw [show DFiniteExponent 2 ((1 : Int) + 1) = 3 by rfl,
            show DFiniteExponent 2 (1 : Int) = -1 by rfl]
          rw [zero_zpow (3 : Int) (by norm_num),
            zero_zpow (-1 : Int) (by norm_num)]
          ring
        · have hjnext : j + 1 ≠ 1 := by omega
          have hnonneg_j := DFiniteExponent_nonneg_a2_of_ne_one j hj1
          have hnonneg_next := DFiniteExponent_nonneg_a2_of_ne_one (j + 1) hjnext
          have hexp :
              (DFiniteExponent 2 j).toNat +
                  (((N + 2 : Nat) : Int) + 1 - DFiniteLower 2 N j).toNat =
                (DFiniteExponent 2 (j + 1)).toNat + (DFiniteLower 2 N j - 1).toNat := by
            have hsucc := DFiniteExponent_succ 2 j
            simp only [DFiniteExponent, DFiniteLower] at hnonneg_j hnonneg_next hsucc hpar hb1 hb2 ⊢
            omega
          rw [zpow_eq_pow_toNat_of_nonneg (0 : R) hnonneg_next,
            zpow_eq_pow_toNat_of_nonneg (0 : R) hnonneg_j]
          rw [← pow_add, ← pow_add]
          rw [← hexp]
    · have hexp :
          DFiniteExponent 2 (j + 1) + ((DFiniteLower 2 N j - 1).toNat : Int) =
            DFiniteExponent 2 j +
              ((((N + 2 : Nat) : Int) + 1 - DFiniteLower 2 N j).toNat : Int) := by
        have hsucc := DFiniteExponent_succ 2 j
        rw [Int.toNat_of_nonneg (by omega : 0 ≤ DFiniteLower 2 N j - 1),
          Int.toNat_of_nonneg
            (by omega : 0 ≤ ((N + 2 : Nat) : Int) + 1 - DFiniteLower 2 N j)]
        simp only [DFiniteExponent, DFiniteLower] at hsucc hpar hb1 hb2 ⊢
        omega
      rw [← zpow_natCast q (DFiniteLower 2 N j - 1).toNat,
        ← zpow_natCast q (((N + 2 : Nat) : Int) + 1 - DFiniteLower 2 N j).toNat]
      rw [← zpow_add₀ hq, ← zpow_add₀ hq, hexp]

private lemma DFiniteTerm_right_zero (q : R) (a n : Nat) (j : Int)
    (hj : (n : Int) + 3 * (a : Int) + 2 < j) :
    DFiniteTerm q a n j = 0 := by
  unfold DFiniteTerm
  rw [gaussianBinomIntLower_neg q (n + a) (DFiniteLower a n j)]
  · ring
  · unfold DFiniteLower
    omega

private lemma DFiniteTerm_left_zero (q : R) (a n : Nat) (j : Int)
    (hj : j < -((n : Int) + 3 * (a : Int) + 2)) :
    DFiniteTerm q a n j = 0 := by
  unfold DFiniteTerm
  rw [gaussianBinomIntLower_gt q (n + a) (DFiniteLower a n j)]
  · ring
  · unfold DFiniteLower
    omega

private lemma DFinite_common_bound (q : R) (a n B : Nat)
    (hB : DFiniteBound a n ≤ B) :
    DFinite q a n = bilateralSum (DFiniteTerm q a n) B := by
  unfold DFinite
  symm
  refine Nat.le_induction (by rfl) ?_ B hB
  intro k hk ih
  rw [bilateralSum_succ, ih]
  have hpos : DFiniteTerm q a n (k + 1 : Int) = 0 := by
    exact DFiniteTerm_right_zero q a n (k + 1 : Int) (by
      unfold DFiniteBound at hk
      omega)
  have hneg : DFiniteTerm q a n (-(k + 1 : Int)) = 0 := by
    exact DFiniteTerm_left_zero q a n (-(k + 1 : Int)) (by
      unfold DFiniteBound at hk
      omega)
  rw [hpos, hneg]
  ring

private lemma bilateralSum_sub (f g : Int → R) :
    ∀ n : Nat, bilateralSum (fun j => f j - g j) n = bilateralSum f n - bilateralSum g n
  | 0 => by simp
  | Nat.succ n => by
      rw [bilateralSum_succ, bilateralSum_succ, bilateralSum_succ, bilateralSum_sub f g n]
      ring

private lemma bilateralSum_mul_left (c : R) (f : Int → R) :
    ∀ n : Nat, bilateralSum (fun j => c * f j) n = c * bilateralSum f n
  | 0 => by simp
  | Nat.succ n => by
      rw [bilateralSum_succ, bilateralSum_succ, bilateralSum_mul_left c f n]
      ring

private lemma bilateralSum_sub_telescope (F : Int → R) :
    ∀ n : Nat, bilateralSum (fun j => F j - F (j + 1)) n =
      F (-(n : Int)) - F ((n : Int) + 1)
  | 0 => by simp
  | Nat.succ n => by
      rw [bilateralSum_succ, bilateralSum_sub_telescope F n]
      push_cast
      ring

private noncomputable def DFiniteResidual (q : R) (a N : Nat) (j : Int) : R :=
  DFiniteTerm q a (N + 2) j - DFiniteTerm q a (N + 1) j -
    q ^ (N + a + 1) * DFiniteTerm q a N j

private noncomputable def DFiniteCarry (q : R) (a N : Nat) (j : Int) : R :=
  if ((N : Int) + 3 * (a : Int) - 5 * j) % 2 = 0 then
    (-1 : R) ^ j * q ^ DFiniteExponent a j *
      q ^ (DFiniteLower a N j + 1).toNat *
      gaussianBinomIntLower q (N + a) (DFiniteLower a N j + 1)
  else 0

private lemma DFiniteResidual_eq_carry_sub (q : R) (a N : Nat) (ha : a ≤ 2) (j : Int) :
    DFiniteResidual q a N j = DFiniteCarry q a N j - DFiniteCarry q a N (j + 1) := by
  have hB2 : DFiniteLower a (N + 2) j = DFiniteLower a N j + 1 := by
    unfold DFiniteLower
    omega
  by_cases hpar : ((N : Int) + 3 * (a : Int) - 5 * j) % 2 = 0
  · have hB1 : DFiniteLower a (N + 1) j = DFiniteLower a N j := by
      unfold DFiniteLower
      omega
    have hpar_next : ((N : Int) + 3 * (a : Int) - 5 * (j + 1)) % 2 ≠ 0 := by
      omega
    unfold DFiniteResidual DFiniteTerm DFiniteCarry
    rw [hB2, hB1, if_pos hpar, if_neg hpar_next]
    have hres := gaussianBinomIntLower_even_residual q (N + a) (DFiniteLower a N j)
    simp only [show N + 2 + a = N + a + 2 by omega,
      show N + 1 + a = N + a + 1 by omega] at hres ⊢
    linear_combination ((-1 : R) ^ j * q ^ DFiniteExponent a j) * hres
  · have hB1 : DFiniteLower a (N + 1) j = DFiniteLower a N j + 1 := by
      unfold DFiniteLower
      omega
    have hpar_next : ((N : Int) + 3 * (a : Int) - 5 * (j + 1)) % 2 = 0 := by
      omega
    have hBnext : DFiniteLower a N (j + 1) + 1 = DFiniteLower a N j - 1 := by
      unfold DFiniteLower
      omega
    have hsign : (-1 : R) ^ (j + 1) = -((-1 : R) ^ j) := by
      rw [zpow_add₀ (by norm_num : (-1 : R) ≠ 0)]
      norm_num
    have hres := gaussianBinomIntLower_odd_residual q (N + a) (DFiniteLower a N j)
    by_cases hz : gaussianBinomIntLower q (N + a) (DFiniteLower a N j - 1) = 0
    · unfold DFiniteResidual DFiniteTerm DFiniteCarry
      rw [hB2, hB1, hBnext, if_neg hpar, if_pos hpar_next]
      simp only [show N + 2 + a = N + a + 2 by omega,
        show N + 1 + a = N + a + 1 by omega] at hres ⊢
      simp only [hz, mul_zero, sub_zero] at hres ⊢
      linear_combination ((-1 : R) ^ j * q ^ DFiniteExponent a j) * hres
    · have hb_range :
          1 ≤ DFiniteLower a N j ∧ DFiniteLower a N j ≤ (N + a : Int) + 1 := by
        by_contra hcon
        apply hz
        rcases not_and_or.mp hcon with h | h
        · exact gaussianBinomIntLower_neg q (N + a) _ (by unfold DFiniteLower at *; omega)
        · exact gaussianBinomIntLower_gt q (N + a) _ (by unfold DFiniteLower at *; omega)
      obtain ⟨hb1, hb2⟩ := hb_range
      have hpow :
          q ^ DFiniteExponent a (j + 1) * q ^ (DFiniteLower a N j - 1).toNat =
            q ^ DFiniteExponent a j *
              q ^ (((N + a : Nat) : Int) + 1 - DFiniteLower a N j).toNat := by
        exact DFiniteExponent_shift_pow_of_le_two q a N ha j hpar hb1 hb2
      have hcarrypow :
          -((-1 : R) ^ j) * q ^ DFiniteExponent a (j + 1) *
              q ^ (DFiniteLower a N j - 1).toNat *
              gaussianBinomIntLower q (N + a) (DFiniteLower a N j - 1) =
            -((-1 : R) ^ j) * q ^ DFiniteExponent a j *
              q ^ (((N + a : Nat) : Int) + 1 - DFiniteLower a N j).toNat *
              gaussianBinomIntLower q (N + a) (DFiniteLower a N j - 1) := by
        calc
          -((-1 : R) ^ j) * q ^ DFiniteExponent a (j + 1) *
              q ^ (DFiniteLower a N j - 1).toNat *
              gaussianBinomIntLower q (N + a) (DFiniteLower a N j - 1)
              = -((-1 : R) ^ j) *
                  (q ^ DFiniteExponent a (j + 1) *
                    q ^ (DFiniteLower a N j - 1).toNat) *
                  gaussianBinomIntLower q (N + a) (DFiniteLower a N j - 1) := by
                ring
          _ = -((-1 : R) ^ j) *
                  (q ^ DFiniteExponent a j *
                    q ^ (((N + a : Nat) : Int) + 1 - DFiniteLower a N j).toNat) *
                  gaussianBinomIntLower q (N + a) (DFiniteLower a N j - 1) := by
                rw [hpow]
          _ = -((-1 : R) ^ j) * q ^ DFiniteExponent a j *
              q ^ (((N + a : Nat) : Int) + 1 - DFiniteLower a N j).toNat *
              gaussianBinomIntLower q (N + a) (DFiniteLower a N j - 1) := by
                ring
      unfold DFiniteResidual DFiniteTerm DFiniteCarry
      rw [hB2, hB1, hBnext, if_neg hpar, if_pos hpar_next, hsign]
      simp only [show N + 2 + a = N + a + 2 by omega,
        show N + 1 + a = N + a + 1 by omega] at hres ⊢
      rw [hcarrypow]
      linear_combination ((-1 : R) ^ j * q ^ DFiniteExponent a j) * hres

private lemma DFiniteCarry_left_zero (q : R) (a N : Nat) :
    DFiniteCarry q a N (-(DFiniteBound a (N + 2) : Int)) = 0 := by
  unfold DFiniteCarry
  by_cases h :
      ((N : Int) + 3 * (a : Int) - 5 * (-(DFiniteBound a (N + 2) : Int))) % 2 = 0
  · rw [if_pos h]
    rw [gaussianBinomIntLower_gt q (N + a)]
    · ring
    · unfold DFiniteLower DFiniteBound
      omega
  · rw [if_neg h]

private lemma DFiniteCarry_right_zero (q : R) (a N : Nat) :
    DFiniteCarry q a N ((DFiniteBound a (N + 2) : Int) + 1) = 0 := by
  unfold DFiniteCarry
  by_cases h :
      ((N : Int) + 3 * (a : Int) - 5 * ((DFiniteBound a (N + 2) : Int) + 1)) % 2 = 0
  · rw [if_pos h]
    rw [gaussianBinomIntLower_neg q (N + a)]
    · ring
    · unfold DFiniteLower DFiniteBound
      omega
  · rw [if_neg h]

private lemma DFiniteResidual_sum_zero (q : R) (a N : Nat) (ha : a ≤ 2) :
    bilateralSum (DFiniteResidual q a N) (DFiniteBound a (N + 2)) = 0 := by
  have hcongr :
      bilateralSum (DFiniteResidual q a N) (DFiniteBound a (N + 2)) =
        bilateralSum (fun j => DFiniteCarry q a N j - DFiniteCarry q a N (j + 1))
          (DFiniteBound a (N + 2)) := by
    refine bilateralSum_congr (DFiniteBound a (N + 2)) ?_
    intro j hj
    exact DFiniteResidual_eq_carry_sub q a N ha j
  rw [hcongr, bilateralSum_sub_telescope, DFiniteCarry_left_zero,
    DFiniteCarry_right_zero]
  ring

theorem DFinite_recurrence_of_a_le_two (q : R) (a N : Nat) (ha : a ≤ 2) :
    DFinite q a (N + 2) =
      DFinite q a (N + 1) + q ^ (N + a + 1) * DFinite q a N := by
  let B := DFiniteBound a (N + 2)
  have h := DFiniteResidual_sum_zero q a N ha
  have hsum :
      bilateralSum (DFiniteResidual q a N) B =
        bilateralSum (DFiniteTerm q a (N + 2)) B -
          bilateralSum (DFiniteTerm q a (N + 1)) B -
          q ^ (N + a + 1) * bilateralSum (DFiniteTerm q a N) B := by
    unfold DFiniteResidual
    rw [bilateralSum_sub, bilateralSum_sub, bilateralSum_mul_left]
  change bilateralSum (DFiniteResidual q a N) B = 0 at h
  rw [hsum] at h
  have hD2 : DFinite q a (N + 2) = bilateralSum (DFiniteTerm q a (N + 2)) B := by
    exact DFinite_common_bound q a (N + 2) B (by simp [B])
  have hD1 : DFinite q a (N + 1) = bilateralSum (DFiniteTerm q a (N + 1)) B := by
    exact DFinite_common_bound q a (N + 1) B (by simp [B, DFiniteBound])
  have hD0 : DFinite q a N = bilateralSum (DFiniteTerm q a N) B := by
    exact DFinite_common_bound q a N B (by simp [B, DFiniteBound])
  rw [hD2, hD1, hD0]
  linear_combination h

theorem DFinite_recurrence_of_a_le_one (q : R) (a N : Nat) (ha : a ≤ 1) :
    DFinite q a (N + 2) =
      DFinite q a (N + 1) + q ^ (N + a + 1) * DFinite q a N := by
  exact DFinite_recurrence_of_a_le_two q a N (by omega)

theorem DFinite_a0_recurrence (q : R) (N : Nat) :
    DFinite q 0 (N + 2) = DFinite q 0 (N + 1) + q ^ (N + 1) * DFinite q 0 N := by
  simpa using DFinite_recurrence_of_a_le_one q 0 N (by omega)

theorem DFinite_a1_recurrence (q : R) (N : Nat) :
    DFinite q 1 (N + 2) = DFinite q 1 (N + 1) + q ^ (N + 2) * DFinite q 1 N := by
  simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using
    DFinite_recurrence_of_a_le_one q 1 N (by omega)

theorem second_order_recurrence_unique (F G c : Nat → R)
    (h0 : F 0 = G 0) (h1 : F 1 = G 1)
    (hF : ∀ N, F (N + 2) = F (N + 1) + c N * F N)
    (hG : ∀ N, G (N + 2) = G (N + 1) + c N * G N) :
    ∀ N, F N = G N := by
  intro N
  refine Nat.strong_induction_on N ?_
  intro n ih
  cases n with
  | zero =>
      exact h0
  | succ n =>
      cases n with
      | zero =>
          exact h1
      | succ n =>
          have hprev1 : F (n + 1) = G (n + 1) := ih (n + 1) (by omega)
          have hprev0 : F n = G n := ih n (by omega)
          calc
            F (n + 2) = F (n + 1) + c n * F n := hF n
            _ = G (n + 1) + c n * G n := by rw [hprev1, hprev0]
            _ = G (n + 2) := (hG n).symm

theorem EFinite_eq_of_recurrence (q : R) (a : Nat) (G : Nat → R)
    (hG0 : G 0 = 1) (hG1 : G 1 = 1)
    (hGrec : ∀ N, G (N + 2) = G (N + 1) + q ^ (N + a + 1) * G N) :
    ∀ N, EFinite q a N = G N := by
  exact second_order_recurrence_unique (EFinite q a) G
    (fun N => q ^ (N + a + 1))
    (by rw [EFinite_zero q a, hG0])
    (by rw [EFinite_one q a, hG1])
    (EFinite_recurrence q a) hGrec

theorem EFinite_eq_DFinite_of_recurrence (q : R) (a : Nat)
    (hD0 : DFinite q a 0 = 1) (hD1 : DFinite q a 1 = 1)
    (hDrec : ∀ N,
      DFinite q a (N + 2) =
        DFinite q a (N + 1) + q ^ (N + a + 1) * DFinite q a N) :
    ∀ N, EFinite q a N = DFinite q a N := by
  exact EFinite_eq_of_recurrence q a (DFinite q a) hD0 hD1 hDrec

theorem EFinite_eq_DFinite_a0_of_recurrence (q : R)
    (hDrec : ∀ N,
      DFinite q 0 (N + 2) =
        DFinite q 0 (N + 1) + q ^ (N + 1) * DFinite q 0 N) :
    ∀ N, EFinite q 0 N = DFinite q 0 N := by
  refine EFinite_eq_DFinite_of_recurrence q 0 ?_ ?_ ?_
  · simp
  · simp
  · intro N
    simpa using hDrec N

theorem EFinite_eq_DFinite_a1_of_recurrence (q : R)
    (hDrec : ∀ N,
      DFinite q 1 (N + 2) =
        DFinite q 1 (N + 1) + q ^ (N + 2) * DFinite q 1 N) :
    ∀ N, EFinite q 1 N = DFinite q 1 N := by
  refine EFinite_eq_DFinite_of_recurrence q 1 ?_ ?_ ?_
  · simp
  · simp
  · intro N
    simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using hDrec N

theorem EFinite_eq_DFinite_a0 (q : R) :
    ∀ N, EFinite q 0 N = DFinite q 0 N :=
  EFinite_eq_DFinite_a0_of_recurrence q (DFinite_a0_recurrence q)

theorem EFinite_eq_DFinite_a1 (q : R) :
    ∀ N, EFinite q 1 N = DFinite q 1 N :=
  EFinite_eq_DFinite_a1_of_recurrence q (DFinite_a1_recurrence q)

end Field

end Ch08
end PartII
end QseriesFormalization

end

namespace RRglue

open PowerSeries QseriesFormalization

abbrev A := PowerSeries ℤ

/-- Reduction modulo `X^(n+1)`. -/
noncomputable def π (n : ℕ) : A →+* A ⧸ Ideal.span {(X : A) ^ (n + 1)} := Ideal.Quotient.mk _

theorem pi_eq_iff {n : ℕ} {a b : A} : π n a = π n b ↔ ∀ m ≤ n, coeff m a = coeff m b := by
  unfold π
  rw [Ideal.Quotient.eq, Ideal.mem_span_singleton, X_pow_dvd_iff]
  constructor
  · intro h m hm
    have := h m (by omega)
    rwa [map_sub, sub_eq_zero] at this
  · intro h m hm
    rw [map_sub, sub_eq_zero]
    exact h m (by omega)

theorem ext_pi {a b : A} (h : ∀ n, π n a = π n b) : a = b := by
  ext m
  exact (pi_eq_iff.mp (h m)) m le_rfl

theorem pi_X_pow {n e : ℕ} (h : n < e) : π n ((X : A) ^ e) = 0 := by
  unfold π
  rw [Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton]
  exact pow_dvd_pow _ (by omega)

theorem pi_one_sub {n e : ℕ} (h : n < e) : π n (1 - (X : A) ^ e) = 1 := by
  rw [map_sub, map_one, pi_X_pow h, sub_zero]

theorem pi_X_pow_mul {n e : ℕ} (h : n < e) (f : A) : π n (X ^ e * f) = 0 := by
  rw [map_mul, pi_X_pow h, zero_mul]

/-- Truncated Euler product over the parts `i ≤ K` with `p i`. -/
noncomputable def Eu (p : ℕ → Prop) [DecidablePred p] (K : ℕ) : A :=
  ∏ i ∈ Finset.range K, (if p (i + 1) then 1 - X ^ (i + 1) else 1)

theorem Eu_stable (p : ℕ → Prop) [DecidablePred p] {n K : ℕ} (h : n ≤ K) :
    π n (Eu p K) = π n (Eu p n) := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le h
  have h1 : π n (∏ x ∈ Finset.range d,
      (if p (n + x + 1) then 1 - (X : A) ^ (n + x + 1) else 1)) = 1 := by
    rw [map_prod]
    refine Finset.prod_eq_one (fun i _ => ?_)
    split_ifs
    · exact pi_one_sub (by omega)
    · exact map_one _
  rw [Eu, Eu, Finset.prod_range_add, map_mul, h1, mul_one]

theorem Eu_congr (p q : ℕ → Prop) [DecidablePred p] [DecidablePred q] (h : ∀ i, p i ↔ q i)
    (K : ℕ) : Eu p K = Eu q K := by
  unfold Eu
  refine Finset.prod_congr rfl (fun i _ => ?_)
  by_cases h1 : p (i + 1)
  · have h2 : q (i + 1) := (h _).mp h1
    simp [h1, h2]
  · have h2 : ¬ q (i + 1) := fun h2 => h1 ((h _).mpr h2)
    simp [h1, h2]

theorem Eu_or (p q : ℕ → Prop) [DecidablePred p] [DecidablePred q]
    (hpq : ∀ i, ¬ (p i ∧ q i)) (K : ℕ) :
    Eu (fun i => p i ∨ q i) K = Eu p K * Eu q K := by
  unfold Eu
  rw [← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl (fun i _ => ?_)
  by_cases h1 : p (i + 1)
  · have h2 : ¬ q (i + 1) := fun h2 => hpq _ ⟨h1, h2⟩
    simp [h1, h2]
  · by_cases h2 : q (i + 1) <;> simp [h1, h2]

theorem constantCoeff_Eu (p : ℕ → Prop) [DecidablePred p] (K : ℕ) :
    constantCoeff (Eu p K) = 1 := by
  unfold Eu
  rw [map_prod]
  refine Finset.prod_eq_one (fun i _ => ?_)
  split_ifs <;> simp

theorem isUnit_pi_of_cc {n : ℕ} {f : A} (h : constantCoeff f = 1) : IsUnit (π n f) := by
  apply IsUnit.map
  rw [PowerSeries.isUnit_iff_constantCoeff, h]
  exact isUnit_one

theorem qPochhammer_eq_prod {R : Type*} [CommRing R] (q : R) (K : ℕ) :
    qPochhammer q K = ∏ i ∈ Finset.range K, (1 - q ^ (i + 1)) := by
  induction K with
  | zero => rfl
  | succ K ih => rw [Finset.prod_range_succ, ← ih]; rfl

theorem qPoch_eq_prod {R : Type*} [CommRing R] (a q : R) (K : ℕ) :
    qPoch a q K = ∏ i ∈ Finset.range K, (1 - a * q ^ i) := by
  induction K with
  | zero => rfl
  | succ K ih => rw [Finset.prod_range_succ, ← ih]; rfl

theorem Eu_true (K : ℕ) : Eu (fun _ => True) K = qPochhammer (X : A) K := by
  rw [qPochhammer_eq_prod]
  simp [Eu]

theorem qPochhammer_X_pow (d K : ℕ) :
    qPochhammer ((X : A) ^ d) K = qPoch ((X : A) ^ d) (X ^ d) K := by
  rw [qPochhammer_eq_prod, qPoch_eq_prod]
  refine Finset.prod_congr rfl (fun i _ => ?_)
  ring

theorem block (r : ℕ) (hr1 : 1 ≤ r) (hr5 : r ≤ 5) (m : ℕ) :
    qPoch ((X : A) ^ r) (X ^ 5) m = Eu (fun i => i % 5 = r % 5) (5 * m) := by
  induction m with
  | zero => rfl
  | succ m ih =>
    unfold Eu at ih ⊢
    rw [show 5 * (m + 1) = 5 * m + 5 by ring, Finset.prod_range_add, ← ih,
      qPoch_eq_prod, qPoch_eq_prod, Finset.prod_range_succ]
    congr 1
    simp only [Finset.prod_range_succ, Finset.prod_range_zero, one_mul]
    have e0 : (5 * m + 0 + 1) % 5 = 1 := by omega
    have e1 : (5 * m + 1 + 1) % 5 = 2 := by omega
    have e2 : (5 * m + 2 + 1) % 5 = 3 := by omega
    have e3 : (5 * m + 3 + 1) % 5 = 4 := by omega
    have e4 : (5 * m + 4 + 1) % 5 = 0 := by omega
    interval_cases r <;> simp [e0, e1, e2, e3, e4] <;> ring_nf

theorem constantCoeff_qPochhammer (b : A) (hb : constantCoeff b = 0) (K : ℕ) :
    constantCoeff (qPochhammer b K) = 1 := by
  rw [qPochhammer_eq_prod, map_prod]
  refine Finset.prod_eq_one (fun i _ => ?_)
  simp [hb]

theorem qP_stable {d : ℕ} (hd : 1 ≤ d) {n K : ℕ} (h : n ≤ K) :
    π n (qPochhammer ((X : A) ^ d) K) = π n (qPochhammer ((X : A) ^ d) n) := by
  obtain ⟨e, rfl⟩ := Nat.exists_eq_add_of_le h
  have h1 : π n (∏ x ∈ Finset.range e, (1 - ((X : A) ^ d) ^ (n + x + 1))) = 1 := by
    rw [map_prod]
    refine Finset.prod_eq_one (fun i _ => ?_)
    rw [← pow_mul]
    exact pi_one_sub (by nlinarith)
  rw [qPochhammer_eq_prod, qPochhammer_eq_prod, Finset.prod_range_add, map_mul, h1, mul_one]

theorem isUnit_pi_qP (d n K : ℕ) (hd : 1 ≤ d) : IsUnit (π n (qPochhammer ((X : A) ^ d) K)) :=
  isUnit_pi_of_cc (constantCoeff_qPochhammer _ (by
    rw [map_pow, constantCoeff_X, zero_pow (by omega)]) K)

/-- `[M, k]_{q^d} ≡ 1/(q^d; q^d)_n` modulo `q^(n+1)` when `k ≥ n` and `M - k ≥ n`. -/
theorem pi_gauss {d : ℕ} (hd : 1 ≤ d) {n M k : ℕ} (hk : n ≤ k) (hMk : n + k ≤ M) :
    π n (gaussianBinom ((X : A) ^ d) M k) * π n (qPochhammer ((X : A) ^ d) n) = 1 := by
  have h := congrArg (π n) (PartI.Ch03.gaussianBinom_mul_qPochhammer_eq ((X : A) ^ d) M k
    (by omega))
  simp only [map_mul] at h
  rw [qP_stable hd hk, qP_stable hd (show n ≤ M - k by omega),
    qP_stable hd (show n ≤ M by omega)] at h
  have hu := isUnit_pi_qP d n n hd
  apply hu.mul_left_cancel
  linear_combination h

/-- The finite Schur-type Gaussian `[N - j, j]_q ≡ 1/(q;q)_j` modulo `q^(n+1)`. -/
theorem pi_gauss_schur {n N j : ℕ} (h : j + n + j ≤ N) :
    π n (gaussianBinom (X : A) (N - j) j) * π n (qPochhammer (X : A) j) = 1 := by
  have h0 := congrArg (π n) (PartI.Ch03.gaussianBinom_mul_qPochhammer_eq ((X : A) ^ 1) (N - j) j
    (by omega))
  simp only [map_mul, pow_one] at h0
  have hs1 := qP_stable (d := 1) le_rfl (show n ≤ N - j - j by omega)
  have hs2 := qP_stable (d := 1) le_rfl (show n ≤ N - j by omega)
  simp only [pow_one] at hs1 hs2
  rw [hs1, hs2] at h0
  have hu := isUnit_pi_qP 1 n n le_rfl
  simp only [pow_one] at hu
  apply hu.mul_left_cancel
  linear_combination h0

/-! ### The sum side `H c = Σ q^(m(m+c)) / (q;q)_m` -/

noncomputable def Pinv (j : ℕ) : A := invOfUnit (qPochhammer (X : A) j) 1

theorem P_mul_Pinv (j : ℕ) : qPochhammer (X : A) j * Pinv j = 1 :=
  mul_invOfUnit _ _ (by rw [constantCoeff_qPochhammer _ constantCoeff_X]; rfl)

noncomputable def S (c K : ℕ) : A := ∑ j ∈ Finset.range K, X ^ (j * (j + c)) * Pinv j

noncomputable def H (c : ℕ) : A := PowerSeries.mk fun m => coeff m (S c (m + 1))

theorem S_stable (c : ℕ) {n K : ℕ} (hK : n < K) : π n (S c K) = π n (S c (n + 1)) := by
  obtain ⟨e, rfl⟩ := Nat.exists_eq_add_of_le (show n + 1 ≤ K by omega)
  have h1 : π n (∑ x ∈ Finset.range e,
      (X : A) ^ ((n + 1 + x) * ((n + 1 + x) + c)) * Pinv (n + 1 + x)) = 0 := by
    rw [map_sum]
    refine Finset.sum_eq_zero (fun i _ => ?_)
    exact pi_X_pow_mul (by nlinarith) _
  rw [S, S, Finset.sum_range_add, map_add, h1, add_zero]

theorem pi_H (c : ℕ) {n K : ℕ} (hK : n < K) : π n (H c) = π n (S c K) := by
  rw [S_stable c hK, pi_eq_iff]
  intro m hm
  simp only [H, coeff_mk]
  exact ((pi_eq_iff.mp (S_stable c (show m < n + 1 by omega))) m le_rfl).symm

theorem Pinv_succ (K : ℕ) : (1 - (X : A) ^ (K + 1)) * Pinv (K + 1) = Pinv K := by
  have h1 := P_mul_Pinv K
  have h2 := P_mul_Pinv (K + 1)
  rw [show qPochhammer (X : A) (K + 1) = qPochhammer X K * (1 - X ^ (K + 1)) from rfl] at h2
  linear_combination (Pinv K) * h2 - ((1 - (X : A) ^ (K + 1)) * Pinv (K + 1)) * h1

theorem S_rec (c K : ℕ) : S c (K + 1) - S (c + 1) (K + 1) = X ^ (c + 1) * S (c + 2) K := by
  induction K with
  | zero => simp [S]
  | succ K ih =>
    have hS : ∀ c K, S c (K + 1) = S c K + X ^ (K * (K + c)) * Pinv K :=
      fun _ _ => Finset.sum_range_succ _ _
    rw [hS c (K + 1), hS (c + 1) (K + 1), hS (c + 2) K]
    have hP := Pinv_succ K
    have e1 : (X : A) ^ ((K + 1) * (K + 1 + (c + 1))) =
        X ^ ((K + 1) * (K + 1 + c)) * X ^ (K + 1) := by rw [← pow_add]; ring_nf
    have e2 : (X : A) ^ (c + 1) * X ^ (K * (K + (c + 2))) = X ^ ((K + 1) * (K + 1 + c)) := by
      rw [← pow_add]; ring_nf
    rw [e1, ← e2]
    linear_combination ih + (X : A) ^ (c + 1) * X ^ (K * (K + (c + 2))) * hP

theorem H_rec (c : ℕ) : H c - H (c + 1) = X ^ (c + 1) * H (c + 2) := by
  refine ext_pi (fun n => ?_)
  rw [map_sub, pi_H c (show n < n + 2 by omega), pi_H (c + 1) (show n < n + 2 by omega),
    ← map_sub, S_rec, map_mul, map_mul, pi_H (c + 2) (show n < n + 1 by omega)]

theorem H_one_add (c : ℕ) : ∃ R : A, H c = 1 + X ^ (c + 1) * R := by
  have h : π c (H c) = π c 1 := by
    rw [pi_H c (show c < c + 1 by omega), S, Finset.sum_range_succ', map_add, map_sum]
    rw [Finset.sum_eq_zero (fun i _ => pi_X_pow_mul (by nlinarith) _), zero_add]
    have : Pinv 0 = 1 := by
      have := P_mul_Pinv 0
      rwa [show qPochhammer (X : A) 0 = 1 from rfl, one_mul] at this
    simp [this]
  unfold π at h
  rw [Ideal.Quotient.eq, Ideal.mem_span_singleton] at h
  obtain ⟨R, hR⟩ := h
  exact ⟨R, by rw [← hR]; ring⟩

/-! ### Product side from Mathlib's partition generating functions -/

section ProdSide
open PowerSeries.WithPiTopology Filter Topology

theorem prod_side (p : ℕ → Prop) [DecidablePred p] (n : ℕ) :
    π n (PowerSeries.mk fun m => ((Nat.Partition.restricted m p).card : ℤ)) * π n (Eu p n) = 1 := by
  have hp := Nat.Partition.hasProd_powerSeriesMk_card_restricted ℤ p
  have ht := (PowerSeries.WithPiTopology.tendsto_iff_coeff_tendsto ℤ _ _ _).mp hp
  set a := PowerSeries.mk fun m => ((Nat.Partition.restricted m p).card : ℤ)
  set f : ℕ → A := fun i => if p (i + 1) then ∑' j : ℕ, X ^ ((i + 1) * j) else 1
  have hev : ∀ᶠ s in atTop, ∀ m ∈ Finset.range (n + 1),
      coeff m (∏ i ∈ s, f i) = coeff m a := by
    rw [Filter.eventually_all_finset]
    intro m _
    have := ht m
    rw [nhds_discrete, tendsto_pure] at this
    exact this
  obtain ⟨s0, hs0⟩ := Filter.eventually_atTop.mp hev
  set K := s0.sup id + n + 1
  have hsub : s0 ⊆ Finset.range K := by
    intro x hx
    have : x ≤ s0.sup id := Finset.le_sup (f := id) hx
    simp only [Finset.mem_range]
    omega
  have h1 := hs0 (Finset.range K) hsub
  have e1 : π n a = π n (∏ i ∈ Finset.range K, f i) :=
    pi_eq_iff.mpr (fun m hm => (h1 m (by simp; omega)).symm)
  rw [e1, ← Eu_stable p (show n ≤ K by omega), ← map_mul, Eu, ← Finset.prod_mul_distrib,
    Finset.prod_eq_one, map_one]
  intro i _
  simp only [f]
  split_ifs
  · simp_rw [pow_mul]
    exact tsum_pow_mul_one_sub_of_constantCoeff_eq_zero (by simp)
  · simp

end ProdSide

end RRglue

namespace RRglue

open PowerSeries QseriesFormalization PartII.Ch08 PartI.Ch03

abbrev F := FractionRing A

noncomputable abbrev ι : A →+* F := algebraMap A F

theorem ι_inj : Function.Injective ι := IsFractionRing.injective A F

theorem x_ne : ι X ≠ 0 := by
  intro h
  apply X_ne_zero (R := ℤ)
  exact ι_inj (by rw [h, map_zero])

theorem map_gB {R T : Type*} [CommSemiring R] [CommSemiring T] (f : R →+* T) (q : R) :
    ∀ n k, f (gaussianBinom q n k) = gaussianBinom (f q) n k
  | 0, 0 => by simp [gaussianBinom]
  | 0, k + 1 => by simp [gaussianBinom]
  | n + 1, 0 => by simp [gaussianBinom]
  | n + 1, k + 1 => by simp [gaussianBinom, map_gB f q n]

theorem map_qPoch {R T : Type*} [CommRing R] [CommRing T] (f : R →+* T) (a q : R) (n : ℕ) :
    f (qPoch a q n) = qPoch (f a) (f q) n := by
  rw [qPoch_eq_prod, qPoch_eq_prod, map_prod]
  simp

theorem map_bilateral {R T : Type*} [CommSemiring R] [CommSemiring T] (f : R →+* T)
    (g : ℤ → R) (B : ℕ) : f (bilateralSum g B) = bilateralSum (fun j => f (g j)) B := by
  induction B with
  | zero => rfl
  | succ B ih =>
    show f (bilateralSum g B + (g (B + 1 : ℤ) + g (-(B + 1 : ℤ)))) = _
    rw [map_add, map_add, ih]
    rfl

theorem bil_Icc {R : Type*} [CommSemiring R] (g : ℤ → R) (B : ℕ) :
    bilateralSum g B = ∑ j ∈ Finset.Icc (-(B : ℤ)) B, g j := by
  induction B with
  | zero => simp [bilateralSum]
  | succ B ih =>
    have hs : Finset.Icc (-((B + 1 : ℕ) : ℤ)) ((B + 1 : ℕ) : ℤ) =
        insert ((B : ℤ) + 1) (insert (-((B : ℤ) + 1)) (Finset.Icc (-(B : ℤ)) B)) := by
      ext x
      simp only [Finset.mem_Icc, Finset.mem_insert]
      push_cast
      omega
    rw [hs, Finset.sum_insert (by simp; omega), Finset.sum_insert (by simp), ← ih]
    show bilateralSum g B + (g ((B : ℤ) + 1) + g (-((B : ℤ) + 1))) = _
    ring

theorem natSum_range {R : Type*} [CommSemiring R] (g : ℕ → R) (K : ℕ) :
    natSum g K = ∑ k ∈ Finset.range (K + 1), g k := by
  induction K with
  | zero => simp [natSum]
  | succ K ih =>
    rw [Finset.sum_range_succ, ← ih]
    rfl

theorem range_Icc {R : Type*} [AddCommMonoid R] (g : ℤ → R) (m : ℕ) :
    ∑ k ∈ Finset.range (2 * m + 1), g ((k : ℤ) - m) = ∑ l ∈ Finset.Icc (-(m : ℤ)) m, g l := by
  refine Finset.sum_nbij' (fun k => (k : ℤ) - m) (fun l => (l + m).toNat) ?_ ?_ ?_ ?_ ?_
  · intro k hk
    simp only [Finset.mem_coe, Finset.mem_range, Finset.mem_Icc] at hk ⊢
    omega
  · intro l hl
    simp only [Finset.mem_coe, Finset.mem_range, Finset.mem_Icc] at hl ⊢
    omega
  · intro k _
    omega
  · intro l hl
    simp only [Finset.mem_coe, Finset.mem_range, Finset.mem_Icc] at hl ⊢
    omega
  · intro k _
    rfl

theorem neg_one_zpow_eq (j : ℤ) : ((-1 : F) ^ j) = (-1) ^ j.natAbs := by
  rcases Int.natAbs_eq j with h | h
  · conv_lhs => rw [h]
    exact zpow_natCast _ _
  · conv_lhs => rw [h]
    rw [zpow_neg, zpow_natCast, ← inv_pow, inv_neg_one]

theorem zpow_toNat (y : F) {e : ℤ} (he : 0 ≤ e) : y ^ e = y ^ e.toNat := by
  conv_lhs => rw [← Int.toNat_of_nonneg he]
  exact zpow_natCast y _

/-! ### Exponent arithmetic -/

theorem two_dvd_l (l : ℤ) : 2 ∣ l * (l - 1) := (Int.even_mul_pred_self l).two_dvd

theorem two_dvd_v (j : ℤ) : 2 ∣ j * (5 * j + 1) := by
  obtain ⟨k, hk⟩ := two_dvd_l j
  exact ⟨k + 2 * j * j + j, by linear_combination hk⟩

theorem DE_two (a : ℕ) (j : ℤ) :
    2 * DFiniteExponent a j = j * (5 * j + 1) - 4 * (a : ℤ) * j := by
  unfold DFiniteExponent
  rw [mul_sub, Int.mul_ediv_cancel' (two_dvd_v j)]
  ring

theorem DE_ge (a : ℕ) (ha : a ≤ 1) (j : ℤ) : |j| ≤ DFiniteExponent a j := by
  have h := DE_two a j
  rcases (show a = 0 ∨ a = 1 by omega) with rfl | rfl <;> push_cast at h <;>
  rcases (show j ≤ -1 ∨ j = 0 ∨ 1 ≤ j by omega) with hj | rfl | hj
  all_goals first
    | (rw [abs_of_neg (by omega)]; nlinarith)
    | (simp at h ⊢; omega)
    | (rw [abs_of_pos (by omega)]; nlinarith)

theorem DE_nonneg (a : ℕ) (ha : a ≤ 1) (j : ℤ) : 0 ≤ DFiniteExponent a j :=
  le_trans (abs_nonneg j) (DE_ge a ha j)

/-- If the exponent is at most `n`, then `|j| ≤ n`. -/
theorem small_j (a : ℕ) (ha : a ≤ 1) {n : ℕ} {j : ℤ} (h : (DFiniteExponent a j).toNat ≤ n) :
    |j| ≤ n := by
  have h1 := DE_ge a ha j
  have h2 := DE_nonneg a ha j
  omega

/-- The theta series `Σ_{|j| ≤ B} (-1)^j q^(DFiniteExponent a j)`. -/
noncomputable def Θ (a B : ℕ) : A :=
  ∑ j ∈ Finset.Icc (-(B : ℤ)) B, (-1) ^ j.natAbs * X ^ (DFiniteExponent a j).toNat

theorem pi_theta_term (a : ℕ) (ha : a ≤ 1) {n : ℕ} {j : ℤ} (hj : (n : ℤ) < |j|) :
    π n ((-1) ^ j.natAbs * X ^ (DFiniteExponent a j).toNat) = 0 := by
  rw [map_mul, pi_X_pow, mul_zero]
  by_contra hc
  have := small_j a ha (n := n) (j := j) (by omega)
  omega

theorem Θ_stable (a : ℕ) (ha : a ≤ 1) {n B : ℕ} (hB : n ≤ B) : π n (Θ a B) = π n (Θ a n) := by
  unfold Θ
  rw [map_sum, map_sum]
  symm
  apply Finset.sum_subset
  · intro x hx
    simp only [Finset.mem_Icc] at hx ⊢
    omega
  · intro x hx hx'
    simp only [Finset.mem_Icc, not_and_or, not_le] at hx hx'
    exact pi_theta_term a ha (by rcases hx' with h | h <;> rw [abs_eq_max_neg] <;> omega)

/-! ### Sum side: `(q;q)_∞ H_a = Θ_a` modulo `q^(n+1)` -/

noncomputable def Ez (a N : ℕ) : A :=
  ∑ j ∈ Finset.range (N + 1), X ^ (j ^ 2 + a * j) * gaussianBinom (X : A) (N - j) j

noncomputable def dt (a N : ℕ) (j : ℤ) : A :=
  (-1) ^ j.natAbs * X ^ (DFiniteExponent a j).toNat *
    (if 0 ≤ DFiniteLower a N j then gaussianBinom (X : A) (N + a) (DFiniteLower a N j).toNat
      else 0)

theorem E_tr (a N : ℕ) : EFinite (ι X) a N = ι (Ez a N) := by
  simp [EFinite, Ez, map_sum, map_mul, map_pow, map_gB]

theorem D_tr (a : ℕ) (ha : a ≤ 1) (N : ℕ) :
    DFinite (ι X) a N = ι (∑ j ∈ Finset.Icc (-(DFiniteBound a N : ℤ)) (DFiniteBound a N),
      dt a N j) := by
  rw [← bil_Icc, map_bilateral, DFinite]
  congr 1
  funext j
  unfold DFiniteTerm gaussianBinomIntLower dt
  rw [neg_one_zpow_eq, zpow_toNat _ (DE_nonneg a ha j)]
  split_ifs <;> simp [map_gB]

theorem sum_side (a : ℕ) (ha : a ≤ 1) (n : ℕ)
    (hE : ∀ N, EFinite (ι X) a N = DFinite (ι X) a N) :
    π n (H a) * π n (qPochhammer (X : A) n) = π n (Θ a n) := by
  set N := 8 * n + 8 with hN
  have h := hE N
  rw [E_tr, D_tr a ha] at h
  have h' := ι_inj h
  -- the Schur side
  have hE1 : π n (H a) = π n (Ez a N) := by
    rw [pi_H a (show n < N + 1 by omega), S, Ez, map_sum, map_sum]
    refine Finset.sum_congr rfl (fun j hj => ?_)
    simp only [Finset.mem_range] at hj
    rw [show j ^ 2 + a * j = j * (j + a) by ring]
    by_cases hjn : n < j * (j + a)
    · rw [pi_X_pow_mul hjn, pi_X_pow_mul hjn]
    · have hjn' : j ≤ n := by nlinarith
      have g1 := pi_gauss_schur (n := n) (N := N) (j := j) (by omega)
      have g2 := congrArg (π n) (P_mul_Pinv j)
      rw [map_mul, map_one] at g2
      have hu := isUnit_pi_qP 1 n j le_rfl
      simp only [pow_one] at hu
      have : π n (Pinv j) = π n (gaussianBinom (X : A) (N - j) j) := by
        apply hu.mul_left_cancel
        linear_combination g2 - g1
      rw [map_mul, map_mul, this]
  rw [hE1, h', ← map_mul, Finset.sum_mul, map_sum]
  -- the alternating side
  have hD : ∀ j ∈ Finset.Icc (-(DFiniteBound a N : ℤ)) (DFiniteBound a N),
      π n (dt a N j * qPochhammer (X : A) n) =
        π n ((-1) ^ j.natAbs * X ^ (DFiniteExponent a j).toNat) := by
    intro j _
    unfold dt
    by_cases hjn : n < (DFiniteExponent a j).toNat
    · have z1 : π n ((-1) ^ j.natAbs * (X : A) ^ (DFiniteExponent a j).toNat) = 0 := by
        rw [map_mul, pi_X_pow hjn, mul_zero]
      rw [map_mul, map_mul, z1]
      simp
    · have hj := small_j a ha (n := n) (j := j) (by omega)
      have hL0 : 0 ≤ DFiniteLower a N j := by
        unfold DFiniteLower
        rw [abs_le] at hj
        omega
      have hL1 : n ≤ (DFiniteLower a N j).toNat := by
        unfold DFiniteLower
        rw [abs_le] at hj
        omega
      have hL2 : n + (DFiniteLower a N j).toNat ≤ N + a := by
        unfold DFiniteLower
        rw [abs_le] at hj
        omega
      rw [if_pos hL0]
      have g := pi_gauss (d := 1) le_rfl hL1 hL2
      simp only [pow_one] at g
      rw [map_mul, map_mul, mul_assoc, g, mul_one]
  rw [Finset.sum_congr rfl hD, ← map_sum]
  exact Θ_stable a ha (show n ≤ DFiniteBound a N by unfold DFiniteBound; omega)

/-! ### Product side of the theta series: the finite Jacobi triple product -/

theorem jtp_side (a r : ℕ) (har : (a = 0 ∧ r = 3) ∨ (a = 1 ∧ r = 1)) (n : ℕ) :
    π n (qPoch ((X : A) ^ r) (X ^ 5) (2 * n + 2) * qPoch ((X : A) ^ (5 - r)) (X ^ 5) (2 * n + 2)) *
      π n (qPochhammer ((X : A) ^ 5) n) = π n (Θ a n) := by
  have ha : a ≤ 1 := by omega
  have hr : r ≤ 5 := by omega
  set m := 2 * n + 2 with hm
  have hz : (ι X) ^ r ≠ 0 := pow_ne_zero _ x_ne
  have hq : (ι X) ^ 5 ≠ 0 := pow_ne_zero _ x_ne
  have h := finite_jacobi_triple_product ((ι X) ^ 5) ((ι X) ^ r) hz hq m
  have hzq : ((ι X) ^ r)⁻¹ * (ι X) ^ 5 = (ι X) ^ (5 - r) := by
    rw [show (ι X) ^ 5 = (ι X) ^ r * (ι X) ^ (5 - r) by rw [← pow_add]; congr 1; omega]
    rw [inv_mul_cancel_left₀ hz]
  rw [hzq] at h
  -- right-hand side as an image of a power series
  set J : ℤ → A := fun l => gaussianBinom ((X : A) ^ 5) (2 * m) (l + m).toNat *
    ((-1) ^ l.natAbs * X ^ (DFiniteExponent a l).toNat) with hJ
  have hR : finiteJTPRHS ((ι X) ^ 5) ((ι X) ^ r) m = ι (∑ l ∈ Finset.Icc (-(m : ℤ)) m, J l) := by
    rw [finiteJTPRHS, natSum_range, ← range_Icc, map_sum]
    refine Finset.sum_congr rfl (fun k _ => ?_)
    simp only [finiteJTPSummand, hJ]
    set l : ℤ := (k : ℤ) - m with hl
    have hkl : (l + m).toNat = k := by omega
    rw [hkl]
    have hT : 0 ≤ l * (l - 1) / 2 := by
      have : 0 ≤ l * (l - 1) := by
        rcases (show l ≤ 0 ∨ 1 ≤ l by omega) with h | h <;> nlinarith
      exact Int.ediv_nonneg this (by norm_num)
    have hexp : 5 * (l * (l - 1) / 2) + (r : ℤ) * l = DFiniteExponent a l := by
      have h1 := DE_two a l
      have h2 := Int.mul_ediv_cancel' (two_dvd_l l)
      rcases har with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> push_cast at h1 ⊢ <;> linarith
    have e2 : (-(ι X ^ r)) ^ l = (-1) ^ l.natAbs * (ι X) ^ ((r : ℤ) * l) := by
      rw [neg_eq_neg_one_mul, mul_zpow, neg_one_zpow_eq, ← zpow_natCast (ι X) r, ← zpow_mul]
    have e1 : (ι X ^ 5) ^ (l * (l - 1) / 2).toNat = (ι X) ^ ((5 : ℤ) * (l * (l - 1) / 2)) := by
      rw [← zpow_natCast, Int.toNat_of_nonneg hT, ← zpow_natCast (ι X) 5, ← zpow_mul]
      norm_num
    have e3 : (ι X) ^ ((5 : ℤ) * (l * (l - 1) / 2)) * (ι X) ^ ((r : ℤ) * l) =
        (ι X) ^ (DFiniteExponent a l).toNat := by
      rw [← zpow_add₀ x_ne, hexp, zpow_toNat _ (DE_nonneg a ha l)]
    rw [e1, e2]
    simp only [map_mul, map_pow, map_neg, map_one, map_gB]
    rw [← e3]
    ring
  have m1 := map_qPoch ι ((X : A) ^ r) (X ^ 5) m
  have m2 := map_qPoch ι ((X : A) ^ (5 - r)) (X ^ 5) m
  simp only [map_pow] at m1 m2
  rw [hR, ← m1, ← m2, ← map_mul] at h
  have h' := ι_inj h
  rw [h', ← map_mul, Finset.sum_mul, map_sum]
  have hD : ∀ l ∈ Finset.Icc (-(m : ℤ)) m,
      π n (J l * qPochhammer ((X : A) ^ 5) n) =
        π n ((-1) ^ l.natAbs * X ^ (DFiniteExponent a l).toNat) := by
    intro l hl
    simp only [Finset.mem_Icc] at hl
    simp only [hJ]
    by_cases hjn : n < (DFiniteExponent a l).toNat
    · have z1 : π n ((-1) ^ l.natAbs * (X : A) ^ (DFiniteExponent a l).toNat) = 0 := by
        rw [map_mul, pi_X_pow hjn, mul_zero]
      rw [map_mul, map_mul, z1]
      simp
    · have hj := small_j a ha (n := n) (j := l) (by omega)
      rw [abs_le] at hj
      have g := pi_gauss (d := 5) (by norm_num) (n := n) (M := 2 * m) (k := (l + m).toNat)
        (by omega) (by omega)
      rw [map_mul, map_mul, mul_right_comm, g, one_mul]
  rw [Finset.sum_congr rfl hD, ← map_sum]
  exact Θ_stable a ha (show n ≤ m by omega)

/-! ### Assembly -/

theorem combine {Q : Type*} [CommRing Q] {g h u v θ : Q} (hv : IsUnit v) (h1 : g * u = 1)
    (h2 : h * (u * v) = θ) (h3 : v = θ) : h = g := by
  have hhu : h * u = 1 := by
    apply hv.mul_left_cancel
    linear_combination h2 - h3
  linear_combination (-h) * h1 + g * hhu

/-- Rogers-Ramanujan, both identities, in the form `G = H` coefficientwise. -/
theorem RR (a r : ℕ) (har : (a = 0 ∧ r = 3) ∨ (a = 1 ∧ r = 1))
    (p : ℕ → Prop) [DecidablePred p]
    (hp : ∀ i, p i ↔ ¬ (i % 5 = 5 % 5 ∨ i % 5 = r % 5 ∨ i % 5 = (5 - r) % 5))
    (hE : ∀ N, EFinite (ι X) a N = DFinite (ι X) a N) :
    H a = PowerSeries.mk fun m => ((Nat.Partition.restricted m p).card : ℤ) := by
  have ha : a ≤ 1 := by omega
  have hr1 : 1 ≤ r := by omega
  have hr : r ≤ 5 := by omega
  refine ext_pi (fun n => ?_)
  let q : ℕ → Prop := fun i => ¬ p i
  have hsplit : qPochhammer (X : A) n = Eu p n * Eu q n := by
    rw [← Eu_true, ← Eu_or p q (by intro i; simp [q])]
    exact Eu_congr _ _ (by intro i; simp only [q, true_iff]; tauto) n
  have hq : Eu q n = Eu (fun i => i % 5 = 5 % 5) n * (Eu (fun i => i % 5 = r % 5) n *
      Eu (fun i => i % 5 = (5 - r) % 5) n) := by
    rw [← Eu_or (fun i => i % 5 = r % 5) (fun i => i % 5 = (5 - r) % 5)
      (by intro i; rcases har with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> omega), ← Eu_or _ _
      (by intro i; rcases har with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> omega)]
    apply Eu_congr
    intro i
    simp only [q, hp, not_not]
  have hj := jtp_side a r har n
  rw [map_mul, block r hr1 hr, block (5 - r) (by omega) (by omega),
    Eu_stable _ (show n ≤ 5 * (2 * n + 2) by omega),
    Eu_stable _ (show n ≤ 5 * (2 * n + 2) by omega), qPochhammer_X_pow,
    block 5 (by norm_num) le_rfl, Eu_stable _ (show n ≤ 5 * n by omega)] at hj
  have hs := sum_side a ha n hE
  rw [hsplit, map_mul] at hs
  refine combine (isUnit_pi_of_cc (constantCoeff_Eu q n)) (prod_side p n) hs ?_
  rw [← hj, hq, map_mul, map_mul]
  ring

end RRglue

namespace RRglue

open PowerSeries QseriesFormalization OMA.S_oeis_a264595

theorem G_eq_H : ∀ i, G (i + 1) = H i ∧ G (i + 2) = H (i + 1)
  | 0 => by
    refine ⟨?_, ?_⟩
    · exact (RR 0 3 (Or.inl ⟨rfl, rfl⟩) (fun i => i % 5 = 1 ∨ i % 5 = 4)
        (by intro i; constructor <;> intro h <;> omega)
        (PartII.Ch08.EFinite_eq_DFinite_a0 _)).symm
    · exact (RR 1 1 (Or.inr ⟨rfl, rfl⟩) (fun i => i % 5 = 2 ∨ i % 5 = 3)
        (by intro i; constructor <;> intro h <;> omega)
        (PartII.Ch08.EFinite_eq_DFinite_a1 _)).symm
  | i + 1 => by
    obtain ⟨h1, h2⟩ := G_eq_H i
    refine ⟨h2, ?_⟩
    show G (i + 3) = H (i + 2)
    rw [G, h1, h2, H_rec]
    ext n
    rw [coeff_mk, coeff_X_pow_mul]

theorem main' : ∀ i : ℕ, 1 ≤ i → ∃ R : PowerSeries ℤ, G i = 1 + X ^ i * R := by
  intro i hi
  obtain ⟨c, rfl⟩ : ∃ c, i = c + 1 := ⟨i - 1, by omega⟩
  rw [(G_eq_H c).1]
  exact H_one_add c

end RRglue

theorem OMA.solution : type_of% @OMA.S_oeis_a264595.main := RRglue.main'
