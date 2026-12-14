import OMAStatements.S_mo_464215
import Mathlib

/-!
# Proof of MathOverflow 464215: Classification-free McKay correspondence

Proof outline (the `Fin`-indexed sums of the statement are bridged to Mathlib's `Finset` sums):
1. Pure-integer clearing-of-denominators identity for the extended Tits quadratic form:
   `2 D² · twoTits M.adj x = ∑_{i,j} adj(i,j) d_i d_j (y_i - y_j)²` where `D = ∏ d_k`,
   `y_i = (D / d_i) x_i`. This immediately gives positive semidefiniteness, 1-dimensional
   radical spanned by `M.dim`, failure of positive definiteness on `Q̃`, and strict positive
   definiteness on the restricted McKay quiver `Q` (deleting the trivial irrep `0`).
2. Connectedness of `Q`: if `0` has a unique neighbor, short-circuit detours through `0`;
   if `0` has two distinct neighbors, walk induction forces `d_i = 1` for all `i`, and the
   handshaking parity lemma forbids disconnecting `Q`.
3. Simply-lacedness, acyclicity, max degree `≤ 3`, and at most one branch vertex via a
   unified `Nodup` ordered-edge lower bound on `twoTits`.
4. Concrete witnesses for `C_3 ⊂ SU(2)` (`A_2`), `Q_8 ⊂ SU(2)` (`D_4`, sharp degree 3),
   and `2T = SL_2(𝔽_3) ⊂ SU(2)` (`E_6`, order 24).
-/

namespace MO464215Proof

open OMA.S_mo_464215

open Finset

lemma sN {n : Nat} (f : Fin n → Nat) : finSumNat n f = ∑ i, f i := by
  induction n with | zero => rfl | succ n ih => rw [finSumNat, ih, Fin.sum_univ_castSucc]; rfl

lemma sI {n : Nat} (f : Fin n → Int) : finSumInt n f = ∑ i, f i := by
  induction n with | zero => rfl | succ n ih => rw [finSumInt, ih, Fin.sum_univ_castSucc]; rfl

lemma finSumNat_congr {n : Nat} {f g : Fin n → Nat} (h : ∀ i, f i = g i) :
    finSumNat n f = finSumNat n g := congrArg _ (funext h)

lemma finSumNat_zero (n : Nat) : finSumNat n (fun _ => 0) = 0 := by simp [sN]

lemma finSumNat_add {n : Nat} (f g : Fin n → Nat) :
    finSumNat n (fun i => f i + g i) = finSumNat n f + finSumNat n g := by simp [sN, sum_add_distrib]

lemma finSumNat_mul_left {n : Nat} (c : Nat) (f : Fin n → Nat) :
    finSumNat n (fun i => c * f i) = c * finSumNat n f := by simp [sN, mul_sum]

lemma finSumNat_succ_zero {n : Nat} (f : Fin (n + 1) → Nat) :
    finSumNat (n + 1) f = f ⟨0, Nat.zero_lt_succ n⟩ + finSumNat n (fun i => f i.succ) := by
  simp [sN, Fin.sum_univ_succ]

lemma finSumNat_ge_elem {n : Nat} (f : Fin n → Nat) (k : Fin n) :
    f k ≤ finSumNat n f := sN f ▸ single_le_sum (by simp) (mem_univ k)

lemma finSumNat_ge_two {n : Nat} (f : Fin n → Nat) {a b : Fin n} (hab : a ≠ b) :
    f a + f b ≤ finSumNat n f := by rw [sN, ← sum_pair hab]; exact sum_le_sum_of_subset (subset_univ _)

lemma finSumNat_ge_three {n : Nat} (f : Fin n → Nat) {a b c : Fin n}
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    f a + f b + f c ≤ finSumNat n f := by
  have := sum_le_sum_of_subset (f := f) (subset_univ {a, b, c})
  rw [sum_insert (by simp [hab, hac]), sum_pair hbc] at this; rw [sN]; omega

lemma finSumNat_symm_diag_even {n : Nat} (f : Fin n → Fin n → Nat)
    (hsym : ∀ i j, f i j = f j i) (hdiag : ∀ i, f i i = 0) :
    ∃ k, finSumNat n (fun i => finSumNat n (fun j => f i j)) = 2 * k := by
  refine ⟨∑ i, ∑ j, if i < j then f i j else 0, ?_⟩
  simp only [sN, two_mul]; nth_rw 2 [sum_comm]; rw [← sum_add_distrib]
  refine sum_congr rfl fun i _ => ?_; rw [← sum_add_distrib]
  refine sum_congr rfl fun j _ => ?_
  rcases lt_trichotomy i j with h | rfl | h
  · simp [h, lt_asymm h]
  · simp [hdiag]
  · simp [h, lt_asymm h, hsym j i]

lemma finSumNat_cast_int {n : Nat} (f : Fin n → Nat) :
    (finSumNat n f : Int) = finSumInt n (fun i => (f i : Int)) := by simp [sN, sI]

lemma finSumInt_congr {n : Nat} {f g : Fin n → Int} (h : ∀ i, f i = g i) :
    finSumInt n f = finSumInt n g := congrArg _ (funext h)

lemma finSumInt_zero (n : Nat) : finSumInt n (fun _ => 0) = 0 := by simp [sI]

lemma finSumInt_add {n : Nat} (f g : Fin n → Int) :
    finSumInt n (fun i => f i + g i) = finSumInt n f + finSumInt n g := by simp [sI, sum_add_distrib]

lemma finSumInt_sub {n : Nat} (f g : Fin n → Int) :
    finSumInt n (fun i => f i - g i) = finSumInt n f - finSumInt n g := by simp [sI]

lemma finSumInt_mul_left {n : Nat} (c : Int) (f : Fin n → Int) :
    finSumInt n (fun i => c * f i) = c * finSumInt n f := by simp [sI, mul_sum]

lemma finSumInt_mul_right {n : Nat} (f : Fin n → Int) (c : Int) :
    finSumInt n (fun i => f i * c) = finSumInt n f * c := by simp [sI, sum_mul]

lemma finSumInt_comm {m n : Nat} (f : Fin m → Fin n → Int) :
    finSumInt m (fun i => finSumInt n (fun j => f i j)) =
    finSumInt n (fun j => finSumInt m (fun i => f i j)) := by simp only [sI]; exact sum_comm

lemma finSumInt_nonneg {n : Nat} {f : Fin n → Int} (h : ∀ i, 0 ≤ f i) :
    0 ≤ finSumInt n f := sI f ▸ sum_nonneg fun i _ => h i

lemma finSumInt_le_finSumInt {n : Nat} {f g : Fin n → Int} (h : ∀ i, f i ≤ g i) :
    finSumInt n f ≤ finSumInt n g := by simp only [sI]; exact sum_le_sum fun i _ => h i

lemma finSumInt_eq_zero_of_nonneg {n : Nat} {f : Fin n → Int}
    (hnn : ∀ i, 0 ≤ f i) (h0 : finSumInt n f = 0) : ∀ i, f i = 0 := by
  exact fun i => (sum_eq_zero_iff_of_nonneg fun i _ => hnn i).1 (sI f ▸ h0) i (mem_univ i)

lemma finSumInt_succ_zero {n : Nat} (f : Fin (n + 1) → Int) :
    finSumInt (n + 1) f = f ⟨0, Nat.zero_lt_succ n⟩ + finSumInt n (fun i => f i.succ) := by
  simp [sI, Fin.sum_univ_succ]

lemma finSumInt_ite_eq {n : Nat} (k : Fin n) (v : Int) :
    finSumInt n (fun i => if i = k then v else 0) = v := by simp [sI]

def finProdNat : (n : Nat) → (Fin n → Nat) → Nat
  | 0, _ => 1
  | n + 1, f => finProdNat n (fun i => f i.castSucc) * f ⟨n, Nat.lt_succ_self n⟩

lemma pN {n : Nat} (f : Fin n → Nat) : finProdNat n f = ∏ i, f i := by
  induction n with | zero => rfl | succ n ih => rw [finProdNat, ih, Fin.prod_univ_castSucc]; rfl

lemma finProdNat_pos {n : Nat} {f : Fin n → Nat} (h : ∀ i, 0 < f i) :
    0 < finProdNat n f := pN f ▸ prod_pos fun i _ => h i

lemma finProdNat_dvd {n : Nat} (f : Fin n → Nat) (k : Fin n) :
    f k ∣ finProdNat n f := pN f ▸ dvd_prod_of_mem f (mem_univ k)

/-! ## Section 2: Core Integer Tits Quadratic Form Identity -/

lemma sq_nonneg (z : Int) : 0 ≤ z * z := by
  by_cases hz : 0 ≤ z
  · exact Int.mul_nonneg hz hz
  · have hz' : 0 ≤ -z := by omega
    have h : (-z) * (-z) = z * z := by
      rw [Int.neg_mul, Int.mul_neg, Int.neg_neg]
    rw [← h]
    exact Int.mul_nonneg hz' hz'

lemma sq_eq_zero {z : Int} (h : z * z = 0) : z = 0 := by
  rcases Int.mul_eq_zero.mp h with h1 | h1 <;> exact h1

lemma twoTits_scaled_eq {r : Nat} (M : McKayDatum r) (x : Fin (r + 1) → Int) :
    2 * ((finProdNat (r + 1) M.dim : Int) * (finProdNat (r + 1) M.dim : Int)) * twoTits M.adj x =
      finSumInt (r + 1) (fun i => finSumInt (r + 1) (fun j =>
        (M.adj i j : Int) * (M.dim i : Int) * (M.dim j : Int) *
        ((((finProdNat (r + 1) M.dim / M.dim i : Nat) : Int) * x i -
          ((finProdNat (r + 1) M.dim / M.dim j : Nat) : Int) * x j) *
         (((finProdNat (r + 1) M.dim / M.dim i : Nat) : Int) * x i -
          ((finProdNat (r + 1) M.dim / M.dim j : Nat) : Int) * x j)))) := by
  let D := finProdNat (r + 1) M.dim
  let y : Fin (r + 1) → Int := fun i => ((D / M.dim i : Nat) : Int) * x i
  change 2 * ((D : Int) * (D : Int)) * twoTits M.adj x =
    finSumInt (r + 1) (fun i => finSumInt (r + 1) (fun j =>
      (M.adj i j : Int) * (M.dim i : Int) * (M.dim j : Int) * ((y i - y j) * (y i - y j))))
  have hdy : ∀ i, (M.dim i : Int) * y i = (D : Int) * x i := by
    intro i
    have hdvd : M.dim i ∣ D := finProdNat_dvd M.dim i
    have hnat : M.dim i * (D / M.dim i) = D := Nat.mul_div_cancel' hdvd
    have hint : (M.dim i : Int) * ((D / M.dim i : Nat) : Int) = (D : Int) := by
      rw [← Int.natCast_mul, hnat]
    calc (M.dim i : Int) * y i
        = (M.dim i : Int) * (((D / M.dim i : Nat) : Int) * x i) := rfl
      _ = ((M.dim i : Int) * ((D / M.dim i : Nat) : Int)) * x i := (Int.mul_assoc _ _ _).symm
      _ = (D : Int) * x i := by rw [hint]
  have heigen : ∀ i, finSumInt (r + 1) (fun j => (M.adj i j : Int) * (M.dim j : Int)) =
                     2 * (M.dim i : Int) := by
    intro i
    have hnat := M.dim_eigen i
    have hint : (finSumNat (r + 1) (fun j => M.adj i j * M.dim j) : Int) = ((2 * M.dim i : Nat) : Int) :=
      congrArg Int.ofNat hnat
    rw [finSumNat_cast_int] at hint
    have hcongr : finSumInt (r + 1) (fun j => ((M.adj i j * M.dim j : Nat) : Int)) =
                  finSumInt (r + 1) (fun j => (M.adj i j : Int) * (M.dim j : Int)) :=
      finSumInt_congr (fun j => Int.natCast_mul _ _)
    rw [hcongr] at hint
    rw [hint]
    exact Int.natCast_mul 2 (M.dim i)
  simp only [twoTits]
  rw [Int.mul_sub]
  rw [← finSumInt_mul_left, ← finSumInt_mul_left]
  have hS1 : finSumInt (r + 1) (fun i => 2 * ((D : Int) * (D : Int)) * (2 * (x i * x i))) =
             finSumInt (r + 1) (fun i => finSumInt (r + 1) (fun j =>
               (M.adj i j : Int) * (M.dim i : Int) * (M.dim j : Int) * (y i * y i))) +
             finSumInt (r + 1) (fun i => finSumInt (r + 1) (fun j =>
               (M.adj i j : Int) * (M.dim i : Int) * (M.dim j : Int) * (y j * y j))) := by
    have hterm : ∀ i, 2 * ((D : Int) * (D : Int)) * (2 * (x i * x i)) =
        2 * (finSumInt (r + 1) (fun j =>
          (M.adj i j : Int) * (M.dim i : Int) * (M.dim j : Int) * (y i * y i))) := by
      intro i
      have hfactor : finSumInt (r + 1) (fun j =>
          (M.adj i j : Int) * (M.dim i : Int) * (M.dim j : Int) * (y i * y i)) =
          finSumInt (r + 1) (fun j => (M.adj i j : Int) * (M.dim j : Int)) *
          ((M.dim i : Int) * (y i * y i)) := by
        rw [← finSumInt_mul_right]
        apply finSumInt_congr
        intro j
        ac_rfl
      rw [hfactor, heigen i]
      have hsq : ((D : Int) * x i) * ((D : Int) * x i) =
                 ((M.dim i : Int) * y i) * ((M.dim i : Int) * y i) := by
        rw [hdy i]
      calc 2 * ((D : Int) * (D : Int)) * (2 * (x i * x i))
          = (2 * 2) * (((D : Int) * x i) * ((D : Int) * x i)) := by ac_rfl
        _ = (2 * 2) * (((M.dim i : Int) * y i) * ((M.dim i : Int) * y i)) := by rw [hsq]
        _ = 2 * (2 * (M.dim i : Int) * ((M.dim i : Int) * (y i * y i))) := by ac_rfl
    rw [finSumInt_congr hterm, finSumInt_mul_left]
    have h2 : ∀ z : Int, 2 * z = z + z := fun z => by omega
    rw [h2]
    congr 1
    rw [finSumInt_comm]
    apply finSumInt_congr; intro i
    apply finSumInt_congr; intro j
    rw [M.adj_symm j i]
    ac_rfl
  have hS2 : finSumInt (r + 1) (fun i =>
      2 * ((D : Int) * (D : Int)) * finSumInt (r + 1) (fun j => (M.adj i j : Int) * x i * x j)) =
      finSumInt (r + 1) (fun i => finSumInt (r + 1) (fun j =>
        (M.adj i j : Int) * (M.dim i : Int) * (M.dim j : Int) * (2 * (y i * y j)))) := by
    apply finSumInt_congr; intro i
    rw [← finSumInt_mul_left]
    apply finSumInt_congr; intro j
    have hxy : ((D : Int) * x i) * ((D : Int) * x j) =
               ((M.dim i : Int) * y i) * ((M.dim j : Int) * y j) := by
      rw [hdy i, hdy j]
    calc 2 * ((D : Int) * (D : Int)) * ((M.adj i j : Int) * x i * x j)
        = 2 * (M.adj i j : Int) * (((D : Int) * x i) * ((D : Int) * x j)) := by ac_rfl
      _ = 2 * (M.adj i j : Int) * (((M.dim i : Int) * y i) * ((M.dim j : Int) * y j)) := by rw [hxy]
      _ = (M.adj i j : Int) * (M.dim i : Int) * (M.dim j : Int) * (2 * (y i * y j)) := by ac_rfl
  rw [hS1, hS2]
  rw [← finSumInt_add, ← finSumInt_sub]
  apply finSumInt_congr; intro i
  rw [← finSumInt_add, ← finSumInt_sub]
  apply finSumInt_congr; intro j
  have hdiff : (y i - y j) * (y i - y j) = y i * y i + y j * y j - 2 * (y i * y j) := by
    have h1 : (y i - y j) * (y i - y j) = y i * y i - y i * y j - (y j * y i - y j * y j) := by
      rw [Int.sub_mul, Int.mul_sub, Int.mul_sub]
    have h2 : y j * y i = y i * y j := Int.mul_comm _ _
    have h3 : 2 * (y i * y j) = y i * y j + y i * y j := by omega
    rw [h1, h2, h3]
    omega
  rw [hdiff, Int.mul_sub, Int.mul_add]

lemma ext_twoTits_nonneg {r : Nat} (M : McKayDatum r) (x : Fin (r + 1) → Int) :
    0 ≤ twoTits M.adj x := by
  have hid := twoTits_scaled_eq M x
  have hDpos : 0 < finProdNat (r + 1) M.dim := finProdNat_pos M.dim_pos
  have hCpos : (0 : Int) < 2 * ((finProdNat (r + 1) M.dim : Int) * (finProdNat (r + 1) M.dim : Int)) := by
    have h1 : (0 : Int) < (finProdNat (r + 1) M.dim : Int) := by omega
    have h2 : (0 : Int) < (finProdNat (r + 1) M.dim : Int) * (finProdNat (r + 1) M.dim : Int) :=
      Int.mul_pos h1 h1
    omega
  have hrhs : 0 ≤ finSumInt (r + 1) (fun i => finSumInt (r + 1) (fun j =>
      (M.adj i j : Int) * (M.dim i : Int) * (M.dim j : Int) *
      ((((finProdNat (r + 1) M.dim / M.dim i : Nat) : Int) * x i -
        ((finProdNat (r + 1) M.dim / M.dim j : Nat) : Int) * x j) *
       (((finProdNat (r + 1) M.dim / M.dim i : Nat) : Int) * x i -
        ((finProdNat (r + 1) M.dim / M.dim j : Nat) : Int) * x j)))) := by
    apply finSumInt_nonneg; intro i
    apply finSumInt_nonneg; intro j
    exact Int.mul_nonneg (Int.mul_nonneg (Int.mul_nonneg (Int.natCast_nonneg _)
      (Int.natCast_nonneg _)) (Int.natCast_nonneg _)) (sq_nonneg _)
  rw [← hid] at hrhs
  by_cases hneg : 0 ≤ twoTits M.adj x
  · exact hneg
  · have hpos : 0 < 2 * ((finProdNat (r + 1) M.dim : Int) * (finProdNat (r + 1) M.dim : Int)) *
        (-twoTits M.adj x) := Int.mul_pos hCpos (by omega)
    rw [Int.mul_neg] at hpos
    omega

lemma reachable_const {n : Nat} {adj : Fin n → Fin n → Nat} {y : Fin n → Int}
    (hstep : ∀ i j, 0 < adj i j → y i = y j) {i j : Fin n} (hr : Reachable adj i j) :
    y i = y j := by
  induction hr with
  | refl _ => rfl
  | step hadj _ ih => exact (hstep _ _ hadj).trans ih

lemma ext_twoTits_eq_zero_iff {r : Nat} (M : McKayDatum r) (x : Fin (r + 1) → Int) :
    twoTits M.adj x = 0 ↔ ∀ i j, x i * (M.dim j : Int) = x j * (M.dim i : Int) := by
  let D := finProdNat (r + 1) M.dim
  let y : Fin (r + 1) → Int := fun i => ((D / M.dim i : Nat) : Int) * x i
  have hDnat : 0 < D := finProdNat_pos M.dim_pos
  have hDpos : (0 : Int) < (D : Int) := by omega
  have hdy : ∀ i, (M.dim i : Int) * y i = (D : Int) * x i := by
    intro i
    have hnat : M.dim i * (D / M.dim i) = D := Nat.mul_div_cancel' (finProdNat_dvd M.dim i)
    have hint : (M.dim i : Int) * ((D / M.dim i : Nat) : Int) = (D : Int) := by
      rw [← Int.natCast_mul, hnat]
    calc (M.dim i : Int) * y i
        = ((M.dim i : Int) * ((D / M.dim i : Nat) : Int)) * x i := (Int.mul_assoc _ _ _).symm
      _ = (D : Int) * x i := by rw [hint]
  have hid : 2 * ((D : Int) * (D : Int)) * twoTits M.adj x =
      finSumInt (r + 1) (fun i => finSumInt (r + 1) (fun j =>
        (M.adj i j : Int) * (M.dim i : Int) * (M.dim j : Int) * ((y i - y j) * (y i - y j)))) :=
    twoTits_scaled_eq M x
  constructor
  · intro h0
    rw [h0, Int.mul_zero] at hid
    have houter : ∀ i, finSumInt (r + 1) (fun j =>
        (M.adj i j : Int) * (M.dim i : Int) * (M.dim j : Int) * ((y i - y j) * (y i - y j))) = 0 :=
      finSumInt_eq_zero_of_nonneg
        (fun i => finSumInt_nonneg (fun j =>
          Int.mul_nonneg (Int.mul_nonneg (Int.mul_nonneg (Int.natCast_nonneg _) (Int.natCast_nonneg _))
            (Int.natCast_nonneg _)) (sq_nonneg _)))
        hid.symm
    have hstep : ∀ i j, 0 < M.adj i j → y i = y j := by
      intro i j hadj
      have hterm := finSumInt_eq_zero_of_nonneg
        (fun k => Int.mul_nonneg (Int.mul_nonneg (Int.mul_nonneg (Int.natCast_nonneg _) (Int.natCast_nonneg _))
          (Int.natCast_nonneg _)) (sq_nonneg _))
        (houter i) j
      have hdi : 0 < M.dim i := M.dim_pos i
      have hdj : 0 < M.dim j := M.dim_pos j
      have hpos : (0 : Int) < (M.adj i j : Int) * (M.dim i : Int) * (M.dim j : Int) :=
        Int.mul_pos (Int.mul_pos (by omega) (by omega)) (by omega)
      have hsq0 : (y i - y j) * (y i - y j) = 0 := by
        rcases Int.mul_eq_zero.mp hterm with h1 | h1
        · omega
        · exact h1
      have hdiff0 := sq_eq_zero hsq0
      omega
    intro i j
    have hy : y i = y j := reachable_const hstep (M.connected i j)
    have hmul : (D : Int) * (x i * (M.dim j : Int)) = (D : Int) * (x j * (M.dim i : Int)) := by
      calc (D : Int) * (x i * (M.dim j : Int))
          = ((D : Int) * x i) * (M.dim j : Int) := (Int.mul_assoc _ _ _).symm
        _ = ((M.dim i : Int) * y i) * (M.dim j : Int) := by rw [hdy i]
        _ = ((M.dim j : Int) * y j) * (M.dim i : Int) := by rw [hy]; ac_rfl
        _ = ((D : Int) * x j) * (M.dim i : Int) := by rw [hdy j]
        _ = (D : Int) * (x j * (M.dim i : Int)) := Int.mul_assoc _ _ _
    have hDne : (D : Int) ≠ 0 := by omega
    exact Int.eq_of_mul_eq_mul_left hDne hmul
  · intro hprop
    have hy : ∀ i j, y i = y j := by
      intro i j
      have hmul : ((M.dim i : Int) * (M.dim j : Int)) * y i =
                  ((M.dim i : Int) * (M.dim j : Int)) * y j := by
        calc ((M.dim i : Int) * (M.dim j : Int)) * y i
            = ((M.dim i : Int) * y i) * (M.dim j : Int) := by ac_rfl
          _ = ((D : Int) * x i) * (M.dim j : Int) := by rw [hdy i]
          _ = (D : Int) * (x i * (M.dim j : Int)) := Int.mul_assoc _ _ _
          _ = (D : Int) * (x j * (M.dim i : Int)) := by rw [hprop i j]
          _ = ((D : Int) * x j) * (M.dim i : Int) := (Int.mul_assoc _ _ _).symm
          _ = ((M.dim j : Int) * y j) * (M.dim i : Int) := by rw [hdy j]
          _ = ((M.dim i : Int) * (M.dim j : Int)) * y j := by ac_rfl
      have hdi : 0 < M.dim i := M.dim_pos i
      have hdj : 0 < M.dim j := M.dim_pos j
      have hne : (M.dim i : Int) * (M.dim j : Int) ≠ 0 := by
        have hpos : (0 : Int) < (M.dim i : Int) * (M.dim j : Int) :=
          Int.mul_pos (by omega) (by omega)
        omega
      exact Int.eq_of_mul_eq_mul_left hne hmul
    have hrhs0 : finSumInt (r + 1) (fun i => finSumInt (r + 1) (fun j =>
        (M.adj i j : Int) * (M.dim i : Int) * (M.dim j : Int) * ((y i - y j) * (y i - y j)))) = 0 := by
      have hinner : ∀ i, finSumInt (r + 1) (fun j =>
          (M.adj i j : Int) * (M.dim i : Int) * (M.dim j : Int) * ((y i - y j) * (y i - y j))) = 0 := by
        intro i
        have h0 : finSumInt (r + 1) (fun j =>
            (M.adj i j : Int) * (M.dim i : Int) * (M.dim j : Int) * ((y i - y j) * (y i - y j))) =
            finSumInt (r + 1) (fun _ => 0) :=
          finSumInt_congr (fun j => by rw [hy i j, Int.sub_self, Int.mul_zero, Int.mul_zero])
        rw [h0, finSumInt_zero]
      rw [finSumInt_congr hinner, finSumInt_zero]
    rw [hrhs0] at hid
    have hCne : 2 * ((D : Int) * (D : Int)) ≠ 0 := by
      have hpos := Int.mul_pos hDpos hDpos
      omega
    rcases Int.mul_eq_zero.mp hid with h1 | h1
    · exact absurd h1 hCne
    · exact h1

lemma ext_not_posDef {r : Nat} (M : McKayDatum r) : ¬ IsPosDef M.adj := by
  intro hpd
  let x : Fin (r + 1) → Int := fun i => (M.dim i : Int)
  have hne : ∃ i, x i ≠ 0 := ⟨⟨0, Nat.zero_lt_succ r⟩, by
    change (M.dim ⟨0, Nat.zero_lt_succ r⟩ : Int) ≠ 0
    rw [M.dim_zero]
    decide⟩
  have hpos := hpd x hne
  have hzero : twoTits M.adj x = 0 :=
    (ext_twoTits_eq_zero_iff M x).mpr (fun i j => Int.mul_comm _ _)
  omega

def padZero {r : Nat} (x : Fin r → Int) : Fin (r + 1) → Int :=
  Fin.cases 0 x

lemma twoTits_padZero {r : Nat} (adj : Fin (r + 1) → Fin (r + 1) → Nat) (x : Fin r → Int) :
    twoTits adj (padZero x) = twoTits (restrAdj adj) x := by
  simp only [twoTits]
  have h1 : finSumInt (r + 1) (fun i => 2 * (padZero x i * padZero x i)) =
            finSumInt r (fun i => 2 * (x i * x i)) := by
    rw [finSumInt_succ_zero]
    have h0 : padZero x ⟨0, Nat.zero_lt_succ r⟩ = 0 := rfl
    rw [h0]
    simp only [Int.mul_zero, Int.zero_add]
    exact finSumInt_congr (fun i => rfl)
  have h2 : finSumInt (r + 1) (fun i => finSumInt (r + 1) (fun j =>
              (adj i j : Int) * padZero x i * padZero x j)) =
            finSumInt r (fun i => finSumInt r (fun j =>
              (restrAdj adj i j : Int) * x i * x j)) := by
    rw [finSumInt_succ_zero]
    have hrow0 : finSumInt (r + 1) (fun j =>
        (adj ⟨0, Nat.zero_lt_succ r⟩ j : Int) * padZero x ⟨0, Nat.zero_lt_succ r⟩ * padZero x j) = 0 := by
      have hz : finSumInt (r + 1) (fun j =>
          (adj ⟨0, Nat.zero_lt_succ r⟩ j : Int) * padZero x ⟨0, Nat.zero_lt_succ r⟩ * padZero x j) =
          finSumInt (r + 1) (fun _ => 0) :=
        finSumInt_congr (fun j => by
          have h0 : padZero x ⟨0, Nat.zero_lt_succ r⟩ = 0 := rfl
          rw [h0, Int.mul_zero, Int.zero_mul])
      rw [hz, finSumInt_zero]
    rw [hrow0, Int.zero_add]
    apply finSumInt_congr; intro i
    rw [finSumInt_succ_zero]
    have hcol0 : (adj i.succ ⟨0, Nat.zero_lt_succ r⟩ : Int) * padZero x i.succ *
        padZero x ⟨0, Nat.zero_lt_succ r⟩ = 0 := by
      have h0 : padZero x ⟨0, Nat.zero_lt_succ r⟩ = 0 := rfl
      rw [h0, Int.mul_zero]
    rw [hcol0, Int.zero_add]
    exact finSumInt_congr (fun j => rfl)
  rw [h1, h2]

lemma restr_isPosDef {r : Nat} (M : McKayDatum r) : IsPosDef (restrAdj M.adj) := by
  intro x ⟨i, hxi⟩
  rw [← twoTits_padZero M.adj x]
  have hge := ext_twoTits_nonneg M (padZero x)
  by_cases h0 : twoTits M.adj (padZero x) = 0
  · have hprop := (ext_twoTits_eq_zero_iff M (padZero x)).mp h0 i.succ ⟨0, Nat.zero_lt_succ r⟩
    have hpi : padZero x i.succ = x i := rfl
    have hp0 : padZero x ⟨0, Nat.zero_lt_succ r⟩ = 0 := rfl
    rw [hpi, hp0, M.dim_zero] at hprop
    simp at hprop
    exact absurd hprop hxi
  · omega

/-! ## Section 3: Connectedness of the Restricted McKay Quiver `Q` -/

lemma reachable_trans {n : Nat} {adj : Fin n → Fin n → Nat} {a b c : Fin n}
    (h1 : Reachable adj a b) (h2 : Reachable adj b c) : Reachable adj a c := by
  induction h1 with
  | refl _ => exact h2
  | step hadj _ ih => exact Reachable.step hadj (ih h2)

lemma reachable_symm {n : Nat} {adj : Fin n → Fin n → Nat}
    (hsym : ∀ i j, adj i j = adj j i) {a b : Fin n} (h : Reachable adj a b) :
    Reachable adj b a := by
  induction h with
  | refl _ => exact Reachable.refl _
  | @step u v w hadj _ ih =>
    have hadj' : 0 < adj v u := by rw [hsym]; exact hadj
    exact reachable_trans ih (Reachable.step hadj' (Reachable.refl u))

-- Case 1 helper: if `0` has at most one neighbor, removing `0` preserves reachability
lemma reachable_avoid_zero_unique_nb {r : Nat} (M : McKayDatum r)
    (huniq : ∀ i j : Fin r, 0 < M.adj ⟨0, Nat.zero_lt_succ r⟩ i.succ →
      0 < M.adj ⟨0, Nat.zero_lt_succ r⟩ j.succ → i = j)
    {a b : Fin (r + 1)} (hr : Reachable M.adj a b) :
    ∀ (b' : Fin r), b = b'.succ →
      (a = ⟨0, Nat.zero_lt_succ r⟩ → ∃ w : Fin r, 0 < M.adj ⟨0, Nat.zero_lt_succ r⟩ w.succ ∧
        Reachable (restrAdj M.adj) w b') ∧
      (∀ (a' : Fin r), a = a'.succ → Reachable (restrAdj M.adj) a' b') := by
  induction hr with
  | refl x =>
    intro b' hb'
    constructor
    · intro hx0; rw [hx0] at hb'; exact absurd (congrArg Fin.val hb') (by simp)
    · intro a' ha'; rw [ha'] at hb'
      have heq : a' = b' := Fin.ext (Nat.succ.inj (congrArg Fin.val hb'))
      rw [heq]; exact Reachable.refl _
  | @step x y z hadj hrz ih =>
    intro b' hb'
    have ⟨ih0, ihs⟩ := ih b' hb'
    cases y using Fin.cases with
    | zero =>
      have h0eq : (0 : Fin (r + 1)) = ⟨0, Nat.zero_lt_succ r⟩ := rfl
      have ⟨w, hw_adj, hw_reach⟩ := ih0 h0eq
      constructor
      · intro hx0
        rw [hx0, h0eq, M.adj_diag] at hadj
        omega
      · intro a' ha'
        rw [ha', h0eq] at hadj
        have h0a : 0 < M.adj ⟨0, Nat.zero_lt_succ r⟩ a'.succ := by
          rw [M.adj_symm]; exact hadj
        have heq : a' = w := huniq a' w h0a hw_adj
        rw [heq]
        exact hw_reach
    | succ y' =>
      have hy_reach : Reachable (restrAdj M.adj) y' b' := ihs y' rfl
      constructor
      · intro hx0
        rw [hx0] at hadj
        exact ⟨y', hadj, hy_reach⟩
      · intro a' ha'
        rw [ha'] at hadj
        exact Reachable.step hadj hy_reach

-- Case 2 helper: if `0` has two distinct neighbors, every irrep has dimension 1
lemma dim_all_one_of_two_nb {r : Nat} (M : McKayDatum r)
    {u₁ u₂ : Fin r} (hne : u₁ ≠ u₂)
    (hu1 : 0 < M.adj ⟨0, Nat.zero_lt_succ r⟩ u₁.succ)
    (hu2 : 0 < M.adj ⟨0, Nat.zero_lt_succ r⟩ u₂.succ) :
    ∀ i : Fin (r + 1), M.dim i = 1 := by
  have hsum0 : finSumNat r (fun j => M.adj ⟨0, Nat.zero_lt_succ r⟩ j.succ * M.dim j.succ) = 2 := by
    have h := M.dim_eigen ⟨0, Nat.zero_lt_succ r⟩
    rw [finSumNat_succ_zero, M.adj_diag, M.dim_zero] at h
    omega
  have hnb_eq : ∀ j : Fin r, 0 < M.adj ⟨0, Nat.zero_lt_succ r⟩ j.succ →
      M.dim j.succ = 1 := by
    intro j hj
    have hd1 : 1 ≤ M.adj ⟨0, Nat.zero_lt_succ r⟩ u₁.succ * M.dim u₁.succ :=
      Nat.mul_pos hu1 (M.dim_pos u₁.succ)
    have hd2 : 1 ≤ M.adj ⟨0, Nat.zero_lt_succ r⟩ u₂.succ * M.dim u₂.succ :=
      Nat.mul_pos hu2 (M.dim_pos u₂.succ)
    have hle := finSumNat_ge_two (fun k => M.adj ⟨0, Nat.zero_lt_succ r⟩ k.succ * M.dim k.succ) hne
    rw [hsum0] at hle
    by_cases hj1 : j = u₁
    · rw [hj1]
      have h1 : M.adj ⟨0, Nat.zero_lt_succ r⟩ u₁.succ * M.dim u₁.succ = 1 := by omega
      have := M.dim_pos u₁.succ
      have hle' : M.dim u₁.succ ≤ M.adj ⟨0, Nat.zero_lt_succ r⟩ u₁.succ * M.dim u₁.succ :=
        Nat.le_mul_of_pos_left _ hu1
      omega
    · by_cases hj2 : j = u₂
      · rw [hj2]
        have h2 : M.adj ⟨0, Nat.zero_lt_succ r⟩ u₂.succ * M.dim u₂.succ = 1 := by omega
        have := M.dim_pos u₂.succ
        have hle' : M.dim u₂.succ ≤ M.adj ⟨0, Nat.zero_lt_succ r⟩ u₂.succ * M.dim u₂.succ :=
          Nat.le_mul_of_pos_left _ hu2
        omega
      · have hle3 := finSumNat_ge_three
          (fun k => M.adj ⟨0, Nat.zero_lt_succ r⟩ k.succ * M.dim k.succ) hne
          (fun h => hj1 h.symm) (fun h => hj2 h.symm)
        have hdj : 1 ≤ M.adj ⟨0, Nat.zero_lt_succ r⟩ j.succ * M.dim j.succ :=
          Nat.mul_pos hj (M.dim_pos j.succ)
        omega
  have hwalk : ∀ {a b : Fin (r + 1)}, Reachable M.adj a b →
      M.dim a = 1 → (a = ⟨0, Nat.zero_lt_succ r⟩ ∨ ∃ p, 0 < M.adj a p ∧ M.dim p = 1) →
      M.dim b = 1 := by
    intro a b hr
    induction hr with
    | refl _ => intro ha _; exact ha
    | @step x y z hadj hrz ih =>
      intro hx hinv
      have hy : M.dim y = 1 := by
        rcases hinv with hx0 | ⟨p, hp_adj, hp_dim⟩
        · subst hx0
          cases y using Fin.cases with
          | zero =>
            have h0eq : (0 : Fin (r + 1)) = ⟨0, Nat.zero_lt_succ r⟩ := rfl
            rw [h0eq, M.adj_diag] at hadj; omega
          | succ y' => exact hnb_eq y' hadj
        · by_cases hyp : y = p
          · rw [hyp]; exact hp_dim
          · have heig := M.dim_eigen x
            rw [hx] at heig
            have h2 := finSumNat_ge_two (fun k => M.adj x k * M.dim k) hyp
            rw [heig, hp_dim] at h2
            have hdy := M.dim_pos y
            have hle_y : M.dim y ≤ M.adj x y * M.dim y := Nat.le_mul_of_pos_left _ hadj
            omega
      have hyx : 0 < M.adj y x := by rw [M.adj_symm]; exact hadj
      exact ih hy (Or.inr ⟨x, hyx, hx⟩)
  intro i
  exact hwalk (M.connected ⟨0, Nat.zero_lt_succ r⟩ i) M.dim_zero (Or.inl rfl)

-- Constructive bounded reachability (decidable!) for Case 2 handshaking argument
def finAny {n : Nat} (p : Fin n → Bool) : Bool :=
  match n with
  | 0 => false
  | n + 1 => finAny (fun i : Fin n => p i.castSucc) || p ⟨n, Nat.lt_succ_self n⟩

lemma finAny_eq_true_iff {n : Nat} {p : Fin n → Bool} :
    finAny p = true ↔ ∃ i : Fin n, p i = true := by
  induction n with
  | zero =>
    simp only [finAny]
    constructor
    · intro h; cases h
    · intro ⟨i, _⟩; exact Fin.elim0 i
  | succ n ih =>
    simp only [finAny, Bool.or_eq_true]
    rw [ih]
    constructor
    · rintro (⟨i, hi⟩ | hlast)
      · exact ⟨i.castSucc, hi⟩
      · exact ⟨⟨n, Nat.lt_succ_self n⟩, hlast⟩
    · intro ⟨i, hi⟩
      by_cases hlt : i.val < n
      · left; exact ⟨⟨i.val, hlt⟩, by
          have heq : (⟨i.val, hlt⟩ : Fin n).castSucc = i := Fin.ext rfl
          rw [heq]; exact hi⟩
      · right
        have heq : i = ⟨n, Nat.lt_succ_self n⟩ := Fin.ext (by dsimp; have := i.isLt; omega)
        rw [← heq]; exact hi

def reachStep {n : Nat} (adj : Fin n → Fin n → Nat) (cur : Fin n → Bool) : Fin n → Bool :=
  fun j => cur j || finAny (fun i => cur i && decide (0 < adj i j))

def reachIter {n : Nat} (adj : Fin n → Fin n → Nat) (u : Fin n) : Nat → Fin n → Bool
  | 0 => fun j => decide (j = u)
  | k + 1 => reachStep adj (reachIter adj u k)

lemma reachIter_sound {n : Nat} (adj : Fin n → Fin n → Nat) (u : Fin n) :
    ∀ k j, reachIter adj u k j = true → Reachable adj u j := by
  intro k
  induction k with
  | zero =>
    intro j hj
    simp only [reachIter, decide_eq_true_eq] at hj
    rw [hj]; exact Reachable.refl u
  | succ k ih =>
    intro j hj
    simp only [reachIter, reachStep, Bool.or_eq_true] at hj
    rcases hj with hj | hj
    · exact ih j hj
    · rw [finAny_eq_true_iff] at hj
      rcases hj with ⟨i, hi⟩
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hi
      exact reachable_trans (ih i hi.1) (Reachable.step hi.2 (Reachable.refl j))

lemma reachIter_mono {n : Nat} (adj : Fin n → Fin n → Nat) (u : Fin n) (k : Nat) (j : Fin n)
    (h : reachIter adj u k j = true) : reachIter adj u (k + 1) j = true := by
  simp only [reachIter, reachStep, Bool.or_eq_true]
  exact Or.inl h

lemma reachIter_step {n : Nat} (adj : Fin n → Fin n → Nat) (u : Fin n) (k : Nat) {i j : Fin n}
    (hi : reachIter adj u k i = true) (hadj : 0 < adj i j) :
    reachIter adj u (k + 1) j = true := by
  simp only [reachIter, reachStep, Bool.or_eq_true]
  right
  rw [finAny_eq_true_iff]
  exact ⟨i, by simp [hi, hadj]⟩

def countTrue {n : Nat} (s : Fin n → Bool) : Nat :=
  finSumNat n (fun i => if s i then 1 else 0)

lemma countTrue_le {n : Nat} (s : Fin n → Bool) : countTrue s ≤ n := by
  induction n with
  | zero => exact Nat.le_refl 0
  | succ n ih =>
    simp only [countTrue, finSumNat]
    have h1 : finSumNat n (fun i => if s i.castSucc then 1 else 0) ≤ n := ih (fun i => s i.castSucc)
    by_cases h : s ⟨n, Nat.lt_succ_self n⟩ = true <;> simp [h] <;> omega

lemma countTrue_mono {n : Nat} (s t : Fin n → Bool)
    (hle : ∀ i, s i = true → t i = true) : countTrue s ≤ countTrue t := by
  induction n with
  | zero => exact Nat.le_refl 0
  | succ n ih =>
    simp only [countTrue, finSumNat]
    have h1 : finSumNat n (fun i => if s i.castSucc then 1 else 0) ≤
              finSumNat n (fun i => if t i.castSucc then 1 else 0) :=
      ih (fun i => s i.castSucc) (fun i => t i.castSucc) (fun i => hle i.castSucc)
    by_cases ha : s ⟨n, Nat.lt_succ_self n⟩ = true
    · have hb := hle _ ha; simp [ha, hb]; omega
    · by_cases hb : t ⟨n, Nat.lt_succ_self n⟩ = true <;> simp [ha, hb] <;> omega

lemma countTrue_lt_of_strict {n : Nat} {s t : Fin n → Bool}
    (hle : ∀ i, s i = true → t i = true)
    {k : Fin n} (hsk : s k = false) (htk : t k = true) :
    countTrue s < countTrue t := by
  induction n with
  | zero => exact Fin.elim0 k
  | succ n ih =>
    simp only [countTrue, finSumNat]
    by_cases hk : k.val < n
    · have h1 : finSumNat n (fun i => if s i.castSucc then 1 else 0) <
                finSumNat n (fun i => if t i.castSucc then 1 else 0) :=
        ih (fun i => hle i.castSucc) (k := ⟨k.val, hk⟩)
          (by have heq : (⟨k.val, hk⟩ : Fin n).castSucc = k := Fin.ext rfl; rw [heq]; exact hsk)
          (by have heq : (⟨k.val, hk⟩ : Fin n).castSucc = k := Fin.ext rfl; rw [heq]; exact htk)
      by_cases ha : s ⟨n, Nat.lt_succ_self n⟩ = true
      · have hb := hle _ ha; simp [ha, hb]; omega
      · by_cases hb : t ⟨n, Nat.lt_succ_self n⟩ = true <;> simp [ha, hb] <;> omega
    · have heq : k = ⟨n, Nat.lt_succ_self n⟩ := Fin.ext (by dsimp; have := k.isLt; omega)
      rw [heq] at hsk htk
      have h1 : finSumNat n (fun i => if s i.castSucc then 1 else 0) ≤
                finSumNat n (fun i => if t i.castSucc then 1 else 0) :=
        countTrue_mono (fun i => s i.castSucc) (fun i => t i.castSucc) (fun i => hle i.castSucc)
      simp [hsk, htk]; omega

lemma reachIter_fixed_of_eq {n : Nat} (adj : Fin n → Fin n → Nat) (u : Fin n) {k : Nat}
    (heq : ∀ i, reachIter adj u (k + 1) i = reachIter adj u k i) :
    ∀ m i, reachIter adj u (k + m) i = reachIter adj u k i := by
  intro m
  induction m with
  | zero => intro i; rfl
  | succ m ih =>
    intro i
    show reachStep adj (reachIter adj u (k + m)) i = reachIter adj u k i
    have hfun : reachIter adj u (k + m) = reachIter adj u k := funext ih
    rw [hfun]
    exact heq i

lemma reachIter_stabilizes {n : Nat} (adj : Fin n → Fin n → Nat) (u : Fin n) :
    ∀ i j, reachIter adj u n i = true → 0 < adj i j → reachIter adj u n j = true := by
  have haux : ∀ m, countTrue (reachIter adj u m) < m + 1 →
      ∃ k < m, ∀ i, reachIter adj u (k + 1) i = reachIter adj u k i := by
    intro m
    induction m with
    | zero =>
      intro hlt
      have h1 : 1 ≤ countTrue (reachIter adj u 0) := by
        have hg := finSumNat_ge_elem (fun i => if reachIter adj u 0 i then 1 else 0) u
        simp only [reachIter, decide_true, ↓reduceIte] at hg
        exact hg
      omega
    | succ m ih =>
      intro hlt
      by_cases hdiff : finAny (fun i => !(reachIter adj u m i) && reachIter adj u (m + 1) i) = true
      · rw [finAny_eq_true_iff] at hdiff
        rcases hdiff with ⟨k, hk⟩
        simp only [Bool.and_eq_true, Bool.not_eq_true'] at hk
        have hstrict := countTrue_lt_of_strict (reachIter_mono adj u m) hk.1 hk.2
        have ⟨t, htm, hteq⟩ := ih (by omega)
        exact ⟨t, Nat.lt_succ_of_lt htm, hteq⟩
      · refine ⟨m, Nat.lt_succ_self m, ?_⟩
        intro i
        cases h1 : reachIter adj u m i
        · cases h2 : reachIter adj u (m + 1) i
          · rfl
          · exfalso; apply hdiff
            rw [finAny_eq_true_iff]
            exact ⟨i, by simp [h1, h2]⟩
        · exact reachIter_mono adj u m i h1
  have ⟨k, hkn, hkeq⟩ := haux n (Nat.lt_succ_of_le (countTrue_le _))
  intro i j hi hadj
  have hk_add : k + (n - k) = n := Nat.add_sub_cancel' (Nat.le_of_lt hkn)
  have hi_k : reachIter adj u k i = true := by
    have := reachIter_fixed_of_eq adj u hkeq (n - k) i
    rw [hk_add] at this
    rw [← this]; exact hi
  have hj_k1 : reachIter adj u (k + 1) j = true := reachIter_step adj u k hi_k hadj
  have hj_k : reachIter adj u k j = true := by rw [← hkeq j]; exact hj_k1
  have := reachIter_fixed_of_eq adj u hkeq (n - k) j
  rw [hk_add] at this
  rw [this]; exact hj_k

lemma reachIter_complete {n : Nat} (adj : Fin n → Fin n → Nat) {u v : Fin n}
    (hr : Reachable adj u v) : reachIter adj u n v = true := by
  have hinit : reachIter adj u n u = true := by
    have haux : ∀ m, reachIter adj u m u = true := by
      intro m; induction m with
      | zero => simp [reachIter]
      | succ m ih => exact reachIter_mono adj u m u ih
    exact haux n
  have hwalk : ∀ {a b}, Reachable adj a b →
      reachIter adj u n a = true → reachIter adj u n b = true := by
    intro a b h
    induction h with
    | refl _ => intro ha; exact ha
    | step hadj _ ih => intro ha; exact ih (reachIter_stabilizes adj u _ _ ha hadj)
  exact hwalk hr hinit

lemma reachable_to_zero_has_exit {r : Nat} (M : McKayDatum r) (C : Fin r → Bool)
    (hclosed : ∀ a b : Fin r, C a = true → 0 < restrAdj M.adj a b → C b = true)
    {x z : Fin (r + 1)} (hr : Reachable M.adj x z) :
    z = ⟨0, Nat.zero_lt_succ r⟩ →
    ∀ (x' : Fin r), x = x'.succ → C x' = true →
      ∃ a : Fin r, C a = true ∧ 0 < M.adj a.succ ⟨0, Nat.zero_lt_succ r⟩ := by
  induction hr with
  | refl _ =>
    intro hz x' hx' _
    rw [hz] at hx'
    exact absurd (congrArg Fin.val hx') (by simp)
  | @step p q w hadj hrz ih =>
    intro hz x' hx' hCx
    rw [hx'] at hadj
    cases q using Fin.cases with
    | zero => exact ⟨x', hCx, hadj⟩
    | succ q' =>
      have hCq : C q' = true := hclosed x' q' hCx hadj
      exact ih hz q' rfl hCq

lemma restr_isConnected {r : Nat} (M : McKayDatum r) : IsConnected (restrAdj M.adj) := by
  by_cases htwo : finAny (fun i : Fin r =>
      finAny (fun j : Fin r =>
        decide (i ≠ j) && decide (0 < M.adj ⟨0, Nat.zero_lt_succ r⟩ i.succ) &&
        decide (0 < M.adj ⟨0, Nat.zero_lt_succ r⟩ j.succ))) = true
  · -- Case 2: 0 has two distinct neighbors → all dim = 1 → handshaking parity contradiction
    rw [finAny_eq_true_iff] at htwo
    rcases htwo with ⟨u₁, hu₁⟩
    rw [finAny_eq_true_iff] at hu₁
    rcases hu₁ with ⟨u₂, hu₂⟩
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hu₂
    have hall1 : ∀ i, M.dim i = 1 := dim_all_one_of_two_nb M hu₂.1.1 hu₂.1.2 hu₂.2
    have hdeg2 : ∀ i, finSumNat (r + 1) (fun j => M.adj i j) = 2 := by
      intro i
      have heig := M.dim_eigen i
      rw [hall1 i] at heig
      have hcongr : finSumNat (r + 1) (fun j => M.adj i j * M.dim j) =
                    finSumNat (r + 1) (fun j => M.adj i j) :=
        finSumNat_congr (fun j => by rw [hall1 j, Nat.mul_one])
      rw [hcongr] at heig
      exact heig
    intro u v
    by_cases hreach : reachIter (restrAdj M.adj) u r v = true
    · exact reachIter_sound (restrAdj M.adj) u r v hreach
    · exfalso
      let C : Fin r → Bool := reachIter (restrAdj M.adj) u r
      have hCu : C u = true := reachIter_complete (restrAdj M.adj) (Reachable.refl u)
      have hCv : C v = false := by cases hv : C v <;> simp_all [C]
      have hclosedC : ∀ a b : Fin r, C a = true → 0 < restrAdj M.adj a b → C b = true :=
        reachIter_stabilizes (restrAdj M.adj) u
      have hclosedC' : ∀ a b : Fin r, (!C a) = true → 0 < restrAdj M.adj a b → (!C b) = true := by
        intro a b ha hab
        cases hb : C b
        · rfl
        · exfalso
          have hab' : 0 < restrAdj M.adj b a := by
            show 0 < M.adj b.succ a.succ; rw [M.adj_symm]; exact hab
          have hCa := hclosedC b a hb hab'
          simp [hCa] at ha
      have ⟨a, hCa, ha0⟩ := reachable_to_zero_has_exit M C hclosedC
        (M.connected u.succ ⟨0, Nat.zero_lt_succ r⟩) rfl u rfl hCu
      have ⟨b, hCb', hb0⟩ := reachable_to_zero_has_exit M (fun i => !C i) hclosedC'
        (M.connected v.succ ⟨0, Nat.zero_lt_succ r⟩) rfl v rfl (by simp [hCv])
      have hCb : C b = false := by simp at hCb'; exact hCb'
      have hsum0 : finSumNat r (fun i => M.adj i.succ ⟨0, Nat.zero_lt_succ r⟩) = 2 := by
        have h := hdeg2 ⟨0, Nat.zero_lt_succ r⟩
        rw [finSumNat_succ_zero, M.adj_diag, Nat.zero_add] at h
        rw [← h]
        exact finSumNat_congr (fun i => M.adj_symm _ _)
      have hsplit0 : finSumNat r (fun i => if C i then M.adj i.succ ⟨0, Nat.zero_lt_succ r⟩ else 0) +
                     finSumNat r (fun i => if C i then 0 else M.adj i.succ ⟨0, Nat.zero_lt_succ r⟩) = 2 := by
        rw [← finSumNat_add, ← hsum0]
        apply finSumNat_congr; intro i
        cases C i <;> simp
      have hgeC : 1 ≤ finSumNat r (fun i => if C i then M.adj i.succ ⟨0, Nat.zero_lt_succ r⟩ else 0) := by
        have h1 := finSumNat_ge_elem (fun i => if C i then M.adj i.succ ⟨0, Nat.zero_lt_succ r⟩ else 0) a
        rw [if_pos hCa] at h1
        omega
      have hgeC' : 1 ≤ finSumNat r (fun i => if C i then 0 else M.adj i.succ ⟨0, Nat.zero_lt_succ r⟩) := by
        have h1 := finSumNat_ge_elem (fun i => if C i then 0 else M.adj i.succ ⟨0, Nat.zero_lt_succ r⟩) b
        rw [if_neg (by rw [hCb]; decide)] at h1
        omega
      have hC0_eq1 : finSumNat r (fun i => if C i then M.adj i.succ ⟨0, Nat.zero_lt_succ r⟩ else 0) = 1 := by
        omega
      have hsumDegC : finSumNat r (fun i => if C i then 2 else 0) =
          finSumNat r (fun i => if C i then M.adj i.succ ⟨0, Nat.zero_lt_succ r⟩ else 0) +
          finSumNat r (fun i => finSumNat r (fun j =>
            if C i && C j then restrAdj M.adj i j else 0)) := by
        rw [← finSumNat_add]
        apply finSumNat_congr; intro i
        cases hCi : C i
        · simp only [Bool.false_eq_true, ↓reduceIte, Bool.false_and, Nat.zero_add]
          exact (finSumNat_zero r).symm
        · simp only [↓reduceIte, Bool.true_and]
          have hdi := hdeg2 i.succ
          rw [finSumNat_succ_zero] at hdi
          rw [← hdi]
          congr 1
          apply finSumNat_congr; intro j
          cases hCj : C j
          · simp only [Bool.false_eq_true, ↓reduceIte]
            by_cases hadj : 0 < restrAdj M.adj i j
            · have := hclosedC i j hCi hadj
              rw [hCj] at this; cases this
            · show M.adj i.succ j.succ = 0
              change ¬ 0 < M.adj i.succ j.succ at hadj
              omega
          · rfl
      have hLHS_even : finSumNat r (fun i => if C i then 2 else 0) = 2 * countTrue C := by
        unfold countTrue
        rw [← finSumNat_mul_left]
        apply finSumNat_congr; intro i
        cases C i <;> simp
      have ⟨m, hm⟩ := finSumNat_symm_diag_even
        (fun i j => if C i && C j then restrAdj M.adj i j else 0)
        (fun i j => by
          rw [Bool.and_comm]
          cases C j && C i
          · rfl
          · exact M.adj_symm i.succ j.succ)
        (fun i => by
          cases C i
          · rfl
          · exact M.adj_diag i.succ)
      rw [hLHS_even, hC0_eq1, hm] at hsumDegC
      omega
  · -- Case 1: 0 has at most one neighbor
    have huniq : ∀ i j : Fin r, 0 < M.adj ⟨0, Nat.zero_lt_succ r⟩ i.succ →
        0 < M.adj ⟨0, Nat.zero_lt_succ r⟩ j.succ → i = j := by
      intro i j hi hj
      by_cases hij : i = j
      · exact hij
      · exfalso; apply htwo
        rw [finAny_eq_true_iff]
        refine ⟨i, ?_⟩
        rw [finAny_eq_true_iff]
        refine ⟨j, ?_⟩
        simp only [Bool.and_eq_true, decide_eq_true_eq]
        exact ⟨⟨hij, hi⟩, hj⟩
    intro u v
    exact (reachable_avoid_zero_unique_nb M huniq (M.connected u.succ v.succ) v rfl).2 u rfl

/-! ## Section 4: Unified `Nodup` Ordered-Edge Lower Bound & Dynkin Structural Properties -/

def listSumInt : List Int → Int
  | [] => 0
  | a :: l => a + listSumInt l

lemma list_nodup_map {α β : Type} {f : α → β} (hinj : ∀ a b, f a = f b → a = b)
    {l : List α} (h : l.Nodup) : (l.map f).Nodup := by
  induction l with
  | nil => exact List.nodup_nil
  | cons a l ih =>
    rw [List.nodup_cons] at h
    simp only [List.map_cons, List.nodup_cons, List.mem_map]
    refine ⟨?_, ih h.2⟩
    rintro ⟨b, hb, hfab⟩
    have := hinj b a hfab
    subst this
    exact h.1 hb

lemma finSumInt_pair_ite {n : Nat} (a b : Fin n) (v : Int) :
    finSumInt n (fun i => finSumInt n (fun j => if i = a ∧ j = b then v else 0)) = v := by
  have hrow : ∀ i, finSumInt n (fun j => if i = a ∧ j = b then v else 0) =
      if i = a then v else 0 := by
    intro i
    by_cases hi : i = a
    · subst hi
      rw [if_pos rfl]
      have hcongr : finSumInt n (fun j => if i = i ∧ j = b then v else 0) =
                    finSumInt n (fun j => if j = b then v else 0) :=
        finSumInt_congr (fun j => by simp)
      rw [hcongr]
      exact finSumInt_ite_eq b v
    · rw [if_neg hi]
      have hcongr : finSumInt n (fun j => if i = a ∧ j = b then v else 0) =
                    finSumInt n (fun _ => 0) :=
        finSumInt_congr (fun j => by simp [hi])
      rw [hcongr]
      exact finSumInt_zero n
  rw [finSumInt_congr hrow]
  exact finSumInt_ite_eq a v

def listMem {α : Type} [DecidableEq α] (x : α) : List α → Bool
  | [] => false
  | a :: l => decide (x = a) || listMem x l

lemma listMem_eq_true_iff {α : Type} [DecidableEq α] {x : α} {l : List α} :
    listMem x l = true ↔ x ∈ l := by
  induction l with
  | nil => simp [listMem]
  | cons a l ih =>
    simp only [listMem, Bool.or_eq_true, decide_eq_true_eq, List.mem_cons, ih]

lemma listSumInt_le_double_finSum {n : Nat} (F : Fin n → Fin n → Int)
    (hnn : ∀ i j, 0 ≤ F i j) (L : List (Fin n × Fin n)) (hnd : L.Nodup) :
    listSumInt (L.map (fun p => F p.1 p.2)) ≤
      finSumInt n (fun i => finSumInt n (fun j => F i j)) := by
  have haux : ∀ L : List (Fin n × Fin n), L.Nodup →
      finSumInt n (fun i => finSumInt n (fun j => if listMem (i, j) L then F i j else 0)) =
      listSumInt (L.map (fun p => F p.1 p.2)) := by
    intro L
    induction L with
    | nil =>
      intro _
      simp only [listMem, Bool.false_eq_true, ↓reduceIte, List.map_nil, listSumInt]
      rw [finSumInt_congr (fun _ => finSumInt_zero n)]
      exact finSumInt_zero n
    | cons p l ih =>
      intro hnd'
      rw [List.nodup_cons] at hnd'
      rcases hnd' with ⟨hnotmem, hndl⟩
      have hsplit : ∀ i j, (if listMem (i, j) (p :: l) then F i j else 0) =
          (if i = p.1 ∧ j = p.2 then F p.1 p.2 else 0) +
          (if listMem (i, j) l then F i j else 0) := by
        intro i j
        by_cases hp : i = p.1 ∧ j = p.2
        · have heq : (i, j) = p := Prod.ext hp.1 hp.2
          have hmem_l : listMem (i, j) l = false := by
            cases hm : listMem (i, j) l
            · rfl
            · exfalso; apply hnotmem; rw [← heq]; exact listMem_eq_true_iff.mp hm
          have hmem_pl : listMem (i, j) (p :: l) = true := by
            simp [listMem, heq]
          rw [if_pos hmem_pl, if_pos hp, if_neg (by rw [hmem_l]; decide), Int.add_zero, hp.1, hp.2]
        · have hne : (i, j) ≠ p := fun h => hp ⟨congrArg Prod.fst h, congrArg Prod.snd h⟩
          simp [listMem, hne, hp]
      rw [finSumInt_congr (fun i => finSumInt_congr (fun j => hsplit i j))]
      rw [finSumInt_congr (fun i => finSumInt_add _ _), finSumInt_add]
      rw [finSumInt_pair_ite p.1 p.2 (F p.1 p.2), ih hndl]
      rfl
  rw [← haux L hnd]
  apply finSumInt_le_finSumInt; intro i
  apply finSumInt_le_finSumInt; intro j
  cases listMem (i, j) L
  · exact hnn i j
  · exact Int.le_refl _

lemma restr_isSimplyLaced {r : Nat} (M : McKayDatum r) : IsSimplyLaced (restrAdj M.adj) := by
  refine ⟨fun i => M.adj_diag i.succ, fun i j => ?_⟩
  by_cases hij : i = j
  · rw [hij]; show M.adj j.succ j.succ ≤ 1; rw [M.adj_diag]; omega
  · have hpd := restr_isPosDef M
    let x : Fin r → Int := fun k => (if k = i then 1 else 0) + (if k = j then 1 else 0)
    have hne : ∃ k, x k ≠ 0 := ⟨i, by simp [x, hij]⟩
    have hpos := hpd x hne
    have hsq : finSumInt r (fun k => 2 * (x k * x k)) = 4 := by
      have hterm : ∀ k, 2 * (x k * x k) = (if k = i then 2 else 0) + (if k = j then 2 else 0) := by
        intro k
        by_cases hki : k = i
        · subst hki; simp [x, hij]
        · by_cases hkj : k = j
          · subst hkj; simp [x, Ne.symm hij]
          · simp [x, hki, hkj]
      rw [finSumInt_congr hterm, finSumInt_add, finSumInt_ite_eq, finSumInt_ite_eq]
      rfl
    have hFnn : ∀ a b, 0 ≤ (restrAdj M.adj a b : Int) * x a * x b := by
      intro a b
      have hx : ∀ k, 0 ≤ x k := fun k => by
        dsimp [x]
        split <;> split <;> omega
      exact Int.mul_nonneg (Int.mul_nonneg (Int.natCast_nonneg _) (hx a)) (hx b)
    have hnd : ([(i, j), (j, i)] : List (Fin r × Fin r)).Nodup := by
      simp [List.nodup_cons, hij]
    have hle := listSumInt_le_double_finSum (fun a b => (restrAdj M.adj a b : Int) * x a * x b)
      hFnn [(i, j), (j, i)] hnd
    have hxi : x i = 1 := by simp [x, hij]
    have hxj : x j = 1 := by simp [x, Ne.symm hij]
    have hsym : restrAdj M.adj j i = restrAdj M.adj i j := M.adj_symm j.succ i.succ
    simp only [List.map_cons, List.map_nil, listSumInt, hxi, hxj, hsym, Int.mul_one, Int.add_zero] at hle
    simp only [twoTits, hsq] at hpos
    omega

lemma finSumInt_injective_image {k n : Nat} (v : Fin k → Fin n)
    (hinj : ∀ a b, v a = v b → a = b) (c : Int) :
    finSumInt n (fun u => if finAny (fun m => decide (v m = u)) then c else 0) = (k : Int) * c := by
  induction k with
  | zero =>
    simp only [finAny, Bool.false_eq_true, ↓reduceIte, Int.ofNat_zero, Int.zero_mul]
    exact finSumInt_zero n
  | succ k ih =>
    have hsplit : ∀ u : Fin n,
        (if finAny (fun m : Fin (k + 1) => decide (v m = u)) then c else 0) =
        (if finAny (fun m : Fin k => decide (v m.castSucc = u)) then c else 0) +
        (if u = v ⟨k, Nat.lt_succ_self k⟩ then c else 0) := by
      intro u
      simp only [finAny]
      by_cases hlast : u = v ⟨k, Nat.lt_succ_self k⟩
      · have hnotprev : finAny (fun m : Fin k => decide (v m.castSucc = u)) = false := by
          cases h : finAny (fun m : Fin k => decide (v m.castSucc = u))
          · rfl
          · exfalso
            rw [finAny_eq_true_iff] at h
            rcases h with ⟨m, hm⟩
            simp only [decide_eq_true_eq] at hm
            have heq := hinj m.castSucc ⟨k, Nat.lt_succ_self k⟩ (hm.trans hlast)
            have := congrArg Fin.val heq
            simp at this; omega
        rw [hlast] at hnotprev
        simp only [hlast, hnotprev, Bool.false_or, decide_true, Bool.false_eq_true, ↓reduceIte, Int.zero_add]
      · have hne : v ⟨k, Nat.lt_succ_self k⟩ ≠ u := Ne.symm hlast
        simp [hlast, hne]
    rw [finSumInt_congr hsplit, finSumInt_add]
    have hinj' : ∀ a b : Fin k, v a.castSucc = v b.castSucc → a = b := fun a b h =>
      Fin.ext (congrArg (fun z : Fin (k + 1) => z.val) (hinj a.castSucc b.castSucc h))
    rw [ih (fun m => v m.castSucc) hinj', finSumInt_ite_eq]
    have hcast : ((k + 1 : Nat) : Int) * c = (k : Int) * c + c := by
      rw [Int.natCast_add, Int.add_mul, Int.ofNat_one, Int.one_mul]
    rw [hcast]

def finList : (k : Nat) → List (Fin k)
  | 0 => []
  | k + 1 => (finList k).map Fin.castSucc ++ [⟨k, Nat.lt_succ_self k⟩]

lemma finList_length (k : Nat) : (finList k).length = k := by
  induction k with
  | zero => rfl
  | succ k ih => simp [finList, ih]

lemma finList_nodup (k : Nat) : (finList k).Nodup := by
  induction k with
  | zero => exact List.nodup_nil
  | succ k ih =>
    simp only [finList]
    rw [List.nodup_append]
    refine ⟨?_, by simp, ?_⟩
    · exact list_nodup_map (f := Fin.castSucc) (fun a b h => by have h' := congrArg Fin.val h; exact Fin.ext h') ih
    · intro x hx y hy hxy
      simp only [List.mem_map] at hx
      simp only [List.mem_singleton] at hy
      rcases hx with ⟨a, _, rfl⟩
      subst hy
      have := congrArg Fin.val hxy
      simp at this; omega

lemma listSumInt_ge_const {α : Type} (l : List α) (f : α → Int) (c : Int)
    (h : ∀ x ∈ l, c ≤ f x) : (l.length : Int) * c ≤ listSumInt (l.map f) := by
  induction l with
  | nil => simp [listSumInt]
  | cons a l ih =>
    simp only [List.length_cons, List.map_cons, listSumInt]
    have ha := h a (List.mem_cons_self ..)
    have hl := ih (fun x hx => h x (List.mem_cons_of_mem a hx))
    have hcast : ((l.length + 1 : Nat) : Int) * c = (l.length : Int) * c + c := by
      rw [Int.natCast_add, Int.add_mul, Int.ofNat_one, Int.one_mul]
    rw [hcast]
    omega

lemma restr_no_simpleCycle {r : Nat} (M : McKayDatum r) (k : Nat) (hk : 3 ≤ k) :
    ¬ HasSimpleCycle (restrAdj M.adj) k := by
  rintro ⟨_, v, hinj, hedge⟩
  have hpd := restr_isPosDef M
  let inV : Fin r → Bool := fun u => finAny (fun m => decide (v m = u))
  let x : Fin r → Int := fun u => if inV u then 1 else 0
  have hxv : ∀ m : Fin k, x (v m) = 1 := by
    intro m
    have hm : inV (v m) = true := finAny_eq_true_iff.mpr ⟨m, by simp⟩
    simp [x, hm]
  have hne : ∃ u, x u ≠ 0 := ⟨v ⟨0, by omega⟩, by rw [hxv]; decide⟩
  have hpos := hpd x hne
  have hsq : finSumInt r (fun u => 2 * (x u * x u)) = 2 * (k : Int) := by
    have hterm : ∀ u, 2 * (x u * x u) = if inV u then 2 else 0 := by
      intro u; cases h : inV u <;> simp [x, h]
    rw [finSumInt_congr hterm, finSumInt_injective_image v hinj 2, Int.mul_comm]
  let nxt : Fin k → Fin k := fun m => ⟨(m.val + 1) % k, Nat.mod_lt _ (by omega)⟩
  let L1 := (finList k).map (fun m => (v m, v (nxt m)))
  let L2 := (finList k).map (fun m => (v (nxt m), v m))
  let L := L1 ++ L2
  have hnd : L.Nodup := by
    rw [List.nodup_append]
    refine ⟨?_, ?_, ?_⟩
    · exact list_nodup_map (fun a b h => hinj a b (congrArg Prod.fst h)) (finList_nodup k)
    · exact list_nodup_map (fun a b h => hinj a b (congrArg Prod.snd h)) (finList_nodup k)
    · intro p hp q hq hpq
      simp only [L1, L2, List.mem_map] at hp hq
      rcases hp with ⟨m1, _, rfl⟩
      rcases hq with ⟨m2, _, rfl⟩
      have h1 : m1 = nxt m2 := hinj _ _ (congrArg Prod.fst hpq)
      have h2 : nxt m1 = m2 := hinj _ _ (congrArg Prod.snd hpq)
      have hv1 : m1.val = (m2.val + 1) % k := congrArg Fin.val h1
      have hv2 : (m1.val + 1) % k = m2.val := congrArg Fin.val h2
      have hm1 := m1.isLt
      have hm2 := m2.isLt
      by_cases h1lt : m2.val + 1 < k
      · rw [Nat.mod_eq_of_lt h1lt] at hv1
        by_cases h2lt : m1.val + 1 < k
        · rw [Nat.mod_eq_of_lt h2lt] at hv2; omega
        · have : m1.val + 1 = k := by omega
          rw [this, Nat.mod_self] at hv2; omega
      · have : m2.val + 1 = k := by omega
        rw [this, Nat.mod_self] at hv1
        have h2lt : m1.val + 1 < k := by omega
        rw [Nat.mod_eq_of_lt h2lt] at hv2; omega
  have hFnn : ∀ a b, 0 ≤ (restrAdj M.adj a b : Int) * x a * x b := by
    intro a b
    have hx : ∀ u, 0 ≤ x u := fun u => by cases h : inV u <;> simp [x, h]
    exact Int.mul_nonneg (Int.mul_nonneg (Int.natCast_nonneg _) (hx a)) (hx b)
  have hle := listSumInt_le_double_finSum (fun a b => (restrAdj M.adj a b : Int) * x a * x b)
    hFnn L hnd
  have hgeL : (L.length : Int) * 1 ≤ listSumInt (L.map (fun p => (restrAdj M.adj p.1 p.2 : Int) * x p.1 * x p.2)) := by
    apply listSumInt_ge_const
    intro p hp
    simp only [L, L1, L2, List.mem_append, List.mem_map] at hp
    rcases hp with ⟨m, _, rfl⟩ | ⟨m, _, rfl⟩
    · dsimp only
      rw [hxv m, hxv (nxt m), Int.mul_one, Int.mul_one]
      have hm : 0 < restrAdj M.adj (v m) (v (nxt m)) := hedge m
      omega
    · dsimp only
      rw [hxv (nxt m), hxv m, Int.mul_one, Int.mul_one]
      have hm : 0 < restrAdj M.adj (v m) (v (nxt m)) := hedge m
      have hsym : restrAdj M.adj (v (nxt m)) (v m) = restrAdj M.adj (v m) (v (nxt m)) :=
        M.adj_symm _ _
      rw [hsym]; omega
  have hlen : L.length = k + k := by
    simp [L, L1, L2, finList_length]
  rw [hlen, Int.mul_one] at hgeL
  simp only [twoTits, hsq] at hpos
  omega

lemma restr_no_degreeGeFour {r : Nat} (M : McKayDatum r) : ¬ HasDegreeGeFour (restrAdj M.adj) := by
  rintro ⟨u, nb, hinj, hedge⟩
  have hpd := restr_isPosDef M
  have hu_ne : ∀ a : Fin 4, nb a ≠ u := by
    intro a h
    have ha : 0 < M.adj u.succ (nb a).succ := hedge a
    rw [h, M.adj_diag] at ha
    omega
  let inNb : Fin r → Bool := fun w => finAny (fun a : Fin 4 => decide (nb a = w))
  let x : Fin r → Int := fun w => if w = u then 2 else if inNb w then 1 else 0
  have hxu : x u = 2 := by simp [x]
  have hxnb : ∀ a : Fin 4, x (nb a) = 1 := by
    intro a
    have h1 : inNb (nb a) = true := finAny_eq_true_iff.mpr ⟨a, by simp⟩
    simp [x, hu_ne a, h1]
  have hne : ∃ w, x w ≠ 0 := ⟨u, by rw [hxu]; decide⟩
  have hpos := hpd x hne
  have hsq : finSumInt r (fun w => 2 * (x w * x w)) = 16 := by
    have hterm : ∀ w, 2 * (x w * x w) = (if w = u then 8 else 0) + (if inNb w then 2 else 0) := by
      intro w
      by_cases hwu : w = u
      · subst hwu
        have hnot : inNb w = false := by
          cases h : inNb w
          · rfl
          · exfalso; rw [finAny_eq_true_iff] at h
            rcases h with ⟨a, ha⟩
            simp only [decide_eq_true_eq] at ha
            exact hu_ne a ha
        simp [x, hnot]
      · cases h : inNb w <;> simp [x, hwu, h]
    rw [finSumInt_congr hterm, finSumInt_add, finSumInt_ite_eq, finSumInt_injective_image nb hinj 2]
    rfl
  let L1 := (finList 4).map (fun a => (u, nb a))
  let L2 := (finList 4).map (fun a => (nb a, u))
  let L := L1 ++ L2
  have hnd : L.Nodup := by
    rw [List.nodup_append]
    refine ⟨?_, ?_, ?_⟩
    · exact list_nodup_map (fun a b h => hinj a b (congrArg Prod.snd h)) (finList_nodup 4)
    · exact list_nodup_map (fun a b h => hinj a b (congrArg Prod.fst h)) (finList_nodup 4)
    · intro p hp q hq hpq
      simp only [L1, L2, List.mem_map] at hp hq
      rcases hp with ⟨a, _, rfl⟩
      rcases hq with ⟨b, _, rfl⟩
      exact hu_ne b (congrArg Prod.fst hpq).symm
  have hFnn : ∀ a b, 0 ≤ (restrAdj M.adj a b : Int) * x a * x b := by
    intro a b
    have hx : ∀ w, 0 ≤ x w := fun w => by
      dsimp [x]
      by_cases h1 : w = u
      · simp [h1]
      · cases h2 : inNb w <;> simp [h1]
    exact Int.mul_nonneg (Int.mul_nonneg (Int.natCast_nonneg _) (hx a)) (hx b)
  have hle := listSumInt_le_double_finSum (fun a b => (restrAdj M.adj a b : Int) * x a * x b)
    hFnn L hnd
  have hgeL : (L.length : Int) * 2 ≤
      listSumInt (L.map (fun p => (restrAdj M.adj p.1 p.2 : Int) * x p.1 * x p.2)) := by
    apply listSumInt_ge_const
    intro p hp
    simp only [L, L1, L2, List.mem_append, List.mem_map] at hp
    rcases hp with ⟨a, _, rfl⟩ | ⟨a, _, rfl⟩
    · dsimp only
      rw [hxu, hxnb a]
      have ha : 0 < restrAdj M.adj u (nb a) := hedge a
      omega
    · dsimp only
      rw [hxnb a, hxu]
      have ha : 0 < restrAdj M.adj u (nb a) := hedge a
      have hsym : restrAdj M.adj (nb a) u = restrAdj M.adj u (nb a) := M.adj_symm _ _
      rw [hsym]; omega
  have hlen : L.length = 8 := by simp [L, L1, L2, finList_length]
  rw [hlen] at hgeL
  simp only [twoTits, hsq] at hpos
  omega

lemma restr_no_twoBranchPath {r : Nat} (M : McKayDatum r) (k : Nat) (hk : 2 ≤ k) :
    ¬ HasTwoBranchPath (restrAdj M.adj) k := by
  rintro ⟨_, p, a, b, c, d, hinj, hpath, hdisj, hab, hac, had, hbc, hbd, hcd, ha, hb, hc, hd⟩
  have hpd := restr_isPosDef M
  let inP : Fin r → Bool := fun w => finAny (fun i : Fin k => decide (p i = w))
  let x : Fin r → Int := fun w =>
    if inP w then 2
    else if w = a || w = b || w = c || w = d then 1
    else 0
  have hxp : ∀ i : Fin k, x (p i) = 2 := by
    intro i
    have hi : inP (p i) = true := finAny_eq_true_iff.mpr ⟨i, by simp⟩
    simp [x, hi]
  have hnotinP : ∀ w, (∀ i, p i ≠ w) → inP w = false := by
    intro w hw
    cases h : inP w
    · rfl
    · exfalso; rw [finAny_eq_true_iff] at h
      rcases h with ⟨i, hi⟩
      simp only [decide_eq_true_eq] at hi
      exact hw i hi
  have hxa : x a = 1 := by simp [x, hnotinP a (fun i => (hdisj i).1)]
  have hxb : x b = 1 := by simp [x, hnotinP b (fun i => (hdisj i).2.1)]
  have hxc : x c = 1 := by simp [x, hnotinP c (fun i => (hdisj i).2.2.1)]
  have hxd : x d = 1 := by simp [x, hnotinP d (fun i => (hdisj i).2.2.2)]
  let p0 : Fin r := p ⟨0, by omega⟩
  let pk : Fin r := p ⟨k - 1, by omega⟩
  have hne : ∃ w, x w ≠ 0 := ⟨p0, by rw [hxp]; decide⟩
  have hpos := hpd x hne
  have hsq : finSumInt r (fun w => 2 * (x w * x w)) = 8 * (k : Int) + 8 := by
    have hterm : ∀ w, 2 * (x w * x w) =
        (if inP w then 8 else 0) +
        (if w = a then 2 else 0) + (if w = b then 2 else 0) +
        (if w = c then 2 else 0) + (if w = d then 2 else 0) := by
      intro w
      by_cases hP : inP w = true
      · rw [finAny_eq_true_iff] at hP
        rcases hP with ⟨i, hi⟩
        simp only [decide_eq_true_eq] at hi
        subst hi
        have h1 := hdisj i
        have hPi : inP (p i) = true := finAny_eq_true_iff.mpr ⟨i, by simp⟩
        simp [x, hPi, h1.1, h1.2.1, h1.2.2.1, h1.2.2.2]
      · have hPf : inP w = false := by cases h : inP w <;> simp_all
        by_cases hwa : w = a
        · subst hwa; simp [x, hPf, hab, hac, had]
        · by_cases hwb : w = b
          · subst hwb; simp [x, hPf, Ne.symm hab, hbc, hbd]
          · by_cases hwc : w = c
            · subst hwc; simp [x, hPf, Ne.symm hac, Ne.symm hbc, hcd]
            · by_cases hwd : w = d
              · subst hwd; simp [x, hPf, Ne.symm had, Ne.symm hbd, Ne.symm hcd]
              · simp [x, hPf, hwa, hwb, hwc, hwd]
    rw [finSumInt_congr hterm, finSumInt_add, finSumInt_add, finSumInt_add, finSumInt_add]
    rw [finSumInt_injective_image p hinj 8]
    rw [finSumInt_ite_eq, finSumInt_ite_eq, finSumInt_ite_eq, finSumInt_ite_eq]
    omega
  let Lfwd := (finList (k - 1)).map (fun m =>
    (p ⟨m.val, by omega⟩, p ⟨m.val + 1, by omega⟩))
  let Lbwd := (finList (k - 1)).map (fun m =>
    (p ⟨m.val + 1, by omega⟩, p ⟨m.val, by omega⟩))
  let Lleaf : List (Fin r × Fin r) :=
    [(p0, a), (a, p0), (p0, b), (b, p0), (pk, c), (c, pk), (pk, d), (d, pk)]
  let L := Lfwd ++ Lbwd ++ Lleaf
  have hnd_path : (Lfwd ++ Lbwd).Nodup := by
    rw [List.nodup_append]
    refine ⟨?_, ?_, ?_⟩
    · exact list_nodup_map (fun m1 m2 h => by
        have h1 : (⟨m1.val, by omega⟩ : Fin k) = ⟨m2.val, by omega⟩ := hinj _ _ (congrArg Prod.fst h)
        exact Fin.ext (congrArg (fun z : Fin k => z.val) h1)) (finList_nodup (k - 1))
    · exact list_nodup_map (fun m1 m2 h => by
        have h1 : (⟨m1.val, by omega⟩ : Fin k) = ⟨m2.val, by omega⟩ := hinj _ _ (congrArg Prod.snd h)
        exact Fin.ext (congrArg (fun z : Fin k => z.val) h1)) (finList_nodup (k - 1))
    · intro e1 he1 e2 he2 heq
      simp only [Lfwd, Lbwd, List.mem_map] at he1 he2
      rcases he1 with ⟨m1, _, rfl⟩
      rcases he2 with ⟨m2, _, rfl⟩
      have h1 := congrArg (fun z : Fin k => z.val) (hinj _ _ (congrArg Prod.fst heq))
      have h2 := congrArg (fun z : Fin k => z.val) (hinj _ _ (congrArg Prod.snd heq))
      simp at h1 h2; omega
  have hnd_leaf : Lleaf.Nodup := by
    have hp0a := (hdisj ⟨0, by omega⟩).1
    have hp0b := (hdisj ⟨0, by omega⟩).2.1
    have hp0c := (hdisj ⟨0, by omega⟩).2.2.1
    have hp0d := (hdisj ⟨0, by omega⟩).2.2.2
    have hpka := (hdisj ⟨k - 1, by omega⟩).1
    have hpkb := (hdisj ⟨k - 1, by omega⟩).2.1
    have hpkc := (hdisj ⟨k - 1, by omega⟩).2.2.1
    have hpkd := (hdisj ⟨k - 1, by omega⟩).2.2.2
    simp only [Lleaf, List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false,
      Prod.mk.injEq, not_or, not_and, List.nodup_nil, and_true]
    refine ⟨⟨fun h _ => hp0a h, fun _ h => hab h, fun h _ => hp0b h, fun _ h => hac h,
             fun h _ => hp0c h, fun _ h => had h, fun h _ => hp0d h⟩,
            ⟨fun h _ => hp0a h.symm, hab, fun h _ => hpka h.symm, fun h _ => hac h,
             fun h _ => hpka h.symm, fun h _ => had h⟩,
            ⟨fun h _ => hp0b h, fun _ h => hbc h, fun h _ => hp0c h, fun _ h => hbd h,
             fun h _ => hp0d h⟩,
            ⟨fun h _ => hpkb h.symm, fun h _ => hbc h, fun h _ => hpkb h.symm, fun h _ => hbd h⟩,
            ⟨fun h _ => hpkc h, fun _ h => hcd h, fun h _ => hpkd h⟩,
            ⟨fun h _ => hpkc h.symm, hcd⟩,
            ⟨fun h _ => hpkd h, not_false⟩⟩
  have hnd : L.Nodup := by
    rw [List.nodup_append]
    refine ⟨hnd_path, hnd_leaf, ?_⟩
    intro e1 he1 e2 he2 heq
    subst heq
    simp only [List.mem_append, Lfwd, Lbwd, List.mem_map] at he1
    have hboth : ∃ i j : Fin k, e1 = (p i, p j) := by
      rcases he1 with ⟨m, _, rfl⟩ | ⟨m, _, rfl⟩
      · exact ⟨⟨m.val, by omega⟩, ⟨m.val + 1, by omega⟩, rfl⟩
      · exact ⟨⟨m.val + 1, by omega⟩, ⟨m.val, by omega⟩, rfl⟩
    rcases hboth with ⟨i, j, rfl⟩
    simp only [Lleaf, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at he2
    rcases he2 with ⟨_, h⟩ | ⟨h, _⟩ | ⟨_, h⟩ | ⟨h, _⟩ | ⟨_, h⟩ | ⟨h, _⟩ | ⟨_, h⟩ | ⟨h, _⟩
    · exact (hdisj j).1 h
    · exact (hdisj i).1 h
    · exact (hdisj j).2.1 h
    · exact (hdisj i).2.1 h
    · exact (hdisj j).2.2.1 h
    · exact (hdisj i).2.2.1 h
    · exact (hdisj j).2.2.2 h
    · exact (hdisj i).2.2.2 h
  have hFnn : ∀ u v, 0 ≤ (restrAdj M.adj u v : Int) * x u * x v := by
    intro u v
    have hx : ∀ w, 0 ≤ x w := fun w => by
      dsimp [x]
      cases inP w <;> cases (w = a || w = b || w = c || w = d) <;> decide
    exact Int.mul_nonneg (Int.mul_nonneg (Int.natCast_nonneg _) (hx u)) (hx v)
  let F := fun q : Fin r × Fin r => (restrAdj M.adj q.1 q.2 : Int) * x q.1 * x q.2
  have hle : listSumInt (L.map F) ≤
      finSumInt r (fun u => finSumInt r (fun v => (restrAdj M.adj u v : Int) * x u * x v)) :=
    listSumInt_le_double_finSum (fun u v => (restrAdj M.adj u v : Int) * x u * x v) hFnn L hnd
  have hmap_append : ∀ (A B : List (Fin r × Fin r)),
      listSumInt ((A ++ B).map F) = listSumInt (A.map F) + listSumInt (B.map F) := by
    intro A B
    induction A with
    | nil => simp [listSumInt]
    | cons a l ih => simp only [List.cons_append, List.map_cons, listSumInt, ih]; omega
  have hge_path : ((Lfwd ++ Lbwd).length : Int) * 4 ≤ listSumInt ((Lfwd ++ Lbwd).map F) := by
    apply listSumInt_ge_const
    intro e he
    simp only [List.mem_append, Lfwd, Lbwd, List.mem_map] at he
    rcases he with ⟨m, _, rfl⟩ | ⟨m, _, rfl⟩
    · dsimp [F]
      rw [hxp, hxp]
      have hm := hpath m.val (by omega)
      omega
    · dsimp [F]
      rw [hxp, hxp]
      have hm := hpath m.val (by omega)
      have hsym : restrAdj M.adj (p ⟨m.val + 1, by omega⟩) (p ⟨m.val, by omega⟩) =
                  restrAdj M.adj (p ⟨m.val, by omega⟩) (p ⟨m.val + 1, by omega⟩) :=
        M.adj_symm _ _
      rw [hsym]; omega
  have hge_leaf : (Lleaf.length : Int) * 2 ≤ listSumInt (Lleaf.map F) := by
    apply listSumInt_ge_const
    intro e he
    simp only [Lleaf, List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · dsimp [F, p0]; rw [hxp, hxa]; omega
    · dsimp [F, p0]; rw [hxa, hxp]; have hsym : restrAdj M.adj a p0 = restrAdj M.adj p0 a := M.adj_symm _ _; dsimp [p0] at hsym; rw [hsym]; omega
    · dsimp [F, p0]; rw [hxp, hxb]; omega
    · dsimp [F, p0]; rw [hxb, hxp]; have hsym : restrAdj M.adj b p0 = restrAdj M.adj p0 b := M.adj_symm _ _; dsimp [p0] at hsym; rw [hsym]; omega
    · dsimp [F, pk]; rw [hxp, hxc]; omega
    · dsimp [F, pk]; rw [hxc, hxp]; have hsym : restrAdj M.adj c pk = restrAdj M.adj pk c := M.adj_symm _ _; dsimp [pk] at hsym; rw [hsym]; omega
    · dsimp [F, pk]; rw [hxp, hxd]; omega
    · dsimp [F, pk]; rw [hxd, hxp]; have hsym : restrAdj M.adj d pk = restrAdj M.adj pk d := M.adj_symm _ _; dsimp [pk] at hsym; rw [hsym]; omega
  have hlen_path : (Lfwd ++ Lbwd).length = (k - 1) + (k - 1) := by
    simp [Lfwd, Lbwd, finList_length]
  have hlen_leaf : Lleaf.length = 8 := rfl
  rw [hmap_append] at hle
  rw [hlen_path] at hge_path
  rw [hlen_leaf] at hge_leaf
  have hcast : (((k - 1) + (k - 1) : Nat) : Int) * 4 = 8 * (k : Int) - 8 := by omega
  rw [hcast] at hge_path
  simp only [twoTits, hsq] at hpos
  omega

/-! ## Section 5: Concrete Non-Degenerate Witnesses (`C_3 / A_2`, `Q_8 / D_4`, `2T / E_6`) -/

def adjC3 : Fin 3 → Fin 3 → Nat := fun i j => if i = j then 0 else 1

def witnessC3 : McKayDatum 2 where
  dim := fun _ => 1
  adj := adjC3
  dim_zero := rfl
  dim_pos := fun _ => Nat.zero_lt_one
  adj_symm := by decide
  adj_diag := by decide
  dim_eigen := by decide
  connected := fun i j => by
    by_cases h : i = j
    · rw [h]; exact Reachable.refl j
    · exact Reachable.step (by simp [adjC3, h]) (Reachable.refl j)

-- Q_8 (order 8): 4 one-dimensional irreps (indices 0,1,2,3) and 1 two-dimensional irrep (index 4)
def dimQ8 : Fin 5 → Nat := fun i => if i.val = 4 then 2 else 1

def adjQ8 : Fin 5 → Fin 5 → Nat := fun i j =>
  if (i.val = 4 ∧ j.val < 4) ∨ (j.val = 4 ∧ i.val < 4) then 1 else 0

def witnessQ8 : McKayDatum 4 where
  dim := dimQ8
  adj := adjQ8
  dim_zero := rfl
  dim_pos := by decide
  adj_symm := by decide
  adj_diag := by decide
  dim_eigen := by decide
  connected := fun i j => by
    let c : Fin 5 := ⟨4, by decide⟩
    have hto : ∀ a : Fin 5, Reachable adjQ8 a c := fun a => by
      by_cases ha : a.val = 4
      · have heq : a = c := Fin.ext ha
        rw [heq]; exact Reachable.refl c
      · exact Reachable.step (by simp [adjQ8, c, ha, Nat.lt_of_le_of_ne (Nat.le_of_lt_succ a.isLt) ha])
          (Reachable.refl c)
    have hfrom : ∀ b : Fin 5, Reachable adjQ8 c b := fun b =>
      reachable_symm (by decide : ∀ x y, adjQ8 x y = adjQ8 y x) (hto b)
    exact reachable_trans (hto i) (hfrom j)

-- Binary tetrahedral group 2T = SL_2(𝔽_3) (order 24): Ẽ_6
-- Irreps: 0,1,2 (dim 1), 3,4,5 (dim 2), 6 (dim 3)
-- Edges: 0-3-6, 1-4-6, 2-5-6
def dim2T : Fin 7 → Nat := fun i =>
  if i.val < 3 then 1 else if i.val < 6 then 2 else 3

def adj2T : Fin 7 → Fin 7 → Nat := fun i j =>
  if (i.val < 3 ∧ j.val = i.val + 3) ∨
     (j.val < 3 ∧ i.val = j.val + 3) ∨
     (3 ≤ i.val ∧ i.val < 6 ∧ j.val = 6) ∨
     (3 ≤ j.val ∧ j.val < 6 ∧ i.val = 6)
  then 1 else 0

def witness2T : McKayDatum 6 where
  dim := dim2T
  adj := adj2T
  dim_zero := rfl
  dim_pos := by decide
  adj_symm := by decide
  adj_diag := by decide
  dim_eigen := by decide
  connected := fun i j => by
    let c : Fin 7 := ⟨6, by decide⟩
    have hto : ∀ a : Fin 7, Reachable adj2T a c := fun a => by
      by_cases ha6 : a.val = 6
      · have heq : a = c := Fin.ext ha6; rw [heq]; exact Reachable.refl c
      · by_cases ha3 : a.val < 3
        · let mid : Fin 7 := ⟨a.val + 3, by omega⟩
          have h1 : 0 < adj2T a mid := by simp [adj2T, mid, ha3]
          have h2 : 0 < adj2T mid c := by
            have hcond : 3 ≤ mid.val ∧ mid.val < 6 ∧ c.val = 6 := by
              dsimp [mid, c]; omega
            unfold adj2T
            rw [if_pos (Or.inr (Or.inr (Or.inl hcond)))]
            exact Nat.zero_lt_one
          exact Reachable.step h1 (Reachable.step h2 (Reachable.refl c))
        · have h1 : 0 < adj2T a c := by
            have hlt : a.val < 7 := a.isLt
            have hcond : 3 ≤ a.val ∧ a.val < 6 ∧ c.val = 6 := by dsimp [c]; omega
            unfold adj2T
            rw [if_pos (Or.inr (Or.inr (Or.inl hcond)))]
            exact Nat.zero_lt_one
          exact Reachable.step h1 (Reachable.refl c)
    have hfrom : ∀ b : Fin 7, Reachable adj2T c b := fun b =>
      reachable_symm (by decide : ∀ x y, adj2T x y = adj2T y x) (hto b)
    exact reachable_trans (hto i) (hfrom j)

end MO464215Proof

theorem OMA.solution : type_of% @OMA.S_mo_464215.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro r M
    exact ⟨MO464215Proof.ext_twoTits_nonneg M,
           MO464215Proof.ext_twoTits_eq_zero_iff M,
           MO464215Proof.ext_not_posDef M,
           MO464215Proof.restr_isPosDef M,
           MO464215Proof.restr_isConnected M,
           MO464215Proof.restr_isSimplyLaced M,
           MO464215Proof.restr_no_simpleCycle M,
           MO464215Proof.restr_no_degreeGeFour M,
           MO464215Proof.restr_no_twoBranchPath M⟩
  · exact ⟨MO464215Proof.witnessC3, fun _ => rfl, rfl⟩
  · refine ⟨MO464215Proof.witnessQ8, rfl, ⟨3, by decide⟩,
      fun a => ⟨a.val, by omega⟩,
      fun a b h => Fin.ext (congrArg (fun z : Fin 4 => z.val) h),
      by decide⟩
  · exact ⟨MO464215Proof.witness2T, rfl, rfl⟩
