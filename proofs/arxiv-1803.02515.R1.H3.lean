import OMAReductions.R_arxiv_1803_02515_R1

-- Step arxiv-1803.02515.R1.H3: hypothesis H3 of reduction arxiv-1803.02515.R1.
-- Vendors the merged root proof proofs/arxiv-1803.02515.lean verbatim (OMA.solution -> OMA.root;
-- statement import dropped because OMAReductions.R_arxiv_1803_02515_R1 already imports it).
-- All credit for the mathematics goes to the original proof author. 
open Finset PowerSeries
open scoped BigOperators PowerSeries.WithPiTopology

namespace OMA.P_arxiv_1803_02515

open OMA.S_arxiv_1803_02515

/-! ## Field Q(omega) -/

structure QOmega where
  re : ℚ
  im : ℚ
  deriving DecidableEq

namespace QOmega

lemma ext {a b : QOmega} (h1 : a.re = b.re) (h2 : a.im = b.im) : a = b := by
  cases a; cases b; congr

def omega : QOmega := ⟨0, 1⟩

instance : Zero QOmega := ⟨⟨0, 0⟩⟩
instance : One QOmega := ⟨⟨1, 0⟩⟩
instance : Add QOmega := ⟨fun x y => ⟨x.re + y.re, x.im + y.im⟩⟩
instance : Neg QOmega := ⟨fun x => ⟨-x.re, -x.im⟩⟩
instance : Mul QOmega := ⟨fun x y => ⟨x.re * y.re - x.im * y.im, x.re * y.im + x.im * y.re - x.im * y.im⟩⟩
instance : NatCast QOmega := ⟨fun n => ⟨n, 0⟩⟩
instance : IntCast QOmega := ⟨fun z => ⟨z, 0⟩⟩

@[simp] lemma zero_re : (0 : QOmega).re = 0 := rfl
@[simp] lemma zero_im : (0 : QOmega).im = 0 := rfl
@[simp] lemma one_re : (1 : QOmega).re = 1 := rfl
@[simp] lemma one_im : (1 : QOmega).im = 0 := rfl
@[simp] lemma add_re (x y : QOmega) : (x + y).re = x.re + y.re := rfl
@[simp] lemma add_im (x y : QOmega) : (x + y).im = x.im + y.im := rfl
@[simp] lemma neg_re (x : QOmega) : (-x).re = -x.re := rfl
@[simp] lemma neg_im (x : QOmega) : (-x).im = -x.im := rfl
@[simp] lemma mul_re (x y : QOmega) : (x * y).re = x.re * y.re - x.im * y.im := rfl
@[simp] lemma mul_im (x y : QOmega) : (x * y).im = x.re * y.im + x.im * y.re - x.im * y.im := rfl
@[simp] lemma natCast_re (n : ℕ) : (n : QOmega).re = n := rfl
@[simp] lemma natCast_im (n : ℕ) : (n : QOmega).im = 0 := rfl
@[simp] lemma intCast_re (z : ℤ) : (z : QOmega).re = z := rfl
@[simp] lemma intCast_im (z : ℤ) : (z : QOmega).im = 0 := rfl

private lemma norm_pos_of_ne_zero {x : QOmega} (hx : x ≠ 0) :
    x.re * x.re - x.re * x.im + x.im * x.im ≠ 0 := by
  intro h
  have hsq : (2 * x.re - x.im) ^ 2 + 3 * x.im ^ 2 = 0 := by linarith
  have h1 : (2 * x.re - x.im) ^ 2 ≥ 0 := sq_nonneg _
  have h2 : 3 * x.im ^ 2 ≥ 0 := by positivity
  have him : x.im = 0 := by nlinarith
  have hre : x.re = 0 := by nlinarith
  exact hx (QOmega.ext hre him)

noncomputable instance : Inv QOmega :=
  ⟨fun x => let d := x.re * x.re - x.re * x.im + x.im * x.im
    ⟨(x.re - x.im) / d, -x.im / d⟩⟩

@[simp] lemma inv_re (x : QOmega) :
    x⁻¹.re = (x.re - x.im) / (x.re * x.re - x.re * x.im + x.im * x.im) := rfl
@[simp] lemma inv_im (x : QOmega) :
    x⁻¹.im = -x.im / (x.re * x.re - x.re * x.im + x.im * x.im) := rfl

noncomputable instance : CommRing QOmega where
  add_assoc a b c := by apply QOmega.ext <;> simp <;> ring
  zero_add a := by apply QOmega.ext <;> simp
  add_zero a := by apply QOmega.ext <;> simp
  nsmul := nsmulRec
  zsmul := zsmulRec
  neg_add_cancel a := by apply QOmega.ext <;> simp
  add_comm a b := by apply QOmega.ext <;> simp <;> ring
  left_distrib a b c := by apply QOmega.ext <;> simp <;> ring
  right_distrib a b c := by apply QOmega.ext <;> simp <;> ring
  zero_mul a := by apply QOmega.ext <;> simp
  mul_zero a := by apply QOmega.ext <;> simp
  mul_assoc a b c := by apply QOmega.ext <;> simp <;> ring
  one_mul a := by apply QOmega.ext <;> simp
  mul_one a := by apply QOmega.ext <;> simp
  mul_comm a b := by apply QOmega.ext <;> simp <;> ring
  natCast_zero := by apply QOmega.ext <;> simp
  natCast_succ n := by apply QOmega.ext <;> simp
  intCast_ofNat n := by apply QOmega.ext <;> simp
  intCast_negSucc n := by apply QOmega.ext <;> simp

noncomputable instance : Field QOmega where
  exists_pair_ne := ⟨0, 1, by intro h; have := congrArg re h; simp at this⟩
  mul_inv_cancel x hx := by
    set d := x.re * x.re - x.re * x.im + x.im * x.im
    have hd : d ≠ 0 := norm_pos_of_ne_zero hx
    apply QOmega.ext
    · simp only [mul_re, inv_re, inv_im, one_re]
      calc x.re * ((x.re - x.im) / d) - x.im * (-x.im / d)
          = d / d := by ring
        _ = 1 := div_self hd
    · simp only [mul_im, inv_re, inv_im, one_im]
      ring
  inv_zero := by apply QOmega.ext <;> simp
  nnqsmul := _
  qsmul := _

lemma omega_sq : omega ^ 2 + omega + 1 = 0 := by apply QOmega.ext <;> simp [omega, sq]
lemma omega_cube : omega ^ 3 = 1 := by
  have := omega_sq
  linear_combination (omega - 1) * this
lemma omega_ne_zero : omega ≠ 0 := by intro h; have := congrArg im h; simp [omega] at this
lemma omega_inv : omega⁻¹ = omega ^ 2 := by
  apply mul_left_cancel₀ omega_ne_zero
  rw [mul_inv_cancel₀ omega_ne_zero, ← pow_succ', omega_cube]
lemma omega_sq_ne_zero : omega ^ 2 ≠ 0 := pow_ne_zero 2 omega_ne_zero
lemma omega_sq_inv : (omega ^ 2)⁻¹ = omega := by
  apply mul_left_cancel₀ omega_sq_ne_zero
  rw [mul_inv_cancel₀ omega_sq_ne_zero, ← pow_succ, omega_cube]

lemma omega_zpow_three_mul (u : ℤ) : omega ^ (3 * u) = 1 := by
  rw [zpow_mul, show omega ^ (3 : ℤ) = omega ^ 3 from rfl, omega_cube, one_zpow]

def ofRat : ℚ →+* QOmega where
  toFun r := ⟨r, 0⟩
  map_one' := rfl
  map_mul' _ _ := by apply QOmega.ext <;> simp
  map_zero' := rfl
  map_add' _ _ := by apply QOmega.ext <;> simp

lemma ofRat_injective : Function.Injective ofRat :=
  fun _ _ h => congrArg re h

@[simp] lemma ofRat_natCast (n : ℕ) : ofRat (n : ℚ) = (n : QOmega) := by
  apply QOmega.ext <;> simp [ofRat]

end QOmega

/-! ## q-Pochhammer products and basic identities -/

section QPochBase

variable {R : Type*} [CommRing R]

noncomputable def qPochFin (c : R) (r s M : ℕ) : R⟦X⟧ :=
  ∏ m ∈ range M, (1 - C c * (X : R⟦X⟧) ^ (r + m * s))

lemma coeff_mul_one_sub_X_pow_of_lt (f : R⟦X⟧) (c : R) {d k : ℕ} (hk : k < d) :
    (f * (1 - C c * (X : R⟦X⟧) ^ d)).coeff k = f.coeff k := by
  rw [mul_sub, mul_one, map_sub, ← mul_assoc, mul_comm f (C c), mul_assoc,
      coeff_C_mul, PowerSeries.coeff_mul_X_pow']
  simp [Nat.not_le_of_lt hk]

lemma coeff_qPochFin_mono (c : R) {r s : ℕ} (hr : 1 ≤ r) (hs : 1 ≤ s)
    {k M N : ℕ} (hk : k < M) (hMN : M ≤ N) :
    (qPochFin c r s N).coeff k = (qPochFin c r s M).coeff k := by
  induction N, hMN using Nat.le_induction with
  | base => rfl
  | succ n _ ih =>
    rw [qPochFin, prod_range_succ]
    change (qPochFin c r s n * (1 - C c * (X : R⟦X⟧) ^ (r + n * s))).coeff k = _
    rw [coeff_mul_one_sub_X_pow_of_lt _ _ (by nlinarith), ih]

noncomputable def qPoch (c : R) (r s : ℕ) : R⟦X⟧ :=
  PowerSeries.mk fun n => (qPochFin c r s (n + 1)).coeff n

lemma coeff_qPoch_eq_fin (c : R) {r s : ℕ} (hr : 1 ≤ r) (hs : 1 ≤ s)
    {k M : ℕ} (hk : k < M) : (qPoch c r s).coeff k = (qPochFin c r s M).coeff k := by
  rw [qPoch, PowerSeries.coeff_mk]
  rcases le_or_gt (k + 1) M with h | h
  · exact (coeff_qPochFin_mono c hr hs (Nat.lt_succ_self k) h).symm
  · exact coeff_qPochFin_mono c hr hs hk (Nat.le_of_lt h)

lemma constantCoeff_qPoch (c : R) {r s : ℕ} (hr : 1 ≤ r) (hs : 1 ≤ s) :
    constantCoeff (qPoch c r s) = 1 := by
  rw [← PowerSeries.coeff_zero_eq_constantCoeff, coeff_qPoch_eq_fin c hr hs (by omega : 0 < 1)]
  simp [qPochFin, Nat.ne_of_gt hr]

lemma isUnit_qPoch (c : R) {r s : ℕ} (hr : 1 ≤ r) (hs : 1 ≤ s) : IsUnit (qPoch c r s) :=
  PowerSeries.isUnit_iff_constantCoeff.mpr (by rw [constantCoeff_qPoch c hr hs]; exact isUnit_one)

lemma coeff_mul_eq_of_eq {f1 f2 g1 g2 : R⟦X⟧} {n : ℕ}
    (hf : ∀ k ≤ n, f1.coeff k = f2.coeff k) (hg : ∀ k ≤ n, g1.coeff k = g2.coeff k) :
    (f1 * g1).coeff n = (f2 * g2).coeff n := by
  rw [PowerSeries.coeff_mul, PowerSeries.coeff_mul]
  refine sum_congr rfl fun ij hij => ?_
  have hsum := mem_antidiagonal.mp hij
  rw [hf ij.1 (by omega), hg ij.2 (by omega)]

lemma coeff_eq_of_mul_eq {P Q A B : R⟦X⟧} {n : ℕ}
    (hAQ : ∀ k ≤ n, (A * Q).coeff k = (P * B).coeff k)
    (hBQ : ∀ k ≤ n, Q.coeff k = B.coeff k)
    (hQ0 : IsUnit (Q.coeff 0)) : P.coeff n = A.coeff n := by
  suffices ∀ k ≤ n, P.coeff k = A.coeff k from this n (le_refl n)
  intro k
  induction k using Nat.strong_induction_on with
  | h k ih =>
    intro hkn
    have hmul := hAQ k hkn
    rw [PowerSeries.coeff_mul, PowerSeries.coeff_mul] at hmul
    have hrest : ∑ ij ∈ (antidiagonal k).erase (k, 0), A.coeff ij.1 * Q.coeff ij.2 =
        ∑ ij ∈ (antidiagonal k).erase (k, 0), P.coeff ij.1 * B.coeff ij.2 := by
      refine sum_congr rfl fun ij hij => ?_
      have hijA := (mem_erase.mp hij).2
      have hne : ij ≠ (k, 0) := (mem_erase.mp hij).1
      have hsum : ij.1 + ij.2 = k := mem_antidiagonal.mp hijA
      have hlt : ij.1 < k := by
        by_contra hge
        have h1 : ij.1 = k := by omega
        have h2 : ij.2 = 0 := by omega
        exact hne (Prod.ext h1 h2)
      rw [ih ij.1 hlt (by omega), hBQ ij.2 (by omega)]
    have hk0 : (k, 0) ∈ antidiagonal k := mem_antidiagonal.mpr (add_zero k)
    rw [← add_sum_erase _ _ hk0, ← add_sum_erase _ _ hk0, hrest, ← hBQ 0 (by omega)] at hmul
    have hdiff : (A.coeff k - P.coeff k) * Q.coeff 0 = 0 := by
      have := sub_eq_zero.mpr (add_right_cancel hmul)
      linear_combination this
    exact (sub_eq_zero.mp (hQ0.mul_left_eq_zero.mp hdiff)).symm

lemma eq_of_X_pow_mul_eq {d : ℕ} {f g : R⟦X⟧}
    (h : (X : R⟦X⟧) ^ d * f = (X : R⟦X⟧) ^ d * g) : f = g := by
  apply PowerSeries.ext; intro n
  have := congrArg (PowerSeries.coeff (n + d)) h
  simpa [PowerSeries.coeff_X_pow_mul'] using this

lemma qPoch_diff_sq (c : R) {r s : ℕ} (hr : 1 ≤ r) (hs : 1 ≤ s) :
    qPoch c r s * qPoch (-c) r s = qPoch (c ^ 2) (2 * r) (2 * s) := by
  apply PowerSeries.ext; intro n
  rw [coeff_qPoch_eq_fin (c ^ 2) (by omega) (by omega) (M := n + 1) (by omega)]
  have hfin : qPochFin c r s (n + 1) * qPochFin (-c) r s (n + 1) =
      qPochFin (c ^ 2) (2 * r) (2 * s) (n + 1) := by
    rw [qPochFin, qPochFin, qPochFin, ← prod_mul_distrib]
    refine prod_congr rfl fun m _ => ?_
    rw [map_neg, map_pow, show 2 * r + m * (2 * s) = (r + m * s) + (r + m * s) by ring, pow_add]; ring
  rw [← hfin]
  exact coeff_mul_eq_of_eq
    (fun k hk => coeff_qPoch_eq_fin c hr hs (M := n + 1) (by omega))
    (fun k hk => coeff_qPoch_eq_fin (-c) hr hs (M := n + 1) (by omega))

lemma qPoch_split_two (c : R) {r s : ℕ} (hr : 1 ≤ r) (hs : 1 ≤ s) :
    qPoch c r s = qPoch c r (2 * s) * qPoch c (r + s) (2 * s) := by
  apply PowerSeries.ext; intro n
  rw [coeff_qPoch_eq_fin c hr hs (M := 2 * (n + 1)) (by omega)]
  have hfin : qPochFin c r s (2 * (n + 1)) =
      qPochFin c r (2 * s) (n + 1) * qPochFin c (r + s) (2 * s) (n + 1) := by
    have hsplit : ∀ M : ℕ, qPochFin c r s (2 * M) =
        qPochFin c r (2 * s) M * qPochFin c (r + s) (2 * s) M := by
      intro M
      induction M with
      | zero => simp [qPochFin]
      | succ M ih =>
        rw [show 2 * (M + 1) = 2 * M + 1 + 1 by omega, qPochFin, prod_range_succ, prod_range_succ]
        change qPochFin c r s (2 * M) * _ * _ = _
        rw [ih]
        have h1 : qPochFin c r (2 * s) (M + 1) =
            qPochFin c r (2 * s) M * (1 - C c * (X : R⟦X⟧) ^ (r + M * (2 * s))) := prod_range_succ _ M
        have h2 : qPochFin c (r + s) (2 * s) (M + 1) =
            qPochFin c (r + s) (2 * s) M * (1 - C c * (X : R⟦X⟧) ^ (r + s + M * (2 * s))) := prod_range_succ _ M
        rw [h1, h2]
        have e1 : r + 2 * M * s = r + M * (2 * s) := by ring
        have e2 : r + (2 * M + 1) * s = r + s + M * (2 * s) := by ring
        rw [e1, e2]; ring
    exact hsplit (n + 1)
  rw [hfin]
  exact (coeff_mul_eq_of_eq
    (fun k hk => coeff_qPoch_eq_fin c hr (by omega) (M := n + 1) (by omega))
    (fun k hk => coeff_qPoch_eq_fin c (by omega) (by omega) (M := n + 1) (by omega))).symm

lemma qPoch_split_three (c : R) {r s : ℕ} (hr : 1 ≤ r) (hs : 1 ≤ s) :
    qPoch c r s =
      qPoch c r (3 * s) * qPoch c (r + s) (3 * s) * qPoch c (r + 2 * s) (3 * s) := by
  apply PowerSeries.ext; intro n
  rw [coeff_qPoch_eq_fin c hr hs (M := 3 * (n + 1)) (by omega)]
  have hfin : qPochFin c r s (3 * (n + 1)) =
      qPochFin c r (3 * s) (n + 1) * qPochFin c (r + s) (3 * s) (n + 1) *
        qPochFin c (r + 2 * s) (3 * s) (n + 1) := by
    have hsplit : ∀ M : ℕ, qPochFin c r s (3 * M) =
        qPochFin c r (3 * s) M * qPochFin c (r + s) (3 * s) M * qPochFin c (r + 2 * s) (3 * s) M := by
      intro M
      induction M with
      | zero => simp [qPochFin]
      | succ M ih =>
        rw [show 3 * (M + 1) = 3 * M + 1 + 1 + 1 by omega, qPochFin,
            prod_range_succ, prod_range_succ, prod_range_succ]
        change qPochFin c r s (3 * M) * _ * _ * _ = _
        rw [ih]
        have h1 : qPochFin c r (3 * s) (M + 1) =
            qPochFin c r (3 * s) M * (1 - C c * (X : R⟦X⟧) ^ (r + M * (3 * s))) := prod_range_succ _ M
        have h2 : qPochFin c (r + s) (3 * s) (M + 1) =
            qPochFin c (r + s) (3 * s) M * (1 - C c * (X : R⟦X⟧) ^ (r + s + M * (3 * s))) := prod_range_succ _ M
        have h3 : qPochFin c (r + 2 * s) (3 * s) (M + 1) =
            qPochFin c (r + 2 * s) (3 * s) M * (1 - C c * (X : R⟦X⟧) ^ (r + 2 * s + M * (3 * s))) := prod_range_succ _ M
        rw [h1, h2, h3]
        have e1 : r + 3 * M * s = r + M * (3 * s) := by ring
        have e2 : r + (3 * M + 1) * s = r + s + M * (3 * s) := by ring
        have e3 : r + (3 * M + 1 + 1) * s = r + 2 * s + M * (3 * s) := by ring
        rw [e1, e2, e3]; ring
    exact hsplit (n + 1)
  rw [hfin]
  have h12 : ∀ k ≤ n, (qPoch c r (3 * s) * qPoch c (r + s) (3 * s)).coeff k =
      (qPochFin c r (3 * s) (n + 1) * qPochFin c (r + s) (3 * s) (n + 1)).coeff k :=
    fun k hk => coeff_mul_eq_of_eq
      (fun j hj => coeff_qPoch_eq_fin c hr (by omega) (M := n + 1) (by omega))
      (fun j hj => coeff_qPoch_eq_fin c (by omega) (by omega) (M := n + 1) (by omega))
  exact (coeff_mul_eq_of_eq h12
    (fun k hk => coeff_qPoch_eq_fin c (by omega) (by omega) (M := n + 1) (by omega))).symm

lemma qPoch_euler_neg2 : qPoch (-1 : R) 2 2 * qPoch (1 : R) 2 4 = 1 := by
  have h1 := qPoch_diff_sq (1 : R) (r := 2) (s := 2) (by omega) (by omega)
  have h2 := qPoch_split_two (1 : R) (r := 2) (s := 2) (by omega) (by omega)
  have hu := isUnit_qPoch (1 : R) (r := 4) (s := 4) (by omega) (by omega)
  apply hu.mul_right_cancel
  calc qPoch (-1 : R) 2 2 * qPoch (1 : R) 2 4 * qPoch (1 : R) 4 4
      = qPoch (-1 : R) 2 2 * (qPoch (1 : R) 2 4 * qPoch (1 : R) 4 4) := by ring
    _ = qPoch (-1 : R) 2 2 * qPoch (1 : R) 2 2 := by rw [← h2]
    _ = qPoch (1 : R) 2 2 * qPoch (-1 : R) 2 2 := by ring
    _ = qPoch (1 : R) 4 4 := by simpa using h1
    _ = 1 * qPoch (1 : R) 4 4 := by ring

end QPochBase

/-! ## Product-side generating functions -/

section ProdGenFun

private lemma coeff_genFun_indicator (P : ℕ → ℕ → Prop) [∀ k c, Decidable (P k c)] (n : ℕ) :
    ((Nat.Partition.genFun (R := ℚ) (fun k c => if P k c then 1 else 0)).coeff n : ℚ) =
      ((countPartitions n fun p => ∀ a ∈ p.parts, P a (p.parts.count a) : ℕ) : ℚ) := by
  rw [Nat.Partition.coeff_genFun]
  classical
  have hpart : ∀ p : Nat.Partition n,
      (Multiset.toFinsupp p.parts).prod (fun k c => if P k c then (1 : ℚ) else 0) =
        if ∀ a ∈ p.parts, P a (p.parts.count a) then (1 : ℚ) else 0 := by
    intro p
    rw [Finsupp.prod]
    by_cases hp : ∀ a ∈ p.parts, P a (p.parts.count a)
    · rw [if_pos hp]
      refine Finset.prod_eq_one fun a ha => ?_
      have ham : a ∈ p.parts := Multiset.count_ne_zero.mp (by simpa [Finsupp.mem_support_iff] using ha)
      simp [hp a ham]
    · rw [if_neg hp]
      push Not at hp
      rcases hp with ⟨a, ham, hna⟩
      have hsup : a ∈ (Multiset.toFinsupp p.parts).support := by
        simpa [Finsupp.mem_support_iff] using Multiset.count_ne_zero.mpr ham
      exact Finset.prod_eq_zero hsup (by simp [hna])
  simp_rw [hpart, sum_boole]
  rw [countPartitions, Fintype.card_subtype]

private lemma geo_factor_eq_inv (k : ℕ) (hk : 1 ≤ k) :
    (1 - (X : ℚ⟦X⟧) ^ k) * (1 + ∑' j : ℕ, (X : ℚ⟦X⟧) ^ (k * (j + 1))) = 1 := by
  let g : ℚ⟦X⟧ := 1 + ∑' j : ℕ, (X : ℚ⟦X⟧) ^ (k * (j + 1))
  have hs : Summable fun j : ℕ => (X : ℚ⟦X⟧) ^ (k * (j + 1)) := by
    have := Nat.Partition.summable_genFun_term (R := ℚ) (fun _ _ => (1 : ℚ)) (k - 1)
    simpa [PowerSeries.smul_eq_C_mul, show k - 1 + 1 = k by omega] using this
  have hcoeff : ∀ d : ℕ, g.coeff d = if k ∣ d then 1 else 0 := by
    intro d
    dsimp [g]
    rw [_root_.map_add, hs.map_tsum _ (PowerSeries.WithPiTopology.continuous_coeff ℚ d)]
    cases d with
    | zero =>
      simp only [dvd_zero, ↓reduceIte, PowerSeries.coeff_zero_eq_constantCoeff, map_one,
        map_pow, PowerSeries.constantCoeff_X]
      have h0 : ∀ j : ℕ, ((0 : ℚ) ^ (k * (j + 1))) = 0 := fun j => zero_pow (by positivity)
      simp [h0]
    | succ d =>
      rw [PowerSeries.coeff_one, if_neg (Nat.succ_ne_zero d), zero_add]
      by_cases hd : k ∣ d + 1
      · rw [if_pos hd]
        rcases hd with ⟨q, hq⟩
        have hqpos : 1 ≤ q := by
          rcases q with _ | q <;> omega
        rw [tsum_eq_single (q - 1)]
        · rw [PowerSeries.coeff_X_pow, if_pos (by rw [Nat.sub_add_cancel hqpos]; exact hq)]
        · intro j hj
          rw [PowerSeries.coeff_X_pow, if_neg]
          intro h
          have : k * (j + 1) = k * q := by omega
          have := mul_left_cancel₀ (by positivity : k ≠ 0) this
          omega
      · rw [if_neg hd]
        have hzero : ∀ j : ℕ, ((X : ℚ⟦X⟧) ^ (k * (j + 1))).coeff (d + 1) = 0 := by
          intro j
          rw [PowerSeries.coeff_X_pow, if_neg]
          intro h
          exact hd ⟨j + 1, by omega⟩
        simp [hzero]
  apply PowerSeries.ext; intro d
  rw [sub_mul, one_mul, map_sub, hcoeff d]
  cases lt_or_ge d k with
  | inl hdk =>
    have h0 : (X ^ k * g).coeff d = 0 := by
      rw [PowerSeries.coeff_X_pow_mul']
      simp [Nat.not_le_of_lt hdk]
    rw [h0, sub_zero]
    cases d with
    | zero => simp
    | succ d =>
      rw [if_neg (Nat.not_dvd_of_pos_of_lt (Nat.succ_pos d) hdk), PowerSeries.coeff_one,
          if_neg (Nat.succ_ne_zero d)]
  | inr hkd =>
    rw [PowerSeries.coeff_X_pow_mul' g k d, if_pos hkd, hcoeff (d - k)]
    have hdiv : k ∣ d ↔ k ∣ (d - k) := ⟨fun h => Nat.dvd_sub h (dvd_refl k),
      fun ⟨q, hq⟩ => ⟨q + 1, by rw [Nat.mul_add_one]; omega⟩⟩
    simp only [hdiv]
    have hdne : d ≠ 0 := by omega
    rw [PowerSeries.coeff_one, if_neg hdne]
    split_ifs <;> ring

private lemma genFun_coeff_eventually {f : ℕ → ℕ → ℚ} {n M : ℕ}
    (hfac : ∀ i, M ≤ i → ∀ d ≤ n,
      (1 + ∑' j : ℕ, f (i + 1) (j + 1) • (X : ℚ⟦X⟧) ^ ((i + 1) * (j + 1))).coeff d =
        if d = 0 then 1 else 0) :
    (Nat.Partition.genFun (R := ℚ) f).coeff n =
      (∏ i ∈ range M, (1 + ∑' j : ℕ, f (i + 1) (j + 1) • (X : ℚ⟦X⟧) ^ ((i + 1) * (j + 1)))).coeff n := by
  let g := Nat.Partition.genFun (R := ℚ) f
  let F : ℕ → ℚ⟦X⟧ := fun i => 1 + ∑' j : ℕ, f (i + 1) (j + 1) • (X : ℚ⟦X⟧) ^ ((i + 1) * (j + 1))
  have hp : HasProd F g := Nat.Partition.hasProd_genFun f
  have hc := (PowerSeries.WithPiTopology.continuous_coeff ℚ n).continuousAt.tendsto.comp hp.tendsto_prod_nat
  have heq : ∀ K, M ≤ K → (∏ i ∈ range K, F i).coeff n = (∏ i ∈ range M, F i).coeff n := by
    intro K hMK
    induction K, hMK using Nat.le_induction with
    | base => rfl
    | succ k hk ih =>
      rw [prod_range_succ, PowerSeries.coeff_mul, ← ih]
      have h0 : ∀ ij ∈ antidiagonal n,
          (∏ i ∈ range k, F i).coeff ij.1 * (F k).coeff ij.2 =
          if ij.2 = 0 then (∏ i ∈ range k, F i).coeff n else 0 := by
        intro ij hij
        have hsum := mem_antidiagonal.mp hij
        rw [hfac k hk ij.2 (by omega)]
        split_ifs with h
        · rw [h, add_zero] at hsum; rw [hsum, mul_one]
        · rw [mul_zero]
      rw [sum_congr rfl h0]
      have hflt : (antidiagonal n).filter (fun ij => ij.2 = 0) = {(n, 0)} := by
        ext ⟨a, b⟩
        simp only [mem_filter, HasAntidiagonal.mem_antidiagonal, mem_singleton, Prod.mk.injEq]
        omega
      rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, hflt, Finset.sum_const,
          Finset.card_singleton, one_smul]
  have hconst : ∀ᶠ K in Filter.atTop, (∏ i ∈ range K, F i).coeff n = (∏ i ∈ range M, F i).coeff n :=
    Filter.eventually_atTop.mpr ⟨M, heq⟩
  have hlim : Filter.Tendsto (fun K => (∏ i ∈ range K, F i).coeff n) Filter.atTop
      (nhds ((∏ i ∈ range M, F i).coeff n)) :=
    tendsto_const_nhds.congr' (hconst.mono fun _ h => h.symm)
  exact (tendsto_nhds_unique hc hlim)

private lemma coeff_genFun_tail_vanish (f : ℕ → ℕ → ℚ) {n i : ℕ} (hi : n ≤ i) :
    ∀ d ≤ n, (1 + ∑' j : ℕ, f (i + 1) (j + 1) • (X : ℚ⟦X⟧) ^ ((i + 1) * (j + 1))).coeff d =
      if d = 0 then 1 else 0 := by
  intro d hd
  have hs := Nat.Partition.summable_genFun_term (R := ℚ) f i
  rw [_root_.map_add, hs.map_tsum _ (PowerSeries.WithPiTopology.continuous_coeff ℚ d)]
  have h0 : ∀ j : ℕ, (f (i + 1) (j + 1) • (X : ℚ⟦X⟧) ^ ((i + 1) * (j + 1))).coeff d = 0 := by
    intro j
    rw [PowerSeries.smul_eq_C_mul, PowerSeries.coeff_C_mul]
    cases d with
    | zero => simp [PowerSeries.coeff_X_pow]
    | succ d =>
      have hlt : d + 1 < (i + 1) * (j + 1) := by nlinarith
      rw [PowerSeries.coeff_X_pow, if_neg (by omega), mul_zero]
  simp only [h0, tsum_zero, add_zero, PowerSeries.coeff_one]

private lemma prod_qPochFin_mod12 (S : Finset ℕ) (hS : ∀ r ∈ S, 1 ≤ r ∧ r ≤ 11) (M : ℕ) :
    ∏ r ∈ S, qPochFin (1 : ℚ) r 12 M =
      ∏ i ∈ (range (12 * M)).filter (fun i => (i + 1) % 12 ∈ S), (1 - (X : ℚ⟦X⟧) ^ (i + 1)) := by
  simp only [qPochFin, map_one, one_mul]
  rw [Finset.prod_sigma']
  refine Finset.prod_bij (fun p _ => (p.1 - 1) + 12 * p.2) ?_ ?_ ?_ ?_
  · rintro ⟨r, m⟩ hp
    rw [mem_sigma, mem_range] at hp
    have hr := hS r hp.1
    have hm : m < M := hp.2
    dsimp only
    rw [mem_filter, mem_range]
    refine ⟨by omega, ?_⟩
    rw [show r - 1 + 12 * m + 1 = r + 12 * m by omega, Nat.add_mul_mod_self_left,
        Nat.mod_eq_of_lt (by omega)]
    exact hp.1
  · rintro ⟨r1, m1⟩ hp1 ⟨r2, m2⟩ hp2 heq
    dsimp only at heq ⊢
    rw [mem_sigma] at hp1 hp2
    have h1 := hS r1 hp1.1
    have h2 := hS r2 hp2.1
    have hr : r1 = r2 := by omega
    have hm : m1 = m2 := by omega
    subst hr hm; rfl
  · intro i hi
    rw [mem_filter, mem_range] at hi
    refine ⟨⟨(i + 1) % 12, i / 12⟩, ?_, ?_⟩
    · rw [mem_sigma, mem_range]
      exact ⟨hi.2, by dsimp; omega⟩
    · have hmod := hS ((i + 1) % 12) hi.2
      dsimp only
      omega
  · rintro ⟨r, m⟩ hp
    rw [mem_sigma] at hp
    have hr := hS r hp.1
    dsimp only; congr 2; omega

private lemma coeff_prod_qPoch_eq_fin (S : Finset ℕ) (hS : ∀ r ∈ S, 1 ≤ r ∧ r ≤ 11)
    {M k : ℕ} (hk : k < M) :
    (∏ r ∈ S, qPoch (1 : ℚ) r 12).coeff k = (∏ r ∈ S, qPochFin (1 : ℚ) r 12 M).coeff k := by
  induction S using Finset.induction_on generalizing k with
  | empty => simp
  | @insert a s has ih =>
    rw [prod_insert has, prod_insert has, PowerSeries.coeff_mul, PowerSeries.coeff_mul]
    refine sum_congr rfl fun ij hij => ?_
    have hsum := mem_antidiagonal.mp hij
    have ha := hS a (mem_insert_self a s)
    have h1 : ij.1 < M := by omega
    have h2 : ij.2 < M := by omega
    rw [coeff_qPoch_eq_fin (1 : ℚ) ha.1 (by omega) h1,
        ih (fun r hr => hS r (mem_insert_of_mem hr)) h2]

theorem genFun_prod_mod12_eq (S : Finset ℕ) (hS : ∀ r ∈ S, 1 ≤ r ∧ r ≤ 11) :
    (∏ r ∈ S, qPoch (1 : ℚ) r 12) *
        Nat.Partition.genFun (R := ℚ) (fun k _ => if k % 12 ∈ S then 1 else 0) = 1 := by
  apply PowerSeries.ext; intro n
  let P : ℚ⟦X⟧ := ∏ r ∈ S, qPoch (1 : ℚ) r 12
  let G : ℚ⟦X⟧ := Nat.Partition.genFun (R := ℚ) (fun k _ => if k % 12 ∈ S then 1 else 0)
  let M : ℕ := n + 1
  let Q : ℚ⟦X⟧ := ∏ r ∈ S, qPochFin (1 : ℚ) r 12 M
  let F : ℕ → ℚ⟦X⟧ := fun i =>
    1 + ∑' j : ℕ, (if (i + 1) % 12 ∈ S then (1 : ℚ) else 0) • (X : ℚ⟦X⟧) ^ ((i + 1) * (j + 1))
  have hF_mul : ∀ i ∈ range (12 * M),
      (if (i + 1) % 12 ∈ S then 1 - (X : ℚ⟦X⟧) ^ (i + 1) else 1) * F i = 1 := by
    intro i _
    by_cases hi : (i + 1) % 12 ∈ S
    · simp only [F, if_pos hi, one_smul]
      exact geo_factor_eq_inv (i + 1) (Nat.succ_pos i)
    · simp only [F, if_neg hi, zero_smul, tsum_zero, add_zero, mul_one]
  have hGQ : Q * ∏ i ∈ range (12 * M), F i = 1 := by
    dsimp only [Q]
    rw [prod_qPochFin_mod12 S hS M]
    have hsplit : ∏ i ∈ range (12 * M), (if (i + 1) % 12 ∈ S then 1 - (X : ℚ⟦X⟧) ^ (i + 1) else 1) =
        ∏ i ∈ (range (12 * M)).filter (fun i => (i + 1) % 12 ∈ S), (1 - (X : ℚ⟦X⟧) ^ (i + 1)) := by
      rw [prod_filter]
    rw [← hsplit, ← prod_mul_distrib]
    exact prod_eq_one hF_mul
  have hPG : ∀ k ≤ n, (P * G).coeff k = (Q * ∏ i ∈ range (12 * M), F i).coeff k := by
    intro k hk
    rw [PowerSeries.coeff_mul, PowerSeries.coeff_mul]
    refine sum_congr rfl fun ij hij => ?_
    have hsum := mem_antidiagonal.mp hij
    have hkM : ij.1 < M := by dsimp [M]; omega
    have h2M : ij.2 ≤ 12 * M := by dsimp [M]; omega
    rw [coeff_prod_qPoch_eq_fin S hS hkM]
    congr 1
    exact genFun_coeff_eventually (n := ij.2) (M := 12 * M)
      (fun i hi d hd => coeff_genFun_tail_vanish
        (fun k _ => if k % 12 ∈ S then 1 else 0) (le_trans h2M hi) d hd)
  rw [hPG n (le_refl n), hGQ]

private lemma distinct_factor_eq (k : ℕ) :
    (1 - (X : ℚ⟦X⟧) ^ k) * (1 + ∑' j : ℕ, (if j + 1 ≤ 1 then (1 : ℚ) else 0) • (X : ℚ⟦X⟧) ^ (k * (j + 1))) =
      1 - (X : ℚ⟦X⟧) ^ (2 * k) := by
  have hts : (∑' j : ℕ, (if j + 1 ≤ 1 then (1 : ℚ) else 0) • (X : ℚ⟦X⟧) ^ (k * (j + 1))) =
      (X : ℚ⟦X⟧) ^ k := by
    rw [tsum_eq_single 0]
    · simp
    · intro j hj
      have : ¬ (j + 1 ≤ 1) := by omega
      simp [this]
  rw [hts, show 2 * k = k + k by omega, pow_add]
  ring

theorem genFun_prod2_eq :
    (∏ r ∈ ({2, 3, 4, 8, 9, 10} : Finset ℕ), qPoch (1 : ℚ) r 12) *
        Nat.Partition.genFun (R := ℚ) (fun k c =>
          if (k % 6 = 2 ∨ k % 6 = 3 ∨ k % 6 = 4) ∧ (k % 6 = 3 → c ≤ 1) then 1 else 0) =
      qPoch (1 : ℚ) 6 12 := by
  let S2 : Finset ℕ := {2, 3, 4, 8, 9, 10}
  have hS2 : ∀ r ∈ S2, 1 ≤ r ∧ r ≤ 11 := by decide
  let f2 : ℕ → ℕ → ℚ := fun k c =>
    if (k % 6 = 2 ∨ k % 6 = 3 ∨ k % 6 = 4) ∧ (k % 6 = 3 → c ≤ 1) then 1 else 0
  apply PowerSeries.ext; intro n
  let M : ℕ := n + 1
  let P : ℚ⟦X⟧ := ∏ r ∈ S2, qPoch (1 : ℚ) r 12
  let G : ℚ⟦X⟧ := Nat.Partition.genFun (R := ℚ) f2
  let Q : ℚ⟦X⟧ := ∏ r ∈ S2, qPochFin (1 : ℚ) r 12 M
  let F : ℕ → ℚ⟦X⟧ := fun i =>
    1 + ∑' j : ℕ, f2 (i + 1) (j + 1) • (X : ℚ⟦X⟧) ^ ((i + 1) * (j + 1))
  have hF_mul : ∀ i ∈ range (12 * M),
      (if (i + 1) % 12 ∈ S2 then 1 - (X : ℚ⟦X⟧) ^ (i + 1) else 1) * F i =
        if (i + 1) % 6 = 3 then 1 - (X : ℚ⟦X⟧) ^ (2 * (i + 1)) else 1 := by
    intro i _
    have hmod : ((i + 1) % 12 ∈ S2) ↔ ((i + 1) % 6 = 2 ∨ (i + 1) % 6 = 3 ∨ (i + 1) % 6 = 4) := by
      simp only [S2, mem_insert, mem_singleton]; omega
    by_cases h3 : (i + 1) % 6 = 3
    · have hiS : (i + 1) % 12 ∈ S2 := hmod.mpr (Or.inr (Or.inl h3))
      rw [if_pos hiS, if_pos h3]
      have hFi : F i = 1 + ∑' j : ℕ, (if j + 1 ≤ 1 then (1 : ℚ) else 0) • (X : ℚ⟦X⟧) ^ ((i + 1) * (j + 1)) := by
        dsimp only [F, f2]
        congr 1; ext j; simp [h3]
      rw [hFi]
      exact distinct_factor_eq (i + 1)
    · rw [if_neg h3]
      by_cases hiS : (i + 1) % 12 ∈ S2
      · rw [if_pos hiS]
        have h24 : (i + 1) % 6 = 2 ∨ (i + 1) % 6 = 4 := by
          rcases hmod.mp hiS with h | h | h
          · exact Or.inl h
          · exact absurd h h3
          · exact Or.inr h
        have hFi : F i = 1 + ∑' j : ℕ, (X : ℚ⟦X⟧) ^ ((i + 1) * (j + 1)) := by
          dsimp only [F, f2]
          congr 1; ext j
          rcases h24 with h | h <;> simp [h]
        rw [hFi]
        exact geo_factor_eq_inv (i + 1) (Nat.succ_pos i)
      · rw [if_neg hiS]
        have hnot : ¬ ((i + 1) % 6 = 2 ∨ (i + 1) % 6 = 3 ∨ (i + 1) % 6 = 4) := fun h => hiS (hmod.mpr h)
        have hFi : F i = 1 := by
          dsimp only [F, f2]
          have h0 : ∀ j : ℕ, (if ((i + 1) % 6 = 2 ∨ (i + 1) % 6 = 3 ∨ (i + 1) % 6 = 4) ∧
              ((i + 1) % 6 = 3 → j + 1 ≤ 1) then (1 : ℚ) else 0) • (X : ℚ⟦X⟧) ^ ((i + 1) * (j + 1)) = 0 := by
            intro j
            rw [if_neg (fun h => hnot h.1), zero_smul]
          simp_rw [h0]; simp
        rw [hFi, mul_one]
  have hGQ : Q * ∏ i ∈ range (12 * M), F i = qPochFin (1 : ℚ) 6 12 (2 * M) := by
    dsimp only [Q]
    rw [prod_qPochFin_mod12 S2 hS2 M]
    have hsplit : ∏ i ∈ range (12 * M), (if (i + 1) % 12 ∈ S2 then 1 - (X : ℚ⟦X⟧) ^ (i + 1) else 1) =
        ∏ i ∈ (range (12 * M)).filter (fun i => (i + 1) % 12 ∈ S2), (1 - (X : ℚ⟦X⟧) ^ (i + 1)) := by
      rw [prod_filter]
    rw [← hsplit, ← prod_mul_distrib, prod_congr rfl hF_mul, ← prod_filter]
    simp only [qPochFin, map_one, one_mul]
    refine Finset.prod_bij (fun i _ => i / 6) ?_ ?_ ?_ ?_
    · intro i hi
      rw [mem_filter, mem_range] at hi
      rw [mem_range]; omega
    · intro i1 hi1 i2 hi2 heq
      rw [mem_filter, mem_range] at hi1 hi2
      omega
    · intro m hm
      rw [mem_range] at hm
      refine ⟨6 * m + 2, ?_, by omega⟩
      rw [mem_filter, mem_range]
      exact ⟨by omega, by omega⟩
    · intro i hi
      rw [mem_filter, mem_range] at hi
      congr 2; omega
  have hPG : (P * G).coeff n = (Q * ∏ i ∈ range (12 * M), F i).coeff n := by
    rw [PowerSeries.coeff_mul, PowerSeries.coeff_mul]
    refine sum_congr rfl fun ij hij => ?_
    have hsum := mem_antidiagonal.mp hij
    have hkM : ij.1 < M := by dsimp [M]; omega
    have h2M : ij.2 ≤ 12 * M := by dsimp [M]; omega
    rw [coeff_prod_qPoch_eq_fin S2 hS2 hkM]
    congr 1
    exact genFun_coeff_eventually (n := ij.2) (M := 12 * M)
      (fun i hi d hd => coeff_genFun_tail_vanish f2 (le_trans h2M hi) d hd)
  change (P * G).coeff n = (qPoch (1 : ℚ) 6 12).coeff n
  rw [hPG, hGQ, coeff_qPoch_eq_fin (1 : ℚ) (by omega) (by omega) (M := 2 * M) (by dsimp [M]; omega)]

end ProdGenFun

/-! ## Finite q-binomial theorem and Jacobi Triple Product -/

section FiniteJTP

variable {A : Type*} [CommRing A]

def qBinom (Q : A) : ℕ → ℕ → A
  | _, 0 => 1
  | 0, _ + 1 => 0
  | n + 1, k + 1 => Q ^ (n - k) * qBinom Q n k + qBinom Q n (k + 1)

lemma qBinom_gt (Q : A) {n k : ℕ} (hk : n < k) : qBinom Q n k = 0 := by
  induction n generalizing k with
  | zero => cases k with | zero => omega | succ k => simp [qBinom]
  | succ n ih =>
    cases k with
    | zero => omega
    | succ k => simp only [qBinom]; rw [ih (by omega), ih (by omega), mul_zero, zero_add]

lemma qBinom_self (Q : A) (n : ℕ) : qBinom Q n n = 1 := by
  induction n with
  | zero => simp [qBinom]
  | succ n ih =>
    simp only [qBinom, Nat.sub_self, pow_zero, one_mul, qBinom_gt Q (Nat.lt_succ_self n), add_zero, ih]

lemma qBinom_mul_poch (Q : A) (n k : ℕ) (hk : k ≤ n) :
    qBinom Q n k * (∏ i ∈ range k, (1 - Q ^ (i + 1))) *
      (∏ i ∈ range (n - k), (1 - Q ^ (i + 1))) =
    ∏ i ∈ range n, (1 - Q ^ (i + 1)) := by
  induction n generalizing k with
  | zero =>
    obtain rfl : k = 0 := by omega
    simp [qBinom]
  | succ n ih =>
    cases k with
    | zero => simp [qBinom]
    | succ k =>
      simp only [qBinom, Nat.succ_sub_succ]
      rcases eq_or_lt_of_le (Nat.le_of_succ_le_succ hk) with rfl | hlt
      · simp [qBinom_gt Q (Nat.lt_succ_self k), qBinom_self]
      · have ih1 := ih k (Nat.le_of_lt hlt)
        have ih2 := ih (k + 1) hlt
        have hnk : n - k = (n - (k + 1)) + 1 := by omega
        have hP1 : ∏ i ∈ range (k + 1), (1 - Q ^ (i + 1)) =
            (∏ i ∈ range k, (1 - Q ^ (i + 1))) * (1 - Q ^ (k + 1)) := prod_range_succ _ k
        have hP2 : ∏ i ∈ range (n - k), (1 - Q ^ (i + 1)) =
            (∏ i ∈ range (n - (k + 1)), (1 - Q ^ (i + 1))) * (1 - Q ^ (n - k)) := by
          rw [hnk, prod_range_succ]
        have hPn : ∏ i ∈ range (n + 1), (1 - Q ^ (i + 1)) =
            (∏ i ∈ range n, (1 - Q ^ (i + 1))) * (1 - Q ^ (n + 1)) := prod_range_succ _ n
        have hpow : Q ^ (n - k) * (1 - Q ^ (k + 1)) + (1 - Q ^ (n - k)) = 1 - Q ^ (n + 1) := by
          have hadd : (n - k) + (k + 1) = n + 1 := by omega
          calc Q ^ (n - k) * (1 - Q ^ (k + 1)) + (1 - Q ^ (n - k))
              = 1 - Q ^ (n - k) * Q ^ (k + 1) := by ring
            _ = 1 - Q ^ (n + 1) := by rw [← pow_add, hadd]
        have h1 : Q ^ (n - k) * qBinom Q n k * (∏ i ∈ range (k + 1), (1 - Q ^ (i + 1))) *
            (∏ i ∈ range (n - k), (1 - Q ^ (i + 1))) =
            Q ^ (n - k) * (1 - Q ^ (k + 1)) * (∏ i ∈ range n, (1 - Q ^ (i + 1))) := by
          rw [hP1]
          calc _ = Q ^ (n - k) * (1 - Q ^ (k + 1)) * (qBinom Q n k *
                (∏ i ∈ range k, (1 - Q ^ (i + 1))) * (∏ i ∈ range (n - k), (1 - Q ^ (i + 1)))) := by ring
            _ = _ := by rw [ih1]
        have h2 : qBinom Q n (k + 1) * (∏ i ∈ range (k + 1), (1 - Q ^ (i + 1))) *
            (∏ i ∈ range (n - k), (1 - Q ^ (i + 1))) =
            (1 - Q ^ (n - k)) * (∏ i ∈ range n, (1 - Q ^ (i + 1))) := by
          rw [hP2]
          calc _ = (1 - Q ^ (n - k)) * (qBinom Q n (k + 1) *
              (∏ i ∈ range (k + 1), (1 - Q ^ (i + 1))) *
              (∏ i ∈ range (n - (k + 1)), (1 - Q ^ (i + 1)))) := by ring
            _ = _ := by rw [ih2]
        rw [add_mul, add_mul, h1, h2, ← add_mul, hpow, mul_comm, ← hPn]

private lemma tri_succ_eq (k : ℕ) : (k + 1) * k / 2 = k * (k - 1) / 2 + k := by
  rcases Nat.even_or_odd k with ⟨t, rfl⟩ | ⟨t, rfl⟩
  · cases t with
    | zero => simp
    | succ t =>
      have he1 : (t + 1 + (t + 1) + 1) * (t + 1 + (t + 1)) = 2 * ((2 * t + 3) * (t + 1)) := by ring
      have he2 : (t + 1 + (t + 1)) * (t + 1 + (t + 1) - 1) = 2 * ((t + 1) * (2 * t + 1)) := by
        zify [show 1 ≤ t + 1 + (t + 1) by omega]; ring
      rw [he1, he2, Nat.mul_div_right _ (by omega), Nat.mul_div_right _ (by omega)]; ring
  · have he1 : (2 * t + 1 + 1) * (2 * t + 1) = 2 * ((t + 1) * (2 * t + 1)) := by ring
    have he2 : (2 * t + 1) * (2 * t + 1 - 1) = 2 * ((2 * t + 1) * t) := by
      zify [show 1 ≤ 2 * t + 1 by omega]; ring
    rw [he1, he2, Nat.mul_div_right _ (by omega), Nat.mul_div_right _ (by omega)]; ring

private lemma tri_succ_add (N k : ℕ) (h : k ≤ N) :
    k * (k - 1) / 2 + N = (k + 1) * k / 2 + (N - k) := by rw [tri_succ_eq]; omega

lemma qBinom_thm (Q X Y : A) (N : ℕ) :
    ∏ m ∈ range N, (Y - X * Q ^ m) =
    ∑ r ∈ range (N + 1), (-1) ^ r * Q ^ (r * (r - 1) / 2) *
      qBinom Q N r * Y ^ (N - r) * X ^ r := by
  induction N with
  | zero => simp [qBinom]
  | succ N ih =>
    rw [prod_range_succ, ih, sum_mul]
    simp_rw [mul_sub]
    rw [sum_sub_distrib]
    have hsplit1 : ∑ r ∈ range (N + 1), (-1) ^ r * Q ^ (r * (r - 1) / 2) *
        qBinom Q N r * Y ^ (N - r) * X ^ r * Y =
        Y ^ (N + 1) + ∑ k ∈ range N, (-1) ^ (k + 1) * Q ^ ((k + 1) * k / 2) *
          qBinom Q N (k + 1) * Y ^ (N - k) * X ^ (k + 1) := by
      rw [sum_range_succ']
      simp only [pow_zero, Nat.zero_sub, mul_zero, Nat.zero_div, one_mul, qBinom, Nat.sub_zero]
      rw [show Y ^ N * 1 * Y = Y ^ (N + 1) by rw [mul_one, pow_succ], add_comm]
      congr 1
      refine sum_congr rfl fun k hk => ?_
      have hkN : k < N := mem_range.mp hk
      have hNk : N - k = (N - (k + 1)) + 1 := by omega
      rw [Nat.add_sub_cancel, hNk, pow_succ]; ring
    have hsplit2 : ∑ r ∈ range (N + 1), (-1) ^ r * Q ^ (r * (r - 1) / 2) *
        qBinom Q N r * Y ^ (N - r) * X ^ r * (X * Q ^ N) =
        ∑ k ∈ range N, (-1) ^ k * Q ^ ((k + 1) * k / 2) *
          (Q ^ (N - k) * qBinom Q N k) * Y ^ (N - k) * X ^ (k + 1) +
        (-1) ^ N * Q ^ ((N + 1) * N / 2) * X ^ (N + 1) := by
      rw [sum_range_succ]
      congr 1
      · refine sum_congr rfl fun k hk => ?_
        have hkN : k < N := mem_range.mp hk
        have htri := tri_succ_add N k (le_of_lt hkN)
        calc _ = (-1) ^ k * (Q ^ (k * (k - 1) / 2) * Q ^ N) * qBinom Q N k * Y ^ (N - k) * (X ^ k * X) := by ring
          _ = (-1) ^ k * Q ^ ((k + 1) * k / 2 + (N - k)) * qBinom Q N k * Y ^ (N - k) * X ^ (k + 1) := by
              rw [← pow_add, htri, pow_succ]
          _ = _ := by rw [pow_add]; ring
      · rw [qBinom_self, Nat.sub_self, pow_zero]
        have htri := tri_succ_add N N (le_refl N)
        rw [Nat.sub_self, add_zero] at htri
        calc _ = (-1) ^ N * (Q ^ (N * (N - 1) / 2) * Q ^ N) * (X ^ N * X) := by ring
          _ = (-1) ^ N * Q ^ ((N + 1) * N / 2) * X ^ (N + 1) := by rw [← pow_add, htri, pow_succ]
    rw [hsplit1, hsplit2]
    have hrhs : ∑ r ∈ range (N + 1 + 1), (-1) ^ r * Q ^ (r * (r - 1) / 2) *
        qBinom Q (N + 1) r * Y ^ (N + 1 - r) * X ^ r =
        Y ^ (N + 1) +
        (∑ k ∈ range N, (-1) ^ (k + 1) * Q ^ ((k + 1) * k / 2) *
          (Q ^ (N - k) * qBinom Q N k + qBinom Q N (k + 1)) * Y ^ (N - k) * X ^ (k + 1)) +
        (-1) ^ (N + 1) * Q ^ ((N + 1) * N / 2) * X ^ (N + 1) := by
      rw [sum_range_succ, sum_range_succ']
      simp only [pow_zero, Nat.zero_sub, mul_zero, Nat.zero_div, one_mul, qBinom,
        Nat.sub_zero, qBinom_self, Nat.sub_self, mul_one, Nat.add_sub_cancel,
        qBinom_gt Q (Nat.lt_succ_self N)]
      have hsub : ∑ k ∈ range N, (-1) ^ (k + 1) * Q ^ ((k + 1) * k / 2) *
          (Q ^ (N - k) * qBinom Q N k + qBinom Q N (k + 1)) * Y ^ (N + 1 - (k + 1)) * X ^ (k + 1) =
          ∑ k ∈ range N, (-1) ^ (k + 1) * Q ^ ((k + 1) * k / 2) *
          (Q ^ (N - k) * qBinom Q N k + qBinom Q N (k + 1)) * Y ^ (N - k) * X ^ (k + 1) :=
        sum_congr rfl fun k _ => by rw [Nat.succ_sub_succ]
      rw [hsub, add_assoc]; ring
    rw [hrhs]
    have hcombine : (∑ k ∈ range N, (-1) ^ (k + 1) * Q ^ ((k + 1) * k / 2) *
        qBinom Q N (k + 1) * Y ^ (N - k) * X ^ (k + 1)) -
        (∑ k ∈ range N, (-1) ^ k * Q ^ ((k + 1) * k / 2) *
          (Q ^ (N - k) * qBinom Q N k) * Y ^ (N - k) * X ^ (k + 1)) =
        ∑ k ∈ range N, (-1) ^ (k + 1) * Q ^ ((k + 1) * k / 2) *
          (Q ^ (N - k) * qBinom Q N k + qBinom Q N (k + 1)) * Y ^ (N - k) * X ^ (k + 1) := by
      rw [← sum_sub_distrib]
      refine sum_congr rfl fun k _ => ?_; rw [pow_succ]; ring
    calc _ = Y ^ (N + 1) + ((∑ k ∈ range N, (-1) ^ (k + 1) * Q ^ ((k + 1) * k / 2) *
            qBinom Q N (k + 1) * Y ^ (N - k) * X ^ (k + 1)) -
            (∑ k ∈ range N, (-1) ^ k * Q ^ ((k + 1) * k / 2) *
              (Q ^ (N - k) * qBinom Q N k) * Y ^ (N - k) * X ^ (k + 1))) +
          (-1) ^ (N + 1) * Q ^ ((N + 1) * N / 2) * X ^ (N + 1) := by
            rw [pow_succ (-1 : A) N]; ring
      _ = _ := by rw [hcombine]

end FiniteJTP

lemma tri_nat_pos {M m : ℕ} (hm : m ≤ M) :
    (M + m) * (M + m - 1) / 2 + M * (M - m) = M * (M - 1) / 2 + M * M + m * (m - 1) / 2 := by
  obtain ⟨q1, hq1⟩ := (Nat.even_mul_pred_self (M + m)).two_dvd
  obtain ⟨q2, hq2⟩ := (Nat.even_mul_pred_self M).two_dvd
  obtain ⟨q3, hq3⟩ := (Nat.even_mul_pred_self m).two_dvd
  rw [hq1, hq2, hq3, Nat.mul_div_right _ (by omega), Nat.mul_div_right _ (by omega),
      Nat.mul_div_right _ (by omega)]
  have heq : ((2 * q1 + 2 * (M * (M - m)) : ℕ) : ℤ) =
      ((2 * q2 + 2 * (M * M) + 2 * q3 : ℕ) : ℤ) := by
    push_cast
    rw [show (2 : ℤ) * q1 = ((2 * q1 : ℕ) : ℤ) by push_cast; rfl,
        show (2 : ℤ) * q2 = ((2 * q2 : ℕ) : ℤ) by push_cast; rfl,
        show (2 : ℤ) * q3 = ((2 * q3 : ℕ) : ℤ) by push_cast; rfl,
        ← hq1, ← hq2, ← hq3]
    cases M with
    | zero =>
      obtain rfl : m = 0 := by omega
      simp
    | succ M' =>
      cases m with
      | zero => simp
      | succ m' =>
        rw [Nat.succ_sub_succ]
        push_cast [Nat.cast_sub (show m' ≤ M' by omega),
          Nat.cast_sub (show 1 ≤ M' + 1 + (m' + 1) by omega),
          Nat.cast_sub (show 1 ≤ M' + 1 by omega),
          Nat.cast_sub (show 1 ≤ m' + 1 by omega)]
        ring
  have hnat := Int.ofNat.inj heq; omega

lemma tri_nat_neg {M m : ℕ} (hm : m < M) :
    (M - (m + 1)) * (M - (m + 1) - 1) / 2 + M * (M + m + 1) =
      M * (M - 1) / 2 + M * M + (m + 1) * (m + 2) / 2 := by
  have hd3 : 2 ∣ (m + 1) * (m + 2) := by
    have := (Nat.even_mul_pred_self (m + 2)).two_dvd
    rwa [show m + 2 - 1 = m + 1 by omega, mul_comm] at this
  obtain ⟨q1, hq1⟩ := (Nat.even_mul_pred_self (M - (m + 1))).two_dvd
  obtain ⟨q2, hq2⟩ := (Nat.even_mul_pred_self M).two_dvd
  obtain ⟨q3, hq3⟩ := hd3
  rw [hq1, hq2, hq3, Nat.mul_div_right _ (by omega), Nat.mul_div_right _ (by omega),
      Nat.mul_div_right _ (by omega)]
  have heq : ((2 * q1 + 2 * (M * (M + m + 1)) : ℕ) : ℤ) =
      ((2 * q2 + 2 * (M * M) + 2 * q3 : ℕ) : ℤ) := by
    push_cast
    rw [show (2 : ℤ) * q1 = ((2 * q1 : ℕ) : ℤ) by push_cast; rfl,
        show (2 : ℤ) * q2 = ((2 * q2 : ℕ) : ℤ) by push_cast; rfl,
        show (2 : ℤ) * q3 = ((2 * q3 : ℕ) : ℤ) by push_cast; rfl,
        ← hq1, ← hq2, ← hq3]
    rcases eq_or_lt_of_le (show m + 1 ≤ M by omega) with rfl | hlt
    · simp; ring
    · push_cast [Nat.cast_sub (show 1 ≤ M - (m + 1) by omega),
        Nat.cast_sub (show 1 ≤ M by omega),
        Nat.cast_sub (show m + 1 ≤ M by omega)]
      ring
  have hnat := Int.ofNat.inj heq; omega

section JTPEval

variable {R : Type*} [Field R]

def jtpExpPos (r s m : ℕ) : ℕ := s * (m * (m - 1) / 2) + r * m
def jtpExpNeg (r s m : ℕ) : ℕ := s * (m * (m + 1) / 2) + (s - r) * (m + 1)

noncomputable def jtpSeries (c : R) (r s : ℕ) : R⟦X⟧ :=
  PowerSeries.mk fun n =>
    (∑ m ∈ range (n + 1), if jtpExpPos r s m = n then (-1 : R) ^ m * c ^ m else 0) +
    (∑ m ∈ range (n + 1), if jtpExpNeg r s m = n then (-1 : R) ^ (m + 1) * (c⁻¹) ^ (m + 1) else 0)

private lemma jtpExpPos_ge {r s m : ℕ} (hr : 1 ≤ r) : m ≤ jtpExpPos r s m := by
  dsimp [jtpExpPos]
  have h1 : m ≤ r * m := Nat.le_mul_of_pos_left m hr
  omega

private lemma jtpExpNeg_ge {r s m : ℕ} (hrs : r < s) : m + 1 ≤ jtpExpNeg r s m := by
  dsimp [jtpExpNeg]
  have h1 : m + 1 ≤ (s - r) * (m + 1) := Nat.le_mul_of_pos_left (m + 1) (by omega)
  omega

private lemma jtp_finite_id (c : R) (hc : c ≠ 0) {r s : ℕ} (_hr : 1 ≤ r) (hrs : r < s) (M : ℕ) :
    qPochFin c r s M * qPochFin c⁻¹ (s - r) s M =
      (∑ m ∈ range (M + 1), C ((-1 : R) ^ m * c ^ m) * (X : R⟦X⟧) ^ (jtpExpPos r s m) *
          qBinom ((X : R⟦X⟧) ^ s) (2 * M) (M + m)) +
      (∑ m ∈ range M, C ((-1 : R) ^ (m + 1) * (c⁻¹) ^ (m + 1)) * (X : R⟦X⟧) ^ (jtpExpNeg r s m) *
          qBinom ((X : R⟦X⟧) ^ s) (2 * M) (M - 1 - m)) := by
  let Q : R⟦X⟧ := (X : R⟦X⟧) ^ s
  let Y : R⟦X⟧ := (X : R⟦X⟧) ^ (s * M)
  let Z : R⟦X⟧ := C c * (X : R⟦X⟧) ^ r
  have hqb := qBinom_thm Q Z Y (2 * M)
  let D : ℕ := M * r + s * (M * (M - 1) / 2 + M * M)
  let u : R := (-1 : R) ^ M * c ^ M
  have hu : u ≠ 0 := mul_ne_zero (pow_ne_zero M (by norm_num)) (pow_ne_zero M hc)
  have hLHS : ∏ j ∈ range (2 * M), (Y - Z * Q ^ j) =
      C u * (X : R⟦X⟧) ^ D * (qPochFin c r s M * qPochFin c⁻¹ (s - r) s M) := by
    rw [show 2 * M = M + M by omega, prod_range_add]
    have hhi : ∏ m ∈ range M, (Y - Z * Q ^ (M + m)) =
        (X : R⟦X⟧) ^ (s * (M * M)) * qPochFin c r s M := by
      have hterm : ∀ m ∈ range M, Y - Z * Q ^ (M + m) =
          (X : R⟦X⟧) ^ (s * M) * (1 - C c * (X : R⟦X⟧) ^ (r + m * s)) := fun m _ => by
        dsimp only [Y, Z, Q]
        rw [← pow_mul, mul_assoc, ← pow_add]
        have hexp : r + s * (M + m) = s * M + (r + m * s) := by ring
        rw [hexp, pow_add]; ring
      rw [prod_congr rfl hterm, prod_mul_distrib, prod_const, card_range, ← pow_mul, qPochFin]
      congr 2; ring
    have hlo : ∏ j ∈ range M, (Y - Z * Q ^ j) =
        C u * (X : R⟦X⟧) ^ (M * r + s * (M * (M - 1) / 2)) * qPochFin c⁻¹ (s - r) s M := by
      rw [← prod_range_reflect (fun j => Y - Z * Q ^ j) M]
      have hterm : ∀ m ∈ range M, Y - Z * Q ^ (M - 1 - m) =
          (C (-c) * (X : R⟦X⟧) ^ (r + (M - 1 - m) * s)) *
            (1 - C c⁻¹ * (X : R⟦X⟧) ^ ((s - r) + m * s)) := fun m hm => by
        have hmM : m < M := mem_range.mp hm
        dsimp only [Y, Z, Q]
        rw [← pow_mul, mul_assoc, ← pow_add, mul_sub, mul_one, ← mul_assoc,
            show C (-c) * (X : R⟦X⟧) ^ (r + (M - 1 - m) * s) * C c⁻¹ * (X : R⟦X⟧) ^ ((s - r) + m * s) =
              -(C (c * c⁻¹) * ((X : R⟦X⟧) ^ (r + (M - 1 - m) * s) * (X : R⟦X⟧) ^ ((s - r) + m * s))) by
              rw [map_neg, map_mul]; ring]
        rw [mul_inv_cancel₀ hc, map_one, one_mul, ← pow_add]
        have hexp1 : r + (M - 1 - m) * s + ((s - r) + m * s) = s * M := by
          have h1 : 1 ≤ M := by omega
          have h2 : m ≤ M - 1 := by omega
          have h3 : (M - 1 - m) + m = M - 1 := by omega
          calc r + (M - 1 - m) * s + ((s - r) + m * s)
              = (r + (s - r)) + ((M - 1 - m) + m) * s := by ring
            _ = s + (M - 1) * s := by rw [Nat.add_sub_of_le (le_of_lt hrs), h3]
            _ = (1 + (M - 1)) * s := by ring
            _ = M * s := by rw [show 1 + (M - 1) = M by omega]
            _ = s * M := mul_comm M s
        have hexp2 : r + s * (M - 1 - m) = r + (M - 1 - m) * s := by ring
        rw [hexp1, hexp2, map_neg]; ring
      rw [prod_congr rfl hterm, prod_mul_distrib, prod_mul_distrib, prod_const, card_range,
          ← map_pow, show (-c) ^ M = u by dsimp [u]; rw [neg_eq_neg_one_mul, mul_pow]]
      rw [Finset.prod_pow_eq_pow_sum, qPochFin]
      have hsum_exp : ∑ m ∈ range M, (r + (M - 1 - m) * s) = M * r + s * (M * (M - 1) / 2) := by
        rw [sum_add_distrib, sum_const, card_range, smul_eq_mul, ← sum_mul,
            sum_range_reflect (fun j => j) M, sum_range_id, mul_comm s]
      rw [hsum_exp]
    rw [hlo, hhi]
    have hD : (X : R⟦X⟧) ^ (M * r + s * (M * (M - 1) / 2)) * (X : R⟦X⟧) ^ (s * (M * M)) =
        (X : R⟦X⟧) ^ D := by
      rw [← pow_add]; congr 1; dsimp [D]; ring
    calc _ = C u * ((X : R⟦X⟧) ^ (M * r + s * (M * (M - 1) / 2)) * (X : R⟦X⟧) ^ (s * (M * M))) *
          (qPochFin c r s M * qPochFin c⁻¹ (s - r) s M) := by ring
      _ = _ := by rw [hD]
  have hRHS : ∑ k ∈ range (2 * M + 1), (-1 : R⟦X⟧) ^ k * Q ^ (k * (k - 1) / 2) *
      qBinom Q (2 * M) k * Y ^ (2 * M - k) * Z ^ k =
      C u * (X : R⟦X⟧) ^ D *
      ((∑ m ∈ range (M + 1), C ((-1 : R) ^ m * c ^ m) * (X : R⟦X⟧) ^ (jtpExpPos r s m) *
          qBinom Q (2 * M) (M + m)) +
      (∑ m ∈ range M, C ((-1 : R) ^ (m + 1) * (c⁻¹) ^ (m + 1)) * (X : R⟦X⟧) ^ (jtpExpNeg r s m) *
          qBinom Q (2 * M) (M - 1 - m))) := by
    rw [show 2 * M + 1 = M + (M + 1) by omega, sum_range_add, add_comm]
    rw [mul_add, mul_sum, mul_sum]
    congr 1
    · refine sum_congr rfl fun m hm => ?_
      have hmM : m ≤ M := Nat.le_of_lt_succ (mem_range.mp hm)
      dsimp only [Q, Y, Z, u]
      rw [mul_pow, ← pow_mul, ← pow_mul, ← pow_mul, ← map_pow]
      have hsgn : (-1 : R⟦X⟧) ^ (M + m) * C (c ^ (M + m)) =
          C ((-1 : R) ^ M * c ^ M) * C ((-1 : R) ^ m * c ^ m) := by
        rw [← map_mul, pow_add, pow_add, show (-1 : R⟦X⟧) ^ M = C ((-1 : R) ^ M) by simp,
            show (-1 : R⟦X⟧) ^ m = C ((-1 : R) ^ m) by simp, ← map_mul, ← map_mul]
        congr 1; ring
      have hexp : s * ((M + m) * (M + m - 1) / 2) + s * M * (2 * M - (M + m)) + r * (M + m) =
          D + jtpExpPos r s m := by
        have htri := tri_nat_pos hmM
        have hsub : 2 * M - (M + m) = M - m := by omega
        rw [hsub]
        dsimp [D, jtpExpPos]
        calc s * ((M + m) * (M + m - 1) / 2) + s * M * (M - m) + r * (M + m)
            = s * ((M + m) * (M + m - 1) / 2 + M * (M - m)) + r * (M + m) := by ring
          _ = s * (M * (M - 1) / 2 + M * M + m * (m - 1) / 2) + r * (M + m) := by rw [htri]
          _ = _ := by ring
      calc (-1 : R⟦X⟧) ^ (M + m) * X ^ (s * ((M + m) * (M + m - 1) / 2)) *
            qBinom (X ^ s) (2 * M) (M + m) * X ^ (s * M * (2 * M - (M + m))) *
            (C (c ^ (M + m)) * X ^ (r * (M + m)))
          = ((-1 : R⟦X⟧) ^ (M + m) * C (c ^ (M + m))) *
            ((X : R⟦X⟧) ^ (s * ((M + m) * (M + m - 1) / 2)) * X ^ (s * M * (2 * M - (M + m))) * X ^ (r * (M + m))) *
            qBinom (X ^ s) (2 * M) (M + m) := by ring
        _ = (C ((-1 : R) ^ M * c ^ M) * C ((-1 : R) ^ m * c ^ m)) *
            (X : R⟦X⟧) ^ (D + jtpExpPos r s m) * qBinom (X ^ s) (2 * M) (M + m) := by
            rw [hsgn, ← pow_add, ← pow_add, hexp]
        _ = _ := by rw [pow_add]; ring
    · rw [← sum_range_reflect _ M]
      refine sum_congr rfl fun m hm => ?_
      have hmM : m < M := mem_range.mp hm
      dsimp only [Q, Y, Z, u]
      rw [mul_pow, ← pow_mul, ← pow_mul, ← pow_mul, ← map_pow]
      have hsgn : (-1 : R⟦X⟧) ^ (M - 1 - m) * C (c ^ (M - 1 - m)) =
          C ((-1 : R) ^ M * c ^ M) * C ((-1 : R) ^ (m + 1) * (c⁻¹) ^ (m + 1)) := by
        rw [show (-1 : R⟦X⟧) ^ (M - 1 - m) = C ((-1 : R) ^ (M - 1 - m)) by simp, ← map_mul, ← map_mul]
        congr 1
        have hM : M = (M - 1 - m) + (m + 1) := by omega
        have hn1 : (-1 : R) ^ (m + 1) * (-1 : R) ^ (m + 1) = 1 := by
          rw [← mul_pow]; norm_num
        have hc1 : c ^ (m + 1) * (c⁻¹) ^ (m + 1) = 1 := by
          rw [← mul_pow, mul_inv_cancel₀ hc, one_pow]
        calc (-1 : R) ^ (M - 1 - m) * c ^ (M - 1 - m)
            = (-1 : R) ^ (M - 1 - m) * ((-1 : R) ^ (m + 1) * (-1 : R) ^ (m + 1)) *
              (c ^ (M - 1 - m) * (c ^ (m + 1) * (c⁻¹) ^ (m + 1))) := by
                rw [hn1, hc1, mul_one, mul_one]
          _ = ((-1 : R) ^ ((M - 1 - m) + (m + 1)) * c ^ ((M - 1 - m) + (m + 1))) *
              ((-1 : R) ^ (m + 1) * (c⁻¹) ^ (m + 1)) := by rw [pow_add, pow_add]; ring
          _ = _ := by rw [← hM]
      have hexp : s * ((M - 1 - m) * (M - 1 - m - 1) / 2) + s * M * (2 * M - (M - 1 - m)) + r * (M - 1 - m) =
          D + jtpExpNeg r s m := by
        have htri := tri_nat_neg hmM
        have hsub1 : M - 1 - m = M - (m + 1) := by omega
        have hsub2 : 2 * M - (M - 1 - m) = M + m + 1 := by omega
        rw [hsub2, hsub1]
        have htri2 : (m + 1) * (m + 2) / 2 = m * (m + 1) / 2 + (m + 1) := by
          have := tri_succ_eq (m + 1)
          rw [show m + 1 + 1 = m + 2 by omega, show m + 1 - 1 = m by omega, mul_comm (m + 2), mul_comm (m + 1) m] at this
          exact this
        dsimp [D, jtpExpNeg]
        have hlhs : s * ((M - (m + 1)) * (M - (m + 1) - 1) / 2) + s * M * (M + m + 1) =
            s * (M * (M - 1) / 2 + M * M + (m + 1) * (m + 2) / 2) := by
          rw [← htri]; ring
        rw [hlhs, htri2]
        zify [show r ≤ s by omega, show m + 1 ≤ M by omega]; ring
      calc (-1 : R⟦X⟧) ^ (M - 1 - m) * X ^ (s * ((M - 1 - m) * (M - 1 - m - 1) / 2)) *
            qBinom (X ^ s) (2 * M) (M - 1 - m) * X ^ (s * M * (2 * M - (M - 1 - m))) *
            (C (c ^ (M - 1 - m)) * X ^ (r * (M - 1 - m)))
          = ((-1 : R⟦X⟧) ^ (M - 1 - m) * C (c ^ (M - 1 - m))) *
            ((X : R⟦X⟧) ^ (s * ((M - 1 - m) * (M - 1 - m - 1) / 2)) * X ^ (s * M * (2 * M - (M - 1 - m))) *
              X ^ (r * (M - 1 - m))) * qBinom (X ^ s) (2 * M) (M - 1 - m) := by ring
        _ = (C ((-1 : R) ^ M * c ^ M) * C ((-1 : R) ^ (m + 1) * (c⁻¹) ^ (m + 1))) *
            (X : R⟦X⟧) ^ (D + jtpExpNeg r s m) * qBinom (X ^ s) (2 * M) (M - 1 - m) := by
            rw [hsgn, ← pow_add, ← pow_add, hexp]
        _ = _ := by rw [pow_add]; ring
  rw [hLHS, hRHS] at hqb
  have hCu : IsUnit (C u : R⟦X⟧) :=
    PowerSeries.isUnit_iff_constantCoeff.mpr (by simpa using IsUnit.mk0 u hu)
  let RHS : R⟦X⟧ :=
    (∑ m ∈ range (M + 1), C ((-1 : R) ^ m * c ^ m) * (X : R⟦X⟧) ^ (jtpExpPos r s m) *
        qBinom Q (2 * M) (M + m)) +
    (∑ m ∈ range M, C ((-1 : R) ^ (m + 1) * (c⁻¹) ^ (m + 1)) * (X : R⟦X⟧) ^ (jtpExpNeg r s m) *
        qBinom Q (2 * M) (M - 1 - m))
  have h1 : (X : R⟦X⟧) ^ D * (qPochFin c r s M * qPochFin c⁻¹ (s - r) s M) = (X : R⟦X⟧) ^ D * RHS :=
    hCu.mul_left_cancel (by
      calc C u * ((X : R⟦X⟧) ^ D * (qPochFin c r s M * qPochFin c⁻¹ (s - r) s M))
          = C u * (X : R⟦X⟧) ^ D * (qPochFin c r s M * qPochFin c⁻¹ (s - r) s M) := by ring
        _ = C u * (X : R⟦X⟧) ^ D * RHS := hqb
        _ = C u * ((X : R⟦X⟧) ^ D * RHS) := by ring)
  exact eq_of_X_pow_mul_eq h1

private lemma qBinom_mul_qPoch_coeff {s M k n : ℕ} (hs : 1 ≤ s) (hk1 : n + 1 ≤ k) (hk2 : k + (n + 1) ≤ 2 * M) :
    ∀ d ≤ n, (qBinom ((X : R⟦X⟧) ^ s) (2 * M) k * qPoch (1 : R) s s).coeff d = (1 : R⟦X⟧).coeff d := by
  intro d hd
  have hpoch_eq : ∀ N : ℕ, ∏ i ∈ range N, (1 - ((X : R⟦X⟧) ^ s) ^ (i + 1)) = qPochFin (1 : R) s s N := by
    intro N
    rw [qPochFin]
    refine prod_congr rfl fun i _ => ?_
    rw [map_one, one_mul, ← pow_mul]
    congr 2; ring
  have hqm := qBinom_mul_poch ((X : R⟦X⟧) ^ s) (2 * M) k (by omega)
  rw [hpoch_eq, hpoch_eq, hpoch_eq] at hqm
  have hQ0 : IsUnit ((qPoch (1 : R) s s).coeff 0) := by
    rw [PowerSeries.coeff_zero_eq_constantCoeff, constantCoeff_qPoch 1 hs hs]; exact isUnit_one
  refine coeff_eq_of_mul_eq (Q := qPoch (1 : R) s s) (B := qPoch (1 : R) s s) ?_ (fun _ _ => rfl) hQ0
  intro j hj
  have h1 : ∀ t ≤ j, (qBinom ((X : R⟦X⟧) ^ s) (2 * M) k * qPoch (1 : R) s s).coeff t =
      (qBinom ((X : R⟦X⟧) ^ s) (2 * M) k * qPochFin (1 : R) s s k).coeff t := fun t ht =>
    coeff_mul_eq_of_eq (fun _ _ => rfl)
      (fun u hu => coeff_qPoch_eq_fin 1 hs hs (M := k) (by omega))
  have h2 : (qBinom ((X : R⟦X⟧) ^ s) (2 * M) k * qPoch (1 : R) s s * qPoch (1 : R) s s).coeff j =
      (qBinom ((X : R⟦X⟧) ^ s) (2 * M) k * qPochFin (1 : R) s s k * qPochFin (1 : R) s s (2 * M - k)).coeff j :=
    coeff_mul_eq_of_eq h1 (fun u hu => coeff_qPoch_eq_fin 1 hs hs (M := 2 * M - k) (by omega))
  rw [h2, hqm, one_mul, coeff_qPoch_eq_fin 1 hs hs (M := 2 * M) (by omega)]

theorem jtp_eval (c : R) (hc : c ≠ 0) {r s : ℕ} (hr : 1 ≤ r) (hrs : r < s) :
    qPoch 1 s s * qPoch c r s * qPoch c⁻¹ (s - r) s = jtpSeries c r s := by
  apply PowerSeries.ext; intro n
  let M : ℕ := 2 * n + 2
  have hs : 1 ≤ s := by omega
  have hsr : 1 ≤ s - r := by omega
  have hprod : (qPoch (1 : R) s s * qPoch c r s * qPoch c⁻¹ (s - r) s).coeff n =
      (qPoch (1 : R) s s * (qPochFin c r s M * qPochFin c⁻¹ (s - r) s M)).coeff n := by
    rw [mul_assoc]
    refine coeff_mul_eq_of_eq (fun _ _ => rfl) fun k hk => ?_
    exact coeff_mul_eq_of_eq
      (fun j hj => coeff_qPoch_eq_fin c hr hs (M := M) (by dsimp [M]; omega))
      (fun j hj => coeff_qPoch_eq_fin c⁻¹ hsr hs (M := M) (by dsimp [M]; omega))
  rw [hprod, jtp_finite_id c hc hr hrs M, mul_add, map_add, mul_sum, mul_sum, map_sum, map_sum]
  rw [jtpSeries, PowerSeries.coeff_mk]
  congr 1
  · rw [← sum_subset (range_mono (show n + 1 ≤ M + 1 by dsimp [M]; omega))]
    · refine sum_congr rfl fun m hm => ?_
      have hmn : m < n + 1 := mem_range.mp hm
      have hrw : qPoch (1 : R) s s * (C ((-1 : R) ^ m * c ^ m) * (X : R⟦X⟧) ^ (jtpExpPos r s m) *
          qBinom ((X : R⟦X⟧) ^ s) (2 * M) (M + m)) =
          (C ((-1 : R) ^ m * c ^ m) * (X : R⟦X⟧) ^ (jtpExpPos r s m)) *
          (qBinom ((X : R⟦X⟧) ^ s) (2 * M) (M + m) * qPoch (1 : R) s s) := by ring
      rw [hrw]
      have hrep := coeff_mul_eq_of_eq
        (f1 := C ((-1 : R) ^ m * c ^ m) * (X : R⟦X⟧) ^ (jtpExpPos r s m))
        (f2 := C ((-1 : R) ^ m * c ^ m) * (X : R⟦X⟧) ^ (jtpExpPos r s m))
        (n := n) (fun _ _ => rfl)
        (qBinom_mul_qPoch_coeff (R := R) (M := M) (k := M + m) (n := n) hs (by dsimp [M]; omega) (by dsimp [M]; omega))
      rw [hrep, mul_one, PowerSeries.coeff_C_mul, PowerSeries.coeff_X_pow]
      by_cases h : jtpExpPos r s m = n
      · rw [if_pos h.symm, if_pos h, mul_one]
      · rw [if_neg (Ne.symm h), if_neg h, mul_zero]
    · intro m _ hm
      have hmn : n + 1 ≤ m := by simpa [mem_range] using hm
      have hge := jtpExpPos_ge hr (s := s) (m := m)
      have hgt : n < jtpExpPos r s m := by omega
      have hrw : qPoch (1 : R) s s * (C ((-1 : R) ^ m * c ^ m) * (X : R⟦X⟧) ^ (jtpExpPos r s m) *
          qBinom ((X : R⟦X⟧) ^ s) (2 * M) (M + m)) =
          (X : R⟦X⟧) ^ (jtpExpPos r s m) * (qPoch (1 : R) s s * C ((-1 : R) ^ m * c ^ m) *
          qBinom ((X : R⟦X⟧) ^ s) (2 * M) (M + m)) := by ring
      rw [hrw, PowerSeries.coeff_X_pow_mul', if_neg (by omega)]
  · rw [← sum_subset (range_mono (show n + 1 ≤ M by dsimp [M]; omega))]
    · refine sum_congr rfl fun m hm => ?_
      have hmn : m < n + 1 := mem_range.mp hm
      have hrw : qPoch (1 : R) s s * (C ((-1 : R) ^ (m + 1) * (c⁻¹) ^ (m + 1)) * (X : R⟦X⟧) ^ (jtpExpNeg r s m) *
          qBinom ((X : R⟦X⟧) ^ s) (2 * M) (M - 1 - m)) =
          (C ((-1 : R) ^ (m + 1) * (c⁻¹) ^ (m + 1)) * (X : R⟦X⟧) ^ (jtpExpNeg r s m)) *
          (qBinom ((X : R⟦X⟧) ^ s) (2 * M) (M - 1 - m) * qPoch (1 : R) s s) := by ring
      rw [hrw]
      have hrep := coeff_mul_eq_of_eq
        (f1 := C ((-1 : R) ^ (m + 1) * (c⁻¹) ^ (m + 1)) * (X : R⟦X⟧) ^ (jtpExpNeg r s m))
        (f2 := C ((-1 : R) ^ (m + 1) * (c⁻¹) ^ (m + 1)) * (X : R⟦X⟧) ^ (jtpExpNeg r s m))
        (n := n) (fun _ _ => rfl)
        (qBinom_mul_qPoch_coeff (R := R) (M := M) (k := M - 1 - m) (n := n) hs (by dsimp [M]; omega) (by dsimp [M]; omega))
      rw [hrep, mul_one, PowerSeries.coeff_C_mul, PowerSeries.coeff_X_pow]
      by_cases h : jtpExpNeg r s m = n
      · rw [if_pos h.symm, if_pos h, mul_one]
      · rw [if_neg (Ne.symm h), if_neg h, mul_zero]
    · intro m _ hm
      have hmn : n + 1 ≤ m := by simpa [mem_range] using hm
      have hge := jtpExpNeg_ge hrs (m := m)
      have hgt : n < jtpExpNeg r s m := by omega
      have hrw : qPoch (1 : R) s s * (C ((-1 : R) ^ (m + 1) * (c⁻¹) ^ (m + 1)) * (X : R⟦X⟧) ^ (jtpExpNeg r s m) *
          qBinom ((X : R⟦X⟧) ^ s) (2 * M) (M - 1 - m)) =
          (X : R⟦X⟧) ^ (jtpExpNeg r s m) * (qPoch (1 : R) s s * C ((-1 : R) ^ (m + 1) * (c⁻¹) ^ (m + 1)) *
          qBinom ((X : R⟦X⟧) ^ s) (2 * M) (M - 1 - m)) := by ring
      rw [hrw, PowerSeries.coeff_X_pow_mul', if_neg (by omega)]

/-- Integer-indexed coefficient formula for `jtpSeries c r s`. -/
lemma coeff_jtpSeries_int (c : R) (_hc : c ≠ 0) {r s : ℕ} (hr : 1 ≤ r) (hrs : r < s)
    (n : ℕ) {K : ℕ} (hK : n + 1 ≤ K) :
    (jtpSeries c r s).coeff n =
      ∑ k ∈ Ico (-(K : ℤ)) (K : ℤ),
        if (s : ℤ) * (k * (k - 1) / 2) + (r : ℤ) * k = (n : ℤ) then (-1 : R) ^ k * c ^ k else 0 := by
  have hsplit : Ico (-(K : ℤ)) (K : ℤ) = Ico (-(K : ℤ)) 0 ∪ Ico (0 : ℤ) (K : ℤ) :=
    (Finset.Ico_union_Ico_eq_Ico (by omega) (by omega)).symm
  have hdisj : Disjoint (Ico (-(K : ℤ)) 0) (Ico (0 : ℤ) (K : ℤ)) := by
    rw [Finset.disjoint_left]; intro x hx1 hx2; simp only [mem_Ico] at hx1 hx2; omega
  rw [hsplit, sum_union hdisj, add_comm, jtpSeries, PowerSeries.coeff_mk]
  congr 1
  · trans (∑ m ∈ range K, if jtpExpPos r s m = n then (-1 : R) ^ m * c ^ m else 0)
    · refine sum_subset (range_mono hK) fun m _ hm => ?_
      have hmn : n + 1 ≤ m := by simpa [mem_range] using hm
      have hge := jtpExpPos_ge hr (s := s) (m := m)
      rw [if_neg (by omega)]
    · refine Finset.sum_bij (fun m _ => (m : ℤ)) ?_ ?_ ?_ ?_
      · intro m hm; rw [mem_range] at hm; rw [mem_Ico]; omega
      · intro m1 _ m2 _ h; exact Int.ofNat.inj h
      · intro k hk; rw [mem_Ico] at hk; exact ⟨k.toNat, mem_range.mpr (by omega), by omega⟩
      · intro m _
        have htri : (m : ℤ) * ((m : ℤ) - 1) / 2 = ((m * (m - 1) / 2 : ℕ) : ℤ) := by
          obtain ⟨q, hq⟩ := (Nat.even_mul_pred_self m).two_dvd
          rw [hq, Nat.mul_div_right _ (by omega)]
          cases m with
          | zero => simp at hq; omega
          | succ m' =>
            have h1 : ((m' + 1 : ℕ) : ℤ) * (((m' + 1 : ℕ) : ℤ) - 1) = (2 : ℤ) * (q : ℤ) := by
              have : ((m' + 1) * m' : ℕ) = 2 * q := by simpa using hq
              have := congrArg (Nat.cast (R := ℤ)) this
              push_cast at this ⊢; linarith
            rw [h1, Int.mul_ediv_cancel_left _ (by omega)]
        have hexp : (s : ℤ) * ((m : ℤ) * ((m : ℤ) - 1) / 2) + (r : ℤ) * (m : ℤ) =
            ((jtpExpPos r s m : ℕ) : ℤ) := by
          rw [htri]; dsimp only [jtpExpPos]; simp only [Nat.cast_add, Nat.cast_mul]
        rw [hexp]
        simp only [Int.ofNat_inj, zpow_natCast]
  · trans (∑ m ∈ range K, if jtpExpNeg r s m = n then (-1 : R) ^ (m + 1) * (c⁻¹) ^ (m + 1) else 0)
    · refine sum_subset (range_mono hK) fun m _ hm => ?_
      have hmn : n + 1 ≤ m := by simpa [mem_range] using hm
      have hge := jtpExpNeg_ge hrs (m := m)
      rw [if_neg (by omega)]
    · refine Finset.sum_bij (fun m _ => -((m + 1 : ℕ) : ℤ)) ?_ ?_ ?_ ?_
      · intro m hm; rw [mem_range] at hm; rw [mem_Ico]; omega
      · intro m1 _ m2 _ h; omega
      · intro k hk; rw [mem_Ico] at hk
        refine ⟨((-k) - 1).toNat, mem_range.mpr (by omega), by omega⟩
      · intro m _
        have htri : (-((m + 1 : ℕ) : ℤ)) * (-((m + 1 : ℕ) : ℤ) - 1) / 2 =
            (((m + 1) * (m + 2) / 2 : ℕ) : ℤ) := by
          have hd : 2 ∣ (m + 1) * (m + 2) := by
            have := (Nat.even_mul_pred_self (m + 2)).two_dvd
            rwa [show m + 2 - 1 = m + 1 by omega, mul_comm] at this
          obtain ⟨q, hq⟩ := hd
          rw [hq, Nat.mul_div_right _ (by omega)]
          have h1 : (-((m + 1 : ℕ) : ℤ)) * (-((m + 1 : ℕ) : ℤ) - 1) = (2 : ℤ) * (q : ℤ) := by
            have := congrArg (Nat.cast (R := ℤ)) hq
            push_cast at this ⊢; linarith
          rw [h1, Int.mul_ediv_cancel_left _ (by omega)]
        have htri2 : (m + 1) * (m + 2) / 2 = m * (m + 1) / 2 + (m + 1) := by
          have := tri_succ_eq (m + 1)
          rw [show m + 1 + 1 = m + 2 by omega, show m + 1 - 1 = m by omega, mul_comm (m + 2), mul_comm (m + 1) m] at this
          exact this
        have hexp : (s : ℤ) * ((-((m + 1 : ℕ) : ℤ)) * (-((m + 1 : ℕ) : ℤ) - 1) / 2) +
            (r : ℤ) * (-((m + 1 : ℕ) : ℤ)) = ((jtpExpNeg r s m : ℕ) : ℤ) := by
          rw [htri, htri2]; dsimp [jtpExpNeg]
          push_cast [Nat.cast_sub (le_of_lt hrs)]; ring
        rw [hexp]
        simp only [Int.ofNat_inj, zpow_neg, zpow_natCast, ← inv_pow, inv_neg, inv_one]

end JTPEval

/-! ## Euler Pentagonal (base q^24) and Watson Quintuple Product Identity (base q^12) -/

section QPI

lemma zpow_neg_one_even {R : Type*} [Field R] (k : ℤ) : (-1 : R) ^ (2 * k) = 1 := by
  rw [zpow_mul, show (-1 : R) ^ (2 : ℤ) = 1 by norm_num, one_zpow]

lemma zpow_neg_one_neg {R : Type*} [Field R] (k : ℤ) : (-1 : R) ^ (-k) = (-1 : R) ^ k := by
  have h := zpow_neg_one_even (R := R) k
  rw [two_mul, zpow_add₀ (by norm_num)] at h
  rw [zpow_neg]
  exact inv_eq_of_mul_eq_one_right h

lemma zpow_neg_one_add {R : Type*} [Field R] (a b : ℤ) :
    (-1 : R) ^ (a + b) = (-1 : R) ^ a * (-1 : R) ^ b := zpow_add₀ (by norm_num : (-1 : R) ≠ 0) a b

lemma int_mul_pred_even (k : ℤ) : 2 ∣ k * (k - 1) := by
  rcases Int.even_or_odd k with ⟨t, rfl⟩ | ⟨t, rfl⟩
  · exact ⟨t * (t + t - 1), by ring⟩
  · exact ⟨(2 * t + 1) * t, by ring⟩

lemma int_mul_pred_div_two (k : ℤ) : 2 * (k * (k - 1) / 2) = k * (k - 1) :=
  Int.mul_ediv_cancel' (int_mul_pred_even k)

lemma pentagonal_24 :
    ∀ n K : ℕ, n + 1 ≤ K →
      (qPoch (1 : QOmega) 24 24).coeff n =
        ∑ t ∈ Ico (-(K : ℤ)) (K : ℤ),
          if 12 * t * (3 * t - 1) = (n : ℤ) then (-1 : QOmega) ^ t else 0 := by
  intro n K hK
  have hsp := qPoch_split_three (1 : QOmega) (r := 24) (s := 24) (by omega) (by omega)
  have hjtp := jtp_eval (1 : QOmega) one_ne_zero (r := 24) (s := 72) (by omega) (by omega)
  have heq : qPoch (1 : QOmega) 24 24 = jtpSeries 1 24 72 := by
    rw [← hjtp, hsp]; simp only [inv_one]; ring
  rw [heq, coeff_jtpSeries_int 1 one_ne_zero (by omega) (by omega) n hK]
  refine sum_congr rfl fun t _ => ?_
  have h1 : ((72 : ℕ) : ℤ) * (t * (t - 1) / 2) + ((24 : ℕ) : ℤ) * t = 12 * t * (3 * t - 1) := by
    have := int_mul_pred_div_two t; push_cast; linarith
  rw [h1, one_zpow, mul_one]

noncomputable def qpiProd (r : ℕ) : QOmega⟦X⟧ :=
  qPoch 1 12 12 * qPoch (-1) r 12 * qPoch (-1) (12 - r) 12 *
  qPoch 1 (12 - 2 * r) 24 * qPoch 1 (12 + 2 * r) 24

noncomputable def qpiSeries (r : ℕ) : QOmega⟦X⟧ :=
  PowerSeries.mk fun n =>
    ∑ u ∈ Ico (-(n + 2 : ℤ)) (n + 2 : ℤ),
      (-1 : QOmega) ^ u *
      ((if 18 * u * u + (3 * (r : ℤ) - 6) * u = (n : ℤ) then 1 else 0) +
       (if 18 * u * u - (3 * (r : ℤ) + 6) * u + (r : ℤ) = (n : ℤ) then 1 else 0))

lemma coeff_qpiSeries_eq {r : ℕ} (hr1 : 1 ≤ r) (hr5 : r ≤ 5) (n : ℕ) {K : ℕ} (hK : n + 2 ≤ K) :
    (qpiSeries r).coeff n =
      ∑ u ∈ Ico (-(K : ℤ)) (K : ℤ),
        (-1 : QOmega) ^ u *
        ((if 18 * u * u + (3 * (r : ℤ) - 6) * u = (n : ℤ) then 1 else 0) +
         (if 18 * u * u - (3 * (r : ℤ) + 6) * u + (r : ℤ) = (n : ℤ) then 1 else 0)) := by
  rw [qpiSeries, PowerSeries.coeff_mk]
  have hsub : Ico (-(n + 2 : ℤ)) (n + 2 : ℤ) ⊆ Ico (-(K : ℤ)) (K : ℤ) :=
    Ico_subset_Ico (by omega) (by omega)
  rw [← sum_subset hsub]
  intro u _ hu
  simp only [mem_Ico] at hu
  have hu_abs : (n + 2 : ℤ) ≤ u ∨ u < -(n + 2 : ℤ) := by omega
  have h1 : 18 * u * u + (3 * (r : ℤ) - 6) * u ≠ (n : ℤ) := by
    rcases hu_abs with h | h <;> nlinarith
  have h2 : 18 * u * u - (3 * (r : ℤ) + 6) * u + (r : ℤ) ≠ (n : ℤ) := by
    rcases hu_abs with h | h <;> nlinarith
  simp [h1, h2]

lemma qpiProd_mul_eq {r : ℕ} (hr1 : 1 ≤ r) (hr5 : r ≤ 5) :
    qpiProd r * qPoch 1 r 12 * qPoch 1 (12 - r) 12 =
      qPoch 1 12 12 * qPoch 1 (2 * r) 12 * qPoch 1 (12 - 2 * r) 12 := by
  dsimp only [qpiProd]
  have hd1 := qPoch_diff_sq (1 : QOmega) (r := r) (s := 12) (by omega) (by omega)
  have hd2 := qPoch_diff_sq (1 : QOmega) (r := 12 - r) (s := 12) (by omega) (by omega)
  have hs1 := qPoch_split_two (1 : QOmega) (r := 2 * r) (s := 12) (by omega) (by omega)
  have hs2 := qPoch_split_two (1 : QOmega) (r := 12 - 2 * r) (s := 12) (by omega) (by omega)
  simp only [one_pow] at hd1 hd2
  have e1 : 2 * (12 - r) = 12 - 2 * r + 12 := by omega
  have e2 : 2 * r + 12 = 12 + 2 * r := by omega
  rw [e1] at hd2; rw [e2] at hs1
  calc qPoch (1 : QOmega) 12 12 * qPoch (-1) r 12 * qPoch (-1) (12 - r) 12 *
        qPoch 1 (12 - 2 * r) 24 * qPoch 1 (12 + 2 * r) 24 * qPoch 1 r 12 * qPoch 1 (12 - r) 12
      = qPoch (1 : QOmega) 12 12 * ((qPoch 1 r 12 * qPoch (-1) r 12) * qPoch 1 (12 + 2 * r) 24) *
        (qPoch 1 (12 - 2 * r) 24 * (qPoch 1 (12 - r) 12 * qPoch (-1) (12 - r) 12)) := by ring
    _ = qPoch (1 : QOmega) 12 12 * (qPoch 1 (2 * r) 24 * qPoch 1 (12 + 2 * r) 24) *
        (qPoch 1 (12 - 2 * r) 24 * qPoch 1 (12 - 2 * r + 12) 24) := by rw [hd1, hd2]
    _ = _ := by rw [← hs1, ← hs2]

private lemma quad_j_nonneg {r : ℕ} (hr1 : 1 ≤ r) (hr5 : r ≤ 5) (j : ℤ) :
    0 ≤ 6 * j * (j - 1) + (r : ℤ) * j := by
  rcases lt_trichotomy j 0 with h | rfl | h
  · have : j ≤ -1 := by omega
    nlinarith
  · simp
  · have : 1 ≤ j := by omega
    nlinarith

private lemma quad_k_nonneg {r : ℕ} (hr1 : 1 ≤ r) (hr5 : r ≤ 5) (k : ℤ) :
    0 ≤ 12 * k * k + 2 * (r : ℤ) * k := by
  rcases lt_trichotomy k 0 with h | rfl | h
  · have : k ≤ -1 := by omega
    nlinarith
  · simp
  · have : 1 ≤ k := by omega
    nlinarith

private lemma quad_t_nonneg (t : ℤ) : 0 ≤ 12 * t * (3 * t - 1) := by
  rcases lt_trichotomy t 0 with h | rfl | h
  · have : t ≤ -1 := by omega
    nlinarith
  · simp
  · have : 1 ≤ t := by omega
    nlinarith

private lemma quad_u1_nonneg {r : ℕ} (hr1 : 1 ≤ r) (hr5 : r ≤ 5) (u : ℤ) :
    0 ≤ 18 * u * u + (3 * (r : ℤ) - 6) * u := by
  rcases lt_trichotomy u 0 with h | rfl | h
  · have : u ≤ -1 := by omega
    nlinarith
  · simp
  · have : 1 ≤ u := by omega
    nlinarith

private lemma quad_u2_nonneg {r : ℕ} (hr1 : 1 ≤ r) (hr5 : r ≤ 5) (u : ℤ) :
    0 ≤ 18 * u * u - (3 * (r : ℤ) + 6) * u + (r : ℤ) := by
  rcases lt_trichotomy u 1 with h | rfl | h
  · rcases lt_trichotomy u 0 with h0 | rfl | h0
    · have : u ≤ -1 := by omega
      nlinarith
    · omega
    · omega
  · omega
  · have : 2 ≤ u := by omega
    nlinarith

private lemma qpi_lhs_reidx {r : ℕ} (hr1 : 1 ≤ r) (hr5 : r ≤ 5) (n : ℕ) :
    (jtpSeries (-1 : QOmega) r 12 * jtpSeries 1 (12 - 2 * r) 24).coeff n =
      ∑ m ∈ Ico (-((4 * (n + 2) : ℕ) : ℤ)) ((4 * (n + 2) : ℕ) : ℤ),
        ∑ k ∈ Ico (-((4 * (n + 2) : ℕ) : ℤ)) ((4 * (n + 2) : ℕ) : ℤ),
          if 6 * (m - 2 * k) * (m - 2 * k - 1) + 12 * k * k + (r : ℤ) * m = (n : ℤ)
          then (-1 : QOmega) ^ k else 0 := by
  let K : ℕ := n + 2
  let M : ℕ := 4 * K
  have hLHS : (jtpSeries (-1 : QOmega) r 12 * jtpSeries 1 (12 - 2 * r) 24).coeff n =
      ∑ j ∈ Ico (-(K : ℤ)) (K : ℤ), ∑ k ∈ Ico (-(K : ℤ)) (K : ℤ),
        if 6 * j * (j - 1) + (r : ℤ) * j + 12 * k * k + 2 * (r : ℤ) * k = (n : ℤ)
        then (-1 : QOmega) ^ k else 0 := by
    rw [PowerSeries.coeff_mul]
    have hsub : ∀ ab ∈ antidiagonal n,
        (jtpSeries (-1 : QOmega) r 12).coeff ab.1 * (jtpSeries 1 (12 - 2 * r) 24).coeff ab.2 =
        ∑ j ∈ Ico (-(K : ℤ)) (K : ℤ), ∑ k ∈ Ico (-(K : ℤ)) (K : ℤ),
          if 6 * j * (j - 1) + (r : ℤ) * j = (ab.1 : ℤ) ∧ 12 * k * k + 2 * (r : ℤ) * k = (ab.2 : ℤ)
          then (-1 : QOmega) ^ k else 0 := by
      intro ab hab
      have hsum := mem_antidiagonal.mp hab
      rw [coeff_jtpSeries_int (-1) (by norm_num) (by omega) (by omega) ab.1 (K := K) (by dsimp [K]; omega),
          coeff_jtpSeries_int 1 one_ne_zero (by omega) (by omega) ab.2 (K := K) (by dsimp [K]; omega)]
      have hsec : ∑ l ∈ Ico (-(K : ℤ)) (K : ℤ),
          (if ((24 : ℕ) : ℤ) * (l * (l - 1) / 2) + ((12 - 2 * r : ℕ) : ℤ) * l = (ab.2 : ℤ) then (-1 : QOmega) ^ l * 1 ^ l else 0) =
          ∑ k ∈ Ico (-(K : ℤ)) (K : ℤ),
          (if 12 * k * k + 2 * (r : ℤ) * k = (ab.2 : ℤ) then (-1 : QOmega) ^ k else 0) := by
        have hI1 : ∑ l ∈ Ico (-(K : ℤ)) (K : ℤ),
            (if ((24 : ℕ) : ℤ) * (l * (l - 1) / 2) + ((12 - 2 * r : ℕ) : ℤ) * l = (ab.2 : ℤ) then (-1 : QOmega) ^ l * 1 ^ l else 0) =
            ∑ l ∈ Ico (-(K : ℤ) + 1) (K : ℤ),
            (if ((24 : ℕ) : ℤ) * (l * (l - 1) / 2) + ((12 - 2 * r : ℕ) : ℤ) * l = (ab.2 : ℤ) then (-1 : QOmega) ^ l * 1 ^ l else 0) := by
          symm; refine sum_subset (Ico_subset_Ico (by omega) (le_refl _)) fun l hl1 hl2 => ?_
          simp only [mem_Ico] at hl1 hl2
          have hle : l = -(K : ℤ) := by omega
          subst hle
          have h2 := int_mul_pred_div_two (-(K : ℤ))
          have hneq : ((24 : ℕ) : ℤ) * (-(K : ℤ) * (-(K : ℤ) - 1) / 2) + ((12 - 2 * r : ℕ) : ℤ) * (-(K : ℤ)) ≠ (ab.2 : ℤ) := by
            push_cast [Nat.cast_sub (show 2 * r ≤ 12 by omega)]
            dsimp [K] at *; nlinarith
          rw [if_neg hneq]
        have hI2 : ∑ k ∈ Ico (-(K : ℤ)) (K : ℤ),
            (if 12 * k * k + 2 * (r : ℤ) * k = (ab.2 : ℤ) then (-1 : QOmega) ^ k else 0) =
            ∑ k ∈ Ico (-(K : ℤ) + 1) (K : ℤ),
            (if 12 * k * k + 2 * (r : ℤ) * k = (ab.2 : ℤ) then (-1 : QOmega) ^ k else 0) := by
          symm; refine sum_subset (Ico_subset_Ico (by omega) (le_refl _)) fun k hk1 hk2 => ?_
          simp only [mem_Ico] at hk1 hk2
          have hke : k = -(K : ℤ) := by omega
          subst hke
          have hneq : 12 * (-(K : ℤ)) * (-(K : ℤ)) + 2 * (r : ℤ) * (-(K : ℤ)) ≠ (ab.2 : ℤ) := by
            dsimp [K] at *; nlinarith
          rw [if_neg hneq]
        rw [hI1, hI2]
        refine Finset.sum_bij (fun l _ => -l) ?_ ?_ ?_ ?_
        · intro l hl; rw [mem_Ico] at hl ⊢; omega
        · intro l1 _ l2 _ h; omega
        · intro k hk; rw [mem_Ico] at hk; exact ⟨-k, mem_Ico.mpr (by omega), neg_neg k⟩
        · intro l _
          have h2 := int_mul_pred_div_two l
          have hexp : ((24 : ℕ) : ℤ) * (l * (l - 1) / 2) + ((12 - 2 * r : ℕ) : ℤ) * l =
              12 * (-l) * (-l) + 2 * (r : ℤ) * (-l) := by
            push_cast [Nat.cast_sub (show 2 * r ≤ 12 by omega)]; linarith
          rw [hexp, one_zpow, mul_one, zpow_neg_one_neg]
      rw [hsec, sum_mul]
      refine sum_congr rfl fun j _ => ?_
      rw [mul_sum]
      refine sum_congr rfl fun k _ => ?_
      have h2 := int_mul_pred_div_two j
      have hexp1 : ((12 : ℕ) : ℤ) * (j * (j - 1) / 2) + (r : ℤ) * j = 6 * j * (j - 1) + (r : ℤ) * j := by push_cast; linarith
      have hsgn : (-1 : QOmega) ^ j * (-1 : QOmega) ^ j = 1 := by
        rw [← zpow_add₀ (by norm_num), ← two_mul, zpow_neg_one_even]
      rw [hexp1, hsgn]
      by_cases hA : 6 * j * (j - 1) + (r : ℤ) * j = (ab.1 : ℤ) <;>
        by_cases hB : 12 * k * k + 2 * (r : ℤ) * k = (ab.2 : ℤ) <;>
        simp only [hA, hB, ↓reduceIte, and_true, and_false, mul_zero, zero_mul, one_mul]
    rw [sum_congr rfl hsub, sum_comm]
    refine sum_congr rfl fun j _ => ?_
    rw [sum_comm]
    refine sum_congr rfl fun k _ => ?_
    have hj_nonneg : 0 ≤ 6 * j * (j - 1) + (r : ℤ) * j := quad_j_nonneg hr1 hr5 j
    have hk_nonneg : 0 ≤ 12 * k * k + 2 * (r : ℤ) * k := quad_k_nonneg hr1 hr5 k
    by_cases hsum_eq : 6 * j * (j - 1) + (r : ℤ) * j + 12 * k * k + 2 * (r : ℤ) * k = (n : ℤ)
    · rw [if_pos hsum_eq]
      let a0 : ℕ := (6 * j * (j - 1) + (r : ℤ) * j).toNat
      let b0 : ℕ := (12 * k * k + 2 * (r : ℤ) * k).toNat
      have ha0 : (a0 : ℤ) = 6 * j * (j - 1) + (r : ℤ) * j := Int.toNat_of_nonneg hj_nonneg
      have hb0 : (b0 : ℤ) = 12 * k * k + 2 * (r : ℤ) * k := Int.toNat_of_nonneg hk_nonneg
      have hmem : (a0, b0) ∈ antidiagonal n := mem_antidiagonal.mpr (by omega)
      rw [Finset.sum_eq_single (a0, b0)]
      · rw [if_pos ⟨ha0.symm, hb0.symm⟩]
      · intro ab _ hne
        rw [if_neg]; rintro ⟨h1, h2⟩
        exact hne (Prod.ext (by omega) (by omega))
      · intro hnot; exact absurd hmem hnot
    · rw [if_neg hsum_eq]
      refine sum_eq_zero fun ab hab => ?_
      have hab_s := mem_antidiagonal.mp hab
      rw [if_neg]; rintro ⟨h1, h2⟩; omega
  rw [hLHS, ← sum_product', ← sum_product']
  have hbij : ∑ p ∈ (Ico (-(K : ℤ)) (K : ℤ)) ×ˢ (Ico (-(K : ℤ)) (K : ℤ)),
      (if 6 * p.1 * (p.1 - 1) + (r : ℤ) * p.1 + 12 * p.2 * p.2 + 2 * (r : ℤ) * p.2 = (n : ℤ)
       then (-1 : QOmega) ^ p.2 else 0) =
      ∑ q ∈ ((Ico (-(K : ℤ)) (K : ℤ)) ×ˢ (Ico (-(K : ℤ)) (K : ℤ))).image (fun p => (p.1 + 2 * p.2, p.2)),
      (if 6 * (q.1 - 2 * q.2) * (q.1 - 2 * q.2 - 1) + 12 * q.2 * q.2 + (r : ℤ) * q.1 = (n : ℤ)
       then (-1 : QOmega) ^ q.2 else 0) := by
    rw [sum_image]
    · refine sum_congr rfl fun p _ => ?_
      have halg : 6 * (p.1 + 2 * p.2 - 2 * p.2) * (p.1 + 2 * p.2 - 2 * p.2 - 1) +
          12 * p.2 * p.2 + (r : ℤ) * (p.1 + 2 * p.2) =
          6 * p.1 * (p.1 - 1) + (r : ℤ) * p.1 + 12 * p.2 * p.2 + 2 * (r : ℤ) * p.2 := by ring
      rw [halg]
    · intro p1 _ p2 _ heq
      simp only [Prod.mk.injEq] at heq
      exact Prod.ext (by omega) heq.2
  rw [hbij]
  refine sum_subset ?_ ?_
  · intro q hq
    rcases mem_image.mp hq with ⟨p, hp, rfl⟩
    rw [mem_product, mem_Ico, mem_Ico] at hp ⊢
    dsimp [M] at *; omega
  · intro q _ hnot
    rw [if_neg]; intro heq
    have hjk : 6 * (q.1 - 2 * q.2) * (q.1 - 2 * q.2 - 1) + (r : ℤ) * (q.1 - 2 * q.2) +
        (12 * q.2 * q.2 + 2 * (r : ℤ) * q.2) = (n : ℤ) := by linarith
    have hj_nn : 0 ≤ 6 * (q.1 - 2 * q.2) * (q.1 - 2 * q.2 - 1) + (r : ℤ) * (q.1 - 2 * q.2) :=
      quad_j_nonneg hr1 hr5 (q.1 - 2 * q.2)
    have hk_nn : 0 ≤ 12 * q.2 * q.2 + 2 * (r : ℤ) * q.2 := quad_k_nonneg hr1 hr5 q.2
    have hj_bd : -(K : ℤ) ≤ q.1 - 2 * q.2 ∧ q.1 - 2 * q.2 < (K : ℤ) := by
      constructor <;> (by_contra h; dsimp [K] at *; nlinarith)
    have hk_bd : -(K : ℤ) ≤ q.2 ∧ q.2 < (K : ℤ) := by
      constructor <;> (by_contra h; dsimp [K] at *; nlinarith)
    apply hnot
    exact mem_image.mpr ⟨(q.1 - 2 * q.2, q.2), mem_product.mpr ⟨mem_Ico.mpr hj_bd, mem_Ico.mpr hk_bd⟩,
      Prod.ext (by omega) rfl⟩

private lemma qpi_rhs_sum {r : ℕ} (hr1 : 1 ≤ r) (hr5 : r ≤ 5) (n : ℕ) :
    (qPoch (1 : QOmega) 24 24 * qpiSeries r).coeff n =
      (∑ u ∈ Ico (-((n + 2 : ℕ) : ℤ)) ((n + 2 : ℕ) : ℤ), ∑ t ∈ Ico (-((n + 2 : ℕ) : ℤ)) ((n + 2 : ℕ) : ℤ),
        if 12 * t * (3 * t - 1) + (18 * u * u + (3 * (r : ℤ) - 6) * u) = (n : ℤ)
        then (-1 : QOmega) ^ t * (-1 : QOmega) ^ u else 0) +
      (∑ u ∈ Ico (-((n + 2 : ℕ) : ℤ)) ((n + 2 : ℕ) : ℤ), ∑ t ∈ Ico (-((n + 2 : ℕ) : ℤ)) ((n + 2 : ℕ) : ℤ),
        if 12 * t * (3 * t - 1) + (18 * u * u - (3 * (r : ℤ) + 6) * u + (r : ℤ)) = (n : ℤ)
        then (-1 : QOmega) ^ t * (-1 : QOmega) ^ u else 0) := by
  let K : ℕ := n + 2
  have hRHS : (qPoch (1 : QOmega) 24 24 * qpiSeries r).coeff n =
      ∑ u ∈ Ico (-(K : ℤ)) (K : ℤ), ∑ t ∈ Ico (-(K : ℤ)) (K : ℤ),
        (-1 : QOmega) ^ t * (-1 : QOmega) ^ u *
        ((if 12 * t * (3 * t - 1) + (18 * u * u + (3 * (r : ℤ) - 6) * u) = (n : ℤ) then 1 else 0) +
         (if 12 * t * (3 * t - 1) + (18 * u * u - (3 * (r : ℤ) + 6) * u + (r : ℤ)) = (n : ℤ) then 1 else 0)) := by
    rw [PowerSeries.coeff_mul]
    have hsub : ∀ ab ∈ antidiagonal n,
        (qPoch (1 : QOmega) 24 24).coeff ab.1 * (qpiSeries r).coeff ab.2 =
        ∑ u ∈ Ico (-(K : ℤ)) (K : ℤ), ∑ t ∈ Ico (-(K : ℤ)) (K : ℤ),
          (-1 : QOmega) ^ t * (-1 : QOmega) ^ u *
          ((if 12 * t * (3 * t - 1) = (ab.1 : ℤ) ∧ 18 * u * u + (3 * (r : ℤ) - 6) * u = (ab.2 : ℤ) then 1 else 0) +
           (if 12 * t * (3 * t - 1) = (ab.1 : ℤ) ∧ 18 * u * u - (3 * (r : ℤ) + 6) * u + (r : ℤ) = (ab.2 : ℤ) then 1 else 0)) := by
      intro ab hab
      have hsum := mem_antidiagonal.mp hab
      rw [pentagonal_24 ab.1 K (by dsimp [K]; omega),
          coeff_qpiSeries_eq hr1 hr5 ab.2 (K := K) (by dsimp [K]; omega),
          sum_mul]
      simp_rw [mul_sum]
      rw [sum_comm]
      refine sum_congr rfl fun u _ => ?_
      refine sum_congr rfl fun t _ => ?_
      by_cases h1 : 12 * t * (3 * t - 1) = (ab.1 : ℤ) <;>
        by_cases h2 : 18 * u * u + (3 * (r : ℤ) - 6) * u = (ab.2 : ℤ) <;>
        by_cases h3 : 18 * u * u - (3 * (r : ℤ) + 6) * u + (r : ℤ) = (ab.2 : ℤ) <;>
        simp only [h1, h2, h3, ↓reduceIte, and_true, and_false] <;> ring
    rw [sum_congr rfl hsub, sum_comm]
    refine sum_congr rfl fun u _ => ?_
    rw [sum_comm]
    refine sum_congr rfl fun t _ => ?_
    have ht_nn : 0 ≤ 12 * t * (3 * t - 1) := quad_t_nonneg t
    have hu1_nn : 0 ≤ 18 * u * u + (3 * (r : ℤ) - 6) * u := quad_u1_nonneg hr1 hr5 u
    have hu2_nn : 0 ≤ 18 * u * u - (3 * (r : ℤ) + 6) * u + (r : ℤ) := quad_u2_nonneg hr1 hr5 u
    have hsplit_sum : ∀ (A B : ℤ), 0 ≤ A → 0 ≤ B →
        (∑ ab ∈ antidiagonal n, if A = (ab.1 : ℤ) ∧ B = (ab.2 : ℤ) then (1 : QOmega) else 0) =
        if A + B = (n : ℤ) then 1 else 0 := by
      intro A B hA hB
      by_cases heq : A + B = (n : ℤ)
      · rw [if_pos heq]
        have hmem : (A.toNat, B.toNat) ∈ antidiagonal n := mem_antidiagonal.mpr (by omega)
        rw [Finset.sum_eq_single (A.toNat, B.toNat)]
        · rw [if_pos ⟨(Int.toNat_of_nonneg hA).symm, (Int.toNat_of_nonneg hB).symm⟩]
        · intro ab _ hne; rw [if_neg]; rintro ⟨h1, h2⟩; exact hne (Prod.ext (by omega) (by omega))
        · intro hnot; exact absurd hmem hnot
      · rw [if_neg heq]
        refine sum_eq_zero fun ab hab => ?_
        have := mem_antidiagonal.mp hab
        rw [if_neg]; rintro ⟨h1, h2⟩; omega
    simp_rw [mul_add, sum_add_distrib, ← mul_sum]
    rw [hsplit_sum _ _ ht_nn hu1_nn, hsplit_sum _ _ ht_nn hu2_nn]
  rw [hRHS]
  simp_rw [mul_add, sum_add_distrib]
  congr 1 <;> (refine sum_congr rfl fun u _ => sum_congr rfl fun t _ => ?_; split_ifs <;> simp)

private lemma qpi_mod2_zero {r : ℕ} (hr1 : 1 ≤ r) (hr5 : r ≤ 5) (n : ℕ) :
    ∑ m ∈ (Ico (-((4 * (n + 2) : ℕ) : ℤ)) ((4 * (n + 2) : ℕ) : ℤ)).filter (fun m => m % 3 = 2),
      ∑ k ∈ Ico (-((4 * (n + 2) : ℕ) : ℤ)) ((4 * (n + 2) : ℕ) : ℤ),
        (if 6 * (m - 2 * k) * (m - 2 * k - 1) + 12 * k * k + (r : ℤ) * m = (n : ℤ)
         then (-1 : QOmega) ^ k else 0) = 0 := by
  let K : ℕ := n + 2
  let M : ℕ := 4 * K
  refine sum_eq_zero fun m hm => ?_
  rw [mem_filter, mem_Ico] at hm
  obtain ⟨u, rfl⟩ : ∃ u : ℤ, m = 3 * u + 2 := ⟨m / 3, by omega⟩
  let s : ℤ := 2 * u + 1
  let S := (Ico (-(M : ℤ)) (M : ℤ)).filter (fun k =>
    6 * (3 * u + 2 - 2 * k) * (3 * u + 2 - 2 * k - 1) + 12 * k * k + (r : ℤ) * (3 * u + 2) = (n : ℤ))
  have hS : ∑ k ∈ Ico (-(M : ℤ)) (M : ℤ),
      (if 6 * (3 * u + 2 - 2 * k) * (3 * u + 2 - 2 * k - 1) + 12 * k * k + (r : ℤ) * (3 * u + 2) = (n : ℤ)
       then (-1 : QOmega) ^ k else 0) = ∑ k ∈ S, (-1 : QOmega) ^ k := by
    rw [sum_filter]
  rw [hS]
  have hinv : ∑ k ∈ S, (-1 : QOmega) ^ k = ∑ k ∈ S, -((-1 : QOmega) ^ k) := by
    refine Finset.sum_bij (fun k _ => s - k) ?_ ?_ ?_ ?_
    · intro k hk
      rw [mem_filter, mem_Ico] at hk ⊢
      have hexp_eq : 6 * (3 * u + 2 - 2 * (s - k)) * (3 * u + 2 - 2 * (s - k) - 1) +
          12 * (s - k) * (s - k) + (r : ℤ) * (3 * u + 2) = (n : ℤ) := by
        dsimp [s]; linarith
      refine ⟨?_, hexp_eq⟩
      have hjk : 6 * (3 * u + 2 - 2 * (s - k)) * (3 * u + 2 - 2 * (s - k) - 1) +
          (r : ℤ) * (3 * u + 2 - 2 * (s - k)) +
          (12 * (s - k) * (s - k) + 2 * (r : ℤ) * (s - k)) = (n : ℤ) := by linarith
      have hj_nn : 0 ≤ 6 * (3 * u + 2 - 2 * (s - k)) * (3 * u + 2 - 2 * (s - k) - 1) +
          (r : ℤ) * (3 * u + 2 - 2 * (s - k)) := quad_j_nonneg hr1 hr5 _
      have hk_nn : 0 ≤ 12 * (s - k) * (s - k) + 2 * (r : ℤ) * (s - k) := quad_k_nonneg hr1 hr5 _
      constructor <;> (by_contra h; dsimp [M, K] at *; nlinarith)
    · intro k1 _ k2 _ h; omega
    · intro k hk
      refine ⟨s - k, ?_, by omega⟩
      rw [mem_filter, mem_Ico] at hk ⊢
      have hexp_eq : 6 * (3 * u + 2 - 2 * (s - k)) * (3 * u + 2 - 2 * (s - k) - 1) +
          12 * (s - k) * (s - k) + (r : ℤ) * (3 * u + 2) = (n : ℤ) := by
        dsimp [s]; linarith
      refine ⟨?_, hexp_eq⟩
      have hjk : 6 * (3 * u + 2 - 2 * (s - k)) * (3 * u + 2 - 2 * (s - k) - 1) +
          (r : ℤ) * (3 * u + 2 - 2 * (s - k)) +
          (12 * (s - k) * (s - k) + 2 * (r : ℤ) * (s - k)) = (n : ℤ) := by linarith
      have hj_nn : 0 ≤ 6 * (3 * u + 2 - 2 * (s - k)) * (3 * u + 2 - 2 * (s - k) - 1) +
          (r : ℤ) * (3 * u + 2 - 2 * (s - k)) := quad_j_nonneg hr1 hr5 _
      have hk_nn : 0 ≤ 12 * (s - k) * (s - k) + 2 * (r : ℤ) * (s - k) := quad_k_nonneg hr1 hr5 _
      constructor <;> (by_contra h; dsimp [M, K] at *; nlinarith)
    · intro k _
      rw [sub_eq_add_neg, zpow_neg_one_add, zpow_neg_one_neg]
      have hs : (-1 : QOmega) ^ s = -1 := by
        dsimp [s]; rw [zpow_neg_one_add, zpow_neg_one_even]; simp
      rw [hs]; ring
  rw [sum_neg_distrib] at hinv
  have h2 : (2 : QOmega) * (∑ k ∈ S, (-1 : QOmega) ^ k) = 0 := by linear_combination hinv
  have h2ne : (2 : QOmega) ≠ 0 := by
    intro h; have h1 : (1 + 1 : QOmega) = 0 := by linear_combination h
    have := congrArg QOmega.re h1; simp at this
  exact (mul_eq_zero.mp h2).resolve_left h2ne

private lemma qpi_mod0_eq {r : ℕ} (hr1 : 1 ≤ r) (hr5 : r ≤ 5) (n : ℕ) :
    (∑ m ∈ (Ico (-((4 * (n + 2) : ℕ) : ℤ)) ((4 * (n + 2) : ℕ) : ℤ)).filter (fun m => m % 3 = 0),
      ∑ k ∈ Ico (-((4 * (n + 2) : ℕ) : ℤ)) ((4 * (n + 2) : ℕ) : ℤ),
        if 6 * (m - 2 * k) * (m - 2 * k - 1) + 12 * k * k + (r : ℤ) * m = (n : ℤ)
        then (-1 : QOmega) ^ k else 0) =
    ∑ u ∈ Ico (-((n + 2 : ℕ) : ℤ)) ((n + 2 : ℕ) : ℤ), ∑ t ∈ Ico (-((n + 2 : ℕ) : ℤ)) ((n + 2 : ℕ) : ℤ),
      if 12 * t * (3 * t - 1) + (18 * u * u + (3 * (r : ℤ) - 6) * u) = (n : ℤ)
      then (-1 : QOmega) ^ t * (-1 : QOmega) ^ u else 0 := by
  let K : ℕ := n + 2
  let M : ℕ := 4 * K
  rw [← sum_product', ← sum_product']
  have hsub1 : ∀ q ∈ ((Ico (-(K : ℤ)) (K : ℤ)) ×ˢ (Ico (-(K : ℤ)) (K : ℤ))).image (fun p => (3 * p.1, p.1 - p.2)),
      q ∈ (Ico (-(M : ℤ)) (M : ℤ)).filter (fun m => m % 3 = 0) ×ˢ Ico (-(M : ℤ)) (M : ℤ) := by
    intro q hq
    rcases mem_image.mp hq with ⟨p, hp, rfl⟩
    rw [mem_product, mem_Ico, mem_Ico] at hp
    rw [mem_product, mem_filter, mem_Ico, mem_Ico]
    dsimp [M] at *; exact ⟨⟨by omega, by omega⟩, by omega⟩
  symm
  rw [show (∑ p ∈ (Ico (-(K : ℤ)) (K : ℤ)) ×ˢ (Ico (-(K : ℤ)) (K : ℤ)),
      if 12 * p.2 * (3 * p.2 - 1) + (18 * p.1 * p.1 + (3 * (r : ℤ) - 6) * p.1) = (n : ℤ)
      then (-1 : QOmega) ^ p.2 * (-1 : QOmega) ^ p.1 else 0) =
      ∑ q ∈ ((Ico (-(K : ℤ)) (K : ℤ)) ×ˢ (Ico (-(K : ℤ)) (K : ℤ))).image (fun p => (3 * p.1, p.1 - p.2)),
      if 6 * (q.1 - 2 * q.2) * (q.1 - 2 * q.2 - 1) + 12 * q.2 * q.2 + (r : ℤ) * q.1 = (n : ℤ)
      then (-1 : QOmega) ^ q.2 else 0 by
    rw [sum_image]
    · refine sum_congr rfl fun p _ => ?_
      have halg : 6 * (3 * p.1 - 2 * (p.1 - p.2)) * (3 * p.1 - 2 * (p.1 - p.2) - 1) +
          12 * (p.1 - p.2) * (p.1 - p.2) + (r : ℤ) * (3 * p.1) =
          12 * p.2 * (3 * p.2 - 1) + (18 * p.1 * p.1 + (3 * (r : ℤ) - 6) * p.1) := by ring
      have hsgn : (-1 : QOmega) ^ (p.1 - p.2) = (-1 : QOmega) ^ p.2 * (-1 : QOmega) ^ p.1 := by
        rw [sub_eq_add_neg, zpow_neg_one_add, zpow_neg_one_neg, mul_comm]
      rw [halg, hsgn]
    · intro p1 _ p2 _ heq; simp only [Prod.mk.injEq] at heq; exact Prod.ext (by omega) (by omega)]
  refine sum_subset hsub1 fun q hq hnot => ?_
  rw [mem_product, mem_filter, mem_Ico, mem_Ico] at hq
  rw [if_neg]; intro heq
  obtain ⟨u, hu⟩ : ∃ u : ℤ, q.1 = 3 * u := ⟨q.1 / 3, by omega⟩
  let t : ℤ := u - q.2
  have hsplit : 12 * t * (3 * t - 1) + (18 * u * u + (3 * (r : ℤ) - 6) * u) = (n : ℤ) := by
    dsimp [t]; rw [hu] at heq; linarith
  have ht_nn : 0 ≤ 12 * t * (3 * t - 1) := quad_t_nonneg t
  have hu_nn : 0 ≤ 18 * u * u + (3 * (r : ℤ) - 6) * u := quad_u1_nonneg hr1 hr5 u
  have hu_bd : -(K : ℤ) ≤ u ∧ u < (K : ℤ) := by
    constructor <;> (by_contra h; dsimp [K] at *; nlinarith)
  have ht_bd : -(K : ℤ) ≤ t ∧ t < (K : ℤ) := by
    constructor <;> (by_contra h; dsimp [K] at *; nlinarith)
  apply hnot
  exact mem_image.mpr ⟨(u, t), mem_product.mpr ⟨mem_Ico.mpr hu_bd, mem_Ico.mpr ht_bd⟩,
    Prod.ext (by omega) (by dsimp [t]; omega)⟩

private lemma qpi_mod1_eq {r : ℕ} (hr1 : 1 ≤ r) (hr5 : r ≤ 5) (n : ℕ) :
    (∑ m ∈ (Ico (-((4 * (n + 2) : ℕ) : ℤ)) ((4 * (n + 2) : ℕ) : ℤ)).filter (fun m => m % 3 = 1),
      ∑ k ∈ Ico (-((4 * (n + 2) : ℕ) : ℤ)) ((4 * (n + 2) : ℕ) : ℤ),
        if 6 * (m - 2 * k) * (m - 2 * k - 1) + 12 * k * k + (r : ℤ) * m = (n : ℤ)
        then (-1 : QOmega) ^ k else 0) =
    ∑ u ∈ Ico (-((n + 2 : ℕ) : ℤ)) ((n + 2 : ℕ) : ℤ), ∑ t ∈ Ico (-((n + 2 : ℕ) : ℤ)) ((n + 2 : ℕ) : ℤ),
      if 12 * t * (3 * t - 1) + (18 * u * u - (3 * (r : ℤ) + 6) * u + (r : ℤ)) = (n : ℤ)
      then (-1 : QOmega) ^ t * (-1 : QOmega) ^ u else 0 := by
  let K : ℕ := n + 2
  let M : ℕ := 4 * K
  rw [← sum_product', ← sum_product']
  have hsub1 : ∀ q ∈ ((Ico (-(K : ℤ)) (K : ℤ)) ×ˢ (Ico (-(K : ℤ)) (K : ℤ))).image (fun p => (1 - 3 * p.1, p.2 - p.1)),
      q ∈ (Ico (-(M : ℤ)) (M : ℤ)).filter (fun m => m % 3 = 1) ×ˢ Ico (-(M : ℤ)) (M : ℤ) := by
    intro q hq
    rcases mem_image.mp hq with ⟨p, hp, rfl⟩
    rw [mem_product, mem_Ico, mem_Ico] at hp
    rw [mem_product, mem_filter, mem_Ico, mem_Ico]
    dsimp [M] at *; exact ⟨⟨by omega, by omega⟩, by omega⟩
  symm
  rw [show (∑ p ∈ (Ico (-(K : ℤ)) (K : ℤ)) ×ˢ (Ico (-(K : ℤ)) (K : ℤ)),
      if 12 * p.2 * (3 * p.2 - 1) + (18 * p.1 * p.1 - (3 * (r : ℤ) + 6) * p.1 + (r : ℤ)) = (n : ℤ)
      then (-1 : QOmega) ^ p.2 * (-1 : QOmega) ^ p.1 else 0) =
      ∑ q ∈ ((Ico (-(K : ℤ)) (K : ℤ)) ×ˢ (Ico (-(K : ℤ)) (K : ℤ))).image (fun p => (1 - 3 * p.1, p.2 - p.1)),
      if 6 * (q.1 - 2 * q.2) * (q.1 - 2 * q.2 - 1) + 12 * q.2 * q.2 + (r : ℤ) * q.1 = (n : ℤ)
      then (-1 : QOmega) ^ q.2 else 0 by
    rw [sum_image]
    · refine sum_congr rfl fun p _ => ?_
      have halg : 6 * (1 - 3 * p.1 - 2 * (p.2 - p.1)) * (1 - 3 * p.1 - 2 * (p.2 - p.1) - 1) +
          12 * (p.2 - p.1) * (p.2 - p.1) + (r : ℤ) * (1 - 3 * p.1) =
          12 * p.2 * (3 * p.2 - 1) + (18 * p.1 * p.1 - (3 * (r : ℤ) + 6) * p.1 + (r : ℤ)) := by ring
      have hsgn : (-1 : QOmega) ^ (p.2 - p.1) = (-1 : QOmega) ^ p.2 * (-1 : QOmega) ^ p.1 := by
        rw [sub_eq_add_neg, zpow_neg_one_add, zpow_neg_one_neg]
      rw [halg, hsgn]
    · intro p1 _ p2 _ heq; simp only [Prod.mk.injEq] at heq; exact Prod.ext (by omega) (by omega)]
  refine sum_subset hsub1 fun q hq hnot => ?_
  rw [mem_product, mem_filter, mem_Ico, mem_Ico] at hq
  rw [if_neg]; intro heq
  obtain ⟨u, hu⟩ : ∃ u : ℤ, q.1 = 1 - 3 * u := ⟨(1 - q.1) / 3, by omega⟩
  let t : ℤ := q.2 + u
  have hsplit : 12 * t * (3 * t - 1) + (18 * u * u - (3 * (r : ℤ) + 6) * u + (r : ℤ)) = (n : ℤ) := by
    dsimp [t]; rw [hu] at heq; linarith
  have ht_nn : 0 ≤ 12 * t * (3 * t - 1) := quad_t_nonneg t
  have hu_nn : 0 ≤ 18 * u * u - (3 * (r : ℤ) + 6) * u + (r : ℤ) := quad_u2_nonneg hr1 hr5 u
  have hu_bd : -(K : ℤ) ≤ u ∧ u < (K : ℤ) := by
    constructor <;> (by_contra h; dsimp [K] at *; nlinarith)
  have ht_bd : -(K : ℤ) ≤ t ∧ t < (K : ℤ) := by
    constructor <;> (by_contra h; dsimp [K] at *; nlinarith)
  apply hnot
  exact mem_image.mpr ⟨(u, t), mem_product.mpr ⟨mem_Ico.mpr hu_bd, mem_Ico.mpr ht_bd⟩,
    Prod.ext (by omega) (by dsimp [t]; omega)⟩

theorem qpi_eval {r : ℕ} (hr1 : 1 ≤ r) (hr5 : r ≤ 5) : qpiProd r = qpiSeries r := by
  have hu24 : IsUnit (qPoch (1 : QOmega) 24 24) := isUnit_qPoch 1 (by omega) (by omega)
  apply hu24.mul_left_cancel
  have hL : qPoch (1 : QOmega) 24 24 * qpiProd r =
      jtpSeries (-1) r 12 * jtpSeries 1 (12 - 2 * r) 24 := by
    have h1 := jtp_eval (-1 : QOmega) (by norm_num) (r := r) (s := 12) (by omega) (by omega)
    have h2 := jtp_eval (1 : QOmega) one_ne_zero (r := 12 - 2 * r) (s := 24) (by omega) (by omega)
    have e2 : 24 - (12 - 2 * r) = 12 + 2 * r := by omega
    rw [e2, inv_one] at h2
    rw [show (-1 : QOmega)⁻¹ = -1 by norm_num] at h1
    rw [← h1, ← h2]
    dsimp only [qpiProd]; ring
  rw [hL]
  apply PowerSeries.ext; intro n
  let M : ℕ := 4 * (n + 2)
  rw [qpi_lhs_reidx hr1 hr5 n, qpi_rhs_sum hr1 hr5 n]
  have hpart : ∀ f : ℤ → QOmega,
      ∑ m ∈ Ico (-(M : ℤ)) (M : ℤ), f m =
      (∑ m ∈ (Ico (-(M : ℤ)) (M : ℤ)).filter (fun m => m % 3 = 0), f m) +
      (∑ m ∈ (Ico (-(M : ℤ)) (M : ℤ)).filter (fun m => m % 3 = 1), f m) +
      (∑ m ∈ (Ico (-(M : ℤ)) (M : ℤ)).filter (fun m => m % 3 = 2), f m) := by
    intro f
    have h1 := (sum_filter_add_sum_filter_not (Ico (-(M : ℤ)) (M : ℤ)) (fun m => m % 3 = 0) f).symm
    have h2 := (sum_filter_add_sum_filter_not ((Ico (-(M : ℤ)) (M : ℤ)).filter (fun m => ¬ m % 3 = 0))
      (fun m => m % 3 = 1) f).symm
    rw [h1, h2, ← add_assoc]
    congr 1; congr 1
    · congr 1; ext m; simp only [mem_filter, and_assoc]; refine and_congr_right fun _ => ?_; omega
    · congr 1; ext m; simp only [mem_filter, and_assoc]; refine and_congr_right fun _ => ?_; omega
  rw [hpart, qpi_mod2_zero hr1 hr5 n, add_zero, qpi_mod0_eq hr1 hr5 n, qpi_mod1_eq hr1 hr5 n]

/-! ## Connecting U, V to qpiProd 5, qpiProd 1, qpiProd 3 (wqa, wqb, wqc) -/

noncomputable def U_prod : QOmega⟦X⟧ := qPoch QOmega.omega 1 4 * qPoch (QOmega.omega ^ 2) 3 4
noncomputable def V_prod : QOmega⟦X⟧ := qPoch (QOmega.omega ^ 2) 1 4 * qPoch QOmega.omega 3 4

private lemma coeff_q4_U (n K : ℕ) (hK : n + 1 ≤ K) :
    (qPoch 1 4 4 * U_prod).coeff n =
      ∑ k ∈ Ico (-(K : ℤ)) (K : ℤ),
        if k * (2 * k - 1) = (n : ℤ) then (-1 : QOmega) ^ k * QOmega.omega ^ k else 0 := by
  have hj := jtp_eval QOmega.omega QOmega.omega_ne_zero (r := 1) (s := 4) (by omega) (by omega)
  rw [QOmega.omega_inv] at hj
  have heq : qPoch 1 4 4 * U_prod = jtpSeries QOmega.omega 1 4 := by
    dsimp [U_prod]; rw [← hj]; ring
  rw [heq, coeff_jtpSeries_int QOmega.omega QOmega.omega_ne_zero (by omega) (by omega) n hK]
  refine sum_congr rfl fun k _ => ?_
  have h2 := int_mul_pred_div_two k
  have hexp : ((4 : ℕ) : ℤ) * (k * (k - 1) / 2) + ((1 : ℕ) : ℤ) * k = k * (2 * k - 1) := by push_cast; linarith
  rw [hexp]

private lemma coeff_q4_V (n K : ℕ) (hK : n + 1 ≤ K) :
    (qPoch 1 4 4 * V_prod).coeff n =
      ∑ k ∈ Ico (-(K : ℤ)) (K : ℤ),
        if k * (2 * k - 1) = (n : ℤ) then (-1 : QOmega) ^ k * (QOmega.omega ^ 2) ^ k else 0 := by
  have hj := jtp_eval (QOmega.omega ^ 2) QOmega.omega_sq_ne_zero (r := 1) (s := 4) (by omega) (by omega)
  rw [QOmega.omega_sq_inv] at hj
  have heq : qPoch 1 4 4 * V_prod = jtpSeries (QOmega.omega ^ 2) 1 4 := by
    dsimp [V_prod]; rw [← hj]; ring
  rw [heq, coeff_jtpSeries_int (QOmega.omega ^ 2) QOmega.omega_sq_ne_zero (by omega) (by omega) n hK]
  refine sum_congr rfl fun k _ => ?_
  have h2 := int_mul_pred_div_two k
  have hexp : ((4 : ℕ) : ℤ) * (k * (k - 1) / 2) + ((1 : ℕ) : ℤ) * k = k * (2 * k - 1) := by push_cast; linarith
  rw [hexp]

private lemma omega_mod3_vals (u : ℤ) :
    QOmega.omega ^ (3 * u) = 1 ∧
    QOmega.omega ^ (3 * u + 1) = QOmega.omega ∧
    QOmega.omega ^ (3 * u + 2) = QOmega.omega ^ 2 ∧
    (QOmega.omega ^ 2) ^ (3 * u) = 1 ∧
    (QOmega.omega ^ 2) ^ (3 * u + 1) = QOmega.omega ^ 2 ∧
    (QOmega.omega ^ 2) ^ (3 * u + 2) = QOmega.omega := by
  have h0 : QOmega.omega ^ (3 * u) = 1 := QOmega.omega_zpow_three_mul u
  have h1 : QOmega.omega ^ (3 * u + 1) = QOmega.omega := by
    rw [zpow_add₀ QOmega.omega_ne_zero, h0, one_mul, zpow_one]
  have h2 : QOmega.omega ^ (3 * u + 2) = QOmega.omega ^ 2 := by
    rw [zpow_add₀ QOmega.omega_ne_zero, h0, one_mul]; rfl
  have h0' : (QOmega.omega ^ 2) ^ (3 * u) = 1 := by
    rw [← zpow_natCast, ← zpow_mul, show ((2 : ℕ) : ℤ) * (3 * u) = 3 * (2 * u) by push_cast; ring,
        QOmega.omega_zpow_three_mul]
  have h1' : (QOmega.omega ^ 2) ^ (3 * u + 1) = QOmega.omega ^ 2 := by
    rw [zpow_add₀ QOmega.omega_sq_ne_zero, h0', one_mul, zpow_one]
  have h2' : (QOmega.omega ^ 2) ^ (3 * u + 2) = QOmega.omega := by
    rw [zpow_add₀ QOmega.omega_sq_ne_zero, h0', one_mul, show (QOmega.omega ^ 2) ^ (2 : ℤ) = QOmega.omega ^ 3 * QOmega.omega by
      norm_cast; ring, QOmega.omega_cube, one_mul]
  exact ⟨h0, h1, h2, h0', h1', h2'⟩

private lemma split_Ico_mod3 (K : ℕ) (f : ℤ → QOmega) :
    ∑ k ∈ Ico (-(3 * (K : ℤ))) (3 * (K : ℤ)), f k =
      (∑ u ∈ Ico (-(K : ℤ)) (K : ℤ), f (3 * u)) +
      (∑ u ∈ Ico (-(K : ℤ)) (K : ℤ), f (3 * u + 1)) +
      (∑ u ∈ Ico (-(K : ℤ)) (K : ℤ), f (3 * u + 2)) := by
  have hpart : ∑ k ∈ Ico (-(3 * (K : ℤ))) (3 * (K : ℤ)), f k =
      (∑ k ∈ (Ico (-(3 * (K : ℤ))) (3 * (K : ℤ))).filter (fun k => k % 3 = 0), f k) +
      (∑ k ∈ (Ico (-(3 * (K : ℤ))) (3 * (K : ℤ))).filter (fun k => k % 3 = 1), f k) +
      (∑ k ∈ (Ico (-(3 * (K : ℤ))) (3 * (K : ℤ))).filter (fun k => k % 3 = 2), f k) := by
    have h1 := (sum_filter_add_sum_filter_not (Ico (-(3 * (K : ℤ))) (3 * (K : ℤ))) (fun k => k % 3 = 0) f).symm
    have h2 := (sum_filter_add_sum_filter_not ((Ico (-(3 * (K : ℤ))) (3 * (K : ℤ))).filter (fun k => ¬ k % 3 = 0))
      (fun k => k % 3 = 1) f).symm
    rw [h1, h2, ← add_assoc]
    congr 1; congr 1
    · congr 1; ext k; simp only [mem_filter, and_assoc]; refine and_congr_right fun _ => ?_; omega
    · congr 1; ext k; simp only [mem_filter, and_assoc]; refine and_congr_right fun _ => ?_; omega
  rw [hpart]
  congr 1; congr 1
  · refine Finset.sum_bij (fun k _ => k / 3) ?_ ?_ ?_ ?_
    · intro k hk; rw [mem_filter, mem_Ico] at hk; rw [mem_Ico]; omega
    · intro k1 hk1 k2 hk2 h; rw [mem_filter] at hk1 hk2; omega
    · intro u hu; rw [mem_Ico] at hu; exact ⟨3 * u, mem_filter.mpr ⟨mem_Ico.mpr (by omega), by omega⟩, by omega⟩
    · intro k hk; rw [mem_filter] at hk; congr 1; omega
  · refine Finset.sum_bij (fun k _ => k / 3) ?_ ?_ ?_ ?_
    · intro k hk; rw [mem_filter, mem_Ico] at hk; rw [mem_Ico]; omega
    · intro k1 hk1 k2 hk2 h; rw [mem_filter] at hk1 hk2; omega
    · intro u hu; rw [mem_Ico] at hu; exact ⟨3 * u + 1, mem_filter.mpr ⟨mem_Ico.mpr (by omega), by omega⟩, by omega⟩
    · intro k hk; rw [mem_filter] at hk; congr 1; omega
  · refine Finset.sum_bij (fun k _ => k / 3) ?_ ?_ ?_ ?_
    · intro k hk; rw [mem_filter, mem_Ico] at hk; rw [mem_Ico]; omega
    · intro k1 hk1 k2 hk2 h; rw [mem_filter] at hk1 hk2; omega
    · intro u hu; rw [mem_Ico] at hu; exact ⟨3 * u + 2, mem_filter.mpr ⟨mem_Ico.mpr (by omega), by omega⟩, by omega⟩
    · intro k hk; rw [mem_filter] at hk; congr 1; omega

lemma wqa_qpi :
    C ((QOmega.omega - QOmega.omega ^ 2) / 3) * (qPoch 1 4 4 * (U_prod - V_prod)) = X * qpiProd 5 := by
  rw [qpi_eval (r := 5) (by omega) (by omega)]
  apply PowerSeries.ext; intro n
  let K : ℕ := n + 3
  rw [mul_sub, PowerSeries.coeff_C_mul, map_sub,
      coeff_q4_U n (3 * K) (by dsimp [K]; omega),
      coeff_q4_V n (3 * K) (by dsimp [K]; omega),
      ← sum_sub_distrib, mul_sum]
  have hterm : ∀ k : ℤ,
      ((QOmega.omega - QOmega.omega ^ 2) / 3) *
        ((if k * (2 * k - 1) = (n : ℤ) then (-1 : QOmega) ^ k * QOmega.omega ^ k else 0) -
         (if k * (2 * k - 1) = (n : ℤ) then (-1 : QOmega) ^ k * (QOmega.omega ^ 2) ^ k else 0)) =
      if k * (2 * k - 1) = (n : ℤ) then
        ((QOmega.omega - QOmega.omega ^ 2) / 3) * (-1 : QOmega) ^ k * (QOmega.omega ^ k - (QOmega.omega ^ 2) ^ k)
      else 0 := fun k => by split_ifs <;> ring
  simp_rw [hterm]
  rw [show ((3 * K : ℕ) : ℤ) = 3 * (K : ℤ) by push_cast; rfl, split_Ico_mod3 K]
  have hw_sq : (QOmega.omega - QOmega.omega ^ 2) * (QOmega.omega - QOmega.omega ^ 2) = -3 := by
    linear_combination (QOmega.omega - 2) * QOmega.omega_cube + QOmega.omega_sq
  have h3ne : (3 : QOmega) ≠ 0 := by
    intro h; have h1 : (1 + 1 + 1 : QOmega) = 0 := by linear_combination h
    have := congrArg QOmega.re h1; simp at this; norm_num at this
  have hc0 : ∑ u ∈ Ico (-(K : ℤ)) (K : ℤ),
      (if 3 * u * (2 * (3 * u) - 1) = (n : ℤ) then
        ((QOmega.omega - QOmega.omega ^ 2) / 3) * (-1 : QOmega) ^ (3 * u) *
        (QOmega.omega ^ (3 * u) - (QOmega.omega ^ 2) ^ (3 * u)) else 0) = 0 := by
    refine sum_eq_zero fun u _ => ?_
    obtain ⟨h0, _, _, h0', _, _⟩ := omega_mod3_vals u
    rw [h0, h0', sub_self, mul_zero, ite_self]
  have hc1 : ∀ u : ℤ,
      ((QOmega.omega - QOmega.omega ^ 2) / 3) * (-1 : QOmega) ^ (3 * u + 1) *
        (QOmega.omega ^ (3 * u + 1) - (QOmega.omega ^ 2) ^ (3 * u + 1)) = (-1 : QOmega) ^ u := by
    intro u
    obtain ⟨_, h1, _, _, h1', _⟩ := omega_mod3_vals u
    rw [h1, h1', zpow_neg_one_add, show (3 : ℤ) * u = 2 * u + u by ring, zpow_neg_one_add, zpow_neg_one_even]
    calc ((QOmega.omega - QOmega.omega ^ 2) / 3) * (1 * (-1 : QOmega) ^ u * (-1 : QOmega) ^ (1 : ℤ)) *
          (QOmega.omega - QOmega.omega ^ 2)
        = -(((QOmega.omega - QOmega.omega ^ 2) * (QOmega.omega - QOmega.omega ^ 2)) / 3) * (-1 : QOmega) ^ u := by
            rw [zpow_one]; ring
      _ = -((-3 : QOmega) / 3) * (-1 : QOmega) ^ u := by rw [hw_sq]
      _ = (-1 : QOmega) ^ u := by rw [neg_div, div_self h3ne]; ring
  have hc2 : ∀ u : ℤ,
      ((QOmega.omega - QOmega.omega ^ 2) / 3) * (-1 : QOmega) ^ (3 * u + 2) *
        (QOmega.omega ^ (3 * u + 2) - (QOmega.omega ^ 2) ^ (3 * u + 2)) = (-1 : QOmega) ^ u := by
    intro u
    obtain ⟨_, _, h2, _, _, h2'⟩ := omega_mod3_vals u
    rw [h2, h2', zpow_neg_one_add, show (3 : ℤ) * u = 2 * u + u by ring, zpow_neg_one_add, zpow_neg_one_even]
    calc ((QOmega.omega - QOmega.omega ^ 2) / 3) * (1 * (-1 : QOmega) ^ u * (-1 : QOmega) ^ (2 : ℤ)) *
          (QOmega.omega ^ 2 - QOmega.omega)
        = -(((QOmega.omega - QOmega.omega ^ 2) * (QOmega.omega - QOmega.omega ^ 2)) / 3) * (-1 : QOmega) ^ u := by
            rw [show (-1 : QOmega) ^ (2 : ℤ) = 1 by norm_num]; ring
      _ = -((-3 : QOmega) / 3) * (-1 : QOmega) ^ u := by rw [hw_sq]
      _ = (-1 : QOmega) ^ u := by rw [neg_div, div_self h3ne]; ring
  rw [hc0, zero_add]
  simp_rw [hc1, hc2]
  cases n with
  | zero =>
    have hX0 : (X * qpiSeries 5).coeff 0 = 0 := by simp [PowerSeries.coeff_mul]
    rw [hX0]
    simp only [Nat.cast_zero]
    have s1 : ∑ u ∈ Ico (-(K : ℤ)) (K : ℤ), (if (3 * u + 1) * (2 * (3 * u + 1) - 1) = (0 : ℤ) then (-1 : QOmega) ^ u else 0) = 0 :=
      sum_eq_zero fun u _ => if_neg (fun h => by rcases mul_eq_zero.mp h with h | h <;> omega)
    have s2 : ∑ u ∈ Ico (-(K : ℤ)) (K : ℤ), (if (3 * u + 2) * (2 * (3 * u + 2) - 1) = (0 : ℤ) then (-1 : QOmega) ^ u else 0) = 0 :=
      sum_eq_zero fun u _ => if_neg (fun h => by rcases mul_eq_zero.mp h with h | h <;> omega)
    rw [s1, s2, add_zero]
  | succ m =>
    rw [PowerSeries.coeff_succ_X_mul, coeff_qpiSeries_eq (r := 5) (by omega) (by omega) m (K := K) (by dsimp [K]; omega)]
    conv_rhs => simp only [Nat.cast_ofNat, mul_add]
    rw [sum_add_distrib]
    congr 1
    · refine sum_congr rfl fun u _ => ?_
      have hexp : ((3 * u + 1) * (2 * (3 * u + 1) - 1) = ((m + 1 : ℕ) : ℤ)) ↔
          (18 * u * u + (3 * (5 : ℤ) - 6) * u = (m : ℤ)) := by push_cast; constructor <;> intro h <;> linarith
      simp only [hexp]; split_ifs <;> simp
    · have hI1 : ∑ u ∈ Ico (-(K : ℤ)) (K : ℤ),
          (if (3 * u + 2) * (2 * (3 * u + 2) - 1) = ((m + 1 : ℕ) : ℤ) then (-1 : QOmega) ^ u else 0) =
          ∑ u ∈ Ico (-(K : ℤ) + 1) (K : ℤ),
          (if (3 * u + 2) * (2 * (3 * u + 2) - 1) = ((m + 1 : ℕ) : ℤ) then (-1 : QOmega) ^ u else 0) := by
        symm; refine sum_subset (Ico_subset_Ico (by omega) (le_refl _)) fun u hu1 hu2 => ?_
        simp only [mem_Ico] at hu1 hu2
        have hku : u = -(K : ℤ) := by omega
        subst hku
        rw [if_neg (by dsimp [K] at *; nlinarith)]
      have hI2 : ∑ u ∈ Ico (-(K : ℤ)) (K : ℤ),
          (-1 : QOmega) ^ u * (if 18 * u * u - (3 * (5 : ℤ) + 6) * u + 5 = (m : ℤ) then 1 else 0) =
          ∑ u ∈ Ico (-(K : ℤ) + 1) (K : ℤ),
          (-1 : QOmega) ^ u * (if 18 * u * u - (3 * (5 : ℤ) + 6) * u + 5 = (m : ℤ) then 1 else 0) := by
        symm; refine sum_subset (Ico_subset_Ico (by omega) (le_refl _)) fun u hu1 hu2 => ?_
        simp only [mem_Ico] at hu1 hu2
        have hku : u = -(K : ℤ) := by omega
        subst hku
        rw [if_neg (by dsimp [K] at *; nlinarith), mul_zero]
      rw [hI1, hI2]
      refine Finset.sum_bij (fun u _ => -u) ?_ ?_ ?_ ?_
      · intro u hu; rw [mem_Ico] at hu ⊢; omega
      · intro u1 _ u2 _ h; omega
      · intro v hv; rw [mem_Ico] at hv; exact ⟨-v, mem_Ico.mpr (by omega), neg_neg v⟩
      · intro u _
        have hexp : ((3 * u + 2) * (2 * (3 * u + 2) - 1) = ((m + 1 : ℕ) : ℤ)) ↔
            (18 * (-u) * (-u) - (3 * (5 : ℤ) + 6) * (-u) + 5 = (m : ℤ)) := by
          push_cast; constructor <;> intro h <;> linarith
        simp only [hexp, zpow_neg_one_neg]; split_ifs <;> simp

lemma wqb_qpi :
    C ((1 - QOmega.omega ^ 2) / 3) * (qPoch 1 4 4 * (U_prod - C QOmega.omega * V_prod)) = qpiProd 1 := by
  rw [qpi_eval (r := 1) (by omega) (by omega)]
  apply PowerSeries.ext; intro n
  let K : ℕ := n + 3
  rw [mul_sub, ← mul_assoc, mul_comm (qPoch (1 : QOmega) 4 4) (C QOmega.omega), mul_assoc,
      PowerSeries.coeff_C_mul, map_sub, PowerSeries.coeff_C_mul,
      coeff_q4_U n (3 * K) (by dsimp [K]; omega),
      coeff_q4_V n (3 * K) (by dsimp [K]; omega),
      mul_sum, ← sum_sub_distrib, mul_sum]
  have hterm : ∀ k : ℤ,
      ((1 - QOmega.omega ^ 2) / 3) *
        ((if k * (2 * k - 1) = (n : ℤ) then (-1 : QOmega) ^ k * QOmega.omega ^ k else 0) -
         QOmega.omega * (if k * (2 * k - 1) = (n : ℤ) then (-1 : QOmega) ^ k * (QOmega.omega ^ 2) ^ k else 0)) =
      if k * (2 * k - 1) = (n : ℤ) then
        ((1 - QOmega.omega ^ 2) / 3) * (-1 : QOmega) ^ k * (QOmega.omega ^ k - QOmega.omega * (QOmega.omega ^ 2) ^ k)
      else 0 := fun k => by split_ifs <;> ring
  simp_rw [hterm]
  rw [show ((3 * K : ℕ) : ℤ) = 3 * (K : ℤ) by push_cast; rfl, split_Ico_mod3 K]
  have hw3 : (1 - QOmega.omega ^ 2) * (1 - QOmega.omega) = 3 := by
    linear_combination QOmega.omega_cube - QOmega.omega_sq
  have h3ne : (3 : QOmega) ≠ 0 := by
    intro h; have h1 : (1 + 1 + 1 : QOmega) = 0 := by linear_combination h
    have := congrArg QOmega.re h1; simp at this; norm_num at this
  have hc0 : ∀ u : ℤ,
      ((1 - QOmega.omega ^ 2) / 3) * (-1 : QOmega) ^ (3 * u) *
        (QOmega.omega ^ (3 * u) - QOmega.omega * (QOmega.omega ^ 2) ^ (3 * u)) = (-1 : QOmega) ^ u := by
    intro u
    obtain ⟨h0, _, _, h0', _, _⟩ := omega_mod3_vals u
    rw [h0, h0', show (3 : ℤ) * u = 2 * u + u by ring, zpow_neg_one_add, zpow_neg_one_even]
    calc ((1 - QOmega.omega ^ 2) / 3) * (1 * (-1 : QOmega) ^ u) * (1 - QOmega.omega * 1)
        = (((1 - QOmega.omega ^ 2) * (1 - QOmega.omega)) / 3) * (-1 : QOmega) ^ u := by ring
      _ = (3 / 3) * (-1 : QOmega) ^ u := by rw [hw3]
      _ = (-1 : QOmega) ^ u := by rw [div_self h3ne, one_mul]
  have hc1 : ∀ u : ℤ,
      ((1 - QOmega.omega ^ 2) / 3) * (-1 : QOmega) ^ (3 * u + 1) *
        (QOmega.omega ^ (3 * u + 1) - QOmega.omega * (QOmega.omega ^ 2) ^ (3 * u + 1)) = (-1 : QOmega) ^ u := by
    intro u
    obtain ⟨_, h1, _, _, h1', _⟩ := omega_mod3_vals u
    rw [h1, h1', zpow_neg_one_add, show (3 : ℤ) * u = 2 * u + u by ring, zpow_neg_one_add, zpow_neg_one_even,
        zpow_one, show QOmega.omega * QOmega.omega ^ 2 = 1 by rw [← pow_succ']; exact QOmega.omega_cube]
    calc ((1 - QOmega.omega ^ 2) / 3) * (1 * (-1 : QOmega) ^ u * (-1)) * (QOmega.omega - 1)
        = (((1 - QOmega.omega ^ 2) * (1 - QOmega.omega)) / 3) * (-1 : QOmega) ^ u := by ring
      _ = (3 / 3) * (-1 : QOmega) ^ u := by rw [hw3]
      _ = (-1 : QOmega) ^ u := by rw [div_self h3ne, one_mul]
  have hc2 : ∑ u ∈ Ico (-(K : ℤ)) (K : ℤ),
      (if (3 * u + 2) * (2 * (3 * u + 2) - 1) = (n : ℤ) then
        ((1 - QOmega.omega ^ 2) / 3) * (-1 : QOmega) ^ (3 * u + 2) *
        (QOmega.omega ^ (3 * u + 2) - QOmega.omega * (QOmega.omega ^ 2) ^ (3 * u + 2)) else 0) = 0 := by
    refine sum_eq_zero fun u _ => ?_
    obtain ⟨_, _, h2, _, _, h2'⟩ := omega_mod3_vals u
    rw [h2, h2', show QOmega.omega * QOmega.omega = QOmega.omega ^ 2 by ring, sub_self, mul_zero, ite_self]
  rw [hc2, add_zero]
  simp_rw [hc0, hc1]
  rw [coeff_qpiSeries_eq (r := 1) (by omega) (by omega) n (K := K) (by dsimp [K]; omega)]
  conv_rhs => simp only [Nat.cast_one, mul_add]
  rw [sum_add_distrib]
  congr 1
  · refine sum_congr rfl fun u _ => ?_
    have hexp : (3 * u * (2 * (3 * u) - 1) = (n : ℤ)) ↔ (18 * u * u + (3 * (1 : ℤ) - 6) * u = (n : ℤ)) := by
      constructor <;> intro h <;> linarith
    simp only [hexp]; split_ifs <;> simp
  · have hI1 : ∑ u ∈ Ico (-(K : ℤ)) (K : ℤ),
        (if (3 * u + 1) * (2 * (3 * u + 1) - 1) = (n : ℤ) then (-1 : QOmega) ^ u else 0) =
        ∑ u ∈ Ico (-(K : ℤ) + 1) (K : ℤ),
        (if (3 * u + 1) * (2 * (3 * u + 1) - 1) = (n : ℤ) then (-1 : QOmega) ^ u else 0) := by
      symm; refine sum_subset (Ico_subset_Ico (by omega) (le_refl _)) fun u hu1 hu2 => ?_
      simp only [mem_Ico] at hu1 hu2
      have hku : u = -(K : ℤ) := by omega
      subst hku
      rw [if_neg (by dsimp [K] at *; nlinarith)]
    have hI2 : ∑ u ∈ Ico (-(K : ℤ)) (K : ℤ),
        (-1 : QOmega) ^ u * (if 18 * u * u - (3 * (1 : ℤ) + 6) * u + 1 = (n : ℤ) then 1 else 0) =
        ∑ u ∈ Ico (-(K : ℤ) + 1) (K : ℤ),
        (-1 : QOmega) ^ u * (if 18 * u * u - (3 * (1 : ℤ) + 6) * u + 1 = (n : ℤ) then 1 else 0) := by
      symm; refine sum_subset (Ico_subset_Ico (by omega) (le_refl _)) fun u hu1 hu2 => ?_
      simp only [mem_Ico] at hu1 hu2
      have hku : u = -(K : ℤ) := by omega
      subst hku
      rw [if_neg (by dsimp [K] at *; nlinarith), mul_zero]
    rw [hI1, hI2]
    refine Finset.sum_bij (fun u _ => -u) ?_ ?_ ?_ ?_
    · intro u hu; rw [mem_Ico] at hu ⊢; omega
    · intro u1 _ u2 _ h; omega
    · intro v hv; rw [mem_Ico] at hv; exact ⟨-v, mem_Ico.mpr (by omega), neg_neg v⟩
    · intro u _
      have hexp : ((3 * u + 1) * (2 * (3 * u + 1) - 1) = (n : ℤ)) ↔
          (18 * (-u) * (-u) - (3 * (1 : ℤ) + 6) * (-u) + 1 = (n : ℤ)) := by
        constructor <;> intro h <;> linarith
      simp only [hexp, zpow_neg_one_neg]; split_ifs <;> simp

lemma wqc_qpi :
    C ((1 - QOmega.omega) / 3) * (qPoch 1 4 4 * (U_prod - C (QOmega.omega ^ 2) * V_prod)) = qpiProd 3 := by
  rw [qpi_eval (r := 3) (by omega) (by omega)]
  apply PowerSeries.ext; intro n
  let K : ℕ := n + 3
  rw [mul_sub, ← mul_assoc, mul_comm (qPoch (1 : QOmega) 4 4) (C (QOmega.omega ^ 2)), mul_assoc,
      PowerSeries.coeff_C_mul, map_sub, PowerSeries.coeff_C_mul,
      coeff_q4_U n (3 * K) (by dsimp [K]; omega),
      coeff_q4_V n (3 * K) (by dsimp [K]; omega),
      mul_sum, ← sum_sub_distrib, mul_sum]
  have hterm : ∀ k : ℤ,
      ((1 - QOmega.omega) / 3) *
        ((if k * (2 * k - 1) = (n : ℤ) then (-1 : QOmega) ^ k * QOmega.omega ^ k else 0) -
         QOmega.omega ^ 2 * (if k * (2 * k - 1) = (n : ℤ) then (-1 : QOmega) ^ k * (QOmega.omega ^ 2) ^ k else 0)) =
      if k * (2 * k - 1) = (n : ℤ) then
        ((1 - QOmega.omega) / 3) * (-1 : QOmega) ^ k * (QOmega.omega ^ k - QOmega.omega ^ 2 * (QOmega.omega ^ 2) ^ k)
      else 0 := fun k => by split_ifs <;> ring
  simp_rw [hterm]
  rw [show ((3 * K : ℕ) : ℤ) = 3 * (K : ℤ) by push_cast; rfl, split_Ico_mod3 K]
  have hw3 : (1 - QOmega.omega) * (1 - QOmega.omega ^ 2) = 3 := by
    linear_combination QOmega.omega_cube - QOmega.omega_sq
  have h3ne : (3 : QOmega) ≠ 0 := by
    intro h; have h1 : (1 + 1 + 1 : QOmega) = 0 := by linear_combination h
    have := congrArg QOmega.re h1; simp at this; norm_num at this
  have hc0 : ∀ u : ℤ,
      ((1 - QOmega.omega) / 3) * (-1 : QOmega) ^ (3 * u) *
        (QOmega.omega ^ (3 * u) - QOmega.omega ^ 2 * (QOmega.omega ^ 2) ^ (3 * u)) = (-1 : QOmega) ^ u := by
    intro u
    obtain ⟨h0, _, _, h0', _, _⟩ := omega_mod3_vals u
    rw [h0, h0', show (3 : ℤ) * u = 2 * u + u by ring, zpow_neg_one_add, zpow_neg_one_even]
    calc ((1 - QOmega.omega) / 3) * (1 * (-1 : QOmega) ^ u) * (1 - QOmega.omega ^ 2 * 1)
        = (((1 - QOmega.omega) * (1 - QOmega.omega ^ 2)) / 3) * (-1 : QOmega) ^ u := by ring
      _ = (3 / 3) * (-1 : QOmega) ^ u := by rw [hw3]
      _ = (-1 : QOmega) ^ u := by rw [div_self h3ne, one_mul]
  have hc1 : ∑ u ∈ Ico (-(K : ℤ)) (K : ℤ),
      (if (3 * u + 1) * (2 * (3 * u + 1) - 1) = (n : ℤ) then
        ((1 - QOmega.omega) / 3) * (-1 : QOmega) ^ (3 * u + 1) *
        (QOmega.omega ^ (3 * u + 1) - QOmega.omega ^ 2 * (QOmega.omega ^ 2) ^ (3 * u + 1)) else 0) = 0 := by
    refine sum_eq_zero fun u _ => ?_
    obtain ⟨_, h1, _, _, h1', _⟩ := omega_mod3_vals u
    rw [h1, h1', show QOmega.omega ^ 2 * QOmega.omega ^ 2 = QOmega.omega by
      calc QOmega.omega ^ 2 * QOmega.omega ^ 2 = QOmega.omega ^ 3 * QOmega.omega := by ring
        _ = QOmega.omega := by rw [QOmega.omega_cube, one_mul], sub_self, mul_zero, ite_self]
  have hc2 : ∀ u : ℤ,
      ((1 - QOmega.omega) / 3) * (-1 : QOmega) ^ (3 * u + 2) *
        (QOmega.omega ^ (3 * u + 2) - QOmega.omega ^ 2 * (QOmega.omega ^ 2) ^ (3 * u + 2)) = -((-1 : QOmega) ^ u) := by
    intro u
    obtain ⟨_, _, h2, _, _, h2'⟩ := omega_mod3_vals u
    rw [h2, h2', zpow_neg_one_add, show (3 : ℤ) * u = 2 * u + u by ring, zpow_neg_one_add, zpow_neg_one_even,
        show (-1 : QOmega) ^ (2 : ℤ) = 1 by norm_num,
        show QOmega.omega ^ 2 * QOmega.omega = 1 by rw [← pow_succ]; exact QOmega.omega_cube]
    calc ((1 - QOmega.omega) / 3) * (1 * (-1 : QOmega) ^ u * 1) * (QOmega.omega ^ 2 - 1)
        = -(((1 - QOmega.omega) * (1 - QOmega.omega ^ 2)) / 3) * (-1 : QOmega) ^ u := by ring
      _ = -(3 / 3) * (-1 : QOmega) ^ u := by rw [hw3]
      _ = -((-1 : QOmega) ^ u) := by rw [div_self h3ne]; ring
  rw [hc1, add_zero]
  simp_rw [hc0, hc2]
  rw [coeff_qpiSeries_eq (r := 3) (by omega) (by omega) n (K := K) (by dsimp [K]; omega)]
  conv_rhs => simp only [Nat.cast_ofNat, mul_add]
  rw [sum_add_distrib]
  congr 1
  · have hI1 : ∑ u ∈ Ico (-(K : ℤ)) (K : ℤ),
        (if 3 * u * (2 * (3 * u) - 1) = (n : ℤ) then (-1 : QOmega) ^ u else 0) =
        ∑ u ∈ Ico (-(K : ℤ) + 1) (K : ℤ),
        (if 3 * u * (2 * (3 * u) - 1) = (n : ℤ) then (-1 : QOmega) ^ u else 0) := by
      symm; refine sum_subset (Ico_subset_Ico (by omega) (le_refl _)) fun u hu1 hu2 => ?_
      simp only [mem_Ico] at hu1 hu2
      have hku : u = -(K : ℤ) := by omega
      subst hku
      rw [if_neg (by dsimp [K] at *; nlinarith)]
    have hI2 : ∑ u ∈ Ico (-(K : ℤ)) (K : ℤ),
        (-1 : QOmega) ^ u * (if 18 * u * u + (3 * (3 : ℤ) - 6) * u = (n : ℤ) then 1 else 0) =
        ∑ u ∈ Ico (-(K : ℤ) + 1) (K : ℤ),
        (-1 : QOmega) ^ u * (if 18 * u * u + (3 * (3 : ℤ) - 6) * u = (n : ℤ) then 1 else 0) := by
      symm; refine sum_subset (Ico_subset_Ico (by omega) (le_refl _)) fun u hu1 hu2 => ?_
      simp only [mem_Ico] at hu1 hu2
      have hku : u = -(K : ℤ) := by omega
      subst hku
      rw [if_neg (by dsimp [K] at *; nlinarith), mul_zero]
    rw [hI1, hI2]
    refine Finset.sum_bij (fun u _ => -u) ?_ ?_ ?_ ?_
    · intro u hu; rw [mem_Ico] at hu ⊢; omega
    · intro u1 _ u2 _ h; omega
    · intro v hv; rw [mem_Ico] at hv; exact ⟨-v, mem_Ico.mpr (by omega), neg_neg v⟩
    · intro u _
      have hexp : (3 * u * (2 * (3 * u) - 1) = (n : ℤ)) ↔
          (18 * (-u) * (-u) + (3 * (3 : ℤ) - 6) * (-u) = (n : ℤ)) := by
        constructor <;> intro h <;> linarith
      simp only [hexp, zpow_neg_one_neg]; split_ifs <;> simp
  · have hI1 : ∑ u ∈ Ico (-(K : ℤ)) (K : ℤ),
        (if (3 * u + 2) * (2 * (3 * u + 2) - 1) = (n : ℤ) then -((-1 : QOmega) ^ u) else 0) =
        ∑ u ∈ Ico (-(K : ℤ)) ((K : ℤ) - 1),
        (if (3 * u + 2) * (2 * (3 * u + 2) - 1) = (n : ℤ) then -((-1 : QOmega) ^ u) else 0) := by
      symm; refine sum_subset (Ico_subset_Ico (le_refl _) (by omega)) fun u hu1 hu2 => ?_
      simp only [mem_Ico] at hu1 hu2
      have hku : u = (K : ℤ) - 1 := by omega
      subst hku
      rw [if_neg (by dsimp [K] at *; nlinarith)]
    have hI2 : ∑ u ∈ Ico (-(K : ℤ)) (K : ℤ),
        (-1 : QOmega) ^ u * (if 18 * u * u - (3 * (3 : ℤ) + 6) * u + 3 = (n : ℤ) then 1 else 0) =
        ∑ u ∈ Ico (-(K : ℤ) + 1) (K : ℤ),
        (-1 : QOmega) ^ u * (if 18 * u * u - (3 * (3 : ℤ) + 6) * u + 3 = (n : ℤ) then 1 else 0) := by
      symm; refine sum_subset (Ico_subset_Ico (by omega) (le_refl _)) fun u hu1 hu2 => ?_
      simp only [mem_Ico] at hu1 hu2
      have hku : u = -(K : ℤ) := by omega
      subst hku
      rw [if_neg (by dsimp [K] at *; nlinarith), mul_zero]
    rw [hI1, hI2]
    refine Finset.sum_bij (fun u _ => u + 1) ?_ ?_ ?_ ?_
    · intro u hu; rw [mem_Ico] at hu ⊢; omega
    · intro u1 _ u2 _ h; omega
    · intro v hv; rw [mem_Ico] at hv; exact ⟨v - 1, mem_Ico.mpr (by omega), by omega⟩
    · intro u _
      have hexp : ((3 * u + 2) * (2 * (3 * u + 2) - 1) = (n : ℤ)) ↔
          (18 * (u + 1) * (u + 1) - (3 * (3 : ℤ) + 6) * (u + 1) + 3 = (n : ℤ)) := by
        constructor <;> intro h <;> linarith
      have hsgn : -((-1 : QOmega) ^ u) = (-1 : QOmega) ^ (u + 1) := by
        rw [zpow_neg_one_add, zpow_one]; ring
      simp only [hexp, hsgn]; split_ifs <;> simp

end QPI


/-! ## General PowerSeries q-Pochhammer, evalAt, evalTheta, and 2phi1 -/

section AnalyticCore

variable {R : Type*} [CommRing R]

lemma coeff_pow_eq_zero_of_lt {t : R⟦X⟧} (ht : constantCoeff t = 0) {k d : ℕ} (hd : d < k) :
    (t ^ k).coeff d = 0 := by
  induction k generalizing d with
  | zero => omega
  | succ k ih =>
    rw [pow_succ', PowerSeries.coeff_mul]
    refine sum_eq_zero fun ij hij => ?_
    have hsum := mem_antidiagonal.mp hij
    rcases hij_eq : ij.1 with _ | a
    · rw [PowerSeries.coeff_zero_eq_constantCoeff, ht, zero_mul]
    · rw [hij_eq] at hsum; rw [ih (by omega), mul_zero]

lemma coeff_mul_pow_eq_zero_of_lt (u : R⟦X⟧) {t : R⟦X⟧} (ht : constantCoeff t = 0) {k d : ℕ}
    (hd : d < k) : (u * t ^ k).coeff d = 0 := by
  rw [PowerSeries.coeff_mul]
  refine sum_eq_zero fun ij hij => ?_
  have hsum := mem_antidiagonal.mp hij
  rw [coeff_pow_eq_zero_of_lt ht (by omega), mul_zero]

/-! ### Pochhammer products in base q^2 and q^4 for power series u with constantCoeff u = 0 -/

noncomputable def pochFin (u : R⟦X⟧) (k : ℕ) : R⟦X⟧ :=
  ∏ m ∈ range k, (1 - u * (X : R⟦X⟧) ^ (2 * m))

noncomputable def poch4Fin (u : R⟦X⟧) (k : ℕ) : R⟦X⟧ :=
  ∏ m ∈ range k, (1 - u * (X : R⟦X⟧) ^ (4 * m))

lemma constantCoeff_pochFin {u : R⟦X⟧} (hu : constantCoeff u = 0) (k : ℕ) :
    constantCoeff (pochFin u k) = 1 := by
  induction k with
  | zero => simp [pochFin]
  | succ k ih =>
    rw [pochFin, prod_range_succ, map_mul]
    change constantCoeff (pochFin u k) * _ = 1
    rw [ih, one_mul, map_sub, map_one, map_mul, hu, zero_mul, sub_zero]

lemma isUnit_pochFin {u : R⟦X⟧} (hu : constantCoeff u = 0) (k : ℕ) : IsUnit (pochFin u k) :=
  PowerSeries.isUnit_iff_constantCoeff.mpr (by rw [constantCoeff_pochFin hu]; exact isUnit_one)

noncomputable def pochFinInv {u : R⟦X⟧} (hu : constantCoeff u = 0) (k : ℕ) : R⟦X⟧ :=
  ((isUnit_pochFin hu k).unit⁻¹ : Units (R⟦X⟧))

lemma pochFinInv_mul {u : R⟦X⟧} (hu : constantCoeff u = 0) (k : ℕ) :
    pochFinInv hu k * pochFin u k = 1 := (isUnit_pochFin hu k).unit.inv_mul

lemma pochFin_succ (u : R⟦X⟧) (k : ℕ) :
    pochFin u (k + 1) = pochFin u k * (1 - u * (X : R⟦X⟧) ^ (2 * k)) := prod_range_succ _ k

lemma pochFin_succ' (u : R⟦X⟧) (k : ℕ) :
    pochFin u (k + 1) = (1 - u) * pochFin ((X : R⟦X⟧) ^ 2 * u) k := by
  rw [pochFin, prod_range_succ']
  simp only [mul_zero, pow_zero, mul_one]
  rw [mul_comm, pochFin]
  congr 1
  refine prod_congr rfl fun m _ => ?_
  rw [show 2 * (m + 1) = 2 + 2 * m by omega, pow_add]; ring

lemma pochFinInv_succ_mul {u : R⟦X⟧} (hu : constantCoeff u = 0) (k : ℕ) :
    pochFinInv hu (k + 1) * (1 - u * (X : R⟦X⟧) ^ (2 * k)) = pochFinInv hu k := by
  apply (isUnit_pochFin hu k).mul_right_cancel
  calc pochFinInv hu (k + 1) * (1 - u * (X : R⟦X⟧) ^ (2 * k)) * pochFin u k
      = pochFinInv hu (k + 1) * (pochFin u k * (1 - u * (X : R⟦X⟧) ^ (2 * k))) := by ring
    _ = pochFinInv hu (k + 1) * pochFin u (k + 1) := by rw [← pochFin_succ]
    _ = 1 := pochFinInv_mul hu (k + 1)
    _ = pochFinInv hu k * pochFin u k := (pochFinInv_mul hu k).symm

lemma pochFinInv_succ'_mul {u : R⟦X⟧} (hu : constantCoeff u = 0)
    (hu2 : constantCoeff ((X : R⟦X⟧) ^ 2 * u) = 0) (k : ℕ) :
    (1 - u) * pochFinInv hu (k + 1) = pochFinInv hu2 k := by
  apply (isUnit_pochFin hu2 k).mul_right_cancel
  calc (1 - u) * pochFinInv hu (k + 1) * pochFin ((X : R⟦X⟧) ^ 2 * u) k
      = pochFinInv hu (k + 1) * ((1 - u) * pochFin ((X : R⟦X⟧) ^ 2 * u) k) := by ring
    _ = pochFinInv hu (k + 1) * pochFin u (k + 1) := by rw [← pochFin_succ']
    _ = 1 := pochFinInv_mul hu (k + 1)
    _ = pochFinInv hu2 k * pochFin ((X : R⟦X⟧) ^ 2 * u) k := (pochFinInv_mul hu2 k).symm

lemma coeff_mul_one_sub_of_dvd_X {u f : R⟦X⟧} (hu : constantCoeff u = 0) {d k : ℕ}
    (hk : k < d + 1) : (f * (1 - u * (X : R⟦X⟧) ^ d)).coeff k = f.coeff k := by
  rw [mul_sub, mul_one, map_sub]
  have h0 : (f * (u * (X : R⟦X⟧) ^ d)).coeff k = 0 := by
    rw [PowerSeries.coeff_mul]
    refine sum_eq_zero fun ij hij => ?_
    have hsum := mem_antidiagonal.mp hij
    have hud : (u * (X : R⟦X⟧) ^ d).coeff ij.2 = 0 := by
      rw [mul_comm, PowerSeries.coeff_X_pow_mul']
      split_ifs with hd
      · have heq : ij.2 - d = 0 := by omega
        rw [heq, PowerSeries.coeff_zero_eq_constantCoeff, hu]
      · rfl
    rw [hud, mul_zero]
  rw [h0, sub_zero]

lemma coeff_pochFin_mono {u : R⟦X⟧} (hu : constantCoeff u = 0) {k M N : ℕ}
    (hk : k ≤ 2 * M) (hMN : M ≤ N) : (pochFin u N).coeff k = (pochFin u M).coeff k := by
  induction N, hMN using Nat.le_induction with
  | base => rfl
  | succ n hn ih =>
    rw [pochFin_succ, coeff_mul_one_sub_of_dvd_X hu (by omega), ih]

noncomputable def qPochQ (u : R⟦X⟧) : R⟦X⟧ :=
  PowerSeries.mk fun n => (pochFin u (n + 1)).coeff n

lemma coeff_qPochQ_eq_fin {u : R⟦X⟧} (hu : constantCoeff u = 0) {k M : ℕ} (hk : k ≤ 2 * M) :
    (qPochQ u).coeff k = (pochFin u M).coeff k := by
  rw [qPochQ, PowerSeries.coeff_mk]
  rcases le_or_gt (k + 1) M with h | h
  · exact (coeff_pochFin_mono hu (by omega) h).symm
  · exact coeff_pochFin_mono hu hk (Nat.le_of_lt h)

lemma qPochQ_step {u : R⟦X⟧} (hu : constantCoeff u = 0) :
    (1 - u) * qPochQ ((X : R⟦X⟧) ^ 2 * u) = qPochQ u := by
  apply PowerSeries.ext; intro n
  have hux : constantCoeff ((X : R⟦X⟧) ^ 2 * u) = 0 := by rw [map_mul, hu, mul_zero]
  rw [coeff_qPochQ_eq_fin hu (by omega : n ≤ 2 * (n + 2)), pochFin_succ',
      PowerSeries.coeff_mul, PowerSeries.coeff_mul]
  refine sum_congr rfl fun ij hij => ?_
  have hsum := mem_antidiagonal.mp hij
  congr 1; exact coeff_qPochQ_eq_fin hux (by omega : ij.2 ≤ 2 * (n + 1))

lemma pochFin_mul_qPochQ {u : R⟦X⟧} (hu : constantCoeff u = 0) (m : ℕ) :
    pochFin u m * qPochQ ((X : R⟦X⟧) ^ (2 * m) * u) = qPochQ u := by
  induction m with
  | zero => simp [pochFin]
  | succ m ih =>
    have hm : constantCoeff ((X : R⟦X⟧) ^ (2 * m) * u) = 0 := by rw [map_mul, hu, mul_zero]
    have hstep := qPochQ_step hm
    rw [show (X : R⟦X⟧) ^ 2 * ((X : R⟦X⟧) ^ (2 * m) * u) = (X : R⟦X⟧) ^ (2 * (m + 1)) * u by
      rw [show 2 * (m + 1) = 2 + 2 * m by omega, pow_add]; ring] at hstep
    rw [pochFin_succ, mul_assoc, show (1 - u * (X : R⟦X⟧) ^ (2 * m)) = 1 - (X : R⟦X⟧) ^ (2 * m) * u by ring,
        hstep, ih]

lemma qPochQ_shift_eq {u : R⟦X⟧} (hu : constantCoeff u = 0) (m : ℕ) :
    qPochQ ((X : R⟦X⟧) ^ (2 * m) * u) = qPochQ u * pochFinInv hu m := by
  apply (isUnit_pochFin hu m).mul_left_cancel
  calc pochFin u m * qPochQ ((X : R⟦X⟧) ^ (2 * m) * u)
      = qPochQ u := pochFin_mul_qPochQ hu m
    _ = qPochQ u * (pochFinInv hu m * pochFin u m) := by rw [pochFinInv_mul hu m, mul_one]
    _ = pochFin u m * (qPochQ u * pochFinInv hu m) := by ring

lemma coeff_poch4Fin_mono {u : R⟦X⟧} (hu : constantCoeff u = 0) {k M N : ℕ}
    (hk : k ≤ 4 * M) (hMN : M ≤ N) : (poch4Fin u N).coeff k = (poch4Fin u M).coeff k := by
  induction N, hMN using Nat.le_induction with
  | base => rfl
  | succ n hn ih =>
    rw [poch4Fin, prod_range_succ]
    change (poch4Fin u n * (1 - u * (X : R⟦X⟧) ^ (4 * n))).coeff k = _
    rw [coeff_mul_one_sub_of_dvd_X hu (by omega), ih]

noncomputable def qPochQ4 (u : R⟦X⟧) : R⟦X⟧ :=
  PowerSeries.mk fun n => (poch4Fin u (n + 1)).coeff n

lemma coeff_qPochQ4_eq_fin {u : R⟦X⟧} (hu : constantCoeff u = 0) {k M : ℕ} (hk : k ≤ 4 * M) :
    (qPochQ4 u).coeff k = (poch4Fin u M).coeff k := by
  rw [qPochQ4, PowerSeries.coeff_mk]
  rcases le_or_gt (k + 1) M with h | h
  · exact (coeff_poch4Fin_mono hu (by omega) h).symm
  · exact coeff_poch4Fin_mono hu hk (Nat.le_of_lt h)

lemma qPochQ4_step {u : R⟦X⟧} (hu : constantCoeff u = 0) :
    (1 - u) * qPochQ4 ((X : R⟦X⟧) ^ 4 * u) = qPochQ4 u := by
  apply PowerSeries.ext; intro n
  have hux : constantCoeff ((X : R⟦X⟧) ^ 4 * u) = 0 := by rw [map_mul, hu, mul_zero]
  have hfin : poch4Fin u (n + 2) = (1 - u) * poch4Fin ((X : R⟦X⟧) ^ 4 * u) (n + 1) := by
    rw [poch4Fin, prod_range_succ']
    simp only [mul_zero, pow_zero, mul_one]
    rw [mul_comm, poch4Fin]
    congr 1
    refine prod_congr rfl fun m _ => ?_
    rw [show 4 * (m + 1) = 4 + 4 * m by omega, pow_add]; ring
  rw [coeff_qPochQ4_eq_fin hu (by omega : n ≤ 4 * (n + 2)), hfin,
      PowerSeries.coeff_mul, PowerSeries.coeff_mul]
  refine sum_congr rfl fun ij hij => ?_
  have hsum := mem_antidiagonal.mp hij
  congr 1; exact coeff_qPochQ4_eq_fin hux (by omega : ij.2 ≤ 4 * (n + 1))

lemma qPochQ_split_qPochQ4 {u : R⟦X⟧} (hu : constantCoeff u = 0) :
    qPochQ u = qPochQ4 u * qPochQ4 ((X : R⟦X⟧) ^ 2 * u) := by
  apply PowerSeries.ext; intro n
  have hu2 : constantCoeff ((X : R⟦X⟧) ^ 2 * u) = 0 := by rw [map_mul, hu, mul_zero]
  have hfin : ∀ M : ℕ, pochFin u (2 * M) = poch4Fin u M * poch4Fin ((X : R⟦X⟧) ^ 2 * u) M := by
    intro M
    induction M with
    | zero => simp [pochFin, poch4Fin]
    | succ M ih =>
      rw [show 2 * (M + 1) = 2 * M + 1 + 1 by omega, pochFin_succ, pochFin_succ, ih]
      have h1 : poch4Fin u (M + 1) = poch4Fin u M * (1 - u * (X : R⟦X⟧) ^ (4 * M)) := prod_range_succ _ M
      have h2 : poch4Fin ((X : R⟦X⟧) ^ 2 * u) (M + 1) =
          poch4Fin ((X : R⟦X⟧) ^ 2 * u) M * (1 - ((X : R⟦X⟧) ^ 2 * u) * (X : R⟦X⟧) ^ (4 * M)) := prod_range_succ _ M
      rw [h1, h2, show 2 * (2 * M) = 4 * M by omega, show 2 * (2 * M + 1) = 2 + 4 * M by omega, pow_add]
      ring
  rw [coeff_qPochQ_eq_fin hu (M := 2 * (n + 1)) (by omega), hfin (n + 1),
      PowerSeries.coeff_mul, PowerSeries.coeff_mul]
  refine sum_congr rfl fun ij hij => ?_
  have hsum := mem_antidiagonal.mp hij
  rw [coeff_qPochQ4_eq_fin hu (M := n + 1) (by omega),
      coeff_qPochQ4_eq_fin hu2 (M := n + 1) (by omega)]

lemma qPochQ_eq_qPoch (c : R) {r : ℕ} (hr : 1 ≤ r) :
    qPochQ (C c * (X : R⟦X⟧) ^ r) = qPoch c r 2 := by
  apply PowerSeries.ext; intro n
  have hu : constantCoeff (C c * (X : R⟦X⟧) ^ r) = 0 := by
    rw [map_mul, map_pow, PowerSeries.constantCoeff_X, zero_pow (by omega), mul_zero]
  rw [coeff_qPochQ_eq_fin hu (M := n + 1) (by omega), coeff_qPoch_eq_fin c hr (by omega) (M := n + 1) (by omega)]
  congr 1; rw [pochFin, qPochFin]
  refine prod_congr rfl fun m _ => ?_
  rw [mul_assoc, ← pow_add]; congr 3; ring

lemma qPochQ4_eq_qPoch (c : R) {r : ℕ} (hr : 1 ≤ r) :
    qPochQ4 (C c * (X : R⟦X⟧) ^ r) = qPoch c r 4 := by
  apply PowerSeries.ext; intro n
  have hu : constantCoeff (C c * (X : R⟦X⟧) ^ r) = 0 := by
    rw [map_mul, map_pow, PowerSeries.constantCoeff_X, zero_pow (by omega), mul_zero]
  rw [coeff_qPochQ4_eq_fin hu (M := n + 1) (by omega), coeff_qPoch_eq_fin c hr (by omega) (M := n + 1) (by omega)]
  congr 1; rw [poch4Fin, qPochFin]
  refine prod_congr rfl fun m _ => ?_
  rw [mul_assoc, ← pow_add]; congr 3; ring

/-! ### Bivariate power series operations: evalAt, evalTheta, substQ2, substQ4, qPochZ, qPochZ4 -/

noncomputable def qPoch2Fin (n : ℕ) : R⟦X⟧ :=
  ∏ m ∈ range n, (1 - (X : R⟦X⟧) ^ (2 * (m + 1)))

lemma constantCoeff_qPoch2Fin (n : ℕ) : constantCoeff (qPoch2Fin (R := R) n) = 1 := by
  induction n with
  | zero => simp [qPoch2Fin]
  | succ n ih =>
    rw [qPoch2Fin, prod_range_succ, map_mul]
    change constantCoeff (qPoch2Fin (R := R) n) * _ = 1
    rw [ih, one_mul, map_sub, map_one, map_pow, PowerSeries.constantCoeff_X, zero_pow (by omega), sub_zero]

lemma isUnit_qPoch2Fin (n : ℕ) : IsUnit (qPoch2Fin (R := R) n) :=
  PowerSeries.isUnit_iff_constantCoeff.mpr (by rw [constantCoeff_qPoch2Fin]; exact isUnit_one)

noncomputable def qPoch2Inv (n : ℕ) : R⟦X⟧ :=
  ((isUnit_qPoch2Fin (R := R) n).unit⁻¹ : Units (R⟦X⟧))

lemma qPoch2Inv_mul_qPoch2Fin (n : ℕ) : qPoch2Inv (R := R) n * qPoch2Fin (R := R) n = 1 :=
  (isUnit_qPoch2Fin (R := R) n).unit.inv_mul

lemma qPoch2Fin_succ (n : ℕ) :
    qPoch2Fin (R := R) (n + 1) = qPoch2Fin (R := R) n * (1 - (X : R⟦X⟧) ^ (2 * (n + 1))) := prod_range_succ _ n

lemma qPoch2Inv_succ_mul (n : ℕ) :
    qPoch2Inv (R := R) (n + 1) * (1 - (X : R⟦X⟧) ^ (2 * (n + 1))) = qPoch2Inv (R := R) n := by
  apply (isUnit_qPoch2Fin (R := R) n).mul_right_cancel
  calc qPoch2Inv (R := R) (n + 1) * (1 - (X : R⟦X⟧) ^ (2 * (n + 1))) * qPoch2Fin (R := R) n
      = qPoch2Inv (R := R) (n + 1) * (qPoch2Fin (R := R) n * (1 - (X : R⟦X⟧) ^ (2 * (n + 1)))) := by ring
    _ = qPoch2Inv (R := R) (n + 1) * qPoch2Fin (R := R) (n + 1) := by rw [← qPoch2Fin_succ]
    _ = 1 := qPoch2Inv_mul_qPoch2Fin (n + 1)
    _ = qPoch2Inv (R := R) n * qPoch2Fin (R := R) n := (qPoch2Inv_mul_qPoch2Fin n).symm

noncomputable def qPoch4Fin (n : ℕ) : R⟦X⟧ :=
  ∏ m ∈ range n, (1 - (X : R⟦X⟧) ^ (4 * (m + 1)))

lemma constantCoeff_qPoch4Fin (n : ℕ) : constantCoeff (qPoch4Fin (R := R) n) = 1 := by
  induction n with
  | zero => simp [qPoch4Fin]
  | succ n ih =>
    rw [qPoch4Fin, prod_range_succ, map_mul]
    change constantCoeff (qPoch4Fin (R := R) n) * _ = 1
    rw [ih, one_mul, map_sub, map_one, map_pow, PowerSeries.constantCoeff_X, zero_pow (by omega), sub_zero]

lemma isUnit_qPoch4Fin (n : ℕ) : IsUnit (qPoch4Fin (R := R) n) :=
  PowerSeries.isUnit_iff_constantCoeff.mpr (by rw [constantCoeff_qPoch4Fin]; exact isUnit_one)

noncomputable def qPoch4Inv (n : ℕ) : R⟦X⟧ :=
  ((isUnit_qPoch4Fin (R := R) n).unit⁻¹ : Units (R⟦X⟧))

lemma qPoch4Inv_mul_qPoch4Fin (n : ℕ) : qPoch4Inv (R := R) n * qPoch4Fin (R := R) n = 1 :=
  (isUnit_qPoch4Fin (R := R) n).unit.inv_mul

lemma qPoch4Fin_succ (n : ℕ) :
    qPoch4Fin (R := R) (n + 1) = qPoch4Fin (R := R) n * (1 - (X : R⟦X⟧) ^ (4 * (n + 1))) := prod_range_succ _ n

lemma qPoch4Inv_succ_mul (n : ℕ) :
    qPoch4Inv (R := R) (n + 1) * (1 - (X : R⟦X⟧) ^ (4 * (n + 1))) = qPoch4Inv (R := R) n := by
  apply (isUnit_qPoch4Fin (R := R) n).mul_right_cancel
  calc qPoch4Inv (R := R) (n + 1) * (1 - (X : R⟦X⟧) ^ (4 * (n + 1))) * qPoch4Fin (R := R) n
      = qPoch4Inv (R := R) (n + 1) * (qPoch4Fin (R := R) n * (1 - (X : R⟦X⟧) ^ (4 * (n + 1)))) := by ring
    _ = qPoch4Inv (R := R) (n + 1) * qPoch4Fin (R := R) (n + 1) := by rw [← qPoch4Fin_succ]
    _ = 1 := qPoch4Inv_mul_qPoch4Fin (n + 1)
    _ = qPoch4Inv (R := R) n * qPoch4Fin (R := R) n := (qPoch4Inv_mul_qPoch4Fin n).symm

noncomputable def qPochZ (u : R⟦X⟧) : PowerSeries (R⟦X⟧) :=
  PowerSeries.mk fun l => (-1 : R⟦X⟧) ^ l * (X : R⟦X⟧) ^ (l * (l - 1)) * u ^ l * qPoch2Inv l

noncomputable def qPochZInv (u : R⟦X⟧) : PowerSeries (R⟦X⟧) :=
  PowerSeries.mk fun l => u ^ l * qPoch2Inv l

noncomputable def qPochZ4 (u : R⟦X⟧) : PowerSeries (R⟦X⟧) :=
  PowerSeries.mk fun l => (-1 : R⟦X⟧) ^ l * (X : R⟦X⟧) ^ (2 * l * (l - 1)) * u ^ l * qPoch4Inv l

noncomputable def substQ2 (F : PowerSeries (R⟦X⟧)) : PowerSeries (R⟦X⟧) :=
  PowerSeries.mk fun l => (X : R⟦X⟧) ^ (2 * l) * F.coeff l

noncomputable def substQ4 (F : PowerSeries (R⟦X⟧)) : PowerSeries (R⟦X⟧) :=
  PowerSeries.mk fun l => (X : R⟦X⟧) ^ (4 * l) * F.coeff l

noncomputable def scaleZ (t : R⟦X⟧) (F : PowerSeries (R⟦X⟧)) : PowerSeries (R⟦X⟧) :=
  PowerSeries.mk fun l => t ^ l * F.coeff l

lemma coeff_substQ2 (F : PowerSeries (R⟦X⟧)) (l : ℕ) :
    (substQ2 F).coeff l = (X : R⟦X⟧) ^ (2 * l) * F.coeff l := PowerSeries.coeff_mk l _

lemma coeff_substQ4 (F : PowerSeries (R⟦X⟧)) (l : ℕ) :
    (substQ4 F).coeff l = (X : R⟦X⟧) ^ (4 * l) * F.coeff l := PowerSeries.coeff_mk l _

lemma coeff_scaleZ (t : R⟦X⟧) (F : PowerSeries (R⟦X⟧)) (l : ℕ) :
    (scaleZ t F).coeff l = t ^ l * F.coeff l := PowerSeries.coeff_mk l _

lemma substQ2_add (F G : PowerSeries (R⟦X⟧)) : substQ2 (F + G) = substQ2 F + substQ2 G := by
  apply PowerSeries.ext; intro l; simp [coeff_substQ2, mul_add]

lemma substQ2_sub (F G : PowerSeries (R⟦X⟧)) : substQ2 (F - G) = substQ2 F - substQ2 G := by
  apply PowerSeries.ext; intro l; simp [coeff_substQ2, mul_sub]

lemma substQ2_mul (F G : PowerSeries (R⟦X⟧)) : substQ2 (F * G) = substQ2 F * substQ2 G := by
  apply PowerSeries.ext; intro l
  rw [coeff_substQ2, PowerSeries.coeff_mul, PowerSeries.coeff_mul, mul_sum]
  refine sum_congr rfl fun ij hij => ?_
  have h : ij.1 + ij.2 = l := mem_antidiagonal.mp hij
  simp only [coeff_substQ2]
  calc (X : R⟦X⟧) ^ (2 * l) * (F.coeff ij.1 * G.coeff ij.2)
      = (X : R⟦X⟧) ^ (2 * ij.1 + 2 * ij.2) * (F.coeff ij.1 * G.coeff ij.2) := by congr 2; omega
    _ = ((X : R⟦X⟧) ^ (2 * ij.1) * F.coeff ij.1) * ((X : R⟦X⟧) ^ (2 * ij.2) * G.coeff ij.2) := by
        rw [pow_add]; ring

lemma substQ2_C (c : R⟦X⟧) : substQ2 (PowerSeries.C c) = PowerSeries.C c := by
  apply PowerSeries.ext; intro l; cases l <;> simp [coeff_substQ2]

lemma substQ4_mul (F G : PowerSeries (R⟦X⟧)) : substQ4 (F * G) = substQ4 F * substQ4 G := by
  apply PowerSeries.ext; intro l
  rw [coeff_substQ4, PowerSeries.coeff_mul, PowerSeries.coeff_mul, mul_sum]
  refine sum_congr rfl fun ij hij => ?_
  have h : ij.1 + ij.2 = l := mem_antidiagonal.mp hij
  simp only [coeff_substQ4]
  calc (X : R⟦X⟧) ^ (4 * l) * (F.coeff ij.1 * G.coeff ij.2)
      = (X : R⟦X⟧) ^ (4 * ij.1 + 4 * ij.2) * (F.coeff ij.1 * G.coeff ij.2) := by congr 2; omega
    _ = ((X : R⟦X⟧) ^ (4 * ij.1) * F.coeff ij.1) * ((X : R⟦X⟧) ^ (4 * ij.2) * G.coeff ij.2) := by
        rw [pow_add]; ring

lemma scaleZ_mul (t : R⟦X⟧) (F G : PowerSeries (R⟦X⟧)) : scaleZ t (F * G) = scaleZ t F * scaleZ t G := by
  apply PowerSeries.ext; intro l
  rw [coeff_scaleZ, PowerSeries.coeff_mul, PowerSeries.coeff_mul, mul_sum]
  refine sum_congr rfl fun ij hij => ?_
  have h : ij.1 + ij.2 = l := mem_antidiagonal.mp hij
  simp only [coeff_scaleZ, ← h, pow_add]; ring

lemma scaleZ_qPochZ (u t : R⟦X⟧) : scaleZ t (qPochZ u) = qPochZ (u * t) := by
  apply PowerSeries.ext; intro l
  rw [coeff_scaleZ, qPochZ, qPochZ, PowerSeries.coeff_mk, PowerSeries.coeff_mk, mul_pow]; ring

lemma scaleZ_qPochZInv (u t : R⟦X⟧) : scaleZ t (qPochZInv u) = qPochZInv (u * t) := by
  apply PowerSeries.ext; intro l
  rw [coeff_scaleZ, qPochZInv, qPochZInv, PowerSeries.coeff_mk, PowerSeries.coeff_mk, mul_pow]; ring

lemma substQ2_qPochZ (u : R⟦X⟧) : substQ2 (qPochZ u) = qPochZ ((X : R⟦X⟧) ^ 2 * u) := by
  apply PowerSeries.ext; intro l
  rw [coeff_substQ2, qPochZ, qPochZ, PowerSeries.coeff_mk, PowerSeries.coeff_mk, mul_pow, ← pow_mul]; ring

lemma substQ2_qPochZInv (u : R⟦X⟧) : substQ2 (qPochZInv u) = qPochZInv ((X : R⟦X⟧) ^ 2 * u) := by
  apply PowerSeries.ext; intro l
  rw [coeff_substQ2, qPochZInv, qPochZInv, PowerSeries.coeff_mk, PowerSeries.coeff_mk, mul_pow, ← pow_mul]; ring

lemma substQ4_qPochZ4 (u : R⟦X⟧) : substQ4 (qPochZ4 u) = qPochZ4 ((X : R⟦X⟧) ^ 4 * u) := by
  apply PowerSeries.ext; intro l
  rw [coeff_substQ4, qPochZ4, qPochZ4, PowerSeries.coeff_mk, PowerSeries.coeff_mk, mul_pow, ← pow_mul]; ring

lemma qPochZInv_step (u : R⟦X⟧) :
    (1 - PowerSeries.C u * PowerSeries.X) * qPochZInv u = qPochZInv ((X : R⟦X⟧) ^ 2 * u) := by
  apply PowerSeries.ext; intro l
  cases l with
  | zero => simp [qPochZInv, qPoch2Inv, qPoch2Fin]
  | succ l =>
    rw [sub_mul, one_mul, map_sub, mul_assoc, PowerSeries.coeff_C_mul, PowerSeries.coeff_succ_X_mul]
    simp only [qPochZInv, PowerSeries.coeff_mk]
    have hu : IsUnit (1 - (X : R⟦X⟧) ^ (2 * (l + 1))) :=
      PowerSeries.isUnit_iff_constantCoeff.mpr (by
        rw [map_sub, map_one, map_pow, PowerSeries.constantCoeff_X, zero_pow (by omega), sub_zero]
        exact isUnit_one)
    apply hu.mul_right_cancel
    have h1 : (u ^ (l + 1) * qPoch2Inv (l + 1) - u * (u ^ l * qPoch2Inv l)) * (1 - (X : R⟦X⟧) ^ (2 * (l + 1))) =
        (X : R⟦X⟧) ^ (2 * (l + 1)) * u ^ (l + 1) * qPoch2Inv l := by
      calc _ = u ^ (l + 1) * (qPoch2Inv (l + 1) * (1 - (X : R⟦X⟧) ^ (2 * (l + 1)))) -
            u ^ (l + 1) * qPoch2Inv l * (1 - (X : R⟦X⟧) ^ (2 * (l + 1))) := by rw [pow_succ' u l]; ring
        _ = u ^ (l + 1) * qPoch2Inv l - u ^ (l + 1) * qPoch2Inv l * (1 - (X : R⟦X⟧) ^ (2 * (l + 1))) := by
            rw [qPoch2Inv_succ_mul]
        _ = _ := by ring
    have h2 : ((X : R⟦X⟧) ^ 2 * u) ^ (l + 1) * qPoch2Inv (l + 1) * (1 - (X : R⟦X⟧) ^ (2 * (l + 1))) =
        (X : R⟦X⟧) ^ (2 * (l + 1)) * u ^ (l + 1) * qPoch2Inv l := by
      rw [mul_pow, ← pow_mul, mul_assoc, qPoch2Inv_succ_mul]
    rw [h1, h2]

lemma qPochZ_step (u : R⟦X⟧) :
    (1 - PowerSeries.C u * PowerSeries.X) * qPochZ ((X : R⟦X⟧) ^ 2 * u) = qPochZ u := by
  apply PowerSeries.ext; intro l
  cases l with
  | zero => simp [qPochZ, qPoch2Inv, qPoch2Fin]
  | succ l =>
    rw [sub_mul, one_mul, map_sub, mul_assoc, PowerSeries.coeff_C_mul, PowerSeries.coeff_succ_X_mul]
    simp only [qPochZ, PowerSeries.coeff_mk]
    have hu : IsUnit (1 - (X : R⟦X⟧) ^ (2 * (l + 1))) :=
      PowerSeries.isUnit_iff_constantCoeff.mpr (by
        rw [map_sub, map_one, map_pow, PowerSeries.constantCoeff_X, zero_pow (by omega), sub_zero]
        exact isUnit_one)
    apply hu.mul_right_cancel
    have hexp : (l + 1) * (l + 1 - 1) = l * (l - 1) + 2 * l := by
      cases l with | zero => simp | succ m => simp only [Nat.add_sub_cancel]; ring
    have h1 : ((-1 : R⟦X⟧) ^ (l + 1) * (X : R⟦X⟧) ^ ((l + 1) * (l + 1 - 1)) *
        ((X : R⟦X⟧) ^ 2 * u) ^ (l + 1) * qPoch2Inv (l + 1) -
        u * ((-1 : R⟦X⟧) ^ l * (X : R⟦X⟧) ^ (l * (l - 1)) * ((X : R⟦X⟧) ^ 2 * u) ^ l * qPoch2Inv l)) *
        (1 - (X : R⟦X⟧) ^ (2 * (l + 1))) =
        (-1 : R⟦X⟧) ^ (l + 1) * (X : R⟦X⟧) ^ ((l + 1) * (l + 1 - 1)) * u ^ (l + 1) * qPoch2Inv l := by
      rw [mul_pow, ← pow_mul, mul_pow, ← pow_mul, pow_succ (-1 : R⟦X⟧) l, hexp, pow_add]
      calc _ = (-1 : R⟦X⟧) ^ l * (-1) * (X : R⟦X⟧) ^ (l * (l - 1)) * (X : R⟦X⟧) ^ (2 * l) *
            (X : R⟦X⟧) ^ (2 * (l + 1)) * u ^ (l + 1) * (qPoch2Inv (l + 1) * (1 - (X : R⟦X⟧) ^ (2 * (l + 1)))) -
            u ^ (l + 1) * (-1 : R⟦X⟧) ^ l * (X : R⟦X⟧) ^ (l * (l - 1)) * (X : R⟦X⟧) ^ (2 * l) *
            qPoch2Inv l * (1 - (X : R⟦X⟧) ^ (2 * (l + 1))) := by rw [pow_succ' u l]; ring
        _ = (-1 : R⟦X⟧) ^ l * (-1) * (X : R⟦X⟧) ^ (l * (l - 1)) * (X : R⟦X⟧) ^ (2 * l) *
            (X : R⟦X⟧) ^ (2 * (l + 1)) * u ^ (l + 1) * qPoch2Inv l -
            (-1 : R⟦X⟧) ^ l * (X : R⟦X⟧) ^ (l * (l - 1)) * (X : R⟦X⟧) ^ (2 * l) *
            u ^ (l + 1) * qPoch2Inv l * (1 - (X : R⟦X⟧) ^ (2 * (l + 1))) := by rw [qPoch2Inv_succ_mul]; ring
        _ = _ := by ring
    have h2 : (-1 : R⟦X⟧) ^ (l + 1) * (X : R⟦X⟧) ^ ((l + 1) * (l + 1 - 1)) * u ^ (l + 1) *
        qPoch2Inv (l + 1) * (1 - (X : R⟦X⟧) ^ (2 * (l + 1))) =
        (-1 : R⟦X⟧) ^ (l + 1) * (X : R⟦X⟧) ^ ((l + 1) * (l + 1 - 1)) * u ^ (l + 1) * qPoch2Inv l := by
      rw [mul_assoc, qPoch2Inv_succ_mul]
    rw [h1, h2]

lemma qPochZ4_step (u : R⟦X⟧) :
    (1 - PowerSeries.C u * PowerSeries.X) * qPochZ4 ((X : R⟦X⟧) ^ 4 * u) = qPochZ4 u := by
  apply PowerSeries.ext; intro l
  cases l with
  | zero => simp [qPochZ4, qPoch4Inv, qPoch4Fin]
  | succ l =>
    rw [sub_mul, one_mul, map_sub, mul_assoc, PowerSeries.coeff_C_mul, PowerSeries.coeff_succ_X_mul]
    simp only [qPochZ4, PowerSeries.coeff_mk]
    have hu : IsUnit (1 - (X : R⟦X⟧) ^ (4 * (l + 1))) :=
      PowerSeries.isUnit_iff_constantCoeff.mpr (by
        rw [map_sub, map_one, map_pow, PowerSeries.constantCoeff_X, zero_pow (by omega), sub_zero]
        exact isUnit_one)
    apply hu.mul_right_cancel
    have hexp : 2 * (l + 1) * (l + 1 - 1) = 2 * l * (l - 1) + 4 * l := by
      cases l with | zero => simp | succ m => simp only [Nat.add_sub_cancel]; ring
    have h1 : ((-1 : R⟦X⟧) ^ (l + 1) * (X : R⟦X⟧) ^ (2 * (l + 1) * (l + 1 - 1)) *
        ((X : R⟦X⟧) ^ 4 * u) ^ (l + 1) * qPoch4Inv (l + 1) -
        u * ((-1 : R⟦X⟧) ^ l * (X : R⟦X⟧) ^ (2 * l * (l - 1)) * ((X : R⟦X⟧) ^ 4 * u) ^ l * qPoch4Inv l)) *
        (1 - (X : R⟦X⟧) ^ (4 * (l + 1))) =
        (-1 : R⟦X⟧) ^ (l + 1) * (X : R⟦X⟧) ^ (2 * (l + 1) * (l + 1 - 1)) * u ^ (l + 1) * qPoch4Inv l := by
      rw [mul_pow, ← pow_mul, mul_pow, ← pow_mul, pow_succ (-1 : R⟦X⟧) l, hexp, pow_add]
      calc _ = (-1 : R⟦X⟧) ^ l * (-1) * (X : R⟦X⟧) ^ (2 * l * (l - 1)) * (X : R⟦X⟧) ^ (4 * l) *
            (X : R⟦X⟧) ^ (4 * (l + 1)) * u ^ (l + 1) * (qPoch4Inv (l + 1) * (1 - (X : R⟦X⟧) ^ (4 * (l + 1)))) -
            u ^ (l + 1) * (-1 : R⟦X⟧) ^ l * (X : R⟦X⟧) ^ (2 * l * (l - 1)) * (X : R⟦X⟧) ^ (4 * l) *
            qPoch4Inv l * (1 - (X : R⟦X⟧) ^ (4 * (l + 1))) := by rw [pow_succ' u l]; ring
        _ = (-1 : R⟦X⟧) ^ l * (-1) * (X : R⟦X⟧) ^ (2 * l * (l - 1)) * (X : R⟦X⟧) ^ (4 * l) *
            (X : R⟦X⟧) ^ (4 * (l + 1)) * u ^ (l + 1) * qPoch4Inv l -
            (-1 : R⟦X⟧) ^ l * (X : R⟦X⟧) ^ (2 * l * (l - 1)) * (X : R⟦X⟧) ^ (4 * l) *
            u ^ (l + 1) * qPoch4Inv l * (1 - (X : R⟦X⟧) ^ (4 * (l + 1))) := by rw [qPoch4Inv_succ_mul]; ring
        _ = _ := by ring
    have h2 : (-1 : R⟦X⟧) ^ (l + 1) * (X : R⟦X⟧) ^ (2 * (l + 1) * (l + 1 - 1)) * u ^ (l + 1) *
        qPoch4Inv (l + 1) * (1 - (X : R⟦X⟧) ^ (4 * (l + 1))) =
        (-1 : R⟦X⟧) ^ (l + 1) * (X : R⟦X⟧) ^ (2 * (l + 1) * (l + 1 - 1)) * u ^ (l + 1) * qPoch4Inv l := by
      rw [mul_assoc, qPoch4Inv_succ_mul]
    rw [h1, h2]

/-! ### evalAt (evaluating a Z-series at t with constantCoeff t = 0) -/

noncomputable def evalAt (t : R⟦X⟧) (F : PowerSeries (R⟦X⟧)) : R⟦X⟧ :=
  PowerSeries.mk fun n => ∑ k ∈ range (n + 1), (F.coeff k * t ^ k).coeff n

lemma coeff_evalAt_eq_sum {t : R⟦X⟧} (ht : constantCoeff t = 0) (F : PowerSeries (R⟦X⟧))
    {n M : ℕ} (hM : n + 1 ≤ M) :
    (evalAt t F).coeff n = ∑ k ∈ range M, (F.coeff k * t ^ k).coeff n := by
  rw [evalAt, PowerSeries.coeff_mk, ← sum_subset (range_mono hM)]
  intro k _ hk
  have hlt : n < k := by simpa [mem_range] using hk
  exact coeff_mul_pow_eq_zero_of_lt (F.coeff k) ht hlt

lemma evalAt_add (t : R⟦X⟧) (F G : PowerSeries (R⟦X⟧)) :
    evalAt t (F + G) = evalAt t F + evalAt t G := by
  apply PowerSeries.ext; intro n; simp [evalAt, coeff_mk, add_mul, sum_add_distrib]

lemma evalAt_sub (t : R⟦X⟧) (F G : PowerSeries (R⟦X⟧)) :
    evalAt t (F - G) = evalAt t F - evalAt t G := by
  apply PowerSeries.ext; intro n; simp [evalAt, coeff_mk, sub_mul, sum_sub_distrib]

lemma evalAt_C (t u : R⟦X⟧) : evalAt t (PowerSeries.C u) = u := by
  apply PowerSeries.ext; intro n
  rw [evalAt, PowerSeries.coeff_mk, Finset.sum_eq_single 0]
  · simp
  · intro k _ hk; simp [PowerSeries.coeff_C, hk]
  · intro h; simp at h

lemma evalAt_X {t : R⟦X⟧} (ht : constantCoeff t = 0) : evalAt t PowerSeries.X = t := by
  apply PowerSeries.ext; intro n
  cases n with
  | zero =>
    rw [evalAt, PowerSeries.coeff_mk, Finset.sum_range_one]
    simp [PowerSeries.coeff_X, PowerSeries.coeff_zero_eq_constantCoeff, ht]
  | succ n =>
    rw [evalAt, PowerSeries.coeff_mk, Finset.sum_eq_single 1]
    · simp [PowerSeries.coeff_X]
    · intro k _ hk; simp [PowerSeries.coeff_X, hk]
    · intro h; simp [mem_range] at h

lemma evalAt_mul {t : R⟦X⟧} (ht : constantCoeff t = 0) (F G : PowerSeries (R⟦X⟧)) :
    evalAt t (F * G) = evalAt t F * evalAt t G := by
  apply PowerSeries.ext; intro n
  rw [PowerSeries.coeff_mul, coeff_evalAt_eq_sum ht _ (le_refl (n + 1))]
  have hR : ∑ ij ∈ antidiagonal n, (evalAt t F).coeff ij.1 * (evalAt t G).coeff ij.2 =
      ∑ a ∈ range (n + 1), ∑ b ∈ range (n + 1), ((F.coeff a * t ^ a) * (G.coeff b * t ^ b)).coeff n := by
    have h1 : ∀ ij ∈ antidiagonal n, (evalAt t F).coeff ij.1 * (evalAt t G).coeff ij.2 =
        ∑ a ∈ range (n + 1), ∑ b ∈ range (n + 1),
          (F.coeff a * t ^ a).coeff ij.1 * (G.coeff b * t ^ b).coeff ij.2 := by
      intro ij hij
      have hsum := mem_antidiagonal.mp hij
      rw [coeff_evalAt_eq_sum ht F (by omega : ij.1 + 1 ≤ n + 1),
          coeff_evalAt_eq_sum ht G (by omega : ij.2 + 1 ≤ n + 1), sum_mul]
      refine sum_congr rfl fun a _ => ?_; rw [mul_sum]
    rw [sum_congr rfl h1, sum_comm]
    refine sum_congr rfl fun a _ => ?_
    rw [sum_comm]
    refine sum_congr rfl fun b _ => ?_
    rw [PowerSeries.coeff_mul]
  rw [hR]
  have hL : ∑ k ∈ range (n + 1), ((F * G).coeff k * t ^ k).coeff n =
      ∑ k ∈ range (n + 1), ∑ ab ∈ antidiagonal k, ((F.coeff ab.1 * t ^ ab.1) * (G.coeff ab.2 * t ^ ab.2)).coeff n := by
    refine sum_congr rfl fun k _ => ?_
    rw [PowerSeries.coeff_mul k F G, sum_mul, map_sum]
    refine sum_congr rfl fun ab hab => ?_
    have hsum := mem_antidiagonal.mp hab
    rw [← hsum, pow_add]; congr 1; ring
  rw [hL, ← sum_product']
  have hsig : ∑ k ∈ range (n + 1), ∑ ab ∈ antidiagonal k,
      ((F.coeff ab.1 * t ^ ab.1) * (G.coeff ab.2 * t ^ ab.2)).coeff n =
      ∑ p ∈ (range (n + 1)).sigma (fun k => antidiagonal k),
      ((F.coeff p.2.1 * t ^ p.2.1) * (G.coeff p.2.2 * t ^ p.2.2)).coeff n :=
    Finset.sum_sigma' (range (n + 1)) (fun k => antidiagonal k)
      (fun _ ab => ((F.coeff ab.1 * t ^ ab.1) * (G.coeff ab.2 * t ^ ab.2)).coeff n)
  rw [hsig]
  have hbij : ∑ p ∈ (range (n + 1)).sigma (fun k => antidiagonal k),
      ((F.coeff p.2.1 * t ^ p.2.1) * (G.coeff p.2.2 * t ^ p.2.2)).coeff n =
      ∑ ab ∈ ((range (n + 1)).sigma (fun k => antidiagonal k)).image (fun p => p.2),
        ((F.coeff ab.1 * t ^ ab.1) * (G.coeff ab.2 * t ^ ab.2)).coeff n := by
    rw [sum_image]
    intro p1 hp1 p2 hp2 heq
    dsimp only at heq
    rw [mem_coe, mem_sigma, HasAntidiagonal.mem_antidiagonal] at hp1 hp2
    have hk : p1.1 = p2.1 := by rw [← hp1.2, ← hp2.2, heq]
    exact Sigma.ext hk (heq_of_eq heq)
  rw [hbij]
  refine sum_subset ?_ ?_
  · intro ab hab
    rcases mem_image.mp hab with ⟨⟨k, ⟨a, b⟩⟩, hp, rfl⟩
    rw [mem_sigma, mem_range, HasAntidiagonal.mem_antidiagonal] at hp
    rw [mem_product, mem_range, mem_range]; omega
  · intro ab hab hnot
    rw [mem_product, mem_range, mem_range] at hab
    have hgt : n < ab.1 + ab.2 := by
      by_contra hle
      apply hnot
      exact mem_image.mpr ⟨⟨ab.1 + ab.2, ab⟩,
        mem_sigma.mpr ⟨mem_range.mpr (by dsimp only; omega), HasAntidiagonal.mem_antidiagonal.mpr rfl⟩, rfl⟩
    rw [show (F.coeff ab.1 * t ^ ab.1) * (G.coeff ab.2 * t ^ ab.2) =
        (F.coeff ab.1 * G.coeff ab.2) * t ^ (ab.1 + ab.2) by rw [pow_add]; ring]
    exact coeff_mul_pow_eq_zero_of_lt _ ht hgt

lemma evalAt_substQ2 (t : R⟦X⟧) (F : PowerSeries (R⟦X⟧)) :
    evalAt t (substQ2 F) = evalAt ((X : R⟦X⟧) ^ 2 * t) F := by
  apply PowerSeries.ext; intro n
  simp only [evalAt, PowerSeries.coeff_mk, coeff_substQ2]
  refine sum_congr rfl fun k _ => ?_
  rw [mul_pow, ← pow_mul]; congr 1; ring

lemma evalAt_qPochZ {u t : R⟦X⟧} (ht : constantCoeff t = 0) :
    evalAt t (qPochZ u) = qPochQ (u * t) := by
  have hut : constantCoeff (u * t) = 0 := by rw [map_mul, ht, mul_zero]
  have hiter : ∀ M : ℕ, evalAt t (qPochZ u) = pochFin (u * t) M * evalAt t (qPochZ ((X : R⟦X⟧) ^ (2 * M) * u)) := by
    intro M
    induction M with
    | zero => simp [pochFin]
    | succ M ih =>
      have hstep := qPochZ_step ((X : R⟦X⟧) ^ (2 * M) * u)
      have hfac : evalAt t (1 - PowerSeries.C ((X : R⟦X⟧) ^ (2 * M) * u) * PowerSeries.X) =
          1 - (u * t) * (X : R⟦X⟧) ^ (2 * M) := by
        rw [show (1 : PowerSeries (R⟦X⟧)) = PowerSeries.C 1 from rfl,
            evalAt_sub, evalAt_C, evalAt_mul ht, evalAt_C, evalAt_X ht]; ring
      calc evalAt t (qPochZ u)
          = pochFin (u * t) M * evalAt t (qPochZ ((X : R⟦X⟧) ^ (2 * M) * u)) := ih
        _ = pochFin (u * t) M *
              (evalAt t (1 - PowerSeries.C ((X : R⟦X⟧) ^ (2 * M) * u) * PowerSeries.X) *
               evalAt t (qPochZ ((X : R⟦X⟧) ^ 2 * ((X : R⟦X⟧) ^ (2 * M) * u)))) := by
            rw [← evalAt_mul ht, hstep]
        _ = (pochFin (u * t) M * (1 - u * t * (X : R⟦X⟧) ^ (2 * M))) *
              evalAt t (qPochZ ((X : R⟦X⟧) ^ (2 * (M + 1)) * u)) := by
            rw [hfac, show (X : R⟦X⟧) ^ 2 * ((X : R⟦X⟧) ^ (2 * M) * u) = (X : R⟦X⟧) ^ (2 * (M + 1)) * u by
              rw [show 2 * (M + 1) = 2 + 2 * M by omega, pow_add]; ring]
            ring
        _ = pochFin (u * t) (M + 1) * evalAt t (qPochZ ((X : R⟦X⟧) ^ (2 * (M + 1)) * u)) := by
            rw [pochFin_succ]
  apply PowerSeries.ext; intro n
  rw [hiter (n + 1), coeff_qPochQ_eq_fin hut (M := n + 1) (by omega), PowerSeries.coeff_mul]
  have h1 : ∀ k ≤ n, (evalAt t (qPochZ ((X : R⟦X⟧) ^ (2 * (n + 1)) * u))).coeff k = if k = 0 then 1 else 0 := by
    intro k hk
    rw [evalAt, PowerSeries.coeff_mk]
    cases k with
    | zero => simp [qPochZ, qPoch2Inv, qPoch2Fin]
    | succ m =>
      refine sum_eq_zero fun l _ => ?_
      cases l with
      | zero => simp [qPochZ, qPoch2Inv, qPoch2Fin, PowerSeries.coeff_one]
      | succ l =>
        simp only [qPochZ, PowerSeries.coeff_mk]
        rw [show (-1 : R⟦X⟧) ^ (l + 1) * (X : R⟦X⟧) ^ ((l + 1) * (l + 1 - 1)) *
            ((X : R⟦X⟧) ^ (2 * (n + 1)) * u) ^ (l + 1) * qPoch2Inv (l + 1) * t ^ (l + 1) =
            (X : R⟦X⟧) ^ (2 * (n + 1)) * ((-1 : R⟦X⟧) ^ (l + 1) * (X : R⟦X⟧) ^ ((l + 1) * (l + 1 - 1)) *
              (X : R⟦X⟧) ^ (2 * (n + 1) * l) * u ^ (l + 1) * qPoch2Inv (l + 1) * t ^ (l + 1)) by
            rw [mul_pow, ← pow_mul, show 2 * (n + 1) * (l + 1) = 2 * (n + 1) + 2 * (n + 1) * l by ring, pow_add]; ring]
        rw [PowerSeries.coeff_X_pow_mul', if_neg (by omega)]
  have hflt : ∑ ij ∈ antidiagonal n, (pochFin (u * t) (n + 1)).coeff ij.1 *
      (evalAt t (qPochZ ((X : R⟦X⟧) ^ (2 * (n + 1)) * u))).coeff ij.2 =
      (pochFin (u * t) (n + 1)).coeff n := by
    rw [Finset.sum_eq_single (n, 0)]
    · rw [h1 0 (by omega), if_pos rfl, mul_one]
    · intro ij hij hne
      have hsum := mem_antidiagonal.mp hij
      have hjne : ij.2 ≠ 0 := fun h => hne (Prod.ext (by omega) h)
      rw [h1 ij.2 (by omega), if_neg hjne, mul_zero]
    · intro hnot; exact absurd (mem_antidiagonal.mpr (add_zero n)) hnot
  exact hflt

lemma evalAt_qPochZ4 {u t : R⟦X⟧} (ht : constantCoeff t = 0) :
    evalAt t (qPochZ4 u) = qPochQ4 (u * t) := by
  have hut : constantCoeff (u * t) = 0 := by rw [map_mul, ht, mul_zero]
  have hiter : ∀ M : ℕ, evalAt t (qPochZ4 u) = poch4Fin (u * t) M * evalAt t (qPochZ4 ((X : R⟦X⟧) ^ (4 * M) * u)) := by
    intro M
    induction M with
    | zero => simp [poch4Fin]
    | succ M ih =>
      have hstep := qPochZ4_step ((X : R⟦X⟧) ^ (4 * M) * u)
      have hfac : evalAt t (1 - PowerSeries.C ((X : R⟦X⟧) ^ (4 * M) * u) * PowerSeries.X) =
          1 - (u * t) * (X : R⟦X⟧) ^ (4 * M) := by
        rw [show (1 : PowerSeries (R⟦X⟧)) = PowerSeries.C 1 from rfl,
            evalAt_sub, evalAt_C, evalAt_mul ht, evalAt_C, evalAt_X ht]; ring
      have hp4 : poch4Fin (u * t) (M + 1) = poch4Fin (u * t) M * (1 - u * t * (X : R⟦X⟧) ^ (4 * M)) :=
        prod_range_succ _ M
      calc evalAt t (qPochZ4 u)
          = poch4Fin (u * t) M * evalAt t (qPochZ4 ((X : R⟦X⟧) ^ (4 * M) * u)) := ih
        _ = poch4Fin (u * t) M *
              (evalAt t (1 - PowerSeries.C ((X : R⟦X⟧) ^ (4 * M) * u) * PowerSeries.X) *
               evalAt t (qPochZ4 ((X : R⟦X⟧) ^ 4 * ((X : R⟦X⟧) ^ (4 * M) * u)))) := by
            rw [← evalAt_mul ht, hstep]
        _ = (poch4Fin (u * t) M * (1 - u * t * (X : R⟦X⟧) ^ (4 * M))) *
              evalAt t (qPochZ4 ((X : R⟦X⟧) ^ (4 * (M + 1)) * u)) := by
            rw [hfac, show (X : R⟦X⟧) ^ 4 * ((X : R⟦X⟧) ^ (4 * M) * u) = (X : R⟦X⟧) ^ (4 * (M + 1)) * u by
              rw [show 4 * (M + 1) = 4 + 4 * M by omega, pow_add]; ring]
            ring
        _ = poch4Fin (u * t) (M + 1) * evalAt t (qPochZ4 ((X : R⟦X⟧) ^ (4 * (M + 1)) * u)) := by
            rw [hp4]
  apply PowerSeries.ext; intro n
  rw [hiter (n + 1), coeff_qPochQ4_eq_fin hut (M := n + 1) (by omega), PowerSeries.coeff_mul]
  have h1 : ∀ k ≤ n, (evalAt t (qPochZ4 ((X : R⟦X⟧) ^ (4 * (n + 1)) * u))).coeff k = if k = 0 then 1 else 0 := by
    intro k hk
    rw [evalAt, PowerSeries.coeff_mk]
    cases k with
    | zero => simp [qPochZ4, qPoch4Inv, qPoch4Fin]
    | succ m =>
      refine sum_eq_zero fun l _ => ?_
      cases l with
      | zero => simp [qPochZ4, qPoch4Inv, qPoch4Fin, PowerSeries.coeff_one]
      | succ l =>
        simp only [qPochZ4, PowerSeries.coeff_mk]
        rw [show (-1 : R⟦X⟧) ^ (l + 1) * (X : R⟦X⟧) ^ (2 * (l + 1) * (l + 1 - 1)) *
            ((X : R⟦X⟧) ^ (4 * (n + 1)) * u) ^ (l + 1) * qPoch4Inv (l + 1) * t ^ (l + 1) =
            (X : R⟦X⟧) ^ (4 * (n + 1)) * ((-1 : R⟦X⟧) ^ (l + 1) * (X : R⟦X⟧) ^ (2 * (l + 1) * (l + 1 - 1)) *
              (X : R⟦X⟧) ^ (4 * (n + 1) * l) * u ^ (l + 1) * qPoch4Inv (l + 1) * t ^ (l + 1)) by
            rw [mul_pow, ← pow_mul, show 4 * (n + 1) * (l + 1) = 4 * (n + 1) + 4 * (n + 1) * l by ring, pow_add]; ring]
        rw [PowerSeries.coeff_X_pow_mul', if_neg (by omega)]
  rw [Finset.sum_eq_single (n, 0)]
  · rw [h1 0 (by omega), if_pos rfl, mul_one]
  · intro ij hij hne
    have hsum := mem_antidiagonal.mp hij
    have hjne : ij.2 ≠ 0 := fun h => hne (Prod.ext (by omega) h)
    rw [h1 ij.2 (by omega), if_neg hjne, mul_zero]
  · intro hnot; exact absurd (mem_antidiagonal.mpr (add_zero n)) hnot

/-! ### evalTheta and evalTheta (Phi a b c t) = qPochQ c * qPochQ t * 2phi1 -/

noncomputable def evalTheta (F : PowerSeries (R⟦X⟧)) : R⟦X⟧ :=
  PowerSeries.mk fun n =>
    ∑ l ∈ range (n + 2), (-1 : R) ^ l * ((X : R⟦X⟧) ^ (l * (l - 1)) * F.coeff l).coeff n

lemma coeff_evalTheta_eq_sum (F : PowerSeries (R⟦X⟧)) {n M : ℕ} (hM : n + 2 ≤ M) :
    (evalTheta F).coeff n =
      ∑ l ∈ range M, (-1 : R) ^ l * ((X : R⟦X⟧) ^ (l * (l - 1)) * F.coeff l).coeff n := by
  rw [evalTheta, PowerSeries.coeff_mk, ← sum_subset (range_mono hM)]
  intro l _ hl
  have hln : n + 2 ≤ l := by simpa [mem_range] using hl
  have hlt : n < l * (l - 1) := by
    obtain ⟨m, rfl⟩ : ∃ m, l = m + 2 := ⟨l - 2, by omega⟩
    rw [show m + 2 - 1 = m + 1 by omega]; nlinarith
  rw [PowerSeries.coeff_X_pow_mul', if_neg (by omega), mul_zero]

lemma evalTheta_add (F G : PowerSeries (R⟦X⟧)) : evalTheta (F + G) = evalTheta F + evalTheta G := by
  apply PowerSeries.ext; intro n; simp [evalTheta, coeff_mk, mul_add, sum_add_distrib]

lemma evalTheta_sub (F G : PowerSeries (R⟦X⟧)) : evalTheta (F - G) = evalTheta F - evalTheta G := by
  apply PowerSeries.ext; intro n; simp [evalTheta, coeff_mk, mul_sub, sum_sub_distrib]

lemma evalTheta_C_mul (c : R⟦X⟧) (F : PowerSeries (R⟦X⟧)) :
    evalTheta (PowerSeries.C c * F) = c * evalTheta F := by
  apply PowerSeries.ext; intro n
  rw [PowerSeries.coeff_mul, coeff_evalTheta_eq_sum _ (le_refl (n + 2))]
  have hswap :
      ∑ ij ∈ antidiagonal n, c.coeff ij.1 * (evalTheta F).coeff ij.2 =
      ∑ ij ∈ antidiagonal n, ∑ l ∈ range (n + 2),
        (-1 : R) ^ l * (c.coeff ij.1 * ((X : R⟦X⟧) ^ (l * (l - 1)) * F.coeff l).coeff ij.2) := by
    refine sum_congr rfl fun ij hij => ?_
    have hj : ij.2 + 2 ≤ n + 2 := by have := mem_antidiagonal.mp hij; omega
    rw [coeff_evalTheta_eq_sum F hj, mul_sum]
    refine sum_congr rfl fun l _ => by ring
  rw [hswap, sum_comm]
  refine sum_congr rfl fun l _ => ?_
  rw [PowerSeries.coeff_C_mul, show (X : R⟦X⟧) ^ (l * (l - 1)) * (c * F.coeff l) =
      c * ((X : R⟦X⟧) ^ (l * (l - 1)) * F.coeff l) by ring,
    PowerSeries.coeff_mul, mul_sum]

lemma evalTheta_substQ2_add_X_mul (F : PowerSeries (R⟦X⟧)) :
    evalTheta (substQ2 F + PowerSeries.X * F) = 0 := by
  apply PowerSeries.ext; intro n
  rw [evalTheta_add, map_add, coeff_evalTheta_eq_sum _ (le_refl (n + 2)),
      coeff_evalTheta_eq_sum _ (by omega : n + 2 ≤ n + 3), map_zero, sum_range_succ' _ (n + 2)]
  have hzero : (PowerSeries.X * F).coeff 0 = 0 := by simp [PowerSeries.coeff_mul]
  rw [hzero, mul_zero, map_zero, mul_zero, add_zero]
  have hshift :
      ∑ k ∈ range (n + 2), (-1 : R) ^ (k + 1) *
          ((X : R⟦X⟧) ^ ((k + 1) * (k + 1 - 1)) * (PowerSeries.X * F).coeff (k + 1)).coeff n =
      - ∑ k ∈ range (n + 2), (-1 : R) ^ k *
          ((X : R⟦X⟧) ^ (k * (k - 1)) * (substQ2 F).coeff k).coeff n := by
    rw [← sum_neg_distrib]
    refine sum_congr rfl fun k _ => ?_
    have hexp : (k + 1) * k = k * (k - 1) + 2 * k := by
      cases k with | zero => simp | succ m => rw [Nat.add_sub_cancel]; ring
    rw [Nat.add_sub_cancel, hexp, pow_add (X : R⟦X⟧), PowerSeries.coeff_succ_X_mul,
        coeff_substQ2, pow_succ (-1 : R)]
    have halg : (X : R⟦X⟧) ^ (k * (k - 1)) * (X : R⟦X⟧) ^ (2 * k) * F.coeff k =
        (X : R⟦X⟧) ^ (k * (k - 1)) * ((X : R⟦X⟧) ^ (2 * k) * F.coeff k) := by ring
    rw [halg]; ring
  rw [hshift, add_neg_cancel]

lemma evalTheta_scaleZ_mul_qPochZInv {c t : R⟦X⟧} (hc : constantCoeff c = 0)
    (ht : constantCoeff t = 0) (K : PowerSeries (R⟦X⟧)) :
    evalTheta (scaleZ t K * qPochZInv c) =
      qPochQ c * evalAt t (PowerSeries.mk fun m => (-1 : R⟦X⟧) ^ m * (X : R⟦X⟧) ^ (m * (m - 1)) *
        pochFinInv hc m * K.coeff m) := by
  apply PowerSeries.ext; intro n
  rw [coeff_evalTheta_eq_sum _ (M := 2 * (n + 2)) (by omega)]
  have hL1 : ∑ l ∈ range (2 * (n + 2)),
      (-1 : R) ^ l * ((X : R⟦X⟧) ^ (l * (l - 1)) * (scaleZ t K * qPochZInv c).coeff l).coeff n =
      ∑ l ∈ range (2 * (n + 2)), ∑ mr ∈ antidiagonal l,
        ((-1 : R⟦X⟧) ^ mr.1 * (X : R⟦X⟧) ^ (mr.1 * (mr.1 - 1)) * K.coeff mr.1 * t ^ mr.1 *
          ((-1 : R⟦X⟧) ^ mr.2 * (X : R⟦X⟧) ^ (mr.2 * (mr.2 - 1)) * ((X : R⟦X⟧) ^ (2 * mr.1) * c) ^ mr.2 *
            qPoch2Inv mr.2)).coeff n := by
    refine sum_congr rfl fun l _ => ?_
    rw [PowerSeries.coeff_mul l (scaleZ t K) (qPochZInv c), mul_sum, map_sum, mul_sum]
    refine sum_congr rfl fun mr hmr => ?_
    have hsum : mr.1 + mr.2 = l := mem_antidiagonal.mp hmr
    have hexp : (mr.1 + mr.2) * (mr.1 + mr.2 - 1) = mr.1 * (mr.1 - 1) + mr.2 * (mr.2 - 1) + 2 * mr.1 * mr.2 := by
      cases mr.1 with
      | zero => simp
      | succ a =>
        cases mr.2 with
        | zero => simp
        | succ b =>
          rw [show a + 1 + (b + 1) - 1 = a + b + 1 by omega,
              show a + 1 - 1 = a by omega, show b + 1 - 1 = b by omega]
          ring
    rw [coeff_scaleZ, qPochZInv, PowerSeries.coeff_mk, ← hsum, ← PowerSeries.coeff_C_mul]
    congr 1
    rw [show C ((-1 : R) ^ (mr.1 + mr.2)) = (-1 : R⟦X⟧) ^ (mr.1 + mr.2) by simp,
        pow_add (-1 : R⟦X⟧), hexp, pow_add, pow_add, mul_pow, ← pow_mul]
    ring
  rw [hL1]
  have hsig : ∑ l ∈ range (2 * (n + 2)), ∑ mr ∈ antidiagonal l,
      ((-1 : R⟦X⟧) ^ mr.1 * (X : R⟦X⟧) ^ (mr.1 * (mr.1 - 1)) * K.coeff mr.1 * t ^ mr.1 *
        ((-1 : R⟦X⟧) ^ mr.2 * (X : R⟦X⟧) ^ (mr.2 * (mr.2 - 1)) * ((X : R⟦X⟧) ^ (2 * mr.1) * c) ^ mr.2 *
          qPoch2Inv mr.2)).coeff n =
      ∑ p ∈ (range (2 * (n + 2))).sigma (fun l => antidiagonal l),
      ((-1 : R⟦X⟧) ^ p.2.1 * (X : R⟦X⟧) ^ (p.2.1 * (p.2.1 - 1)) * K.coeff p.2.1 * t ^ p.2.1 *
        ((-1 : R⟦X⟧) ^ p.2.2 * (X : R⟦X⟧) ^ (p.2.2 * (p.2.2 - 1)) * ((X : R⟦X⟧) ^ (2 * p.2.1) * c) ^ p.2.2 *
          qPoch2Inv p.2.2)).coeff n :=
    Finset.sum_sigma' (range (2 * (n + 2))) (fun l => antidiagonal l)
      (fun _ mr => ((-1 : R⟦X⟧) ^ mr.1 * (X : R⟦X⟧) ^ (mr.1 * (mr.1 - 1)) * K.coeff mr.1 * t ^ mr.1 *
        ((-1 : R⟦X⟧) ^ mr.2 * (X : R⟦X⟧) ^ (mr.2 * (mr.2 - 1)) * ((X : R⟦X⟧) ^ (2 * mr.1) * c) ^ mr.2 *
          qPoch2Inv mr.2)).coeff n)
  rw [hsig]
  have hbij : ∑ p ∈ (range (2 * (n + 2))).sigma (fun l => antidiagonal l),
      ((-1 : R⟦X⟧) ^ p.2.1 * (X : R⟦X⟧) ^ (p.2.1 * (p.2.1 - 1)) * K.coeff p.2.1 * t ^ p.2.1 *
        ((-1 : R⟦X⟧) ^ p.2.2 * (X : R⟦X⟧) ^ (p.2.2 * (p.2.2 - 1)) * ((X : R⟦X⟧) ^ (2 * p.2.1) * c) ^ p.2.2 *
          qPoch2Inv p.2.2)).coeff n =
      ∑ mr ∈ (range (n + 1)) ×ˢ (range (n + 1)),
        ((-1 : R⟦X⟧) ^ mr.1 * (X : R⟦X⟧) ^ (mr.1 * (mr.1 - 1)) * K.coeff mr.1 * t ^ mr.1 *
          ((-1 : R⟦X⟧) ^ mr.2 * (X : R⟦X⟧) ^ (mr.2 * (mr.2 - 1)) * ((X : R⟦X⟧) ^ (2 * mr.1) * c) ^ mr.2 *
            qPoch2Inv mr.2)).coeff n := by
    have himg : ∑ p ∈ (range (2 * (n + 2))).sigma (fun l => antidiagonal l),
        ((-1 : R⟦X⟧) ^ p.2.1 * (X : R⟦X⟧) ^ (p.2.1 * (p.2.1 - 1)) * K.coeff p.2.1 * t ^ p.2.1 *
          ((-1 : R⟦X⟧) ^ p.2.2 * (X : R⟦X⟧) ^ (p.2.2 * (p.2.2 - 1)) * ((X : R⟦X⟧) ^ (2 * p.2.1) * c) ^ p.2.2 *
            qPoch2Inv p.2.2)).coeff n =
        ∑ mr ∈ ((range (2 * (n + 2))).sigma (fun l => antidiagonal l)).image (fun p => p.2),
          ((-1 : R⟦X⟧) ^ mr.1 * (X : R⟦X⟧) ^ (mr.1 * (mr.1 - 1)) * K.coeff mr.1 * t ^ mr.1 *
            ((-1 : R⟦X⟧) ^ mr.2 * (X : R⟦X⟧) ^ (mr.2 * (mr.2 - 1)) * ((X : R⟦X⟧) ^ (2 * mr.1) * c) ^ mr.2 *
              qPoch2Inv mr.2)).coeff n := by
      rw [sum_image]
      intro p1 hp1 p2 hp2 heq
      dsimp only at heq
      rw [mem_coe, mem_sigma, HasAntidiagonal.mem_antidiagonal] at hp1 hp2
      exact Sigma.ext (by rw [← hp1.2, ← hp2.2, heq]) (heq_of_eq heq)
    rw [himg]; symm
    refine sum_subset ?_ ?_
    · intro mr hmr
      rw [mem_product, mem_range, mem_range] at hmr
      exact mem_image.mpr ⟨⟨mr.1 + mr.2, mr⟩,
        mem_sigma.mpr ⟨mem_range.mpr (by dsimp only; omega), HasAntidiagonal.mem_antidiagonal.mpr rfl⟩, rfl⟩
    · intro mr _ hnot
      rw [mem_product, mem_range, mem_range] at hnot
      by_cases hm : n < mr.1
      · rw [show (-1 : R⟦X⟧) ^ mr.1 * (X : R⟦X⟧) ^ (mr.1 * (mr.1 - 1)) * K.coeff mr.1 * t ^ mr.1 *
            ((-1 : R⟦X⟧) ^ mr.2 * (X : R⟦X⟧) ^ (mr.2 * (mr.2 - 1)) * ((X : R⟦X⟧) ^ (2 * mr.1) * c) ^ mr.2 *
              qPoch2Inv mr.2) =
            ((-1 : R⟦X⟧) ^ mr.1 * (X : R⟦X⟧) ^ (mr.1 * (mr.1 - 1)) * K.coeff mr.1 *
              ((-1 : R⟦X⟧) ^ mr.2 * (X : R⟦X⟧) ^ (mr.2 * (mr.2 - 1)) * ((X : R⟦X⟧) ^ (2 * mr.1) * c) ^ mr.2 *
                qPoch2Inv mr.2)) * t ^ mr.1 by ring]
        exact coeff_mul_pow_eq_zero_of_lt _ ht hm
      · have hr : n < mr.2 := by omega
        rw [show (-1 : R⟦X⟧) ^ mr.1 * (X : R⟦X⟧) ^ (mr.1 * (mr.1 - 1)) * K.coeff mr.1 * t ^ mr.1 *
            ((-1 : R⟦X⟧) ^ mr.2 * (X : R⟦X⟧) ^ (mr.2 * (mr.2 - 1)) * ((X : R⟦X⟧) ^ (2 * mr.1) * c) ^ mr.2 *
              qPoch2Inv mr.2) =
            ((-1 : R⟦X⟧) ^ mr.1 * (X : R⟦X⟧) ^ (mr.1 * (mr.1 - 1)) * K.coeff mr.1 * t ^ mr.1 *
              ((-1 : R⟦X⟧) ^ mr.2 * (X : R⟦X⟧) ^ (mr.2 * (mr.2 - 1)) * ((X : R⟦X⟧) ^ (2 * mr.1)) ^ mr.2 *
                qPoch2Inv mr.2)) * c ^ mr.2 by rw [mul_pow]; ring]
        exact coeff_mul_pow_eq_zero_of_lt _ hc hr
  rw [hbij, sum_product]
  have hRHS : (qPochQ c * evalAt t (PowerSeries.mk fun m =>
      (-1 : R⟦X⟧) ^ m * (X : R⟦X⟧) ^ (m * (m - 1)) * pochFinInv hc m * K.coeff m)).coeff n =
      ∑ m ∈ range (n + 1),
        ((-1 : R⟦X⟧) ^ m * (X : R⟦X⟧) ^ (m * (m - 1)) * K.coeff m * t ^ m * qPochQ ((X : R⟦X⟧) ^ (2 * m) * c)).coeff n := by
    rw [PowerSeries.coeff_mul]
    have h1 : ∀ ab ∈ antidiagonal n,
        (qPochQ c).coeff ab.1 * (evalAt t (PowerSeries.mk fun m =>
          (-1 : R⟦X⟧) ^ m * (X : R⟦X⟧) ^ (m * (m - 1)) * pochFinInv hc m * K.coeff m)).coeff ab.2 =
        ∑ m ∈ range (n + 1),
          (qPochQ c).coeff ab.1 * ((-1 : R⟦X⟧) ^ m * (X : R⟦X⟧) ^ (m * (m - 1)) * pochFinInv hc m * K.coeff m * t ^ m).coeff ab.2 := by
      intro ab hab
      have hsum := mem_antidiagonal.mp hab
      rw [coeff_evalAt_eq_sum ht _ (by omega : ab.2 + 1 ≤ n + 1), mul_sum]
      refine sum_congr rfl fun m _ => ?_; rw [PowerSeries.coeff_mk]
    rw [sum_congr rfl h1, sum_comm]
    refine sum_congr rfl fun m _ => ?_
    rw [← PowerSeries.coeff_mul, qPochQ_shift_eq hc m]
    congr 1; ring
  rw [hRHS]
  refine sum_congr rfl fun m _ => ?_
  have hcm : constantCoeff ((X : R⟦X⟧) ^ (2 * m) * c) = 0 := by rw [map_mul, hc, mul_zero]
  have hev := evalAt_qPochZ (u := (1 : R⟦X⟧)) hcm
  rw [one_mul] at hev
  rw [← hev, PowerSeries.coeff_mul]
  have h2 : ∀ ab ∈ antidiagonal n,
      ((-1 : R⟦X⟧) ^ m * (X : R⟦X⟧) ^ (m * (m - 1)) * K.coeff m * t ^ m).coeff ab.1 *
        (evalAt ((X : R⟦X⟧) ^ (2 * m) * c) (qPochZ 1)).coeff ab.2 =
      ∑ r ∈ range (n + 1),
        ((-1 : R⟦X⟧) ^ m * (X : R⟦X⟧) ^ (m * (m - 1)) * K.coeff m * t ^ m).coeff ab.1 *
        ((-1 : R⟦X⟧) ^ r * (X : R⟦X⟧) ^ (r * (r - 1)) * ((X : R⟦X⟧) ^ (2 * m) * c) ^ r * qPoch2Inv r).coeff ab.2 := by
    intro ab hab
    have hsum := mem_antidiagonal.mp hab
    rw [coeff_evalAt_eq_sum hcm _ (by omega : ab.2 + 1 ≤ n + 1), mul_sum]
    refine sum_congr rfl fun r _ => ?_
    simp only [qPochZ, PowerSeries.coeff_mk, one_pow, mul_one]
    congr 1; ring
  rw [sum_congr rfl h2, sum_comm]
  refine sum_congr rfl fun r _ => ?_
  rw [PowerSeries.coeff_mul]

noncomputable def twoPhi1T (a b : R⟦X⟧) {c : R⟦X⟧} (hc : constantCoeff c = 0) : PowerSeries (R⟦X⟧) :=
  PowerSeries.mk fun k => pochFin a k * pochFin b k * pochFinInv hc k * qPoch2Inv k

noncomputable def PhiSeries (a b c t : R⟦X⟧) : PowerSeries (R⟦X⟧) :=
  qPochZ (a * b * t) * qPochZ (c * t) * qPochZInv (a * t) * qPochZInv (b * t) * qPochZInv c

lemma evalTheta_Phi (a b : R⟦X⟧) {c t : R⟦X⟧} (hc : constantCoeff c = 0) (ht : constantCoeff t = 0) :
    evalTheta (PhiSeries a b c t) = qPochQ c * qPochQ t * evalAt t (twoPhi1T a b hc) := by
  let K : PowerSeries (R⟦X⟧) := qPochZ (a * b) * qPochZ c * qPochZInv a * qPochZInv b
  have hPhi : PhiSeries a b c t = scaleZ t K * qPochZInv c := by
    dsimp only [PhiSeries, K]
    simp only [scaleZ_mul, scaleZ_qPochZ, scaleZ_qPochZInv]
  rw [hPhi, evalTheta_scaleZ_mul_qPochZInv hc ht K]
  let E : PowerSeries (R⟦X⟧) := PowerSeries.mk fun m =>
    (-1 : R⟦X⟧) ^ m * (X : R⟦X⟧) ^ (m * (m - 1)) * pochFinInv hc m * K.coeff m
  let S : PowerSeries (R⟦X⟧) := twoPhi1T a b hc
  let Rser : PowerSeries (R⟦X⟧) := qPochZ 1 * S
  -- Step 1: K shift equation
  have hK_eq : (1 - PowerSeries.C a * PowerSeries.X) * (1 - PowerSeries.C b * PowerSeries.X) * K =
      (1 - PowerSeries.C (a * b) * PowerSeries.X) * (1 - PowerSeries.C c * PowerSeries.X) * substQ2 K := by
    dsimp only [K]
    simp only [substQ2_mul, substQ2_qPochZ, substQ2_qPochZInv]
    have h1 := qPochZ_step (a * b)
    have h2 := qPochZ_step c
    have h3 := qPochZInv_step a
    have h4 := qPochZInv_step b
    calc _ = ((1 - PowerSeries.C (a * b) * PowerSeries.X) * qPochZ ((X : R⟦X⟧) ^ 2 * (a * b))) *
             ((1 - PowerSeries.C c * PowerSeries.X) * qPochZ ((X : R⟦X⟧) ^ 2 * c)) *
             ((1 - PowerSeries.C a * PowerSeries.X) * qPochZInv a) *
             ((1 - PowerSeries.C b * PowerSeries.X) * qPochZInv b) := by rw [h1, h2]; ring
      _ = _ := by rw [h3, h4]; ring
  -- Step 2: E recurrence from hK_eq
  have hE_rec : ∀ m : ℕ, 1 ≤ m →
      (1 - (X : R⟦X⟧) ^ (2 * m)) * (1 - c * (X : R⟦X⟧) ^ (2 * (m - 1))) * E.coeff m =
      -(X : R⟦X⟧) ^ (2 * (m - 1)) * (a + b - (a * b + c) * (X : R⟦X⟧) ^ (2 * (m - 1))) * E.coeff (m - 1) -
      (if 2 ≤ m then a * b * (X : R⟦X⟧) ^ (4 * m - 6) * E.coeff (m - 2) else 0) := by
    intro m hm
    have hk := congrArg (PowerSeries.coeff m) hK_eq
    have hlhs : (1 - PowerSeries.C a * PowerSeries.X) * (1 - PowerSeries.C b * PowerSeries.X) * K =
        K - PowerSeries.C (a + b) * (PowerSeries.X ^ 1 * K) +
        PowerSeries.C (a * b) * (PowerSeries.X ^ 2 * K) := by
      simp only [map_add, map_mul]; ring
    have hrhs : (1 - PowerSeries.C (a * b) * PowerSeries.X) * (1 - PowerSeries.C c * PowerSeries.X) * substQ2 K =
        substQ2 K - PowerSeries.C (a * b + c) * (PowerSeries.X ^ 1 * substQ2 K) +
        PowerSeries.C (a * b * c) * (PowerSeries.X ^ 2 * substQ2 K) := by
      simp only [map_add, map_mul]; ring
    rw [hlhs, hrhs] at hk
    simp only [LinearMap.map_add, LinearMap.map_sub, PowerSeries.coeff_C_mul, PowerSeries.coeff_X_pow_mul',
      coeff_substQ2, hm, ↓reduceIte] at hk
    have hK_m : (1 - (X : R⟦X⟧) ^ (2 * m)) * K.coeff m =
        (a + b - (a * b + c) * (X : R⟦X⟧) ^ (2 * (m - 1))) * K.coeff (m - 1) -
        (if 2 ≤ m then a * b * (1 - c * (X : R⟦X⟧) ^ (2 * (m - 2))) * K.coeff (m - 2) else 0) := by
      split_ifs at hk ⊢ <;> linear_combination hk
    have hmul := congrArg (fun z => (-1 : R⟦X⟧) ^ m * (X : R⟦X⟧) ^ (m * (m - 1)) * pochFinInv hc (m - 1) * z) hK_m
    have hEm : (1 - c * (X : R⟦X⟧) ^ (2 * (m - 1))) * E.coeff m =
        (-1 : R⟦X⟧) ^ m * (X : R⟦X⟧) ^ (m * (m - 1)) * pochFinInv hc (m - 1) * K.coeff m := by
      simp only [E, PowerSeries.coeff_mk]
      have hstep : pochFinInv hc m * (1 - c * (X : R⟦X⟧) ^ (2 * (m - 1))) = pochFinInv hc (m - 1) := by
        obtain ⟨k, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
        simpa using pochFinInv_succ_mul hc k
      calc _ = (-1 : R⟦X⟧) ^ m * (X : R⟦X⟧) ^ (m * (m - 1)) *
            (pochFinInv hc m * (1 - c * (X : R⟦X⟧) ^ (2 * (m - 1)))) * K.coeff m := by ring
        _ = _ := by rw [hstep]
    have hs1 : (-1 : R⟦X⟧) ^ m = -((-1 : R⟦X⟧) ^ (m - 1)) := by
      obtain ⟨k, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
      rw [pow_succ]; simp
    have hd1 : m * (m - 1) = (m - 1) * (m - 1 - 1) + 2 * (m - 1) := by
      obtain ⟨k, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
      cases k with | zero => simp | succ k => rw [show k + 1 + 1 - 1 = k + 1 by omega, show k + 1 - 1 = k by omega]; ring
    have hL : (1 - (X : R⟦X⟧) ^ (2 * m)) * (1 - c * (X : R⟦X⟧) ^ (2 * (m - 1))) * E.coeff m =
        (-1 : R⟦X⟧) ^ m * (X : R⟦X⟧) ^ (m * (m - 1)) * pochFinInv hc (m - 1) * ((1 - (X : R⟦X⟧) ^ (2 * m)) * K.coeff m) := by
      rw [mul_assoc, hEm]; ring
    rw [hL, hmul]
    have hT1 : (-1 : R⟦X⟧) ^ m * (X : R⟦X⟧) ^ (m * (m - 1)) * pochFinInv hc (m - 1) *
        ((a + b - (a * b + c) * (X : R⟦X⟧) ^ (2 * (m - 1))) * K.coeff (m - 1)) =
        -(X : R⟦X⟧) ^ (2 * (m - 1)) * (a + b - (a * b + c) * (X : R⟦X⟧) ^ (2 * (m - 1))) * E.coeff (m - 1) := by
      simp only [E, PowerSeries.coeff_mk]
      rw [hs1, hd1, pow_add]; ring
    rw [mul_sub, hT1]
    congr 1
    split_ifs with hm2
    · obtain ⟨k, rfl⟩ : ∃ k, m = k + 2 := ⟨m - 2, by omega⟩
      simp only [E, PowerSeries.coeff_mk, show k + 2 - 1 = k + 1 by omega, show k + 2 - 2 = k by omega]
      have hs2 : (-1 : R⟦X⟧) ^ (k + 2) = (-1 : R⟦X⟧) ^ k := by rw [pow_succ, pow_succ]; ring
      have hd2 : (k + 2) * (k + 1) = k * (k - 1) + (4 * (k + 2) - 6) := by
        cases k with
        | zero => simp
        | succ j => rw [show j + 1 - 1 = j by omega, show 4 * (j + 1 + 2) - 6 = 4 * j + 6 by omega]; ring
      have hp2 : pochFinInv hc (k + 1) * (1 - c * (X : R⟦X⟧) ^ (2 * k)) = pochFinInv hc k :=
        pochFinInv_succ_mul hc k
      rw [hs2, hd2, pow_add]
      calc _ = a * b * (X : R⟦X⟧) ^ (4 * (k + 2) - 6) *
            ((-1 : R⟦X⟧) ^ k * (X : R⟦X⟧) ^ (k * (k - 1)) *
              (pochFinInv hc (k + 1) * (1 - c * (X : R⟦X⟧) ^ (2 * k))) * K.coeff k) := by ring
        _ = _ := by rw [hp2]
    · simp
  -- Step 3: Rser = qPochZ 1 * S satisfies the EXACT SAME recurrence!
  have hS_eq : PowerSeries.C ((X : R⟦X⟧) ^ 2) * (S - substQ2 S) -
      PowerSeries.C c * (substQ2 S - substQ2 (substQ2 S)) =
      PowerSeries.C ((X : R⟦X⟧) ^ 2) * PowerSeries.X *
        (S - PowerSeries.C (a + b) * substQ2 S + PowerSeries.C (a * b) * substQ2 (substQ2 S)) := by
    apply PowerSeries.ext; intro m
    cases m with
    | zero =>
      simp only [LinearMap.map_sub, PowerSeries.coeff_C_mul, coeff_substQ2,
        mul_zero, pow_zero, one_mul, sub_self]
      have hX0 : (PowerSeries.X * (S - PowerSeries.C (a + b) * substQ2 S +
          PowerSeries.C (a * b) * substQ2 (substQ2 S))).coeff 0 = 0 := by simp [PowerSeries.coeff_mul]
      rw [mul_assoc, PowerSeries.coeff_C_mul, hX0, mul_zero]
    | succ k =>
      simp only [LinearMap.map_sub, LinearMap.map_add, mul_assoc, PowerSeries.coeff_C_mul,
        PowerSeries.coeff_succ_X_mul, coeff_substQ2]
      simp only [S, twoPhi1T, PowerSeries.coeff_mk]
      have h1 : (X : R⟦X⟧) ^ 2 * (pochFin a (k + 1) * pochFin b (k + 1) * pochFinInv hc (k + 1) * qPoch2Inv (k + 1) -
          (X : R⟦X⟧) ^ (2 * (k + 1)) * (pochFin a (k + 1) * pochFin b (k + 1) * pochFinInv hc (k + 1) * qPoch2Inv (k + 1))) -
          c * ((X : R⟦X⟧) ^ (2 * (k + 1)) * (pochFin a (k + 1) * pochFin b (k + 1) * pochFinInv hc (k + 1) * qPoch2Inv (k + 1)) -
          (X : R⟦X⟧) ^ (2 * (k + 1)) * ((X : R⟦X⟧) ^ (2 * (k + 1)) * (pochFin a (k + 1) * pochFin b (k + 1) * pochFinInv hc (k + 1) * qPoch2Inv (k + 1)))) =
          (X : R⟦X⟧) ^ 2 * (pochFin a (k + 1) * pochFin b (k + 1) *
            (pochFinInv hc (k + 1) * (1 - c * (X : R⟦X⟧) ^ (2 * k))) *
            (qPoch2Inv (k + 1) * (1 - (X : R⟦X⟧) ^ (2 * (k + 1))))) := by
        rw [show 2 * (k + 1) = 2 + 2 * k by omega, pow_add]; ring
      rw [h1, pochFinInv_succ_mul hc k, qPoch2Inv_succ_mul k, pochFin_succ a k, pochFin_succ b k]
      ring
  have hR_eq : PowerSeries.C ((X : R⟦X⟧) ^ 2) * (Rser - substQ2 Rser) -
      PowerSeries.C c * (substQ2 Rser - (1 - PowerSeries.C ((X : R⟦X⟧) ^ 2) * PowerSeries.X) * substQ2 (substQ2 Rser)) =
      PowerSeries.C ((X : R⟦X⟧) ^ 2) * PowerSeries.X *
        (-PowerSeries.C (a + b) * substQ2 Rser +
          PowerSeries.C (a * b) * (1 - PowerSeries.C ((X : R⟦X⟧) ^ 2) * PowerSeries.X) * substQ2 (substQ2 Rser)) := by
    have hZ1 : qPochZ (1 : R⟦X⟧) = (1 - PowerSeries.X) * substQ2 (qPochZ 1) := by
      have := qPochZ_step (1 : R⟦X⟧)
      rw [← substQ2_qPochZ (1 : R⟦X⟧), map_one, one_mul] at this
      exact this.symm
    have hZ2 : substQ2 (qPochZ (1 : R⟦X⟧)) = (1 - PowerSeries.C ((X : R⟦X⟧) ^ 2) * PowerSeries.X) * substQ2 (substQ2 (qPochZ 1)) := by
      have h1 : substQ2 (qPochZ (1 : R⟦X⟧)) = qPochZ ((X : R⟦X⟧) ^ 2) := by
        rw [substQ2_qPochZ, mul_one]
      rw [h1, substQ2_qPochZ]
      exact (qPochZ_step ((X : R⟦X⟧) ^ 2)).symm
    have hR1 : qPochZ (1 : R⟦X⟧) * substQ2 S = (1 - PowerSeries.X) * substQ2 Rser := by
      dsimp only [Rser]; rw [substQ2_mul]; conv_lhs => rw [hZ1]
      ring
    have hR2 : qPochZ (1 : R⟦X⟧) * substQ2 (substQ2 S) =
        (1 - PowerSeries.X) * (1 - PowerSeries.C ((X : R⟦X⟧) ^ 2) * PowerSeries.X) * substQ2 (substQ2 Rser) := by
      dsimp only [Rser]; rw [substQ2_mul, substQ2_mul]; conv_lhs => rw [hZ1, hZ2]
      ring
    have hmul := congrArg (fun z => qPochZ (1 : R⟦X⟧) * z) hS_eq
    have hL : qPochZ (1 : R⟦X⟧) * (PowerSeries.C ((X : R⟦X⟧) ^ 2) * (S - substQ2 S) -
        PowerSeries.C c * (substQ2 S - substQ2 (substQ2 S))) =
        PowerSeries.C ((X : R⟦X⟧) ^ 2) * (Rser - (1 - PowerSeries.X) * substQ2 Rser) -
        PowerSeries.C c * ((1 - PowerSeries.X) * substQ2 Rser -
          (1 - PowerSeries.X) * (1 - PowerSeries.C ((X : R⟦X⟧) ^ 2) * PowerSeries.X) * substQ2 (substQ2 Rser)) := by
      calc _ = PowerSeries.C ((X : R⟦X⟧) ^ 2) * (qPochZ 1 * S - qPochZ 1 * substQ2 S) -
            PowerSeries.C c * (qPochZ 1 * substQ2 S - qPochZ 1 * substQ2 (substQ2 S)) := by ring
        _ = _ := by rw [hR1, hR2]
    have hR : qPochZ (1 : R⟦X⟧) * (PowerSeries.C ((X : R⟦X⟧) ^ 2) * PowerSeries.X *
        (S - PowerSeries.C (a + b) * substQ2 S + PowerSeries.C (a * b) * substQ2 (substQ2 S))) =
        PowerSeries.C ((X : R⟦X⟧) ^ 2) * PowerSeries.X *
          (Rser - PowerSeries.C (a + b) * ((1 - PowerSeries.X) * substQ2 Rser) +
            PowerSeries.C (a * b) * ((1 - PowerSeries.X) * (1 - PowerSeries.C ((X : R⟦X⟧) ^ 2) * PowerSeries.X) * substQ2 (substQ2 Rser))) := by
      calc _ = PowerSeries.C ((X : R⟦X⟧) ^ 2) * PowerSeries.X *
            (qPochZ 1 * S - PowerSeries.C (a + b) * (qPochZ 1 * substQ2 S) +
              PowerSeries.C (a * b) * (qPochZ 1 * substQ2 (substQ2 S))) := by ring
        _ = _ := by rw [hR1, hR2]
    rw [hL, hR] at hmul
    have hu1 : IsUnit (1 - (PowerSeries.X : PowerSeries (R⟦X⟧))) :=
      PowerSeries.isUnit_iff_constantCoeff.mpr (by
        rw [map_sub, map_one, PowerSeries.constantCoeff_X, sub_zero]; exact isUnit_one)
    apply hu1.mul_left_cancel
    linear_combination hmul
  have hR_rec : ∀ m : ℕ, 1 ≤ m →
      (1 - (X : R⟦X⟧) ^ (2 * m)) * (1 - c * (X : R⟦X⟧) ^ (2 * (m - 1))) * Rser.coeff m =
      -(X : R⟦X⟧) ^ (2 * (m - 1)) * (a + b - (a * b + c) * (X : R⟦X⟧) ^ (2 * (m - 1))) * Rser.coeff (m - 1) -
      (if 2 ≤ m then a * b * (X : R⟦X⟧) ^ (4 * m - 6) * Rser.coeff (m - 2) else 0) := by
    intro m hm
    apply eq_of_X_pow_mul_eq (d := 2)
    have hcoeff := congrArg (PowerSeries.coeff m) hR_eq
    have hLrew : PowerSeries.C ((X : R⟦X⟧) ^ 2) * (Rser - substQ2 Rser) -
        PowerSeries.C c * (substQ2 Rser - (1 - PowerSeries.C ((X : R⟦X⟧) ^ 2) * PowerSeries.X) * substQ2 (substQ2 Rser)) =
        PowerSeries.C ((X : R⟦X⟧) ^ 2) * Rser - PowerSeries.C ((X : R⟦X⟧) ^ 2 + c) * substQ2 Rser +
        PowerSeries.C c * substQ2 (substQ2 Rser) -
        PowerSeries.C (c * (X : R⟦X⟧) ^ 2) * (PowerSeries.X ^ 1 * substQ2 (substQ2 Rser)) := by
      simp only [map_add, map_mul]; ring
    have hRrew : PowerSeries.C ((X : R⟦X⟧) ^ 2) * PowerSeries.X *
        (-PowerSeries.C (a + b) * substQ2 Rser +
          PowerSeries.C (a * b) * (1 - PowerSeries.C ((X : R⟦X⟧) ^ 2) * PowerSeries.X) * substQ2 (substQ2 Rser)) =
        -PowerSeries.C ((X : R⟦X⟧) ^ 2 * (a + b)) * (PowerSeries.X ^ 1 * substQ2 Rser) +
        PowerSeries.C ((X : R⟦X⟧) ^ 2 * (a * b)) * (PowerSeries.X ^ 1 * substQ2 (substQ2 Rser)) -
        PowerSeries.C ((X : R⟦X⟧) ^ 4 * (a * b)) * (PowerSeries.X ^ 2 * substQ2 (substQ2 Rser)) := by
      have h4 : PowerSeries.C ((X : R⟦X⟧) ^ 4) =
          PowerSeries.C ((X : R⟦X⟧) ^ 2) * PowerSeries.C ((X : R⟦X⟧) ^ 2) := by rw [← map_mul]; congr 1; ring
      simp only [map_mul, neg_mul]; rw [h4]; ring
    rw [hLrew, hRrew] at hcoeff
    simp only [neg_mul, LinearMap.map_add, LinearMap.map_sub, LinearMap.map_neg, PowerSeries.coeff_C_mul,
      PowerSeries.coeff_X_pow_mul', coeff_substQ2, hm, ↓reduceIte] at hcoeff
    have hpow1 : (X : R⟦X⟧) ^ (2 * m) = (X : R⟦X⟧) ^ 2 * (X : R⟦X⟧) ^ (2 * (m - 1)) := by
      rw [← pow_add]; congr 1; omega
    split_ifs at hcoeff ⊢ with hm2
    · have hpow3 : (X : R⟦X⟧) ^ 4 * ((X : R⟦X⟧) ^ (2 * (m - 2)) * (X : R⟦X⟧) ^ (2 * (m - 2))) =
          (X : R⟦X⟧) ^ 2 * (X : R⟦X⟧) ^ (4 * m - 6) := by
        rw [← pow_add, ← pow_add, ← pow_add]; congr 1; omega
      rw [hpow1] at hcoeff ⊢
      linear_combination hcoeff - a * b * Rser.coeff (m - 2) * hpow3
    · rw [hpow1] at hcoeff ⊢
      linear_combination hcoeff
  -- Step 4: Strong induction proves E = Rser
  have hER : E = Rser := by
    apply PowerSeries.ext; intro m
    induction m using Nat.strong_induction_on with
    | h m ih =>
      cases m with
      | zero =>
        have hz : ∀ u : R⟦X⟧, constantCoeff (qPochZ u) = 1 := fun u => by
          rw [← PowerSeries.coeff_zero_eq_constantCoeff, qPochZ, PowerSeries.coeff_mk]
          simp [qPoch2Inv, qPoch2Fin]
        have hzi : ∀ u : R⟦X⟧, constantCoeff (qPochZInv u) = 1 := fun u => by
          rw [← PowerSeries.coeff_zero_eq_constantCoeff, qPochZInv, PowerSeries.coeff_mk]
          simp [qPoch2Inv, qPoch2Fin]
        have hS0 : constantCoeff (twoPhi1T a b hc) = 1 := by
          rw [← PowerSeries.coeff_zero_eq_constantCoeff, twoPhi1T, PowerSeries.coeff_mk]
          simp [pochFin, pochFinInv, qPoch2Inv, qPoch2Fin]
        have hK0 : K.coeff 0 = 1 := by
          rw [PowerSeries.coeff_zero_eq_constantCoeff]; dsimp only [K]; simp [map_mul, hz, hzi]
        have hE0 : E.coeff 0 = 1 := by
          simp only [E, PowerSeries.coeff_mk, hK0, pochFinInv, pochFin]
          simp
        have hR0 : Rser.coeff 0 = 1 := by
          rw [PowerSeries.coeff_zero_eq_constantCoeff]; dsimp only [Rser, S]
          rw [map_mul, hz 1, hS0, mul_one]
        rw [hE0, hR0]
      | succ k =>
        have hu1 : IsUnit (1 - (X : R⟦X⟧) ^ (2 * (k + 1))) :=
          PowerSeries.isUnit_iff_constantCoeff.mpr (by
            rw [map_sub, map_one, map_pow, PowerSeries.constantCoeff_X, zero_pow (by omega), sub_zero]; exact isUnit_one)
        have hu2 : IsUnit (1 - c * (X : R⟦X⟧) ^ (2 * k)) :=
          PowerSeries.isUnit_iff_constantCoeff.mpr (by
            rw [map_sub, map_one, map_mul, hc, zero_mul, sub_zero]; exact isUnit_one)
        apply (hu1.mul hu2).mul_left_cancel
        have hE1 := hE_rec (k + 1) (by omega)
        have hR1 := hR_rec (k + 1) (by omega)
        simp only [Nat.add_sub_cancel] at hE1 hR1
        rw [hE1, hR1, ih k (by omega)]
        split_ifs with hk2
        · rw [ih (k + 1 - 2) (by omega)]
        · rfl
  change qPochQ c * evalAt t E = _
  rw [hER]
  dsimp only [Rser, S]
  rw [evalAt_mul ht, evalAt_qPochZ ht, one_mul, mul_assoc]

/-! ### Disguised q-binomial (aqbt) -/

lemma aqbt (a : R⟦X⟧) {t : R⟦X⟧} (ht : constantCoeff t = 0)
    (hc2 : constantCoeff (-(X : R⟦X⟧) ^ 2) = 0) :
    qPochQ4 t * evalAt t (twoPhi1T a (-a) hc2) = qPochQ4 (a ^ 2 * t) := by
  let S : PowerSeries (R⟦X⟧) := twoPhi1T a (-a) hc2
  have hS_coeff : ∀ k : ℕ, S.coeff k = poch4Fin (a ^ 2) k * qPoch4Inv k := by
    intro k
    simp only [S, twoPhi1T, PowerSeries.coeff_mk]
    have hnum : pochFin a k * pochFin (-a) k = poch4Fin (a ^ 2) k := by
      rw [pochFin, pochFin, poch4Fin, ← prod_mul_distrib]
      refine prod_congr rfl fun m _ => ?_
      rw [show 4 * m = 2 * m + 2 * m by omega, pow_add]; ring
    have hden : pochFin (-(X : R⟦X⟧) ^ 2) k * qPoch2Fin k = qPoch4Fin k := by
      rw [pochFin, qPoch2Fin, qPoch4Fin, ← prod_mul_distrib]
      refine prod_congr rfl fun m _ => ?_
      rw [show 2 * (m + 1) = 2 + 2 * m by omega, show 4 * (m + 1) = (2 + 2 * m) + (2 + 2 * m) by omega,
          pow_add, pow_add]; ring
    have hinv : pochFinInv hc2 k * qPoch2Inv k = qPoch4Inv k := by
      apply (isUnit_qPoch4Fin (R := R) k).mul_right_cancel
      rw [qPoch4Inv_mul_qPoch4Fin, ← hden]
      calc pochFinInv hc2 k * qPoch2Inv k * (pochFin (-X ^ 2) k * qPoch2Fin k)
          = (pochFinInv hc2 k * pochFin (-X ^ 2) k) * (qPoch2Inv k * qPoch2Fin k) := by ring
        _ = 1 := by rw [pochFinInv_mul hc2 k, qPoch2Inv_mul_qPoch2Fin k, mul_one]
    rw [hnum, mul_assoc, hinv]
  have hS_eq : (1 - PowerSeries.X) * S = (1 - PowerSeries.C (a ^ 2) * PowerSeries.X) * substQ4 S := by
    apply PowerSeries.ext; intro k
    cases k with
    | zero =>
      simp only [sub_mul, one_mul, map_sub, mul_assoc, PowerSeries.coeff_C_mul, coeff_substQ4]
      have h0a : (PowerSeries.X * S).coeff 0 = 0 := by simp [PowerSeries.coeff_mul]
      have h0b : (PowerSeries.X * substQ4 S).coeff 0 = 0 := by simp [PowerSeries.coeff_mul]
      rw [h0a, h0b]; simp
    | succ k =>
      rw [sub_mul, one_mul, sub_mul, one_mul, map_sub, map_sub, mul_assoc,
          PowerSeries.coeff_C_mul, PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_succ_X_mul,
          coeff_substQ4, coeff_substQ4, hS_coeff (k + 1), hS_coeff k]
      have hu : IsUnit (1 - (X : R⟦X⟧) ^ (4 * (k + 1))) :=
        PowerSeries.isUnit_iff_constantCoeff.mpr (by
          rw [map_sub, map_one, map_pow, PowerSeries.constantCoeff_X, zero_pow (by omega), sub_zero]; exact isUnit_one)
      apply hu.mul_right_cancel
      have hp : poch4Fin (a ^ 2) (k + 1) = poch4Fin (a ^ 2) k * (1 - a ^ 2 * (X : R⟦X⟧) ^ (4 * k)) := prod_range_succ _ k
      have hL : (poch4Fin (a ^ 2) (k + 1) * qPoch4Inv (k + 1) - poch4Fin (a ^ 2) k * qPoch4Inv k) *
          (1 - (X : R⟦X⟧) ^ (4 * (k + 1))) =
          poch4Fin (a ^ 2) k * qPoch4Inv k * ((X : R⟦X⟧) ^ (4 * (k + 1)) - a ^ 2 * (X : R⟦X⟧) ^ (4 * k)) := by
        calc _ = poch4Fin (a ^ 2) (k + 1) * (qPoch4Inv (k + 1) * (1 - (X : R⟦X⟧) ^ (4 * (k + 1)))) -
              poch4Fin (a ^ 2) k * qPoch4Inv k * (1 - (X : R⟦X⟧) ^ (4 * (k + 1))) := by ring
          _ = poch4Fin (a ^ 2) (k + 1) * qPoch4Inv k -
              poch4Fin (a ^ 2) k * qPoch4Inv k * (1 - (X : R⟦X⟧) ^ (4 * (k + 1))) := by rw [qPoch4Inv_succ_mul]
          _ = _ := by rw [hp]; ring
      have hR : ((X : R⟦X⟧) ^ (4 * (k + 1)) * (poch4Fin (a ^ 2) (k + 1) * qPoch4Inv (k + 1)) -
          a ^ 2 * ((X : R⟦X⟧) ^ (4 * k) * (poch4Fin (a ^ 2) k * qPoch4Inv k))) *
          (1 - (X : R⟦X⟧) ^ (4 * (k + 1))) =
          poch4Fin (a ^ 2) k * qPoch4Inv k * ((X : R⟦X⟧) ^ (4 * (k + 1)) - a ^ 2 * (X : R⟦X⟧) ^ (4 * k)) := by
        calc _ = (X : R⟦X⟧) ^ (4 * (k + 1)) * poch4Fin (a ^ 2) (k + 1) *
              (qPoch4Inv (k + 1) * (1 - (X : R⟦X⟧) ^ (4 * (k + 1)))) -
              a ^ 2 * (X : R⟦X⟧) ^ (4 * k) * poch4Fin (a ^ 2) k * qPoch4Inv k * (1 - (X : R⟦X⟧) ^ (4 * (k + 1))) := by ring
          _ = (X : R⟦X⟧) ^ (4 * (k + 1)) * poch4Fin (a ^ 2) (k + 1) * qPoch4Inv k -
              a ^ 2 * (X : R⟦X⟧) ^ (4 * k) * poch4Fin (a ^ 2) k * qPoch4Inv k * (1 - (X : R⟦X⟧) ^ (4 * (k + 1))) := by
              rw [qPoch4Inv_succ_mul]
          _ = _ := by rw [hp]; ring
      rw [hL, hR]
  -- Multiply by substQ4 (qPochZ4 1): H = qPochZ4 1 * S satisfies H = (1 - C(a^2) * X) * substQ4 H
  let H : PowerSeries (R⟦X⟧) := qPochZ4 1 * S
  have hZ4 : qPochZ4 (1 : R⟦X⟧) = (1 - PowerSeries.X) * substQ4 (qPochZ4 1) := by
    have := qPochZ4_step (1 : R⟦X⟧)
    rw [← substQ4_qPochZ4 (1 : R⟦X⟧), map_one, one_mul] at this
    exact this.symm
  have hH_eq : H = (1 - PowerSeries.C (a ^ 2) * PowerSeries.X) * substQ4 H := by
    dsimp only [H]
    rw [substQ4_mul]
    conv_lhs => rw [hZ4]
    calc (1 - PowerSeries.X) * substQ4 (qPochZ4 1) * S
        = substQ4 (qPochZ4 1) * ((1 - PowerSeries.X) * S) := by ring
      _ = substQ4 (qPochZ4 1) * ((1 - PowerSeries.C (a ^ 2) * PowerSeries.X) * substQ4 S) := by rw [hS_eq]
      _ = _ := by ring
  have hH_target : H = qPochZ4 (a ^ 2) := by
    apply PowerSeries.ext; intro k
    induction k with
    | zero =>
      have h1 : constantCoeff (qPochZ4 (1 : R⟦X⟧)) = 1 := by
        rw [← PowerSeries.coeff_zero_eq_constantCoeff, qPochZ4, PowerSeries.coeff_mk]
        simp [qPoch4Inv, qPoch4Fin]
      have h2 : constantCoeff S = 1 := by
        rw [← PowerSeries.coeff_zero_eq_constantCoeff, hS_coeff 0]
        simp [poch4Fin, qPoch4Inv, qPoch4Fin]
      have h3 : (qPochZ4 (a ^ 2)).coeff 0 = 1 := by
        rw [qPochZ4, PowerSeries.coeff_mk]; simp [qPoch4Inv, qPoch4Fin]
      have hH0 : H.coeff 0 = 1 := by
        rw [PowerSeries.coeff_zero_eq_constantCoeff]; dsimp only [H]; rw [map_mul, h1, h2, mul_one]
      rw [hH0, h3]
    | succ k ih =>
      have hu : IsUnit (1 - (X : R⟦X⟧) ^ (4 * (k + 1))) :=
        PowerSeries.isUnit_iff_constantCoeff.mpr (by
          rw [map_sub, map_one, map_pow, PowerSeries.constantCoeff_X, zero_pow (by omega), sub_zero]; exact isUnit_one)
      apply hu.mul_left_cancel
      have hA := congrArg (PowerSeries.coeff (k + 1)) hH_eq
      have hB := congrArg (PowerSeries.coeff (k + 1)) (qPochZ4_step (a ^ 2)).symm
      rw [← substQ4_qPochZ4] at hB
      simp only [sub_mul, one_mul, map_sub, mul_assoc, PowerSeries.coeff_C_mul, PowerSeries.coeff_succ_X_mul,
        coeff_substQ4] at hA hB
      rw [ih] at hA
      linear_combination hA - hB
  have hev := congrArg (evalAt t) hH_target
  dsimp only [H] at hev
  rw [evalAt_mul ht, evalAt_qPochZ4 ht, evalAt_qPochZ4 ht, one_mul] at hev
  exact hev

end AnalyticCore

/-! ## Closed-form evaluations of evalTheta G_3 and evalTheta G_1 -/

noncomputable def G2 : PowerSeries (QOmega⟦X⟧) :=
  qPochZ (-C QOmega.omega * X ^ 3) *
  qPochZ (-C (QOmega.omega ^ 2) * X ^ 3) *
  qPochZInv (-X ^ 2) *
  qPochZInv X *
  qPochZInv (-X)

noncomputable def G3 : PowerSeries (QOmega⟦X⟧) :=
  qPochZ (-C QOmega.omega * X ^ 5) *
  qPochZ (-C (QOmega.omega ^ 2) * X ^ 5) *
  qPochZInv (-X ^ 4) *
  qPochZInv (X ^ 3) *
  qPochZInv (-X ^ 3)

noncomputable def G1 : PowerSeries (QOmega⟦X⟧) :=
  qPochZ (-C QOmega.omega * X ^ 3) *
  qPochZ (-C (QOmega.omega ^ 2) * X ^ 3) *
  qPochZInv (-X ^ 2) *
  qPochZInv (X ^ 3) *
  qPochZInv (-X)

theorem evalTheta_G3_closed :
    X * evalTheta G3 = qPoch (-1 : QOmega) 2 2 * C ((QOmega.omega - QOmega.omega ^ 2) / 3) * (U_prod - V_prod) := by
  let a : QOmega⟦X⟧ := C (QOmega.omega ^ 2) * X ^ 2
  let t : QOmega⟦X⟧ := C QOmega.omega * X
  have hc4 : constantCoeff (-(X : QOmega⟦X⟧) ^ 4) = 0 := by
    rw [map_neg, map_pow, PowerSeries.constantCoeff_X, zero_pow (by omega), neg_zero]
  have hc2 : constantCoeff (-(X : QOmega⟦X⟧) ^ 2) = 0 := by
    rw [map_neg, map_pow, PowerSeries.constantCoeff_X, zero_pow (by omega), neg_zero]
  have ht : constantCoeff t = 0 := by
    dsimp [t]; rw [map_mul, PowerSeries.constantCoeff_X, mul_zero]
  have ht2 : constantCoeff ((X : QOmega⟦X⟧) ^ 2 * t) = 0 := by rw [map_mul, ht, mul_zero]
  have hw4 : QOmega.omega ^ 2 * QOmega.omega ^ 2 = QOmega.omega := by
    calc QOmega.omega ^ 2 * QOmega.omega ^ 2 = QOmega.omega ^ 3 * QOmega.omega := by ring
      _ = QOmega.omega := by rw [QOmega.omega_cube, one_mul]
  have hw3 : QOmega.omega ^ 2 * QOmega.omega = 1 := by rw [← pow_succ]; exact QOmega.omega_cube
  have ha2 : a ^ 2 = C QOmega.omega * X ^ 4 := by
    dsimp [a]; rw [mul_pow, ← map_pow, sq, hw4]; ring
  -- Identify G3 with PhiSeries a (-a) (-X^4) t
  have hG3_Phi : G3 = PhiSeries a (-a) (-X ^ 4) t := by
    dsimp only [G3, PhiSeries, a, t]
    have e1 : C (QOmega.omega ^ 2) * (X : QOmega⟦X⟧) ^ 2 * -(C (QOmega.omega ^ 2) * X ^ 2) * (C QOmega.omega * X) =
        -C (QOmega.omega ^ 2) * X ^ 5 := by
      have h : C (QOmega.omega ^ 2) * C (QOmega.omega ^ 2) * C QOmega.omega = C (QOmega.omega ^ 2) := by
        rw [← map_mul, ← map_mul, hw4]; congr 1; ring
      calc _ = -(C (QOmega.omega ^ 2) * C (QOmega.omega ^ 2) * C QOmega.omega) * X ^ 5 := by ring
        _ = _ := by rw [h]
    have e2 : -(X : QOmega⟦X⟧) ^ 4 * (C QOmega.omega * X) = -C QOmega.omega * X ^ 5 := by ring
    have e3 : C (QOmega.omega ^ 2) * (X : QOmega⟦X⟧) ^ 2 * (C QOmega.omega * X) = X ^ 3 := by
      have h : C (QOmega.omega ^ 2) * C QOmega.omega = (1 : QOmega⟦X⟧) := by rw [← map_mul, hw3, map_one]
      calc _ = (C (QOmega.omega ^ 2) * C QOmega.omega) * X ^ 3 := by ring
        _ = X ^ 3 := by rw [h, one_mul]
    have e4 : -(C (QOmega.omega ^ 2) * (X : QOmega⟦X⟧) ^ 2) * (C QOmega.omega * X) = -X ^ 3 := by
      have h : C (QOmega.omega ^ 2) * C QOmega.omega = (1 : QOmega⟦X⟧) := by rw [← map_mul, hw3, map_one]
      calc _ = -(C (QOmega.omega ^ 2) * C QOmega.omega) * X ^ 3 := by ring
        _ = -X ^ 3 := by rw [h]; ring
    rw [e1, e2, e3, e4]; ring
  rw [hG3_Phi, evalTheta_Phi a (-a) hc4 ht]
  -- Three contiguous relations in PowerSeries (QOmega⟦X⟧)
  let Phi3 : PowerSeries (QOmega⟦X⟧) := twoPhi1T a (-a) hc4
  let Psi3 : PowerSeries (QOmega⟦X⟧) := twoPhi1T a (-a) hc2
  have hrel1 : Phi3 + PowerSeries.C ((X : QOmega⟦X⟧) ^ 2) * substQ2 Phi3 =
      PowerSeries.C (1 + (X : QOmega⟦X⟧) ^ 2) * Psi3 := by
    apply PowerSeries.ext; intro k
    rw [map_add, PowerSeries.coeff_C_mul, PowerSeries.coeff_C_mul, coeff_substQ2]
    simp only [Phi3, Psi3, twoPhi1T, PowerSeries.coeff_mk]
    cases k with
    | zero => simp [pochFin, pochFinInv, qPoch2Inv, qPoch2Fin]
    | succ k =>
      have h1 : pochFinInv hc4 (k + 1) * (1 + (X : QOmega⟦X⟧) ^ (2 * (k + 2))) = pochFinInv hc4 k := by
        have hstep := pochFinInv_succ_mul hc4 k
        have heq : (1 : QOmega⟦X⟧) - -X ^ 4 * X ^ (2 * k) = 1 + X ^ (2 * (k + 2)) := by
          rw [show 2 * (k + 2) = 4 + 2 * k by omega, pow_add]; ring
        rw [heq] at hstep; exact hstep
      have h2 : (1 + (X : QOmega⟦X⟧) ^ 2) * pochFinInv hc2 (k + 1) = pochFinInv hc4 k := by
        have hstep := pochFinInv_succ'_mul hc2 (by rw [map_mul, hc2, mul_zero]) k
        have heq : (X : QOmega⟦X⟧) ^ 2 * -(X : QOmega⟦X⟧) ^ 2 = -(X : QOmega⟦X⟧) ^ 4 := by ring
        have hinv_eq : pochFinInv (show constantCoeff ((X : QOmega⟦X⟧) ^ 2 * -(X : QOmega⟦X⟧) ^ 2) = 0 by
            rw [map_mul, hc2, mul_zero]) k = pochFinInv hc4 k := by
          apply (isUnit_pochFin hc4 k).mul_right_cancel
          rw [pochFinInv_mul hc4 k, ← heq]
          exact pochFinInv_mul _ k
        rw [hinv_eq, show (1 : QOmega⟦X⟧) - -X ^ 2 = 1 + X ^ 2 by ring] at hstep
        exact hstep
      calc pochFin a (k + 1) * pochFin (-a) (k + 1) * pochFinInv hc4 (k + 1) * qPoch2Inv (k + 1) +
            (X : QOmega⟦X⟧) ^ 2 * ((X : QOmega⟦X⟧) ^ (2 * (k + 1)) *
              (pochFin a (k + 1) * pochFin (-a) (k + 1) * pochFinInv hc4 (k + 1) * qPoch2Inv (k + 1)))
          = pochFin a (k + 1) * pochFin (-a) (k + 1) *
            (pochFinInv hc4 (k + 1) * (1 + (X : QOmega⟦X⟧) ^ (2 * (k + 2)))) * qPoch2Inv (k + 1) := by
              rw [show 2 * (k + 2) = 2 + 2 * (k + 1) by omega, pow_add]; ring
        _ = pochFin a (k + 1) * pochFin (-a) (k + 1) * pochFinInv hc4 k * qPoch2Inv (k + 1) := by rw [h1]
        _ = pochFin a (k + 1) * pochFin (-a) (k + 1) * ((1 + (X : QOmega⟦X⟧) ^ 2) * pochFinInv hc2 (k + 1)) *
            qPoch2Inv (k + 1) := by rw [← h2]
        _ = _ := by ring
  have hrel2 : substQ2 Phi3 + PowerSeries.C ((X : QOmega⟦X⟧) ^ 2) * substQ2 (substQ2 Phi3) =
      PowerSeries.C (1 + (X : QOmega⟦X⟧) ^ 2) * substQ2 Psi3 := by
    have := congrArg substQ2 hrel1
    rw [substQ2_add, substQ2_mul, substQ2_mul, substQ2_C, substQ2_C] at this
    exact this
  have hrel3 : PowerSeries.C (1 + (X : QOmega⟦X⟧) ^ 2) * (Psi3 - substQ2 Psi3) =
      PowerSeries.X * (Phi3 - PowerSeries.C (a ^ 2) * substQ2 (substQ2 Phi3)) := by
    apply PowerSeries.ext; intro k
    cases k with
    | zero =>
      rw [PowerSeries.coeff_C_mul, map_sub, coeff_substQ2, mul_zero, pow_zero, one_mul, sub_self, mul_zero]
      simp [PowerSeries.coeff_mul]
    | succ k =>
      rw [PowerSeries.coeff_C_mul, map_sub, coeff_substQ2, PowerSeries.coeff_succ_X_mul, map_sub,
          PowerSeries.coeff_C_mul, coeff_substQ2, coeff_substQ2]
      simp only [Phi3, Psi3, twoPhi1T, PowerSeries.coeff_mk]
      have h2 : (1 + (X : QOmega⟦X⟧) ^ 2) * pochFinInv hc2 (k + 1) = pochFinInv hc4 k := by
        have hstep := pochFinInv_succ'_mul hc2 (by rw [map_mul, hc2, mul_zero]) k
        have heq : (X : QOmega⟦X⟧) ^ 2 * -(X : QOmega⟦X⟧) ^ 2 = -(X : QOmega⟦X⟧) ^ 4 := by ring
        have hinv_eq : pochFinInv (show constantCoeff ((X : QOmega⟦X⟧) ^ 2 * -(X : QOmega⟦X⟧) ^ 2) = 0 by
            rw [map_mul, hc2, mul_zero]) k = pochFinInv hc4 k := by
          apply (isUnit_pochFin hc4 k).mul_right_cancel
          rw [pochFinInv_mul hc4 k, ← heq]; exact pochFinInv_mul _ k
        rw [hinv_eq, show (1 : QOmega⟦X⟧) - -X ^ 2 = 1 + X ^ 2 by ring] at hstep; exact hstep
      calc (1 + (X : QOmega⟦X⟧) ^ 2) *
            (pochFin a (k + 1) * pochFin (-a) (k + 1) * pochFinInv hc2 (k + 1) * qPoch2Inv (k + 1) -
             (X : QOmega⟦X⟧) ^ (2 * (k + 1)) *
              (pochFin a (k + 1) * pochFin (-a) (k + 1) * pochFinInv hc2 (k + 1) * qPoch2Inv (k + 1)))
          = pochFin a (k + 1) * pochFin (-a) (k + 1) *
            ((1 + (X : QOmega⟦X⟧) ^ 2) * pochFinInv hc2 (k + 1)) *
            (qPoch2Inv (k + 1) * (1 - (X : QOmega⟦X⟧) ^ (2 * (k + 1)))) := by ring
        _ = (pochFin a k * (1 - a * (X : QOmega⟦X⟧) ^ (2 * k))) *
            (pochFin (-a) k * (1 - (-a) * (X : QOmega⟦X⟧) ^ (2 * k))) *
            pochFinInv hc4 k * qPoch2Inv k := by
              rw [h2, qPoch2Inv_succ_mul k, pochFin_succ a k, pochFin_succ (-a) k]
        _ = _ := by ring
  -- Eliminate substQ2 Phi3 and substQ2 (substQ2 Phi3)
  have hcomb : PowerSeries.C (1 - C QOmega.omega) * (PowerSeries.X * Phi3) =
      PowerSeries.C (1 + (X : QOmega⟦X⟧) ^ 2) *
        ((1 - PowerSeries.C (C QOmega.omega) * PowerSeries.X) * Psi3 -
         (1 - PowerSeries.C (C QOmega.omega * (X : QOmega⟦X⟧) ^ 2) * PowerSeries.X) * substQ2 Psi3) := by
    have ha2C : PowerSeries.C (a ^ 2) = PowerSeries.C (C QOmega.omega) * PowerSeries.C ((X : QOmega⟦X⟧) ^ 2) *
        PowerSeries.C ((X : QOmega⟦X⟧) ^ 2) := by
      rw [ha2, ← map_mul, ← map_mul]; congr 1; ring
    have hC1 : PowerSeries.C (1 - C QOmega.omega : QOmega⟦X⟧) = 1 - PowerSeries.C (C QOmega.omega) := by
      simp [map_sub, map_one]
    have hC2 : PowerSeries.C (C QOmega.omega * (X : QOmega⟦X⟧) ^ 2) =
        PowerSeries.C (C QOmega.omega) * PowerSeries.C ((X : QOmega⟦X⟧) ^ 2) := map_mul _ _ _
    rw [ha2C] at hrel3
    rw [hC1, hC2]
    linear_combination -hrel3 - PowerSeries.C (C QOmega.omega) * PowerSeries.X * hrel1 +
      PowerSeries.C (C QOmega.omega) * PowerSeries.C ((X : QOmega⟦X⟧) ^ 2) * PowerSeries.X * hrel2
  -- Evaluate at t = omega * X
  have hev := congrArg (evalAt t) hcomb
  rw [evalAt_mul ht, evalAt_C, evalAt_mul ht, evalAt_X ht,
      evalAt_mul ht, evalAt_C, evalAt_sub,
      evalAt_mul ht, show (1 : PowerSeries (QOmega⟦X⟧)) = PowerSeries.C 1 from rfl,
      evalAt_sub, evalAt_C, evalAt_mul ht, evalAt_C, evalAt_X ht,
      evalAt_mul ht, evalAt_sub, evalAt_C, evalAt_mul ht, evalAt_C, evalAt_X ht,
      evalAt_substQ2] at hev
  -- Multiply by qPochQ (-X^4) * qPochQ t and apply aqbt
  have haq1 := aqbt a ht hc2
  have haq2 := aqbt a ht2 hc2
  have hsplit := qPochQ_split_qPochQ4 ht
  have hstep_neg2 : (1 + (X : QOmega⟦X⟧) ^ 2) * qPochQ (-(X : QOmega⟦X⟧) ^ 4) = qPoch (-1 : QOmega) 2 2 := by
    have h1 := qPochQ_step hc2
    rw [show (X : QOmega⟦X⟧) ^ 2 * -(X : QOmega⟦X⟧) ^ 2 = -(X : QOmega⟦X⟧) ^ 4 by ring, sub_neg_eq_add] at h1
    rw [h1, show -(X : QOmega⟦X⟧) ^ 2 = C (-1 : QOmega) * X ^ 2 by simp, qPochQ_eq_qPoch (-1 : QOmega) (by omega)]
  have hU_term : (1 - C QOmega.omega * ((X : QOmega⟦X⟧) ^ 2 * t)) * qPochQ4 t * qPochQ4 (a ^ 2 * ((X : QOmega⟦X⟧) ^ 2 * t)) = U_prod := by
    have h1 : C QOmega.omega * ((X : QOmega⟦X⟧) ^ 2 * t) = C (QOmega.omega ^ 2) * X ^ 3 := by
      dsimp [t]; rw [show C QOmega.omega * ((X : QOmega⟦X⟧) ^ 2 * (C QOmega.omega * X)) =
        (C QOmega.omega * C QOmega.omega) * X ^ 3 by ring, ← map_mul, ← sq]
    have h2 : a ^ 2 * ((X : QOmega⟦X⟧) ^ 2 * t) = (X : QOmega⟦X⟧) ^ 4 * (C (QOmega.omega ^ 2) * X ^ 3) := by
      rw [ha2]; dsimp [t]
      calc C QOmega.omega * X ^ 4 * (X ^ 2 * (C QOmega.omega * X))
          = (C QOmega.omega * C QOmega.omega) * X ^ 7 := by ring
        _ = C (QOmega.omega ^ 2) * X ^ 7 := by rw [← map_mul, ← sq]
        _ = _ := by ring
    rw [h1, h2]
    have hstep := qPochQ4_step (u := C (QOmega.omega ^ 2) * (X : QOmega⟦X⟧) ^ 3) (by
      rw [map_mul, map_pow PowerSeries.constantCoeff, PowerSeries.constantCoeff_X, zero_pow (by omega), mul_zero])
    calc (1 - C (QOmega.omega ^ 2) * X ^ 3) * qPochQ4 t * qPochQ4 (X ^ 4 * (C (QOmega.omega ^ 2) * X ^ 3))
        = qPochQ4 t * ((1 - C (QOmega.omega ^ 2) * X ^ 3) * qPochQ4 (X ^ 4 * (C (QOmega.omega ^ 2) * X ^ 3))) := by ring
      _ = qPochQ4 t * qPochQ4 (C (QOmega.omega ^ 2) * X ^ 3) := by rw [hstep]
      _ = U_prod := by
          dsimp only [U_prod, t]
          rw [show C QOmega.omega * (X : QOmega⟦X⟧) = C QOmega.omega * X ^ 1 by ring,
              qPochQ4_eq_qPoch QOmega.omega (by omega), qPochQ4_eq_qPoch (QOmega.omega ^ 2) (by omega)]
  have hV_term : (1 - C QOmega.omega * t) * qPochQ4 ((X : QOmega⟦X⟧) ^ 2 * t) * qPochQ4 (a ^ 2 * t) = V_prod := by
    have h1 : C QOmega.omega * t = C (QOmega.omega ^ 2) * X := by
      dsimp [t]; rw [show C QOmega.omega * (C QOmega.omega * X) = (C QOmega.omega * C QOmega.omega) * X by ring, ← map_mul, ← sq]
    have h2 : a ^ 2 * t = (X : QOmega⟦X⟧) ^ 4 * (C (QOmega.omega ^ 2) * X) := by
      rw [ha2]; dsimp [t]
      calc C QOmega.omega * X ^ 4 * (C QOmega.omega * X)
          = (C QOmega.omega * C QOmega.omega) * X ^ 5 := by ring
        _ = C (QOmega.omega ^ 2) * X ^ 5 := by rw [← map_mul, ← sq]
        _ = _ := by ring
    rw [h1, h2]
    have hstep := qPochQ4_step (u := C (QOmega.omega ^ 2) * (X : QOmega⟦X⟧)) (by
      rw [map_mul, PowerSeries.constantCoeff_X, mul_zero])
    calc (1 - C (QOmega.omega ^ 2) * X) * qPochQ4 (X ^ 2 * t) * qPochQ4 (X ^ 4 * (C (QOmega.omega ^ 2) * X))
        = ((1 - C (QOmega.omega ^ 2) * X) * qPochQ4 (X ^ 4 * (C (QOmega.omega ^ 2) * X))) * qPochQ4 (X ^ 2 * t) := by ring
      _ = qPochQ4 (C (QOmega.omega ^ 2) * X) * qPochQ4 (X ^ 2 * t) := by rw [hstep]
      _ = V_prod := by
          dsimp only [V_prod, t]
          rw [show C (QOmega.omega ^ 2) * (X : QOmega⟦X⟧) = C (QOmega.omega ^ 2) * X ^ 1 by ring,
              show (X : QOmega⟦X⟧) ^ 2 * (C QOmega.omega * X) = C QOmega.omega * X ^ 3 by ring,
              qPochQ4_eq_qPoch (QOmega.omega ^ 2) (by omega), qPochQ4_eq_qPoch QOmega.omega (by omega)]
  have hmain : (1 - C QOmega.omega) * t * (qPochQ (-X ^ 4) * qPochQ t * evalAt t Phi3) =
      qPoch (-1 : QOmega) 2 2 * (V_prod - U_prod) := by
    calc (1 - C QOmega.omega) * t * (qPochQ (-X ^ 4) * qPochQ t * evalAt t Phi3)
        = qPochQ (-X ^ 4) * qPochQ t * ((1 - C QOmega.omega) * (t * evalAt t Phi3)) := by ring
      _ = qPochQ (-X ^ 4) * qPochQ t * ((1 + X ^ 2) *
            ((1 - C QOmega.omega * t) * evalAt t Psi3 -
             (1 - C QOmega.omega * X ^ 2 * t) * evalAt (X ^ 2 * t) Psi3)) := by rw [hev]
      _ = ((1 + X ^ 2) * qPochQ (-X ^ 4)) *
            ((1 - C QOmega.omega * t) * qPochQ4 (X ^ 2 * t) * (qPochQ4 t * evalAt t Psi3) -
             (1 - C QOmega.omega * (X ^ 2 * t)) * qPochQ4 t * (qPochQ4 (X ^ 2 * t) * evalAt (X ^ 2 * t) Psi3)) := by
            rw [hsplit]; ring
      _ = qPoch (-1 : QOmega) 2 2 *
            ((1 - C QOmega.omega * t) * qPochQ4 (X ^ 2 * t) * qPochQ4 (a ^ 2 * t) -
             (1 - C QOmega.omega * (X ^ 2 * t)) * qPochQ4 t * qPochQ4 (a ^ 2 * (X ^ 2 * t))) := by
            rw [hstep_neg2, haq1, haq2]
      _ = qPoch (-1 : QOmega) 2 2 * (V_prod - U_prod) := by rw [hV_term, hU_term]
  have hscalar : C (-((QOmega.omega - QOmega.omega ^ 2) / 3)) * ((1 - C QOmega.omega) * C QOmega.omega) = (1 : QOmega⟦X⟧) := by
    rw [show (1 : QOmega⟦X⟧) - C QOmega.omega = C (1 - QOmega.omega) by simp, ← map_mul, ← map_mul]
    have hw : -((QOmega.omega - QOmega.omega ^ 2) / 3) * ((1 - QOmega.omega) * QOmega.omega) = 1 := by
      have h3ne : (3 : QOmega) ≠ 0 := by
        intro h; have h1 : (1 + 1 + 1 : QOmega) = 0 := by linear_combination h
        have := congrArg QOmega.re h1; simp at this; norm_num at this
      have hnum : -(QOmega.omega - QOmega.omega ^ 2) * ((1 - QOmega.omega) * QOmega.omega) = 3 := by
        have h1 := QOmega.omega_sq; have h2 := QOmega.omega_cube
        linear_combination (2 - QOmega.omega) * h2 - h1
      calc -((QOmega.omega - QOmega.omega ^ 2) / 3) * ((1 - QOmega.omega) * QOmega.omega)
          = (-(QOmega.omega - QOmega.omega ^ 2) * ((1 - QOmega.omega) * QOmega.omega)) / 3 := by ring
        _ = 3 / 3 := by rw [hnum]
        _ = 1 := div_self h3ne
    rw [hw, map_one]
  calc X * (qPochQ (-X ^ 4) * qPochQ t * evalAt t Phi3)
      = C (-((QOmega.omega - QOmega.omega ^ 2) / 3)) * ((1 - C QOmega.omega) * C QOmega.omega) *
          (X * (qPochQ (-X ^ 4) * qPochQ t * evalAt t Phi3)) := by rw [hscalar, one_mul]
    _ = C (-((QOmega.omega - QOmega.omega ^ 2) / 3)) *
          ((1 - C QOmega.omega) * t * (qPochQ (-X ^ 4) * qPochQ t * evalAt t Phi3)) := by dsimp [t]; ring
    _ = C (-((QOmega.omega - QOmega.omega ^ 2) / 3)) * (qPoch (-1 : QOmega) 2 2 * (V_prod - U_prod)) := by rw [hmain]
    _ = qPoch (-1 : QOmega) 2 2 * C ((QOmega.omega - QOmega.omega ^ 2) / 3) * (U_prod - V_prod) := by
          rw [map_neg]; ring

theorem evalTheta_G1_closed :
    evalTheta G1 = qPoch (-1 : QOmega) 2 2 * C ((1 - QOmega.omega ^ 2) / 3) * (U_prod - C QOmega.omega * V_prod) := by
  let M : PowerSeries (QOmega⟦X⟧) :=
    qPochZ (-C QOmega.omega * X ^ 5) * qPochZ (-C (QOmega.omega ^ 2) * X ^ 5) *
    qPochZInv (-X ^ 2) * qPochZInv (X ^ 3) * qPochZInv (-X ^ 3)
  have hw1 : QOmega.omega + QOmega.omega ^ 2 = -1 := by linear_combination QOmega.omega_sq
  have hw2 : QOmega.omega * QOmega.omega ^ 2 = 1 := by rw [← pow_succ']; exact QOmega.omega_cube
  have hw4 : QOmega.omega ^ 2 * QOmega.omega ^ 2 = QOmega.omega := by
    calc QOmega.omega ^ 2 * QOmega.omega ^ 2 = QOmega.omega ^ 3 * QOmega.omega := by ring
      _ = QOmega.omega := by rw [QOmega.omega_cube, one_mul]
  -- Step 1: (1 + q*z)*G1 + q*substQ2 G1 = (1 + q - q^4*z) * M
  have h1 : (1 + PowerSeries.C (X : QOmega⟦X⟧) * PowerSeries.X) * G1 =
      (1 - PowerSeries.C ((X : QOmega⟦X⟧) ^ 3) * PowerSeries.X +
        PowerSeries.C ((X : QOmega⟦X⟧) ^ 6) * PowerSeries.X ^ 2) * M := by
    dsimp only [G1, M]
    have ha := qPochZ_step (-C QOmega.omega * (X : QOmega⟦X⟧) ^ 3)
    have hb := qPochZ_step (-C (QOmega.omega ^ 2) * (X : QOmega⟦X⟧) ^ 3)
    have hc := qPochZInv_step (-(X : QOmega⟦X⟧))
    rw [show (X : QOmega⟦X⟧) ^ 2 * (-C QOmega.omega * X ^ 3) = -C QOmega.omega * X ^ 5 by ring] at ha
    rw [show (X : QOmega⟦X⟧) ^ 2 * (-C (QOmega.omega ^ 2) * X ^ 3) = -C (QOmega.omega ^ 2) * X ^ 5 by ring] at hb
    rw [show (X : QOmega⟦X⟧) ^ 2 * (-(X : QOmega⟦X⟧)) = -X ^ 3 by ring] at hc
    have hpoly : (1 - PowerSeries.C (-C QOmega.omega * (X : QOmega⟦X⟧) ^ 3) * PowerSeries.X) *
        (1 - PowerSeries.C (-C (QOmega.omega ^ 2) * (X : QOmega⟦X⟧) ^ 3) * PowerSeries.X) =
        1 - PowerSeries.C ((X : QOmega⟦X⟧) ^ 3) * PowerSeries.X +
          PowerSeries.C ((X : QOmega⟦X⟧) ^ 6) * PowerSeries.X ^ 2 := by
      have hc1 : PowerSeries.C (C QOmega.omega : QOmega⟦X⟧) + PowerSeries.C (C (QOmega.omega ^ 2) : QOmega⟦X⟧) = -1 := by
        rw [← map_add, ← map_add, hw1, map_neg, map_one, map_neg, map_one]
      have hc2 : PowerSeries.C (C QOmega.omega : QOmega⟦X⟧) * PowerSeries.C (C (QOmega.omega ^ 2) : QOmega⟦X⟧) = 1 := by
        rw [← map_mul, ← map_mul, hw2, map_one, map_one]
      have hX6 : PowerSeries.C ((X : QOmega⟦X⟧) ^ 6) =
          PowerSeries.C ((X : QOmega⟦X⟧) ^ 3) * PowerSeries.C ((X : QOmega⟦X⟧) ^ 3) := by rw [← map_mul]; congr 1; ring
      simp only [map_neg, map_mul]; rw [hX6]
      linear_combination PowerSeries.C ((X : QOmega⟦X⟧) ^ 3) * PowerSeries.X * hc1 +
        PowerSeries.C ((X : QOmega⟦X⟧) ^ 3) ^ 2 * PowerSeries.X ^ 2 * hc2
    calc _ = ((1 - PowerSeries.C (-C QOmega.omega * X ^ 3) * PowerSeries.X) * qPochZ (-C QOmega.omega * X ^ 5)) *
             ((1 - PowerSeries.C (-C (QOmega.omega ^ 2) * X ^ 3) * PowerSeries.X) * qPochZ (-C (QOmega.omega ^ 2) * X ^ 5)) *
             qPochZInv (-X ^ 2) * qPochZInv (X ^ 3) *
             ((1 - PowerSeries.C (-X) * PowerSeries.X) * qPochZInv (-X)) := by
           rw [ha, hb, map_neg]; ring
      _ = _ := by rw [hc, ← hpoly]; ring
  have h2 : substQ2 G1 = (1 + PowerSeries.C ((X : QOmega⟦X⟧) ^ 2) * PowerSeries.X) *
      (1 - PowerSeries.C ((X : QOmega⟦X⟧) ^ 3) * PowerSeries.X) * M := by
    dsimp only [G1, M]
    simp only [substQ2_mul, substQ2_qPochZ, substQ2_qPochZInv]
    have ha := qPochZInv_step (-(X : QOmega⟦X⟧) ^ 2)
    have hb := qPochZInv_step ((X : QOmega⟦X⟧) ^ 3)
    rw [show (X : QOmega⟦X⟧) ^ 2 * (-C QOmega.omega * X ^ 3) = -C QOmega.omega * X ^ 5 by ring,
        show (X : QOmega⟦X⟧) ^ 2 * (-C (QOmega.omega ^ 2) * X ^ 3) = -C (QOmega.omega ^ 2) * X ^ 5 by ring,
        show (X : QOmega⟦X⟧) ^ 2 * (-(X : QOmega⟦X⟧)) = -X ^ 3 by ring]
    rw [show (X : QOmega⟦X⟧) ^ 2 * (-(X : QOmega⟦X⟧) ^ 2) = -X ^ 4 by ring] at ha
    rw [show (X : QOmega⟦X⟧) ^ 2 * ((X : QOmega⟦X⟧) ^ 3) = X ^ 5 by ring] at hb
    rw [show (X : QOmega⟦X⟧) ^ 2 * (-(X : QOmega⟦X⟧) ^ 2) = -X ^ 4 by ring,
        show (X : QOmega⟦X⟧) ^ 2 * ((X : QOmega⟦X⟧) ^ 3) = X ^ 5 by ring,
        ← ha, ← hb, map_neg]
    ring
  have htele : (1 + PowerSeries.C (X : QOmega⟦X⟧) * PowerSeries.X) * G1 +
      PowerSeries.C (X : QOmega⟦X⟧) * substQ2 G1 =
      (1 + PowerSeries.C (X : QOmega⟦X⟧) - PowerSeries.C ((X : QOmega⟦X⟧) ^ 4) * PowerSeries.X) * M := by
    rw [h1, h2]
    have hX3 : PowerSeries.C (X : QOmega⟦X⟧) * PowerSeries.C ((X : QOmega⟦X⟧) ^ 2) =
        PowerSeries.C ((X : QOmega⟦X⟧) ^ 3) := by rw [← map_mul]; congr 1; ring
    have hX4 : PowerSeries.C (X : QOmega⟦X⟧) * PowerSeries.C ((X : QOmega⟦X⟧) ^ 3) =
        PowerSeries.C ((X : QOmega⟦X⟧) ^ 4) := by rw [← map_mul]; congr 1; ring
    have hX6 : PowerSeries.C (X : QOmega⟦X⟧) * PowerSeries.C ((X : QOmega⟦X⟧) ^ 2) *
        PowerSeries.C ((X : QOmega⟦X⟧) ^ 3) = PowerSeries.C ((X : QOmega⟦X⟧) ^ 6) := by
      rw [← map_mul, ← map_mul]; congr 1; ring
    linear_combination M * PowerSeries.X * hX3 - M * PowerSeries.X * hX4 - M * PowerSeries.X ^ 2 * hX6
  -- Step 2: Express (1 + q - q^4*z) * M via Phi_base and Phi_conj
  let a1 : QOmega⟦X⟧ := C (QOmega.omega ^ 2) * X ^ 2
  let t1 : QOmega⟦X⟧ := C QOmega.omega * X
  let a2 : QOmega⟦X⟧ := C QOmega.omega * X ^ 2
  let t2 : QOmega⟦X⟧ := C (QOmega.omega ^ 2) * X
  let PhiB : PowerSeries (QOmega⟦X⟧) := PhiSeries a1 (-a1) (-X ^ 2) t1
  let PhiC : PowerSeries (QOmega⟦X⟧) := PhiSeries a2 (-a2) (-X ^ 2) t2
  have hPhiB : PhiB = (1 - PowerSeries.C (-C QOmega.omega * (X : QOmega⟦X⟧) ^ 3) * PowerSeries.X) * M := by
    dsimp only [PhiB, PhiSeries, M, a1, t1]
    have e1 : C (QOmega.omega ^ 2) * (X : QOmega⟦X⟧) ^ 2 * -(C (QOmega.omega ^ 2) * X ^ 2) * (C QOmega.omega * X) =
        -C (QOmega.omega ^ 2) * X ^ 5 := by
      have h : C (QOmega.omega ^ 2) * C (QOmega.omega ^ 2) * C QOmega.omega = C (QOmega.omega ^ 2) := by
        rw [← map_mul, ← map_mul, hw4]; congr 1; ring
      calc _ = -(C (QOmega.omega ^ 2) * C (QOmega.omega ^ 2) * C QOmega.omega) * X ^ 5 := by ring
        _ = _ := by rw [h]
    have e2 : -(X : QOmega⟦X⟧) ^ 2 * (C QOmega.omega * X) = -C QOmega.omega * X ^ 3 := by ring
    have e3 : C (QOmega.omega ^ 2) * (X : QOmega⟦X⟧) ^ 2 * (C QOmega.omega * X) = X ^ 3 := by
      have h : C (QOmega.omega ^ 2) * C QOmega.omega = (1 : QOmega⟦X⟧) := by rw [← map_mul, mul_comm, hw2, map_one]
      calc _ = (C (QOmega.omega ^ 2) * C QOmega.omega) * X ^ 3 := by ring
        _ = X ^ 3 := by rw [h, one_mul]
    have e4 : -(C (QOmega.omega ^ 2) * (X : QOmega⟦X⟧) ^ 2) * (C QOmega.omega * X) = -X ^ 3 := by
      have h : C (QOmega.omega ^ 2) * C QOmega.omega = (1 : QOmega⟦X⟧) := by rw [← map_mul, mul_comm, hw2, map_one]
      calc _ = -(C (QOmega.omega ^ 2) * C QOmega.omega) * X ^ 3 := by ring
        _ = -X ^ 3 := by rw [h]; ring
    rw [e1, e2, e3, e4]
    have hstep := qPochZ_step (-C QOmega.omega * (X : QOmega⟦X⟧) ^ 3)
    rw [show (X : QOmega⟦X⟧) ^ 2 * (-C QOmega.omega * X ^ 3) = -C QOmega.omega * X ^ 5 by ring] at hstep
    rw [← hstep]; ring
  have hPhiC : PhiC = (1 - PowerSeries.C (-C (QOmega.omega ^ 2) * (X : QOmega⟦X⟧) ^ 3) * PowerSeries.X) * M := by
    dsimp only [PhiC, PhiSeries, M, a2, t2]
    have e1 : C QOmega.omega * (X : QOmega⟦X⟧) ^ 2 * -(C QOmega.omega * X ^ 2) * (C (QOmega.omega ^ 2) * X) =
        -C QOmega.omega * X ^ 5 := by
      have h : C QOmega.omega * C QOmega.omega * C (QOmega.omega ^ 2) = C QOmega.omega := by
        rw [← map_mul, ← map_mul, mul_assoc, hw2, mul_one]
      calc _ = -(C QOmega.omega * C QOmega.omega * C (QOmega.omega ^ 2)) * X ^ 5 := by ring
        _ = _ := by rw [h]
    have e2 : -(X : QOmega⟦X⟧) ^ 2 * (C (QOmega.omega ^ 2) * X) = -C (QOmega.omega ^ 2) * X ^ 3 := by ring
    have e3 : C QOmega.omega * (X : QOmega⟦X⟧) ^ 2 * (C (QOmega.omega ^ 2) * X) = X ^ 3 := by
      have h : C QOmega.omega * C (QOmega.omega ^ 2) = (1 : QOmega⟦X⟧) := by rw [← map_mul, hw2, map_one]
      calc _ = (C QOmega.omega * C (QOmega.omega ^ 2)) * X ^ 3 := by ring
        _ = X ^ 3 := by rw [h, one_mul]
    have e4 : -(C QOmega.omega * (X : QOmega⟦X⟧) ^ 2) * (C (QOmega.omega ^ 2) * X) = -X ^ 3 := by
      have h : C QOmega.omega * C (QOmega.omega ^ 2) = (1 : QOmega⟦X⟧) := by rw [← map_mul, hw2, map_one]
      calc _ = -(C QOmega.omega * C (QOmega.omega ^ 2)) * X ^ 3 := by ring
        _ = -X ^ 3 := by rw [h]; ring
    rw [e1, e2, e3, e4]
    have hstep := qPochZ_step (-C (QOmega.omega ^ 2) * (X : QOmega⟦X⟧) ^ 3)
    rw [show (X : QOmega⟦X⟧) ^ 2 * (-C (QOmega.omega ^ 2) * X ^ 3) = -C (QOmega.omega ^ 2) * X ^ 5 by ring] at hstep
    rw [← hstep]; ring
  have hM_decomp : (1 + PowerSeries.C (X : QOmega⟦X⟧) - PowerSeries.C ((X : QOmega⟦X⟧) ^ 4) * PowerSeries.X) * M =
      PowerSeries.C (C ((1 - QOmega.omega ^ 2) / 3) * (1 - C QOmega.omega * X)) * PhiC -
      PowerSeries.C (C ((1 - QOmega.omega ^ 2) / 3) * (C QOmega.omega * (1 - C (QOmega.omega ^ 2) * X))) * PhiB := by
    rw [hPhiB, hPhiC]
    have hpoly :
        PowerSeries.C (C ((1 - QOmega.omega ^ 2) / 3) * (1 - C QOmega.omega * X)) *
          (1 - PowerSeries.C (-C (QOmega.omega ^ 2) * (X : QOmega⟦X⟧) ^ 3) * PowerSeries.X) -
        PowerSeries.C (C ((1 - QOmega.omega ^ 2) / 3) * (C QOmega.omega * (1 - C (QOmega.omega ^ 2) * X))) *
          (1 - PowerSeries.C (-C QOmega.omega * (X : QOmega⟦X⟧) ^ 3) * PowerSeries.X) =
        1 + PowerSeries.C (X : QOmega⟦X⟧) - PowerSeries.C ((X : QOmega⟦X⟧) ^ 4) * PowerSeries.X := by
      have hw3 : (1 - QOmega.omega ^ 2) / 3 * (1 - QOmega.omega) = 1 := by
        have h3ne : (3 : QOmega) ≠ 0 := by
          intro h; have h1 : (1 + 1 + 1 : QOmega) = 0 := by linear_combination h
          have := congrArg QOmega.re h1; simp at this; norm_num at this
        have hn : (1 - QOmega.omega ^ 2) * (1 - QOmega.omega) = 3 := by
          have := QOmega.omega_sq; have := QOmega.omega_cube; linear_combination -QOmega.omega_sq + QOmega.omega_cube
        calc (1 - QOmega.omega ^ 2) / 3 * (1 - QOmega.omega)
            = ((1 - QOmega.omega ^ 2) * (1 - QOmega.omega)) / 3 := by ring
          _ = 3 / 3 := by rw [hn]
          _ = 1 := div_self h3ne
      have h0 : C ((1 - QOmega.omega ^ 2) / 3) * (1 - C QOmega.omega * X) -
          C ((1 - QOmega.omega ^ 2) / 3) * (C QOmega.omega * (1 - C (QOmega.omega ^ 2) * X)) =
          1 + (X : QOmega⟦X⟧) := by
        have hA : (1 - QOmega.omega ^ 2) / 3 * (1 - QOmega.omega) = 1 := hw3
        have hB : (1 - QOmega.omega ^ 2) / 3 * (-QOmega.omega + QOmega.omega * QOmega.omega ^ 2) = 1 := by
          rw [hw2]; linear_combination hw3
        have hA' : C ((1 - QOmega.omega ^ 2) / 3) * (1 - C QOmega.omega) = (1 : QOmega⟦X⟧) := by
          rw [show (1 : QOmega⟦X⟧) - C QOmega.omega = C (1 - QOmega.omega) by simp, ← map_mul, hA, map_one]
        have hB' : C ((1 - QOmega.omega ^ 2) / 3) * (-C QOmega.omega + C QOmega.omega * C (QOmega.omega ^ 2)) = (1 : QOmega⟦X⟧) := by
          rw [← map_mul, ← map_neg, ← map_add, ← map_mul, hB, map_one]
        linear_combination hA' + X * hB'
      have h1z : C ((1 - QOmega.omega ^ 2) / 3) * (1 - C QOmega.omega * X) * (C (QOmega.omega ^ 2) * (X : QOmega⟦X⟧) ^ 3) -
          C ((1 - QOmega.omega ^ 2) / 3) * (C QOmega.omega * (1 - C (QOmega.omega ^ 2) * X)) * (C QOmega.omega * (X : QOmega⟦X⟧) ^ 3) =
          -(X : QOmega⟦X⟧) ^ 4 := by
        have hC0 : QOmega.omega ^ 2 - QOmega.omega * QOmega.omega = 0 := by ring
        have hC1 : (1 - QOmega.omega ^ 2) / 3 * (-QOmega.omega * QOmega.omega ^ 2 + QOmega.omega * QOmega.omega ^ 2 * QOmega.omega) = -1 := by
          rw [neg_mul, hw2]; linear_combination -hw3
        have hC1' : C ((1 - QOmega.omega ^ 2) / 3) * (-C QOmega.omega * C (QOmega.omega ^ 2) +
            C QOmega.omega * C (QOmega.omega ^ 2) * C QOmega.omega) = (-1 : QOmega⟦X⟧) := by
          have : -C QOmega.omega * C (QOmega.omega ^ 2) + C QOmega.omega * C (QOmega.omega ^ 2) * C QOmega.omega =
              C (-QOmega.omega * QOmega.omega ^ 2 + QOmega.omega * QOmega.omega ^ 2 * QOmega.omega) := by simp
          rw [this, ← map_mul, hC1, map_neg, map_one]
        have hC0' : C (QOmega.omega ^ 2) - C QOmega.omega * C QOmega.omega = (0 : QOmega⟦X⟧) := by
          rw [← map_mul, ← map_sub, hC0, map_zero]
        linear_combination C ((1 - QOmega.omega ^ 2) / 3) * X ^ 3 * hC0' + X ^ 4 * hC1'
      have hP0 := congrArg (PowerSeries.C (R := QOmega⟦X⟧)) h0
      have hP1 := congrArg (PowerSeries.C (R := QOmega⟦X⟧)) h1z
      simp only [map_add, map_sub, map_neg, map_mul, map_one] at hP0 hP1 ⊢
      linear_combination hP0 + PowerSeries.X * hP1
    linear_combination -M * hpoly
  -- Step 3: Apply evalTheta to htele and hM_decomp!
  have hev_lhs : evalTheta ((1 + PowerSeries.C (X : QOmega⟦X⟧) * PowerSeries.X) * G1 +
      PowerSeries.C (X : QOmega⟦X⟧) * substQ2 G1) = evalTheta G1 := by
    have h0 := evalTheta_substQ2_add_X_mul G1
    have hrw : (1 + PowerSeries.C (X : QOmega⟦X⟧) * PowerSeries.X) * G1 + PowerSeries.C (X : QOmega⟦X⟧) * substQ2 G1 =
        G1 + PowerSeries.C (X : QOmega⟦X⟧) * (substQ2 G1 + PowerSeries.X * G1) := by ring
    rw [hrw, evalTheta_add, evalTheta_C_mul, h0, mul_zero, add_zero]
  have hev := congrArg evalTheta (htele.trans hM_decomp)
  rw [hev_lhs, evalTheta_sub, evalTheta_C_mul, evalTheta_C_mul] at hev
  -- Evaluate evalTheta PhiB and evalTheta PhiC via evalTheta_Phi + aqbt!
  have hc2 : constantCoeff (-(X : QOmega⟦X⟧) ^ 2) = 0 := by
    rw [map_neg, map_pow, PowerSeries.constantCoeff_X, zero_pow (by omega), neg_zero]
  have ht1 : constantCoeff t1 = 0 := by dsimp [t1]; rw [map_mul, PowerSeries.constantCoeff_X, mul_zero]
  have ht2 : constantCoeff t2 = 0 := by dsimp [t2]; rw [map_mul, PowerSeries.constantCoeff_X, mul_zero]
  have hqneg2 : qPochQ (-(X : QOmega⟦X⟧) ^ 2) = qPoch (-1 : QOmega) 2 2 := by
    rw [show -(X : QOmega⟦X⟧) ^ 2 = C (-1 : QOmega) * X ^ 2 by simp, qPochQ_eq_qPoch (-1 : QOmega) (by omega)]
  have hPhiB_val : (1 - C (QOmega.omega ^ 2) * X) * evalTheta PhiB = qPoch (-1 : QOmega) 2 2 * V_prod := by
    dsimp only [PhiB]
    rw [evalTheta_Phi a1 (-a1) hc2 ht1, hqneg2, qPochQ_split_qPochQ4 ht1]
    have haq := aqbt a1 ht1 hc2
    have ha1_sq : a1 ^ 2 * t1 = (X : QOmega⟦X⟧) ^ 4 * (C (QOmega.omega ^ 2) * X) := by
      dsimp [a1, t1]
      calc (C (QOmega.omega ^ 2) * X ^ 2) ^ 2 * (C QOmega.omega * X)
          = (C (QOmega.omega ^ 2) * C (QOmega.omega ^ 2) * C QOmega.omega) * X ^ 5 := by ring
        _ = C (QOmega.omega ^ 2) * X ^ 5 := by rw [← map_mul, ← map_mul, hw4]; congr 2; ring
        _ = _ := by ring
    have hstep := qPochQ4_step (u := C (QOmega.omega ^ 2) * (X : QOmega⟦X⟧)) (by
      rw [map_mul, PowerSeries.constantCoeff_X, mul_zero])
    calc (1 - C (QOmega.omega ^ 2) * X) * (qPoch (-1 : QOmega) 2 2 * (qPochQ4 t1 * qPochQ4 (X ^ 2 * t1)) *
            evalAt t1 (twoPhi1T a1 (-a1) hc2))
        = qPoch (-1 : QOmega) 2 2 * ((1 - C (QOmega.omega ^ 2) * X) * (qPochQ4 t1 * evalAt t1 (twoPhi1T a1 (-a1) hc2))) *
            qPochQ4 (X ^ 2 * t1) := by ring
      _ = qPoch (-1 : QOmega) 2 2 * ((1 - C (QOmega.omega ^ 2) * X) * qPochQ4 (X ^ 4 * (C (QOmega.omega ^ 2) * X))) *
            qPochQ4 (X ^ 2 * t1) := by rw [haq, ha1_sq]
      _ = qPoch (-1 : QOmega) 2 2 * qPochQ4 (C (QOmega.omega ^ 2) * X) * qPochQ4 (X ^ 2 * t1) := by rw [hstep]
      _ = qPoch (-1 : QOmega) 2 2 * V_prod := by
          dsimp only [V_prod, t1]
          rw [show C (QOmega.omega ^ 2) * (X : QOmega⟦X⟧) = C (QOmega.omega ^ 2) * X ^ 1 by ring,
              show (X : QOmega⟦X⟧) ^ 2 * (C QOmega.omega * X) = C QOmega.omega * X ^ 3 by ring,
              qPochQ4_eq_qPoch (QOmega.omega ^ 2) (by omega), qPochQ4_eq_qPoch QOmega.omega (by omega), mul_assoc]
  have hPhiC_val : (1 - C QOmega.omega * X) * evalTheta PhiC = qPoch (-1 : QOmega) 2 2 * U_prod := by
    dsimp only [PhiC]
    rw [evalTheta_Phi a2 (-a2) hc2 ht2, hqneg2, qPochQ_split_qPochQ4 ht2]
    have haq := aqbt a2 ht2 hc2
    have ha2_sq : a2 ^ 2 * t2 = (X : QOmega⟦X⟧) ^ 4 * (C QOmega.omega * X) := by
      dsimp [a2, t2]
      calc (C QOmega.omega * X ^ 2) ^ 2 * (C (QOmega.omega ^ 2) * X)
          = (C QOmega.omega * C QOmega.omega * C (QOmega.omega ^ 2)) * X ^ 5 := by ring
        _ = C QOmega.omega * X ^ 5 := by rw [← map_mul, ← map_mul, mul_assoc, hw2, mul_one]
        _ = _ := by ring
    have hstep := qPochQ4_step (u := C QOmega.omega * (X : QOmega⟦X⟧)) (by
      rw [map_mul, PowerSeries.constantCoeff_X, mul_zero])
    calc (1 - C QOmega.omega * X) * (qPoch (-1 : QOmega) 2 2 * (qPochQ4 t2 * qPochQ4 (X ^ 2 * t2)) *
            evalAt t2 (twoPhi1T a2 (-a2) hc2))
        = qPoch (-1 : QOmega) 2 2 * ((1 - C QOmega.omega * X) * (qPochQ4 t2 * evalAt t2 (twoPhi1T a2 (-a2) hc2))) *
            qPochQ4 (X ^ 2 * t2) := by ring
      _ = qPoch (-1 : QOmega) 2 2 * ((1 - C QOmega.omega * X) * qPochQ4 (X ^ 4 * (C QOmega.omega * X))) *
            qPochQ4 (X ^ 2 * t2) := by rw [haq, ha2_sq]
      _ = qPoch (-1 : QOmega) 2 2 * qPochQ4 (C QOmega.omega * X) * qPochQ4 (X ^ 2 * t2) := by rw [hstep]
      _ = qPoch (-1 : QOmega) 2 2 * U_prod := by
          dsimp only [U_prod, t2]
          rw [show C QOmega.omega * (X : QOmega⟦X⟧) = C QOmega.omega * X ^ 1 by ring,
              show (X : QOmega⟦X⟧) ^ 2 * (C (QOmega.omega ^ 2) * X) = C (QOmega.omega ^ 2) * X ^ 3 by ring,
              qPochQ4_eq_qPoch QOmega.omega (by omega), qPochQ4_eq_qPoch (QOmega.omega ^ 2) (by omega), mul_assoc]
  rw [hev]
  calc C ((1 - QOmega.omega ^ 2) / 3) * (1 - C QOmega.omega * X) * evalTheta PhiC -
        C ((1 - QOmega.omega ^ 2) / 3) * (C QOmega.omega * (1 - C (QOmega.omega ^ 2) * X)) * evalTheta PhiB
      = C ((1 - QOmega.omega ^ 2) / 3) * ((1 - C QOmega.omega * X) * evalTheta PhiC) -
        C ((1 - QOmega.omega ^ 2) / 3) * C QOmega.omega * ((1 - C (QOmega.omega ^ 2) * X) * evalTheta PhiB) := by ring
    _ = C ((1 - QOmega.omega ^ 2) / 3) * (qPoch (-1 : QOmega) 2 2 * U_prod) -
        C ((1 - QOmega.omega ^ 2) / 3) * C QOmega.omega * (qPoch (-1 : QOmega) 2 2 * V_prod) := by
        rw [hPhiC_val, hPhiB_val]
    _ = _ := by ring


/-! ## Multiset shift and gap helpers -/

lemma count_map_add_left (k : ℕ) (s : Multiset ℕ) (a : ℕ) :
    (s.map (· + k)).count (a + k) = s.count a :=
  Multiset.count_map_eq_count' (· + k) s (fun _ _ h => Nat.add_right_cancel h) a

lemma count_map_sub_left {k : ℕ} (s : Multiset ℕ) (hs : ∀ x ∈ s, k ≤ x) (a : ℕ) :
    (s.map (· - k)).count a = s.count (a + k) := by
  induction s using Multiset.induction_on with
  | empty => simp
  | @cons x xs ih =>
    have hkx : k ≤ x := hs x (Multiset.mem_cons_self x xs)
    have hxs : ∀ y ∈ xs, k ≤ y := fun y hy => hs y (Multiset.mem_cons_of_mem hy)
    rw [Multiset.map_cons, Multiset.count_cons, Multiset.count_cons, ih hxs]
    congr 1
    by_cases h : a = x - k
    · simp [h]; omega
    · have h2 : a + k ≠ x := by omega
      simp [h, h2]

lemma hasSymmetricConditions_map_add {k : ℕ} (hk : Even k) (s : Multiset ℕ) :
    hasSymmetricConditions (s.map (· + k)) ↔ hasSymmetricConditions s := by
  obtain ⟨m, rfl⟩ := hk
  constructor
  · rintro ⟨h1, h2, h3, h4⟩
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro a ha hmem
      exact h1 (a + (m + m)) (Multiset.mem_map.mpr ⟨a, ha, rfl⟩)
        (Multiset.mem_map.mpr ⟨a + 1, hmem, by omega⟩)
    · intro a ha haodd
      have hodd : Odd (a + (m + m)) := by rcases haodd with ⟨t, ht⟩; exact ⟨t + m, by omega⟩
      simpa [count_map_add_left] using h2 (a + (m + m)) (Multiset.mem_map.mpr ⟨a, ha, rfl⟩) hodd
    · intro a ha haeven
      have heven : Even (a + (m + m)) := by rcases haeven with ⟨t, ht⟩; exact ⟨t + m, by omega⟩
      simpa [count_map_add_left] using h3 (a + (m + m)) (Multiset.mem_map.mpr ⟨a, ha, rfl⟩) heven
    · intro a ha haeven hacnt b hb
      have heven : Even (a + (m + m)) := by rcases haeven with ⟨t, ht⟩; exact ⟨t + m, by omega⟩
      have hacnt' : 2 ≤ (s.map (· + (m + m))).count (a + (m + m)) := by
        simpa [count_map_add_left] using hacnt
      have hsub := h4 (a + (m + m)) (Multiset.mem_map.mpr ⟨a, ha, rfl⟩) heven hacnt'
        (b + (m + m)) (Multiset.mem_map.mpr ⟨b, hb, rfl⟩)
      omega
  · rintro ⟨h1, h2, h3, h4⟩
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro x hx hy
      rcases Multiset.mem_map.mp hx with ⟨a, ha, rfl⟩
      rcases Multiset.mem_map.mp hy with ⟨b, hb, hba⟩
      have : b = a + 1 := by omega
      subst this; exact h1 a ha hb
    · intro x hx hxodd
      rcases Multiset.mem_map.mp hx with ⟨a, ha, rfl⟩
      have hodd : Odd a := by rcases hxodd with ⟨t, ht⟩; exact ⟨t - m, by omega⟩
      simpa [count_map_add_left] using h2 a ha hodd
    · intro x hx hxeven
      rcases Multiset.mem_map.mp hx with ⟨a, ha, rfl⟩
      have heven : Even a := by rcases hxeven with ⟨t, ht⟩; exact ⟨t - m, by omega⟩
      simpa [count_map_add_left] using h3 a ha heven
    · intro x hx hxeven hxcnt y hy
      rcases Multiset.mem_map.mp hx with ⟨a, ha, rfl⟩
      rcases Multiset.mem_map.mp hy with ⟨b, hb, rfl⟩
      have heven : Even a := by rcases hxeven with ⟨t, ht⟩; exact ⟨t - m, by omega⟩
      have hacnt' : 2 ≤ s.count a := by simpa [count_map_add_left] using hxcnt
      have hsub := h4 a ha heven hacnt' b hb
      omega

lemma sum_map_add (k : ℕ) (s : Multiset ℕ) : (s.map (· + k)).sum = s.sum + k * s.card := by
  induction s using Multiset.induction_on with
  | empty => simp
  | @cons x xs ih =>
    rw [Multiset.map_cons, Multiset.sum_cons, Multiset.sum_cons, Multiset.card_cons, ih]
    ring

lemma sum_map_sub {k : ℕ} (s : Multiset ℕ) (hs : ∀ x ∈ s, k ≤ x) :
    (s.map (· - k)).sum + k * s.card = s.sum := by
  induction s using Multiset.induction_on with
  | empty => simp
  | @cons x xs ih =>
    have hkx : k ≤ x := hs x (Multiset.mem_cons_self x xs)
    have hxs : ∀ y ∈ xs, k ≤ y := fun y hy => hs y (Multiset.mem_cons_of_mem hy)
    rw [Multiset.map_cons, Multiset.sum_cons, Multiset.sum_cons, Multiset.card_cons]
    have hih := ih hxs
    have hmul : k * (xs.card + 1) = k * xs.card + k := by ring
    omega

lemma map_sub_map_add (k : ℕ) (s : Multiset ℕ) : (s.map (· + k)).map (· - k) = s := by
  rw [Multiset.map_map]; simp

lemma map_add_map_sub {k : ℕ} (s : Multiset ℕ) (hs : ∀ x ∈ s, k ≤ x) :
    (s.map (· - k)).map (· + k) = s := by
  rw [Multiset.map_map]
  conv_rhs => rw [← Multiset.map_id' s]
  refine Multiset.map_congr rfl fun x hx => ?_
  have := hs x hx
  simp; omega

lemma hasSymmetricConditions_map_sub {k : ℕ} (hk : Even k) {s : Multiset ℕ}
    (hs : ∀ x ∈ s, k ≤ x) (h : hasSymmetricConditions s) :
    hasSymmetricConditions (s.map (· - k)) := by
  rw [← hasSymmetricConditions_map_add hk, map_add_map_sub s hs]
  exact h

lemma hasSymmetricConditions_add_of_gap {r s : Multiset ℕ}
    (hr : hasSymmetricConditions r) (hs : hasSymmetricConditions s)
    (hgap2 : ∀ x ∈ r, ∀ y ∈ s, x + 2 ≤ y)
    (hgap4r : ∀ x ∈ r, Even x → 2 ≤ r.count x → ∀ y ∈ s, x + 4 ≤ y)
    (hgap4s : ∀ x ∈ r, ∀ y ∈ s, Even y → 2 ≤ s.count y → x + 4 ≤ y) :
    hasSymmetricConditions (r + s) := by
  have hdisj : ∀ x ∈ r, x ∉ s := fun x hx hxs => by have := hgap2 x hx x hxs; omega
  have hcr : ∀ x ∈ r, (r + s).count x = r.count x := fun x hx => by
    rw [Multiset.count_add, Multiset.count_eq_zero.mpr (hdisj x hx), add_zero]
  have hcs : ∀ y ∈ s, (r + s).count y = s.count y := fun y hy => by
    rw [Multiset.count_add, Multiset.count_eq_zero.mpr (fun hyr => hdisj y hyr hy), zero_add]
  rcases hr with ⟨hr1, hr2, hr3, hr4⟩
  rcases hs with ⟨hs1, hs2, hs3, hs4⟩
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro a ha hm
    rcases Multiset.mem_add.mp ha with har | has <;> rcases Multiset.mem_add.mp hm with hmr | hms
    · exact hr1 a har hmr
    · have := hgap2 a har (a + 1) hms; omega
    · have := hgap2 (a + 1) hmr a has; omega
    · exact hs1 a has hms
  · intro a ha ho
    rcases Multiset.mem_add.mp ha with har | has
    · rw [hcr a har]; exact hr2 a har ho
    · rw [hcs a has]; exact hs2 a has ho
  · intro a ha he
    rcases Multiset.mem_add.mp ha with har | has
    · rw [hcr a har]; exact hr3 a har he
    · rw [hcs a has]; exact hs3 a has he
  · intro a ha he hc b hb
    rcases Multiset.mem_add.mp ha with har | has <;> rcases Multiset.mem_add.mp hb with hbr | hbs
    · rw [hcr a har] at hc; exact hr4 a har he hc b hbr
    · rw [hcr a har] at hc; have := hgap4r a har he hc b hbs; omega
    · rw [hcs a has] at hc; have := hgap4s b hbr a has he hc; omega
    · rw [hcs a has] at hc; exact hs4 a has he hc b hbs

lemma hasSymmetricConditions_sub {r s : Multiset ℕ} (h : hasSymmetricConditions s) :
    hasSymmetricConditions (s - r) := by
  rcases h with ⟨h1, h2, h3, h4⟩
  have hmem : ∀ x ∈ s - r, x ∈ s :=
    fun x hx => Multiset.mem_of_subset (Multiset.subset_of_le (Multiset.sub_le_self s r)) hx
  have hcnt : ∀ x, (s - r).count x ≤ s.count x := fun x => by
    rw [Multiset.count_sub]; omega
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro a ha hm; exact h1 a (hmem a ha) (hmem (a + 1) hm)
  · intro a ha ho; exact le_trans (hcnt a) (h2 a (hmem a ha) ho)
  · intro a ha he; exact le_trans (hcnt a) (h3 a (hmem a ha) he)
  · intro a ha he hc b hb
    exact h4 a (hmem a ha) he (le_trans hc (hcnt a)) b (hmem b hb)

/-! ## Odd-run and double-even-run bijection (Theorem 3.1) -/

def oddRun (a : ℕ) : ℕ → Multiset ℕ
  | 0 => 0
  | m + 1 => a ::ₘ oddRun (a + 2) m

def dblRun (b : ℕ) : ℕ → Multiset ℕ
  | 0 => 0
  | k + 1 => b ::ₘ b ::ₘ dblRun (b + 4) k

lemma oddRun_card (a m : ℕ) : (oddRun a m).card = m := by
  induction m generalizing a <;> simp [oddRun, *]

lemma dblRun_card (b k : ℕ) : (dblRun b k).card = 2 * k := by
  induction k generalizing b with
  | zero => simp [dblRun]
  | succ k ih => simp [dblRun, ih]; omega

lemma mem_oddRun {a m x : ℕ} : x ∈ oddRun a m ↔ ∃ j < m, x = a + 2 * j := by
  induction m generalizing a with
  | zero => simp [oddRun]
  | succ m ih =>
    rw [oddRun, Multiset.mem_cons, ih]
    constructor
    · rintro (rfl | ⟨j, hj, rfl⟩)
      · exact ⟨0, Nat.succ_pos m, by omega⟩
      · exact ⟨j + 1, Nat.succ_lt_succ hj, by omega⟩
    · rintro ⟨j, hj, rfl⟩
      cases j with
      | zero => left; omega
      | succ j => right; exact ⟨j, Nat.lt_of_succ_lt_succ hj, by omega⟩

lemma mem_dblRun {b k x : ℕ} : x ∈ dblRun b k ↔ ∃ j < k, x = b + 4 * j := by
  induction k generalizing b with
  | zero => simp [dblRun]
  | succ k ih =>
    rw [dblRun, Multiset.mem_cons, Multiset.mem_cons, ih]
    constructor
    · rintro (rfl | rfl | ⟨j, hj, rfl⟩)
      · exact ⟨0, Nat.succ_pos k, by omega⟩
      · exact ⟨0, Nat.succ_pos k, by omega⟩
      · exact ⟨j + 1, Nat.succ_lt_succ hj, by omega⟩
    · rintro ⟨j, hj, rfl⟩
      cases j with
      | zero => left; omega
      | succ j => right; right; exact ⟨j, Nat.lt_of_succ_lt_succ hj, by omega⟩

lemma oddRun_count {a m x : ℕ} :
    (oddRun a m).count x = if ∃ j < m, x = a + 2 * j then 1 else 0 := by
  induction m generalizing a with
  | zero => simp [oddRun]
  | succ m ih =>
    rw [oddRun, Multiset.count_cons, ih]
    by_cases hx : x = a
    · subst hx
      have h1 : ¬ ∃ j < m, x = x + 2 + 2 * j := fun ⟨j, _, h⟩ => by omega
      have h2 : ∃ j < m + 1, x = x + 2 * j := ⟨0, Nat.succ_pos m, by omega⟩
      rw [if_neg h1, if_pos h2]; simp
    · by_cases h1 : ∃ j < m, x = a + 2 + 2 * j
      · have h2 : ∃ j < m + 1, x = a + 2 * j := by
          rcases h1 with ⟨j, hj, rfl⟩; exact ⟨j + 1, Nat.succ_lt_succ hj, by omega⟩
        rw [if_pos h1, if_neg hx, if_pos h2]
      · have h2 : ¬ ∃ j < m + 1, x = a + 2 * j := by
          rintro ⟨j, hj, hxj⟩
          cases j with
          | zero => exact hx (by omega)
          | succ j => exact h1 ⟨j, Nat.lt_of_succ_lt_succ hj, by omega⟩
        rw [if_neg h1, if_neg hx, if_neg h2]

lemma dblRun_count {b k x : ℕ} :
    (dblRun b k).count x = if ∃ j < k, x = b + 4 * j then 2 else 0 := by
  induction k generalizing b with
  | zero => simp [dblRun]
  | succ k ih =>
    rw [dblRun, Multiset.count_cons, Multiset.count_cons, ih]
    by_cases hx : x = b
    · subst hx
      have h1 : ¬ ∃ j < k, x = x + 4 + 4 * j := fun ⟨j, _, h⟩ => by omega
      have h2 : ∃ j < k + 1, x = x + 4 * j := ⟨0, Nat.succ_pos k, by omega⟩
      rw [if_neg h1, if_pos h2]; simp
    · by_cases h1 : ∃ j < k, x = b + 4 + 4 * j
      · have h2 : ∃ j < k + 1, x = b + 4 * j := by
          rcases h1 with ⟨j, hj, rfl⟩; exact ⟨j + 1, Nat.succ_lt_succ hj, by omega⟩
        rw [if_pos h1, if_neg hx, if_pos h2]
      · have h2 : ¬ ∃ j < k + 1, x = b + 4 * j := by
          rintro ⟨j, hj, hxj⟩
          cases j with
          | zero => exact hx (by omega)
          | succ j => exact h1 ⟨j, Nat.lt_of_succ_lt_succ hj, by omega⟩
        rw [if_neg h1, if_neg hx, if_neg h2]

lemma oddRun_sum_two_mul (a k : ℕ) : (oddRun a (2 * k)).sum = (dblRun (a + 1) k).sum := by
  induction k generalizing a with
  | zero => simp [oddRun, dblRun]
  | succ k ih =>
    rw [show 2 * (k + 1) = 2 * k + 1 + 1 by omega]
    have hsplit : oddRun a (2 * k + 1 + 1) = a ::ₘ (a + 2) ::ₘ oddRun (a + 4) (2 * k) := rfl
    rw [hsplit, dblRun, Multiset.sum_cons, Multiset.sum_cons, Multiset.sum_cons, Multiset.sum_cons]
    have hih := ih (a + 4)
    rw [show a + 4 + 1 = a + 1 + 4 by omega] at hih
    omega

lemma oddRun_sum_succ (a k : ℕ) : (oddRun a (2 * k + 1)).sum = a + (dblRun (a + 3) k).sum := by
  have hsplit : oddRun a (2 * k + 1) = a ::ₘ oddRun (a + 2) (2 * k) := rfl
  rw [hsplit, Multiset.sum_cons, oddRun_sum_two_mul, show a + 2 + 1 = a + 3 by omega]

lemma hasSymmetricConditions_oddRun {a : ℕ} (ha : Odd a) (m : ℕ) :
    hasSymmetricConditions (oddRun a m) := by
  rcases ha with ⟨t, rfl⟩
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro x hx hmem
    rcases mem_oddRun.mp hx with ⟨j1, _, rfl⟩
    rcases mem_oddRun.mp hmem with ⟨j2, _, heq⟩
    omega
  · intro x _ _
    rw [oddRun_count]; split_ifs <;> omega
  · intro x hx he
    rcases mem_oddRun.mp hx with ⟨j, _, rfl⟩
    rcases he with ⟨u, hu⟩; omega
  · intro x hx he _
    rcases mem_oddRun.mp hx with ⟨j, _, rfl⟩
    rcases he with ⟨u, hu⟩; omega

lemma hasSymmetricConditions_dblRun {b : ℕ} (hb : Even b) (k : ℕ) :
    hasSymmetricConditions (dblRun b k) := by
  rcases hb with ⟨t, rfl⟩
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro x hx hmem
    rcases mem_dblRun.mp hx with ⟨j1, _, rfl⟩
    rcases mem_dblRun.mp hmem with ⟨j2, _, heq⟩
    omega
  · intro x hx ho
    rcases mem_dblRun.mp hx with ⟨j, _, rfl⟩
    rcases ho with ⟨u, hu⟩; omega
  · intro x _ _
    rw [dblRun_count]; split_ifs <;> omega
  · intro x hx _ _ y hy
    rcases mem_dblRun.mp hx with ⟨j1, _, rfl⟩
    rcases mem_dblRun.mp hy with ⟨j2, _, rfl⟩
    omega

def oddPrefix (bound a : ℕ) (s : Multiset ℕ) : ℕ :=
  if h : a ∈ s ∧ a < bound then 1 + oddPrefix bound (a + 2) s else 0
termination_by bound - a

def dblPrefix (bound b : ℕ) (s : Multiset ℕ) : ℕ :=
  if h : 2 ≤ s.count b ∧ b < bound then 1 + dblPrefix bound (b + 4) s else 0
termination_by bound - b

lemma oddPrefix_spec {bound a : ℕ} {s : Multiset ℕ} (hb : ∀ x ∈ s, x < bound) :
    (∀ j < oddPrefix bound a s, a + 2 * j ∈ s) ∧ a + 2 * oddPrefix bound a s ∉ s := by
  fun_induction oddPrefix bound a s with
  | case1 a h ih =>
    obtain ⟨has, _⟩ := h
    obtain ⟨ih1, ih2⟩ := ih
    refine ⟨fun j hj => ?_, ?_⟩
    · cases j with
      | zero => simpa using has
      | succ j =>
        have := ih1 j (by omega)
        rwa [show a + 2 * (j + 1) = a + 2 + 2 * j by omega]
    · rwa [show a + 2 * (1 + oddPrefix bound (a + 2) s) = a + 2 + 2 * oddPrefix bound (a + 2) s by omega]
  | case2 a h =>
    refine ⟨fun j hj => absurd hj (Nat.not_lt_zero j), ?_⟩
    simp only [mul_zero, add_zero]
    intro has
    exact h ⟨has, hb a has⟩

lemma dblPrefix_spec {bound b : ℕ} {s : Multiset ℕ} (hb : ∀ x ∈ s, x < bound) :
    (∀ j < dblPrefix bound b s, 2 ≤ s.count (b + 4 * j)) ∧
      s.count (b + 4 * dblPrefix bound b s) < 2 := by
  fun_induction dblPrefix bound b s with
  | case1 b h ih =>
    obtain ⟨hcnt, _⟩ := h
    obtain ⟨ih1, ih2⟩ := ih
    refine ⟨fun j hj => ?_, ?_⟩
    · cases j with
      | zero => simpa using hcnt
      | succ j =>
        have := ih1 j (by omega)
        rwa [show b + 4 * (j + 1) = b + 4 + 4 * j by omega]
    · rwa [show b + 4 * (1 + dblPrefix bound (b + 4) s) = b + 4 + 4 * dblPrefix bound (b + 4) s by omega]
  | case2 b h =>
    refine ⟨fun j hj => absurd hj (Nat.not_lt_zero j), ?_⟩
    simp only [mul_zero, add_zero]
    by_contra hge
    have hge2 : 2 ≤ s.count b := Nat.le_of_not_lt hge
    have hbs : b ∈ s := Multiset.count_pos.mp (by omega)
    exact h ⟨hge2, hb b hbs⟩

lemma oddPrefix_eq_of_spec {bound a m : ℕ} {s : Multiset ℕ} (hb : ∀ x ∈ s, x < bound)
    (h1 : ∀ j < m, a + 2 * j ∈ s) (h2 : a + 2 * m ∉ s) : oddPrefix bound a s = m := by
  obtain ⟨s1, s2⟩ := oddPrefix_spec (bound := bound) (a := a) hb
  rcases lt_trichotomy (oddPrefix bound a s) m with hlt | heq | hgt
  · exact absurd (h1 _ hlt) s2
  · exact heq
  · exact absurd (s1 _ hgt) h2

lemma dblPrefix_eq_of_spec {bound b k : ℕ} {s : Multiset ℕ} (hb : ∀ x ∈ s, x < bound)
    (h1 : ∀ j < k, 2 ≤ s.count (b + 4 * j)) (h2 : s.count (b + 4 * k) < 2) :
    dblPrefix bound b s = k := by
  obtain ⟨s1, s2⟩ := dblPrefix_spec (bound := bound) (b := b) hb
  rcases lt_trichotomy (dblPrefix bound b s) k with hlt | heq | hgt
  · have := h1 _ hlt; omega
  · exact heq
  · have := s1 _ hgt; omega

lemma partition_parts_lt {n : ℕ} (p : Nat.Partition n) : ∀ x ∈ p.parts, x < n + 1 := by
  intro x hx
  have hle : x ≤ p.parts.sum := Multiset.le_sum_of_mem hx
  rw [p.parts_sum] at hle; omega

/-! ## Theorem 3.1 bivariate bijection: S1(n, l) ≃ S2(n, l) ⊕ S3(n-1, l-1) -/

private lemma s1_to_rem {n : ℕ} (p : Nat.Partition n) (hp : sumCond1 p) :
    oddRun 1 (oddPrefix (n + 1) 1 p.parts) ≤ p.parts ∧
    (∀ y ∈ p.parts - oddRun 1 (oddPrefix (n + 1) 1 p.parts), 2 * oddPrefix (n + 1) 1 p.parts + 2 ≤ y) ∧
    (p.parts - oddRun 1 (oddPrefix (n + 1) 1 p.parts)).count (2 * oddPrefix (n + 1) 1 p.parts + 2) ≤ 1 := by
  set m := oddPrefix (n + 1) 1 p.parts with hm_def
  obtain ⟨hsym, hc2⟩ := hp
  obtain ⟨h1, h2, _, h4⟩ := hsym
  obtain ⟨hm1, hm2⟩ := oddPrefix_spec (bound := n + 1) (a := 1) (partition_parts_lt p)
  rw [← hm_def] at hm1 hm2
  have hle : oddRun 1 m ≤ p.parts := by
    rw [Multiset.le_iff_count]
    intro x
    rw [oddRun_count]
    split_ifs with hx
    · rcases hx with ⟨j, hj, rfl⟩
      exact Multiset.count_pos.mpr (hm1 j hj)
    · exact Nat.zero_le _
  have hrem_ge : ∀ y ∈ p.parts - oddRun 1 m, 2 * m + 2 ≤ y := by
    intro y hy
    have hyp : y ∈ p.parts := Multiset.mem_of_subset (Multiset.subset_of_le (Multiset.sub_le_self _ _)) hy
    have hypos : 0 < y := p.parts_pos hyp
    by_contra hlt
    have hy_le : y ≤ 2 * m + 1 := by omega
    rcases Nat.even_or_odd y with ⟨t, rfl⟩ | ⟨t, rfl⟩
    · have ht1 : 1 ≤ t := by omega
      have hjm : t - 1 < m := by omega
      have hodd : 1 + 2 * (t - 1) ∈ p.parts := hm1 (t - 1) hjm
      have hcons : 1 + 2 * (t - 1) + 1 = t + t := by omega
      rw [← hcons] at hyp
      exact h1 _ hodd hyp
    · by_cases htm : t = m
      · rw [htm] at hyp
        have : 1 + 2 * m = 2 * m + 1 := by omega
        rw [← this] at hyp; exact hm2 hyp
      · have hjm : t < m := by omega
        have hcnt_p : p.parts.count (2 * t + 1) ≤ 1 := h2 _ hyp ⟨t, rfl⟩
        have hcnt_o : (oddRun 1 m).count (2 * t + 1) = 1 := by
          rw [oddRun_count, if_pos ⟨t, hjm, by omega⟩]
        have hcnt_r : (p.parts - oddRun 1 m).count (2 * t + 1) = 0 := by
          rw [Multiset.count_sub, hcnt_o]; omega
        exact (Multiset.count_ne_zero.mpr hy) hcnt_r
  have hrem_c : (p.parts - oddRun 1 m).count (2 * m + 2) ≤ 1 := by
    rw [Multiset.count_sub]
    have hp_c : p.parts.count (2 * m + 2) ≤ 1 := by
      cases hm_eq : m with
      | zero => simpa using hc2
      | succ m' =>
        by_contra hge
        have hge2 : 2 ≤ p.parts.count (2 * (m' + 1) + 2) := by omega
        have hmem : 2 * (m' + 1) + 2 ∈ p.parts := Multiset.count_pos.mp (by omega)
        have hprev : 1 + 2 * m' ∈ p.parts := hm1 m' (by omega)
        have hforb := h4 _ hmem ⟨m' + 2, by omega⟩ hge2 _ hprev
        omega
    omega
  exact ⟨hle, hrem_ge, hrem_c⟩

private lemma s2_to_rem {n : ℕ} (q : Nat.Partition n) (hq : sumCond2 q) :
    dblRun 2 (dblPrefix (n + 1) 2 q.parts) ≤ q.parts ∧
    (∀ y ∈ q.parts - dblRun 2 (dblPrefix (n + 1) 2 q.parts), 4 * dblPrefix (n + 1) 2 q.parts + 2 ≤ y) ∧
    (q.parts - dblRun 2 (dblPrefix (n + 1) 2 q.parts)).count (4 * dblPrefix (n + 1) 2 q.parts + 2) ≤ 1 := by
  set k := dblPrefix (n + 1) 2 q.parts with hk_def
  obtain ⟨hsym, hno1⟩ := hq
  obtain ⟨h1, _, h3, h4⟩ := hsym
  obtain ⟨hk1, hk2⟩ := dblPrefix_spec (bound := n + 1) (b := 2) (partition_parts_lt q)
  rw [← hk_def] at hk1 hk2
  have hle : dblRun 2 k ≤ q.parts := by
    rw [Multiset.le_iff_count]
    intro x
    rw [dblRun_count]
    split_ifs with hx
    · rcases hx with ⟨j, hj, rfl⟩
      exact hk1 j hj
    · exact Nat.zero_le _
  have hrem_ge : ∀ y ∈ q.parts - dblRun 2 k, 4 * k + 2 ≤ y := by
    intro y hy
    have hyq : y ∈ q.parts := Multiset.mem_of_subset (Multiset.subset_of_le (Multiset.sub_le_self _ _)) hy
    have hypos : 0 < y := q.parts_pos hyq
    by_contra hlt
    have hy1 : y ≠ 1 := fun h => hno1 (h ▸ hyq)
    let j := (y - 2) / 4
    have hj_lt : j < k := by dsimp [j]; omega
    have hcnt2 : 2 ≤ q.parts.count (2 + 4 * j) := hk1 j hj_lt
    have hmem2 : 2 + 4 * j ∈ q.parts := Multiset.count_pos.mp (by omega)
    have hrem : y = 2 + 4 * j ∨ y = 2 + 4 * j + 1 ∨ y = 2 + 4 * j + 2 ∨ y = 2 + 4 * j + 3 := by dsimp [j]; omega
    rcases hrem with h | h | h | h
    · have hle2 : q.parts.count (2 + 4 * j) ≤ 2 := h3 _ hmem2 ⟨2 * j + 1, by omega⟩
      have hcd : (dblRun 2 k).count (2 + 4 * j) = 2 := by rw [dblRun_count, if_pos ⟨j, hj_lt, rfl⟩]
      have hcr : (q.parts - dblRun 2 k).count (2 + 4 * j) = 0 := by rw [Multiset.count_sub, hcd]; omega
      rw [h] at hy
      exact (Multiset.count_ne_zero.mpr hy) hcr
    · rw [h] at hyq; exact h1 _ hmem2 hyq
    · have hf := h4 _ hmem2 ⟨2 * j + 1, by omega⟩ hcnt2 y hyq; omega
    · have hf := h4 _ hmem2 ⟨2 * j + 1, by omega⟩ hcnt2 y hyq; omega
  have hrem_c : (q.parts - dblRun 2 k).count (4 * k + 2) ≤ 1 := by
    rw [Multiset.count_sub]
    have : 2 + 4 * k = 4 * k + 2 := by omega
    rw [← this]; omega
  exact ⟨hle, hrem_ge, hrem_c⟩

private lemma s3_to_rem {n : ℕ} (q : Nat.Partition n) (hq : sumCond3 q) :
    dblRun 4 (dblPrefix (n + 1) 4 q.parts) ≤ q.parts ∧
    (∀ y ∈ q.parts - dblRun 4 (dblPrefix (n + 1) 4 q.parts), 4 * dblPrefix (n + 1) 4 q.parts + 4 ≤ y) ∧
    (q.parts - dblRun 4 (dblPrefix (n + 1) 4 q.parts)).count (4 * dblPrefix (n + 1) 4 q.parts + 4) ≤ 1 := by
  set k := dblPrefix (n + 1) 4 q.parts with hk_def
  obtain ⟨hsym, hno1, hno2, hno3⟩ := hq
  obtain ⟨h1, _, h3, h4⟩ := hsym
  obtain ⟨hk1, hk2⟩ := dblPrefix_spec (bound := n + 1) (b := 4) (partition_parts_lt q)
  rw [← hk_def] at hk1 hk2
  have hle : dblRun 4 k ≤ q.parts := by
    rw [Multiset.le_iff_count]
    intro x
    rw [dblRun_count]
    split_ifs with hx
    · rcases hx with ⟨j, hj, rfl⟩
      exact hk1 j hj
    · exact Nat.zero_le _
  have hrem_ge : ∀ y ∈ q.parts - dblRun 4 k, 4 * k + 4 ≤ y := by
    intro y hy
    have hyq : y ∈ q.parts := Multiset.mem_of_subset (Multiset.subset_of_le (Multiset.sub_le_self _ _)) hy
    have hypos : 0 < y := q.parts_pos hyq
    by_contra hlt
    have hy1 : y ≠ 1 := fun h => hno1 (h ▸ hyq)
    have hy2 : y ≠ 2 := fun h => hno2 (h ▸ hyq)
    have hy3 : y ≠ 3 := fun h => hno3 (h ▸ hyq)
    let j := (y - 4) / 4
    have hj_lt : j < k := by dsimp [j]; omega
    have hcnt2 : 2 ≤ q.parts.count (4 + 4 * j) := hk1 j hj_lt
    have hmem2 : 4 + 4 * j ∈ q.parts := Multiset.count_pos.mp (by omega)
    have hrem : y = 4 + 4 * j ∨ y = 4 + 4 * j + 1 ∨ y = 4 + 4 * j + 2 ∨ y = 4 + 4 * j + 3 := by dsimp [j]; omega
    rcases hrem with h | h | h | h
    · have hle2 : q.parts.count (4 + 4 * j) ≤ 2 := h3 _ hmem2 ⟨2 * j + 2, by omega⟩
      have hcd : (dblRun 4 k).count (4 + 4 * j) = 2 := by rw [dblRun_count, if_pos ⟨j, hj_lt, rfl⟩]
      have hcr : (q.parts - dblRun 4 k).count (4 + 4 * j) = 0 := by rw [Multiset.count_sub, hcd]; omega
      rw [h] at hy
      exact (Multiset.count_ne_zero.mpr hy) hcr
    · rw [h] at hyq; exact h1 _ hmem2 hyq
    · have hf := h4 _ hmem2 ⟨2 * j + 2, by omega⟩ hcnt2 y hyq; omega
    · have hf := h4 _ hmem2 ⟨2 * j + 2, by omega⟩ hcnt2 y hyq; omega
  have hrem_c : (q.parts - dblRun 4 k).count (4 * k + 4) ≤ 1 := by
    rw [Multiset.count_sub]
    have : 4 + 4 * k = 4 * k + 4 := by omega
    rw [← this]; omega
  exact ⟨hle, hrem_ge, hrem_c⟩

abbrev S1Set (n l : ℕ) := {p : Nat.Partition n // sumCond1 p ∧ p.parts.card = l}
abbrev S2Set (n l : ℕ) := {p : Nat.Partition n // sumCond2 p ∧ p.parts.card = l}
abbrev S3Set (n l : ℕ) := {p : Nat.Partition n // sumCond3 p ∧ p.parts.card = l}
abbrev SDSet (n l : ℕ) := {p : Nat.Partition n // sumCond2 p ∧ p.parts.count 2 ≤ 1 ∧ p.parts.card = l}

private lemma sum_eq_add_sub {r s : Multiset ℕ} (hle : r ≤ s) :
    (s - r).sum + r.sum = s.sum := by
  rw [← Multiset.sum_add, Multiset.sub_add_cancel hle]

private lemma card_eq_add_sub {r s : Multiset ℕ} (hle : r ≤ s) :
    (s - r).card + r.card = s.card := by
  rw [← Multiset.card_add, Multiset.sub_add_cancel hle]

private noncomputable def s1ToFun (n l : ℕ) (x : S1Set (n + 1) (l + 1)) :
    S2Set (n + 1) (l + 1) ⊕ S3Set n l :=
    let p := x.1
    have hp : sumCond1 p := x.2.1
    have hcard : p.parts.card = l + 1 := x.2.2
    let m := oddPrefix (n + 1 + 1) 1 p.parts
    let r := p.parts - oddRun 1 m
    have hspec := s1_to_rem p hp
    if hev : m % 2 = 0 then
      let k := m / 2
      have hmk : m = 2 * k := by omega
      let s := dblRun 2 k + r
      have hs_pos : ∀ {x}, x ∈ s → 0 < x := by
        intro x hx
        rcases Multiset.mem_add.mp hx with h | h
        · rcases mem_dblRun.mp h with ⟨j, _, rfl⟩; omega
        · have := hspec.2.1 x h; omega
      have hs_sum : s.sum = n + 1 := by
        dsimp only [s, r]
        rw [Multiset.sum_add, ← oddRun_sum_two_mul 1 k, ← hmk, add_comm,
            sum_eq_add_sub hspec.1, p.parts_sum]
      have hs_card : s.card = l + 1 := by
        have htot : (p.parts - oddRun 1 m).card + (oddRun 1 m).card = l + 1 := by
          rw [card_eq_add_sub hspec.1, hcard]
        dsimp only [s, r]
        rw [Multiset.card_add, dblRun_card]
        rw [oddRun_card] at htot
        omega
      have hs_sym : hasSymmetricConditions s :=
        hasSymmetricConditions_add_of_gap
          (hasSymmetricConditions_dblRun ⟨1, rfl⟩ k)
          (hasSymmetricConditions_sub hp.1)
          (fun x hx y hy => by rcases mem_dblRun.mp hx with ⟨j, hj, rfl⟩; have h1 := hspec.2.1 y hy; dsimp only [m, k] at *; omega)
          (fun x hx _ _ y hy => by rcases mem_dblRun.mp hx with ⟨j, hj, rfl⟩; have h1 := hspec.2.1 y hy; dsimp only [m, k] at *; omega)
          (fun x hx y hy _ _ => by rcases mem_dblRun.mp hx with ⟨j, hj, rfl⟩; have h1 := hspec.2.1 y hy; dsimp only [m, k] at *; omega)
      have hs_no1 : 1 ∉ s := by
        intro h1
        rcases Multiset.mem_add.mp h1 with h | h
        · rcases mem_dblRun.mp h with ⟨j, _, heq⟩; omega
        · have := hspec.2.1 1 h; omega
      Sum.inl ⟨⟨s, hs_pos, hs_sum⟩, ⟨hs_sym, hs_no1⟩, hs_card⟩
    else
      let k := m / 2
      have hmk : m = 2 * k + 1 := by omega
      let s := dblRun 4 k + r
      have hs_pos : ∀ {x}, x ∈ s → 0 < x := by
        intro x hx
        rcases Multiset.mem_add.mp hx with h | h
        · rcases mem_dblRun.mp h with ⟨j, _, rfl⟩; omega
        · have := hspec.2.1 x h; omega
      have hs_sum : s.sum = n := by
        have htot : (p.parts - oddRun 1 m).sum + (oddRun 1 m).sum = n + 1 := by
          rw [sum_eq_add_sub hspec.1, p.parts_sum]
        have ho : (oddRun 1 m).sum = 1 + (dblRun 4 k).sum := by
          rw [hmk, oddRun_sum_succ]
        dsimp only [s, r]
        rw [Multiset.sum_add]
        omega
      have hs_card : s.card = l := by
        have htot : (p.parts - oddRun 1 m).card + (oddRun 1 m).card = l + 1 := by
          rw [card_eq_add_sub hspec.1, hcard]
        dsimp only [s, r]
        rw [Multiset.card_add, dblRun_card]
        rw [oddRun_card] at htot
        omega
      have hs_sym : hasSymmetricConditions s :=
        hasSymmetricConditions_add_of_gap
          (hasSymmetricConditions_dblRun ⟨2, rfl⟩ k)
          (hasSymmetricConditions_sub hp.1)
          (fun x hx y hy => by rcases mem_dblRun.mp hx with ⟨j, hj, rfl⟩; have h1 := hspec.2.1 y hy; dsimp only [m, k] at *; omega)
          (fun x hx _ _ y hy => by rcases mem_dblRun.mp hx with ⟨j, hj, rfl⟩; have h1 := hspec.2.1 y hy; dsimp only [m, k] at *; omega)
          (fun x hx y hy _ _ => by rcases mem_dblRun.mp hx with ⟨j, hj, rfl⟩; have h1 := hspec.2.1 y hy; dsimp only [m, k] at *; omega)
      have hs_no123 : 1 ∉ s ∧ 2 ∉ s ∧ 3 ∉ s := by
        have hm1 : 1 ≤ m := by dsimp only [m] at *; omega
        refine ⟨?_, ?_, ?_⟩ <;> intro h <;> rcases Multiset.mem_add.mp h with h | h
        · rcases mem_dblRun.mp h with ⟨j, _, heq⟩; omega
        · have h1 := hspec.2.1 1 h; dsimp only [m] at *; omega
        · rcases mem_dblRun.mp h with ⟨j, _, heq⟩; omega
        · have h1 := hspec.2.1 2 h; dsimp only [m] at *; omega
        · rcases mem_dblRun.mp h with ⟨j, _, heq⟩; omega
        · have h1 := hspec.2.1 3 h; dsimp only [m] at *; omega
      Sum.inr ⟨⟨s, hs_pos, hs_sum⟩, ⟨hs_sym, hs_no123⟩, hs_card⟩

private noncomputable def s1InvFun (n l : ℕ) (x : S2Set (n + 1) (l + 1) ⊕ S3Set n l) :
    S1Set (n + 1) (l + 1) :=
  Sum.elim
    (fun y =>
      let q := y.1
      have hq : sumCond2 q := y.2.1
      have hcard : q.parts.card = l + 1 := y.2.2
      let k := dblPrefix (n + 1 + 1) 2 q.parts
      let r := q.parts - dblRun 2 k
      have hspec := s2_to_rem q hq
      let s := oddRun 1 (2 * k) + r
      have hs_pos : ∀ {y}, y ∈ s → 0 < y := by
        intro y hy
        rcases Multiset.mem_add.mp hy with h | h
        · rcases mem_oddRun.mp h with ⟨j, _, rfl⟩; omega
        · have := hspec.2.1 y h; omega
      have hs_sum : s.sum = n + 1 := by
        dsimp only [s, r]
        rw [Multiset.sum_add, oddRun_sum_two_mul 1 k, add_comm,
            sum_eq_add_sub hspec.1, q.parts_sum]
      have hs_card : s.card = l + 1 := by
        have htot : (q.parts - dblRun 2 k).card + (dblRun 2 k).card = l + 1 := by
          rw [card_eq_add_sub hspec.1, hcard]
        dsimp only [s, r]
        rw [Multiset.card_add, oddRun_card]
        rw [dblRun_card] at htot; omega
      have hs_sym : hasSymmetricConditions s :=
        hasSymmetricConditions_add_of_gap
          (hasSymmetricConditions_oddRun ⟨0, rfl⟩ (2 * k))
          (hasSymmetricConditions_sub hq.1)
          (fun a ha y hy => by rcases mem_oddRun.mp ha with ⟨j, hj, rfl⟩; have h1 := hspec.2.1 y hy; dsimp only [k] at *; omega)
          (fun a ha he _ _ _ => by rcases mem_oddRun.mp ha with ⟨j, _, rfl⟩; rcases he with ⟨u, hu⟩; omega)
          (fun a ha y hy he hcy => by
            rcases mem_oddRun.mp ha with ⟨j, hj, rfl⟩
            have hge := hspec.2.1 y hy
            have hc := hspec.2.2
            have hne1 : y ≠ 4 * k + 2 := by intro h; rw [h] at hcy; dsimp only [k, r] at *; omega
            have hne2 : y ≠ 4 * k + 3 := by rcases he with ⟨u, hu⟩; omega
            dsimp only [k] at *; omega)
      have hs_c2 : s.count 2 ≤ 1 := by
        dsimp only [s, r]
        rw [Multiset.count_add]
        have h0 : (oddRun 1 (2 * k)).count 2 = 0 := by
          rw [oddRun_count, if_neg]; rintro ⟨j, _, h⟩; omega
        rw [h0, zero_add]
        have hc := hspec.2.2
        have hge := hspec.2.1
        cases hk_eq : k with
        | zero =>
          dsimp only [k] at hk_eq
          rw [hk_eq] at hc; simpa using hc
        | succ k' =>
          have hnot : 2 ∉ q.parts - dblRun 2 (k' + 1) := fun h => by
            dsimp only [k] at hk_eq
            have h1 := hge 2 (hk_eq.symm ▸ h); omega
          rw [Multiset.count_eq_zero.mpr hnot]; omega
      ⟨⟨s, hs_pos, hs_sum⟩, ⟨hs_sym, hs_c2⟩, hs_card⟩)
    (fun y =>
      let q := y.1
      have hq : sumCond3 q := y.2.1
      have hcard : q.parts.card = l := y.2.2
      let k := dblPrefix (n + 1) 4 q.parts
      let r := q.parts - dblRun 4 k
      have hspec := s3_to_rem q hq
      let s := oddRun 1 (2 * k + 1) + r
      have hs_pos : ∀ {y}, y ∈ s → 0 < y := by
        intro y hy
        rcases Multiset.mem_add.mp hy with h | h
        · rcases mem_oddRun.mp h with ⟨j, _, rfl⟩; omega
        · have := hspec.2.1 y h; omega
      have hs_sum : s.sum = n + 1 := by
        dsimp only [s, r]
        rw [Multiset.sum_add, oddRun_sum_succ 1 k, show (1 : ℕ) + 3 = 4 by rfl]
        have htot : (q.parts - dblRun 4 k).sum + (dblRun 4 k).sum = n := by
          rw [sum_eq_add_sub hspec.1, q.parts_sum]
        omega
      have hs_card : s.card = l + 1 := by
        dsimp only [s, r]
        rw [Multiset.card_add, oddRun_card]
        have htot : (q.parts - dblRun 4 k).card + (dblRun 4 k).card = l := by
          rw [card_eq_add_sub hspec.1, hcard]
        rw [dblRun_card] at htot; omega
      have hs_sym : hasSymmetricConditions s :=
        hasSymmetricConditions_add_of_gap
          (hasSymmetricConditions_oddRun ⟨0, rfl⟩ (2 * k + 1))
          (hasSymmetricConditions_sub hq.1)
          (fun a ha y hy => by rcases mem_oddRun.mp ha with ⟨j, hj, rfl⟩; have h1 := hspec.2.1 y hy; dsimp only [k] at *; omega)
          (fun a ha he _ _ _ => by rcases mem_oddRun.mp ha with ⟨j, _, rfl⟩; rcases he with ⟨u, hu⟩; omega)
          (fun a ha y hy he hcy => by
            rcases mem_oddRun.mp ha with ⟨j, hj, rfl⟩
            have hge := hspec.2.1 y hy
            have hc := hspec.2.2
            have hne1 : y ≠ 4 * k + 4 := by intro h; rw [h] at hcy; dsimp only [k, r] at *; omega
            have hne2 : y ≠ 4 * k + 5 := by rcases he with ⟨u, hu⟩; omega
            dsimp only [k] at *; omega)
      have hs_c2 : s.count 2 ≤ 1 := by
        dsimp only [s, r]
        rw [Multiset.count_add]
        have h0 : (oddRun 1 (2 * k + 1)).count 2 = 0 := by
          rw [oddRun_count, if_neg]; rintro ⟨j, _, h⟩; omega
        have h1 : 2 ∉ q.parts - dblRun 4 k := fun h => by have := hspec.2.1 2 h; omega
        rw [h0, Multiset.count_eq_zero.mpr h1]; omega
      ⟨⟨s, hs_pos, hs_sum⟩, ⟨hs_sym, hs_c2⟩, hs_card⟩)
    x

private lemma s1ToFun_left_inv (n l : ℕ) : Function.LeftInverse (s1InvFun n l) (s1ToFun n l) := by
    rintro ⟨p, hp, hcard⟩
    dsimp only [s1ToFun]
    set m := oddPrefix (n + 1 + 1) 1 p.parts with hm_def
    have hspec := s1_to_rem p hp
    rw [← hm_def] at hspec
    split_ifs with hev
    · set k := m / 2
      have hmk : m = 2 * k := by omega
      ext1; apply Nat.Partition.ext
      dsimp only [s1InvFun, Sum.elim]
      have hpref : dblPrefix (n + 1 + 1) 2 (dblRun 2 k + (p.parts - oddRun 1 m)) = k := by
        apply dblPrefix_eq_of_spec
        · intro x hx
          have hle : x ≤ (dblRun 2 k + (p.parts - oddRun 1 m)).sum := Multiset.le_sum_of_mem hx
          have hsum : (dblRun 2 k + (p.parts - oddRun 1 m)).sum = n + 1 := by
            rw [Multiset.sum_add, ← oddRun_sum_two_mul 1 k, ← hmk, add_comm,
                sum_eq_add_sub hspec.1, p.parts_sum]
          omega
        · intro j hj
          rw [Multiset.count_add, dblRun_count, if_pos ⟨j, hj, rfl⟩]; omega
        · rw [Multiset.count_add, dblRun_count, if_neg (by rintro ⟨j, hj, h⟩; omega), zero_add]
          have : 2 + 4 * k = 2 * m + 2 := by omega
          rw [this]; have := hspec.2.2; omega
      rw [hpref, add_tsub_cancel_left, ← hmk, add_comm, Multiset.sub_add_cancel hspec.1]
    · set k := m / 2
      have hmk : m = 2 * k + 1 := by omega
      ext1; apply Nat.Partition.ext
      dsimp only [s1InvFun, Sum.elim]
      have hpref : dblPrefix (n + 1) 4 (dblRun 4 k + (p.parts - oddRun 1 m)) = k := by
        apply dblPrefix_eq_of_spec
        · intro x hx
          have hle : x ≤ (dblRun 4 k + (p.parts - oddRun 1 m)).sum := Multiset.le_sum_of_mem hx
          have htot : (p.parts - oddRun 1 m).sum + (oddRun 1 m).sum = n + 1 := by
            rw [sum_eq_add_sub hspec.1, p.parts_sum]
          have ho : (oddRun 1 m).sum = 1 + (dblRun 4 k).sum := by rw [hmk, oddRun_sum_succ]
          rw [Multiset.sum_add] at hle; omega
        · intro j hj
          rw [Multiset.count_add, dblRun_count, if_pos ⟨j, hj, rfl⟩]; omega
        · rw [Multiset.count_add, dblRun_count, if_neg (by rintro ⟨j, hj, h⟩; omega), zero_add]
          have : 4 + 4 * k = 2 * m + 2 := by omega
          rw [this]; have := hspec.2.2; omega
      rw [hpref, add_tsub_cancel_left, ← hmk, add_comm, Multiset.sub_add_cancel hspec.1]

private lemma s1ToFun_right_inv (n l : ℕ) : Function.RightInverse (s1InvFun n l) (s1ToFun n l) := by
    rintro (⟨q, hq, hcard⟩ | ⟨q, hq, hcard⟩)
    · dsimp only [s1InvFun, s1ToFun, Sum.elim]
      set k := dblPrefix (n + 1 + 1) 2 q.parts with hk_def
      have hspec := s2_to_rem q hq
      rw [← hk_def] at hspec
      have hpref : oddPrefix (n + 1 + 1) 1 (oddRun 1 (2 * k) + (q.parts - dblRun 2 k)) = 2 * k := by
        apply oddPrefix_eq_of_spec
        · intro x hx
          have hle : x ≤ (oddRun 1 (2 * k) + (q.parts - dblRun 2 k)).sum := Multiset.le_sum_of_mem hx
          rw [Multiset.sum_add, oddRun_sum_two_mul 1 k, add_comm,
              sum_eq_add_sub hspec.1, q.parts_sum] at hle
          omega
        · intro j hj
          exact Multiset.mem_add.mpr (Or.inl (mem_oddRun.mpr ⟨j, hj, rfl⟩))
        · intro hm
          rcases Multiset.mem_add.mp hm with h | h
          · rcases mem_oddRun.mp h with ⟨j, hj, heq⟩; omega
          · have := hspec.2.1 _ h; omega
      split_ifs with hev'
      · congr 1; ext1; apply Nat.Partition.ext
        dsimp only
        rw [hpref, show 2 * k / 2 = k by omega, add_tsub_cancel_left, add_comm,
            Multiset.sub_add_cancel hspec.1]
      · exfalso; rw [hpref] at hev'; omega
    · dsimp only [s1InvFun, s1ToFun, Sum.elim]
      set k := dblPrefix (n + 1) 4 q.parts with hk_def
      have hspec := s3_to_rem q hq
      rw [← hk_def] at hspec
      have hpref : oddPrefix (n + 1 + 1) 1 (oddRun 1 (2 * k + 1) + (q.parts - dblRun 4 k)) = 2 * k + 1 := by
        apply oddPrefix_eq_of_spec
        · intro x hx
          have hle : x ≤ (oddRun 1 (2 * k + 1) + (q.parts - dblRun 4 k)).sum := Multiset.le_sum_of_mem hx
          rw [Multiset.sum_add, oddRun_sum_succ 1 k, show (1 : ℕ) + 3 = 4 by rfl] at hle
          have htot : (q.parts - dblRun 4 k).sum + (dblRun 4 k).sum = n := by
            rw [sum_eq_add_sub hspec.1, q.parts_sum]
          omega
        · intro j hj
          exact Multiset.mem_add.mpr (Or.inl (mem_oddRun.mpr ⟨j, hj, rfl⟩))
        · intro hm
          rcases Multiset.mem_add.mp hm with h | h
          · rcases mem_oddRun.mp h with ⟨j, hj, heq⟩; omega
          · have := hspec.2.1 _ h; omega
      split_ifs with hev'
      · exfalso; rw [hpref] at hev'; omega
      · congr 1; ext1; apply Nat.Partition.ext
        dsimp only
        rw [hpref, show (2 * k + 1) / 2 = k by omega, add_tsub_cancel_left, add_comm,
            Multiset.sub_add_cancel hspec.1]

noncomputable def s1EquivSucc (n l : ℕ) :
    S1Set (n + 1) (l + 1) ≃ S2Set (n + 1) (l + 1) ⊕ S3Set n l where
  toFun := s1ToFun n l
  invFun := s1InvFun n l
  left_inv := s1ToFun_left_inv n l
  right_inv := s1ToFun_right_inv n l

/-! ## Elementary shift bijections for B(x) recurrence -/

noncomputable def s3EquivS2 (n l : ℕ) : S3Set (n + 2 * l) l ≃ S2Set n l where
  toFun := fun ⟨p, ⟨hsym, h1, h2, h3⟩, hcard⟩ =>
    have hge4 : ∀ x ∈ p.parts, 4 ≤ x := fun x hx => by
      have hp := p.parts_pos hx
      have : x ≠ 1 := fun h => h1 (h ▸ hx)
      have : x ≠ 2 := fun h => h2 (h ▸ hx)
      have : x ≠ 3 := fun h => h3 (h ▸ hx)
      omega
    ⟨⟨p.parts.map (· - 2),
      fun {x} hx => by rcases Multiset.mem_map.mp hx with ⟨a, ha, rfl⟩; have := hge4 a ha; omega,
      by have := sum_map_sub (k := 2) p.parts (fun x hx => by have := hge4 x hx; omega)
         rw [p.parts_sum, hcard] at this; omega⟩,
     ⟨hasSymmetricConditions_map_sub ⟨1, rfl⟩ (fun x hx => by have := hge4 x hx; omega) hsym,
      fun hmem => by rcases Multiset.mem_map.mp hmem with ⟨a, ha, heq⟩; have := hge4 a ha; omega⟩,
     by rw [Multiset.card_map, hcard]⟩
  invFun := fun ⟨q, ⟨hsym, h1⟩, hcard⟩ =>
    have hge2 : ∀ x ∈ q.parts, 2 ≤ x := fun x hx => by
      have hp := q.parts_pos hx
      have : x ≠ 1 := fun h => h1 (h ▸ hx)
      omega
    ⟨⟨q.parts.map (· + 2),
      fun {x} hx => by rcases Multiset.mem_map.mp hx with ⟨a, ha, rfl⟩; omega,
      by rw [sum_map_add, q.parts_sum, hcard]⟩,
     ⟨(hasSymmetricConditions_map_add ⟨1, rfl⟩ q.parts).mpr hsym,
      fun h => by rcases Multiset.mem_map.mp h with ⟨a, ha, heq⟩; have := hge2 a ha; omega,
      fun h => by rcases Multiset.mem_map.mp h with ⟨a, ha, heq⟩; have := hge2 a ha; omega,
      fun h => by rcases Multiset.mem_map.mp h with ⟨a, ha, heq⟩; have := hge2 a ha; omega⟩,
     by rw [Multiset.card_map, hcard]⟩
  left_inv := fun ⟨p, ⟨_, h1, h2, h3⟩, _⟩ => by
    ext1; apply Nat.Partition.ext; dsimp only
    exact map_add_map_sub p.parts (fun x hx => by
      have hp := p.parts_pos hx
      have : x ≠ 1 := fun h => h1 (h ▸ hx)
      have : x ≠ 2 := fun h => h2 (h ▸ hx)
      have : x ≠ 3 := fun h => h3 (h ▸ hx)
      omega)
  right_inv := fun ⟨q, ⟨_, _⟩, _⟩ => by
    ext1; apply Nat.Partition.ext; exact map_sub_map_add 2 q.parts

private lemma s3_empty_of_lt {n l : ℕ} (h : n < 2 * l) : IsEmpty (S3Set n l) := by
  refine ⟨fun ⟨p, ⟨_, h1, h2, h3⟩, hcard⟩ => ?_⟩
  have hge4 : ∀ x ∈ p.parts, 4 ≤ x := fun x hx => by
    have hp := p.parts_pos hx
    have : x ≠ 1 := fun h => h1 (h ▸ hx)
    have : x ≠ 2 := fun h => h2 (h ▸ hx)
    have : x ≠ 3 := fun h => h3 (h ▸ hx)
    omega
  have hsum : 4 * p.parts.card ≤ p.parts.sum := by
    have := Multiset.card_nsmul_le_sum (s := p.parts) (a := 4) hge4
    simpa [smul_eq_mul, mul_comm] using this
  rw [p.parts_sum, hcard] at hsum; omega

private noncomputable def s2_dbl2_equiv (n l : ℕ) :
    {p : Nat.Partition (n + 4 * l + 4) // sumCond2 p ∧ 2 ≤ p.parts.count 2 ∧ p.parts.card = l + 2} ≃
      S2Set n l where
  toFun := fun ⟨p, ⟨hsym, hno1⟩, hc2, hcard⟩ =>
    have hle : ({2, 2} : Multiset ℕ) ≤ p.parts := by
      rw [Multiset.le_iff_count]; intro x
      by_cases hx : x = 2
      · subst hx; simp [hc2]
      · simp [hx]
    have hc2_eq : p.parts.count 2 = 2 := by
      have := hsym.2.2.1 2 (Multiset.count_pos.mp (by omega)) ⟨1, rfl⟩; omega
    have hge6 : ∀ x ∈ p.parts - {2, 2}, 6 ≤ x := fun x hx => by
      have hxp : x ∈ p.parts := Multiset.mem_of_subset (Multiset.subset_of_le (Multiset.sub_le_self _ _)) hx
      have hxpos := p.parts_pos hxp
      have hx1 : x ≠ 1 := fun h => hno1 (h ▸ hxp)
      have hx2 : x ≠ 2 := fun h => by
        subst h
        have h0 : (p.parts - {2, 2}).count 2 = 0 := by rw [Multiset.count_sub]; simp [hc2_eq]
        exact (Multiset.count_ne_zero.mpr hx) h0
      have hx3 : x ≠ 3 := fun h => by subst h; exact hsym.1 2 (Multiset.count_pos.mp (by omega)) hxp
      have hf := hsym.2.2.2 2 (Multiset.count_pos.mp (by omega)) ⟨1, rfl⟩ hc2 x hxp
      omega
    have hrcard : (p.parts - {2, 2}).card = l := by
      have h1 := card_eq_add_sub hle; rw [hcard] at h1
      have h2 : ({2, 2} : Multiset ℕ).card = 2 := rfl
      rw [h2] at h1; omega
    have hrsum : (p.parts - {2, 2}).sum = n + 4 * l := by
      have h1 := sum_eq_add_sub hle; rw [p.parts_sum] at h1
      have h2 : ({2, 2} : Multiset ℕ).sum = 4 := rfl
      rw [h2] at h1; omega
    ⟨⟨(p.parts - {2, 2}).map (· - 4),
      fun {x} hx => by rcases Multiset.mem_map.mp hx with ⟨a, ha, rfl⟩; have := hge6 a ha; omega,
      by have := sum_map_sub (k := 4) (p.parts - {2, 2}) (fun x hx => by have := hge6 x hx; omega)
         rw [hrsum, hrcard] at this; omega⟩,
     ⟨hasSymmetricConditions_map_sub ⟨2, rfl⟩ (fun x hx => by have := hge6 x hx; omega)
        (hasSymmetricConditions_sub hsym),
      fun h => by rcases Multiset.mem_map.mp h with ⟨a, ha, heq⟩; have := hge6 a ha; omega⟩,
     by rw [Multiset.card_map, hrcard]⟩
  invFun := fun ⟨q, ⟨hsym, hno1⟩, hcard⟩ =>
    have hge2 : ∀ x ∈ q.parts, 2 ≤ x := fun x hx => by
      have := q.parts_pos hx; have : x ≠ 1 := fun h => hno1 (h ▸ hx); omega
    let s : Multiset ℕ := {2, 2} + q.parts.map (· + 4)
    have hs_pos : ∀ {x}, x ∈ s → 0 < x := fun {x} hx => by
      rcases Multiset.mem_add.mp hx with h | h
      · simp at h; omega
      · rcases Multiset.mem_map.mp h with ⟨a, _, rfl⟩; omega
    have hs_sum : s.sum = n + 4 * l + 4 := by
      dsimp only [s]; rw [Multiset.sum_add, sum_map_add, q.parts_sum, hcard]; simp; omega
    have hs_sym : hasSymmetricConditions s :=
      hasSymmetricConditions_add_of_gap
        (by simpa [dblRun] using hasSymmetricConditions_dblRun ⟨1, rfl⟩ 1)
        ((hasSymmetricConditions_map_add ⟨2, rfl⟩ q.parts).mpr hsym)
        (fun x hx y hy => by simp at hx; rcases Multiset.mem_map.mp hy with ⟨a, ha, rfl⟩; have := hge2 a ha; omega)
        (fun x hx _ _ y hy => by simp at hx; rcases Multiset.mem_map.mp hy with ⟨a, ha, rfl⟩; have := hge2 a ha; omega)
        (fun x hx y hy _ _ => by simp at hx; rcases Multiset.mem_map.mp hy with ⟨a, ha, rfl⟩; have := hge2 a ha; omega)
    have hs_no1 : 1 ∉ s := fun h => by
      rcases Multiset.mem_add.mp h with h | h
      · simp at h
      · rcases Multiset.mem_map.mp h with ⟨a, _, heq⟩; omega
    have hs_c2 : 2 ≤ s.count 2 := by
      dsimp only [s]; rw [Multiset.count_add]; simp
    have hs_card : s.card = l + 2 := by
      dsimp only [s]; rw [Multiset.card_add, Multiset.card_map, hcard]; simp; omega
    ⟨⟨s, hs_pos, hs_sum⟩, ⟨hs_sym, hs_no1⟩, hs_c2, hs_card⟩
  left_inv := fun ⟨p, ⟨hsym, hno1⟩, hc2, _⟩ => by
    ext1; apply Nat.Partition.ext; dsimp only
    have hle : ({2, 2} : Multiset ℕ) ≤ p.parts := by
      rw [Multiset.le_iff_count]; intro x
      by_cases hx : x = 2
      · subst hx; simp [hc2]
      · simp [hx]
    have hc2_eq : p.parts.count 2 = 2 := by
      have := hsym.2.2.1 2 (Multiset.count_pos.mp (by omega)) ⟨1, rfl⟩; omega
    have hge4 : ∀ x ∈ p.parts - {2, 2}, 4 ≤ x := fun x hx => by
      have hxp : x ∈ p.parts := Multiset.mem_of_subset (Multiset.subset_of_le (Multiset.sub_le_self _ _)) hx
      have hxpos := p.parts_pos hxp
      have hx1 : x ≠ 1 := fun h => hno1 (h ▸ hxp)
      have hx2 : x ≠ 2 := fun h => by
        subst h
        have h0 : (p.parts - {2, 2}).count 2 = 0 := by rw [Multiset.count_sub]; simp [hc2_eq]
        exact (Multiset.count_ne_zero.mpr hx) h0
      have hx3 : x ≠ 3 := fun h => by subst h; exact hsym.1 2 (Multiset.count_pos.mp (by omega)) hxp
      omega
    rw [map_add_map_sub _ hge4, add_comm, Multiset.sub_add_cancel hle]
  right_inv := fun ⟨q, ⟨_, _⟩, _⟩ => by
    ext1; apply Nat.Partition.ext
    change ((({2, 2} + q.parts.map (· + 4)) - {2, 2}).map (· - 4)) = q.parts
    rw [add_tsub_cancel_left, map_sub_map_add]

private lemma s2_dbl2_empty_of_lt {n l : ℕ} (h : l < 2 ∨ n < 4 * l - 4) :
    IsEmpty {p : Nat.Partition n // sumCond2 p ∧ 2 ≤ p.parts.count 2 ∧ p.parts.card = l} := by
  refine ⟨fun ⟨p, ⟨hsym, hno1⟩, hc2, hcard⟩ => ?_⟩
  have hle : ({2, 2} : Multiset ℕ) ≤ p.parts := by
    rw [Multiset.le_iff_count]; intro x
    by_cases hx : x = 2
    · subst hx; simp [hc2]
    · simp [hx]
  have hrcard := card_eq_add_sub hle
  have hpair_c : ({2, 2} : Multiset ℕ).card = 2 := rfl
  rw [hcard, hpair_c] at hrcard
  have hl2 : 2 ≤ l := by omega
  have hc2_eq : p.parts.count 2 = 2 := by
    have := hsym.2.2.1 2 (Multiset.count_pos.mp (by omega)) ⟨1, rfl⟩; omega
  have hge6 : ∀ x ∈ p.parts - {2, 2}, 6 ≤ x := fun x hx => by
    have hxp : x ∈ p.parts := Multiset.mem_of_subset (Multiset.subset_of_le (Multiset.sub_le_self _ _)) hx
    have hxpos := p.parts_pos hxp
    have hx1 : x ≠ 1 := fun h => hno1 (h ▸ hxp)
    have hx2 : x ≠ 2 := fun h => by
      subst h
      have h0 : (p.parts - {2, 2}).count 2 = 0 := by rw [Multiset.count_sub]; simp [hc2_eq]
      exact (Multiset.count_ne_zero.mpr hx) h0
    have hx3 : x ≠ 3 := fun h => by subst h; exact hsym.1 2 (Multiset.count_pos.mp (by omega)) hxp
    have hf := hsym.2.2.2 2 (Multiset.count_pos.mp (by omega)) ⟨1, rfl⟩ hc2 x hxp
    omega
  have hrsum : 6 * (p.parts - {2, 2}).card ≤ (p.parts - {2, 2}).sum := by
    have := Multiset.card_nsmul_le_sum (s := p.parts - {2, 2}) (a := 6) hge6
    simpa [smul_eq_mul, mul_comm] using this
  have htot := sum_eq_add_sub hle
  have hpair_s : ({2, 2} : Multiset ℕ).sum = 4 := rfl
  rw [p.parts_sum, hpair_s] at htot
  omega

private noncomputable def sd_has2_equiv (n l : ℕ) :
    {p : Nat.Partition (n + 2 * l + 2) //
        sumCond2 p ∧ p.parts.count 2 ≤ 1 ∧ 2 ∈ p.parts ∧ p.parts.card = l + 1} ≃
      SDSet n l where
  toFun := fun ⟨p, ⟨hsym, hno1⟩, hc2, h2, hcard⟩ =>
    have hle : ({2} : Multiset ℕ) ≤ p.parts := Multiset.singleton_le.mpr h2
    have hc2_eq : p.parts.count 2 = 1 := by
      have := Multiset.count_pos.mpr h2; omega
    have hge4 : ∀ x ∈ p.parts - {2}, 4 ≤ x := fun x hx => by
      have hxp : x ∈ p.parts := Multiset.mem_of_subset (Multiset.subset_of_le (Multiset.sub_le_self _ _)) hx
      have hxpos := p.parts_pos hxp
      have hx1 : x ≠ 1 := fun h => hno1 (h ▸ hxp)
      have hx2 : x ≠ 2 := fun h => by
        subst h
        have h0 : (p.parts - {2}).count 2 = 0 := by rw [Multiset.count_sub]; simp [hc2_eq]
        exact (Multiset.count_ne_zero.mpr hx) h0
      have hx3 : x ≠ 3 := fun h => by subst h; exact hsym.1 2 h2 hxp
      omega
    have hrcard : (p.parts - {2}).card = l := by
      have h1 := card_eq_add_sub hle; rw [hcard] at h1
      have h2' : ({2} : Multiset ℕ).card = 1 := rfl
      rw [h2'] at h1; omega
    have hrsum : (p.parts - {2}).sum = n + 2 * l := by
      have h1 := sum_eq_add_sub hle; rw [p.parts_sum] at h1
      have h2' : ({2} : Multiset ℕ).sum = 2 := rfl
      rw [h2'] at h1; omega
    have hc4 : (p.parts - {2}).count 4 ≤ 1 := by
      rw [Multiset.count_sub]
      have : p.parts.count 4 ≤ 1 := by
        by_contra hge
        have h4m : 4 ∈ p.parts := Multiset.count_pos.mp (by omega)
        have hf := hsym.2.2.2 4 h4m ⟨2, rfl⟩ (by omega) 2 h2
        omega
      omega
    ⟨⟨(p.parts - {2}).map (· - 2),
      fun {x} hx => by rcases Multiset.mem_map.mp hx with ⟨a, ha, rfl⟩; have := hge4 a ha; omega,
      by have := sum_map_sub (k := 2) (p.parts - {2}) (fun x hx => by have := hge4 x hx; omega)
         rw [hrsum, hrcard] at this; omega⟩,
     ⟨hasSymmetricConditions_map_sub ⟨1, rfl⟩ (fun x hx => by have := hge4 x hx; omega)
        (hasSymmetricConditions_sub hsym),
      fun h => by rcases Multiset.mem_map.mp h with ⟨a, ha, heq⟩; have := hge4 a ha; omega⟩,
     by rw [count_map_sub_left _ (fun x hx => by have := hge4 x hx; omega)]; exact hc4,
     by rw [Multiset.card_map, hrcard]⟩
  invFun := fun ⟨q, ⟨hsym, hno1⟩, hc2, hcard⟩ =>
    have hge2 : ∀ x ∈ q.parts, 2 ≤ x := fun x hx => by
      have := q.parts_pos hx; have : x ≠ 1 := fun h => hno1 (h ▸ hx); omega
    let s : Multiset ℕ := {2} + q.parts.map (· + 2)
    have hs_pos : ∀ {x}, x ∈ s → 0 < x := fun {x} hx => by
      rcases Multiset.mem_add.mp hx with h | h
      · simp at h; omega
      · rcases Multiset.mem_map.mp h with ⟨a, _, rfl⟩; omega
    have hs_sum : s.sum = n + 2 * l + 2 := by
      dsimp only [s]; rw [Multiset.sum_add, sum_map_add, q.parts_sum, hcard]; simp; omega
    have hs_sym : hasSymmetricConditions s :=
      hasSymmetricConditions_add_of_gap
        (by refine ⟨fun a ha hm => by simp at ha hm; omega,
                    fun a ha ho => by simp at ha; subst ha; rcases ho with ⟨t, ht⟩; omega,
                    fun a ha _ => by simp at ha; subst ha; simp,
                    fun a ha _ hc => by simp at ha; subst ha; simp at hc⟩)
        ((hasSymmetricConditions_map_add ⟨1, rfl⟩ q.parts).mpr hsym)
        (fun x hx y hy => by simp at hx; rcases Multiset.mem_map.mp hy with ⟨a, ha, rfl⟩; have := hge2 a ha; omega)
        (fun x hx _ hc => by simp at hx; subst hx; simp at hc)
        (fun x hx y hy he hcy => by
          simp at hx; subst hx
          rcases Multiset.mem_map.mp hy with ⟨a, ha, rfl⟩
          rw [count_map_add_left] at hcy
          have ha2 : 2 ≤ a := hge2 a ha
          have hne2 : a ≠ 2 := fun h => by subst h; omega
          have hne3 : a ≠ 3 := fun h => by subst h; rcases he with ⟨u, hu⟩; omega
          omega)
    have hs_no1 : 1 ∉ s := fun h => by
      rcases Multiset.mem_add.mp h with h | h
      · simp at h
      · rcases Multiset.mem_map.mp h with ⟨a, _, heq⟩; omega
    have hs_c2 : s.count 2 ≤ 1 := by
      dsimp only [s]; rw [Multiset.count_add]
      have h0 : 2 ∉ q.parts.map (· + 2) := fun h => by
        rcases Multiset.mem_map.mp h with ⟨a, ha, heq⟩; have := hge2 a ha; omega
      rw [Multiset.count_eq_zero.mpr h0]; simp
    have hs_h2 : 2 ∈ s := Multiset.mem_add.mpr (Or.inl (Multiset.mem_singleton_self 2))
    have hs_card : s.card = l + 1 := by
      dsimp only [s]; rw [Multiset.card_add, Multiset.card_map, hcard]; simp; omega
    ⟨⟨s, hs_pos, hs_sum⟩, ⟨hs_sym, hs_no1⟩, hs_c2, hs_h2, hs_card⟩
  left_inv := fun ⟨p, ⟨hsym, hno1⟩, hc2, h2, _⟩ => by
    ext1; apply Nat.Partition.ext; dsimp only
    have hle : ({2} : Multiset ℕ) ≤ p.parts := Multiset.singleton_le.mpr h2
    have hc2_eq : p.parts.count 2 = 1 := by have := Multiset.count_pos.mpr h2; omega
    have hge2 : ∀ x ∈ p.parts - {2}, 2 ≤ x := fun x hx => by
      have hxp : x ∈ p.parts := Multiset.mem_of_subset (Multiset.subset_of_le (Multiset.sub_le_self _ _)) hx
      have := p.parts_pos hxp; have : x ≠ 1 := fun h => hno1 (h ▸ hxp); omega
    rw [map_add_map_sub _ hge2, add_comm, Multiset.sub_add_cancel hle]
  right_inv := fun ⟨q, ⟨_, _⟩, _, _⟩ => by
    ext1; apply Nat.Partition.ext
    change ((({2} + q.parts.map (· + 2)) - {2}).map (· - 2)) = q.parts
    rw [add_tsub_cancel_left, map_sub_map_add]

private lemma sd_has2_empty_of_lt {n l : ℕ} (h : l = 0 ∨ n < 2 * l) :
    IsEmpty {p : Nat.Partition n // sumCond2 p ∧ p.parts.count 2 ≤ 1 ∧ 2 ∈ p.parts ∧ p.parts.card = l} := by
  refine ⟨fun ⟨p, ⟨_, hno1⟩, _, h2, hcard⟩ => ?_⟩
  have hlpos : 1 ≤ l := by
    rw [← hcard]; exact Multiset.card_pos_iff_exists_mem.mpr ⟨2, h2⟩
  have hge2 : ∀ x ∈ p.parts, 2 ≤ x := fun x hx => by
    have := p.parts_pos hx; have : x ≠ 1 := fun h => hno1 (h ▸ hx); omega
  have hsum : 2 * p.parts.card ≤ p.parts.sum := by
    have := Multiset.card_nsmul_le_sum (s := p.parts) (a := 2) hge2
    simpa [smul_eq_mul, mul_comm] using this
  rw [p.parts_sum, hcard] at hsum; omega

private noncomputable def sd_has3_equiv (n l : ℕ) :
    {p : Nat.Partition (n + 4 * l + 3) //
        sumCond2 p ∧ p.parts.count 2 ≤ 1 ∧ 2 ∉ p.parts ∧ 3 ∈ p.parts ∧ p.parts.card = l + 1} ≃
      S1Set n l where
  toFun := fun ⟨p, ⟨hsym, hno1⟩, _, hno2, h3, hcard⟩ =>
    have hle : ({3} : Multiset ℕ) ≤ p.parts := Multiset.singleton_le.mpr h3
    have hc3_eq : p.parts.count 3 = 1 := by
      have h1 := Multiset.count_pos.mpr h3
      have h2 := hsym.2.1 3 h3 ⟨1, rfl⟩
      omega
    have hge5 : ∀ x ∈ p.parts - {3}, 5 ≤ x := fun x hx => by
      have hxp : x ∈ p.parts := Multiset.mem_of_subset (Multiset.subset_of_le (Multiset.sub_le_self _ _)) hx
      have hxpos := p.parts_pos hxp
      have hx1 : x ≠ 1 := fun h => hno1 (h ▸ hxp)
      have hx2 : x ≠ 2 := fun h => hno2 (h ▸ hxp)
      have hx3 : x ≠ 3 := fun h => by
        subst h
        have h0 : (p.parts - {3}).count 3 = 0 := by rw [Multiset.count_sub]; simp [hc3_eq]
        exact (Multiset.count_ne_zero.mpr hx) h0
      have hx4 : x ≠ 4 := fun h => by subst h; exact hsym.1 3 h3 hxp
      omega
    have hrcard : (p.parts - {3}).card = l := by
      have h1 := card_eq_add_sub hle; rw [hcard] at h1
      have h2' : ({3} : Multiset ℕ).card = 1 := rfl
      rw [h2'] at h1; omega
    have hrsum : (p.parts - {3}).sum = n + 4 * l := by
      have h1 := sum_eq_add_sub hle; rw [p.parts_sum] at h1
      have h2' : ({3} : Multiset ℕ).sum = 3 := rfl
      rw [h2'] at h1; omega
    have hc6 : (p.parts - {3}).count 6 ≤ 1 := by
      rw [Multiset.count_sub]
      have : p.parts.count 6 ≤ 1 := by
        by_contra hge
        have h6m : 6 ∈ p.parts := Multiset.count_pos.mp (by omega)
        have hf := hsym.2.2.2 6 h6m ⟨3, rfl⟩ (by omega) 3 h3
        omega
      omega
    ⟨⟨(p.parts - {3}).map (· - 4),
      fun {x} hx => by rcases Multiset.mem_map.mp hx with ⟨a, ha, rfl⟩; have := hge5 a ha; omega,
      by have := sum_map_sub (k := 4) (p.parts - {3}) (fun x hx => by have := hge5 x hx; omega)
         rw [hrsum, hrcard] at this; omega⟩,
     ⟨hasSymmetricConditions_map_sub ⟨2, rfl⟩ (fun x hx => by have := hge5 x hx; omega)
        (hasSymmetricConditions_sub hsym),
      by rw [count_map_sub_left _ (fun x hx => by have := hge5 x hx; omega)]; exact hc6⟩,
     by rw [Multiset.card_map, hrcard]⟩
  invFun := fun ⟨q, ⟨hsym, hc2⟩, hcard⟩ =>
    let s : Multiset ℕ := {3} + q.parts.map (· + 4)
    have hs_pos : ∀ {x}, x ∈ s → 0 < x := fun {x} hx => by
      rcases Multiset.mem_add.mp hx with h | h
      · simp at h; omega
      · rcases Multiset.mem_map.mp h with ⟨a, _, rfl⟩; omega
    have hs_sum : s.sum = n + 4 * l + 3 := by
      dsimp only [s]; rw [Multiset.sum_add, sum_map_add, q.parts_sum, hcard]; simp; omega
    have hs_sym : hasSymmetricConditions s :=
      hasSymmetricConditions_add_of_gap
        (by refine ⟨fun a ha hm => by simp at ha hm; omega,
                    fun a ha _ => by simp at ha; subst ha; simp,
                    fun a ha he => by simp at ha; subst ha; rcases he with ⟨t, ht⟩; omega,
                    fun a ha he _ => by simp at ha; subst ha; rcases he with ⟨t, ht⟩; omega⟩)
        ((hasSymmetricConditions_map_add ⟨2, rfl⟩ q.parts).mpr hsym)
        (fun x hx y hy => by
          simp at hx; subst hx
          rcases Multiset.mem_map.mp hy with ⟨a, ha, rfl⟩
          have := q.parts_pos ha; omega)
        (fun x hx he _ => by simp at hx; subst hx; rcases he with ⟨t, ht⟩; omega)
        (fun x hx y hy he hcy => by
          simp at hx; subst hx
          rcases Multiset.mem_map.mp hy with ⟨a, ha, rfl⟩
          rw [count_map_add_left] at hcy
          have hap : 1 ≤ a := q.parts_pos ha
          have hne1 : a ≠ 1 := fun h => by subst h; rcases he with ⟨u, hu⟩; omega
          have hne2 : a ≠ 2 := fun h => by subst h; omega
          omega)
    have hs_no1 : 1 ∉ s := fun h => by
      rcases Multiset.mem_add.mp h with h | h
      · simp at h
      · rcases Multiset.mem_map.mp h with ⟨a, _, heq⟩; omega
    have hs_no2 : 2 ∉ s := fun h => by
      rcases Multiset.mem_add.mp h with h | h
      · simp at h
      · rcases Multiset.mem_map.mp h with ⟨a, _, heq⟩; omega
    have hs_c2 : s.count 2 ≤ 1 := by rw [Multiset.count_eq_zero.mpr hs_no2]; omega
    have hs_h3 : 3 ∈ s := Multiset.mem_add.mpr (Or.inl (Multiset.mem_singleton_self 3))
    have hs_card : s.card = l + 1 := by
      dsimp only [s]; rw [Multiset.card_add, Multiset.card_map, hcard]; simp; omega
    ⟨⟨s, hs_pos, hs_sum⟩, ⟨hs_sym, hs_no1⟩, hs_c2, hs_no2, hs_h3, hs_card⟩
  left_inv := fun ⟨p, ⟨hsym, hno1⟩, _, hno2, h3, _⟩ => by
    ext1; apply Nat.Partition.ext; dsimp only
    have hle : ({3} : Multiset ℕ) ≤ p.parts := Multiset.singleton_le.mpr h3
    have hc3_eq : p.parts.count 3 = 1 := by
      have h1 := Multiset.count_pos.mpr h3
      have h2 := hsym.2.1 3 h3 ⟨1, rfl⟩
      omega
    have hge4 : ∀ x ∈ p.parts - {3}, 4 ≤ x := fun x hx => by
      have hxp : x ∈ p.parts := Multiset.mem_of_subset (Multiset.subset_of_le (Multiset.sub_le_self _ _)) hx
      have := p.parts_pos hxp
      have : x ≠ 1 := fun h => hno1 (h ▸ hxp)
      have : x ≠ 2 := fun h => hno2 (h ▸ hxp)
      have : x ≠ 3 := fun h => by
        subst h
        have h0 : (p.parts - {3}).count 3 = 0 := by rw [Multiset.count_sub]; simp [hc3_eq]
        exact (Multiset.count_ne_zero.mpr hx) h0
      omega
    rw [map_add_map_sub _ hge4, add_comm, Multiset.sub_add_cancel hle]
  right_inv := fun ⟨q, ⟨_, _⟩, _⟩ => by
    ext1; apply Nat.Partition.ext
    change ((({3} + q.parts.map (· + 4)) - {3}).map (· - 4)) = q.parts
    rw [add_tsub_cancel_left, map_sub_map_add]

private lemma sd_has3_empty_of_lt {n l : ℕ} (h : l = 0 ∨ n < 4 * l - 1) :
    IsEmpty {p : Nat.Partition n // sumCond2 p ∧ p.parts.count 2 ≤ 1 ∧ 2 ∉ p.parts ∧ 3 ∈ p.parts ∧ p.parts.card = l} := by
  refine ⟨fun ⟨p, ⟨hsym, hno1⟩, _, hno2, h3, hcard⟩ => ?_⟩
  have hle : ({3} : Multiset ℕ) ≤ p.parts := Multiset.singleton_le.mpr h3
  have hrcard := card_eq_add_sub hle
  have hsing_c : ({3} : Multiset ℕ).card = 1 := rfl
  rw [hcard, hsing_c] at hrcard
  have hl1 : 1 ≤ l := by omega
  have hc3_eq : p.parts.count 3 = 1 := by
    have h1 := Multiset.count_pos.mpr h3
    have h2 := hsym.2.1 3 h3 ⟨1, rfl⟩; omega
  have hge5 : ∀ x ∈ p.parts - {3}, 5 ≤ x := fun x hx => by
    have hxp : x ∈ p.parts := Multiset.mem_of_subset (Multiset.subset_of_le (Multiset.sub_le_self _ _)) hx
    have := p.parts_pos hxp
    have : x ≠ 1 := fun h => hno1 (h ▸ hxp)
    have : x ≠ 2 := fun h => hno2 (h ▸ hxp)
    have : x ≠ 3 := fun h => by
      subst h
      have h0 : (p.parts - {3}).count 3 = 0 := by rw [Multiset.count_sub]; simp [hc3_eq]
      exact (Multiset.count_ne_zero.mpr hx) h0
    have : x ≠ 4 := fun h => by subst h; exact hsym.1 3 h3 hxp
    omega
  have hrsum : 5 * (p.parts - {3}).card ≤ (p.parts - {3}).sum := by
    have := Multiset.card_nsmul_le_sum (s := p.parts - {3}) (a := 5) hge5
    simpa [smul_eq_mul, mul_comm] using this
  have htot := sum_eq_add_sub hle
  have hsing_s : ({3} : Multiset ℕ).sum = 3 := rfl
  rw [p.parts_sum, hsing_s] at htot
  omega

/-! ## Power series for length-filtered counts & B(x) recurrence -/

noncomputable def aSeries (l : ℕ) : QOmega⟦X⟧ :=
  PowerSeries.mk fun n => by classical exact (Fintype.card (S1Set n l) : QOmega)

noncomputable def bSeries (l : ℕ) : QOmega⟦X⟧ :=
  PowerSeries.mk fun n => by classical exact (Fintype.card (S2Set n l) : QOmega)

noncomputable def cSeries (l : ℕ) : QOmega⟦X⟧ :=
  PowerSeries.mk fun n => by classical exact (Fintype.card (S3Set n l) : QOmega)

noncomputable def dSeries (l : ℕ) : QOmega⟦X⟧ :=
  PowerSeries.mk fun n => by classical exact (Fintype.card (SDSet n l) : QOmega)

lemma bSeries_zero : bSeries 0 = 1 := by
  classical
  apply PowerSeries.ext; intro n
  rw [bSeries, PowerSeries.coeff_mk, PowerSeries.coeff_one]
  cases n with
  | zero =>
    have : Unique (S2Set 0 0) :=
      { default := ⟨⟨0, fun h => by simp at h, rfl⟩,
          ⟨⟨fun a h => by simp at h, fun a h => by simp at h,
            fun a h => by simp at h, fun a h => by simp at h⟩, by simp⟩, rfl⟩
        uniq := fun ⟨p, _, hcard⟩ => by
          ext1; apply Nat.Partition.ext; exact Multiset.card_eq_zero.mp hcard }
    simp [Fintype.card_unique]
  | succ n =>
    have : IsEmpty (S2Set (n + 1) 0) := ⟨fun ⟨p, _, hcard⟩ => by
      have h0 := Multiset.card_eq_zero.mp hcard
      have hs := p.parts_sum; rw [h0] at hs; simp at hs⟩
    simp [Fintype.card_eq_zero]

lemma aSeries_zero : aSeries 0 = bSeries 0 := by
  classical
  apply PowerSeries.ext; intro n
  simp only [aSeries, bSeries, PowerSeries.coeff_mk]
  congr 1
  refine Fintype.card_congr
    { toFun := fun ⟨p, hp, hc⟩ => ⟨p, ⟨hp.1, by simp [Multiset.card_eq_zero.mp hc]⟩, hc⟩
      invFun := fun ⟨p, hp, hc⟩ => ⟨p, ⟨hp.1, by simp [Multiset.card_eq_zero.mp hc]⟩, hc⟩
      left_inv := fun ⟨_, _, _⟩ => rfl
      right_inv := fun ⟨_, _, _⟩ => rfl }

lemma aSeries_succ (l : ℕ) : aSeries (l + 1) = bSeries (l + 1) + X * cSeries l := by
  classical
  apply PowerSeries.ext; intro n
  cases n with
  | zero =>
    have hX : (X * cSeries l).coeff 0 = 0 := by simp [PowerSeries.coeff_mul]
    rw [map_add, hX, add_zero, aSeries, bSeries, PowerSeries.coeff_mk, PowerSeries.coeff_mk]
    have : IsEmpty (S1Set 0 (l + 1)) := ⟨fun ⟨p, _, hc⟩ => by
      obtain ⟨x, hx⟩ := Multiset.card_pos_iff_exists_mem.mp (by omega : 0 < p.parts.card)
      have hpos := p.parts_pos hx
      have hle := Multiset.le_sum_of_mem hx
      rw [p.parts_sum] at hle; omega⟩
    have : IsEmpty (S2Set 0 (l + 1)) := ⟨fun ⟨p, _, hc⟩ => by
      obtain ⟨x, hx⟩ := Multiset.card_pos_iff_exists_mem.mp (by omega : 0 < p.parts.card)
      have hpos := p.parts_pos hx
      have hle := Multiset.le_sum_of_mem hx
      rw [p.parts_sum] at hle; omega⟩
    simp [Fintype.card_eq_zero]
  | succ n =>
    rw [map_add, PowerSeries.coeff_succ_X_mul, aSeries, bSeries, cSeries,
        PowerSeries.coeff_mk, PowerSeries.coeff_mk, PowerSeries.coeff_mk]
    have hcard := Fintype.card_congr (s1EquivSucc n l)
    rw [Fintype.card_sum] at hcard
    rw [hcard]; push_cast; rfl

lemma cSeries_eq (l : ℕ) : cSeries l = X ^ (2 * l) * bSeries l := by
  classical
  apply PowerSeries.ext; intro n
  rw [PowerSeries.coeff_X_pow_mul', cSeries, bSeries, PowerSeries.coeff_mk]
  split_ifs with h
  · rw [PowerSeries.coeff_mk]
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 2 * l := ⟨n - 2 * l, by omega⟩
    rw [show m + 2 * l - 2 * l = m by omega, Fintype.card_congr (s3EquivS2 m l)]
  · have : IsEmpty (S3Set n l) := s3_empty_of_lt (by omega)
    simp [Fintype.card_eq_zero]

lemma bSeries_eq_dSeries_of_lt2 {l : ℕ} (hl : l < 2) : bSeries l = dSeries l := by
  classical
  apply PowerSeries.ext; intro n
  simp only [bSeries, dSeries, PowerSeries.coeff_mk]
  have hE : IsEmpty {p : Nat.Partition n // sumCond2 p ∧ 2 ≤ p.parts.count 2 ∧ p.parts.card = l} :=
    s2_dbl2_empty_of_lt (Or.inl hl)
  congr 1
  refine Fintype.card_congr
    { toFun := fun ⟨p, hp, hc⟩ => ⟨p, hp, by
        by_contra hgt
        exact hE.false ⟨p, hp, by omega, hc⟩, hc⟩
      invFun := fun ⟨p, hp, _, hc⟩ => ⟨p, hp, hc⟩
      left_inv := fun ⟨_, _, _⟩ => rfl
      right_inv := fun ⟨_, _, _, _⟩ => rfl }

lemma bSeries_add_two (l : ℕ) :
    bSeries (l + 2) = dSeries (l + 2) + X ^ (4 * l + 4) * bSeries l := by
  classical
  apply PowerSeries.ext; intro n
  rw [map_add, PowerSeries.coeff_X_pow_mul', bSeries, dSeries, PowerSeries.coeff_mk, PowerSeries.coeff_mk]
  have hsplit : S2Set n (l + 2) ≃
      SDSet n (l + 2) ⊕ {p : Nat.Partition n // sumCond2 p ∧ 2 ≤ p.parts.count 2 ∧ p.parts.card = l + 2} :=
    { toFun := fun ⟨p, hp, hc⟩ =>
        if h2 : p.parts.count 2 ≤ 1 then Sum.inl ⟨p, hp, h2, hc⟩ else Sum.inr ⟨p, hp, by omega, hc⟩
      invFun := fun x => match x with | Sum.inl ⟨p, hp, _, hc⟩ => ⟨p, hp, hc⟩ | Sum.inr ⟨p, hp, _, hc⟩ => ⟨p, hp, hc⟩
      left_inv := fun ⟨p, hp, hc⟩ => by dsimp only; split_ifs <;> rfl
      right_inv := fun x => by
        rcases x with ⟨p, hp, h2, hc⟩ | ⟨p, hp, h2, hc⟩
        · simp [h2]
        · have : ¬ p.parts.count 2 ≤ 1 := by omega
          simp [this] }
  have hc := Fintype.card_congr hsplit
  rw [Fintype.card_sum] at hc
  split_ifs with h
  · rw [bSeries, PowerSeries.coeff_mk]
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 4 * l + 4 := ⟨n - (4 * l + 4), by omega⟩
    rw [show m + 4 * l + 4 - (4 * l + 4) = m by omega]
    have hc2 := Fintype.card_congr (s2_dbl2_equiv m l)
    rw [hc, hc2]; push_cast; rfl
  · have hE : IsEmpty {p : Nat.Partition n // sumCond2 p ∧ 2 ≤ p.parts.count 2 ∧ p.parts.card = l + 2} :=
      s2_dbl2_empty_of_lt (Or.inr (by omega))
    have hc0 : Fintype.card {p : Nat.Partition n // sumCond2 p ∧ 2 ≤ p.parts.count 2 ∧ p.parts.card = l + 2} = 0 :=
      @Fintype.card_eq_zero _ _ hE
    rw [hc, hc0, add_zero, add_zero]

lemma dSeries_succ (l : ℕ) :
    dSeries (l + 1) = cSeries (l + 1) + X ^ (2 * l + 2) * dSeries l + X ^ (4 * l + 3) * aSeries l := by
  classical
  apply PowerSeries.ext; intro n
  rw [map_add, map_add, PowerSeries.coeff_X_pow_mul', PowerSeries.coeff_X_pow_mul',
      dSeries, cSeries, PowerSeries.coeff_mk, PowerSeries.coeff_mk]
  let A2 := {p : Nat.Partition n // sumCond2 p ∧ p.parts.count 2 ≤ 1 ∧ 2 ∈ p.parts ∧ p.parts.card = l + 1}
  let A3 := {p : Nat.Partition n // sumCond2 p ∧ p.parts.count 2 ≤ 1 ∧ 2 ∉ p.parts ∧ 3 ∈ p.parts ∧ p.parts.card = l + 1}
  have hsplit : SDSet n (l + 1) ≃ (S3Set n (l + 1) ⊕ A2) ⊕ A3 :=
    { toFun := fun ⟨p, hp, hc2, hc⟩ =>
        if h2 : 2 ∈ p.parts then Sum.inl (Sum.inr ⟨p, hp, hc2, h2, hc⟩)
        else if h3 : 3 ∈ p.parts then Sum.inr ⟨p, hp, hc2, h2, h3, hc⟩
        else Sum.inl (Sum.inl ⟨p, ⟨hp.1, hp.2, h2, h3⟩, hc⟩)
      invFun := fun x => match x with
        | Sum.inl (Sum.inl ⟨p, ⟨hs, h1, h2, _⟩, hc⟩) => ⟨p, ⟨hs, h1⟩, by rw [Multiset.count_eq_zero.mpr h2]; omega, hc⟩
        | Sum.inl (Sum.inr ⟨p, hp, hc2, _, hc⟩) => ⟨p, hp, hc2, hc⟩
        | Sum.inr ⟨p, hp, hc2, _, _, hc⟩ => ⟨p, hp, hc2, hc⟩
      left_inv := fun ⟨p, hp, hc2, hc⟩ => by dsimp only; split_ifs <;> rfl
      right_inv := fun x => by
        rcases x with (⟨p, ⟨hs, h1, h2, h3⟩, hc⟩ | ⟨p, hp, hc2, h2, hc⟩) | ⟨p, hp, hc2, h2, h3, hc⟩
        · simp [h2, h3]
        · simp [h2]
        · simp [h2, h3] }
  have hc := Fintype.card_congr hsplit
  rw [Fintype.card_sum, Fintype.card_sum] at hc
  have hA2 : (Fintype.card A2 : QOmega) = if 2 * l + 2 ≤ n then (dSeries l).coeff (n - (2 * l + 2)) else 0 := by
    split_ifs with h
    · rw [dSeries, PowerSeries.coeff_mk]
      obtain ⟨m, rfl⟩ : ∃ m, n = m + 2 * l + 2 := ⟨n - (2 * l + 2), by omega⟩
      rw [show m + 2 * l + 2 - (2 * l + 2) = m by omega]
      have := Fintype.card_congr (sd_has2_equiv m l)
      dsimp only [A2]; rw [this]
    · have : IsEmpty A2 := sd_has2_empty_of_lt (Or.inr (by omega))
      simp [Fintype.card_eq_zero]
  have hA3 : (Fintype.card A3 : QOmega) = if 4 * l + 3 ≤ n then (aSeries l).coeff (n - (4 * l + 3)) else 0 := by
    split_ifs with h
    · rw [aSeries, PowerSeries.coeff_mk]
      obtain ⟨m, rfl⟩ : ∃ m, n = m + 4 * l + 3 := ⟨n - (4 * l + 3), by omega⟩
      rw [show m + 4 * l + 3 - (4 * l + 3) = m by omega]
      have := Fintype.card_congr (sd_has3_equiv m l)
      dsimp only [A3]; rw [this]
    · have : IsEmpty A3 := sd_has3_empty_of_lt (Or.inr (by omega))
      simp [Fintype.card_eq_zero]
  rw [hc]; push_cast; rw [hA2, hA3]

lemma bSeries_rec_one : (1 - X ^ 2) * bSeries 1 = (X ^ 2 + X ^ 3) * bSeries 0 := by
  have h1 := bSeries_eq_dSeries_of_lt2 (l := 1) (by omega)
  have h0 := bSeries_eq_dSeries_of_lt2 (l := 0) (by omega)
  have hd := dSeries_succ 0
  rw [cSeries_eq 1, ← h1, ← h0, aSeries_zero] at hd
  linear_combination hd

lemma bSeries_rec_two :
    (1 - X ^ 4) * bSeries 2 = (X ^ 4 + X ^ 7) * bSeries 1 + (X ^ 4 + X ^ 8) * bSeries 0 := by
  have hb2 := bSeries_add_two 0
  have hd2 := dSeries_succ 1
  have h1 := bSeries_eq_dSeries_of_lt2 (l := 1) (by omega)
  rw [cSeries_eq 2, ← h1, aSeries_succ 0, cSeries_eq 0] at hd2
  simp only [mul_zero, pow_zero, one_mul] at hd2
  rw [hd2] at hb2
  have hx : (X : QOmega⟦X⟧) ^ 7 * X = X ^ 8 := by ring
  linear_combination hb2 + bSeries 0 * hx

lemma bSeries_rec_add_three (l : ℕ) :
    (1 - X ^ (2 * (l + 3))) * bSeries (l + 3) =
      (X ^ (2 * (l + 3)) + X ^ (4 * l + 11)) * bSeries (l + 2) +
      (X ^ (4 * l + 8) + X ^ (6 * l + 14)) * bSeries (l + 1) -
      X ^ (6 * l + 10) * bSeries l := by
  have hb3 := bSeries_add_two (l + 1)
  have hb2 := bSeries_add_two l
  have hd3 := dSeries_succ (l + 2)
  rw [cSeries_eq (l + 3), aSeries_succ (l + 1), cSeries_eq (l + 1)] at hd3
  have hd2_eq : dSeries (l + 2) = bSeries (l + 2) - X ^ (4 * l + 4) * bSeries l := by
    linear_combination -hb2
  rw [hd2_eq] at hd3
  rw [hd3] at hb3
  have e1 : (X : QOmega⟦X⟧) ^ (2 * (l + 2) + 2) * X ^ (4 * l + 4) = X ^ (6 * l + 10) := by
    rw [← pow_add]; congr 1; omega
  have e2 : (X : QOmega⟦X⟧) ^ (4 * (l + 2) + 3) * (X * X ^ (2 * (l + 1))) = X ^ (6 * l + 14) := by
    rw [← pow_succ', ← pow_add]; congr 1; omega
  have e3 : 2 * (l + 2) + 2 = 2 * (l + 3) := by omega
  have e4 : 4 * (l + 2) + 3 = 4 * l + 11 := by omega
  have e5 : 4 * (l + 1) + 4 = 4 * l + 8 := by omega
  rw [e3, e4, e5] at hb3
  linear_combination hb3 + bSeries l * e1 - bSeries (l + 1) * e2

lemma substQ2_G2 : substQ2 G2 = G3 := by
  dsimp only [G2, G3]
  simp only [substQ2_mul, substQ2_qPochZ, substQ2_qPochZInv]
  have p1 : (X : QOmega⟦X⟧) ^ 2 * (-C QOmega.omega * X ^ 3) = -C QOmega.omega * X ^ 5 := by ring
  have p2 : (X : QOmega⟦X⟧) ^ 2 * (-C (QOmega.omega ^ 2) * X ^ 3) = -C (QOmega.omega ^ 2) * X ^ 5 := by ring
  have p3 : (X : QOmega⟦X⟧) ^ 2 * (-(X : QOmega⟦X⟧) ^ 2) = -X ^ 4 := by ring
  have p4 : (X : QOmega⟦X⟧) ^ 2 * (X : QOmega⟦X⟧) = X ^ 3 := by ring
  have p5 : (X : QOmega⟦X⟧) ^ 2 * (-(X : QOmega⟦X⟧)) = -X ^ 3 := by ring
  rw [p1, p2, p3, p4, p5]

lemma G1_eq : G1 = (1 - PowerSeries.C (X : QOmega⟦X⟧) * PowerSeries.X) * G2 := by
  dsimp only [G1, G2]
  have h := qPochZInv_step (X : QOmega⟦X⟧)
  rw [show (X : QOmega⟦X⟧) ^ 2 * X = X ^ 3 by ring] at h
  calc qPochZ (-C QOmega.omega * X ^ 3) * qPochZ (-C (QOmega.omega ^ 2) * X ^ 3) *
        qPochZInv (-X ^ 2) * qPochZInv (X ^ 3) * qPochZInv (-X)
      = qPochZ (-C QOmega.omega * X ^ 3) * qPochZ (-C (QOmega.omega ^ 2) * X ^ 3) *
        qPochZInv (-X ^ 2) * ((1 - PowerSeries.C (X : QOmega⟦X⟧) * PowerSeries.X) * qPochZInv X) *
        qPochZInv (-X) := by rw [h]
    _ = _ := by ring

lemma G2_qdiff :
    (1 + PowerSeries.C ((X : QOmega⟦X⟧) ^ 2) * PowerSeries.X) *
      (1 - PowerSeries.C ((X : QOmega⟦X⟧) ^ 2) * PowerSeries.X ^ 2) * G2 =
    (1 - PowerSeries.C ((X : QOmega⟦X⟧) ^ 3) * PowerSeries.X +
      PowerSeries.C ((X : QOmega⟦X⟧) ^ 6) * PowerSeries.X ^ 2) * substQ2 G2 := by
  rw [substQ2_G2]
  have h1 := qPochZ_step (-C QOmega.omega * (X : QOmega⟦X⟧) ^ 3)
  have h2 := qPochZ_step (-C (QOmega.omega ^ 2) * (X : QOmega⟦X⟧) ^ 3)
  have h3 := qPochZInv_step (-(X : QOmega⟦X⟧) ^ 2)
  have h4 := qPochZInv_step (X : QOmega⟦X⟧)
  have h5 := qPochZInv_step (-(X : QOmega⟦X⟧))
  have p1 : (X : QOmega⟦X⟧) ^ 2 * (-C QOmega.omega * X ^ 3) = -C QOmega.omega * X ^ 5 := by ring
  have p2 : (X : QOmega⟦X⟧) ^ 2 * (-C (QOmega.omega ^ 2) * X ^ 3) = -C (QOmega.omega ^ 2) * X ^ 5 := by ring
  have p3 : (X : QOmega⟦X⟧) ^ 2 * (-(X : QOmega⟦X⟧) ^ 2) = -X ^ 4 := by ring
  have p4 : (X : QOmega⟦X⟧) ^ 2 * (X : QOmega⟦X⟧) = X ^ 3 := by ring
  have p5 : (X : QOmega⟦X⟧) ^ 2 * (-(X : QOmega⟦X⟧)) = -X ^ 3 := by ring
  rw [p1] at h1; rw [p2] at h2; rw [p3] at h3; rw [p4] at h4; rw [p5] at h5
  have hpolyL :
      (1 + PowerSeries.C ((X : QOmega⟦X⟧) ^ 2) * PowerSeries.X) *
      (1 - PowerSeries.C ((X : QOmega⟦X⟧) ^ 2) * PowerSeries.X ^ 2) =
      (1 - PowerSeries.C (-(X : QOmega⟦X⟧) ^ 2) * PowerSeries.X) *
      (1 - PowerSeries.C (X : QOmega⟦X⟧) * PowerSeries.X) *
      (1 - PowerSeries.C (-(X : QOmega⟦X⟧)) * PowerSeries.X) := by
    simp only [map_neg, map_pow]; ring
  have hpolyR :
      (1 - PowerSeries.C (-C QOmega.omega * (X : QOmega⟦X⟧) ^ 3) * PowerSeries.X) *
      (1 - PowerSeries.C (-C (QOmega.omega ^ 2) * (X : QOmega⟦X⟧) ^ 3) * PowerSeries.X) =
      1 - PowerSeries.C ((X : QOmega⟦X⟧) ^ 3) * PowerSeries.X +
        PowerSeries.C ((X : QOmega⟦X⟧) ^ 6) * PowerSeries.X ^ 2 := by
    have hw1 : QOmega.omega + QOmega.omega ^ 2 = -1 := by linear_combination QOmega.omega_sq
    have hw2 : QOmega.omega * QOmega.omega ^ 2 = 1 := by
      rw [← pow_succ']; exact QOmega.omega_cube
    have hc1 : C (QOmega.omega) + C (QOmega.omega ^ 2) = (-1 : QOmega⟦X⟧) := by
      rw [← map_add, hw1, map_neg, map_one]
    have hc2 : C (QOmega.omega) * C (QOmega.omega ^ 2) = (1 : QOmega⟦X⟧) := by
      rw [← map_mul, hw2, map_one]
    have hC1 : PowerSeries.C (C QOmega.omega : QOmega⟦X⟧) +
        PowerSeries.C (C (QOmega.omega ^ 2) : QOmega⟦X⟧) = -1 := by
      rw [← map_add, hc1, map_neg, map_one]
    have hC2 : PowerSeries.C (C QOmega.omega : QOmega⟦X⟧) *
        PowerSeries.C (C (QOmega.omega ^ 2) : QOmega⟦X⟧) = 1 := by
      rw [← map_mul, hc2, map_one]
    have hX6 : PowerSeries.C ((X : QOmega⟦X⟧) ^ 6) =
        PowerSeries.C ((X : QOmega⟦X⟧) ^ 3) * PowerSeries.C ((X : QOmega⟦X⟧) ^ 3) := by
      rw [← map_mul]; congr 1; ring
    simp only [map_neg, map_mul]
    rw [hX6]
    linear_combination PowerSeries.C ((X : QOmega⟦X⟧) ^ 3) * PowerSeries.X * hC1 +
      PowerSeries.C ((X : QOmega⟦X⟧) ^ 3) ^ 2 * PowerSeries.X ^ 2 * hC2
  dsimp only [G2, G3]
  rw [hpolyL, ← hpolyR]
  calc _ = ((1 - PowerSeries.C (-C QOmega.omega * X ^ 3) * PowerSeries.X) *
            qPochZ (-C QOmega.omega * X ^ 5)) *
           ((1 - PowerSeries.C (-C (QOmega.omega ^ 2) * X ^ 3) * PowerSeries.X) *
            qPochZ (-C (QOmega.omega ^ 2) * X ^ 5)) *
           ((1 - PowerSeries.C (-X ^ 2) * PowerSeries.X) * qPochZInv (-X ^ 2)) *
           ((1 - PowerSeries.C X * PowerSeries.X) * qPochZInv X) *
           ((1 - PowerSeries.C (-X) * PowerSeries.X) * qPochZInv (-X)) := by
         rw [h1, h2]; ring
    _ = _ := by rw [h3, h4, h5]; ring

noncomputable def bTilde (l : ℕ) : QOmega⟦X⟧ :=
  (-1 : QOmega⟦X⟧) ^ l * X ^ (l * (l - 1)) * G2.coeff l

lemma bTilde_zero : bTilde 0 = 1 := by
  simp only [bTilde, pow_zero, Nat.zero_sub, mul_zero, one_mul, G2,
    PowerSeries.coeff_zero_eq_constantCoeff, map_mul]
  have hz : ∀ u : QOmega⟦X⟧, constantCoeff (qPochZ u) = 1 := fun u => by
    rw [← PowerSeries.coeff_zero_eq_constantCoeff, qPochZ, PowerSeries.coeff_mk]
    simp [qPoch2Inv, qPoch2Fin]
  have hzi : ∀ u : QOmega⟦X⟧, constantCoeff (qPochZInv u) = 1 := fun u => by
    rw [← PowerSeries.coeff_zero_eq_constantCoeff, qPochZInv, PowerSeries.coeff_mk]
    simp [qPoch2Inv, qPoch2Fin]
  simp [hz, hzi]

private lemma coeff_X_pow_mul_series {R : Type*} [CommRing R] (k : ℕ) (f : PowerSeries R) (l : ℕ) :
    (PowerSeries.X ^ k * f).coeff l = if k ≤ l then f.coeff (l - k) else 0 :=
  PowerSeries.coeff_X_pow_mul' f k l

private lemma G2_coeff_eq (l : ℕ) :
    G2.coeff l + X ^ 2 * (if 1 ≤ l then G2.coeff (l - 1) else 0) -
      X ^ 2 * (if 2 ≤ l then G2.coeff (l - 2) else 0) -
      X ^ 4 * (if 3 ≤ l then G2.coeff (l - 3) else 0) =
    X ^ (2 * l) * G2.coeff l -
      X ^ 3 * (if 1 ≤ l then X ^ (2 * (l - 1)) * G2.coeff (l - 1) else 0) +
      X ^ 6 * (if 2 ≤ l then X ^ (2 * (l - 2)) * G2.coeff (l - 2) else 0) := by
  have h := congrArg (PowerSeries.coeff l) G2_qdiff
  have hlhs : (1 + PowerSeries.C ((X : QOmega⟦X⟧) ^ 2) * PowerSeries.X) *
      (1 - PowerSeries.C ((X : QOmega⟦X⟧) ^ 2) * PowerSeries.X ^ 2) * G2 =
      G2 + PowerSeries.C ((X : QOmega⟦X⟧) ^ 2) * (PowerSeries.X ^ 1 * G2) -
      PowerSeries.C ((X : QOmega⟦X⟧) ^ 2) * (PowerSeries.X ^ 2 * G2) -
      PowerSeries.C ((X : QOmega⟦X⟧) ^ 4) * (PowerSeries.X ^ 3 * G2) := by
    have h4 : PowerSeries.C ((X : QOmega⟦X⟧) ^ 4) =
        PowerSeries.C ((X : QOmega⟦X⟧) ^ 2) * PowerSeries.C ((X : QOmega⟦X⟧) ^ 2) := by
      rw [← map_mul]; congr 1; ring
    rw [h4]; ring
  have hrhs : (1 - PowerSeries.C ((X : QOmega⟦X⟧) ^ 3) * PowerSeries.X +
      PowerSeries.C ((X : QOmega⟦X⟧) ^ 6) * PowerSeries.X ^ 2) * substQ2 G2 =
      substQ2 G2 - PowerSeries.C ((X : QOmega⟦X⟧) ^ 3) * (PowerSeries.X ^ 1 * substQ2 G2) +
      PowerSeries.C ((X : QOmega⟦X⟧) ^ 6) * (PowerSeries.X ^ 2 * substQ2 G2) := by ring
  rw [hlhs, hrhs] at h
  simp only [map_sub, map_add, PowerSeries.coeff_C_mul, PowerSeries.coeff_X_pow_mul', coeff_substQ2] at h
  exact h

lemma bSeries_eq_bTilde (l : ℕ) : bSeries l = bTilde l := by
  induction l using Nat.strong_induction_on with
  | h l ih =>
    match l with
    | 0 => rw [bSeries_zero, bTilde_zero]
    | 1 =>
      have hu : IsUnit (1 - (X : QOmega⟦X⟧) ^ 2) :=
        PowerSeries.isUnit_iff_constantCoeff.mpr (by
          rw [map_sub, map_one, map_pow, PowerSeries.constantCoeff_X, zero_pow (by omega), sub_zero]
          exact isUnit_one)
      apply hu.mul_left_cancel
      rw [bSeries_rec_one, ih 0 (by omega)]
      have hg := G2_coeff_eq 1
      simp only [le_refl, ↓reduceIte, show ¬ (2 ≤ 1) by omega, show ¬ (3 ≤ 1) by omega,
        Nat.sub_self, mul_zero, pow_zero, one_mul, mul_zero, sub_zero, add_zero] at hg
      simp only [bTilde, pow_one, pow_zero, Nat.sub_self, Nat.zero_sub, mul_zero, one_mul, neg_one_mul]
      linear_combination hg
    | 2 =>
      have hu : IsUnit (1 - (X : QOmega⟦X⟧) ^ 4) :=
        PowerSeries.isUnit_iff_constantCoeff.mpr (by
          rw [map_sub, map_one, map_pow, PowerSeries.constantCoeff_X, zero_pow (by omega), sub_zero]
          exact isUnit_one)
      apply hu.mul_left_cancel
      rw [bSeries_rec_two, ih 1 (by omega), ih 0 (by omega)]
      have hg := G2_coeff_eq 2
      simp only [show 1 ≤ 2 by omega, le_refl, ↓reduceIte, show ¬ (3 ≤ 2) by omega,
        show 2 - 1 = 1 by omega, Nat.sub_self, mul_zero, pow_zero, one_mul, mul_zero, sub_zero] at hg
      simp only [bTilde, show 2 * (2 - 1) = 2 by omega, show 1 * (1 - 1) = 0 by omega,
        pow_zero, pow_one, one_mul, neg_one_mul]
      linear_combination -(X ^ 2 * hg)
    | m + 3 =>
      have hu : IsUnit (1 - (X : QOmega⟦X⟧) ^ (2 * (m + 3))) :=
        PowerSeries.isUnit_iff_constantCoeff.mpr (by
          rw [map_sub, map_one, map_pow, PowerSeries.constantCoeff_X, zero_pow (by omega), sub_zero]
          exact isUnit_one)
      apply hu.mul_left_cancel
      rw [bSeries_rec_add_three m, ih (m + 2) (by omega), ih (m + 1) (by omega), ih m (by omega)]
      have hg := G2_coeff_eq (m + 3)
      simp only [show 1 ≤ m + 3 by omega, show 2 ≤ m + 3 by omega, show 3 ≤ m + 3 by omega,
        ↓reduceIte, show m + 3 - 1 = m + 2 by omega, show m + 3 - 2 = m + 1 by omega,
        show m + 3 - 3 = m by omega] at hg
      simp only [bTilde]
      have hs1 : (-1 : QOmega⟦X⟧) ^ (m + 3) = -((-1 : QOmega⟦X⟧) ^ (m + 2)) := by rw [pow_succ]; ring
      have hs2 : (-1 : QOmega⟦X⟧) ^ (m + 3) = (-1 : QOmega⟦X⟧) ^ (m + 1) := by rw [pow_succ, pow_succ]; ring
      have hs3 : (-1 : QOmega⟦X⟧) ^ (m + 3) = -((-1 : QOmega⟦X⟧) ^ m) := by rw [pow_succ, pow_succ, pow_succ]; ring
      have hdeg1 : (m + 3) * (m + 3 - 1) + 2 = 2 * (m + 3) + (m + 2) * (m + 2 - 1) := by
        rw [show m + 3 - 1 = m + 2 by omega, show m + 2 - 1 = m + 1 by omega]; ring
      have hdeg1b : (m + 3) * (m + 3 - 1) + (3 + 2 * (m + 2)) = (4 * m + 11) + (m + 2) * (m + 2 - 1) := by
        rw [show m + 3 - 1 = m + 2 by omega, show m + 2 - 1 = m + 1 by omega]; ring
      have hdeg2 : (m + 3) * (m + 3 - 1) + 2 = (4 * m + 8) + (m + 1) * (m + 1 - 1) := by
        rw [show m + 3 - 1 = m + 2 by omega, show m + 1 - 1 = m by omega]; ring
      have hdeg2b : (m + 3) * (m + 3 - 1) + (6 + 2 * (m + 1)) = (6 * m + 14) + (m + 1) * (m + 1 - 1) := by
        rw [show m + 3 - 1 = m + 2 by omega, show m + 1 - 1 = m by omega]; ring
      have hdeg3 : (m + 3) * (m + 3 - 1) + 4 = (6 * m + 10) + m * (m - 1) := by
        rw [show m + 3 - 1 = m + 2 by omega]
        cases m with | zero => simp | succ k => rw [show k + 1 - 1 = k by omega]; ring
      have hp1 : (-1 : QOmega⟦X⟧) ^ (m + 3) * (X ^ ((m + 3) * (m + 3 - 1)) * X ^ 2) * G2.coeff (m + 2) =
          -X ^ (2 * (m + 3)) * ((-1 : QOmega⟦X⟧) ^ (m + 2) * X ^ ((m + 2) * (m + 2 - 1)) * G2.coeff (m + 2)) := by
        rw [hs1, ← pow_add, hdeg1, pow_add]; ring
      have hp1b : (-1 : QOmega⟦X⟧) ^ (m + 3) * (X ^ ((m + 3) * (m + 3 - 1)) * (X ^ 3 * X ^ (2 * (m + 2)))) * G2.coeff (m + 2) =
          -X ^ (4 * m + 11) * ((-1 : QOmega⟦X⟧) ^ (m + 2) * X ^ ((m + 2) * (m + 2 - 1)) * G2.coeff (m + 2)) := by
        rw [hs1, ← pow_add, ← pow_add, hdeg1b, pow_add]; ring
      have hp2 : (-1 : QOmega⟦X⟧) ^ (m + 3) * (X ^ ((m + 3) * (m + 3 - 1)) * X ^ 2) * G2.coeff (m + 1) =
          X ^ (4 * m + 8) * ((-1 : QOmega⟦X⟧) ^ (m + 1) * X ^ ((m + 1) * (m + 1 - 1)) * G2.coeff (m + 1)) := by
        rw [hs2, ← pow_add, hdeg2, pow_add]; ring
      have hp2b : (-1 : QOmega⟦X⟧) ^ (m + 3) * (X ^ ((m + 3) * (m + 3 - 1)) * (X ^ 6 * X ^ (2 * (m + 1)))) * G2.coeff (m + 1) =
          X ^ (6 * m + 14) * ((-1 : QOmega⟦X⟧) ^ (m + 1) * X ^ ((m + 1) * (m + 1 - 1)) * G2.coeff (m + 1)) := by
        rw [hs2, ← pow_add, ← pow_add, hdeg2b, pow_add]; ring
      have hp3 : (-1 : QOmega⟦X⟧) ^ (m + 3) * (X ^ ((m + 3) * (m + 3 - 1)) * X ^ 4) * G2.coeff m =
          -X ^ (6 * m + 10) * ((-1 : QOmega⟦X⟧) ^ m * X ^ (m * (m - 1)) * G2.coeff m) := by
        rw [hs3, ← pow_add, hdeg3, pow_add]; ring
      have hmul := congrArg (fun t => (-1 : QOmega⟦X⟧) ^ (m + 3) * X ^ ((m + 3) * (m + 3 - 1)) * t) hg
      have hL : (-1 : QOmega⟦X⟧) ^ (m + 3) * X ^ ((m + 3) * (m + 3 - 1)) *
          (G2.coeff (m + 3) + X ^ 2 * G2.coeff (m + 2) - X ^ 2 * G2.coeff (m + 1) - X ^ 4 * G2.coeff m) =
          (-1 : QOmega⟦X⟧) ^ (m + 3) * X ^ ((m + 3) * (m + 3 - 1)) * G2.coeff (m + 3) -
          X ^ (2 * (m + 3)) * ((-1) ^ (m + 2) * X ^ ((m + 2) * (m + 2 - 1)) * G2.coeff (m + 2)) -
          X ^ (4 * m + 8) * ((-1) ^ (m + 1) * X ^ ((m + 1) * (m + 1 - 1)) * G2.coeff (m + 1)) +
          X ^ (6 * m + 10) * ((-1) ^ m * X ^ (m * (m - 1)) * G2.coeff m) := by
        calc _ = (-1 : QOmega⟦X⟧) ^ (m + 3) * X ^ ((m + 3) * (m + 3 - 1)) * G2.coeff (m + 3) +
              (-1) ^ (m + 3) * (X ^ ((m + 3) * (m + 3 - 1)) * X ^ 2) * G2.coeff (m + 2) -
              (-1) ^ (m + 3) * (X ^ ((m + 3) * (m + 3 - 1)) * X ^ 2) * G2.coeff (m + 1) -
              (-1) ^ (m + 3) * (X ^ ((m + 3) * (m + 3 - 1)) * X ^ 4) * G2.coeff m := by ring
          _ = _ := by rw [hp1, hp2, hp3]; ring
      have hR : (-1 : QOmega⟦X⟧) ^ (m + 3) * X ^ ((m + 3) * (m + 3 - 1)) *
          (X ^ (2 * (m + 3)) * G2.coeff (m + 3) - X ^ 3 * (X ^ (2 * (m + 2)) * G2.coeff (m + 2)) +
           X ^ 6 * (X ^ (2 * (m + 1)) * G2.coeff (m + 1))) =
          X ^ (2 * (m + 3)) * ((-1 : QOmega⟦X⟧) ^ (m + 3) * X ^ ((m + 3) * (m + 3 - 1)) * G2.coeff (m + 3)) +
          X ^ (4 * m + 11) * ((-1) ^ (m + 2) * X ^ ((m + 2) * (m + 2 - 1)) * G2.coeff (m + 2)) +
          X ^ (6 * m + 14) * ((-1) ^ (m + 1) * X ^ ((m + 1) * (m + 1 - 1)) * G2.coeff (m + 1)) := by
        calc _ = X ^ (2 * (m + 3)) * ((-1 : QOmega⟦X⟧) ^ (m + 3) * X ^ ((m + 3) * (m + 3 - 1)) * G2.coeff (m + 3)) -
              (-1) ^ (m + 3) * (X ^ ((m + 3) * (m + 3 - 1)) * (X ^ 3 * X ^ (2 * (m + 2)))) * G2.coeff (m + 2) +
              (-1) ^ (m + 3) * (X ^ ((m + 3) * (m + 3 - 1)) * (X ^ 6 * X ^ (2 * (m + 1)))) * G2.coeff (m + 1) := by ring
          _ = _ := by rw [hp1b, hp2b]; ring
      rw [hL, hR] at hmul
      linear_combination -hmul

private lemma countPartitions_eq_sum_card (n : ℕ) (P : Nat.Partition n → Prop) :
    (countPartitions n P : QOmega) =
      ∑ l ∈ range (n + 2), by classical exact (Fintype.card {p : Nat.Partition n // P p ∧ p.parts.card = l} : QOmega) := by
  classical
  have hle : ∀ p : Nat.Partition n, p.parts.card < n + 2 := fun p => by
    have hsum : p.parts.card ≤ p.parts.sum := by
      have := Multiset.card_nsmul_le_sum (s := p.parts) (a := 1) (fun x hx => p.parts_pos hx)
      simpa using this
    rw [p.parts_sum] at hsum; omega
  have heq : {p : Nat.Partition n // P p} ≃ Σ l : Fin (n + 2), {p : Nat.Partition n // P p ∧ p.parts.card = l.1} :=
    { toFun := fun ⟨p, hp⟩ => ⟨⟨p.parts.card, hle p⟩, ⟨p, hp, rfl⟩⟩
      invFun := fun ⟨_, ⟨p, hp, _⟩⟩ => ⟨p, hp⟩
      left_inv := fun ⟨_, _⟩ => rfl
      right_inv := fun ⟨⟨l, hl⟩, ⟨p, hp, hc⟩⟩ => by
        dsimp only at hc ⊢
        cases hc; rfl }
  have hc := Fintype.card_congr heq
  rw [Fintype.card_sigma,
      Fin.sum_univ_eq_sum_range (fun l => Fintype.card {p : Nat.Partition n // P p ∧ p.parts.card = l})] at hc
  rw [countPartitions, hc]; push_cast; rfl

theorem coeff_evalTheta_G2 (n : ℕ) :
    (evalTheta G2).coeff n = (countPartitions n sumCond2 : QOmega) := by
  classical
  rw [countPartitions_eq_sum_card, evalTheta, PowerSeries.coeff_mk]
  refine sum_congr rfl fun l _ => ?_
  have hb := congrArg (PowerSeries.coeff n) (bSeries_eq_bTilde l)
  rw [bSeries, PowerSeries.coeff_mk, bTilde] at hb
  have hC : ((-1 : QOmega⟦X⟧) ^ l * (X : QOmega⟦X⟧) ^ (l * (l - 1)) * G2.coeff l).coeff n =
      (-1 : QOmega) ^ l * ((X : QOmega⟦X⟧) ^ (l * (l - 1)) * G2.coeff l).coeff n := by
    rw [show (-1 : QOmega⟦X⟧) ^ l = C ((-1 : QOmega) ^ l) by simp, mul_assoc, PowerSeries.coeff_C_mul]
  rw [← hC, ← hb]

theorem coeff_evalTheta_G3 (n : ℕ) :
    (evalTheta G3).coeff n = (countPartitions n sumCond3 : QOmega) := by
  classical
  rw [← substQ2_G2, countPartitions_eq_sum_card, evalTheta, PowerSeries.coeff_mk]
  refine sum_congr rfl fun l _ => ?_
  have hc := congrArg (PowerSeries.coeff n) (cSeries_eq l)
  rw [cSeries, PowerSeries.coeff_mk, bSeries_eq_bTilde l, bTilde] at hc
  rw [coeff_substQ2, hc]
  have hC : ((X : QOmega⟦X⟧) ^ (2 * l) * ((-1 : QOmega⟦X⟧) ^ l * X ^ (l * (l - 1)) * G2.coeff l)).coeff n =
      (-1 : QOmega) ^ l * ((X : QOmega⟦X⟧) ^ (l * (l - 1)) * ((X : QOmega⟦X⟧) ^ (2 * l) * G2.coeff l)).coeff n := by
    rw [show (-1 : QOmega⟦X⟧) ^ l = C ((-1 : QOmega) ^ l) by simp]
    have halg : (X : QOmega⟦X⟧) ^ (2 * l) * (C ((-1 : QOmega) ^ l) * X ^ (l * (l - 1)) * G2.coeff l) =
        C ((-1 : QOmega) ^ l) * (X ^ (l * (l - 1)) * (X ^ (2 * l) * G2.coeff l)) := by ring
    rw [halg, PowerSeries.coeff_C_mul]
  rw [hC]

lemma evalTheta_G1_eq : evalTheta G1 = evalTheta G2 + X * evalTheta G3 := by
  rw [G1_eq, sub_mul, one_mul, ← substQ2_G2]
  have h0 := evalTheta_substQ2_add_X_mul G2
  have h1 : evalTheta (PowerSeries.C (X : QOmega⟦X⟧) * (PowerSeries.X * G2)) =
      X * evalTheta (PowerSeries.X * G2) := evalTheta_C_mul X (PowerSeries.X * G2)
  have h2 : evalTheta (substQ2 G2) + evalTheta (PowerSeries.X * G2) = 0 := by
    rw [← evalTheta_add]; exact h0
  have h3 : evalTheta (G2 - PowerSeries.C (X : QOmega⟦X⟧) * (PowerSeries.X * G2)) =
      evalTheta G2 - X * evalTheta (PowerSeries.X * G2) := by
    rw [sub_eq_add_neg, evalTheta_add]
    have hneg : evalTheta (-(PowerSeries.C (X : QOmega⟦X⟧) * (PowerSeries.X * G2))) =
        -(X * evalTheta (PowerSeries.X * G2)) := by
      rw [← h1]; apply PowerSeries.ext; intro k; simp [evalTheta, coeff_mk, sum_neg_distrib]
    rw [hneg, ← sub_eq_add_neg]
  rw [mul_assoc, h3]
  linear_combination -(X * h2)

theorem coeff_evalTheta_G1 (n : ℕ) :
    (evalTheta G1).coeff n = (countPartitions n sumCond1 : QOmega) := by
  classical
  rw [evalTheta_G1_eq, map_add, coeff_evalTheta_G2]
  cases n with
  | zero =>
    have hX : (X * evalTheta G3).coeff 0 = 0 := by simp [PowerSeries.coeff_mul]
    rw [hX, add_zero]
    rw [countPartitions_eq_sum_card, countPartitions_eq_sum_card]
    refine sum_congr rfl fun l _ => ?_
    cases l with
    | zero =>
      have h0 := congrArg (PowerSeries.coeff 0) aSeries_zero
      rw [aSeries, bSeries, PowerSeries.coeff_mk, PowerSeries.coeff_mk] at h0
      exact h0.symm
    | succ l =>
      have h0 := congrArg (PowerSeries.coeff 0) (aSeries_succ l)
      have hX0 : (X * cSeries l).coeff 0 = 0 := by simp [PowerSeries.coeff_mul]
      rw [map_add, hX0, add_zero, aSeries, bSeries, PowerSeries.coeff_mk, PowerSeries.coeff_mk] at h0
      exact h0.symm
  | succ n =>
    rw [PowerSeries.coeff_succ_X_mul, coeff_evalTheta_G3]
    rw [countPartitions_eq_sum_card (n + 1) sumCond1,
        countPartitions_eq_sum_card (n + 1) sumCond2,
        countPartitions_eq_sum_card n sumCond3]
    rw [sum_range_succ' _ (n + 2), sum_range_succ' _ (n + 2)]
    have h0 : (Fintype.card (S1Set (n + 1) 0) : QOmega) = Fintype.card (S2Set (n + 1) 0) := by
      have h := congrArg (PowerSeries.coeff (n + 1)) aSeries_zero
      rw [aSeries, bSeries, PowerSeries.coeff_mk, PowerSeries.coeff_mk] at h
      exact h
    rw [h0]
    have hsucc : ∑ l ∈ range (n + 2), (Fintype.card (S1Set (n + 1) (l + 1)) : QOmega) =
        ∑ l ∈ range (n + 2), (Fintype.card (S2Set (n + 1) (l + 1)) : QOmega) +
        ∑ l ∈ range (n + 2), (Fintype.card (S3Set n l) : QOmega) := by
      rw [← sum_add_distrib]
      refine sum_congr rfl fun l _ => ?_
      have h := congrArg (PowerSeries.coeff (n + 1)) (aSeries_succ l)
      rw [map_add, PowerSeries.coeff_succ_X_mul, aSeries, bSeries, cSeries,
          PowerSeries.coeff_mk, PowerSeries.coeff_mk, PowerSeries.coeff_mk] at h
      exact h
    rw [hsucc]; ring



/-! ## Final assembly of Identities 1, 2, and 3 -/

section FinalAssembly

private lemma map_qPochFin_one (r s M : ℕ) :
    PowerSeries.map QOmega.ofRat (qPochFin (1 : ℚ) r s M) = qPochFin (1 : QOmega) r s M := by
  simp only [qPochFin, map_prod, map_sub, map_one, map_mul, map_pow, PowerSeries.map_X]

private lemma map_qPoch_one (r s : ℕ) :
    PowerSeries.map QOmega.ofRat (qPoch (1 : ℚ) r s) = qPoch (1 : QOmega) r s := by
  apply PowerSeries.ext; intro n
  rw [PowerSeries.coeff_map, qPoch, qPoch, PowerSeries.coeff_mk, PowerSeries.coeff_mk,
      ← PowerSeries.coeff_map, map_qPochFin_one]

private lemma qPoch_2_4_mul_4_4 :
    qPoch (1 : QOmega) 2 4 * qPoch (1 : QOmega) 4 4 =
      qPoch 1 2 12 * qPoch 1 4 12 * qPoch 1 6 12 * qPoch 1 8 12 * qPoch 1 10 12 * qPoch 1 12 12 := by
  have h1 := qPoch_split_three (1 : QOmega) (r := 2) (s := 4) (by omega) (by omega)
  have h2 := qPoch_split_three (1 : QOmega) (r := 4) (s := 4) (by omega) (by omega)
  rw [h1, h2]; ring

private lemma evalTheta_G2_closed :
    evalTheta G2 = qPoch (-1 : QOmega) 2 2 * C ((1 - QOmega.omega) / 3) * (U_prod - C (QOmega.omega ^ 2) * V_prod) := by
  have heq : evalTheta G2 = evalTheta G1 - X * evalTheta G3 := by
    linear_combination -evalTheta_G1_eq
  rw [heq, evalTheta_G1_closed, evalTheta_G3_closed]
  have hU : C ((1 - QOmega.omega ^ 2) / 3) - C ((QOmega.omega - QOmega.omega ^ 2) / 3) =
      (C ((1 - QOmega.omega) / 3) : QOmega⟦X⟧) := by
    rw [← map_sub]; congr 1; ring
  have hV : -C ((1 - QOmega.omega ^ 2) / 3) * C QOmega.omega + C ((QOmega.omega - QOmega.omega ^ 2) / 3) =
      -(C ((1 - QOmega.omega) / 3) * C (QOmega.omega ^ 2) : QOmega⟦X⟧) := by
    rw [neg_mul, ← map_mul, ← map_neg, ← map_add, ← map_mul, ← map_neg]
    congr 1; ring
  calc qPoch (-1 : QOmega) 2 2 * C ((1 - QOmega.omega ^ 2) / 3) * (U_prod - C QOmega.omega * V_prod) -
        qPoch (-1 : QOmega) 2 2 * C ((QOmega.omega - QOmega.omega ^ 2) / 3) * (U_prod - V_prod)
      = qPoch (-1 : QOmega) 2 2 *
          ((C ((1 - QOmega.omega ^ 2) / 3) - C ((QOmega.omega - QOmega.omega ^ 2) / 3)) * U_prod +
           (-C ((1 - QOmega.omega ^ 2) / 3) * C QOmega.omega + C ((QOmega.omega - QOmega.omega ^ 2) / 3)) * V_prod) := by ring
    _ = qPoch (-1 : QOmega) 2 2 *
          (C ((1 - QOmega.omega) / 3) * U_prod - (C ((1 - QOmega.omega) / 3) * C (QOmega.omega ^ 2)) * V_prod) := by
          rw [hU, hV]; ring
    _ = _ := by ring

private noncomputable def prodGenFun1 : ℚ⟦X⟧ :=
  Nat.Partition.genFun (R := ℚ) (fun k _ => if k % 12 ∈ ({1, 4, 6, 8, 11} : Finset ℕ) then 1 else 0)

private noncomputable def prodGenFun2 : ℚ⟦X⟧ :=
  Nat.Partition.genFun (R := ℚ) (fun k c =>
    if (k % 6 = 2 ∨ k % 6 = 3 ∨ k % 6 = 4) ∧ (k % 6 = 3 → c ≤ 1) then 1 else 0)

private noncomputable def prodGenFun3 : ℚ⟦X⟧ :=
  Nat.Partition.genFun (R := ℚ) (fun k _ => if k % 12 ∈ ({4, 5, 6, 7, 8} : Finset ℕ) then 1 else 0)

private lemma evalTheta_G1_eq_prod :
    evalTheta G1 = PowerSeries.map QOmega.ofRat prodGenFun1 := by
  have h1 : qPoch (1 : QOmega) 2 4 * qPoch 1 4 4 * evalTheta G1 = qpiProd 1 := by
    rw [evalTheta_G1_closed]
    calc qPoch (1 : QOmega) 2 4 * qPoch 1 4 4 *
          (qPoch (-1 : QOmega) 2 2 * C ((1 - QOmega.omega ^ 2) / 3) * (U_prod - C QOmega.omega * V_prod))
        = (qPoch (-1 : QOmega) 2 2 * qPoch 1 2 4) *
          (C ((1 - QOmega.omega ^ 2) / 3) * (qPoch 1 4 4 * (U_prod - C QOmega.omega * V_prod))) := by ring
      _ = 1 * qpiProd 1 := by rw [qPoch_euler_neg2, wqb_qpi]
      _ = qpiProd 1 := one_mul _
  have h2 : qPoch (1 : QOmega) 2 4 * qPoch 1 4 4 * qPoch 1 1 12 * qPoch 1 11 12 * evalTheta G1 =
      qPoch 1 12 12 * qPoch 1 2 12 * qPoch 1 10 12 := by
    have hq := qpiProd_mul_eq (r := 1) (by omega) (by omega)
    calc qPoch (1 : QOmega) 2 4 * qPoch 1 4 4 * qPoch 1 1 12 * qPoch 1 11 12 * evalTheta G1
        = (qPoch (1 : QOmega) 2 4 * qPoch 1 4 4 * evalTheta G1) * qPoch 1 1 12 * qPoch 1 11 12 := by ring
      _ = qpiProd 1 * qPoch 1 1 12 * qPoch 1 11 12 := by rw [h1]
      _ = qPoch 1 12 12 * qPoch 1 2 12 * qPoch 1 10 12 := hq
  rw [qPoch_2_4_mul_4_4] at h2
  have huA : IsUnit (qPoch (1 : QOmega) 2 12 * qPoch 1 10 12 * qPoch 1 12 12) :=
    ((isUnit_qPoch 1 (by omega) (by omega)).mul (isUnit_qPoch 1 (by omega) (by omega))).mul
      (isUnit_qPoch 1 (by omega) (by omega))
  have h3 : qPoch (1 : QOmega) 1 12 * qPoch 1 4 12 * qPoch 1 6 12 * qPoch 1 8 12 * qPoch 1 11 12 * evalTheta G1 = 1 := by
    apply huA.mul_left_cancel
    rw [mul_one]
    linear_combination h2
  have hP := congrArg (PowerSeries.map QOmega.ofRat)
    (genFun_prod_mod12_eq ({1, 4, 6, 8, 11} : Finset ℕ) (by decide))
  rw [map_mul, map_one, map_prod] at hP
  simp only [map_qPoch_one] at hP
  have hS : ∏ r ∈ ({1, 4, 6, 8, 11} : Finset ℕ), qPoch (1 : QOmega) r 12 =
      qPoch 1 1 12 * qPoch 1 4 12 * qPoch 1 6 12 * qPoch 1 8 12 * qPoch 1 11 12 := by
    simp [Finset.prod_insert, Finset.prod_singleton, mul_assoc]
  rw [hS] at hP
  have huB : IsUnit (qPoch (1 : QOmega) 1 12 * qPoch 1 4 12 * qPoch 1 6 12 * qPoch 1 8 12 * qPoch 1 11 12) :=
    ((((isUnit_qPoch 1 (by omega) (by omega)).mul (isUnit_qPoch 1 (by omega) (by omega))).mul
      (isUnit_qPoch 1 (by omega) (by omega))).mul (isUnit_qPoch 1 (by omega) (by omega))).mul
      (isUnit_qPoch 1 (by omega) (by omega))
  apply huB.mul_left_cancel
  exact h3.trans hP.symm

private lemma evalTheta_G2_eq_prod :
    evalTheta G2 = PowerSeries.map QOmega.ofRat prodGenFun2 := by
  have h1 : qPoch (1 : QOmega) 2 4 * qPoch 1 4 4 * evalTheta G2 = qpiProd 3 := by
    rw [evalTheta_G2_closed]
    calc qPoch (1 : QOmega) 2 4 * qPoch 1 4 4 *
          (qPoch (-1 : QOmega) 2 2 * C ((1 - QOmega.omega) / 3) * (U_prod - C (QOmega.omega ^ 2) * V_prod))
        = (qPoch (-1 : QOmega) 2 2 * qPoch 1 2 4) *
          (C ((1 - QOmega.omega) / 3) * (qPoch 1 4 4 * (U_prod - C (QOmega.omega ^ 2) * V_prod))) := by ring
      _ = 1 * qpiProd 3 := by rw [qPoch_euler_neg2, wqc_qpi]
      _ = qpiProd 3 := one_mul _
  have h2 : qPoch (1 : QOmega) 2 4 * qPoch 1 4 4 * qPoch 1 3 12 * qPoch 1 9 12 * evalTheta G2 =
      qPoch 1 12 12 * qPoch 1 6 12 * qPoch 1 6 12 := by
    have hq := qpiProd_mul_eq (r := 3) (by omega) (by omega)
    calc qPoch (1 : QOmega) 2 4 * qPoch 1 4 4 * qPoch 1 3 12 * qPoch 1 9 12 * evalTheta G2
        = (qPoch (1 : QOmega) 2 4 * qPoch 1 4 4 * evalTheta G2) * qPoch 1 3 12 * qPoch 1 9 12 := by ring
      _ = qpiProd 3 * qPoch 1 3 12 * qPoch 1 9 12 := by rw [h1]
      _ = qPoch 1 12 12 * qPoch 1 6 12 * qPoch 1 6 12 := hq
  rw [qPoch_2_4_mul_4_4] at h2
  have huA : IsUnit (qPoch (1 : QOmega) 6 12 * qPoch 1 12 12) :=
    (isUnit_qPoch 1 (by omega) (by omega)).mul (isUnit_qPoch 1 (by omega) (by omega))
  have h3 : qPoch (1 : QOmega) 2 12 * qPoch 1 3 12 * qPoch 1 4 12 * qPoch 1 8 12 * qPoch 1 9 12 * qPoch 1 10 12 *
      evalTheta G2 = qPoch 1 6 12 := by
    apply huA.mul_left_cancel
    linear_combination h2
  have hP := congrArg (PowerSeries.map QOmega.ofRat) genFun_prod2_eq
  rw [map_mul, map_prod] at hP
  simp only [map_qPoch_one] at hP
  have hS : ∏ r ∈ ({2, 3, 4, 8, 9, 10} : Finset ℕ), qPoch (1 : QOmega) r 12 =
      qPoch 1 2 12 * qPoch 1 3 12 * qPoch 1 4 12 * qPoch 1 8 12 * qPoch 1 9 12 * qPoch 1 10 12 := by
    simp [Finset.prod_insert, Finset.prod_singleton, mul_assoc]
  rw [hS] at hP
  have huB : IsUnit (qPoch (1 : QOmega) 2 12 * qPoch 1 3 12 * qPoch 1 4 12 * qPoch 1 8 12 * qPoch 1 9 12 * qPoch 1 10 12) :=
    (((((isUnit_qPoch 1 (by omega) (by omega)).mul (isUnit_qPoch 1 (by omega) (by omega))).mul
      (isUnit_qPoch 1 (by omega) (by omega))).mul (isUnit_qPoch 1 (by omega) (by omega))).mul
      (isUnit_qPoch 1 (by omega) (by omega))).mul (isUnit_qPoch 1 (by omega) (by omega))
  apply huB.mul_left_cancel
  exact h3.trans hP.symm

private lemma evalTheta_G3_eq_prod :
    evalTheta G3 = PowerSeries.map QOmega.ofRat prodGenFun3 := by
  have h1X : (X : QOmega⟦X⟧) ^ 1 * (qPoch (1 : QOmega) 2 4 * qPoch 1 4 4 * evalTheta G3) =
      (X : QOmega⟦X⟧) ^ 1 * qpiProd 5 := by
    rw [pow_one]
    calc X * (qPoch (1 : QOmega) 2 4 * qPoch 1 4 4 * evalTheta G3)
        = qPoch (1 : QOmega) 2 4 * qPoch 1 4 4 * (X * evalTheta G3) := by ring
      _ = qPoch (1 : QOmega) 2 4 * qPoch 1 4 4 *
          (qPoch (-1 : QOmega) 2 2 * C ((QOmega.omega - QOmega.omega ^ 2) / 3) * (U_prod - V_prod)) := by
          rw [evalTheta_G3_closed]
      _ = (qPoch (-1 : QOmega) 2 2 * qPoch 1 2 4) *
          (C ((QOmega.omega - QOmega.omega ^ 2) / 3) * (qPoch 1 4 4 * (U_prod - V_prod))) := by ring
      _ = 1 * (X * qpiProd 5) := by rw [qPoch_euler_neg2, wqa_qpi]
      _ = X * qpiProd 5 := one_mul _
  have h1 : qPoch (1 : QOmega) 2 4 * qPoch 1 4 4 * evalTheta G3 = qpiProd 5 :=
    eq_of_X_pow_mul_eq h1X
  have h2 : qPoch (1 : QOmega) 2 4 * qPoch 1 4 4 * qPoch 1 5 12 * qPoch 1 7 12 * evalTheta G3 =
      qPoch 1 12 12 * qPoch 1 10 12 * qPoch 1 2 12 := by
    have hq := qpiProd_mul_eq (r := 5) (by omega) (by omega)
    calc qPoch (1 : QOmega) 2 4 * qPoch 1 4 4 * qPoch 1 5 12 * qPoch 1 7 12 * evalTheta G3
        = (qPoch (1 : QOmega) 2 4 * qPoch 1 4 4 * evalTheta G3) * qPoch 1 5 12 * qPoch 1 7 12 := by ring
      _ = qpiProd 5 * qPoch 1 5 12 * qPoch 1 7 12 := by rw [h1]
      _ = qPoch 1 12 12 * qPoch 1 10 12 * qPoch 1 2 12 := hq
  rw [qPoch_2_4_mul_4_4] at h2
  have huA : IsUnit (qPoch (1 : QOmega) 2 12 * qPoch 1 10 12 * qPoch 1 12 12) :=
    ((isUnit_qPoch 1 (by omega) (by omega)).mul (isUnit_qPoch 1 (by omega) (by omega))).mul
      (isUnit_qPoch 1 (by omega) (by omega))
  have h3 : qPoch (1 : QOmega) 4 12 * qPoch 1 5 12 * qPoch 1 6 12 * qPoch 1 7 12 * qPoch 1 8 12 * evalTheta G3 = 1 := by
    apply huA.mul_left_cancel
    rw [mul_one]
    linear_combination h2
  have hP := congrArg (PowerSeries.map QOmega.ofRat)
    (genFun_prod_mod12_eq ({4, 5, 6, 7, 8} : Finset ℕ) (by decide))
  rw [map_mul, map_one, map_prod] at hP
  simp only [map_qPoch_one] at hP
  have hS : ∏ r ∈ ({4, 5, 6, 7, 8} : Finset ℕ), qPoch (1 : QOmega) r 12 =
      qPoch 1 4 12 * qPoch 1 5 12 * qPoch 1 6 12 * qPoch 1 7 12 * qPoch 1 8 12 := by
    simp [Finset.prod_insert, Finset.prod_singleton, mul_assoc]
  rw [hS] at hP
  have huB : IsUnit (qPoch (1 : QOmega) 4 12 * qPoch 1 5 12 * qPoch 1 6 12 * qPoch 1 7 12 * qPoch 1 8 12) :=
    ((((isUnit_qPoch 1 (by omega) (by omega)).mul (isUnit_qPoch 1 (by omega) (by omega))).mul
      (isUnit_qPoch 1 (by omega) (by omega))).mul (isUnit_qPoch 1 (by omega) (by omega))).mul
      (isUnit_qPoch 1 (by omega) (by omega))
  apply huB.mul_left_cancel
  exact h3.trans hP.symm

theorem main_proof :
    ∀ n : ℕ,
      countPartitions n sumCond1 = countPartitions n prodCond1 ∧
      countPartitions n sumCond2 = countPartitions n prodCond2 ∧
      countPartitions n sumCond3 = countPartitions n prodCond3 := by
  intro n
  refine ⟨?_, ?_, ?_⟩
  · have h := congrArg (PowerSeries.coeff n) evalTheta_G1_eq_prod
    rw [coeff_evalTheta_G1, PowerSeries.coeff_map, prodGenFun1,
        coeff_genFun_indicator (fun k _ => k % 12 ∈ ({1, 4, 6, 8, 11} : Finset ℕ)) n,
        ← QOmega.ofRat_natCast (countPartitions n sumCond1)] at h
    exact Nat.cast_injective (R := ℚ) (QOmega.ofRat_injective h)
  · have h := congrArg (PowerSeries.coeff n) evalTheta_G2_eq_prod
    rw [coeff_evalTheta_G2, PowerSeries.coeff_map, prodGenFun2,
        coeff_genFun_indicator (fun k c => (k % 6 = 2 ∨ k % 6 = 3 ∨ k % 6 = 4) ∧ (k % 6 = 3 → c ≤ 1)) n,
        ← QOmega.ofRat_natCast (countPartitions n sumCond2)] at h
    exact Nat.cast_injective (R := ℚ) (QOmega.ofRat_injective h)
  · have h := congrArg (PowerSeries.coeff n) evalTheta_G3_eq_prod
    rw [coeff_evalTheta_G3, PowerSeries.coeff_map, prodGenFun3,
        coeff_genFun_indicator (fun k _ => k % 12 ∈ ({4, 5, 6, 7, 8} : Finset ℕ)) n,
        ← QOmega.ofRat_natCast (countPartitions n sumCond3)] at h
    exact Nat.cast_injective (R := ℚ) (QOmega.ofRat_injective h)

end FinalAssembly

end OMA.P_arxiv_1803_02515

theorem OMA.root : type_of% @OMA.S_arxiv_1803_02515.main :=
  OMA.P_arxiv_1803_02515.main_proof

/-- Step H3: derived directly from the proved root statement `OMA.root`. -/
theorem OMA.solution : OMA.R_arxiv_1803_02515_R1.H3 :=
  fun n => (OMA.root n).2.2
