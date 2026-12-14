import OMAStatements.S_mo_58566
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Algebra.Polynomial.Eval.Defs
import Mathlib.Algebra.Polynomial.Degree.Operations
import Mathlib.Algebra.Polynomial.Monic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases

namespace OMA.P_mo_58566

open OMA.S_mo_58566
open MvPolynomial

/-! ### Part 1: Rational normal curves `C_d ⊂ ℙᵈ_k` for every degree `d ≥ 2` -/

private lemma veroneseVec_ne_zero {k : Type*} [Field k] (d : ℕ) (v : Fin 2 → k) (hv : v ≠ 0) :
    veroneseVec d v ≠ 0 := by
  intro h0
  apply hv
  funext i
  fin_cases i
  · have h := congr_fun h0 ⟨0, Nat.zero_lt_succ d⟩
    simp only [veroneseVec, Nat.sub_zero, pow_zero, mul_one, Pi.zero_apply] at h
    exact eq_zero_of_pow_eq_zero h
  · have h := congr_fun h0 ⟨d, Nat.lt_succ_self d⟩
    simp only [veroneseVec, Nat.sub_self, pow_zero, one_mul, Pi.zero_apply] at h
    exact eq_zero_of_pow_eq_zero h

private lemma veroneseVec_smul {k : Type*} [Field k] (d : ℕ) (c : k) (v : Fin 2 → k) :
    veroneseVec d (c • v) = c ^ d • veroneseVec d v := by
  funext j
  simp only [veroneseVec, Pi.smul_apply, smul_eq_mul, mul_pow]
  have hj : d - j.val + j.val = d := Nat.sub_add_cancel (Nat.le_of_lt_succ j.isLt)
  calc
    c ^ (d - j.val) * v 0 ^ (d - j.val) * (c ^ j.val * v 1 ^ j.val)
        = (c ^ (d - j.val) * c ^ j.val) * (v 0 ^ (d - j.val) * v 1 ^ j.val) := by ring
    _ = c ^ (d - j.val + j.val) * (v 0 ^ (d - j.val) * v 1 ^ j.val) := by rw [pow_add]
    _ = c ^ d * (v 0 ^ (d - j.val) * v 1 ^ j.val) := by rw [hj]

private noncomputable def veroneseMap {k : Type*} [Field k] (d : ℕ) :
    Projectivization k (Fin 2 → k) → Projectivization k (Fin (d + 1) → k) :=
  fun p => Projectivization.mk k (veroneseVec d p.rep) (veroneseVec_ne_zero d p.rep p.rep_nonzero)

private lemma veroneseMap_mk {k : Type*} [Field k] (d : ℕ) (v : Fin 2 → k) (hv : v ≠ 0) :
    veroneseMap d (Projectivization.mk k v hv) =
      Projectivization.mk k (veroneseVec d v) (veroneseVec_ne_zero d v hv) := by
  unfold veroneseMap
  rw [Projectivization.mk_eq_mk_iff]
  have hmk : Projectivization.mk k (Projectivization.mk k v hv).rep
      (Projectivization.rep_nonzero _) = Projectivization.mk k v hv :=
    Projectivization.mk_rep _
  rw [Projectivization.mk_eq_mk_iff] at hmk
  rcases hmk with ⟨a, ha⟩
  refine ⟨a ^ d, ?_⟩
  change ((a : k) ^ d) • veroneseVec d v = veroneseVec d (Projectivization.mk k v hv).rep
  rw [← ha]
  exact (veroneseVec_smul d (a : k) v).symm

private lemma proj2_eq_of_det_zero {k : Type*} [Field k]
    {p q : Projectivization k (Fin 2 → k)}
    (hdet : p.rep 0 * q.rep 1 - p.rep 1 * q.rep 0 = 0) : p = q := by
  rw [← Projectivization.mk_rep p, ← Projectivization.mk_rep q, Projectivization.mk_eq_mk_iff]
  by_cases hp0 : p.rep 0 = 0
  · have hp1 : p.rep 1 ≠ 0 := by
      intro h1
      apply p.rep_nonzero
      funext i; fin_cases i <;> assumption
    have hq0 : q.rep 0 = 0 := by
      rw [hp0, zero_mul, zero_sub, neg_eq_zero] at hdet
      exact (mul_eq_zero.mp hdet).resolve_left hp1
    have hq1 : q.rep 1 ≠ 0 := by
      intro h1
      apply q.rep_nonzero
      funext i; fin_cases i <;> assumption
    refine ⟨Units.mk0 (p.rep 1 / q.rep 1) (div_ne_zero hp1 hq1), ?_⟩
    funext i
    fin_cases i
    · simp [hp0, hq0]
    · simp [Units.smul_def, smul_eq_mul, div_mul_cancel₀ _ hq1]
  · have hq0 : q.rep 0 ≠ 0 := by
      intro hq0
      rw [hq0, mul_zero, sub_zero] at hdet
      have hq1 : q.rep 1 = 0 := (mul_eq_zero.mp hdet).resolve_left hp0
      apply q.rep_nonzero
      funext i; fin_cases i <;> assumption
    refine ⟨Units.mk0 (p.rep 0 / q.rep 0) (div_ne_zero hp0 hq0), ?_⟩
    funext i
    fin_cases i
    · simp [Units.smul_def, smul_eq_mul, div_mul_cancel₀ _ hq0]
    · change (p.rep 0 / q.rep 0) * q.rep 1 = p.rep 1
      field_simp [hq0]
      calc
        p.rep 0 * q.rep 1 = p.rep 1 * q.rep 0 := sub_eq_zero.mp hdet
        _ = q.rep 0 * p.rep 1 := mul_comm _ _

private lemma veroneseMap_injective {k : Type*} [Field k] {d : ℕ} (hd : 1 ≤ d) :
    Function.Injective (veroneseMap (k := k) d) := by
  intro p q hpq
  unfold veroneseMap at hpq
  rw [Projectivization.mk_eq_mk_iff] at hpq
  rcases hpq with ⟨c, hc⟩
  apply proj2_eq_of_det_zero
  by_cases hp0 : p.rep 0 = 0
  · have h0 := congr_fun hc ⟨0, Nat.zero_lt_succ d⟩
    simp only [Units.smul_def, Pi.smul_apply, smul_eq_mul, veroneseVec, Nat.sub_zero,
      pow_zero, mul_one, hp0] at h0
    have hq0d : q.rep 0 ^ d = 0 := by
      rw [zero_pow (by omega : d ≠ 0)] at h0
      exact (mul_eq_zero.mp h0).resolve_left c.ne_zero
    have hq0 : q.rep 0 = 0 := eq_zero_of_pow_eq_zero hq0d
    simp [hp0, hq0]
  · have h0 := congr_fun hc ⟨0, Nat.zero_lt_succ d⟩
    have h1 := congr_fun hc ⟨1, by omega⟩
    simp only [Units.smul_def, Pi.smul_apply, smul_eq_mul, veroneseVec, Nat.sub_zero,
      pow_zero, mul_one, pow_one] at h0 h1
    have hq0 : q.rep 0 ≠ 0 := by
      intro hq0
      rw [hq0, zero_pow (by omega : d ≠ 0), mul_zero] at h0
      exact pow_ne_zero d hp0 h0.symm
    have hmul : (c : k) * q.rep 0 ^ (d - 1) * (p.rep 0 * q.rep 1 - p.rep 1 * q.rep 0) = 0 := by
      have hd_eq : q.rep 0 ^ d = q.rep 0 ^ (d - 1) * q.rep 0 := by
        rw [← pow_succ, Nat.sub_add_cancel hd]
      have hpd_eq : p.rep 0 ^ d = p.rep 0 ^ (d - 1) * p.rep 0 := by
        rw [← pow_succ, Nat.sub_add_cancel hd]
      calc
        (c : k) * q.rep 0 ^ (d - 1) * (p.rep 0 * q.rep 1 - p.rep 1 * q.rep 0)
            = p.rep 0 * ((c : k) * (q.rep 0 ^ (d - 1) * q.rep 1)) -
                p.rep 1 * ((c : k) * (q.rep 0 ^ (d - 1) * q.rep 0)) := by ring
        _ = p.rep 0 * (p.rep 0 ^ (d - 1) * p.rep 1) - p.rep 1 * ((c : k) * q.rep 0 ^ d) := by
          rw [h1, ← hd_eq]
        _ = p.rep 0 * (p.rep 0 ^ (d - 1) * p.rep 1) - p.rep 1 * p.rep 0 ^ d := by rw [h0]
        _ = p.rep 0 * (p.rep 0 ^ (d - 1) * p.rep 1) - p.rep 1 * (p.rep 0 ^ (d - 1) * p.rep 0) := by
          rw [hpd_eq]
        _ = 0 := by ring
    have hnz : (c : k) * q.rep 0 ^ (d - 1) ≠ 0 :=
      mul_ne_zero c.ne_zero (pow_ne_zero (d - 1) hq0)
    exact (mul_eq_zero.mp hmul).resolve_left hnz

private lemma osculatingForm_veroneseVec {k : Type*} [Field k] (d : ℕ) (v u : Fin 2 → k) :
    osculatingForm d v (veroneseVec d u) = (v 1 * u 0 - v 0 * u 1) ^ d := by
  unfold osculatingForm veroneseVec
  rw [Fin.sum_univ_eq_sum_range (fun j => (Nat.choose d j : k) * v 1 ^ (d - j) * (-v 0) ^ j *
    (u 0 ^ (d - j) * u 1 ^ j))]
  rw [sub_eq_add_neg, add_comm (v 1 * u 0), add_pow]
  refine Finset.sum_congr rfl fun j _ => ?_
  have h1 : (-(v 0 * u 1)) ^ j = (-v 0) ^ j * u 1 ^ j := by
    rw [← neg_mul, mul_pow]
  have h2 : (v 1 * u 0) ^ (d - j) = v 1 ^ (d - j) * u 0 ^ (d - j) := mul_pow _ _ _
  rw [h1, h2]
  ring

private lemma succ_mul_choose_eq : ∀ n j : ℕ, (n + 1) * n.choose j = (n + 1).choose (j + 1) * (j + 1) := by
  intro n
  induction n with
  | zero =>
    intro j
    cases j with
    | zero => simp
    | succ j => simp [Nat.choose_eq_zero_of_lt (by omega : 1 < j + 2)]
  | succ n ih =>
    intro j
    cases j with
    | zero => simp
    | succ j =>
      rw [Nat.choose_succ_succ (n + 1) (j + 1), Nat.choose_succ_succ n j]
      have h1 := ih j
      have h2 := ih (j + 1)
      calc
        (n + 1 + 1) * (n.choose j + n.choose (j + 1))
            = (n + 1) * n.choose j + n.choose j + (n + 1) * n.choose (j + 1) + n.choose (j + 1) := by ring
        _ = (n + 1).choose (j + 1) * (j + 1) + n.choose j + (n + 1).choose (j + 2) * (j + 2) +
              n.choose (j + 1) := by rw [h1, h2]
        _ = (n + 1).choose (j + 1) * (j + 1) + (n + 1).choose (j + 1) +
              (n + 1).choose (j + 2) * (j + 2) := by
            rw [Nat.choose_succ_succ n j]; ring
        _ = ((n + 1).choose (j + 1) + (n + 1).choose (j + 2)) * (j + 1 + 1) := by ring

private lemma choose_mul_sub_eq {d j : ℕ} (hj : j ≤ d) :
    d.choose j * (d - j) = d * (d - 1).choose j := by
  cases d with
  | zero => simp
  | succ n =>
    simp only [Nat.add_sub_cancel]
    have h := Nat.choose_succ_right_eq (n + 1) j
    have h2 := succ_mul_choose_eq n j
    rw [← h, h2]

private lemma choose_mul_eq {d j : ℕ} (hj : 1 ≤ j) :
    d.choose j * j = d * (d - 1).choose (j - 1) := by
  cases d with
  | zero =>
    rcases Nat.exists_eq_succ_of_ne_zero (by omega : j ≠ 0) with ⟨m, rfl⟩
    simp
  | succ n =>
    rcases Nat.exists_eq_succ_of_ne_zero (by omega : j ≠ 0) with ⟨m, rfl⟩
    simp only [Nat.add_sub_cancel]
    exact (succ_mul_choose_eq n m).symm

private lemma osculatingForm_veroneseDeriv {k : Type*} [Field k] {d : ℕ} (hd : 2 ≤ d)
    (v w : Fin 2 → k) :
    osculatingForm d v (veroneseDeriv d v w) = 0 := by
  unfold osculatingForm veroneseDeriv
  simp_rw [mul_add]
  rw [Finset.sum_add_distrib]
  have hsum1 :
      (∑ j : Fin (d + 1),
        (d.choose j.val : k) * v 1 ^ (d - j.val) * (-v 0) ^ j.val *
          (((d - j.val : ℕ) : k) * v 0 ^ (d - j.val - 1) * w 0 * v 1 ^ j.val)) = 0 := by
    rw [Fin.sum_univ_eq_sum_range (fun j =>
      (d.choose j : k) * v 1 ^ (d - j) * (-v 0) ^ j *
        (((d - j : ℕ) : k) * v 0 ^ (d - j - 1) * w 0 * v 1 ^ j))]
    rw [Finset.sum_range_succ, Nat.sub_self, Nat.cast_zero, zero_mul, zero_mul, zero_mul,
      mul_zero, add_zero]
    have hterm : ∀ j ∈ Finset.range d,
        (d.choose j : k) * v 1 ^ (d - j) * (-v 0) ^ j *
          (((d - j : ℕ) : k) * v 0 ^ (d - j - 1) * w 0 * v 1 ^ j) =
        (d : k) * v 0 ^ (d - 1) * v 1 ^ d * w 0 *
          ((-1 : k) ^ j * (1 : k) ^ (d - 1 - j) * ((d - 1).choose j : k)) := by
      intro j hj
      have hjlt : j < d := Finset.mem_range.mp hj
      have hch : (d.choose j : k) * ((d - j : ℕ) : k) = (d : k) * ((d - 1).choose j : k) := by
        rw [← Nat.cast_mul, ← Nat.cast_mul, choose_mul_sub_eq (Nat.le_of_lt hjlt)]
      have hpow0 : (-v 0) ^ j * v 0 ^ (d - j - 1) = (-1 : k) ^ j * v 0 ^ (d - 1) := by
        rw [neg_eq_neg_one_mul, mul_pow, mul_assoc, ← pow_add]
        congr 2
        omega
      have hpow1 : v 1 ^ (d - j) * v 1 ^ j = v 1 ^ d := by
        rw [← pow_add, Nat.sub_add_cancel (Nat.le_of_lt hjlt)]
      calc
        (d.choose j : k) * v 1 ^ (d - j) * (-v 0) ^ j *
            (((d - j : ℕ) : k) * v 0 ^ (d - j - 1) * w 0 * v 1 ^ j)
            = ((d.choose j : k) * ((d - j : ℕ) : k)) *
                ((-v 0) ^ j * v 0 ^ (d - j - 1)) * (v 1 ^ (d - j) * v 1 ^ j) * w 0 := by ring
        _ = ((d : k) * ((d - 1).choose j : k)) * ((-1 : k) ^ j * v 0 ^ (d - 1)) * v 1 ^ d * w 0 := by
          rw [hch, hpow0, hpow1]
        _ = (d : k) * v 0 ^ (d - 1) * v 1 ^ d * w 0 *
              ((-1 : k) ^ j * (1 : k) ^ (d - 1 - j) * ((d - 1).choose j : k)) := by
          rw [one_pow]; ring
    rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum]
    have hbin : (∑ j ∈ Finset.range d,
        (-1 : k) ^ j * (1 : k) ^ (d - 1 - j) * ((d - 1).choose j : k)) = 0 := by
      have h1 : (∑ j ∈ Finset.range d,
          (-1 : k) ^ j * (1 : k) ^ (d - 1 - j) * ((d - 1).choose j : k)) =
        (∑ j ∈ Finset.range ((d - 1) + 1),
          (-1 : k) ^ j * (1 : k) ^ (d - 1 - j) * ((d - 1).choose j : k)) := by
        congr 2; omega
      rw [h1, ← add_pow, neg_add_cancel, zero_pow (by omega : d - 1 ≠ 0)]
    rw [hbin, mul_zero]
  have hsum2 :
      (∑ j : Fin (d + 1),
        (d.choose j.val : k) * v 1 ^ (d - j.val) * (-v 0) ^ j.val *
          ((j.val : k) * v 0 ^ (d - j.val) * v 1 ^ (j.val - 1) * w 1)) = 0 := by
    rw [Fin.sum_univ_eq_sum_range (fun j =>
      (d.choose j : k) * v 1 ^ (d - j) * (-v 0) ^ j *
        ((j : k) * v 0 ^ (d - j) * v 1 ^ (j - 1) * w 1))]
    rw [Finset.sum_range_succ', Nat.cast_zero, zero_mul, zero_mul, zero_mul, mul_zero, add_zero]
    have hterm : ∀ j ∈ Finset.range d,
        (d.choose (j + 1) : k) * v 1 ^ (d - (j + 1)) * (-v 0) ^ (j + 1) *
          (((j + 1 : ℕ) : k) * v 0 ^ (d - (j + 1)) * v 1 ^ (j + 1 - 1) * w 1) =
        -(d : k) * v 0 ^ d * v 1 ^ (d - 1) * w 1 *
          ((-1 : k) ^ j * (1 : k) ^ (d - 1 - j) * ((d - 1).choose j : k)) := by
      intro j hj
      have hjlt : j < d := Finset.mem_range.mp hj
      have hch : (d.choose (j + 1) : k) * ((j + 1 : ℕ) : k) = (d : k) * ((d - 1).choose j : k) := by
        have hnat := choose_mul_eq (d := d) (j := j + 1) (by omega)
        simp only [Nat.add_sub_cancel] at hnat
        rw [← Nat.cast_mul, ← Nat.cast_mul, hnat]
      have hpow0 : (-v 0) ^ (j + 1) * v 0 ^ (d - (j + 1)) = -((-1 : k) ^ j * v 0 ^ d) := by
        rw [neg_eq_neg_one_mul, mul_pow, mul_assoc, ← pow_add, pow_succ]
        have hexp : j + 1 + (d - (j + 1)) = d := Nat.add_sub_cancel' (by omega)
        rw [hexp]
        ring
      have hpow1 : v 1 ^ (d - (j + 1)) * v 1 ^ (j + 1 - 1) = v 1 ^ (d - 1) := by
        rw [← pow_add]
        congr 1
        omega
      calc
        (d.choose (j + 1) : k) * v 1 ^ (d - (j + 1)) * (-v 0) ^ (j + 1) *
            (((j + 1 : ℕ) : k) * v 0 ^ (d - (j + 1)) * v 1 ^ (j + 1 - 1) * w 1)
            = ((d.choose (j + 1) : k) * ((j + 1 : ℕ) : k)) *
                ((-v 0) ^ (j + 1) * v 0 ^ (d - (j + 1))) *
                (v 1 ^ (d - (j + 1)) * v 1 ^ (j + 1 - 1)) * w 1 := by ring
        _ = ((d : k) * ((d - 1).choose j : k)) * (-((-1 : k) ^ j * v 0 ^ d)) *
              v 1 ^ (d - 1) * w 1 := by rw [hch, hpow0, hpow1]
        _ = -(d : k) * v 0 ^ d * v 1 ^ (d - 1) * w 1 *
              ((-1 : k) ^ j * (1 : k) ^ (d - 1 - j) * ((d - 1).choose j : k)) := by
          rw [one_pow]; ring
    rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum]
    have hbin : (∑ j ∈ Finset.range d,
        (-1 : k) ^ j * (1 : k) ^ (d - 1 - j) * ((d - 1).choose j : k)) = 0 := by
      have h1 : (∑ j ∈ Finset.range d,
          (-1 : k) ^ j * (1 : k) ^ (d - 1 - j) * ((d - 1).choose j : k)) =
        (∑ j ∈ Finset.range ((d - 1) + 1),
          (-1 : k) ^ j * (1 : k) ^ (d - 1 - j) * ((d - 1).choose j : k)) := by
        congr 2; omega
      rw [h1, ← add_pow, neg_add_cancel, zero_pow (by omega : d - 1 ≠ 0)]
    rw [hbin, mul_zero]
  rw [hsum1, hsum2, add_zero]

private lemma osculatingForm_linear {k : Type*} [Field k] (d : ℕ) (v : Fin 2 → k)
    (a b : k) (z₁ z₂ : Fin (d + 1) → k) :
    osculatingForm d v (a • z₁ + b • z₂) =
      a * osculatingForm d v z₁ + b * osculatingForm d v z₂ := by
  unfold osculatingForm
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  ring

private lemma osculatingForm_zero_on_tangent {k : Type*} [Field k] {d : ℕ} (hd : 2 ≤ d)
    (p : Projectivization k (Fin 2 → k)) (q : Projectivization k (Fin (d + 1) → k))
    (hq : inVeroneseTangent d p q) :
    osculatingForm d p.rep q.rep = 0 := by
  rcases hq with ⟨w, a, b, hrep⟩
  rw [hrep, osculatingForm_linear, osculatingForm_veroneseVec,
    osculatingForm_veroneseDeriv hd]
  have h0 : p.rep 1 * p.rep 0 - p.rep 0 * p.rep 1 = 0 := by ring
  rw [h0, zero_pow (by omega : d ≠ 0), mul_zero, mul_zero, add_zero]

private lemma inVeroneseTangent_iff_eq {k : Type*} [Field k] {d : ℕ} (hd : 2 ≤ d)
    (p q : Projectivization k (Fin 2 → k)) :
    inVeroneseTangent d p (veroneseMap d q) ↔ q = p := by
  constructor
  · intro htan
    have hosc := osculatingForm_zero_on_tangent hd p (veroneseMap d q) htan
    have hmk : Projectivization.mk k (veroneseMap d q).rep (Projectivization.rep_nonzero _) =
        Projectivization.mk k (veroneseVec d q.rep) (veroneseVec_ne_zero d q.rep q.rep_nonzero) :=
      Projectivization.mk_rep (veroneseMap d q)
    rw [Projectivization.mk_eq_mk_iff] at hmk
    rcases hmk with ⟨c, hc⟩
    have hosc' : (c : k) * osculatingForm d p.rep (veroneseVec d q.rep) = 0 := by
      have hlin := osculatingForm_linear d p.rep (c : k) 0 (veroneseVec d q.rep) 0
      simp only [zero_smul, add_zero, zero_mul] at hlin
      rw [← hlin]
      rw [← Units.smul_def, hc]
      exact hosc
    have hosc0 : osculatingForm d p.rep (veroneseVec d q.rep) = 0 :=
      (mul_eq_zero.mp hosc').resolve_left c.ne_zero
    rw [osculatingForm_veroneseVec] at hosc0
    have hdet0 : p.rep 1 * q.rep 0 - p.rep 0 * q.rep 1 = 0 := by
      by_contra hne
      exact pow_ne_zero d hne hosc0
    have hdet : q.rep 0 * p.rep 1 - q.rep 1 * p.rep 0 = 0 := by
      calc
        q.rep 0 * p.rep 1 - q.rep 1 * p.rep 0 = p.rep 1 * q.rep 0 - p.rep 0 * q.rep 1 := by ring
        _ = 0 := hdet0
    exact proj2_eq_of_det_zero hdet
  · rintro rfl
    have hmk : Projectivization.mk k (veroneseMap d q).rep (Projectivization.rep_nonzero _) =
        Projectivization.mk k (veroneseVec d q.rep) (veroneseVec_ne_zero d q.rep q.rep_nonzero) :=
      Projectivization.mk_rep (veroneseMap d q)
    rw [Projectivization.mk_eq_mk_iff] at hmk
    rcases hmk with ⟨c, hc⟩
    refine ⟨0, (c : k), 0, ?_⟩
    simp only [zero_smul, add_zero]
    exact hc.symm

private noncomputable def proj2_complement_equiv {k : Type*} [Field k]
    (p : Projectivization k (Fin 2 → k)) :
    {q : Projectivization k (Fin 2 → k) // q ≠ p} ≃ k := by
  classical
  let w : Fin 2 → k :=
    if p.rep 0 = 0 then ![-(p.rep 1)⁻¹, 0] else ![0, (p.rep 0)⁻¹]
  have hdet_pw : p.rep 0 * w 1 - p.rep 1 * w 0 = 1 := by
    by_cases hp0 : p.rep 0 = 0
    · have hp1 : p.rep 1 ≠ 0 := by
        intro h1; apply p.rep_nonzero; funext i; fin_cases i <;> assumption
      simp [w, hp0, hp1]
    · simp [w, hp0]
  have hcomb_ne : ∀ t : k, t • p.rep + w ≠ 0 := by
    intro t h0
    have h0' : (t • p.rep + w) 0 = 0 := congr_fun h0 0
    have h1' : (t • p.rep + w) 1 = 0 := congr_fun h0 1
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] at h0' h1'
    have : p.rep 0 * (t * p.rep 1 + w 1) - p.rep 1 * (t * p.rep 0 + w 0) = 0 := by
      rw [h0', h1']; ring
    have : p.rep 0 * w 1 - p.rep 1 * w 0 = 0 := by
      calc
        p.rep 0 * w 1 - p.rep 1 * w 0
            = p.rep 0 * (t * p.rep 1 + w 1) - p.rep 1 * (t * p.rep 0 + w 0) := by ring
        _ = 0 := this
    rw [hdet_pw] at this
    exact one_ne_zero this
  have hcomb_ne_p : ∀ t : k, Projectivization.mk k (t • p.rep + w) (hcomb_ne t) ≠ p := by
    intro t heq
    conv_rhs at heq => rw [← Projectivization.mk_rep p]
    rw [Projectivization.mk_eq_mk_iff] at heq
    rcases heq with ⟨c, hc⟩
    have h0' := congr_fun hc 0
    have h1' := congr_fun hc 1
    simp only [Units.smul_def, Pi.add_apply, Pi.smul_apply, smul_eq_mul] at h0' h1'
    have hzero : p.rep 0 * w 1 - p.rep 1 * w 0 = 0 := by
      calc
        p.rep 0 * w 1 - p.rep 1 * w 0
            = p.rep 0 * (t * p.rep 1 + w 1) - p.rep 1 * (t * p.rep 0 + w 0) := by ring
        _ = p.rep 0 * ((c : k) * p.rep 1) - p.rep 1 * ((c : k) * p.rep 0) := by rw [← h0', ← h1']
        _ = 0 := by ring
    rw [hdet_pw] at hzero
    exact one_ne_zero hzero
  refine
    { toFun := fun q => (q.1.rep 0 * w 1 - q.1.rep 1 * w 0) /
        (p.rep 0 * q.1.rep 1 - p.rep 1 * q.1.rep 0)
      invFun := fun t => ⟨Projectivization.mk k (t • p.rep + w) (hcomb_ne t), hcomb_ne_p t⟩
      left_inv := ?_
      right_inv := ?_ }
  · rintro ⟨q, hqp⟩
    apply Subtype.ext
    dsimp only
    conv_rhs => rw [← Projectivization.mk_rep q]
    rw [Projectivization.mk_eq_mk_iff]
    have hdet_ne : p.rep 0 * q.rep 1 - p.rep 1 * q.rep 0 ≠ 0 := by
      intro h0
      exact hqp (proj2_eq_of_det_zero h0).symm
    refine ⟨Units.mk0 (p.rep 0 * q.rep 1 - p.rep 1 * q.rep 0)⁻¹ (inv_ne_zero hdet_ne), ?_⟩
    funext i
    simp only [Units.smul_def, Units.val_mk0, Pi.smul_apply, Pi.add_apply, smul_eq_mul]
    fin_cases i
    · change (p.rep 0 * q.rep 1 - p.rep 1 * q.rep 0)⁻¹ * q.rep 0 =
        (q.rep 0 * w 1 - q.rep 1 * w 0) / (p.rep 0 * q.rep 1 - p.rep 1 * q.rep 0) * p.rep 0 + w 0
      field_simp [hdet_ne]
      calc
        q.rep 0 = q.rep 0 * 1 := (mul_one _).symm
        _ = q.rep 0 * (p.rep 0 * w 1 - p.rep 1 * w 0) := by rw [hdet_pw]
        _ = p.rep 0 * (q.rep 0 * w 1 - q.rep 1 * w 0) +
              (p.rep 0 * q.rep 1 - p.rep 1 * q.rep 0) * w 0 := by ring
    · change (p.rep 0 * q.rep 1 - p.rep 1 * q.rep 0)⁻¹ * q.rep 1 =
        (q.rep 0 * w 1 - q.rep 1 * w 0) / (p.rep 0 * q.rep 1 - p.rep 1 * q.rep 0) * p.rep 1 + w 1
      field_simp [hdet_ne]
      calc
        q.rep 1 = q.rep 1 * 1 := (mul_one _).symm
        _ = q.rep 1 * (p.rep 0 * w 1 - p.rep 1 * w 0) := by rw [hdet_pw]
        _ = p.rep 1 * (q.rep 0 * w 1 - q.rep 1 * w 0) +
              (p.rep 0 * q.rep 1 - p.rep 1 * q.rep 0) * w 1 := by ring
  · intro t
    dsimp only
    have hmk : Projectivization.mk k (Projectivization.mk k (t • p.rep + w) (hcomb_ne t)).rep
        (Projectivization.rep_nonzero _) =
        Projectivization.mk k (t • p.rep + w) (hcomb_ne t) :=
      Projectivization.mk_rep _
    rw [Projectivization.mk_eq_mk_iff] at hmk
    rcases hmk with ⟨c, hc⟩
    have h0' := congr_fun hc 0
    have h1' := congr_fun hc 1
    simp only [Units.smul_def, Pi.add_apply, Pi.smul_apply, smul_eq_mul] at h0' h1'
    rw [← h0', ← h1']
    have hnum : (c : k) * (t * p.rep 0 + w 0) * w 1 - (c : k) * (t * p.rep 1 + w 1) * w 0 =
        (c : k) * t := by
      calc
        (c : k) * (t * p.rep 0 + w 0) * w 1 - (c : k) * (t * p.rep 1 + w 1) * w 0
            = (c : k) * t * (p.rep 0 * w 1 - p.rep 1 * w 0) := by ring
        _ = (c : k) * t * 1 := by rw [hdet_pw]
        _ = (c : k) * t := mul_one _
    have hden : p.rep 0 * ((c : k) * (t * p.rep 1 + w 1)) -
        p.rep 1 * ((c : k) * (t * p.rep 0 + w 0)) = (c : k) := by
      calc
        p.rep 0 * ((c : k) * (t * p.rep 1 + w 1)) - p.rep 1 * ((c : k) * (t * p.rep 0 + w 0))
            = (c : k) * (p.rep 0 * w 1 - p.rep 1 * w 0) := by ring
        _ = (c : k) * 1 := by rw [hdet_pw]
        _ = (c : k) := mul_one _
    rw [hnum, hden, mul_div_cancel_left₀ t c.ne_zero]

private lemma rootsHyperplane_veroneseVec {k : Type*} [Field k] (d : ℕ) (r : Fin d → k)
    (v : Fin 2 → k) :
    rootsHyperplane d r (veroneseVec d v) = ∏ i : Fin d, (v 0 - r i * v 1) := by
  unfold rootsHyperplane veroneseVec
  set P : Polynomial k := ∏ i : Fin d, (Polynomial.X - Polynomial.C (r i))
  have hmonic_deg : ∀ s : Finset (Fin d),
      (∏ i ∈ s, (Polynomial.X - Polynomial.C (r i))).Monic ∧
      (∏ i ∈ s, (Polynomial.X - Polynomial.C (r i))).natDegree = s.card := by
    intro s
    induction s using Finset.induction_on with
    | empty =>
      exact ⟨Polynomial.monic_one, by simp⟩
    | insert a s ha ih =>
      rw [Finset.prod_insert ha, Finset.card_insert_of_notMem ha]
      have hm1 : (Polynomial.X - Polynomial.C (r a)).Monic := Polynomial.monic_X_sub_C (r a)
      refine ⟨hm1.mul ih.1, ?_⟩
      rw [hm1.natDegree_mul ih.1, Polynomial.natDegree_X_sub_C, ih.2, add_comm]
  have hmonic : P.Monic := (hmonic_deg Finset.univ).1
  have hdeg : P.natDegree = d := by
    simpa using (hmonic_deg Finset.univ).2
  by_cases hv1 : v 1 = 0
  · rw [Finset.sum_eq_single ⟨0, Nat.zero_lt_succ d⟩]
    · simp only [Nat.sub_zero, pow_zero, mul_one, hv1, mul_zero, sub_zero,
        Finset.prod_const, Finset.card_univ, Fintype.card_fin]
      have hlead : P.coeff d = 1 := by
        rw [← hdeg]
        exact hmonic.leadingCoeff
      rw [hlead, one_mul]
    · intro j _ hj0
      have hjpos : j.val ≠ 0 := fun h => hj0 (Fin.ext h)
      simp [hv1, zero_pow hjpos]
    · intro h; exact (h (Finset.mem_univ _)).elim
  · have heval : P.eval (v 0 / v 1) =
        ∑ j : Fin (d + 1), P.coeff (d - j.val) * (v 0 / v 1) ^ (d - j.val) := by
      rw [Polynomial.eval_eq_sum_range, hdeg]
      rw [← Fin.sum_univ_eq_sum_range (fun j => P.coeff j * (v 0 / v 1) ^ j)]
      refine Fintype.sum_equiv (Fin.revPerm) _ _ fun j => ?_
      simp [Fin.revPerm, Fin.val_rev, Nat.sub_sub_self (Nat.le_of_lt_succ j.isLt)]
    have hprod_eval : P.eval (v 0 / v 1) = ∏ i : Fin d, (v 0 / v 1 - r i) := by
      simp [P, Polynomial.eval_prod]
    calc
      ∑ j : Fin (d + 1), P.coeff (d - j.val) * (v 0 ^ (d - j.val) * v 1 ^ j.val)
          = v 1 ^ d * ∑ j : Fin (d + 1), P.coeff (d - j.val) * (v 0 / v 1) ^ (d - j.val) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ => ?_
        have hj : d - j.val + j.val = d := Nat.sub_add_cancel (Nat.le_of_lt_succ j.isLt)
        rw [div_pow]
        field_simp [hv1]
        rw [mul_assoc, ← pow_add, add_comm j.val, hj]
      _ = v 1 ^ d * ∏ i : Fin d, (v 0 / v 1 - r i) := by rw [← heval, hprod_eval]
      _ = (∏ _i : Fin d, v 1) * ∏ i : Fin d, (v 0 / v 1 - r i) := by
        simp [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
      _ = ∏ i : Fin d, (v 1 * (v 0 / v 1 - r i)) := by rw [← Finset.prod_mul_distrib]
      _ = ∏ i : Fin d, (v 0 - r i * v 1) := by
        refine Finset.prod_congr rfl fun i _ => ?_
        field_simp [hv1]

private lemma rootsHyperplane_section_equiv {k : Type*} [Field k] (d : ℕ)
    (r : Fin d → k) (hr : Function.Injective r) :
    Nonempty ({q : Projectivization k (Fin 2 → k) //
      rootsHyperplane d r (veroneseMap d q).rep = 0} ≃ Fin d) := by
  have hvec_ne : ∀ i : Fin d, (![r i, 1] : Fin 2 → k) ≠ 0 := by
    intro i h0
    have h1 := congr_fun h0 1
    simp at h1
  have hmem : ∀ i : Fin d,
      rootsHyperplane d r (veroneseMap d (Projectivization.mk k ![r i, 1] (hvec_ne i))).rep = 0 := by
    intro i
    have hmk : Projectivization.mk k
        (veroneseMap d (Projectivization.mk k ![r i, 1] (hvec_ne i))).rep
        (Projectivization.rep_nonzero _) =
        Projectivization.mk k (veroneseVec d ![r i, 1])
          (veroneseVec_ne_zero d ![r i, 1] (hvec_ne i)) := by
      rw [Projectivization.mk_rep, veroneseMap_mk]
    rw [Projectivization.mk_eq_mk_iff] at hmk
    rcases hmk with ⟨c, hc⟩
    have hlin : rootsHyperplane d r ((c : k) • veroneseVec d ![r i, 1]) =
        (c : k) * rootsHyperplane d r (veroneseVec d ![r i, 1]) := by
      unfold rootsHyperplane
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      simp only [Pi.smul_apply, smul_eq_mul]
      ring
    rw [← hc, Units.smul_def, hlin, rootsHyperplane_veroneseVec]
    have hzero : (∏ j : Fin d, ((![r i, 1] : Fin 2 → k) 0 - r j * (![r i, 1] : Fin 2 → k) 1)) = 0 := by
      refine Finset.prod_eq_zero (Finset.mem_univ i) ?_
      simp
    rw [hzero, mul_zero]
  let f : Fin d → {q : Projectivization k (Fin 2 → k) //
      rootsHyperplane d r (veroneseMap d q).rep = 0} :=
    fun i => ⟨Projectivization.mk k ![r i, 1] (hvec_ne i), hmem i⟩
  have hbij : Function.Bijective f := by
    constructor
    · intro i j hij
      have hmk : Projectivization.mk k ![r i, 1] (hvec_ne i) =
          Projectivization.mk k ![r j, 1] (hvec_ne j) := congr_arg Subtype.val hij
      rw [Projectivization.mk_eq_mk_iff] at hmk
      rcases hmk with ⟨c, hc⟩
      have h1 := congr_fun hc 1
      have h0 := congr_fun hc 0
      simp [Units.smul_def] at h0 h1
      rw [h1] at h0
      simp at h0
      exact hr h0.symm
    · rintro ⟨q, hq⟩
      have hmk : Projectivization.mk k (veroneseMap d q).rep (Projectivization.rep_nonzero _) =
          Projectivization.mk k (veroneseVec d q.rep) (veroneseVec_ne_zero d q.rep q.rep_nonzero) :=
        Projectivization.mk_rep (veroneseMap d q)
      rw [Projectivization.mk_eq_mk_iff] at hmk
      rcases hmk with ⟨c, hc⟩
      have hlin : rootsHyperplane d r ((c : k) • veroneseVec d q.rep) =
          (c : k) * rootsHyperplane d r (veroneseVec d q.rep) := by
        unfold rootsHyperplane
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ => ?_
        simp only [Pi.smul_apply, smul_eq_mul]
        ring
      rw [← hc, Units.smul_def, hlin, rootsHyperplane_veroneseVec] at hq
      have hprod0 : (∏ i : Fin d, (q.rep 0 - r i * q.rep 1)) = 0 :=
        (mul_eq_zero.mp hq).resolve_left c.ne_zero
      rcases Finset.prod_eq_zero_iff.mp hprod0 with ⟨i, _, hi⟩
      refine ⟨i, Subtype.ext ?_⟩
      dsimp only [f]
      rw [← Projectivization.mk_rep q, Projectivization.mk_eq_mk_iff]
      have hq1 : q.rep 1 ≠ 0 := by
        intro h1
        rw [h1, mul_zero, sub_zero] at hi
        apply q.rep_nonzero
        funext l; fin_cases l <;> assumption
      refine ⟨Units.mk0 (q.rep 1)⁻¹ (inv_ne_zero hq1), ?_⟩
      funext l
      fin_cases l
      · change (q.rep 1)⁻¹ * q.rep 0 = r i
        have hq0 : q.rep 0 = r i * q.rep 1 := sub_eq_zero.mp hi
        rw [hq0]
        field_simp [hq1]
      · change (q.rep 1)⁻¹ * q.rep 1 = 1
        exact inv_mul_cancel₀ hq1
  exact ⟨(Equiv.ofBijective f hbij).symm⟩

/-! ### Part 2: Smooth cubic rational normal surface scroll `S_{1,2} ⊂ ℙ⁴_k` -/

private lemma scroll_covered_by_four_charts {k : Type*} [Field k]
    (x : Projectivization k (Fin 5 → k)) (hx : onCubicScroll x) :
    x.rep 0 ≠ 0 ∨ x.rep 2 ≠ 0 ∨ x.rep 3 ≠ 0 ∨ x.rep 4 ≠ 0 := by
  by_contra h
  push Not at h
  rcases h with ⟨h0, h2, h3, h4⟩
  have hm0 := hx 0
  simp only [scrollMinor, map_sub, map_mul, map_pow, eval_X, h0, h2, zero_mul, zero_sub,
    neg_eq_zero] at hm0
  have h1 : x.rep 1 = 0 := sq_eq_zero_iff.mp hm0
  apply x.rep_nonzero
  funext i
  fin_cases i <;> assumption

private noncomputable def scrollChartEquivOfWitness {k : Type*} [Field k] (i : Fin 5)
    (v : Fin 5 → MvPolynomial (Fin 2) k) (u : Fin 2 → MvPolynomial (Fin 5) k)
    (hm0 : aeval v (scrollMinor (k := k) 0) = 0)
    (hm1 : aeval v (scrollMinor (k := k) 1) = 0)
    (hm2 : aeval v (scrollMinor (k := k) 2) = 0)
    (hxi : aeval v (X i - 1 : MvPolynomial (Fin 5) k) = 0)
    (hright : ∀ j : Fin 2, aeval v (u j) = X j)
    (hleft : ∀ l : Fin 5, aeval u (v l) - X l ∈ scrollChartIdeal (k := k) i) :
    (MvPolynomial (Fin 5) k ⧸ scrollChartIdeal (k := k) i) ≃ₐ[k] MvPolynomial (Fin 2) k := by
  let I := scrollChartIdeal (k := k) i
  have hker : ∀ a ∈ I, aeval v a = 0 := by
    intro a ha
    refine Submodule.span_induction ?_ ?_ ?_ ?_ ha
    · intro x hx
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
      rcases hx with rfl | rfl | rfl | rfl
      · exact hm0
      · exact hm1
      · exact hm2
      · exact hxi
    · exact map_zero _
    · intro x y _ _ hx hy; rw [map_add, hx, hy, add_zero]
    · intro r x _ hx; rw [smul_eq_mul, map_mul, hx, mul_zero]
  let φ : (MvPolynomial (Fin 5) k ⧸ I) →ₐ[k] MvPolynomial (Fin 2) k :=
    Ideal.Quotient.liftₐ I (aeval v) hker
  let ψ : MvPolynomial (Fin 2) k →ₐ[k] (MvPolynomial (Fin 5) k ⧸ I) :=
    (Ideal.Quotient.mkₐ k I).comp (aeval u)
  refine AlgEquiv.ofAlgHom φ ψ ?_ ?_
  · apply MvPolynomial.algHom_ext
    intro j
    simp only [AlgHom.comp_apply, AlgHom.id_apply, ψ, φ, Ideal.Quotient.mkₐ_eq_mk,
      Ideal.Quotient.liftₐ_apply, aeval_X]
    exact hright j
  · apply Ideal.Quotient.algHom_ext
    apply MvPolynomial.algHom_ext
    intro l
    simp only [AlgHom.comp_apply, AlgHom.id_apply, ψ, φ, Ideal.Quotient.mkₐ_eq_mk,
      Ideal.Quotient.liftₐ_apply]
    change Ideal.Quotient.mk I ((aeval u) ((Ideal.Quotient.lift I (aeval v).toRingHom hker)
      (Ideal.Quotient.mk I (X l)))) = Ideal.Quotient.mk I (X l)
    rw [Ideal.Quotient.lift_mk]
    change Ideal.Quotient.mk I ((aeval u) ((aeval v) (X l))) = Ideal.Quotient.mk I (X l)
    rw [aeval_X, Ideal.Quotient.eq]
    exact hleft l

private lemma scroll_chart_equivs {k : Type*} [Field k] :
    ∀ i ∈ ({0, 2, 3, 4} : Finset (Fin 5)),
      Nonempty ((MvPolynomial (Fin 5) k ⧸ scrollChartIdeal (k := k) i) ≃ₐ[k]
        MvPolynomial (Fin 2) k) := by
  intro i hi
  simp only [Finset.mem_insert, Finset.mem_singleton] at hi
  have hmem0 : ∀ j : Fin 5, scrollMinor (k := k) 0 ∈ scrollChartIdeal (k := k) j :=
    fun j => Ideal.subset_span (by simp)
  have hmem1 : ∀ j : Fin 5, scrollMinor (k := k) 1 ∈ scrollChartIdeal (k := k) j :=
    fun j => Ideal.subset_span (by simp)
  have hmem2 : ∀ j : Fin 5, scrollMinor (k := k) 2 ∈ scrollChartIdeal (k := k) j :=
    fun j => Ideal.subset_span (by simp)
  have hmemX : ∀ j : Fin 5, (X j - 1 : MvPolynomial (Fin 5) k) ∈ scrollChartIdeal (k := k) j :=
    fun j => Ideal.subset_span (by simp)
  rcases hi with rfl | rfl | rfl | rfl
  · -- Chart U₀ (z₀ = 1): [1 : a : a² : b : ab]
    refine ⟨scrollChartEquivOfWitness 0 ![1, X 0, X 0 ^ 2, X 1, X 0 * X 1] ![X 1, X 3]
      ?_ ?_ ?_ ?_ ?_ ?_⟩
    · simp [scrollMinor]
    · simp [scrollMinor]
    · simp [scrollMinor]; ring
    · simp
    · intro j; fin_cases j <;> simp
    · intro l
      fin_cases l
      · change (aeval ![X 1, X 3] (1 : MvPolynomial (Fin 2) k) : MvPolynomial (Fin 5) k) - X 0 ∈ scrollChartIdeal 0
        have h : (aeval ![X 1, X 3] (1 : MvPolynomial (Fin 2) k) : MvPolynomial (Fin 5) k) - X 0 =
            -(X 0 - 1) := by simp
        rw [h]
        exact (scrollChartIdeal 0).neg_mem (hmemX 0)
      · simp
      · change (aeval ![X 1, X 3] (X 0 ^ 2 : MvPolynomial (Fin 2) k) : MvPolynomial (Fin 5) k) - X 2 ∈ scrollChartIdeal 0
        have h : (aeval ![X 1, X 3] (X 0 ^ 2 : MvPolynomial (Fin 2) k) : MvPolynomial (Fin 5) k) - X 2 =
            -(scrollMinor 0) + X 2 * (X 0 - 1) := by simp [scrollMinor]; ring
        rw [h]
        exact (scrollChartIdeal 0).add_mem ((scrollChartIdeal 0).neg_mem (hmem0 0))
          ((scrollChartIdeal 0).mul_mem_left _ (hmemX 0))
      · simp
      · change (aeval ![X 1, X 3] (X 0 * X 1 : MvPolynomial (Fin 2) k) : MvPolynomial (Fin 5) k) - X 4 ∈ scrollChartIdeal 0
        have h : (aeval ![X 1, X 3] (X 0 * X 1 : MvPolynomial (Fin 2) k) : MvPolynomial (Fin 5) k) - X 4 =
            -(scrollMinor 1) + X 4 * (X 0 - 1) := by simp [scrollMinor]; ring
        rw [h]
        exact (scrollChartIdeal 0).add_mem ((scrollChartIdeal 0).neg_mem (hmem1 0))
          ((scrollChartIdeal 0).mul_mem_left _ (hmemX 0))
  · -- Chart U₂ (z₂ = 1): [a² : a : 1 : ab : b]
    refine ⟨scrollChartEquivOfWitness 2 ![X 0 ^ 2, X 0, 1, X 0 * X 1, X 1] ![X 1, X 4]
      ?_ ?_ ?_ ?_ ?_ ?_⟩
    · simp [scrollMinor]
    · simp [scrollMinor]; ring
    · simp [scrollMinor]
    · simp
    · intro j; fin_cases j <;> simp
    · intro l
      fin_cases l
      · change (aeval ![X 1, X 4] (X 0 ^ 2 : MvPolynomial (Fin 2) k) : MvPolynomial (Fin 5) k) - X 0 ∈ scrollChartIdeal 2
        have h : (aeval ![X 1, X 4] (X 0 ^ 2 : MvPolynomial (Fin 2) k) : MvPolynomial (Fin 5) k) - X 0 =
            -(scrollMinor 0) + X 0 * (X 2 - 1) := by simp [scrollMinor]; ring
        rw [h]
        exact (scrollChartIdeal 2).add_mem ((scrollChartIdeal 2).neg_mem (hmem0 2))
          ((scrollChartIdeal 2).mul_mem_left _ (hmemX 2))
      · simp
      · change (aeval ![X 1, X 4] (1 : MvPolynomial (Fin 2) k) : MvPolynomial (Fin 5) k) - X 2 ∈ scrollChartIdeal 2
        have h : (aeval ![X 1, X 4] (1 : MvPolynomial (Fin 2) k) : MvPolynomial (Fin 5) k) - X 2 =
            -(X 2 - 1) := by simp
        rw [h]
        exact (scrollChartIdeal 2).neg_mem (hmemX 2)
      · change (aeval ![X 1, X 4] (X 0 * X 1 : MvPolynomial (Fin 2) k) : MvPolynomial (Fin 5) k) - X 3 ∈ scrollChartIdeal 2
        have h : (aeval ![X 1, X 4] (X 0 * X 1 : MvPolynomial (Fin 2) k) : MvPolynomial (Fin 5) k) - X 3 =
            scrollMinor 2 + X 3 * (X 2 - 1) := by simp [scrollMinor]; ring
        rw [h]
        exact (scrollChartIdeal 2).add_mem (hmem2 2)
          ((scrollChartIdeal 2).mul_mem_left _ (hmemX 2))
      · simp
  · -- Chart U₃ (z₃ = 1): [a : ab : ab² : 1 : b]
    refine ⟨scrollChartEquivOfWitness 3 ![X 0, X 0 * X 1, X 0 * X 1 ^ 2, 1, X 1] ![X 0, X 4]
      ?_ ?_ ?_ ?_ ?_ ?_⟩
    · simp [scrollMinor]; ring
    · simp [scrollMinor]
    · simp [scrollMinor]; ring
    · simp
    · intro j; fin_cases j <;> simp
    · intro l
      fin_cases l
      · simp
      · change (aeval ![X 0, X 4] (X 0 * X 1 : MvPolynomial (Fin 2) k) : MvPolynomial (Fin 5) k) - X 1 ∈ scrollChartIdeal 3
        have h : (aeval ![X 0, X 4] (X 0 * X 1 : MvPolynomial (Fin 2) k) : MvPolynomial (Fin 5) k) - X 1 =
            scrollMinor 1 + X 1 * (X 3 - 1) := by simp [scrollMinor]; ring
        rw [h]
        exact (scrollChartIdeal 3).add_mem (hmem1 3)
          ((scrollChartIdeal 3).mul_mem_left _ (hmemX 3))
      · change (aeval ![X 0, X 4] (X 0 * X 1 ^ 2 : MvPolynomial (Fin 2) k) : MvPolynomial (Fin 5) k) - X 2 ∈ scrollChartIdeal 3
        have h : (aeval ![X 0, X 4] (X 0 * X 1 ^ 2 : MvPolynomial (Fin 2) k) : MvPolynomial (Fin 5) k) - X 2 =
            X 4 * scrollMinor 1 + X 1 * X 4 * (X 3 - 1) + scrollMinor 2 + X 2 * (X 3 - 1) := by
          simp [scrollMinor]; ring
        rw [h]
        exact (scrollChartIdeal 3).add_mem
          ((scrollChartIdeal 3).add_mem
            ((scrollChartIdeal 3).add_mem
              ((scrollChartIdeal 3).mul_mem_left _ (hmem1 3))
              ((scrollChartIdeal 3).mul_mem_left _ (hmemX 3)))
            (hmem2 3))
          ((scrollChartIdeal 3).mul_mem_left _ (hmemX 3))
      · change (aeval ![X 0, X 4] (1 : MvPolynomial (Fin 2) k) : MvPolynomial (Fin 5) k) - X 3 ∈ scrollChartIdeal 3
        have h : (aeval ![X 0, X 4] (1 : MvPolynomial (Fin 2) k) : MvPolynomial (Fin 5) k) - X 3 =
            -(X 3 - 1) := by simp
        rw [h]
        exact (scrollChartIdeal 3).neg_mem (hmemX 3)
      · simp
  · -- Chart U₄ (z₄ = 1): [ab² : ab : a : b : 1]
    refine ⟨scrollChartEquivOfWitness 4 ![X 0 * X 1 ^ 2, X 0 * X 1, X 0, X 1, 1] ![X 2, X 3]
      ?_ ?_ ?_ ?_ ?_ ?_⟩
    · simp [scrollMinor]; ring
    · simp [scrollMinor]; ring
    · simp [scrollMinor]
    · simp
    · intro j; fin_cases j <;> simp
    · intro l
      fin_cases l
      · change (aeval ![X 2, X 3] (X 0 * X 1 ^ 2 : MvPolynomial (Fin 2) k) : MvPolynomial (Fin 5) k) - X 0 ∈ scrollChartIdeal 4
        have h : (aeval ![X 2, X 3] (X 0 * X 1 ^ 2 : MvPolynomial (Fin 2) k) : MvPolynomial (Fin 5) k) - X 0 =
            -(X 3 * scrollMinor 2) + X 1 * X 3 * (X 4 - 1) - scrollMinor 1 + X 0 * (X 4 - 1) := by
          simp [scrollMinor]; ring
        rw [h]
        exact (scrollChartIdeal 4).add_mem
          ((scrollChartIdeal 4).sub_mem
            ((scrollChartIdeal 4).add_mem
              ((scrollChartIdeal 4).neg_mem ((scrollChartIdeal 4).mul_mem_left _ (hmem2 4)))
              ((scrollChartIdeal 4).mul_mem_left _ (hmemX 4)))
            (hmem1 4))
          ((scrollChartIdeal 4).mul_mem_left _ (hmemX 4))
      · change (aeval ![X 2, X 3] (X 0 * X 1 : MvPolynomial (Fin 2) k) : MvPolynomial (Fin 5) k) - X 1 ∈ scrollChartIdeal 4
        have h : (aeval ![X 2, X 3] (X 0 * X 1 : MvPolynomial (Fin 2) k) : MvPolynomial (Fin 5) k) - X 1 =
            -(scrollMinor 2) + X 1 * (X 4 - 1) := by simp [scrollMinor]; ring
        rw [h]
        exact (scrollChartIdeal 4).add_mem ((scrollChartIdeal 4).neg_mem (hmem2 4))
          ((scrollChartIdeal 4).mul_mem_left _ (hmemX 4))
      · simp
      · simp
      · change (aeval ![X 2, X 3] (1 : MvPolynomial (Fin 2) k) : MvPolynomial (Fin 5) k) - X 4 ∈ scrollChartIdeal 4
        have h : (aeval ![X 2, X 3] (1 : MvPolynomial (Fin 2) k) : MvPolynomial (Fin 5) k) - X 4 =
            -(X 4 - 1) := by simp
        rw [h]
        exact (scrollChartIdeal 4).neg_mem (hmemX 4)

private lemma scrollBaseVec_on_scroll {k : Type*} [Field k] :
    ∃ hp0 : scrollBaseVec (k := k) ≠ 0,
      onCubicScroll (Projectivization.mk k scrollBaseVec hp0) := by
  have hp0 : scrollBaseVec (k := k) ≠ 0 := by
    intro h0
    have h3 := congr_fun h0 3
    simp [scrollBaseVec] at h3
  refine ⟨hp0, ?_⟩
  have hmk : Projectivization.mk k (Projectivization.mk k scrollBaseVec hp0).rep
      (Projectivization.rep_nonzero _) = Projectivization.mk k scrollBaseVec hp0 :=
    Projectivization.mk_rep _
  rw [Projectivization.mk_eq_mk_iff] at hmk
  rcases hmk with ⟨c, hc⟩
  intro m
  have hrep : (Projectivization.mk k scrollBaseVec hp0).rep = (c : k) • scrollBaseVec := hc.symm
  rw [hrep]
  fin_cases m <;> simp [scrollMinor, scrollBaseVec]

private lemma inScrollTangentAt_base {k : Type*} [Field k]
    (x : Projectivization k (Fin 5 → k)) :
    inScrollTangentAt scrollBaseVec x ↔ x.rep 1 = 0 ∧ x.rep 2 = 0 := by
  unfold inScrollTangentAt
  have hm0 : (∑ j : Fin 5, eval scrollBaseVec (pderiv j (scrollMinor (k := k) 0)) * x.rep j) = 0 := by
    rw [Fin.sum_univ_five]
    simp [scrollMinor, scrollBaseVec, Derivation.leibniz, pderiv_X]
  have hm1 : (∑ j : Fin 5, eval scrollBaseVec (pderiv j (scrollMinor (k := k) 1)) * x.rep j) =
      -x.rep 1 := by
    rw [Fin.sum_univ_five]
    simp [scrollMinor, scrollBaseVec, Derivation.leibniz, pderiv_X]
  have hm2 : (∑ j : Fin 5, eval scrollBaseVec (pderiv j (scrollMinor (k := k) 2)) * x.rep j) =
      -x.rep 2 := by
    rw [Fin.sum_univ_five]
    simp [scrollMinor, scrollBaseVec, Derivation.leibniz, pderiv_X]
  constructor
  · intro h
    have h1 := h 1; rw [hm1] at h1
    have h2 := h 2; rw [hm2] at h2
    exact ⟨neg_eq_zero.mp h1, neg_eq_zero.mp h2⟩
  · rintro ⟨h1, h2⟩ m
    fin_cases m
    · exact hm0
    · change (∑ j : Fin 5, eval scrollBaseVec (pderiv j (scrollMinor (k := k) 1)) * x.rep j) = 0
      rw [hm1, h1, neg_zero]
    · change (∑ j : Fin 5, eval scrollBaseVec (pderiv j (scrollMinor (k := k) 2)) * x.rep j) = 0
      rw [hm2, h2, neg_zero]

private lemma scroll_not_in_tangent_iff {k : Type*} [Field k]
    (x : Projectivization k (Fin 5 → k)) (hx : onCubicScroll x) :
    ¬ inScrollTangentAt scrollBaseVec x ↔ x.rep 2 ≠ 0 := by
  rw [inScrollTangentAt_base]
  constructor
  · intro h h2
    apply h
    have hm0 := hx 0
    simp only [scrollMinor, map_sub, map_mul, map_pow, eval_X, h2, mul_zero, zero_sub,
      neg_eq_zero] at hm0
    exact ⟨sq_eq_zero_iff.mp hm0, h2⟩
  · intro h2 ⟨_, h2'⟩
    exact h2 h2'

private lemma scroll_complement_equiv {k : Type*} [Field k] :
    Nonempty ({x : Projectivization k (Fin 5 → k) //
      onCubicScroll x ∧ ¬ inScrollTangentAt scrollBaseVec x} ≃ (Fin 2 → k)) := by
  have hv_ne : ∀ u : Fin 2 → k, (![u 0 ^ 2, u 0, 1, u 0 * u 1, u 1] : Fin 5 → k) ≠ 0 := by
    intro u h0
    have h2 := congr_fun h0 2
    simp at h2
  have hv_on : ∀ u : Fin 2 → k,
      onCubicScroll (Projectivization.mk k ![u 0 ^ 2, u 0, 1, u 0 * u 1, u 1] (hv_ne u)) := by
    intro u
    have hmk : Projectivization.mk k
        (Projectivization.mk k ![u 0 ^ 2, u 0, 1, u 0 * u 1, u 1] (hv_ne u)).rep
        (Projectivization.rep_nonzero _) =
        Projectivization.mk k ![u 0 ^ 2, u 0, 1, u 0 * u 1, u 1] (hv_ne u) :=
      Projectivization.mk_rep _
    rw [Projectivization.mk_eq_mk_iff] at hmk
    rcases hmk with ⟨c, hc⟩
    intro m
    rw [← hc]
    fin_cases m <;> simp [scrollMinor, Units.smul_def] <;> ring
  have hv_nt : ∀ u : Fin 2 → k,
      ¬ inScrollTangentAt scrollBaseVec
          (Projectivization.mk k ![u 0 ^ 2, u 0, 1, u 0 * u 1, u 1] (hv_ne u)) := by
    intro u
    rw [scroll_not_in_tangent_iff _ (hv_on u)]
    have hmk : Projectivization.mk k
        (Projectivization.mk k ![u 0 ^ 2, u 0, 1, u 0 * u 1, u 1] (hv_ne u)).rep
        (Projectivization.rep_nonzero _) =
        Projectivization.mk k ![u 0 ^ 2, u 0, 1, u 0 * u 1, u 1] (hv_ne u) :=
      Projectivization.mk_rep _
    rw [Projectivization.mk_eq_mk_iff] at hmk
    rcases hmk with ⟨c, hc⟩
    rw [← hc]
    simp [Units.smul_def, c.ne_zero]
  refine ⟨
    { toFun := fun x => ![x.1.rep 1 / x.1.rep 2, x.1.rep 4 / x.1.rep 2]
      invFun := fun u => ⟨Projectivization.mk k ![u 0 ^ 2, u 0, 1, u 0 * u 1, u 1] (hv_ne u),
        hv_on u, hv_nt u⟩
      left_inv := ?_
      right_inv := ?_ }⟩
  · rintro ⟨x, hx_on, hx_nt⟩
    apply Subtype.ext
    dsimp only
    have hx2 : x.rep 2 ≠ 0 := (scroll_not_in_tangent_iff x hx_on).mp hx_nt
    conv_rhs => rw [← Projectivization.mk_rep x]
    rw [Projectivization.mk_eq_mk_iff]
    refine ⟨Units.mk0 (x.rep 2)⁻¹ (inv_ne_zero hx2), ?_⟩
    have hm0 : x.rep 0 * x.rep 2 - x.rep 1 ^ 2 = 0 := by simpa [scrollMinor] using hx_on 0
    have hm2 : x.rep 1 * x.rep 4 - x.rep 2 * x.rep 3 = 0 := by simpa [scrollMinor] using hx_on 2
    funext i
    simp only [Units.smul_def, Units.val_mk0, Pi.smul_apply, smul_eq_mul]
    fin_cases i
    · change (x.rep 2)⁻¹ * x.rep 0 = (x.rep 1 / x.rep 2) ^ 2
      field_simp [hx2]
      rw [mul_comm]
      exact sub_eq_zero.mp hm0
    · change (x.rep 2)⁻¹ * x.rep 1 = x.rep 1 / x.rep 2
      field_simp [hx2]
    · change (x.rep 2)⁻¹ * x.rep 2 = 1
      exact inv_mul_cancel₀ hx2
    · change (x.rep 2)⁻¹ * x.rep 3 = (x.rep 1 / x.rep 2) * (x.rep 4 / x.rep 2)
      field_simp [hx2]
      exact (sub_eq_zero.mp hm2).symm
    · change (x.rep 2)⁻¹ * x.rep 4 = x.rep 4 / x.rep 2
      field_simp [hx2]
  · intro u
    dsimp only
    have hmk : Projectivization.mk k
        (Projectivization.mk k ![u 0 ^ 2, u 0, 1, u 0 * u 1, u 1] (hv_ne u)).rep
        (Projectivization.rep_nonzero _) =
        Projectivization.mk k ![u 0 ^ 2, u 0, 1, u 0 * u 1, u 1] (hv_ne u) :=
      Projectivization.mk_rep _
    rw [Projectivization.mk_eq_mk_iff] at hmk
    rcases hmk with ⟨c, hc⟩
    rw [← hc]
    funext i
    fin_cases i
    · simp [Units.smul_def, c.ne_zero]
    · simp [Units.smul_def, c.ne_zero]

private lemma scroll_cubic_section_equiv {k : Type*} [Field k] [CharZero k] :
    Nonempty ({x : Projectivization k (Fin 5 → k) //
      onCubicScroll x ∧ inCubicSectionPlane x} ≃ Fin 3) := by
  let pts : Fin 3 → (Fin 5 → k) :=
    ![![1, 0, 0, -2, 0], ![1, 2, 4, 2, 4], ![1, -1, 1, -1, 1]]
  have hpts_ne : ∀ i : Fin 3, pts i ≠ 0 := by
    intro i h0
    have h := congr_fun h0 0
    fin_cases i <;> simp [pts] at h
  have hpts_on : ∀ i : Fin 3, onCubicScroll (Projectivization.mk k (pts i) (hpts_ne i)) := by
    intro i
    have hmk : Projectivization.mk k (Projectivization.mk k (pts i) (hpts_ne i)).rep
        (Projectivization.rep_nonzero _) = Projectivization.mk k (pts i) (hpts_ne i) :=
      Projectivization.mk_rep _
    rw [Projectivization.mk_eq_mk_iff] at hmk
    rcases hmk with ⟨c, hc⟩
    intro m
    rw [← hc]
    fin_cases i <;> fin_cases m <;> simp [pts, scrollMinor, Units.smul_def] <;> ring
  have hpts_pl : ∀ i : Fin 3,
      inCubicSectionPlane (Projectivization.mk k (pts i) (hpts_ne i)) := by
    intro i
    have hmk : Projectivization.mk k (Projectivization.mk k (pts i) (hpts_ne i)).rep
        (Projectivization.rep_nonzero _) = Projectivization.mk k (pts i) (hpts_ne i) :=
      Projectivization.mk_rep _
    rw [Projectivization.mk_eq_mk_iff] at hmk
    rcases hmk with ⟨c, hc⟩
    unfold inCubicSectionPlane
    rw [← hc]
    fin_cases i <;> constructor <;> simp [pts, Units.smul_def] <;> ring
  let f : Fin 3 → {x : Projectivization k (Fin 5 → k) //
      onCubicScroll x ∧ inCubicSectionPlane x} :=
    fun i => ⟨Projectivization.mk k (pts i) (hpts_ne i), hpts_on i, hpts_pl i⟩
  have hbij : Function.Bijective f := by
    constructor
    · intro i j hij
      have hmk : Projectivization.mk k (pts i) (hpts_ne i) =
          Projectivization.mk k (pts j) (hpts_ne j) := congr_arg Subtype.val hij
      rw [Projectivization.mk_eq_mk_iff] at hmk
      rcases hmk with ⟨c, hc⟩
      have h0 := congr_fun hc 0
      have h1 := congr_fun hc 1
      fin_cases i <;> fin_cases j
      · rfl
      · simp [pts, Units.smul_def] at h0 h1
      · simp [pts, Units.smul_def] at h0 h1
      · simp [pts, Units.smul_def] at h0 h1
      · rfl
      · simp [pts, Units.smul_def] at h0 h1; rw [h0] at h1; norm_num at h1
      · simp [pts, Units.smul_def] at h0 h1
      · simp [pts, Units.smul_def] at h0 h1; rw [h0] at h1; norm_num at h1
      · rfl
    · rintro ⟨x, hx_on, hx_pl⟩
      have hm0 : x.rep 0 * x.rep 2 - x.rep 1 ^ 2 = 0 := by simpa [scrollMinor] using hx_on 0
      have hm1 : x.rep 0 * x.rep 4 - x.rep 1 * x.rep 3 = 0 := by simpa [scrollMinor] using hx_on 1
      have hm2 : x.rep 1 * x.rep 4 - x.rep 2 * x.rep 3 = 0 := by simpa [scrollMinor] using hx_on 2
      rcases hx_pl with ⟨hpl1, hpl2⟩
      have hx0 : x.rep 0 ≠ 0 := by
        intro h0
        rw [h0, zero_mul, zero_sub, neg_eq_zero] at hm0
        have h1 : x.rep 1 = 0 := sq_eq_zero_iff.mp hm0
        rw [h0, mul_zero, sub_zero] at hpl1 hpl2
        have h43 : x.rep 4 = x.rep 3 := sub_eq_zero.mp hpl1
        have h23 : x.rep 2 = x.rep 3 := sub_eq_zero.mp hpl2
        rw [h1, zero_mul, zero_sub, neg_eq_zero, h23] at hm2
        have h3 : x.rep 3 = 0 := by
          have : x.rep 3 ^ 2 = 0 := by rw [sq]; exact hm2
          exact sq_eq_zero_iff.mp this
        rw [h3] at h23 h43
        apply x.rep_nonzero
        funext l; fin_cases l <;> assumption
      set a : k := x.rep 1 / x.rep 0
      set b : k := x.rep 3 / x.rep 0
      have hx1 : x.rep 1 = a * x.rep 0 := (div_mul_cancel₀ _ hx0).symm
      have hx3 : x.rep 3 = b * x.rep 0 := (div_mul_cancel₀ _ hx0).symm
      have hx2 : x.rep 2 = a ^ 2 * x.rep 0 := by
        apply mul_right_cancel₀ hx0
        calc
          x.rep 2 * x.rep 0 = x.rep 0 * x.rep 2 := mul_comm _ _
          _ = x.rep 1 ^ 2 := sub_eq_zero.mp hm0
          _ = (a * x.rep 0) ^ 2 := by rw [hx1]
          _ = a ^ 2 * x.rep 0 * x.rep 0 := by ring
      have hx4 : x.rep 4 = a * b * x.rep 0 := by
        apply mul_right_cancel₀ hx0
        calc
          x.rep 4 * x.rep 0 = x.rep 0 * x.rep 4 := mul_comm _ _
          _ = x.rep 1 * x.rep 3 := sub_eq_zero.mp hm1
          _ = (a * x.rep 0) * (b * x.rep 0) := by rw [hx1, hx3]
          _ = a * b * x.rep 0 * x.rep 0 := by ring
      have hb_eq : b = a ^ 2 - 2 := by
        have h : (a ^ 2 - 2 - b) * x.rep 0 = 0 := by
          calc
            (a ^ 2 - 2 - b) * x.rep 0 = a ^ 2 * x.rep 0 - 2 * x.rep 0 - b * x.rep 0 := by ring
            _ = x.rep 2 - 2 * x.rep 0 - x.rep 3 := by rw [← hx2, ← hx3]
            _ = 0 := hpl2
        have h0 := (mul_eq_zero.mp h).resolve_right hx0
        exact (sub_eq_zero.mp h0).symm
      have ha_cubic : a * (a - 2) * (a + 1) = 0 := by
        have h : (a * b - b - 2) * x.rep 0 = 0 := by
          calc
            (a * b - b - 2) * x.rep 0 = a * b * x.rep 0 - b * x.rep 0 - 2 * x.rep 0 := by ring
            _ = x.rep 4 - x.rep 3 - 2 * x.rep 0 := by rw [← hx4, ← hx3]
            _ = 0 := hpl1
        have h0 := (mul_eq_zero.mp h).resolve_right hx0
        rw [hb_eq] at h0
        calc
          a * (a - 2) * (a + 1) = a * (a ^ 2 - 2) - (a ^ 2 - 2) - 2 := by ring
          _ = 0 := h0
      have hcases : a = 0 ∨ a = 2 ∨ a = -1 := by
        rcases mul_eq_zero.mp ha_cubic with h12 | h3
        · rcases mul_eq_zero.mp h12 with h1 | h2
          · exact Or.inl h1
          · exact Or.inr (Or.inl (sub_eq_zero.mp h2))
        · exact Or.inr (Or.inr (eq_neg_of_add_eq_zero_left h3))
      rcases hcases with ha | ha | ha
      · refine ⟨0, Subtype.ext ?_⟩
        dsimp only [f]
        rw [← Projectivization.mk_rep x, Projectivization.mk_eq_mk_iff]
        refine ⟨Units.mk0 (x.rep 0)⁻¹ (inv_ne_zero hx0), ?_⟩
        funext l; fin_cases l <;>
          simp [pts, hx1, hx2, hx3, hx4, hb_eq, ha] <;> field_simp [hx0]
      · refine ⟨1, Subtype.ext ?_⟩
        dsimp only [f]
        rw [← Projectivization.mk_rep x, Projectivization.mk_eq_mk_iff]
        refine ⟨Units.mk0 (x.rep 0)⁻¹ (inv_ne_zero hx0), ?_⟩
        funext l; fin_cases l <;>
          simp [pts, hx1, hx2, hx3, hx4, hb_eq, ha] <;> field_simp [hx0] <;> ring
      · refine ⟨2, Subtype.ext ?_⟩
        dsimp only [f]
        rw [← Projectivization.mk_rep x, Projectivization.mk_eq_mk_iff]
        refine ⟨Units.mk0 (x.rep 0)⁻¹ (inv_ne_zero hx0), ?_⟩
        funext l; fin_cases l <;>
          simp [pts, hx1, hx2, hx3, hx4, hb_eq, ha] <;> field_simp [hx0] <;> ring
  exact ⟨(Equiv.ofBijective f hbij).symm⟩

end OMA.P_mo_58566

open OMA.S_mo_58566
open OMA.P_mo_58566

theorem OMA.solution : type_of% @OMA.S_mo_58566.main := by
  refine ⟨fun k _ => ⟨?_, ?_⟩, fun k _ _ => scroll_cubic_section_equiv⟩
  · intro d hd
    refine ⟨veroneseMap d, ?_, veroneseMap_injective (by omega), ?_, ?_⟩
    · intro v hv
      exact ⟨veroneseVec_ne_zero d v hv, veroneseMap_mk d v hv⟩
    · intro p
      refine ⟨fun q hq => osculatingForm_zero_on_tangent hd p q hq,
        fun q => inVeroneseTangent_iff_eq hd p q, ?_⟩
      refine ⟨(Equiv.subtypeEquivRight fun q => by
        rw [inVeroneseTangent_iff_eq hd p q]).trans (proj2_complement_equiv p)⟩
    · intro r hr
      exact rootsHyperplane_section_equiv d r hr
  · exact ⟨scroll_covered_by_four_charts, scroll_chart_equivs, scrollBaseVec_on_scroll,
      inScrollTangentAt_base, scroll_not_in_tangent_iff, scroll_complement_equiv⟩
