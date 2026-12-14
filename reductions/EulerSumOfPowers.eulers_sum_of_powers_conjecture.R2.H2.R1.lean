import OMAReductions.R_EulerSumOfPowers_eulers_sum_of_powers_conjecture_R2
import Mathlib

-- Reduction EulerSumOfPowers.eulers_sum_of_powers_conjecture.R2.H2.R1 of step EulerSumOfPowers.eulers_sum_of_powers_conjecture.R2.H2
-- Credit: @Eloitor

/-
Two summands are excluded outright. With three or more, pass to primitive
solutions. In degree six the only exceptional terms modulo 2, 3 and 7
must lie on explicit progressions. A finite sieve then excludes b < 4475.
For larger degrees use unit counts for even exponents, and a signed
balance for odd exponents, at all suitable prime powers.
-/

namespace OMA.R_EulerSumOfPowers_eulers_sum_of_powers_conjecture_R2_H2_R1

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/7866666847d18f38c7ddbd2d9e3de812a2872058/reductions/BealConjecture.beal_conjecture.R3.H4.R1.H1.R1.lean#L46-L1945 (via LTS Wiki)
-- Fermat descent for exponent five.

section

private theorem sq_eq_five_mul_sq_zero : ∀ n : ℕ, ∀ u v : ℤ,
    v.natAbs = n → u ^ 2 = 5 * v ^ 2 → v = 0 := by
  intro n
  refine Nat.strong_induction_on n ?_
  intro n ih u v hvn heq
  by_cases hv : v = 0
  · exact hv
  · exfalso
    have h5u2 : (5 : ℤ) ∣ u ^ 2 := ⟨v ^ 2, heq⟩
    have hp5 : Prime (5 : ℤ) := Int.prime_iff_natAbs_prime.mpr (by decide)
    have h5u : (5 : ℤ) ∣ u := hp5.dvd_of_dvd_pow h5u2
    obtain ⟨u', rfl⟩ := h5u
    have h5v2 : (5 : ℤ) ∣ v ^ 2 := by
      refine ⟨u' ^ 2, ?_⟩
      have h1 : 5 * v ^ 2 = 5 * (5 * u' ^ 2) := by linear_combination -heq
      linarith only [h1]
    have h5v : (5 : ℤ) ∣ v := hp5.dvd_of_dvd_pow h5v2
    obtain ⟨v', rfl⟩ := h5v
    have heq' : u' ^ 2 = 5 * v' ^ 2 := by
      have h1 : 25 * u' ^ 2 = 25 * (5 * v' ^ 2) := by linear_combination heq
      linarith only [h1]
    have hlt : v'.natAbs < n := by
      have hpos : 0 < v'.natAbs := by
        apply Int.natAbs_pos.mpr
        intro h0; exact hv (by rw [h0]; ring)
      have hmul : (5 * v').natAbs = 5 * v'.natAbs := by
        rw [Int.natAbs_mul]; rfl
      omega
    have hv'0 : v' = 0 := ih v'.natAbs hlt u' v' rfl heq'
    exact hv (by rw [hv'0]; ring)

private theorem golden_norm_eq_zero_iff (a b : ℤ) :
    a ^ 2 + a * b - b ^ 2 = 0 ↔ a = 0 ∧ b = 0 := by
  constructor
  · intro hn
    have hsq : (2 * a + b) ^ 2 = 5 * b ^ 2 := by linear_combination 4 * hn
    have hb : b = 0 := sq_eq_five_mul_sq_zero b.natAbs (2 * a + b) b rfl hsq
    rw [hb] at hn
    exact ⟨by nlinarith only [hn], hb⟩
  · rintro ⟨rfl, rfl⟩; ring

private theorem golden_rounded_bound (a : ℤ) (m : ℕ) (hm : 0 < m) :
    -(m : ℤ) ≤ 2 * (a - (m : ℤ) * a.bdiv m) ∧ 2 * (a - (m : ℤ) * a.bdiv m) ≤ (m : ℤ) := by
  rw [← Int.bmod_eq_self_sub_mul_bdiv]
  have lo := Int.le_bmod (x := a) hm
  have hi := Int.bmod_le (x := a) hm
  omega

private theorem golden_division {a1 b1 a2 b2 : ℤ} (hy : ¬ (a2 = 0 ∧ b2 = 0)) :
    ∃ q1 q2 : ℤ,
      ((a1 - (a2 * q1 + b2 * q2)) ^ 2 +
        (a1 - (a2 * q1 + b2 * q2)) * (b1 - (a2 * q2 + b2 * q1 + b2 * q2)) -
        (b1 - (a2 * q2 + b2 * q1 + b2 * q2)) ^ 2).natAbs <
      (a2 ^ 2 + a2 * b2 - b2 ^ 2).natAbs := by
  set ny : ℤ := a2 ^ 2 + a2 * b2 - b2 ^ 2
  have hyn : ny ≠ 0 := mt (golden_norm_eq_zero_iff a2 b2).mp hy
  set m : ℕ := ny.natAbs
  have hm_pos : 0 < m := Int.natAbs_pos.mpr hyn
  let s : ℤ := if 0 < ny then 1 else -1
  have hsy : ny * s = (m : ℤ) := by
    dsimp only [s, m]
    rcases Int.natAbs_eq ny with h | h <;> split_ifs <;> omega
  set ea : ℤ := a1 * (a2 + b2) + b1 * (-b2)
  set eb : ℤ := a1 * (-b2) + b1 * a2
  let q1 : ℤ := s * ea.bdiv m
  let q2 : ℤ := s * eb.bdiv m
  refine ⟨q1, q2, ?_⟩
  set da : ℤ := a1 - (a2 * q1 + b2 * q2)
  set db : ℤ := b1 - (a2 * q2 + b2 * q1 + b2 * q2)
  set ra : ℤ := ea - (m : ℤ) * ea.bdiv m
  set rb : ℤ := eb - (m : ℤ) * eb.bdiv m
  have hra : da * (a2 + b2) - db * b2 = ra := by
    have hq1 : ny * q1 = (m : ℤ) * ea.bdiv m := by
      dsimp only [q1]; linear_combination ea.bdiv m * hsy
    dsimp only [da, db, ea, ra, ny] at hq1 ⊢
    linear_combination -hq1
  have hrb : db * a2 - da * b2 = rb := by
    have hq2 : ny * q2 = (m : ℤ) * eb.bdiv m := by
      dsimp only [q2]; linear_combination eb.bdiv m * hsy
    dsimp only [da, db, eb, rb, ny] at hq2 ⊢
    linear_combination -hq2
  have hmul : (da ^ 2 + da * db - db ^ 2) * ny = ra ^ 2 + ra * rb - rb ^ 2 := by
    rw [← hra, ← hrb]
    dsimp only [ny]
    ring
  obtain ⟨ha_lo, ha_hi⟩ := golden_rounded_bound ea m hm_pos
  obtain ⟨hb_lo, hb_hi⟩ := golden_rounded_bound eb m hm_pos
  change -(m : ℤ) ≤ 2 * ra at ha_lo
  change 2 * ra ≤ (m : ℤ) at ha_hi
  change -(m : ℤ) ≤ 2 * rb at hb_lo
  change 2 * rb ≤ (m : ℤ) at hb_hi
  set rn : ℤ := ra ^ 2 + ra * rb - rb ^ 2
  have hup : 16 * rn ≤ 9 * (m : ℤ) ^ 2 := by
    have h1 : 16 * rn = (4 * ra + 2 * rb) ^ 2 - 5 * (2 * rb) ^ 2 := by dsimp only [rn]; ring
    have h2 : (4 * ra + 2 * rb) ^ 2 ≤ (3 * (m : ℤ)) ^ 2 := by
      nlinarith only [ha_lo, ha_hi, hb_lo, hb_hi]
    nlinarith only [h1, h2, sq_nonneg (2 * rb)]
  have hlo : -16 * rn ≤ 9 * (m : ℤ) ^ 2 := by
    have h1 : -16 * rn = (4 * rb - 2 * ra) ^ 2 - 5 * (2 * ra) ^ 2 := by dsimp only [rn]; ring
    have h2 : (4 * rb - 2 * ra) ^ 2 ≤ (3 * (m : ℤ)) ^ 2 := by
      nlinarith only [ha_lo, ha_hi, hb_lo, hb_hi]
    nlinarith only [h1, h2, sq_nonneg (2 * ra)]
  have hm2_pos : (0 : ℤ) < (m : ℤ) ^ 2 := by positivity
  have hr_lt : rn.natAbs < m * m := by
    have h1 : (rn.natAbs : ℤ) < (m : ℤ) ^ 2 := by
      rcases Int.natAbs_eq rn with h | h <;> nlinarith only [h, hup, hlo, hm2_pos]
    have h2 : (rn.natAbs : ℤ) < ((m * m : ℕ) : ℤ) := by
      rw [Nat.cast_mul]; nlinarith only [h1]
    exact Int.ofNat_lt.mp h2
  have hmul_abs : (da ^ 2 + da * db - db ^ 2).natAbs * m = rn.natAbs := by
    have h1 := congrArg Int.natAbs hmul
    rw [Int.natAbs_mul] at h1
    exact h1
  exact Nat.lt_of_mul_lt_mul_right (hmul_abs.symm ▸ hr_lt)

private theorem golden_pow5_coords {a0 b0 d M N K : ℤ}
    (hnorm : a0 ^ 2 + a0 * b0 - b0 ^ 2 = d ^ 5)
    (hM : 2 * a0 + b0 = M) (hN : 5 * b0 = N)
    (hbez : ∃ s t : ℤ, s * M + t * N = K)
    (hcop : IsCoprime d K)
    (h5b : (5 : ℤ) ∣ b0) (h5a : ¬ (5 : ℤ) ∣ a0) :
    ∃ r s n : ℤ,
      16 * (2 * a0 + b0) =
        (2 * r + s) * ((2 * r + s) ^ 4 + 50 * (2 * r + s) ^ 2 * s ^ 2 + 125 * s ^ 4) ∧
      16 * b0 =
        5 * s * ((2 * r + s) ^ 4 + 10 * (2 * r + s) ^ 2 * s ^ 2 + 5 * s ^ 4) ∧
      4 * n = (2 * r + s) ^ 2 - 5 * s ^ 2 ∧
      n ^ 5 = d ^ 5 := by
  let : Zero (PLift (ℤ × ℤ)) := ⟨PLift.up (0, 0)⟩
  let : One (PLift (ℤ × ℤ)) := ⟨PLift.up (1, 0)⟩
  let : Add (PLift (ℤ × ℤ)) :=
    ⟨fun x y => PLift.up (x.down.1 + y.down.1, x.down.2 + y.down.2)⟩
  let : Neg (PLift (ℤ × ℤ)) :=
    ⟨fun x => PLift.up (-x.down.1, -x.down.2)⟩
  let : Mul (PLift (ℤ × ℤ)) :=
    ⟨fun x y => PLift.up (x.down.1 * y.down.1 + x.down.2 * y.down.2,
      x.down.1 * y.down.2 + x.down.2 * y.down.1 + x.down.2 * y.down.2)⟩
  have hext : ∀ {x y : PLift (ℤ × ℤ)}, x.down.1 = y.down.1 → x.down.2 = y.down.2 → x = y := by
    rintro ⟨⟨x1, x2⟩⟩ ⟨⟨y1, y2⟩⟩ h1 h2
    dsimp only at h1 h2
    rw [h1, h2]
  have h0a : ((0 : PLift (ℤ × ℤ))).down.1 = 0 := rfl
  have h0b : ((0 : PLift (ℤ × ℤ))).down.2 = 0 := rfl
  have h1a : ((1 : PLift (ℤ × ℤ))).down.1 = 1 := rfl
  have h1b : ((1 : PLift (ℤ × ℤ))).down.2 = 0 := rfl
  have hadda : ∀ x y : PLift (ℤ × ℤ), (x + y).down.1 = x.down.1 + y.down.1 := fun _ _ => rfl
  have haddb : ∀ x y : PLift (ℤ × ℤ), (x + y).down.2 = x.down.2 + y.down.2 := fun _ _ => rfl
  have hnega : ∀ x : PLift (ℤ × ℤ), (-x).down.1 = -x.down.1 := fun _ => rfl
  have hnegb : ∀ x : PLift (ℤ × ℤ), (-x).down.2 = -x.down.2 := fun _ => rfl
  have hmula : ∀ x y : PLift (ℤ × ℤ),
      (x * y).down.1 = x.down.1 * y.down.1 + x.down.2 * y.down.2 := fun _ _ => rfl
  have hmulb : ∀ x y : PLift (ℤ × ℤ),
      (x * y).down.2 = x.down.1 * y.down.2 + x.down.2 * y.down.1 + x.down.2 * y.down.2 :=
    fun _ _ => rfl
  let : CommRing (PLift (ℤ × ℤ)) := {
    nsmul := nsmulRec
    zsmul := zsmulRec
    add_assoc := fun x y z => hext (by simp only [hadda]; ring) (by simp only [haddb]; ring)
    zero_add := fun x =>
      hext (by simp only [hadda, h0a]; ring) (by simp only [haddb, h0b]; ring)
    add_zero := fun x =>
      hext (by simp only [hadda, h0a]; ring) (by simp only [haddb, h0b]; ring)
    neg_add_cancel := fun x =>
      hext (by simp only [hadda, hnega, h0a]; ring) (by simp only [haddb, hnegb, h0b]; ring)
    add_comm := fun x y => hext (by simp only [hadda]; ring) (by simp only [haddb]; ring)
    left_distrib := fun x y z =>
      hext (by simp only [hmula, hadda, haddb]; ring) (by simp only [hmulb, hadda, haddb]; ring)
    right_distrib := fun x y z =>
      hext (by simp only [hmula, hadda, haddb]; ring) (by simp only [hmulb, hadda, haddb]; ring)
    zero_mul := fun x =>
      hext (by simp only [hmula, h0a, h0b]; ring) (by simp only [hmulb, h0a, h0b]; ring)
    mul_zero := fun x =>
      hext (by simp only [hmula, h0a, h0b]; ring) (by simp only [hmulb, h0a, h0b]; ring)
    mul_assoc := fun x y z =>
      hext (by simp only [hmula, hmulb]; ring) (by simp only [hmula, hmulb]; ring)
    one_mul := fun x =>
      hext (by simp only [hmula, h1a, h1b]; ring) (by simp only [hmulb, h1a, h1b]; ring)
    mul_one := fun x =>
      hext (by simp only [hmula, h1a, h1b]; ring) (by simp only [hmulb, h1a, h1b]; ring)
    mul_comm := fun x y => hext (by simp only [hmula]; ring) (by simp only [hmulb]; ring)
  }
  let : Nontrivial (PLift (ℤ × ℤ)) :=
    ⟨⟨0, 1, fun h => by
      have h1 := congrArg (fun z : PLift (ℤ × ℤ) => z.down.1) h
      rw [h0a, h1a] at h1
      norm_num at h1⟩⟩
  have hsuba : ∀ x y : PLift (ℤ × ℤ), (x - y).down.1 = x.down.1 - y.down.1 := fun x y => by
    rw [sub_eq_add_neg, hadda, hnega]; ring
  have hsubb : ∀ x y : PLift (ℤ × ℤ), (x - y).down.2 = x.down.2 - y.down.2 := fun x y => by
    rw [sub_eq_add_neg, haddb, hnegb]; ring
  have hint : ∀ k : ℤ, (k : PLift (ℤ × ℤ)) = PLift.up (k, 0) := fun k => by
    refine Int.induction_on k ?_ ?_ ?_
    · rw [Int.cast_zero]; rfl
    · intro i ih
      rw [Int.cast_add, Int.cast_one, ih]
      exact hext (by rw [hadda, h1a]) (by rw [haddb, h1b]; ring)
    · intro i ih
      rw [Int.cast_sub, Int.cast_one, ih]
      exact hext (by rw [hsuba, h1a]) (by rw [hsubb, h1b]; ring)
  let conj (x : PLift (ℤ × ℤ)) : PLift (ℤ × ℤ) := PLift.up (x.down.1 + x.down.2, -x.down.2)
  let norm (x : PLift (ℤ × ℤ)) : ℤ := x.down.1 ^ 2 + x.down.1 * x.down.2 - x.down.2 ^ 2
  have hnorm_one : norm 1 = 1 := by dsimp only [norm]; rw [h1a, h1b]; ring
  have hnorm_mul : ∀ x y : PLift (ℤ × ℤ), norm (x * y) = norm x * norm y := fun x y => by
    dsimp only [norm]; rw [hmula, hmulb]; ring
  have hnorm_conj : ∀ x : PLift (ℤ × ℤ), (norm x : PLift (ℤ × ℤ)) = x * conj x := fun x => by
    rw [hint]
    exact hext (by rw [hmula]; dsimp only [norm, conj]; ring)
      (by rw [hmulb]; dsimp only [conj]; ring)
  have hnorm_zero : ∀ x : PLift (ℤ × ℤ), norm x = 0 ↔ x = 0 := fun x => by
    constructor
    · intro hn
      obtain ⟨ha, hb⟩ := (golden_norm_eq_zero_iff x.down.1 x.down.2).mp hn
      exact hext ha hb
    · intro hx; rw [hx]; dsimp only [norm]; rw [h0a, h0b]; ring
  have hdiv : ∀ x y : PLift (ℤ × ℤ), y ≠ 0 →
      ∃ q : PLift (ℤ × ℤ), (norm (x - y * q)).natAbs < (norm y).natAbs := by
    intro x y hy
    have hyn : ¬ (y.down.1 = 0 ∧ y.down.2 = 0) := fun ⟨h1, h2⟩ => hy (hext h1 h2)
    obtain ⟨q1, q2, hlt⟩ := golden_division (a1 := x.down.1) (b1 := x.down.2) hyn
    refine ⟨PLift.up (q1, q2), ?_⟩
    have h1 : (x - y * PLift.up (q1, q2)).down.1 = x.down.1 - (y.down.1 * q1 + y.down.2 * q2) := by
      rw [hsuba, hmula]
    have h2 : (x - y * PLift.up (q1, q2)).down.2 =
        x.down.2 - (y.down.1 * q2 + y.down.2 * q1 + y.down.2 * q2) := by
      rw [hsubb, hmulb]
    dsimp only [norm]
    rw [h1, h2]
    exact hlt
  let : EuclideanDomain (PLift (ℤ × ℤ)) := by
    classical
    let q (x y : PLift (ℤ × ℤ)) : PLift (ℤ × ℤ) :=
      if h : y = 0 then 0 else (hdiv x y h).choose
    exact {
      quotient := q
      quotient_zero := fun _ => dif_pos rfl
      remainder := fun x y => x - y * q x y
      quotient_mul_add_remainder_eq := fun _ _ => by ring
      r := fun x y => (norm x).natAbs < (norm y).natAbs
      r_wellFounded := (measure fun x : PLift (ℤ × ℤ) => (norm x).natAbs).wf
      remainder_lt := by
        intro x y hy
        simp only [q, dif_neg hy]
        exact (hdiv x y hy).choose_spec
      mul_left_not_lt := by
        intro x y hy
        rw [hnorm_mul, Int.natAbs_mul]
        have hz : 0 < (norm y).natAbs := Int.natAbs_pos.mpr (mt (hnorm_zero y).mp hy)
        exact not_lt_of_ge (by simpa using Nat.mul_le_mul_left (norm x).natAbs hz)
    }
  let := IsBezout.toGCDDomain (PLift (ℤ × ℤ))
  let phi : PLift (ℤ × ℤ) := PLift.up (0, 1)
  let phiInv : PLift (ℤ × ℤ) := PLift.up (-1, 1)
  have hphi_inv : phi * phiInv = 1 :=
    hext (by simp [hmula, h1a, phi, phiInv]) (by simp [hmulb, h1b, phi, phiInv])
  have hunit_mod5 : ∀ m : ℕ, ∀ u : PLift (ℤ × ℤ),
      u.down.1.natAbs + 2 * u.down.2.natAbs = m →
      (norm u = 1 ∨ norm u = -1) →
      ∃ (r : ℕ) (v : PLift (ℤ × ℤ)), r < 5 ∧ u = phi ^ r * v ^ 5 := by
    intro m
    refine Nat.strong_induction_on m ?_
    intro m ih u hmeas hun
    have step_pos : ∀ w : PLift (ℤ × ℤ), w.down.1.natAbs + 2 * w.down.2.natAbs = m →
        (norm w = 1 ∨ norm w = -1) → 0 ≤ w.down.2 →
        ∃ (r : ℕ) (v : PLift (ℤ × ℤ)), r < 5 ∧ w = phi ^ r * v ^ 5 := by
      intro w hmw hwn hwb
      by_cases hb0 : w.down.2 = 0
      · dsimp only [norm] at hwn
        rw [hb0] at hwn
        have hwa : w.down.1 = 1 ∨ w.down.1 = -1 := by
          rcases hwn with h1 | h1
          · have hfac : (w.down.1 - 1) * (w.down.1 + 1) = 0 := by linear_combination h1
            rcases mul_eq_zero.mp hfac with h | h <;> omega
          · nlinarith only [h1, sq_nonneg w.down.1]
        rcases hwa with ha1 | ha1
        · refine ⟨0, 1, by decide, ?_⟩
          rw [pow_zero, one_mul, one_pow]
          exact hext ha1 hb0
        · refine ⟨0, -1, by decide, ?_⟩
          rw [pow_zero, one_mul]
          have hneg5 : (-1 : PLift (ℤ × ℤ)) ^ 5 = -1 := by ring
          rw [hneg5]
          exact hext (by rw [hnega, h1a]; exact ha1) (by rw [hnegb, h1b]; omega)
      · have hb_pos : 0 < w.down.2 := by omega
        by_cases ha_nonneg : 0 ≤ w.down.1
        · set w' : PLift (ℤ × ℤ) := w * phiInv
          have hw'a : w'.down.1 = w.down.2 - w.down.1 := by
            dsimp only [w']; rw [hmula]; dsimp only [phiInv]; ring
          have hw'b : w'.down.2 = w.down.1 := by
            dsimp only [w']; rw [hmulb]; dsimp only [phiInv]; ring
          have hwa_le : w.down.1 ≤ w.down.2 := by
            by_contra hgt; dsimp only [norm] at hwn
            rcases hwn with h1 | h1 <;> nlinarith only [h1, hgt, hb_pos]
          have hlt : w'.down.1.natAbs + 2 * w'.down.2.natAbs < m := by
            rw [hw'a, hw'b]
            have h1 : ((w.down.2 - w.down.1).natAbs : ℤ) = w.down.2 - w.down.1 :=
              Int.natAbs_of_nonneg (by omega)
            have h2 : (w.down.1.natAbs : ℤ) = w.down.1 := Int.natAbs_of_nonneg ha_nonneg
            have h3 : (w.down.2.natAbs : ℤ) = w.down.2 := Int.natAbs_of_nonneg hwb
            omega
          have hw'n : norm w' = 1 ∨ norm w' = -1 := by
            dsimp only [w']; rw [hnorm_mul]
            have hpi : norm phiInv = -1 := by dsimp only [norm, phiInv]; ring
            rw [hpi]; rcases hwn with h1 | h1 <;> [right; left] <;> linarith only [h1]
          obtain ⟨r, v, hr5, hv⟩ := ih _ hlt w' rfl hw'n
          have hw_eq : w = w' * phi := by
            dsimp only [w']; rw [mul_assoc, mul_comm phiInv phi, hphi_inv, mul_one]
          rw [hv] at hw_eq
          have hrc : r = 0 ∨ r = 1 ∨ r = 2 ∨ r = 3 ∨ r = 4 := by omega
          rcases hrc with rfl | rfl | rfl | rfl | rfl
          · exact ⟨1, v, by decide, by rw [hw_eq]; ring⟩
          · exact ⟨2, v, by decide, by rw [hw_eq]; ring⟩
          · exact ⟨3, v, by decide, by rw [hw_eq]; ring⟩
          · exact ⟨4, v, by decide, by rw [hw_eq]; ring⟩
          · exact ⟨0, phi * v, by decide, by rw [hw_eq]; ring⟩
        · set w' : PLift (ℤ × ℤ) := w * phi
          have hw'a : w'.down.1 = w.down.2 := by
            dsimp only [w']; rw [hmula]; dsimp only [phi]; ring
          have hw'b : w'.down.2 = w.down.1 + w.down.2 := by
            dsimp only [w']; rw [hmulb]; dsimp only [phi]; ring
          have hsum_le : w.down.1 + w.down.2 ≤ 0 := by
            by_contra hpos; dsimp only [norm] at hwn
            rcases hwn with h1 | h1 <;> nlinarith only [h1, hpos, ha_nonneg, hb_pos]
          have hlt_3b : -w.down.1 < 3 * w.down.2 := by
            by_contra hge; dsimp only [norm] at hwn
            rcases hwn with h1 | h1 <;> nlinarith only [h1, hge, hb_pos]
          have hlt : w'.down.1.natAbs + 2 * w'.down.2.natAbs < m := by
            rw [hw'a, hw'b]
            have h1 : (w.down.1.natAbs : ℤ) = -w.down.1 := by
              rcases Int.natAbs_eq w.down.1 with h | h <;> omega
            have h2 : (w.down.2.natAbs : ℤ) = w.down.2 := Int.natAbs_of_nonneg hwb
            have h3 : ((w.down.1 + w.down.2).natAbs : ℤ) = -(w.down.1 + w.down.2) := by
              rcases Int.natAbs_eq (w.down.1 + w.down.2) with h | h <;> omega
            omega
          have hw'n : norm w' = 1 ∨ norm w' = -1 := by
            dsimp only [w']; rw [hnorm_mul]
            have hp : norm phi = -1 := by dsimp only [norm, phi]; ring
            rw [hp]; rcases hwn with h1 | h1 <;> [right; left] <;> linarith only [h1]
          obtain ⟨r, v, hr5, hv⟩ := ih _ hlt w' rfl hw'n
          have hw_eq : w = w' * phiInv := by
            dsimp only [w']; rw [mul_assoc, hphi_inv, mul_one]
          rw [hv] at hw_eq
          have hrc : r = 0 ∨ r = 1 ∨ r = 2 ∨ r = 3 ∨ r = 4 := by omega
          rcases hrc with rfl | rfl | rfl | rfl | rfl
          · refine ⟨4, phiInv * v, by decide, ?_⟩
            rw [hw_eq]
            calc
              phi ^ 0 * v ^ 5 * phiInv = (phi * phiInv) ^ 4 * (phiInv * v ^ 5) := by
                rw [hphi_inv]; ring
              _ = phi ^ 4 * (phiInv * v) ^ 5 := by ring
          · refine ⟨0, v, by decide, ?_⟩
            rw [hw_eq]
            calc
              phi ^ 1 * v ^ 5 * phiInv = (phi * phiInv) * v ^ 5 := by ring
              _ = phi ^ 0 * v ^ 5 := by rw [hphi_inv]; ring
          · refine ⟨1, v, by decide, ?_⟩
            rw [hw_eq]
            calc
              phi ^ 2 * v ^ 5 * phiInv = phi * (phi * phiInv) * v ^ 5 := by ring
              _ = phi ^ 1 * v ^ 5 := by rw [hphi_inv]; ring
          · refine ⟨2, v, by decide, ?_⟩
            rw [hw_eq]
            calc
              phi ^ 3 * v ^ 5 * phiInv = phi ^ 2 * (phi * phiInv) * v ^ 5 := by ring
              _ = phi ^ 2 * v ^ 5 := by rw [hphi_inv]; ring
          · refine ⟨3, v, by decide, ?_⟩
            rw [hw_eq]
            calc
              phi ^ 4 * v ^ 5 * phiInv = phi ^ 3 * (phi * phiInv) * v ^ 5 := by ring
              _ = phi ^ 3 * v ^ 5 := by rw [hphi_inv]; ring
    by_cases hub : 0 ≤ u.down.2
    · exact step_pos u hmeas hun hub
    · have hmn : (-u).down.1.natAbs + 2 * (-u).down.2.natAbs = m := by
        rw [hnega, hnegb, Int.natAbs_neg, Int.natAbs_neg]; exact hmeas
      have hnn : norm (-u) = 1 ∨ norm (-u) = -1 := by
        have : norm (-u) = norm u := by dsimp only [norm]; rw [hnega, hnegb]; ring
        rw [this]; exact hun
      obtain ⟨r, v, hr5, hv⟩ := step_pos (-u) hmn hnn (by rw [hnegb]; omega)
      refine ⟨r, -v, hr5, ?_⟩
      have h1 : u = -(-u) := by ring
      rw [h1, hv]; ring
  let α : PLift (ℤ × ℤ) := PLift.up (a0, b0)
  have hα_norm : norm α = d ^ 5 := hnorm
  have hrel : ∀ z : PLift (ℤ × ℤ), z ∣ α → z ∣ conj α → IsUnit z := by
    intro z hza hzc
    have hzd : z ∣ (d : PLift (ℤ × ℤ)) ^ 5 := by
      rw [← Int.cast_pow, ← hα_norm, hnorm_conj]
      exact dvd_mul_of_dvd_left hza (conj α)
    have hα_add : α + conj α = (M : PLift (ℤ × ℤ)) := by
      rw [hint]
      exact hext (by rw [hadda]; dsimp only [α, conj]; linarith only [hM])
        (by rw [haddb]; dsimp only [α, conj]; ring)
    have hα_sub : (α - conj α) * PLift.up (-1, 2) = (N : PLift (ℤ × ℤ)) := by
      rw [hint]
      exact hext (by rw [hmula, hsuba, hsubb]; dsimp only [α, conj]; linarith only [hN])
        (by rw [hmulb, hsuba, hsubb]; dsimp only [α, conj]; ring)
    have hzM : z ∣ (M : PLift (ℤ × ℤ)) := by rw [← hα_add]; exact dvd_add hza hzc
    have hzN : z ∣ (N : PLift (ℤ × ℤ)) := by
      rw [← hα_sub]; exact dvd_mul_of_dvd_left (dvd_sub hza hzc) _
    obtain ⟨s0, t0, hst0⟩ := hbez
    have hzK : z ∣ (K : PLift (ℤ × ℤ)) := by
      have h1 : (K : PLift (ℤ × ℤ)) =
          (s0 : PLift (ℤ × ℤ)) * (M : PLift (ℤ × ℤ)) +
          (t0 : PLift (ℤ × ℤ)) * (N : PLift (ℤ × ℤ)) := by
        rw [← hst0]; push_cast; ring
      rw [h1]
      exact dvd_add (dvd_mul_of_dvd_right hzM _) (dvd_mul_of_dvd_right hzN _)
    have hcop5 : IsCoprime ((d : PLift (ℤ × ℤ)) ^ 5) (K : PLift (ℤ × ℤ)) := by
      have h1 : IsCoprime (d ^ 5) K := hcop.pow_left
      simpa using h1.map (Int.castRingHom (PLift (ℤ × ℤ)))
    exact hcop5.isRelPrime hzd hzK
  have hp : α * conj α = (d : PLift (ℤ × ℤ)) ^ 5 := by
    rw [← hnorm_conj, hα_norm, Int.cast_pow]
  obtain ⟨w, u, hu⟩ := exists_associated_pow_of_mul_eq_pow (gcd_isUnit_iff_isRelPrime.mpr hrel) hp
  have hun : norm (u : PLift (ℤ × ℤ)) = 1 ∨ norm (u : PLift (ℤ × ℤ)) = -1 := by
    have hmul : norm (u.val * u.inv) = 1 := by rw [u.val_inv, hnorm_one]
    rw [hnorm_mul] at hmul
    have habs : (norm u.val).natAbs * (norm u.inv).natAbs = 1 := by
      have h1 := congrArg Int.natAbs hmul
      simpa [Int.natAbs_mul] using h1
    have h1 : (norm u.val).natAbs = 1 := Nat.eq_one_of_dvd_one ⟨_, habs.symm⟩
    rcases Int.natAbs_eq (norm u.val) with h | h <;> [left; right] <;> omega
  obtain ⟨r, v, hr5, hv⟩ := hunit_mod5 _ (u : PLift (ℤ × ℤ)) rfl hun
  set β : PLift (ℤ × ℤ) := w * v
  have hα : α = phi ^ r * β ^ 5 := by
    rw [← hu, hv]; dsimp only [β]; rw [mul_pow]; ring
  have hpow5_expand : (β ^ 5).down.1 =
        β.down.1 ^ 5 + 10 * β.down.1 ^ 3 * β.down.2 ^ 2 + 10 * β.down.1 ^ 2 * β.down.2 ^ 3 +
        10 * β.down.1 * β.down.2 ^ 4 + 3 * β.down.2 ^ 5 ∧
      (β ^ 5).down.2 =
        5 * (β.down.1 ^ 4 * β.down.2 + 2 * β.down.1 ^ 3 * β.down.2 ^ 2 +
        4 * β.down.1 ^ 2 * β.down.2 ^ 3 + 3 * β.down.1 * β.down.2 ^ 4 + β.down.2 ^ 5) := by
    have hp5 : β ^ 5 = β * (β * (β * (β * β))) := by ring
    rw [hp5]
    constructor <;> simp only [hmula, hmulb] <;> ring
  have h5y : (5 : ℤ) ∣ (β ^ 5).down.2 := ⟨_, hpow5_expand.2⟩
  set x := (β ^ 5).down.1
  set y := (β ^ 5).down.2
  have hβ_eq : α = β ^ 5 := by
    have hrc : r = 0 ∨ r = 1 ∨ r = 2 ∨ r = 3 ∨ r = 4 := by omega
    rcases hrc with rfl | rfl | rfl | rfl | rfl
    · rw [hα, pow_zero, one_mul]
    · exfalso
      have ha_eq : a0 = y := by
        change α.down.1 = y; rw [hα, pow_one, hmula]; dsimp only [phi, y]; ring
      rw [ha_eq] at h5a; exact h5a h5y
    · exfalso
      have hp2 : phi ^ 2 = PLift.up (1, 1) := by
        rw [sq]; exact hext (by simp [hmula, phi]) (by simp [hmulb, phi])
      have ha_eq : a0 = x + y := by
        change α.down.1 = x + y; rw [hα, hp2, hmula]; dsimp only [x, y]; ring
      have hb_eq : b0 = x + 2 * y := by
        change α.down.2 = x + 2 * y; rw [hα, hp2, hmulb]; dsimp only [x, y]; ring
      obtain ⟨k1, hk1⟩ := h5y
      obtain ⟨k2, hk2⟩ := h5b
      exact h5a ⟨k2 - k1, by omega⟩
    · exfalso
      have hp3 : phi ^ 3 = PLift.up (1, 2) := by
        rw [show phi ^ 3 = phi * (phi * phi) by ring]
        exact hext (by simp [hmula, hmulb, phi]) (by simp [hmula, hmulb, phi])
      have ha_eq : a0 = x + 2 * y := by
        change α.down.1 = x + 2 * y; rw [hα, hp3, hmula]; dsimp only [x, y]; ring
      have hb_eq : b0 = 2 * x + 3 * y := by
        change α.down.2 = 2 * x + 3 * y; rw [hα, hp3, hmulb]; dsimp only [x, y]; ring
      obtain ⟨k1, hk1⟩ := h5y
      obtain ⟨k2, hk2⟩ := h5b
      have h5x : (5 : ℤ) ∣ x := ⟨3 * k2 - 9 * k1 - x, by omega⟩
      obtain ⟨k3, hk3⟩ := h5x
      exact h5a ⟨k3 + 2 * k1, by omega⟩
    · exfalso
      have hp4 : phi ^ 4 = PLift.up (2, 3) := by
        rw [show phi ^ 4 = (phi * phi) * (phi * phi) by ring]
        exact hext (by simp [hmula, hmulb, phi]) (by simp [hmula, hmulb, phi])
      have ha_eq : a0 = 2 * x + 3 * y := by
        change α.down.1 = 2 * x + 3 * y; rw [hα, hp4, hmula]
      have hb_eq : b0 = 3 * x + 5 * y := by
        change α.down.2 = 3 * x + 5 * y; rw [hα, hp4, hmulb]; dsimp only [x, y]; ring
      obtain ⟨k1, hk1⟩ := h5y
      obtain ⟨k2, hk2⟩ := h5b
      have h5x : (5 : ℤ) ∣ x := ⟨2 * k2 - 2 * y - x, by omega⟩
      obtain ⟨k3, hk3⟩ := h5x
      exact h5a ⟨2 * k3 + 3 * k1, by omega⟩
  have ha0_eq : a0 = (β ^ 5).down.1 := by change α.down.1 = (β ^ 5).down.1; rw [hβ_eq]
  have hb0_eq : b0 = (β ^ 5).down.2 := by change α.down.2 = (β ^ 5).down.2; rw [hβ_eq]
  have hN_pow5 : (norm β) ^ 5 = d ^ 5 := by
    have h1 := congrArg norm hβ_eq
    rw [hα_norm] at h1
    have hpow : norm (β ^ 5) = (norm β) ^ 5 := by
      rw [pow_succ, pow_succ, pow_succ, pow_succ, pow_one,
        hnorm_mul, hnorm_mul, hnorm_mul, hnorm_mul]
      ring
    rw [hpow] at h1
    exact h1.symm
  dsimp only [x, y] at hpow5_expand
  refine ⟨β.down.1, β.down.2, norm β, ?_, ?_, ?_, hN_pow5⟩
  · rw [ha0_eq, hb0_eq, hpow5_expand.1, hpow5_expand.2]; ring
  · rw [hb0_eq, hpow5_expand.2]; ring
  · dsimp only [norm]; ring

-- Section 3: Reusable arithmetic, parity, coprimality, and mod-32 helpers

private theorem int_dvd_of_natAbs_dvd {n : ℕ} {z : ℤ} (h : n ∣ z.natAbs) : (n : ℤ) ∣ z := by
  obtain ⟨k, hk⟩ := h
  rcases Int.natAbs_eq z with hz | hz
  · exact ⟨(k : ℤ), by rw [hz, hk]; push_cast; ring⟩
  · exact ⟨-(k : ℤ), by rw [hz, hk]; push_cast; ring⟩

private theorem int_two_dvd_or_odd (x : ℤ) : (∃ k : ℤ, x = 2 * k) ∨ Odd x := by
  by_cases h : x % 2 = 0
  · exact Or.inl ⟨x / 2, by omega⟩
  · exact Or.inr ⟨x / 2, by omega⟩

private theorem int_isCoprime_prime {x : ℤ} {p : ℕ} (hp : p.Prime) (hnd : ¬ (p : ℤ) ∣ x) :
    IsCoprime x (p : ℤ) := by
  rw [Int.isCoprime_iff_gcd_eq_one]
  have hd : Int.gcd x (p : ℤ) ∣ p := by
    have h1 := Int.gcd_dvd_right x (p : ℤ)
    exact Int.ofNat_dvd.mp (by simpa using h1)
  rcases (Nat.dvd_prime hp).mp hd with h1 | hp_eq
  · exact h1
  · exfalso
    have hpx : (p : ℤ) ∣ x := by
      have h1 := Int.gcd_dvd_left x (p : ℤ)
      rwa [hp_eq] at h1
    exact hnd hpx

private theorem int_odd_iff_not_two_dvd (x : ℤ) : Odd x ↔ ¬ (2 : ℤ) ∣ x := by
  constructor
  · rintro ⟨k, rfl⟩ ⟨m, hm⟩; omega
  · intro h
    rcases int_two_dvd_or_odd x with ⟨k, rfl⟩ | ho
    · exact absurd ⟨k, rfl⟩ h
    · exact ho

private theorem int_sq_mod8_of_odd {x : ℤ} (hx : Odd x) : ∃ r : ℤ, x ^ 2 = 8 * r + 1 := by
  obtain ⟨k, rfl⟩ := hx
  rcases int_two_dvd_or_odd k with ⟨m, rfl⟩ | ⟨m, rfl⟩
  · exact ⟨2 * m ^ 2 + m, by ring⟩
  · exact ⟨2 * m ^ 2 + 3 * m + 1, by ring⟩

private theorem odd_quartic_A_mod32 {A B : ℤ} (hA : Odd A) (hB : Odd B) :
    ∃ q : ℤ, A ^ 4 + 10 * A ^ 2 * B ^ 2 + 5 * B ^ 4 = 32 * q + 16 := by
  obtain ⟨r, hr⟩ := int_sq_mod8_of_odd hA
  obtain ⟨s, hs⟩ := int_sq_mod8_of_odd hB
  refine ⟨2 * r ^ 2 + 3 * r + 20 * r * s + 10 * s ^ 2 + 5 * s, ?_⟩
  have hA4 : A ^ 4 = (A ^ 2) ^ 2 := by ring
  have hB4 : B ^ 4 = (B ^ 2) ^ 2 := by ring
  rw [hA4, hB4, hr, hs]
  ring

private theorem odd_quartic_v_mod32 {u v : ℤ} (hu : Odd u) (hv : Odd v) :
    ∃ q : ℤ, v ^ 4 + 50 * u ^ 2 * v ^ 2 + 125 * u ^ 4 = 32 * q + 16 := by
  obtain ⟨r, hr⟩ := int_sq_mod8_of_odd hv
  obtain ⟨s, hs⟩ := int_sq_mod8_of_odd hu
  refine ⟨2 * r ^ 2 + 13 * r + 100 * r * s + 250 * s ^ 2 + 75 * s + 5, ?_⟩
  have hv4 : v ^ 4 = (v ^ 2) ^ 2 := by ring
  have hu4 : u ^ 4 = (u ^ 2) ^ 2 := by ring
  rw [hv4, hu4, hr, hs]
  ring

private theorem nat_pow5_factor_split {x y c e2 e5 : ℕ} (hcop : x.Coprime y)
    (hy2 : ¬ 2 ∣ y) (hy5 : ¬ 5 ∣ y)
    (hmul : x * y = 2 ^ e2 * 5 ^ e5 * c ^ 5) :
    ∃ m w : ℕ, x = 2 ^ e2 * 5 ^ e5 * m ^ 5 ∧ y = w ^ 5 := by
  have hcop2 : y.Coprime (2 ^ e2) :=
    ((Nat.prime_two.coprime_iff_not_dvd.mpr hy2).symm).pow_right e2
  have hcop5 : y.Coprime (5 ^ e5) :=
    (((by decide : Nat.Prime 5).coprime_iff_not_dvd.mpr hy5).symm).pow_right e5
  have h2x : 2 ^ e2 ∣ x :=
    hcop2.symm.dvd_of_dvd_mul_right ⟨5 ^ e5 * c ^ 5, by linarith only [hmul]⟩
  have h5x : 5 ^ e5 ∣ x :=
    hcop5.symm.dvd_of_dvd_mul_right ⟨2 ^ e2 * c ^ 5, by linarith only [hmul]⟩
  have hcop25 : (2 ^ e2).Coprime (5 ^ e5) := (by decide : Nat.Coprime 2 5).pow e2 e5
  have h25x : 2 ^ e2 * 5 ^ e5 ∣ x := hcop25.mul_dvd_of_dvd_of_dvd h2x h5x
  obtain ⟨x', hx'⟩ := h25x
  have hpos : 0 < 2 ^ e2 * 5 ^ e5 := by positivity
  have hmul' : x' * y = c ^ 5 := by
    have h1 : (2 ^ e2 * 5 ^ e5) * (x' * y) = (2 ^ e2 * 5 ^ e5) * c ^ 5 := by
      calc
        (2 ^ e2 * 5 ^ e5) * (x' * y) = (2 ^ e2 * 5 ^ e5 * x') * y := by ring
        _ = x * y := by rw [← hx']
        _ = (2 ^ e2 * 5 ^ e5) * c ^ 5 := hmul
    exact Nat.eq_of_mul_eq_mul_left hpos h1
  have hcop' : x'.Coprime y := hcop.coprime_dvd_left ⟨2 ^ e2 * 5 ^ e5, by rw [hx']; ring⟩
  obtain ⟨m, hm⟩ := exists_eq_pow_of_mul_eq_pow (Nat.isUnit_iff.mpr hcop'.gcd_eq_one) hmul'
  obtain ⟨w, hw⟩ := exists_eq_pow_of_mul_eq_pow (Nat.isUnit_iff.mpr hcop'.symm.gcd_eq_one)
    ((Nat.mul_comm y x').trans hmul')
  exact ⟨m, w, by rw [hx', hm], hw⟩

private theorem coprime_of_mul_quartic {a b : ℤ} (hcop : IsCoprime a b) :
    IsCoprime b (a ^ 4 + 10 * a ^ 2 * b ^ 2 + 5 * b ^ 4) := by
  rw [Int.isCoprime_iff_gcd_eq_one]
  by_contra h
  obtain ⟨l, hl, hldvd⟩ := Nat.exists_prime_and_dvd h
  have hlb : (l : ℤ) ∣ b := dvd_trans (Int.ofNat_dvd.mpr hldvd) (Int.gcd_dvd_left _ _)
  have hlq : (l : ℤ) ∣ a ^ 4 + 10 * a ^ 2 * b ^ 2 + 5 * b ^ 4 :=
    dvd_trans (Int.ofNat_dvd.mpr hldvd) (Int.gcd_dvd_right _ _)
  have hla4 : (l : ℤ) ∣ a ^ 4 := by
    have hrest : (l : ℤ) ∣ 10 * a ^ 2 * b ^ 2 + 5 * b ^ 4 :=
      dvd_add (dvd_mul_of_dvd_right (dvd_pow hlb (by decide : 2 ≠ 0)) _)
        (dvd_mul_of_dvd_right (dvd_pow hlb (by decide : 4 ≠ 0)) _)
    have h1 := dvd_sub hlq hrest
    simpa [add_sub_cancel_right] using h1
  have hl_int : Prime (l : ℤ) := Int.prime_iff_natAbs_prime.mpr (by simpa using hl)
  have hla : (l : ℤ) ∣ a := hl_int.dvd_of_dvd_pow hla4
  have hgcd1 : Int.gcd a b = 1 := Int.isCoprime_iff_gcd_eq_one.mp hcop
  have hlg : l ∣ Int.gcd a b := Int.dvd_gcd hla hlb
  rw [hgcd1] at hlg
  exact hl.ne_one (Nat.eq_one_of_dvd_one hlg)

private theorem quartic_odd_of_sq_diff_odd {a b : ℤ} (hN : Odd (a ^ 2 - 5 * b ^ 2)) :
    Odd (a ^ 4 + 10 * a ^ 2 * b ^ 2 + 5 * b ^ 4) := by
  obtain ⟨k, hk⟩ := hN
  rcases int_two_dvd_or_odd a with ⟨ja, rfl⟩ | ⟨ja, rfl⟩
  · rcases int_two_dvd_or_odd b with ⟨jb, rfl⟩ | ⟨jb, rfl⟩
    · have h1 : (2 * ja) ^ 2 - 5 * (2 * jb) ^ 2 = 2 * (2 * ja ^ 2 - 10 * jb ^ 2) := by ring
      omega
    · exact ⟨8 * ja ^ 4 + 20 * ja ^ 2 * (2 * jb + 1) ^ 2 +
        5 * (8 * jb ^ 4 + 16 * jb ^ 3 + 12 * jb ^ 2 + 4 * jb) + 2, by ring⟩
  · rcases int_two_dvd_or_odd b with ⟨jb, rfl⟩ | ⟨jb, rfl⟩
    · exact ⟨8 * ja ^ 4 + 16 * ja ^ 3 + 12 * ja ^ 2 + 4 * ja +
        20 * (2 * ja + 1) ^ 2 * jb ^ 2 + 40 * jb ^ 4, by ring⟩
    · have h1 : (2 * ja + 1) ^ 2 - 5 * (2 * jb + 1) ^ 2 =
          2 * (2 * ja ^ 2 + 2 * ja - 10 * jb ^ 2 - 10 * jb - 2) := by ring
      omega

-- Section 4: Infinite descent IIa (even b)

private theorem descent_even_step {a b w : ℤ} {m e2 e5 : ℕ}
    (hb : b ≠ 0) (hcop : IsCoprime a b) (ha_odd : Odd a)
    (he2 : 1 ≤ e2) (he5 : 1 ≤ e5)
    (hb_form : b.natAbs = 2 ^ e2 * 5 ^ e5 * m ^ 5)
    (heq : a ^ 4 + 10 * a ^ 2 * b ^ 2 + 5 * b ^ 4 = w ^ 5) :
    ∃ (a1 b1 w1 : ℤ) (m1 e2' e5' : ℕ),
      b1 ≠ 0 ∧ b1.natAbs < b.natAbs ∧ IsCoprime a1 b1 ∧ Odd a1 ∧
      1 ≤ e2' ∧ 1 ≤ e5' ∧ b1.natAbs = 2 ^ e2' * 5 ^ e5' * m1 ^ 5 ∧
      a1 ^ 4 + 10 * a1 ^ 2 * b1 ^ 2 + 5 * b1 ^ 4 = w1 ^ 5 := by
  have h2b : (2 : ℤ) ∣ b := by
    have h1 : 2 ∣ b.natAbs := by
      rw [hb_form]
      exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_pow_self 2 (by omega)) _) _
    exact int_dvd_of_natAbs_dvd h1
  have h5b : (5 : ℤ) ∣ b := by
    have h1 : 5 ∣ b.natAbs := by
      rw [hb_form]
      exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (dvd_pow_self 5 (by omega)) _) _
    exact int_dvd_of_natAbs_dvd h1
  have h5na : ¬ (5 : ℤ) ∣ a := by
    intro h5a
    have hgcd1 : Int.gcd a b = 1 := Int.isCoprime_iff_gcd_eq_one.mp hcop
    have h5g : 5 ∣ Int.gcd a b := Int.dvd_gcd h5a h5b
    rw [hgcd1] at h5g
    omega
  have hw_odd : Odd w := by
    rw [int_odd_iff_not_two_dvd]
    intro h2w
    have h2w5 : (2 : ℤ) ∣ w ^ 5 := dvd_pow h2w (by decide : 5 ≠ 0)
    rw [← heq] at h2w5
    obtain ⟨k, rfl⟩ := h2b
    obtain ⟨j, rfl⟩ := ha_odd
    obtain ⟨t, ht⟩ := h2w5
    have h1 : (2 * j + 1) ^ 4 + 10 * (2 * j + 1) ^ 2 * (2 * k) ^ 2 + 5 * (2 * k) ^ 4 =
        2 * (8 * j ^ 4 + 16 * j ^ 3 + 12 * j ^ 2 + 4 * j +
          20 * (2 * j + 1) ^ 2 * k ^ 2 + 40 * k ^ 4) + 1 := by ring
    omega
  have h5nw : ¬ (5 : ℤ) ∣ w := by
    intro h5w
    have h5w5 : (5 : ℤ) ∣ w ^ 5 := dvd_pow h5w (by decide : 5 ≠ 0)
    rw [← heq] at h5w5
    have h5a4 : (5 : ℤ) ∣ a ^ 4 := by
      have hrest : (5 : ℤ) ∣ 10 * a ^ 2 * b ^ 2 + 5 * b ^ 4 :=
        ⟨2 * a ^ 2 * b ^ 2 + b ^ 4, by ring⟩
      have h1 := dvd_sub h5w5 hrest
      simpa [add_sub_cancel_right] using h1
    have hp5 : Prime (5 : ℤ) := Int.prime_iff_natAbs_prime.mpr (by decide)
    exact h5na (hp5.dvd_of_dvd_pow h5a4)
  have hbez : ∃ s t : ℤ, s * (2 * (a ^ 2 + 5 * b ^ 2)) + t * (20 * b ^ 2) = 20 := by
    obtain ⟨s0, t0, hst0⟩ : IsCoprime (a ^ 2) (b ^ 2) := (hcop.pow_left).pow_right
    exact ⟨10 * s0, t0 - 5 * s0, by linear_combination 20 * hst0⟩
  have hcop20 : IsCoprime w 20 := by
    have h2 := int_isCoprime_prime Nat.prime_two ((int_odd_iff_not_two_dvd w).mp hw_odd)
    have h5 := int_isCoprime_prime (by decide : Nat.Prime 5) h5nw
    have h := (h2.pow_right (n := 2)).mul_right h5
    simpa using h
  have h5αb : (5 : ℤ) ∣ 4 * b ^ 2 := dvd_mul_of_dvd_right (dvd_pow h5b (by decide : 2 ≠ 0)) 4
  have h5αa : ¬ (5 : ℤ) ∣ a ^ 2 + 3 * b ^ 2 := by
    intro h5a'
    have h5a2 : (5 : ℤ) ∣ a ^ 2 := by
      have h1 := dvd_sub h5a' (dvd_mul_of_dvd_right (dvd_pow h5b (by decide : 2 ≠ 0)) 3)
      simpa [add_sub_cancel_right] using h1
    have hp5 : Prime (5 : ℤ) := Int.prime_iff_natAbs_prime.mpr (by decide)
    exact h5na (hp5.dvd_of_dvd_pow h5a2)
  obtain ⟨βa, βb, βn, hP5, hQ5, hNβ, hN1_pow5⟩ := golden_pow5_coords
    (a0 := a ^ 2 + 3 * b ^ 2) (b0 := 4 * b ^ 2) (d := w)
    (by linear_combination heq) (by ring) (by ring) hbez hcop20 h5αb h5αa
  set A : ℤ := 2 * βa + βb
  set B : ℤ := βb
  have hQ5_eq : 64 * b ^ 2 = 5 * B * (A ^ 4 + 10 * A ^ 2 * B ^ 2 + 5 * B ^ 4) := by
    linear_combination hQ5
  have hP5_eq : 32 * (a ^ 2 + 5 * b ^ 2) = A * (A ^ 4 + 50 * A ^ 2 * B ^ 2 + 125 * B ^ 4) := by
    linear_combination hP5
  have h2B : (2 : ℤ) ∣ B := by
    by_contra h2nB
    have hB_odd : Odd B := (int_odd_iff_not_two_dvd B).mpr h2nB
    have hA_odd : Odd A := by
      obtain ⟨k, hk⟩ := hB_odd
      exact ⟨βa + k, by dsimp only [A, B]; linarith only [hk]⟩
    obtain ⟨q32, hq32⟩ := odd_quartic_A_mod32 hA_odd hB_odd
    rw [hq32] at hQ5_eq
    obtain ⟨kb, rfl⟩ := h2b
    obtain ⟨kB, hkB⟩ := hB_odd
    rw [hkB] at hQ5_eq
    have hL : 64 * (2 * kb) ^ 2 = 32 * (8 * kb ^ 2) := by ring
    have hR : 5 * (2 * kB + 1) * (32 * q32 + 16) =
        32 * (10 * kB * q32 + 5 * kB + 5 * q32 + 2) + 16 := by ring
    omega
  have h2A : (2 : ℤ) ∣ A := by
    obtain ⟨k, hk⟩ := h2B
    exact ⟨βa + k, by dsimp only [A, B]; linarith only [hk]⟩
  obtain ⟨a1, ha1_eq⟩ := h2A
  obtain ⟨b1, hb1_eq⟩ := h2B
  have hmul_eq : 2 * b ^ 2 = 5 * b1 * (a1 ^ 4 + 10 * a1 ^ 2 * b1 ^ 2 + 5 * b1 ^ 4) := by
    rw [ha1_eq, hb1_eq] at hQ5_eq
    have h1 : 32 * (2 * b ^ 2) = 32 * (5 * b1 * (a1 ^ 4 + 10 * a1 ^ 2 * b1 ^ 2 + 5 * b1 ^ 4)) := by
      linear_combination hQ5_eq
    linarith only [h1]
  have hP1_eq : a ^ 2 + 5 * b ^ 2 = a1 * (a1 ^ 4 + 50 * a1 ^ 2 * b1 ^ 2 + 125 * b1 ^ 4) := by
    rw [ha1_eq, hb1_eq] at hP5_eq
    have h1 : 32 * (a ^ 2 + 5 * b ^ 2) =
        32 * (a1 * (a1 ^ 4 + 50 * a1 ^ 2 * b1 ^ 2 + 125 * b1 ^ 4)) := by
      linear_combination hP5_eq
    linarith only [h1]
  have hN1_eq : βn = a1 ^ 2 - 5 * b1 ^ 2 := by
    rw [ha1_eq, hb1_eq] at hNβ
    have h1 : 4 * βn = 4 * (a1 ^ 2 - 5 * b1 ^ 2) := by linear_combination hNβ
    linarith only [h1]
  have hb1_ne : b1 ≠ 0 := by
    intro h0; rw [h0] at hmul_eq
    have hb2_pos : 0 < b ^ 2 := sq_pos_of_ne_zero hb
    nlinarith only [hmul_eq, hb2_pos]
  have hcop1 : IsCoprime a1 b1 := by
    rw [Int.isCoprime_iff_gcd_eq_one]
    by_contra h
    obtain ⟨l, hl, hldvd⟩ := Nat.exists_prime_and_dvd h
    have hla1 : (l : ℤ) ∣ a1 := dvd_trans (Int.ofNat_dvd.mpr hldvd) (Int.gcd_dvd_left _ _)
    have hlb1 : (l : ℤ) ∣ b1 := dvd_trans (Int.ofNat_dvd.mpr hldvd) (Int.gcd_dvd_right _ _)
    have hlP : (l : ℤ) ∣ a ^ 2 + 5 * b ^ 2 := by
      rw [hP1_eq]; exact dvd_mul_of_dvd_left hla1 _
    have hlQ : (l : ℤ) ∣ 2 * b ^ 2 := by
      rw [hmul_eq]; exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right hlb1 5) _
    have hl_ne2 : l ≠ 2 := by
      intro h2; rw [h2] at hlP
      obtain ⟨ka, rfl⟩ := ha_odd
      obtain ⟨kb, rfl⟩ := h2b
      obtain ⟨t, ht⟩ := hlP
      have h1 : (2 * ka + 1) ^ 2 + 5 * (2 * kb) ^ 2 =
          2 * (2 * ka ^ 2 + 2 * ka + 10 * kb ^ 2) + 1 := by ring
      omega
    have hlb2 : (l : ℤ) ∣ b ^ 2 := by
      have hcl2 : IsCoprime (l : ℤ) 2 := by
        simpa using int_isCoprime_prime Nat.prime_two (fun h2 => hl_ne2 ((Nat.prime_dvd_prime_iff_eq Nat.prime_two hl).mp (Int.ofNat_dvd.mp h2)).symm)
      exact hcl2.dvd_of_dvd_mul_left hlQ
    have hl_int : Prime (l : ℤ) := Int.prime_iff_natAbs_prime.mpr (by simpa using hl)
    have hlb : (l : ℤ) ∣ b := hl_int.dvd_of_dvd_pow hlb2
    have hla2 : (l : ℤ) ∣ a ^ 2 := by
      have h1 := dvd_sub hlP (dvd_mul_of_dvd_right hlb2 5)
      simpa [add_sub_cancel_right] using h1
    have hla : (l : ℤ) ∣ a := hl_int.dvd_of_dvd_pow hla2
    have hgcd1 : Int.gcd a b = 1 := Int.isCoprime_iff_gcd_eq_one.mp hcop
    have hlg : l ∣ Int.gcd a b := Int.dvd_gcd hla hlb
    rw [hgcd1] at hlg
    exact hl.ne_one (Nat.eq_one_of_dvd_one hlg)
  have h5na1 : ¬ (5 : ℤ) ∣ a1 := by
    intro h5a1
    have h5N : (5 : ℤ) ∣ βn := by
      rw [hN1_eq]
      exact dvd_sub (dvd_pow h5a1 (by decide : 2 ≠ 0)) (dvd_mul_right 5 _)
    have h5w5 : (5 : ℤ) ∣ w ^ 5 := by
      rw [← hN1_pow5]; exact dvd_pow h5N (by decide : 5 ≠ 0)
    have hp5 : Prime (5 : ℤ) := Int.prime_iff_natAbs_prime.mpr (by decide)
    exact h5nw (hp5.dvd_of_dvd_pow h5w5)
  have hq1_pos : 0 < a1 ^ 4 + 10 * a1 ^ 2 * b1 ^ 2 + 5 * b1 ^ 4 := by
    have hb4 : 0 < b1 ^ 4 := by
      have : 0 < b1 ^ 2 := sq_pos_of_ne_zero hb1_ne
      nlinarith only [this]
    have ha4 : 0 ≤ a1 ^ 4 := by nlinarith only [sq_nonneg (a1 ^ 2)]
    have hab : 0 ≤ a1 ^ 2 * b1 ^ 2 := mul_nonneg (sq_nonneg a1) (sq_nonneg b1)
    linarith only [hb4, ha4, hab]
  have hq1_odd : Odd (a1 ^ 4 + 10 * a1 ^ 2 * b1 ^ 2 + 5 * b1 ^ 4) := by
    apply quartic_odd_of_sq_diff_odd
    rw [← hN1_eq, int_odd_iff_not_two_dvd]
    intro h2N
    have h2w5 : (2 : ℤ) ∣ w ^ 5 := by
      rw [← hN1_pow5]; exact dvd_pow h2N (by decide : 5 ≠ 0)
    have hp2 : Prime (2 : ℤ) := Int.prime_iff_natAbs_prime.mpr Nat.prime_two
    exact (int_odd_iff_not_two_dvd w).mp hw_odd (hp2.dvd_of_dvd_pow h2w5)
  have h5nq1 : ¬ (5 : ℤ) ∣ a1 ^ 4 + 10 * a1 ^ 2 * b1 ^ 2 + 5 * b1 ^ 4 := by
    intro h5q
    have h5a14 : (5 : ℤ) ∣ a1 ^ 4 := by
      have hrest : (5 : ℤ) ∣ 10 * a1 ^ 2 * b1 ^ 2 + 5 * b1 ^ 4 :=
        ⟨2 * a1 ^ 2 * b1 ^ 2 + b1 ^ 4, by ring⟩
      have h1 := dvd_sub h5q hrest
      simpa [add_sub_cancel_right] using h1
    have hp5 : Prime (5 : ℤ) := Int.prime_iff_natAbs_prime.mpr (by decide)
    exact h5na1 (hp5.dvd_of_dvd_pow h5a14)
  set Q1 : ℤ := a1 ^ 4 + 10 * a1 ^ 2 * b1 ^ 2 + 5 * b1 ^ 4
  have hnat_mul : b1.natAbs * Q1.natAbs = 2 ^ (2 * e2 + 1) * 5 ^ (2 * e5 - 1) * (m ^ 2) ^ 5 := by
    have h5mul : 5 * (b1.natAbs * Q1.natAbs) = 2 * b.natAbs ^ 2 := by
      have h1 := congrArg Int.natAbs hmul_eq
      simp only [Int.natAbs_mul, Int.natAbs_pow] at h1
      change 2 * b.natAbs ^ 2 = 5 * b1.natAbs * Q1.natAbs at h1
      linarith only [h1]
    have h5rhs : 2 * b.natAbs ^ 2 = 5 * (2 ^ (2 * e2 + 1) * 5 ^ (2 * e5 - 1) * (m ^ 2) ^ 5) := by
      rw [hb_form]
      have h5pow : 5 * 5 ^ (2 * e5 - 1) = 5 ^ (2 * e5) := by
        rw [← pow_succ', Nat.sub_add_cancel (by omega)]
      calc
        2 * (2 ^ e2 * 5 ^ e5 * m ^ 5) ^ 2
            = 2 * ((2 ^ e2) ^ 2 * (5 ^ e5) ^ 2 * (m ^ 5) ^ 2) := by ring
        _ = 2 * (2 ^ (2 * e2) * 5 ^ (2 * e5) * (m ^ 2) ^ 5) := by
              rw [← pow_mul 2 e2 2, ← pow_mul 5 e5 2, ← pow_mul m 5 2,
                Nat.mul_comm e2 2, Nat.mul_comm e5 2, Nat.mul_comm 5 2, pow_mul m 2 5]
        _ = 2 ^ (2 * e2 + 1) * 5 ^ (2 * e5) * (m ^ 2) ^ 5 := by
              rw [pow_succ' 2 (2 * e2)]; ring
        _ = 5 * (2 ^ (2 * e2 + 1) * 5 ^ (2 * e5 - 1) * (m ^ 2) ^ 5) := by
              rw [← h5pow]; ring
    omega
  have hcop_nat : b1.natAbs.Coprime Q1.natAbs := by
    rw [Nat.coprime_iff_gcd_eq_one]
    exact Int.isCoprime_iff_gcd_eq_one.mp (coprime_of_mul_quartic hcop1)
  have hQ1_n2 : ¬ 2 ∣ Q1.natAbs := by
    intro h2
    exact (int_odd_iff_not_two_dvd Q1).mp hq1_odd (int_dvd_of_natAbs_dvd h2)
  have hQ1_n5 : ¬ 5 ∣ Q1.natAbs := by
    intro h5
    exact h5nq1 (int_dvd_of_natAbs_dvd h5)
  obtain ⟨m1, w1n, hb1_form, hQ1_form⟩ :=
    nat_pow5_factor_split hcop_nat hQ1_n2 hQ1_n5 hnat_mul
  have ha1_odd : Odd a1 := by
    have h2b1 : (2 : ℤ) ∣ b1 := by
      have h1 : 2 ∣ b1.natAbs := by
        rw [hb1_form]
        exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_pow_self 2 (by omega)) _) _
      exact int_dvd_of_natAbs_dvd h1
    rw [int_odd_iff_not_two_dvd]
    intro h2a1
    have hgcd1 : Int.gcd a1 b1 = 1 := Int.isCoprime_iff_gcd_eq_one.mp hcop1
    have h2g : 2 ∣ Int.gcd a1 b1 := Int.dvd_gcd h2a1 h2b1
    rw [hgcd1] at h2g
    omega
  have hQ1_eq_w1 : Q1 = (w1n : ℤ) ^ 5 := by
    have h1 : (Q1.natAbs : ℤ) = Q1 := Int.natAbs_of_nonneg (le_of_lt hq1_pos)
    rw [← h1, hQ1_form]
    push_cast; rfl
  have hlt : b1.natAbs < b.natAbs := by
    have h5b4 : 5 * b1.natAbs ^ 4 < Q1.natAbs := by
      have h1 : 5 * b1 ^ 4 < Q1 := by
        dsimp only [Q1]
        have ha1_ne : a1 ≠ 0 := by obtain ⟨k, hk⟩ := ha1_odd; omega
        have ha4 : 0 < a1 ^ 4 := by
          have : 0 < a1 ^ 2 := sq_pos_of_ne_zero ha1_ne
          nlinarith only [this]
        have hab : 0 ≤ a1 ^ 2 * b1 ^ 2 := mul_nonneg (sq_nonneg a1) (sq_nonneg b1)
        linarith only [ha4, hab]
      have h2 : ((5 * b1.natAbs ^ 4 : ℕ) : ℤ) < (Q1.natAbs : ℤ) := by
        rw [Int.natAbs_of_nonneg (le_of_lt hq1_pos)]
        have hb4_eq : ((b1.natAbs : ℤ)) ^ 4 = b1 ^ 4 := by
          have : ((b1.natAbs : ℤ)) ^ 2 = b1 ^ 2 := Int.natAbs_sq b1
          calc
            ((b1.natAbs : ℤ)) ^ 4 = (((b1.natAbs : ℤ)) ^ 2) ^ 2 := by ring
            _ = (b1 ^ 2) ^ 2 := by rw [this]
            _ = b1 ^ 4 := by ring
        rw [Nat.cast_mul, Nat.cast_pow, hb4_eq]
        simpa using h1
      exact Int.ofNat_lt.mp h2
    have h2b2 : 2 * b.natAbs ^ 2 = 5 * b1.natAbs * Q1.natAbs := by
      have h1 := congrArg Int.natAbs hmul_eq
      simp only [Int.natAbs_mul, Int.natAbs_pow] at h1
      exact h1
    have hb1_pos : 0 < b1.natAbs := Int.natAbs_pos.mpr hb1_ne
    have hge : 25 * b1.natAbs ^ 2 ≤ 5 * b1.natAbs * (5 * b1.natAbs ^ 4) := by
      have h1 : b1.natAbs ≤ b1.natAbs ^ 4 := by
        calc
          b1.natAbs = b1.natAbs ^ 1 := (pow_one _).symm
          _ ≤ b1.natAbs ^ 4 := Nat.pow_le_pow_right hb1_pos (by decide)
      calc
        25 * b1.natAbs ^ 2 = 25 * b1.natAbs * b1.natAbs := by ring
        _ ≤ 25 * b1.natAbs * b1.natAbs ^ 4 := Nat.mul_le_mul_left (25 * b1.natAbs) h1
        _ = 5 * b1.natAbs * (5 * b1.natAbs ^ 4) := by ring
    have hstrict : 5 * b1.natAbs * (5 * b1.natAbs ^ 4) < 5 * b1.natAbs * Q1.natAbs :=
      Nat.mul_lt_mul_of_pos_left h5b4 (by omega)
    have hsq_lt : b1.natAbs ^ 2 < b.natAbs ^ 2 := by omega
    exact (Nat.pow_lt_pow_iff_left (by decide : 2 ≠ 0)).mp hsq_lt
  exact ⟨a1, b1, (w1n : ℤ), m1, 2 * e2 + 1, 2 * e5 - 1,
    hb1_ne, hlt, hcop1, ha1_odd, by omega, by omega, hb1_form, hQ1_eq_w1⟩

private theorem no_sol_even : ∀ n : ℕ, ∀ (a b w : ℤ) (m e2 e5 : ℕ),
    b.natAbs = n → b ≠ 0 → IsCoprime a b → Odd a →
    1 ≤ e2 → 1 ≤ e5 → b.natAbs = 2 ^ e2 * 5 ^ e5 * m ^ 5 →
    a ^ 4 + 10 * a ^ 2 * b ^ 2 + 5 * b ^ 4 = w ^ 5 → False := by
  intro n
  refine Nat.strong_induction_on n ?_
  intro n ih a b w m e2 e5 hbn hb hcop ha_odd he2 he5 hbf heq
  obtain ⟨a1, b1, w1, m1, e2', e5', hb1, hlt, hcop1, ha1_odd, he2', he5', hbf1, heq1⟩ :=
    descent_even_step hb hcop ha_odd he2 he5 hbf heq
  exact ih b1.natAbs (hbn ▸ hlt) a1 b1 w1 m1 e2' e5' rfl hb1 hcop1 ha1_odd he2' he5' hbf1 heq1

-- Section 5: Infinite descent IIb (odd A, B)

private theorem descent_odd_step {A B w : ℤ} {m e5 : ℕ}
    (hB : B ≠ 0) (hcop : IsCoprime A B) (hA_odd : Odd A) (hB_odd : Odd B)
    (he5 : 1 ≤ e5) (hB_form : B.natAbs = 5 ^ e5 * m ^ 5)
    (heq : A ^ 4 + 10 * A ^ 2 * B ^ 2 + 5 * B ^ 4 = 16 * w ^ 5) :
    ∃ (A1 B1 w1 : ℤ) (m1 e5' : ℕ),
      B1 ≠ 0 ∧ B1.natAbs < B.natAbs ∧ IsCoprime A1 B1 ∧ Odd A1 ∧ Odd B1 ∧
      1 ≤ e5' ∧ B1.natAbs = 5 ^ e5' * m1 ^ 5 ∧
      A1 ^ 4 + 10 * A1 ^ 2 * B1 ^ 2 + 5 * B1 ^ 4 = 16 * w1 ^ 5 := by
  have h5B : (5 : ℤ) ∣ B := by
    have h1 : 5 ∣ B.natAbs := by
      rw [hB_form]
      exact dvd_mul_of_dvd_left (dvd_pow_self 5 (by omega)) _
    exact int_dvd_of_natAbs_dvd h1
  have h5nA : ¬ (5 : ℤ) ∣ A := by
    intro h5A
    have hgcd1 : Int.gcd A B = 1 := Int.isCoprime_iff_gcd_eq_one.mp hcop
    have h5g : 5 ∣ Int.gcd A B := Int.dvd_gcd h5A h5B
    rw [hgcd1] at h5g
    omega
  have h5nw : ¬ (5 : ℤ) ∣ w := by
    intro h5w
    have h5w5 : (5 : ℤ) ∣ 16 * w ^ 5 :=
      dvd_mul_of_dvd_right (dvd_pow h5w (by decide : 5 ≠ 0)) 16
    rw [← heq] at h5w5
    have h5A4 : (5 : ℤ) ∣ A ^ 4 := by
      have hrest : (5 : ℤ) ∣ 10 * A ^ 2 * B ^ 2 + 5 * B ^ 4 :=
        ⟨2 * A ^ 2 * B ^ 2 + B ^ 4, by ring⟩
      have h1 := dvd_sub h5w5 hrest
      simpa [add_sub_cancel_right] using h1
    have hp5 : Prime (5 : ℤ) := Int.prime_iff_natAbs_prime.mpr (by decide)
    exact h5nA (hp5.dvd_of_dvd_pow h5A4)
  have h4div : (4 : ℤ) ∣ A ^ 2 + 3 * B ^ 2 := by
    obtain ⟨rA, hrA⟩ := int_sq_mod8_of_odd hA_odd
    obtain ⟨rB, hrB⟩ := int_sq_mod8_of_odd hB_odd
    exact ⟨2 * rA + 6 * rB + 1, by linarith only [hrA, hrB]⟩
  obtain ⟨r0, hr0⟩ := h4div
  have hα_norm : r0 ^ 2 + r0 * B ^ 2 - (B ^ 2) ^ 2 = w ^ 5 := by
    have h16 : 16 * (r0 ^ 2 + r0 * B ^ 2 - (B ^ 2) ^ 2) = A ^ 4 + 10 * A ^ 2 * B ^ 2 + 5 * B ^ 4 := by
      calc
        16 * (r0 ^ 2 + r0 * B ^ 2 - (B ^ 2) ^ 2)
            = (4 * r0) ^ 2 + 4 * (4 * r0) * B ^ 2 - 16 * B ^ 4 := by ring
        _ = (A ^ 2 + 3 * B ^ 2) ^ 2 + 4 * (A ^ 2 + 3 * B ^ 2) * B ^ 2 - 16 * B ^ 4 := by
          rw [← hr0]
        _ = A ^ 4 + 10 * A ^ 2 * B ^ 2 + 5 * B ^ 4 := by ring
    linarith only [h16, heq]
  have hbez : ∃ s t : ℤ, s * (2 * r0 + B ^ 2) + t * (5 * B ^ 2) = 5 := by
    obtain ⟨s0, t0, hst0⟩ : IsCoprime (A ^ 2) (B ^ 2) := (hcop.pow_left).pow_right
    have hM2 : 2 * (2 * r0 + B ^ 2) = A ^ 2 + 5 * B ^ 2 := by linarith only [hr0]
    exact ⟨10 * s0, t0 - 5 * s0, by linear_combination 5 * s0 * hM2 + 5 * hst0⟩
  have hcop5 : IsCoprime w 5 := int_isCoprime_prime (by decide : Nat.Prime 5) h5nw
  have h5αb : (5 : ℤ) ∣ B ^ 2 := dvd_pow h5B (by decide : 2 ≠ 0)
  have h5αa : ¬ (5 : ℤ) ∣ r0 := by
    intro h5r0
    have h5A2 : (5 : ℤ) ∣ A ^ 2 := by
      have h1 : A ^ 2 = 4 * r0 - 3 * B ^ 2 := by linarith only [hr0]
      rw [h1]
      exact dvd_sub (dvd_mul_of_dvd_right h5r0 4)
        (dvd_mul_of_dvd_right (dvd_pow h5B (by decide : 2 ≠ 0)) 3)
    have hp5 : Prime (5 : ℤ) := Int.prime_iff_natAbs_prime.mpr (by decide)
    exact h5nA (hp5.dvd_of_dvd_pow h5A2)
  obtain ⟨βa, βb, βn, hP5, hQ5, hNβ, hNβ_pow5⟩ := golden_pow5_coords
    (a0 := r0) (b0 := B ^ 2) (d := w) hα_norm rfl rfl hbez hcop5 h5αb h5αa
  set A1 : ℤ := 2 * βa + βb
  set B1 : ℤ := βb
  have hQ5_eq : 16 * B ^ 2 = 5 * B1 * (A1 ^ 4 + 10 * A1 ^ 2 * B1 ^ 2 + 5 * B1 ^ 4) := by
    linear_combination hQ5
  have hP5_eq : 8 * (A ^ 2 + 5 * B ^ 2) = A1 * (A1 ^ 4 + 50 * A1 ^ 2 * B1 ^ 2 + 125 * B1 ^ 4) := by
    linear_combination hP5 + 8 * hr0
  have hB1_odd : Odd B1 := by
    rw [int_odd_iff_not_two_dvd]
    intro h2B1
    have h2A1 : (2 : ℤ) ∣ A1 := by
      obtain ⟨k, hk⟩ := h2B1
      exact ⟨βa + k, by dsimp only [A1, B1]; linarith only [hk]⟩
    obtain ⟨a1', ha1'⟩ := h2A1
    obtain ⟨b1', hb1'⟩ := h2B1
    rw [ha1', hb1'] at hQ5_eq
    obtain ⟨kB, rfl⟩ := hB_odd
    have hL : 16 * (2 * kB + 1) ^ 2 = 32 * (2 * kB ^ 2 + 2 * kB) + 16 := by ring
    have hR : 5 * (2 * b1') * ((2 * a1') ^ 4 + 10 * (2 * a1') ^ 2 * (2 * b1') ^ 2 + 5 * (2 * b1') ^ 4) =
        32 * (5 * b1' * (a1' ^ 4 + 10 * a1' ^ 2 * b1' ^ 2 + 5 * b1' ^ 4)) := by ring
    omega
  have hA1_odd : Odd A1 := by
    obtain ⟨k, hk⟩ := hB1_odd
    exact ⟨βa + k, by dsimp only [A1, B1]; linarith only [hk]⟩
  have hB1_ne : B1 ≠ 0 := by obtain ⟨k, hk⟩ := hB1_odd; omega
  have hcop1 : IsCoprime A1 B1 := by
    rw [Int.isCoprime_iff_gcd_eq_one]
    by_contra h
    obtain ⟨l, hl, hldvd⟩ := Nat.exists_prime_and_dvd h
    have hlA1 : (l : ℤ) ∣ A1 := dvd_trans (Int.ofNat_dvd.mpr hldvd) (Int.gcd_dvd_left _ _)
    have hlB1 : (l : ℤ) ∣ B1 := dvd_trans (Int.ofNat_dvd.mpr hldvd) (Int.gcd_dvd_right _ _)
    have hl_ne2 : l ≠ 2 := by
      intro h2; rw [h2] at hlB1
      exact (int_odd_iff_not_two_dvd B1).mp hB1_odd hlB1
    have hcl2 : IsCoprime (l : ℤ) 2 := by
      simpa using int_isCoprime_prime Nat.prime_two (fun h2 => hl_ne2 ((Nat.prime_dvd_prime_iff_eq Nat.prime_two hl).mp (Int.ofNat_dvd.mp h2)).symm)
    have hlP : (l : ℤ) ∣ 8 * (A ^ 2 + 5 * B ^ 2) := by
      rw [hP5_eq]; exact dvd_mul_of_dvd_left hlA1 _
    have hlQ : (l : ℤ) ∣ 16 * B ^ 2 := by
      rw [hQ5_eq]; exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right hlB1 5) _
    have hlB2 : (l : ℤ) ∣ B ^ 2 :=
      (hcl2.pow_right (n := 4)).dvd_of_dvd_mul_left (by simpa using hlQ)
    have hlP' : (l : ℤ) ∣ A ^ 2 + 5 * B ^ 2 :=
      (hcl2.pow_right (n := 3)).dvd_of_dvd_mul_left (by simpa using hlP)
    have hl_int : Prime (l : ℤ) := Int.prime_iff_natAbs_prime.mpr (by simpa using hl)
    have hlB : (l : ℤ) ∣ B := hl_int.dvd_of_dvd_pow hlB2
    have hlA2 : (l : ℤ) ∣ A ^ 2 := by
      have h1 := dvd_sub hlP' (dvd_mul_of_dvd_right hlB2 5)
      simpa [add_sub_cancel_right] using h1
    have hlA : (l : ℤ) ∣ A := hl_int.dvd_of_dvd_pow hlA2
    have hgcd1 : Int.gcd A B = 1 := Int.isCoprime_iff_gcd_eq_one.mp hcop
    have hlg : l ∣ Int.gcd A B := Int.dvd_gcd hlA hlB
    rw [hgcd1] at hlg
    exact hl.ne_one (Nat.eq_one_of_dvd_one hlg)

  have h5nA1 : ¬ (5 : ℤ) ∣ A1 := by
    intro h5A1
    have h5N4 : (5 : ℤ) ∣ 4 * βn := by
      rw [hNβ]
      exact dvd_sub (dvd_pow h5A1 (by decide : 2 ≠ 0)) (dvd_mul_right 5 _)
    have h5N : (5 : ℤ) ∣ βn :=
      ((int_isCoprime_prime (by decide : Nat.Prime 5) (by decide : ¬ (5 : ℤ) ∣ 4)).symm).dvd_of_dvd_mul_left h5N4
    have h5w5 : (5 : ℤ) ∣ w ^ 5 := by
      rw [← hNβ_pow5]; exact dvd_pow h5N (by decide : 5 ≠ 0)
    have hp5 : Prime (5 : ℤ) := Int.prime_iff_natAbs_prime.mpr (by decide)
    exact h5nw (hp5.dvd_of_dvd_pow h5w5)
  obtain ⟨q32, hq32⟩ := odd_quartic_A_mod32 hA1_odd hB1_odd
  set Q1 : ℤ := 2 * q32 + 1
  have hQ1_def : A1 ^ 4 + 10 * A1 ^ 2 * B1 ^ 2 + 5 * B1 ^ 4 = 16 * Q1 := by
    dsimp only [Q1]; linarith only [hq32]
  have hQ1_pos : 0 < Q1 := by
    have hB4 : 0 < B1 ^ 4 := by
      have : 0 < B1 ^ 2 := sq_pos_of_ne_zero hB1_ne
      nlinarith only [this]
    have hA4 : 0 ≤ A1 ^ 4 := by nlinarith only [sq_nonneg (A1 ^ 2)]
    have hAB : 0 ≤ A1 ^ 2 * B1 ^ 2 := mul_nonneg (sq_nonneg A1) (sq_nonneg B1)
    linarith only [hQ1_def, hB4, hA4, hAB]
  have hmul1 : B ^ 2 = 5 * B1 * Q1 := by
    rw [hQ1_def] at hQ5_eq
    have h1 : 16 * B ^ 2 = 16 * (5 * B1 * Q1) := by linear_combination hQ5_eq
    linarith only [h1]
  have hcop_BQ : IsCoprime B1 Q1 := by
    have h1 := coprime_of_mul_quartic hcop1
    rw [hQ1_def] at h1
    exact h1.of_mul_right_right
  have h5nQ1 : ¬ (5 : ℤ) ∣ Q1 := by
    intro h5Q1
    have h5q : (5 : ℤ) ∣ A1 ^ 4 + 10 * A1 ^ 2 * B1 ^ 2 + 5 * B1 ^ 4 := by
      rw [hQ1_def]; exact dvd_mul_of_dvd_right h5Q1 16
    have h5A14 : (5 : ℤ) ∣ A1 ^ 4 := by
      have hrest : (5 : ℤ) ∣ 10 * A1 ^ 2 * B1 ^ 2 + 5 * B1 ^ 4 :=
        ⟨2 * A1 ^ 2 * B1 ^ 2 + B1 ^ 4, by ring⟩
      have h1 := dvd_sub h5q hrest
      simpa [add_sub_cancel_right] using h1
    have hp5 : Prime (5 : ℤ) := Int.prime_iff_natAbs_prime.mpr (by decide)
    exact h5nA1 (hp5.dvd_of_dvd_pow h5A14)
  have hnat_mul : B1.natAbs * Q1.natAbs = 2 ^ 0 * 5 ^ (2 * e5 - 1) * (m ^ 2) ^ 5 := by
    have h5mul : 5 * (B1.natAbs * Q1.natAbs) = B.natAbs ^ 2 := by
      have h1 := congrArg Int.natAbs hmul1
      simp only [Int.natAbs_mul, Int.natAbs_pow] at h1
      change B.natAbs ^ 2 = 5 * B1.natAbs * Q1.natAbs at h1
      linarith only [h1]
    have h5rhs : B.natAbs ^ 2 = 5 * (2 ^ 0 * 5 ^ (2 * e5 - 1) * (m ^ 2) ^ 5) := by
      rw [hB_form]
      have h5pow : 5 * 5 ^ (2 * e5 - 1) = 5 ^ (2 * e5) := by
        rw [← pow_succ', Nat.sub_add_cancel (by omega)]
      calc
        (5 ^ e5 * m ^ 5) ^ 2 = (5 ^ e5) ^ 2 * (m ^ 5) ^ 2 := by ring
        _ = 5 ^ (2 * e5) * (m ^ 2) ^ 5 := by
              rw [← pow_mul 5 e5 2, ← pow_mul m 5 2, Nat.mul_comm e5 2, Nat.mul_comm 5 2,
                pow_mul m 2 5]
        _ = 5 * (2 ^ 0 * 5 ^ (2 * e5 - 1) * (m ^ 2) ^ 5) := by
              rw [pow_zero, one_mul, ← h5pow]; ring
    omega
  have hcop_nat : B1.natAbs.Coprime Q1.natAbs := by
    rw [Nat.coprime_iff_gcd_eq_one]
    exact Int.isCoprime_iff_gcd_eq_one.mp hcop_BQ
  have hQ1_n2 : ¬ 2 ∣ Q1.natAbs := by
    intro h2
    have h2Z : (2 : ℤ) ∣ Q1 := int_dvd_of_natAbs_dvd h2
    obtain ⟨k, hk⟩ := h2Z
    dsimp only [Q1] at hk
    omega
  have hQ1_n5 : ¬ 5 ∣ Q1.natAbs := by
    intro h5; exact h5nQ1 (int_dvd_of_natAbs_dvd h5)
  obtain ⟨m1, w1n, hB1_form0, hQ1_form⟩ :=
    nat_pow5_factor_split hcop_nat hQ1_n2 hQ1_n5 hnat_mul
  have hB1_form : B1.natAbs = 5 ^ (2 * e5 - 1) * m1 ^ 5 := by
    simpa [pow_zero, one_mul] using hB1_form0
  have hQ1_eq_w1 : Q1 = (w1n : ℤ) ^ 5 := by
    have h1 : (Q1.natAbs : ℤ) = Q1 := Int.natAbs_of_nonneg (le_of_lt hQ1_pos)
    rw [← h1, hQ1_form]; push_cast; rfl
  have hlt : B1.natAbs < B.natAbs := by
    have h5B4 : 5 * B1 ^ 4 < 16 * Q1 := by
      rw [← hQ1_def]
      have hA1_ne : A1 ≠ 0 := by obtain ⟨k, hk⟩ := hA1_odd; omega
      have hA4 : 0 < A1 ^ 4 := by
        have : 0 < A1 ^ 2 := sq_pos_of_ne_zero hA1_ne
        nlinarith only [this]
      have hAB : 0 ≤ A1 ^ 2 * B1 ^ 2 := mul_nonneg (sq_nonneg A1) (sq_nonneg B1)
      linarith only [hA4, hAB]
    have hB1_pos : 0 < B1.natAbs := Int.natAbs_pos.mpr hB1_ne
    have hB1_abs_pos : (0 : ℤ) < (B1.natAbs : ℤ) := by exact_mod_cast hB1_pos
    have h16B2 : 16 * (B.natAbs : ℤ) ^ 2 = 5 * (B1.natAbs : ℤ) * (16 * Q1) := by
      have h1 : 16 * B ^ 2 = 5 * B1 * (16 * Q1) := by linarith only [hmul1]
      have hB1_posZ : 0 < B1 := by nlinarith only [h1, hQ1_pos, sq_pos_of_ne_zero hB]
      rw [Int.natAbs_sq, Int.natAbs_of_nonneg (le_of_lt hB1_posZ)]
      exact h1
    have hge : 25 * (B1.natAbs : ℤ) ^ 2 ≤ 5 * (B1.natAbs : ℤ) * (5 * B1 ^ 4) := by
      have hB1_sq : (B1.natAbs : ℤ) ^ 2 = B1 ^ 2 := Int.natAbs_sq B1
      have h1 : (B1.natAbs : ℤ) ≤ B1 ^ 4 := by
        have hle1 : (B1.natAbs : ℤ) ≤ (B1.natAbs : ℤ) ^ 2 := by nlinarith only [hB1_abs_pos]
        have hle2 : (B1.natAbs : ℤ) ^ 2 ≤ ((B1.natAbs : ℤ) ^ 2) ^ 2 := by
          nlinarith only [hle1, hB1_abs_pos]
        have h4 : ((B1.natAbs : ℤ) ^ 2) ^ 2 = B1 ^ 4 := by rw [hB1_sq]; ring
        linarith only [hle1, hle2, h4]
      nlinarith only [h1, hB1_abs_pos]
    have hstrict : 5 * (B1.natAbs : ℤ) * (5 * B1 ^ 4) < 5 * (B1.natAbs : ℤ) * (16 * Q1) :=
      mul_lt_mul_of_pos_left h5B4 (by linarith only [hB1_abs_pos])
    have hsq_lt : (B1.natAbs : ℤ) ^ 2 < (B.natAbs : ℤ) ^ 2 := by
      linarith only [h16B2, hge, hstrict, sq_nonneg (B1.natAbs : ℤ)]
    have hnat_lt : B1.natAbs ^ 2 < B.natAbs ^ 2 := by exact_mod_cast hsq_lt
    exact (Nat.pow_lt_pow_iff_left (by decide : 2 ≠ 0)).mp hnat_lt
  exact ⟨A1, B1, (w1n : ℤ), m1, 2 * e5 - 1,
    hB1_ne, hlt, hcop1, hA1_odd, hB1_odd, by omega, hB1_form,
    by rw [hQ1_def, hQ1_eq_w1]⟩

private theorem no_sol_odd : ∀ n : ℕ, ∀ (A B w : ℤ) (m e5 : ℕ),
    B.natAbs = n → B ≠ 0 → IsCoprime A B → Odd A → Odd B →
    1 ≤ e5 → B.natAbs = 5 ^ e5 * m ^ 5 →
    A ^ 4 + 10 * A ^ 2 * B ^ 2 + 5 * B ^ 4 = 16 * w ^ 5 → False := by
  intro n
  refine Nat.strong_induction_on n ?_
  intro n ih A B w m e5 hBn hB hcop hA_odd hB_odd he5 hBf heq
  obtain ⟨A1, B1, w1, m1, e5', hB1, hlt, hcop1, hA1_odd, hB1_odd, he5', hBf1, heq1⟩ :=
    descent_odd_step hB hcop hA_odd hB_odd he5 hBf heq
  exact ih B1.natAbs (hBn ▸ hlt) A1 B1 w1 m1 e5' rfl hB1 hcop1 hA1_odd hB1_odd he5' hBf1 heq1

-- Section 6: Entry into Case IIa (2 | z, 5 | z) and Case IIb (Odd z, 5 | z)

private theorem five_dvd_add_of_five_dvd_sum_pow5 {x y z : ℤ}
    (h5z : (5 : ℤ) ∣ z) (heq : x ^ 5 + y ^ 5 + z ^ 5 = 0) : (5 : ℤ) ∣ x + y := by
  have : Fact (Nat.Prime 5) := ⟨by decide⟩
  have hz0 : (z : ZMod 5) = 0 := (ZMod.intCast_zmod_eq_zero_iff_dvd z 5).mpr h5z
  have hmod : (x : ZMod 5) ^ 5 + (y : ZMod 5) ^ 5 = 0 := by
    have h := congrArg (fun n : ℤ => (n : ZMod 5)) heq
    push_cast at h
    rw [hz0, zero_pow (by decide : 5 ≠ 0), add_zero] at h
    exact h
  rw [ZMod.pow_card (x : ZMod 5), ZMod.pow_card (y : ZMod 5)] at hmod
  have hxy0 : ((x + y : ℤ) : ZMod 5) = 0 := by push_cast; exact hmod
  exact (ZMod.intCast_zmod_eq_zero_iff_dvd (x + y) 5).mp hxy0

private theorem not_eq_of_coprime_sum_pow5 {x y z : ℤ} (hxy : IsCoprime x y)
    (heq : x ^ 5 + y ^ 5 + z ^ 5 = 0) : x ≠ y := by
  intro hxeq
  rw [hxeq] at hxy heq
  have h1 : y.natAbs = 1 := by
    have hgcd1 : Int.gcd y y = 1 := Int.isCoprime_iff_gcd_eq_one.mp hxy
    have hd : y.natAbs ∣ Int.gcd y y :=
      Int.dvd_gcd (int_dvd_of_natAbs_dvd dvd_rfl) (int_dvd_of_natAbs_dvd dvd_rfl)
    rw [hgcd1] at hd
    exact Nat.eq_one_of_dvd_one hd
  have hy5 : y ^ 5 = 1 ∨ y ^ 5 = -1 := by
    rcases Int.natAbs_eq y with hy | hy <;> rw [h1] at hy <;> [left; right] <;>
      rw [hy] <;> norm_num
  have hz5 : z.natAbs ^ 5 = 2 := by
    have h2 : z ^ 5 = -(2 * y ^ 5) := by linarith only [heq]
    have h3 := congrArg Int.natAbs h2
    rw [Int.natAbs_pow, Int.natAbs_neg, Int.natAbs_mul] at h3
    rcases hy5 with hy1 | hy1 <;> rw [hy1] at h3 <;> simpa using h3
  have hz_le : z.natAbs ≤ 1 := by
    by_contra hgt
    have h2 : 2 ≤ z.natAbs := by omega
    have h32 : 2 ^ 5 ≤ z.natAbs ^ 5 := Nat.pow_le_pow_left h2 5
    omega
  have h01 : z.natAbs = 0 ∨ z.natAbs = 1 := by omega
  rcases h01 with h0 | h0 <;> rw [h0] at hz5 <;> norm_num at hz5

private theorem case2a {x y z : ℤ} (_hx : x ≠ 0) (_hy : y ≠ 0) (hz : z ≠ 0)
    (hxy : IsCoprime x y) (hyz : IsCoprime y z) (hzx : IsCoprime z x)
    (h5z : (5 : ℤ) ∣ z) (h2z : (2 : ℤ) ∣ z) (heq : x ^ 5 + y ^ 5 + z ^ 5 = 0) : False := by
  have hx_odd : Odd x := by
    rw [int_odd_iff_not_two_dvd]
    intro h2x
    have hgcd1 : Int.gcd z x = 1 := Int.isCoprime_iff_gcd_eq_one.mp hzx
    have h2g : 2 ∣ Int.gcd z x := Int.dvd_gcd h2z h2x
    rw [hgcd1] at h2g; omega
  have hy_odd : Odd y := by
    rw [int_odd_iff_not_two_dvd]
    intro h2y
    have hgcd1 : Int.gcd y z = 1 := Int.isCoprime_iff_gcd_eq_one.mp hyz
    have h2g : 2 ∣ Int.gcd y z := Int.dvd_gcd h2y h2z
    rw [hgcd1] at h2g; omega
  obtain ⟨kx, hkx⟩ := hx_odd
  obtain ⟨ky, hky⟩ := hy_odd
  set u : ℤ := kx + ky + 1
  set v : ℤ := kx - ky
  have hx_eq : x = u + v := by dsimp only [u, v]; linarith only [hkx, hky]
  have hy_eq : y = u - v := by dsimp only [u, v]; linarith only [hkx, hky]
  have hu_ne : u ≠ 0 := by
    intro h0
    have hxy0 : x + y = 0 := by linarith only [hx_eq, hy_eq, h0]
    have hpow0 : x ^ 5 + y ^ 5 = 0 := by
      have : y = -x := by linarith only [hxy0]
      rw [this]; ring
    have hz0 : z ^ 5 = 0 := by linarith only [heq, hpow0]
    exact hz (eq_zero_of_pow_eq_zero hz0)
  have hv_ne : v ≠ 0 := by
    intro h0
    exact not_eq_of_coprime_sum_pow5 hxy heq (by linarith only [hx_eq, hy_eq, h0])
  have huv_cop : IsCoprime u v := by
    rw [Int.isCoprime_iff_gcd_eq_one]
    by_contra h
    obtain ⟨l, hl, hldvd⟩ := Nat.exists_prime_and_dvd h
    have hlu : (l : ℤ) ∣ u := dvd_trans (Int.ofNat_dvd.mpr hldvd) (Int.gcd_dvd_left _ _)
    have hlv : (l : ℤ) ∣ v := dvd_trans (Int.ofNat_dvd.mpr hldvd) (Int.gcd_dvd_right _ _)
    have hlx : (l : ℤ) ∣ x := by rw [hx_eq]; exact dvd_add hlu hlv
    have hly : (l : ℤ) ∣ y := by rw [hy_eq]; exact dvd_sub hlu hlv
    have hgcd1 : Int.gcd x y = 1 := Int.isCoprime_iff_gcd_eq_one.mp hxy
    have hlg : l ∣ Int.gcd x y := Int.dvd_gcd hlx hly
    rw [hgcd1] at hlg; exact hl.ne_one (Nat.eq_one_of_dvd_one hlg)
  have h5u : (5 : ℤ) ∣ u := by
    have h5xy := five_dvd_add_of_five_dvd_sum_pow5 h5z heq
    have h52u : (5 : ℤ) ∣ 2 * u := by
      have : 2 * u = x + y := by linarith only [hx_eq, hy_eq]
      rw [this]; exact h5xy
    exact ((int_isCoprime_prime (by decide : Nat.Prime 5) (by decide : ¬ (5 : ℤ) ∣ 2)).symm).dvd_of_dvd_mul_left h52u
  obtain ⟨u1, hu1_eq⟩ := h5u
  have hu1_ne : u1 ≠ 0 := by intro h0; exact hu_ne (by rw [hu1_eq, h0]; ring)
  have h5nv : ¬ (5 : ℤ) ∣ v := by
    intro h5v
    have hgcd1 : Int.gcd u v = 1 := Int.isCoprime_iff_gcd_eq_one.mp huv_cop
    have h5g : 5 ∣ Int.gcd u v := Int.dvd_gcd ⟨u1, hu1_eq⟩ h5v
    rw [hgcd1] at h5g; omega
  have hu1v_cop : IsCoprime u1 v := by
    rw [hu1_eq] at huv_cop
    exact huv_cop.of_mul_left_right
  have huv_opp : Odd (u1 + v) := by
    have : x = 5 * u1 + v := by linarith only [hx_eq, hu1_eq]
    rw [this] at hkx
    exact ⟨kx - 2 * u1, by linarith only [hkx]⟩
  have h10z : (10 : ℤ) ∣ -z := by
    obtain ⟨a, ha⟩ := h2z
    obtain ⟨b, hb⟩ := h5z
    exact ⟨2 * b - a, by omega⟩
  obtain ⟨z0, hz0_eq⟩ := h10z
  have hfactor : u1 * (v ^ 4 + 50 * u1 ^ 2 * v ^ 2 + 125 * u1 ^ 4) = 2 ^ 4 * 5 ^ 3 * z0 ^ 5 := by
    have h1 : 50 * u1 * (v ^ 4 + 50 * u1 ^ 2 * v ^ 2 + 125 * u1 ^ 4) = (-z) ^ 5 := by
      have h2 : (u + v) ^ 5 + (u - v) ^ 5 = 2 * u * (u ^ 4 + 10 * u ^ 2 * v ^ 2 + 5 * v ^ 4) := by ring
      rw [← hx_eq, ← hy_eq, hu1_eq] at h2
      linear_combination heq - h2
    rw [hz0_eq] at h1
    have h3 : 50 * (u1 * (v ^ 4 + 50 * u1 ^ 2 * v ^ 2 + 125 * u1 ^ 4)) =
        50 * (2 ^ 4 * 5 ^ 3 * z0 ^ 5) := by linear_combination h1
    linarith only [h3]
  set Q : ℤ := v ^ 4 + 50 * u1 ^ 2 * v ^ 2 + 125 * u1 ^ 4
  have hQ_pos : 0 < Q := by
    dsimp only [Q]
    have hv4 : 0 < v ^ 4 := by
      have : 0 < v ^ 2 := sq_pos_of_ne_zero hv_ne
      nlinarith only [this]
    have hu4 : 0 ≤ u1 ^ 4 := by nlinarith only [sq_nonneg (u1 ^ 2)]
    have huv : 0 ≤ u1 ^ 2 * v ^ 2 := mul_nonneg (sq_nonneg u1) (sq_nonneg v)
    linarith only [hv4, hu4, huv]
  have hQ_odd : Odd Q := by
    obtain ⟨k, hk⟩ := huv_opp
    rcases int_two_dvd_or_odd u1 with ⟨ju, hju⟩ | ⟨ju, hju⟩
    · rcases int_two_dvd_or_odd v with ⟨jv, hjv⟩ | ⟨jv, hjv⟩
      · omega
      · refine ⟨8 * jv ^ 4 + 16 * jv ^ 3 + 12 * jv ^ 2 + 4 * jv +
          100 * ju ^ 2 * (2 * jv + 1) ^ 2 + 1000 * ju ^ 4, ?_⟩
        dsimp only [Q]; rw [hju, hjv]; ring
    · rcases int_two_dvd_or_odd v with ⟨jv, hjv⟩ | ⟨jv, hjv⟩
      · refine ⟨8 * jv ^ 4 + 100 * (2 * ju + 1) ^ 2 * jv ^ 2 +
          125 * (8 * ju ^ 4 + 16 * ju ^ 3 + 12 * ju ^ 2 + 4 * ju) + 62, ?_⟩
        dsimp only [Q]; rw [hju, hjv]; ring
      · omega
  have h5nQ : ¬ (5 : ℤ) ∣ Q := by
    intro h5Q
    have h5v4 : (5 : ℤ) ∣ v ^ 4 := by
      have hrest : (5 : ℤ) ∣ 50 * u1 ^ 2 * v ^ 2 + 125 * u1 ^ 4 :=
        ⟨10 * u1 ^ 2 * v ^ 2 + 25 * u1 ^ 4, by ring⟩
      have h1 := dvd_sub h5Q hrest
      simpa [Q, add_sub_cancel_right] using h1
    have hp5 : Prime (5 : ℤ) := Int.prime_iff_natAbs_prime.mpr (by decide)
    exact h5nv (hp5.dvd_of_dvd_pow h5v4)
  have hcop_u1Q : IsCoprime u1 Q := by
    rw [Int.isCoprime_iff_gcd_eq_one]
    by_contra h
    obtain ⟨l, hl, hldvd⟩ := Nat.exists_prime_and_dvd h
    have hlu : (l : ℤ) ∣ u1 := dvd_trans (Int.ofNat_dvd.mpr hldvd) (Int.gcd_dvd_left _ _)
    have hlQ : (l : ℤ) ∣ Q := dvd_trans (Int.ofNat_dvd.mpr hldvd) (Int.gcd_dvd_right _ _)
    have hlv4 : (l : ℤ) ∣ v ^ 4 := by
      have hrest : (l : ℤ) ∣ 50 * u1 ^ 2 * v ^ 2 + 125 * u1 ^ 4 :=
        dvd_add (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (dvd_pow hlu (by decide : 2 ≠ 0)) 50) _)
          (dvd_mul_of_dvd_right (dvd_pow hlu (by decide : 4 ≠ 0)) 125)
      have h1 := dvd_sub hlQ hrest
      simpa [Q, add_sub_cancel_right] using h1
    have hl_int : Prime (l : ℤ) := Int.prime_iff_natAbs_prime.mpr (by simpa using hl)
    have hlv : (l : ℤ) ∣ v := hl_int.dvd_of_dvd_pow hlv4
    have hgcd1 : Int.gcd u1 v = 1 := Int.isCoprime_iff_gcd_eq_one.mp hu1v_cop
    have hlg : l ∣ Int.gcd u1 v := Int.dvd_gcd hlu hlv
    rw [hgcd1] at hlg; exact hl.ne_one (Nat.eq_one_of_dvd_one hlg)
  have hnat_mul : u1.natAbs * Q.natAbs = 2 ^ 4 * 5 ^ 3 * z0.natAbs ^ 5 := by
    have h1 := congrArg Int.natAbs hfactor
    simp only [Int.natAbs_mul, Int.natAbs_pow] at h1
    exact h1
  have hcop_nat : u1.natAbs.Coprime Q.natAbs := by
    rw [Nat.coprime_iff_gcd_eq_one]; exact Int.isCoprime_iff_gcd_eq_one.mp hcop_u1Q
  obtain ⟨c0, dn, hu1_form, hQ_form⟩ := nat_pow5_factor_split hcop_nat
    (fun h2 => (int_odd_iff_not_two_dvd Q).mp hQ_odd (int_dvd_of_natAbs_dvd h2))
    (fun h5 => h5nQ (int_dvd_of_natAbs_dvd h5)) hnat_mul
  set d : ℤ := (dn : ℤ)
  have hQ_eq_d5 : Q = d ^ 5 := by
    have h1 : (Q.natAbs : ℤ) = Q := Int.natAbs_of_nonneg (le_of_lt hQ_pos)
    rw [← h1, hQ_form]; push_cast; rfl
  have hd_odd : Odd d := by
    rw [int_odd_iff_not_two_dvd]
    intro h2d
    have h2Q : (2 : ℤ) ∣ Q := by rw [hQ_eq_d5]; exact dvd_pow h2d (by decide : 5 ≠ 0)
    exact (int_odd_iff_not_two_dvd Q).mp hQ_odd h2Q
  have h5nd : ¬ (5 : ℤ) ∣ d := by
    intro h5d
    exact h5nQ (by rw [hQ_eq_d5]; exact dvd_pow h5d (by decide : 5 ≠ 0))
  have hbez : ∃ s t : ℤ, s * (2 * (v ^ 2 + 25 * u1 ^ 2)) + t * (100 * u1 ^ 2) = 100 := by
    obtain ⟨s0, t0, hst0⟩ : IsCoprime (v ^ 2) (u1 ^ 2) := (hu1v_cop.symm.pow_left).pow_right
    exact ⟨50 * s0, t0 - 25 * s0, by linear_combination 100 * hst0⟩
  have hcop100 : IsCoprime d 100 := by
    have h2 := int_isCoprime_prime Nat.prime_two ((int_odd_iff_not_two_dvd d).mp hd_odd)
    have h5 := int_isCoprime_prime (by decide : Nat.Prime 5) h5nd
    have h := (h2.pow_right (n := 2)).mul_right (h5.pow_right (n := 2))
    simpa using h
  have h5αb : (5 : ℤ) ∣ 20 * u1 ^ 2 := ⟨4 * u1 ^ 2, by ring⟩
  have h5αa : ¬ (5 : ℤ) ∣ v ^ 2 + 15 * u1 ^ 2 := by
    intro h5a'
    have h5v2 : (5 : ℤ) ∣ v ^ 2 := by
      have h1 := dvd_sub h5a' (⟨3 * u1 ^ 2, by ring⟩ : (5 : ℤ) ∣ 15 * u1 ^ 2)
      simpa [add_sub_cancel_right] using h1
    have hp5 : Prime (5 : ℤ) := Int.prime_iff_natAbs_prime.mpr (by decide)
    exact h5nv (hp5.dvd_of_dvd_pow h5v2)
  obtain ⟨βa, βb, βn, hP5, hQ5, hNβ, hN1_pow5⟩ := golden_pow5_coords
    (a0 := v ^ 2 + 15 * u1 ^ 2) (b0 := 20 * u1 ^ 2) (d := d)
    (by rw [← hQ_eq_d5]; dsimp only [Q]; ring) (by ring) (by ring) hbez hcop100 h5αb h5αa
  set A : ℤ := 2 * βa + βb
  set B : ℤ := βb
  have hQ5_eq : 64 * u1 ^ 2 = B * (A ^ 4 + 10 * A ^ 2 * B ^ 2 + 5 * B ^ 4) := by
    have h1 : 5 * (64 * u1 ^ 2) = 5 * (B * (A ^ 4 + 10 * A ^ 2 * B ^ 2 + 5 * B ^ 4)) := by
      linear_combination hQ5
    linarith only [h1]
  have hP5_eq : 32 * (v ^ 2 + 25 * u1 ^ 2) = A * (A ^ 4 + 50 * A ^ 2 * B ^ 2 + 125 * B ^ 4) := by
    linear_combination hP5
  have h2B : (2 : ℤ) ∣ B := by
    by_contra h2nB
    have hB_odd : Odd B := (int_odd_iff_not_two_dvd B).mpr h2nB
    have hA_odd : Odd A := by
      obtain ⟨k, hk⟩ := hB_odd
      exact ⟨βa + k, by dsimp only [A, B]; linarith only [hk]⟩
    obtain ⟨q32, hq32⟩ := odd_quartic_A_mod32 hA_odd hB_odd
    rw [hq32] at hQ5_eq
    obtain ⟨kB, hkB⟩ := hB_odd
    rw [hkB] at hQ5_eq
    have hL : 64 * u1 ^ 2 = 32 * (2 * u1 ^ 2) := by ring
    have hR : (2 * kB + 1) * (32 * q32 + 16) =
        32 * (2 * kB * q32 + kB + q32) + 16 := by ring
    omega
  have h2A : (2 : ℤ) ∣ A := by
    obtain ⟨k, hk⟩ := h2B
    exact ⟨βa + k, by dsimp only [A, B]; linarith only [hk]⟩
  obtain ⟨a1, ha1_eq⟩ := h2A
  obtain ⟨b1, hb1_eq⟩ := h2B
  have hmul1 : 2 * u1 ^ 2 = b1 * (a1 ^ 4 + 10 * a1 ^ 2 * b1 ^ 2 + 5 * b1 ^ 4) := by
    rw [ha1_eq, hb1_eq] at hQ5_eq
    have h1 : 32 * (2 * u1 ^ 2) = 32 * (b1 * (a1 ^ 4 + 10 * a1 ^ 2 * b1 ^ 2 + 5 * b1 ^ 4)) := by
      linear_combination hQ5_eq
    linarith only [h1]
  have hP1 : v ^ 2 + 25 * u1 ^ 2 = a1 * (a1 ^ 4 + 50 * a1 ^ 2 * b1 ^ 2 + 125 * b1 ^ 4) := by
    rw [ha1_eq, hb1_eq] at hP5_eq
    have h1 : 32 * (v ^ 2 + 25 * u1 ^ 2) =
        32 * (a1 * (a1 ^ 4 + 50 * a1 ^ 2 * b1 ^ 2 + 125 * b1 ^ 4)) := by
      linear_combination hP5_eq
    linarith only [h1]
  have hN1 : βn = a1 ^ 2 - 5 * b1 ^ 2 := by
    rw [ha1_eq, hb1_eq] at hNβ
    have h1 : 4 * βn = 4 * (a1 ^ 2 - 5 * b1 ^ 2) := by linear_combination hNβ
    linarith only [h1]
  have hb1_ne : b1 ≠ 0 := by
    intro h0; rw [h0] at hmul1
    have hu12_pos : 0 < u1 ^ 2 := sq_pos_of_ne_zero hu1_ne
    nlinarith only [hmul1, hu12_pos]
  have hcop1 : IsCoprime a1 b1 := by
    rw [Int.isCoprime_iff_gcd_eq_one]
    by_contra h
    obtain ⟨l, hl, hldvd⟩ := Nat.exists_prime_and_dvd h
    have hla1 : (l : ℤ) ∣ a1 := dvd_trans (Int.ofNat_dvd.mpr hldvd) (Int.gcd_dvd_left _ _)
    have hlb1 : (l : ℤ) ∣ b1 := dvd_trans (Int.ofNat_dvd.mpr hldvd) (Int.gcd_dvd_right _ _)
    have hlP : (l : ℤ) ∣ v ^ 2 + 25 * u1 ^ 2 := by rw [hP1]; exact dvd_mul_of_dvd_left hla1 _
    have hlQ : (l : ℤ) ∣ 2 * u1 ^ 2 := by rw [hmul1]; exact dvd_mul_of_dvd_left hlb1 _
    have hl_ne2 : l ≠ 2 := by
      intro h2; rw [h2] at hlP
      obtain ⟨k, hk⟩ := huv_opp
      obtain ⟨t, ht⟩ := hlP
      rcases int_two_dvd_or_odd u1 with ⟨ju, hju⟩ | ⟨ju, hju⟩
      · rcases int_two_dvd_or_odd v with ⟨jv, hjv⟩ | ⟨jv, hjv⟩
        · omega
        · rw [hju, hjv] at ht
          have h1 : (2 * jv + 1) ^ 2 + 25 * (2 * ju) ^ 2 =
              2 * (2 * jv ^ 2 + 2 * jv + 50 * ju ^ 2) + 1 := by ring
          omega
      · rcases int_two_dvd_or_odd v with ⟨jv, hjv⟩ | ⟨jv, hjv⟩
        · rw [hju, hjv] at ht
          have h1 : (2 * jv) ^ 2 + 25 * (2 * ju + 1) ^ 2 =
              2 * (2 * jv ^ 2 + 50 * ju ^ 2 + 50 * ju + 12) + 1 := by ring
          omega
        · omega
    have hlu12 : (l : ℤ) ∣ u1 ^ 2 := by
      have hcl2 : IsCoprime (l : ℤ) 2 := by
        simpa using int_isCoprime_prime Nat.prime_two (fun h2 => hl_ne2 ((Nat.prime_dvd_prime_iff_eq Nat.prime_two hl).mp (Int.ofNat_dvd.mp h2)).symm)
      exact hcl2.dvd_of_dvd_mul_left hlQ
    have hl_int : Prime (l : ℤ) := Int.prime_iff_natAbs_prime.mpr (by simpa using hl)
    have hlu1 : (l : ℤ) ∣ u1 := hl_int.dvd_of_dvd_pow hlu12
    have hlv2 : (l : ℤ) ∣ v ^ 2 := by
      have h1 := dvd_sub hlP (dvd_mul_of_dvd_right hlu12 25)
      simpa [add_sub_cancel_right] using h1
    have hlv : (l : ℤ) ∣ v := hl_int.dvd_of_dvd_pow hlv2
    have hgcd1 : Int.gcd u1 v = 1 := Int.isCoprime_iff_gcd_eq_one.mp hu1v_cop
    have hlg : l ∣ Int.gcd u1 v := Int.dvd_gcd hlu1 hlv
    rw [hgcd1] at hlg; exact hl.ne_one (Nat.eq_one_of_dvd_one hlg)
  have h5na1 : ¬ (5 : ℤ) ∣ a1 := by
    intro h5a1
    have h5N : (5 : ℤ) ∣ βn := by
      rw [hN1]; exact dvd_sub (dvd_pow h5a1 (by decide : 2 ≠ 0)) (dvd_mul_right 5 _)
    have h5d5 : (5 : ℤ) ∣ d ^ 5 := by rw [← hN1_pow5]; exact dvd_pow h5N (by decide : 5 ≠ 0)
    have hp5 : Prime (5 : ℤ) := Int.prime_iff_natAbs_prime.mpr (by decide)
    exact h5nd (hp5.dvd_of_dvd_pow h5d5)
  set Q1 : ℤ := a1 ^ 4 + 10 * a1 ^ 2 * b1 ^ 2 + 5 * b1 ^ 4
  have hQ1_pos : 0 < Q1 := by
    dsimp only [Q1]
    have hb4 : 0 < b1 ^ 4 := by
      have : 0 < b1 ^ 2 := sq_pos_of_ne_zero hb1_ne
      nlinarith only [this]
    have ha4 : 0 ≤ a1 ^ 4 := by nlinarith only [sq_nonneg (a1 ^ 2)]
    have hab : 0 ≤ a1 ^ 2 * b1 ^ 2 := mul_nonneg (sq_nonneg a1) (sq_nonneg b1)
    linarith only [hb4, ha4, hab]
  have hQ1_odd : Odd Q1 := by
    apply quartic_odd_of_sq_diff_odd
    rw [← hN1, int_odd_iff_not_two_dvd]
    intro h2N
    have h2d5 : (2 : ℤ) ∣ d ^ 5 := by rw [← hN1_pow5]; exact dvd_pow h2N (by decide : 5 ≠ 0)
    have hp2 : Prime (2 : ℤ) := Int.prime_iff_natAbs_prime.mpr Nat.prime_two
    exact (int_odd_iff_not_two_dvd d).mp hd_odd (hp2.dvd_of_dvd_pow h2d5)
  have h5nQ1 : ¬ (5 : ℤ) ∣ Q1 := by
    intro h5q
    have h5a14 : (5 : ℤ) ∣ a1 ^ 4 := by
      have hrest : (5 : ℤ) ∣ 10 * a1 ^ 2 * b1 ^ 2 + 5 * b1 ^ 4 :=
        ⟨2 * a1 ^ 2 * b1 ^ 2 + b1 ^ 4, by ring⟩
      have h1 := dvd_sub h5q hrest
      simpa [Q1, add_sub_cancel_right] using h1
    have hp5 : Prime (5 : ℤ) := Int.prime_iff_natAbs_prime.mpr (by decide)
    exact h5na1 (hp5.dvd_of_dvd_pow h5a14)
  have hnat_mul1 : b1.natAbs * Q1.natAbs = 2 ^ 9 * 5 ^ 6 * (c0 ^ 2) ^ 5 := by
    have h1 := congrArg Int.natAbs hmul1
    simp only [Int.natAbs_mul, Int.natAbs_pow] at h1
    change 2 * u1.natAbs ^ 2 = b1.natAbs * Q1.natAbs at h1
    rw [← h1, hu1_form]
    ring
  have hcop_nat1 : b1.natAbs.Coprime Q1.natAbs := by
    rw [Nat.coprime_iff_gcd_eq_one]
    exact Int.isCoprime_iff_gcd_eq_one.mp (coprime_of_mul_quartic hcop1)
  obtain ⟨m1, w1n, hb1_form, hQ1_form⟩ := nat_pow5_factor_split hcop_nat1
    (fun h2 => (int_odd_iff_not_two_dvd Q1).mp hQ1_odd (int_dvd_of_natAbs_dvd h2))
    (fun h5 => h5nQ1 (int_dvd_of_natAbs_dvd h5)) hnat_mul1
  have ha1_odd : Odd a1 := by
    have h2b1 : (2 : ℤ) ∣ b1 := by
      have h1 : 2 ∣ b1.natAbs := by
        rw [hb1_form]
        exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_pow_self 2 (by decide)) _) _
      exact int_dvd_of_natAbs_dvd h1
    rw [int_odd_iff_not_two_dvd]
    intro h2a1
    have hgcd1 : Int.gcd a1 b1 = 1 := Int.isCoprime_iff_gcd_eq_one.mp hcop1
    have h2g : 2 ∣ Int.gcd a1 b1 := Int.dvd_gcd h2a1 h2b1
    rw [hgcd1] at h2g; omega
  have hQ1_eq_w1 : Q1 = (w1n : ℤ) ^ 5 := by
    have h1 : (Q1.natAbs : ℤ) = Q1 := Int.natAbs_of_nonneg (le_of_lt hQ1_pos)
    rw [← h1, hQ1_form]; push_cast; rfl
  exact no_sol_even b1.natAbs a1 b1 (w1n : ℤ) m1 9 6 rfl hb1_ne hcop1 ha1_odd
    (by decide) (by decide) hb1_form hQ1_eq_w1

private theorem case2b {x y z : ℤ} (_hx : x ≠ 0) (_hy : y ≠ 0) (_hz : z ≠ 0)
    (hxy : IsCoprime x y) (h5z : (5 : ℤ) ∣ z) (hz_odd : Odd z)
    (heq : x ^ 5 + y ^ 5 + z ^ 5 = 0) : False := by
  have hxy_opp : Odd (x + y) := by
    rw [int_odd_iff_not_two_dvd]
    intro h2xy
    obtain ⟨k, hk⟩ := h2xy
    obtain ⟨kz, rfl⟩ := hz_odd
    have h1 : x ^ 5 + y ^ 5 = (x + y) * (x ^ 4 - x ^ 3 * y + x ^ 2 * y ^ 2 - x * y ^ 3 + y ^ 4) := by ring
    have h2 : (2 : ℤ) ∣ x ^ 5 + y ^ 5 := by rw [h1, hk]; exact dvd_mul_of_dvd_left ⟨k, rfl⟩ _
    obtain ⟨m, hm⟩ := h2
    have h3 : (2 * kz + 1) ^ 5 =
        2 * (16 * kz ^ 5 + 40 * kz ^ 4 + 40 * kz ^ 3 + 20 * kz ^ 2 + 5 * kz) + 1 := by ring
    omega
  set u : ℤ := x + y
  set v : ℤ := x - y
  have hu_odd : Odd u := hxy_opp
  have hv_odd : Odd v := by
    obtain ⟨k, hk⟩ := hu_odd
    exact ⟨k - y, by dsimp only [u, v] at hk ⊢; linarith only [hk]⟩
  have hv_ne : v ≠ 0 := by obtain ⟨k, hk⟩ := hv_odd; omega
  have huv_cop : IsCoprime u v := by
    rw [Int.isCoprime_iff_gcd_eq_one]
    by_contra h
    obtain ⟨l, hl, hldvd⟩ := Nat.exists_prime_and_dvd h
    have hlu : (l : ℤ) ∣ u := dvd_trans (Int.ofNat_dvd.mpr hldvd) (Int.gcd_dvd_left _ _)
    have hlv : (l : ℤ) ∣ v := dvd_trans (Int.ofNat_dvd.mpr hldvd) (Int.gcd_dvd_right _ _)
    have hl_ne2 : l ≠ 2 := by
      intro h2; rw [h2] at hlu
      exact (int_odd_iff_not_two_dvd u).mp hu_odd hlu
    have hcl2 : IsCoprime (l : ℤ) 2 := by
      simpa using int_isCoprime_prime Nat.prime_two (fun h2 => hl_ne2 ((Nat.prime_dvd_prime_iff_eq Nat.prime_two hl).mp (Int.ofNat_dvd.mp h2)).symm)
    have hl2x : (l : ℤ) ∣ 2 * x := by
      have : 2 * x = u + v := by dsimp only [u, v]; ring
      rw [this]; exact dvd_add hlu hlv
    have hl2y : (l : ℤ) ∣ 2 * y := by
      have : 2 * y = u - v := by dsimp only [u, v]; ring
      rw [this]; exact dvd_sub hlu hlv
    have hlx : (l : ℤ) ∣ x := hcl2.dvd_of_dvd_mul_left hl2x
    have hly : (l : ℤ) ∣ y := hcl2.dvd_of_dvd_mul_left hl2y
    have hgcd1 : Int.gcd x y = 1 := Int.isCoprime_iff_gcd_eq_one.mp hxy
    have hlg : l ∣ Int.gcd x y := Int.dvd_gcd hlx hly
    rw [hgcd1] at hlg; exact hl.ne_one (Nat.eq_one_of_dvd_one hlg)
  have h5u : (5 : ℤ) ∣ u := five_dvd_add_of_five_dvd_sum_pow5 h5z heq
  obtain ⟨u1, hu1_eq⟩ := h5u
  have hu1_odd : Odd u1 := by
    rw [int_odd_iff_not_two_dvd]
    intro h2u1
    have h2u : (2 : ℤ) ∣ u := by rw [hu1_eq]; exact dvd_mul_of_dvd_right h2u1 5
    exact (int_odd_iff_not_two_dvd u).mp hu_odd h2u
  have h5nv : ¬ (5 : ℤ) ∣ v := by
    intro h5v
    have hgcd1 : Int.gcd u v = 1 := Int.isCoprime_iff_gcd_eq_one.mp huv_cop
    have h5g : 5 ∣ Int.gcd u v := Int.dvd_gcd ⟨u1, hu1_eq⟩ h5v
    rw [hgcd1] at h5g; omega
  have hu1v_cop : IsCoprime u1 v := by
    rw [hu1_eq] at huv_cop
    exact huv_cop.of_mul_left_right
  obtain ⟨z0, hz0_eq⟩ : (5 : ℤ) ∣ -z := dvd_neg.mpr h5z
  obtain ⟨q32, hq32⟩ := odd_quartic_v_mod32 hu1_odd hv_odd
  set Q : ℤ := 2 * q32 + 1
  have hQ_def : v ^ 4 + 50 * u1 ^ 2 * v ^ 2 + 125 * u1 ^ 4 = 16 * Q := by
    dsimp only [Q]; linarith only [hq32]
  have hQ_pos : 0 < Q := by
    have hv4 : 0 < v ^ 4 := by
      have : 0 < v ^ 2 := sq_pos_of_ne_zero hv_ne
      nlinarith only [this]
    have hu4 : 0 ≤ u1 ^ 4 := by nlinarith only [sq_nonneg (u1 ^ 2)]
    have huv : 0 ≤ u1 ^ 2 * v ^ 2 := mul_nonneg (sq_nonneg u1) (sq_nonneg v)
    linarith only [hQ_def, hv4, hu4, huv]
  have hfactor : u1 * Q = 5 ^ 3 * z0 ^ 5 := by
    have h1 : 16 * (x ^ 5 + y ^ 5) = u * (u ^ 4 + 10 * u ^ 2 * v ^ 2 + 5 * v ^ 4) := by
      dsimp only [u, v]; ring
    have h2 : u * (u ^ 4 + 10 * u ^ 2 * v ^ 2 + 5 * v ^ 4) =
        25 * u1 * (v ^ 4 + 50 * u1 ^ 2 * v ^ 2 + 125 * u1 ^ 4) := by
      rw [hu1_eq]; ring
    have h3 : 16 * (-z) ^ 5 = 25 * u1 * (16 * Q) := by
      rw [← hQ_def, ← h2, ← h1]
      linear_combination -16 * heq
    rw [hz0_eq] at h3
    have h4 : 400 * (u1 * Q) = 400 * (5 ^ 3 * z0 ^ 5) := by linear_combination -h3
    linarith only [h4]
  have h5nQ : ¬ (5 : ℤ) ∣ Q := by
    intro h5Q
    have h5q : (5 : ℤ) ∣ v ^ 4 + 50 * u1 ^ 2 * v ^ 2 + 125 * u1 ^ 4 := by
      rw [hQ_def]; exact dvd_mul_of_dvd_right h5Q 16
    have h5v4 : (5 : ℤ) ∣ v ^ 4 := by
      have hrest : (5 : ℤ) ∣ 50 * u1 ^ 2 * v ^ 2 + 125 * u1 ^ 4 :=
        ⟨10 * u1 ^ 2 * v ^ 2 + 25 * u1 ^ 4, by ring⟩
      have h1 := dvd_sub h5q hrest
      simpa [add_sub_cancel_right] using h1
    have hp5 : Prime (5 : ℤ) := Int.prime_iff_natAbs_prime.mpr (by decide)
    exact h5nv (hp5.dvd_of_dvd_pow h5v4)
  have hcop_u1Q : IsCoprime u1 Q := by
    rw [Int.isCoprime_iff_gcd_eq_one]
    by_contra h
    obtain ⟨l, hl, hldvd⟩ := Nat.exists_prime_and_dvd h
    have hlu : (l : ℤ) ∣ u1 := dvd_trans (Int.ofNat_dvd.mpr hldvd) (Int.gcd_dvd_left _ _)
    have hlQ : (l : ℤ) ∣ Q := dvd_trans (Int.ofNat_dvd.mpr hldvd) (Int.gcd_dvd_right _ _)
    have hl16Q : (l : ℤ) ∣ v ^ 4 + 50 * u1 ^ 2 * v ^ 2 + 125 * u1 ^ 4 := by
      rw [hQ_def]; exact dvd_mul_of_dvd_right hlQ 16
    have hlv4 : (l : ℤ) ∣ v ^ 4 := by
      have hrest : (l : ℤ) ∣ 50 * u1 ^ 2 * v ^ 2 + 125 * u1 ^ 4 :=
        dvd_add (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (dvd_pow hlu (by decide : 2 ≠ 0)) 50) _)
          (dvd_mul_of_dvd_right (dvd_pow hlu (by decide : 4 ≠ 0)) 125)
      have h1 := dvd_sub hl16Q hrest
      simpa [add_sub_cancel_right] using h1
    have hl_int : Prime (l : ℤ) := Int.prime_iff_natAbs_prime.mpr (by simpa using hl)
    have hlv : (l : ℤ) ∣ v := hl_int.dvd_of_dvd_pow hlv4
    have hgcd1 : Int.gcd u1 v = 1 := Int.isCoprime_iff_gcd_eq_one.mp hu1v_cop
    have hlg : l ∣ Int.gcd u1 v := Int.dvd_gcd hlu hlv
    rw [hgcd1] at hlg; exact hl.ne_one (Nat.eq_one_of_dvd_one hlg)
  have hnat_mul : u1.natAbs * Q.natAbs = 2 ^ 0 * 5 ^ 3 * z0.natAbs ^ 5 := by
    have h1 := congrArg Int.natAbs hfactor
    simp only [Int.natAbs_mul, Int.natAbs_pow] at h1
    simpa [pow_zero, one_mul] using h1
  have hcop_nat : u1.natAbs.Coprime Q.natAbs := by
    rw [Nat.coprime_iff_gcd_eq_one]; exact Int.isCoprime_iff_gcd_eq_one.mp hcop_u1Q
  have hQ_n2 : ¬ 2 ∣ Q.natAbs := by
    intro h2
    have h2Z : (2 : ℤ) ∣ Q := int_dvd_of_natAbs_dvd h2
    obtain ⟨k, hk⟩ := h2Z
    dsimp only [Q] at hk; omega
  obtain ⟨c0, dn, hu1_form0, hQ_form⟩ := nat_pow5_factor_split hcop_nat hQ_n2
    (fun h5 => h5nQ (int_dvd_of_natAbs_dvd h5)) hnat_mul
  have hu1_form : u1.natAbs = 5 ^ 3 * c0 ^ 5 := by simpa [pow_zero, one_mul] using hu1_form0
  set d : ℤ := (dn : ℤ)
  have hQ_eq_d5 : Q = d ^ 5 := by
    have h1 : (Q.natAbs : ℤ) = Q := Int.natAbs_of_nonneg (le_of_lt hQ_pos)
    rw [← h1, hQ_form]; push_cast; rfl
  have h5nd : ¬ (5 : ℤ) ∣ d := by
    intro h5d; exact h5nQ (by rw [hQ_eq_d5]; exact dvd_pow h5d (by decide : 5 ≠ 0))
  have h4div : (4 : ℤ) ∣ v ^ 2 + 15 * u1 ^ 2 := by
    obtain ⟨rv, hrv⟩ := int_sq_mod8_of_odd hv_odd
    obtain ⟨ru, hru⟩ := int_sq_mod8_of_odd hu1_odd
    exact ⟨2 * rv + 30 * ru + 4, by linarith only [hrv, hru]⟩
  obtain ⟨r0, hr0⟩ := h4div
  have hα_norm : r0 ^ 2 + r0 * (5 * u1 ^ 2) - (5 * u1 ^ 2) ^ 2 = d ^ 5 := by
    have h16 : 16 * (r0 ^ 2 + r0 * (5 * u1 ^ 2) - (5 * u1 ^ 2) ^ 2) =
        v ^ 4 + 50 * u1 ^ 2 * v ^ 2 + 125 * u1 ^ 4 := by
      calc
        16 * (r0 ^ 2 + r0 * (5 * u1 ^ 2) - (5 * u1 ^ 2) ^ 2)
            = (4 * r0) ^ 2 + 4 * (4 * r0) * (5 * u1 ^ 2) - 16 * (5 * u1 ^ 2) ^ 2 := by ring
        _ = (v ^ 2 + 15 * u1 ^ 2) ^ 2 + 4 * (v ^ 2 + 15 * u1 ^ 2) * (5 * u1 ^ 2) -
            16 * (5 * u1 ^ 2) ^ 2 := by rw [← hr0]
        _ = v ^ 4 + 50 * u1 ^ 2 * v ^ 2 + 125 * u1 ^ 4 := by ring
    linarith only [h16, hQ_def, hQ_eq_d5]
  have hbez : ∃ s t : ℤ, s * (2 * r0 + 5 * u1 ^ 2) + t * (25 * u1 ^ 2) = 25 := by
    obtain ⟨s0, t0, hst0⟩ : IsCoprime (v ^ 2) (u1 ^ 2) := (hu1v_cop.symm.pow_left).pow_right
    have hM2 : 2 * (2 * r0 + 5 * u1 ^ 2) = v ^ 2 + 25 * u1 ^ 2 := by linarith only [hr0]
    exact ⟨50 * s0, t0 - 25 * s0, by linear_combination 25 * s0 * hM2 + 25 * hst0⟩
  have hcop25 : IsCoprime d 25 := by
    have h5 := int_isCoprime_prime (by decide : Nat.Prime 5) h5nd
    simpa using h5.pow_right (n := 2)
  have h5αb : (5 : ℤ) ∣ 5 * u1 ^ 2 := ⟨u1 ^ 2, rfl⟩
  have h5αa : ¬ (5 : ℤ) ∣ r0 := by
    intro h5r0
    have h5v2 : (5 : ℤ) ∣ v ^ 2 := by
      have h1 : v ^ 2 = 4 * r0 - 15 * u1 ^ 2 := by linarith only [hr0]
      rw [h1]
      exact dvd_sub (dvd_mul_of_dvd_right h5r0 4) ⟨3 * u1 ^ 2, by ring⟩
    have hp5 : Prime (5 : ℤ) := Int.prime_iff_natAbs_prime.mpr (by decide)
    exact h5nv (hp5.dvd_of_dvd_pow h5v2)
  obtain ⟨βa, βb, βn, hP5, hQ5, hNβ, hNβ_pow5⟩ := golden_pow5_coords
    (a0 := r0) (b0 := 5 * u1 ^ 2) (d := d) hα_norm rfl (by ring) hbez hcop25 h5αb h5αa
  set A1 : ℤ := 2 * βa + βb
  set B1 : ℤ := βb
  have hQ5_eq : 16 * u1 ^ 2 = B1 * (A1 ^ 4 + 10 * A1 ^ 2 * B1 ^ 2 + 5 * B1 ^ 4) := by
    have h1 : 5 * (16 * u1 ^ 2) = 5 * (B1 * (A1 ^ 4 + 10 * A1 ^ 2 * B1 ^ 2 + 5 * B1 ^ 4)) := by
      linear_combination hQ5
    linarith only [h1]
  have hP5_eq : 8 * (v ^ 2 + 25 * u1 ^ 2) = A1 * (A1 ^ 4 + 50 * A1 ^ 2 * B1 ^ 2 + 125 * B1 ^ 4) := by
    linear_combination hP5 + 8 * hr0
  have hB1_odd : Odd B1 := by
    rw [int_odd_iff_not_two_dvd]
    intro h2B1
    have h2A1 : (2 : ℤ) ∣ A1 := by
      obtain ⟨k, hk⟩ := h2B1
      exact ⟨βa + k, by dsimp only [A1, B1]; linarith only [hk]⟩
    obtain ⟨a1', ha1'⟩ := h2A1
    obtain ⟨b1', hb1'⟩ := h2B1
    rw [ha1', hb1'] at hQ5_eq
    obtain ⟨ku, hku⟩ := hu1_odd
    rw [hku] at hQ5_eq
    have hL : 16 * (2 * ku + 1) ^ 2 = 32 * (2 * ku ^ 2 + 2 * ku) + 16 := by ring
    have hR : (2 * b1') * ((2 * a1') ^ 4 + 10 * (2 * a1') ^ 2 * (2 * b1') ^ 2 + 5 * (2 * b1') ^ 4) =
        32 * (b1' * (a1' ^ 4 + 10 * a1' ^ 2 * b1' ^ 2 + 5 * b1' ^ 4)) := by ring
    omega
  have hA1_odd : Odd A1 := by
    obtain ⟨k, hk⟩ := hB1_odd
    exact ⟨βa + k, by dsimp only [A1, B1]; linarith only [hk]⟩
  have hB1_ne : B1 ≠ 0 := by obtain ⟨k, hk⟩ := hB1_odd; omega
  have hcop1 : IsCoprime A1 B1 := by
    rw [Int.isCoprime_iff_gcd_eq_one]
    by_contra h
    obtain ⟨l, hl, hldvd⟩ := Nat.exists_prime_and_dvd h
    have hlA1 : (l : ℤ) ∣ A1 := dvd_trans (Int.ofNat_dvd.mpr hldvd) (Int.gcd_dvd_left _ _)
    have hlB1 : (l : ℤ) ∣ B1 := dvd_trans (Int.ofNat_dvd.mpr hldvd) (Int.gcd_dvd_right _ _)
    have hl_ne2 : l ≠ 2 := by
      intro h2; rw [h2] at hlB1
      exact (int_odd_iff_not_two_dvd B1).mp hB1_odd hlB1
    have hcl2 : IsCoprime (l : ℤ) 2 := by
      simpa using int_isCoprime_prime Nat.prime_two (fun h2 => hl_ne2 ((Nat.prime_dvd_prime_iff_eq Nat.prime_two hl).mp (Int.ofNat_dvd.mp h2)).symm)
    have hlP : (l : ℤ) ∣ 8 * (v ^ 2 + 25 * u1 ^ 2) := by
      rw [hP5_eq]; exact dvd_mul_of_dvd_left hlA1 _
    have hlQ : (l : ℤ) ∣ 16 * u1 ^ 2 := by
      rw [hQ5_eq]; exact dvd_mul_of_dvd_left hlB1 _
    have hlu12 : (l : ℤ) ∣ u1 ^ 2 :=
      (hcl2.pow_right (n := 4)).dvd_of_dvd_mul_left (by simpa using hlQ)
    have hlP' : (l : ℤ) ∣ v ^ 2 + 25 * u1 ^ 2 :=
      (hcl2.pow_right (n := 3)).dvd_of_dvd_mul_left (by simpa using hlP)
    have hl_int : Prime (l : ℤ) := Int.prime_iff_natAbs_prime.mpr (by simpa using hl)
    have hlu1 : (l : ℤ) ∣ u1 := hl_int.dvd_of_dvd_pow hlu12
    have hlv2 : (l : ℤ) ∣ v ^ 2 := by
      have h1 := dvd_sub hlP' (dvd_mul_of_dvd_right hlu12 25)
      simpa [add_sub_cancel_right] using h1
    have hlv : (l : ℤ) ∣ v := hl_int.dvd_of_dvd_pow hlv2
    have hgcd1 : Int.gcd u1 v = 1 := Int.isCoprime_iff_gcd_eq_one.mp hu1v_cop
    have hlg : l ∣ Int.gcd u1 v := Int.dvd_gcd hlu1 hlv
    rw [hgcd1] at hlg; exact hl.ne_one (Nat.eq_one_of_dvd_one hlg)

  have h5nA1 : ¬ (5 : ℤ) ∣ A1 := by
    intro h5A1
    have h5N4 : (5 : ℤ) ∣ 4 * βn := by
      rw [hNβ]; exact dvd_sub (dvd_pow h5A1 (by decide : 2 ≠ 0)) (dvd_mul_right 5 _)
    have h5N : (5 : ℤ) ∣ βn :=
      ((int_isCoprime_prime (by decide : Nat.Prime 5) (by decide : ¬ (5 : ℤ) ∣ 4)).symm).dvd_of_dvd_mul_left h5N4
    have h5d5 : (5 : ℤ) ∣ d ^ 5 := by rw [← hNβ_pow5]; exact dvd_pow h5N (by decide : 5 ≠ 0)
    have hp5 : Prime (5 : ℤ) := Int.prime_iff_natAbs_prime.mpr (by decide)
    exact h5nd (hp5.dvd_of_dvd_pow h5d5)
  obtain ⟨q32', hq32'⟩ := odd_quartic_A_mod32 hA1_odd hB1_odd
  set Q1 : ℤ := 2 * q32' + 1
  have hQ1_def : A1 ^ 4 + 10 * A1 ^ 2 * B1 ^ 2 + 5 * B1 ^ 4 = 16 * Q1 := by
    dsimp only [Q1]; linarith only [hq32']
  have hQ1_pos : 0 < Q1 := by
    have hB4 : 0 < B1 ^ 4 := by
      have : 0 < B1 ^ 2 := sq_pos_of_ne_zero hB1_ne
      nlinarith only [this]
    have hA4 : 0 ≤ A1 ^ 4 := by nlinarith only [sq_nonneg (A1 ^ 2)]
    have hAB : 0 ≤ A1 ^ 2 * B1 ^ 2 := mul_nonneg (sq_nonneg A1) (sq_nonneg B1)
    linarith only [hQ1_def, hB4, hA4, hAB]
  have hmul1 : u1 ^ 2 = B1 * Q1 := by
    rw [hQ1_def] at hQ5_eq
    have h1 : 16 * u1 ^ 2 = 16 * (B1 * Q1) := by linear_combination hQ5_eq
    linarith only [h1]
  have hcop_BQ : IsCoprime B1 Q1 := by
    have h1 := coprime_of_mul_quartic hcop1
    rw [hQ1_def] at h1
    exact h1.of_mul_right_right
  have h5nQ1 : ¬ (5 : ℤ) ∣ Q1 := by
    intro h5Q1
    have h5q : (5 : ℤ) ∣ A1 ^ 4 + 10 * A1 ^ 2 * B1 ^ 2 + 5 * B1 ^ 4 := by
      rw [hQ1_def]; exact dvd_mul_of_dvd_right h5Q1 16
    have h5A14 : (5 : ℤ) ∣ A1 ^ 4 := by
      have hrest : (5 : ℤ) ∣ 10 * A1 ^ 2 * B1 ^ 2 + 5 * B1 ^ 4 :=
        ⟨2 * A1 ^ 2 * B1 ^ 2 + B1 ^ 4, by ring⟩
      have h1 := dvd_sub h5q hrest
      simpa [add_sub_cancel_right] using h1
    have hp5 : Prime (5 : ℤ) := Int.prime_iff_natAbs_prime.mpr (by decide)
    exact h5nA1 (hp5.dvd_of_dvd_pow h5A14)
  have hnat_mul1 : B1.natAbs * Q1.natAbs = 2 ^ 0 * 5 ^ 6 * (c0 ^ 2) ^ 5 := by
    have h1 := congrArg Int.natAbs hmul1
    simp only [Int.natAbs_mul, Int.natAbs_pow] at h1
    rw [← h1, hu1_form]
    ring
  have hcop_nat1 : B1.natAbs.Coprime Q1.natAbs := by
    rw [Nat.coprime_iff_gcd_eq_one]
    exact Int.isCoprime_iff_gcd_eq_one.mp hcop_BQ
  have hQ1_n2 : ¬ 2 ∣ Q1.natAbs := by
    intro h2
    have h2Z : (2 : ℤ) ∣ Q1 := int_dvd_of_natAbs_dvd h2
    obtain ⟨k, hk⟩ := h2Z
    dsimp only [Q1] at hk; omega
  obtain ⟨m1, w1n, hB1_form0, hQ1_form⟩ := nat_pow5_factor_split hcop_nat1 hQ1_n2
    (fun h5 => h5nQ1 (int_dvd_of_natAbs_dvd h5)) hnat_mul1
  have hB1_form : B1.natAbs = 5 ^ 6 * m1 ^ 5 := by simpa [pow_zero, one_mul] using hB1_form0
  have hQ1_eq_w1 : Q1 = (w1n : ℤ) ^ 5 := by
    have h1 : (Q1.natAbs : ℤ) = Q1 := Int.natAbs_of_nonneg (le_of_lt hQ1_pos)
    rw [← h1, hQ1_form]; push_cast; rfl
  exact no_sol_odd B1.natAbs A1 B1 (w1n : ℤ) m1 6 rfl hB1_ne hcop1 hA1_odd hB1_odd
    (by decide) hB1_form (by rw [hQ1_def, hQ1_eq_w1])

-- Section 7: Case I (mod 25) and Main Theorem BealConjecture.flt5

private theorem zmod25_pow5_mem :
    ∀ x : ZMod 25, 5 * x = 0 ∨ x ^ 5 ∈ ([1, 7, 18, 24] : List (ZMod 25)) := by decide

private theorem zmod25_pow5_no_sum :
    ∀ u ∈ ([1, 7, 18, 24] : List (ZMod 25)), ∀ v ∈ ([1, 7, 18, 24] : List (ZMod 25)),
      -(u + v) ∉ ([1, 7, 18, 24] : List (ZMod 25)) := by decide

private theorem zmod25_not_mult5 {a : ℤ} (hna : ¬ (5 : ℤ) ∣ a) :
    (a : ZMod 25) ^ 5 ∈ ([1, 7, 18, 24] : List (ZMod 25)) := by
  rcases zmod25_pow5_mem (a : ZMod 25) with h5 | hmem
  · exfalso
    have hcast : ((5 * a : ℤ) : ZMod 25) = 0 := by push_cast; exact h5
    have h25 : (25 : ℤ) ∣ 5 * a := (ZMod.intCast_zmod_eq_zero_iff_dvd (5 * a) 25).mp hcast
    obtain ⟨k, hk⟩ := h25
    exact hna ⟨k, by linarith only [hk]⟩
  · exact hmem

private theorem case1 {x y z : ℤ}
    (hnx : ¬ (5 : ℤ) ∣ x) (hny : ¬ (5 : ℤ) ∣ y) (hnz : ¬ (5 : ℤ) ∣ z)
    (heq : x ^ 5 + y ^ 5 + z ^ 5 = 0) : False := by
  have hx := zmod25_not_mult5 hnx
  have hy := zmod25_not_mult5 hny
  have hz := zmod25_not_mult5 hnz
  have hmod : -((x : ZMod 25) ^ 5 + (y : ZMod 25) ^ 5) = (z : ZMod 25) ^ 5 := by
    have h := congrArg (fun n : ℤ => (n : ZMod 25)) heq
    push_cast at h
    exact eq_of_sub_eq_zero (by linear_combination -h)
  exact zmod25_pow5_no_sum _ hx _ hy (by rw [hmod]; exact hz)

private theorem pairwise_coprime_pow5 {x y z : ℤ} (hxy : IsCoprime x y)
    (heq : x ^ 5 + y ^ 5 + z ^ 5 = 0) : IsCoprime y z ∧ IsCoprime z x := by
  have haux : ∀ a b c : ℤ, IsCoprime a b → a ^ 5 + b ^ 5 + c ^ 5 = 0 → IsCoprime b c := by
    intro a b c hab hsum
    rw [Int.isCoprime_iff_gcd_eq_one]
    by_contra h
    obtain ⟨l, hl, hldvd⟩ := Nat.exists_prime_and_dvd h
    have hlb : (l : ℤ) ∣ b := dvd_trans (Int.ofNat_dvd.mpr hldvd) (Int.gcd_dvd_left _ _)
    have hlc : (l : ℤ) ∣ c := dvd_trans (Int.ofNat_dvd.mpr hldvd) (Int.gcd_dvd_right _ _)
    have hla5 : (l : ℤ) ∣ a ^ 5 := by
      have h1 : a ^ 5 = -(b ^ 5 + c ^ 5) := by linarith only [hsum]
      rw [h1]
      exact dvd_neg.mpr (dvd_add (dvd_pow hlb (by decide : 5 ≠ 0))
        (dvd_pow hlc (by decide : 5 ≠ 0)))
    have hl_int : Prime (l : ℤ) := Int.prime_iff_natAbs_prime.mpr (by simpa using hl)
    have hla : (l : ℤ) ∣ a := hl_int.dvd_of_dvd_pow hla5
    have hgcd1 : Int.gcd a b = 1 := Int.isCoprime_iff_gcd_eq_one.mp hab
    have hlg : l ∣ Int.gcd a b := Int.dvd_gcd hla hlb
    rw [hgcd1] at hlg; exact hl.ne_one (Nat.eq_one_of_dvd_one hlg)
  exact ⟨haux x y z hxy heq, (haux y x z hxy.symm (by linarith only [heq])).symm⟩

private theorem case2_dispatch {x y z : ℤ} (hx : x ≠ 0) (hy : y ≠ 0) (hz : z ≠ 0)
    (hxy : IsCoprime x y) (hyz : IsCoprime y z) (hzx : IsCoprime z x)
    (h5z : (5 : ℤ) ∣ z) (heq : x ^ 5 + y ^ 5 + z ^ 5 = 0) : False := by
  rcases int_two_dvd_or_odd z with ⟨k, rfl⟩ | hz_odd
  · exact case2a hx hy hz hxy hyz hzx h5z ⟨k, rfl⟩ heq
  · exact case2b hx hy hz hxy h5z hz_odd heq

private theorem flt5_int {x y z : ℤ} (hx : x ≠ 0) (hy : y ≠ 0) (hz : z ≠ 0)
    (hxy : IsCoprime x y) (heq : x ^ 5 + y ^ 5 + z ^ 5 = 0) : False := by
  obtain ⟨hyz, hzx⟩ := pairwise_coprime_pow5 hxy heq
  by_cases h5z : (5 : ℤ) ∣ z
  · exact case2_dispatch hx hy hz hxy hyz hzx h5z heq
  by_cases h5x : (5 : ℤ) ∣ x
  · exact case2_dispatch hy hz hx hyz hzx hxy h5x (by linarith only [heq])
  by_cases h5y : (5 : ℤ) ∣ y
  · exact case2_dispatch hz hx hy hzx hxy hyz h5y (by linarith only [heq])
  exact case1 h5x h5y h5z heq

private theorem flt5_theorem : FermatLastTheoremFor 5 := by
  intro a b c ha hb hc heq
  set d := Nat.gcd a b
  have hd_pos : 0 < d := Nat.gcd_pos_of_pos_left b (Nat.pos_of_ne_zero ha)
  have hda : d ∣ a := Nat.gcd_dvd_left a b
  have hdb : d ∣ b := Nat.gcd_dvd_right a b
  have hdc5 : d ^ 5 ∣ c ^ 5 := by
    rw [← heq]
    exact dvd_add (pow_dvd_pow_of_dvd hda 5) (pow_dvd_pow_of_dvd hdb 5)
  have hdc : d ∣ c := (Nat.pow_dvd_pow_iff (by decide : 5 ≠ 0)).mp hdc5
  obtain ⟨a', ha'⟩ := hda
  obtain ⟨b', hb'⟩ := hdb
  obtain ⟨c', hc'⟩ := hdc
  have ha'_ne : a' ≠ 0 := by intro h0; exact ha (by rw [ha', h0, mul_zero])
  have hb'_ne : b' ≠ 0 := by intro h0; exact hb (by rw [hb', h0, mul_zero])
  have hc'_ne : c' ≠ 0 := by intro h0; exact hc (by rw [hc', h0, mul_zero])
  have heq' : a' ^ 5 + b' ^ 5 = c' ^ 5 := by
    have hd5_pos : 0 < d ^ 5 := pow_pos hd_pos 5
    have hmul : d ^ 5 * (a' ^ 5 + b' ^ 5) = d ^ 5 * c' ^ 5 := by
      calc
        d ^ 5 * (a' ^ 5 + b' ^ 5) = (d * a') ^ 5 + (d * b') ^ 5 := by
          rw [mul_pow, mul_pow, mul_add]
        _ = a ^ 5 + b ^ 5 := by rw [← ha', ← hb']
        _ = c ^ 5 := heq
        _ = (d * c') ^ 5 := by rw [hc']
        _ = d ^ 5 * c' ^ 5 := by rw [mul_pow]
    exact Nat.eq_of_mul_eq_mul_left hd5_pos hmul
  have hcop_nat : a'.Coprime b' := by
    have h1 : d * Nat.gcd a' b' = d := by
      calc
        d * Nat.gcd a' b' = Nat.gcd (d * a') (d * b') := (Nat.gcd_mul_left d a' b').symm
        _ = Nat.gcd a b := by rw [← ha', ← hb']
        _ = d := rfl
    have h2 : Nat.gcd a' b' = 1 := by
      have : d * Nat.gcd a' b' = d * 1 := by simpa using h1
      exact Nat.eq_of_mul_eq_mul_left hd_pos this
    exact Nat.coprime_iff_gcd_eq_one.mpr h2
  have hcopZ : IsCoprime (a' : ℤ) (b' : ℤ) := by
    rw [Int.isCoprime_iff_gcd_eq_one]
    exact hcop_nat.gcd_eq_one
  have heqZ : (a' : ℤ) ^ 5 + (b' : ℤ) ^ 5 + (-(c' : ℤ)) ^ 5 = 0 := by
    have h1 : (a' : ℤ) ^ 5 + (b' : ℤ) ^ 5 = (c' : ℤ) ^ 5 := by exact_mod_cast heq'
    have h2 : (-(c' : ℤ)) ^ 5 = -(c' : ℤ) ^ 5 := by ring
    linarith only [h1, h2]
  exact flt5_int (by exact_mod_cast ha'_ne) (by exact_mod_cast hb'_ne)
    (by intro h0; exact hc'_ne (by omega)) hcopZ heqZ
end

/-- If the proper divisors are all at most five, at least one of the
classical Fermat exponents divides d. -/
private theorem small_factor (d : ℕ) (hd : 5 < d) (hc : ¬ d.Prime)
    (hm : ∀ e, e ∣ d → e < d → e ≤ 5) : 3 ∣ d ∨ 4 ∣ d ∨ 5 ∣ d := by
  obtain ⟨x, y, hx, hy, he⟩ := (Nat.not_prime_iff_exists_mul_eq (by omega : 2 ≤ d)).mp hc
  have hxd : x ∣ d := ⟨y, he.symm⟩
  have hyd : y ∣ d := ⟨x, by rw [mul_comm, he]⟩
  have hpick (z : ℕ) (hz : z ∣ d) (hl : z < d) (hg : 2 < z) :
      3 ∣ d ∨ 4 ∣ d ∨ 5 ∣ d := by
    have := hm z hz hl
    interval_cases z <;> tauto
  by_cases h : 2 < x
  · exact hpick x hxd hx h
  · exact hpick y hyd hy (by nlinarith)

private theorem two_terms (d : ℕ) (hd : 5 < d) (hc : ¬ d.Prime)
    (hm : ∀ e, e ∣ d → e < d → e ≤ 5) : FermatLastTheoremFor d := by
  rcases small_factor d hd hc hm with h | h | h
  · exact FermatLastTheoremFor.mono h fermatLastTheoremThree
  · exact FermatLastTheoremFor.mono h fermatLastTheoremFour
  · exact FermatLastTheoremFor.mono h flt5_theorem

open Finset

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/3a940323db2da627117089ffd0895be86517d379/reductions/EulerSumOfPowers.eulers_sum_of_powers_conjecture.R1.H3.R2.lean#L59-L113 (via LTS Wiki)
private theorem count_residue {n k m : ℕ} (a : Fin n → ℕ) (P : ℕ → Prop)
    [DecidablePred P] (hm : 1 < m) (cases : ∀ x, x^k % m = if P x then 1 else 0) :
    (∑ i, (a i)^k) % m = (univ.filter (fun i : Fin n => P (a i))).card % m := by
  have generic (s : Finset (Fin n)) :
      (∑ i ∈ s, (a i)^k) % m = (s.filter (fun i => P (a i))).card % m := by
    classical
    induction s using Finset.induction_on with
    | empty => simp
    | insert i s hi ih =>
      rw [sum_insert hi, filter_insert]
      have hd := cases (a i)
      split_ifs with h
      · rw [if_pos h] at hd
        rw [card_insert_of_notMem (by simp [hi]), Nat.add_mod, hd, ih, add_comm]
        simpa only [Nat.mod_eq_of_lt hm] using
          (Nat.add_mod (s.filter (fun i => P (a i))).card 1 m).symm
      · rw [if_neg h] at hd
        rw [Nat.add_mod, hd, zero_add, ih, Nat.mod_mod]
  exact generic univ

private theorem has_nonmultiple {n q : ℕ} (hq : 1 < q) (a : Fin n → ℕ)
    (hg : (univ : Finset (Fin n)).gcd a = 1) : ∃ i, ¬ q ∣ a i := by
  by_contra! hf
  have hd : q ∣ (univ : Finset (Fin n)).gcd a :=
    dvd_gcd_iff.mpr (fun i _ => hf i)
  rw [hg] at hd
  exact (not_le_of_gt hq) (Nat.le_of_dvd (by decide) hd)

private theorem unique_residue {n k b m : ℕ} (a : Fin n → ℕ) (P : ℕ → Prop)
    [DecidablePred P] (hm : n < m) (hm1 : 1 < m)
    (hpos : ∃ i, P (a i)) (hpow : ∀ x, x^k % m = if P x then 1 else 0)
    (hsum : ∑ i, (a i)^k = b^k) :
    P b ∧ ∃! i : Fin n, P (a i) := by
  let s := univ.filter (fun i : Fin n => P (a i))
  have hs : s.card < m := (card_filter_le _ _).trans_lt (by simpa)
  have hs0 : 0 < s.card := card_pos.mpr (by
    obtain ⟨i,hip⟩ := hpos
    exact ⟨i,mem_filter.mpr ⟨mem_univ _,hip⟩⟩)
  have heq := count_residue a P hm1 hpow
  rw [hsum,hpow b] at heq
  change (if P b then 1 else 0) = s.card % m at heq
  rw [Nat.mod_eq_of_lt hs] at heq
  by_cases hb : P b
  · refine ⟨hb, ?_⟩
    rw [if_pos hb] at heq
    obtain ⟨i,hi⟩ := card_eq_one.mp heq.symm
    have himem : i ∈ s := by rw [hi]; simp
    refine ⟨i, (mem_filter.mp himem).2, ?_⟩
    intro j hj
    have hjmem : j ∈ s := mem_filter.mpr ⟨mem_univ _,hj⟩
    rw [hi] at hjmem
    exact mem_singleton.mp hjmem
  · rw [if_neg hb] at heq
    omega

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/3a940323db2da627117089ffd0895be86517d379/reductions/EulerSumOfPowers.eulers_sum_of_powers_conjecture.R1.H3.R2.lean#L136-L177 (via LTS Wiki)
/-- If all other bases are even, the distinguished odd base is congruent
to the right hand base or its negative modulo `2^(k-v2(k))`. -/
theorem matched_odd {n k b : ℕ} (a : Fin n → ℕ) (i : Fin n)
    (hk : 0 < k) (hke : Even k) (hi : a i < b)
    (hb : Odd b) (ha : Odd (a i)) (hrest : ∀ j, j ≠ i → Even (a j))
    (hsum : ∑ j, (a j)^k = b^k) :
    2^(k-padicValNat 2 k) ∣ b+a i ∨ 2^(k-padicValNat 2 k) ∣ b-a i := by
  have hbalance : (∑ j ∈ univ.erase i, (a j)^k) + (a i)^k = b^k := by
    rw [sum_erase_add _ _ (mem_univ i),hsum]
  have hd : 2^k ∣ b^k-(a i)^k := by
    have hdiv : 2^k ∣ ∑ j ∈ univ.erase i, (a j)^k := by
      exact dvd_sum (fun j hj => pow_dvd_pow_of_dvd (hrest j (mem_erase.mp hj).1).two_dvd k)
    have heq : b^k-(a i)^k = ∑ j ∈ univ.erase i, (a j)^k := by omega
    exact heq ▸ hdiv
  have hdiff : b^k-(a i)^k ≠ 0 := by
    have hh := Nat.pow_lt_pow_left hi hk.ne'
    omega
  have hplus : b+a i ≠ 0 := by omega
  have hminus : b-a i ≠ 0 := by omega
  have hob := Nat.odd_iff.mp hb
  have hoa := Nat.odd_iff.mp ha
  have hp2 : 2 ∣ b+a i := by omega
  have hm2 : 2 ∣ b-a i := by omega
  have hnot2 : ¬ 2 ∣ b := by omega
  have hmultiplicity := padicValNat.pow_two_sub_pow hi hm2 hnot2 hk.ne' hke
  have hlarge := (padicValNat_dvd_iff_le hdiff).mp hd
  have hfour : ¬ 4 ∣ b+a i ∨ ¬ 4 ∣ b-a i := by omega
  have one_of {x : ℕ} (hx : x ≠ 0) (h₂ : 2 ∣ x) (h₄ : ¬ 4 ∣ x) :
      padicValNat 2 x = 1 := by
    have hl := (padicValNat_dvd_iff_le hx).mp (show 2^1 ∣ x from h₂)
    have hu : ¬ 2 ≤ padicValNat 2 x := fun h => h₄ ((padicValNat_dvd_iff_le hx).mpr h)
    omega
  rcases hfour with h | h
  · have h1 := one_of hplus hp2 h
    right
    apply (padicValNat_dvd_iff_le hminus).mpr
    omega
  · have h1 := one_of hminus hm2 h
    left
    apply (padicValNat_dvd_iff_le hplus).mpr
    omega

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/3a940323db2da627117089ffd0895be86517d379/reductions/EulerSumOfPowers.eulers_sum_of_powers_conjecture.R1.H3.R2.lean#L192-L231 (via LTS Wiki)
/-- Each of the moduli 8, 9, and 7 detects the corresponding unit sixth powers. -/
theorem sixth_detection {q : ℕ} (hq : q = 2 ∨ q = 3 ∨ q = 7) (x : ℕ) :
    x^6 % (if q = 2 then 8 else if q = 3 then 9 else 7) = if q ∣ x then 0 else 1 := by
  rcases hq with rfl | rfl | rfl
  · have h : ∀ z : Fin 8, z.val^6 % 8 = if 2 ∣ z.val then 0 else 1 := by decide +kernel
    have hrel : (2 ∣ x%8) = (2 ∣ x) := propext (by omega)
    simpa [hrel, ← Nat.pow_mod] using h (⟨x%8, Nat.mod_lt _ (by decide)⟩)
  · have h : ∀ z : Fin 9, z.val^6 % 9 = if 3 ∣ z.val then 0 else 1 := by decide +kernel
    have hrel : (3 ∣ x%9) = (3 ∣ x) := propext (by omega)
    simpa [hrel, ← Nat.pow_mod] using h (⟨x%9, Nat.mod_lt _ (by decide)⟩)
  · have h : ∀ z : Fin 7, z.val^6 % 7 = if 7 ∣ z.val then 0 else 1 := by decide +kernel
    have hrel : (7 ∣ x%7) = (7 ∣ x) := propext (by omega)
    simpa [hrel, ← Nat.pow_mod] using h (⟨x%7, Nat.mod_lt _ (by decide)⟩)

/-- In a primitive sum of fewer than six sixth powers, the right-hand base
and exactly one left-hand base are nonmultiples of each of 2, 3 and 7. -/
theorem sixth_unique {n b q : ℕ} (a : Fin n → ℕ) (hn : n < 6)
    (hq : q = 2 ∨ q = 3 ∨ q = 7) (hg : (univ : Finset (Fin n)).gcd a = 1)
    (hsum : ∑ i, (a i)^6 = b^6) : ¬ q ∣ b ∧ ∃! i, ¬ q ∣ a i := by
  let m := if q = 2 then 8 else if q = 3 then 9 else 7
  have hm : 7 ≤ m := by dsimp [m]; split_ifs <;> omega
  have hqp : 1 < q := by omega
  refine unique_residue a (fun x => ¬ q ∣ x) (by omega : n < m) (by omega)
    (has_nonmultiple hqp a hg) ?_ hsum
  intro x
  have h := sixth_detection hq x
  change x^6 % m = _ at h ⊢
  by_cases hd : q ∣ x <;> simp_all

/-- The unique nonmultiple must match the right-side power also modulo
the full sixth power of the prime. -/
theorem sixth_matches {n b q : ℕ} (a : Fin n → ℕ) (i : Fin n)
    (hothers : ∀ j, j ≠ i → q ∣ a j) (hsum : ∑ j, (a j)^6 = b^6) :
    q^6 ∣ b^6-(a i)^6 := by
  have hbalance : (∑ j ∈ univ.erase i, (a j)^6) + (a i)^6 = b^6 := by
    rw [sum_erase_add _ _ (mem_univ i), hsum]
  have heq : b^6-(a i)^6 = ∑ j ∈ univ.erase i, (a j)^6 := by omega
  rw [heq]
  exact dvd_sum (fun j hj => pow_dvd_pow_of_dvd (hothers j (mem_erase.mp hj).1) 6)

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/3a940323db2da627117089ffd0895be86517d379/reductions/EulerSumOfPowers.eulers_sum_of_powers_conjecture.R1.H3.R2.lean#L238-L296 (via LTS Wiki)
/-- Primitive normalization from the merged reduction by galkatz373. -/
private theorem primitive_form {n k b : ℕ} (hn : 2 < n) (hk : 5 < k)
    (a : Fin n → ℕ) (ha : ∀ i, a i > 0) (hsum : ∑ i, (a i)^k = b^k) :
    ∃ (b' : ℕ) (a' : Fin n → ℕ), (∀ i, 0 < a' i) ∧ (∀ i, a' i < b') ∧
      univ.gcd a' = 1 ∧ ∑ i, (a' i)^k = b'^k := by
  set g := (Finset.univ : Finset (Fin n)).gcd a
  have hga : ∀ i : Fin n, g ∣ a i := fun i => Finset.gcd_dvd (Finset.mem_univ i)
  have hg_pos : 0 < g := by
    have hi0 : (⟨0, by omega⟩ : Fin n) ∈ Finset.univ := Finset.mem_univ _
    have hne : g ≠ 0 := fun h0 => by
      have := hga ⟨0, by omega⟩
      rw [h0, zero_dvd_iff] at this
      have := ha ⟨0, by omega⟩
      omega
    omega
  have hgb : g ∣ b := by
    apply (Nat.pow_dvd_pow_iff (by omega : k ≠ 0)).mp
    rw [← hsum]
    exact Finset.dvd_sum (fun i _ => pow_dvd_pow_of_dvd (hga i) k)
  let a' : Fin n → ℕ := fun i => a i / g
  set b' := b / g
  have ha' : ∀ i : Fin n, 0 < a' i := fun i =>
    Nat.div_pos (Nat.le_of_dvd (ha i) (hga i)) hg_pos
  have hsum' : ∑ i : Fin n, (a' i) ^ k = b' ^ k := by
    apply Nat.eq_of_mul_eq_mul_left (pow_pos hg_pos k)
    rw [Finset.mul_sum, ← mul_pow, Nat.mul_div_cancel' hgb, ← hsum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← mul_pow, Nat.mul_div_cancel' (hga i)]
  have hgcd' : (Finset.univ : Finset (Fin n)).gcd a' = 1 := by
    set d := (Finset.univ : Finset (Fin n)).gcd a'
    have hdg : ∀ i ∈ (Finset.univ : Finset (Fin n)), g * d ∣ a i := by
      intro i hi
      have h1 : d ∣ a i / g := Finset.gcd_dvd hi
      have h2 := Nat.mul_dvd_mul_left g h1
      rwa [Nat.mul_div_cancel' (hga i)] at h2
    have hmul_dvd : g * d ∣ g := (Finset.dvd_gcd_iff).mpr hdg
    have hd_dvd_one : d ∣ 1 := by
      have : g * d ∣ g * 1 := by simpa using hmul_dvd
      exact (mul_dvd_mul_iff_left hg_pos.ne').mp this
    exact Nat.dvd_one.mp hd_dvd_one
  have hlt_b' : ∀ i : Fin n, a' i < b' := by
    intro i
    have hpow_lt : (a' i) ^ k < b' ^ k := by
      rw [← hsum']
      have hj : ∃ j : Fin n, j ≠ i := by
        by_cases hi0 : i.val = 0
        · exact ⟨⟨1, by omega⟩, fun h => by have hv := congrArg Fin.val h; dsimp at hv; omega⟩
        · exact ⟨⟨0, by omega⟩, fun h => by have hv := congrArg Fin.val h; dsimp at hv; omega⟩
      obtain ⟨j, hji⟩ := hj
      have h2le : (a' i) ^ k + (a' j) ^ k ≤ ∑ x : Fin n, (a' x) ^ k := by
        have hsub : ({i, j} : Finset (Fin n)) ⊆ Finset.univ := Finset.subset_univ _
        have hs := Finset.sum_le_sum_of_subset (f := fun x => (a' x) ^ k) hsub
        rw [Finset.sum_pair hji.symm] at hs
        exact hs
      have hposj : 0 < (a' j) ^ k := pow_pos (ha' j) k
      omega
    exact (Nat.pow_lt_pow_iff_left (by omega : k ≠ 0)).mp hpow_lt
  exact ⟨b',a',ha',hlt_b',hgcd',hsum'⟩

/-- Lift a choice of sixth root from an odd prime to the available
precision. The prime 3 costs one digit since it divides 6. -/
private theorem lift_six {p t x b c : ℕ} [Fact p.Prime] (hp : Odd p)
    (ht : t + padicValNat p 6 ≤ 6) (hx : x < b) (hu : ¬ p ∣ x)
    (he : p^6 ∣ b^6 - x^6) (hc : 0 < c) (hr : c^6 ≡ 1 [MOD p^6])
    (hm : x ≡ c*b [MOD p]) : x ≡ c*b [MOD p^t] := by
  have hlt : x < c*b := hx.trans_le (Nat.le_mul_of_pos_left b hc)
  have hcbu : ¬ p ∣ c*b := fun h => hu ((hm.dvd_iff (dvd_refl p)).mpr h)
  have hm6 : x^6 ≡ (c*b)^6 [MOD p^6] := by
    rw [mul_pow]
    have h := hr.mul_right (b^6)
    rw [one_mul] at h
    exact ((Nat.modEq_iff_dvd' (Nat.pow_le_pow_left hx.le 6)).mpr he).trans h.symm
  have hs := Nat.pow_lt_pow_left hlt (by decide : 6 ≠ 0)
  have hv := (padicValNat_dvd_iff_le (Nat.sub_ne_zero_of_lt hs)).mp
    ((Nat.modEq_iff_dvd' hs.le).mp hm6)
  rw [padicValNat.pow_sub_pow hp hlt ((Nat.modEq_iff_dvd' hlt.le).mp hm)
    hcbu (by decide : 6 ≠ 0)] at hv
  exact (Nat.modEq_iff_dvd' hlt.le).mpr
    ((padicValNat_dvd_iff_le (Nat.sub_ne_zero_of_lt hlt)).mpr (by omega))

private theorem roots_seven {x b : ℕ} (hx : x < b) (hu : ¬ 7 ∣ x) (hb : ¬ 7 ∣ b)
    (he : 7^6 ∣ b^6 - x^6) :
    ∃ c ∈ [1,34967,34968,82681,82682,117648], x ≡ c*b [MOD 117649] := by
  have : Fact (Nat.Prime 7) := ⟨by decide⟩
  have hv : 6 + padicValNat 7 6 ≤ 6 := by
    have hu : ¬ 1 ≤ padicValNat 7 6 := mt (padicValNat_dvd_iff_le (by decide : 6 ≠ 0)).mpr (by decide)
    omega
  have table : ∀ i j : Fin 7, i.val ≠ 0 → j.val ≠ 0 →
      ∃ c ∈ [1,34967,34968,82681,82682,117648],
        0 < c ∧ c^6 ≡ 1 [MOD 7^6] ∧ i.val ≡ c*j.val [MOD 7] := by decide +kernel
  obtain ⟨c, hc, hp, hr, hm⟩ := table ⟨x%7, Nat.mod_lt _ (by decide)⟩
    ⟨b%7, Nat.mod_lt _ (by decide)⟩ (by simpa using mt Nat.dvd_of_mod_eq_zero hu)
    (by simpa using mt Nat.dvd_of_mod_eq_zero hb)
  refine ⟨c, hc, lift_six (p := 7) (t := 6) (by decide) hv hx hu he hp hr ?_⟩
  exact (Nat.mod_modEq x 7).symm.trans (hm.trans ((Nat.mod_modEq b 7).mul_left c))

private theorem roots_three {x b : ℕ} (hx : x < b) (hu : ¬ 3 ∣ x) (hb : ¬ 3 ∣ b)
    (he : 3^6 ∣ b^6 - x^6) : 243 ∣ b+x ∨ 243 ∣ b-x := by
  have hv : 5 + padicValNat 3 6 ≤ 6 := by
    have hu : ¬ 2 ≤ padicValNat 3 6 := mt (padicValNat_dvd_iff_le (by decide : 6 ≠ 0)).mpr (by decide)
    omega
  have h : x % 3 = b % 3 ∨ x % 3 = (728*b) % 3 := by omega
  rcases h with h | h
  · have hm : x ≡ 1*b [MOD 3] := by rw [one_mul]; exact h
    have H := lift_six (p := 3) (t := 5) (c := 1) (by decide) hv
      hx hu he (by decide) (by decide) hm
    rw [one_mul] at H
    exact Or.inr ((Nat.modEq_iff_dvd' hx.le).mp H)
  · have H : x % 243 = (728*b) % 243 :=
      lift_six (p := 3) (t := 5) (c := 728) (by decide) hv
        hx hu he (by decide) (by decide) h
    left
    omega

private theorem unit_info {n b q : ℕ} (a : Fin n → ℕ) (hn : n < 6)
    (hq : q = 2 ∨ q = 3 ∨ q = 7) (hg : univ.gcd a = 1)
    (hs : ∑ i, (a i)^6 = b^6) :
    ¬ q ∣ b ∧ ∃ i, ¬ q ∣ a i ∧ q^6 ∣ b^6 - (a i)^6 ∧ ∀ j, j ≠ i → q ∣ a j := by
  obtain ⟨hb, i, hi, hu⟩ := sixth_unique a hn hq hg hs
  have hr : ∀ j, j ≠ i → q ∣ a j :=
    fun j hj => Classical.byContradiction fun h => hj (hu j h)
  exact ⟨hb, i, hi, sixth_matches a i hr hs, hr⟩

/- For b below 4475, first enumerate the six allowed progressions for x.
The normalized remainder modulo 7 either counts between one and four
units or forces all remaining bases to be divisible by 49.
Next enumerate y in multiples of 7 and z in multiples of 21. -/
set_option synthInstance.maxSize 4096 in
set_option synthInstance.maxHeartbeats 800000 in
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 4096 in
private theorem sieve :
    ∀ i j : Fin 67, let b := i.val * 67 + j.val
    b < 4475 → ¬ 2 ∣ b → ¬ 3 ∣ b → ¬ 7 ∣ b →
    ∀ c ∈ [1,34967,34968,82681,82682,117648], let x := c*b%117649
      x < b → (2 ∣ x ∨ 32 ∣ b+x ∨ 32 ∣ b-x) →
      (3 ∣ x ∨ 243 ∣ b+x ∨ 243 ∣ b-x) →
      let t := (b^6-x^6)/7^6
      t%7 ≤ 4 → (t%7 = 0 → 7^6 ∣ t) →
      3 ∣ x ∧ ∀ l : Fin 640, let y := 7*l.val
        y < b → (243 ∣ b+y ∨ 243 ∣ b-y) →
        (2 ∣ y ∨ 32 ∣ b+y ∨ 32 ∣ b-y) →
        2 ∣ x ∧ 2 ∣ y ∧ ∀ k : Fin 214, let z := 21*k.val
          z < b → (32 ∣ b+z ∨ 32 ∣ b-z) →
          x^6+y^6+z^6 ≤ b^6 →
          let w := (b^6-(x^6+y^6+z^6))/42^6
          w%7 ≤ 2 → w%8 ≤ 2 → w%9 ≤ 2 →
          ∀ u v : Fin 107, w ≠ u.val^6+v.val^6 := by
  decide +kernel

/-- Removing the term selected at 7 and dividing the others by 7
gives a fresh count modulo 7. A zero count forces a second division. -/
private theorem next_seven {n b : ℕ} (a : Fin n → ℕ) (hn : n < 6)
    (k : Fin n) (hr : ∀ l, l ≠ k → 7 ∣ a l) (hs : ∑ l, (a l)^6 = b^6) :
    let t := (b^6-(a k)^6)/7^6
    t%7 ≤ 4 ∧ (t%7 = 0 → 7^6 ∣ t) := by
  let s := univ.erase k
  let f := fun l => a l / 7
  have he : (b^6-(a k)^6)/7^6 = ∑ l ∈ s, (f l)^6 := by
    have hu : b^6-(a k)^6 = 7^6 * ∑ l ∈ s, (f l)^6 := by
      rw [← hs, ← sum_erase_add _ _ (mem_univ k), Nat.add_sub_cancel, mul_sum]
      refine sum_congr rfl fun l hl => ?_
      rw [← mul_pow, show 7 * f l = a l from Nat.mul_div_cancel' (hr l (mem_erase.mp hl).1)]
    rw [hu, Nat.mul_div_cancel_left _ (by decide : 0 < 7^6)]
  let v := s.filter (fun l => ¬ 7 ∣ f l)
  have hc : v.card ≤ 4 := by
    have hs4 : s.card ≤ 4 := by
      rw [show s = univ.erase k from rfl, card_erase_of_mem (mem_univ k), card_univ,
        Fintype.card_fin]
      omega
    exact (card_filter_le _ _).trans hs4
  have hres : (∑ l ∈ s, (f l)^6) ≡ ∑ l ∈ s, (if ¬ 7 ∣ f l then 1 else 0) [MOD 7] := by
    apply Nat.ModEq.sum
    intro l _
    have ht : (f l)^6 % 7 = if 7 ∣ f l then 0 else 1 :=
      sixth_detection (q := 7) (by decide) (f l)
    rw [Nat.ModEq, ht]
    split_ifs <;> rfl
  rw [← sum_filter, sum_const, smul_eq_mul, mul_one] at hres
  have hv : (∑ l ∈ s, (f l)^6) % 7 = v.card :=
    (show (∑ l ∈ s, (f l)^6) % 7 = v.card % 7 from hres).trans (Nat.mod_eq_of_lt (by omega))
  dsimp only
  rw [he, hv]
  refine ⟨hc, fun h => dvd_sum fun l hl => pow_dvd_pow_of_dvd ?_ _⟩
  by_contra hbad
  have hvp : 0 < v.card := card_pos.mpr ⟨l, mem_filter.mpr ⟨hl, hbad⟩⟩
  omega

/-- Pad a residual sum of at most two terms by zeroes. -/
private theorem pad_pair {n : ℕ} (s : Finset (Fin n)) (f : Fin n → ℕ)
    (hs : s.card ≤ 2) (hf : ∀ i, f i < 107) :
    ∃ u v : Fin 107, ∑ i ∈ s, (f i)^6 = u.val^6+v.val^6 := by
  have h : s.card = 0 ∨ s.card = 1 ∨ s.card = 2 := by omega
  rcases h with h | h | h
  · rw [card_eq_zero.mp h]
    exact ⟨0, 0, by simp⟩
  · obtain ⟨i, rfl⟩ := card_eq_one.mp h
    exact ⟨⟨f i, hf i⟩, 0, by simp⟩
  · obtain ⟨i, j, hij, rfl⟩ := card_eq_two.mp h
    exact ⟨⟨f i, hf i⟩, ⟨f j, hf j⟩, sum_pair hij⟩

private theorem remove_three {n b : ℕ} (a : Fin n → ℕ) (hn : n < 6)
    (hb : b < 4475) (ha : ∀ l, a l < b) (hs : ∑ l, (a l)^6 = b^6)
    (i j k : Fin n) (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k)
    (ri : ∀ l, l ≠ i → 2 ∣ a l) (rj : ∀ l, l ≠ j → 3 ∣ a l)
    (rk : ∀ l, l ≠ k → 7 ∣ a l) :
    (a k)^6+(a j)^6+(a i)^6 ≤ b^6 ∧
    ∃ u v : Fin 107, (b^6-((a k)^6+(a j)^6+(a i)^6))/42^6 = u.val^6+v.val^6 := by
  let s := ((univ.erase k).erase j).erase i
  have hj : j ∈ univ.erase k := mem_erase.mpr ⟨hjk, mem_univ _⟩
  have hi : i ∈ (univ.erase k).erase j := mem_erase.mpr ⟨hij, mem_erase.mpr ⟨hik, mem_univ _⟩⟩
  have hc : s.card ≤ 2 := by
    dsimp only [s]
    rw [card_erase_of_mem hi, card_erase_of_mem hj, card_erase_of_mem (mem_univ k),
      card_univ, Fintype.card_fin]
    omega
  have ht : b^6 = (∑ l ∈ s, (a l)^6) + (a i)^6 + (a j)^6 + (a k)^6 := by
    dsimp only [s]
    rw [sum_erase_add _ _ hi, sum_erase_add _ _ hj, sum_erase_add _ _ (mem_univ k), hs]
  have he : b^6-((a k)^6+(a j)^6+(a i)^6) = 42^6 * ∑ l ∈ s, (a l / 42)^6 := by
    rw [show b^6-((a k)^6+(a j)^6+(a i)^6) = ∑ l ∈ s, (a l)^6 by omega, mul_sum]
    refine sum_congr rfl fun l hl => ?_
    obtain ⟨hli, hl'⟩ := mem_erase.mp hl
    obtain ⟨hlj, hl''⟩ := mem_erase.mp hl'
    have h2 := ri l hli
    have h3 := rj l hlj
    have h7 := rk l (mem_erase.mp hl'').1
    have h42 : 42 ∣ a l := by omega
    rw [← mul_pow, Nat.mul_div_cancel' h42]
  refine ⟨by omega, ?_⟩
  rw [he, Nat.mul_div_cancel_left _ (by decide : 0 < 42^6)]
  exact pad_pair s (fun l => a l / 42) hc (fun l => by have := ha l; omega)

private theorem pair_mod (u v : ℕ) {m : ℕ} (hm : m = 7 ∨ m = 8 ∨ m = 9) :
    (u^6+v^6) % m ≤ 2 := by
  have H (x : ℕ) : x^6 % m ≤ 1 := by
    rcases hm with rfl | rfl | rfl
    · have h : x^6 % 7 = if 7 ∣ x then 0 else 1 := sixth_detection (q := 7) (by decide) x
      rw [h]; split <;> omega
    · have h : x^6 % 8 = if 2 ∣ x then 0 else 1 := sixth_detection (q := 2) (by decide) x
      rw [h]; split <;> omega
    · have h : x^6 % 9 = if 3 ∣ x then 0 else 1 := sixth_detection (q := 3) (by decide) x
      rw [h]; split <;> omega
  rw [Nat.add_mod]
  exact (Nat.mod_le _ _).trans (by have := H u; have := H v; omega)

private theorem sieve_bound {n b : ℕ} (a : Fin n → ℕ) (hn : n < 6)
    (ha : ∀ l, a l < b) (hs : ∑ l, (a l)^6 = b^6)
    (h2 : ¬ 2 ∣ b) (h3 : ¬ 3 ∣ b) (h7 : ¬ 7 ∣ b)
    (i j k : Fin n) (hi : ¬ 2 ∣ a i) (hj : ¬ 3 ∣ a j)
    (ri : ∀ l, l ≠ i → 2 ∣ a l) (rj : ∀ l, l ≠ j → 3 ∣ a l)
    (rk : ∀ l, l ≠ k → 7 ∣ a l)
    (ti : 32 ∣ b+a i ∨ 32 ∣ b-a i) (tj : 243 ∣ b+a j ∨ 243 ∣ b-a j)
    (tk : ∃ c ∈ [1,34967,34968,82681,82682,117648], a k ≡ c*b [MOD 117649]) :
    4475 ≤ b := by
  by_contra! h
  have htest (l : Fin n) : 2 ∣ a l ∨ 32 ∣ b+a l ∨ 32 ∣ b-a l := by
    by_cases e : l = i
    · exact Or.inr (e.symm ▸ ti)
    · exact Or.inl (ri l e)
  have ht3 : 3 ∣ a k ∨ 243 ∣ b+a k ∨ 243 ∣ b-a k := by
    by_cases e : k = j
    · exact Or.inr (e.symm ▸ tj)
    · exact Or.inl (rj k e)
  obtain ⟨c, hc, hcx⟩ := tk
  have he : c*b%117649 = a k :=
    (show a k % 117649 = c*b%117649 from hcx).symm.trans
      (Nat.mod_eq_of_lt (by have := ha k; omega))
  have H := sieve ⟨b/67, by omega⟩ ⟨b%67, by omega⟩
  dsimp only at H
  rw [show b/67*67+b%67 = b by omega] at H
  have Hx := H h h2 h3 h7 c hc
  rw [he] at Hx
  obtain ⟨hc7, hz7⟩ := next_seven a hn k rk hs
  obtain ⟨hx3, Htwo⟩ := Hx (ha k) (htest k) ht3 hc7 hz7
  have hjk : j ≠ k := fun e => hj (e.symm ▸ hx3)
  have hy := Htwo ⟨a j / 7, by have := ha j; omega⟩
  dsimp only at hy
  rw [Nat.mul_div_cancel' (rk j hjk)] at hy
  obtain ⟨hx2, hy2, Hthree⟩ := hy (ha j) tj (htest j)
  have hij : i ≠ j := fun e => hi (e.symm ▸ hy2)
  have hik : i ≠ k := fun e => hi (e.symm ▸ hx2)
  have hi21 : 21 ∣ a i := by have := rj i hij; have := rk i hik; omega
  have hz := Hthree ⟨a i / 21, by have := ha i; omega⟩
  dsimp only at hz
  rw [Nat.mul_div_cancel' hi21] at hz
  obtain ⟨hl, u, v, hw⟩ := remove_three a hn h ha hs i j k hij hik hjk ri rj rk
  have Hlast := hz (ha i) ti hl
  rw [hw] at Hlast
  exact Hlast (pair_mod _ _ (by decide)) (pair_mod _ _ (by decide))
    (pair_mod _ _ (by decide)) u v rfl

private theorem sixth_conditions {n b : ℕ} (a : Fin n → ℕ) (hn : n < 6)
    (ha : ∀ i, a i < b) (hg : univ.gcd a = 1) (hs : ∑ i, (a i)^6 = b^6) :
    4475 ≤ b ∧ ¬ 2 ∣ b ∧ ¬ 3 ∣ b ∧ ¬ 7 ∣ b ∧
    ∃ i j k : Fin n,
      (∀ l, l ≠ i → 2 ∣ a l) ∧ (32 ∣ b+a i ∨ 32 ∣ b-a i) ∧
      (∀ l, l ≠ j → 3 ∣ a l) ∧ (243 ∣ b+a j ∨ 243 ∣ b-a j) ∧
      (∀ l, l ≠ k → 7 ∣ a l) ∧
      ∃ c ∈ [1,34967,34968,82681,82682,117648], a k ≡ c*b [MOD 117649] := by
  obtain ⟨h2, i, hi, _, ri⟩ := unit_info a hn (Or.inl rfl : 2 = 2 ∨ 2 = 3 ∨ 2 = 7) hg hs
  obtain ⟨h3, j, hj, hj', rj⟩ := unit_info a hn (by decide : 3 = 2 ∨ 3 = 3 ∨ 3 = 7) hg hs
  obtain ⟨h7, k, hk, hk', rk⟩ := unit_info a hn (by decide : 7 = 2 ∨ 7 = 3 ∨ 7 = 7) hg hs
  have ti : 32 ∣ b+a i ∨ 32 ∣ b-a i := by
    have H := matched_odd a i (by decide : 0 < 6) (by decide) (ha i)
      (Nat.odd_iff.mpr (by omega)) (Nat.odd_iff.mpr (by omega))
      (fun l hl => even_iff_two_dvd.mpr (ri l hl)) hs
    have hv : padicValNat 2 6 = 1 := by
      have hl : 1 ≤ padicValNat 2 6 := (padicValNat_dvd_iff_le (by decide : 6 ≠ 0)).mp (by decide)
      have hu : ¬ 2 ≤ padicValNat 2 6 := mt (padicValNat_dvd_iff_le (by decide : 6 ≠ 0)).mpr (by decide)
      omega
    rw [hv] at H
    exact H
  have tj := roots_three (ha j) hj h3 hj'
  have tk := roots_seven (ha k) hk h7 hk'
  refine ⟨?_, h2, h3, h7, i, j, k, ri, ti, rj, tj, rk, tk⟩
  exact sieve_bound a hn ha hs h2 h3 h7 i j k hi hj ri rj rk ti tj tk

/-- For every admissible prime power, count all unit bases exactly modulo
that power. If the modulus exceeds the support, the one surviving base
also satisfies a congruence with the much larger modulus p^d. -/
private theorem unit_count {n d b : ℕ} (a : Fin n → ℕ)
    (hg : univ.gcd a = 1) (hs : ∑ i, (a i)^d = b^d)
    (p r : ℕ) (hp : p.Prime) (hr : 0 < r) (hrd : r ≤ d)
    (ht : (p^r).totient ∣ d) :
    (univ.filter (fun i => ¬ p ∣ a i)).card % (p^r) = (if p ∣ b then 0 else 1) ∧
    (n < p^r → ¬ p ∣ b ∧ ∃ i, ¬ p ∣ a i ∧ p^d ∣ b^d - (a i)^d ∧
      ∀ j, j ≠ i → p ∣ a j) := by
  have hm := Nat.one_lt_pow hr.ne' hp.one_lt
  have htst (x : ℕ) : x^d % p^r = if ¬ p ∣ x then 1 else 0 := by
    by_cases h : p ∣ x
    · rw [if_neg (not_not.mpr h)]
      exact Nat.mod_eq_zero_of_dvd ((pow_dvd_pow_of_dvd h r).trans (pow_dvd_pow x hrd))
    rw [if_pos h]
    have hc := (hp.coprime_iff_not_dvd.mpr h).symm.pow_right r
    obtain ⟨k, hk⟩ := ht
    have hu : x^d ≡ 1 [MOD p^r] := by
      rw [hk, pow_mul]
      simpa only [one_pow] using (Nat.ModEq.pow_totient hc).pow k
    exact (show x^d % p^r = 1 % p^r from hu).trans (Nat.mod_eq_of_lt hm)
  constructor
  · have H := count_residue a (fun x => ¬ p ∣ x) hm htst
    rw [hs, htst] at H
    simpa only [ite_not] using H.symm
  intro hn
  obtain ⟨hb, i, hi, hu⟩ := unique_residue a (fun x => ¬ p ∣ x) hn hm
    (has_nonmultiple hp.one_lt a hg) htst hs
  have hr' : ∀ j, j ≠ i → p ∣ a j :=
    fun j hj => Classical.byContradiction fun h => hj (hu j h)
  refine ⟨hb, i, hi, ?_, hr'⟩
  have he : b^d - (a i)^d = ∑ j ∈ univ.erase i, (a j)^d := by
    rw [← hs, ← sum_erase_add _ _ (mem_univ i), Nat.add_sub_cancel]
  rw [he]
  exact dvd_sum (fun j hj => pow_dvd_pow_of_dvd (hr' j (mem_erase.mp hj).1) d)

/-- Euler's theorem also gives a two-valued unit test when only twice
the exponent is divisible by the totient. -/
private theorem signed_unit {x p r d : ℕ} (hp : p.Prime) (ho : 2 < p)
    (ht : (p^r).totient ∣ d*2) (hx : ¬ p ∣ x) :
    p^r ∣ x^d+1 ∨ x^d ≡ 1 [MOD p^r] := by
  have hc := (hp.coprime_iff_not_dvd.mpr hx).symm.pow_right r
  have hsq : (x^d)^2 ≡ 1 [MOD p^r] := by
    obtain ⟨k, hk⟩ := ht
    rw [← pow_mul, hk, pow_mul]
    simpa only [one_pow] using (Nat.ModEq.pow_totient hc).pow k
  have hxp : 0 < x := Nat.pos_of_ne_zero (fun e => hx (by simp [e]))
  have hpos : 1 ≤ x^d := pow_pos hxp _
  have hl : 1 ≤ (x^d)^2 := Nat.one_le_pow 2 _ hpos
  have hprod := (Nat.modEq_iff_dvd' hl).mp hsq.symm
  rw [← one_pow 2 (M := ℕ), Nat.pow_two_sub_pow_two] at hprod
  by_cases h : p ∣ x^d+1
  · have hnot : ¬ p ∣ x^d-1 := by
      intro hh
      have hh' := Nat.dvd_sub h hh
      rw [show x^d+1-(x^d-1) = 2 by omega] at hh'
      exact (not_le_of_gt ho) (Nat.le_of_dvd (by decide) hh')
    exact Or.inl (((hp.coprime_iff_not_dvd.mpr hnot).pow_left r).dvd_of_dvd_mul_right hprod)
  · exact Or.inr ((Nat.modEq_iff_dvd' hpos).mpr
      (((hp.coprime_iff_not_dvd.mpr h).pow_left r).dvd_of_dvd_mul_left hprod)).symm

private theorem signed_residue {p r d : ℕ} (hp : p.Prime) (ho : 2 < p)
    (hr : r ≤ d) (hm : 2 < p^r) (ht : (p^r).totient ∣ d*2) (x : ℕ) :
    x^d + (if p^r ∣ x^d+1 then 1 else 0) ≡
      (if x^d % (p^r) = 1 then 1 else 0) [MOD p^r] := by
  by_cases hx : p ∣ x
  · have hz : p^r ∣ x^d := (pow_dvd_pow_of_dvd hx r).trans (pow_dvd_pow x hr)
    have hno : ¬ p^r ∣ x^d+1 := fun h =>
      (by have := Nat.dvd_one.mp ((Nat.dvd_add_right hz).mp h); omega)
    rw [if_neg hno, Nat.mod_eq_zero_of_dvd hz, if_neg (by decide : (0 : ℕ) ≠ 1), add_zero]
    exact Nat.modEq_zero_iff_dvd.mpr hz
  rcases signed_unit hp ho ht hx with hn | hp'
  · have hn' := Nat.mod_eq_zero_of_dvd hn
    rw [Nat.add_mod, Nat.mod_eq_of_lt (by omega : 1 < p^r)] at hn'
    have h1 : x^d % p^r ≠ 1 := by
      intro e
      rw [e, Nat.mod_eq_of_lt (by omega : 1+1 < p^r)] at hn'
      omega
    rw [if_pos hn, if_neg h1]
    exact Nat.modEq_zero_iff_dvd.mpr hn
  · have h1 : x^d % p^r = 1 :=
      (show x^d % p^r = 1 % p^r from hp').trans (Nat.mod_eq_of_lt (by omega))
    have hno : ¬ p^r ∣ x^d+1 := by
      intro hn
      have hh := Nat.mod_eq_zero_of_dvd hn
      rw [Nat.add_mod, h1, Nat.mod_eq_of_lt (by omega : 1 < p^r),
        Nat.mod_eq_of_lt (by omega : 1+1 < p^r)] at hh
      omega
    rw [if_neg hno, if_pos h1, add_zero]
    exact hp'

/-- The extra right-hand term accounts for the strict n+1 bound. -/
private theorem balance {n d b : ℕ} (a : Fin n → ℕ) (hs : ∑ i, (a i)^d = b^d)
    (p r : ℕ) (hp : p.Prime) (ho : 2 < p) (hr : r ≤ d)
    (hm : n+1 < p^r) (ht : (p^r).totient ∣ d*2) :
    (univ.filter (fun i => (a i)^d % (p^r) = 1)).card + (if p^r ∣ b^d+1 then 1 else 0) =
    (univ.filter (fun i => p^r ∣ (a i)^d+1)).card + (if b^d % (p^r) = 1 then 1 else 0) := by
  have h2 : 2 < p^r := by
    have hr0 : r ≠ 0 := by intro e; rw [e, pow_zero] at hm; omega
    exact ho.trans_le (Nat.le_self_pow hr0 _)
  let N := fun x : ℕ => if p^r ∣ x^d+1 then 1 else 0
  let P := fun x : ℕ => if x^d % (p^r) = 1 then 1 else 0
  have hh : (∑ i, ((a i)^d + N (a i))) ≡ ∑ i, P (a i) [MOD p^r] :=
    Nat.ModEq.sum fun i _ => signed_residue hp ho hr h2 ht (a i)
  rw [sum_add_distrib, hs] at hh
  have hb : b^d + N b ≡ P b [MOD p^r] := signed_residue hp ho hr h2 ht b
  have hc : (∑ i, P (a i)) + N b ≡ (∑ i, N (a i)) + P b [MOD p^r] := by
    refine (hh.symm.add_right _).trans ?_
    rw [add_comm (b^d), add_assoc]
    exact hb.add_left _
  simp only [N, P, ← sum_filter, sum_const, smul_eq_mul, mul_one] at hc
  apply hc.eq_of_lt_of_lt
  · have h : (univ.filter (fun i => (a i)^d % (p^r) = 1)).card ≤ n :=
      (card_filter_le _ _).trans (by simp)
    split <;> omega
  · have h : (univ.filter (fun i => p^r ∣ (a i)^d+1)).card ≤ n :=
      (card_filter_le _ _).trans (by simp)
    split <;> omega

/-- The remaining sixth-power equation with its three distinguished
indices (which can coincide) and their allowed residue classes. -/
def H1 : Prop :=
  ∀ n b : ℕ, 3 ≤ n → n < 6 → 4475 ≤ b → ¬ 2 ∣ b → ¬ 3 ∣ b → ¬ 7 ∣ b →
    ∀ a : Fin n → ℕ, (∀ i, 0 < a i) → (∀ i, a i < b) → univ.gcd a = 1 →
    ∀ i j k : Fin n,
      (∀ l, l ≠ i → 2 ∣ a l) → (32 ∣ b+a i ∨ 32 ∣ b-a i) →
      (∀ l, l ≠ j → 3 ∣ a l) → (243 ∣ b+a j ∨ 243 ∣ b-a j) →
      (∀ l, l ≠ k → 7 ∣ a l) →
      (∃ c ∈ [1,34967,34968,82681,82682,117648], a k ≡ c*b [MOD 117649]) →
      (let t := (b^6-(a k)^6)/7^6
       t%7 ≤ 4 ∧ (t%7 = 0 → 7^6 ∣ t)) →
      ∑ l, (a l)^6 ≠ b^6

/-- Higher even degrees. For instance, in degree ten the prime 11
selects a unique index and forces a match modulo 11^10. -/
def H2 : Prop :=
  ∀ n d b : ℕ, 3 ≤ n → 8 ≤ d → Even d → n < d →
    (∀ e, e ∣ d → e < d → e ≤ max n 5) →
    ∀ a : Fin n → ℕ, (∀ i, 0 < a i) → (∀ i, a i < b) → univ.gcd a = 1 →
    (∀ p r : ℕ, p.Prime → 0 < r → r ≤ d → (p^r).totient ∣ d →
      (univ.filter (fun i => ¬ p ∣ a i)).card % (p^r) = (if p ∣ b then 0 else 1) ∧
      (n < p^r → ¬ p ∣ b ∧ ∃ i, ¬ p ∣ a i ∧ p^d ∣ b^d - (a i)^d ∧
        ∀ j, j ≠ i → p ∣ a j)) →
    ∑ i, (a i)^d ≠ b^d

/-- Odd composite degrees. In degree nine both 19 and 27 give exact
integer balances between the positive and negative residues. -/
def H3 : Prop :=
  ∀ n d b : ℕ, 3 ≤ n → 9 ≤ d → Odd d → ¬ d.Prime → n < d →
    (∀ e, e ∣ d → e < d → e ≤ max n 5) →
    ∀ a : Fin n → ℕ, (∀ i, 0 < a i) → (∀ i, a i < b) → univ.gcd a = 1 →
    (∀ p r : ℕ, p.Prime → 2 < p → r ≤ d → n+1 < p^r → (p^r).totient ∣ d*2 →
      (univ.filter (fun i => (a i)^d % (p^r) = 1)).card + (if p^r ∣ b^d+1 then 1 else 0) =
      (univ.filter (fun i => p^r ∣ (a i)^d+1)).card + (if b^d % (p^r) = 1 then 1 else 0)) →
    ∑ i, (a i)^d ≠ b^d

theorem main : H1 → H2 → H3 → OMA.R_EulerSumOfPowers_eulers_sum_of_powers_conjecture_R2.H2 := by
  intro six heven hodd n d b hn hd hc hnd hm a ha hs
  by_cases hn2 : n = 2
  · subst n
    have H := two_terms d hd hc (by simpa using hm)
    rw [Fin.sum_univ_two] at hs
    have hb : b ≠ 0 := by
      intro h
      rw [h, zero_pow (by omega : d ≠ 0)] at hs
      have := pow_pos (ha 0) d
      omega
    exact H _ _ b (ha 0).ne' (ha 1).ne' hb hs
  have hn3 : 2 < n := by omega
  obtain ⟨B, A, hpos, hlt, hg, he⟩ := primitive_form hn3 hd a ha hs
  by_cases hd6 : d = 6
  · subst d
    obtain ⟨hl, h2, h3, h7, i, j, k, ri, ti, rj, tj, rk, tk⟩ :=
      sixth_conditions A hnd hlt hg he
    exact six n B hn3 hnd hl h2 h3 h7 A hpos hlt hg i j k ri ti rj tj rk tk
      (next_seven A hnd k rk he) he
  have h8 : 8 ≤ d := by
    have h7 : d ≠ 7 := fun e => hc (e.symm ▸ (by decide : Nat.Prime 7))
    omega
  rcases Nat.even_or_odd d with h | h
  · exact heven n d B hn3 h8 h hnd hm A hpos hlt hg (unit_count A hg he) he
  · have h9 : 9 ≤ d := by have := Nat.odd_iff.mp h; omega
    exact hodd n d B hn3 h9 h hc hnd hm A hpos hlt hg (balance A he) he

end OMA.R_EulerSumOfPowers_eulers_sum_of_powers_conjecture_R2_H2_R1
