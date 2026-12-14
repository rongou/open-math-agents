import OMAReductions.R_BealConjecture_beal_conjecture_R1_H1_R1_H1_R1
import Mathlib

-- Reduction BealConjecture.beal_conjecture.R1.H1.R1.H1.R1.H2.R1 of step BealConjecture.beal_conjecture.R1.H1.R1.H1.R1.H2
-- Credit: @njridings (Gemini of the Forge / Antigravity)
-- Apache-2.0

/-!
Complete Second-Case Fermat Reduction of `BealConjecture.beal_conjecture.R1.H1.R1.H1.R1.H2`:
Unconditional Elimination of BOTH `p = 5` (Dirichlet-Legendre 1825 in `ℤ[φ]`) AND `p = 7`
(Cauchy-Lame-Lebesgue + pure-`ℤ` mutual 2-descent on conductor-49 CM curves), Pushing Case II
All the Way to `11 ≤ p`, with Full Pairwise Coprimality, `2 ∣ a * b * c` Parity Invariant,
Symmetry Normalization, and Exact Unramified Barlow-Abel `p`-th Power Factorizations.

Proves unconditionally inside `main`:
1. **Full `p = 5` and `p = 7` elimination:** Embeds both self-contained clean-room proofs
   (`FermatLastTheoremFor 5` and `FermatLastTheoremFor 7`), pushing `5 ≤ p` unconditionally
   to **`11 ≤ p`**.
2. **Pairwise coprimality & parity:** Proves `a.Coprime c`, `b.Coprime c`, and `2 ∣ a * b * c`.
3. **Exact Barlow-Abel Case II structural split:**
   * `H1` (`p ∣ c`): Proves `¬ p ∣ a`, `¬ p ∣ b`, `p ∣ a + b`, and the dual unramified
     Barlow-Abel factorizations `c = b + u ^ p` (`u ∣ a`) and `c = a + v ^ p` (`v ∣ b`).
   * `H2` (`p ∣ a * b`, normalized by `a ↔ b` symmetry to `p ∣ a`): Proves `¬ p ∣ b`, `¬ p ∣ c`,
     `b < c`, `p ∣ c - b`, and the dual unramified Barlow-Abel factorizations `a + b = s ^ p`
     (`s ∣ c`) and `c = a + v ^ p` (`v ∣ b`).
-/

namespace OMA.R_BealConjecture_beal_conjecture_R1_H1_R1_H1_R1_H2_R1

/-- Case II of Fermat's Last Theorem with `p ∣ c`, pushed unconditionally to prime exponents
`11 ≤ p` (`p = 5` and `p = 7` eliminated in `main`), equipped with full pairwise coprimality,
`2 ∣ a * b * c`, `p ∣ a + b`, and both unramified Barlow-Abel `p`-th power factorizations. -/
def H1 : Prop :=
  ∀ p a b c : ℕ, p.Prime → 11 ≤ p → 0 < a → 0 < b → 0 < c →
    a.Coprime b → a.Coprime c → b.Coprime c → 2 ∣ a * b * c →
    p ∣ c → ¬ p ∣ a → ¬ p ∣ b → p ∣ a + b →
    (∃ u v : ℕ, 0 < u ∧ 0 < v ∧ c = b + u ^ p ∧ c = a + v ^ p ∧ u ∣ a ∧ v ∣ b) →
    a ^ p + b ^ p ≠ c ^ p

/-- Case II of Fermat's Last Theorem with `p ∣ a` (normalized by `a ↔ b` symmetry), pushed
unconditionally to prime exponents `11 ≤ p`, equipped with full pairwise coprimality,
`2 ∣ a * b * c`, `b < c`, `p ∣ c - b`, and both unramified Barlow-Abel `p`-th power factorizations. -/
def H2 : Prop :=
  ∀ p a b c : ℕ, p.Prime → 11 ≤ p → 0 < a → 0 < b → 0 < c →
    a.Coprime b → a.Coprime c → b.Coprime c → 2 ∣ a * b * c →
    p ∣ a → ¬ p ∣ b → ¬ p ∣ c → b < c → p ∣ c - b →
    (∃ s v : ℕ, 0 < s ∧ 0 < v ∧ a + b = s ^ p ∧ c = a + v ^ p ∧ s ∣ c ∧ v ∣ b) →
    a ^ p + b ^ p ≠ c ^ p

section Helpers

-- Section 1: Pure-Z Euclidean golden-integer 5th-power extraction (zero top-level defs)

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


private theorem cofactor_int {p : ℕ} (hodd : Odd p) (y z : ℤ) :
    ∃ φ : ℤ, y ^ p + z ^ p = (y + z) * φ ∧ (y + z) ∣ φ - (p : ℤ) * y ^ (p - 1) := by
  refine ⟨∑ i ∈ Finset.range p, y ^ i * (-z) ^ (p - 1 - i), ?_, ?_⟩
  · have h := geom_sum₂_mul y (-z) p
    rw [Odd.neg_pow hodd z, sub_neg_eq_add, sub_neg_eq_add] at h
    linear_combination (-1 : ℤ) * h
  · have hsum : (∑ i ∈ Finset.range p, y ^ i * (-z) ^ (p - 1 - i)) - (p : ℤ) * y ^ (p - 1)
        = ∑ i ∈ Finset.range p, (y ^ i * (-z) ^ (p - 1 - i) - y ^ (p - 1)) := by
      rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    rw [hsum]
    apply Finset.dvd_sum
    intro i hi
    have hi' : i < p := Finset.mem_range.mp hi
    have hpow : y ^ (p - 1) = y ^ i * y ^ (p - 1 - i) := by
      rw [← pow_add]
      congr 1
      omega
    rw [hpow, ← mul_sub]
    have h1 : (-z) - y ∣ (-z) ^ (p - 1 - i) - y ^ (p - 1 - i) := sub_dvd_pow_sub_pow _ _ _
    have h2 : y + z ∣ (-z) - y := ⟨-1, by ring⟩
    exact Dvd.dvd.mul_left (h2.trans h1) _

private theorem coprime_third_pow {a b c k : ℕ} (hk : k ≠ 0)
    (hab : a.Coprime b) (he : a ^ k + b ^ k = c ^ k) : a.Coprime c ∧ b.Coprime c := by
  have hNo {l : ℕ} (hl : l.Prime) (ha : l ∣ a) (hb : l ∣ b) : False :=
    (Nat.Prime.not_coprime_iff_dvd.mpr ⟨l, hl, ha, hb⟩) hab
  constructor
  · apply Nat.coprime_of_dvd
    intro l hl ha hc
    have hA : l ∣ a ^ k := dvd_pow ha hk
    have hC : l ∣ a ^ k + b ^ k := by rw [he]; exact dvd_pow hc hk
    exact hNo hl ha (hl.dvd_of_dvd_pow ((Nat.dvd_add_right hA).mp hC))
  · apply Nat.coprime_of_dvd
    intro l hl hb hc
    have hB : l ∣ b ^ k := dvd_pow hb hk
    have hC : l ∣ a ^ k + b ^ k := by rw [he]; exact dvd_pow hc hk
    exact hNo hl (hl.dvd_of_dvd_pow ((Nat.dvd_add_left hB).mp hC)) hb

-- Section 8: Clean-room self-contained FermatLastTheoremFor 7 (pure Z/N 2-descent)

-- Section 1: Elementary Nat / Int arithmetic, modular obstructions, and power splitting

private theorem nat_pow_inj {k a b : ℕ} (hk : k ≠ 0) (h : a ^ k = b ^ k) : a = b := by
  rcases lt_trichotomy a b with hlt | heq | hgt
  · exact absurd h (ne_of_lt (Nat.pow_lt_pow_left hlt hk))
  · exact heq
  · exact absurd h.symm (ne_of_lt (Nat.pow_lt_pow_left hgt hk))

private theorem int_pow7_inj {a b : ℤ} (h : a ^ 7 = b ^ 7) : a = b := by
  have habs : a.natAbs = b.natAbs := by
    apply nat_pow_inj (k := 7) (by decide)
    have h1 := congrArg Int.natAbs h
    simpa [Int.natAbs_pow] using h1
  rcases Int.natAbs_eq a with ha | ha <;> rcases Int.natAbs_eq b with hb | hb
  · rw [ha, hb, habs]
  · rw [ha, hb, habs] at h
    have hneg : (-(b.natAbs : ℤ)) ^ 7 = -((b.natAbs : ℤ) ^ 7) := by ring
    rw [hneg] at h
    have h0 : (b.natAbs : ℤ) ^ 7 = 0 := by linarith only [h]
    have hb0 : (b.natAbs : ℤ) = 0 := eq_zero_of_pow_eq_zero h0
    rw [ha, hb, habs, hb0]; ring
  · rw [ha, hb, habs] at h
    have hneg : (-(b.natAbs : ℤ)) ^ 7 = -((b.natAbs : ℤ) ^ 7) := by ring
    rw [hneg] at h
    have h0 : (b.natAbs : ℤ) ^ 7 = 0 := by linarith only [h]
    have hb0 : (b.natAbs : ℤ) = 0 := eq_zero_of_pow_eq_zero h0
    rw [ha, hb, habs, hb0]; ring
  · rw [ha, hb, habs]

private theorem nat_coprime_of_no_prime_dvd {x y : ℕ}
    (h : ∀ p : ℕ, p.Prime → p ∣ x → ¬ p ∣ y) : x.Coprime y := by
  rw [Nat.coprime_iff_gcd_eq_one]
  by_contra hne
  obtain ⟨p, hp, hpd⟩ := Nat.exists_prime_and_dvd hne
  exact h p hp (dvd_trans hpd (Nat.gcd_dvd_left x y)) (dvd_trans hpd (Nat.gcd_dvd_right x y))

private theorem int_isCoprime_of_no_prime_dvd {x y : ℤ}
    (h : ∀ p : ℕ, p.Prime → (p : ℤ) ∣ x → ¬ (p : ℤ) ∣ y) : IsCoprime x y := by
  rw [Int.isCoprime_iff_gcd_eq_one]
  by_contra hne
  obtain ⟨p, hp, hpd⟩ := Nat.exists_prime_and_dvd hne
  exact h p hp (dvd_trans (Int.ofNat_dvd.mpr hpd) (Int.gcd_dvd_left x y))
    (dvd_trans (Int.ofNat_dvd.mpr hpd) (Int.gcd_dvd_right x y))

private theorem flt7_int_isCoprime_prime {x : ℤ} {p : ℕ} (hp : p.Prime) (hnd : ¬ (p : ℤ) ∣ x) :
    IsCoprime x (p : ℤ) := by
  apply int_isCoprime_of_no_prime_dvd
  intro q hq hqx hqp
  have hqp' : q ∣ p := Int.ofNat_dvd.mp hqp
  have hqeq : q = p := (Nat.prime_dvd_prime_iff_eq hq hp).mp hqp'
  rw [hqeq] at hqx
  exact hnd hqx

private theorem zmod8_sq_ne_five : ∀ w : ZMod 8, w ^ 2 ≠ 5 := by decide

private theorem int_sq_ne_five_mod8 {w q : ℤ} (h : w ^ 2 = 8 * q + 5) : False := by
  have h8 := congrArg (Int.cast (R := ZMod 8)) h
  push_cast at h8
  have h0 : (8 : ZMod 8) = 0 := by decide
  rw [h0, zero_mul, zero_add] at h8
  exact zmod8_sq_ne_five (w : ZMod 8) h8

private theorem zmod7_sq_add_pow4_ne_zero :
    ∀ a d : ZMod 7, a ≠ 0 → d ≠ 0 → a ^ 2 + d ^ 4 ≠ 0 := by decide

private theorem int_sq_add_pow4_not_dvd7 {a d : ℤ}
    (ha : ¬ (7 : ℤ) ∣ a) (hd : ¬ (7 : ℤ) ∣ d) (h : (7 : ℤ) ∣ a ^ 2 + d ^ 4) : False := by
  have ha0 : (a : ZMod 7) ≠ 0 := by
    intro h0
    exact ha ((ZMod.intCast_zmod_eq_zero_iff_dvd a 7).mp h0)
  have hd0 : (d : ZMod 7) ≠ 0 := by
    intro h0
    exact hd ((ZMod.intCast_zmod_eq_zero_iff_dvd d 7).mp h0)
  have hsum : ((a ^ 2 + d ^ 4 : ℤ) : ZMod 7) = 0 :=
    (ZMod.intCast_zmod_eq_zero_iff_dvd (a ^ 2 + d ^ 4) 7).mpr h
  push_cast at hsum
  exact zmod7_sq_add_pow4_ne_zero (a : ZMod 7) (d : ZMod 7) ha0 hd0 hsum

private theorem flt7_int_sq_mod8_of_odd {x : ℤ} (hx : Odd x) : ∃ r : ℤ, x ^ 2 = 8 * r + 1 := by
  obtain ⟨k, rfl⟩ := hx
  set q : ℤ := k / 2
  by_cases h : k % 2 = 0
  · refine ⟨2 * q ^ 2 + q, ?_⟩
    have hk : k = 2 * q := by omega
    rw [hk]; ring
  · refine ⟨2 * q ^ 2 + 3 * q + 1, ?_⟩
    have hk : k = 2 * q + 1 := by omega
    rw [hk]; ring

private theorem nat_coprime_mul_eq_pow {x y c k : ℕ} (hk : 0 < k)
    (hcop : x.Coprime y) (hmul : x * y = c ^ k) :
    ∃ u v : ℕ, x = u ^ k ∧ y = v ^ k ∧ u.Coprime v ∧ u * v = c := by
  obtain ⟨u, hu⟩ := exists_eq_pow_of_mul_eq_pow (Nat.isUnit_iff.mpr hcop.gcd_eq_one) hmul
  obtain ⟨v, hv⟩ := exists_eq_pow_of_mul_eq_pow (Nat.isUnit_iff.mpr hcop.symm.gcd_eq_one)
    ((Nat.mul_comm y x).trans hmul)
  have huv : u * v = c := by
    apply nat_pow_inj (Nat.ne_of_gt hk)
    rw [mul_pow, ← hu, ← hv, hmul]
  have huv_cop : u.Coprime v := by
    apply nat_coprime_of_no_prime_dvd
    intro p hp hpu hpv
    have hpx : p ∣ x := by rw [hu]; exact dvd_pow hpu (Nat.ne_of_gt hk)
    have hpy : p ∣ y := by rw [hv]; exact dvd_pow hpv (Nat.ne_of_gt hk)
    have hpg : p ∣ Nat.gcd x y := Nat.dvd_gcd hpx hpy
    rw [hcop.gcd_eq_one] at hpg
    exact hp.ne_one (Nat.eq_one_of_dvd_one hpg)
  exact ⟨u, v, hu, hv, huv_cop, huv⟩

private theorem nat_coprime_mul_eq_343_pow4 {x y b : ℕ} (hb : 0 < b)
    (hcop : x.Coprime y) (hmul : x * y = 343 * b ^ 4) :
    ∃ c d : ℕ, 0 < c ∧ 0 < d ∧ c.Coprime d ∧ c * d = b ∧ ¬ 7 ∣ d ∧
      ((x = 343 * c ^ 4 ∧ y = d ^ 4) ∨ (x = d ^ 4 ∧ y = 343 * c ^ 4)) := by
  have h7p : Nat.Prime 7 := by decide
  by_cases h7y : 7 ∣ y
  · have h7nx : ¬ 7 ∣ x := by
      intro h7x
      have h7g : 7 ∣ Nat.gcd x y := Nat.dvd_gcd h7x h7y
      rw [hcop.gcd_eq_one] at h7g
      omega
    have hcop7 : x.Coprime 343 := by
      have h1 : x.Coprime (7 ^ 3) := ((h7p.coprime_iff_not_dvd.mpr h7nx).symm).pow_right 3
      simpa using h1
    have h343y : 343 ∣ y := hcop7.symm.dvd_of_dvd_mul_left ⟨b ^ 4, hmul⟩
    obtain ⟨y', hy'⟩ := h343y
    have hmul' : x * y' = b ^ 4 := by
      apply Nat.eq_of_mul_eq_mul_left (by decide : 0 < 343)
      calc
        343 * (x * y') = x * (343 * y') := by ring
        _ = x * y := by rw [← hy']
        _ = 343 * b ^ 4 := hmul
    have hcop' : x.Coprime y' := hcop.coprime_dvd_right ⟨343, by rw [hy']; ring⟩
    obtain ⟨d, c, hd, hc, hdc, hmulb⟩ := nat_coprime_mul_eq_pow (by decide : 0 < 4) hcop' hmul'
    have hcd : c * d = b := by rw [mul_comm]; exact hmulb
    have hc_pos : 0 < c := Nat.pos_of_ne_zero (fun h0 => by rw [h0, zero_mul] at hcd; omega)
    have hd_pos : 0 < d := Nat.pos_of_ne_zero (fun h0 => by rw [h0, mul_zero] at hcd; omega)
    have h7nd : ¬ 7 ∣ d := fun h7d => h7nx (by rw [hd]; exact dvd_pow h7d (by decide))
    exact ⟨c, d, hc_pos, hd_pos, hdc.symm, hcd, h7nd, Or.inr ⟨hd, by rw [hy', hc]⟩⟩
  · have hcop7 : y.Coprime 343 := by
      have h1 : y.Coprime (7 ^ 3) := ((h7p.coprime_iff_not_dvd.mpr h7y).symm).pow_right 3
      simpa using h1
    have h343x : 343 ∣ x := hcop7.symm.dvd_of_dvd_mul_right ⟨b ^ 4, hmul⟩
    obtain ⟨x', hx'⟩ := h343x
    have hmul' : x' * y = b ^ 4 := by
      apply Nat.eq_of_mul_eq_mul_left (by decide : 0 < 343)
      calc
        343 * (x' * y) = (343 * x') * y := by ring
        _ = x * y := by rw [← hx']
        _ = 343 * b ^ 4 := hmul
    have hcop' : x'.Coprime y := hcop.coprime_dvd_left ⟨343, by rw [hx']; ring⟩
    obtain ⟨c, d, hc, hd, hcd_cop, hcd⟩ := nat_coprime_mul_eq_pow (by decide : 0 < 4) hcop' hmul'
    have hc_pos : 0 < c := Nat.pos_of_ne_zero (fun h0 => by rw [h0, zero_mul] at hcd; omega)
    have hd_pos : 0 < d := Nat.pos_of_ne_zero (fun h0 => by rw [h0, mul_zero] at hcd; omega)
    have h7nd : ¬ 7 ∣ d := fun h7d => h7y (by rw [hd]; exact dvd_pow h7d (by decide))
    exact ⟨c, d, hc_pos, hd_pos, hcd_cop, hcd, h7nd, Or.inl ⟨by rw [hx', hc], hd⟩⟩

private theorem int_dvd_iff_natAbs_dvd {a b : ℤ} : a ∣ b ↔ a.natAbs ∣ b.natAbs := by
  constructor
  · rintro ⟨k, rfl⟩
    exact ⟨k.natAbs, by rw [Int.natAbs_mul]⟩
  · rintro ⟨k, hk⟩
    rcases Int.natAbs_eq a with ha | ha <;> rcases Int.natAbs_eq b with hb | hb
    · exact ⟨(k : ℤ), by rw [ha, hb, hk]; push_cast; ring⟩
    · exact ⟨-(k : ℤ), by rw [ha, hb, hk]; push_cast; ring⟩
    · exact ⟨-(k : ℤ), by rw [ha, hb, hk]; push_cast; ring⟩
    · exact ⟨(k : ℤ), by rw [ha, hb, hk]; push_cast; ring⟩

private theorem nat_coprime_mul_eq_5488_pow4 {x y b : ℕ} (hb : 0 < b)
    (hcop : x.Coprime y) (hmul : x * y = 5488 * b ^ 4) :
    ∃ c d : ℕ, 0 < c ∧ 0 < d ∧ c.Coprime d ∧ c * d = b ∧ ¬ 2 ∣ d ∧
      ((¬ 7 ∣ d ∧ x + y = 5488 * c ^ 4 + d ^ 4) ∨
       (¬ 7 ∣ c ∧ x + y = 16 * c ^ 4 + 343 * d ^ 4)) := by
  have h2p : Nat.Prime 2 := Nat.prime_two
  have aux : ∀ u v : ℕ, u.Coprime v → u * v = 5488 * b ^ 4 → ¬ 2 ∣ v →
      ∃ c d : ℕ, 0 < c ∧ 0 < d ∧ c.Coprime d ∧ c * d = b ∧ ¬ 2 ∣ d ∧
        ((¬ 7 ∣ d ∧ u + v = 5488 * c ^ 4 + d ^ 4) ∨
         (¬ 7 ∣ c ∧ u + v = 16 * c ^ 4 + 343 * d ^ 4)) := by
    intro u v huv hmul' hv2
    have hcop16 : v.Coprime 16 := by
      have h1 : v.Coprime (2 ^ 4) := ((h2p.coprime_iff_not_dvd.mpr hv2).symm).pow_right 4
      simpa using h1
    have h16u : 16 ∣ u := hcop16.symm.dvd_of_dvd_mul_right ⟨343 * b ^ 4, by linarith only [hmul']⟩
    obtain ⟨u1, hu1⟩ := h16u
    have hmul1 : u1 * v = 343 * b ^ 4 := by
      apply Nat.eq_of_mul_eq_mul_left (by decide : 0 < 16)
      calc
        16 * (u1 * v) = (16 * u1) * v := by ring
        _ = u * v := by rw [← hu1]
        _ = 16 * (343 * b ^ 4) := by linarith only [hmul']
    have hcop1 : u1.Coprime v := huv.coprime_dvd_left ⟨16, by rw [hu1]; ring⟩
    obtain ⟨c, d, hc_pos, hd_pos, hcd_cop, hcd, h7nd, hsplit⟩ :=
      nat_coprime_mul_eq_343_pow4 hb hcop1 hmul1
    rcases hsplit with ⟨hu1c, hvd⟩ | ⟨hu1d, hvc⟩
    · have h2nd : ¬ 2 ∣ d := fun h2d => hv2 (by rw [hvd]; exact dvd_pow h2d (by decide))
      refine ⟨c, d, hc_pos, hd_pos, hcd_cop, hcd, h2nd, Or.inl ⟨h7nd, ?_⟩⟩
      rw [hu1, hu1c, hvd]; ring
    · have h2nc : ¬ 2 ∣ c := fun h2c => hv2 (by rw [hvc]; exact dvd_mul_of_dvd_right (dvd_pow h2c (by decide)) 343)
      refine ⟨d, c, hd_pos, hc_pos, hcd_cop.symm, by rw [mul_comm]; exact hcd, h2nc, Or.inr ⟨h7nd, ?_⟩⟩
      rw [hu1, hu1d, hvc]
  by_cases h2y : 2 ∣ y
  · have h2nx : ¬ 2 ∣ x := by
      intro h2x
      have h2g : 2 ∣ Nat.gcd x y := Nat.dvd_gcd h2x h2y
      rw [hcop.gcd_eq_one] at h2g
      omega
    obtain ⟨c, d, hc_pos, hd_pos, hcd_cop, hcd, h2nd, hres⟩ :=
      aux y x hcop.symm (by rw [mul_comm]; exact hmul) h2nx
    rcases hres with ⟨h7nd, hsum⟩ | ⟨h7nc, hsum⟩
    · exact ⟨c, d, hc_pos, hd_pos, hcd_cop, hcd, h2nd, Or.inl ⟨h7nd, by linarith only [hsum]⟩⟩
    · exact ⟨c, d, hc_pos, hd_pos, hcd_cop, hcd, h2nd, Or.inr ⟨h7nc, by linarith only [hsum]⟩⟩
  · exact aux x y hcop hmul h2y

private theorem int_coprime_mul_eq_pow7 {x y w : ℤ}
    (hcop : IsCoprime x y) (hmul : x * y = w ^ 7) :
    ∃ a b : ℤ, x = a ^ 7 ∧ y = b ^ 7 ∧ IsCoprime a b ∧ a * b = w := by
  have hcop_nat : x.natAbs.Coprime y.natAbs := by
    rw [Nat.coprime_iff_gcd_eq_one]
    exact Int.isCoprime_iff_gcd_eq_one.mp hcop
  have hmul_nat : x.natAbs * y.natAbs = w.natAbs ^ 7 := by
    have h1 := congrArg Int.natAbs hmul
    simpa [Int.natAbs_mul, Int.natAbs_pow] using h1
  obtain ⟨a0, b0, ha0, hb0, hab0_cop, _⟩ :=
    nat_coprime_mul_eq_pow (by decide : 0 < 7) hcop_nat hmul_nat
  let a : ℤ := if 0 ≤ x then (a0 : ℤ) else -(a0 : ℤ)
  let b : ℤ := if 0 ≤ y then (b0 : ℤ) else -(b0 : ℤ)
  have ha7 : x = a ^ 7 := by
    dsimp only [a]
    split_ifs with hx
    · have h1 : (x.natAbs : ℤ) = x := Int.natAbs_of_nonneg hx
      rw [← h1, ha0]; push_cast; rfl
    · have h1 : (x.natAbs : ℤ) = -x := by
        rcases Int.natAbs_eq x with h | h <;> omega
      have h2 : (-(a0 : ℤ)) ^ 7 = -((a0 : ℤ) ^ 7) := by ring
      rw [h2]
      have h3 : ((a0 ^ 7 : ℕ) : ℤ) = -x := by rw [← ha0]; exact h1
      push_cast at h3
      linarith only [h3]
  have hb7 : y = b ^ 7 := by
    dsimp only [b]
    split_ifs with hy
    · have h1 : (y.natAbs : ℤ) = y := Int.natAbs_of_nonneg hy
      rw [← h1, hb0]; push_cast; rfl
    · have h1 : (y.natAbs : ℤ) = -y := by
        rcases Int.natAbs_eq y with h | h <;> omega
      have h2 : (-(b0 : ℤ)) ^ 7 = -((b0 : ℤ) ^ 7) := by ring
      rw [h2]
      have h3 : ((b0 ^ 7 : ℕ) : ℤ) = -y := by rw [← hb0]; exact h1
      push_cast at h3
      linarith only [h3]
  have hab_cop : IsCoprime a b := by
    rw [Int.isCoprime_iff_gcd_eq_one]
    have ha_abs : a.natAbs = a0 := by
      dsimp only [a]; split_ifs <;> simp
    have hb_abs : b.natAbs = b0 := by
      dsimp only [b]; split_ifs <;> simp
    change Nat.gcd a.natAbs b.natAbs = 1
    rw [ha_abs, hb_abs]
    exact hab0_cop.gcd_eq_one
  have hab_eq : a * b = w := by
    apply int_pow7_inj
    rw [mul_pow, ← ha7, ← hb7, hmul]
  exact ⟨a, b, ha7, hb7, hab_cop, hab_eq⟩

-- Section 2: Elementary mutual 2-descent on Q1 and Q2

private theorem q1_not_seven_dvd_A {W A B : ℕ} (hcop : A.Coprime B)
    (hQ : (W : ℤ) ^ 2 = (A : ℤ) ^ 4 - 147 * (A : ℤ) ^ 2 * (B : ℤ) ^ 2 + 5488 * (B : ℤ) ^ 4) :
    ¬ 7 ∣ A := by
  intro h7A
  obtain ⟨A1, hA1⟩ := h7A
  have h7p : Prime (7 : ℤ) := Int.prime_iff_natAbs_prime.mpr (by decide)
  have hA_cast : (A : ℤ) = 7 * (A1 : ℤ) := by rw [hA1]; push_cast; ring
  rw [hA_cast] at hQ
  have hW7 : (7 : ℤ) ∣ (W : ℤ) := h7p.dvd_of_dvd_pow (n := 2)
    ⟨49 * (7 * (A1 : ℤ) ^ 4 - 21 * (A1 : ℤ) ^ 2 * (B : ℤ) ^ 2 + 16 * (B : ℤ) ^ 4),
      by linear_combination hQ⟩
  obtain ⟨W1, hW1⟩ := Int.ofNat_dvd.mp hW7
  have hW_cast : (W : ℤ) = 7 * (W1 : ℤ) := by rw [hW1]; push_cast; ring
  rw [hW_cast] at hQ
  have hQ' : (W1 : ℤ) ^ 2 = 7 * (7 * (A1 : ℤ) ^ 4 - 21 * (A1 : ℤ) ^ 2 * (B : ℤ) ^ 2 + 16 * (B : ℤ) ^ 4) := by
    have h1 : 49 * (W1 : ℤ) ^ 2 = 49 * (7 * (7 * (A1 : ℤ) ^ 4 - 21 * (A1 : ℤ) ^ 2 * (B : ℤ) ^ 2 + 16 * (B : ℤ) ^ 4)) := by
      linear_combination hQ
    linarith only [h1]
  have hW17 : (7 : ℤ) ∣ (W1 : ℤ) := h7p.dvd_of_dvd_pow ⟨_, hQ'⟩
  obtain ⟨W2, hW2⟩ := Int.ofNat_dvd.mp hW17
  have hW1_cast : (W1 : ℤ) = 7 * (W2 : ℤ) := by rw [hW2]; push_cast; ring
  rw [hW1_cast] at hQ'
  have h7B4 : (7 : ℤ) ∣ 16 * (B : ℤ) ^ 4 := by
    refine ⟨(W2 : ℤ) ^ 2 - (A1 : ℤ) ^ 4 + 3 * (A1 : ℤ) ^ 2 * (B : ℤ) ^ 2, ?_⟩
    have h1 : 7 * (16 * (B : ℤ) ^ 4) = 7 * (7 * ((W2 : ℤ) ^ 2 - (A1 : ℤ) ^ 4 + 3 * (A1 : ℤ) ^ 2 * (B : ℤ) ^ 2)) := by
      linear_combination -hQ'
    linarith only [h1]
  have h7B : (7 : ℤ) ∣ (B : ℤ) := by
    rcases h7p.dvd_or_dvd h7B4 with h16 | hB4
    · exfalso
      have : 7 ∣ 16 := Int.ofNat_dvd.mp h16
      omega
    · exact h7p.dvd_of_dvd_pow hB4
  have h7g : 7 ∣ Nat.gcd A B := Nat.dvd_gcd ⟨A1, hA1⟩ (Int.ofNat_dvd.mp h7B)
  rw [hcop.gcd_eq_one] at h7g
  omega

private theorem q2_not_seven_dvd_A {W A B : ℕ} (hcop : A.Coprime B)
    (hQ : (W : ℤ) ^ 2 = (A : ℤ) ^ 4 + 294 * (A : ℤ) ^ 2 * (B : ℤ) ^ 2 - 343 * (B : ℤ) ^ 4) :
    ¬ 7 ∣ A := by
  intro h7A
  obtain ⟨A1, hA1⟩ := h7A
  have h7p : Prime (7 : ℤ) := Int.prime_iff_natAbs_prime.mpr (by decide)
  have hA_cast : (A : ℤ) = 7 * (A1 : ℤ) := by rw [hA1]; push_cast; ring
  rw [hA_cast] at hQ
  have hW7 : (7 : ℤ) ∣ (W : ℤ) := h7p.dvd_of_dvd_pow (n := 2)
    ⟨49 * (7 * (A1 : ℤ) ^ 4 + 42 * (A1 : ℤ) ^ 2 * (B : ℤ) ^ 2 - (B : ℤ) ^ 4),
      by linear_combination hQ⟩
  obtain ⟨W1, hW1⟩ := Int.ofNat_dvd.mp hW7
  have hW_cast : (W : ℤ) = 7 * (W1 : ℤ) := by rw [hW1]; push_cast; ring
  rw [hW_cast] at hQ
  have hQ' : (W1 : ℤ) ^ 2 = 7 * (7 * (A1 : ℤ) ^ 4 + 42 * (A1 : ℤ) ^ 2 * (B : ℤ) ^ 2 - (B : ℤ) ^ 4) := by
    have h1 : 49 * (W1 : ℤ) ^ 2 = 49 * (7 * (7 * (A1 : ℤ) ^ 4 + 42 * (A1 : ℤ) ^ 2 * (B : ℤ) ^ 2 - (B : ℤ) ^ 4)) := by
      linear_combination hQ
    linarith only [h1]
  have hW17 : (7 : ℤ) ∣ (W1 : ℤ) := h7p.dvd_of_dvd_pow ⟨_, hQ'⟩
  obtain ⟨W2, hW2⟩ := Int.ofNat_dvd.mp hW17
  have hW1_cast : (W1 : ℤ) = 7 * (W2 : ℤ) := by rw [hW2]; push_cast; ring
  rw [hW1_cast] at hQ'
  have h7B4 : (7 : ℤ) ∣ (B : ℤ) ^ 4 := by
    refine ⟨(A1 : ℤ) ^ 4 + 6 * (A1 : ℤ) ^ 2 * (B : ℤ) ^ 2 - (W2 : ℤ) ^ 2, ?_⟩
    have h1 : 7 * (B : ℤ) ^ 4 = 7 * (7 * ((A1 : ℤ) ^ 4 + 6 * (A1 : ℤ) ^ 2 * (B : ℤ) ^ 2 - (W2 : ℤ) ^ 2)) := by
      linear_combination hQ'
    linarith only [h1]
  have h7B : (7 : ℤ) ∣ (B : ℤ) := h7p.dvd_of_dvd_pow h7B4
  have h7g : 7 ∣ Nat.gcd A B := Nat.dvd_gcd ⟨A1, hA1⟩ (Int.ofNat_dvd.mp h7B)
  rw [hcop.gcd_eq_one] at h7g
  omega

private theorem q2_not_both_odd {W A B : ℕ} (hA : ¬ 2 ∣ A) (hB : ¬ 2 ∣ B)
    (hQ : (W : ℤ) ^ 2 = (A : ℤ) ^ 4 + 294 * (A : ℤ) ^ 2 * (B : ℤ) ^ 2 - 343 * (B : ℤ) ^ 4) :
    False := by
  have hAo : Odd (A : ℤ) := ⟨(A / 2 : ℕ), by omega⟩
  have hBo : Odd (B : ℤ) := ⟨(B / 2 : ℕ), by omega⟩
  obtain ⟨r, hr⟩ := flt7_int_sq_mod8_of_odd hAo
  obtain ⟨s, hs⟩ := flt7_int_sq_mod8_of_odd hBo
  set K : ℤ := 2 * r + 294 * s + 37
  have hK_eq : (A : ℤ) ^ 2 + 147 * (B : ℤ) ^ 2 = 4 * K := by
    dsimp only [K]; linarith only [hr, hs]
  have hKo : Odd K := ⟨r + 147 * s + 18, by dsimp only [K]; ring⟩
  have hW16 : (W : ℤ) ^ 2 = 16 * (K ^ 2 - 1372 * (B : ℤ) ^ 4) := by
    have hcs : ((A : ℤ) ^ 2 + 147 * (B : ℤ) ^ 2) ^ 2 - (W : ℤ) ^ 2 = 21952 * (B : ℤ) ^ 4 := by
      linear_combination -hQ
    rw [hK_eq] at hcs
    linear_combination -hcs
  have h4W : 4 ∣ W := by
    have h2p : Prime (2 : ℤ) := Int.prime_iff_natAbs_prime.mpr Nat.prime_two
    have h2W : (2 : ℤ) ∣ (W : ℤ) := h2p.dvd_of_dvd_pow (n := 2)
      ⟨8 * (K ^ 2 - 1372 * (B : ℤ) ^ 4), by linear_combination hW16⟩
    obtain ⟨W0, hW0⟩ := Int.ofNat_dvd.mp h2W
    have hW0_eq : (W : ℤ) = 2 * (W0 : ℤ) := by rw [hW0]; push_cast; ring
    rw [hW0_eq] at hW16
    have h2W0 : (2 : ℤ) ∣ (W0 : ℤ) := h2p.dvd_of_dvd_pow (n := 2)
      ⟨2 * (K ^ 2 - 1372 * (B : ℤ) ^ 4), by
        have h1 : 4 * (W0 : ℤ) ^ 2 = 4 * (2 * (2 * (K ^ 2 - 1372 * (B : ℤ) ^ 4))) := by
          linear_combination hW16
        linarith only [h1]⟩
    obtain ⟨W1, hW1⟩ := Int.ofNat_dvd.mp h2W0
    exact ⟨W1, by rw [hW0, hW1]; ring⟩
  obtain ⟨W1, hW1⟩ := h4W
  have hW_cast : (W : ℤ) = 4 * (W1 : ℤ) := by rw [hW1]; push_cast; ring
  rw [hW_cast] at hW16
  have hW1_sq : (W1 : ℤ) ^ 2 = K ^ 2 - 1372 * (B : ℤ) ^ 4 := by
    have h1 : 16 * (W1 : ℤ) ^ 2 = 16 * (K ^ 2 - 1372 * (B : ℤ) ^ 4) := by linear_combination hW16
    linarith only [h1]
  obtain ⟨t, ht⟩ := flt7_int_sq_mod8_of_odd hKo
  have hB4 : (B : ℤ) ^ 4 = (8 * s + 1) ^ 2 := by
    have : (B : ℤ) ^ 4 = ((B : ℤ) ^ 2) ^ 2 := by ring
    rw [this, hs]
  rw [ht, hB4] at hW1_sq
  exact int_sq_ne_five_mod8 (w := (W1 : ℤ))
    (q := t - 10976 * s ^ 2 - 2744 * s - 172) (by linear_combination hW1_sq)

private theorem q1_B_even {W A B : ℕ} (hB : 0 < B) (hcop : A.Coprime B)
    (hQ : (W : ℤ) ^ 2 = (A : ℤ) ^ 4 - 147 * (A : ℤ) ^ 2 * (B : ℤ) ^ 2 + 5488 * (B : ℤ) ^ 4) :
    2 ∣ B := by
  by_contra h2B
  have h7A : ¬ 7 ∣ A := q1_not_seven_dvd_A hcop hQ
  set X : ℤ := 2 * (W : ℤ) + (2 * (A : ℤ) ^ 2 - 147 * (B : ℤ) ^ 2)
  set Y : ℤ := 2 * (W : ℤ) - (2 * (A : ℤ) ^ 2 - 147 * (B : ℤ) ^ 2)
  have hXY : X * Y = 343 * (B : ℤ) ^ 4 := by
    dsimp only [X, Y]; linear_combination 4 * hQ
  have hBpos : (0 : ℤ) < (B : ℤ) := by exact_mod_cast hB
  have hXY_pos : 0 < X * Y := by rw [hXY]; positivity
  have hsum : X + Y = 4 * (W : ℤ) := by dsimp only [X, Y]; ring
  have hWnn : (0 : ℤ) ≤ (W : ℤ) := by exact_mod_cast Nat.zero_le W
  have hXpos : 0 < X := by nlinarith only [hXY_pos, hsum, hWnn]
  have hYpos : 0 < Y := by nlinarith only [hXY_pos, hsum, hWnn]
  have hX_cast : (X.toNat : ℤ) = X := Int.toNat_of_nonneg (le_of_lt hXpos)
  have hY_cast : (Y.toNat : ℤ) = Y := Int.toNat_of_nonneg (le_of_lt hYpos)
  have hXY_nat : X.toNat * Y.toNat = 343 * B ^ 4 := by
    have h1 : ((X.toNat * Y.toNat : ℕ) : ℤ) = ((343 * B ^ 4 : ℕ) : ℤ) := by
      push_cast; rw [hX_cast, hY_cast]; exact hXY
    exact Int.ofNat.inj h1
  have hXY_cop : X.toNat.Coprime Y.toNat := by
    apply nat_coprime_of_no_prime_dvd
    intro p hp hpX hpY
    have hp_int : Prime (p : ℤ) := Int.prime_iff_natAbs_prime.mpr (by simpa using hp)
    have hpX' : (p : ℤ) ∣ X := by rw [← hX_cast]; exact Int.ofNat_dvd.mpr hpX
    have hpY' : (p : ℤ) ∣ Y := by rw [← hY_cast]; exact Int.ofNat_dvd.mpr hpY
    have hp_ne2 : p ≠ 2 := by
      intro h2
      have h2prod : 2 ∣ 343 * B ^ 4 := by rw [← hXY_nat, ← h2]; exact dvd_mul_of_dvd_left hpX _
      rcases Nat.prime_two.dvd_mul.mp h2prod with h2c | h2b
      · omega
      · exact h2B (Nat.prime_two.dvd_of_dvd_pow h2b)
    have hp_prod : p ∣ 343 * B ^ 4 := by rw [← hXY_nat]; exact dvd_mul_of_dvd_left hpX _
    have hp_7_or_B : p = 7 ∨ p ∣ B := by
      rcases hp.dvd_mul.mp hp_prod with hp343 | hpB4
      · rw [show (343 : ℕ) = 7 ^ 3 by decide] at hp343
        exact Or.inl ((Nat.prime_dvd_prime_iff_eq hp (by decide)).mp (hp.dvd_of_dvd_pow hp343))
      · exact Or.inr (hp.dvd_of_dvd_pow hpB4)
    have hp_diff : (p : ℤ) ∣ 4 * (A : ℤ) ^ 2 - 294 * (B : ℤ) ^ 2 := by
      have h1 : X - Y = 4 * (A : ℤ) ^ 2 - 294 * (B : ℤ) ^ 2 := by dsimp only [X, Y]; ring
      rw [← h1]; exact dvd_sub hpX' hpY'
    have hp_294B2 : (p : ℤ) ∣ 294 * (B : ℤ) ^ 2 := by
      rcases hp_7_or_B with rfl | hpB
      · exact ⟨42 * (B : ℤ) ^ 2, by ring⟩
      · exact dvd_mul_of_dvd_right (dvd_pow (Int.ofNat_dvd.mpr hpB) (by decide : 2 ≠ 0)) 294
    have hp_4A2 : (p : ℤ) ∣ 4 * (A : ℤ) ^ 2 := by
      have h1 := dvd_add hp_diff hp_294B2
      simpa [sub_add_cancel] using h1
    have hpA : p ∣ A := by
      rcases hp_int.dvd_or_dvd hp_4A2 with hp4 | hpA2
      · exfalso
        have hp22 : p ∣ 4 := Int.ofNat_dvd.mp hp4
        rw [show (4 : ℕ) = 2 ^ 2 by decide] at hp22
        exact hp_ne2 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp (hp.dvd_of_dvd_pow hp22))
      · exact Int.ofNat_dvd.mp (hp_int.dvd_of_dvd_pow hpA2)
    rcases hp_7_or_B with rfl | hpB
    · exact h7A hpA
    · have hpg : p ∣ Nat.gcd A B := Nat.dvd_gcd hpA hpB
      rw [hcop.gcd_eq_one] at hpg
      exact hp.ne_one (Nat.eq_one_of_dvd_one hpg)
  obtain ⟨c, d, _, _, _, hcd, h7nd, hsplit⟩ :=
    nat_coprime_mul_eq_343_pow4 hB hXY_cop hXY_nat
  have hB_eq : (B : ℤ) = (c : ℤ) * (d : ℤ) := by rw [← hcd]; push_cast; ring
  have hdiff : X - Y = 4 * (A : ℤ) ^ 2 - 294 * (c : ℤ) ^ 2 * (d : ℤ) ^ 2 := by
    dsimp only [X, Y]; rw [hB_eq]; ring
  rcases hsplit with ⟨hXeq, hYeq⟩ | ⟨hXeq, hYeq⟩
  · have hX' : X = 343 * (c : ℤ) ^ 4 := by rw [← hX_cast, hXeq]; push_cast; ring
    have hY' : Y = (d : ℤ) ^ 4 := by rw [← hY_cast, hYeq]; push_cast; ring
    have h7A_int : ¬ (7 : ℤ) ∣ 2 * (A : ℤ) := by
      intro h7
      have h7p : Prime (7 : ℤ) := Int.prime_iff_natAbs_prime.mpr (by decide)
      rcases h7p.dvd_or_dvd h7 with h72 | h7a
      · have : 7 ∣ 2 := Int.ofNat_dvd.mp h72; omega
      · exact h7A (Int.ofNat_dvd.mp h7a)
    have h7d_int : ¬ (7 : ℤ) ∣ (d : ℤ) := fun h => h7nd (Int.ofNat_dvd.mp h)
    have hsum7 : (7 : ℤ) ∣ (2 * (A : ℤ)) ^ 2 + (d : ℤ) ^ 4 := by
      refine ⟨42 * (c : ℤ) ^ 2 * (d : ℤ) ^ 2 + 49 * (c : ℤ) ^ 4, ?_⟩
      linear_combination -hdiff + hX' - hY'
    exact int_sq_add_pow4_not_dvd7 h7A_int h7d_int hsum7
  · have hX' : X = (d : ℤ) ^ 4 := by rw [← hX_cast, hXeq]; push_cast; ring
    have hY' : Y = 343 * (c : ℤ) ^ 4 := by rw [← hY_cast, hYeq]; push_cast; ring
    have hQ2 : ((2 * A : ℕ) : ℤ) ^ 2 =
        (d : ℤ) ^ 4 + 294 * (d : ℤ) ^ 2 * (c : ℤ) ^ 2 - 343 * (c : ℤ) ^ 4 := by
      push_cast; linear_combination -hdiff + hX' - hY'
    have h2nc : ¬ 2 ∣ c := fun h2c => h2B (by rw [← hcd]; exact dvd_mul_of_dvd_left h2c d)
    have h2nd : ¬ 2 ∣ d := fun h2d => h2B (by rw [← hcd]; exact dvd_mul_of_dvd_right h2d c)
    exact q2_not_both_odd h2nd h2nc hQ2

private theorem q1_step_to_q2 {W A B : ℕ} (hB : 0 < B) (hcop : A.Coprime B)
    (hQ : (W : ℤ) ^ 2 = (A : ℤ) ^ 4 - 147 * (A : ℤ) ^ 2 * (B : ℤ) ^ 2 + 5488 * (B : ℤ) ^ 4) :
    ∃ W' A' B' : ℕ, 0 < A' ∧ 0 < B' ∧ B' < B ∧ A'.Coprime B' ∧
      (W' : ℤ) ^ 2 = (A' : ℤ) ^ 4 + 294 * (A' : ℤ) ^ 2 * (B' : ℤ) ^ 2 - 343 * (B' : ℤ) ^ 4 := by
  have h2B : 2 ∣ B := q1_B_even hB hcop hQ
  have h7A : ¬ 7 ∣ A := q1_not_seven_dvd_A hcop hQ
  obtain ⟨B1, hB1⟩ := h2B
  have hB1_pos : 0 < B1 := by omega
  have h2nA : ¬ 2 ∣ A := by
    intro h2A
    have h2g : 2 ∣ Nat.gcd A B := Nat.dvd_gcd h2A ⟨B1, hB1⟩
    rw [hcop.gcd_eq_one] at h2g
    omega
  have hB_cast : (B : ℤ) = 2 * (B1 : ℤ) := by rw [hB1]; push_cast; ring
  rw [hB_cast] at hQ
  have hcs : (W : ℤ) ^ 2 - ((A : ℤ) ^ 2 - 294 * (B1 : ℤ) ^ 2) ^ 2 = 4 * 343 * (B1 : ℤ) ^ 4 := by
    linear_combination hQ
  have h2nW : ¬ 2 ∣ W := by
    intro h2W
    obtain ⟨W0, hW0⟩ := h2W
    have hW_cast : (W : ℤ) = 2 * (W0 : ℤ) := by rw [hW0]; push_cast; ring
    have hA_odd : ∃ k : ℤ, (A : ℤ) = 2 * k + 1 := ⟨(A / 2 : ℕ), by omega⟩
    obtain ⟨k, hk⟩ := hA_odd
    rw [hW_cast, hk] at hQ
    have : (2 : ℤ) ∣ 1 := by
      refine ⟨2 * (W0 : ℤ) ^ 2 - 8 * k ^ 4 - 16 * k ^ 3 - 12 * k ^ 2 - 4 * k +
        294 * (2 * k + 1) ^ 2 * (B1 : ℤ) ^ 2 - 43904 * (B1 : ℤ) ^ 4, ?_⟩
      linear_combination -hQ
    omega
  have h2sum : (2 : ℤ) ∣ (W : ℤ) + ((A : ℤ) ^ 2 - 294 * (B1 : ℤ) ^ 2) := by
    have hW_odd : ∃ k : ℤ, (W : ℤ) = 2 * k + 1 := ⟨(W / 2 : ℕ), by omega⟩
    have hA_odd : ∃ l : ℤ, (A : ℤ) = 2 * l + 1 := ⟨(A / 2 : ℕ), by omega⟩
    obtain ⟨k, hk⟩ := hW_odd
    obtain ⟨l, hl⟩ := hA_odd
    refine ⟨k + 2 * l ^ 2 + 2 * l + 1 - 147 * (B1 : ℤ) ^ 2, ?_⟩
    rw [hk, hl]; ring
  have h2diff : (2 : ℤ) ∣ (W : ℤ) - ((A : ℤ) ^ 2 - 294 * (B1 : ℤ) ^ 2) := by
    have hW_odd : ∃ k : ℤ, (W : ℤ) = 2 * k + 1 := ⟨(W / 2 : ℕ), by omega⟩
    have hA_odd : ∃ l : ℤ, (A : ℤ) = 2 * l + 1 := ⟨(A / 2 : ℕ), by omega⟩
    obtain ⟨k, hk⟩ := hW_odd
    obtain ⟨l, hl⟩ := hA_odd
    refine ⟨k - 2 * l ^ 2 - 2 * l + 147 * (B1 : ℤ) ^ 2, ?_⟩
    rw [hk, hl]; ring
  obtain ⟨X, hX⟩ := h2sum
  obtain ⟨Y, hY⟩ := h2diff
  have hXY : X * Y = 343 * (B1 : ℤ) ^ 4 := by
    have h1 : (2 * X) * (2 * Y) = 4 * 343 * (B1 : ℤ) ^ 4 := by
      rw [← hX, ← hY]; linear_combination hcs
    linarith only [h1]
  have hB1pos_int : (0 : ℤ) < (B1 : ℤ) := by exact_mod_cast hB1_pos
  have hXY_pos : 0 < X * Y := by rw [hXY]; positivity
  have hsum : X + Y = (W : ℤ) := by linarith only [hX, hY]
  have hWnn : (0 : ℤ) ≤ (W : ℤ) := by exact_mod_cast Nat.zero_le W
  have hXpos : 0 < X := by nlinarith only [hXY_pos, hsum, hWnn]
  have hYpos : 0 < Y := by nlinarith only [hXY_pos, hsum, hWnn]
  have hX_cast : (X.toNat : ℤ) = X := Int.toNat_of_nonneg (le_of_lt hXpos)
  have hY_cast : (Y.toNat : ℤ) = Y := Int.toNat_of_nonneg (le_of_lt hYpos)
  have hXY_nat : X.toNat * Y.toNat = 343 * B1 ^ 4 := by
    have h1 : ((X.toNat * Y.toNat : ℕ) : ℤ) = ((343 * B1 ^ 4 : ℕ) : ℤ) := by
      push_cast; rw [hX_cast, hY_cast]; exact hXY
    exact Int.ofNat.inj h1
  have hXY_cop : X.toNat.Coprime Y.toNat := by
    apply nat_coprime_of_no_prime_dvd
    intro p hp hpX hpY
    have hp_int : Prime (p : ℤ) := Int.prime_iff_natAbs_prime.mpr (by simpa using hp)
    have hpX' : (p : ℤ) ∣ X := by rw [← hX_cast]; exact Int.ofNat_dvd.mpr hpX
    have hpY' : (p : ℤ) ∣ Y := by rw [← hY_cast]; exact Int.ofNat_dvd.mpr hpY
    have hp_diff : (p : ℤ) ∣ (A : ℤ) ^ 2 - 294 * (B1 : ℤ) ^ 2 := by
      have h1 : X - Y = (A : ℤ) ^ 2 - 294 * (B1 : ℤ) ^ 2 := by linarith only [hX, hY]
      rw [← h1]; exact dvd_sub hpX' hpY'
    have hp_prod : p ∣ 343 * B1 ^ 4 := by rw [← hXY_nat]; exact dvd_mul_of_dvd_left hpX _
    have hp_7_or_B1 : p = 7 ∨ p ∣ B1 := by
      rcases hp.dvd_mul.mp hp_prod with hp343 | hpB4
      · rw [show (343 : ℕ) = 7 ^ 3 by decide] at hp343
        exact Or.inl ((Nat.prime_dvd_prime_iff_eq hp (by decide)).mp (hp.dvd_of_dvd_pow hp343))
      · exact Or.inr (hp.dvd_of_dvd_pow hpB4)
    have hp_294 : (p : ℤ) ∣ 294 * (B1 : ℤ) ^ 2 := by
      rcases hp_7_or_B1 with rfl | hpB1
      · exact ⟨42 * (B1 : ℤ) ^ 2, by ring⟩
      · exact dvd_mul_of_dvd_right (dvd_pow (Int.ofNat_dvd.mpr hpB1) (by decide : 2 ≠ 0)) 294
    have hpA2 : (p : ℤ) ∣ (A : ℤ) ^ 2 := by
      have h1 := dvd_add hp_diff hp_294
      simpa [sub_add_cancel] using h1
    have hpA : p ∣ A := Int.ofNat_dvd.mp (hp_int.dvd_of_dvd_pow hpA2)
    rcases hp_7_or_B1 with rfl | hpB1
    · exact h7A hpA
    · have hpB : p ∣ B := by rw [hB1]; exact dvd_mul_of_dvd_right hpB1 2
      have hpg : p ∣ Nat.gcd A B := Nat.dvd_gcd hpA hpB
      rw [hcop.gcd_eq_one] at hpg
      exact hp.ne_one (Nat.eq_one_of_dvd_one hpg)
  obtain ⟨c, d, hc_pos, hd_pos, hcd_cop, hcd, h7nd, hsplit⟩ :=
    nat_coprime_mul_eq_343_pow4 hB1_pos hXY_cop hXY_nat
  have hB1_eq : (B1 : ℤ) = (c : ℤ) * (d : ℤ) := by rw [← hcd]; push_cast; ring
  have hdiff : X - Y = (A : ℤ) ^ 2 - 294 * (c : ℤ) ^ 2 * (d : ℤ) ^ 2 := by
    have h1 : X - Y = (A : ℤ) ^ 2 - 294 * (B1 : ℤ) ^ 2 := by linarith only [hX, hY]
    rw [h1, hB1_eq]; ring
  rcases hsplit with ⟨hXeq, hYeq⟩ | ⟨hXeq, hYeq⟩
  · exfalso
    have hX' : X = 343 * (c : ℤ) ^ 4 := by rw [← hX_cast, hXeq]; push_cast; ring
    have hY' : Y = (d : ℤ) ^ 4 := by rw [← hY_cast, hYeq]; push_cast; ring
    have h7A_int : ¬ (7 : ℤ) ∣ (A : ℤ) := fun h => h7A (Int.ofNat_dvd.mp h)
    have h7d_int : ¬ (7 : ℤ) ∣ (d : ℤ) := fun h => h7nd (Int.ofNat_dvd.mp h)
    have hsum7 : (7 : ℤ) ∣ (A : ℤ) ^ 2 + (d : ℤ) ^ 4 := by
      refine ⟨42 * (c : ℤ) ^ 2 * (d : ℤ) ^ 2 + 49 * (c : ℤ) ^ 4, ?_⟩
      linarith only [hdiff, hX', hY']
    exact int_sq_add_pow4_not_dvd7 h7A_int h7d_int hsum7
  · have hX' : X = (d : ℤ) ^ 4 := by rw [← hX_cast, hXeq]; push_cast; ring
    have hY' : Y = 343 * (c : ℤ) ^ 4 := by rw [← hY_cast, hYeq]; push_cast; ring
    have hc_lt : c < B := by
      have h1 : c ≤ c * d := Nat.le_mul_of_pos_right c hd_pos
      omega
    refine ⟨A, d, c, hd_pos, hc_pos, hc_lt, hcd_cop.symm, ?_⟩
    linarith only [hdiff, hX', hY']

private theorem q2_step_to_q1 {W A B : ℕ} (hB : 0 < B) (hcop : A.Coprime B)
    (hQ : (W : ℤ) ^ 2 = (A : ℤ) ^ 4 + 294 * (A : ℤ) ^ 2 * (B : ℤ) ^ 2 - 343 * (B : ℤ) ^ 4) :
    ∃ W' A' B' : ℕ, 0 < A' ∧ 0 < B' ∧ B' ≤ B ∧ A'.Coprime B' ∧
      (W' : ℤ) ^ 2 = (A' : ℤ) ^ 4 - 147 * (A' : ℤ) ^ 2 * (B' : ℤ) ^ 2 + 5488 * (B' : ℤ) ^ 4 := by
  have h7A : ¬ 7 ∣ A := q2_not_seven_dvd_A hcop hQ
  have hpar : (2 ∣ A ∧ ¬ 2 ∣ B) ∨ (¬ 2 ∣ A ∧ 2 ∣ B) := by
    by_cases h2A : 2 ∣ A
    · have h2nB : ¬ 2 ∣ B := by
        intro h2B
        have h2g : 2 ∣ Nat.gcd A B := Nat.dvd_gcd h2A h2B
        rw [hcop.gcd_eq_one] at h2g
        omega
      exact Or.inl ⟨h2A, h2nB⟩
    · by_cases h2B : 2 ∣ B
      · exact Or.inr ⟨h2A, h2B⟩
      · exact (q2_not_both_odd h2A h2B hQ).elim
  have hM_odd : Odd ((A : ℤ) ^ 2 + 147 * (B : ℤ) ^ 2) := by
    rcases hpar with ⟨⟨a1, ha1⟩, h2nB⟩ | ⟨h2nA, ⟨b1, hb1⟩⟩
    · have hB_odd : ∃ l : ℤ, (B : ℤ) = 2 * l + 1 := ⟨(B / 2 : ℕ), by omega⟩
      obtain ⟨l, hl⟩ := hB_odd
      have hA_cast : (A : ℤ) = 2 * (a1 : ℤ) := by rw [ha1]; push_cast; ring
      refine ⟨2 * (a1 : ℤ) ^ 2 + 147 * (2 * l ^ 2 + 2 * l) + 73, ?_⟩
      rw [hA_cast, hl]; ring
    · have hA_odd : ∃ l : ℤ, (A : ℤ) = 2 * l + 1 := ⟨(A / 2 : ℕ), by omega⟩
      obtain ⟨l, hl⟩ := hA_odd
      have hB_cast : (B : ℤ) = 2 * (b1 : ℤ) := by rw [hb1]; push_cast; ring
      refine ⟨2 * l ^ 2 + 2 * l + 294 * (b1 : ℤ) ^ 2, ?_⟩
      rw [hl, hB_cast]; ring
  have hcs : ((A : ℤ) ^ 2 + 147 * (B : ℤ) ^ 2) ^ 2 - (W : ℤ) ^ 2 = 21952 * (B : ℤ) ^ 4 := by
    linear_combination -hQ
  have hW_odd : Odd (W : ℤ) := by
    obtain ⟨m, hm⟩ := hM_odd
    by_contra hWn
    have h2W : 2 ∣ W := by
      by_contra h2nW
      exact hWn ⟨(W / 2 : ℕ), by omega⟩
    obtain ⟨W0, hW0⟩ := h2W
    have hW_cast : (W : ℤ) = 2 * (W0 : ℤ) := by rw [hW0]; push_cast; ring
    rw [hm, hW_cast] at hcs
    have : (2 : ℤ) ∣ 1 := by
      refine ⟨10976 * (B : ℤ) ^ 4 + 2 * (W0 : ℤ) ^ 2 - 2 * m ^ 2 - 2 * m, ?_⟩
      linear_combination hcs
    omega
  have h2sum : (2 : ℤ) ∣ ((A : ℤ) ^ 2 + 147 * (B : ℤ) ^ 2) + (W : ℤ) := by
    obtain ⟨m, hm⟩ := hM_odd
    obtain ⟨w, hw⟩ := hW_odd
    exact ⟨m + w + 1, by rw [hm, hw]; ring⟩
  have h2diff : (2 : ℤ) ∣ ((A : ℤ) ^ 2 + 147 * (B : ℤ) ^ 2) - (W : ℤ) := by
    obtain ⟨m, hm⟩ := hM_odd
    obtain ⟨w, hw⟩ := hW_odd
    exact ⟨m - w, by rw [hm, hw]; ring⟩
  obtain ⟨X, hX⟩ := h2sum
  obtain ⟨Y, hY⟩ := h2diff
  have hXY : X * Y = 5488 * (B : ℤ) ^ 4 := by
    have h1 : (2 * X) * (2 * Y) = 21952 * (B : ℤ) ^ 4 := by
      rw [← hX, ← hY]; linear_combination hcs
    linarith only [h1]
  have hBpos_int : (0 : ℤ) < (B : ℤ) := by exact_mod_cast hB
  have hXY_pos : 0 < X * Y := by rw [hXY]; positivity
  have hsum : X + Y = (A : ℤ) ^ 2 + 147 * (B : ℤ) ^ 2 := by linarith only [hX, hY]
  have hsum_pos : 0 < X + Y := by rw [hsum]; positivity
  have hXpos : 0 < X := by nlinarith only [hXY_pos, hsum_pos]
  have hYpos : 0 < Y := by nlinarith only [hXY_pos, hsum_pos]
  have hX_cast : (X.toNat : ℤ) = X := Int.toNat_of_nonneg (le_of_lt hXpos)
  have hY_cast : (Y.toNat : ℤ) = Y := Int.toNat_of_nonneg (le_of_lt hYpos)
  have hXY_nat : X.toNat * Y.toNat = 5488 * B ^ 4 := by
    have h1 : ((X.toNat * Y.toNat : ℕ) : ℤ) = ((5488 * B ^ 4 : ℕ) : ℤ) := by
      push_cast; rw [hX_cast, hY_cast]; exact hXY
    exact Int.ofNat.inj h1
  have hXY_cop : X.toNat.Coprime Y.toNat := by
    apply nat_coprime_of_no_prime_dvd
    intro p hp hpX hpY
    have hp_int : Prime (p : ℤ) := Int.prime_iff_natAbs_prime.mpr (by simpa using hp)
    have hpX' : (p : ℤ) ∣ X := by rw [← hX_cast]; exact Int.ofNat_dvd.mpr hpX
    have hpY' : (p : ℤ) ∣ Y := by rw [← hY_cast]; exact Int.ofNat_dvd.mpr hpY
    have hp_sum : (p : ℤ) ∣ (A : ℤ) ^ 2 + 147 * (B : ℤ) ^ 2 := by
      rw [← hsum]; exact dvd_add hpX' hpY'
    have hp_ne2 : p ≠ 2 := by
      intro h2
      rw [h2] at hp_sum
      obtain ⟨m, hm⟩ := hM_odd
      obtain ⟨k, hk⟩ := hp_sum
      omega
    have hp_prod : p ∣ 5488 * B ^ 4 := by rw [← hXY_nat]; exact dvd_mul_of_dvd_left hpX _
    have hp_7_or_B : p = 7 ∨ p ∣ B := by
      rcases hp.dvd_mul.mp hp_prod with hp5488 | hpB4
      · rw [show (5488 : ℕ) = 2 ^ 4 * 7 ^ 3 by decide] at hp5488
        rcases hp.dvd_mul.mp hp5488 with hp24 | hp73
        · exact absurd ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp (hp.dvd_of_dvd_pow hp24)) hp_ne2
        · exact Or.inl ((Nat.prime_dvd_prime_iff_eq hp (by decide)).mp (hp.dvd_of_dvd_pow hp73))
      · exact Or.inr (hp.dvd_of_dvd_pow hpB4)
    have hp_147 : (p : ℤ) ∣ 147 * (B : ℤ) ^ 2 := by
      rcases hp_7_or_B with rfl | hpB
      · exact ⟨21 * (B : ℤ) ^ 2, by ring⟩
      · exact dvd_mul_of_dvd_right (dvd_pow (Int.ofNat_dvd.mpr hpB) (by decide : 2 ≠ 0)) 147
    have hpA2 : (p : ℤ) ∣ (A : ℤ) ^ 2 := by
      have h1 := dvd_sub hp_sum hp_147
      simpa [add_sub_cancel_right] using h1
    have hpA : p ∣ A := Int.ofNat_dvd.mp (hp_int.dvd_of_dvd_pow hpA2)
    rcases hp_7_or_B with rfl | hpB
    · exact h7A hpA
    · have hpg : p ∣ Nat.gcd A B := Nat.dvd_gcd hpA hpB
      rw [hcop.gcd_eq_one] at hpg
      exact hp.ne_one (Nat.eq_one_of_dvd_one hpg)
  obtain ⟨c, d, hc_pos, hd_pos, hcd_cop, hcd, h2nd, hres⟩ :=
    nat_coprime_mul_eq_5488_pow4 hB hXY_cop hXY_nat
  have hB_eq : (B : ℤ) = (c : ℤ) * (d : ℤ) := by rw [← hcd]; push_cast; ring
  rcases hres with ⟨_, hsum_eq⟩ | ⟨_, hsum_eq⟩
  · have hsum_int : X + Y = 5488 * (c : ℤ) ^ 4 + (d : ℤ) ^ 4 := by
      have h1 : ((X.toNat + Y.toNat : ℕ) : ℤ) = ((5488 * c ^ 4 + d ^ 4 : ℕ) : ℤ) := by
        exact_mod_cast hsum_eq
      push_cast at h1
      rw [hX_cast, hY_cast] at h1
      exact h1
    have hc_le : c ≤ B := by
      have h1 : c ≤ c * d := Nat.le_mul_of_pos_right c hd_pos
      omega
    refine ⟨A, d, c, hd_pos, hc_pos, hc_le, hcd_cop.symm, ?_⟩
    rw [hB_eq] at hsum
    linarith only [hsum, hsum_int]
  · exfalso
    have hsum_int : X + Y = 16 * (c : ℤ) ^ 4 + 343 * (d : ℤ) ^ 4 := by
      have h1 : ((X.toNat + Y.toNat : ℕ) : ℤ) = ((16 * c ^ 4 + 343 * d ^ 4 : ℕ) : ℤ) := by
        exact_mod_cast hsum_eq
      push_cast at h1
      rw [hX_cast, hY_cast] at h1
      exact h1
    have hQ1_alt : ((4 * A : ℕ) : ℤ) ^ 2 =
        ((4 * c : ℕ) : ℤ) ^ 4 - 147 * ((4 * c : ℕ) : ℤ) ^ 2 * (d : ℤ) ^ 2 +
        5488 * (d : ℤ) ^ 4 := by
      rw [hB_eq] at hsum
      have hA2 : (A : ℤ) ^ 2 = 16 * (c : ℤ) ^ 4 - 147 * (c : ℤ) ^ 2 * (d : ℤ) ^ 2 + 343 * (d : ℤ) ^ 4 := by
        linarith only [hsum, hsum_int]
      push_cast
      linear_combination 16 * hA2
    have h4c_cop : (4 * c).Coprime d := by
      have h4_cop : Nat.Coprime 4 d := by
        have h1 : (2 ^ 2).Coprime d := (Nat.prime_two.coprime_iff_not_dvd.mpr h2nd).pow_left 2
        simpa using h1
      exact h4_cop.mul_left hcd_cop
    exact h2nd (q1_B_even hd_pos h4c_cop hQ1_alt)

private theorem no_q1 : ∀ B : ℕ, ∀ W A : ℕ, 0 < B → A.Coprime B →
    (W : ℤ) ^ 2 = (A : ℤ) ^ 4 - 147 * (A : ℤ) ^ 2 * (B : ℤ) ^ 2 + 5488 * (B : ℤ) ^ 4 →
    False := by
  intro B
  refine Nat.strong_induction_on B ?_
  intro B ih W A hB hcop hQ
  obtain ⟨W1, A1, B1, _, hB1_pos, hB1_lt, hcop1, hQ2⟩ := q1_step_to_q2 hB hcop hQ
  obtain ⟨W2, A2, B2, _, hB2_pos, hB2_le, hcop2, hQ1'⟩ := q2_step_to_q1 hB1_pos hcop1 hQ2
  exact ih B2 (Nat.lt_of_le_of_lt hB2_le hB1_lt) W2 A2 hB2_pos hcop2 hQ1'

-- Section 3: Barlow-Abel 7th-power factorization & Case I via ZMod 29

private theorem pow7_sum_factor_not7 {u v w : ℤ} (hcop : IsCoprime u v)
    (h7w : ¬ (7 : ℤ) ∣ w) (heq : u ^ 7 + v ^ 7 = w ^ 7) :
    ∃ a α : ℤ, u + v = a ^ 7 ∧
      u ^ 6 - u ^ 5 * v + u ^ 4 * v ^ 2 - u ^ 3 * v ^ 3 +
        u ^ 2 * v ^ 4 - u * v ^ 5 + v ^ 6 = α ^ 7 ∧
      a * α = w := by
  set T : ℤ := u ^ 6 - u ^ 5 * v + u ^ 4 * v ^ 2 - u ^ 3 * v ^ 3 +
    u ^ 2 * v ^ 4 - u * v ^ 5 + v ^ 6
  have hmul : (u + v) * T = w ^ 7 := by dsimp only [T]; linear_combination heq
  have hT_id : T = (u + v) * (u ^ 5 - 2 * u ^ 4 * v + 3 * u ^ 3 * v ^ 2 -
      4 * u ^ 2 * v ^ 3 + 5 * u * v ^ 4 - 6 * v ^ 5) + 7 * v ^ 6 := by
    dsimp only [T]; ring
  have hcop_sT : IsCoprime (u + v) T := by
    apply int_isCoprime_of_no_prime_dvd
    intro p hp hps hpT
    have hp_int : Prime (p : ℤ) := Int.prime_iff_natAbs_prime.mpr (by simpa using hp)
    have hp7v6 : (p : ℤ) ∣ 7 * v ^ 6 := by
      have h1 := dvd_sub hpT (dvd_mul_of_dvd_left hps
        (u ^ 5 - 2 * u ^ 4 * v + 3 * u ^ 3 * v ^ 2 - 4 * u ^ 2 * v ^ 3 +
         5 * u * v ^ 4 - 6 * v ^ 5))
      have h2 : T - (u + v) * (u ^ 5 - 2 * u ^ 4 * v + 3 * u ^ 3 * v ^ 2 -
          4 * u ^ 2 * v ^ 3 + 5 * u * v ^ 4 - 6 * v ^ 5) = 7 * v ^ 6 := by
        linarith only [hT_id]
      rwa [h2] at h1
    rcases hp_int.dvd_or_dvd hp7v6 with hp7 | hpv6
    · have hp_eq7 : p = 7 := (Nat.prime_dvd_prime_iff_eq hp (by decide)).mp (Int.ofNat_dvd.mp hp7)
      rw [hp_eq7] at hps
      have h7w7 : (7 : ℤ) ∣ w ^ 7 := by rw [← hmul]; exact dvd_mul_of_dvd_left hps T
      have h7p : Prime (7 : ℤ) := Int.prime_iff_natAbs_prime.mpr (by decide)
      exact h7w (h7p.dvd_of_dvd_pow h7w7)
    · have hpv : (p : ℤ) ∣ v := hp_int.dvd_of_dvd_pow hpv6
      have hpu : (p : ℤ) ∣ u := by
        have h1 := dvd_sub hps hpv
        simpa [add_sub_cancel_right] using h1
      have hpg : p ∣ Int.gcd u v := Int.dvd_gcd hpu hpv
      rw [Int.isCoprime_iff_gcd_eq_one.mp hcop] at hpg
      exact hp.ne_one (Nat.eq_one_of_dvd_one hpg)
  obtain ⟨a, α, ha, hα, _, haα⟩ := int_coprime_mul_eq_pow7 hcop_sT hmul
  exact ⟨a, α, ha, hα, haα⟩

private theorem zmod7_pow7_eq_self : ∀ x : ZMod 7, x ^ 7 = x := by decide

private theorem pow7_sum_factor_dvd7 {u v w : ℤ} (hcop : IsCoprime u v)
    (h7w : (7 : ℤ) ∣ w) (heq : u ^ 7 + v ^ 7 = w ^ 7) :
    ∃ c : ℤ, u + v = 7 ^ 6 * c ^ 7 ∧ (7 * c) ∣ w := by
  have h7p : Prime (7 : ℤ) := Int.prime_iff_natAbs_prime.mpr (by decide)
  have h7uv : (7 : ℤ) ∣ u + v := by
    apply (ZMod.intCast_zmod_eq_zero_iff_dvd (u + v) 7).mp
    have hw0 : (w : ZMod 7) = 0 := (ZMod.intCast_zmod_eq_zero_iff_dvd w 7).mpr h7w
    have hz := congrArg (Int.cast (R := ZMod 7)) heq
    push_cast at hz ⊢
    rw [zmod7_pow7_eq_self, zmod7_pow7_eq_self, hw0] at hz
    simpa using hz
  obtain ⟨s, hs⟩ := h7uv
  obtain ⟨w1, hw1⟩ := h7w
  have hu_eq : u = 7 * s - v := by linarith only [hs]
  set T : ℤ := u ^ 6 - u ^ 5 * v + u ^ 4 * v ^ 2 - u ^ 3 * v ^ 3 +
    u ^ 2 * v ^ 4 - u * v ^ 5 + v ^ 6
  set T1 : ℤ := v ^ 6 + 7 * s * (2401 * s ^ 5 - 2401 * s ^ 4 * v + 1029 * s ^ 3 * v ^ 2 -
    245 * s ^ 2 * v ^ 3 + 35 * s * v ^ 4 - 3 * v ^ 5)
  have hT_eq : T = 7 * T1 := by
    dsimp only [T, T1]; rw [hu_eq]; ring
  have h7nv : ¬ (7 : ℤ) ∣ v := by
    intro h7v
    have h7u : (7 : ℤ) ∣ u := by
      rw [hu_eq]; exact dvd_sub ⟨s, rfl⟩ h7v
    have h7g : 7 ∣ Int.gcd u v := Int.dvd_gcd h7u h7v
    rw [Int.isCoprime_iff_gcd_eq_one.mp hcop] at h7g
    omega
  have h7nT1 : ¬ (7 : ℤ) ∣ T1 := by
    intro h7T1
    have h7v6 : (7 : ℤ) ∣ v ^ 6 := by
      have hrest : (7 : ℤ) ∣ 7 * s * (2401 * s ^ 5 - 2401 * s ^ 4 * v + 1029 * s ^ 3 * v ^ 2 -
          245 * s ^ 2 * v ^ 3 + 35 * s * v ^ 4 - 3 * v ^ 5) := by
        rw [mul_assoc]; exact dvd_mul_right 7 _
      have h1 := dvd_sub h7T1 hrest
      have h2 : T1 - 7 * s * (2401 * s ^ 5 - 2401 * s ^ 4 * v + 1029 * s ^ 3 * v ^ 2 -
          245 * s ^ 2 * v ^ 3 + 35 * s * v ^ 4 - 3 * v ^ 5) = v ^ 6 := by
        dsimp only [T1]; ring
      rwa [h2] at h1
    exact h7nv (h7p.dvd_of_dvd_pow h7v6)
  have hmul : s * T1 = 7 ^ 5 * w1 ^ 7 := by
    have h1 : (7 * s) * (7 * T1) = (7 * w1) ^ 7 := by
      rw [← hs, ← hT_eq, ← hw1]
      dsimp only [T]; linear_combination heq
    have h2 : 49 * (s * T1) = 49 * (7 ^ 5 * w1 ^ 7) := by linear_combination h1
    linarith only [h2]
  have hcop75 : IsCoprime T1 ((7 : ℤ) ^ 5) :=
    (flt7_int_isCoprime_prime (by decide) h7nT1).pow_right
  have h75s : (7 : ℤ) ^ 5 ∣ s := hcop75.symm.dvd_of_dvd_mul_right ⟨w1 ^ 7, hmul⟩
  obtain ⟨s1, hs1⟩ := h75s
  have hmul1 : s1 * T1 = w1 ^ 7 := by
    have h1 : 7 ^ 5 * (s1 * T1) = 7 ^ 5 * w1 ^ 7 := by
      calc
        7 ^ 5 * (s1 * T1) = (7 ^ 5 * s1) * T1 := by ring
        _ = s * T1 := by rw [← hs1]
        _ = 7 ^ 5 * w1 ^ 7 := hmul
    linarith only [h1]
  have hcop_s1T1 : IsCoprime s1 T1 := by
    apply int_isCoprime_of_no_prime_dvd
    intro p hp hps1 hpT1
    have hp_int : Prime (p : ℤ) := Int.prime_iff_natAbs_prime.mpr (by simpa using hp)
    have hps : (p : ℤ) ∣ s := by rw [hs1]; exact dvd_mul_of_dvd_right hps1 _
    have hpuv : (p : ℤ) ∣ u + v := by rw [hs]; exact dvd_mul_of_dvd_right hps 7
    have hpT : (p : ℤ) ∣ T := by rw [hT_eq]; exact dvd_mul_of_dvd_right hpT1 7
    have hT_id : T = (u + v) * (u ^ 5 - 2 * u ^ 4 * v + 3 * u ^ 3 * v ^ 2 -
        4 * u ^ 2 * v ^ 3 + 5 * u * v ^ 4 - 6 * v ^ 5) + 7 * v ^ 6 := by
      dsimp only [T]; ring
    have hp7v6 : (p : ℤ) ∣ 7 * v ^ 6 := by
      have h1 := dvd_sub hpT (dvd_mul_of_dvd_left hpuv
        (u ^ 5 - 2 * u ^ 4 * v + 3 * u ^ 3 * v ^ 2 - 4 * u ^ 2 * v ^ 3 +
         5 * u * v ^ 4 - 6 * v ^ 5))
      have h2 : T - (u + v) * (u ^ 5 - 2 * u ^ 4 * v + 3 * u ^ 3 * v ^ 2 -
          4 * u ^ 2 * v ^ 3 + 5 * u * v ^ 4 - 6 * v ^ 5) = 7 * v ^ 6 := by
        linarith only [hT_id]
      rwa [h2] at h1
    rcases hp_int.dvd_or_dvd hp7v6 with hp7 | hpv6
    · have hp_eq7 : p = 7 := (Nat.prime_dvd_prime_iff_eq hp (by decide)).mp (Int.ofNat_dvd.mp hp7)
      rw [hp_eq7] at hpT1
      exact h7nT1 hpT1
    · have hpv : (p : ℤ) ∣ v := hp_int.dvd_of_dvd_pow hpv6
      have hpu : (p : ℤ) ∣ u := by
        have h1 := dvd_sub hpuv hpv
        simpa [add_sub_cancel_right] using h1
      have hpg : p ∣ Int.gcd u v := Int.dvd_gcd hpu hpv
      rw [Int.isCoprime_iff_gcd_eq_one.mp hcop] at hpg
      exact hp.ne_one (Nat.eq_one_of_dvd_one hpg)
  obtain ⟨c, γ, hc, _, _, hcγ⟩ := int_coprime_mul_eq_pow7 hcop_s1T1 hmul1
  refine ⟨c, ?_, ⟨γ, ?_⟩⟩
  · rw [hs, hs1, hc]; ring
  · rw [hw1, ← hcγ]; ring

private theorem zmod29_pow7_mem :
    ∀ x : ZMod 29, x ^ 7 = 0 ∨ x ^ 7 ∈ ([1, 12, 17, 28] : List (ZMod 29)) := by decide

private theorem zmod29_pow7_eq_zero : ∀ x : ZMod 29, x ^ 7 = 0 → x = 0 := by decide

private theorem zmod29_sum_three_ne :
    ∀ a ∈ ([1, 12, 17, 28] : List (ZMod 29)),
    ∀ b ∈ ([1, 12, 17, 28] : List (ZMod 29)),
    ∀ c ∈ ([1, 12, 17, 28] : List (ZMod 29)),
    a + b + c ≠ 0 := by decide

private theorem zmod29_mul_seven_ne :
    ∀ a ∈ ([0, 1, 12, 17, 28] : List (ZMod 29)),
    ∀ b ∈ ([1, 12, 17, 28] : List (ZMod 29)),
    a ≠ 7 * b := by decide

private theorem zmod29_pow7_sum_zero {a b c : ZMod 29} (h : a ^ 7 + b ^ 7 + c ^ 7 = 0) :
    a = 0 ∨ b = 0 ∨ c = 0 := by
  rcases zmod29_pow7_mem a with ha | ha
  · exact Or.inl (zmod29_pow7_eq_zero a ha)
  rcases zmod29_pow7_mem b with hb | hb
  · exact Or.inr (Or.inl (zmod29_pow7_eq_zero b hb))
  rcases zmod29_pow7_mem c with hc | hc
  · exact Or.inr (Or.inr (zmod29_pow7_eq_zero c hc))
  exact absurd h (zmod29_sum_three_ne (a ^ 7) ha (b ^ 7) hb (c ^ 7) hc)

private theorem flt7_case1_wlog {x y z : ℤ}
    (hxy : IsCoprime x y) (hyz : IsCoprime y z) (hzx : IsCoprime z x)
    (h7x : ¬ (7 : ℤ) ∣ x) (h7y : ¬ (7 : ℤ) ∣ y) (h7z : ¬ (7 : ℤ) ∣ z)
    (h29z : (29 : ℤ) ∣ z) (heq : x ^ 7 + y ^ 7 + z ^ 7 = 0) : False := by
  have hyz_eq : y ^ 7 + z ^ 7 = (-x) ^ 7 := by
    have : (-x) ^ 7 = -(x ^ 7) := by ring
    linarith only [heq, this]
  have hzx_eq : z ^ 7 + x ^ 7 = (-y) ^ 7 := by
    have : (-y) ^ 7 = -(y ^ 7) := by ring
    linarith only [heq, this]
  have hxy_eq : x ^ 7 + y ^ 7 = (-z) ^ 7 := by
    have : (-z) ^ 7 = -(z ^ 7) := by ring
    linarith only [heq, this]
  obtain ⟨a, _, ha, _, _⟩ := pow7_sum_factor_not7 hyz (fun h => h7x (dvd_neg.mp h)) hyz_eq
  obtain ⟨b, _, hb, _, _⟩ := pow7_sum_factor_not7 hzx (fun h => h7y (dvd_neg.mp h)) hzx_eq
  obtain ⟨c, γ, hc, hγ, _⟩ := pow7_sum_factor_not7 hxy (fun h => h7z (dvd_neg.mp h)) hxy_eq
  have hz29 : (z : ZMod 29) = 0 := (ZMod.intCast_zmod_eq_zero_iff_dvd z 29).mpr h29z
  have hy29_eq : (y : ZMod 29) = (a : ZMod 29) ^ 7 := by
    have h1 := congrArg (Int.cast (R := ZMod 29)) ha
    push_cast at h1; rw [hz29, add_zero] at h1; exact h1
  have hx29_eq : (x : ZMod 29) = (b : ZMod 29) ^ 7 := by
    have h1 := congrArg (Int.cast (R := ZMod 29)) hb
    push_cast at h1; rw [hz29, zero_add] at h1; exact h1
  have hxy29_eq : (x : ZMod 29) + (y : ZMod 29) = (c : ZMod 29) ^ 7 := by
    have h1 := congrArg (Int.cast (R := ZMod 29)) hc
    push_cast at h1; exact h1
  have hsum29 : (a : ZMod 29) ^ 7 + (b : ZMod 29) ^ 7 + (-(c : ZMod 29)) ^ 7 = 0 := by
    have hneg : (-(c : ZMod 29)) ^ 7 = -((c : ZMod 29) ^ 7) := by ring
    rw [hneg, ← hy29_eq, ← hx29_eq, ← hxy29_eq]; ring
  have h29nx : (x : ZMod 29) ≠ 0 := by
    intro h0
    have h29x : (29 : ℤ) ∣ x := (ZMod.intCast_zmod_eq_zero_iff_dvd x 29).mp h0
    have h29g : 29 ∣ Int.gcd z x := Int.dvd_gcd h29z h29x
    rw [Int.isCoprime_iff_gcd_eq_one.mp hzx] at h29g
    omega
  have h29ny : (y : ZMod 29) ≠ 0 := by
    intro h0
    have h29y : (29 : ℤ) ∣ y := (ZMod.intCast_zmod_eq_zero_iff_dvd y 29).mp h0
    have h29g : 29 ∣ Int.gcd y z := Int.dvd_gcd h29y h29z
    rw [Int.isCoprime_iff_gcd_eq_one.mp hyz] at h29g
    omega
  have ha0 : (a : ZMod 29) ≠ 0 := by
    intro h0; rw [h0, zero_pow (by decide)] at hy29_eq; exact h29ny hy29_eq
  have hb0 : (b : ZMod 29) ≠ 0 := by
    intro h0; rw [h0, zero_pow (by decide)] at hx29_eq; exact h29nx hx29_eq
  have hc0 : (c : ZMod 29) = 0 := by
    rcases zmod29_pow7_sum_zero hsum29 with h1 | h1 | h1
    · exact absurd h1 ha0
    · exact absurd h1 hb0
    · exact neg_eq_zero.mp h1
  have hy_neg_x : (y : ZMod 29) = -(x : ZMod 29) := by
    rw [hc0, zero_pow (by decide)] at hxy29_eq
    exact eq_neg_of_add_eq_zero_right hxy29_eq
  have hγ29 : (γ : ZMod 29) ^ 7 = 7 * ((b : ZMod 29) ^ 6) ^ 7 := by
    have h1 := congrArg (Int.cast (R := ZMod 29)) hγ
    push_cast at h1
    rw [hy_neg_x] at h1
    have h2 : (x : ZMod 29) ^ 6 - (x : ZMod 29) ^ 5 * -(x : ZMod 29) +
        (x : ZMod 29) ^ 4 * (-(x : ZMod 29)) ^ 2 - (x : ZMod 29) ^ 3 * (-(x : ZMod 29)) ^ 3 +
        (x : ZMod 29) ^ 2 * (-(x : ZMod 29)) ^ 4 - (x : ZMod 29) * (-(x : ZMod 29)) ^ 5 +
        (-(x : ZMod 29)) ^ 6 = 7 * (x : ZMod 29) ^ 6 := by ring
    rw [h2, hx29_eq] at h1
    calc
      (γ : ZMod 29) ^ 7 = 7 * ((b : ZMod 29) ^ 7) ^ 6 := h1.symm
      _ = 7 * ((b : ZMod 29) ^ 6) ^ 7 := by ring
  have hγ_mem : (γ : ZMod 29) ^ 7 ∈ ([0, 1, 12, 17, 28] : List (ZMod 29)) := by
    rcases zmod29_pow7_mem (γ : ZMod 29) with h0 | hm
    · rw [h0]; decide
    · simp only [List.mem_cons] at hm ⊢; exact Or.inr hm
  have hb6_mem : ((b : ZMod 29) ^ 6) ^ 7 ∈ ([1, 12, 17, 28] : List (ZMod 29)) := by
    rcases zmod29_pow7_mem ((b : ZMod 29) ^ 6) with h0 | hm
    · exfalso
      have hb60 : (b : ZMod 29) ^ 6 = 0 := zmod29_pow7_eq_zero _ h0
      have hb70 : (b : ZMod 29) ^ 7 = 0 := by rw [pow_succ, hb60, zero_mul]
      exact hb0 (zmod29_pow7_eq_zero _ hb70)
    · exact hm
  exact zmod29_mul_seven_ne _ hγ_mem _ hb6_mem hγ29

private theorem flt7_case1 {x y z : ℤ}
    (hxy : IsCoprime x y) (hyz : IsCoprime y z) (hzx : IsCoprime z x)
    (h7x : ¬ (7 : ℤ) ∣ x) (h7y : ¬ (7 : ℤ) ∣ y) (h7z : ¬ (7 : ℤ) ∣ z)
    (heq : x ^ 7 + y ^ 7 + z ^ 7 = 0) : False := by
  have h29 := congrArg (Int.cast (R := ZMod 29)) heq
  push_cast at h29
  rcases zmod29_pow7_sum_zero h29 with hx0 | hy0 | hz0
  · exact flt7_case1_wlog hyz hzx hxy h7y h7z h7x
      ((ZMod.intCast_zmod_eq_zero_iff_dvd x 29).mp hx0) (by linarith only [heq])
  · exact flt7_case1_wlog hzx hxy hyz h7z h7x h7y
      ((ZMod.intCast_zmod_eq_zero_iff_dvd y 29).mp hy0) (by linarith only [heq])
  · exact flt7_case1_wlog hxy hyz hzx h7x h7y h7z
      ((ZMod.intCast_zmod_eq_zero_iff_dvd z 29).mp hz0) heq

-- Section 4: Case II Cauchy-Lame-Lebesgue reduction to no_q1 & main theorem

private theorem flt7_case2_wlog {x y z : ℤ}
    (hx : x ≠ 0) (hy : y ≠ 0) (hz : z ≠ 0)
    (hxy : IsCoprime x y) (hyz : IsCoprime y z) (hzx : IsCoprime z x)
    (h7z : (7 : ℤ) ∣ z) (heq : x ^ 7 + y ^ 7 + z ^ 7 = 0) : False := by
  have h7nx : ¬ (7 : ℤ) ∣ x := by
    intro h7x
    have h7g : 7 ∣ Int.gcd z x := Int.dvd_gcd h7z h7x
    rw [Int.isCoprime_iff_gcd_eq_one.mp hzx] at h7g
    omega
  have h7ny : ¬ (7 : ℤ) ∣ y := by
    intro h7y
    have h7g : 7 ∣ Int.gcd y z := Int.dvd_gcd h7y h7z
    rw [Int.isCoprime_iff_gcd_eq_one.mp hyz] at h7g
    omega
  have hyz_eq : y ^ 7 + z ^ 7 = (-x) ^ 7 := by
    have : (-x) ^ 7 = -(x ^ 7) := by ring
    linarith only [heq, this]
  have hzx_eq : z ^ 7 + x ^ 7 = (-y) ^ 7 := by
    have : (-y) ^ 7 = -(y ^ 7) := by ring
    linarith only [heq, this]
  have hxy_eq : x ^ 7 + y ^ 7 = (-z) ^ 7 := by
    have : (-z) ^ 7 = -(z ^ 7) := by ring
    linarith only [heq, this]
  obtain ⟨a, α, ha, _, haα⟩ := pow7_sum_factor_not7 hyz (fun h => h7nx (dvd_neg.mp h)) hyz_eq
  obtain ⟨b, β, hb, _, hbβ⟩ := pow7_sum_factor_not7 hzx (fun h => h7ny (dvd_neg.mp h)) hzx_eq
  obtain ⟨c, hc, h7cz⟩ := pow7_sum_factor_dvd7 hxy (dvd_neg.mpr h7z) hxy_eq
  have hax : a ∣ x := dvd_neg.mp ⟨α, haα.symm⟩
  have hby : b ∣ y := dvd_neg.mp ⟨β, hbβ.symm⟩
  have hcz : c ∣ z := dvd_trans (⟨7, by ring⟩ : c ∣ 7 * c) (dvd_neg.mp h7cz)
  have ha_ne : a ≠ 0 := fun h0 => hx (by rw [h0] at hax; exact zero_dvd_iff.mp hax)
  have hb_ne : b ≠ 0 := fun h0 => hy (by rw [h0] at hby; exact zero_dvd_iff.mp hby)
  have hc_ne : c ≠ 0 := fun h0 => hz (by rw [h0] at hcz; exact zero_dvd_iff.mp hcz)
  set r : ℤ := a * b * c
  have hr_ne : r ≠ 0 := mul_ne_zero (mul_ne_zero ha_ne hb_ne) hc_ne
  set S : ℤ := x + y + z
  set F : ℤ := (x + y) * (y + z) * (z + x)
  set P : ℤ := (x ^ 2 + y ^ 2 + z ^ 2 + x * y + y * z + z * x) ^ 2 + x * y * z * (x + y + z)
  set Q : ℤ := x ^ 2 + y ^ 2 + z ^ 2
  have hF_eq : F = 7 ^ 6 * r ^ 7 := by
    dsimp only [F, r]; rw [ha, hb, hc]; ring
  have hS7_id : S ^ 7 - (x ^ 7 + y ^ 7 + z ^ 7) = 7 * F * P := by
    dsimp only [S, F, P]; ring
  have hS7 : S ^ 7 = (7 * r) ^ 7 * P := by
    have h1 : S ^ 7 = 7 * F * P := by linarith only [hS7_id, heq]
    rw [h1, hF_eq]; ring
  have h7r_dvd_S : (7 * r) ∣ S := by
    have h1 : (7 * r) ^ 7 ∣ S ^ 7 := ⟨P, hS7⟩
    have h2 : (7 * r).natAbs ^ 7 ∣ S.natAbs ^ 7 := by
      rw [← Int.natAbs_pow, ← Int.natAbs_pow]
      exact int_dvd_iff_natAbs_dvd.mp h1
    exact int_dvd_iff_natAbs_dvd.mpr ((Nat.pow_dvd_pow_iff (by decide : 7 ≠ 0)).mp h2)
  obtain ⟨m, hm⟩ := h7r_dvd_S
  have hP_eq : P = m ^ 7 := by
    have h1 : (7 * r) ^ 7 * P = (7 * r) ^ 7 * m ^ 7 := by
      calc
        (7 * r) ^ 7 * P = S ^ 7 := hS7.symm
        _ = (7 * r * m) ^ 7 := by rw [hm]
        _ = (7 * r) ^ 7 * m ^ 7 := by ring
    exact mul_left_cancel₀ (pow_ne_zero 7 (mul_ne_zero (by decide) hr_ne)) h1
  have hP_pos : 0 < P := by
    have h16P : 16 * P = 3 * ((y + z) ^ 2 + (z + x) ^ 2 + (x + y) ^ 2) ^ 2 +
        4 * ((y + z) ^ 2 * (z + x) ^ 2 + (z + x) ^ 2 * (x + y) ^ 2 +
             (x + y) ^ 2 * (y + z) ^ 2) := by
      dsimp only [P]; ring
    have hyz_ne : y + z ≠ 0 := by rw [ha]; exact pow_ne_zero 7 ha_ne
    have hsq_pos : 0 < (y + z) ^ 2 := sq_pos_of_ne_zero hyz_ne
    nlinarith only [h16P, hsq_pos, sq_nonneg (z + x), sq_nonneg (x + y),
      sq_nonneg ((y + z) * (z + x)), sq_nonneg ((z + x) * (x + y)), sq_nonneg ((x + y) * (y + z))]
  have hm_pos : 0 < m := by
    by_contra hm_le
    have h1 : m ^ 7 ≤ 0 := by
      have h2 : m ^ 7 = m * (m ^ 2) ^ 3 := by ring
      rw [h2]
      have h3 : 0 ≤ (m ^ 2) ^ 3 := by positivity
      nlinarith only [hm_le, h3]
    linarith only [hP_pos, hP_eq, h1]
  have h2_sum : (2 : ℤ) ∣ x + y + z := by
    have h2 : ((x + y + z : ℤ) : ZMod 2) = 0 := by
      have h1 := congrArg (Int.cast (R := ZMod 2)) heq
      have hpow2 : ∀ t : ZMod 2, t ^ 7 = t := by decide
      push_cast at h1 ⊢
      rw [hpow2, hpow2, hpow2] at h1
      exact h1
    exact (ZMod.intCast_zmod_eq_zero_iff_dvd (x + y + z) 2).mp h2
  have hnot_all_even : ¬ ((2 : ℤ) ∣ x ∧ (2 : ℤ) ∣ y) := by
    rintro ⟨h2x, h2y⟩
    have h2g : 2 ∣ Int.gcd x y := Int.dvd_gcd h2x h2y
    rw [Int.isCoprime_iff_gcd_eq_one.mp hxy] at h2g
    exact absurd (Nat.le_of_dvd (by decide) h2g) (by decide)
  have hP_odd : ¬ (2 : ℤ) ∣ P := by
    intro h2P
    have hP0 : (P : ZMod 2) = 0 := (ZMod.intCast_zmod_eq_zero_iff_dvd P 2).mpr h2P
    have hS0 : ((x + y + z : ℤ) : ZMod 2) = 0 :=
      (ZMod.intCast_zmod_eq_zero_iff_dvd (x + y + z) 2).mpr h2_sum
    have hxy0 : ¬ ((x : ZMod 2) = 0 ∧ (y : ZMod 2) = 0) := by
      rintro ⟨hx0, hy0⟩
      exact hnot_all_even ⟨(ZMod.intCast_zmod_eq_zero_iff_dvd x 2).mp hx0,
        (ZMod.intCast_zmod_eq_zero_iff_dvd y 2).mp hy0⟩
    have hchk : ∀ u v t : ZMod 2, u + v + t = 0 → ¬ (u = 0 ∧ v = 0) →
        (u ^ 2 + v ^ 2 + t ^ 2 + u * v + v * t + t * u) ^ 2 + u * v * t * (u + v + t) ≠ 0 := by
      decide
    dsimp only [P] at hP0
    push_cast at hP0 hS0
    exact hchk (x : ZMod 2) (y : ZMod 2) (z : ZMod 2) hS0 hxy0 hP0
  have h2nm : ¬ (2 : ℤ) ∣ m := fun h2m => hP_odd (by rw [hP_eq]; exact dvd_pow h2m (by decide))
  have h2F : (2 : ℤ) ∣ F := by
    apply (ZMod.intCast_zmod_eq_zero_iff_dvd F 2).mp
    have hS0 : ((x + y + z : ℤ) : ZMod 2) = 0 :=
      (ZMod.intCast_zmod_eq_zero_iff_dvd (x + y + z) 2).mpr h2_sum
    have hchk : ∀ u v t : ZMod 2, u + v + t = 0 → (u + v) * (v + t) * (t + u) = 0 := by decide
    dsimp only [F]
    push_cast at hS0 ⊢
    exact hchk (x : ZMod 2) (y : ZMod 2) (z : ZMod 2) hS0
  have h2r : (2 : ℤ) ∣ r := by
    rw [hF_eq] at h2F
    have h2p : Prime (2 : ℤ) := Int.prime_iff_natAbs_prime.mpr Nat.prime_two
    rcases h2p.dvd_or_dvd h2F with h27 | h2r7
    · exfalso
      have : 2 ∣ 7 ^ 6 := Int.ofNat_dvd.mp h27
      exact absurd this (by decide)
    · exact h2p.dvd_of_dvd_pow h2r7
  have hP_mod_prime : ∀ p : ℕ, p.Prime → ∀ u v t : ℤ,
      (p : ℤ) ∣ u → (p : ℤ) ∣ v + t → ¬ (p : ℤ) ∣ t →
      ¬ (p : ℤ) ∣ (u ^ 2 + v ^ 2 + t ^ 2 + u * v + v * t + t * u) ^ 2 + u * v * t * (u + v + t) := by
    intro p hp u v t hpu hpvt hpnt hpP
    obtain ⟨k, hk⟩ := hpu
    obtain ⟨l, hl⟩ := hpvt
    have hv_eq : v = (p : ℤ) * l - t := by linarith only [hl]
    have hcong : (p : ℤ) ∣ ((u ^ 2 + v ^ 2 + t ^ 2 + u * v + v * t + t * u) ^ 2 +
        u * v * t * (u + v + t)) - t ^ 4 := by
      set M : ℤ := (p : ℤ) * k ^ 2 + (p : ℤ) * k * l + (p : ℤ) * l ^ 2 - l * t
      refine ⟨2 * t ^ 2 * M + (p : ℤ) * M ^ 2 + k * v * t * (u + v + t), ?_⟩
      dsimp only [M]
      rw [hk, hv_eq]
      ring
    have hpt4 : (p : ℤ) ∣ t ^ 4 := by
      have h1 := dvd_sub hpP hcong
      simpa [sub_sub_cancel] using h1
    have hp_int : Prime (p : ℤ) := Int.prime_iff_natAbs_prime.mpr (by simpa using hp)
    exact hpnt (hp_int.dvd_of_dvd_pow hpt4)
  have hcop_m_7r : IsCoprime m (7 * r) := by
    apply int_isCoprime_of_no_prime_dvd
    intro p hp hpm hp7r
    have hp_int : Prime (p : ℤ) := Int.prime_iff_natAbs_prime.mpr (by simpa using hp)
    have hpP : (p : ℤ) ∣ P := by rw [hP_eq]; exact dvd_pow hpm (by decide)
    have hp_split : (p : ℤ) ∣ 7 ∨ (p : ℤ) ∣ a ∨ (p : ℤ) ∣ b ∨ (p : ℤ) ∣ c := by
      dsimp only [r] at hp7r
      rcases hp_int.dvd_or_dvd hp7r with h7 | habc
      · exact Or.inl h7
      rcases hp_int.dvd_or_dvd habc with hab | hc'
      · rcases hp_int.dvd_or_dvd hab with ha' | hb'
        · exact Or.inr (Or.inl ha')
        · exact Or.inr (Or.inr (Or.inl hb'))
      · exact Or.inr (Or.inr (Or.inr hc'))
    rcases hp_split with hp7 | hpa | hpb | hpc
    · have hp_eq7 : p = 7 := (Nat.prime_dvd_prime_iff_eq hp (by decide)).mp (Int.ofNat_dvd.mp hp7)
      rw [hp_eq7] at hpP
      have h7xy : (7 : ℤ) ∣ x + y := by rw [hc]; exact ⟨7 ^ 5 * c ^ 7, by ring⟩
      have hP_perm : P = (z ^ 2 + x ^ 2 + y ^ 2 + z * x + x * y + y * z) ^ 2 +
          z * x * y * (z + x + y) := by dsimp only [P]; ring
      rw [hP_perm] at hpP
      exact hP_mod_prime 7 (by decide) z x y h7z h7xy h7ny hpP
    · have hpx : (p : ℤ) ∣ x := dvd_trans hpa hax
      have hpyz : (p : ℤ) ∣ y + z := by rw [ha]; exact dvd_pow hpa (by decide)
      have hpnz : ¬ (p : ℤ) ∣ z := by
        intro hpz
        have hpg : p ∣ Int.gcd z x := Int.dvd_gcd hpz hpx
        rw [Int.isCoprime_iff_gcd_eq_one.mp hzx] at hpg
        exact hp.ne_one (Nat.eq_one_of_dvd_one hpg)
      exact hP_mod_prime p hp x y z hpx hpyz hpnz hpP
    · have hpy : (p : ℤ) ∣ y := dvd_trans hpb hby
      have hpzx : (p : ℤ) ∣ z + x := by rw [hb]; exact dvd_pow hpb (by decide)
      have hpnx : ¬ (p : ℤ) ∣ x := by
        intro hpx
        have hpg : p ∣ Int.gcd x y := Int.dvd_gcd hpx hpy
        rw [Int.isCoprime_iff_gcd_eq_one.mp hxy] at hpg
        exact hp.ne_one (Nat.eq_one_of_dvd_one hpg)
      have hP_perm : P = (y ^ 2 + z ^ 2 + x ^ 2 + y * z + z * x + x * y) ^ 2 +
          y * z * x * (y + z + x) := by dsimp only [P]; ring
      rw [hP_perm] at hpP
      exact hP_mod_prime p hp y z x hpy hpzx hpnx hpP
    · have hpz : (p : ℤ) ∣ z := dvd_trans hpc hcz
      have hpxy : (p : ℤ) ∣ x + y := by
        rw [hc]; exact dvd_mul_of_dvd_right (dvd_pow hpc (by decide)) (7 ^ 6)
      have hpny : ¬ (p : ℤ) ∣ y := by
        intro hpy
        have hpg : p ∣ Int.gcd y z := Int.dvd_gcd hpy hpz
        rw [Int.isCoprime_iff_gcd_eq_one.mp hyz] at hpg
        exact hp.ne_one (Nat.eq_one_of_dvd_one hpg)
      have hP_perm : P = (z ^ 2 + x ^ 2 + y ^ 2 + z * x + x * y + y * z) ^ 2 +
          z * x * y * (z + x + y) := by dsimp only [P]; ring
      rw [hP_perm] at hpP
      exact hP_mod_prime p hp z x y hpz hpxy hpny hpP
  have h4P_id : 4 * P = Q ^ 2 + 3 * S ^ 4 - 4 * S * F := by
    dsimp only [P, Q, S, F]; ring
  set R : ℤ := 4 * m ^ 6 - 3 * 7 ^ 4 * m ^ 3 * r ^ 4 + 4 * 7 ^ 7 * r ^ 8
  have hQ2_eq : m * R = Q ^ 2 := by
    dsimp only [R]
    rw [hP_eq, hm, hF_eq] at h4P_id
    linear_combination h4P_id
  have hR_pos : 0 < R := by
    have h16R : 16 * R = (8 * m ^ 3 - 3 * 7 ^ 4 * r ^ 4) ^ 2 + 7 ^ 7 * r ^ 8 := by
      dsimp only [R]; ring
    have hr8_pos : 0 < r ^ 8 := by
      have : r ^ 8 = (r ^ 4) ^ 2 := by ring
      rw [this]; exact sq_pos_of_ne_zero (pow_ne_zero 4 hr_ne)
    nlinarith only [h16R, hr8_pos, sq_nonneg (8 * m ^ 3 - 3 * 7 ^ 4 * r ^ 4)]
  have hQ_nonneg : 0 ≤ Q := by dsimp only [Q]; positivity
  have hm_cast : (m.toNat : ℤ) = m := Int.toNat_of_nonneg (le_of_lt hm_pos)
  have hR_cast : (R.toNat : ℤ) = R := Int.toNat_of_nonneg (le_of_lt hR_pos)
  have hQ_cast : (Q.toNat : ℤ) = Q := Int.toNat_of_nonneg hQ_nonneg
  have hmR_nat : m.toNat * R.toNat = Q.toNat ^ 2 := by
    have h1 : ((m.toNat * R.toNat : ℕ) : ℤ) = ((Q.toNat ^ 2 : ℕ) : ℤ) := by
      push_cast; rw [hm_cast, hR_cast, hQ_cast]; exact hQ2_eq
    exact Int.ofNat.inj h1
  have hmR_cop : m.toNat.Coprime R.toNat := by
    apply nat_coprime_of_no_prime_dvd
    intro p hp hpm hpR
    have hp_int : Prime (p : ℤ) := Int.prime_iff_natAbs_prime.mpr (by simpa using hp)
    have hpm' : (p : ℤ) ∣ m := by rw [← hm_cast]; exact Int.ofNat_dvd.mpr hpm
    have hpR' : (p : ℤ) ∣ R := by rw [← hR_cast]; exact Int.ofNat_dvd.mpr hpR
    have hp_tail : (p : ℤ) ∣ 4 * 7 ^ 7 * r ^ 8 := by
      have hrest : (p : ℤ) ∣ 4 * m ^ 6 - 3 * 7 ^ 4 * m ^ 3 * r ^ 4 :=
        dvd_sub (dvd_mul_of_dvd_right (dvd_pow hpm' (by decide : 6 ≠ 0)) 4)
          (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (dvd_pow hpm' (by decide : 3 ≠ 0)) _) _)
      have h1 := dvd_sub hpR' hrest
      have h2 : R - (4 * m ^ 6 - 3 * 7 ^ 4 * m ^ 3 * r ^ 4) = 4 * 7 ^ 7 * r ^ 8 := by
        dsimp only [R]; ring
      rwa [h2] at h1
    have hp_2_or_7r : p = 2 ∨ (p : ℤ) ∣ 7 * r := by
      rcases hp_int.dvd_or_dvd hp_tail with hp47 | hpr8
      · rcases hp_int.dvd_or_dvd hp47 with hp4 | hp77
        · have hp22 : p ∣ 4 := Int.ofNat_dvd.mp hp4
          rw [show (4 : ℕ) = 2 ^ 2 by decide] at hp22
          exact Or.inl ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp (hp.dvd_of_dvd_pow hp22))
        · have hp7 : (p : ℤ) ∣ 7 := hp_int.dvd_of_dvd_pow hp77
          exact Or.inr (dvd_mul_of_dvd_left hp7 r)
      · exact Or.inr (dvd_mul_of_dvd_right (hp_int.dvd_of_dvd_pow hpr8) 7)
    rcases hp_2_or_7r with rfl | hp7r
    · exact h2nm hpm'
    · have hpg : p ∣ Int.gcd m (7 * r) := Int.dvd_gcd hpm' hp7r
      rw [Int.isCoprime_iff_gcd_eq_one.mp hcop_m_7r] at hpg
      exact hp.ne_one (Nat.eq_one_of_dvd_one hpg)
  obtain ⟨u, v, hu, hv, _, _⟩ := nat_coprime_mul_eq_pow (by decide : 0 < 2) hmR_cop hmR_nat
  have hm_u2 : m = (u : ℤ) ^ 2 := by rw [← hm_cast, hu]; push_cast; rfl
  have hR_v2 : R = (v : ℤ) ^ 2 := by rw [← hR_cast, hv]; push_cast; rfl
  obtain ⟨r1, hr1⟩ := h2r
  have hr1_ne : r1 ≠ 0 := fun h0 => hr_ne (by rw [hr1, h0]; ring)
  have hR_4 : (v : ℤ) ^ 2 = 4 * ((u : ℤ) ^ 12 - 12 * 7 ^ 4 * (u : ℤ) ^ 6 * r1 ^ 4 +
      256 * 7 ^ 7 * r1 ^ 8) := by
    rw [← hR_v2]; dsimp only [R]; rw [hm_u2, hr1]; ring
  have h2v : 2 ∣ v := by
    have h2p : Prime (2 : ℤ) := Int.prime_iff_natAbs_prime.mpr Nat.prime_two
    exact Int.ofNat_dvd.mp (h2p.dvd_of_dvd_pow (n := 2) ⟨2 * ((u : ℤ) ^ 12 -
      12 * 7 ^ 4 * (u : ℤ) ^ 6 * r1 ^ 4 + 256 * 7 ^ 7 * r1 ^ 8), by linarith only [hR_4]⟩)
  obtain ⟨v1, hv1⟩ := h2v
  set A : ℕ := u ^ 3
  set B : ℕ := 14 * r1.natAbs ^ 2
  have hB_pos : 0 < B := by
    have h1 : 0 < r1.natAbs := Int.natAbs_pos.mpr hr1_ne
    dsimp only [B]; positivity
  have hQ1 : (v1 : ℤ) ^ 2 = (A : ℤ) ^ 4 - 147 * (A : ℤ) ^ 2 * (B : ℤ) ^ 2 + 5488 * (B : ℤ) ^ 4 := by
    have hv_cast : (v : ℤ) = 2 * (v1 : ℤ) := by rw [hv1]; push_cast; ring
    have hA_cast : (A : ℤ) = (u : ℤ) ^ 3 := by dsimp only [A]; push_cast; rfl
    have hB_cast : (B : ℤ) = 14 * r1 ^ 2 := by
      dsimp only [B]; push_cast; rw [sq_abs]
    rw [hv_cast] at hR_4
    rw [hA_cast, hB_cast]
    have h1 : 4 * (v1 : ℤ) ^ 2 = 4 * (((u : ℤ) ^ 3) ^ 4 - 147 * ((u : ℤ) ^ 3) ^ 2 * (14 * r1 ^ 2) ^ 2 +
        5488 * (14 * r1 ^ 2) ^ 4) := by
      linear_combination hR_4
    linarith only [h1]
  have hAB_cop : A.Coprime B := by
    apply nat_coprime_of_no_prime_dvd
    intro p hp hpA hpB
    have hpu : p ∣ u := hp.dvd_of_dvd_pow hpA
    have hpm : (p : ℤ) ∣ m := by
      rw [hm_u2]; exact dvd_pow (Int.ofNat_dvd.mpr hpu) (by decide : 2 ≠ 0)
    dsimp only [B] at hpB
    rcases hp.dvd_mul.mp hpB with hp14 | hpr12
    · have hp27 : p ∣ 2 * 7 := hp14
      rcases hp.dvd_mul.mp hp27 with hp2 | hp7
      · have hp_eq2 : p = 2 := (Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp hp2
        rw [hp_eq2] at hpm
        exact h2nm hpm
      · have hp_eq7 : p = 7 := (Nat.prime_dvd_prime_iff_eq hp (by decide)).mp hp7
        rw [hp_eq7] at hpm
        have hpg : 7 ∣ Int.gcd m (7 * r) := Int.dvd_gcd hpm ⟨r, rfl⟩
        rw [Int.isCoprime_iff_gcd_eq_one.mp hcop_m_7r] at hpg
        exact absurd (Nat.le_of_dvd (by decide) hpg) (by decide)
    · have hpr1 : p ∣ r1.natAbs := hp.dvd_of_dvd_pow hpr12
      have hpr1_int : (p : ℤ) ∣ r1 := int_dvd_iff_natAbs_dvd.mpr (by simpa using hpr1)
      have hp7r : (p : ℤ) ∣ 7 * r := by
        rw [hr1]; exact dvd_mul_of_dvd_right (dvd_mul_of_dvd_right hpr1_int 2) 7
      have hpg : p ∣ Int.gcd m (7 * r) := Int.dvd_gcd hpm hp7r
      rw [Int.isCoprime_iff_gcd_eq_one.mp hcop_m_7r] at hpg
      exact hp.ne_one (Nat.eq_one_of_dvd_one hpg)
  exact no_q1 B v1 A hB_pos hAB_cop hQ1

private theorem flt7_int {x y z : ℤ} (hx : x ≠ 0) (hy : y ≠ 0) (hz : z ≠ 0)
    (hxy : IsCoprime x y) (heq : x ^ 7 + y ^ 7 + z ^ 7 = 0) : False := by
  have hyz : IsCoprime y z := by
    apply int_isCoprime_of_no_prime_dvd
    intro p hp hpy hpz
    have hp_int : Prime (p : ℤ) := Int.prime_iff_natAbs_prime.mpr (by simpa using hp)
    have hpx7 : (p : ℤ) ∣ x ^ 7 := by
      have h1 : x ^ 7 = -(y ^ 7 + z ^ 7) := by linarith only [heq]
      rw [h1]
      exact dvd_neg.mpr (dvd_add (dvd_pow hpy (by decide)) (dvd_pow hpz (by decide)))
    have hpx : (p : ℤ) ∣ x := hp_int.dvd_of_dvd_pow hpx7
    have hpg : p ∣ Int.gcd x y := Int.dvd_gcd hpx hpy
    rw [Int.isCoprime_iff_gcd_eq_one.mp hxy] at hpg
    exact hp.ne_one (Nat.eq_one_of_dvd_one hpg)
  have hzx : IsCoprime z x := by
    apply int_isCoprime_of_no_prime_dvd
    intro p hp hpz hpx
    have hp_int : Prime (p : ℤ) := Int.prime_iff_natAbs_prime.mpr (by simpa using hp)
    have hpy7 : (p : ℤ) ∣ y ^ 7 := by
      have h1 : y ^ 7 = -(z ^ 7 + x ^ 7) := by linarith only [heq]
      rw [h1]
      exact dvd_neg.mpr (dvd_add (dvd_pow hpz (by decide)) (dvd_pow hpx (by decide)))
    have hpy : (p : ℤ) ∣ y := hp_int.dvd_of_dvd_pow hpy7
    have hpg : p ∣ Int.gcd x y := Int.dvd_gcd hpx hpy
    rw [Int.isCoprime_iff_gcd_eq_one.mp hxy] at hpg
    exact hp.ne_one (Nat.eq_one_of_dvd_one hpg)
  by_cases h7z : (7 : ℤ) ∣ z
  · exact flt7_case2_wlog hx hy hz hxy hyz hzx h7z heq
  by_cases h7y : (7 : ℤ) ∣ y
  · exact flt7_case2_wlog hz hx hy hzx hxy hyz h7y (by linarith only [heq])
  by_cases h7x : (7 : ℤ) ∣ x
  · exact flt7_case2_wlog hy hz hx hyz hzx hxy h7x (by linarith only [heq])
  exact flt7_case1 hxy hyz hzx h7x h7y h7z heq

private theorem flt7_theorem : FermatLastTheoremFor 7 := by
  intro a b c ha hb hc heq
  set d := Nat.gcd a b
  have hd_pos : 0 < d := Nat.gcd_pos_of_pos_left b (Nat.pos_of_ne_zero ha)
  have hda : d ∣ a := Nat.gcd_dvd_left a b
  have hdb : d ∣ b := Nat.gcd_dvd_right a b
  have hdc7 : d ^ 7 ∣ c ^ 7 := by
    rw [← heq]
    exact dvd_add (pow_dvd_pow_of_dvd hda 7) (pow_dvd_pow_of_dvd hdb 7)
  have hdc : d ∣ c := (Nat.pow_dvd_pow_iff (by decide : 7 ≠ 0)).mp hdc7
  obtain ⟨a', ha'⟩ := hda
  obtain ⟨b', hb'⟩ := hdb
  obtain ⟨c', hc'⟩ := hdc
  have ha'_ne : a' ≠ 0 := fun h0 => ha (by rw [ha', h0, mul_zero])
  have hb'_ne : b' ≠ 0 := fun h0 => hb (by rw [hb', h0, mul_zero])
  have hc'_ne : c' ≠ 0 := fun h0 => hc (by rw [hc', h0, mul_zero])
  have heq' : a' ^ 7 + b' ^ 7 = c' ^ 7 := by
    have hd7_pos : 0 < d ^ 7 := pow_pos hd_pos 7
    have hmul : d ^ 7 * (a' ^ 7 + b' ^ 7) = d ^ 7 * c' ^ 7 := by
      calc
        d ^ 7 * (a' ^ 7 + b' ^ 7) = (d * a') ^ 7 + (d * b') ^ 7 := by
          rw [mul_pow, mul_pow, mul_add]
        _ = a ^ 7 + b ^ 7 := by rw [← ha', ← hb']
        _ = c ^ 7 := heq
        _ = (d * c') ^ 7 := by rw [hc']
        _ = d ^ 7 * c' ^ 7 := by rw [mul_pow]
    exact Nat.eq_of_mul_eq_mul_left hd7_pos hmul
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
  have heqZ : (a' : ℤ) ^ 7 + (b' : ℤ) ^ 7 + (-(c' : ℤ)) ^ 7 = 0 := by
    have h1 : (a' : ℤ) ^ 7 + (b' : ℤ) ^ 7 = (c' : ℤ) ^ 7 := by exact_mod_cast heq'
    have h2 : (-(c' : ℤ)) ^ 7 = -(c' : ℤ) ^ 7 := by ring
    linarith only [h1, h2]
  exact flt7_int (by exact_mod_cast ha'_ne) (by exact_mod_cast hb'_ne)
    (by intro h0; exact hc'_ne (by omega)) hcopZ heqZ

-- Section 9: Clean-room Barlow-Abel p-th power factorizations and p-adic congruences

private theorem barlow_cofactor_add_int {p : ℕ} (hodd : Odd p) (y z : ℤ) :
    ∃ φ : ℤ, y ^ p + z ^ p = (y + z) * φ ∧ (y + z) ∣ φ - (p : ℤ) * y ^ (p - 1) := by
  refine ⟨∑ i ∈ Finset.range p, y ^ i * (-z) ^ (p - 1 - i), ?_, ?_⟩
  · have h := geom_sum₂_mul y (-z) p
    rw [Odd.neg_pow hodd z, sub_neg_eq_add, sub_neg_eq_add] at h
    linear_combination (-1 : ℤ) * h
  · have hsum : (∑ i ∈ Finset.range p, y ^ i * (-z) ^ (p - 1 - i)) - (p : ℤ) * y ^ (p - 1)
        = ∑ i ∈ Finset.range p, (y ^ i * (-z) ^ (p - 1 - i) - y ^ (p - 1)) := by
      rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    rw [hsum]
    apply Finset.dvd_sum
    intro i hi
    have hi' : i < p := Finset.mem_range.mp hi
    have hpow : y ^ (p - 1) = y ^ i * y ^ (p - 1 - i) := by
      rw [← pow_add]
      congr 1
      omega
    rw [hpow, ← mul_sub]
    have h1 : (-z) - y ∣ (-z) ^ (p - 1 - i) - y ^ (p - 1 - i) := sub_dvd_pow_sub_pow _ _ _
    have h2 : y + z ∣ (-z) - y := ⟨-1, by ring⟩
    exact Dvd.dvd.mul_left (h2.trans h1) _

private theorem barlow_cofactor_sub_int {p : ℕ} (x y : ℤ) :
    ∃ φ : ℤ, x ^ p - y ^ p = (x - y) * φ ∧ (x - y) ∣ φ - (p : ℤ) * y ^ (p - 1) := by
  refine ⟨∑ i ∈ Finset.range p, x ^ i * y ^ (p - 1 - i), ?_, ?_⟩
  · have h := geom_sum₂_mul x y p
    linear_combination h.symm
  · have hsum : (∑ i ∈ Finset.range p, x ^ i * y ^ (p - 1 - i)) - (p : ℤ) * y ^ (p - 1)
        = ∑ i ∈ Finset.range p, (x ^ i * y ^ (p - 1 - i) - y ^ (p - 1)) := by
      rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    rw [hsum]
    apply Finset.dvd_sum
    intro i hi
    have hi' : i < p := Finset.mem_range.mp hi
    have hpow : y ^ (p - 1) = y ^ i * y ^ (p - 1 - i) := by
      rw [← pow_add]
      congr 1
      omega
    rw [hpow, ← sub_mul]
    exact Dvd.dvd.mul_right (sub_dvd_pow_sub_pow x y i) _

private theorem barlow_add_pow {p a b c : ℕ} (hp : p.Prime) (hodd : Odd p)
    (ha : 0 < a) (hb : 0 < b) (hab : a.Coprime b)
    (hpc : ¬ p ∣ c) (heq : a ^ p + b ^ p = c ^ p) :
    ∃ s : ℕ, 0 < s ∧ a + b = s ^ p ∧ s ∣ c := by
  have hdvd : a + b ∣ a ^ p + b ^ p := hodd.nat_add_dvd_pow_add_pow a b
  set Q : ℕ := (a ^ p + b ^ p) / (a + b)
  have hmul : (a + b) * Q = c ^ p := by
    rw [← heq]
    exact Nat.mul_div_cancel' hdvd
  have hcop : (a + b).Coprime Q := by
    apply nat_coprime_of_no_prime_dvd
    intro q hq hqs hqQ
    obtain ⟨φ, hφ_eq, hφ_mod⟩ := barlow_cofactor_add_int hodd (a : ℤ) (b : ℤ)
    have hmul_int : ((a : ℤ) + (b : ℤ)) * (Q : ℤ) = (a : ℤ) ^ p + (b : ℤ) ^ p := by
      have h1 : ((a + b : ℕ) : ℤ) * (Q : ℤ) = ((a ^ p + b ^ p : ℕ) : ℤ) := by
        exact_mod_cast Nat.mul_div_cancel' hdvd
      push_cast at h1
      exact h1
    have hφ_is_Q : φ = (Q : ℤ) := by
      have hne : (a : ℤ) + (b : ℤ) ≠ 0 := by omega
      exact mul_left_cancel₀ hne (by linarith only [hφ_eq, hmul_int])
    rw [hφ_is_Q] at hφ_mod
    have hqs_Z : (q : ℤ) ∣ (a : ℤ) + (b : ℤ) := by exact_mod_cast hqs
    have hqQ_Z : (q : ℤ) ∣ (Q : ℤ) := by exact_mod_cast hqQ
    have hq_pa_Z : (q : ℤ) ∣ (p : ℤ) * (a : ℤ) ^ (p - 1) := by
      have hsub := dvd_sub hqQ_Z (dvd_trans hqs_Z hφ_mod)
      rwa [sub_sub_cancel] at hsub
    have hq_pa : q ∣ p * a ^ (p - 1) := by exact_mod_cast hq_pa_Z
    rcases hq.dvd_mul.mp hq_pa with hqp | hqa_pow
    · have hq_eq : q = p := (Nat.prime_dvd_prime_iff_eq hq hp).mp hqp
      rw [hq_eq] at hqs
      have hpc_pow : p ∣ c ^ p := by rw [← hmul]; exact dvd_mul_of_dvd_left hqs Q
      exact hpc (hp.dvd_of_dvd_pow hpc_pow)
    · have hqa : q ∣ a := hq.dvd_of_dvd_pow hqa_pow
      have hqb : q ∣ b := by
        obtain ⟨x, hx⟩ := hqa
        obtain ⟨y, hy⟩ := hqs
        have hxy : x ≤ y := Nat.le_of_mul_le_mul_left (show q * x ≤ q * y by omega) hq.pos
        obtain ⟨z, hz⟩ := Nat.exists_eq_add_of_le hxy
        exact ⟨z, by rw [hz, mul_add] at hy; omega⟩
      have hqg : q ∣ a.gcd b := Nat.dvd_gcd hqa hqb
      rw [hab.gcd_eq_one] at hqg
      exact hq.ne_one (Nat.eq_one_of_dvd_one hqg)
  obtain ⟨s, hs⟩ := exists_eq_pow_of_mul_eq_pow (Nat.isUnit_iff.mpr hcop.gcd_eq_one) hmul
  have hs_pos : 0 < s := by
    by_contra h0
    have hs0 : s = 0 := by omega
    rw [hs0, zero_pow hp.ne_zero] at hs
    omega
  have hsc : s ∣ c := by
    have hsp : s ^ p ∣ c ^ p := by rw [← hs, ← hmul]; exact dvd_mul_right (a + b) Q
    exact (Nat.pow_dvd_pow_iff hp.ne_zero).mp hsp
  exact ⟨s, hs_pos, hs, hsc⟩

private theorem barlow_sub_pow {p a b c : ℕ} (hp : p.Prime)
    (hb : 0 < b) (hac : a.Coprime c) (hpb : ¬ p ∣ b) (heq : a ^ p + b ^ p = c ^ p) :
    ∃ v : ℕ, 0 < v ∧ c = a + v ^ p ∧ v ∣ b := by
  have hac_lt : a < c := by
    have h1 : a ^ p < c ^ p := by
      have hb_pos : 0 < b ^ p := pow_pos hb p
      omega
    exact (Nat.pow_lt_pow_iff_left hp.ne_zero).mp h1
  set d : ℕ := c - a
  have hd_pos : 0 < d := by omega
  have hca : c = a + d := by omega
  have hsub_nat : c ^ p - a ^ p = b ^ p := by omega
  have hd_dvd_bp : d ∣ b ^ p := by
    rw [← hsub_nat]
    exact Nat.sub_dvd_pow_sub_pow c a p
  set Q : ℕ := b ^ p / d
  have hmul : d * Q = b ^ p := Nat.mul_div_cancel' hd_dvd_bp
  have hcop : d.Coprime Q := by
    apply nat_coprime_of_no_prime_dvd
    intro q hq hqd hqQ
    obtain ⟨φ, hφ_eq, hφ_mod⟩ := barlow_cofactor_sub_int (p := p) (c : ℤ) (a : ℤ)
    have hca_Z : (c : ℤ) - (a : ℤ) = (d : ℤ) := by omega
    have hmul_int : (d : ℤ) * (Q : ℤ) = (c : ℤ) ^ p - (a : ℤ) ^ p := by
      have h1 : ((d * Q : ℕ) : ℤ) = ((b ^ p : ℕ) : ℤ) := by exact_mod_cast hmul
      have h2 : (a : ℤ) ^ p + (b : ℤ) ^ p = (c : ℤ) ^ p := by exact_mod_cast heq
      push_cast at h1
      linarith only [h1, h2]
    rw [hca_Z] at hφ_eq hφ_mod
    have hφ_is_Q : φ = (Q : ℤ) := by
      have hne : (d : ℤ) ≠ 0 := by omega
      exact mul_left_cancel₀ hne (by linarith only [hφ_eq, hmul_int])
    rw [hφ_is_Q] at hφ_mod
    have hqd_Z : (q : ℤ) ∣ (d : ℤ) := by exact_mod_cast hqd
    have hqQ_Z : (q : ℤ) ∣ (Q : ℤ) := by exact_mod_cast hqQ
    have hq_pa_Z : (q : ℤ) ∣ (p : ℤ) * (a : ℤ) ^ (p - 1) := by
      have hsub := dvd_sub hqQ_Z (dvd_trans hqd_Z hφ_mod)
      rwa [sub_sub_cancel] at hsub
    have hq_pa : q ∣ p * a ^ (p - 1) := by exact_mod_cast hq_pa_Z
    rcases hq.dvd_mul.mp hq_pa with hqp | hqa_pow
    · have hq_eq : q = p := (Nat.prime_dvd_prime_iff_eq hq hp).mp hqp
      rw [hq_eq] at hqd
      have hpb_pow : p ∣ b ^ p := by rw [← hmul]; exact dvd_mul_of_dvd_left hqd Q
      exact hpb (hp.dvd_of_dvd_pow hpb_pow)
    · have hqa : q ∣ a := hq.dvd_of_dvd_pow hqa_pow
      have hqc : q ∣ c := by rw [hca]; exact dvd_add hqa hqd
      have hqg : q ∣ a.gcd c := Nat.dvd_gcd hqa hqc
      rw [hac.gcd_eq_one] at hqg
      exact hq.ne_one (Nat.eq_one_of_dvd_one hqg)
  obtain ⟨v, hv⟩ := exists_eq_pow_of_mul_eq_pow (Nat.isUnit_iff.mpr hcop.gcd_eq_one) hmul
  have hv_pos : 0 < v := by
    by_contra h0
    have hv0 : v = 0 := by omega
    rw [hv0, zero_pow hp.ne_zero] at hv
    omega
  have hvb : v ∣ b := by
    have hvp : v ^ p ∣ b ^ p := by rw [← hv, ← hmul]; exact dvd_mul_right d Q
    exact (Nat.pow_dvd_pow_iff hp.ne_zero).mp hvp
  exact ⟨v, hv_pos, by rw [hca, hv], hvb⟩

private theorem p_dvd_add_of_dvd_c {p a b c : ℕ} (hp : p.Prime)
    (hpc : p ∣ c) (heq : a ^ p + b ^ p = c ^ p) : p ∣ a + b := by
  have : Fact p.Prime := ⟨hp⟩
  have h0 : ((a ^ p + b ^ p : ℕ) : ZMod p) = 0 := by
    rw [heq]
    exact (ZMod.natCast_eq_zero_iff (c ^ p) p).mpr (dvd_pow hpc hp.ne_zero)
  push_cast at h0
  rw [ZMod.pow_card, ZMod.pow_card] at h0
  have hs0 : ((a + b : ℕ) : ZMod p) = 0 := by push_cast; exact h0
  exact (ZMod.natCast_eq_zero_iff (a + b) p).mp hs0

private theorem p_dvd_sub_of_dvd_a {p a b c : ℕ} (hp : p.Prime)
    (ha : 0 < a) (hpa : p ∣ a) (heq : a ^ p + b ^ p = c ^ p) : b < c ∧ p ∣ c - b := by
  have hbc : b < c := by
    have h1 : b ^ p < c ^ p := by
      have ha_pos : 0 < a ^ p := pow_pos ha p
      omega
    exact (Nat.pow_lt_pow_iff_left hp.ne_zero).mp h1
  have : Fact p.Prime := ⟨hp⟩
  have h0 : ((a ^ p + b ^ p : ℕ) : ZMod p) = ((c ^ p : ℕ) : ZMod p) := congrArg _ heq
  push_cast at h0
  rw [ZMod.pow_card, ZMod.pow_card, ZMod.pow_card] at h0
  have ha0 : (a : ZMod p) = 0 := (ZMod.natCast_eq_zero_iff a p).mpr hpa
  rw [ha0, zero_add] at h0
  have hsub0 : ((c - b : ℕ) : ZMod p) = 0 := by
    rw [Nat.cast_sub (le_of_lt hbc), h0, sub_self]
  exact ⟨hbc, (ZMod.natCast_eq_zero_iff (c - b) p).mp hsub0⟩

end Helpers

theorem main : H1 → H2 → OMA.R_BealConjecture_beal_conjecture_R1_H1_R1_H1_R1.H2 := by
  intro h1 h2 p a b c hp hp5 ha hb hc hab hpabc heq
  by_cases hp_eq5 : p = 5
  · rw [hp_eq5] at heq
    exact flt5_theorem a b c (by omega) (by omega) (by omega) heq
  by_cases hp_eq7 : p = 7
  · rw [hp_eq7] at heq
    exact flt7_theorem a b c (by omega) (by omega) (by omega) heq
  have hp11 : 11 ≤ p := by
    by_contra hlt
    have hcases : p = 6 ∨ p = 8 ∨ p = 9 ∨ p = 10 := by omega
    rcases hcases with rfl | rfl | rfl | rfl <;> exact absurd hp (by decide)
  have hodd : Odd p := hp.odd_of_ne_two (by omega)
  obtain ⟨hac, hbc⟩ := coprime_third_pow hp.ne_zero hab heq
  have h2abc : 2 ∣ a * b * c := by
    by_contra hnot2
    have ha_odd : a % 2 = 1 := by
      by_contra h0
      exact hnot2 (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left ⟨a / 2, by omega⟩ b) c)
    have hb_odd : b % 2 = 1 := by
      by_contra h0
      exact hnot2 (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right ⟨b / 2, by omega⟩ a) c)
    have hc_odd : c % 2 = 1 := by
      by_contra h0
      exact hnot2 (dvd_mul_of_dvd_right ⟨c / 2, by omega⟩ (a * b))
    have hmod2 := congrArg (· % 2) heq
    rw [Nat.add_mod, Nat.pow_mod a, Nat.pow_mod b, Nat.pow_mod c, ha_odd, hb_odd, hc_odd,
      one_pow] at hmod2
    norm_num at hmod2
  rcases hp.dvd_mul.mp hpabc with hpab | hpc
  · rcases hp.dvd_mul.mp hpab with hpa | hpb
    · have hpnb : ¬ p ∣ b := by
        intro hpb'
        have hpg : p ∣ a.gcd b := Nat.dvd_gcd hpa hpb'
        rw [hab.gcd_eq_one] at hpg
        exact hp.ne_one (Nat.eq_one_of_dvd_one hpg)
      have hpnc : ¬ p ∣ c := by
        intro hpc'
        have hpg : p ∣ a.gcd c := Nat.dvd_gcd hpa hpc'
        rw [hac.gcd_eq_one] at hpg
        exact hp.ne_one (Nat.eq_one_of_dvd_one hpg)
      obtain ⟨hbc_lt, hpcb⟩ := p_dvd_sub_of_dvd_a hp ha hpa heq
      obtain ⟨s, hs_pos, hs_eq, hsc⟩ := barlow_add_pow hp hodd ha hb hab hpnc heq
      obtain ⟨v, hv_pos, hv_eq, hvb⟩ := barlow_sub_pow hp hb hac hpnb heq
      exact h2 p a b c hp hp11 ha hb hc hab hac hbc h2abc hpa hpnb hpnc hbc_lt hpcb
        ⟨s, v, hs_pos, hv_pos, hs_eq, hv_eq, hsc, hvb⟩ heq
    · have hpna : ¬ p ∣ a := by
        intro hpa'
        have hpg : p ∣ a.gcd b := Nat.dvd_gcd hpa' hpb
        rw [hab.gcd_eq_one] at hpg
        exact hp.ne_one (Nat.eq_one_of_dvd_one hpg)
      have hpnc : ¬ p ∣ c := by
        intro hpc'
        have hpg : p ∣ b.gcd c := Nat.dvd_gcd hpb hpc'
        rw [hbc.gcd_eq_one] at hpg
        exact hp.ne_one (Nat.eq_one_of_dvd_one hpg)
      have heq' : b ^ p + a ^ p = c ^ p := by rw [add_comm]; exact heq
      have h2bac : 2 ∣ b * a * c := by
        have h1 : b * a * c = a * b * c := by ring
        rw [h1]; exact h2abc
      obtain ⟨hac_lt, hpca⟩ := p_dvd_sub_of_dvd_a hp hb hpb heq'
      obtain ⟨s, hs_pos, hs_eq, hsc⟩ := barlow_add_pow hp hodd hb ha hab.symm hpnc heq'
      obtain ⟨v, hv_pos, hv_eq, hva⟩ := barlow_sub_pow hp ha hbc hpna heq'
      exact h2 p b a c hp hp11 hb ha hc hab.symm hbc hac h2bac hpb hpna hpnc hac_lt hpca
        ⟨s, v, hs_pos, hv_pos, hs_eq, hv_eq, hsc, hva⟩ heq'
  · have hpna : ¬ p ∣ a := by
      intro hpa'
      have hpg : p ∣ a.gcd c := Nat.dvd_gcd hpa' hpc
      rw [hac.gcd_eq_one] at hpg
      exact hp.ne_one (Nat.eq_one_of_dvd_one hpg)
    have hpnb : ¬ p ∣ b := by
      intro hpb'
      have hpg : p ∣ b.gcd c := Nat.dvd_gcd hpb' hpc
      rw [hbc.gcd_eq_one] at hpg
      exact hp.ne_one (Nat.eq_one_of_dvd_one hpg)
    have hpab : p ∣ a + b := p_dvd_add_of_dvd_c hp hpc heq
    have heq' : b ^ p + a ^ p = c ^ p := by rw [add_comm]; exact heq
    obtain ⟨u, hu_pos, hu_eq, hua⟩ := barlow_sub_pow hp ha hbc hpna heq'
    obtain ⟨v, hv_pos, hv_eq, hvb⟩ := barlow_sub_pow hp hb hac hpnb heq
    exact h1 p a b c hp hp11 ha hb hc hab hac hbc h2abc hpc hpna hpnb hpab
      ⟨u, v, hu_pos, hv_pos, hu_eq, hv_eq, hua, hvb⟩ heq

end OMA.R_BealConjecture_beal_conjecture_R1_H1_R1_H1_R1_H2_R1
