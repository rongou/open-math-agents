import OMAReductions.R_oeis_a362726_R1_H3_R1_H3_R1_H2_R1

namespace OMA.R_oeis_a362726_R1_H3_R1_H3_R1_H2_R1_H2_R1
open OMA.S_oeis_a362726

def H1 : Prop :=
  ∀ p : ℕ, p.Prime → 7 ≤ p →
    let q : ℕ → ZMod (p ^ 3) := fun s => (s : ZMod (p ^ 3))
    let B : ℕ → ℤ := fun n => ∑ k ∈ Finset.range (n + 1), ((n.choose k : ℕ) : ℤ) ^ 2 * (((n + k).choose k : ℕ) : ℤ)
    let b : ℕ → ZMod (p ^ 3) := fun n => (B n : ZMod (p ^ 3))
    ∀ g1 g2 : ℕ → ZMod (p ^ 3), g1 0 = 0 → g1 1 = 5 → g2 0 = 0 → g2 1 = -2 →
    (∀ s : ℕ, g1 (s + 2) = ((q s + 2) ^ 2)⁻¹ * ((11 * (q s + 1) ^ 2 + 11 * (q s + 1) + 3) * g1 (s + 1) + (22 * (q s + 1) + 11) * b (s + 1) + (q s + 1) ^ 2 * g1 s + 2 * (q s + 1) * b s - 2 * (q s + 2) * b (s + 2))) →
    (∀ s : ℕ, g2 (s + 2) = ((q s + 2) ^ 2)⁻¹ * ((11 * (q s + 1) ^ 2 + 11 * (q s + 1) + 3) * g2 (s + 1) + (22 * (q s + 1) + 11) * g1 (s + 1) + 11 * b (s + 1) + (q s + 1) ^ 2 * g2 s + 2 * (q s + 1) * g1 s + b s - 2 * (q s + 2) * g1 (s + 2) - b (s + 2))) →
    let i : ℕ → ZMod (p ^ 3) := fun s => (q s)⁻¹
    let c : ℕ → ZMod (p ^ 3) := fun s => ((A208675 s : ℤ) : ZMod (p ^ 3))
    let h : (ℕ → ZMod (p ^ 3)) → ℕ → ZMod (p ^ 3) := fun g s => 5⁻¹ * (g s + 2 * g (s - 1))
    let e : (ℕ → ZMod (p ^ 3)) → ℕ → ZMod (p ^ 3) := fun g s => 5⁻¹ * (2 * g s - g (s - 1))
    (p : ZMod (p ^ 3)) ^ 2 * ∑ s ∈ Finset.Ico 1 p, (-1) ^ s * i s ^ 2 * (h g1 s * e g1 s + 2 * h g2 s * e b s - 3 * i s ^ 2 * c s * e b s) = 0

def H2 : Prop :=
  ∀ p : ℕ, p.Prime → 7 ≤ p →
    let q : ℕ → ZMod (p ^ 3) := fun s => (s : ZMod (p ^ 3))
    let B : ℕ → ℤ := fun n => ∑ k ∈ Finset.range (n + 1), ((n.choose k : ℕ) : ℤ) ^ 2 * (((n + k).choose k : ℕ) : ℤ)
    let b : ℕ → ZMod (p ^ 3) := fun n => (B n : ZMod (p ^ 3))
    ∀ g1 : ℕ → ZMod (p ^ 3), g1 0 = 0 → g1 1 = 5 →
    (∀ s : ℕ, g1 (s + 2) = ((q s + 2) ^ 2)⁻¹ * ((11 * (q s + 1) ^ 2 + 11 * (q s + 1) + 3) * g1 (s + 1) + (22 * (q s + 1) + 11) * b (s + 1) + (q s + 1) ^ 2 * g1 s + 2 * (q s + 1) * b s - 2 * (q s + 2) * b (s + 2))) →
    let i : ℕ → ZMod (p ^ 3) := fun s => (q s)⁻¹
    let c : ℕ → ZMod (p ^ 3) := fun s => ((A208675 s : ℤ) : ZMod (p ^ 3))
    let h : (ℕ → ZMod (p ^ 3)) → ℕ → ZMod (p ^ 3) := fun g s => 5⁻¹ * (g s + 2 * g (s - 1))
    let e : (ℕ → ZMod (p ^ 3)) → ℕ → ZMod (p ^ 3) := fun g s => 5⁻¹ * (2 * g s - g (s - 1))
    (p : ZMod (p ^ 3)) ^ 2 * ∑ s ∈ Finset.Ico 1 p, (-1) ^ s * i s ^ 3 * (6 * i s * c s * e b s - 3 * h g1 s * e b s - c s * e g1 s) = 0

theorem pcube (p : ℕ) : (p : ZMod (p ^ 3)) ^ 3 = 0 := by
  rw [← Nat.cast_pow, ZMod.natCast_self]

theorem ushift (p s : ℕ) (hp : p.Prime) (hs : s + 2 < p) :
    IsUnit (-(p : ZMod (p ^ 3)) + (s : ZMod (p ^ 3)) + 2) := by
  have hnd : ¬ p ∣ s + 2 := fun h => by have := Nat.le_of_dvd (by omega) h; omega
  have hu := OMA.SisterS2Lemmas.unit_inv p (s + 2) hp hnd
  push_cast at hu
  refine isUnit_iff_exists_inv.mpr ⟨((s : ZMod (p ^ 3)) + 2)⁻¹ + (p : ZMod (p ^ 3)) * (((s : ZMod (p ^ 3)) + 2)⁻¹) ^ 2 +
    (p : ZMod (p ^ 3)) ^ 2 * (((s : ZMod (p ^ 3)) + 2)⁻¹) ^ 3, ?_⟩
  linear_combination (1 + (p : ZMod (p ^ 3)) * ((s : ZMod (p ^ 3)) + 2)⁻¹ + (p : ZMod (p ^ 3)) ^ 2 * (((s : ZMod (p ^ 3)) + 2)⁻¹) ^ 2) * hu -
    (((s : ZMod (p ^ 3)) + 2)⁻¹) ^ 3 * pcube p

theorem xstep {R : Type*} [CommRing R] (e S B0 B1 B2 F0 F1 F2 K0 K1 K2 : R) (he : e ^ 3 = 0)
    (eB : (S + 2) ^ 2 * B2 = (11 * (S + 1) ^ 2 + 11 * (S + 1) + 3) * B1 + (S + 1) ^ 2 * B0)
    (e1 : (S + 2) ^ 2 * F2 + 2 * (S + 2) * B2 = (11 * (S + 1) ^ 2 + 11 * (S + 1) + 3) * F1 +
      (22 * (S + 1) + 11) * B1 + (S + 1) ^ 2 * F0 + 2 * (S + 1) * B0)
    (e2 : (S + 2) ^ 2 * K2 + 2 * (S + 2) * F2 + B2 = (11 * (S + 1) ^ 2 + 11 * (S + 1) + 3) * K1 +
      (22 * (S + 1) + 11) * F1 + 11 * B1 + (S + 1) ^ 2 * K0 + 2 * (S + 1) * F0 + B0) :
    (e + S + 2) ^ 2 * (B2 + e * F2 + e ^ 2 * K2) = (11 * (e + S + 1) ^ 2 + 11 * (e + S + 1) + 3) * (B1 + e * F1 + e ^ 2 * K1) +
      (e + S + 1) ^ 2 * (B0 + e * F0 + e ^ 2 * K0) := by
  linear_combination eB + e * e1 + e ^ 2 * e2 + (2 * (S + 2) * K2 + F2 - (22 * (S + 1) + 11) * K1 - 11 * F1 - 2 * (S + 1) * K0 - F0 +
    e * (K2 - 11 * K1 - K0)) * he

theorem zstep {R : Type*} [CommRing R] (P N S A0 A1 A2 : R) (hP : P = N + S + 3)
    (eB : (N + 2) ^ 2 * A2 = (11 * (N + 1) ^ 2 + 11 * (N + 1) + 3) * A1 + (N + 1) ^ 2 * A0) :
    (-P + S + 2) ^ 2 * A0 = (11 * (-P + S + 1) ^ 2 + 11 * (-P + S + 1) + 3) * (-A1) + (-P + S + 1) ^ 2 * A2 := by
  subst hP
  linear_combination (-1 : R) * eB

theorem bm2 (p : ℕ) (hp : p.Prime) (h7 : 7 ≤ p) (hb : Classical.choose OMA.SisterS2Lemmas.bq_ex p (p - 1) = 1) :
    Classical.choose OMA.SisterS2Lemmas.bq_ex p (p - 2) = -3 + 5 * (p : ZMod (p ^ 3)) + 5 * (p : ZMod (p ^ 3)) ^ 2 := by
  have e := OMA.SisterS2Lemmas.bq_rec p (p - 2)
  have h1 : p - 2 + 2 = p := by omega
  have h2 : p - 2 + 1 = p - 1 := by omega
  have hc : ((p - 2 : ℕ) : ZMod (p ^ 3)) = (p : ZMod (p ^ 3)) - 2 := by rw [Nat.cast_sub (by omega)]; norm_num
  rw [h1, h2, hc] at e
  have hbp : Classical.choose OMA.SisterS2Lemmas.bq_ex p p = 3 := by
    rw [OMA.SisterS2Lemmas.bq_def]
    have := OMA.SisterS2Lemmas.bb_pm3 p 1 hp (by omega)
    rw [mul_one] at this
    rw [this, OMA.SisterRank1.bb_one]
    norm_num
  rw [hbp, hb] at e
  linear_combination (-(1 + 2 * (p : ZMod (p ^ 3)) + 3 * (p : ZMod (p ^ 3)) ^ 2)) * e +
    (17 - 24 * (p : ZMod (p ^ 3)) + 4 * Classical.choose OMA.SisterS2Lemmas.bq_ex p (p - 2) - 3 * (p : ZMod (p ^ 3)) * Classical.choose OMA.SisterS2Lemmas.bq_ex p (p - 2)) * pcube p

theorem refl3 (p : ℕ) (hp : p.Prime) (h7 : 7 ≤ p) (hb : Classical.choose OMA.SisterS2Lemmas.bq_ex p (p - 1) = 1) :
    ∀ s, s < p → Classical.choose OMA.SisterS2Lemmas.bq_ex p s - (p : ZMod (p ^ 3)) * Classical.choose OMA.SisterS2Lemmas.G1_ex p s + (p : ZMod (p ^ 3)) ^ 2 * Classical.choose OMA.SisterS2Lemmas.G2_ex p s - 3 * (p : ZMod (p ^ 3)) ^ 2 * Classical.choose OMA.SisterS2Lemmas.Y_ex p s =
      (-1) ^ s * Classical.choose OMA.SisterS2Lemmas.bq_ex p (p - 1 - s) := by
  intro s hs
  have key := OMA.SisterS2Lemmas.homog_x p (-(p : ZMod (p ^ 3))) (fun s hs => ushift p s hp hs)
    (fun k => Classical.choose OMA.SisterS2Lemmas.bq_ex p k - (p : ZMod (p ^ 3)) * Classical.choose OMA.SisterS2Lemmas.G1_ex p k + (p : ZMod (p ^ 3)) ^ 2 * Classical.choose OMA.SisterS2Lemmas.G2_ex p k - 3 * (p : ZMod (p ^ 3)) ^ 2 * Classical.choose OMA.SisterS2Lemmas.Y_ex p k -
      (-1) ^ k * Classical.choose OMA.SisterS2Lemmas.bq_ex p (p - 1 - k)) ?_ ?_ ?_ s hs
  · exact sub_eq_zero.mp key
  · rw [OMA.SisterS2Lemmas.G1_z, OMA.SisterS2Lemmas.G2_z, OMA.SisterS2Lemmas.Y_z, Nat.sub_zero, hb,
      OMA.SisterS2Lemmas.bq_def, OMA.SisterRank1.bb_zero]
    simp
  · have h11 : p - 1 - 1 = p - 2 := by omega
    rw [OMA.SisterS2Lemmas.G1_o, OMA.SisterS2Lemmas.G2_o, OMA.SisterS2Lemmas.Y_o, h11, bm2 p hp h7 hb,
      OMA.SisterS2Lemmas.bq_def, OMA.SisterRank1.bb_one]
    push_cast
    ring
  · intro k hk
    obtain ⟨n, hn⟩ : ∃ n, p = n + k + 3 := ⟨p - k - 3, by omega⟩
    have e1 : p - 1 - k = n + 2 := by omega
    have e2 : p - 1 - (k + 1) = n + 1 := by omega
    have e3 : p - 1 - (k + 2) = n := by omega
    rw [e1, e2, e3]
    have hP : (p : ZMod (p ^ 3)) = (n : ZMod (p ^ 3)) + (k : ZMod (p ^ 3)) + 3 := by
      have := congrArg (Nat.cast : ℕ → ZMod (p ^ 3)) hn
      push_cast at this
      exact this
    have hz := zstep (p : ZMod (p ^ 3)) (n : ZMod (p ^ 3)) (k : ZMod (p ^ 3)) (Classical.choose OMA.SisterS2Lemmas.bq_ex p n) (Classical.choose OMA.SisterS2Lemmas.bq_ex p (n + 1)) (Classical.choose OMA.SisterS2Lemmas.bq_ex p (n + 2)) hP
      (OMA.SisterS2Lemmas.bq_rec p n)
    have he : (-(p : ZMod (p ^ 3))) ^ 3 = 0 := by linear_combination (-1 : ZMod (p ^ 3)) * pcube p
    have hx := xstep (-(p : ZMod (p ^ 3))) (k : ZMod (p ^ 3)) (Classical.choose OMA.SisterS2Lemmas.bq_ex p k) (Classical.choose OMA.SisterS2Lemmas.bq_ex p (k + 1)) (Classical.choose OMA.SisterS2Lemmas.bq_ex p (k + 2))
      (Classical.choose OMA.SisterS2Lemmas.G1_ex p k) (Classical.choose OMA.SisterS2Lemmas.G1_ex p (k + 1)) (Classical.choose OMA.SisterS2Lemmas.G1_ex p (k + 2))
      (Classical.choose OMA.SisterS2Lemmas.G2_ex p k - 3 * Classical.choose OMA.SisterS2Lemmas.Y_ex p k) (Classical.choose OMA.SisterS2Lemmas.G2_ex p (k + 1) - 3 * Classical.choose OMA.SisterS2Lemmas.Y_ex p (k + 1)) (Classical.choose OMA.SisterS2Lemmas.G2_ex p (k + 2) - 3 * Classical.choose OMA.SisterS2Lemmas.Y_ex p (k + 2)) he
      (OMA.SisterS2Lemmas.bq_rec p k) (OMA.SisterS2Lemmas.G1_rec p k hp hk)
      (by linear_combination OMA.SisterS2Lemmas.G2_rec p k hp hk - 3 * OMA.SisterS2Lemmas.Y_rec p k hp hk)
    rw [pow_add, pow_add]
    linear_combination hx - (-1 : ZMod (p ^ 3)) ^ k * hz

theorem algA {R : Type*} [CommRing R] (P C C' s H a K : R) (hp3 : P ^ 3 = 0) (hu : K * a = 1)
    (e : C' * K = C * (P - K)) (ih : P * C = P * (s * (1 - P * H))) :
    P * C' = P * (-s * (1 - P * (H + a))) := by
  linear_combination (-P * C' - P * s * (1 - P * H)) * hu + P * a * e + a * (P - K) * ih - s * a * H * hp3

theorem algD {R : Type*} [CommRing R] (P D D' H a K : R) (hp3 : P ^ 3 = 0) (hu : K * a = 1)
    (e : (P + K) * D = D' * K) (ih : P * D = P * (1 + P * H)) :
    P * D' = P * (1 + P * (H + a)) := by
  linear_combination (-P * D' + P * (1 + P * H)) * hu - P * a * e + a * (P + K) * ih + H * a * hp3

theorem algT {R : Type*} [CommRing R] (P t C D H a k s : R) (hp3 : P ^ 3 = 0) (hu : k * a = 1)
    (e : t * (P + k) = C ^ 2 * D * P) (hA : P * C = P * (s * (1 - P * H))) (hD : P * D = P * (1 + P * H))
    (hs : s ^ 2 = 1) : t = P * a - P ^ 2 * a ^ 2 - P ^ 2 * a * H := by
  have s1 : t * (P + k) = P * (1 - P * H) := by
    linear_combination e + (C * D + s * (1 - P * H) * D) * hA + s ^ 2 * (1 - P * H) ^ 2 * hD +
      P * (1 - P * H) ^ 2 * (1 + P * H) * hs + (-H ^ 2 + P * H ^ 3) * hp3
  linear_combination a * (1 - P * a + P ^ 2 * a ^ 2) * s1 - t * (1 - P * a + P ^ 2 * a ^ 2) * hu +
    (a ^ 3 + H * a ^ 2 - P * H * a ^ 3 - t * a ^ 3) * hp3

theorem algR {R : Type*} [CommRing R] (P k z a : R) (hp3 : P ^ 3 = 0) (hu : k * a = 1) (hz : (P - k) * z = 1) :
    P * z = -P * a - P ^ 2 * a ^ 2 := by
  linear_combination P * (-a * (1 + P * a + P ^ 2 * a ^ 2)) * hz - P * z * (1 + P * a + P ^ 2 * a ^ 2) * hu +
    (P * a ^ 3 * z - a ^ 3) * hp3

theorem tri_sum {R : Type*} [CommRing R] (a : ℕ → R) (n : ℕ) :
    2 * ∑ k ∈ Finset.range n, a k * ∑ j ∈ Finset.range (k + 1), a j =
      (∑ k ∈ Finset.range n, a k) ^ 2 + ∑ k ∈ Finset.range n, a k ^ 2 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ (fun k => a k * ∑ j ∈ Finset.range (k + 1), a j), Finset.sum_range_succ a n,
      Finset.sum_range_succ (fun k => a k ^ 2) n]
    linear_combination ih

theorem chA (p : ℕ) (hp : p.Prime) (h7 : 7 ≤ p) : ∀ k, k < p →
    (p : ZMod (p ^ 3)) * (((p - 1).choose k : ℕ) : ZMod (p ^ 3)) = (p : ZMod (p ^ 3)) * ((-1) ^ k * (1 - (p : ZMod (p ^ 3)) * ∑ j ∈ Finset.range (k + 1), ((j : ℕ) : ZMod (p ^ 3))⁻¹)) := by
  intro k
  induction k with
  | zero => intro _; simp [ZMod.inv_zero]
  | succ k ih =>
    intro hk
    have e := Nat.choose_succ_right_eq (p - 1) k
    have c := congrArg (Nat.cast : ℕ → ZMod (p ^ 3)) e
    push_cast at c
    rw [Nat.cast_sub (by omega : k ≤ p - 1), Nat.cast_sub (by omega : 1 ≤ p), Nat.cast_one] at c
    have hu := OMA.SisterS2Lemmas.unit_inv p (k + 1) hp (fun hd => by have := Nat.le_of_dvd (by omega) hd; omega)
    push_cast at hu
    rw [Finset.sum_range_succ _ (k + 1), pow_succ (-1 : ZMod (p ^ 3)) k]
    have := algA (p : ZMod (p ^ 3)) _ _ ((-1 : ZMod (p ^ 3)) ^ k) _ _ _ (pcube p) hu
      (by rw [c]; ring) (ih (by omega))
    push_cast
    linear_combination this

theorem chD (p : ℕ) (hp : p.Prime) (_h7 : 7 ≤ p) : ∀ k, k < p →
    (p : ZMod (p ^ 3)) * (((p + k).choose k : ℕ) : ZMod (p ^ 3)) = (p : ZMod (p ^ 3)) * (1 + (p : ZMod (p ^ 3)) * ∑ j ∈ Finset.range (k + 1), ((j : ℕ) : ZMod (p ^ 3))⁻¹) := by
  intro k
  induction k with
  | zero => intro _; simp [ZMod.inv_zero]
  | succ k ih =>
    intro hk
    have e := Nat.add_one_mul_choose_eq (p + k) k
    have c := congrArg (Nat.cast : ℕ → ZMod (p ^ 3)) e
    push_cast at c
    have hu := OMA.SisterS2Lemmas.unit_inv p (k + 1) hp (fun hd => by have := Nat.le_of_dvd (by omega) hd; omega)
    push_cast at hu
    rw [Finset.sum_range_succ _ (k + 1), show p + (k + 1) = p + k + 1 by ring]
    have := algD (p : ZMod (p ^ 3)) (((p + k).choose k : ℕ) : ZMod (p ^ 3)) (((p + k + 1).choose (k + 1) : ℕ) : ZMod (p ^ 3)) (∑ j ∈ Finset.range (k + 1), ((j : ℕ) : ZMod (p ^ 3))⁻¹) ((k : ZMod (p ^ 3)) + 1)⁻¹ ((k : ZMod (p ^ 3)) + 1) (pcube p) hu (by linear_combination c) (ih (by omega))
    push_cast
    linear_combination this

theorem hb_term (p k : ℕ) (hp : p.Prime) (h7 : 7 ≤ p) (hk1 : 1 ≤ k) (hk : k < p) :
    (((p - 1).choose k : ℕ) : ZMod (p ^ 3)) ^ 2 * (((p - 1 + k).choose k : ℕ) : ZMod (p ^ 3)) =
      (p : ZMod (p ^ 3)) * (((k : ℕ) : ZMod (p ^ 3)))⁻¹ - (p : ZMod (p ^ 3)) ^ 2 * (((k : ℕ) : ZMod (p ^ 3)))⁻¹ ^ 2 - (p : ZMod (p ^ 3)) ^ 2 * (((k : ℕ) : ZMod (p ^ 3)))⁻¹ * ∑ j ∈ Finset.range (k + 1), ((j : ℕ) : ZMod (p ^ 3))⁻¹ := by
  have e := Nat.choose_mul_succ_eq (p - 1 + k) k
  rw [show p - 1 + k + 1 = p + k by omega, show p + k - k = p by omega] at e
  have c := congrArg (Nat.cast : ℕ → ZMod (p ^ 3)) e
  push_cast at c
  have hu := OMA.SisterS2Lemmas.unit_inv p k hp (fun hd => by have := Nat.le_of_dvd (by omega) hd; omega)
  have hs : ((-1 : ZMod (p ^ 3)) ^ k) ^ 2 = 1 := by rw [← pow_mul, mul_comm, pow_mul, neg_one_sq, one_pow]
  exact algT (p : ZMod (p ^ 3)) _ _ _ _ _ _ _ (pcube p) hu (by rw [mul_assoc, c]; ring) (chA p hp h7 k hk) (chD p hp h7 k hk) hs

theorem hF (p : ℕ) (_hp : p.Prime) : (Finset.range p).filter (fun l => ¬ p ∣ l) = Finset.Ico 1 p := by
  ext l
  simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Ico]
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨?_, h1⟩
    rcases Nat.eq_zero_or_pos l with rfl | h
    · exact absurd (dvd_zero p) h2
    · exact h
  · rintro ⟨h1, h2⟩
    exact ⟨h2, fun hd => by have := Nat.le_of_dvd (by omega) hd; omega⟩

theorem w2 (p : ℕ) (hp : p.Prime) (h7 : 7 ≤ p) : (p : ZMod (p ^ 3)) ^ 2 * ∑ k ∈ Finset.Ico 1 p, ((((k : ℕ) : ZMod (p ^ 3)))⁻¹) ^ 2 = 0 := by
  have := OMA.SisterKappa.p_kills p 3 1 2 hp (by norm_num) (by norm_num) (by omega)
  rw [mul_one, hF p hp] at this
  exact this

theorem w1 (p : ℕ) (hp : p.Prime) (h7 : 7 ≤ p) : (p : ZMod (p ^ 3)) * ∑ k ∈ Finset.Ico 1 p, (((k : ℕ) : ZMod (p ^ 3)))⁻¹ = 0 := by
  have hr := Finset.sum_Ico_reflect (fun j => (((j : ℕ) : ZMod (p ^ 3)))⁻¹) 1 (by omega : p ≤ p + 1)
  rw [show p + 1 - p = 1 by omega, show p + 1 - 1 = p by omega] at hr
  have key : ∀ k ∈ Finset.Ico 1 p, (p : ZMod (p ^ 3)) * ((((p - k) : ℕ) : ZMod (p ^ 3)))⁻¹ = -(p : ZMod (p ^ 3)) * (((k : ℕ) : ZMod (p ^ 3)))⁻¹ - (p : ZMod (p ^ 3)) ^ 2 * ((((k : ℕ) : ZMod (p ^ 3)))⁻¹) ^ 2 := by
    intro k hk
    rw [Finset.mem_Ico] at hk
    have hu := OMA.SisterS2Lemmas.unit_inv p k hp (fun hd => by have := Nat.le_of_dvd (by omega) hd; omega)
    have hz := OMA.SisterS2Lemmas.unit_inv p (p - k) hp (fun hd => by
      have := (Nat.dvd_sub_iff_right (by omega : k ≤ p) (dvd_refl p)).mp hd
      have := Nat.le_of_dvd (by omega) this; omega)
    rw [Nat.cast_sub hk.2.le] at hz ⊢
    exact algR (p : ZMod (p ^ 3)) _ _ _ (pcube p) hu hz
  have h2 : (2 : ZMod (p ^ 3)) * ((p : ZMod (p ^ 3)) * ∑ k ∈ Finset.Ico 1 p, (((k : ℕ) : ZMod (p ^ 3)))⁻¹) = 0 := by
    have e1 : (p : ZMod (p ^ 3)) * ∑ k ∈ Finset.Ico 1 p, (((k : ℕ) : ZMod (p ^ 3)))⁻¹ = ∑ k ∈ Finset.Ico 1 p, (-(p : ZMod (p ^ 3)) * (((k : ℕ) : ZMod (p ^ 3)))⁻¹ - (p : ZMod (p ^ 3)) ^ 2 * ((((k : ℕ) : ZMod (p ^ 3)))⁻¹) ^ 2) := by
      rw [← Finset.sum_congr rfl key, ← Finset.mul_sum, hr]
    rw [Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum, w2 p hp h7] at e1
    linear_combination e1
  have h2u := OMA.SisterS2Lemmas.unit_inv p 2 hp (fun hd => by have := Nat.le_of_dvd (by norm_num) hd; omega)
  push_cast at h2u
  linear_combination (2 : ZMod (p ^ 3))⁻¹ * h2 - ((p : ZMod (p ^ 3)) * ∑ k ∈ Finset.Ico 1 p, (((k : ℕ) : ZMod (p ^ 3)))⁻¹) * h2u

theorem rng (p : ℕ) (hp : p.Prime) (f : ℕ → ZMod (p ^ 3)) (h0 : f 0 = 0) :
    ∑ k ∈ Finset.range p, f k = ∑ k ∈ Finset.Ico 1 p, f k := by
  rw [Finset.range_eq_Ico, Finset.sum_eq_sum_Ico_succ_bot hp.pos, h0, zero_add]

theorem bpm1 (p : ℕ) (hp : p.Prime) (h7 : 7 ≤ p) : Classical.choose OMA.SisterS2Lemmas.bq_ex p (p - 1) = 1 := by
  rw [OMA.SisterS2Lemmas.bq_def, OMA.SisterRank1.bb_def]
  push_cast
  rw [Nat.sub_add_cancel hp.one_lt.le, Finset.range_eq_Ico, Finset.sum_eq_sum_Ico_succ_bot hp.pos]
  rw [Finset.sum_congr rfl (fun k hk => hb_term p k hp h7 (Finset.mem_Ico.mp hk).1 (Finset.mem_Ico.mp hk).2)]
  have hT := tri_sum (fun k => (((k : ℕ) : ZMod (p ^ 3)))⁻¹) p
  rw [rng p hp (fun k => (((k : ℕ) : ZMod (p ^ 3)))⁻¹ * ∑ j ∈ Finset.range (k + 1), ((j : ℕ) : ZMod (p ^ 3))⁻¹) (by simp [ZMod.inv_zero]), rng p hp (fun k => (((k : ℕ) : ZMod (p ^ 3)))⁻¹) (by simp [ZMod.inv_zero]),
    rng p hp (fun k => (((k : ℕ) : ZMod (p ^ 3)))⁻¹ ^ 2) (by simp [ZMod.inv_zero])] at hT
  have h1 := w1 p hp h7
  have h2 := w2 p hp h7
  have hT2 : (p : ZMod (p ^ 3)) ^ 2 * ∑ k ∈ Finset.Ico 1 p, (((k : ℕ) : ZMod (p ^ 3)))⁻¹ * ∑ j ∈ Finset.range (k + 1), ((j : ℕ) : ZMod (p ^ 3))⁻¹ = 0 := by
    have h2u := OMA.SisterS2Lemmas.unit_inv p 2 hp (fun hd => by have := Nat.le_of_dvd (by norm_num) hd; omega)
    push_cast at h2u
    linear_combination (2 : ZMod (p ^ 3))⁻¹ * (p : ZMod (p ^ 3)) ^ 2 * hT + (2 : ZMod (p ^ 3))⁻¹ * ((p : ZMod (p ^ 3)) * ∑ k ∈ Finset.Ico 1 p, (((k : ℕ) : ZMod (p ^ 3)))⁻¹) * h1 +
      (2 : ZMod (p ^ 3))⁻¹ * h2 - ((p : ZMod (p ^ 3)) ^ 2 * ∑ k ∈ Finset.Ico 1 p, (((k : ℕ) : ZMod (p ^ 3)))⁻¹ * ∑ j ∈ Finset.range (k + 1), ((j : ℕ) : ZMod (p ^ 3))⁻¹) * h2u
  rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
    show ∑ k ∈ Finset.Ico 1 p, (p : ZMod (p ^ 3)) ^ 2 * (((k : ℕ) : ZMod (p ^ 3)))⁻¹ ^ 2 = (p : ZMod (p ^ 3)) ^ 2 * ∑ k ∈ Finset.Ico 1 p, (((k : ℕ) : ZMod (p ^ 3)))⁻¹ ^ 2 from (Finset.mul_sum _ _ _).symm,
    show ∑ k ∈ Finset.Ico 1 p, (p : ZMod (p ^ 3)) ^ 2 * (((k : ℕ) : ZMod (p ^ 3)))⁻¹ * ∑ j ∈ Finset.range (k + 1), ((j : ℕ) : ZMod (p ^ 3))⁻¹ = (p : ZMod (p ^ 3)) ^ 2 * ∑ k ∈ Finset.Ico 1 p, (((k : ℕ) : ZMod (p ^ 3)))⁻¹ * ∑ j ∈ Finset.range (k + 1), ((j : ℕ) : ZMod (p ^ 3))⁻¹ by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl (fun k _ => by ring)]
  norm_num
  linear_combination h1 - h2 - hT2

theorem main : H1 → H2 → OMA.R_oeis_a362726_R1_H3_R1_H3_R1_H2_R1.H2 := by
  intro hH1 hH2
  unfold OMA.R_oeis_a362726_R1_H3_R1_H3_R1_H2_R1.H2
  intro p hp h7 q B b g1 g2 hg1z hg1o hg2z hg2o hg1 hg2 i c h u v w S
  have : NeZero (p ^ 3) := ⟨pow_ne_zero _ hp.ne_zero⟩
  have hbb : ∀ t, b t = Classical.choose OMA.SisterS2Lemmas.bq_ex p t := fun t => by
    rw [OMA.SisterS2Lemmas.bq_def, OMA.SisterRank1.bb_def]
  have hG1 : ∀ n, g1 n = Classical.choose OMA.SisterS2Lemmas.G1_ex p n := by
    have key : ∀ n, g1 n = Classical.choose OMA.SisterS2Lemmas.G1_ex p n ∧ g1 (n + 1) = Classical.choose OMA.SisterS2Lemmas.G1_ex p (n + 1) := by
      intro n
      induction n with
      | zero =>
        exact ⟨by rw [hg1z, OMA.SisterS2Lemmas.G1_z],
          by rw [show (0 : ℕ) + 1 = 1 from rfl, hg1o, OMA.SisterS2Lemmas.G1_o]⟩
      | succ n ih =>
        refine ⟨ih.2, ?_⟩
        rw [show n + 1 + 1 = n + 2 from rfl, hg1 n, OMA.SisterS2Lemmas.G1_ss, ← ih.1, ← ih.2]
        simp only [hbb, q]
    exact fun n => (key n).1
  have hG2 : ∀ n, g2 n = Classical.choose OMA.SisterS2Lemmas.G2_ex p n := by
    have key : ∀ n, g2 n = Classical.choose OMA.SisterS2Lemmas.G2_ex p n ∧ g2 (n + 1) = Classical.choose OMA.SisterS2Lemmas.G2_ex p (n + 1) := by
      intro n
      induction n with
      | zero =>
        exact ⟨by rw [hg2z, OMA.SisterS2Lemmas.G2_z],
          by rw [show (0 : ℕ) + 1 = 1 from rfl, hg2o, OMA.SisterS2Lemmas.G2_o]⟩
      | succ n ih =>
        refine ⟨ih.2, ?_⟩
        rw [show n + 1 + 1 = n + 2 from rfl, hg2 n, OMA.SisterS2Lemmas.G2_ss, ← ih.1, ← ih.2]
        simp only [hbb, hG1, q]
    exact fun n => (key n).1
  have hb1 : Classical.choose OMA.SisterS2Lemmas.bq_ex p (p - 1) = 1 := bpm1 p hp h7
  have hR : ∀ s, s < p → b s - (p : ZMod (p ^ 3)) * g1 s + (p : ZMod (p ^ 3)) ^ 2 * g2 s - 3 * (p : ZMod (p ^ 3)) ^ 2 * Classical.choose OMA.SisterS2Lemmas.Y_ex p s =
      (-1) ^ s * b (p - 1 - s) := by
    intro s hs
    rw [hbb, hbb, hG1, hG2]
    exact refl3 p hp h7 hb1 s hs
  have h5 : (5 : ZMod (p ^ 3)) * 5⁻¹ = 1 := by
    have := OMA.SisterS2Lemmas.unit_inv p 5 hp (fun hd => by have := Nat.le_of_dvd (by norm_num) hd; omega)
    exact_mod_cast this
  have hp3 := pcube p
  have hiq : ∀ k, 1 ≤ k → k < p → q k * i k = 1 := fun k hk1 hk2 =>
    OMA.SisterS2Lemmas.unit_inv p k hp (fun hd => by have := Nat.le_of_dvd (by omega) hd; omega)
  have hc5 : ∀ t, 5 * c (t + 1) = b (t + 1) + 2 * b t := by
    intro t
    have := OMA.SisterS2Lemmas.five_q p t
    rw [OMA.SisterS2Lemmas.cq_def, OMA.SisterH3d.cc_A, ← hbb, ← hbb] at this
    exact this
  obtain ⟨m, hm⟩ := hp.odd_of_ne_two (by omega)
  have hsq : ∀ n, ((-1 : ZMod (p ^ 3)) ^ n) ^ 2 = 1 := fun n => by
    rw [← pow_mul, mul_comm, pow_mul, neg_one_sq, one_pow]
  have hpar : ∀ n, n < p → (-1 : ZMod (p ^ 3)) ^ (p - 1 - n) = (-1) ^ n := by
    intro n hn
    have e := pow_add (-1 : ZMod (p ^ 3)) (p - 1 - n) n
    rw [show p - 1 - n + n = 2 * m by omega, pow_mul, neg_one_sq, one_pow] at e
    linear_combination (-((-1 : ZMod (p ^ 3)) ^ n)) * e + (-((-1 : ZMod (p ^ 3)) ^ (p - 1 - n))) * hsq n
  have hg1r : ∀ n, n < p → (p : ZMod (p ^ 3)) ^ 2 * (g1 n + (-1) ^ n * g1 (p - 1 - n)) = 0 := by
    intro n hn
    have e1 := hR n hn
    have e2 := hR (p - 1 - n) (by omega)
    rw [show p - 1 - (p - 1 - n) = n by omega, hpar n hn] at e2
    linear_combination (-(p : ZMod (p ^ 3))) * e1 + (-(p : ZMod (p ^ 3)) * (-1) ^ n) * e2 + (-(p : ZMod (p ^ 3)) * b n) * hsq n +
      (g2 n - 3 * Classical.choose OMA.SisterS2Lemmas.Y_ex p n + (-1) ^ n * (g2 (p - 1 - n) - 3 * Classical.choose OMA.SisterS2Lemmas.Y_ex p (p - 1 - n))) * hp3
  have : Fact p.Prime := ⟨hp⟩
  have hd : p ∣ p ^ 3 := dvd_pow_self p (by norm_num)
  set φ : ZMod (p ^ 3) →+* ZMod p := ZMod.castHom hd (ZMod p) with hφ
  have hsp : ∀ n, ((-1 : ZMod p) ^ n) ^ 2 = 1 := fun n => by
    rw [← pow_mul, mul_comm, pow_mul, neg_one_sq, one_pow]
  have hβ : ∀ n, n < p → φ (b (p - 1 - n)) = (-1) ^ n * φ (b n) := by
    intro n hn
    have e := congrArg φ (hR n hn)
    simp only [map_sub, map_add, map_mul, map_pow, map_neg, map_one, map_natCast, ZMod.natCast_self, map_ofNat] at e
    linear_combination (-((-1 : ZMod p) ^ n)) * e + (-φ (b (p - 1 - n))) * hsp n
  have hγ : ∀ n, n < p → φ (g1 (p - 1 - n)) = -((-1) ^ n * φ (g1 n)) := by
    intro n hn
    have e := OMA.SisterS2Lemmas.unkill p hp hd _ (hg1r n hn)
    simp only [map_add, map_mul, map_pow, map_neg, map_one] at e
    linear_combination ((-1 : ZMod p) ^ n) * e + (-φ (g1 (p - 1 - n))) * hsp n
  have hinv : ∀ n, 1 ≤ n → n < p → φ (i n) = ((n : ℕ) : ZMod p)⁻¹ := by
    intro n h1 h2
    have e := congrArg φ (hiq n h1 h2)
    rw [map_mul, map_one] at e
    have e2 : φ (q n) = ((n : ℕ) : ZMod p) := map_natCast φ n
    rw [e2] at e
    exact eq_inv_of_mul_eq_one_right e
  have h5p : (5 : ZMod p) * φ 5⁻¹ = 1 := by
    have e := congrArg φ h5
    rwa [map_mul, map_ofNat, map_one] at e
  have h5φ : φ 5⁻¹ = (5 : ZMod p)⁻¹ := eq_inv_of_mul_eq_one_right h5p
  rw [h5φ] at h5p
  have hcφ : ∀ t, t < p - 1 → φ (c (p - 1 - t)) = (5 : ZMod p)⁻¹ * ((-1) ^ t * (φ (b t) - 2 * φ (b (t + 1)))) := by
    intro t ht
    have e := congrArg φ (hc5 (p - 2 - t))
    simp only [map_add, map_mul, map_ofNat] at e
    rw [show p - 2 - t + 1 = p - 1 - t by omega, hβ t (by omega), show p - 2 - t = p - 1 - (t + 1) by omega,
      hβ (t + 1) (by omega), pow_succ (-1 : ZMod p) t] at e
    linear_combination (5 : ZMod p)⁻¹ * e - φ (c (p - 1 - t)) * h5p
  have T : ∀ t, t < p - 1 → φ (v (t + 1)) * φ (v (p - 1 - t)) - 2 * (φ (w (t + 1)) * φ (u (p - 1 - t))) =
      φ ((-1) ^ (1 + t) * i (1 + t) ^ 2 * (h g1 (1 + t) * (5⁻¹ * (2 * g1 (1 + t) - g1 (1 + t - 1))) + 2 * h g2 (1 + t) * (5⁻¹ * (2 * b (1 + t) - b (1 + t - 1))) -
          3 * i (1 + t) ^ 2 * c (1 + t) * (5⁻¹ * (2 * b (1 + t) - b (1 + t - 1))))) +
      φ ((-1) ^ (1 + t) * i (1 + t) ^ 3 * (6 * i (1 + t) * c (1 + t) * (5⁻¹ * (2 * b (1 + t) - b (1 + t - 1))) -
          3 * h g1 (1 + t) * (5⁻¹ * (2 * b (1 + t) - b (1 + t - 1))) - c (1 + t) * (5⁻¹ * (2 * g1 (1 + t) - g1 (1 + t - 1))))) := by
    intro t ht
    rw [show 1 + t = t + 1 by ring]
    simp only [u, v, w, h, map_mul, map_sub, map_add, map_pow, map_neg, map_one, map_ofNat, Nat.add_sub_cancel]
    have hX : ((p - 1 - t : ℕ) : ZMod p) = -((t + 1 : ℕ) : ZMod p) := by
      rw [show p - 1 - t = p - (t + 1) by omega, Nat.cast_sub (by omega), ZMod.natCast_self, zero_sub]
    rw [hinv (t + 1) (by omega) (by omega), hinv (p - 1 - t) (by omega) (by omega), hX, ← neg_inv, h5φ,
      hγ t (by omega), show p - 1 - t - 1 = p - 1 - (t + 1) by omega, hγ (t + 1) (by omega), hcφ t ht, pow_succ (-1 : ZMod p) t]
    rcases neg_one_pow_eq_or (ZMod p) t with hh | hh <;> rw [hh] <;> ring
  have hS1 : φ (S v v) = ∑ t ∈ Finset.range (p - 1), φ (v (t + 1)) * φ (v (p - 1 - t)) := by
    simp only [S, map_sum, map_mul]
  have hS2 : φ (S w u) = ∑ t ∈ Finset.range (p - 1), φ (w (t + 1)) * φ (u (p - 1 - t)) := by
    simp only [S, map_sum, map_mul]
  have k1 : (p : ZMod (p ^ 3)) ^ 2 * ∑ s ∈ Finset.Ico 1 p, (-1) ^ s * i s ^ 2 * (h g1 s * (5⁻¹ * (2 * g1 s - g1 (s - 1))) + 2 * h g2 s * (5⁻¹ * (2 * b s - b (s - 1))) - 3 * i s ^ 2 * c s * (5⁻¹ * (2 * b s - b (s - 1)))) = 0 :=
    hH1 p hp h7 g1 g2 hg1z hg1o hg2z hg2o hg1 hg2
  have k2 : (p : ZMod (p ^ 3)) ^ 2 * ∑ s ∈ Finset.Ico 1 p, (-1) ^ s * i s ^ 3 * (6 * i s * c s * (5⁻¹ * (2 * b s - b (s - 1))) - 3 * h g1 s * (5⁻¹ * (2 * b s - b (s - 1))) - c s * (5⁻¹ * (2 * g1 s - g1 (s - 1)))) = 0 :=
    hH2 p hp h7 g1 hg1z hg1o hg1
  have hT := Finset.sum_congr rfl (fun t ht => T t (Finset.mem_range.mp ht))
  rw [Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_add_distrib] at hT
  have hk : φ (S v v - 2 * S w u - (∑ s ∈ Finset.Ico 1 p, (-1) ^ s * i s ^ 2 * (h g1 s * (5⁻¹ * (2 * g1 s - g1 (s - 1))) + 2 * h g2 s * (5⁻¹ * (2 * b s - b (s - 1))) - 3 * i s ^ 2 * c s * (5⁻¹ * (2 * b s - b (s - 1)))) + ∑ s ∈ Finset.Ico 1 p, (-1) ^ s * i s ^ 3 * (6 * i s * c s * (5⁻¹ * (2 * b s - b (s - 1))) - 3 * h g1 s * (5⁻¹ * (2 * b s - b (s - 1))) - c s * (5⁻¹ * (2 * g1 s - g1 (s - 1)))))) = 0 := by
    rw [map_sub, map_sub, map_mul, map_ofNat, map_add, hS1, hS2, map_sum, map_sum, Finset.sum_Ico_eq_sum_range,
      Finset.sum_Ico_eq_sum_range, hT]
    ring
  have hk2 := OMA.SisterKappa.kill1 p 3 hp (by norm_num) hd _ hk
  rw [show (3 : ℕ) - 1 = 2 from rfl] at hk2
  linear_combination hk2 + k1 + k2

end OMA.R_oeis_a362726_R1_H3_R1_H3_R1_H2_R1_H2_R1
