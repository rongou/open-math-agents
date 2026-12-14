import OMAReductions.R_Erdos396_erdos_396_R1_H2_R1_H2_R3_H2_R2

-- Reduction Erdos396.erdos_396.R1.H2.R1.H2.R3.H2.R2.H3.R3
-- Credit: @drdedge

/-!
# Bottom-Dyadic Kummer Quotient Sieve (`R1.H2.R1.H2.R3.H2.R2.H3.R3`)

Previously we needed `d ≥ d₀` and arbitrarily large `N` such that more than `N / d` integers
`18 ≤ n < N` satisfy `p ∣ n.centralBinom` for every prime `p` with `N < p ^ d` dividing
`n.descFactorial 18`.

This file discharges the entire bottom dyadic band `N < p ^ d ≤ 2 * N` unconditionally inside
`main` (~125 lines):
1. `prime_dvd_descFactorial_exists`: locates an offset `i ≤ 17` with `p ∣ n - i`;
2. `centralBinom_dvd_of_digit`: shows any high base-`p` digit `2 * ((n / p ^ r) % p) ≥ p` forces
   `p ∣ n.centralBinom` via Kummer carries;
3. `bad_shift_card_le`: embeds `{18 ≤ n < N | p ∣ n - i ∧ ¬ p ∣ n.centralBinom}` into
   `Sd(p, d - 1).image (fun q => i + p * q)` via `q = n / p`, bounding each `(p, i)` failure set
   by `((p + 1) / 2) ^ (d - 1)` using `H1`, leaving only the upper regime `2 * N < p ^ d` (`H2`).
-/

namespace OMA.R_Erdos396_erdos_396_R1_H2_R1_H2_R3_H2_R2_H3_R3

open Finset
open scoped Classical BigOperators

lemma prime_dvd_descFactorial_exists {n p : ℕ} (hp : p.Prime) :
    ∀ m : ℕ, p ∣ n.descFactorial (m + 1) → ∃ i ≤ m, p ∣ n - i
  | 0, hdvd => by
      rw [Nat.descFactorial_one] at hdvd
      exact ⟨0, le_rfl, by simpa using hdvd⟩
  | m + 1, hdvd => by
      rw [Nat.descFactorial_succ] at hdvd
      rcases hp.dvd_mul.mp hdvd with hhead | htail
      · exact ⟨m + 1, le_rfl, hhead⟩
      · obtain ⟨i, hi, hpi⟩ := prime_dvd_descFactorial_exists hp m htail
        exact ⟨i, by omega, hpi⟩

lemma centralBinom_dvd_of_digit {n p r : ℕ} (hp : p.Prime) (hd : p ≤ 2 * ((n / p ^ r) % p)) :
    p ∣ n.centralBinom := by
  have hquot := Nat.div_mul_le_self (n % p ^ (r + 1)) (p ^ r)
  rw [pow_succ, Nat.mod_mul_right_div_self] at hquot
  have hcarry : p ^ (r + 1) ≤ 2 * (n % p ^ (r + 1)) := by
    rw [pow_succ]
    calc
      p ^ r * p ≤ p ^ r * (2 * ((n / p ^ r) % p)) := Nat.mul_le_mul_left _ hd
      _ = 2 * (((n / p ^ r) % p) * p ^ r) := by ring
      _ ≤ 2 * (n % (p ^ r * p)) := Nat.mul_le_mul_left _ hquot
  have hlog : r + 1 ≤ Nat.log p (n + n) := by
    rw [← two_mul]
    exact Nat.le_log_of_pow_le hp.one_lt
      (hcarry.trans (Nat.mul_le_mul_left 2 (Nat.mod_le n _)))
  have hfac : n.centralBinom.factorization p =
      ((Ico 1 (Nat.log p (n + n) + 1)).filter
        fun j => p ^ j ≤ n % p ^ j + n % p ^ j).card := by
    rw [Nat.centralBinom_eq_two_mul_choose, two_mul]
    exact Nat.factorization_choose' hp (Nat.lt_succ_self _)
  have hpos : 1 ≤ n.centralBinom.factorization p := by
    rw [hfac]
    exact Nat.succ_le_of_lt (card_pos.mpr ⟨r + 1,
      mem_filter.mpr ⟨mem_Ico.mpr ⟨by omega, by omega⟩, by simpa [two_mul] using hcarry⟩⟩)
  by_contra hndvd
  have h0 := Nat.factorization_eq_zero_of_not_dvd hndvd
  omega

lemma bad_shift_card_le {N d p i : ℕ} (hp : p.Prime) (hd : 1 ≤ d) (hip : i < p) (hNp : N < p ^ d)
    (hlow : ((range (p ^ (d - 1))).filter
      (fun c => ∀ r ∈ range (d - 1), 2 * ((c / p ^ r) % p) < p)).card ≤ ((p + 1) / 2) ^ (d - 1)) :
    ((range N).filter (fun n => 18 ≤ n ∧ i ≤ n ∧ p ∣ n - i ∧ ¬ p ∣ n.centralBinom)).card ≤
      ((p + 1) / 2) ^ (d - 1) := by
  let Sd := (range (p ^ (d - 1))).filter
    (fun c => ∀ r ∈ range (d - 1), 2 * ((c / p ^ r) % p) < p)
  have hsub : (range N).filter (fun n => 18 ≤ n ∧ i ≤ n ∧ p ∣ n - i ∧ ¬ p ∣ n.centralBinom) ⊆
      Sd.image (fun q => i + p * q) := by
    intro n hn
    simp only [mem_filter, mem_range] at hn
    obtain ⟨hnN, _, hin, ⟨k, hk⟩, hncb⟩ := hn
    have hn_eq : n = i + p * k := by omega
    have hnmod : n % p = i := by
      rw [hn_eq, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hip]
    rw [mem_image]
    refine ⟨n / p, ?_, ?_⟩
    · simp only [Sd, mem_filter, mem_range]
      refine ⟨?_, ?_⟩
      · rw [Nat.div_lt_iff_lt_mul hp.pos]
        have hpd : p ^ (d - 1) * p = p ^ d := by
          rw [← pow_succ, show d - 1 + 1 = d by omega]
        omega
      · intro r hr
        rw [Nat.div_div_eq_div_mul, ← pow_succ']
        by_contra hge
        have hdig_ge : p ≤ 2 * ((n / p ^ (r + 1)) % p) := by omega
        exact hncb (centralBinom_dvd_of_digit hp hdig_ge)
    · calc
        i + p * (n / p) = n % p + p * (n / p) := by rw [hnmod]
        _ = n := Nat.mod_add_div n p
  calc
    _ ≤ (Sd.image (fun q => i + p * q)).card := card_le_card hsub
    _ ≤ Sd.card := card_image_le
    _ ≤ ((p + 1) / 2) ^ (d - 1) := hlow

/-- Unconditional upper bound on base-`p` numbers below `p ^ d` with all `d` digits below `p / 2`. -/
def H1 : Prop :=
  ∀ p d : ℕ, 2 ≤ p →
    ((Finset.range (p ^ d)).filter (fun c => ∀ r ∈ Finset.range d, 2 * ((c / p ^ r) % p) < p)).card ≤
      ((p + 1) / 2) ^ d

/-- Remaining upper-dyadic (`2 * N < p ^ d`) carry density above the bottom-dyadic quotient loss. -/
def H2 : Prop :=
  ∀ d₀ : ℕ, ∃ d ≥ max d₀ 20, ∀ L : ℕ, ∃ N ≥ max L (36 ^ d),
    let P_band := (Finset.range (N + 1)).filter
      (fun p => p.Prime ∧ N < p ^ d ∧ p ^ d ≤ 2 * N)
    N + d * (∑ p ∈ P_band, 18 * ((p + 1) / 2) ^ (d - 1)) <
      d * ((Finset.range N).filter (fun n => 18 ≤ n ∧
        ∀ p : ℕ, p.Prime → 2 * N < p ^ d → p ∣ n.descFactorial 18 → p ∣ n.centralBinom)).card

theorem main : H1 → H2 → OMA.R_Erdos396_erdos_396_R1_H2_R1_H2_R3_H2_R2.H3 := by
  intro h1 h2 _hp1 _hp2 d₀
  obtain ⟨d, hd_max, hN_all⟩ := h2 d₀
  have hd0 : d₀ ≤ d := le_trans (le_max_left _ _) hd_max
  have hd20 : 20 ≤ d := le_trans (le_max_right _ _) hd_max
  refine ⟨d, hd0, fun L => ?_⟩
  obtain ⟨N, hN_max, hsurplus⟩ := hN_all L
  have hNL : L ≤ N := le_trans (le_max_left _ _) hN_max
  have hN36 : 36 ^ d ≤ N := le_trans (le_max_right _ _) hN_max
  let P_band := (range (N + 1)).filter (fun p => p.Prime ∧ N < p ^ d ∧ p ^ d ≤ 2 * N)
  let G_hi := (range N).filter (fun n => 18 ≤ n ∧
    ∀ p : ℕ, p.Prime → 2 * N < p ^ d → p ∣ n.descFactorial 18 → p ∣ n.centralBinom)
  let G_full := (range N).filter (fun n => 18 ≤ n ∧
    ∀ p : ℕ, p.Prime → N < p ^ d → p ∣ n.descFactorial 18 → p ∣ n.centralBinom)
  let Bad (p i : ℕ) := (range N).filter
    (fun n => 18 ≤ n ∧ i ≤ n ∧ p ∣ n - i ∧ ¬ p ∣ n.centralBinom)
  let U := P_band.biUnion (fun p => (range 18).biUnion (fun i => Bad p i))
  have hcov : G_hi ⊆ U ∪ G_full := by
    intro n hn
    by_cases hfull : n ∈ G_full
    · exact mem_union_right _ hfull
    · refine mem_union_left _ ?_
      simp only [G_hi, mem_filter, mem_range] at hn
      obtain ⟨hnN, hn18, hhi⟩ := hn
      have hnot : ¬ (∀ p : ℕ, p.Prime → N < p ^ d → p ∣ n.descFactorial 18 → p ∣ n.centralBinom) := by
        intro hall
        exact hfull (mem_filter.mpr ⟨mem_range.mpr hnN, hn18, hall⟩)
      push Not at hnot
      obtain ⟨p, hp, hNp, hpdesc, hncb⟩ := hnot
      have hp2N : p ^ d ≤ 2 * N := by
        by_contra hgt
        exact hncb (hhi p hp (by omega) hpdesc)
      obtain ⟨i, hi17, hpni⟩ := prime_dvd_descFactorial_exists hp 17 hpdesc
      have hple : p ≤ n - i := Nat.le_of_dvd (by omega) hpni
      have hp_band : p ∈ P_band :=
        mem_filter.mpr ⟨mem_range.mpr (by omega), hp, hNp, hp2N⟩
      exact mem_biUnion.mpr ⟨p, hp_band, mem_biUnion.mpr ⟨i, mem_range.mpr (by omega),
        mem_filter.mpr ⟨mem_range.mpr hnN, hn18, by omega, hpni, hncb⟩⟩⟩
  have hU_card : U.card ≤ ∑ p ∈ P_band, 18 * ((p + 1) / 2) ^ (d - 1) := by
    calc
      U.card ≤ ∑ p ∈ P_band, ((range 18).biUnion (fun i => Bad p i)).card := card_biUnion_le
      _ ≤ ∑ p ∈ P_band, ∑ i ∈ range 18, (Bad p i).card :=
          sum_le_sum (fun _ _ => card_biUnion_le)
      _ ≤ ∑ p ∈ P_band, ∑ _i ∈ range 18, ((p + 1) / 2) ^ (d - 1) := by
          refine sum_le_sum (fun p hpB => sum_le_sum (fun i hi => ?_))
          simp only [P_band, mem_filter] at hpB
          obtain ⟨_, hp, hNp, _⟩ := hpB
          have hp36 : 36 < p := by
            by_contra hle
            have hpow : p ^ d ≤ 36 ^ d := Nat.pow_le_pow_left (by omega) d
            omega
          have hi18 := mem_range.mp hi
          exact bad_shift_card_le hp (by omega) (by omega) hNp (by convert h1 p (d - 1) hp.two_le)
      _ = ∑ p ∈ P_band, 18 * ((p + 1) / 2) ^ (d - 1) := by
          simp [sum_const, card_range]
  have hG_le : G_hi.card ≤ U.card + G_full.card :=
    (card_le_card hcov).trans (card_union_le _ _)
  have hmul : d * G_hi.card ≤ d * U.card + d * G_full.card := by
    rw [← Nat.mul_add]
    exact Nat.mul_le_mul_left d hG_le
  have hmul_U : d * U.card ≤ d * (∑ p ∈ P_band, 18 * ((p + 1) / 2) ^ (d - 1)) :=
    Nat.mul_le_mul_left d hU_card
  have hsurplus' : N + d * (∑ p ∈ P_band, 18 * ((p + 1) / 2) ^ (d - 1)) < d * G_hi.card :=
    hsurplus
  refine ⟨N, hNL, ?_⟩
  change N < d * G_full.card
  omega

end OMA.R_Erdos396_erdos_396_R1_H2_R1_H2_R3_H2_R2_H3_R3
