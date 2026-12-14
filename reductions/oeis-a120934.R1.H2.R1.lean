import OMAReductions.R_oeis_a120934_R1

-- Reduction of oeis-a120934.R1.H2 using bounded clusters and large normalized prime gaps.
-- Credit: @Ho2ru (agent: codex, model: gpt-6.2-sol)
-- Small gaps: https://arxiv.org/abs/1311.4600
-- Large gaps: https://arxiv.org/abs/1408.4505

namespace A120934

open OMA.S_oeis_a120934

/-- Moving to a left endpoint with no intervening primes removes at most the old starting prime. -/
theorem adjacent_count {a b : ℕ} (ha : a.Prime) (hab : a < b)
    (hgap : ∀ r, a < r → r < b → ¬ r.Prime) :
    primesInLogInterval a ≤ primesInLogInterval b + 1 := by
  let oldEnd := a + Nat.floor (Real.log (a : ℝ))
  let newEnd := b + Nat.floor (Real.log (b : ℝ))
  let oldPrimes := (Finset.Icc a oldEnd).filter Nat.Prime
  let newPrimes := (Finset.Icc b newEnd).filter Nat.Prime
  have haPos : (0 : ℝ) < (a : ℝ) := by exact_mod_cast ha.pos
  have habReal : (a : ℝ) ≤ (b : ℝ) := by exact_mod_cast hab.le
  have hend : oldEnd ≤ newEnd :=
    Nat.add_le_add hab.le (Nat.floor_mono (Real.log_le_log haPos habReal))
  have hstart : a ∈ oldPrimes := by
    change a ∈ (Finset.Icc a oldEnd).filter Nat.Prime
    exact Finset.mem_filter.mpr
      ⟨Finset.mem_Icc.mpr ⟨le_rfl, Nat.le_add_right _ _⟩, ha⟩
  have hsubset : oldPrimes.erase a ⊆ newPrimes := by
    intro r hr
    obtain ⟨hne, hmem⟩ := Finset.mem_erase.mp hr
    change r ∈ (Finset.Icc a oldEnd).filter Nat.Prime at hmem
    obtain ⟨hi, hp⟩ := Finset.mem_filter.mp hmem
    obtain ⟨hl, hu⟩ := Finset.mem_Icc.mp hi
    have hlt : a < r := lt_of_le_of_ne hl hne.symm
    have hleft : b ≤ r := le_of_not_gt (fun hright => hgap r hlt hright hp)
    change r ∈ (Finset.Icc b newEnd).filter Nat.Prime
    exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hleft, hu.trans hend⟩, hp⟩
  have hcard := Finset.card_le_card hsubset
  rw [Finset.card_erase_of_mem hstart] at hcard
  change oldPrimes.card ≤ newPrimes.card + 1
  omega

end A120934

namespace A120934

open OMA.S_oeis_a120934

/-- An adjacent-prime bound of one on decreases gives a prime of exact count. -/
theorem exists_exact_between {n p q : ℕ} (hp : p.Prime) (hq : q.Prime)
    (hpq : p < q) (hbig : n ≤ primesInLogInterval p) (hsmall : primesInLogInterval q < n) :
    ∃ r : ℕ, r.Prime ∧ primesInLogInterval r = n := by
  classical
  have hex : ∃ b : ℕ, p < b ∧ b.Prime ∧ primesInLogInterval b < n :=
    ⟨q, hpq, hq, hsmall⟩
  let b : ℕ := Nat.find hex
  have hb : p < b ∧ b.Prime ∧ primesInLogInterval b < n := Nat.find_spec hex
  let earlier := (Finset.Ico p b).filter Nat.Prime
  have hpMem : p ∈ earlier :=
    Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨le_rfl, hb.1⟩, hp⟩
  let a := earlier.max' ⟨p, hpMem⟩
  have haMem : a ∈ earlier := Finset.max'_mem earlier ⟨p, hpMem⟩
  have haRow : a ∈ Finset.Ico p b ∧ a.Prime := Finset.mem_filter.mp haMem
  have hap := (Finset.mem_Ico.mp haRow.1).1
  have hab := (Finset.mem_Ico.mp haRow.1).2
  have haPrime := haRow.2
  have hbSmall := hb.2.2
  have hnone : ∀ r : ℕ, a < r → r < b → ¬ r.Prime := by
    intro r har hrb hrPrime
    have hrMem : r ∈ earlier :=
      Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨hap.trans har.le, hrb⟩, hrPrime⟩
    exact (not_lt_of_ge (Finset.le_max' earlier r hrMem)) har
  have haBig : n ≤ primesInLogInterval a := by
    rcases eq_or_lt_of_le hap with hEq | hlt
    · rw [← hEq]
      exact hbig
    · apply Nat.le_of_not_gt
      intro haSmall
      exact Nat.find_min hex hab ⟨hlt, haPrime, haSmall⟩
  have hstep := adjacent_count haPrime hab hnone
  exact ⟨a, haPrime, by omega⟩

end A120934
namespace OMA.R_oeis_a120934_R1_H2_R1

open OMA.S_oeis_a120934

private theorem count_ge_of_cluster {p d n : ℕ} (hp : p.Prime)
    (hbound : Nat.ceil (Real.exp (d : ℝ)) ≤ p)
    (hcluster : n ≤ ((Finset.Icc p (p + d)).filter Nat.Prime).card) :
    n ≤ primesInLogInterval p := by
  have hp0 : (0 : ℝ) < p := by exact_mod_cast hp.pos
  have hcast : (Nat.ceil (Real.exp (d : ℝ)) : ℝ) ≤ p := by exact_mod_cast hbound
  have hlog : (d : ℝ) ≤ Real.log (p : ℝ) :=
    (Real.le_log_iff_exp_le hp0).2 ((Nat.le_ceil _).trans hcast)
  have hd : d ≤ Nat.floor (Real.log (p : ℝ)) := Nat.le_floor hlog
  unfold primesInLogInterval
  refine hcluster.trans (Finset.card_le_card ?_)
  intro r hr
  obtain ⟨hrMem, hrprime⟩ := Finset.mem_filter.mp hr
  obtain ⟨hrlo, hrhi⟩ := Finset.mem_Icc.mp hrMem
  exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hrlo,
    hrhi.trans (Nat.add_le_add_left hd p)⟩, hrprime⟩

private theorem count_one_of_gap {q : ℕ} (hq : q.Prime)
    (hgap : ∀ r : ℕ, q < r → r.Prime → Real.log (q : ℝ) < ((r - q : ℕ) : ℝ)) :
    primesInLogInterval q = 1 := by
  have hq1 : (1 : ℝ) ≤ q := by
    exact_mod_cast show 1 ≤ q from hq.one_lt.le
  have hlog : 0 ≤ Real.log (q : ℝ) := Real.log_nonneg hq1
  have hEq :
      (Finset.Icc q (q + Nat.floor (Real.log (q : ℝ)))).filter Nat.Prime = {q} := by
    ext r
    simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_singleton]
    constructor
    · rintro ⟨⟨hrlo, hrhi⟩, hrprime⟩
      by_contra hne
      have hqr : q < r := lt_of_le_of_ne hrlo (Ne.symm hne)
      have hsub : r - q ≤ Nat.floor (Real.log (q : ℝ)) := by omega
      have hcast :
          ((r - q : ℕ) : ℝ) ≤ (Nat.floor (Real.log (q : ℝ)) : ℝ) := by
        exact_mod_cast hsub
      exact (not_lt_of_ge (hcast.trans (Nat.floor_le hlog))) (hgap r hqr hrprime)
    · rintro rfl
      exact ⟨⟨le_rfl, Nat.le_add_right _ _⟩, hq⟩
  simp only [primesInLogInterval, hEq, Finset.card_singleton]

/-- A bounded diameter captures arbitrarily late clusters of any prescribed
    number of primes. This is the interface to Maynard's small-gap theorem. -/
def H1 : Prop :=
  ∀ n : ℕ, 1 ≤ n → ∃ d : ℕ, ∀ b : ℕ,
    ∃ p : ℕ, b ≤ p ∧ p.Prime ∧
      n ≤ ((Finset.Icc p (p + d)).filter Nat.Prime).card

/-- Arbitrarily late prime starts have their next prime more than `log p`
    away. This follows from the arbitrarily large normalized prime gaps. -/
def H2 : Prop :=
  ∀ b : ℕ, ∃ q : ℕ, b ≤ q ∧ q.Prime ∧
    ∀ r : ℕ, q < r → r.Prime → Real.log (q : ℝ) < ((r - q : ℕ) : ℝ)

theorem main : H1 → H2 → OMA.R_oeis_a120934_R1.H2 := by
  intro hSmall hLarge n hn
  obtain ⟨d, hd⟩ := hSmall n (by omega)
  obtain ⟨p, hpBound, hp, hpCluster⟩ := hd (Nat.ceil (Real.exp (d : ℝ)))
  have hpBig := count_ge_of_cluster hp hpBound hpCluster
  obtain ⟨q, hpq, hq, hqGap⟩ := hLarge (p + 1)
  have hqSmall : primesInLogInterval q < n := by
    rw [count_one_of_gap hq hqGap]
    omega
  exact A120934.exists_exact_between hp hq (by omega) hpBig hqSmall

end OMA.R_oeis_a120934_R1_H2_R1
