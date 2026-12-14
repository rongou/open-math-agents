import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R10_H1_R1_H3_R2_H2_R1

-- SPDX-License-Identifier: Apache-2.0
-- Credit: @Zamirk, assisted by OpenAI Codex (GPT-6).
-- The statement and descending-shift idea are from @bennybuoy's reduction.
-- https://github.com/lefttosolve2/open-math-agents/pull/101347

namespace ShiftSupport

open Finset

/-- An eligible prime divisor of q+1 is at most half of q+1. -/
lemma descent {b q p : ℕ} (he : 2 ∣ b) (hq : q.Prime) (hn : ¬ q ∣ b)
    (hp : p.Prime) (hm : ¬ p ∣ b) (hd : p ∣ q+1) : 2*p ≤ q+1 := by
  have oddq := Nat.odd_iff.mp (hq.odd_of_ne_two (by rintro rfl; contradiction))
  have cop := (Nat.coprime_primes Nat.prime_two hp).mpr
    (by intro h; exact hm (h ▸ he))
  exact Nat.le_of_dvd (by omega) (cop.mul_dvd_of_dvd_of_dvd (by omega) hd)

/-- No bound on S is necessary. A largest unreachable prime would have to
come from a still larger unreachable prime. -/
lemma generated {b u : ℕ} {S : Finset ℕ} (he : 2 ∣ b) (hu : 0 < u)
    (hs : ∀ p ∈ S, Nat.Prime p ∧ ¬ p ∣ b)
    (bal : u * (∏ p ∈ S, (1+p)) = (2*b) * ∏ p ∈ S, p) (x : ℕ) :
    x ∈ S ↔ ∃ r ∈ u.primeFactors, ¬ r ∣ b ∧
      Relation.ReflTransGen (fun q t : ℕ => t.Prime ∧ ¬ t ∣ b ∧ t ∣ q+1) r x := by
  classical
  let R := fun q t : ℕ => t.Prime ∧ ¬ t ∣ b ∧ t ∣ q+1
  let seen := fun p => ∃ r ∈ u.primeFactors, ¬ r ∣ b ∧ Relation.ReflTransGen R r p
  constructor
  · intro hx
    change seen x
    by_contra hn
    obtain ⟨p, hp, top⟩ := (S.filter (fun t => ¬ seen t)).exists_max_image id
      ⟨x, mem_filter.mpr ⟨hx, hn⟩⟩
    obtain ⟨hps, miss⟩ := mem_filter.mp hp
    obtain ⟨pp, pb⟩ := hs p hps
    have d : p ∣ u * ∏ t ∈ S, (1+t) := by
      rw [bal]
      exact dvd_mul_of_dvd_right (dvd_prod_of_mem (fun t => t) hps) _
    rcases pp.dvd_mul.mp d with root | next
    · exact miss ⟨p, Nat.mem_primeFactors.mpr ⟨pp, root, hu.ne'⟩, pb, .refl⟩
    obtain ⟨q, hq, hd⟩ := pp.prime.exists_mem_finset_dvd next
    rw [add_comm] at hd
    have mq : ¬ seen q := by
      rintro ⟨r, hr, rb, path⟩
      exact miss ⟨r, hr, rb, path.tail (show R q p from ⟨pp, pb, hd⟩)⟩
    have hle : q ≤ p := top q (mem_filter.mpr ⟨hq, mq⟩)
    have bound := descent he (hs q hq).1 (hs q hq).2 pp pb hd
    have := pp.two_le
    omega
  · have forced (p : ℕ) (pp : p.Prime) (pb : ¬ p ∣ b)
        (hd : p ∣ u * ∏ t ∈ S, (1+t)) : p ∈ S := by
      rw [bal] at hd
      have ne : ¬ p ∣ 2*b := fun h =>
        pb ((pp.dvd_mul.mp h).elim (fun h2 => h2.trans he) id)
      obtain ⟨q, hq, d⟩ := pp.prime.exists_mem_finset_dvd ((pp.dvd_mul.mp hd).resolve_left ne)
      exact (Nat.prime_dvd_prime_iff_eq pp (hs q hq).1).mp d ▸ hq
    rintro ⟨r, hr, rb, path⟩
    induction path with
    | refl =>
      exact forced r (Nat.prime_of_mem_primeFactors hr) rb
        (dvd_mul_of_dvd_left (Nat.dvd_of_mem_primeFactors hr) _)
    | @tail q p _ edge ih =>
      obtain ⟨pp, pb, hd⟩ := edge
      rw [add_comm] at hd
      exact forced p pp pb (dvd_mul_of_dvd_right
        (hd.trans (dvd_prod_of_mem (fun t => 1+t) ih)) _)

end ShiftSupport

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H2_R10_H1_R1_H3_R2_H2_R1.H1 := by
  classical
  intro b u S _ he hu sub hs bal
  ext p
  rw [Finset.mem_filter]
  exact ⟨fun h => ⟨sub h, (ShiftSupport.generated he hu hs bal p).mp h⟩,
    fun h => (ShiftSupport.generated he hu hs bal p).mpr h.2⟩
