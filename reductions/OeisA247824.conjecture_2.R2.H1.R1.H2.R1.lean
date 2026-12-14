import OMAReductions.R_OeisA247824_conjecture_2_R2_H1_R1
import Mathlib.NumberTheory.PrimeCounting
import Mathlib.Data.Nat.Sqrt
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma

-- Reduction OeisA247824.conjecture_2.R2.H1.R1.H2.R1 of step OeisA247824.conjecture_2.R2.H1.R1.H2
-- Credit: @Zihanbubu

namespace OMA.R_OeisA247824_conjecture_2_R2_H1_R1_H2_R1

open Finset

private theorem minFac_mul_eq {p q : ℕ} (hp : p.Prime) (hq : p ≤ q.minFac) :
    (p * q).minFac = p := by
  apply le_antisymm (Nat.minFac_le_of_dvd hp.two_le (dvd_mul_right p q))
  have lower : p * q = 1 ∨ p ≤ (p * q).minFac := Nat.le_minFac.mpr fun r hr hd => by
    rcases hr.dvd_mul.mp hd with hd | hd
    · rcases (Nat.dvd_prime hp).mp hd with h | h
      · exact (hr.ne_one h).elim
      · exact h.ge
    · exact (Nat.le_minFac.mp (Or.inr hq)) r hr hd
  rcases lower with h | h
  · exact (hp.not_dvd_one (h ▸ dvd_mul_right p q)).elim
  · exact h

private theorem prime_cofactor {n t : ℕ} (hn : 2 ≤ n) (hc : ¬n.Prime)
    (ht : t < n.minFac) (hcut : n < (t + 1)^3) :
    ∃ q : ℕ, q.Prime ∧ n.minFac ≤ q ∧ n = n.minFac * q := by
  obtain ⟨q, he⟩ := Nat.minFac_dvd n
  have htwo : 2 ≤ q := by
    by_contra! h
    have hcases : q = 0 ∨ q = 1 := by omega
    rcases hcases with rfl | rfl
    · simp at he
      omega
    · simp at he
      exact hc (he.symm ▸ Nat.minFac_prime (by omega : n ≠ 1))
  have hdiv : q ∣ n := ⟨n.minFac, he.trans (Nat.mul_comm _ _)⟩
  have hleast : n.minFac ≤ q.minFac :=
    Nat.minFac_le_of_dvd (Nat.minFac_prime (by omega : q ≠ 1)).two_le ((Nat.minFac_dvd q).trans hdiv)
  refine ⟨q, ?_, hleast.trans (Nat.minFac_le (by omega)), he⟩
  by_contra hq
  have hsq : (t + 1)^2 ≤ q := (Nat.pow_le_pow_left (ht.trans_le hleast) 2).trans
    (Nat.minFac_sq_le_self (by omega) hq)
  have hprod : (t + 1) * (t + 1)^2 ≤ n.minFac * q := Nat.mul_le_mul ht hsq
  rw [← he, ← pow_succ'] at hprod
  exact (not_lt_of_ge hprod) hcut

private theorem primes_interval {lo hi : ℕ} :
    ((Icc lo hi).filter Nat.Prime).card = hi.primeCounting - (lo - 1).primeCounting := by
  have e : (Icc lo hi).filter Nat.Prime = hi.primesLE \ (lo - 1).primesLE := by
    ext n
    simp only [mem_filter, mem_Icc, mem_sdiff, Nat.mem_primesLE]
    constructor
    · rintro ⟨⟨hlo, hhi⟩, hp⟩
      exact ⟨⟨hhi, hp⟩, by have := hp.two_le; omega⟩
    · rintro ⟨⟨hhi, hp⟩, hnot⟩
      refine ⟨⟨?_, hhi⟩, hp⟩
      by_contra! hlo
      exact hnot ⟨by omega, hp⟩
  rw [e, ← Nat.primesLE_card_eq_primeCounting hi, ← Nat.primesLE_card_eq_primeCounting (lo - 1)]
  by_cases h : lo - 1 ≤ hi
  · exact card_sdiff_of_subset (Nat.primesLE_mono h)
  · have hs := Nat.primesLE_mono (Nat.le_of_lt (Nat.lt_of_not_ge h))
    rw [sdiff_eq_empty_iff_subset.mpr hs, card_empty, Nat.sub_eq_zero_of_le (card_le_card hs)]

private theorem semiprime_correction {x t : ℕ} (hcut : x < (t + 1)^3) :
    ((Icc 2 x).filter fun n => n.Prime ∨ t < n.minFac).card = x.primeCounting +
      (∑ p ∈ (Icc (t + 1) x.sqrt).filter Nat.Prime,
        ((x / p).primeCounting - (p - 1).primeCounting)) := by
  let kept := (Icc 2 x).filter fun n => n.Prime ∨ t < n.minFac
  let primes := (Icc (t + 1) x.sqrt).filter Nat.Prime
  let pairs := primes.sigma fun p => (Icc p (x / p)).filter Nat.Prime
  let composites := kept.filter fun n => ¬n.Prime
  have hcard : pairs.card = composites.card := by
    apply card_bij (fun pair _ => pair.1 * pair.2)
    · rintro ⟨p, q⟩ h
      simp only [pairs, primes, mem_sigma, mem_filter, mem_Icc] at h
      obtain ⟨⟨⟨htp, _⟩, hp⟩, ⟨⟨hpq, hqx⟩, hq⟩⟩ := h
      have hmin := minFac_mul_eq hp (by rwa [hq.minFac_eq])
      have hnot : ¬(p*q).Prime := by
        intro hn
        have h := hn.minFac_eq
        rw [hmin] at h
        have hlt := Nat.mul_lt_mul_of_pos_left hq.one_lt hp.pos
        omega
      have hle := (Nat.le_div_iff_mul_le hp.pos).mp hqx
      have htwo : 2 ≤ p * q := hp.two_le.trans (Nat.le_mul_of_pos_right _ hq.pos)
      simp [composites, kept, mem_Icc, hmin, hnot, htwo, show p*q ≤ x by rwa [mul_comm], show t < p by omega]
    · rintro ⟨p,q⟩ ha ⟨r,s⟩ hb he
      simp only [pairs, primes, mem_sigma, mem_filter, mem_Icc] at ha hb
      have h₁ : (p*q).minFac = p := minFac_mul_eq ha.1.2 (by rw [ha.2.2.minFac_eq]; exact ha.2.1.1)
      have h₂ : (r*s).minFac = r := minFac_mul_eq hb.1.2 (by rw [hb.2.2.minFac_eq]; exact hb.2.1.1)
      have e : p = r := h₁.symm.trans ((congrArg Nat.minFac he).trans h₂)
      subst r
      have eq : q = s := Nat.eq_of_mul_eq_mul_left ha.1.2.pos he
      cases eq
      rfl
    · intro n hn
      simp only [composites, kept, mem_filter, mem_Icc] at hn
      obtain ⟨⟨⟨hn2, hnx⟩, hkeep⟩, hnot⟩ := hn
      have hlt := hkeep.resolve_left hnot
      obtain ⟨q, hq, hpq, he⟩ := prime_cofactor hn2 hnot hlt (hnx.trans_lt hcut)
      let p := n.minFac
      have hp : p.Prime := Nat.minFac_prime (by omega)
      have hle : p * q ≤ x := he ▸ hnx
      have hps : p ≤ x.sqrt := Nat.le_sqrt.mpr ((Nat.mul_le_mul_left p hpq).trans hle)
      have hqx : q ≤ x / p := (Nat.le_div_iff_mul_le hp.pos).mpr (by simpa [mul_comm] using hle)
      refine ⟨⟨p,q⟩, ?_, he.symm⟩
      simpa [pairs, primes, mem_Icc, hq, hqx, hp, hps] using (show t < p ∧ p ≤ q from ⟨hlt, hpq⟩)
  have hc := card_filter_add_card_filter_not (s := kept) (p := Nat.Prime)
  have hprimes : kept.filter Nat.Prime = (Icc 2 x).filter Nat.Prime := by
    ext n
    simp only [kept, mem_filter, mem_Icc]
    tauto
  change (kept.filter Nat.Prime).card + composites.card = kept.card at hc
  rw [hprimes, primes_interval, Nat.primeCounting_one, Nat.sub_zero, ← hcard, card_sigma] at hc
  change kept.card = _
  rw [← hc]
  apply congrArg (x.primeCounting + ·)
  exact sum_congr rfl fun _ _ => primes_interval

/-- Count after sieving by primes up to the cube root, with the primes themselves retained. -/
def H1 : Prop :=
  ((Icc 2 81744924555067).filter fun n => n.Prime ∨ 43399 < n.minFac).card = 4327835360391

/-- The semiprime correction uses prime counts only up to the input divided by 43400. -/
def H2 : Prop :=
  (∑ p ∈ (Icc 43400 9041289).filter Nat.Prime,
    ((81744924555067 / p).primeCounting - (p - 1).primeCounting)) = 1690902959215

theorem main : H1 → H2 → OMA.R_OeisA247824_conjecture_2_R2_H1_R1.H2 := by
  intro h1 h2
  have h := semiprime_correction (x := 81744924555067) (t := 43399) (by decide +kernel)
  have hs : Nat.sqrt 81744924555067 = 9041289 := Nat.eq_sqrt'.mpr (by decide +kernel) |>.symm
  rw [hs] at h
  unfold H1 at h1
  unfold H2 at h2
  rw [show 43399 + 1 = 43400 by rfl, h1, h2] at h
  change Nat.primeCounting 81744924555067 = 2636932401176
  omega

end OMA.R_OeisA247824_conjecture_2_R2_H1_R1_H2_R1
