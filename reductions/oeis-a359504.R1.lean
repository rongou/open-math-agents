import OMAStatements.S_oeis_a359504
import Mathlib

/-!
# A359504 reduces to large first products

Let q be the least prime missing from the current prefix. Two distinct new
prime factors of P + 1 would contribute a divisor at least q(q+1).
If P + 1 also has a previously seen prime factor, the necessary lower bound
doubles. Any smaller candidate product for the greedy rule therefore proves
safety at that step. In particular, q - 1 works when squarefree. The number
2q - 1 also works when squarefree and composite, since all of its prime
factors are then below q. The two remaining cases distinguish whether the
first product plus one contains a previously seen prime factor.

Source: https://oeis.org/A359504
-/

namespace OMA.R_oeis_a359504_R1

open OMA.S_oeis_a359504

private theorem least_missing (l : List ℕ) :
    ∃ q : ℕ, q.Prime ∧ q ∉ l ∧ ∀ p < q, p.Prime → p ∈ l := by
  have h : ∃ q : ℕ, q.Prime ∧ q ∉ l := by
    obtain ⟨p, hp, hprime⟩ := Nat.exists_infinite_primes (l.toFinset.sup id + 1)
    refine ⟨p, hprime, ?_⟩
    intro hm
    have hle := Finset.le_sup (f := id) (List.mem_toFinset.mpr hm)
    simp only [id_eq] at hle
    omega
  refine ⟨Nat.find h, (Nat.find_spec h).1, (Nat.find_spec h).2, ?_⟩
  intro p hp hprime
  by_contra hm
  exact (not_le_of_gt hp) (Nat.find_min' h ⟨hprime, hm⟩)

private theorem pair_factor_bound (l : List ℕ) (m q : ℕ)
    (hq : ∀ p < q, p.Prime → p ∈ l)
    (hm : 1 < (m.primeFactors.filter (fun p => p ∉ l)).card) :
    ∃ u v : ℕ, u.Prime ∧ v.Prime ∧ u ≠ v ∧ u ∉ l ∧ v ∉ l ∧
      u * v ∣ m ∧ q * (q + 1) ≤ u * v := by
  obtain ⟨u, hu, v, hv, hne⟩ := Finset.one_lt_card.mp hm
  obtain ⟨hu, hul⟩ := Finset.mem_filter.mp hu
  obtain ⟨hv, hvl⟩ := Finset.mem_filter.mp hv
  obtain ⟨hup, hud, _⟩ := Nat.mem_primeFactors.mp hu
  obtain ⟨hvp, hvd, _⟩ := Nat.mem_primeFactors.mp hv
  have hqu : q ≤ u := le_of_not_gt fun h => hul (hq u h hup)
  have hqv : q ≤ v := le_of_not_gt fun h => hvl (hq v h hvp)
  refine ⟨u, v, hup, hvp, hne, hul, hvl, ?_, ?_⟩
  · have hcop : Nat.Coprime u v :=
      hup.coprime_iff_not_dvd.mpr (fun hd => hne ((Nat.prime_dvd_prime_iff_eq hup hvp).mp hd))
    exact hcop.mul_dvd_of_dvd_of_dvd hud hvd
  · rcases lt_or_gt_of_ne hne with h | h
    · exact Nat.mul_le_mul hqu (by omega)
    · rw [Nat.mul_comm u v]
      exact Nat.mul_le_mul hqv (by omega)

private theorem known_factor_bound (l : List ℕ) (m q : ℕ)
    (hq : ∀ p < q, p.Prime → p ∈ l) (hm : 0 < m)
    (hmul : 1 < (m.primeFactors.filter (fun p => p ∉ l)).card)
    (hk : ∃ r ∈ l, r.Prime ∧ r ∣ m) :
    2 * (q * (q + 1)) ≤ m := by
  obtain ⟨u, v, hu, hv, _, hul, hvl, hd, hbound⟩ := pair_factor_bound l m q hq hmul
  obtain ⟨r, hr, hrp, hrd⟩ := hk
  have hrne (p : ℕ) (hp : p.Prime) (hpl : p ∉ l) : ¬ r ∣ p := by
    intro he
    exact hpl ((Nat.prime_dvd_prime_iff_eq hrp hp).mp he ▸ hr)
  have hrc : Nat.Coprime r (u * v) := hrp.coprime_iff_not_dvd.mpr (fun hd' =>
    (hrp.dvd_mul.mp hd').elim (hrne u hu hul) (hrne v hv hvl))
  exact (Nat.mul_le_mul hrp.two_le hbound).trans
    (Nat.le_of_dvd hm (hrc.mul_dvd_of_dvd_of_dvd hrd hd))

theorem safe_step_of_small_product (l : List ℕ) (q P : ℕ)
    (hq : ∀ p < q, p.Prime → p ∈ l)
    (hP : P ∈ prods l)
    (hnew : ∃ r : ℕ, r.Prime ∧ r ∣ P + 1 ∧ r ∉ l)
    (hsmall : P + 1 < q * (q + 1)) :
    ((firstP l + 1).primeFactors.filter (fun p => p ∉ l)).card ≤ 1 := by
  have hle : firstP l ≤ P := Nat.sInf_le ⟨hP, hnew⟩
  by_contra! hm
  obtain ⟨u,v,_,_,_,_,_,hd,hb⟩ := pair_factor_bound l (firstP l + 1) q hq hm
  have hh := Nat.le_of_dvd (Nat.succ_pos (firstP l)) hd
  omega

theorem safe_step_of_smooth_squarefree (l : List ℕ) (q P : ℕ)
    (hqprime : q.Prime) (hqmissing : q ∉ l) (hq : ∀ p < q, p.Prime → p ∈ l)
    (hs : Squarefree P) (hsmooth : ∀ p ∈ P.primeFactors, p < q)
    (hd : q ∣ P + 1) (hsmall : P + 1 < q * (q + 1)) :
    ((firstP l + 1).primeFactors.filter (fun p => p ∉ l)).card ≤ 1 := by
  refine safe_step_of_small_product l q P hq ?_ ⟨q, hqprime, hd, hqmissing⟩ hsmall
  refine Finset.mem_image.mpr ⟨P.primeFactors, Finset.mem_powerset.mpr ?_,
    Nat.prod_primeFactors_of_squarefree hs⟩
  intro p hp
  exact List.mem_toFinset.mpr (hq p (hsmooth p hp) (Nat.prime_of_mem_primeFactors hp))

/-- In particular, a squarefree predecessor of the least missing prime is a safe witness. -/
theorem safe_step_of_squarefree (l : List ℕ) (q : ℕ)
    (hqprime : q.Prime) (hqmissing : q ∉ l) (hq : ∀ p < q, p.Prime → p ∈ l)
    (hs : Squarefree (q - 1)) :
    ((firstP l + 1).primeFactors.filter (fun p => p ∉ l)).card ≤ 1 := by
  have hsum : q - 1 + 1 = q := by have := hqprime.two_le; omega
  refine safe_step_of_smooth_squarefree l q (q - 1) hqprime hqmissing hq hs ?_ ?_ ?_
  · intro p hp
    have := Nat.le_of_mem_primeFactors hp
    omega
  · rw [hsum]
  · rw [hsum]
    have := hqprime.two_le
    nlinarith

/-- A squarefree composite number one below twice the least missing prime is also safe. -/
theorem safe_step_of_double (l : List ℕ) (q : ℕ)
    (hqprime : q.Prime) (hqmissing : q ∉ l) (hq : ∀ p < q, p.Prime → p ∈ l)
    (hs : Squarefree (2 * q - 1)) (hc : ¬ (2 * q - 1).Prime) :
    ((firstP l + 1).primeFactors.filter (fun p => p ∉ l)).card ≤ 1 := by
  have hq₂ := hqprime.two_le
  have hsum : 2 * q - 1 + 1 = 2 * q := by omega
  refine safe_step_of_smooth_squarefree l q (2 * q - 1) hqprime hqmissing hq hs ?_ ?_ ?_
  · intro p hp
    obtain ⟨hpp, hpd, _⟩ := Nat.mem_primeFactors.mp hp
    obtain ⟨k, hk⟩ := hpd
    have hk₂ : 2 ≤ k := by
      rcases k with _ | (_ | k)
      · simp at hk
        omega
      · change 2 * q - 1 = p * 1 at hk
        rw [mul_one] at hk
        exact (hc (hk.symm ▸ hpp)).elim
      · omega
    by_contra! hpq
    have h := Nat.mul_le_mul hpq hk₂
    omega
  · rw [hsum]
    exact dvd_mul_left _ _
  · rw [hsum]
    nlinarith

/-- The unresolved large-product case with no previously seen prime factor. -/
def H1 : Prop :=
  ∀ j q : ℕ, q.Prime → q ∉ terms j → (∀ p < q, p.Prime → p ∈ terms j) →
    ¬ Squarefree (q - 1) → ¬ (Squarefree (2 * q - 1) ∧ ¬ (2 * q - 1).Prime) →
    q * (q + 1) ≤ firstP (terms j) + 1 →
    (∀ r ∈ terms j, r.Prime → ¬ r ∣ firstP (terms j) + 1) →
    ((firstP (terms j) + 1).primeFactors.filter (fun p => p ∉ terms j)).card ≤ 1

/-- The unresolved large-product case with a previously seen prime factor. -/
def H2 : Prop :=
  ∀ j q : ℕ, q.Prime → q ∉ terms j → (∀ p < q, p.Prime → p ∈ terms j) →
    ¬ Squarefree (q - 1) → ¬ (Squarefree (2 * q - 1) ∧ ¬ (2 * q - 1).Prime) →
    2 * (q * (q + 1)) ≤ firstP (terms j) + 1 →
    (∃ r ∈ terms j, r.Prime ∧ r ∣ firstP (terms j) + 1) →
    ((firstP (terms j) + 1).primeFactors.filter (fun p => p ∉ terms j)).card ≤ 1

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a359504.main := by
  intro ha hb j
  classical
  obtain ⟨q, hqp, hqm, hq⟩ := least_missing (terms j)
  by_cases hsf : Squarefree (q - 1)
  · exact safe_step_of_squarefree (terms j) q hqp hqm hq hsf
  by_cases hdouble : Squarefree (2 * q - 1) ∧ ¬ (2 * q - 1).Prime
  · exact safe_step_of_double (terms j) q hqp hqm hq hdouble.1 hdouble.2
  by_contra! hm
  by_cases hk : ∃ r ∈ terms j, r.Prime ∧ r ∣ firstP (terms j) + 1
  · exact (not_le_of_gt hm) (hb j q hqp hqm hq hsf hdouble
      (known_factor_bound _ _ _ hq (Nat.succ_pos _) hm hk) hk)
  · obtain ⟨u,v,_,_,_,_,_,hd,hb'⟩ := pair_factor_bound (terms j) _ q hq hm
    exact (not_le_of_gt hm) (ha j q hqp hqm hq hsf hdouble
      (hb'.trans (Nat.le_of_dvd (Nat.succ_pos _) hd)) (by simpa only [not_exists, not_and] using hk))

theorem residual_iff : (H1 ∧ H2) ↔ type_of% @OMA.S_oeis_a359504.main := by
  refine ⟨fun h => main h.1 h.2, fun h => ⟨?_, ?_⟩⟩
  · intro j q _ _ _ _ _ _ _
    exact h j
  · intro j q _ _ _ _ _ _ _
    exact h j

end OMA.R_oeis_a359504_R1
