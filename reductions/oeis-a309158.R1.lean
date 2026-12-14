import OMAStatements.S_oeis_a309158

/-!
OEIS A309158. The next prime gap gives an unconditional obstruction to
short cutoffs. In particular no constant additive slack over twice the
starting prime suffices. For equality we isolate a necessary quintet
of primes. For a plateau only distances affected by advancing the left
endpoint have to be checked before an old distance is completed.
-/

namespace OMA.R_oeis_a309158_R1

open OMA.S_oeis_a309158

/-- Uniform interval version of the prime difference problem. -/
def H1 : Prop :=
  ∀ p : ℕ, p.Prime → 3 ≤ p →
  (∀ d : ℕ, (2 ≤ d ∧ d ≤ p - 1 ∧ Even d) →
      (∃ r : ℕ, p ≤ r ∧ r+d ≤ (3*p) ∧ r.Prime ∧ (r+d).Prime))

/-- Only the interior distances for two residue classes with a prime quintet. -/
def H2 : Prop :=
  {n : ℕ | let p := nthPrime n
           (p%210 = 37 ∨ p%210 = 97) ∧ (p+4).Prime ∧ (p+6).Prime ∧ (2*p-3).Prime ∧ (2*p-1).Prime ∧
           ∀ d, (2 ≤ d ∧ d ≤ p - 1 ∧ Even d) → d ≤ p-11 →
             (∃ r : ℕ, p ≤ r ∧ r+d ≤ (2*p-1) ∧ r.Prime ∧ (r+d).Prime)}.Finite

/-- At the intermediate bound b an old difference is still missing, but
all new differences and all those that can lose a witness are present. -/
def H3 : Prop :=
  {n : ℕ | 3 ≤ n ∧
    ∃ b : ℕ, ¬ (∀ d : ℕ, (2 ≤ d ∧ d ≤ (nthPrime (n-1)) - 1 ∧ Even d) →
      (∃ r : ℕ, nthPrime (n-1) ≤ r ∧ r+d ≤ b ∧ r.Prime ∧ (r+d).Prime)) ∧
      ∀ d, (2 ≤ d ∧ d ≤ (nthPrime n) - 1 ∧ Even d) →
        (nthPrime (n-1) - 1 < d ∨ (nthPrime (n-1) + d).Prime) →
          (∃ r : ℕ, (nthPrime n) ≤ r ∧ r+d ≤ b ∧ r.Prime ∧ (r+d).Prime)}.Infinite

open Nat

private theorem avoid {x k : ℕ} (h : x.Prime) (hk : 1 < k) (hx : k < x) :
    x % k ≠ 0 := by
  intro e
  have := h.eq_one_or_self_of_dvd k (Nat.dvd_of_mod_eq_zero e)
  omega

/-- Among the three largest required differences one forces a start
strictly after p. Here q can be the very next prime. -/
theorem gap_bound {p q m : ℕ} (hp : p.Prime) (h : 7 ≤ p)
    (hq : ∀ r : ℕ, r.Prime → p < r → q ≤ r) (hm : AdmissibleCutoff p m) :
    p + q ≤ m + 5 := by
  obtain ⟨t, ht⟩ := hp.odd_of_ne_two (by omega)
  have pick : ∃ d : ℕ, (2 ≤ d ∧ d ≤ p - 1 ∧ Even d) ∧ p ≤ d+5 ∧ (p+d)%3 = 0 := by
    have := avoid hp (show 1 < 3 by decide) (by omega)
    by_cases e : p%3 = 1
    · exact ⟨p-5, ⟨by omega, by omega, t-2, by omega⟩, by omega, by omega⟩
    · exact ⟨p-1, ⟨by omega, by omega, t, by omega⟩, by omega, by omega⟩
  obtain ⟨d, ⟨h₁,h₂,h₃⟩, hd, he⟩ := pick
  obtain ⟨r, hr, hb, hrp, hs⟩ := hm.2.2 d h₁ h₂ h₃
  have := avoid hs (show 1 < 3 by decide) (by omega)
  have := hq r hrp (by omega)
  omega

/-- Arbitrarily far out, even the existence of a cutoff within 2p+B fails. -/
theorem unbounded_excess (B N : ℕ) :
    ∃ p : ℕ, p.Prime ∧ N < p ∧ ∀ m, AdmissibleCutoff p m → 2*p+B < m := by
  obtain ⟨p,hp,hn,he⟩ := Nat.exists_prime_gt_modEq_one (N+B+7)
    (Nat.factorial_pos (B+6)).ne'
  refine ⟨p,hp,by omega,fun m hm => ?_⟩
  have step : ∀ r : ℕ, r.Prime → p < r → p+B+6 ≤ r := by
    intro r hr hpr
    by_contra! h
    let k := r-p+1
    have hk : 1 < k := by unfold k; omega
    have hd : k ∣ (B+6).factorial := Nat.dvd_factorial (by omega) (by unfold k; omega)
    have e := (he.of_dvd hd).add_right (r-p)
    rw [show p+(r-p) = r by omega, show 1+(r-p) = k by unfold k; omega] at e
    have := hr.eq_one_or_self_of_dvd k ((e.dvd_iff dvd_rfl).mpr dvd_rfl)
    unfold k at *
    omega
  have := gap_bound hp (by omega) step hm
  omega

theorem endpoint {p : ℕ} (hp : p.Prime) (h : 7 ≤ p)
    (hm : AdmissibleCutoff p (2*p-1)) :
    p%30 = 7 ∧ (p+4).Prime ∧ (2*p-3).Prime ∧ (2*p-1).Prime := by
  obtain ⟨t, ht⟩ := hp.odd_of_ne_two (by omega)
  have last := hm.2.1
  have res : p%3 = 1 := by
    have := avoid hp (show 1 < 3 by decide) (by omega)
    have := avoid last (show 1 < 3 by decide) (by omega)
    omega
  have near : (2*p-3).Prime := by
    obtain ⟨r, hr, hb, hrp, hs⟩ := hm.2.2 (p-3) (by omega) (by omega) ⟨t-1, by omega⟩
    obtain ⟨u, hu⟩ := hrp.odd_of_ne_two (by omega)
    have := avoid hrp (show 1 < 3 by decide) (by omega)
    rcases (show r = p ∨ r = p+2 by omega) with e | e
    · rwa [show r+(p-3) = 2*p-3 by omega] at hs
    exfalso
    apply this
    omega
  have first : (p+4).Prime := by
    obtain ⟨r, hr, hb, hrp, hs⟩ := hm.2.2 (p-5) (by omega) (by omega) ⟨t-2, by omega⟩
    obtain ⟨u, hu⟩ := hrp.odd_of_ne_two (by omega)
    have := avoid hrp (show 1 < 3 by decide) (by omega)
    have := avoid hs (show 1 < 3 by decide) (by omega)
    rcases (show r = p ∨ r = p+2 ∨ r = p+4 by omega) with e | e | e
    · exfalso; apply this; omega
    · have ha := avoid hrp (show 1 < 3 by decide) (by omega)
      exfalso; apply ha; omega
    rwa [show r = p+4 by omega] at hrp
  refine ⟨?_, first, near, last⟩
  have := avoid hp (show 1 < 5 by decide) (by omega)
  have := avoid first (show 1 < 5 by decide) (by omega)
  have := avoid near (show 1 < 5 by decide) (by omega)
  have := avoid last (show 1 < 5 by decide) (by omega)
  have r5 : p%5 = 2 := by
    have he : p%5 = 1 ∨ p%5 = 2 ∨ p%5 = 3 ∨ p%5 = 4 := by omega
    rcases he with e | e | e | e <;> omega
  have he : p%30 = 2 ∨ p%30 = 7 ∨ p%30 = 12 ∨ p%30 = 17 ∨ p%30 = 22 ∨ p%30 = 27 := by
    have := Nat.mod_lt p (show 0 < 30 by decide)
    have eq : p%30%5 = 2 := by rw [Nat.mod_mod_of_dvd p (show 5 ∣ 30 by decide), r5]
    omega
  rcases he with e | e | e | e | e | e <;> omega

/-- Two classes out of the 48 reduced classes modulo 210 survive.
The distance p-9 forces a third prime near the lower endpoint. -/
theorem quintet {p : ℕ} (hp : p.Prime) (h : 11 ≤ p)
    (hm : AdmissibleCutoff p (2*p-1)) :
    (p%210 = 37 ∨ p%210 = 97) ∧ (p+4).Prime ∧ (p+6).Prime ∧
      (2*p-3).Prime ∧ (2*p-1).Prime := by
  obtain ⟨res,first,near,last⟩ := endpoint hp (by omega) hm
  obtain ⟨t, ht⟩ := hp.odd_of_ne_two (by omega)
  have third : (p+6).Prime := by
    obtain ⟨r, hr, hb, hrp, hs⟩ := hm.2.2 (p-9) (by omega) (by omega) ⟨t-4,by omega⟩
    obtain ⟨u, hu⟩ := hrp.odd_of_ne_two (by omega)
    rcases (show r = p ∨ r = p+2 ∨ r = p+4 ∨ r = p+6 ∨ r = p+8 by omega) with
      e | e | e | e | e
    · exact (avoid hs (show 1 < 5 by decide) (by omega) (by omega)).elim
    · exact (avoid hrp (show 1 < 3 by decide) (by omega) (by omega)).elim
    · exact (avoid hs (show 1 < 3 by decide) (by omega) (by omega)).elim
    · rwa [e] at hrp
    · exact (avoid hrp (show 1 < 5 by decide) (by omega) (by omega)).elim
  refine ⟨?_,first,third,near,last⟩
  have eq : p%210%30 = 7 := by rw [Nat.mod_mod_of_dvd p (show 30 ∣ 210 by decide), res]
  have := Nat.mod_lt p (show 0 < 210 by decide)
  have cases : p%210 = 7 ∨ p%210 = 37 ∨ p%210 = 67 ∨ p%210 = 97 ∨
      p%210 = 127 ∨ p%210 = 157 ∨ p%210 = 187 := by omega
  rcases cases with e | e | e | e | e | e | e
  · exact (avoid hp (show 1 < 7 by decide) (by omega) (by omega)).elim
  · exact Or.inl e
  · exact (avoid last (show 1 < 7 by decide) (by omega) (by omega)).elim
  · exact Or.inr e
  · exact (avoid third (show 1 < 7 by decide) (by omega) (by omega)).elim
  · exact (avoid first (show 1 < 7 by decide) (by omega) (by omega)).elim
  · exact (avoid near (show 1 < 7 by decide) (by omega) (by omega)).elim

private theorem extend {p b c d : ℕ}
    (hh : (∃ r : ℕ, p ≤ r ∧ r+d ≤ b ∧ r.Prime ∧ (r+d).Prime)) (h : b ≤ c) :
    (∃ r : ℕ, p ≤ r ∧ r+d ≤ c ∧ r.Prime ∧ (r+d).Prime) := by
  obtain ⟨r,hr,hb,hrp,hs⟩ := hh
  exact ⟨r,hr,hb.trans h,hrp,hs⟩

private theorem least (hu : H1) {p : ℕ} (hp : p.Prime) (h : 3 ≤ p) :
    ∃ m, IsLeast {x | AdmissibleCutoff p x} m ∧ m ≤ 3*p := by
  let S : Set ℕ := {b | ∀ d : ℕ, (2 ≤ d ∧ d ≤ p - 1 ∧ Even d) →
    ∃ r : ℕ, p ≤ r ∧ r+d ≤ b ∧ r.Prime ∧ (r+d).Prime}
  let cut := sInf S
  refine ⟨cut, ?_⟩
  have ok : cut ∈ S := Nat.sInf_mem (s := S) ⟨3*p,hu p hp h⟩
  obtain ⟨r,hr,hb,_⟩ := ok 2 ⟨by decide,by omega,by decide⟩
  have prim : cut.Prime := by
    by_contra bad
    have smaller : cut - 1 ∈ S := by
      intro d hd
      obtain ⟨s,hs,hh,hsp,he⟩ := ok d hd
      have ne : s+d ≠ cut := by rintro e; exact bad (e ▸ he)
      exact ⟨s,hs,by omega,hsp,he⟩
    have : cut ≤ cut - 1 := Nat.sInf_le (s := S) smaller
    omega
  refine ⟨⟨⟨by omega,prim,fun d h₁ h₂ h₃ => ok d ⟨h₁,h₂,h₃⟩⟩,?_⟩,
    Nat.sInf_le (s := S) (hu p hp h)⟩
  intro b hb'
  change AdmissibleCutoff p b at hb'
  exact Nat.sInf_le (s := S) (m := b) fun d hd =>
    hb'.2.2 d hd.1 hd.2.1 hd.2.2

theorem plateau {p q b x y : ℕ} (lp : IsLeast {m | AdmissibleCutoff p m} x)
    (lq : IsLeast {m | AdmissibleCutoff q m} y) (hlt : p < q)
    (nextP : ∀ r : ℕ, r.Prime → p < r → q ≤ r)
    (missing : ¬ (∀ d : ℕ, (2 ≤ d ∧ d ≤ p - 1 ∧ Even d) →
      (∃ r : ℕ, p ≤ r ∧ r+d ≤ b ∧ r.Prime ∧ (r+d).Prime)))
    (safe : ∀ d, (2 ≤ d ∧ d ≤ q - 1 ∧ Even d) → (p-1 < d ∨ (p+d).Prime) →
      (∃ r : ℕ, q ≤ r ∧ r+d ≤ b ∧ r.Prime ∧ (r+d).Prime)) :
    y = x := by
  have cp : AdmissibleCutoff p x := lp.1
  have cq : AdmissibleCutoff q y := lq.1
  have old (d : ℕ) (hd : (2 ≤ d ∧ d ≤ p - 1 ∧ Even d)) :
      (∃ r : ℕ, p ≤ r ∧ r+d ≤ x ∧ r.Prime ∧ (r+d).Prime) :=
    cp.2.2 d hd.1 hd.2.1 hd.2.2
  have before : b < x := by
    by_contra! hle
    exact missing fun d hd => extend (old d hd) hle
  apply le_antisymm
  · apply lq.2
    have hp : 3 ≤ p := by
      by_contra! hsmall
      apply missing
      rintro d ⟨a,b,_⟩
      omega
    have cover : (∀ d : ℕ, (2 ≤ d ∧ d ≤ q - 1 ∧ Even d) →
        (∃ r : ℕ, q ≤ r ∧ r+d ≤ x ∧ r.Prime ∧ (r+d).Prime)) := by
      intro d hd
      by_cases changed : p-1 < d ∨ (p+d).Prime
      · exact extend (safe d hd changed) before.le
      push Not at changed
      obtain ⟨r, hr, hb, hrp, hs⟩ := old d ⟨hd.1,changed.1,hd.2.2⟩
      have ne : p ≠ r := by rintro rfl; exact changed.2 hs
      exact ⟨r,nextP r hrp (by omega),hb,hrp,hs⟩
    obtain ⟨r, hr, hb, _⟩ := cover 2 ⟨by decide,by omega,by decide⟩
    exact ⟨by omega,cp.2.1,fun d a b c => cover d ⟨a,b,c⟩⟩
  · apply lp.2
    refine ⟨hlt.trans cq.1,cq.2.1,?_⟩
    intro d hd hd' ev
    obtain ⟨r,hr,hb,hrp,hs⟩ := cq.2.2 d hd (by omega) ev
    exact ⟨r,hlt.le.trans hr,hb,hrp,hs⟩

theorem main : H1 → H2 → H3 → type_of% @OMA.S_oeis_a309158.main := by
  intro hu hf hi
  have lower (n : ℕ) : n-1+2 ≤ nthPrime n := Nat.add_two_le_nth_prime _
  have prime (n : ℕ) : (nthPrime n).Prime := Nat.prime_nth_prime _
  have ex (n : ℕ) : ∃ m, 2 ≤ n →
      IsLeast {x | AdmissibleCutoff (nthPrime n) x} m ∧ m ≤ 3*nthPrime n := by
    by_cases hn : 2 ≤ n
    · obtain ⟨m,hm⟩ := least hu (prime n) (by have := lower n; omega)
      exact ⟨m,fun _ => hm⟩
    exact ⟨0,fun h => (hn h).elim⟩
  choose a ha using ex
  refine ⟨a,fun n hn => (ha n hn).1,?_,?_,fun n hn => (ha n hn).2⟩
  · unfold H2 at hf
    apply ((Set.finite_Iic 9).union hf).subset
    rintro n ⟨hn,he⟩
    by_cases small : n ≤ 9
    · exact Or.inl small
    right
    have big : 11 ≤ nthPrime n := by have := lower n; omega
    have hm : AdmissibleCutoff (nthPrime n) (a n) :=
      (ha n hn).1.1
    change a n = _ at he
    rw [he] at hm
    obtain ⟨h₁,h₂,h₃,h₄,h₅⟩ := quintet (prime n) big hm
    exact ⟨h₁,h₂,h₃,h₄,h₅,fun d hd _ => hm.2.2 d hd.1 hd.2.1 hd.2.2⟩
  · unfold H3 at hi
    apply hi.mono
    rintro n ⟨hn,b,hb,hs⟩
    have mono := Nat.nth_strictMono Nat.infinite_setOfPred_prime
    refine ⟨hn,plateau (ha (n-1) (by omega)).1 (ha n (by omega)).1
      (mono (by omega : n-1-1 < n-1)) ?_ hb hs⟩
    intro r hr hr'
    unfold nthPrime at *
    have e := Nat.nth_count hr
    have lt : n-1-1 < Nat.count Nat.Prime r := mono.lt_iff_lt.mp (by rwa [e])
    exact (mono.monotone (by omega : n-1 ≤ Nat.count Nat.Prime r)).trans_eq e

end OMA.R_oeis_a309158_R1
