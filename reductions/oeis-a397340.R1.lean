import OMAStatements.S_oeis_a397340

/-! The two-prime run rule determines the primes that must occur in the next term.
The remaining tasks concern finite continuation and the earlier occurrence of
the product of those primes. The latter observation is due to @perturbedmuffin
(desk notes #665745 and #840401). -/
-- Credit: @Aranduil
-- uses note #665745
-- uses note #840401
namespace OMA.R_oeis_a397340_R1
open OMA.S_oeis_a397340

/-- Every locally available finite extension of a prefix of a valid sequence
can be completed to an infinite valid sequence. -/
def H1 : Prop :=
  let available := fun (a : ℕ → ℕ) (n z : ℕ) =>
    Squarefree z ∧ 1 < z ∧ ¬ z.Prime ∧ (∀ i < n, a i ≠ z) ∧
    ∀ i, n = i+1 → ∀ p : ℕ, p.Prime → p ∣ a i →
      ((i ≠ 0 ∧ p ∣ a (i-1)) ↔ ¬p ∣ z)
  ∀ a : ℕ → ℕ, Valid a → ∀ n z, available a n z →
  ∃ b : ℕ → ℕ, Valid b ∧ (∀ i < n, b i = a i) ∧ b n = z

/-- Run the deterministic local minimum recurrence. Whenever its newly opened
prime product is composite, this number is already in its finite inventory. -/
def H2 : Prop :=
  let available := fun (a : ℕ → ℕ) (n z : ℕ) =>
    Squarefree z ∧ 1 < z ∧ ¬ z.Prime ∧ (∀ i < n, a i ≠ z) ∧
    ∀ i, n = i+1 → ∀ p : ℕ, p.Prime → p ∣ a i →
      ((i ≠ 0 ∧ p ∣ a (i-1)) ↔ ¬p ∣ z)
  let frontier := fun (a : ℕ → ℕ) (n : ℕ) =>
    ∏ p ∈ (a n).primeFactors.filter (fun p => ¬(n ≠ 0 ∧ p ∣ a (n-1))), p
  ∀ a : ℕ → ℕ,
  (∀ n, available a n (a n) ∧ ∀ z, available a n z → a n ≤ z) →
  ∀ n, 1 < frontier a n → ¬(frontier a n).Prime → ∃ i ≤ n, a i = frontier a n

theorem valid_available {a : ℕ → ℕ} (h : Valid a) (n : ℕ) :
    Squarefree (a n) ∧ 1 < (a n) ∧ ¬ (a n).Prime ∧ (∀ i < n, a i ≠ (a n)) ∧
  ∀ i, n = i+1 → ∀ p : ℕ, p.Prime → p ∣ a i →
    ((i ≠ 0 ∧ p ∣ a (i-1)) ↔ ¬p ∣ (a n)) := by
  refine ⟨(h.2.1 n).1, (h.2.1 n).2.1, (h.2.1 n).2.2, ?_, ?_⟩
  · intro i hi he
    exact (Nat.ne_of_lt hi) (h.1 he)
  · rintro i rfl p hp hpi
    exact h.2.2 p hp i hpi

theorem local_minimum (h₁ : H1) {a : ℕ → ℕ} (h : IsLexEarliest a) (n : ℕ) :
    let available := fun (a : ℕ → ℕ) (n z : ℕ) =>
    Squarefree z ∧ 1 < z ∧ ¬ z.Prime ∧ (∀ i < n, a i ≠ z) ∧
    ∀ i, n = i+1 → ∀ p : ℕ, p.Prime → p ∣ a i →
      ((i ≠ 0 ∧ p ∣ a (i-1)) ↔ ¬p ∣ z)
  available a n (a n) ∧ ∀ z, available a n z → a n ≤ z := by
  refine ⟨valid_available h.1 n, ?_⟩
  intro z hz
  obtain ⟨b,hb,hp,hz⟩ := h₁ a h.1 n z hz
  exact hz ▸ h.2 b hb n hp

theorem gap_forces_frontier {a : ℕ → ℕ} (h : Valid a) (n : ℕ)
    (gap : Nat.Coprime (a (n+1)) (a (n+2))) :
    (∏ p ∈ (a n).primeFactors.filter (fun p => ¬(n ≠ 0 ∧ p ∣ a (n-1))), p) = a (n+1) := by
  have hn := (h.2.1 n).2.1
  have hn' := (h.2.1 (n+1)).2.1
  have hsets : (a n).primeFactors.filter (fun p => ¬(n ≠ 0 ∧ p ∣ a (n-1)))
      = (a (n+1)).primeFactors := by
    ext p
    simp only [Finset.mem_filter, Nat.mem_primeFactors_of_ne_zero (show a n ≠ 0 by omega),
      Nat.mem_primeFactors_of_ne_zero (show a (n+1) ≠ 0 by omega)]
    constructor
    · rintro ⟨⟨hp,hd⟩, hprev⟩
      refine ⟨hp, ?_⟩
      by_contra hnext
      exact hprev ((h.2.2 p hp n hd).2 hnext)
    · rintro ⟨hp,hd⟩
      have hnext : ¬ p ∣ a (n+2) := fun hp' =>
        (Nat.not_coprime_of_dvd_of_dvd hp.one_lt hd hp') gap
      have hprev : p ∣ a n := by simpa using ((h.2.2 p hp (n+1) hd).2 hnext).2
      exact ⟨⟨hp,hprev⟩, fun hv => (h.2.2 p hp n hprev).1 hv hd⟩
  rw [hsets, Nat.prod_primeFactors_of_squarefree (h.2.1 _).1]

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a397340.main := by
  intro h₁ h₂ a h n gap
  cases n with
  | zero =>
    let p := (a 0).minFac
    have hp : p.Prime := Nat.minFac_prime (by have := (h.1.2.1 0).2.1; omega)
    have hd : p ∣ a 0 := Nat.minFac_dvd _
    have hd' : p ∣ a 1 := by
      by_contra hn
      have hh := ((h.1.2.2 p hp 0 hd).2 hn).1
      exact hh rfl
    exact Nat.not_coprime_of_dvd_of_dvd hp.one_lt hd hd' gap
  | succ n =>
    have he := gap_forces_frontier h.1 n gap
    have hc := (h.1.2.1 (n+1)).2
    obtain ⟨i,hi,hei⟩ := h₂ a (local_minimum h₁ h) n (by dsimp only; rw [he]; exact hc.1) (by dsimp only; rw [he]; exact hc.2)
    have bad := h.1.1 (hei.trans he)
    omega

end OMA.R_oeis_a397340_R1

