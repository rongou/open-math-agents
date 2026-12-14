import OMAStatements.S_oeis_a084318

-- Credit: @reville
-- OEIS A084318. Repeated prime factors can be discarded before concatenation.
-- With at least two distinct factors the largest prime is odd, so the first
-- iterate is odd too. This leaves only odd squarefree composite starts.
namespace OMA.R_oeis_a084318_R2

open OMA.S_oeis_a084318 UniqueFactorizationMonoid

/-- Odd products of two distinct primes. -/
def H1 : Prop := ∀ n : ℕ, Odd n → Squarefree n → n.primeFactors.card = 2 →
  ∃ k : ℕ, f (f^[k] n) = f^[k] n

/-- Odd squarefree integers with at least three prime factors. -/
def H2 : Prop := ∀ n : ℕ, Odd n → Squarefree n → 3 ≤ n.primeFactors.card →
  ∃ k : ℕ, f (f^[k] n) = f^[k] n

lemma before_step {n : ℕ} (h : ∃ k : ℕ, f (f^[k] (f n)) = f^[k] (f n)) :
    ∃ k : ℕ, f (f^[k] n) = f^[k] n := by
  obtain ⟨k, hk⟩ := h
  exact ⟨k+1, by simpa only [Function.iterate_succ_apply] using hk⟩

lemma same_successor {n m : ℕ} (he : f n = f m)
    (h : ∃ k : ℕ, f (f^[k] m) = f^[k] m) : ∃ k : ℕ, f (f^[k] n) = f^[k] n := by
  obtain ⟨k, hk⟩ := h
  have move : f^[k] (f m) = f (f^[k] m) :=
    (Function.iterate_succ_apply f k m).symm.trans (Function.iterate_succ_apply' f k m)
  refine ⟨k+1, ?_⟩
  rw [Function.iterate_succ_apply, he, move]
  exact congrArg f hk

lemma small_support (n : ℕ) (h : n.primeFactors.card ≤ 1) :
    ∃ k : ℕ, f (f^[k] n) = f^[k] n := by
  by_cases h0 : n.primeFactors.card = 0
  · have hs := Finset.card_eq_zero.mp h0
    exact ⟨1, by simp [f, hs, concat]⟩
  · obtain ⟨p, hs⟩ := Finset.card_eq_one.mp (show n.primeFactors.card = 1 by omega)
    have hp : p.Prime := Nat.prime_of_mem_primeFactors (hs ▸ Finset.mem_singleton_self p)
    exact ⟨1, by simp [f, hs, hp.primeFactors, concat]⟩

lemma odd_successor (n : ℕ) (h : 2 ≤ n.primeFactors.card) : Odd (f n) := by
  let s := n.primeFactors
  have ne : s.Nonempty := Finset.card_pos.mp (by dsimp [s]; omega)
  let p := s.max' ne
  have hp : p.Prime := Nat.prime_of_mem_primeFactors (s.max'_mem ne)
  have hodd : Odd p := hp.odd_of_ne_two (by
    intro heq
    have sub : s ⊆ {2} := by
      intro q hq
      have hlow := (Nat.prime_of_mem_primeFactors hq).two_le
      have hu : q ≤ p := s.le_max' q hq
      exact Finset.mem_singleton.mpr (by omega)
    have := Finset.card_le_card sub
    simp only [Finset.card_singleton] at this
    change 2 ≤ s.card at h
    omega)
  let l := s.sort (· ≤ ·)
  have hlen : 0 < l.length := by simpa [l] using Finset.card_pos.mpr ne
  have hne : l ≠ [] := List.ne_nil_of_length_pos hlen
  have last : l.getLast hne = p := by
    rw [List.getLast_eq_getElem]
    exact Finset.sorted_last_eq_max'_aux s _ ne
  have split : l.dropLast ++ [p] = l := by
    simpa only [← last] using List.dropLast_concat_getLast hne
  have digits : (Nat.digits 10 p).length ≠ 0 := by
    simpa using (Nat.digits_ne_nil_iff_ne_zero.mpr hp.ne_zero : Nat.digits 10 p ≠ [])
  have tens := (show Even (10 : ℕ) by decide).pow_of_ne_zero digits
  change Odd (concat l)
  rw [← split]
  simp only [concat, List.foldl_append, List.foldl_cons, List.foldl_nil]
  exact (tens.mul_left _).add_odd hodd

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a084318.main := by
  intro h1 h2 n _
  by_cases small : n.primeFactors.card ≤ 1
  · exact small_support n small
  apply before_step
  let r := radical (f n)
  have eq : f (f n) = f r := by simp [f, r, Nat.primeFactors_radical]
  apply same_successor eq
  have oddImage := odd_successor n (by omega)
  have oddRad : Odd r := by
    obtain ⟨a, ha⟩ := (radical_dvd_self : r ∣ f n)
    exact Nat.Odd.of_mul_left (ha ▸ oddImage)
  have sq : Squarefree r := squarefree_radical
  by_cases few : r.primeFactors.card ≤ 1
  · exact small_support r few
  by_cases two : r.primeFactors.card = 2
  · exact h1 r oddRad sq two
  · exact h2 r oddRad sq (by omega)

end OMA.R_oeis_a084318_R2
