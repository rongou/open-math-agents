import OMAStatements.S_oeis_a363011

/-!
Source: https://oeis.org/A363011 and https://oeis.org/A362816

The only unresolved mathematical assertion is that all composite values of
the lexicographically earliest valid sequence belong to A362815. The
unused-value extension theorem H2 is proved in the companion proof. It
forces the increasing order of first occurrences once membership holds.
A direct arithmetic-progression argument takes care of all prime values.
-/

namespace OMA.R_oeis_a363011_R1

open OMA.S_oeis_a363011

/-- Membership in A362815 for the composite values of the greedy sequence. -/
def H1 : Prop :=
  ∀ a : ℕ → ℕ, IsLexEarliest a → ∀ T : Set ℕ, IsA362815 T →
    ∀ n, ¬ (a n).Prime → a n ∈ T

/-- An unused member of A362815 can be chosen next after a prefix in the set,
and so bounds the lexicographically earliest next value. -/
def H2 : Prop :=
  ∀ a : ℕ → ℕ, IsLexEarliest a → ∀ T : Set ℕ, IsA362815 T →
    ∀ n x : ℕ, (∀ i < n, a i ∈ T) → x ∈ T → (∀ i < n, a i ≠ x) → a n ≤ x

private theorem two_le {T : Set ℕ} (hT : IsA362815 T) {x : ℕ} (hx : x ∈ T) :
    2 ≤ x := by
  rcases (hT x).mp hx with h | ⟨h, _⟩ <;> omega

/-- A prohibited progression ending at a prime would already contain a
prohibited proper prefix ending at its first positive multiple of the start. -/
theorem prime_mem {T : Set ℕ} (hT : IsA362815 T) {p : ℕ} (hp : p.Prime) :
    p ∈ T := by
  apply (hT p).mpr
  by_cases h2 : p = 2
  · exact Or.inl h2
  right
  refine ⟨by have := hp.two_le; omega, ?_⟩
  intro e L he hL hsmall hpre
  by_contra! hbad
  let a := p - (L - 1) * e
  have hsplit : p = a + (L - 1) * e := by dsimp [a]; omega
  have ha : a ∈ T := hpre (L - 1) (by omega) (by omega)
  have ha2 := two_le hT ha
  have halt : a < L - 1 := by
    by_contra! hge
    have hh : L - 1 = a := by omega
    have hfac : p = a * (e + 1) := by rw [hsplit, hh]; ring
    exact (Nat.not_prime_mul (by omega : a ≠ 1) (by omega : e + 1 ≠ 1))
      (hfac ▸ hp)
  let j := L - 1 - a
  let y := a + a * e
  have hjp : 0 < j := by dsimp [j]; omega
  have hmul : j * e + a * e = (L - 1) * e := by
    rw [← Nat.add_mul]
    congr 1
    dsimp [j]
    omega
  have hy : y = p - j * e := by dsimp [y]; omega
  have hyT : y ∈ T := hy.symm ▸ hpre j (by omega) (by dsimp [j]; omega)
  have hya : a * e < y := by dsimp [y]; omega
  have hym : 0 < a * e := Nat.mul_pos (by omega) he
  obtain ⟨_, hyRule⟩ := ((hT y).mp hyT).resolve_left (by dsimp [y]; omega)
  have hh := hyRule e (a+1) he (by omega) (by simpa using hya)
    (fun t ht hta => by
      have hjt : j + t < L := by dsimp [j]; omega
      have heq : y - t * e = p - (j + t) * e := by
        rw [hy, Nat.add_mul, Nat.sub_sub]
      exact heq.symm ▸ hpre (j + t) (by omega) hjt)
  simp only [Nat.add_sub_cancel] at hh
  dsimp [y] at hh
  omega

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a363011.main := by
  intro h1 h2 a ha T hT
  have hm (n : ℕ) : a n ∈ T := by
    by_cases hp : (a n).Prime
    · exact prime_mem hT hp
    · exact h1 a ha T hT n hp
  refine ⟨hm, ?_⟩
  intro n m hnm _ hnovel
  exact lt_of_le_of_ne
    (h2 a ha T hT n (a m) (fun i _ => hm i) (hm m)
      (fun i hi => hnovel i (hi.trans hnm)))
    (hnovel n hnm)

end OMA.R_oeis_a363011_R1
