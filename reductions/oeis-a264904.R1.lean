import OMAStatements.S_oeis_a264904

/-!
# A264904: isolate the two prime-existence assertions

On the line `x+y=m`, the shifted values in `Good` satisfy
`(x-a)^2+(y+a)^2 = (x-a)^2+(m-(x-a))^2`.  Consequently, `Good` says exactly
that `x^2+(m-x)^2` is the *first* prime value on the positive half of the
line.  The first such value is unique by `Nat.find`; existence of that value
is the only content left in the second conjecture.  The first conjecture is
kept separately as the assertion that the line contains a second prime value.
-/

namespace OMA.R_oeis_a264904_R1

open OMA.S_oeis_a264904

/-- The original first conjecture: a prime value has a different prime companion. -/
def H1 : Prop := ∀ x y : ℕ, 0 < x → x < y → (x ^ 2 + y ^ 2).Prime →
  5 < x ^ 2 + y ^ 2 → ∃ u v : ℕ, 0 < u ∧ u < v ∧ u + v = x + y ∧
    (u ^ 2 + v ^ 2).Prime ∧ u ^ 2 + v ^ 2 ≠ x ^ 2 + y ^ 2

/-- The sole existence input needed for the second conjecture. -/
def H2 : Prop := ∀ m : ℕ, Odd m → 1 < m →
  ∃ x : ℕ, 0 < x ∧ x < m - x ∧ (x ^ 2 + (m - x) ^ 2).Prime

private def OnLine (m x : ℕ) : Prop :=
  x < m - x ∧ (x ^ 2 + (m - x) ^ 2).Prime

private theorem unique_good_of_exists (m : ℕ)
    (hex : ∃ x : ℕ, 0 < x ∧ OnLine m x) :
    ∃! q : ℕ × ℕ, q.1 + q.2 = m ∧ Good q.1 q.2 := by
  classical
  let s := Nat.find hex
  have hs : 0 < s ∧ OnLine m s := Nat.find_spec hex
  rcases hs with ⟨hspos, hslt, hsp⟩
  have hsm : s ≤ m := by omega
  refine ⟨⟨s, m - s⟩, ⟨by dsimp; omega, ?_⟩, ?_⟩
  · unfold Good
    refine ⟨hspos, hslt, hsp, ?_⟩
    intro a ha has hprime
    apply Nat.find_min hex (show s - a < s by omega)
    have htpos : 0 < s - a := by
      by_contra! ht
      have htz : s - a = 0 := by omega
      have hma : (m - s) + a = m := by omega
      rw [htz, hma] at hprime
      exact Nat.Prime.not_prime_pow (x := m) (n := 2) (by decide) (by simpa using hprime)
    refine ⟨htpos, ?_, ?_⟩
    · change s - a < m - (s - a)
      omega
    · change ((s - a) ^ 2 + (m - (s - a)) ^ 2).Prime
      have hma : (m - s) + a = m - (s - a) := by omega
      rwa [hma] at hprime
  · rintro ⟨u, v⟩ ⟨huv, hgood⟩
    dsimp only at huv
    have hv : v = m - u := by omega
    subst v
    unfold Good at hgood
    rcases hgood with ⟨hupos, hult, hup, hbefore⟩
    have huP : 0 < u ∧ OnLine m u := ⟨hupos, hult, hup⟩
    have hsu : s ≤ u := Nat.find_min' hex huP
    have hus : u ≤ s := by
      by_contra! hsu'
      have hnp := hbefore (u - s) (by omega) (by omega)
      apply hnp
      have h₁ : u - (u - s) = s := by omega
      have h₂ : (m - u) + (u - s) = m - s := by omega
      rw [h₁, h₂]
      exact hsp
    have hus' : u = s := Nat.le_antisymm hus hsu
    subst u
    rfl

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a264904.main := by
  intro h₁ h₂
  refine ⟨h₁, ?_⟩
  intro m hm hm1
  apply unique_good_of_exists m
  obtain ⟨x, hx, hlt, hp⟩ := h₂ m hm hm1
  exact ⟨x, hx, hlt, hp⟩

end OMA.R_oeis_a264904_R1
