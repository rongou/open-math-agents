import Mathlib

/-!
# When is {s2-s1, s3-s2, s1-s3} ∩ S non-empty for any s1, s2, s3 in S?

Source: https://mathoverflow.net/questions/342444
Credit: @zarnab222-dev

The question studies finite sets S in an abelian group with 0 in S = -S such that for any
s1, s2, s3 in S one of s2 - s1, s3 - s2, s1 - s3 lies in S, and says: As an easy exercise, if in
this case the underlying group is torsion-free, then S is a symmetric arithmetic progression.
This states that assertion for the torsion-free group of integers: every such finite S of
integers is a symmetric arithmetic progression {k g : |k| <= n} for some g and n (the set {0}
being the case n = 0). The elements s1, s2, s3 range over all of S, not necessarily distinct.
-/

namespace OMA.S_mo_342444

theorem main : ∀ S : Finset ℤ, 0 ∈ S → (∀ x ∈ S, -x ∈ S) →
    (∀ a ∈ S, ∀ b ∈ S, ∀ c ∈ S, b - a ∈ S ∨ c - b ∈ S ∨ a - c ∈ S) →
      ∃ g n : ℤ, ∀ x : ℤ, x ∈ S ↔ ∃ k : ℤ, |k| ≤ n ∧ x = k * g := by
  sorry

end OMA.S_mo_342444
