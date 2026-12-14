import Mathlib
/-! # Lemma of Hironaka in Hartshorne III.9.12
https://mathoverflow.net/questions/87242

Work on the special fibre: R is the base quotient A/(t), and S is the quotient of the normalization by t. The common generic fibre must be nonzero. -/
namespace OMA.S_mo_87242
theorem main : ∀ (R S : Type*) [CommRing R] [CommRing S] [Algebra R S]
    (p : Ideal R) [p.IsPrime] (hp : ∀ q : Ideal R, q.IsPrime → p ≤ q),
    Nontrivial (Localization (p.primeCompl.map (algebraMap R S))) →
    (∀ (q : Ideal R) [q.IsMaximal], IsDomain (Localization (q.primeCompl.map (algebraMap R S)))) → IsDomain S := by sorry
end OMA.S_mo_87242
