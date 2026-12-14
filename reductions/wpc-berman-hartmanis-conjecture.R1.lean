import OMAStatements.S_wpc_berman_hartmanis_conjecture

-- Reduction wpc-berman-hartmanis-conjecture.R1 of the Berman-Hartmanis conjecture:
-- the classical isomorphism theorem for paddable sets plus the open paddability core.

/-!
Berman and Hartmanis (1977) split their isomorphism conjecture along the notion of a
paddable language: a p-computable padding function on pairs which is one-to-one,
size-increasing and p-invertible, and reflects membership. This is Definition 3.3 of
Agrawal, The Isomorphism Conjecture for NP, relaying the original paper, where
size-increasing means strictly longer than the input and p-invertible means a
polynomial-time left inverse on the range.

* H1 (open core, the conjecture in its paddability form): every NP-complete language
  is paddable. One direction is main below; conversely a p-isomorphism transports a
  padding function between p-isomorphic languages.
* H2 (known, Berman-Hartmanis 1977): paddable languages in the same polynomial-time
  many-one degree are polynomial-time isomorphic. There, Theorem 3.4 upgrades a
  many-one reduction into a paddable language to a one-to-one, size-increasing,
  p-invertible one, and Theorem 3.2 combines two such mutual reductions into an
  isomorphism. The mutual-reduction hypotheses are genuinely needed: the empty
  language and the language of all strings are both paddable, yet admit no
  membership-preserving bijection at all.

main extracts the two many-one reductions from NP-completeness (a hard language
reduces every NP language to it) and applies H2 to the paddability facts from H1.
-/

namespace OMA.R_wpc_berman_hartmanis_conjecture_R1

open OMA.S_wpc_berman_hartmanis_conjecture

/-- Berman-Hartmanis paddability: a polynomial-time padding function on encoded pairs,
one-to-one with a polynomial-time left inverse, reflecting membership in both
directions, and strictly longer than the two components combined. -/
private def IsPadded (L : Set Bits) : Prop :=
  ∃ (pad : Bits × Bits → Bits) (unpad : Bits → Bits × Bits),
    poly (fun p : Bits × Bits => framed p.1 ++ p.2) (fun b : Bits => b) pad ∧
    poly (fun b : Bits => b) (fun p : Bits × Bits => framed p.1 ++ p.2) unpad ∧
    (∀ x y : Bits, unpad (pad (x, y)) = (x, y)) ∧
    (∀ x y : Bits, pad (x, y) ∈ L ↔ x ∈ L) ∧
    ∀ x y : Bits, x.length + y.length < (pad (x, y)).length

/-- The open core: the Berman-Hartmanis conjecture, in its equivalent paddability
form, says that every NP-complete language is paddable. -/
def H1 : Prop :=
  ∀ L : Set Bits, NPComplete L → IsPadded L

/-- The classical theorem (Berman-Hartmanis 1977): paddable languages in the same
polynomial-time many-one degree are polynomial-time isomorphic. -/
def H2 : Prop :=
  ∀ A B : Set Bits, IsPadded A → IsPadded B →
    (∃ r : Bits → Bits, poly id id r ∧ ∀ x : Bits, x ∈ A ↔ r x ∈ B) →
    (∃ r : Bits → Bits, poly id id r ∧ ∀ x : Bits, x ∈ B ↔ r x ∈ A) →
    ∃ f : Bits ≃ Bits, poly id id f ∧ poly id id f.symm ∧ ∀ x : Bits, x ∈ A ↔ f x ∈ B

theorem main : H1 → H2 → type_of% @OMA.S_wpc_berman_hartmanis_conjecture.main := by
  intro h1 h2 A B hA hB
  exact h2 A B (h1 A hA) (h1 B hB) (hB.2 A hA.1) (hA.2 B hB.1)

end OMA.R_wpc_berman_hartmanis_conjecture_R1
