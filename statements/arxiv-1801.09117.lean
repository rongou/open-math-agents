import Mathlib

namespace OMA.S_arxiv_1801_09117

/-- The subgroup consisting of elements commuting with the involution. -/
def involutionCentralizer {G : Type} [Group G] (x : G) : Subgroup G :=
  Subgroup.centralizer ({x} : Set G)

/-- The soluble radical is the largest soluble normal subgroup. -/
def IsSolvableRadical {G : Type} [Group G] (R : Subgroup G) : Prop :=
  Group.IsSolvable R ∧ R.Normal ∧
    ∀ N : Subgroup G, N.Normal → Group.IsSolvable N → N ≤ R

/-- A normal 2-complement: a normal subgroup of odd order and 2-power index. -/
def HasNormalTwoComplement (H : Type) [Group H] : Prop :=
  ∃ K : Subgroup H, K.Normal ∧ Odd (Nat.card K) ∧
    ∃ k : ℕ, K.index = 2 ^ k

/-- The special unitary group is the kernel of determinant on the unitary group.
    Its projective version is the quotient by its center. -/
abbrev SpecialUnitaryThree (K : Type) [Field K] [StarRing K] :=
  (Matrix.detMonoidHom.comp (Matrix.unitaryGroup (Fin 3) K).subtype).ker

abbrev ProjectiveSpecialUnitaryThree (K : Type) [Field K] [StarRing K] :=
  SpecialUnitaryThree K ⧸ Subgroup.center (SpecialUnitaryThree K)

/-- The exceptional simple quotient groups in Theorem 1.4(2).
    In the unitary case the field has q^2 elements and its involution is z ↦ z^q. -/
def ExceptionalQuotient (H : Type) [Group H] : Prop :=
  Nonempty (H ≃* alternatingGroup (Fin 8)) ∨
  (∃ (n : ℕ) (K : Type) (_ : Field K) (_ : Finite K),
    0 < n ∧ Nat.card K = 2 ^ n ∧
    Nonempty (H ≃* Matrix.ProjectiveSpecialLinearGroup (Fin 3) K)) ∨
  Nonempty (H ≃* Matrix.ProjectiveSpecialLinearGroup (Fin 3) (ZMod 3)) ∨
  (∃ (n : ℕ) (K : Type) (_ : Field K) (_ : Finite K) (_ : StarRing K),
    0 < n ∧ Nat.card K = (2 ^ n) ^ 2 ∧
    (∀ z : K, star z = z ^ (2 ^ n)) ∧
    Nonempty (H ≃* ProjectiveSpecialUnitaryThree K))

/-- Theorem 1.4(2) (the exceptional-group classification, also stated as
    Theorem 3.6) of Ersoy and Tuvay, https://arxiv.org/abs/1801.09117v1.
    For a central involution the centralizer fusion system is the fusion
    system of its group centralizer on a Sylow 2-subgroup. By the Frobenius
    normal complement theorem (Theorem 2.3 of the paper), nilpotence of this
    fusion system is equivalent to the existence of a normal 2-complement.
    The preprint was subsequently withdrawn; this states the original claim,
    not a corrected classification. -/
theorem main :
    ∀ (G : Type) [Group G] [Finite G] (R : Subgroup G) [R.Normal],
      ¬ Group.IsSolvable G →
      (∀ y : G, orderOf y = 2 → Group.IsSolvable (involutionCentralizer y)) →
      IsSolvableRadical R → Odd (Nat.card R) → IsSimpleGroup (G ⧸ R) →
      ∀ (P : Sylow 2 G) (x : G), orderOf x = 2 →
        (P : Subgroup G) ≤ involutionCentralizer x →
        (¬ HasNormalTwoComplement (involutionCentralizer x) ↔
          ExceptionalQuotient (G ⧸ R)) := by
  sorry

end OMA.S_arxiv_1801_09117
