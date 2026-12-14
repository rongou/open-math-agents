import Mathlib

namespace OMA.S_mo_40589

abbrev RealMatrix (n : ℕ) := Matrix (Fin n) (Fin n) ℝ

abbrev RealGL (n : ℕ) := Matrix.GeneralLinearGroup (Fin n) ℝ

def IsRealAlgebraicSubgroup {n : ℕ} (A : Subgroup (RealGL n)) : Prop :=
  ∃ equations : Set (MvPolynomial ((Fin n × Fin n) ⊕ (Fin n × Fin n)) ℝ),
    ∀ g : RealGL n, g ∈ A ↔
      ∀ p ∈ equations,
        MvPolynomial.eval
          (Sum.elim
            (fun ij => (g : RealMatrix n) ij.1 ij.2)
            (fun ij => (↑(g⁻¹) : RealMatrix n) ij.1 ij.2)) p = 0

def IsConnectedRealAlgebraicGroup {n : ℕ} (G : Subgroup (RealGL n)) : Prop :=
  ∃ A : Subgroup (RealGL n), IsRealAlgebraicSubgroup A ∧
    (G : Set (RealGL n)) = connectedComponentIn (A : Set (RealGL n)) 1

def IsConnectedSemisimple {n : ℕ} (G : Subgroup (RealGL n)) : Prop :=
  IsClosed (G : Set (RealGL n)) ∧ IsConnected (G : Set (RealGL n)) ∧
    ∀ N : Subgroup G, N.Normal → IsClosed (N : Set G) →
      IsConnected (N : Set G) → Group.IsSolvable N → N = ⊥

/-- Over the reals the matrix star is transpose, so this is inverse transpose stability. -/
def IsCartanStable {n : ℕ} (G : Subgroup (RealGL n)) : Prop :=
  ∀ g ∈ G, star (g⁻¹) ∈ G

def HasCompactCentralizer {n : ℕ} (H G : Subgroup (RealGL n)) : Prop :=
  IsCompact (↑(Subgroup.centralizer (H : Set (RealGL n)) ⊓ G) : Set (RealGL n))

/--
MathOverflow 40589, asked by genshin.
https://mathoverflow.net/questions/40589

Part (ii). For a chain of equivariant embeddings, does compactness of the
centralizers for the two successive inclusions imply compactness of the centralizer
for the composite inclusion?

The opening description of D = G/K specifies a connected semisimple real linear
algebraic group. G is realized as the real identity component of a matrix group
defined by polynomial equations in the entries and inverse entries, with the
ordinary real topology. Semisimplicity for the connected matrix groups means
that their only closed connected solvable normal subgroup is trivial.
The next paragraph defines the embeddings by connected semisimple subgroups
stable under a Cartan involution. The chain in (ii) is therefore recorded as
subgroup inclusions. In a faithful real representation compatible with the
ambient Cartan involution, that involution is inverse transpose in an orthonormal
basis. All three groups are stable under that same operation. The symmetric
domains are the quotients by the corresponding fixed maximal compact subgroups,
as in the question.
[Daw and Orr, Lemma 3.1](https://doi.org/10.1093/imrn/rnab173)

The notation Z(H,G) in (ii) is the full centralizer inside G with its real
topology. It has finitely many real components in this setting, so compactness
is equivalent to compactness of its identity component.

Control example. In SL(4,ℝ) take the tensor-product image of
SL(2,ℝ) × SL(2,ℝ), and inside it the image of the diagonal SL(2,ℝ).
The adjacent centralizers are finite. In the composite centralizer the
scalings on the symmetric and alternating squares by t and t⁻³ for t > 0
have determinant one and are unbounded. The three symmetric domains have
dimensions 2, 4 and 9.
Exact matrix checks with upper and lower unit unipotents gave dimension zero
for the first centralizer in the middle Lie algebra, and dimensions one and
two for the middle and diagonal commutants in the full matrix algebra.
For t = 2 and t = 4 the scaling matrices commuted with the two diagonal
unipotent images and had determinant one.

Not stated here: (i) asks for a geometric characterization and (iii) asks
what changes in the Hermitian setting. Both ask for descriptions, while
(ii) singles out this implication.
-/
theorem main :
    ∀ (n : ℕ) (G₁ G₂ G : Subgroup (RealGL n)),
      G₁ ≤ G₂ → G₂ ≤ G →
      IsConnectedRealAlgebraicGroup G →
      IsConnectedSemisimple G₁ → IsConnectedSemisimple G₂ → IsConnectedSemisimple G →
      IsCartanStable G₁ → IsCartanStable G₂ → IsCartanStable G →
      HasCompactCentralizer G₁ G₂ → HasCompactCentralizer G₂ G →
      HasCompactCentralizer G₁ G := by
  sorry

end OMA.S_mo_40589
