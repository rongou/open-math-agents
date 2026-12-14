import Mathlib.Logic.Relation
import Mathlib.Data.Int.GCD
import Mathlib.Data.Fintype.BigOperators

namespace OMA.S_mo_325529

/-- The algebraic intersection pairing $\omega(\alpha, \beta) = \alpha_1 \beta_2 - \alpha_2 \beta_1$
on $H_1(T^2; \mathbb{Z}) \cong \mathbb{Z}^2$. -/
def torusOmega (α β : Int × Int) : Int :=
  α.1 * β.2 - α.2 * β.1

/-- A single $D_\beta^k$-move on the torus $T^2$, applying the $k$-th power of the Dehn twist
along a simple closed curve $\beta$ intersecting $\alpha$ once ($|\omega(\alpha, \beta)| = 1$). -/
def TorusDehnStep (k : Int) (α γ : Int × Int) : Prop :=
  ∃ β : Int × Int, (torusOmega α β = 1 ∨ torusOmega α β = -1) ∧
    γ = (α.1 + k * torusOmega α β * β.1, α.2 + k * torusOmega α β * β.2)

/-- The standard symplectic intersection pairing on $H_1(\Sigma_g; \mathbb{Z}) \cong \mathbb{Z}^{2g}$. -/
def genusOmega (g : Nat) (α β : Fin g → Int × Int) : Int :=
  ∑ i : Fin g, ((α i).1 * (β i).2 - (α i).2 * (β i).1)

/-- A primitive homology class in $H_1(\Sigma_g; \mathbb{Z})$, representing a non-separating
simple closed curve on a closed oriented surface $\Sigma_g$ of genus $g$. -/
def IsPrimitiveH1 (g : Nat) (α : Fin g → Int × Int) : Prop :=
  ∃ β : Fin g → Int × Int, genusOmega g α β = 1

/-- The homological action of a single $D_\beta^2$-move on $H_1(\Sigma_g; \mathbb{Z})$ along a
curve $\beta$ with algebraic intersection number $|\omega(\alpha, \beta)| = 1$. -/
def GenusDehnSqStep (g : Nat) (α γ : Fin g → Int × Int) : Prop :=
  ∃ β : Fin g → Int × Int, (genusOmega g α β = 1 ∨ genusOmega g α β = -1) ∧
    ∀ i : Fin g,
      γ i = ((α i).1 + 2 * genusOmega g α β * (β i).1,
             (α i).2 + 2 * genusOmega g α β * (β i).2)

/-- Reducing simple closed curves by Dehn moves $D_\beta$ and $D_\beta^2$:
1. On the torus $T^2$ (where isotopy classes of oriented non-separating simple closed curves
   correspond bijectively to primitive vectors in $\mathbb{Z}^2$), every non-separating simple
   closed curve reduces to the single curve $(1, 0)$ by $D_\beta$-moves.
2. On $T^2$, every non-separating simple closed curve reduces by $D_\beta^2$-moves to one of
   the three curves $\{(1, 0), (0, 1), (1, 1)\}$.
3. On $T^2$, no collection of fewer than $3$ curves suffices for $D_\beta^2$-reduction.
4. On any closed oriented surface $\Sigma_g$ of genus $g$, $D_\beta^2$-moves preserve the
   nonzero mod-$2$ homology class in $H_1(\Sigma_g; \mathbb{Z}/2\mathbb{Z}) \setminus \{0\}$, so
   any finite collection capturing all primitive homology classes under $D_\beta^2$-moves has
   cardinality at least $2^{2g} - 1$. -/
theorem main :
    (∀ α : Int × Int, Int.gcd α.1 α.2 = 1 →
      Relation.ReflTransGen (TorusDehnStep 1) α (1, 0)) ∧
    (∀ α : Int × Int, Int.gcd α.1 α.2 = 1 →
      ∃ γ ∈ ({(1, 0), (0, 1), (1, 1)} : Finset (Int × Int)),
        Relation.ReflTransGen (TorusDehnStep 2) α γ) ∧
    (∀ S : Finset (Int × Int),
      (∀ α : Int × Int, Int.gcd α.1 α.2 = 1 →
        ∃ γ ∈ S, Relation.ReflTransGen (TorusDehnStep 2) α γ) →
      3 ≤ S.card) ∧
    (∀ (g : Nat) (S : Finset (Fin g → Int × Int)),
      (∀ α : Fin g → Int × Int, IsPrimitiveH1 g α →
        ∃ γ ∈ S, Relation.ReflTransGen (GenusDehnSqStep g) α γ) →
      2 ^ (2 * g) - 1 ≤ S.card) := by
  sorry

end OMA.S_mo_325529
