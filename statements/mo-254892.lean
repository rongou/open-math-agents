import Mathlib.Algebra.SkewMonoidAlgebra.Basic

/-! # Equivariant modules over a ring as modules over the twisted group algebra
Source: https://mathoverflow.net/questions/254892
Credit: @yhay81

For a group $G$ acting on a ring $A$ by ring automorphisms (`MulSemiringAction G A`),
an equivariant $(G, A)$-module is an $A$-module $M$ equipped with a compatible
$G$-action satisfying $g \cdot (a \cdot m) = (g \cdot a) \cdot (g \cdot m)$ for all
$g \in G$, $a \in A$, $m \in M$. This structure is equivalent to a left module over
the twisted group algebra $A[G]_\tau$ (`SkewMonoidAlgebra A G`), whose multiplication
satisfies $(a \cdot g)(b \cdot h) = (a \cdot (g \cdot b)) \cdot (gh)$.
-/
namespace OMA.S_mo_254892

theorem main :
    ∀ (A G M : Type) [Ring A] [Group G] [MulSemiringAction G A] [AddCommGroup M],
      (∀ (a b : A) (g h : G),
        SkewMonoidAlgebra.single g a * SkewMonoidAlgebra.single h b =
          SkewMonoidAlgebra.single (g * h) (a * g • b)) ∧
      Nonempty (Module (SkewMonoidAlgebra A G) M ≃
        { p : Module A M × DistribMulAction G M //
          ∀ (g : G) (a : A) (m : M),
            @HSMul.hSMul G M M (@instHSMul _ _ p.2.toSMul) g
              (@HSMul.hSMul A M M (@instHSMul _ _ p.1.toSMul) a m) =
            @HSMul.hSMul A M M (@instHSMul _ _ p.1.toSMul) (g • a)
              (@HSMul.hSMul G M M (@instHSMul _ _ p.2.toSMul) g m) }) := by
  sorry

end OMA.S_mo_254892
