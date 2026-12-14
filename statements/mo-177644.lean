import Mathlib.RingTheory.MvPolynomial.Homogeneous

namespace OMA.S_mo_177644

/-!
# Base change of a projective variety through a field automorphism (MO 177644)

Let k be a field (e.g. \mathbb{C}), \sigma \in Aut(k) a field automorphism, and
X = Proj(k[T_0, ..., T_n] / (f_1, ..., f_r)) a projective variety over k.
Base-changing X along Spec(\sigma^{-1}) : Spec k -> Spec k yields X^\sigma, which is
isomorphic as a k-scheme to Proj(k[T_0, ..., T_n] / (f_1^{\sigma^{-1}}, ..., f_r^{\sigma^{-1}})).

Why does the canonical base-change morphism X^\sigma -> X induce P |-> \sigma(P) on
algebraic sets Z(f_1^{\sigma^{-1}}, ..., f_r^{\sigma^{-1}}) -> Z(f_1, ..., f_r), even
though twisting only the structural morphism leaves the underlying abstract scheme equal to X?

The exact algebraic mechanism is:
1. Identifying X^\sigma with Proj(k[T]/(f_j^{\sigma^{-1}})) realizes the base-change morphism
   X^\sigma -> X on coordinate rings as the \sigma^{-1}-semilinear ring isomorphism
       \phi_\sigma : k[T_0, ..., T_n] -> k[T_0, ..., T_n],   f |-> f^{\sigma^{-1}},
   which fixes every variable T_i, acts by \sigma^{-1} on scalars, preserves homogeneity of
   every degree d, and pulls back the twisted defining ideal (f_j^{\sigma^{-1}}) to (f_j).
2. On evaluations, \sigma(eval_P(f^{\sigma^{-1}})) = eval_{\sigma \circ P}(f), so
   P \in Z(f_j^{\sigma^{-1}}) <-> \sigma(P) \in Z(f_j), and P |-> \sigma(P) descends to a
   well-defined bijection on projective space \mathbb{P}^n(k).
3. On scheme points (maximal / homogeneous prime ideals \mathfrak{m}_P = ker(eval_P)),
   the morphism Spec(\phi_\sigma) pulls back ideals via \phi_\sigma^{-1}:
       \phi_\sigma^{-1}(\mathfrak{m}_P) = \mathfrak{m}_{\sigma(P)},
   and \phi_\sigma(T_i - \sigma(P_i)) = T_i - P_i. Thus the canonical base-change map
   corresponds precisely to P |-> \sigma(P).
4. Conversely, base-changing along Spec(\sigma) uses f |-> f^\sigma and induces
   \mathfrak{m}_P |-> \mathfrak{m}_{\sigma^{-1}(P)}, the exact inverse on points.
-/

/-- Ring homomorphism twisting polynomial coefficients by a field automorphism tau : k \simeq+* k. -/
noncomputable def twistPoly {k : Type*} [Field k] (m : Nat) (tau : k ≃+* k) :
    MvPolynomial (Fin m) k →+* MvPolynomial (Fin m) k :=
  MvPolynomial.map (tau : k →+* k)

/-- The vanishing ideal \mathfrak{m}_P = ker(eval_P) of a point P : Fin m -> k
in the polynomial ring k[T_0, ..., T_{m-1}]. -/
noncomputable def pointIdeal {k : Type*} [Field k] {m : Nat} (P : Fin m -> k) :
    Ideal (MvPolynomial (Fin m) k) :=
  RingHom.ker (MvPolynomial.eval P)

/-- Zero locus Z(F) = { P : Fin m -> k | \forall j, eval_P(F j) = 0 } of a family of polynomials. -/
def zeroLocus {k : Type*} [Field k] {m : Nat} {idx : Type*}
    (F : idx -> MvPolynomial (Fin m) k) : Set (Fin m -> k) :=
  { P | ∀ j : idx, MvPolynomial.eval P (F j) = 0 }

/-- Projective equivalence relation on nonzero vectors in k^m: P' = \lambda * P for some \lambda != 0. -/
def ProjEquiv {k : Type*} [Field k] {m : Nat} (P Q : Fin m -> k) : Prop :=
  ∃ lam : k, lam ≠ 0 ∧ ∀ i : Fin m, Q i = lam * P i

/-- Main theorem answering MO 177644:
1. \phi_\sigma = twistPoly m \sigma^{-1} is a \sigma^{-1}-semilinear ring automorphism fixing
   all variables T_i and preserving homogeneity of every degree d.
2. Evaluation identity \sigma(eval_P(f^{\sigma^{-1}})) = eval_{\sigma \circ P}(f), zero-locus
   bijection P \in Z(F^{\sigma^{-1}}) <-> \sigma \circ P \in Z(F), and projective well-definedness
   of P |-> \sigma \circ P on \mathbb{P}^{m-1}(k).
3. Ideal pullback: comap (twistPoly m \sigma^{-1}) (pointIdeal P) = pointIdeal (\sigma \circ P),
   twistPoly m \sigma^{-1} (T_i - \sigma(P_i)) = T_i - P_i, and
   comap (twistPoly m \sigma^{-1}) (span(F^{\sigma^{-1}})) = span(F).
4. Dual base change along Spec(\sigma): comap (twistPoly m \sigma) (pointIdeal P) =
   pointIdeal (\sigma^{-1} \circ P), inverse to the Spec(\sigma^{-1}) point map. -/
theorem main :
    ∀ (k : Type) [Field k] (sigma : k ≃+* k) (m : Nat),
      ((∀ f : MvPolynomial (Fin m) k,
          twistPoly m sigma (twistPoly m sigma.symm f) = f ∧
          twistPoly m sigma.symm (twistPoly m sigma f) = f) ∧
        (∀ c : k, twistPoly m sigma.symm (MvPolynomial.C c) = MvPolynomial.C (sigma.symm c)) ∧
        (∀ i : Fin m, twistPoly m sigma.symm (MvPolynomial.X i) = MvPolynomial.X i) ∧
        (∀ (f : MvPolynomial (Fin m) k) (d : Nat),
          f.IsHomogeneous d <-> (twistPoly m sigma.symm f).IsHomogeneous d)) ∧
      ((∀ (f : MvPolynomial (Fin m) k) (P : Fin m -> k),
          sigma (MvPolynomial.eval P (twistPoly m sigma.symm f)) =
            MvPolynomial.eval (sigma ∘ P) f) ∧
        (∀ (idx : Type) (F : idx -> MvPolynomial (Fin m) k) (P : Fin m -> k),
          P ∈ zeroLocus (fun j => twistPoly m sigma.symm (F j)) <->
            (sigma ∘ P) ∈ zeroLocus F) ∧
        (∀ P : Fin m -> k, (∃ i : Fin m, P i ≠ 0) <-> (∃ i : Fin m, (sigma ∘ P) i ≠ 0)) ∧
        (∀ P Q : Fin m -> k, ProjEquiv P Q <-> ProjEquiv (sigma ∘ P) (sigma ∘ Q))) ∧
      ((∀ P : Fin m -> k,
          Ideal.comap (twistPoly m sigma.symm) (pointIdeal P) = pointIdeal (sigma ∘ P)) ∧
        (∀ (P : Fin m -> k) (i : Fin m),
          twistPoly m sigma.symm (MvPolynomial.X i - MvPolynomial.C (sigma (P i))) =
            MvPolynomial.X i - MvPolynomial.C (P i)) ∧
        (∀ (idx : Type) (F : idx -> MvPolynomial (Fin m) k),
          Ideal.comap (twistPoly m sigma.symm)
            (Ideal.span (Set.range (fun j => twistPoly m sigma.symm (F j)))) =
            Ideal.span (Set.range F))) ∧
      (∀ P : Fin m -> k,
        Ideal.comap (twistPoly m sigma) (pointIdeal P) = pointIdeal (sigma.symm ∘ P)) := by
  sorry

end OMA.S_mo_177644
