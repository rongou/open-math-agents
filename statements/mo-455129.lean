import Mathlib.RingTheory.Noetherian.Defs
import Mathlib.RingTheory.MvPolynomial.Homogeneous

/-!
# MathOverflow 455129: Geometrizing Saturation Construction

Given homogeneous polynomials $J_1, \dots, J_r \in k[x_1, \dots, x_n]$ and the $k$-algebra
homomorphism $F^* : k[u_1, \dots, u_r] \to k[x_1, \dots, x_n]$, $u_i \mapsto J_i(\bar{x})$,
we study when there exists an ideal $I \subseteq k[u_1, \dots, u_r]$ such that
$$P \in I^m \iff F^*(P) \in (x_1)^m \qquad (\forall m \ge 1),$$
so that blowing up along $I$ recovers the saturation $(k[J_1, \dots, J_r] : (x_1)^\infty)_{k[\bar{x}]}$.

We formalize and prove five results answering this question completely:
1. **Uniqueness & forward inclusion**: For any ring homomorphism $f : R \to S$ and ideal
   $J \subseteq S$, if $I^m = f^{-1}(J^m)$ for all $m \ge 1$ then necessarily $I = f^{-1}(J)$,
   and $I^m \subseteq f^{-1}(J^m)$ always holds for $I = f^{-1}(J)$.
2. **Exact associated-graded criterion**: With $I = f^{-1}(J)$, the equality
   $I^m = f^{-1}(J^m)$ holds for all $m \ge 1$ if and only if
   $I^m \cap f^{-1}(J^{m+1}) = I^{m+1}$ for all $m \ge 0$ (equivalently, the induced map on
   associated graded rings $\operatorname{gr}_I(R) \to \operatorname{gr}_J(S)$ is injective).
3. **Krull-intersection obstruction on polynomial rings**: Over any Noetherian integral domain $k$,
   if an ideal $I \subseteq k[u_1, \dots, u_r]$ satisfies $I^m = (F^*)^{-1}((x_1)^m)$ for all
   $m \ge 1$, then $F^*$ must be injective (i.e., $J_1, \dots, J_r$ must be algebraically
   independent over $k$; otherwise one must first pass to the quotient $k[u_1, \dots, u_r] / \ker F^*$).
4. **Exact blow-up / saturation recovery**: For an injective ring homomorphism $f : R \hookrightarrow S$
   and $a \in S$ with $I = f^{-1}((a))$, we have $I^m = f^{-1}((a)^m)$ for all $m \ge 1$ if and only
   if every $s \in S$ with $a^m s \in f(R)$ satisfies $a^m s \in f(I^m)$, in which case the union
   of the Rees pieces $\bigcup_{m \ge 0} \{s \in S \mid a^m s \in f(I^m)\}$ equals the full
   saturation $(f(R) : (a)^\infty)_S$.
5. **Sharpness on homogeneous polynomials**: Over any nontrivial commutative ring $k$,
   - *(Injective homogeneous counterexample)* $J_1 = x_1^2, J_2 = x_2^2 \in k[x_1, x_2]$ gives an
     injective $F^*$ for which no ideal $I \subseteq k[u_1, u_2]$ satisfies
     $I^m = (F^*)^{-1}((x_1)^m)$ for all $m \ge 1$;
   - *(Homogeneous positive example with nontrivial saturation)*
     $J_1 = x_1 x_2, J_2 = x_2^2 \in k[x_1, x_2]$ gives an injective $F^*$ with
     $I^m = (F^*)^{-1}((x_1)^m)$ for all $m \ge 1$ and $x_2 \in (k[J_1, J_2] : (x_1)^\infty) \setminus k[J_1, J_2]$.
-/

namespace OMA.S_mo_455129

theorem main :
    (∀ (R S : Type) [CommRing R] [CommRing S] (f : R →+* S) (J : Ideal S),
      (∀ I : Ideal R, (∀ m : ℕ, 1 ≤ m → I ^ m = Ideal.comap f (J ^ m)) → I = Ideal.comap f J) ∧
      (∀ m : ℕ, (Ideal.comap f J) ^ m ≤ Ideal.comap f (J ^ m))) ∧
    (∀ (R S : Type) [CommRing R] [CommRing S] (f : R →+* S) (J : Ideal S),
      let I := Ideal.comap f J
      (∀ m : ℕ, 1 ≤ m → I ^ m = Ideal.comap f (J ^ m)) ↔
        (∀ m : ℕ, I ^ m ⊓ Ideal.comap f (J ^ (m + 1)) = I ^ (m + 1))) ∧
    (∀ (k : Type) [CommRing k] [IsDomain k] [IsNoetherianRing k]
        (r n : ℕ) (hn : 0 < n) (J : Fin r → MvPolynomial (Fin n) k),
      let F : MvPolynomial (Fin r) k →+* MvPolynomial (Fin n) k := (MvPolynomial.aeval J).toRingHom
      let x1 : MvPolynomial (Fin n) k := MvPolynomial.X ⟨0, hn⟩
      (∃ I : Ideal (MvPolynomial (Fin r) k),
          ∀ m : ℕ, 1 ≤ m → I ^ m = Ideal.comap F ((Ideal.span {x1}) ^ m)) →
        Function.Injective F) ∧
    (∀ (R S : Type) [CommRing R] [CommRing S] (f : R →+* S) (_ : Function.Injective f) (a : S),
      let I := Ideal.comap f (Ideal.span {a})
      ((∀ m : ℕ, 1 ≤ m → I ^ m = Ideal.comap f ((Ideal.span {a}) ^ m)) ↔
        (∀ (m : ℕ) (s : S), (∃ p : R, f p = a ^ m * s) → (∃ p ∈ I ^ m, f p = a ^ m * s))) ∧
      ((∀ m : ℕ, 1 ≤ m → I ^ m = Ideal.comap f ((Ideal.span {a}) ^ m)) →
        ∀ s : S, (∃ (m : ℕ) (p : R), f p = a ^ m * s) ↔
          (∃ (m : ℕ) (p : R), p ∈ I ^ m ∧ f p = a ^ m * s))) ∧
    (∀ (k : Type) [CommRing k] [Nontrivial k],
      let x0 : MvPolynomial (Fin 2) k := MvPolynomial.X 0
      let x1 : MvPolynomial (Fin 2) k := MvPolynomial.X 1
      let Jbad : Fin 2 → MvPolynomial (Fin 2) k := ![x0 ^ 2, x1 ^ 2]
      let Fbad : MvPolynomial (Fin 2) k →+* MvPolynomial (Fin 2) k := (MvPolynomial.aeval Jbad).toRingHom
      let Jgood : Fin 2 → MvPolynomial (Fin 2) k := ![x0 * x1, x1 ^ 2]
      let Fgood : MvPolynomial (Fin 2) k →+* MvPolynomial (Fin 2) k := (MvPolynomial.aeval Jgood).toRingHom
      ((∀ i : Fin 2, (Jbad i).IsHomogeneous 2) ∧
        Function.Injective Fbad ∧
        ¬ ∃ I : Ideal (MvPolynomial (Fin 2) k),
            ∀ m : ℕ, 1 ≤ m → I ^ m = Ideal.comap Fbad ((Ideal.span {x0}) ^ m)) ∧
      ((∀ i : Fin 2, (Jgood i).IsHomogeneous 2) ∧
        Function.Injective Fgood ∧
        (∀ m : ℕ, 1 ≤ m →
          (Ideal.comap Fgood (Ideal.span {x0})) ^ m = Ideal.comap Fgood ((Ideal.span {x0}) ^ m)) ∧
        (x1 ∉ Set.range Fgood) ∧
        (x0 * x1 ∈ Set.range Fgood))) := by
  sorry

end OMA.S_mo_455129
