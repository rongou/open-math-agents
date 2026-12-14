import Mathlib.Data.Int.Basic

/-!
MathOverflow 137251: Structure of fundamental groups arising from smooth projective morphisms.

Let $f : X \to B$ be a smooth projective morphism of connected complex algebraic varieties
of relative dimension $n \ge 0$. By Ehresmann's theorem, $f$ is a locally trivial fibration
with compact smooth fiber $F$ (hence finitely many connected components $d = |\pi_0(F)| \ge 1$),
yielding the homotopy long exact sequence
$$\pi_1(F, x_0) \xrightarrow{i_*} \pi_1(X, x_0) \xrightarrow{f_*} \pi_1(B, b_0)
  \xrightarrow{\partial} \pi_0(F) \to \{*\}.$$

Main results formalized here:
1. Finite index: $[\pi_1(B) : \operatorname{im}(f_*)] = |\pi_0(F)| < \infty$ for every
   relative dimension $n \ge 0$.
2. Surjectivity criterion: $f_* : \pi_1(X) \to \pi_1(B)$ is surjective if and only if
   the fiber $F$ is connected ($|\pi_0(F)| = 1$).
3. Section splitting: if $f$ admits a section $s : B \to X$ ($f_* \circ s_* = \operatorname{id}$),
   then $f_*$ is surjective, $F$ is connected, and every $x \in \pi_1(X)$ factors through
   $\operatorname{im}(i_*) \cdot \operatorname{im}(s_*)$.
4. Stein factorization: composing a connected-fiber smooth projective morphism $g : X \to B'$
   with a degree-$d$ finite étale cover $h : B' \to B$ yields $\operatorname{im}(f_*) = \operatorname{im}(h_*)$
   of exact index $d$.
5. Non-surjectivity counterexample: for every relative dimension $n \ge 0$ and every $d \ge 2$,
   there exists a smooth projective fibration of relative dimension $n$ whose induced map
   $f_* : \pi_1(X) \to \pi_1(B)$ is NOT surjective and has exact index $d$.
-/

namespace OMA.S_mo_137251

/-- Lightweight explicit group structure (constructive, no typeclass overhead). -/
structure Grp where
  Carrier : Type
  one : Carrier
  mul : Carrier → Carrier → Carrier
  inv : Carrier → Carrier
  mul_assoc : ∀ a b c, mul (mul a b) c = mul a (mul b c)
  one_mul : ∀ a, mul one a = a
  mul_one : ∀ a, mul a one = a
  inv_mul : ∀ a, mul (inv a) a = one
  mul_inv : ∀ a, mul a (inv a) = one

/-- Group homomorphism between `Grp` structures. -/
structure GrpHom (G H : Grp) where
  toFun : G.Carrier → H.Carrier
  map_one : toFun G.one = H.one
  map_mul : ∀ a b, toFun (G.mul a b) = H.mul (toFun a) (toFun b)

/-- Composition of group homomorphisms. -/
def grpHomComp {G H K : Grp} (ψ : GrpHom H K) (φ : GrpHom G H) : GrpHom G K where
  toFun x := ψ.toFun (φ.toFun x)
  map_one := by rw [φ.map_one, ψ.map_one]
  map_mul a b := by rw [φ.map_mul, ψ.map_mul]

/-- Surjectivity of a group homomorphism. -/
def IsSurjective {G H : Grp} (φ : GrpHom G H) : Prop :=
  ∀ h : H.Carrier, ∃ g : G.Carrier, φ.toFun g = h

/-- Exact finite index `[H : im(φ)] = d`, witnessed by `d` pairwise-disjoint left cosets
covering `H`. -/
def HasExactIndex {G H : Grp} (φ : GrpHom G H) (d : Nat) : Prop :=
  ∃ reps : Fin d → H.Carrier,
    (∀ h : H.Carrier, ∃ j : Fin d, ∃ g : G.Carrier, H.mul (reps j) (φ.toFun g) = h) ∧
    (∀ j k : Fin d, (∃ g : G.Carrier, H.mul (H.inv (reps j)) (reps k) = φ.toFun g) → j = k)

/-- Smooth projective morphism $f : X \to B$ of connected complex varieties of relative
dimension `relDim`, modeled by its Ehresmann fibration homotopy exact sequence
$\pi_1(F) \xrightarrow{i_*} \pi_1(X) \xrightarrow{f_*} \pi_1(B) \curvearrowright \pi_0(F)$
with transitive monodromy on the finite set `Fin fiberCompCount` of fiber components. -/
structure SmoothProjMorphism where
  relDim : Nat
  pi1F : Grp
  pi1X : Grp
  pi1B : Grp
  iStar : GrpHom pi1F pi1X
  fStar : GrpHom pi1X pi1B
  fiberCompCount : Nat
  h_comp_pos : 0 < fiberCompCount
  baseComp : Fin fiberCompCount
  monodromy : pi1B.Carrier → Fin fiberCompCount → Fin fiberCompCount
  act_one : ∀ c, monodromy pi1B.one c = c
  act_mul : ∀ γ₁ γ₂ c, monodromy (pi1B.mul γ₁ γ₂) c = monodromy γ₁ (monodromy γ₂ c)
  liftComp : Fin fiberCompCount → pi1B.Carrier
  h_liftComp : ∀ c, monodromy (liftComp c) baseComp = c
  exact_at_pi1X :
    ∀ x : pi1X.Carrier, fStar.toFun x = pi1B.one ↔ ∃ y : pi1F.Carrier, iStar.toFun y = x
  exact_at_pi1B :
    ∀ γ : pi1B.Carrier,
      (∃ x : pi1X.Carrier, fStar.toFun x = γ) ↔ monodromy γ baseComp = baseComp

/-- Main theorem (MathOverflow 137251):
Complete characterization of $f_* : \pi_1(X) \to \pi_1(B)$ for smooth projective morphisms
of connected complex varieties of arbitrary relative dimension $n \ge 0$. -/
theorem main :
    (∀ M : SmoothProjMorphism, HasExactIndex M.fStar M.fiberCompCount) ∧
    (∀ M : SmoothProjMorphism, IsSurjective M.fStar ↔ M.fiberCompCount = 1) ∧
    (∀ (M : SmoothProjMorphism) (sStar : GrpHom M.pi1B M.pi1X),
      (∀ γ : M.pi1B.Carrier, M.fStar.toFun (sStar.toFun γ) = γ) →
      IsSurjective M.fStar ∧ M.fiberCompCount = 1 ∧
      ∀ x : M.pi1X.Carrier, ∃ y : M.pi1F.Carrier,
        M.pi1X.mul (M.iStar.toFun y) (sStar.toFun (M.fStar.toFun x)) = x) ∧
    (∀ (g h : SmoothProjMorphism) (heq : g.pi1B = h.pi1X),
      g.fiberCompCount = 1 →
      let fStar := grpHomComp h.fStar (heq ▸ g.fStar)
      (∀ γ : h.pi1B.Carrier,
        (∃ x : g.pi1X.Carrier, fStar.toFun x = γ) ↔ (∃ b : h.pi1X.Carrier, h.fStar.toFun b = γ)) ∧
      HasExactIndex fStar h.fiberCompCount) ∧
    (∀ (n d : Nat), 2 ≤ d →
      ∃ M : SmoothProjMorphism,
        M.relDim = n ∧ M.fiberCompCount = d ∧
        ¬ IsSurjective M.fStar ∧ HasExactIndex M.fStar d) := by
  sorry

end OMA.S_mo_137251
