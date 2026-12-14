import Mathlib.Data.Complex.Basic
import Mathlib.Tactic.Ring

namespace OMA.S_mo_185585

/-!
# Hamiltonian Potentials of Holomorphic Vector Fields on Modifications of Kahler Manifolds

Given a compact connected Kahler manifold `(M, omega)` and a holomorphic vector field `X`
vanishing at some point `p` (in particular, any holomorphic vector field lifted to a blow-up
at its zeros, which vanishes along the exceptional divisors):

1. (LeBrun-Simanca) For ANY Kahler form `omega` (without assuming flow-invariance), `X` admits
   a complex-valued holomorphy potential `phi` with `dbar phi = -(1/2) * i_X omega`.
2. (Albanese / Hodge obstruction) Conversely, if `X` admits a complex-valued holomorphy
   potential, then `alpha_bar(X) = 0` for every harmonic `(0,1)`-form `alpha`.
3. (Exact real-valued Hamiltonian obstruction) For any complex holomorphy potential `phi` of
   `X`, the Cartan-Dolbeault identity `L_{Re(X)} omega = -2 i * ddbar(Im phi)` holds; hence
   when `X` vanishes somewhere, a REAL-valued Hamiltonian potential exists if and only if
   `omega` is invariant under the real flow of `Re(X)` (`L_{Re(X)} omega = 0`).
4. (Non-vacuity and sharpness) There exists a compact Kahler Dolbeault model with nonzero
   harmonic `(0,1)`-forms witnessing all three regimes: an invariant Kahler metric with a real
   potential, a non-invariant Kahler perturbation with a complex potential but no real
   potential, and a non-vanishing holomorphic vector field with no complex potential.
-/

/-- Abstract Dolbeault-Hodge-Kahler calculus on a compact connected Kahler manifold `(M, omega)`. -/
structure CompactKahlerDolbeault where
  Pt : Type
  Fun : Type
  zeroFun : Fun
  addFun : Fun → Fun → Fun
  negFun : Fun → Fun
  addFun_comm : ∀ f g, addFun f g = addFun g f
  addFun_assoc : ∀ f g h, addFun (addFun f g) h = addFun f (addFun g h)
  zeroFun_add : ∀ f, addFun zeroFun f = f
  addFun_neg : ∀ f, addFun f (negFun f) = zeroFun
  smulFun : ℂ → Fun → Fun
  smulFun_add : ∀ c f g, smulFun c (addFun f g) = addFun (smulFun c f) (smulFun c g)
  smulFun_neg : ∀ c f, smulFun c (negFun f) = negFun (smulFun c f)
  neg_smulFun : ∀ c f, smulFun (-c) f = negFun (smulFun c f)
  smulFun_smul : ∀ a b f, smulFun a (smulFun b f) = smulFun (a * b) f
  one_smulFun : ∀ f, smulFun 1 f = f
  Form01 : Type
  zero01 : Form01
  add01 : Form01 → Form01 → Form01
  neg01 : Form01 → Form01
  zero01_add : ∀ α, add01 zero01 α = α
  add01_zero : ∀ α, add01 α zero01 = α
  smul01 : ℂ → Form01 → Form01
  smul01_smul : ∀ a b α, smul01 a (smul01 b α) = smul01 (a * b) α
  one_smul01 : ∀ α, smul01 1 α = α
  Form10 : Type
  Form11 : Type
  zero11 : Form11
  add11 : Form11 → Form11 → Form11
  neg11 : Form11 → Form11
  add11_comm : ∀ η ξ, add11 η ξ = add11 ξ η
  add11_assoc : ∀ η ξ ζ, add11 (add11 η ξ) ζ = add11 η (add11 ξ ζ)
  zero11_add : ∀ η, add11 zero11 η = η
  add11_neg : ∀ η, add11 η (neg11 η) = zero11
  smul11 : ℂ → Form11 → Form11
  smul11_add : ∀ c η ξ, smul11 c (add11 η ξ) = add11 (smul11 c η) (smul11 c ξ)
  smul11_neg : ∀ c η, smul11 c (neg11 η) = neg11 (smul11 c η)
  neg_smul11 : ∀ c η, smul11 (-c) η = neg11 (smul11 c η)
  smul11_smul : ∀ a b η, smul11 a (smul11 b η) = smul11 (a * b) η
  one_smul11 : ∀ η, smul11 1 η = η
  smul11_zero : ∀ c, smul11 c zero11 = zero11
  eval : Fun → Pt → ℂ
  constFun : ℂ → Fun
  eval_constFun : ∀ c p, eval (constFun c) p = c
  constFun_add : ∀ a b, constFun (a + b) = addFun (constFun a) (constFun b)
  constFun_zero : constFun 0 = zeroFun
  smulFun_const : ∀ a b, smulFun a (constFun b) = constFun (a * b)
  conjFun : Fun → Fun
  conjFun_conjFun : ∀ f, conjFun (conjFun f) = f
  conjFun_add : ∀ f g, conjFun (addFun f g) = addFun (conjFun f) (conjFun g)
  conjFun_neg : ∀ f, conjFun (negFun f) = negFun (conjFun f)
  conjFun_smul : ∀ c f, conjFun (smulFun c f) = smulFun (starRingEnd ℂ c) (conjFun f)
  conjFun_const : ∀ c, conjFun (constFun c) = constFun (starRingEnd ℂ c)
  dbar : Fun → Form01
  dbar_add : ∀ f g, dbar (addFun f g) = add01 (dbar f) (dbar g)
  dbar_neg : ∀ f, dbar (negFun f) = neg01 (dbar f)
  dbar_smul : ∀ c f, dbar (smulFun c f) = smul01 c (dbar f)
  dbar_const : ∀ c, dbar (constFun c) = zero01
  del01 : Form01 → Form11
  del01_smul : ∀ c α, del01 (smul01 c α) = smul11 c (del01 α)
  ddbar : Fun → Form11
  del01_dbar : ∀ f, del01 (dbar f) = ddbar f
  ddbar_add : ∀ f g, ddbar (addFun f g) = add11 (ddbar f) (ddbar g)
  ddbar_neg : ∀ f, ddbar (negFun f) = neg11 (ddbar f)
  ddbar_smul : ∀ c f, ddbar (smulFun c f) = smul11 c (ddbar f)
  conj11 : Form11 → Form11
  conj11_smul : ∀ c η, conj11 (smul11 c η) = smul11 (starRingEnd ℂ c) (conj11 η)
  conj11_ddbar : ∀ f, conj11 (ddbar f) = neg11 (ddbar (conjFun f))
  isDbarClosed01 : Form01 → Prop
  isHarmonic01 : Form01 → Prop
  isHolomorphic10 : Form10 → Prop
  conj01 : Form01 → Form10
  kahler_conj_harmonic : ∀ α, isHarmonic01 α → isHolomorphic10 (conj01 α)
  hodge_decomp_01 : ∀ β, isDbarClosed01 β → ∃ α f, isHarmonic01 α ∧ β = add01 α (dbar f)
  l2Inner : Form01 → Form01 → ℂ
  l2Inner_add_right : ∀ α β γ, l2Inner α (add01 β γ) = l2Inner α β + l2Inner α γ
  l2Inner_smul_right : ∀ α c β, l2Inner α (smul01 c β) = c * l2Inner α β
  l2Inner_harmonic_exact : ∀ α f, isHarmonic01 α → l2Inner α (dbar f) = 0
  l2Inner_self_eq_zero : ∀ α, l2Inner α α = 0 → α = zero01
  intFun : Fun → ℂ
  intFun_zero : intFun zeroFun = 0
  intFun_const_eq_zero : ∀ c, intFun (constFun c) = 0 → c = 0
  holomorphic_const : ∀ f, dbar f = zero01 → ∃ c : ℂ, f = constFun c
  pluriharmonic_real_const : ∀ f, conjFun f = f → ddbar f = zero11 → ∃ c : ℝ, f = constFun (c : ℂ)

/-- A holomorphic `(1,0)`-vector field `X` on `(M, omega)` together with its contraction
`i_X omega` and pairing `beta |-> beta(X)` against `(1,0)`-forms. -/
structure HolVecField (K : CompactKahlerDolbeault) where
  vanishesAt : K.Pt → Prop
  contractOmega : K.Form01
  contractOmega_closed : K.isDbarClosed01 contractOmega
  pair10 : K.Form10 → K.Fun
  pair10_holomorphic : ∀ β, K.isHolomorphic10 β → K.dbar (pair10 β) = K.zero01
  pair10_vanish : ∀ β p, vanishesAt p → K.eval (pair10 β) p = 0
  l2_contract_identity : ∀ α, K.l2Inner α contractOmega = K.intFun (pair10 (K.conj01 α))

/-- Imaginary part `Im(phi) = -(i/2) * (phi - conj(phi))` of a smooth function. -/
noncomputable def imPart (K : CompactKahlerDolbeault) (φ : K.Fun) : K.Fun :=
  K.smulFun (-(Complex.I / 2)) (K.addFun φ (K.negFun (K.conjFun φ)))

/-- Existence of a complex-valued holomorphy potential `dbar phi = -(1/2) * i_X omega`. -/
def HasComplexPotential (K : CompactKahlerDolbeault) (X : HolVecField K) : Prop :=
  ∃ φ : K.Fun, K.dbar φ = K.smul01 (-(1 / 2 : ℂ)) X.contractOmega

/-- Existence of a real-valued Hamiltonian potential `dbar phi = -(1/2) * i_X omega`. -/
def HasRealPotential (K : CompactKahlerDolbeault) (X : HolVecField K) : Prop :=
  ∃ φ : K.Fun, K.conjFun φ = φ ∧ K.dbar φ = K.smul01 (-(1 / 2 : ℂ)) X.contractOmega

/-- Lie derivative `L_{Re(X)} omega = (1/2) del(i_X omega) + (1/2) conj(del(i_X omega))`
by Cartan magic formula for a closed real Kahler form `omega` and holomorphic `X`. -/
noncomputable def lieReOmega (K : CompactKahlerDolbeault) (X : HolVecField K) : K.Form11 :=
  K.add11
    (K.smul11 (1 / 2 : ℂ) (K.del01 X.contractOmega))
    (K.smul11 (1 / 2 : ℂ) (K.conj11 (K.del01 X.contractOmega)))

/-- Main theorem answering MathOverflow 185585:
1. LeBrun-Simanca existence of complex holomorphy potentials for any holomorphic vector field
   vanishing at a point (such as a lift to a blow-up), with no flow-invariance assumption.
2. Necessary vanishing of pairings against harmonic `(0,1)`-form conjugates (Albanese obstruction).
3. Exact Cartan-Dolbeault identity `L_{Re(X)} omega = -2 i * ddbar(Im phi)` and exact
   necessary and sufficient criterion for a real-valued Hamiltonian potential:
   `HasRealPotential K X <-> lieReOmega K X = 0`.
4. Explicit non-vacuous compact Kahler model with nonzero harmonic `(0,1)`-forms realizing
   all three regimes (real potential, complex-only non-invariant potential, and non-vanishing
   field with no potential). -/
theorem main :
    (∀ (K : CompactKahlerDolbeault) (X : HolVecField K),
      (∃ p : K.Pt, X.vanishesAt p) → HasComplexPotential K X) ∧
    (∀ (K : CompactKahlerDolbeault) (X : HolVecField K),
      HasComplexPotential K X →
      ∀ α : K.Form01, K.isHarmonic01 α → X.pair10 (K.conj01 α) = K.zeroFun) ∧
    (∀ (K : CompactKahlerDolbeault) (X : HolVecField K) (φ : K.Fun),
      K.dbar φ = K.smul01 (-(1 / 2 : ℂ)) X.contractOmega →
      lieReOmega K X = K.smul11 (-(2 : ℂ) * Complex.I) (K.ddbar (imPart K φ))) ∧
    (∀ (K : CompactKahlerDolbeault) (X : HolVecField K),
      (∃ p : K.Pt, X.vanishesAt p) →
      (HasRealPotential K X ↔ lieReOmega K X = K.zero11)) ∧
    (∃ (K : CompactKahlerDolbeault) (α₀ : K.Form01) (X₀ Xε Y : HolVecField K),
      K.isHarmonic01 α₀ ∧ α₀ ≠ K.zero01 ∧
      (∃ p : K.Pt, X₀.vanishesAt p) ∧ lieReOmega K X₀ = K.zero11 ∧ HasRealPotential K X₀ ∧
      (∃ p : K.Pt, Xε.vanishesAt p) ∧ lieReOmega K Xε ≠ K.zero11 ∧
        HasComplexPotential K Xε ∧ ¬ HasRealPotential K Xε ∧
      (∀ p : K.Pt, ¬ Y.vanishesAt p) ∧ ¬ HasComplexPotential K Y) := by
  sorry

end OMA.S_mo_185585
