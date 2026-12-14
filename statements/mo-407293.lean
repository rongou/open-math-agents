import Mathlib.Data.Complex.Basic
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Algebra.Module.Prod

/-!
# Dirac operator on a Kähler 4-manifold coupled with a Hermitian line bundle

Formalization of MathOverflow 407293 (John Morgan, *The Seiberg-Witten Equations and Applications
to the Topology of Smooth Four-Manifolds*, p. 110; Liviu Nicolaescu, *Notes on Seiberg-Witten
Theory*, Proposition 1.4.25):

On a Kähler manifold of real dimension 4, the canonical $\mathrm{Spin}^{\mathbb{C}}$ spinor bundle
is $S = S^+ \oplus S^- = (\Lambda^{0,0} \oplus \Lambda^{0,2}) \oplus \Lambda^{0,1}$ with Clifford
multiplication $c(v) = \sqrt{2}(\varepsilon(\pi_{0,1}(v)) - \iota(\pi_{0,1}(v)))$. Twisting by a
complex line bundle $L_0$ equipped with a unitary connection $\nabla^{A_0}$ yields a coupled
$\mathrm{Spin}^{\mathbb{C}}$ connection $\nabla^A$ via the Leibniz rule
$\nabla^A_{e_j}(s \otimes t) = (\nabla_{e_j} s) \otimes t + s \otimes (\nabla^{A_0}_{e_j} t)$,
whose Dirac operator satisfies $D_A = \sqrt{2}(\bar\partial_{A_0} + \bar\partial_{A_0}^*)$.
In particular, the Leibniz remainder $\sum_{j=1}^4 c(e_j)(s) \otimes \nabla^{A_0}_{e_j} t$
evaluates identically to
$\sqrt{2}(\sum_{a=1}^2 (\bar\theta^a \wedge s) \otimes \nabla^{A_0}_{\bar{w}_a} t
  - \sum_{a=1}^2 (\iota(\bar\theta^a) s) \otimes \nabla^{A_0}_{w_a} t)$,
specializing to $\sqrt{2}\bar\partial_{A_0}$ on $\Lambda^{0,0} \otimes L_0$ and
$\sqrt{2}\bar\partial_{A_0}^*$ on $\Lambda^{0,2} \otimes L_0$.
-/

namespace OMA.S_mo_407293

/-- Model fiber of the canonical $\mathrm{Spin}^{\mathbb{C}}$ spinor bundle
$\Lambda^{0,\bullet}(\mathbb{C}^2) = \Lambda^{0,0} \oplus \Lambda^{0,1} \oplus \Lambda^{0,2}$
over a Kähler 4-manifold, with coordinates $(\omega_0, (\omega_1, \omega_2), \omega_{12})$
representing $\omega_0 + \omega_1 \bar\theta^1 + \omega_2 \bar\theta^2 +
\omega_{12} \bar\theta^1 \wedge \bar\theta^2$. -/
abbrev Spinor4 := ℂ × (ℂ × ℂ) × ℂ

/-- Model fiber of the twisted spinor bundle $\Lambda^{0,\bullet}(\mathbb{C}^2) \otimes_{\mathbb{C}} M$
for a $\mathbb{C}$-vector space $M$ (e.g., sections of a complex line bundle $L_0$). -/
abbrev TwistedSpinor4 (M : Type*) := M × (M × M) × M

/-- Pure tensor $s \otimes t \in \Lambda^{0,\bullet}(\mathbb{C}^2) \otimes_{\mathbb{C}} M$. -/
def pureTensor {M : Type*} [SMul ℂ M] (s : Spinor4) (t : M) : TwistedSpinor4 M :=
  (s.1 • t, (s.2.1.1 • t, s.2.1.2 • t), s.2.2 • t)

/-- Standard Hermitian inner product on $\Lambda^{0,\bullet}(\mathbb{C}^2)$, conjugate-linear
in the first argument and complex-linear in the second. -/
def hermInner (ω η : Spinor4) : ℂ :=
  starRingEnd ℂ ω.1 * η.1 +
  starRingEnd ℂ ω.2.1.1 * η.2.1.1 +
  starRingEnd ℂ ω.2.1.2 * η.2.1.2 +
  starRingEnd ℂ ω.2.2 * η.2.2

/-- Real Euclidean inner product on $\mathbb{R}^4$. -/
def euclidInner (u v : Fin 4 → ℝ) : ℝ :=
  u 0 * v 0 + u 1 * v 1 + u 2 * v 2 + u 3 * v 3

/-- Standard orthonormal basis vector $e_j \in \mathbb{R}^4$. -/
def stdBasis (j : Fin 4) : Fin 4 → ℝ :=
  fun k => if k = j then 1 else 0

/-- Projection $\pi_{0,1} : \mathbb{R}^4 \to \Lambda^{0,1}(\mathbb{C}^2) \cong \mathbb{C}^2$,
$v \mapsto \frac{1}{\sqrt{2}}(v_0 + i v_1, v_2 + i v_3)$. -/
noncomputable def pi01 (v : Fin 4 → ℝ) : ℂ × ℂ :=
  let invSqrt2 : ℂ := ((Real.sqrt 2 : ℝ) : ℂ)⁻¹
  (invSqrt2 * ((v 0 : ℂ) + Complex.I * (v 1 : ℂ)),
   invSqrt2 * ((v 2 : ℂ) + Complex.I * (v 3 : ℂ)))

/-- Exterior wedge product $\varepsilon(\alpha) : \Lambda^{0,\bullet} \otimes M \to \Lambda^{0,\bullet} \otimes M$
by a $(0,1)$-form $\alpha = (\alpha_1, \alpha_2) \in \mathbb{C}^2$. -/
def wedgeOp {M : Type*} [AddCommGroup M] [Module ℂ M] (α : ℂ × ℂ)
    (ω : TwistedSpinor4 M) : TwistedSpinor4 M :=
  (0, (α.1 • ω.1, α.2 • ω.1), α.1 • ω.2.1.2 - α.2 • ω.2.1.1)

/-- Hermitian-adjoint interior contraction $\iota(\alpha) = \varepsilon(\alpha)^*$ on
$\Lambda^{0,\bullet} \otimes M$, conjugate-linear in $\alpha \in \mathbb{C}^2$. -/
def contractOp {M : Type*} [AddCommGroup M] [Module ℂ M] (α : ℂ × ℂ)
    (ω : TwistedSpinor4 M) : TwistedSpinor4 M :=
  (starRingEnd ℂ α.1 • ω.2.1.1 + starRingEnd ℂ α.2 • ω.2.1.2,
   (-(starRingEnd ℂ α.2) • ω.2.2, starRingEnd ℂ α.1 • ω.2.2),
   0)

/-- Clifford multiplication $c(v) = \sqrt{2}(\varepsilon(\pi_{0,1}(v)) - \iota(\pi_{0,1}(v)))$
on $\Lambda^{0,\bullet} \otimes M$ for $v \in \mathbb{R}^4$. -/
noncomputable def cliffordOp {M : Type*} [AddCommGroup M] [Module ℂ M] (v : Fin 4 → ℝ)
    (ω : TwistedSpinor4 M) : TwistedSpinor4 M :=
  ((Real.sqrt 2 : ℝ) : ℂ) • (wedgeOp (pi01 v) ω - contractOp (pi01 v) ω)

/-- Orthonormal basis $(0,1)$-forms $\bar\theta^0 = (1, 0)$ and $\bar\theta^1 = (0, 1)$. -/
def barTheta (a : Fin 2) : ℂ × ℂ :=
  if a = 0 then (1, 0) else (0, 1)

/-- Antiholomorphic directional derivative $\nabla_{\bar{w}_a} = \frac{1}{\sqrt{2}}(\nabla_{e_{2a}} + i \nabla_{e_{2a+1}})$. -/
noncomputable def antiHolDeriv {M : Type*} [AddCommGroup M] [Module ℂ M]
    (d : Fin 4 → M) (a : Fin 2) : M :=
  let invSqrt2 : ℂ := ((Real.sqrt 2 : ℝ) : ℂ)⁻¹
  if a = 0 then invSqrt2 • (d 0 + Complex.I • d 1)
  else invSqrt2 • (d 2 + Complex.I • d 3)

/-- Holomorphic directional derivative $\nabla_{w_a} = \frac{1}{\sqrt{2}}(\nabla_{e_{2a}} - i \nabla_{e_{2a+1}})$. -/
noncomputable def holDeriv {M : Type*} [AddCommGroup M] [Module ℂ M]
    (d : Fin 4 → M) (a : Fin 2) : M :=
  let invSqrt2 : ℂ := ((Real.sqrt 2 : ℝ) : ℂ)⁻¹
  if a = 0 then invSqrt2 • (d 0 - Complex.I • d 1)
  else invSqrt2 • (d 2 - Complex.I • d 3)

/-- Dirac contraction $D(\nabla) = \sum_{j=0}^3 c(e_j)(\nabla_{e_j})$ applied to a covariant derivative jet. -/
noncomputable def diracJet {M : Type*} [AddCommGroup M] [Module ℂ M]
    (d : Fin 4 → TwistedSpinor4 M) : TwistedSpinor4 M :=
  cliffordOp (stdBasis 0) (d 0) + cliffordOp (stdBasis 1) (d 1) +
  cliffordOp (stdBasis 2) (d 2) + cliffordOp (stdBasis 3) (d 3)

/-- Dolbeault operator $\bar\partial(\nabla) = \sum_{a=0}^1 \varepsilon(\bar\theta^a)(\nabla_{\bar{w}_a})$
applied to a covariant derivative jet. -/
noncomputable def delbarJet {M : Type*} [AddCommGroup M] [Module ℂ M]
    (d : Fin 4 → TwistedSpinor4 M) : TwistedSpinor4 M :=
  wedgeOp (barTheta 0) (antiHolDeriv d 0) + wedgeOp (barTheta 1) (antiHolDeriv d 1)

/-- Formal adjoint Dolbeault operator $\bar\partial^*(\nabla) = -\sum_{a=0}^1 \iota(\bar\theta^a)(\nabla_{w_a})$
applied to a covariant derivative jet. -/
noncomputable def delbarAdjJet {M : Type*} [AddCommGroup M] [Module ℂ M]
    (d : Fin 4 → TwistedSpinor4 M) : TwistedSpinor4 M :=
  -(contractOp (barTheta 0) (holDeriv d 0) + contractOp (barTheta 1) (holDeriv d 1))

/-- Coupled covariant derivative jet on $S \otimes L_0$ via the Leibniz rule:
$\nabla^A_{e_j}(s \otimes t) = (\nabla_{e_j} s) \otimes t + s \otimes (\nabla^{A_0}_{e_j} t)$. -/
def coupledJet {M : Type*} [AddCommGroup M] [Module ℂ M]
    (s : Spinor4) (ds : Fin 4 → Spinor4) (t : M) (dt : Fin 4 → M) :
    Fin 4 → TwistedSpinor4 M :=
  fun j => pureTensor (ds j) t + pureTensor s (dt j)

/-- The coupling remainder term $\sum_{j=0}^3 (c(e_j) s) \otimes (\nabla^{A_0}_{e_j} t)$. -/
noncomputable def couplingRemainder {M : Type*} [AddCommGroup M] [Module ℂ M]
    (s : Spinor4) (dt : Fin 4 → M) : TwistedSpinor4 M :=
  pureTensor (cliffordOp (stdBasis 0) s) (dt 0) +
  pureTensor (cliffordOp (stdBasis 1) s) (dt 1) +
  pureTensor (cliffordOp (stdBasis 2) s) (dt 2) +
  pureTensor (cliffordOp (stdBasis 3) s) (dt 3)

/-- Global Dirac operator $D_A = \sum_{j=0}^3 c(e_j) \circ \nabla^A_{e_j}$ associated to
covariant derivative operators $\nabla^A_0, \dots, \nabla^A_3$ on $\Lambda^{0,\bullet} \otimes M$. -/
noncomputable def diracOp {M : Type*} [AddCommGroup M] [Module ℂ M]
    (nab : Fin 4 → TwistedSpinor4 M → TwistedSpinor4 M)
    (ω : TwistedSpinor4 M) : TwistedSpinor4 M :=
  diracJet (fun j => nab j ω)

/-- Global Dolbeault operator $\bar\partial_{A_0}$ associated to $\nabla^A_0, \dots, \nabla^A_3$. -/
noncomputable def delbarOp {M : Type*} [AddCommGroup M] [Module ℂ M]
    (nab : Fin 4 → TwistedSpinor4 M → TwistedSpinor4 M)
    (ω : TwistedSpinor4 M) : TwistedSpinor4 M :=
  delbarJet (fun j => nab j ω)

/-- Global formal adjoint $\bar\partial_{A_0}^*$ associated to $\nabla^A_0, \dots, \nabla^A_3$. -/
noncomputable def delbarAdjOp {M : Type*} [AddCommGroup M] [Module ℂ M]
    (nab : Fin 4 → TwistedSpinor4 M → TwistedSpinor4 M)
    (ω : TwistedSpinor4 M) : TwistedSpinor4 M :=
  delbarAdjJet (fun j => nab j ω)

/-- Complete algebraic theory of the coupled $\mathrm{Spin}^{\mathbb{C}}$ Dirac operator on a
Kähler 4-manifold (Morgan p. 110; Nicolaescu Prop. 1.4.25):
1. Canonical $\mathrm{Spin}^{\mathbb{C}}$ Clifford module structure on $\Lambda^{0,\bullet}(\mathbb{C}^2)$:
   Hermitian adjointness $\varepsilon(\alpha)^* = \iota(\alpha)$, Clifford relation
   $c(u)c(v) + c(v)c(u) = -2\langle u,v\rangle\mathrm{Id}$, skew-Hermiticity $c(v)^* = -c(v)$,
   and $\mathbb{Z}_2$-grading $c(v)(S^\pm) \subseteq S^\mp$.
2. Coupled Dirac operator on $S \otimes L_0$: exact Leibniz splitting
   $D_A(s \otimes t) = (D s) \otimes t + \sum_{j=0}^3 (c(e_j) s) \otimes (\nabla^{A_0}_{e_j} t)$,
   exact evaluation of the coupling remainder on all of $\Lambda^{0,\bullet}$, its specialization
   to $\Lambda^{0,0}$ (pure $\bar\partial$-term) and $\Lambda^{0,2}$ (pure $\bar\partial^*$-term),
   and the full coupled identity $D_A(s \otimes t) = \sqrt{2}(\bar\partial_{A_0} + \bar\partial_{A_0}^*)(s \otimes t)$.
3. Global Kähler-compatible coupled operators: $D_A = \sqrt{2}(\bar\partial_{A_0} + \bar\partial_{A_0}^*)$,
   and under $(0,2)$/$(2,0)$-flatness ($\bar\partial_{A_0}^2 = 0$, $(\bar\partial_{A_0}^*)^2 = 0$),
   the Kähler-Dirac Laplacian identity $D_A^2 = 2(\bar\partial_{A_0}\bar\partial_{A_0}^* + \bar\partial_{A_0}^*\bar\partial_{A_0})$.
4. Determinant line bundle connection relation: for $\det(S^+ \otimes L_0) = K^{-1} \otimes L_0^{\otimes 2}$,
   the local unitary connection 1-forms satisfy $\alpha = -\alpha_K + 2\alpha_0 \iff 2\alpha_0 = \alpha_K + \alpha$
   ($A_0^2 = A_K \otimes A$). -/
theorem main :
    -- Part 1: Canonical Spin^c Clifford module structure on Λ^{0,•}(ℂ²)
    ((∀ (α : ℂ × ℂ) (ω η : Spinor4),
        hermInner (wedgeOp α ω) η = hermInner ω (contractOp α η)) ∧
     (∀ (u v : Fin 4 → ℝ) (ω : Spinor4),
        cliffordOp u (cliffordOp v ω) + cliffordOp v (cliffordOp u ω) =
          ((-2 * euclidInner u v : ℝ) : ℂ) • ω) ∧
     (∀ (v : Fin 4 → ℝ) (ω η : Spinor4),
        hermInner (cliffordOp v ω) η = -hermInner ω (cliffordOp v η)) ∧
     (∀ (v : Fin 4 → ℝ) (ω : Spinor4),
        ω.2.1 = (0, 0) → (cliffordOp v ω).1 = 0 ∧ (cliffordOp v ω).2.2 = 0) ∧
     (∀ (v : Fin 4 → ℝ) (ω : Spinor4),
        ω.1 = 0 ∧ ω.2.2 = 0 → (cliffordOp v ω).2.1 = (0, 0))) ∧
    -- Part 2: Coupled Dirac operator D_A = √2(∂̄_{A₀} + ∂̄*_{A₀}) and exact coupling remainder
    (∀ (M : Type) [AddCommGroup M] [Module ℂ M]
        (s : Spinor4) (ds : Fin 4 → Spinor4) (t : M) (dt : Fin 4 → M),
      let r2 : ℂ := ((Real.sqrt 2 : ℝ) : ℂ)
      diracJet (coupledJet s ds t dt) =
        pureTensor (diracJet ds) t + couplingRemainder s dt ∧
      couplingRemainder s dt =
        r2 • (pureTensor (wedgeOp (barTheta 0) s) (antiHolDeriv dt 0) +
              pureTensor (wedgeOp (barTheta 1) s) (antiHolDeriv dt 1) -
              pureTensor (contractOp (barTheta 0) s) (holDeriv dt 0) -
              pureTensor (contractOp (barTheta 1) s) (holDeriv dt 1)) ∧
      (s.2.1 = (0, 0) → s.2.2 = 0 →
        couplingRemainder s dt =
          r2 • (pureTensor (wedgeOp (barTheta 0) s) (antiHolDeriv dt 0) +
                pureTensor (wedgeOp (barTheta 1) s) (antiHolDeriv dt 1))) ∧
      (s.1 = 0 → s.2.1 = (0, 0) →
        couplingRemainder s dt =
          -(r2 • (pureTensor (contractOp (barTheta 0) s) (holDeriv dt 0) +
                  pureTensor (contractOp (barTheta 1) s) (holDeriv dt 1)))) ∧
      diracJet (coupledJet s ds t dt) =
        r2 • (delbarJet (coupledJet s ds t dt) + delbarAdjJet (coupledJet s ds t dt))) ∧
    -- Part 3: Global Kähler-Dirac identity and D_A² = 2(∂̄∂̄* + ∂̄*∂̄) under (0,2)/(2,0)-flatness
    (∀ (M : Type) [AddCommGroup M] [Module ℂ M]
        (nab : Fin 4 → TwistedSpinor4 M →ₗ[ℂ] TwistedSpinor4 M),
      let r2 : ℂ := ((Real.sqrt 2 : ℝ) : ℂ)
      let f : Fin 4 → TwistedSpinor4 M → TwistedSpinor4 M := fun j ω => nab j ω
      (∀ ω : TwistedSpinor4 M,
        diracOp f ω = r2 • (delbarOp f ω + delbarAdjOp f ω)) ∧
      ((∀ (j : Fin 4) (a : Fin 2) (ω : TwistedSpinor4 M),
          nab j (wedgeOp (barTheta a) ω) = wedgeOp (barTheta a) (nab j ω) ∧
          nab j (contractOp (barTheta a) ω) = contractOp (barTheta a) (nab j ω)) →
       (∀ ω : TwistedSpinor4 M,
          antiHolDeriv (fun j => nab j (antiHolDeriv (fun k => nab k ω) 1)) 0 =
          antiHolDeriv (fun j => nab j (antiHolDeriv (fun k => nab k ω) 0)) 1) →
       (∀ ω : TwistedSpinor4 M,
          holDeriv (fun j => nab j (holDeriv (fun k => nab k ω) 1)) 0 =
          holDeriv (fun j => nab j (holDeriv (fun k => nab k ω) 0)) 1) →
       ∀ ω : TwistedSpinor4 M,
         delbarOp f (delbarOp f ω) = 0 ∧
         delbarAdjOp f (delbarAdjOp f ω) = 0 ∧
         diracOp f (diracOp f ω) =
           (2 : ℂ) • (delbarOp f (delbarAdjOp f ω) + delbarAdjOp f (delbarOp f ω)))) ∧
    -- Part 4: Determinant line bundle connection compatibility A₀² = A_K ⊗ A
    (∀ (αK α α0 : Fin 4 → ℂ),
      (∀ j, α j = -αK j + 2 * α0 j) ↔ (∀ j, 2 * α0 j = αK j + α j)) := by
  sorry

end OMA.S_mo_407293
