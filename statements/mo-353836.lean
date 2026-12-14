import Mathlib

namespace OMA.S_mo_353836

open Bundle TopologicalSpace Manifold
open scoped Manifold ContDiff

universe u v w z

variable {E : Type u} {F : Type v}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
  {X : Type w} {Y : Type z}
  [TopologicalSpace X] [ChartedSpace E X] [TopologicalSpace Y] [ChartedSpace F Y]

abbrev SmoothMap (E : Type u) (F : Type v)
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    (X : Type w) (Y : Type z)
    [TopologicalSpace X] [ChartedSpace E X] [TopologicalSpace Y] [ChartedSpace F Y] :=
  ContMDiffMap (𝓘(ℝ, E)) (𝓘(ℝ, F)) X Y ∞

variable [IsManifold (𝓘(ℝ, E)) ∞ X] [IsManifold (𝓘(ℝ, F)) ∞ Y]
  (f : SmoothMap E F X Y)

abbrev PulledTangent := f *ᵖ (TangentSpace (M := Y) (𝓘(ℝ, F)))

abbrev PullbackTangent := TotalSpace F (PulledTangent f)

def tangentOver (U : Opens X) : Opens (PullbackTangent f) :=
  ⟨TotalSpace.proj ⁻¹' (U : Set X), U.isOpen.preimage (FiberBundle.continuous_proj F _)⟩

def tangentBase (U : Opens X) (p : tangentOver f U) : U :=
  ⟨p.val.proj, p.property⟩

abbrev PointwiseJets (U : Opens X) :=
  ∀ x : U, TrivSqZeroExt ℝ (TangentSpace (𝓘(ℝ, F)) (f x.val) →L[ℝ] ℝ)

noncomputable def jetSubring (U : Opens X) : Subring (PointwiseJets f U) where
  carrier := { s |
    ContMDiff (𝓘(ℝ, E)) (𝓘(ℝ, ℝ)) ∞ (fun x : U => (s x).fst) ∧
    ContMDiff ((𝓘(ℝ, E)).prod (𝓘(ℝ, F))) (𝓘(ℝ, ℝ)) ∞
      (fun p : tangentOver f U => (s (tangentBase f U p)).snd p.val.snd) }
  zero_mem' := ⟨contMDiff_const, contMDiff_const⟩
  one_mem' := ⟨contMDiff_const, contMDiff_const⟩
  add_mem' := by
    intro a b ha hb
    exact ⟨ha.1.add hb.1, ha.2.add hb.2⟩
  neg_mem' := by
    intro a ha
    exact ⟨ha.1.neg, ha.2.neg⟩
  mul_mem' := by
    intro a b ha hb
    have hp : ContMDiff ((𝓘(ℝ, E)).prod (𝓘(ℝ, F))) (𝓘(ℝ, E)) ∞
        (tangentBase f U) := by
      apply (ContMDiff.subtypeVal_comp_iff U (tangentBase f U)).mp
      exact (Bundle.contMDiff_proj (PulledTangent f)).comp
        contMDiff_subtype_val
    refine ⟨ha.1.mul hb.1, ?_⟩
    refine (((ha.1.comp hp).mul hb.2).add ((hb.1.comp hp).mul ha.2)).congr ?_
    intro p
    change ((a (tangentBase f U p) * b (tangentBase f U p)).snd) p.val.snd = _
    rw [TrivSqZeroExt.snd_mul, op_smul_eq_smul]
    rfl

abbrev JetSections (U : Opens X) := ↥(jetSubring f U)

def scalar {U : Opens X} (s : JetSections f U) (x : U) : ℝ :=
  (s.val x).fst

def linear {U : Opens X} (s : JetSections f U) (x : U) :
    TangentSpace (𝓘(ℝ, F)) (f x.val) →L[ℝ] ℝ :=
  (s.val x).snd

noncomputable def scalarDerivative {U : Opens X} (s : JetSections f U)
    (x : U) (v : TangentSpace (𝓘(ℝ, E)) x) : ℝ :=
  mfderiv (𝓘(ℝ, E)) (𝓘(ℝ, ℝ)) (scalar f s) x v

noncomputable def restrictJets {U V : Opens X} (h : U ≤ V) :
    JetSections f V →+* JetSections f U where
  toFun s := ⟨fun x => s.val (Opens.inclusion h x), by
    refine ⟨s.property.1.comp (contMDiff_inclusion h), ?_⟩
    have h' : tangentOver f U ≤ tangentOver f V := fun _ hx => h hx
    exact s.property.2.comp (contMDiff_inclusion h')⟩
  map_zero' := rfl
  map_one' := rfl
  map_add' _ _ := rfl
  map_mul' _ _ := rfl

structure EhresmannConnection where
  lift : ∀ x : X, TangentSpace (𝓘(ℝ, F)) (f x) →L[ℝ] TangentSpace (𝓘(ℝ, E)) x
  smooth : ContMDiff ((𝓘(ℝ, E)).prod (𝓘(ℝ, F))) (𝓘(ℝ, E)).tangent ∞
    (fun p : PullbackTangent f =>
      (⟨p.proj, lift p.proj p.snd⟩ : TangentBundle (𝓘(ℝ, E)) X))
  splitting : ∀ (x : X) (v : TangentSpace (𝓘(ℝ, F)) (f x)),
    mfderiv (𝓘(ℝ, E)) (𝓘(ℝ, F)) f x (lift x v) = v

structure GrothendieckConnection where
  transport : ∀ U : Opens X, JetSections f U ≃+* JetSections f U
  restriction : ∀ (U V : Opens X) (h : U ≤ V) (s : JetSections f V),
    restrictJets f h (transport V s) = transport U (restrictJets f h s)
  diagonal : ∀ (U : Opens X) (s : JetSections f U) (x : U),
    scalar f (transport U s) x = scalar f s x
  overBase : ∀ (U : Opens X) (V : Opens Y) (h : ∀ x : U, f x.val ∈ V)
    (b : JetSections (ContMDiffMap.id (I := 𝓘(ℝ, F)) (M := Y)) V)
    (s : JetSections f U),
    (∀ x : U,
      scalar f s x = scalar _ b ⟨f x.val, h x⟩ ∧
      ∀ v : TangentSpace (𝓘(ℝ, F)) (f x.val),
        linear f s x v = linear _ b ⟨f x.val, h x⟩ v -
          scalarDerivative _ b ⟨f x.val, h x⟩ v) →
    ∀ (x : U) (v : TangentSpace (𝓘(ℝ, F)) (f x.val)),
      linear f (transport U s) x v = linear _ b ⟨f x.val, h x⟩ v

/--
Arrow, A struggle with jets and Grothendieck vs Ehresmann connections.
https://mathoverflow.net/questions/353836

For a smooth submersion, Grothendieck connections and Ehresmann connections
are in canonical bijection. If H is the horizontal lift, pullback on first-order
sections sends (a, b) to (a, b + da ∘ H).

The opening sentence takes X and Y to be smooth manifolds. Here the convention
is finite-dimensional Hausdorff second-countable real manifolds without boundary.
The Ehresmann definition in the question takes a section of df in the category of
smooth vector bundles, which gives the smooth fiberwise linear right inverse H.

The Grothendieck definition uses the square of the ideal of the diagonal.
Taylor expansion in the second variable identifies that quotient with the
sheaf of pairs (a, b) of a smooth function and a smooth one-form, with product
(a, b)(c, d) = (ac, ad + cb). The two projections pull a back to (a, 0)
and (a, da), respectively. In each locally ringed space pullback the underlying
space is X. Using the projection to X to split the square-zero extension gives
the same sheaf model on X for both pullbacks, with b a section of f* T*Y.
Indeed, the diagonal ideal modulo its square is locally free over the base
along either projection, so tensoring its split extension with the local ring
of X gives a square-zero extension of that local ring and is already local.

With the infinitesimal displacement oriented from the first base point to the
second in both models, the two structure maps pull a section (a, b) of the
base thickening back to (a ∘ f, b ∘ f) and (a ∘ f, (b - da) ∘ f) respectively.
The isomorphism between the pullbacks is taken over the thickening, as in the
question's pullback description. Its pullback on rings runs from the second
model to the first and commutes with those structure maps. The condition on
the diagonal is the identity after retaining the scalar term. The definition
uses first order as in the question and its clarification to Goodwillie.

Not stated here: The comparison with sections of the first jet bundle, since
the asker already identifies those with Ehresmann connections. The added
stalk discussion motivates the question and poses no separate claim.

Comparison reference. Frédéric Paugam, Towards the Mathematics of Quantum
Field Theory, Proposition 7.2.2, p. 161.
https://link.springer.com/book/10.1007/978-3-319-04564-1

Control. For the projection ℝ³ → ℝ² and the lift (v, w) ↦ (v, w, xw),
integer evaluations at 125 points with 25 tangent vectors per point compared
the linear term with direct differentiation of test polynomials. The same
grid checked multiplication, inverse transport and the two base pullbacks.
-/
theorem main :
    ∀
    [FiniteDimensional ℝ E] [FiniteDimensional ℝ F]
    [T2Space X] [T2Space Y] [SecondCountableTopology X] [SecondCountableTopology Y]
    (g : X → Y) (hg : IsSubmersion (𝓘(ℝ, E)) (𝓘(ℝ, F)) ∞ g),
    let p : SmoothMap E F X Y := ⟨g, hg.contMDiff⟩
    ∃ correspondence : EhresmannConnection p ≃ GrothendieckConnection p,
      ∀ (H : EhresmannConnection p) (U : Opens X) (s : JetSections p U)
        (x : U) (v : TangentSpace (𝓘(ℝ, F)) (p x.val)),
        linear p ((correspondence H).transport U s) x v =
          linear p s x v + scalarDerivative p s x (H.lift x.val v) := by
  sorry

end OMA.S_mo_353836
