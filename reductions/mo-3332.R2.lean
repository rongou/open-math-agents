import OMAStatements.S_mo_3332

/-!
# Reduction of MathOverflow #3332 (Two commuting mappings in the disk)

Credit: @bigdegenenergy

We split the coincidence problem for commuting continuous self-maps `f, g` of the closed unit disk
`D = Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1` into two independent hypotheses:

* `H1` (provable special case — DeMarr 1963 / Browder 1965): Any two commuting nonexpansive
  (`LipschitzWith 1`) self-maps of the closed unit disk in `ℝ²` admit a common fixed point
  `f x = x ∧ g x = x`.
* `H2` (open remainder): Any two commuting continuous self-maps `f, g` of the closed unit disk
  that are not simultaneously topologically conjugate (via a homeomorphism `φ : D ≃ₜ D`) to
  nonexpansive self-maps still admit a coincidence point `f x = g x`.

In the combination proof, whenever `⇑φ ∘ f ∘ ⇑φ.symm` and `⇑φ ∘ g ∘ ⇑φ.symm` are `1`-Lipschitz
for some homeomorphism `φ : D ≃ₜ D` (including `φ = Homeomorph.refl D` when `f` and `g` are
directly nonexpansive), topological conjugacy preserves commutativity and pulls back the common
fixed point from `H1` to a common fixed point (and hence a coincidence point) of `f` and `g`.
-/

namespace OMA.R_mo_3332_R2

def H1 : Prop :=
  ∀ f g : Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1 →
      Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1,
    LipschitzWith 1 f → LipschitzWith 1 g → f ∘ g = g ∘ f →
      ∃ x, f x = x ∧ g x = x

def H2 : Prop :=
  ∀ f g : Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1 →
      Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1,
    Continuous f → Continuous g → f ∘ g = g ∘ f →
      (∀ φ : Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1 ≃ₜ
          Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1,
        ¬ (LipschitzWith 1 (⇑φ ∘ f ∘ ⇑φ.symm) ∧ LipschitzWith 1 (⇑φ ∘ g ∘ ⇑φ.symm))) →
      ∃ x, f x = g x

lemma conj_comm {X : Type*} [TopologicalSpace X] (φ : X ≃ₜ X) {f g : X → X}
    (hcomm : f ∘ g = g ∘ f) :
    (⇑φ ∘ f ∘ ⇑φ.symm) ∘ (⇑φ ∘ g ∘ ⇑φ.symm) = (⇑φ ∘ g ∘ ⇑φ.symm) ∘ (⇑φ ∘ f ∘ ⇑φ.symm) := by
  ext y
  have hfg : f (g (φ.symm y)) = g (f (φ.symm y)) := congr_fun hcomm (φ.symm y)
  simp [Function.comp_apply, hfg]

lemma fixedPt_symm_of_conj {X : Type*} [TopologicalSpace X] (φ : X ≃ₜ X) {f : X → X} {y : X}
    (hy : (⇑φ ∘ f ∘ ⇑φ.symm) y = y) :
    f (φ.symm y) = φ.symm y := by
  apply φ.injective
  simpa [Function.comp_apply] using hy

lemma common_fixedPt_of_conj_lipschitz
    (h1 : H1)
    {f g : Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1 →
      Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1}
    (hcomm : f ∘ g = g ∘ f)
    (φ : Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1 ≃ₜ
      Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1)
    (hfφ : LipschitzWith 1 (⇑φ ∘ f ∘ ⇑φ.symm))
    (hgφ : LipschitzWith 1 (⇑φ ∘ g ∘ ⇑φ.symm)) :
    ∃ x, f x = x ∧ g x = x := by
  obtain ⟨y, hfy, hgy⟩ := h1 (⇑φ ∘ f ∘ ⇑φ.symm) (⇑φ ∘ g ∘ ⇑φ.symm) hfφ hgφ (conj_comm φ hcomm)
  exact ⟨φ.symm y, fixedPt_symm_of_conj φ hfy, fixedPt_symm_of_conj φ hgy⟩

lemma common_fixedPt_of_lipschitz
    (h1 : H1)
    {f g : Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1 →
      Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1}
    (hf : LipschitzWith 1 f) (hg : LipschitzWith 1 g) (hcomm : f ∘ g = g ∘ f) :
    ∃ x, f x = x ∧ g x = x := by
  exact common_fixedPt_of_conj_lipschitz h1 hcomm (Homeomorph.refl _)
    (by simpa [Function.comp_def] using hf) (by simpa [Function.comp_def] using hg)

theorem main : H1 → H2 → type_of% @OMA.S_mo_3332.main := by
  intro h1 h2 f g hf hg hcomm
  by_cases hconj :
      ∃ φ : Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1 ≃ₜ
          Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1,
        LipschitzWith 1 (⇑φ ∘ f ∘ ⇑φ.symm) ∧ LipschitzWith 1 (⇑φ ∘ g ∘ ⇑φ.symm)
  · obtain ⟨φ, hfφ, hgφ⟩ := hconj
    obtain ⟨x, hfx, hgx⟩ := common_fixedPt_of_conj_lipschitz h1 hcomm φ hfφ hgφ
    exact ⟨x, hfx.trans hgx.symm⟩
  · exact h2 f g hf hg hcomm (fun φ h => hconj ⟨φ, h⟩)

end OMA.R_mo_3332_R2
