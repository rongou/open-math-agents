import OMAReductions.R_Erdos604_erdos_604_variants_katz_tardos_R1
import Mathlib

/- Combined proof assembled from the merged child components. Credits to the original authors. -/


/-!
# Weak pinned bound: planar extraction and arithmetic obstruction

Reduction by my-other-github-account, following the proof of `OAI.WeakPinned.main`
in openai/math (Apache-2.0, commit 3344da59991ed94f9ba711217b29c1d760badfa6,
`OAI/Geometry/PinnedDistances`). Copyright OpenAI 2026.

The source proof by contradiction has two independent halves.
* `H1` (arithmetic obstruction, source `arithmetic_sequence_impossible`): there is
  no sequence of finite fiber graphs whose fibers are level sets of the product
  `(Z₁ x - Z₁ y) * (Z₂ x - Z₂ y)` over number fields and which satisfy the
  prepared density, degree, large-fiber and heavy-subset bounds.
* `H2` (extraction, source `graph_sequence_of_failure`, `core_arithmetic_model`,
  `exists_pin_eventually`): a failure of the planar weak pinned bound yields such
  a sequence.
The image-count bridge is adapted from @marcusbuffett's reduction R1.
-/

namespace OMA.R_Erdos604_erdos_604_variants_katz_tardos_R1_H1_R1
open Filter Finset
open scoped EuclideanGeometry

/-- No sequence of prepared arithmetic product-fiber graphs exists. -/
def H1 : Prop :=
  ∀ θ γ c : ℝ, 0 < θ → 0 < c → c < γ → γ < 1 →
  ∀ (V I K : ℕ → Type) [∀ j, Fintype (V j)] [∀ j, DecidableEq (V j)] [∀ j, Fintype (I j)]
    [∀ j, Field (K j)] [∀ j, NumberField (K j)]
    (s : ∀ j, I j → V j) (T : ∀ j, I j → Finset (V j)) (Z₁ Z₂ : ∀ j, V j → K j) (t : ∀ j, I j → K j),
  (∀ j e, s j e ∉ T j e) → (∀ j e f, e ≠ f → s j e = s j f → Disjoint (T j e) (T j f)) →
  (∀ j, Function.Injective (Z₁ j) ∧ Function.Injective (Z₂ j)) →
  (∀ j e y, y ∈ T j e → (Z₁ j (s j e) - Z₁ j y) * (Z₂ j (s j e) - Z₂ j y) = t j e) →
  ¬ ∀ j : ℕ, let n : ℝ := Fintype.card (V j); let η := θ / (j + 2);
    let h := fun D : Finset (V j) ↦ ∑ e, if 1 / Real.log n * (#(T j e) : ℝ) ≤ #(T j e ∩ D) ∧
      s j e ∈ D then (#(T j e ∩ D) : ℝ) else 0
    j < n ∧ 2 ≤ n ∧ (θ - η) * n * (n - 1) ≤ ∑ e, (#(T j e) : ℝ) ∧
    ∑ e, (#(T j e) : ℝ) ≤ (θ + η / 8) * n * (n - 1) ∧
    (∀ x, 2 * (θ - η) * (n - 1) ≤ (#{y | ∃ e, s j e = x ∧ y ∈ T j e} : ℝ) +
      #{y | ∃ e, s j e = y ∧ x ∈ T j e}) ∧ (∀ e, n ^ γ < #(T j e)) ∧
    (∀ D, h D ≤ (θ + η) * #D * (#D - 1)) ∧ ∀ D, (#D : ℝ) ≤ n ^ (1 - c) → h D ≤ η * #D * (#D - 1)

/-- A failure of the planar weak pinned bound yields a prepared arithmetic sequence. -/
def H2 : Prop :=
  (¬ ∀ ε : ℝ, 0 < ε → ∀ᶠ n : ℕ in atTop, ∀ P : Finset ℝ², #P = n →
    ∃ x ∈ P, (n : ℝ) ^ (1 - ε) ≤ #((P.erase x).image (fun y ↦ dist y x))) →
  ∃ θ γ c : ℝ, 0 < θ ∧ 0 < c ∧ c < γ ∧ γ < 1 ∧
  ∃ (V I K : ℕ → Type) (_ : ∀ j, Fintype (V j)) (_ : ∀ j, DecidableEq (V j)) (_ : ∀ j, Fintype (I j))
    (_ : ∀ j, Field (K j)) (_ : ∀ j, NumberField (K j))
    (s : ∀ j, I j → V j) (T : ∀ j, I j → Finset (V j)) (Z₁ Z₂ : ∀ j, V j → K j) (t : ∀ j, I j → K j),
  (∀ j e, s j e ∉ T j e) ∧ (∀ j e f, e ≠ f → s j e = s j f → Disjoint (T j e) (T j f)) ∧
  (∀ j, Function.Injective (Z₁ j) ∧ Function.Injective (Z₂ j)) ∧
  (∀ j e y, y ∈ T j e → (Z₁ j (s j e) - Z₁ j y) * (Z₂ j (s j e) - Z₂ j y) = t j e) ∧
  ∀ j : ℕ, let n : ℝ := Fintype.card (V j); let η := θ / (j + 2);
    let h := fun D : Finset (V j) ↦ ∑ e, if 1 / Real.log n * (#(T j e) : ℝ) ≤ #(T j e ∩ D) ∧
      s j e ∈ D then (#(T j e ∩ D) : ℝ) else 0
    j < n ∧ 2 ≤ n ∧ (θ - η) * n * (n - 1) ≤ ∑ e, (#(T j e) : ℝ) ∧
    ∑ e, (#(T j e) : ℝ) ≤ (θ + η / 8) * n * (n - 1) ∧
    (∀ x, 2 * (θ - η) * (n - 1) ≤ (#{y | ∃ e, s j e = x ∧ y ∈ T j e} : ℝ) +
      #{y | ∃ e, s j e = y ∧ x ∈ T j e}) ∧ (∀ e, n ^ γ < #(T j e)) ∧
    (∀ D, h D ≤ (θ + η) * #D * (#D - 1)) ∧ ∀ D, (#D : ℝ) ≤ n ^ (1 - c) → h D ≤ η * #D * (#D - 1)

/-- Adapted from @marcusbuffett, reduction `Erdos604.erdos_604.variants.katz_tardos.R1`. -/
lemma image_count {α β γ : Type} [DecidableEq β] [DecidableEq γ]
    (S : Finset α) (f : α → β) (g : α → γ)
    (h : ∀ a b, f a = f b ↔ g a = g b) : #(S.image f) = #(S.image g) := by
  classical
  have one {X Y : Type} [DecidableEq X] [DecidableEq Y] (u : α → X) (v : α → Y)
      (hle : ∀ a b, u a = u b → v a = v b) : #(S.image v) ≤ #(S.image u) := by
    by_cases hS : S.Nonempty
    · haveI : Nonempty α := ⟨hS.choose⟩
      have eq : S.image v = (S.image u).image (fun x ↦ v (Function.invFun u x)) := by
        rw [image_image]
        apply image_congr
        intro a _
        exact hle _ _ (Function.invFun_eq ⟨a, rfl⟩).symm
      rw [eq]
      exact card_image_le
    · simp [Finset.not_nonempty_iff_eq_empty.mp hS]
  exact le_antisymm (one g f fun a b ↦ (h a b).mpr) (one f g fun a b ↦ (h a b).mp)

theorem main : H1 → H2 → OMA.R_Erdos604_erdos_604_variants_katz_tardos_R1.H1 := by
  classical
  intro h1 h2
  have bound : ∀ ε : ℝ, 0 < ε → ∀ᶠ n : ℕ in atTop, ∀ P : Finset ℝ², #P = n →
      ∃ x ∈ P, (n : ℝ) ^ (1 - ε) ≤ #((P.erase x).image (fun y ↦ dist y x)) := by
    by_contra hb
    obtain ⟨θ, γ, c, hθ, hc, hcγ, hγ, V, I, K, _, _, _, _, _, s, T, Z₁, Z₂, t,
      hl, hd, hZ, ht, hG⟩ := h2 hb
    exact h1 θ γ c hθ hc hcγ hγ V I K s T Z₁ Z₂ t hl hd hZ ht hG
  intro ε hε
  filter_upwards [bound ε hε] with n hn
  intro ι _ _ hcard K hK hi u v hu hv
  dsimp only
  rintro ⟨x, hx, hdist⟩
  let P : Finset ℝ² := univ.image x
  have hP : #P = n := by
    rw [Finset.card_image_of_injective _ hx]
    exact hcard
  obtain ⟨z, hz, hzbound⟩ := hn P hP
  obtain ⟨a, -, rfl⟩ := Finset.mem_image.mp hz
  refine ⟨a, ?_⟩
  have himage : (univ.erase a).image x = P.erase (x a) := by
    ext y
    simp only [Finset.mem_image, Finset.mem_erase, Finset.mem_univ, and_true, P]
    constructor
    · rintro ⟨b, hba, rfl⟩
      exact ⟨fun h ↦ hba (hx h), b, trivial, rfl⟩
    · rintro ⟨hne, b, _, rfl⟩
      exact ⟨b, fun h ↦ hne (congrArg x h), rfl⟩
  have hcounts := image_count (univ.erase a)
    (fun b ↦ (u b - u a) * (v b - v a)) (fun b ↦ dist (x b) (x a))
    (fun b c ↦ hdist b a c a)
  rw [← himage, Finset.image_image] at hzbound
  rw [hcounts]
  exact hzbound

end OMA.R_Erdos604_erdos_604_variants_katz_tardos_R1_H1_R1


namespace OMACombCase1

/-! -/
noncomputable section
open Filter MeasureTheory NumberField Finset
open scoped BigOperators Topology ENNReal BoundedContinuousFunction NNReal ZeroAtInfty
namespace Q
open Fintype (card)
open Real (log exp)
open ENNReal (ofReal toReal)
open Set (Ioc Ioi)
abbrev σ:=Finset
abbrev υ:=Fintype
abbrev χ:=DecidableEq
abbrev ψ {α β}:=@Function.Injective α β
abbrev ς:=ProbabilityMeasure
abbrev ϑ:=MeasurableSpace
abbrev ϕ {α β} [m:ϑ α] [n:ϑ β]:=@Measurable α β m n
abbrev ϱ:=Measure
abbrev ϖ {α β}:=@Tendsto α β
abbrev ℓ:=InfinitePlace
abbrev Α:=FinitePlace
abbrev Β:=NumberField
abbrev Ε:=Nonempty
abbrev Ζ:=BorelSpace
abbrev Η:=TopologicalSpace.PseudoMetrizableSpace
abbrev Ι:=TopologicalSpace
abbrev Κ:=SecondCountableTopology
abbrev Μ:=HasOuterApproxClosed
abbrev Ν:=CompactSpace
abbrev Ο:=MeasurableSingletonClass
abbrev Ρ {α} [m:ϑ α]:=@MeasurableSet α m
abbrev à {α:Type} [m:ϑ α]:=@IsProbabilityMeasure α m
abbrev á {α:Type} [m:ϑ α]:=@IsFiniteMeasure α m
abbrev ϵ {α:Type} [Preorder α]:Filter α:=atTop
abbrev ń (α:Type) [υ α]:ℝ:=card α
abbrev ŕ (α:Type):=σ α→ℝ
abbrev Ť {α β:Type} [ϑ α] [NormedAddCommGroup β] (f:α→β) (μ:ϱ α:=by volume_tac):=Integrable f μ
abbrev ť {α:Type} [ϑ α] (μ:ϱ α):=MeasureTheory.NullSingletonClass μ
abbrev Ŧ {α β:Type} [Ι α] [Ι β] (f:α→β):=Continuous f
abbrev ŧ {α:Type} (x:α):OnePoint α:=OnePoint.some x
abbrev Ũ (K:Type) [Field K] [Β K]:ℕ:=Module.finrank ℚ K
abbrev ũ {K:Type} [Field K] (v:ℓ K):=v.embedding
abbrev Ĳ:OnePoint ℂ:=OnePoint.infty
abbrev ĳ {α:Type} [υ α]:σ α:=Finset.univ
open Real (sin cos volume_Icc dist_eq)
open Set (Ioo mem_ofPred_eq ofPred_exists ofPred_and ofPred_forall)
open Metric (closedBall ball)
open Complex (sub_re sub_im mul_re mul_im exp_re exp_im)
abbrev À:ℝ:=0
abbrev Á:ℝ:=1
abbrev Â:ℝ:=2
section
variable {a b c d:ℝ}
lemma Ã:b≤ c→0≤ a→ a*b≤ a*c:=mul_le_mul_of_nonneg_left
lemma Ä:a≤ b→0≤ c→ a*c≤ b*c:=mul_le_mul_of_nonneg_right
abbrev Å:=mul_nonneg (a:=a) (b:=b)
abbrev Æ:=div_nonneg (a:=a) (b:=b)
abbrev Ç:=add_nonneg (a:=a) (b:=b)
abbrev È:=abs_nonneg (α:=ℝ)
abbrev É:=Real.norm_eq_abs
lemma Ê:0≤ b→ a≤ a+b:=le_add_of_nonneg_right
lemma Ë:0≤ b→ a≤ b+a:=le_add_of_nonneg_left
abbrev Ì:=div_eq_mul_inv (G:=ℝ)
abbrev Í:=lt_of_not_ge (a:=a) (b:=b)
abbrev Î:=le_of_not_gt (a:=a) (b:=b)
lemma Ï:0< a→(b/a≤ c↔b≤ c*a):=div_le_iff₀
lemma Ð:0< a→(b≤ c/a↔b*a≤ c):=le_div_iff₀
lemma Ñ:0< a→(b/a< c↔b< c*a):=div_lt_iff₀
abbrev Ò (a b:ℝ):=abs_sub_comm a b
lemma Ó (a b:ℝ):|a*b|=|a| * |b|:=abs_mul a b
lemma Ô:0≤ a→|a|=a:=abs_of_nonneg
abbrev Õ (a b c:ℝ):=abs_sub_le a b c
lemma Ö:a≤ b→0≤ c→ a/c≤ b/c:=div_le_div_of_nonneg_right
lemma Ø:a≤ b→ c≤ d→ a+c≤ b+d:=add_le_add
abbrev Ù:=Real.rpow_pos_of_pos (x:=a)
lemma Ú:1≤ a→0≤ b→1≤ a^b:=Real.one_le_rpow
lemma Û:a≤ b→ exp a≤ exp b:=Real.exp_le_exp.mpr
abbrev Ü:=Real.exp_log (x:=a)
abbrev Ý:=Real.exp_add
abbrev Þ:=Real.exp_sub
abbrev ß:=Real.exp_pos
abbrev â:=Real.exp_ne_zero
abbrev ã:=Real.exp_nonneg
lemma ä:0< a→ a≤ b→ log a≤ log b:=Real.log_le_log
abbrev å:=Real.log_exp
abbrev æ:=Real.log_pos (x:=a)
lemma ç:a≠0→ b≠0→ log (a*b)=log a+log b:=Real.log_mul
abbrev è:=Real.rpow_one
lemma é:1≤ a→ b≤ c→ a^b≤ a^c:=Real.rpow_le_rpow_of_exponent_le
abbrev ê:=one_div (G:=ℝ)
abbrev ë (a:ℝ):=sq_nonneg a
abbrev ì:=sq_pos_of_pos (a:=a)
abbrev í (a:ℝ):=le_abs_self a
abbrev î:=mul_pos (a:=a) (b:=b)
lemma ï:0< a→0< b→(c/a≤ d/b↔c*b≤ d*a):=div_le_div_iff₀
lemma ð:0< a→(b*a≤ c*a↔b≤ c):=mul_le_mul_iff_left₀
lemma ñ:a≤ b→0≤ b-a:=sub_nonneg.mpr
lemma ò:a< b→0< b-a:=sub_pos.mpr
abbrev ó (a b:ℝ):=sub_neg_eq_add a b
abbrev ô:=Int.floor_le (α:=ℝ)
abbrev õ (a:ℝ):=Int.lt_floor_add_one a
abbrev ö:=ENNReal.toReal_ofReal (r:=a)
abbrev ø:=ENNReal.ofReal_ne_top (r:=a)
lemma ù:a≤ b→ ofReal a≤ ofReal b:=ENNReal.ofReal_le_ofReal
lemma ú:0≤ a→ ofReal (a*b)=ofReal a*ofReal b:=ENNReal.ofReal_mul
abbrev û:=ENNReal.toReal_ofReal' (r:=a)
abbrev ü:=tendsto_rpow_atTop (y:=a)
abbrev ý:=tendsto_rpow_neg_atTop (y:=a)
abbrev þ {f:ℝ→ℝ}:=intervalIntegral.integral_of_le (a:=a) (b:=b) (f:=f) (μ:=volume)
end
section
variable {α β γ ι κ:Type} {s t:σ ι} {u:σ κ} {f g:ι→ℝ} {a:ℝ}
abbrev ÿ:=sum_add_distrib (s:=s) (f:=f) (g:=g)
abbrev Ā:=sum_sub_distrib (s:=s) (f:=f) (g:=g)
abbrev ā:=mul_sum s f a
abbrev Ă:=sum_mul s f a
abbrev ă:=sum_div s f a
abbrev Ą:=sum_nonneg (s:=s) (f:=f)
abbrev ą {f:ι→κ→ℝ}:=sum_comm (s:=s) (t:=u) (f:=f)
abbrev Ć (f:ι→ℝ) (s:σ ι):=abs_sum_le_sum_abs f s
abbrev ć:=Finset.sum_const_zero (s:=s) (M:=ℝ)
lemma Ĉ:s⊆t→(∀ i∈t,i∉s→0≤ f i)→∑ i∈s,f i≤∑ i∈t,f i:=Finset.sum_le_sum_of_subset_of_nonneg
abbrev ĉ:=(card_pos (s:=s)).mp
abbrev Ċ:=card_le_card (s:=s) (t:=t)
abbrev ċ [χ ι] {x:ι}:=card_erase_of_mem (s:=s) (a:=x)
abbrev Č [υ α]:=card_univ (α:=α)
abbrev č [υ α] (s:σ α):=card_le_univ s
abbrev Ď [υ α] [χ α] (s:σ α):=univ_inter s
abbrev ď [υ α]:=(Fintype.card_pos_iff (α:=α)).mp
abbrev Đ [υ α]:=(Finset.univ_nonempty_iff (α:=α)).mpr
abbrev đ [υ α] [υ β] [AddCommMonoid γ] (f:α×β→γ):=Fintype.sum_prod_type f
end
section
variable {ι β:Type} [AddCommMonoid β] {s t:σ ι} {f g:ι→β}
abbrev Ē [Preorder β] [IsOrderedAddMonoid β]:=sum_le_sum (s:=s) (f:=f) (g:=g)
abbrev ē:=sum_congr (s₁:=s) (s₂:=t) (f:=f) (g:=g)
abbrev Ĕ:=sum_eq_zero (s:=s) (f:=f)
abbrev ĕ (b:β):=sum_const (s:=s) b
abbrev Ė (f:ι→β) (p:ι→ Prop) [DecidablePred p]:=sum_filter (s:=s) p f
abbrev ė [χ ι] (s t:σ ι) (f:ι→β):=sum_ite_mem s t f
end
section
variable {α β γ δ ι:Type} [ϑ α] [ϑ β] [ϑ γ] [ϑ δ] {μ:ϱ α} {ν:ϱ β} {f g:α→ℝ}
abbrev Ę (s:σ ι) {f:ι→α→ℝ}:=integrable_finsetSum (μ:=μ) s (f:=f)
abbrev ę (s:σ ι) {f:ι→α→ℝ}:=integral_finsetSum (μ:=μ) s (f:=f)
abbrev Ě (r:ℝ) (f:α→ℝ):=integral_const_mul (μ:=μ) r f
abbrev ě (f:α→ℝ) (r:ℝ):=integral_mul_const (μ:=μ) r f
abbrev Ĝ:=integral_add (μ:=μ) (f:=f) (g:=g)
abbrev ĝ:=integral_sub (μ:=μ) (f:=f) (g:=g)
abbrev Ğ:=integral_mono (μ:=μ) (f:=f) (g:=g)
abbrev ğ:=integral_congr_ae (μ:=μ) (f:=f) (g:=g)
abbrev Ġ:=integral_nonneg (μ:=μ) (f:=f)
abbrev ġ (f:α→ℝ):=norm_integral_le_integral_norm (μ:=μ) f
abbrev Ģ [á μ] (c:ℝ):=integrable_const (μ:=μ) c
abbrev ģ:=integrable_zero α ℝ μ
abbrev Ĥ {s:Set α}:=setIntegral_eq_integral_of_forall_compl_eq_zero (μ:=μ) (s:=s) (f:=f)
abbrev ĥ [à μ]:=probReal_univ (μ:=μ)
abbrev Ħ (μ:ϱ α) [á μ]:=measure_ne_top μ
lemma ħ {a:β}:ϕ (λ _:α↦a):=measurable_const
lemma Ĩ:ϕ (@id α):=measurable_id
lemma ĩ:ϕ (@Prod.fst α β):=measurable_fst
lemma Ī:ϕ (@Prod.snd α β):=measurable_snd
lemma ī [Finite α] [Ο α] (f:α→β):ϕ f:=measurable_of_finite f
lemma Ĭ [MeasurableEq β] {f g:α→β}:ϕ f→ϕ g→Ρ {x|f x=g x}:=measurableSet_eq_fun
lemma ĭ {ι:Sort*} [Countable ι] {f:ι→ Set α}:(∀ i,Ρ (f i))→Ρ (⋂ i,f i):=MeasurableSet.iInter
abbrev Į {f:α→β} {g:β→γ}:=Measure.map_map (μ:=μ) (f:=f) (g:=g)
abbrev į (μ:ϱ α) (ν:ϱ β) [SFinite μ] [SFinite ν] {f:α→γ} {g:β→δ}:=Measure.map_prod_map μ ν (f:=f) (g:=g)
abbrev İ [SFinite ν] {p:α×β→ Prop}:=Measure.ae_prod_iff_ae_ae (μ:=μ) (ν:=ν) (p:=p)
abbrev ı {f:α→β} {p:β→ Prop}:=ae_map_iff (μ:=μ) (f:=f) (p:=p)
abbrev Ĵ {s:Set α}:=integral_indicator_one (μ:=μ) (s:=s)
abbrev ĵ {s:Set α}:=integrable_indicator_iff (μ:=μ) (s:=s) (f:=f)
abbrev Ķ (c:ℝ):=integral_const (μ:=μ) c
lemma ķ {ι:Type} [Ι α] [OpensMeasurableSpace α] {l:Filter ι} {F:ι→ς α} {μ:ς α}:ϖ F l (𝓝 μ)→∀ f:α→ᵇℝ,ϖ (λ i↦∫ x,f x ∂(F i:ϱ α)) l (𝓝 (∫ x,f x ∂(μ:ϱ α))):=ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp
lemma ĸ {ι:Type} [Ι α] [OpensMeasurableSpace α] [Ι β] [Ζ β] {l:Filter ι} (F:ι→ς α) (μ:ς α) (h:ϖ F l (𝓝 μ)) {f:α→β} (hf:Continuous f):ϖ (λ i↦(F i).map hf.measurable.aemeasurable) l (𝓝 (μ.map hf.measurable.aemeasurable)):=ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous F μ h hf
end
section
variable {α β γ:Type}
lemma Ĺ {l:Filter α} {p:α→ Prop}:(∀ x,p x)→∀ᶠ x in l,p x:=Filter.Eventually.of_forall
lemma ĺ [Ι β] {l:Filter α} {x:β}:ϖ (λ _↦x) l (𝓝 x):=tendsto_const_nhds
lemma Ļ [Preorder α] (a:α):∀ᶠ x in atTop,a≤ x:=eventually_ge_atTop a
lemma ļ [Ι α] [LinearOrder α] [OrderTopology α] {a b:α}:a< b→∀ᶠ x in 𝓝 a,x< b:=eventually_lt_nhds
lemma Ľ [Ι α] [Ι β]:Continuous (@Prod.snd α β):=continuous_snd
abbrev ľ {f g:ℕ→ℝ} {l:Filter ℕ}:=squeeze_zero (f:=f) (g:=g) (t₀:=l)
lemma Ŀ [AddGroup α] {a b:α}:a≠b→ a-b≠0:=sub_ne_zero.mpr
abbrev ŀ [NonAssocSemiring β] (n:ℕ) (a:β):=nsmul_eq_mul n a
lemma Ł [Semiring α] [PartialOrder α] [IsOrderedRing α] (n:ℕ):0≤(n:α):=Nat.cast_nonneg n
abbrev ł [Field α] (v:ℓ α) (x:α):=InfinitePlace.norm_embedding_eq v x
lemma Ń [Add β] (f g:α→β) (x:α):(f+g) x=f x+g x:=rfl
lemma Ņ (f:β→γ) (g:α→β):f∘g=λ x↦f (g x):=rfl
abbrev ņ [SeminormedAddCommGroup α] (x:α):=norm_nonneg x
lemma Ň [PartialOrder α] {a b:α}:a≤ b→ b≤ a→ a=b:=le_antisymm
lemma ň [Preorder β] {a:β}:a≤ a:=le_rfl
lemma ŉ {a b:α}:a≠b→ b≠a:=Ne.symm
abbrev Ŋ [LinearOrder α] (a b:α):=min_le_left a b
lemma ŋ {p:Prop} [Decidable p] {a b:α} (h:p):(if p then a else b)=a:=if_pos h
lemma Ō {p:Prop} [Decidable p] {a b:α} (h:¬p):(if p then a else b)=b:=if_neg h
abbrev ō [NonAssocSemiring β] (a b c:β):=mul_add a b c
abbrev Ŏ [Ring β] (a b c:β):=mul_sub a b c
abbrev ŏ [MulZeroClass β] (a:β):=mul_zero a
abbrev Ő [MulZeroClass β] (a:β):=zero_mul a
abbrev ő [Semigroup β] (a b c:β):=mul_assoc a b c
abbrev Œ [MulOneClass β] (a:β):=one_mul a
abbrev œ [MulOneClass β] (a:β):=mul_one a
abbrev Ŕ [CommMagma β] (a b:β):=mul_comm a b
abbrev Ŗ [AddZeroClass β] (a:β):=add_zero a
abbrev ŗ [AddZeroClass β] (a:β):=zero_add a
abbrev Ř [AddGroup β] (a:β):=sub_zero a
abbrev ř (s:Set α) [Zero β] (f:α→β) (a:α) [Decidable (a∈s)]:=Set.indicator_apply s f a
abbrev Ś (f:α→β) {a₁ a₂:α}:=congrArg f (a₁:=a₁) (a₂:=a₂)
abbrev ś [Mul α] (a b:α):=smul_eq_mul a b
abbrev Ŝ {a b:ℝ}:=measurableSet_Icc (a:=a) (b:=b)
abbrev ŝ {a b:ℝ}:=measurableSet_Ioc (a:=a) (b:=b)
abbrev Ş {a:ℝ}:=measurableSet_Ioi (a:=a)
abbrev ş {a b:ℝ}:=Real.volume_Ioc (a:=a) (b:=b)
end
variable {P V I K:Type} [υ P] [χ P] [υ V] [υ I] [χ V] [Field K] [Β K]
section
variable {I X:Type} [υ I] [ϑ X] [Ο X]
def Ϟ (w:I→ ℝ) (U:I→ X):ϱ X:=∑ i,ofReal (w i)•Measure.dirac (U i)
omit [Ο X] in
lemma ᾯ (w:I→ ℝ) (U:I→ X) (a:∀ i,0≤ w i) (b:∑ i,w i=1):à (Ϟ w U):=
  ⟨by simp [Ϟ,Measure.finsetSum_apply,←ENNReal.ofReal_sum_of_nonneg (λ i _↦ a i),b]⟩
lemma ᾑ (w:I→ ℝ) (U:I→ X) (a:∀ i,0≤ w i) (f:X→ ℝ):∫ x,f x ∂ Ϟ w U=∑ i,w i*f (U i):=by
  rw [Ϟ,integral_finsetSum_measure]
  · simp_all
  · exact λ i _↦ (integrable_dirac (by simp)).smul_measure ø
lemma ℳ (w:I→ ℝ) (U:I→ X) {p:X→ Prop} (a:∀ i,w i≠0→ p (U i)):∀ᵐ x ∂ Ϟ w U,p x:=by
  rw [Ϟ,ae_finsetSum_measure_iff]; intro i _
  by_cases h:w i=0
  · simp [h]
  · exact Measure.ae_smul_measure (by simpa [ae_dirac_eq,Filter.eventually_pure] using a i h) _
omit [Ο X] in
lemma ῀ {Y:Type} [ϑ Y] (w:I→ ℝ) (U:I→ X) (f:X→ Y) (a:ϕ f):(Ϟ w U).map f=Ϟ w (f∘U):=by
  simp [Ϟ,Measure.map_finset_sum' a.aemeasurable,Measure.map_smul,Measure.map_dirac' a]
def ℇ (w:I→ ℝ) (U:I→ X) (a:∀ i,0≤ w i) (b:∑ i,w i=1):ς X:=⟨Ϟ w U,ᾯ w U a b⟩
end
lemma ῼ (μ:ϱ ℂ) [ť μ] [SFinite μ]:∀ᵐ zw ∂ μ.prod μ,zw.1≠zw.2:=
  (İ (p:=λ zw:ℂ × ℂ↦ zw.1≠zw.2) (Ĭ ĩ Ī).compl).mpr
    (Ĺ λ z↦ (μ.ae_ne z).mono λ _ a↦ a.symm)
abbrev Ψ:=OnePoint ℂ
section
open TopologicalSpace
local instance:ϑ Ψ:=borel Ψ
local instance:Ζ Ψ:=⟨rfl⟩
lemma ἞:MeasurableEmbedding ((↑):ℂ→ Ψ):=OnePoint.isOpenEmbedding_coe.measurableEmbedding
instance Tl:Κ Ψ:=by
  let B:Set (Set Ψ):=(λ U:Set ℂ↦ ŧ '' U) '' countableBasis ℂ ∪ Set.range (λ n:ℕ↦(ŧ '' closedBall (0:ℂ) (n:ℝ))ᶜ)
  have hcount:B.Countable:=(countable_countableBasis ℂ).image _ |>.union (Set.countable_range _)
  refine (isTopologicalBasis_of_isOpen_of_nhds ?_ ?_).secondCountableTopology hcount
  · rintro _ (⟨V,hV,rfl⟩|⟨n,rfl⟩)
    · exact OnePoint.isOpen_image_coe.mpr ((isBasis_countableBasis ℂ).isOpen hV)
    · exact OnePoint.isOpen_compl_image_coe.mpr ⟨Metric.isClosed_closedBall,isCompact_closedBall _ _⟩
  · intro a U ha hU
    induction a using OnePoint.rec with
    | coe a =>
      obtain ⟨V,hV,haV,hVU⟩:=(isBasis_countableBasis ℂ).mem_nhds_iff.mp ((hU.preimage OnePoint.continuous_coe).mem_nhds ha)
      exact ⟨_,Or.inl ⟨V,hV,rfl⟩,⟨a,haV,rfl⟩,by rintro _ ⟨w,hw,rfl⟩; exact hVU hw⟩
    | infty =>
      obtain ⟨R,hR⟩:=((OnePoint.isOpen_iff_of_mem ha).mp hU).2.isBounded.subset_closedBall (0:ℂ)
      obtain ⟨n,Ţ⟩:=exists_nat_gt R
      refine ⟨_,Or.inr ⟨n,rfl⟩,by norm_num,λ z hz↦ ?_⟩
      induction z using OnePoint.rec with
      | infty => exact ha
      | coe z => by_contra hnot; exact hz ⟨z,Metric.closedBall_subset_closedBall Ţ.le (hR hnot),rfl⟩
lemma 𝒧 {α:ℕ→ ς Ψ} {β:ς Ψ} (j:ϖ α ϵ (𝓝 β))
    (b:∀ ε:ℝ,0<ε→∃ R:ℝ,∀ᶠ n in ϵ,(α n:ϱ Ψ) (ŧ '' closedBall (0:ℂ) R)ᶜ≤ ofReal ε)
    (c:∀ z:ℂ,∀ ε:ℝ,0<ε→∃ r:ℝ,0< r∧∀ᶠ n in ϵ,(α n:ϱ Ψ) (ŧ '' ball z r)≤ ofReal ε):
    ť (β:ϱ Ψ):=by
  refine ⟨λ z↦ Ň (ENNReal.le_of_forall_pos_le_add λ ε hε _↦ ?_) zero_le⟩
  have a:∃ U:Set Ψ,IsOpen U∧z∈U∧∀ᶠ n in ϵ,(α n:ϱ Ψ) U≤ ofReal (ε:ℝ):=by
    induction z using OnePoint.rec with
    | infty =>
      obtain ⟨R,d⟩:=b ε (by exact_mod_cast hε)
      exact ⟨_,OnePoint.isOpen_compl_image_coe.mpr ⟨Metric.isClosed_closedBall,isCompact_closedBall _ _⟩,OnePoint.infty_notMem_image_coe,d⟩
    | coe z =>
      obtain ⟨r,g,d⟩:=c z ε (by exact_mod_cast hε)
      exact ⟨_,OnePoint.isOpen_image_coe.mpr Metric.isOpen_ball,⟨z,Metric.mem_ball_self g,rfl⟩,d⟩
  obtain ⟨U,i,f,k⟩:=a
  have e:=(ProbabilityMeasure.le_liminf_measure_open_of_tendsto j i).trans (liminf_le_of_frequently_le k.frequently)
  rw [ENNReal.ofReal_coe_nnreal] at e
  simpa [ŗ] using (measure_mono (Set.singleton_subset_iff.mpr f)).trans e
def ὒ (β:ς Ψ):ϱ ℂ:=Measure.comap ((↑):ℂ→ Ψ) (β:ϱ Ψ)
lemma ℞ (β:ς Ψ) (a:(β:ϱ Ψ) {Ĳ}=0):à (ὒ β):=
  ⟨by rw [ὒ,἞.comap_apply,Set.image_univ]; exact (measure_eq_measure_of_null_sdiff (Set.subset_univ _) (by simpa [←Set.compl_eq_univ_sdiff] using a)).trans measure_univ⟩
lemma ℘ (β:ς Ψ) [ť (β:ϱ Ψ)]:ť (ὒ β):=
  ⟨λ z↦ by rw [ὒ,἞.comap_apply,Set.image_singleton,measure_singleton]⟩
lemma Ὸ (β:ς Ψ) (a:(β:ϱ Ψ) {Ĳ}=0):(ὒ β).map ((↑):ℂ→ Ψ)=(β:ϱ Ψ):=by
  rw [ὒ,἞.map_comap]
  refine Measure.restrict_eq_self_of_ae_mem ?_
  rw [ae_iff]
  change (β:ϱ Ψ) (Set.range ((↑):ℂ→ Ψ))ᶜ=0
  simpa [OnePoint.compl_range_coe] using a
end
abbrev ο (X:Type):=X × X × X × X
abbrev Υ (X:Type):=ο X × ((X × X) × (X × X))
def ἗ (a c:ℂ) (b:ℂ × ℂ):ℝ:=min 1 ‖(c-a)*(b.2-b.1)/((b.1-a)*(c-b.2))‖
def ἖ (d:ℂ) (a:ℂ × ℂ):ℝ:=min 1 ‖(a.1-a.2)/(a.2-d)‖
def ὗ (μ:ϱ ℂ) (a c:ℂ):ℝ:=∫ zw,἗ a c zw ∂ μ.prod μ
def ὥ (ν:ϱ ℂ) (d:ℂ):ℝ:=∫ zw,἖ d zw ∂ ν.prod ν
lemma ℺ (μ ν:ϱ ℂ) [à μ] [à ν] [ť μ] [ť ν]
    (Q:ϱ (ο ℂ)) (R:ϱ (Υ ℂ)) [à Q] [à R]
    (he:R.map Prod.fst=Q) (hind:Q.map (λ q↦(q.1,q.2.2))=μ.prod (Q.map (λ q↦ q.2.2)))
    (Y:R.map (λ r↦(r.1,(r.2.1.1,r.2.2.1)))=Q.prod (μ.prod μ))
    (hm₂:R.map (λ r↦(r.1,(r.2.1.2,r.2.2.2)))=Q.prod (ν.prod ν))
    (J:∀ᵐ q ∂ Q,q.2.2.1∈μ.support) (hbd:∀ᵐ q ∂ Q,q.2.1≠q.2.2.2)
    (B:∀ᵐ r ∂ R,(r.2.1.1-r.1.1)*(r.2.1.2-r.1.2.1)=(r.1.2.2.1-r.1.1)*(r.1.2.2.2-r.1.2.1))
    (O:∀ᵐ r ∂ R,(r.2.2.1-r.1.1)*(r.2.2.2-r.1.2.1)=(r.1.2.2.1-r.1.1)*(r.1.2.2.2-r.1.2.1)):False:=by
  have y (ρ:ϱ ℂ) [ť ρ] [SFinite ρ] (c:ℂ):∀ᵐ b ∂ ρ.prod ρ,b.1≠c∧b.2≠c:=by
    rw [İ]
    · filter_upwards [ρ.ae_ne c] with z B
      filter_upwards [ρ.ae_ne c] with w O
      exact ⟨B,O⟩
    · exact ((Ĭ ĩ ħ).compl).inter ((Ĭ Ī ħ).compl)
  have hNM:∀ᵐ r ∂ R,἗ r.1.1 r.1.2.2.1 (r.2.1.1,r.2.2.1)=἖ r.1.2.2.2 (r.2.1.2,r.2.2.2):=by
    have k:Ρ {p:ο ℂ × (ℂ × ℂ) | p.2.1≠p.1.1∧p.2.2≠p.1.1∧p.2.2≠p.1.2.2.1}:=by measurability
    have o:∀ᵐ p ∂ Q.prod (μ.prod μ),p.2.1≠p.1.1∧p.2.2≠p.1.1∧p.2.2≠p.1.2.2.1:=by
      rw [İ k]
      exact Ĺ λ e↦ by filter_upwards [y μ e.1,y μ e.2.2.1] with b T ų; exact ⟨T.1,T.2,ų.2⟩
    rw [←Y] at o; have i:=(ı (by fun_prop) k).mp o
    rw [←he] at hbd; have N:=(ı measurable_fst.aemeasurable (by measurability)).mp hbd
    filter_upwards [i,N,B,O] with r i N B O
    have hKf (z v:ℂ) (hz1:z≠r.1.1) (hp1:(z-r.1.1)*(v-r.1.2.1)=(r.1.2.2.1-r.1.1)*(r.1.2.2.2-r.1.2.1)):
        v=r.1.2.1+(r.1.2.2.1-r.1.1)*(r.1.2.2.2-r.1.2.1)/(z-r.1.1):=by
      have hsub:=Ŀ hz1; exact eq_add_of_sub_eq' (eq_div_of_mul_eq hsub (by rw [Ŕ]; exact hp1))
    have h1:=hKf _ _ i.1 B
    have h2:=hKf _ _ i.2.1 O
    unfold ἗ ἖
    rw [h1,h2]
    congr 2
    have T:=Ŀ i.1
    have hb:=Ŀ i.2.1
    have ų:=Ŀ i.2.2.symm
    have hd':=Ŀ N.symm
    have hvd:r.1.2.1+(r.1.2.2.1-r.1.1)*(r.1.2.2.2-r.1.2.1)/(r.2.2.1-r.1.1)-r.1.2.2.2=(r.1.2.2.2-r.1.2.1)*(r.1.2.2.1-r.2.2.1)/(r.2.2.1-r.1.1):=by field_simp; ring
    rw [hvd]
    field_simp
    ring
  have hNS:∀ᵐ q ∂ Q,ὗ μ q.1 q.2.2.1=ὥ ν q.2.2.2:=by
    have G {X:Type} [ϑ X] (ρ:ϱ X) [á ρ] (f:X→ ℝ) (C:ϕ f) (hb:∀ x,‖f x‖≤1):Ť f ρ:=
      (Ģ Á).mono' C.aestronglyMeasurable (Ĺ hb)
    have hFW {X:Type} [ϑ X] (ρ:ϱ X) [à ρ] (f:ο ℂ × X→ ℝ) (C:ϕ f) (hb:∀ p,‖f p‖≤1) (s:Set (ο ℂ)) (t:Ρ s):
        (∫ e in s,∫ x,f (e,x) ∂ ρ ∂ Q)=∫ p,(s ×ˢ Set.univ).indicator f p ∂ Q.prod ρ:=by
      rw [integral_prod _ ((G (Q.prod ρ) f C hb).indicator (t.prod MeasurableSet.univ)),←integral_indicator t]
      apply ğ; filter_upwards [] with e; by_cases he:e∈s <;> simp [he]
    have E:ϕ (λ p:ο ℂ × (ℂ × ℂ)↦ ἗ p.1.1 p.1.2.2.1 p.2):=by unfold ἗; fun_prop
    have D:ϕ (λ p:ο ℂ × (ℂ × ℂ)↦ ἖ p.1.2.2.2 p.2):=by unfold ἖; fun_prop
    have hfb (p:ο ℂ × (ℂ × ℂ)):‖἗ p.1.1 p.1.2.2.1 p.2‖≤1:=by unfold ἗; rw [É,Ô (le_min zero_le_one (ņ _))]; exact Ŋ _ _
    have Z (p:ο ℂ × (ℂ × ℂ)):‖἖ p.1.2.2.2 p.2‖≤1:=by unfold ἖; rw [É,Ô (le_min zero_le_one (ņ _))]; exact Ŋ _ _
    apply Integrable.ae_eq_of_forall_setIntegral_eq
    · exact (G (Q.prod (μ.prod μ)) _ E hfb).integral_prod_left
    · exact (G (Q.prod (ν.prod ν)) _ D Z).integral_prod_left
    · intro s t _
      dsimp [ὗ,ὥ]
      rw [hFW (μ.prod μ) _ E hfb s t,hFW (ν.prod ν) _ D Z s t,←Y,←hm₂,
        integral_map_of_stronglyMeasurable (measurable_fst.prodMk (measurable_snd.fst.fst.prodMk measurable_snd.snd.fst)) (E.indicator (t.prod MeasurableSet.univ)).stronglyMeasurable,
        integral_map_of_stronglyMeasurable (measurable_fst.prodMk (measurable_snd.fst.snd.prodMk measurable_snd.snd.snd)) (D.indicator (t.prod MeasurableSet.univ)).stronglyMeasurable]
      apply ğ; filter_upwards [hNM] with r hr; by_cases h:r.1∈s <;> simp [h,hr]
  let τ:ϱ (ℂ × ℂ):=Q.map (λ q↦ q.2.2)
  have:à τ:=Measure.isProbabilityMeasure_map (by fun_prop)
  have hKX:ϕ (λ U:ℂ × ℂ↦ ὗ μ U.1 U.2):=(show ϕ (λ v:(ℂ × ℂ) × (ℂ × ℂ)↦ ἗ v.1.1 v.1.2 v.2) by unfold ἗; fun_prop).stronglyMeasurable.integral_prod_right'.measurable
  have hKx:ϕ (ὥ ν):=(show ϕ (λ v:ℂ × (ℂ × ℂ)↦ ἖ v.1 v.2) by unfold ἖; fun_prop).stronglyMeasurable.integral_prod_right'.measurable
  have hLR (f:ℂ × ℂ→ ℝ) (g:ℂ→ ℝ) (C:ϕ f) (hg:ϕ g):Ρ {v:ℂ × (ℂ × ℂ) | f (v.1,v.2.1)=g v.2.2}:=Ĭ (C.comp (measurable_fst.prodMk measurable_snd.fst)) (hg.comp measurable_snd.snd)
  have i:=hLR (λ U↦ ὗ μ U.1 U.2) (ὥ ν) hKX hKx
  have C:∀ᵐ cd ∂ τ,∀ᵐ a ∂ μ,ὗ μ a cd.1=ὥ ν cd.2:=(Measure.ae_ae_comm i).mp ((İ i).mp (by rw [←hind]; exact (ı (by fun_prop) i).mpr hNS))
  have t:∀ᵐ cd ∂ τ,cd.1∈μ.support:=(ı (by fun_prop) (μ.isClosed_support.measurableSet.preimage ĩ)).mpr J
  obtain ⟨⟨c,d⟩,ų,hcd⟩:=(t.and C).exists
  have hQj:0<ὥ ν d:=by
    have j:∀ᵐ b ∂ ν.prod ν,0<἖ d b:=by filter_upwards [ῼ ν,y ν d] with b u N; exact lt_min zero_lt_one (norm_pos_iff.mpr (div_ne_zero (Ŀ u) (Ŀ N.2)))
    have H b:0≤἖ d b:=by unfold ἖; exact le_min zero_le_one (ņ _)
    have hKr:Ť (἖ d) (ν.prod ν):=(Ģ (1:ℝ)).mono' (show ϕ (἖ d) by unfold ἖; fun_prop).aestronglyMeasurable
      (Ĺ λ b↦ by rw [É,Ô (H b)]; exact Ŋ _ _)
    apply lt_of_le_of_ne (Ġ H); intro heq
    have B:἖ d=ᵐ[ν.prod ν] 0:=(integral_eq_zero_iff_of_nonneg H hKr).mp heq.symm
    have hff:∀ᵐ b ∂ ν.prod ν,False:=(j.and B).mono λ b h↦ by simpa [h.2] using h.1.ne'
    simpa using ae_iff.mp hff
  have hNn:ϖ (λ a↦ ὗ μ a c) (𝓝 c) (𝓝 0):=by
    simpa [ὗ] using tendsto_integral_filter_of_dominated_convergence (μ:=μ.prod μ) (l:=𝓝 c) (F:=λ a b↦ ἗ a c b) (f:=λ _↦(0:ℝ)) (λ _↦(1:ℝ))
      (Ĺ λ a↦ (show ϕ (἗ a c) by unfold ἗; fun_prop).aestronglyMeasurable)
      (Ĺ λ a↦ Ĺ λ b↦ by unfold ἗; rw [É,Ô (le_min zero_le_one (ņ _))]; exact Ŋ _ _)
      (Ģ Á)
      ((y μ c).mono λ b u↦ by
        have N:(b.1-c)*(c-b.2)≠0:=mul_ne_zero (Ŀ u.1) (Ŀ u.2.symm)
        have hct:ContinuousAt (λ a:ℂ↦ ἗ a c b) c:=by unfold ἗; fun_prop
        simpa [἗] using hct.tendsto)
  have j:=(Measure.mem_support_iff_forall c).mp ų _ (hNn.eventually (ļ hQj))
  have h0:∀ᵐ a ∂ μ,¬ὗ μ a c< ὥ ν d:=hcd.mono λ a T↦ by rw [T]; exact lt_irrefl _
  exact (ne_of_gt j) (by simpa [ae_iff] using h0)
section
variable {I V X:Type} [υ I] [υ V]
def ἣ (w:I→ ℝ) (p:I→ V→ ℝ) (r:I × V):ℝ:=w r.1*p r.1 r.2
def Ἱ (w:I→ ℝ) (p:I→ V→ ℝ) (r:I × V × V × V):ℝ:=w r.1*p r.1 r.2.1*p r.1 r.2.2.1*p r.1 r.2.2.2
lemma ῲ (w:I→ ℝ) (p:I→ V→ ℝ) (a:∑ i,w i=1) (b:∀ i,∑ x,p i x=1):∑ r,ἣ w p r=1:=by simp [ἣ,đ,←ā,b,a]
lemma ℾ (w:I→ ℝ) (p:I→ V→ ℝ) (a:∑ i,w i=1) (b:∀ i,∑ x,p i x=1):∑ r,Ἱ w p r=1:=by simp [Ἱ,đ,←ā,b,a]
def ὇ (s:I→ V) (b a:V→ X) (r:I × V):ο X:=(b (s r.1),a (s r.1),b r.2,a r.2)
def ή (s:I→ V) (b a:V→ X) (r:I × V × V × V):Υ X:=(὇ s b a (r.1,r.2.1),((b r.2.2.1,a r.2.2.1),(b r.2.2.2,a r.2.2.2)))
lemma ᾃ (p:V→ ℝ) (f:V→ ℝ) (H:ℝ) (b:∀ x,0≤ p x) (a:∑ x,p x=1) (c:∀ x,|f x|≤ H):|∑ x,p x*f x|≤ H:=calc
  _≤∑ x,|p x*f x|:=Ć _ _
  _=∑ x,p x*|f x|:=by simp [Ô (b _)]
  _≤∑ x,p x*H:=Ē λ x _↦ Ã (c x) (b x)
  _=H:=by rw [←Ă,a,Œ]
lemma 𝒳 (w:I→ ℝ) (p:I→ V→ ℝ) (F:I→ V→ ℝ) (g h:V→ ℝ) (a b C f e:ℝ)
    (d:∀ i,0≤ w i) (k:∀ i x,0≤ p i x) (c:∀ i,∑ x,p i x=1) (q:0≤ C) (o:∀ i x,|F i x|≤ C) (l:∀ x,|h x|≤ e) (s:|a|≤ f):
    |(∑ r,Ἱ w p r*(F r.1 r.2.1*g r.2.2.1*h r.2.2.2))-(∑ r,ἣ w p r*F r.1 r.2)*a*b|≤
      C*(e*(∑ i,w i*|(∑ z,p i z*g z)-a|)+f*(∑ i,w i*|(∑ z,p i z*h z)-b|)):=by
  let M i:=∑ y,p i y*F i y
  let G i:=∑ z,p i z*g z
  let H i:=∑ z,p i z*h z
  have j:(∑ r,Ἱ w p r*(F r.1 r.2.1*g r.2.2.1*h r.2.2.2))=∑ i,w i*M i*G i*H i:=by
    simp [Ἱ,đ]
    refine ē rfl λ i _↦ ?_
    calc _=∑ y,∑ z,∑ t,(w i*p i y*F i y)*(p i z*g z)*(p i t*h t):=ē rfl λ y _↦ ē rfl λ z _↦ ē rfl λ t _↦ by ring
      _=(∑ y,w i*(p i y*F i y))*(∑ z,p i z*g z)*(∑ t,p i t*h t):=by simp only [←ā,←Ă]; simp only [ő]; rw [←ā]; ring
      _=_:=by rw [←ā]
  rw [j,show (∑ r,ἣ w p r*F r.1 r.2)=∑ i,w i*M i by simp [ἣ,đ,M,ā,ő]]
  simp [Ă,←sum_sub_distrib]
  calc _≤∑ i,|w i*M i*G i*H i-w i*M i*a*b|:=Ć _ _
    _=∑ i,w i*|M i| * |G i*H i-a*b|:=ē rfl λ i _↦ by rw [show w i*M i*G i*H i-w i*M i*a*b=w i*M i*(G i*H i-a*b) by ring,Ó,Ó,Ô (d i)]
    _≤∑ i,w i*C*(e*|G i-a|+f*|H i-b|):=Ē λ i _↦ mul_le_mul (Ã (ᾃ _ _ _ (k i) (c i) (o i)) (d i))
        (by have u:=ᾃ _ _ _ (k i) (c i) l
            calc |G i*H i-a*b|=|(G i-a)*H i+a*(H i-b)|:=by congr 1; ring
              _≤|(G i-a)*H i|+|a*(H i-b)|:=abs_add_le _ _
              _≤ _:=by rw [Ó,Ó]; nlinarith [È (G i-a),È (H i-b)])
        (È _) (Å (d i) q)
    _=_:=by simp [ā,←ÿ,G,H]; exact ē rfl λ _ _↦ by ring
end
section
lemma 𝒢 (z:K) (a:z≠0):(∑ v:ℓ K,(v.mult:ℝ)*log (v z))+∑ᶠ v:Α K,log (v z)=0:=by
  have b (v:ℓ K):0< v z:=InfinitePlace.pos_iff.mpr a
  have c (v:Α K):0< v z:=FinitePlace.pos_iff.mpr a
  have h:=Ś log (NumberField.prod_abs_eq_one a)
  rw [ç (prod_ne_zero_iff.mpr λ v _↦ pow_ne_zero _ (b v).ne') (finprod_ne_zero λ v↦ (c v).ne'),
    Real.log_prod (λ v _↦ pow_ne_zero _ (b v).ne'),Real.log_finprod c,Real.log_one] at h
  simpa [Real.log_pow] using h
def ϟ (v:ℓ K):ℝ:=(v.mult:ℝ)/Ũ K
lemma ᾕ:∑ v:ℓ K,ϟ v=1:=by
  classical unfold ϟ; rw [←ă,←Nat.cast_sum,InfinitePlace.sum_mult_eq,div_self]; exact_mod_cast (Module.finrank_pos (R:=ℚ) (M:=K)).ne'
lemma ῞ (v:ℓ K):0≤ϟ v:=by unfold ϟ; positivity
lemma 𝒯 {ι:Type} [Finite ι] (z:ι→ K) (a:∀ i,z i≠0):{v:Α K | ∃ i,v (z i)≠1}.Finite:=by
  rw [show {v:Α K | ∃ i,v (z i)≠1}=⋃ i,Function.mulSupport (λ v:Α K↦ v (z i)) by ext v; simp]
  exact Set.finite_iUnion λ i↦ FinitePlace.hasFiniteMulSupport (a i)
omit [Β K] in
lemma ῌ (v:AbsoluteValue K ℝ) (a b:K) (d:a≠0) (c:b≠0):-log (v a)+ -log (v b)=-log (v (a*b)):=by
  rw [map_mul,ç (v.pos d).ne' (v.pos c).ne']
  ring
lemma ⅆ {F:Type} [Field F] (a b c d z w t:F) (ų:c≠a) (g:z≠a) (f:(c-a)*(d-b)=t) (e:(z-a)*(w-b)=t):
    w-d=t*(c-z)/((z-a)*(c-a)):=by grind
lemma ⅀ (v:Α K) {x y z:K}
    (_hxy:x≠ y) (_hyz:y≠ z) (a:x≠ z) :
    min (-log (v (x-y))) (-log (v (y-z))) ≤ -log (v (x-z)):=by
  have h:=v.add_le (x-y) (y-z)
  rw [sub_add_sub_cancel] at h
  have b:0< v (x-z):=FinitePlace.pos_iff.mpr (Ŀ a)
  have c:=ä b h
  by_cases ų:v (x-y)≤ v (y-z)
  · grind
  · grind
lemma 𝓆 (z:K) (a:z≠0) :
    (∑ v:ℓ K,ϟ v*(-log (v z))) +
      (Ũ K:ℝ)⁻¹*∑ᶠ v:Α K,-log (v z)=0:=by
  have b:=𝒢 z a
  simp only [ϟ,Ì]
  rw [finsum_neg_distrib]
  have c:(∑ v:ℓ K,(v.mult:ℝ)*(Ũ K:ℝ)⁻¹*(-log (v z))) =
      -(Ũ K:ℝ)⁻¹*∑ v:ℓ K,(v.mult:ℝ)* log (v z):=by
    rw [ā]
    apply ē rfl
    intro v _
    ring
  rw [c]
  linear_combination -(Ũ K:ℝ)⁻¹* b
end
structure Γ (P:Type) where
  v:P→ P→ ℝ
  symm:∀ x y,v x y=v y x
  ὾:∀ x y z,x≠y→ y≠z→ x≠z→ min (v x y) (v y z)≤ v x z
namespace Γ
variable (d:Γ P)
def ύ (r:ℝ) (x y:P):Prop:=x=y∨r≤ d.v x y
instance (r:ℝ) (x y:P):Decidable (d.ύ r x y):=Classical.propDecidable _
omit [υ P] [χ P] in
lemma ᾔ (r:ℝ) (x:P):d.ύ r x x:=Or.inl rfl
omit [υ P] [χ P] in
lemma Ῥ {r:ℝ} {x y:P} (h:d.ύ r x y):d.ύ r y x:=h.elim (λ h↦ Or.inl h.symm) (λ h↦ Or.inr (by simpa [d.symm y x] using h))
def ŵ (r:ℝ) (x:P):σ P:=univ.filter (d.ύ r x)
omit [χ P] in
@[simp] lemma ϫ (r:ℝ) (x y:P):y∈d.ŵ r x↔d.ύ r x y:=by simp [ŵ]
omit [χ P] in
@[simp] lemma ὂ (r:ℝ) (x:P):x∈d.ŵ r x:=by simp [ᾔ]
lemma ᾋ {r:ℝ} {x y:P} (h:d.ύ r x y):d.ŵ r x=d.ŵ r y:=by
  have g {a b c:P} (f:d.ύ r a b) (e:d.ύ r b c):d.ύ r a c:=by
    by_cases ţ:a=b
    · subst b
      exact e
    by_cases Ū:b=c
    · subst c
      exact f
    by_cases j:a=c
    · exact Or.inl j
    exact Or.inr ((le_min (f.resolve_left ţ) (e.resolve_left Ū)).trans (d.὾ a b c ţ Ū j))
  ext z
  simp [ϫ]
  exact ⟨λ i↦ g (d.Ῥ h) i,λ i↦ g h i⟩
omit [χ P] in
lemma Ὦ {r t:ℝ} (a:t≤ r) (x:P):d.ŵ r x⊆d.ŵ t x:=λ z b↦ (d.ϫ t x z).mpr (((d.ϫ r x z).mp b).imp_right (a.trans ·))
def Χ (r:ℝ):σ (σ P):=univ.image (d.ŵ r)
@[simp] lemma ὄ (r:ℝ) (C:σ P):C∈d.Χ r↔∃ x,d.ŵ r x=C:=by simp [Χ]
lemma Ὂ (r:ℝ) (x:P):d.ŵ r x∈d.Χ r:=by simp
lemma Ἠ {r:ℝ} {C:σ P} (b:C∈d.Χ r) {x:P} (a:x∈C):C=d.ŵ r x:=by obtain ⟨z,rfl⟩:=(d.ὄ r C).mp b; exact d.ᾋ ((d.ϫ r z x).mp a)
def ſ (r:ℝ):σ (σ P):=(d.Χ r).filter (λ C↦ card P< 2*#C)
@[simp] lemma Ἓ (r:ℝ) (C:σ P):C∈d.ſ r↔C∈d.Χ r∧card P< 2*#C:=by simp [ſ]
lemma ᾝ {r:ℝ} {C D:σ P} (b:C∈d.ſ r) (a:D∈d.ſ r):C=D:=by
  rw [d.Ἓ] at b a
  by_contra hne
  have f:Disjoint C D:=disjoint_left.mpr λ x e c↦ hne ((d.Ἠ b.1 e).trans (d.Ἠ a.1 c).symm)
  have ų:=č (C∪D)
  rw [card_union_of_disjoint f] at ų
  omega
def Ἒ (r:ℝ):σ P:=(d.ſ r).biUnion id
lemma ὐ {r:ℝ} {C:σ P} (b:C∈d.ſ r):d.Ἒ r=C:=by
  have c:d.ſ r={C}:=ext λ D↦ by simp only [mem_singleton]; exact ⟨λ a↦ d.ᾝ a b,λ a↦ a ▸ b⟩
  simp [Ἒ,c]
def Ὣ (r:ℝ):Multiset (σ P):=((d.Χ r).filter (λ C↦ ¬card P< 2*#C)).val+((d.ſ r).val.map (λ C↦ Cᶜ))
def ἀ (f:ŕ P) (r:ℝ):ℝ:=((d.Ὣ r).map f).sum
def ἁ (r:ℝ) (x y:P):ℝ:=d.ἀ (λ C↦ if x∈C∧y∈C then 1 else 0) r
def Ἰ (r:ℝ):ℝ:=if (d.ſ r).Nonempty then 1 else 0
def Τ (r:ℝ) (x:P):ℝ:=if (d.ſ r).Nonempty∧x∉d.Ἒ r then 1 else 0
lemma Ώ (f:ŕ P) (r:ℝ):d.ἀ f r=(∑ C∈d.Χ r,f C)+∑ C∈d.ſ r,(f Cᶜ-f C):=by
  classical
  simp only [ἀ,Ὣ,Multiset.map_add,Multiset.sum_add,Multiset.map_map,Finset.sum,Ņ]
  change (∑ C∈(d.Χ r).filter (λ C↦ ¬card P< 2*#C),f C)+(∑ C∈d.ſ r,f Cᶜ)=(∑ C∈d.Χ r,f C)+∑ C∈d.ſ r,(f Cᶜ-f C)
  rw [Ā]
  have a:=sum_filter_add_sum_filter_not (d.Χ r) (λ C↦ card P< 2*#C) f
  change (∑ C∈d.ſ r,f C)+_=_ at a
  linarith
lemma ὧ (r:ℝ) (x y:P):d.ἁ r x y=(if d.ύ r x y then 1 else 0)-d.Ἰ r+d.Τ r x+d.Τ r y:=by
  unfold ἁ
  rw [d.Ώ]
  have e:(∑ C∈d.Χ r,(if x∈C∧y∈C then Á else 0))=if d.ύ r x y then 1 else 0:=by
    rw [ē rfl λ C h↦ show (if x∈C∧y∈C then (1:ℝ) else 0)=if C=d.ŵ r x then (if d.ύ r x y then 1 else 0) else 0 by
      by_cases a:x∈C; rw [d.Ἠ h a]; simp [d.ᾔ]; have c:C≠d.ŵ r x:=λ b↦ a (by simpa [b] using d.ὂ r x); simp [a,c]]
    simp [d.Ὂ r x]
  rw [e]
  unfold Ἰ Τ
  by_cases g:(d.ſ r).Nonempty
  · obtain ⟨G,Ű⟩:=g
    have b:d.ſ r={G}:=ext λ C↦ by simp only [mem_singleton]; exact ⟨λ ų↦ d.ᾝ ų Ű,λ ų↦ ų ▸ Ű⟩
    rw [d.ὐ Ű]
    have hg':(d.ſ r).Nonempty:=⟨G,Ű⟩
    simp only [b,sum_singleton,mem_compl]
    by_cases a:x∈G <;> by_cases f:y∈G <;> simp [a,f]
    ring
  · simp_all
def ϐ:ℝ:=∑ x,∑ y,|d.v x y|
omit [χ P] in
lemma ὰ:0≤ d.ϐ:=by unfold ϐ; positivity
omit [χ P] in
lemma ώ (x y:P):|d.v x y|≤ d.ϐ:=
  (single_le_sum (λ z _↦ È (d.v x z)) (mem_univ y)).trans (single_le_sum (λ z _↦ Ą λ w _↦ È (d.v z w)) (mem_univ x))
omit [χ P] in
lemma Ἷ {r:ℝ} (a:r≤ -d.ϐ) (x:P):d.ŵ r x=ĳ:=by ext y; simp [ϫ,mem_univ,iff_true]; exact Or.inr (a.trans (abs_le.mp (d.ώ x y)).1)
omit [χ P] in
lemma ὲ {r:ℝ} (a:d.ϐ< r) (x:P):d.ŵ r x={x}:=by
  ext y
  simp [ϫ,ύ,mem_singleton]
  simp [not_le.mpr ((abs_le.mp (d.ώ x y)).2.trans_lt a),eq_comm]
lemma ᾈ (Ţ:2≤ card P) {r:ℝ} (b:(d.ſ r).Nonempty):r≤ d.ϐ:=by
  by_contra! h
  obtain ⟨C,a⟩:=b
  obtain ⟨a,ų⟩:=(d.Ἓ r C).mp a
  obtain ⟨x,rfl⟩:=(d.ὄ r C).mp a
  rw [d.ὲ h x,card_singleton] at ų
  omega
def M:ℝ:=sSup {r:ℝ | (d.ſ r).Nonempty}
lemma ᾅ (Ţ:2≤ card P) (r:ℝ):(d.ſ r).Nonempty↔r≤ d.M:=by
  have b (t:ℝ):(d.ſ t).Nonempty↔∃ x:P,∃ C:σ P,card P< 2*#C∧∀ y∈C,d.ύ t x y:=
    ⟨λ ⟨C,a⟩↦ by obtain ⟨a,ų⟩:=(d.Ἓ t C).mp a; obtain ⟨x,rfl⟩:=(d.ὄ t C).mp a; exact ⟨x,d.ŵ t x,ų,λ y c↦(d.ϫ t x y).mp c⟩,
     λ ⟨x,C,ų,a⟩↦ ⟨d.ŵ t x,(d.Ἓ t _).mpr ⟨d.Ὂ t x,by have:=Ċ (λ y c↦(d.ϫ t x y).mpr (a y c)); omega⟩⟩⟩
  have i:IsClosed {t:ℝ | (d.ſ t).Nonempty}:=by
    simp_rw [b,ofPred_exists]
    refine isClosed_iUnion_of_finite λ x↦ isClosed_iUnion_of_finite λ C↦ ?_
    simp [ofPred_and]; refine IsClosed.inter (by grind) ?_
    simp_rw [ofPred_forall]
    refine isClosed_iInter λ y↦ isClosed_iInter λ _↦ ?_
    by_cases e:x=y
    · simp [ύ,e]
    · simp [ύ,e,false_or]
      exact isClosed_le continuous_id continuous_const
  have h:Set.Nonempty {t:ℝ | (d.ſ t).Nonempty}:=⟨-d.ϐ,by obtain ⟨x⟩:=ď (by omega:0< card P); exact ⟨ĳ,(d.Ἓ _ _).mpr ⟨(d.ὄ _ _).mpr ⟨x,d.Ἷ ň x⟩,by simp; omega⟩⟩⟩
  have f:BddAbove {t:ℝ | (d.ſ t).Nonempty}:=⟨d.ϐ,λ _ ž↦ d.ᾈ Ţ ž⟩
  exact ⟨λ g↦ le_csSup f g,λ g↦ (b r).mpr (by obtain ⟨x,C,ų,a⟩:=(b d.M).mp (i.csSup_mem h f); exact ⟨x,C,ų,λ y c↦(a y c).imp_right (g.trans ·)⟩)⟩
lemma Ά (Ţ:2≤ card P):-d.ϐ≤ d.M∧d.M≤ d.ϐ:=
  ⟨(d.ᾅ Ţ _).mp (by obtain ⟨x⟩:=ď (by omega:0< card P); exact ⟨ĳ,(d.Ἓ _ _).mpr ⟨(d.ὄ _ _).mpr ⟨x,d.Ἷ ň x⟩,by simp; omega⟩⟩),d.ᾈ Ţ ((d.ᾅ Ţ _).mpr ň)⟩
omit [χ P] in
lemma ᾆ (x:P):ϕ (λ r:ℝ↦ d.ŵ r x):=measurable_finset_iff.mpr λ y↦ by simp [ϫ,ύ]; exact measurable_const.or (measurableSet_setOfPred.mp (measurableSet_le Ĩ ħ))
lemma Ὲ:ϕ d.Χ:=(ī (λ f:P→ σ P↦ univ.image f)).comp (measurable_pi_iff.mpr d.ᾆ)
lemma ὶ:ϕ d.ſ:=(ī (λ s:σ (σ P)↦ s.filter (λ C:σ P↦ card P< 2*#C))).comp d.Ὲ
lemma Ὅ (r:ℝ) (x:P):0≤ d.Τ r x∧d.Τ r x≤ 1:=by unfold Τ; grind
lemma ὢ (r:ℝ) (x y:P):0≤ d.ἁ r x y∧d.ἁ r x y≤ 2:=by
  refine ⟨Multiset.sum_nonneg λ t ž↦ by obtain ⟨C,_,rfl⟩:=Multiset.mem_map.mp ž; split_ifs <;> norm_num,?_⟩
  rw [ὧ]
  have:=(d.Ὅ r x).2
  have:=(d.Ὅ r y).2
  by_cases a:(d.ſ r).Nonempty
  · simp [Ἰ,a]; split_ifs <;> linarith
  · simp [Ἰ,Τ,a]; split_ifs <;> linarith
def Ů (x:P):ℝ:=∫ r:ℝ,d.Τ r x
def ϧ (x y:P) (_:x≠y):ℝ:=∫ r:ℝ,d.ἁ r x y
lemma ὼ {f:ℝ→ ℝ} {a b C:ℝ} (g:ϕ f) (i:∀ r,‖f r‖≤ C) (c:∀ r∉Set.Icc a b,f r=0):Ť f:=by
  have h:IntegrableOn f (Set.Icc a b):=IntegrableOn.of_bound measure_Icc_lt_top g.aestronglyMeasurable C (Ĺ i)
  simpa [Set.indicator_eq_self.mpr λ r e↦ by by_contra Ţ; exact e (c r Ţ)] using h.integrable_indicator Ŝ
lemma Ὁ (Ţ:2≤ card P) (x:P):∀ r∉Set.Icc (-d.ϐ) d.ϐ,d.Τ r x=0:=λ r e↦ by
  by_cases a:r≤ -d.ϐ
  · have b:ĳ∈d.ſ r:=(d.Ἓ r _).mpr ⟨(d.ὄ r _).mpr ⟨x,d.Ἷ a x⟩,by simp; omega⟩
    simp [Τ,d.ὐ b]
  · simp [Τ,show ¬(d.ſ r).Nonempty from λ b↦ not_le.mpr (Í λ c↦ e ⟨le_of_not_ge a,c⟩) (d.ᾈ Ţ b)]
lemma ᾬ (Ţ:2≤ card P) (x y:P) (f:x≠y):∀ r∉Set.Icc (-d.ϐ) d.ϐ,d.ἁ r x y=0:=λ r b↦ by
  by_cases a:r≤ -d.ϐ
  · have hxy':d.ύ r x y:=Or.inr (a.trans (abs_le.mp (d.ώ x y)).1)
    have g:(d.ſ r).Nonempty:=⟨ĳ,(d.Ἓ r _).mpr ⟨(d.ὄ r _).mpr ⟨x,d.Ἷ a x⟩,by simp; omega⟩⟩
    simp [ὧ,Ἰ,g,hxy',d.Ὁ Ţ x r b,d.Ὁ Ţ y r b]
  · have c:d.ϐ< r:=Í λ h↦ b ⟨le_of_not_ge a,h⟩
    have e:¬(d.ſ r).Nonempty:=λ e↦ not_le.mpr c (d.ᾈ Ţ e)
    have i:¬d.ύ r x y:=by simp only [ύ,f,false_or]; exact not_le.mpr ((abs_le.mp (d.ώ x y)).2.trans_lt c)
    simp [ὧ,Ἰ,e,i,d.Ὁ Ţ x r b,d.Ὁ Ţ y r b]
lemma Ὃ (Ţ:2≤ card P) (x:P):Ť (λ r↦ d.Τ r x):=
  ὼ ((ī (λ st:σ (σ P) × σ P↦ if st.1.Nonempty∧x∉st.2 then Á else 0)).comp (d.ὶ.prodMk ((ī (λ s:σ (σ P)↦ s.biUnion id)).comp d.ὶ)))
    (C:=1) (λ r↦ by rw [É,Ô (d.Ὅ r x).1]; exact (d.Ὅ r x).2) (d.Ὁ Ţ x)
lemma ᾏ (Ţ:2≤ card P) (x y:P) (b:x≠y):Ť (λ r↦ d.ἁ r x y):=by
  have e:ϕ (λ r:ℝ↦ if d.ύ r x y then Á else 0):=
    Measurable.ite (measurableSet_setOfPred.mpr (measurable_const.or (measurableSet_setOfPred.mp (measurableSet_le Ĩ ħ)))) ħ ħ
  have a z:ϕ (λ r↦ d.Τ r z):=(ī (λ st:σ (σ P) × σ P↦ if st.1.Nonempty∧z∉st.2 then Á else 0)).comp (d.ὶ.prodMk ((ī (λ s:σ (σ P)↦ s.biUnion id)).comp d.ὶ))
  have c:ϕ d.Ἰ:=(ī (λ s:σ (σ P)↦ if s.Nonempty then Á else 0)).comp d.ὶ
  have ž:ϕ (λ r↦(if d.ύ r x y then Á else 0)-d.Ἰ r+d.Τ r x+d.Τ r y):=((e.sub c).add (a x)).add (a y)
  exact ὼ (by simpa [ὧ] using ž) (C:=2) (λ r↦ by rw [É,Ô (d.ὢ r x y).1]; exact (d.ὢ r x y).2) (d.ᾬ Ţ x y b)
lemma ὴ (Ţ:2≤ card P) (x y:P) (b:x≠y):d.v x y=d.M+d.ϧ x y b-d.Ů x-d.Ů y:=by
  let I:=Set.Icc (-d.ϐ) d.ϐ
  have e (a:ℝ):IntegrableOn (λ r:ℝ↦ if r≤ a then Á else 0) I:=
    IntegrableOn.of_bound measure_Icc_lt_top (measurable_const.ite (measurableSet_le Ĩ ħ) ħ).aestronglyMeasurable 1 (Ĺ λ r↦ by split_ifs <;> norm_num)
  have g {a:ℝ} (h:a∈I):(∫ r:ℝ in I,if r≤ a then Á else 0)=a+d.ϐ:=by
    rw [integral_Icc_eq_integral_Ioc,←þ (by linarith [d.ὰ]:-d.ϐ≤ d.ϐ)]
    change (∫ r:ℝ in (-d.ϐ)..d.ϐ,{r:ℝ | r≤ a}.indicator (λ _↦(1:ℝ)) r)=a+d.ϐ
    rw [intervalIntegral.integral_indicator h,intervalIntegral.integral_const]
    simp
  have c:=e (d.v x y)
  have f:=e d.M
  have j:IntegrableOn (λ r:ℝ↦(if r≤ d.v x y then Á else 0)-(if r≤ d.M then 1 else 0)) I:=c.sub f
  have i:=(d.Ὃ Ţ x).integrableOn (s:=I)
  have l:=(d.Ὃ Ţ y).integrableOn (s:=I)
  have h:IntegrableOn (λ r:ℝ↦(if r≤ d.v x y then Á else 0)-(if r≤ d.M then 1 else 0)+d.Τ r x) I:=j.add i
  have k:(∫ r in I,d.ἁ r x y)=(∫ r in I,if r≤ d.v x y then Á else 0)-(∫ r in I,if r≤ d.M then Á else 0)+(∫ r in I,d.Τ r x)+(∫ r in I,d.Τ r y):=calc
    _=∫ r in I,((if r≤ d.v x y then (1:ℝ) else 0)-(if r≤ d.M then 1 else 0)+d.Τ r x+d.Τ r y):=setIntegral_congr_fun Ŝ λ r _↦ by simp [ὧ,ύ,b,Ἰ,d.ᾅ Ţ]
    _=_:=by rw [Ĝ h l,Ĝ j i,ĝ c f]
  rw [Ĥ (d.ᾬ Ţ x y b),Ĥ (d.Ὁ Ţ x),Ĥ (d.Ὁ Ţ y),g (abs_le.mp (d.ώ x y)),g (d.Ά Ţ)] at k
  change d.ϧ x y b=_+d.Ů x+d.Ů y at k
  linarith
lemma Ἂ (x:P):0≤ d.Ů x:=Ġ λ r↦(d.Ὅ r x).1
lemma ΐ (x y:P) (a:x≠y):0≤ d.ϧ x y a:=Ġ λ r↦(d.ὢ r x y).1
lemma ᾊ {f:ℝ→ ℝ} {R C:ℝ} (g:0≤ R) (c:Ť f) (e:∀ r,f r≤ C) (b:∀ r∉Set.Icc (-R) R,f r=0):(∫ r,f r)≤ 2*R*C:=by
  rw [←Ĥ b]
  have a:=Ğ (c.integrableOn (s:=Set.Icc (-R) R)) (integrableOn_const (s:=Set.Icc (-R) R) (μ:=volume) (C:=C) measure_Icc_lt_top.ne) e
  rw [setIntegral_const] at a; simp [Measure.real,volume_Icc,ö (by linarith:0≤ R+R)] at a; linarith
lemma ΅ (Ţ:2≤ card P) (b:∀ x y,d.v x y=0):d.M=0∧(∀ x,d.Ů x=0)∧(∀ x y (a:x≠y),d.ϧ x y a=0):=by
  have c:d.ϐ=0:=by simp [ϐ,b]
  refine ⟨by have:=d.Ά Ţ; rw [c] at this; linarith [this.1,this.2],
    λ x↦ by have:=ᾊ d.ὰ (d.Ὃ Ţ x) (λ r↦(d.Ὅ r x).2) (d.Ὁ Ţ x); rw [c] at this; change d.Ů x≤ _ at this; linarith [d.Ἂ x],
    λ x y a↦ by have:=ᾊ d.ὰ (d.ᾏ Ţ x y a) (λ r↦(d.ὢ r x y).2) (d.ᾬ Ţ x y a); rw [c] at this; change d.ϧ x y a≤ _ at this; linarith [d.ΐ x y a]⟩
section
variable {Ω:Type} [ϑ Ω] (D:Ω→ Γ P) (hD:∀ x y,ϕ (λ ω↦(D ω).v x y)) (R:Ω→ ℝ) (hR:ϕ R)
include hD hR
lemma ῟:ϕ (λ ω↦(D ω).Χ (R ω)):=
  (ī (λ f:P→ σ P↦ univ.image f)).comp (measurable_pi_iff.mpr λ x↦ measurable_finset_iff.mpr λ y↦ by simp [ϫ,ύ]; exact measurable_const.or (measurableSet_setOfPred.mp (measurableSet_le hR (hD x y))))
lemma ΰ:ϕ (λ ω↦(D ω).ſ (R ω)):=
  (ī (λ s:σ (σ P)↦ s.filter (λ C:σ P↦ card P< 2*#C))).comp (῟ D hD R hR)
omit hR
variable {μ:ϱ Ω} (hi:∀ x y,Ť (λ ω↦(D ω).v x y) μ)
include hi
omit [χ P] hD in
lemma ᾲ:Ť (λ ω↦(D ω).ϐ) μ:=Ę _ λ x _↦ Ę _ λ y _↦(hi x y).abs
lemma ὘ (Ţ:2≤ card P) (x:P):Ť (λ ω↦(D ω).Ů x) μ:=by
  have a:=ΰ (P:=P) (Ω:=Ω × ℝ) (λ p:Ω × ℝ↦ D p.1) (λ x y↦(hD x y).comp ĩ) Prod.snd Ī
  have c:ϕ (λ p:Ω × ℝ↦(D p.1).Τ p.2 x):=(ī (λ st:σ (σ P) × σ P↦ if st.1.Nonempty∧x∉st.2 then Á else 0)).comp (a.prodMk ((ī (λ s:σ (σ P)↦ s.biUnion id)).comp a))
  have hm':ϕ (λ ω↦(D ω).Ů x):=by simpa [Ů] using c.stronglyMeasurable.integral_prod_right.measurable
  refine ((ᾲ D hi).const_mul 2).mono' hm'.aestronglyMeasurable (Ĺ λ ω↦ ?_)
  rw [É,Ô ((D ω).Ἂ x)]
  have b:=ᾊ (D ω).ὰ ((D ω).Ὃ Ţ x) (λ r↦((D ω).Ὅ r x).2) ((D ω).Ὁ Ţ x)
  change (D ω).Ů x≤ _ at b
  simpa [œ] using b
lemma ℧ (Ţ:2≤ card P) (x y:P) (a:x≠y):Ť (λ ω↦(D ω).ϧ x y a) μ:=by
  have b:=ΰ (P:=P) (Ω:=Ω × ℝ) (λ p:Ω × ℝ↦ D p.1) (λ x y↦(hD x y).comp ĩ) Prod.snd Ī
  have c z:ϕ (λ p:Ω × ℝ↦(D p.1).Τ p.2 z):=(ī (λ st:σ (σ P) × σ P↦ if st.1.Nonempty∧z∉st.2 then Á else 0)).comp (b.prodMk ((ī (λ s:σ (σ P)↦ s.biUnion id)).comp b))
  have e:ϕ (λ p:Ω × ℝ↦ if (D p.1).ύ p.2 x y then Á else 0):=
    Measurable.ite (measurableSet_setOfPred.mpr (measurable_const.or (measurableSet_setOfPred.mp (measurableSet_le Ī ((hD x y).comp ĩ))))) ħ ħ
  have g:ϕ (λ p:Ω × ℝ↦(if (D p.1).ύ p.2 x y then Á else 0)-(D p.1).Ἰ p.2+(D p.1).Τ p.2 x+(D p.1).Τ p.2 y):=
    ((e.sub ((ī (λ s:σ (σ P)↦ if s.Nonempty then Á else 0)).comp b)).add (c x)).add (c y)
  have f:ϕ (λ p:Ω × ℝ↦(D p.1).ἁ p.2 x y):=by simpa [ὧ] using g
  have hm':ϕ (λ ω↦(D ω).ϧ x y a):=by simpa [ϧ] using f.stronglyMeasurable.integral_prod_right.measurable
  refine ((ᾲ D hi).const_mul 4).mono' hm'.aestronglyMeasurable (Ĺ λ ω↦ ?_)
  rw [É,Ô ((D ω).ΐ x y a)]
  have:=ᾊ (D ω).ὰ ((D ω).ᾏ Ţ x y a) (λ r↦((D ω).ὢ r x y).2) ((D ω).ᾬ Ţ x y a)
  change (D ω).ϧ x y a≤ _ at this
  linarith
lemma 𝒲 (Ţ:2≤ card P) (x y:P) (a:x≠y):(∫ ω,(D ω).v x y ∂μ)=(∫ ω,(D ω).M ∂μ)+(∫ ω,(D ω).ϧ x y a ∂μ)-(∫ ω,(D ω).Ů x ∂μ)-(∫ ω,(D ω).Ů y ∂μ):=by
  have c:=℧ D hD hi Ţ x y a
  have b:=὘ D hD hi Ţ x
  have e:=὘ D hD hi Ţ y
  have f:Ť (λ ω↦(D ω).M) μ:=by
    have g:AEStronglyMeasurable (λ ω↦(D ω).v x y-(D ω).ϧ x y a+(D ω).Ů x+(D ω).Ů y) μ:=(((hi x y).aestronglyMeasurable.sub c.aestronglyMeasurable).add b.aestronglyMeasurable).add e.aestronglyMeasurable
    rw [show (λ ω↦(D ω).v x y-(D ω).ϧ x y a+(D ω).Ů x+(D ω).Ů y)=λ ω↦(D ω).M from funext λ ω↦ by linarith [(D ω).ὴ Ţ x y a]] at g
    exact (ᾲ D hi).mono' g (Ĺ λ ω↦ by rw [É]; exact abs_le.mpr ((D ω).Ά Ţ))
  have ţ:Ť (λ ω↦(D ω).M+(D ω).ϧ x y a) μ:=f.add c
  have Ū:Ť (λ ω↦(D ω).M+(D ω).ϧ x y a-(D ω).Ů x) μ:=ţ.sub b
  calc _=∫ ω,(D ω).M+(D ω).ϧ x y a-(D ω).Ů x-(D ω).Ů y ∂μ:=ğ (Ĺ λ ω↦(D ω).ὴ Ţ x y a)
    _=_:=by rw [ĝ Ū e,ĝ ţ b,Ĝ f c]
end
end Γ
section
def ϒ (l s x:ℝ):ℤ:=⌊(x-s)/l⌋
def ἇ (l s x y:ℝ):ℝ:=if ϒ l s x=ϒ l s y then 1 else 0
lemma ᾀ {l:ℝ} (c:0< l) {s x y:ℝ} (h:ϒ l s x=ϒ l s y):|x-y|< l:=by
  have b:=(ô ((x-s)/l))
  have d:=(õ ((y-s)/l))
  have hx':=(ô ((y-s)/l))
  have hy':=(õ ((x-s)/l))
  change (ϒ l s x:ℝ)≤ _ at b
  change _<(ϒ l s y:ℝ)+1 at d
  change (ϒ l s y:ℝ)≤ _ at hx'
  change _<(ϒ l s x:ℝ)+1 at hy'
  rw [h] at b hy'
  rw [abs_lt]
  constructor
  · have a:=(Ñ c).mp (show (y-s)/l<(x-s)/l+1 by linarith); field_simp at a; linarith
  · have a:=(Ñ c).mp (show (x-s)/l<(y-s)/l+1 by linarith); field_simp at a; linarith
def Ϻ (l:ℝ):ϱ ℝ:=(ofReal l)⁻¹•volume.restrict (Ioc 0 l)
lemma ᾭ {l:ℝ} (a:0< l):à (Ϻ l):=
  ⟨by simp [Ϻ,Measure.smul_apply,Measure.restrict_apply MeasurableSet.univ]
      exact ENNReal.inv_mul_cancel (ENNReal.ofReal_pos.mpr a).ne' ø⟩
instance Tj (l:ℝ):á (Ϻ l):=by
  by_cases hl:0< l; · let:=ᾭ hl; infer_instance
  · rw [show Ϻ l=0 by simp [Ϻ,Set.Ioc_eq_empty_of_le (not_lt.mp hl)]]; infer_instance
open ProbabilityTheory in
def ά (l:ℝ):ϱ ℝ:=bernoulliMeasure 0 l ⟨1/2,by grind⟩
instance Lr (l:ℝ):à (ά l):=by unfold ά; infer_instance
lemma ῴ (l:ℝ):ά l=(2:ℝ≥0∞)⁻¹•Measure.dirac 0+(2:ℝ≥0∞)⁻¹•Measure.dirac l:=by
  simp only [ά,ProbabilityTheory.bernoulliMeasure_def,←Measure.coe_nnreal_smul]
  congr 2
  · rw [←ENNReal.ofReal_coe_nnreal]; change ofReal ((1:ℝ)/2)=_; rw [ENNReal.ofReal_div_of_pos (by norm_num)]; norm_num
  · rw [←ENNReal.ofReal_coe_nnreal]; change ofReal (1-(1:ℝ)/2)=_; rw [show 1-(1:ℝ)/2=1/2 by norm_num,ENNReal.ofReal_div_of_pos (by norm_num)]; norm_num
def ὕ:ℕ→ ϱ ℝ | 0 => Ϻ 1 | n+1 => ά (2^n)
instance Sv (n:ℕ):à (ὕ n):=match n with | 0 => ᾭ zero_lt_one | _+1 => Lr _
def ἠ:ϱ (ℕ→ ℝ):=Measure.infinitePi ὕ
instance Tz:à ἠ:=by unfold ἠ; infer_instance
def ἂ (n:ℕ) (ω:ℕ→ ℝ):ℝ:=∑ i∈range (n+1),ω i
lemma ὦ (n:ℕ):ϕ (ἂ n):=measurable_sum _ λ i _↦ measurable_pi_apply i
abbrev ἶ:=(ℕ→ ℝ) × (ℕ→ ℝ)
def Θ:ϱ ἶ:=ἠ.prod ἠ
instance Tn:à Θ:=by unfold Θ; infer_instance
def ϯ (m:ℤ) (ω:ℕ→ ℝ):ℝ:=ἂ m.toNat ω
def ϊ (m:ℤ) (ω:ἶ) (x y:ℝ × ℝ):Prop:=ϒ ((2:ℝ)^m) (ϯ m ω.1) x.1=ϒ ((2:ℝ)^m) (ϯ m ω.1) y.1∧ϒ ((2:ℝ)^m) (ϯ m ω.2) x.2=ϒ ((2:ℝ)^m) (ϯ m ω.2) y.2
lemma ὸ {T:Type} [ϑ T] {W:T→ ἶ} {X Y:T→ ℝ × ℝ} (a:ϕ W) (c:ϕ X) (b:ϕ Y) (m:ℤ):
    Ρ {t | ϊ m (W t) (X t) (Y t)}:=
  (Ĭ ((c.fst.sub ((ὦ _).comp a.fst)).div_const _).floor ((b.fst.sub ((ὦ _).comp a.fst)).div_const _).floor).inter
    (Ĭ ((c.snd.sub ((ὦ _).comp a.snd)).div_const _).floor ((b.snd.sub ((ὦ _).comp a.snd)).div_const _).floor)
lemma ℎ (m:ℤ) (x y:ℝ × ℝ):Θ.real {ω | ϊ m ω x y}=max 0 (1-|x.1-y.1|/((2:ℝ)^m))*max 0 (1-|x.2-y.2|/((2:ℝ)^m)):=by
  have B {l:ℝ} (c:0< l) (s a:ℝ):ϒ l (s+l) a=ϒ l s a-1:=by
    unfold ϒ; rw [show (a-(s+l))/l=(a-s)/l-1 by field_simp; ring]; exact Int.floor_sub_one _
  have o {l:ℝ} (c:0< l) (a b:ℝ):Function.Periodic (λ s↦ ἇ l s a b) l:=λ s↦ by simp [ἇ,B c]
  have d (l a b:ℝ):ϕ (λ s↦ ἇ l s a b):=Measurable.ite (Ĭ ((measurable_const.sub Ĩ).div_const l).floor ((measurable_const.sub Ĩ).div_const l).floor) ħ ħ
  have p {l:ℝ} (c:0< l) (a b:ℝ):(∫ s:ℝ in Ioc 0 l,ἇ l s a b)=max 0 (l-|a-b|):=by
    wlog hab:a≤ b generalizing a b
    · simpa only [show ∀ s,ἇ l s a b=ἇ l s b a by grind [ἇ],Ò a b] using this b a (le_of_not_ge hab)
    have E:=(o c a b).intervalIntegral_add_eq 0 a
    rw [ŗ,þ c.le,þ (by linarith)] at E
    rw [E,show (∫ s:ℝ in Ioc a (a+l),ἇ l s a b)=∫ s:ℝ in Ioc a (a+l),(Ioi b).indicator (λ _↦(1:ℝ)) s by
      refine setIntegral_congr_fun ŝ λ s t↦ ?_
      have w:ϒ l s a=-1:=Int.floor_eq_iff.mpr ⟨(Ð c).mpr (by norm_num; linarith [t.2]),(Ñ c).mpr (by norm_num; linarith [t.1])⟩
      have G:ϒ l s b=-1↔b< s:=by
        simp only [ϒ,Int.floor_eq_iff,Int.cast_neg,Int.cast_one,neg_add_cancel]
        exact ⟨λ h↦ by have:=(Ñ c).mp h.2; linarith,λ h↦ ⟨(Ð c).mpr (by linarith [t.2]),(Ñ c).mpr (by linarith)⟩⟩
      simp [ἇ,w,eq_comm (a:=(-1:ℤ)),G,ř]]
    rw [setIntegral_indicator Ş,show Ioc a (a+l)∩Ioi b=Ioc b (a+l) by ext s; simp only [Set.mem_inter_iff,Set.mem_Ioc,Set.mem_Ioi]; exact ⟨by tauto,λ h↦ ⟨⟨hab.trans_lt h.1,h.2⟩,h.1⟩⟩,setIntegral_const]
    simp only [Measure.real,ş,ś,œ,û]
    rw [abs_of_nonpos (sub_nonpos.mpr hab),max_comm]
    congr 1
    ring
  have k (n:ℕ):ἠ.map (ἂ n)=Ϻ (2^n):=by
    induction n with
    | zero => simp [pow_zero]; rw [show ἂ 0=(λ ω↦ ω 0) by funext ω; simp [ἂ]]; exact Measure.infinitePi_map_eval ὕ 0
    | succ n ih =>
      have F:=(ProbabilityTheory.iIndepFun_infinitePi (P:=ὕ) (X:=λ _↦ id) (λ _↦ Ĩ)).indepFun_finsetSum_of_notMem (λ i↦ measurable_pi_apply i) (s:=range (n+1)) (i:=n+1) (by simp)
      rw [show (∑ j∈range (n+1),(λ ω:ℕ→ ℝ↦ id (ω j)))=ἂ n by funext ω; simp [ἂ]] at F
      have e:=F.map_add_eq_map_conv_map₀ (ὦ n).aemeasurable (measurable_pi_apply (n+1)).aemeasurable
      change ἠ.map (λ ω↦ ἂ n ω+ω (n+1))=_ at e
      simp only [show ∀ ω,ἂ n ω+ω (n+1)=ἂ (n+1) ω by intro ω; simp [ἂ,sum_range_succ]] at e
      change ἠ.map (ἂ (n+1))=(ἠ.map (ἂ n)).conv ((Measure.infinitePi ὕ).map (λ f↦ f (n+1))) at e
      rw [ih,Measure.infinitePi_map_eval ὕ (n+1),ὕ] at e
      have C {l:ℝ} (c:0< l):(Ϻ l).conv (ά l)=Ϻ (2*l):=by
        rw [ῴ,Measure.conv_add,Measure.conv_smul_right,Measure.conv_smul_right,Measure.conv_dirac_zero,Measure.conv_dirac,Ϻ,Measure.map_smul]
        have D:(volume.restrict (Ioc 0 l)).map (λ x↦ x+l)=volume.restrict (Ioc l (l+l)):=by
          have g:=(measurePreserving_add_right volume l).restrict_preimage (ŝ (a:=l) (b:=l+l))
          rw [show (λ x:ℝ↦ x+l)⁻¹' Ioc l (l+l)=Ioc 0 l by simp] at g; exact g.map_eq
        rw [D,smul_smul,smul_smul,←smul_add,←Measure.restrict_union (Set.disjoint_left.mpr λ _ ţ Ū↦ not_lt_of_ge ţ.2 Ū.1) ŝ,show Ioc 0 l∪Ioc l (l+l)=Ioc 0 (2*l) by grind]
        congr 1; rw [ú (by norm_num)]; norm_num [ENNReal.mul_inv]
      rw [C (by positivity)] at e; simpa [pow_succ,Ŕ (2^n) (2:ℝ)] using e
  have r (a b:ℝ):(∫ ω,ἇ (Â^m) (ϯ m ω) a b ∂ ἠ)=max 0 (1-|a-b|/(Â^m)):=by
    cases m with
    | ofNat n =>
      change (∫ ω,ἇ ((2:ℝ)^(n:ℤ)) (ἂ n ω) a b ∂ ἠ)=max 0 (1-|a-b|/(2:ℝ)^(n:ℤ))
      rw [zpow_natCast,←integral_map (ὦ n).aemeasurable (d (2^n) a b).aestronglyMeasurable,k,Ϻ,integral_smul_measure,p (by positivity)]
      simp only [ENNReal.toReal_inv,ö (by positivity:(0:ℝ)≤ 2^n),ś]
      rw [mul_max_of_nonneg _ _ (inv_nonneg.mpr (by positivity)),ŏ]; congr 1
      have H:Â^n≠0:=by positivity
      rw [inv_mul_eq_div,sub_div,div_self H]
    | negSucc n =>
      have z:(Int.negSucc n).toNat=0:=Int.toNat_of_nonpos (by omega)
      simp only [ϯ,z]
      rw [Int.negSucc_eq,←integral_map (ὦ 0).aemeasurable (d _ a b).aestronglyMeasurable,k]
      simp only [pow_zero,Ϻ,ENNReal.ofReal_one,inv_one,one_smul]
      have c:0< Â^(-((n+1:ℕ):ℤ)):=by positivity
      have q (u v:ℝ):IntegrableOn (λ s↦ ἇ (Â^(-((n+1:ℕ):ℤ))) s a b) (Ioc u v):=
        IntegrableOn.of_bound measure_Ioc_lt_top (d _ a b).aestronglyMeasurable 1 (Ĺ λ s↦ by unfold ἇ; split_ifs <;> norm_num)
      have g:=(o c a b).intervalIntegral_add_zsmul_eq ((2^(n+1):ℕ):ℤ) 0 (λ u v↦ ⟨q u v,q v u⟩)
      simp only [ŗ,zsmul_eq_mul,Int.cast_natCast,þ (by positivity:(0:ℝ)≤ ((2^(n+1):ℕ):ℝ)*(2:ℝ)^(-((n+1:ℕ):ℤ))),þ c.le,p c] at g
      rw [show ((2^(n+1):ℕ):ℝ)*(2:ℝ)^(-((n+1:ℕ):ℤ))=1 by rw [Nat.cast_pow,Nat.cast_ofNat,zpow_neg,zpow_natCast,mul_inv_cancel₀ (by positivity)]] at g
      simp_rw [show -((n:ℤ)+1)=-((n+1:ℕ):ℤ) by omega]
      rw [g,mul_max_of_nonneg _ _ (by positivity:(0:ℝ)≤ ((2^(n+1):ℕ):ℝ)),ŏ]
      congr 1
      simp only [Nat.cast_pow,Nat.cast_ofNat,zpow_neg,zpow_natCast,div_inv_eq_mul]
      field_simp
  rw [←Ĵ (show Ρ {ω | ϊ m ω x y} from ὸ Ĩ ħ ħ m)]
  rw [show (λ ω:ἶ↦ Set.indicator {ω | ϊ m ω x y} 1 ω)=(λ ω↦ ἇ ((2:ℝ)^m) (ϯ m ω.1) x.1 y.1*ἇ ((2:ℝ)^m) (ϯ m ω.2) x.2 y.2) by
    funext ω; simp only [Set.indicator,mem_ofPred_eq,Pi.one_apply,ϊ,ἇ]; by_cases ţ:ϒ ((2:ℝ)^m) (ϯ m ω.1) x.1=ϒ ((2:ℝ)^m) (ϯ m ω.1) y.1 <;> by_cases Ū:ϒ ((2:ℝ)^m) (ϯ m ω.2) x.2=ϒ ((2:ℝ)^m) (ϯ m ω.2) y.2 <;> simp [ţ,Ū]]
  rw [Θ,integral_prod_mul (λ ω:ℕ→ ℝ↦ ἇ ((2:ℝ)^m) (ϯ m ω) x.1 y.1) (λ ω:ℕ→ ℝ↦ ἇ ((2:ℝ)^m) (ϯ m ω) x.2 y.2),r,r]
lemma ℣ (m:ℤ) (x y:ℝ × ℝ):Θ.real {ω | ¬ϊ m ω x y}≤ (|x.1-y.1|+|x.2-y.2|)/((2:ℝ)^m):=by
  change Θ.real {ω | ϊ m ω x y}ᶜ≤ _
  rw [measureReal_compl (show Ρ {ω | ϊ m ω x y} from ὸ Ĩ ħ ħ m),ĥ,ℎ,add_div]
  have b:0≤ |x.1-y.1|/Â^m:=by positivity
  have a:0≤ |x.2-y.2|/Â^m:=by positivity
  by_cases ha':|x.1-y.1|/Â^m≤ 1
  · by_cases hb':|x.2-y.2|/Â^m≤ 1
    · rw [max_eq_right (by linarith),max_eq_right (by linarith)]; nlinarith [Å b a]
    · rw [max_eq_left (show 1-|x.2-y.2|/(2:ℝ)^m≤ 0 by linarith)]; simp; linarith
  · rw [max_eq_left (by linarith)]; simp; linarith
lemma ᾐ (x y:ℝ × ℝ):∀ᵐ ω ∂ Θ,∃ n:ℕ,ϊ n ω x y:=by
  rw [ae_iff]
  apply (measureReal_eq_zero_iff).mp
  apply Ň _ measureReal_nonneg
  exact le_of_tendsto_of_tendsto' ĺ (tendsto_const_nhds.div_atTop (tendsto_pow_atTop_atTop_of_one_lt (by norm_num:Á< 2))) λ n↦
    (measureReal_mono (s₂:={ω | ¬ϊ (n:ℤ) ω x y}) (by intro ω h Ţ; exact h ⟨n,Ţ⟩)).trans (by simpa [zpow_natCast] using ℣ (n:ℤ) x y)
lemma ᾫ (m:ℤ) (x y:ℝ × ℝ):∀ᵐ ω ∂ Θ,ϊ m ω x y→ ϊ (m+1) ω x y:=by
  have d {l:ℝ} (o:0< l) (s a b:ℝ) (c:ℤ) (h:ϒ l s a=ϒ l s b):ϒ (2*l) (s+c*l) a=ϒ (2*l) (s+c*l) b:=by
    have i (u:ℝ):ϒ (2*l) (s+c*l) u=(ϒ l s u-c)/2:=by
      unfold ϒ; rw [show (u-(s+c*l))/(2*l)=((u-s)/l-c)/2 by field_simp; ring]
      have j:=Int.floor_div_natCast (((u-s)/l)-(c:ℝ)) 2
      norm_num only [Nat.cast_ofNat,Int.floor_sub_intCast] at j
      exact j
    rw [i,i,h]
  have e (a b:ℝ):∀ᵐ ω ∂ ἠ,ϒ (Â^m) (ϯ m ω) a=ϒ (Â^m) (ϯ m ω) b→ ϒ (Â^(m+1)) (ϯ (m+1) ω) a=ϒ (Â^(m+1)) (ϯ (m+1) ω) b:=by
    by_cases k:0≤ m
    · obtain ⟨n,rfl⟩:=Int.eq_ofNat_of_zero_le k
      rw [show (n:ℤ)+1=((n+1:ℕ):ℤ) by omega]; simp only [ϯ,Int.toNat_natCast,zpow_natCast]
      have g:∀ᵐ ω ∂ ἠ,ω (n+1)=0∨ω (n+1)=(2:ℝ)^n:=ae_of_ae_map (μ:=ἠ) (f:=λ ω:ℕ→ ℝ↦ ω (n+1)) (p:=λ x:ℝ↦ x=0∨x=(2:ℝ)^n) (measurable_pi_apply (n+1)).aemeasurable (by rw [ἠ,Measure.infinitePi_map_eval,ὕ,ῴ]; simp)
      filter_upwards [g] with ω hω h
      rcases hω with hω|hω
      · simpa [ἂ,sum_range_succ,hω,pow_succ,Ŕ (2^n) (2:ℝ)] using d (by positivity) (ἂ n ω) a b 0 h
      · simpa [ἂ,sum_range_succ,hω,pow_succ,Ŕ (2^n) (2:ℝ)] using d (by positivity) (ἂ n ω) a b 1 h
    · filter_upwards with ω h
      have hm':m+1≤ 0:=by omega
      simp [ϯ,Int.toNat_of_nonpos (by omega:m≤ 0),Int.toNat_of_nonpos hm'] at h ⊢
      simpa [zpow_add₀ (by norm_num:(2:ℝ)≠0),zpow_one,Ŕ ((2:ℝ)^m) (2:ℝ),Int.cast_zero,Ő,Ŗ] using d (by positivity:0< (2:ℝ)^m) (ἂ 0 ω) a b 0 h
  filter_upwards [Measure.quasiMeasurePreserving_fst.ae (e x.1 y.1),Measure.quasiMeasurePreserving_snd.ae (e x.2 y.2)] with ω hx hy h
  exact ⟨hx h.1,hy h.2⟩
lemma ὏ (ω:ἶ) {x y:ℝ × ℝ} (d:x≠y):BddBelow {m:ℤ | ϊ m ω x y}:=by
  have c {a b:ℝ} (h:a≠b) (f:ℤ→ ℝ):BddBelow {m:ℤ | ϒ (Â^m) (f m) a=ϒ (Â^m) (f m) b}:=by
    obtain ⟨k,g⟩:=exists_mem_Ico_zpow (abs_pos.mpr (Ŀ h)) (by norm_num:(1:ℝ)< 2)
    exact ⟨k,λ m e↦ (zpow_le_zpow_iff_right₀ (by norm_num:(1:ℝ)< 2)).mp (g.1.trans (ᾀ (by positivity:0< (2:ℝ)^m) e).le)⟩
  by_cases ţ:x.1=y.1
  · exact (c (λ Ū↦ d (Prod.ext ţ Ū)) (λ m↦ ϯ m ω.2)).mono λ _ h↦ h.2
  · exact (c ţ (λ m↦ ϯ m ω.1)).mono λ _ h↦ h.1
def ϗ (ω:ἶ) (x y:ℝ × ℝ):ℤ:=sInf {m | ϊ m ω x y}
def Ϛ (ω:ἶ) (x y:ℝ × ℝ):ℝ:=-(ϗ ω x y:ℝ)*log 2
lemma ᾴ {ω:ἶ} {x y:ℝ × ℝ} (b:x≠y) (d:∃ m,ϊ m ω x y) (Ţ:∀ m,ϊ m ω x y→ ϊ (m+1) ω x y) (m:ℤ):
    ϊ m ω x y↔ϗ ω x y≤ m:=
  ⟨csInf_le (὏ ω b),λ c↦ by have a:Monotone (λ k↦ ϊ k ω x y):=monotone_int_of_le_succ Ţ; exact a c (Int.csInf_mem d (὏ ω b))⟩
lemma ᾓ {T:Type} [ϑ T] {W:T→ ἶ} {X Y:T→ ℝ × ℝ} (e:ϕ W) (d:ϕ X) (c:ϕ Y) (f:∀ t,X t≠Y t):
    ϕ (λ t↦ ϗ (W t) (X t) (Y t)):=by
  refine measurable_to_countable' λ m↦ ?_
  have i {ω:ἶ} {x y:ℝ × ℝ} (a:x≠y):ϗ ω x y=m↔(ϊ m ω x y∧∀ k:ℤ,k< m→¬ϊ k ω x y)∨(m=0∧¬∃ k:ℤ,ϊ k ω x y):=by
    by_cases b:∃ k,ϊ k ω x y
    · have j:ϊ (ϗ ω x y) ω x y:=Int.csInf_mem b (὏ ω a)
      constructor
      · rintro rfl; exact Or.inl ⟨j,λ k o g↦ by have p:ϗ ω x y≤ k:=csInf_le (὏ ω a) g; omega⟩
      · rintro (⟨hm,hmin⟩|⟨_,Ţ⟩)
        · refine Ň (csInf_le (὏ ω a) hm) ?_; by_contra h; exact hmin (ϗ ω x y) (by omega) j
        · exact (Ţ b).elim
    · have l:ϗ ω x y=0:=by unfold ϗ; rw [show {k | ϊ k ω x y}=∅ by ext k; simp only [mem_ofPred_eq,Set.mem_empty_iff_false]; exact iff_false_intro λ h↦ b ⟨k,h⟩]; exact Int.csInf_empty
      simp [l]; exact ⟨by tauto,by rintro (⟨hm,_⟩|⟨rfl,_⟩); tauto; rfl⟩
  change Ρ {t | ϗ (W t) (X t) (Y t)=m}
  rw [show {t | ϗ (W t) (X t) (Y t)=m}=({t | ϊ m (W t) (X t) (Y t)}∩⋂ k:ℤ,⋂ (_:k< m),{t | ϊ k (W t) (X t) (Y t)}ᶜ)∪({t | m=0}∩(⋃ k:ℤ,{t | ϊ k (W t) (X t) (Y t)})ᶜ) by
    ext t
    simp only [mem_ofPred_eq,Set.mem_union,Set.mem_inter_iff,Set.mem_iInter,Set.mem_compl_iff,Set.mem_iUnion]
    exact i (f t)]
  exact ((ὸ e d c m).inter (ĭ λ k↦ ĭ λ (_:k< m)↦ (ὸ e d c k).compl)).union
    ((MeasurableSet.const (m=0)).inter (MeasurableSet.iUnion λ k↦ ὸ e d c k).compl)
lemma ῶ {x y:ℝ × ℝ} (c:x≠y) {R:ℝ} (e:0< R) (l:R≤ |x.1-y.1|+|x.2-y.2|) (k:|x.1-y.1|+|x.2-y.2|≤ 2*R) {u:ℝ} (_hu:0≤ u):
    Θ.real {ω | u< |Ϛ ω x y+log R|}≤ 4*exp (-u):=by
  by_cases a:u≤ log 2
  · have s:Θ.real {ω | u< |Ϛ ω x y+log R|}≤ 1:=measureReal_le_one
    have i:(1:ℝ)/2≤ exp (-u):=by have:=Û (neg_le_neg a); rw [Real.exp_neg,Ü (by norm_num:(0:ℝ)< 2)] at this; simpa [ê] using this
    linarith
  · have j:∀ᵐ ω ∂ Θ,Ϛ ω x y+log R≤ log 2:=by
      filter_upwards [ᾐ x y] with ω ⟨n,Ţ⟩
      have d:=Int.csInf_mem ⟨n,Ţ⟩ (὏ ω c)
      have ţ:=ᾀ (by positivity:0< Â^(ϗ ω x y)) d.1
      have Ū:=ᾀ (by positivity:0< Â^(ϗ ω x y)) d.2
      have b:=ä e (show R≤ 2*(2:ℝ)^(ϗ ω x y) by linarith)
      rw [ç (by norm_num:(2:ℝ)≠0) (by positivity),Real.log_zpow] at b; unfold Ϛ; linarith
    have g:Θ.real {ω | u< |Ϛ ω x y+log R|}≤ Θ.real {ω | Ϛ ω x y+log R< -u}:=
      ENNReal.toReal_mono (Ħ _ _) (measure_mono_ae (by filter_upwards [j] with ω hω b; rcases lt_abs.mp b with b|b; linarith; change Ϛ ω x y+log R< -u; linarith))
    obtain ⟨m,o⟩:=exists_mem_Ico_zpow (î e (ß u)) (by norm_num:(1:ℝ)< 2)
    have p:0< log 2:=æ (by norm_num)
    have r:(m:ℝ)*log 2≤ log R+u:=by
      have b:=ä (by positivity:0< Â^m) o.1
      rwa [Real.log_zpow,ç e.ne' (â _),å] at b
    refine g.trans ((measureReal_mono (s₂:={ω | ¬ϊ m ω x y}) λ ω hω d↦ by
      have q:(ϗ ω x y:ℝ)≤ (m:ℝ):=by exact_mod_cast csInf_le (὏ ω c) d
      have:=Ä q p.le
      change Ϛ ω x y+log R< -u at hω
      unfold Ϛ at hω
      linarith).trans ((℣ m x y).trans ?_))
    have f:R*exp u< 2*(2:ℝ)^m:=by simpa [zpow_add₀ (by norm_num:(2:ℝ)≠0),zpow_one,Ŕ] using o.2
    refine (Ï (by positivity:0< Â^m)).mpr ?_
    have i:exp u*exp (-u)=1:=by rw [←Ý]; simp
    nlinarith [Ä f.le (ã (-u))]
lemma ἦ {x y:ℝ × ℝ} (e:x≠y) {R:ℝ} (i:0< R) (c:R≤ |x.1-y.1|+|x.2-y.2|) (b:|x.1-y.1|+|x.2-y.2|≤ 2*R):
    Ť (λ ω↦ Ϛ ω x y+log R) Θ∧(∫ ω,|Ϛ ω x y+log R| ∂ Θ)≤ 4:=by
  have f:ϕ (λ ω↦ Ϛ ω x y):=(((measurable_of_countable (λ n:ℤ↦(n:ℝ))).comp (ᾓ Ĩ ħ ħ λ _↦ e)).neg).mul_const _
  have a:(∫⁻ ω,ofReal |Ϛ ω x y+log R| ∂ Θ)≤ ofReal 4:=by
    rw [lintegral_eq_lintegral_meas_lt Θ (Ĺ λ _↦ È _) ((f.add_const _).abs.aemeasurable)]
    have h:IntegrableOn (λ u:ℝ↦4*exp (-u)) (Ioi 0) volume:=by
      change Ť (λ u:ℝ↦4*exp (-u)) (volume.restrict (Ioi 0))
      simpa [neg_one_mul] using (integrableOn_exp_mul_Ioi (by norm_num:(-1:ℝ)< 0) 0).const_mul 4
    calc _≤ ∫⁻ u:ℝ in Ioi 0,ofReal (4*exp (-u)):=lintegral_mono_ae (by filter_upwards [ae_restrict_mem Ş] with u hu; rw [←ENNReal.ofReal_toReal (Ħ Θ _)]; exact ù (ῶ e i c b hu.le))
      _=ofReal 4:=by
        rw [←ofReal_integral_eq_lintegral_ofReal h (Ĺ λ _↦ by positivity)]
        congr 1; rw [Ě]; have d:=integral_exp_mul_Ioi (by norm_num:(-1:ℝ)< 0) (0:ℝ)
        simp only [neg_one_mul,ŏ,Real.exp_zero,neg_div_neg_eq,div_one] at d
        rw [d]
        norm_num
  have g:AEStronglyMeasurable (λ ω↦ Ϛ ω x y+log R) Θ:=(f.add_const _).aestronglyMeasurable
  have d:Ť (λ ω↦ Ϛ ω x y+log R) Θ:=(integrable_norm_iff g).mp ⟨g.norm,(hasFiniteIntegral_iff_ofReal (Ĺ λ _↦ ņ _)).mpr (by simpa [É] using a.trans_lt ENNReal.ofReal_lt_top)⟩
  refine ⟨d,?_⟩
  rw [←ofReal_integral_eq_lintegral_ofReal d.abs (Ĺ λ _↦ È _)] at a
  simpa [ö (Ġ λ _↦ È _),ö (by norm_num:(0:ℝ)≤ 4)] using ENNReal.toReal_mono (by simp:ofReal (4:ℝ)≠⊤) a
def ἢ (t θ:ℝ):ℝ:=(∫ ω,Ϛ ω (0,0) (exp t*cos θ,exp t*sin θ) ∂ Θ)+t
def Ὓ:ℝ:=∫ ξ,∫ θ,ἢ (-ξ) θ ∂ Ϻ (2*Real.pi) ∂ Ϻ (log 2)
def Ἄ (ξ θ:ℝ) (z:ℂ):ℂ:=(exp (-ξ):ℂ)*Complex.exp ((θ:ℂ)*Complex.I)*z
def Ŵ (ξ θ:ℝ) (z:ℂ):ℝ × ℝ:=((Ἄ ξ θ z).re,(Ἄ ξ θ z).im)
lemma ᾂ (ξ θ:ℝ) (z w:ℂ):Ἄ ξ θ (z-w)=Ἄ ξ θ z-Ἄ ξ θ w:=by grind [Ἄ]
lemma ᾘ (ξ θ:ℝ) (z:ℂ):‖Ἄ ξ θ z‖=exp (-ξ)*‖z‖:=by simp only [Ἄ,norm_mul,Complex.norm_real,É,abs_of_pos (ß _),Complex.norm_exp_ofReal_mul_I,œ]
lemma ἴ (ξ θ:ℝ) {z w:ℂ} (a:z≠w):Ŵ ξ θ z≠Ŵ ξ θ w:=by
  intro he; have Ţ:=ᾘ ξ θ (z-w); rw [ᾂ,Complex.ext (Ś Prod.fst he) (Ś Prod.snd he),sub_self,norm_zero] at Ţ
  exact (mul_ne_zero (â _) (norm_ne_zero_iff.mpr (Ŀ a))) Ţ.symm
lemma ὠ (ξ θ:ℝ) (z w:ℂ):exp (-ξ)*‖z-w‖≤ |(Ŵ ξ θ z).1-(Ŵ ξ θ w).1|+|(Ŵ ξ θ z).2-(Ŵ ξ θ w).2|∧|(Ŵ ξ θ z).1-(Ŵ ξ θ w).1|+|(Ŵ ξ θ z).2-(Ŵ ξ θ w).2|≤ 2*(exp (-ξ)*‖z-w‖):=by
  have a:=Complex.norm_le_abs_re_add_abs_im (Ἄ ξ θ (z-w))
  have b:=Complex.abs_re_le_norm (Ἄ ξ θ (z-w))
  have c:=Complex.abs_im_le_norm (Ἄ ξ θ (z-w))
  rw [ᾘ,ᾂ] at a b c; simp [sub_re,sub_im] at a b c; exact ⟨a,by dsimp [Ŵ]; linarith⟩
abbrev Ϲ:=(ℝ × ℝ) × ἶ
def ὿:ϱ (ℝ × ℝ):=(Ϻ (log 2)).prod (Ϻ (2*Real.pi))
def Ź:ϱ Ϲ:=὿.prod Θ
instance Tr:à ὿:=by let:=ᾭ (æ (by norm_num:Á< 2)); let:=ᾭ (by positivity:0< 2*Real.pi); exact Measure.prod.instIsProbabilityMeasure _ _
instance TA:à Ź:=Measure.prod.instIsProbabilityMeasure _ _
def ἃ (ω:Ϲ) (z w:ℂ):ℝ:=Ϛ ω.2 (Ŵ ω.1.1 ω.1.2 z) (Ŵ ω.1.1 ω.1.2 w)-ω.1.1
def ϙ (ω:Ϲ) (z w:ℂ):ℝ:=ἃ ω z w+log ‖z-w‖
lemma ᾰ (z:ℂ):ϕ (λ p:ℝ × ℝ↦ Ŵ p.1 p.2 z):=by unfold Ŵ Ἄ; fun_prop
lemma Ὑ {z w:ℂ} (a:z≠w):ϕ (λ ω↦ ἃ ω z w):=
  ((((measurable_of_countable (λ n:ℤ↦(n:ℝ))).comp (ᾓ Ī ((ᾰ z).comp ĩ) ((ᾰ w).comp ĩ) (λ _↦ ἴ _ _ a))).neg).mul_const _).sub measurable_fst.fst
lemma ᾡ {z w:ℂ} (a:z≠w):ϕ (λ ω↦ ϙ ω z w):=(Ὑ a).add_const _
lemma ᾟ {z w:ℂ} (a:z≠w) (p:ℝ × ℝ) (ω:ἶ):ϙ (p,ω) z w=Ϛ ω (Ŵ p.1 p.2 z) (Ŵ p.1 p.2 w)+log (exp (-p.1)*‖z-w‖):=by
  rw [ç (â _) (norm_ne_zero_iff.mpr (Ŀ a)),å]
  simp [ϙ,ἃ]
  ring
lemma Ἧ {z w:ℂ} (a:z≠w):Ť (λ ω↦ ϙ ω z w) Ź:=by
  have b (p:ℝ × ℝ):=ἦ (ἴ p.1 p.2 a) (î (ß _) (norm_pos_iff.mpr (Ŀ a))) (ὠ _ _ _ _).1 (ὠ _ _ _ _).2
  refine (integrable_prod_iff (ᾡ a).aestronglyMeasurable).mpr ⟨Ĺ λ p↦ by simp_rw [ᾟ a p]; exact (b p).1,?_⟩
  refine Integrable.of_bound ((ᾡ a).norm.stronglyMeasurable.integral_prod_right.aestronglyMeasurable) 4 (Ĺ λ p↦ ?_)
  rw [É,Ô (Ġ λ _↦ ņ _)]
  simpa [É,ᾟ a p] using (b p).2
lemma ⅁ {z w:ℂ} (e:z≠w):(∫ ω,ϙ ω z w ∂ Ź)=Ὓ:=by
  have j {x y:ℝ × ℝ} (i:x≠y) (m:ℤ):Θ.real {ω | ϗ ω x y≤ m}=max 0 (1-|x.1-y.1|/(Â^m))*max 0 (1-|x.2-y.2|/(Â^m)):=by
    have he:{ω | ϗ ω x y≤ m}=ᵐ[Θ] {ω | ϊ m ω x y}:=by
      filter_upwards [ᾐ x y,ae_all_iff.mpr (λ k↦ ᾫ k x y)] with ω ⟨n,hn'⟩ Ţ
      exact propext (ᾴ i ⟨n,hn'⟩ Ţ m).symm
    rw [measureReal_def,measure_congr he]
    exact ℎ m x y
  have d {x y:ℝ × ℝ} (i:x≠y):ϕ (λ ω↦ ϗ ω x y):=ᾓ Ĩ ħ ħ λ _↦ i
  have s {x y:ℝ × ℝ} (i:x≠y):Ť (λ ω↦ Ϛ ω x y) Θ:=by
    let R:=|x.1-y.1|+|x.2-y.2|
    have o:=(ἦ i (by grind:0< R) ň (by grind:R≤ 2*R)).1.sub (Ģ (log R))
    change Ť (λ ω↦ (Ϛ ω x y+log R)-log R) Θ at o
    simpa [add_sub_cancel_right] using o
  let b (t θ:ℝ):ℝ × ℝ:=(exp t*cos θ,exp t*sin θ)
  have c (t θ:ℝ):(0,0)≠b t θ:=λ h↦ by
    have ţ:=(mul_eq_zero.mp (Ś Prod.fst h).symm).resolve_left (â t)
    have Ū:=(mul_eq_zero.mp (Ś Prod.snd h).symm).resolve_left (â t)
    have:=Real.sin_sq_add_cos_sq θ
    rw [ţ,Ū] at this
    norm_num at this
  have N (p:ℝ × ℝ):(∫ ω,ϙ (p,ω) z w ∂ Θ)=ἢ (log ‖z-w‖-p.1) (p.2+(z-w).arg):=by
    let t:=log ‖z-w‖-p.1
    let θ:=p.2+(z-w).arg
    have o:=s (ἴ p.1 p.2 e)
    have F:Ť (λ ω↦ Ϛ ω (Ŵ p.1 p.2 z) (Ŵ p.1 p.2 w)-p.1) Θ:=o.sub (Ģ p.1)
    simp only [ϙ,ἃ]
    rw [Ĝ F (Ģ _),ĝ o (Ģ p.1)]
    simp only [Ķ,ĥ,ś,Œ]
    have G:Ἄ p.1 p.2 (z-w)=(exp t:ℂ)*Complex.exp ((θ:ℂ)*Complex.I):=by
      dsimp [t,θ]
      rw [Complex.ofReal_add,add_mul,Complex.exp_add,Þ,Ü (norm_pos_iff.mpr (Ŀ e)),Ì,←Real.exp_neg,Complex.ofReal_mul]
      calc _=(exp (-p.1):ℂ)*Complex.exp ((p.2:ℂ)*Complex.I)*((‖z-w‖:ℂ)*Complex.exp (((z-w).arg:ℂ)*Complex.I)):=by rw [Complex.norm_mul_exp_arg_mul_I]; rfl
        _=_:=by ring
    have u:((exp t:ℂ)*Complex.exp ((θ:ℂ)*Complex.I)).re=(b t θ).1∧((exp t:ℂ)*Complex.exp ((θ:ℂ)*Complex.I)).im=(b t θ).2:=by simp [b,mul_re,mul_im,exp_re,exp_im]
    rw [←G,ᾂ] at u
    have Z:Measure.map (λ ω↦ ϗ ω (Ŵ p.1 p.2 z) (Ŵ p.1 p.2 w)) Θ=Measure.map (λ ω↦ ϗ ω (0,0) (b t θ)) Θ:=by
      apply Measure.ext_of_Iic; intro m
      rw [Measure.map_apply (d (ἴ p.1 p.2 e)) measurableSet_Iic,Measure.map_apply (d (c _ _)) measurableSet_Iic]
      apply (ENNReal.toReal_eq_toReal_iff' (Ħ _ _) (Ħ _ _)).mp
      change Θ.real {ω | ϗ ω _ _≤ m}=Θ.real {ω | ϗ ω _ _≤ m}
      rw [j (ἴ p.1 p.2 e),j (c _ _),
        show |(Ŵ p.1 p.2 z).1-(Ŵ p.1 p.2 w).1|=|(0:ℝ)-(b t θ).1| by dsimp [Ŵ]; simp [zero_sub,abs_neg,←sub_re,←u.1],
        show |(Ŵ p.1 p.2 z).2-(Ŵ p.1 p.2 w).2|=|(0:ℝ)-(b t θ).2| by dsimp [Ŵ]; simp [zero_sub,abs_neg,←sub_im,←u.2]]
    have T:(∫ ω,Ϛ ω (Ŵ p.1 p.2 z) (Ŵ p.1 p.2 w) ∂ Θ)=∫ ω,Ϛ ω (0,0) (b t θ) ∂ Θ:=by
      have r:ϕ (λ n:ℤ↦ -(n:ℝ)*log 2):=measurable_of_countable _
      unfold Ϛ
      rw [←integral_map (d (ἴ p.1 p.2 e)).aemeasurable r.aestronglyMeasurable,←integral_map (d (c _ _)).aemeasurable r.aestronglyMeasurable,Z]
    rw [T,ἢ]
    dsimp [t,θ]
    ring
  rw [Ź,integral_prod _ (Ἧ e)]
  simp_rw [N]
  have Q:ϕ (λ p:ℝ × ℝ↦ ἢ p.1 p.2):=by
    have U:ϕ (λ p:ℝ × ℝ↦ b p.1 p.2):=(measurable_fst.exp.mul measurable_snd.cos).prodMk (measurable_fst.exp.mul measurable_snd.sin)
    exact ((((measurable_of_countable (λ n:ℤ↦(n:ℝ))).comp (ᾓ Ī ħ (U.comp ĩ) (λ _↦ c _ _))).neg).mul_const _).stronglyMeasurable.integral_prod_right.measurable.add ĩ
  have H (t θ:ℝ):|ἢ t θ|≤ 4:=by
    have v:exp t≤ |(b t θ).1|+|(b t θ).2|∧|(b t θ).1|+|(b t θ).2|≤ 2*exp t:=by
      have h1:1≤ |cos θ|+|sin θ|:=by nlinarith [Real.sin_sq_add_cos_sq θ,sq_abs (cos θ),sq_abs (sin θ),È (cos θ),È (sin θ),Å (È (cos θ)) (È (sin θ))]
      have h2:|cos θ|+|sin θ|≤ 2:=by linarith [Real.abs_cos_le_one θ,Real.abs_sin_le_one θ]
      simp [b,abs_of_pos (ß t)]; exact ⟨by linarith [Ã h1 (ã t)],by linarith [Ã h2 (ã t)]⟩
    have D:=(ἦ (c t θ) (ß t) (by simpa [zero_sub,abs_neg] using v.1) (by simpa [zero_sub,abs_neg] using v.2)).2
    rw [å] at D
    rw [show ἢ t θ=∫ ω,Ϛ ω (0,0) (b t θ)+t ∂ Θ by rw [Ĝ (s (c t θ)) (Ģ _)]; simp [ἢ,b]]
    have hb:|∫ ω,Ϛ ω (0,0) (b t θ)+t ∂ Θ|≤ ∫ ω,|Ϛ ω (0,0) (b t θ)+t| ∂ Θ:=by simpa [É] using ġ (f:=λ ω↦ Ϛ ω (0,0) (b t θ)+t) (μ:=Θ)
    exact hb.trans D
  have o:Ť (λ p:ℝ × ℝ↦ ἢ (log ‖z-w‖-p.1) (p.2+(z-w).arg)) ὿:=
    Integrable.of_bound (Q.comp ((measurable_const.sub ĩ).prodMk (measurable_snd.add_const _))).aestronglyMeasurable 4 (Ĺ λ p↦ by simpa [É] using H _ _)
  rw [὿,integral_prod _ o]
  have C {l:ℝ} (hl:0< l) {f:ℝ→ ℝ} (r:Function.Periodic f l) (a:ℝ):(∫ x,f (x+a) ∂ Ϻ l)=∫ x,f x ∂ Ϻ l:=by
    have B (g:ℝ→ ℝ):(∫ x,g x ∂ Ϻ l)=l⁻¹*∫ x in (0:ℝ)..l,g x:=by rw [Ϻ,integral_smul_measure,ENNReal.toReal_inv,ö hl.le,ś,þ hl.le]
    rw [B,B,intervalIntegral.integral_comp_add_right]
    congr 1
    simpa [ŗ,add_comm l a] using r.intervalIntegral_add_eq a 0
  have Y (t:ℝ):Function.Periodic (ἢ t) (2*Real.pi):=λ θ↦ by simp [ἢ,Real.cos_periodic θ,Real.sin_periodic θ]
  simp_rw [C (by positivity:0< 2*Real.pi) (Y _) (z-w).arg]
  have hKT (θ:ℝ):Function.Periodic (λ t↦ ἢ t θ) (log 2):=λ t↦ by
    let q:=(2*(b t θ).1,2*(b t θ).2)
    have E:q≠(0,0):=λ h↦ c t θ (by grind)
    have X:Measure.map (λ ω↦ ϗ ω (0,0) q) Θ=Measure.map (λ ω↦ ϗ ω (0,0) (b t θ)+1) Θ:=by
      apply Measure.ext_of_Iic; intro m
      rw [Measure.map_apply (d E.symm) measurableSet_Iic,Measure.map_apply ((d (c t θ)).add_const 1) measurableSet_Iic]
      apply (ENNReal.toReal_eq_toReal_iff' (Ħ _ _) (Ħ _ _)).mp
      change Θ.real {ω | ϗ ω _ _≤ m}=Θ.real {ω | ϗ ω _ _+1≤ m}
      rw [show {ω | ϗ ω (0,0) (b t θ)+1≤ m}={ω | ϗ ω (0,0) (b t θ)≤ m-1} by ext ω; simp [mem_ofPred_eq],j E.symm,j (c t θ),zpow_sub₀ (by norm_num),zpow_one]
      have hq (a:ℝ):|À-2*a|/Â^m=|À-a|/(Â^m/2):=by grind
      dsimp [q]
      rw [hq,hq]
    have O:(∫ ω,Ϛ ω (0,0) q ∂ Θ)=(∫ ω,Ϛ ω (0,0) (b t θ) ∂ Θ)-log 2:=by
      have r:ϕ (λ n:ℤ↦ -(n:ℝ)*log 2):=measurable_of_countable _
      have D:(∫ ω,Ϛ ω (0,0) q ∂ Θ)=∫ ω,-((ϗ ω (0,0) (b t θ)+1:ℤ):ℝ)*log 2 ∂ Θ:=by
        unfold Ϛ
        rw [←integral_map (d E.symm).aemeasurable r.aestronglyMeasurable,X,integral_map ((d (c t θ)).add_const 1).aemeasurable r.aestronglyMeasurable]
      rw [D,show (∫ ω,-((ϗ ω (0,0) (b t θ)+1:ℤ):ℝ)*log 2 ∂ Θ)=∫ ω,Ϛ ω (0,0) (b t θ)-log 2 ∂ Θ from ğ (Ĺ λ ω↦ by simp [Ϛ]; ring),ĝ (s (c t θ)) (Ģ _)]; simp
    have J:b (t+log 2) θ=q:=by simp only [b,q,Ý,Ü (by norm_num:(0:ℝ)< 2)]; exact Prod.ext (by ring) (by ring)
    change (∫ ω,Ϛ ω (0,0) (b (t+log 2) θ) ∂ Θ)+(t+log 2)=_
    rw [J,O]
    unfold ἢ b
    ring
  have u:Function.Periodic (λ t↦∫ θ,ἢ t θ ∂ Ϻ (2*Real.pi)) (log 2):=λ x↦ ğ (Ĺ λ θ↦ hKT θ x)
  have hp':Function.Periodic (λ x↦∫ θ,ἢ (-x) θ ∂ Ϻ (2*Real.pi)) (log 2):=λ x↦ by simpa only [neg_add,sub_eq_add_neg] using u.sub_eq (-x)
  unfold Ὓ; simpa [neg_add,neg_neg,sub_eq_add_neg,add_comm] using C (æ (by norm_num)) hp' (-log ‖z-w‖)
lemma 𝒣 {z w:ℂ} (a:z≠w) {u:ℝ} (b:0≤ u):Ź.real {ω | u< |ϙ ω z w|}≤ 4*exp (-u):=by
  have c:Ρ {ω:Ϲ | u< |ϙ ω z w|}:=measurableSet_lt ħ (ᾡ a).abs
  have f:Ź {ω | u< |ϙ ω z w|}≤ ofReal (4*exp (-u)):=by
    rw [Ź,Measure.prod_apply c]
    calc _≤ ∫⁻ _p,ofReal (4*exp (-u)) ∂ ὿:=lintegral_mono λ p↦ by
          have e:Θ.real {ω | u< |ϙ (p,ω) z w|}≤ 4*exp (-u):=by simp_rw [ᾟ a p]; exact ῶ (ἴ _ _ a) (î (ß _) (norm_pos_iff.mpr (Ŀ a))) (ὠ _ _ _ _).1 (ὠ _ _ _ _).2 b
          have d:=ù e
          rwa [measureReal_def,ENNReal.ofReal_toReal (Ħ _ _)] at d
      _=_:=by simp
  rw [measureReal_def]; simpa only [ö (by positivity:0≤ 4*exp (-u))] using ENNReal.toReal_mono ø f
lemma ᾥ {z w:ℂ} (a:z≠w):(∫ ω,|ϙ ω z w| ∂ Ź)≤ 4:=by
  rw [Ź,integral_prod _ (Ἧ a).abs]
  exact (Ğ (Ἧ a).abs.integral_prod_left (Ģ _) λ p↦ by simp_rw [ᾟ a p]; exact (ἦ (ἴ _ _ a) (î (ß _) (norm_pos_iff.mpr (Ŀ a))) (ὠ _ _ _ _).1 (ὠ _ _ _ _).2).2).trans (by simp)
lemma Å (ω:Ϲ) (z w:ℂ):ἃ ω z w=ἃ ω w z:=by
  simp [ἃ,Ϛ,ϗ,show ∀ m,ϊ m ω.2 (Ŵ ω.1.1 ω.1.2 z) (Ŵ ω.1.1 ω.1.2 w)↔ϊ m ω.2 (Ŵ ω.1.1 ω.1.2 w) (Ŵ ω.1.1 ω.1.2 z) by intro m; simp [ϊ,eq_comm]]
lemma ℷ {x y z:ℂ} (c:x≠y) (a:y≠z) (b:x≠z):∀ᵐ ω ∂ Ź,min (ἃ ω x y) (ἃ ω y z)≤ ἃ ω x z:=by
  refine (İ (measurableSet_le ((Ὑ c).min (Ὑ a)) (Ὑ b))).mpr (Ĺ λ p↦ ?_)
  have Ţ:∀ᵐ ω ∂ Θ,∀ m:ℤ,(ϊ m ω (Ŵ p.1 p.2 x) (Ŵ p.1 p.2 y)→ ϊ (m+1) ω (Ŵ p.1 p.2 x) (Ŵ p.1 p.2 y))∧(ϊ m ω (Ŵ p.1 p.2 y) (Ŵ p.1 p.2 z)→ ϊ (m+1) ω (Ŵ p.1 p.2 y) (Ŵ p.1 p.2 z)):=
    ae_all_iff.mpr λ m↦ (ᾫ m _ _).and (ᾫ m _ _)
  filter_upwards [ᾐ (Ŵ p.1 p.2 x) (Ŵ p.1 p.2 y),ᾐ (Ŵ p.1 p.2 y) (Ŵ p.1 p.2 z),Ţ] with ω ⟨n₁,ţ⟩ ⟨n₂,Ū⟩ Ţ
  let M:=max (ϗ ω (Ŵ p.1 p.2 x) (Ŵ p.1 p.2 y)) (ϗ ω (Ŵ p.1 p.2 y) (Ŵ p.1 p.2 z))
  have h:ϗ ω (Ŵ p.1 p.2 x) (Ŵ p.1 p.2 z)≤ M:=by
    have f:=(ᾴ (ἴ p.1 p.2 c) ⟨n₁,ţ⟩ (λ m↦ (Ţ m).1) M).mpr (le_max_left _ _)
    have e:=(ᾴ (ἴ p.1 p.2 a) ⟨n₂,Ū⟩ (λ m↦ (Ţ m).2) M).mpr (le_max_right _ _)
    exact csInf_le (὏ ω (ἴ p.1 p.2 b)) ⟨f.1.trans e.1,f.2.trans e.2⟩
  have hm':(ϗ ω (Ŵ p.1 p.2 x) (Ŵ p.1 p.2 z):ℝ)≤ max (ϗ ω (Ŵ p.1 p.2 x) (Ŵ p.1 p.2 y):ℝ) (ϗ ω (Ŵ p.1 p.2 y) (Ŵ p.1 p.2 z):ℝ):=by exact_mod_cast h
  have g:0< log 2:=æ (by norm_num)
  simp only [ἃ,Ϛ,min_sub_sub_right,sub_le_sub_iff_right]
  by_cases d:(ϗ ω (Ŵ p.1 p.2 x) (Ŵ p.1 p.2 y):ℝ)≤ ϗ ω (Ŵ p.1 p.2 y) (Ŵ p.1 p.2 z)
  · rw [max_eq_right d] at hm'; exact (min_le_right _ _).trans (by nlinarith)
  · rw [max_eq_left (le_of_not_ge d)] at hm'; exact (Ŋ _ _).trans (by nlinarith)
end
section
variable (Z:P→ K) (hZ:ψ Z)
include hZ
def ὅ (v:ℓ K) (ω:Ϲ):Prop :=
  ∀ x y z:P,x≠ y→ y≠ z→ x≠ z →
    min (ἃ ω ((ũ v) (Z x)) ((ũ v) (Z y)))
      (ἃ ω ((ũ v) (Z y)) ((ũ v) (Z z))) ≤
        ἃ ω ((ũ v) (Z x)) ((ũ v) (Z z))
omit [υ P] [χ P] [Β K] in
lemma Ἀ (v:ℓ K) {x y:P} (a:x≠ y) :
    (ũ v) (Z x)≠ (ũ v) (Z y) :=
  λ b↦ a (hZ (v.embedding.injective b))
omit [χ P] [Β K] in
lemma 𝒝 (v:ℓ K):Ρ {ω | ὅ Z v ω}:=by
  simp only [ὅ,ofPred_forall]
  apply ĭ
  intro x
  apply ĭ
  intro y
  apply ĭ
  intro z
  apply ĭ
  intro c
  apply ĭ
  intro a
  apply ĭ
  intro b
  exact measurableSet_le
    ((Ὑ (Ἀ Z hZ v c)).min
      (Ὑ (Ἀ Z hZ v a)))
    (Ὑ (Ἀ Z hZ v b))
omit [χ P] [Β K] in
lemma Ᾱ (v:ℓ K):∀ᵐ ω ∂Ź,ὅ Z v ω:=by
  simp only [ὅ,Filter.eventually_all]
  intro x y z c a b
  exact ℷ (Ἀ Z hZ v c)
    (Ἀ Z hZ v a) (Ἀ Z hZ v b)
instance TH (v:ℓ K) (ω:Ϲ):Decidable (ὅ Z v ω) :=
  Classical.propDecidable _
def Ų (v:ℓ K) (ω:Ϲ):Γ P where
  v x y:=if ὅ Z v ω∧ x≠ y then ἃ ω ((ũ v) (Z x)) ((ũ v) (Z y)) else 0
  symm x y:=by
    by_cases h:ὅ Z v ω
    · by_cases a:x= y
      · subst y
        rfl
      · simp [h,a,ŉ a,Å]
    · simp [h]
  ὾ x y z a hyz hxz:=by
    by_cases h:ὅ Z v ω
    · simpa [h,a,hyz,hxz] using h x y z a hyz hxz
    · simp [h]
omit [Β K] in
lemma ὖ (v:ℓ K) {x y:P} (a:x≠ y) :
    (λ ω↦(Ų Z v ω).v x y) =ᵐ[Ź]
      (λ ω↦ ἃ ω ((ũ v) (Z x)) ((ũ v) (Z y))):=by
  filter_upwards [Ᾱ Z hZ v] with ω h
  simp [Ų,h,a]
omit [Β K] in
lemma ἤ (v:ℓ K) (x y:P) :
    ϕ (λ ω↦(Ų Z v ω).v x y):=by
  by_cases a:x= y
  · subst y
    simp [Ų]
  · simpa [Ų,a] using (Ὑ (Ἀ Z hZ v a)).ite
      (𝒝 Z hZ v) (ħ:ϕ (λ _:Ϲ↦À))
omit [Β K] in
lemma ϰ (v:ℓ K) (x y:P) :
    Ť (λ ω↦(Ų Z v ω).v x y) Ź:=by
  by_cases a:x= y
  · subst y
    simp [Ų]
  · have b:=(Ἧ (Ἀ Z hZ v a)).sub
      (Ģ (log ‖(ũ v) (Z x) - (ũ v) (Z y)‖))
    have c:(λ ω↦ ϙ ω ((ũ v) (Z x)) ((ũ v) (Z y)) -
        log ‖(ũ v) (Z x) - (ũ v) (Z y)‖) =
        (λ ω↦ ἃ ω ((ũ v) (Z x)) ((ũ v) (Z y))):=by
      funext ω
      simp [ϙ,add_sub_cancel_right]
    change Ť (λ ω↦ ϙ ω ((ũ v) (Z x)) ((ũ v) (Z y)) -
        log ‖(ũ v) (Z x) - (ũ v) (Z y)‖) Ź at b
    rw [c] at b
    exact b.congr (ὖ Z hZ v a).symm
lemma ℰ (v:ℓ K) (x y:P) (a:x≠ y) :
    (∫ ω,(Ų Z v ω).v x y ∂Ź) = -log (v (Z x-Z y))+ Ὓ:=by
  rw [ğ (ὖ Z hZ v a)]
  have b:=⅁ (Ἀ Z hZ v a)
  have c:=(ϰ Z hZ v x y).congr (ὖ Z hZ v a)
  simp [ϙ] at b
  rw [Ĝ c (Ģ _)] at b
  simp at b
  rw [← map_sub,ł] at b
  grind
def Ž (v:Α K):Γ P where
  v x y:=if x= y then 0 else -log (v (Z x-Z y))
  symm x y:=by
    by_cases a:x= y
    · subst y
      rfl
    · simp only [a,ŉ a,reduceIte]
      rw [← neg_sub (Z x) (Z y),map_neg_eq_map]
  ὾ x y z a hyz hxz:=by
    simp only [a,hyz,hxz,reduceIte]
    exact ⅀ v (hZ.ne a) (hZ.ne hyz) (hZ.ne hxz)
abbrev ℯ:={p:P × P // p.1≠ p.2}
def Ϩ:σ (Α K) :=
  (𝒯 (λ p:ℯ (P:=P)↦ Z p.1.1 - Z p.1.2)
    (λ p↦ Ŀ (hZ.ne p.2))).toFinset
omit [χ P] in
lemma 𝒥 (v:Α K):v∈ Ϩ Z hZ↔∃ x y,x≠ y∧ v (Z x-Z y)≠1:=by simp[Ϩ]
lemma ⅅ (x y:P) (a:x≠ y) :
    (∑ v∈ Ϩ Z hZ,(Ž Z hZ v).v x y) =
      ∑ᶠ v:Α K,-log (v (Z x-Z y)):=by
  simp only [Ž,a,reduceIte]
  symm
  apply finsum_eq_sum_of_support_subset
  intro v b
  apply (𝒥 Z hZ v).mpr
  refine ⟨x,y,a,?_⟩
  exact λ c↦ b (by simp [c])
def S (x:P):ℝ :=
  (∑ v:ℓ K,ϟ v*∫ ω,(Ų Z v ω).Ů x ∂Ź) +
    (Ũ K:ℝ)⁻¹*∑ v∈ Ϩ Z hZ,(Ž Z hZ v).Ů x
def L (x y:P) (a:x≠ y):ℝ :=
  (∑ v:ℓ K,ϟ v*∫ ω,(Ų Z v ω).ϧ x y a ∂Ź) +
    (Ũ K:ℝ)⁻¹*∑ v∈ Ϩ Z hZ,(Ž Z hZ v).ϧ x y a
def M:ℝ :=
  (∑ v:ℓ K,ϟ v*∫ ω,(Ų Z v ω).M ∂Ź) +
    (Ũ K:ℝ)⁻¹*∑ v∈ Ϩ Z hZ,(Ž Z hZ v).M
lemma ℡ (Ţ:2≤ card P) (x y:P) (a:x≠ y) :
    L Z hZ x y a= Ὓ - M Z hZ+ S Z hZ x+ S Z hZ y:=by
  have c:(∑ v:ℓ K,ϟ v *
      (∫ ω,(Ų Z v ω).M ∂Ź)) +
      (∑ v:ℓ K,ϟ v *
      (∫ ω,(Ų Z v ω).ϧ x y a ∂Ź)) -
      (∑ v:ℓ K,ϟ v *
      (∫ ω,(Ų Z v ω).Ů x ∂Ź)) -
      (∑ v:ℓ K,ϟ v *
      (∫ ω,(Ų Z v ω).Ů y ∂Ź)) =
      (∑ v:ℓ K,ϟ v*(-log (v (Z x-Z y))))+ Ὓ:=by
    rw [← ÿ,← sum_sub_distrib,← sum_sub_distrib]
    have f:∀ v:ℓ K,
        ϟ v*(∫ ω,(Ų Z v ω).M ∂Ź) +
        ϟ v*(∫ ω,(Ų Z v ω).ϧ x y a ∂Ź) -
        ϟ v*(∫ ω,(Ų Z v ω).Ů x ∂Ź) -
        ϟ v*(∫ ω,(Ų Z v ω).Ů y ∂Ź) =
        ϟ v*(-log (v (Z x-Z y)))+ ϟ v* Ὓ:=by
      intro v
      have e:=Γ.𝒲 (Ų Z v) (ἤ Z hZ v)
        (ϰ Z hZ v) Ţ x y a
      rw [ℰ Z hZ v x y a] at e
      linear_combination -ϟ v* e
    simp_rw [f]
    rw [ÿ,← Ă,ᾕ,Œ]
  have d:(∑ v∈ Ϩ Z hZ,(Ž Z hZ v).M) +
      (∑ v∈ Ϩ Z hZ,(Ž Z hZ v).ϧ x y a) -
      (∑ v∈ Ϩ Z hZ,(Ž Z hZ v).Ů x) -
      (∑ v∈ Ϩ Z hZ,(Ž Z hZ v).Ů y) =
      ∑ᶠ v:Α K,-log (v (Z x-Z y)):=by
    rw [← ⅅ Z hZ x y a,← ÿ,
      ← sum_sub_distrib,← sum_sub_distrib]
    exact ē rfl λ v _↦ ((Ž Z hZ v).ὴ Ţ x y a).symm
  have b:=𝓆 (Z x-Z y) (Ŀ (hZ.ne a))
  dsimp only [L,M,S]
  linear_combination c+(Ũ K:ℝ)⁻¹* d+ b
lemma Ὺ (x:P):0≤ S Z hZ x:=by
  apply Ç
  · exact Ą (λ v _↦ Å (῞ v)
      (Ġ (λ ω↦(Ų Z v ω).Ἂ x)))
  · exact Å (by positivity) (Ą (λ v _↦(Ž Z hZ v).Ἂ x))
end
namespace Γ
variable (d:Γ P)
def count (r:ℝ) (C:σ P):ℝ:=(d.Ὣ r).count C
def ū (C:σ P):ℝ:=if 2≤ #C then ∫ r,d.count r C else 0
lemma ℹ (m:Multiset (σ P)) (f:ŕ P) :
    (m.map f).sum=∑ C,(m.count C:ℝ)* f C:=by
  induction m using Multiset.induction_on with
  | empty=> simp
  | @cons a m ih =>
      simp only [Multiset.map_cons,Multiset.sum_cons,ih,Multiset.count_cons]
      simp_rw [Nat.cast_add,add_mul]
      rw [ÿ]
      simp [add_comm]
lemma ᾄ (f:ŕ P) (r:ℝ) :
    d.ἀ f r=∑ C,d.count r C* f C:=ℹ _ _
lemma ᾗ (r:ℝ) (C:σ P):0≤ d.count r C:=Ł _
lemma ℊ (r:ℝ) (C:σ P) (x y:P) (b:x∈ C) (a:y∈ C) :
    d.count r C≤ d.ἁ r x y:=by
  rw [ἁ,d.ᾄ]
  calc
    d.count r C= d.count r C*(if x∈ C∧ y∈ C then (1:ℝ) else 0):=by simp [b,a]
    _≤ _:=single_le_sum (f:=λ D↦ d.count r D*(if x∈ D∧ y∈ D then Á else 0)) (λ D _↦ Å (d.ᾗ r D) (by grind)) (mem_univ C)
lemma ⅈ (C:σ P):ϕ (λ r↦ d.count r C):=by
  let F:σ (σ P) × σ (σ P)→ ℝ:=λ a ↦
    (((a.1.filter (λ D↦¬card P<2*#D)).val +
       a.2.val.map (λ D↦ Dᶜ)).count C:ℝ)
  have b:ϕ (λ r↦ F (d.Χ r,d.ſ r)) :=
    (ī F).comp (d.Ὲ.prodMk d.ὶ)
  change ϕ (λ r↦ F (d.Χ r,d.ſ r))
  exact b
lemma ῎ (Ţ:2≤ card P) (C:σ P) (e:2≤ #C) :
    Ť (λ r↦ d.count r C):=by
  obtain ⟨x,c,y,b,a⟩:=one_lt_card.mp e
  apply (d.ᾏ Ţ x y a).mono' (d.ⅈ C).aestronglyMeasurable
  filter_upwards with r
  simpa [É,Ô (d.ᾗ r C)] using d.ℊ r C x y c b
lemma Bf (C:σ P):0≤ d.ū C:=by
  unfold ū
  split_ifs
  · exact Ġ (λ r↦ d.ᾗ r C)
  · rfl
lemma ℼ (C:σ P) (a:#C≤1):d.ū C=0:=by
  simp [ū,show ¬2≤ #C by omega]
lemma ℁ (Ţ:2≤ card P) (C:σ P) (x y:P)
    (a:x≠ y) (c:x∈ C) (b:y∈ C) :
    d.ū C≤ d.ϧ x y a:=by
  have e:2≤ #C:=one_lt_card.mpr ⟨x,c,y,b,a⟩
  rw [ū,ŋ e,ϧ]
  exact Ğ (d.῎ Ţ C e) (d.ᾏ Ţ x y a)
    (λ r↦ d.ℊ r C x y c b)
lemma ὺ (Ţ:2≤ card P) (f:ŕ P)
    (c:∀ C,#C≤1→ f C=0) :
    (∫ r,d.ἀ f r)=∑ C,d.ū C* f C:=by
  have b (C:σ P):Ť (λ r↦ d.count r C* f C):=by
    by_cases a:2≤ #C
    · exact (d.῎ Ţ C a).mul_const _
    · simp [c C (by omega)]
  simp_rw [d.ᾄ]
  rw [ę _ (λ C _↦ b C)]
  apply ē rfl
  intro C _
  by_cases a:2≤ #C
  · simp [ū,a,ě]
  · simp_all
lemma ᾁ (Ţ:2≤ card P) (x y:P) (a:x≠ y) :
    (∑ C,d.ū C*(if x∈ C∧ y∈ C then Á else 0)) =
      d.ϧ x y a:=by
  symm
  apply d.ὺ Ţ
  intro C f
  have e:¬(x∈ C∧ y∈ C):=by
    rintro ⟨c,b⟩
    have:=one_lt_card.mpr ⟨x,c,y,b,a⟩
    omega
  simp [e]
section
variable {Ω:Type} [ϑ Ω] (D:Ω→ Γ P)
    (hD:∀ x y,ϕ (λ ω↦(D ω).v x y))
include hD
lemma 𝒨 (C:σ P) :
    ϕ (λ p:Ω × ℝ↦(D p.1).count p.2 C):=by
  let F:σ (σ P) × σ (σ P)→ ℝ:=λ a ↦
    (((a.1.filter (λ E↦¬card P<2*#E)).val +
       a.2.val.map (λ E↦ Eᶜ)).count C:ℝ)
  have b:ϕ (λ p:Ω×ℝ↦((D p.1).Χ p.2,(D p.1).ſ p.2)) :=
    (῟ (P:=P) (Ω:=Ω×ℝ) (λ p:Ω×ℝ↦ D p.1)
      (λ x y↦(hD x y).comp ĩ) Prod.snd Ī).prodMk
    (ΰ (P:=P) (Ω:=Ω×ℝ) (λ p:Ω×ℝ↦ D p.1)
      (λ x y↦(hD x y).comp ĩ) Prod.snd Ī)
  have c:ϕ (λ p:Ω×ℝ↦ F ((D p.1).Χ p.2,(D p.1).ſ p.2)) :=
    (ī F).comp b
  change ϕ (λ p:Ω×ℝ↦ F ((D p.1).Χ p.2,(D p.1).ſ p.2))
  exact c
lemma 𝒡 (C:σ P):ϕ (λ ω↦(D ω).ū C):=by
  unfold ū
  split_ifs with a
  · exact (𝒨 D hD C).stronglyMeasurable.integral_prod_right.measurable
  · exact ħ
lemma ᾎ {μ:ϱ Ω}
    (f:∀ x y,Ť (λ ω↦(D ω).v x y) μ)
    (Ţ:2≤ card P) (C:σ P) :
    Ť (λ ω↦(D ω).ū C) μ:=by
  by_cases b:2≤ #C
  · obtain ⟨x,e,y,c,a⟩:=one_lt_card.mp b
    apply (℧ D hD f Ţ x y a).mono'
      (𝒡 D hD C).aestronglyMeasurable
    filter_upwards with ω
    simpa only [É,Ô ((D ω).Bf C)] using
      (D ω).℁ Ţ C x y a e c
  · simp only [ū,b,reduceIte]
    exact ģ
lemma 𝒮 {μ:ϱ Ω}
    (b:∀ x y,Ť (λ ω↦(D ω).v x y) μ)
    (Ţ:2≤ card P) (x y:P) (a:x≠ y) :
    (∑ C,(∫ ω,(D ω).ū C ∂μ)*(if x∈ C∧ y∈ C then Á else 0)) =
      ∫ ω,(D ω).ϧ x y a ∂μ:=by
  simp_rw [← ě]
  rw [← ę _ (λ C _↦(ᾎ D hD b Ţ C).mul_const _)]
  exact ğ (Ĺ (λ ω↦(D ω).ᾁ Ţ x y a))
end
end Γ
section
def ŭ (B:σ P) (x:P):ℝ:=if x∈B then 1/ #B else 0
def ΢ (B:σ P) (x y:P):ℝ:=if x∈B∧y∈B∧x≠y then 1/((#B:ℝ)*(#B-1)) else 0
lemma ϳ (B:σ P) (a:B.Nonempty):∑ x,ŭ B x=1:=by simp [ŭ]; field_simp
lemma Ἡ (B:σ P) (d:2≤ #B) (x:P):∑ y,΢ B x y=ŭ B x:=by
  classical
  by_cases b:x∈B
  · have f:(#B:ℝ)≠0:=by exact_mod_cast (by omega:#B≠0)
    have e:(#B:ℝ)-1≠0:=by
      have:(2:ℝ)≤ #B:=by exact_mod_cast d
      linarith
    have c y:΢ B x y=if y∈B.erase x then 1/((#B:ℝ)*(#B-1)) else 0:=by simp only [΢,b,true_and,mem_erase,ne_comm (a:=y),and_comm]
    simp_rw [c]
    simp only [ė,Ď,ĕ,ŀ,ċ b]
    rw [Nat.cast_sub (by omega)]; simp only [Nat.cast_one,ŭ,b,reduceIte]; field_simp
  · simp [΢,ŭ,b]
omit [υ P] in
lemma έ (B:σ P) (x y:P):΢ B x y=΢ B y x:=by grind [΢]
omit [υ P] in
lemma ῂ (B:σ P) (x:P):΢ B x x=0:=by simp [΢]
def Ÿ (B C:σ P):ℝ:=∑ x∈C,∑ y∈C,΢ B x y
def Ŭ (B C:σ P):ℝ:=(#(B∩C):ℝ)/ #B
omit [υ P] in
lemma Ἣ (B C:σ P):∑ x∈C,ŭ B x=Ŭ B C:=by simp only [ŭ,ė,ĕ,ŀ,mul_one_div,Ŭ,Finset.inter_comm]
omit [υ P] in
lemma ᾨ (B C:σ P):Ÿ B C=(#(B∩C):ℝ)*(#(B∩C)-1)/((#B:ℝ)*(#B-1)):=by
  classical
  unfold Ÿ ΢
  rw [←sum_product C C (λ a:P × P↦ if a.1∈B∧a.2∈B∧a.1≠a.2 then 1/((#B:ℝ)*(#B-1)) else 0),←Ė,
    show (C ×ˢ C).filter (λ a↦ a.1∈B∧a.2∈B∧a.1≠a.2)=(B∩C).offDiag by ext ⟨x,y⟩; simp [mem_offDiag]; tauto,
    ĕ,ŀ,offDiag_card,←Nat.mul_sub_one]
  by_cases b:#(B∩C)=0
  · simp [b]
  · rw [Nat.cast_mul,Nat.cast_sub (by omega),Nat.cast_one]; ring
omit [υ P] in
lemma ἑ (B C:σ P):0≤ Ŭ B C:=by unfold Ŭ; positivity
omit [υ P] in
lemma ὡ (B C:σ P):Ŭ B C≤ 1:=div_le_one_of_le₀ (by exact_mod_cast Ċ (inter_subset_left (s₂:=C))) (Ł _)
omit [υ P] in
lemma ἰ (B C:σ P):0≤ Ÿ B C:=Ą λ x _↦ Ą λ y _↦ by
  unfold ΢; split_ifs with h
  · have:(2:ℝ)≤ #B:=by exact_mod_cast one_lt_card.mpr ⟨x,h.1,y,h.2.1,h.2.2⟩
    have:0≤ (#B:ℝ)-1:=by linarith
    positivity
  · rfl
lemma № (n m:ℝ) (e:2≤ m) (d:m≤ n):(1/2)*(m/n)^2≤ m*(m-1)/(n*(n-1))∧m*(m-1)/(n*(n-1))≤ (m/n)^2:=by
  have Ţ:0< n:=by linarith
  have a:0< n-1:=by linarith
  have b:m/(2*n)≤ (m-1)/(n-1):=(ï (by positivity) a).mpr (by nlinarith [Å Ţ.le (show 0≤ m-2 by linarith)])
  have c:(m-1)/(n-1)≤ m/n:=(ï a Ţ).mpr (by nlinarith)
  rw [show m*(m-1)/(n*(n-1))=(m/n)*((m-1)/(n-1)) by field_simp]
  exact ⟨by calc (1/2)*(m/n)^2=(m/n)*(m/(2*n)):=by ring
               _≤ _:=Ã b (Æ (by linarith) Ţ.le),by nlinarith [Æ (by linarith:0≤ m) Ţ.le]⟩
lemma ύ (C:σ P) (a:2≤ #C):(1/2)*(Ŭ ĳ C)^2≤ Ÿ ĳ C∧Ÿ ĳ C≤ (Ŭ ĳ C)^2:=by
  rw [ᾨ]; simp only [Ŭ,Ď,Č]; exact № _ _ (by exact_mod_cast a) (by exact_mod_cast č C)
omit [υ P] in
lemma ᾱ (B C:σ P) (c:#C≤ 1):Ÿ B C=0:=Ĕ λ x b↦ Ĕ λ y a↦ by rw [card_le_one.mp c x b y a,ῂ]
lemma Έ (w:I→ ℝ) (B:I→ σ P) (C:σ P) (M:ℝ) (a:∀ x,(∑ i,w i*ŭ (B i) x)≤ M*ŭ ĳ x):
    (∑ i,w i*Ŭ (B i) C)≤ M*Ŭ ĳ C:=by simp_rw [←Ἣ,ā]; rw [ą]; exact Ē λ x _↦ a x
def ϋ (w:I→ ℝ) (B:I→ σ P) (T:ℝ) (D:σ P):ℝ:=
  if T< #D then ∑ i,w i*(Ŭ (B i) D-Ŭ ĳ D)^2 else (1/2)*∑ i,w i*(if 2/(#(B i):ℝ)≤ Ŭ (B i) D then (Ŭ (B i) D)^2 else 0)
lemma ῠ (w:I→ ℝ) (B:I→ σ P) (T:ℝ) (d:1≤ T) (e:∀ i,2≤ #(B i)) (D:σ P) (a:#D≤ 1):ϋ w B T D=0:=by
  have c:(#D:ℝ)≤ T:=(by exact_mod_cast a:(#D:ℝ)≤ 1).trans d
  have b i:¬2/(#(B i):ℝ)≤ Ŭ (B i) D:=not_le.mpr ((div_lt_div_iff_of_pos_right (by have:=e i; positivity:0< (#(B i):ℝ))).mpr
    (by have f:(#(B i∩D):ℝ)≤ 1:=by exact_mod_cast (Ċ inter_subset_right).trans a
        linarith))
  simp [ϋ,not_lt.mpr c,b]
end
section
variable (Z:P→ K) (hZ:ψ Z)
def Ἔ (C:σ P):ℝ:=(∑ v:ℓ K,ϟ v*∫ ω,(Ų Z v ω).ū C ∂ Ź)+(Ũ K:ℝ)⁻¹*∑ v∈Ϩ Z hZ,(Ž Z hZ v).ū C
lemma ℀ (C:σ P):0≤ Ἔ Z hZ C:=Ç (Ą λ v _↦ Å (῞ v) (Ġ λ ω↦ (Ų Z v ω).Bf C)) (Å (by positivity) (Ą λ v _↦ (Ž Z hZ v).Bf C))
lemma ℋ (Ţ:2≤ card P) (x y:P) (a:x≠y):(∑ C,Ἔ Z hZ C*(if x∈C∧y∈C then (1:ℝ) else 0))=L Z hZ x y a:=by
  simp only [Ἔ,add_mul,ÿ,Ă,ő,L]
  rw [←ā]
  congr 1
  · rw [ą]; exact ē rfl λ v _↦ by rw [←ā,Γ.𝒮 (Ų Z v) (ἤ Z hZ v) (ϰ Z hZ v) Ţ x y a]
  · congr 1
    rw [ą]
    exact ē rfl λ v _↦ (Ž Z hZ v).ᾁ Ţ x y a
end
def ű (m:ŕ P) (f:ŕ P):ℝ:=∑ C,m C*f C
def ϭ (m:ŕ P) (x y:P):ℝ:=ű m (λ C↦ if x∈C∧y∈C then 1 else 0)
def ὑ (B:σ P) (x y:P):ℝ:=if x∈B∧x≠y then (if y∈B then 1/((ń P)*(#B-1)) else 1/((ń P)* #B)) else 0
def Ἇ (B:σ P) (x y:P):ℝ:=΢ B x y-2*ὑ B x y+΢ ĳ x y
def ὞ (B C:σ P):ℝ:=∑ x∈C,∑ y∈C,ὑ B x y
def Ἢ (B C:σ P):ℝ:=Ÿ B C-2*὞ B C+Ÿ ĳ C
lemma ⅋ (m:ŕ P) (hm:∀ C,0≤ m C) (b:ℝ) (S:P→ ℝ) (hL:∀ x y,x≠y→ ϭ m x y=b+S x+S y)
    (w:I→ ℝ) (B:I→ σ P) (T M ε τ:ℝ) (hw:∀ i,0≤ w i) (hW:(∑ i,w i)≤ 1)
    (hT:1≤ T) (hM:0≤ M) (hε:0≤ ε) (hτ:0< τ) (g:τ*card P≤ T)
    (e:∀ i,2≤ #(B i)) (G:∀ i,1/((#(B i):ℝ)-1)≤ ε) (Ţ:1/((ń P)-1)≤ ε)
    (U:∀ x,(∑ i,w i*ŭ (B i) x)≤ M*ŭ ĳ x):
    ű m (ϋ w B T)≤ (2*ε*(M+1)/τ)*ű m (Ÿ ĳ)+4*M*ű m (λ C↦ if (#C:ℝ)≤ T then Ÿ ĳ C else 0):=by
  have J (r:ℝ) (f:ŕ P):(∑ C,m C*(r*f C))=r*ű m f:=by simp [ű,ā]; exact ē rfl λ _ _↦ by ring
  have t (B:σ P) (a:2≤ #B) x y:ὑ B x y=(#B:ℝ)/card P*΢ B x y+ŭ B x/card P*(if y∈B then 0 else 1):=by
    have G:(#B:ℝ)≠0:=by positivity
    have d:2≤ card P:=a.trans (č B)
    have hn':(ń P)≠0:=by exact_mod_cast (by omega:card P≠0)
    have hk1:(#B:ℝ)-1≠0:=by
      have:(2:ℝ)≤ #B:=by exact_mod_cast a
      linarith
    by_cases Z:x∈B <;> by_cases E:y∈B <;> by_cases hxy:x=y <;> simp [ὑ,΢,ŭ,Z,E,hxy] <;> field_simp
  have q (B C:σ P) (a:2≤ #B):Ÿ B C=(Ŭ B C)^2-Ŭ B C*(1-Ŭ B C)/((#B:ℝ)-1):=by
    have G:(#B:ℝ)≠0:=by positivity
    have hk1:(#B:ℝ)-1≠0:=by
      have:(2:ℝ)≤ #B:=by exact_mod_cast a
      linarith
    rw [ᾨ,Ŭ]
    field_simp
    ring
  have Q (B C:σ P) (a:2≤ #B):὞ B C=Ŭ ĳ C*Ŭ B C-(#B:ℝ)/card P*(Ŭ B C*(1-Ŭ B C)/((#B:ℝ)-1)):=by
    have G:(#B:ℝ)≠0:=by positivity
    have hPs:(∑ y∈C,if y∈B then À else 1)=(#C:ℝ)-#(B∩C):=by
      rw [show (∑ y∈C,if y∈B then (0:ℝ) else 1)=∑ y∈C,if y∉B then (1:ℝ) else 0 from ē rfl λ y _↦ by split_ifs <;> rfl,
        ←Ė,show C.filter (λ y↦ y∉B)=C\B by ext y; simp]
      simp [card_sdiff,Nat.cast_sub (Ċ inter_subset_right)]
    have hOY:὞ B C=(#B:ℝ)/card P*Ÿ B C+Ŭ B C/card P*((#C:ℝ)-#(B∩C)):=by
      unfold ὞
      simp_rw [t B a,ÿ,←ā,hPs,←Ă,←ă,Ἣ B C]
      rfl
    rw [hOY,q B C a]
    simp [Ŭ]
    field_simp
    ring
  have hQD (B:σ P) (a:2≤ #B):ű m (Ἢ B)=0:=by
    have d:2≤ card P:=a.trans (č B)
    have X:2≤ #(ĳ:σ P):=by simpa using d
    have hn':(ń P)≠0:=by exact_mod_cast (by omega:card P≠0)
    have hRW x:∑ y,ὑ B x y=ŭ B x:=by
      have R:(∑ y:P,if y∈B then À else 1)=card P-(#B:ℝ):=by
        simp_rw [show ∀ y:P,(if y∈B then (0:ℝ) else 1)=if y∈Bᶜ then 1 else 0 by intro y; simp]
        simp only [ė,Ď,ĕ,ŀ,œ,card_compl,Nat.cast_sub (č B)]
      simp_rw [t B a,ÿ,←ā,Ἡ B a,R]
      field_simp
      ring
    have hOq y:∑ x,ὑ B x y=1/card P:=by
      have G:(#B:ℝ)≠0:=by positivity
      simp_rw [t B a,ÿ,←ā,έ B _ y,Ἡ B a,←Ă,←ă,ϳ B (ĉ (by omega))]
      by_cases E:y∈B <;> simp [ŭ,E]; field_simp
    have N x:(∑ y,Ἇ B x y)=1/card P-ŭ B x:=by
      simp_rw [Ἇ,ÿ,Ā,←ā,Ἡ B a,hRW,Ἡ ĳ X]
      simp only [ŭ,mem_univ,reduceIte,Č]
      ring
    have hRv y:(∑ x,Ἇ B x y)=ŭ B y-1/card P:=by
      simp_rw [Ἇ,ÿ,Ā,←ā,hOq,έ B _ y,έ ĳ _ y,Ἡ B a,Ἡ ĳ X]
      simp [ŭ]
      ring
    have he:ű m (Ἢ B)=∑ x,∑ y,Ἇ B x y*ϭ m x y:=by
      have hMQ C:Ἢ B C=∑ x,∑ y,Ἇ B x y*(if x∈C∧y∈C then Á else 0):=by
        simp [Ἢ,Ÿ,὞,Ἇ,ÿ,ā,mul_ite,ite_and,sum_ite_irrel]
      simp_rw [ű,hMQ,ā]
      rw [ą]
      refine ē rfl λ x _↦ ?_
      rw [ą]
      refine ē rfl λ y _↦ ?_
      simp [ϭ,ű,ā]; exact ē rfl λ _ _↦ by split_ifs <;> ring
    rw [he]; simp_rw [show ∀ x y,Ἇ B x y*ϭ m x y=Ἇ B x y*(b+S x+S y) by intro x y; by_cases h:x=y; subst y; simp [Ἇ,ῂ,ὑ]; rw [hL x y h],ō,ÿ]
    have c:(∑ x,∑ y,Ἇ B x y)=0:=by simp_rw [N,Ā]; rw [ϳ B (ĉ (by omega))]; simp [hn']
    rw [show (∑ x,∑ y,Ἇ B x y*b)=(∑ x,∑ y,Ἇ B x y)*b by simp_rw [Ă],c,Ő,ŗ,
      show (∑ x,∑ y,Ἇ B x y*S x)=∑ x,(∑ y,Ἇ B x y)*S x by simp_rw [Ă],
      show (∑ x,∑ y,Ἇ B x y*S y)=∑ x,(∑ y,Ἇ B y x)*S x by rw [ą]; simp_rw [Ă],←ÿ]
    exact Ĕ λ x _↦ by rw [←add_mul,N,hRv]; ring
  have hOc (D:σ P):ϋ w B T D≤ (∑ i,w i*Ἢ (B i) D)+(2*ε*(M+1)/τ)*Ÿ ĳ D+4*M*(if (#D:ℝ)≤ T then Ÿ ĳ D else 0):=by
    have v:=Έ w B D M U
    have herr:0≤ (2*ε*(M+1)/τ)*Ÿ ĳ D:=Å (Æ (Å (Å (by norm_num) hε) (by linarith)) hτ.le) (ἰ _ _)
    by_cases z:T< (#D:ℝ)
    · have l:2≤ #D:=by exact_mod_cast (show 1< #D by exact_mod_cast hT.trans_lt z)
      have ha:τ≤ Ŭ ĳ D:=by simp [Ŭ]; exact (Ð (by exact_mod_cast (show 0< card P by have:=č D; omega))).mpr (g.trans z.le)
      have hPp i:(Ŭ (B i) D-Ŭ ĳ D)^2-ε*(Ŭ (B i) D+Ŭ ĳ D)≤ Ἢ (B i) D:=by
        have d:2≤ card P:=(e i).trans (č (B i))
        have X:2≤ #(ĳ:σ P):=by simpa using d
        have O (p k:ℝ) (F:0≤ p) (hp1:p≤ 1) (j:0< k-1) (he:1/(k-1)≤ ε):0≤ p*(1-p)/(k-1)∧p*(1-p)/(k-1)≤ ε*p:=
          ⟨by positivity,calc p*(1-p)/(k-1)≤ p/(k-1):=Ö (by nlinarith [ë p]) j.le
            _=p*(1/(k-1)):=by ring
            _≤ p*ε:=Ã he F
            _=_:=Ŕ _ _⟩
        have hkr:(2:ℝ)≤ #(B i):=by exact_mod_cast e i
        have hnr:(2:ℝ)≤ card P:=by exact_mod_cast d
        have F:=O (Ŭ (B i) D) (#(B i):ℝ) (ἑ _ _) (ὡ _ _) (by linarith) (G i)
        have ha':=O (Ŭ ĳ D) (ń P) (ἑ _ _) (ὡ _ _) (by linarith) Ţ
        have hNJ:Ἢ (B i) D=(Ŭ (B i) D-Ŭ ĳ D)^2+(2*(#(B i):ℝ)/card P-1)*(Ŭ (B i) D*(1-Ŭ (B i) D)/((#(B i):ℝ)-1))-Ŭ ĳ D*(1-Ŭ ĳ D)/((ń P)-1):=by
          unfold Ἢ
          rw [q (B i) D (e i),Q (B i) D (e i),q ĳ D X]
          simp
          ring
        rw [hNJ]; nlinarith [Å (by positivity:0≤ 2*(#(B i):ℝ)/card P) F.1]
      have hPz:(∑ i,w i*(Ŭ (B i) D-Ŭ ĳ D)^2)-ε*(M+1)*Ŭ ĳ D≤ ∑ i,w i*Ἢ (B i) D:=by
        have ų:(∑ i,w i*Ŭ (B i) D)+(∑ i,w i)*Ŭ ĳ D≤ (M+1)*Ŭ ĳ D:=by nlinarith [ἑ (ĳ:σ P) D]
        calc _≤ (∑ i,w i*(Ŭ (B i) D-Ŭ ĳ D)^2)-ε*((∑ i,w i*Ŭ (B i) D)+(∑ i,w i)*Ŭ ĳ D):=by nlinarith [Ã ų hε]
          _=∑ i,w i*((Ŭ (B i) D-Ŭ ĳ D)^2-ε*(Ŭ (B i) D+Ŭ ĳ D)):=by simp [ō,ā,Ă,sub_add_eq_sub_sub,←sum_sub_distrib]; exact ē rfl λ _ _↦ by ring
          _≤ _:=Ē λ i _↦ Ã (hPp i) (hw i)
      have c:Ŭ ĳ D≤ 2*Ÿ ĳ D/τ:=(Ð hτ).mpr (by nlinarith [(ύ D l).1,Ä ha (ἑ (ĳ:σ P) D)])
      have herr':=Ã c (show 0≤ ε*(M+1) by positivity)
      rw [show ε*(M+1)*(2*Ÿ ĳ D/τ)=(2*ε*(M+1)/τ)*Ÿ ĳ D by ring] at herr'
      simp [ϋ,z,not_le.mpr z]
      linarith
    · simp only [ϋ,z,reduceIte,not_lt.mp z]
      by_cases l:2≤ #D
      · have u i:(1/2)*(if 2/(#(B i):ℝ)≤ Ŭ (B i) D then (Ŭ (B i) D)^2 else 0)-2*Ŭ ĳ D*Ŭ (B i) D≤ Ἢ (B i) D:=by
          have hPA:(1/2)*(if 2/(#(B i):ℝ)≤ Ŭ (B i) D then (Ŭ (B i) D)^2 else 0)≤ Ÿ (B i) D:=by
            split_ifs with F
            · have j:0< (#(B i):ℝ):=by exact_mod_cast (by have:=e i; omega:0< #(B i))
              rw [ᾨ,Ŭ]; exact (№ _ _ ((div_le_div_iff_of_pos_right j).mp F) (by exact_mod_cast Ċ (inter_subset_left (s₂:=D)))).1
            · simpa [ŏ] using ἰ (B i) D
          have hMv:὞ (B i) D≤ Ŭ ĳ D*Ŭ (B i) D:=by
            rw [Q (B i) D (e i)]
            have hkr:(2:ℝ)≤ #(B i):=by exact_mod_cast e i
            have:=ἑ (B i) D; have:=ñ (ὡ (B i) D); have:0≤ (#(B i):ℝ)-1:=by linarith
            linarith [show 0≤ (#(B i):ℝ)/card P*(Ŭ (B i) D*(1-Ŭ (B i) D)/((#(B i):ℝ)-1)) by positivity]
          have:=ἰ (ĳ:σ P) D
          unfold Ἢ
          linarith
        have hs:=Ē (s:=ĳ) λ i _↦ Ã (u i) (hw i)
        rw [show (∑ i,w i*((1/2)*(if 2/(#(B i):ℝ)≤ Ŭ (B i) D then (Ŭ (B i) D)^2 else 0)-2*Ŭ ĳ D*Ŭ (B i) D))=
          (1/2)*(∑ i,w i*(if 2/(#(B i):ℝ)≤ Ŭ (B i) D then (Ŭ (B i) D)^2 else 0))-2*Ŭ ĳ D*(∑ i,w i*Ŭ (B i) D) by
          rw [ā,ā,←sum_sub_distrib]; exact ē rfl λ _ _↦ by ring] at hs
        nlinarith [Ã v (show 0≤ 2*Ŭ ĳ D by linarith [ἑ (ĳ:σ P) D]),Ã (ύ D l).1 (show 0≤ 4*M by linarith)]
      · have o:#D≤ 1:=by omega
        have Y i:¬2/(#(B i):ℝ)≤ Ŭ (B i) D:=not_le.mpr ((div_lt_div_iff_of_pos_right (by have:=e i; positivity:0< (#(B i):ℝ))).mpr
          (by have:(#(B i∩D):ℝ)≤ 1:=by exact_mod_cast (Ċ inter_subset_right).trans o
              linarith))
        have hNu i:὞ (B i) D=0:=Ĕ λ x Z↦ Ĕ λ y E↦ by rw [card_le_one.mp o x Z y E]; simp [ὑ]
        simp [Y,Ἢ,ᾱ _ _ o,hNu]
  have H:=Ē (s:=ĳ) λ C _↦ Ã (hOc C) (hm C)
  simp only [ō,ÿ] at H
  have Y:(∑ C,m C*∑ i,w i*Ἢ (B i) C)=0:=by simp_rw [ā]; rw [ą]; exact Ĕ λ i _↦ by rw [J,hQD _ (e i),ŏ]
  rw [Y,ŗ] at H
  simp only [←ō] at H
  change ű m (ϋ w B T)≤ _ at H
  simpa only [J] using H
section
variable (Š š:P→ K) (ţ:ψ Š) (Ū:ψ š)
def Ϫ (C:σ P):ℝ:=Ἔ Š ţ C+ Ἔ š Ū C
def ϴ (x:P):ℝ:=S Š ţ x+ S š Ū x
def ὜:ℝ:=2*Ὓ - M Š ţ - M š Ū
lemma Ἕ (C:σ P):0≤ Ϫ Š š ţ Ū C :=
  Ç (℀ Š ţ C) (℀ š Ū C)
lemma ῕ (x:P):0≤ ϴ Š š ţ Ū x :=
  Ç (Ὺ Š ţ x) (Ὺ š Ū x)
lemma ᾌ (Ţ:2≤ card P) (x y:P) (a:x≠ y) :
    ϭ (Ϫ Š š ţ Ū) x y =
      ὜ Š š ţ Ū+ ϴ Š š ţ Ū x+ ϴ Š š ţ Ū y:=by
  simp only [ϭ,ű,Ϫ,add_mul,ÿ]
  rw [ℋ Š ţ Ţ x y a,ℋ š Ū Ţ x y a,
    ℡ Š ţ Ţ x y a,℡ š Ū Ţ x y a]
  simp [὜,ϴ]
  ring
end
namespace Γ
variable (d:Γ P)
def Ϭ (x:P) (r:ℝ):Prop:=card P< 2*#(d.ŵ r x)
instance (x:P) (r:ℝ):Decidable (d.Ϭ x r):=Classical.propDecidable _
def Ἃ (y:P) (T:ℝ):σ P:=by classical exact (univ.filter (λ C↦∃ r:ℝ,C=d.ŵ r y∧(#C:ℝ)< T)).biUnion id
end Γ
def ů (p:P→ ℝ) (C:σ P):ℝ:=∑ y∈C,p y
omit [υ P] [χ P] in
lemma Bf {p:P→ ℝ} (a:∀ y,0≤ p y) (C:σ P):0≤ ů p C:=Ą λ y _↦ a y
lemma Ὗ (p:P→ ℝ) (C:σ P):ů p C=∑ y,if y∈C then p y else 0:=by simp [ů]
def Ἥ (d:Γ P) (p:P→ ℝ) (x:P) (T a r:ℝ):ℝ:=by classical exact if ¬d.Ϭ x r∧(#(d.ŵ r x):ℝ)< T∧ů p (d.ŵ r x)< a then ů p (d.ŵ r x) else 0
def Ἁ (d:Γ P) (p:P→ ℝ) (x:P) (r:ℝ):ℝ:=if ¬d.Ϭ x r then ů p (d.ŵ r x) else 0
omit [χ P] in
lemma Ί (d:Γ P) (Ţ:2≤ card P) (p:P→ ℝ) (g:∀ y,0≤ p y) (o:∑ y,p y=1) (x:P) (i:p x=0):Ť (Ἁ d p x):=by
  classical
  have k:ϕ (Ἁ d p x):=by
    let f (C:σ P):=if ¬card P< 2*#C then ů p C else 0
    rw [show Ἁ d p x=f∘(λ r↦ d.ŵ r x) by funext r; by_cases l:card P< 2*#(d.ŵ r x) <;> simp [Ἁ,f,Γ.Ϭ,l]]
    exact (ī f).comp (d.ᾆ x)
  refine Γ.ὼ k (a:=-d.ϐ) (b:=d.ϐ) (C:=1) (λ r↦ ?_) (λ r j↦ ?_)
  · rw [É,Ô (by unfold Ἁ; split_ifs <;> first | exact Bf g _ | rfl)]
    unfold Ἁ; split_ifs <;> first | (rw [←o]; exact Ĉ (subset_univ _) λ y _ _↦ g y) | norm_num
  · by_cases c:r≤ -d.ϐ
    · simp [Ἁ,show d.Ϭ x r by unfold Γ.Ϭ; rw [d.Ἷ c x,Č]; omega]
    · have e:d.ϐ< r:=by by_contra! h; exact j ⟨(not_le.mp c).le,h⟩
      simp only [Ἁ,d.ὲ e x,show ů p {x}=0 by simp [ů,i]]; split_ifs <;> rfl
omit [χ P] in
lemma ῔ (d:Γ P) (Ţ:2≤ card P) (p:P→ ℝ) (b:∀ y,0≤ p y) (h:∑ y,p y=1) (x:P) (c:p x=0) (T a:ℝ):Ť (Ἥ d p x T a):=by
  classical
  have e:ϕ (Ἥ d p x T a):=by
    let f (C:σ P):=if ¬card P< 2*#C∧(#C:ℝ)< T∧ů p C< a then ů p C else 0
    rw [show Ἥ d p x T a=f∘(λ r↦ d.ŵ r x) by funext r; by_cases g:card P< 2*#(d.ŵ r x) <;> simp [Ἥ,f,Γ.Ϭ,g,Nat.not_lt.mp]]
    exact (ī f).comp (d.ᾆ x)
  exact (Ί d Ţ p b h x c).mono' e.aestronglyMeasurable (Ĺ λ r↦ by unfold Ἥ Ἁ; split_ifs <;> simp_all [Ô (Bf b (d.ŵ r x)),Bf b])
lemma ⅃ (d c:Γ P) (Ţ:2≤ card P) (p:P→ ℝ) (j:∀ y,0≤ p y) (h1:∑ y,p y=1)
    (x:P) (N:p x=0) (h H T e:ℝ) (hH:0≤ H) (hlam:0≤ e) (X:e≤ 1/2):
    (∫ r,Ἥ d p x T e r)≤ 2*e*(∑ y,p y*∫ r,c.ἁ r x y)+2*e*H+(∑ y,p y*max (|d.v x y+c.v x y-h|-H) 0)+∑ y,p y*(if x∈(d.Ἃ y T).erase y then c.Ů y else 0):=by
  classical
  let Z:=sSup {r:ℝ | c.Ϭ x r}
  have hIM (r:ℝ):c.Ϭ x r↔r≤ Z:=by
    have hQr (t:ℝ):c.Ϭ x t↔∃ C:σ P,card P< 2*#C∧∀ y∈C,c.ύ t x y:=
      ⟨λ ž↦ ⟨c.ŵ t x,ž,λ y i↦ (c.ϫ t x y).mp i⟩,λ ⟨C,ų,hC⟩↦ by have:=Ċ (λ y i↦ (c.ϫ t x y).mpr (hC y i)); unfold Γ.Ϭ; omega⟩
    have hMp:IsClosed {t:ℝ | c.Ϭ x t}:=by
      simp_rw [hQr,ofPred_exists]
      refine isClosed_iUnion_of_finite λ C↦ ?_
      simp only [ofPred_and,ofPred_forall]
      refine IsClosed.inter (by grind) (isClosed_iInter λ y↦ isClosed_iInter λ _↦ ?_); by_cases g:x=y; simp [Γ.ύ,g]; simp [Γ.ύ,g,false_or]; exact isClosed_le continuous_id continuous_const
    have hlo:c.Ϭ x (-c.ϐ):=by unfold Γ.Ϭ; rw [c.Ἷ ň,Č]; omega
    have hbd:BddAbove {t:ℝ | c.Ϭ x t}:=⟨c.ϐ,λ t ž↦ c.ᾈ Ţ ⟨c.ŵ t x,(c.Ἓ t _).mpr ⟨c.Ὂ t x,ž⟩⟩⟩
    exact ⟨λ hr↦ le_csSup hbd hr,λ hr↦ by have:=Ċ (c.Ὦ hr x); have:c.Ϭ x Z:=hMp.csSup_mem ⟨-c.ϐ,hlo⟩ hbd; unfold Γ.Ϭ at *; omega⟩
  have hHf (r:ℝ) (z:P):c.Ϭ z r↔(c.ſ r).Nonempty∧z∈c.Ἒ r:=
    ⟨λ Y↦ have ų:=(c.Ἓ r _).mpr ⟨c.Ὂ r z,Y⟩; ⟨⟨_,ų⟩,by rw [c.ὐ ų]; exact c.ὂ r z⟩,
     λ ⟨⟨G,Ű⟩,hz⟩↦ by rw [c.ὐ Ű] at hz; obtain ⟨h1',h2'⟩:=(c.Ἓ r G).mp Ű; rwa [c.Ἠ h1' hz] at h2'⟩
  let q r:ℝ:=if c.Ϭ x (h-r-H)∧¬c.Ϭ x (h-r+H) then 1 else 0
  let o r:ℝ:=ů p (d.ŵ r x∪c.ŵ (h-r-H) x)ᶜ
  let Q r:ℝ:=ů p (d.ŵ r x∩c.ŵ (h-r+H) x)
  let R (t:ℝ):ℝ:=∑ y,p y*(if x∈(d.Ἃ y T).erase y then c.Τ t y else 0)
  have k (s:Set ℝ) (Y:Ρ s) (hf:volume s≠⊤):Integrable (s.indicator (1:ℝ→ ℝ)):=(ĵ Y).mpr (integrableOn_const hf)
  have l:q=(Set.Ico (h-H-Z) (h+H-Z)).indicator (1:ℝ→ ℝ):=funext λ r↦ by simp only [q,hIM,not_le,ř,Set.mem_Ico]; congr 1; exact propext ⟨by grind,by grind⟩
  have hOS:(∫ r,q r)=2*H:=by rw [l,Ĵ measurableSet_Ico]; simp only [Measure.real,Real.volume_Ico,û]; rw [show h+H-Z-(h-H-Z)=2*H by ring,max_eq_left (by linarith)]
  have hIP r:o r=∑ y,p y*(Ioo (d.v x y) (h-H-c.v x y)).indicator (1:ℝ→ ℝ) r:=by
    rw [show o r=ů p _ from rfl,Ὗ]; refine ē rfl λ y _↦ ?_
    by_cases g:x=y
    · subst y
      simp [N]
    · simp only [mem_compl,mem_union,Γ.ϫ,Γ.ύ,g,false_or,not_or,not_le,ř,Set.mem_Ioo]
      simp only [show (d.v x y< r∧c.v x y< h-r-H)↔d.v x y< r∧r< h-H-c.v x y by grind]; split_ifs <;> simp
  have hJg r:Q r=∑ y,p y*(Set.Icc (h+H-c.v x y) (d.v x y)).indicator (1:ℝ→ ℝ) r:=by
    rw [show Q r=ů p _ from rfl,Ὗ]; refine ē rfl λ y _↦ ?_
    by_cases g:x=y
    · subst y
      simp [N]
    · simp only [mem_inter,Γ.ϫ,Γ.ύ,g,false_or,ř,Set.mem_Icc]
      simp only [show (r≤ d.v x y∧h-r+H≤ c.v x y)↔h+H-c.v x y≤ r∧r≤ d.v x y by grind]; split_ifs <;> simp
  have hGi a b:=k (Ioo a b) measurableSet_Ioo (by rw [Real.volume_Ioo]; exact ø)
  have hFy a b:=k (Set.Icc a b) Ŝ (by rw [volume_Icc]; exact ø)
  have hHe:Ť o:=by rw [funext hIP]; exact Ę _ λ y _↦ (hGi _ _).const_mul _
  have hHI:Ť Q:=by rw [funext hJg]; exact Ę _ λ y _↦ (hFy _ _).const_mul _
  have hQT:(∫ r,o r+Q r)=∑ y,p y*max (|d.v x y+c.v x y-h|-H) 0:=by
    rw [Ĝ hHe hHI,funext hIP,funext hJg,ę _ λ y _↦ (hGi _ _).const_mul _,ę _ λ y _↦ (hFy _ _).const_mul _,←ÿ]
    refine ē rfl λ y _↦ by rw [Ě,Ě,Ĵ measurableSet_Ioo,Ĵ Ŝ,←ō]; simp [Measure.real,Real.volume_Ioo,volume_Icc,û]; grind
  have J y:Ť (λ t↦ p y*(if x∈(d.Ἃ y T).erase y then c.Τ t y else 0)):=Integrable.const_mul (by by_cases i:x∈(d.Ἃ y T).erase y; simpa only [i,ite_true] using c.Ὃ Ţ y; simp only [i,ite_false]; exact ģ) _
  have hKi:Ť R:=Ę _ λ y _↦ J y
  have hLW:(∫ r,R r)=∑ y,p y*(if x∈(d.Ἃ y T).erase y then c.Ů y else 0):=by
    dsimp [R]; rw [ę _ λ y _↦ J y]; exact ē rfl λ y _↦ by rw [Ě]; by_cases i:x∈(d.Ἃ y T).erase y <;> simp [i,Γ.Ů]
  have hPV r:Ἥ d p x T e r≤ 2*e*Ἁ c p x (h-r-H)+e*q r+(o r+Q r)+R (h-r+H):=by
    let A:=d.ŵ r x
    let B:=c.ŵ (h-r-H) x
    let C:=c.ŵ (h-r+H) x
    have h1a:0≤ o r:=Bf j _
    have h1b:0≤ Q r:=Bf j _
    have h1c:0≤ R (h-r+H):=Ą λ y _↦ Å (j y) (by split_ifs <;> first | exact (c.Ὅ _ y).1 | rfl)
    have h1d:0≤ Ἁ c p x (h-r-H):=by unfold Ἁ; split_ifs <;> first | exact Bf j _ | rfl
    have h1e:0≤ q r:=by dsimp [q]; split_ifs <;> norm_num
    unfold Ἥ; split_ifs with ha
    · obtain ⟨_,haT,haP⟩:=ha
      by_cases O:c.Ϭ x (h-r-H)
      · by_cases hg':c.Ϭ x (h-r+H)
        · have hQg:ů p (A\C)≤ R (h-r+H):=by
            rw [Ὗ]
            refine Ē λ y _↦ ?_
            by_cases i:y∈A\C
            · by_cases g:x=y
              · subst y
                simp [N]
              · obtain ⟨hyU,hyV⟩:=mem_sdiff.mp i
                have hJq:x∈d.Ἃ y T:=mem_biUnion.mpr ⟨d.ŵ r y,mem_filter.mpr ⟨mem_univ _,r,rfl,by rwa [←d.ᾋ ((d.ϫ r x y).mp hyU)]⟩,(d.ϫ r y x).mpr (d.Ῥ ((d.ϫ r x y).mp hyU))⟩
                have Ű:C∈c.ſ (h-r+H):=(c.Ἓ _ _).mpr ⟨c.Ὂ _ x,hg'⟩
                simp [i,mem_erase.mpr ⟨g,hJq⟩,Γ.Τ,show (c.ſ (h-r+H)).Nonempty from ⟨_,Ű⟩,show y∉c.Ἒ (h-r+H) by rwa [c.ὐ Ű]]
            · simp only [i,ite_false]; exact Å (j y) (by split_ifs <;> first | exact (c.Ὅ _ y).1 | rfl)
          have hRe:ů p A=ů p (A\C)+Q r:=by
            symm
            have hh:=sum_sdiff (f:=p) (inter_subset_left (s₁:=A) (s₂:=C))
            rwa [show A\(A∩C)=A\C by ext y; simp] at hh
          nlinarith
        · rw [show q r=1 by simp [q,O,hg']]; nlinarith
      · have hTp:1≤ ů p A+ů p B+o r:=by
          rw [←h1]
          have:=sum_compl_add_sum (A∪B) p
          have:=sum_union_inter (s₁:=A) (s₂:=B) (f:=p)
          have:=Bf j (A∩B)
          dsimp [o,ů,A,B] at *
          linarith
        have hRm:ů p A≤ 2*e*ů p B+o r:=by nlinarith [Bf j A,Bf j B,haP.le.trans X]
        rw [show Ἁ c p x (h-r-H)=ů p B by simp [Ἁ,O,B]]; nlinarith
    · positivity
  have E r:h-r-H=(h-H)-r:=by ring
  have D r:h-r+H=(h+H)-r:=by ring
  have w:Ť (λ r↦ 2*e*Ἁ c p x (h-r-H)):=by simp_rw [E]; exact ((integrable_comp_sub_left _ (h-H)).mpr (Ί c Ţ p j h1 x N)).const_mul _
  have u:Ť (λ r↦ e*q r):=(l ▸ k _ measurableSet_Ico (by rw [Real.volume_Ico]; exact ø)).const_mul _
  have U:=hHe.add hHI
  have hi₄:Ť (λ r↦ R (h-r+H)):=by simp_rw [D]; exact (integrable_comp_sub_left _ (h+H)).mpr hKi
  have hb:=Ğ (῔ d Ţ p j h1 x N T e) (((w.add u).add U).add hi₄) (λ r↦ by simpa [Ń] using hPV r)
  simp at hb
  have he₁:=Ĝ ((w.add u).add U) hi₄
  have he₂:=Ĝ (w.add u) U
  have he₃:=Ĝ w u
  simp at he₁ he₂ he₃
  rw [he₁,he₂,he₃,Ě,Ě] at hb
  simp_rw [E,D] at hb
  rw [integral_sub_left_eq_self,integral_sub_left_eq_self,hLW,hQT,hOS] at hb
  have hIK:(∫ r,Ἁ c p x r)≤ ∑ y,p y*∫ r,c.ἁ r x y:=by
    have F y:Ť (λ r↦ p y*c.ἁ r x y):=by by_cases g:x=y; subst y; simp [N]; exact (c.ᾏ Ţ x y g).const_mul _
    calc _≤ ∫ r:ℝ,∑ y,p y*c.ἁ r x y:=Ğ (Ί c Ţ p j h1 x N) (Ę _ λ y _↦ F y) λ r↦ by
            by_cases O:c.Ϭ x r
            · simp [Ἁ,O]
              exact Ą λ y _↦ Å (j y) (c.ὢ r x y).1
            · simp [Ἁ,O,not_false_eq_true]
              rw [Ὗ]
              refine Ē λ y _↦ ?_
              by_cases i:y∈c.ŵ r x
              · have Y:=(c.ϫ r x y).mp i
                have hKR:1≤ c.ἁ r x y:=by
                  rw [c.ὧ,ŋ Y]; by_cases he:(c.ſ r).Nonempty
                  · simp [Γ.Ἰ,Γ.Τ,he,show x∉c.Ἒ r from λ h'↦ O ((hHf r x).mpr ⟨he,h'⟩),show y∉c.Ἒ r from λ h'↦ O (by simpa [Γ.Ϭ,c.ᾋ Y] using (hHf r y).mpr ⟨he,h'⟩)]
                  · simp [Γ.Ἰ,Γ.Τ,he]
                simp [i]
                nlinarith [j y]
              · simpa [i] using Å (j y) (c.ὢ r x y).1
      _=_:=by rw [ę _ λ y _↦ F y]; exact ē rfl λ y _↦ Ě (p y) _
  nlinarith [Ã hIK (show 0≤ 2*e by linarith)]
def Ἶ (w:I→ ℝ) (p:I→ P→ ℝ) (x:I→ P) (a b:P):ℝ:=∑ i,if x i=a then w i*p i b else 0
lemma 𝒠 (d e:Γ P) (Ţ:2≤ card P) (w:I→ ℝ) (p:I→ P→ ℝ) (x:I→ P) (B τ:ℝ) (Q:0≤ B) (hτ:0< τ) (hτ1:τ≤ 1)
    (l:∀ a b,a≠b→ Ἶ w p x a b≤ B/((ń P)*((ń P)-1))):
    (∑ i,w i*∑ y,p i y*(if x i∈(d.Ἃ y (τ*card P)).erase y then e.Ů y else 0))≤ B*τ/card P*∑ y,e.Ů y:=by
  classical
  have O:0< (ń P):=by positivity
  have N:0< (ń P)-1:=by
    have:(2:ℝ)≤ card P:=by exact_mod_cast Ţ
    linarith
  have v (y:P):((d.Ἃ y (τ*card P)).erase y).card≤ τ*((ń P)-1):=by
    let Hr:=univ.filter (λ C↦∃ r:ℝ,C=d.ŵ r y∧(#C:ℝ)< τ*card P)
    by_cases g:(d.Ἃ y (τ*card P)).Nonempty
    · obtain ⟨z,D⟩:=g
      obtain ⟨C0,c,_⟩:=mem_biUnion.mp D
      have G:y∈d.Ἃ y (τ*card P):=by obtain ⟨r,rfl,_⟩:=(mem_filter.mp c).2; exact mem_biUnion.mpr ⟨d.ŵ r y,c,d.ὂ r y⟩
      have j:Hr.Nonempty:=⟨C0,c⟩
      obtain ⟨C,q,k⟩:=exists_max_image Hr Finset.card j
      have H:d.Ἃ y (τ*card P)=C:=Subset.antisymm (λ u o↦ by
        obtain ⟨E,F,f⟩:=mem_biUnion.mp o
        obtain ⟨r,rfl,_⟩:=(mem_filter.mp q).2
        obtain ⟨t,rfl,_⟩:=(mem_filter.mp F).2
        rcases le_total t r with h|h
        · exact (eq_of_subset_of_card_le (d.Ὦ h y) (k _ F)) ▸ f
        · exact d.Ὦ h y f) (λ u o↦ mem_biUnion.mpr ⟨C,q,o⟩)
      have ų:(#(d.Ἃ y (τ*card P)):ℝ)< τ*card P:=by rw [H]; exact (mem_filter.mp q).2.choose_spec.2
      rw [ċ G,Nat.cast_sub (one_le_card.mpr ⟨z,D⟩),Nat.cast_one]
      nlinarith
    · rw [not_nonempty_iff_eq_empty.mp g]
      simp
      positivity
  have s (y:P):(∑ i,w i*(p i y*(if x i∈(d.Ἃ y (τ*card P)).erase y then e.Ů y else 0)))=(∑ a∈(d.Ἃ y (τ*card P)).erase y,Ἶ w p x a y)*e.Ů y:=by
    rw [Ă]
    simp only [Ἶ,Ă]
    rw [ą]
    refine ē rfl λ i _↦ ?_
    rw [←Ă,show (∑ a∈(d.Ἃ y (τ*card P)).erase y,if x i=a then w i*p i y else 0)=if x i∈(d.Ἃ y (τ*card P)).erase y then w i*p i y else 0 by simp [eq_comm]]; split_ifs <;> ring
  simp_rw [ā]
  rw [ą]
  simp_rw [s]
  refine Ē λ y _↦ Ä ?_ (e.Ἂ y)
  calc _≤ ((d.Ἃ y (τ*card P)).erase y).card*(B/((ń P)*((ń P)-1))):=
        (Ē λ a J↦ l a y (ne_of_mem_erase J)).trans_eq (by simp)
    _≤ (τ*((ń P)-1))*(B/((ń P)*((ń P)-1))):=Ä (v y) (by positivity)
    _=_:=by field_simp
def Ϡ (w:I→ ℝ) (p:I→ P→ ℝ) (x:I→ P) (a:ℝ) (C:σ P):ℝ:=∑ i,w i*(if x i∈C∧ů (p i) C< a then ů (p i) C else 0)
def ἔ (w:I→ ℝ) (p:I→ P→ ℝ) (x:I→ P) (C:σ P):ℝ:=∑ a∈C,∑ b∈C,Ἶ w p x a b
omit [υ P] in
lemma ᾉ (w:I→ ℝ) (p:I→ P→ ℝ) (x:I→ P) (C:σ P):ἔ w p x C=∑ i,w i*(if x i∈C then ů (p i) C else 0):=by
  classical
  calc ἔ w p x C=∑ a∈C,∑ i,∑ b∈C,if x i=a then w i*p i b else 0:=ē rfl λ _ _↦ ą
    _=∑ i,∑ a∈C,∑ b∈C,if x i=a then w i*p i b else 0:=ą
    _=_:=ē rfl λ i _↦ by
      simp_rw [show ∀ a,(∑ b∈C,if x i=a then w i*p i b else 0)=if x i=a then w i*ů (p i) C else 0 by intro a; by_cases h:x i=a <;> simp [h,ů,ā]]
      by_cases h:x i∈C <;> simp [h,eq_comm]
lemma ῰ (w:I→ ℝ) (p:I→ P→ ℝ) (x:I→ P) (e:∀ i,p i (x i)=0) (B:ℝ)
    (d:∀ a b,a≠b→ Ἶ w p x a b≤ B/((ń P)*((ń P)-1))) (C:σ P):ἔ w p x C≤ B*Ÿ ĳ C:=by
  classical
  simp [Ÿ,ā,ἔ]
  refine Ē λ a _↦ Ē λ b _↦ ?_
  by_cases c:a=b
  · subst b
    have f:Ἶ w p x a a=0:=Ĕ λ i _↦ by
      by_cases h:x i=a
      · subst a
        simp [e i]
      · simp [h]
    simp [ῂ,f]
  · simpa [΢,c,Ì] using d a b c
omit [υ P] in
lemma ῆ (w:I→ ℝ) (p:I→ P→ ℝ) (x:I→ P) (d:∀ i,p i (x i)=0) (b:ℝ) (C:σ P) (e:#C≤ 1):Ϡ w p x b C=0:=by
  classical
  refine Ĕ λ i _↦ ?_
  by_cases a:x i∈C
  · rw [eq_singleton_iff_unique_mem.mpr ⟨a,λ y c↦ card_le_one.mp e y c (x i) a⟩]
    simp [ů,d]
  · simp [a]
lemma Ὥ (w:I→ ℝ) (p:I→ P→ ℝ) (x:I→ P) (f:∀ i,0≤ w i) (g:∑ i,w i=1) (Ţ:2≤ card P)
    (lam τ:ℝ) (a:0≤ lam) (hτ:0< τ) (hτn:2≤ τ*ń P) (C:σ P) (e:τ*ń P≤ #C):
    Ϡ w p x lam C≤ (2*lam/τ^2)*Ÿ ĳ C:=by
  have c:Ϡ w p x lam C≤ lam:=(Ē λ i _↦ Ã (by split_ifs with h; exact h.2.le; exact a) (f i)).trans_eq (by rw [←Ă,g,Œ])
  have d:τ≤ Ŭ ĳ C:=by simpa [Ŭ] using (Ð (by positivity:0< (ń P))).mpr e
  have b:τ^2≤ 2*Ÿ ĳ C:=by linarith [(ύ C (by exact_mod_cast hτn.trans e)).1,(sq_le_sq₀ hτ.le (hτ.le.trans d)).mpr d]
  refine c.trans ?_; rw [div_mul_eq_mul_div]; exact (Ð (ì hτ)).mpr (by nlinarith [Ã b a])
lemma ⅇ (w:I→ ℝ) (p:I→ P→ ℝ) (x:I→ P) (g:∀ i,0≤ w i) (j:∀ i y,0≤ p i y) (f:∀ i,p i (x i)=0) (B τ lam:ℝ) (d:0≤ B) (hτ:0≤ τ)
    (c:∀ a b,a≠b→ Ἶ w p x a b≤ B/((ń P)*((ń P)-1))) (C:σ P) (o:(#C:ℝ)< τ*card P):
    Ϡ w p x lam C≤ B*τ*Ŭ ĳ C:=by
  by_cases k:2≤ #C
  · have l:Ŭ ĳ C≤ τ:=by simpa [Ŭ] using (Ï (by exact_mod_cast (lt_of_lt_of_le (by omega:0< #C) (č C)):0< (ń P))).mpr o.le
    have e:Ϡ w p x lam C≤ ἔ w p x C:=by rw [ᾉ]; exact Ē λ i _↦ Ã (by split_ifs <;> simp_all [Bf (j i)]) (g i)
    calc _≤ B*Ÿ ĳ C:=e.trans (῰ w p x f B c C)
      _≤ B*(Ŭ ĳ C)^2:=Ã (ύ C k).2 d
      _≤ B*τ*Ŭ ĳ C:=by nlinarith [Å d (Å (ἑ (ĳ:σ P) C) (ñ l))]
  · rw [ῆ w p x f lam C (by omega)]; exact Å (Å d hτ) (ἑ _ _)
namespace Γ
variable (d:Γ P)
lemma ⅂ (f:ŕ P) (r:ℝ) (x:P):(∑ C∈d.Χ r,if x∈C then f C else 0)=f (d.ŵ r x):=by
  classical
  have b C (c:C∈d.Χ r):(if x∈C then f C else 0)=if C=d.ŵ r x then f (d.ŵ r x) else 0:=by
    by_cases a:x∈C
    · rw [d.Ἠ c a]
      simp [d.ᾔ]
    · have:C≠d.ŵ r x:=λ h↦ a (h ▸ d.ὂ r x)
      simp [a,this]
  rw [ē rfl b]
  simp [d.Ὂ r x]
lemma ι (f:ŕ P) (r:ℝ) :
    d.ἀ f r =
      (∑ C∈ d.Χ r,if ¬card P<2*#C then f C else 0) +
      ∑ C∈ d.ſ r,f Cᶜ:=by
  classical
  simp only [ἀ,Ὣ,Multiset.map_add,Multiset.sum_add,
    Multiset.map_map,Ņ]
  change (∑ C∈(d.Χ r).filter (λ C↦¬card P<2*#C),f C)+ _= _
  rw [Ė]
  rfl
lemma 𝒤 (r:ℝ) :
    (∑ C∈ d.ſ r,Ŭ ĳ Cᶜ) =
      (∑ y,d.Τ r y)/(ń P):=by
  classical
  by_cases b:(d.ſ r).Nonempty
  · obtain ⟨G,Ű⟩:=b
    have c:d.ſ r={G}:=Finset.ext λ C↦ by
      simp only [Finset.mem_singleton]
      exact ⟨λ f↦ d.ᾝ f Ű,λ h↦ h ▸ Ű⟩
    have a:(d.ſ r).Nonempty:=⟨G,Ű⟩
    have e (y:P):d.Τ r y= if y∈ Gᶜ then 1 else 0:=by
      simp [Τ,a,d.ὐ Ű]
    simp_rw [e]
    rw [ė]
    simp
    simp [c,Ŭ]
  · simp [Finset.not_nonempty_iff_eq_empty.mp b,Τ]
end Γ
lemma 𝒟 (d:Γ P) (w:I→ ℝ) (p:I→ P→ ℝ) (x:I→ P)
    (T a r:ℝ) :
    (∑ C∈ d.Χ r,if ¬card P<2*#C∧(#C:ℝ)< T then Ϡ w p x a C else 0) =
      ∑ i,w i* Ἥ d (p i) (x i) T a r:=by
  classical
  have c (C:σ P) :
      (if ¬card P<2*#C∧(#C:ℝ)< T then Ϡ w p x a C else 0) =
      ∑ i,w i*(if x i∈ C then
        (if ¬card P<2*#C∧(#C:ℝ)< T∧ ů (p i) C< a then ů (p i) C else 0) else 0):=by
    by_cases h:¬card P<2*#C∧(#C:ℝ)< T
    · simp only [h,Ϡ]
      apply ē rfl
      intro i _
      by_cases b:x i∈ C <;> simp [b]
    · simp only [h,ite_false]
      symm
      apply Ĕ
      intro i _
      split_ifs with b e
      · tauto
      · exact ŏ _
      · exact ŏ _
  simp_rw [c]
  rw [ą]
  apply ē rfl
  intro i _
  rw [←ā,d.⅂]
  congr 1
  unfold Ἥ Γ.Ϭ
  split_ifs <;> rfl
lemma Γ.ᾦ (d:Γ P) (Ţ:2≤ card P) (f:ŕ P) (b:∀ C,#C≤1→ f C=0):Ť (d.ἀ f):=by
  change Ť (λ r↦ d.ἀ f r)
  simp_rw [d.ᾄ]
  exact Ę _ λ C _↦ by by_cases a:2≤#C <;> [exact (d.῎ Ţ C a).mul_const _; simp_all]
lemma ℒ (Š š:P→ K) (ţ:ψ Š) (Ū:ψ š)
    (v:ℓ K) (w:I→ ℝ) (p:I→ P→ ℝ) (x:I→ P) (t:I→ K)
    (T:∀ i,0≤ w i) (Z:∑ i,w i=1) (Y:∀ i y,0≤ p i y) (F:∀ i,∑ y,p i y=1) (R:∀ i,p i (x i)=0)
    (ž:∀ i y,p i y≠0→(Š (x i)-Š y)*(š (x i)-š y)=t i) (H:ℝ) (Q:0≤ H):
    (∫ ω,∑ i,w i*∑ y,p i y*max (|(Ų Š v ω).v (x i) y+(Ų š v ω).v (x i) y+log (v (t i))|-H) 0 ∂Ź)≤16*exp (-H/2):=by
  have N {z b:ℂ} (c:z≠b) {s:ℝ} (X:0≤ s):(∫ ω,max (|ϙ ω z b|-s) 0 ∂Ź)≤4*exp (-s):=by
    have e (ω:Ϲ):0≤ max (|ϙ ω z b|-s) 0:=le_max_right _ _
    have o:Ť (λ ω↦ max (|ϙ ω z b|-s) 0) Ź:=(((Ἧ c).abs.sub (Ģ s)).sup (ģ))
    have r:IntegrableOn (λ u:ℝ↦(4*exp (-s))*exp (-u)) (Ioi 0) volume:=by
      simpa [neg_one_mul,IntegrableOn] using (integrableOn_exp_mul_Ioi (by norm_num:(-1:ℝ)<0) 0).const_mul (4*exp (-s))
    have O:(∫⁻ ω,ofReal (max (|ϙ ω z b|-s) 0) ∂Ź)≤ ofReal (4*exp (-s)):=by
      rw [lintegral_eq_lintegral_meas_lt Ź (Ĺ e) (((ᾡ c).abs.sub_const s).max ħ).aemeasurable]
      calc _≤∫⁻ u:ℝ in Ioi 0,ofReal ((4*exp (-s))*exp (-u)):=by
            refine lintegral_mono_ae ?_
            filter_upwards [ae_restrict_mem Ş] with u U
            have k:{ω:Ϲ | u< max (|ϙ ω z b|-s) 0}={ω:Ϲ | u+s< |ϙ ω z b|}:=by ext ω; simp [mem_ofPred_eq]; grind
            rw [k,←ENNReal.ofReal_toReal (Ħ Ź _)]
            exact ù ((𝒣 c (Ç U.le X)).trans_eq (by rw [neg_add,Ý]; ring))
        _=ofReal (4*exp (-s)):=by
            rw [←ofReal_integral_eq_lintegral_ofReal r (by filter_upwards with u; positivity)]; congr 1; rw [Ě]
            have J:=integral_exp_mul_Ioi (by norm_num:(-1:ℝ)<0) À
            simp only [neg_one_mul,ŏ,Real.exp_zero,neg_div_neg_eq,div_one] at J
            rw [J,œ]
    rw [←ofReal_integral_eq_lintegral_ofReal o (Ĺ e)] at O
    exact (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp O
  have o (i:I) (y:P):Ť (λ ω↦ max (|(Ų Š v ω).v (x i) y+(Ų š v ω).v (x i) y+log (v (t i))|-H) 0) Ź:=
    ((((ϰ Š ţ v _ _).add (ϰ š Ū v _ _)).add (Ģ _)).abs.sub (Ģ H)).sup (ģ)
  rw [ę _ (λ i _↦(Ę (s:=ĳ) (λ y _↦(o i y).const_mul _)).const_mul _)]
  simp_rw [Ě,ę _ (λ y _↦(o _ y).const_mul _),Ě]
  calc _≤∑ i,w i*∑ y,p i y*(16*exp (-H/2)):=Ē λ i _↦ Ã (Ē λ y _↦ by
        by_cases q:p i y=0
        · simp [q]
        · have a:x i≠y:=λ h↦ q (h ▸ R i)
          refine Ã ?_ (Y i y)
          have j:=ῌ v.val (Š (x i)-Š y) (š (x i)-š y) (Ŀ (ţ.ne a)) (Ŀ (Ū.ne a))
          rw [ž i y q] at j
          change -log (v (Š (x i)-Š y)) + -log (v (š (x i)-š y)) = -log (v (t i)) at j
          have G:(λ ω↦ max (|(Ų Š v ω).v (x i) y+(Ų š v ω).v (x i) y+log (v (t i))|-H) 0) =ᵐ[Ź]
              (λ ω↦ max (|ϙ ω ((ũ v) (Š (x i))) ((ũ v) (Š y))+ϙ ω ((ũ v) (š (x i))) ((ũ v) (š y))|-H) 0):=by
            filter_upwards [ὖ Š ţ v a,ὖ š Ū v a] with ω hA hB
            have r:(Ų Š v ω).v (x i) y+(Ų š v ω).v (x i) y+log (v (t i))=ϙ ω ((ũ v) (Š (x i))) ((ũ v) (Š y))+ϙ ω ((ũ v) (š (x i))) ((ũ v) (š y)):=by
              rw [hA,hB]
              simp [ϙ,←map_sub,ł]
              linarith
            rw [r]
          rw [ğ G]
          have C:=Ἀ Š ţ v a
          have B:=Ἀ š Ū v a
          have g:Ť (λ ω↦ max (|ϙ ω ((ũ v) (Š (x i))) ((ũ v) (Š y))|-H/2) 0) Ź:=(((Ἧ C).abs.sub (Ģ (H/2))).sup (ģ))
          have f:Ť (λ ω↦ max (|ϙ ω ((ũ v) (š (x i))) ((ũ v) (š y))|-H/2) 0) Ź:=(((Ἧ B).abs.sub (Ģ (H/2))).sup (ģ))
          have l:Ť (λ ω↦ max (|ϙ ω ((ũ v) (Š (x i))) ((ũ v) (Š y))+ϙ ω ((ũ v) (š (x i))) ((ũ v) (š y))|-H) 0) Ź:=
            Integrable.sup (((Ἧ C).add (Ἧ B)).abs.sub (Ģ H)) (ģ)
          have d:=Ğ l ((g.const_mul 2).add (f.const_mul 2)) (λ ω↦ by dsimp [Ń]; grind)
          simp at d
          rw [Ĝ (g.const_mul 2) (f.const_mul 2)] at d
          simp [Ě] at d
          have E:=N C (Æ Q (by norm_num:À≤2)); have D:=N B (Æ Q (by norm_num:À≤2))
          rw [neg_div'] at E D
          linarith) (T i)
    _=_:=by simp [←Ă,F,Z]
lemma ῅ {Z:P→ K} (c:ψ Z) (Ţ:2≤ card P) (V:σ (Α K)) (i:Ϩ Z c⊆V) (C:σ P):
    (∑ v∈V,(Ž Z c v).ū C)=∑ v∈Ϩ Z c,(Ž Z c v).ū C:=
  (sum_subset i λ v _ k↦ by
    have f:=(Ž Z c v).΅ Ţ (by simp_all [Ϩ,Ž])
    by_cases j:#C≤1
    · exact (Ž Z c v).ℼ C j
    · obtain ⟨a,h,b,g,d⟩:=one_lt_card.mp (by omega:1<#C)
      have e:=(Ž Z c v).℁ Ţ C a b d h g
      rw [f.2.2 a b d] at e
      exact Ň e ((Ž Z c v).Bf C)).symm
lemma ῒ {Z:P→ K} (b:ψ Z) (Ţ:2≤ card P) (V:σ (Α K)) (c:Ϩ Z b⊆V) (a:P):
    (∑ v∈V,(Ž Z b v).Ů a)=∑ v∈Ϩ Z b,(Ž Z b v).Ů a:=
  (sum_subset c λ v _ d↦ ((Ž Z b v).΅ Ţ (by simp_all [Ϩ,Ž])).2.1 a).symm
def ϩ (V:σ (Α K)) (A:ℓ K→ ℝ) (F:Α K→ ℝ):ℝ:=
  (∑ v,ϟ v*A v)+(Ũ K:ℝ)⁻¹*∑ v∈V,F v
lemma ᾙ (V:σ (Α K)) {A A':ℓ K→ ℝ} {F F':Α K→ ℝ}
    (b:∀ v,A v≤ A' v) (a:∀ v∈V,F v≤ F' v):ϩ V A F≤ϩ V A' F':=
  Ø (Ē λ v _↦ Ã (b v) (῞ v)) (Ã (Ē a) (by positivity))
lemma Ὶ (V:σ (Α K)) (a:ℝ):ϩ V (λ _↦ a) (λ _↦ 0)=a:=by
  simp [ϩ,←Ă,ᾕ]
set_option maxHeartbeats 400000 in
lemma 𝒷 (Š š:P→ K) (ţ:ψ Š) (Ū:ψ š) (Ţ:2≤ card P)
    (w:I→ ℝ) (p:I→ P→ ℝ) (x:I→ P) (t:I→ K) (hw:∀ i,0≤ w i) (hW:∑ i,w i=1) (hp:∀ i y,0≤ p i y)
    (N:∀ i,∑ y,p i y=1) (E:∀ i,p i (x i)=0) (ž:∀ i y,p i y≠0→(Š (x i)-Š y)*(š (x i)-š y)=t i)
    (B τ lam H:ℝ) (hB:0≤ B) (q:0≤ lam) (hlam2:lam≤1/2) (hτ:0<τ) (hτ1:τ≤1) (hτn:2≤τ*ń P) (hH:0≤ H)
    (D:∀ a b,a≠b→ Ἶ w p x a b≤ B/((ń P)*((ń P)-1))):
    ű (Ϫ Š š ţ Ū) (Ϡ w p x lam)≤
      (2*lam/τ^2+2*lam*B)*ű (Ϫ Š š ţ Ū) (Ÿ ĳ)+
      2*B*τ/ń P*(∑ y,ϴ Š š ţ Ū y)+4*lam*H+32*exp (-H/2):=by
  classical
  have hFR (d k:Γ P) (h:I→ ℝ) (H':ℝ) (hH':0≤ H'):
      (∑ C,d.ū C*Ϡ w p x lam C)≤(2*lam/τ^2)*(∑ C,d.ū C*Ÿ ĳ C)+
        B*τ/ń P*((∑ y,d.Ů y)+(∑ y,k.Ů y))+2*lam*B*(∑ C,k.ū C*Ÿ ĳ C)+
        2*lam*H'+∑ i,w i*∑ y,p i y*max (|d.v (x i) y+k.v (x i) y-h i|-H') 0:=by
    have hQx (r:ℝ):d.ἀ (Ϡ w p x lam) r≤(2*lam/τ^2)*d.ἀ (Ÿ ĳ) r+B*τ/ń P*(∑ y,d.Τ r y)+
        ∑ i,w i*Ἥ d (p i) (x i) (τ*card P) lam r:=by
      have hnng (C:σ P):0≤(2*lam/τ^2)*Ÿ ĳ C:=Å (by positivity) (ἰ _ _)
      have hact:(∑ C∈d.Χ r,if ¬card P<2*#C then Ϡ w p x lam C else 0)≤
          (2*lam/τ^2)*(∑ C∈d.Χ r,if ¬card P<2*#C then Ÿ ĳ C else 0)+∑ i,w i*Ἥ d (p i) (x i) (τ*card P) lam r:=by
        rw [←𝒟,ā,←ÿ]
        refine Ē λ C _↦ ?_
        by_cases hg:¬card P<2*#C
        · by_cases ų:(#C:ℝ)<τ*card P
          · simp_all
          · simp [hg,ų]
            exact Ὥ w p x hw hW Ţ lam τ q hτ hτn C (Î ų)
        · simp [hg]
      have hgi:(∑ C∈d.ſ r,Ϡ w p x lam Cᶜ)≤(2*lam/τ^2)*(∑ C∈d.ſ r,Ÿ ĳ Cᶜ)+B*τ*(∑ C∈d.ſ r,Ŭ ĳ Cᶜ):=by
        simp [ā,←ÿ]
        refine Ē λ C _↦ ?_
        by_cases ų:(#Cᶜ:ℝ)<τ*card P
        · exact (ⅇ w p x hw hp E B τ lam hB hτ.le D Cᶜ ų).trans (Ë (Å (by positivity) (ἰ _ _)))
        · exact (Ὥ w p x hw hW Ţ lam τ q hτ hτn Cᶜ (Î ų)).trans (Ê (Å (Å hB hτ.le) (ἑ _ _)))
      rw [d.𝒤] at hgi
      rw [d.ι,d.ι]
      rw [show B*τ*((∑ y,d.Τ r y)/ń P)=B*τ/ń P*(∑ y,d.Τ r y) by ring] at hgi; linarith
    have U:=(d.ᾦ Ţ (Ÿ ĳ) (ᾱ _)).const_mul (2*lam/τ^2)
    have T:=(Ę (s:=ĳ) λ y _↦ d.Ὃ Ţ y).const_mul (B*τ/card P)
    have hi₃:=Ę (s:=ĳ) λ i _↦(῔ d Ţ (p i) (hp i) (N i) (x i) (E i) (τ*card P) lam).const_mul (w i)
    have O:=Ğ (d.ᾦ Ţ _ (ῆ w p x E lam)) ((U.add T).add hi₃) hQx
    have ha:=Ĝ (U.add T) hi₃
    have hb':=Ĝ U T
    simp at O ha hb'
    rw [ha,hb',Ě,Ě,d.ὺ Ţ _ (ᾱ _),d.ὺ Ţ _ (ῆ w p x E lam),
      ę _ (λ y _↦ d.Ὃ Ţ y),ę _ (λ i _↦(῔ d Ţ (p i) (hp i) (N i) (x i) (E i) (τ*card P) lam).const_mul (w i))] at O
    simp only [Ě] at O
    change (∑ C,d.ū C*Ϡ w p x lam C)≤(2*lam/τ^2)*(∑ C,d.ū C*Ÿ ĳ C)+B*τ/ń P*(∑ y,d.Ů y)+∑ i,w i*∫ r,Ἥ d (p i) (x i) (τ*card P) lam r at O
    have ha':=Ē (s:=ĳ) λ i _↦ Ã (⅃ d k Ţ (p i) (hp i) (N i) (x i) (E i) (h i) H' (τ*card P) lam hH' q hlam2) (hw i)
    have hnbr:=𝒠 d k Ţ w p x B τ hB hτ hτ1 D
    simp only [ō,ÿ] at ha'
    rw [show (∑ i,w i*(2*lam*H'))=2*lam*H' by rw [←Ă,hW,Œ],
      show (∑ i,w i*(2*lam*(∑ y,p i y*∫ r,k.ἁ r (x i) y)))=2*lam*(∑ i,w i*(∑ y,p i y*∫ r,k.ἁ r (x i) y)) by rw [ā]; exact ē rfl λ i _↦ by ring] at ha'
    have hLa:(∑ i,w i*∑ y,p i y*∫ r,k.ἁ r (x i) y)=∑ C,k.ū C*ἔ w p x C:=by
      have hpair (i:I) (y:P):p i y*(∫ r,k.ἁ r (x i) y)=∑ C,k.ū C*(if x i∈C∧y∈C then p i y else 0):=by
        by_cases o:x i=y
        · subst y
          simp [E]
        · have h':=k.ᾁ Ţ (x i) y o; dsimp [Γ.ϧ] at h'; rw [←h',ā]; exact ē rfl λ C _↦ by split_ifs <;> ring
      simp_rw [hpair,ā]; conv_lhs=> arg 2; ext i; rw [ą]
      rw [ą]
      refine ē rfl λ C _↦ ?_
      rw [ᾉ,ā]
      refine ē rfl λ i _↦ ?_
      by_cases hi:x i∈C
      · simp only [hi,true_and,ite_true,Ὗ,ā]; exact ē rfl λ y _↦ by split_ifs <;> ring
      · simp [hi]
    rw [hLa] at ha'
    have hdom':(∑ C,k.ū C*ἔ w p x C)≤ B*∑ C,k.ū C*Ÿ ĳ C:=by
      rw [ā]; exact Ē λ C _↦(Ã (῰ w p x E B D C) (k.Bf C)).trans_eq (by ring)
    nlinarith [Ã hdom' (show 0≤2*lam by positivity)]
  have hFB (c e:P→ K) (g:ψ c) (j:ψ e)
      (ht':∀ i y,p i y≠0→(c (x i)-c y)*(e (x i)-e y)=t i):
      ű (Ἔ c g) (Ϡ w p x lam)≤(2*lam/τ^2)*ű (Ἔ c g) (Ÿ ĳ)+
        B*τ/ń P*((∑ y,S c g y)+(∑ y,S e j y))+
        2*lam*B*ű (Ἔ e j) (Ÿ ĳ)+2*lam*H+16*exp (-H/2):=by
    let V:=Ϩ c g∪Ϩ e j
    have X:Ϩ c g⊆V:=subset_union_left
    have hV₂:Ϩ e j⊆V:=subset_union_right
    have Y {Z:P→ K} (J:ψ Z) (hV:Ϩ Z J⊆V) (f:ŕ P):
        ű (Ἔ Z J) f=ϩ V (λ v↦∑ C,(∫ ω,(Ų Z v ω).ū C ∂Ź)*f C) (λ v↦∑ C,(Ž Z J v).ū C*f C):=by
      simp [ű,Ἔ,ϩ,add_mul,ÿ]
      congr 1
      · simp_rw [ā,Ă]; rw [ą]; exact ē rfl λ v _↦ ē rfl λ C _↦ by ring
      · rw [ą (s:=V)]; simp_rw [←Ă,῅ J Ţ V hV,ā]; exact ē rfl λ C _↦ by rw [←ā]; ring
    have hEC {Z:P→ K} (J:ψ Z) (hV:Ϩ Z J⊆V):
        (∑ y,S Z J y)=ϩ V (λ v↦∑ y,∫ ω,(Ų Z v ω).Ů y ∂Ź) (λ v↦∑ y,(Ž Z J v).Ů y):=by
      simp [S,ϩ,ÿ]
      congr 1
      · simp_rw [ā]
        rw [ą]
      · rw [ą (s:=V)]
        simp_rw [ῒ J Ţ V hV,ā]
    have hPX (A A':ℓ K→ ℝ) (F F':Α K→ ℝ):ϩ V (λ v↦ A v+A' v) (λ v↦ F v+F' v)=ϩ V A F+ϩ V A' F':=by simp [ϩ,ō,ÿ]; ring
    have hPN (a:ℝ) (A:ℓ K→ ℝ) (F:Α K→ ℝ):ϩ V (λ v↦ a*A v) (λ v↦ a*F v)=a*ϩ V A F:=by
      simp [ϩ,ā,ō]
      congr 1
      · exact ē rfl λ v _↦ by ring
      · ring_nf
    have hPO (v:ℓ K):(∑ C,(∫ ω,(Ų c v ω).ū C ∂Ź)*Ϡ w p x lam C)≤
        (2*lam/τ^2)*(∑ C,(∫ ω,(Ų c v ω).ū C ∂Ź)*Ÿ ĳ C)+
        B*τ/ń P*((∑ y,∫ ω,(Ų c v ω).Ů y ∂Ź)+(∑ y,∫ ω,(Ų e v ω).Ů y ∂Ź))+
        2*lam*B*(∑ C,(∫ ω,(Ų e v ω).ū C ∂Ź)*Ÿ ĳ C)+2*lam*H+16*exp (-H/2):=by
      have l C:=Γ.ᾎ (Ų c v) (ἤ c g v) (ϰ c g v) Ţ C
      have R C:=Γ.ᾎ (Ų e v) (ἤ e j v) (ϰ e j v) Ţ C
      have z y:=Γ.὘ (Ų c v) (ἤ c g v) (ϰ c g v) Ţ y
      have u y:=Γ.὘ (Ų e v) (ἤ e j v) (ϰ e j v) Ţ y
      have hiE i y:Ť (λ ω↦ max (|(Ų c v ω).v (x i) y+(Ų e v ω).v (x i) y+log (v (t i))|-H) 0) Ź:=
        ((((ϰ c g v (x i) y).add (ϰ e j v (x i) y)).add (Ģ _)).abs.sub (Ģ H)).sup (ģ)
      have Q:=(Ę (s:=ĳ) λ C _↦(l C).mul_const (Ÿ ĳ C)).const_mul (2*lam/τ^2)
      have hS:=((Ę (s:=ĳ) λ y _↦ z y).add (Ę (s:=ĳ) λ y _↦ u y)).const_mul (B*τ/card P)
      have hA':=(Ę (s:=ĳ) λ C _↦(R C).mul_const (Ÿ ĳ C)).const_mul (2*lam*B)
      have hE:=Ę (s:=ĳ) λ i _↦(Ę (s:=ĳ) λ y _↦(hiE i y).const_mul (p i y)).const_mul (w i)
      have G:=Ğ (Ę (s:=ĳ) λ C _↦(l C).mul_const (Ϡ w p x lam C))
        ((((Q.add hS).add hA').add (Ģ (2*lam*H))).add hE)
        (λ ω↦ by simpa [Ń,ó] using hFR (Ų c v ω) (Ų e v ω) (λ i↦ -log (v (t i))) H hH)
      have hI₁:=Ĝ (((Q.add hS).add hA').add (Ģ (2*lam*H))) hE
      have hI₂:=Ĝ ((Q.add hS).add hA') (Ģ (2*lam*H))
      have hI₃:=Ĝ (Q.add hS) hA'
      have hI₄:=Ĝ Q hS
      have hI₅:=Ĝ (Ę (s:=ĳ) λ y _↦ z y) (Ę (s:=ĳ) λ y _↦ u y)
      simp at G hI₁ hI₂ hI₃ hI₄ hI₅
      rw [hI₁,hI₂,hI₃,hI₄] at G
      simp [Ě] at G
      rw [hI₅] at G
      rw [ę _ (λ C _↦(l C).mul_const (Ϡ w p x lam C)),ę _ (λ C _↦(l C).mul_const (Ÿ ĳ C)),
        ę _ (λ C _↦(R C).mul_const (Ÿ ĳ C)),ę _ (λ y _↦ z y),ę _ (λ y _↦ u y)] at G
      simp [ě] at G
      linarith [ℒ c e g j v w p x t hw hW hp N E ht' H hH]
    have hOo (v:Α K):(∑ C,(Ž c g v).ū C*Ϡ w p x lam C)≤
        (2*lam/τ^2)*(∑ C,(Ž c g v).ū C*Ÿ ĳ C)+
        B*τ/ń P*((∑ y,(Ž c g v).Ů y)+(∑ y,(Ž e j v).Ů y))+
        2*lam*B*(∑ C,(Ž e j v).ū C*Ÿ ĳ C)+0+0:=by
      have he (i:I) (y:P):p i y*max (|(Ž c g v).v (x i) y+(Ž e j v).v (x i) y- -log (v (t i))|-0) 0=0:=by
        by_cases hy:p i y=0
        · simp [hy]
        · have o:x i≠y:=λ h↦ hy (h ▸ E i)
          have hh:=ῌ v.val (c (x i)-c y) (e (x i)-e y) (Ŀ (g.ne o)) (Ŀ (j.ne o))
          change -log (v (c (x i)-c y)) + -log (v (e (x i)-e y)) = -log (v ((c (x i)-c y)*(e (x i)-e y))) at hh
          rw [ht' i y hy] at hh
          simp [Ž,o,hh]
      simpa only [he,ć,ŏ,Ŗ] using hFR (Ž c g v) (Ž e j v) (λ i↦ -log (v (t i))) 0 ň
    have G:=ᾙ V hPO (λ v _↦ hOo v)
    simp only [hPX,hPN,Ὶ] at G
    rwa [←Y g X,←Y g X,←Y j hV₂,←hEC g X,←hEC j hV₂] at G
  have Q:=hFB Š š ţ Ū ž
  have hB':=hFB š Š Ū ţ (λ i y hy↦ by rw [Ŕ]; exact ž i y hy)
  simp [ű,Ϫ,ϴ,add_mul,ÿ] at Q hB' ⊢
  linear_combination Q+hB'
structure Ξ (V I:Type) [χ V] where
  s:I→ V
  t:I→ σ V
  Ὤ:∀ e,s e∉t e
  disjoint:∀ e f,e≠f→ s e=s f→ Disjoint (t e) (t f)
namespace Ξ
variable (G:Ξ V I)
def Ὧ (K:ℝ) (C:σ V) (e:I):Prop:=G.s e∈C∧K<(#(G.t e∩C):ℝ)
instance (K:ℝ) (C:σ V) (e:I):Decidable (G.Ὧ K C e):=Classical.propDecidable _
def Ϥ (K:ℝ) (C:σ V) (x y:V):Prop:=∃ e,G.Ὧ K C e∧G.s e=x∧y∈G.t e∩C
instance (K:ℝ) (C:σ V) (x y:V):Decidable (G.Ϥ K C x y):=Classical.propDecidable _
def ό (K:ℝ) (C:σ V) (v:V):ℝ:=(univ.filter (G.Ϥ K C v)).card+(univ.filter (λ x↦ G.Ϥ K C x v)).card
def Ᾰ (K:ℝ) (C:σ V):σ (V × V):=univ.filter (λ a↦ G.Ϥ K C a.1 a.2)
omit [υ V] in
lemma Ό (K:ℝ) (C:σ V) (x y:V):(∑ e,if G.Ὧ K C e∧G.s e=x∧y∈G.t e∩C then (1:ℝ) else 0)=if G.Ϥ K C x y then 1 else 0:=by
  classical
  by_cases d:G.Ϥ K C x y
  · obtain ⟨e,a,c,b⟩:=d
    rw [ŋ ⟨e,a,c,b⟩,sum_eq_single e]
    · simp [a,c,b]
    · intro f _ hfe; rw [Ō]; rintro ⟨_,h,g⟩; exact disjoint_left.mp (G.disjoint f e hfe (h.trans c.symm)) (mem_inter.mp g).1 (mem_inter.mp b).1
    · simp
  · have Ţ e:¬(G.Ὧ K C e∧G.s e=x∧y∈G.t e∩C):=λ a↦ d ⟨e,a⟩
    simp only [Ō (Ţ _),ć,Ō d]
def ὆:σ (V × V):=G.Ᾰ (-1) ĳ
def Ϗ:ℝ:=G.὆.card
def ϛ (x y:V):ℝ:=if (x,y)∈G.὆ then 1/G.Ϗ else 0
def ź (e:I):ℝ:=#(G.t e)/G.Ϗ
def ϸ (y:V):σ V:=univ.filter (λ x↦(x,y)∈G.὆)
def Ϣ (y:V):ℝ:=#(G.ϸ y)/G.Ϗ
omit [υ I] in
lemma Ῐ (e:I):G.Ὧ (-1) ĳ e:=⟨mem_univ _,by linarith [Ł (α:=ℝ) #(G.t e∩ĳ)]⟩
lemma ᾼ:G.Ϗ=∑ e,(#(G.t e):ℝ):=by
  classical
  have a (e:I):(∑ xy:V × V,if G.Ὧ (-1) ĳ e∧G.s e=xy.1∧xy.2∈G.t e∩ĳ then Á else 0)=(#(G.t e):ℝ):=by
    simp only [G.Ῐ,true_and,đ]
    rw [sum_eq_single (G.s e)]
    · simp [inter_univ]
    · intro x _ hx; simp [ŉ hx]
    · simp
  change ((univ.filter (λ xy:V × V↦ G.Ϥ (-1) ĳ xy.1 xy.2)).card:ℝ)=_
  rw [←sum_boole]
  simp_rw [←G.Ό (-1) ĳ]
  rw [ą]
  exact ē rfl λ e _↦ a e
omit [υ I] in
lemma ῷ (x y:V):0≤ G.ϛ x y:=by unfold ϛ Ϗ; positivity
omit [υ I] in
lemma ℙ (x:V):G.ϛ x x=0:=by simp [ϛ,show (x,x)∉G.὆ from λ h↦ by rcases (mem_filter.mp h).2 with ⟨e,_,he,hv⟩; exact G.Ὤ e (he ▸ (mem_inter.mp hv).1)]
omit [υ I] in
lemma Ϧ (e:I):0≤ G.ź e:=by unfold ź Ϗ; positivity
lemma ἵ (Ű:0< G.Ϗ):∑ e,G.ź e=1:=by simp [ź,←ă,←G.ᾼ,div_self Ű.ne']
lemma ᾛ (x y:V):(∑ e,if G.s e=x then G.ź e*ŭ (G.t e) y else 0)=G.ϛ x y:=by
  have c:=G.Ό (-1) ĳ x y
  simp only [G.Ῐ,true_and,mem_inter,mem_univ,and_true] at c
  have b e:G.ź e*ŭ (G.t e) y=if y∈G.t e then 1/G.Ϗ else 0:=by
    by_cases a:y∈G.t e
    · have g:(#(G.t e):ℝ)≠0:=by exact_mod_cast card_ne_zero.mpr ⟨y,a⟩
      simp [ź,ŭ,ŋ a]
      field_simp
    · simp [ŭ,a]
  have f:(∑ e,if G.s e=x then G.ź e*ŭ (G.t e) y else 0)=(∑ e,if G.s e=x∧y∈G.t e then Á else 0)/G.Ϗ:=by
    simp only [ă,b]; refine ē rfl λ e _↦ ?_; by_cases d:G.s e=x <;> by_cases a:y∈G.t e <;> simp [d,a]
  rw [f,c]; by_cases h:G.Ϥ (-1) ĳ x y <;> simp [ϛ,὆,Ᾰ,h]
lemma ᾿ (y:V):(∑ e,G.ź e*ŭ (G.t e) y)=∑ x,G.ϛ x y:=by simp_rw [←G.ᾛ]; rw [ą]; exact ē rfl λ _ _↦ by simp
omit [υ I] in
lemma ῐ (y:V):∑ x,G.ϛ x y=G.Ϣ y:=by simp [ϛ,Ϣ,ϸ,←Ė]; ring
omit [υ I] in
lemma ῑ (x y:V):G.Ϣ y*ŭ (G.ϸ y) x=G.ϛ x y:=by
  by_cases a:(x,y)∈G.὆
  · have b:x∈G.ϸ y:=by simp [ϸ,a]
    have c:(#(G.ϸ y):ℝ)≠0:=by exact_mod_cast card_ne_zero.mpr ⟨x,b⟩
    simp [Ϣ,ŭ,ŋ b,ϛ,ŋ a]
    field_simp
  · simp [ŭ,show x∉G.ϸ y by simp [ϸ,a],ϛ,a]
omit [υ I] in
lemma ᾽ (Ű:0< G.Ϗ):(∑ x,∑ y,G.ϛ x y)=1:=by
  rw [←đ (f:=λ xy:V × V↦ G.ϛ xy.1 xy.2)]
  simp only [ϛ,←Ė,ĕ,ŀ]
  rw [show univ.filter (λ xy:V × V↦(xy.1,xy.2)∈G.὆)=G.὆ by simp]
  change G.Ϗ*(1/G.Ϗ)=1
  field_simp [Ű.ne']
omit [υ I] in
lemma ℐ (Ű:0< G.Ϗ):∑ y,G.Ϣ y=1:=by simp_rw [←G.ῐ]; rw [ą,G.᾽ Ű]
lemma ᾢ (B:ℝ) (a:∀ x y,G.ϛ x y≤ B*΢ ĳ x y) (Ţ:2≤ card V) (y:V):(∑ e,G.ź e*ŭ (G.t e) y)≤ B*ŭ ĳ y:=by
  rw [G.᾿]
  simpa [←ā,έ _ _ y,Ἡ ĳ Ţ] using Ē (s:=ĳ) λ x _↦ a x y
omit [υ I] in
lemma ⅏ (T:ℝ) (a:0≤ T):(∑ y,if (#(G.ϸ y):ℝ)< T then G.Ϣ y else 0)≤ń V*T/G.Ϗ:=by
  have Ţ:0≤ G.Ϗ:=Ł _
  simpa [ĕ,Č,ŀ,mul_div_assoc] using Ē (s:=ĳ) λ y _↦ show (if (#(G.ϸ y):ℝ)< T then G.Ϣ y else 0)≤ T/G.Ϗ by split_ifs with hy; exact Ö hy.le Ţ; exact Æ a Ţ
def ί (a:ℝ) (D:σ V):ℝ:=∑ e,if a*(#(G.t e):ℝ)≤(#(G.t e∩D):ℝ)∧G.s e∈D then (#(G.t e∩D):ℝ) else 0
def ἲ (C:σ V):ℝ:=∑ x∈C,∑ y∈C,G.ϛ x y
lemma Ὰ (C:σ V):G.ἲ C=ἔ G.ź (λ e↦ ŭ (G.t e)) G.s C:=by unfold ἲ ἔ Ἶ; simp_rw [G.ᾛ]
omit [υ I] in
lemma ℭ {B:ℝ} (a:∀ x y,G.ϛ x y≤ B*΢ ĳ x y) (C:σ V):G.ἲ C≤ B*Ÿ ĳ C:=by
  unfold ἲ Ÿ
  simp [ā]
  exact Ē λ x _↦ Ē λ y _↦ a x y
def ϶ (T:ℝ) (y:V):ℝ:=if T≤(#(G.ϸ y):ℝ) then G.Ϣ y else 0
def ϥ (T:ℝ) (y:V):σ V:=if T≤(#(G.ϸ y):ℝ) then G.ϸ y else ĳ
omit [υ I] in
lemma ὣ (T:ℝ) (y:V):0≤ G.϶ T y:=by unfold ϶ Ϣ Ϗ; positivity
omit [υ I] in
lemma ῍ (T:ℝ) (Ű:0< G.Ϗ):(∑ y,G.϶ T y)≤ 1:=by
  rw [←G.ℐ Ű]; exact Ē λ y _↦ by unfold ϶; split_ifs; exact ň; unfold Ϣ Ϗ; positivity
omit [υ I] in
lemma ᾠ (T:ℝ) (a:T≤ card V) (y:V):T≤(#(G.ϥ T y):ℝ):=by unfold ϥ; split_ifs with h; exact h; simpa using a
omit [υ I] in
lemma ℏ (T M:ℝ) (a:∀ x y,G.ϛ x y≤ M*΢ ĳ x y) (Ţ:2≤ card V) (x:V):(∑ y,G.϶ T y*ŭ (G.ϥ T y) x)≤ M*ŭ ĳ x:=by
  refine (Ē λ y _↦ show G.϶ T y*ŭ (G.ϥ T y) x≤ G.Ϣ y*ŭ (G.ϸ y) x by unfold ϶ ϥ; split_ifs; exact ň; simp; unfold Ϣ Ϗ ŭ; split_ifs <;> positivity).trans ?_
  simp_rw [G.ῑ]
  simpa [←ā,Ἡ ĳ Ţ] using Ē (s:=ĳ) λ y _↦ a x y
end Ξ
structure Φ (V I:Type) [υ V] [υ I] [χ V] (G:Ξ V I) (θ γ c η:ℝ):Prop where
  ἄ:2≤ card V
  ἅ:(θ-η)*ń V*((ń V)-1)≤ G.Ϗ
  Ὡ:G.Ϗ≤(θ+η/8)*ń V*((ń V)-1)
  ό:∀ x,2*(θ-η)*((ń V)-1)≤ G.ό (-1) ĳ x
  Ϙ:∀ e,(ń V)^γ<(#(G.t e):ℝ)
  subset:∀ D,G.ί (1/log (ń V)) D≤(θ+η)*(#D:ℝ)*((#D:ℝ)-1)
  Ὢ:∀ D,(#D:ℝ)≤(ń V)^(1-c)→ G.ί (1/log (ń V)) D≤ η*(#D:ℝ)*((#D:ℝ)-1)
section
variable {V:Type} [υ V] [χ V]
lemma ῃ (m:ŕ V) (q:V→ V→ ℝ):ű m (λ C↦ ∑ x∈C,∑ y∈C,q x y)=∑ x,∑ y,q x y*ϭ m x y:=by
  have ų (C:σ V):(∑ x∈C,∑ y∈C,q x y)=∑ x,∑ y,q x y*(if x∈C∧y∈C then (1:ℝ) else 0):=by simp only [mul_ite,œ,ŏ,ite_and,sum_ite_irrel,ć]; simp
  simp [ű,ų,ā]
  rw [ą]
  refine ē rfl λ x _↦ ?_
  rw [ą]
  refine ē rfl λ y _↦ ?_
  simp [ϭ,ű,ā]; exact ē rfl λ _ _↦ by split_ifs <;> ring
lemma ℆ (m:ŕ V) (b:ℝ) (S:V→ ℝ) (e:∀ x y,x≠y→ ϭ m x y=b+S x+S y) (q:V→ V→ ℝ) (a:∀ x,q x x=0) (g:(∑ x,∑ y,q x y)=1):
    ű m (λ C↦ ∑ x∈C,∑ y∈C,q x y)=b+∑ x,((∑ y,q x y)+(∑ y,q y x))*S x:=by
  rw [ῃ]
  have d x y:q x y*ϭ m x y=q x y*(b+S x+S y):=by by_cases c:x=y; subst y; simp [a]; rw [e x y c]
  simp_rw [d,ō,ÿ]
  rw [show (∑ x,∑ y,q x y*b)=b by simp [←Ă,g]]
  simp [←Ă,add_mul,ÿ]
  rw [ą (f:=λ x y↦ q x y*S y)]
  simp [←Ă]
  ring
lemma ℉ (m:ŕ V) (b:ℝ) (S:V→ ℝ) (c:∀ x y,x≠y→ ϭ m x y=b+S x+S y) (Ţ:2≤ card V):
    ű m (Ÿ ĳ)=b+2*(∑ x,ŭ ĳ x*S x):=by
  have a:(∑ x:V,∑ y:V,΢ ĳ x y)=1:=by simp_rw [Ἡ ĳ Ţ]; exact ϳ ĳ (ĉ (by omega:0< card V))
  change ű m (λ C↦ ∑ x∈C,∑ y∈C,΢ ĳ x y)=_
  rw [℆ m b S c (΢ ĳ) (λ x↦ by simp [΢]) a]
  simp_rw [έ ĳ _ _,Ἡ ĳ Ţ]; simp only [ā]; congr 1; exact ē rfl λ _ _↦ by ring
end
section
variable {G:Ξ V I} {θ γ c η:ℝ}
lemma Φ.ὁ (h:Φ V I G θ γ c η) (hη:η< θ):0< G.Ϗ:=by
  have a:(2:ℝ)≤ card V:=by exact_mod_cast h.ἄ
  exact (î (î (ò hη) (by linarith)) (by linarith)).trans_le h.ἅ
lemma Φ.῾ (h:Φ V I G θ γ c η) (hη:η< θ) (x y:V):G.ϛ x y≤(1/(θ-η))*΢ ĳ x y:=by
  have d:(2:ℝ)≤ card V:=by exact_mod_cast h.ἄ
  have a:0<ń V*((ń V)-1):=î (by linarith) (by linarith)
  by_cases b:x=y
  · subst y
    simp [G.ℙ,΢]
  · rw [show ΢ ĳ x y=1/((ń V)*((ń V)-1)) by simp [΢,b]]
    unfold Ξ.ϛ; split_ifs
    · exact (one_div_le_one_div_of_le (î (ò hη) a) (by simpa [ő] using h.ἅ)).trans_eq (by rw [one_div_mul_one_div])
    · positivity
lemma Φ.ᾜ (h:Φ V I G θ γ c η) (hθ:0< θ) (hη:η≤ θ/2) (x y:V):G.ϛ x y≤(2/θ)*΢ ĳ x y:=
  (h.῾ (by linarith) x y).trans (Ä ((ï (by linarith) hθ).mpr (by linarith)) (by
    unfold ΢; split_ifs
    · have:(2:ℝ)≤ card V:=by exact_mod_cast h.ἄ
      simp only [Č]; exact Æ zero_le_one (Å (by linarith) (by linarith))
    · exact ň))
lemma Φ.ῳ (h:Φ V I G θ γ c η) (hη:η< θ) (_:0≤ η) (m:ŕ V) (b:ℝ) (S:V→ ℝ) (f:∀ x,0≤ S x) (e:∀ x y,x≠y→ ϭ m x y=b+S x+S y):
    ű m (Ÿ ĳ)-(2-2*((θ-η)/(θ+η/8)))*(∑ x,ŭ ĳ x*S x)≤ ű m G.ἲ:=by
  change _≤ ű m (λ C↦ ∑ x∈C,∑ y∈C,G.ϛ x y)
  rw [℆ m b S e G.ϛ G.ℙ (G.᾽ (h.ὁ hη)),℉ m b S e h.ἄ]
  have g:(2:ℝ)≤ card V:=by exact_mod_cast h.ἄ
  have d x:2*((θ-η)/(θ+η/8))*ŭ ĳ x≤(∑ y,G.ϛ x y)+(∑ y,G.ϛ y x):=by
    rw [show (∑ y,G.ϛ x y)+(∑ y,G.ϛ y x)=G.ό (-1) ĳ x/G.Ϗ by simp only [Ξ.ϛ,Ξ.὆,Ξ.Ᾰ,mem_filter,mem_univ,true_and,←Ė,ĕ,ŀ,Ξ.ό,add_div,mul_one_div]]
    have a:=div_le_div₀ ((Å (Å (by norm_num) (ñ hη.le)) (by linarith)).trans (h.ό x)) (h.ό x) (h.ὁ hη) h.Ὡ
    rwa [show (2*(θ-η)*((ń V)-1))/((θ+η/8)*ń V*((ń V)-1))=2*((θ-η)/(θ+η/8))*ŭ ĳ x by simp [ŭ]; field_simp [show (ń V)≠0 by linarith,show (ń V)-1≠0 by linarith,show θ+η/8≠0 by linarith]] at a
  have a:=Ē (s:=ĳ) λ x _↦ Ä (d x) (f x)
  rw [show (∑ x:V,2*((θ-η)/(θ+η/8))*ŭ ĳ x*S x)=(2*((θ-η)/(θ+η/8)))*(∑ x:V,ŭ ĳ x*S x) by simp [ā,ő]] at a
  linarith
variable (Š š:V→ K) (ţ:ψ Š) (Ū:ψ š)
def ὚:ℝ:=ű (Ϫ Š š ţ Ū) (Ÿ ĳ)
def ὎:ℝ:=∑ x,ŭ ĳ x*ϴ Š š ţ Ū x
lemma ὃ:0≤ ὚ Š š ţ Ū:=Ą λ C _↦ Å (Ἕ Š š ţ Ū C) (ἰ _ _)
lemma Ἵ:0≤ ὎ Š š ţ Ū:=Ą λ x _↦ Å (by simp only [ŭ,mem_univ,ite_true]; positivity) (῕ Š š ţ Ū x)
lemma Φ.℈ (h:Φ V I G θ γ c η) (hη:η< θ) (t:I→ K) (ž:∀ e y,y∈G.t e→(Š (G.s e)-Š y)*(š (G.s e)-š y)=t e)
    (τ lam H:ℝ) (f:0≤ lam) (d:lam≤ 1/2) (hτ:0< τ) (hτ1:τ≤ 1) (hτn:2≤ τ*ń V) (l:0≤ H):
    ű (Ϫ Š š ţ Ū) (Ϡ G.ź (λ e↦ ŭ (G.t e)) G.s lam)≤
      (2*lam/τ^2+2*lam/(θ-η))*὚ Š š ţ Ū+(2*τ/(θ-η))*὎ Š š ţ Ū+4*lam*H+32*exp (-H/2):=by
  have g e:(G.t e).Nonempty:=ĉ (by exact_mod_cast ((Ù (by exact_mod_cast (by have:=h.ἄ; omega:0< card V)) γ).trans (h.Ϙ e)))
  have j:=𝒷 Š š ţ Ū h.ἄ G.ź (λ e↦ ŭ (G.t e)) G.s t G.Ϧ (G.ἵ (h.ὁ hη)) (λ e y↦ by unfold ŭ; split_ifs <;> positivity)
    (λ e↦ ϳ _ (g e)) (λ e↦ by simp [ŭ,G.Ὤ]) (λ e y k↦ ž e y (by by_contra Ţ; exact k (by simp [ŭ,Ţ])))
    (1/(θ-η)) τ lam H (by positivity) f d hτ hτ1 hτn l
    (λ a b i↦ by simpa [Ἶ,G.ᾛ,΢,i,Ì,ő,Ŕ,mul_left_comm] using h.῾ hη a b)
  rw [show 2*(1/(θ-η))*τ/ń V*(∑ x,ϴ Š š ţ Ū x)=(2*τ/(θ-η))*὎ Š š ţ Ū by
    rw [show ὎ Š š ţ Ū=(∑ x:V,ϴ Š š ţ Ū x)/ń V by simp [὎,ŭ,ă]; exact ē rfl λ _ _↦ by ring]; ring] at j
  convert j using 1
  unfold ὚
  ring
end
lemma Ἦ (w:I→ ℝ) (B:I→ σ P) (T:ℝ) (a:∀ i,0≤ w i) (C:σ P):0≤ ϋ w B T C:=by
  unfold ϋ; split_ifs
  · exact Ą λ i _↦ Å (a i) (ë _)
  · exact Å (by norm_num) (Ą λ i _↦ Å (a i) (by split_ifs <;> positivity))
structure 𝓎 where
  V:ℕ→ Type
  I:ℕ→ Type
  K:ℕ→ Type
  ῧ:∀ j,υ (V j)
  Ῠ:∀ j,υ (I j)
  Ῡ:∀ j,χ (V j)
  ῦ:∀ j,Field (K j)
  ῥ:∀ j,Β (K j)
  G:∀ j,Ξ (V j) (I j)
  θ:ℝ
  γ:ℝ
  c:ℝ
  η:ℕ→ ℝ
  Š:∀ j,V j→ K j
  š:∀ j,V j→ K j
  ţ:∀ j,ψ (Š j)
  Ū:∀ j,ψ (š j)
  hθ:0< θ
  hγ:0< γ
  hγ1:γ< 1
  ų:0< c
  ųγ:c< γ
  Ţ:ϖ (λ j↦(card (V j):ℝ)) ϵ ϵ
  hη:ϖ η ϵ (𝓝 0)
  hη0:∀ j,0≤ η j
  hηb:∀ j,η j≤ θ/2
  Ű:∀ j,Φ (V j) (I j) (G j) θ γ c (η j)
  t:∀ j,I j→ K j
  ž:∀ j e y,y∈(G j).t e→(Š j ((G j).s e)-Š j y)*(š j ((G j).s e)-š j y)=t j e
instance (S:𝓎) (j:ℕ):υ (S.V j):=S.ῧ j
instance (S:𝓎) (j:ℕ):υ (S.I j):=S.Ῠ j
instance (S:𝓎) (j:ℕ):χ (S.V j):=S.Ῡ j
instance (S:𝓎) (j:ℕ):Field (S.K j):=S.ῦ j
instance (S:𝓎) (j:ℕ):Β (S.K j):=S.ῥ j
abbrev 𝓎.W (S:𝓎) (j:ℕ):=὚ (S.Š j) (S.š j) (S.ţ j) (S.Ū j)
abbrev 𝓎.A (S:𝓎) (j:ℕ):=὎ (S.Š j) (S.š j) (S.ţ j) (S.Ū j)
abbrev 𝓎.m (S:𝓎) (j:ℕ):=Ϫ (S.Š j) (S.š j) (S.ţ j) (S.Ū j)
abbrev 𝓎.n (S:𝓎) (j:ℕ):ℝ:=card (S.V j)
def ᾇ (S:𝓎) (j:ℕ):=ű (S.m j) (ϋ (S.G j).ź (S.G j).t (S.n j^(1-S.c)))
lemma ᾳ (S:𝓎):ϖ (λ j↦ ᾇ S j/(S.W j+S.A j+1)) ϵ (𝓝 0)∧
    ϖ (λ j↦ ű (S.m j) (ϋ ((S.G j).϶ (S.n j^S.γ)) ((S.G j).ϥ (S.n j^S.γ)) (S.n j^(1-S.c)))/(S.W j+S.A j+1)) ϵ (𝓝 0):=by
  let D j:=ű (S.m j) (λ C↦ if (#C:ℝ)≤ S.n j^(1-S.c) then Ÿ ĳ C else 0)
  have R j:0≤ D j:=Ą λ C _↦ Å (Ἕ _ _ _ _ C) (by dsimp; split_ifs; exact ἰ _ _; exact ň)
  have g j:0< S.W j+S.A j+1:=by linarith [ὃ (S.Š j) (S.š j) (S.ţ j) (S.Ū j),Ἵ (S.Š j) (S.š j) (S.ţ j) (S.Ū j)]
  have hHS:ϖ (λ j↦ D j/(S.W j+S.A j+1)) ϵ (𝓝 0):=by
    have Z:ϖ (λ j↦ 1/log (S.n j)) ϵ (𝓝 0):=tendsto_const_nhds.div_atTop (Real.tendsto_log_atTop.comp S.Ţ)
    refine tendsto_order.mpr ⟨λ a Y↦ Ĺ λ j↦ Y.trans_le (Æ (R j) (g j).le),λ ε hε↦ ?_⟩
    let τ:=min 1 (ε*S.θ/16)
    have hτ:0< τ:=lt_min one_pos (by have:=S.hθ; positivity)
    have hτb:2*τ/S.θ≤ ε/8:=(Ï S.hθ).mpr (by have:=min_le_right (1:ℝ) (ε*S.θ/16); dsimp [τ]; linarith [S.hθ])
    have htE:ϖ (λ H:ℝ↦ 32*exp (-H/2)) ϵ (𝓝 0):=by
      simpa [Ņ,neg_div] using (Real.tendsto_exp_neg_atTop_nhds_zero.comp (by simpa [Ì,Ŕ] using (tendsto_const_mul_atTop_of_pos (by norm_num:(0:ℝ)< 1/2)).mpr tendsto_id)).const_mul 32
    obtain ⟨H,hH,hHb⟩:=(Ļ (0:ℝ) |>.and (htE.eventually (ļ (by linarith:(0:ℝ)< ε/8)))).exists
    let a j:=2*(1/log (S.n j))/τ^2+2*(1/log (S.n j))/(S.θ-S.η j)+((S.θ+S.η j)/(S.θ-S.η j)-1)
    let b j:=2*τ/(S.θ-S.η j)+(2-2*((S.θ-S.η j)/(S.θ+S.η j/8)))
    let e j:=4*(1/log (S.n j))*H+32*exp (-H/2)
    have hθm:ϖ (λ j↦ S.θ-S.η j) ϵ (𝓝 S.θ):=by simpa using tendsto_const_nhds.sub S.hη
    have hθp:ϖ (λ j↦ S.θ+S.η j) ϵ (𝓝 S.θ):=by simpa using tendsto_const_nhds.add S.hη
    have hθ8:ϖ (λ j↦ S.θ+S.η j/8) ϵ (𝓝 S.θ):=by simpa using tendsto_const_nhds.add (S.hη.div_const 8)
    have Y:ϖ a ϵ (𝓝 0):=by simpa [a,S.hθ.ne',Pi.div_apply] using (((Z.const_mul 2).div_const (τ^2)).add ((Z.const_mul 2).div hθm S.hθ.ne')).add ((hθp.div hθm S.hθ.ne').sub (ĺ (x:=(1:ℝ))))
    have hb:ϖ b ϵ (𝓝 (2*τ/S.θ)):=by simpa [b,S.hθ.ne',Pi.div_apply] using ((ĺ (x:=2*τ)).div hθm S.hθ.ne').add ((ĺ (x:=(2:ℝ))).sub ((hθm.div hθ8 S.hθ.ne').const_mul 2))
    have he:ϖ e ϵ (𝓝 (32*exp (-H/2))):=by simpa [e] using ((Z.const_mul 4).mul_const H).add (ĺ (x:=32*exp (-H/2)))
    filter_upwards [(Y.add hb |>.add he).eventually (ļ (by linarith:0+2*τ/S.θ+32*exp (-H/2)< ε)),
      S.hη.eventually (ļ S.hθ),(Real.tendsto_log_atTop.comp S.Ţ).eventually (Ļ (2:ℝ)),
      S.Ţ.eventually (Ļ (2/τ))] with j hjlt pη hjlog hjn
    let G:=S.G j
    let L:=1/log (S.n j)
    have Ű:=S.Ű j
    have hη0:=S.hη0 j
    have hnR:(2:ℝ)≤ S.n j:=by dsimp [𝓎.n]; exact_mod_cast Ű.ἄ
    have hne (k:S.I j):(G.t k).Nonempty:=ĉ (by exact_mod_cast ((Ù (by linarith:0< S.n j) S.γ).trans (Ű.Ϙ k)))
    have Q (C:σ (S.V j)) (c0:ℝ) (hc0:0≤ c0) (hb':G.ί L C≤ c0*(#C:ℝ)*((#C:ℝ)-1)):G.ί L C/G.Ϗ≤(c0/(S.θ-S.η j))*Ÿ ĳ C:=by
      have hC0:0≤(#C:ℝ)*((#C:ℝ)-1):=by
        by_cases hz:#C=0
        · simp [hz]
        · have:(1:ℝ)≤ #C:=by exact_mod_cast (by omega:1≤ #C)
          nlinarith
      refine (div_le_div₀ (by simpa [ő] using Å hc0 hC0) hb' (î (î (ò pη) (by linarith)) (by linarith)) Ű.ἅ).trans_eq ?_
      rw [ᾨ]
      simp
      field_simp
    have hSY (C:σ (S.V j)):G.ἲ C=Ϡ G.ź (λ k↦ ŭ (G.t k)) G.s L C+G.ί L C/G.Ϗ:=by
      classical
      rw [G.Ὰ,ᾉ]
      unfold Ϡ Ξ.ί
      simp only [ă,←ÿ,ite_div,zero_div]
      refine ē rfl λ k _↦ ?_
      have hk:À< #(G.t k):=by have:=hne k; positivity
      have hm:ů (ŭ (G.t k)) C=(#(G.t k∩C):ℝ)/#(G.t k):=by rw [ů,Ἣ]; rfl
      have E:G.ź k*ů (ŭ (G.t k)) C=(#(G.t k∩C):ℝ)/G.Ϗ:=by rw [hm,Ξ.ź]; field_simp
      simp only [show L*(#(G.t k):ℝ)≤(#(G.t k∩C):ℝ)↔L≤ ů (ŭ (G.t k)) C by rw [hm,Ð hk]]
      by_cases U:G.s k∈C <;> by_cases q:ů (ŭ (G.t k)) C< L
      · simp [U,q,not_le.mpr q]
      · simp [U,q,Î q,E]
      · simp [U]
      · simp [U]
    have hpt (C:σ (S.V j)):G.ἲ C≤ Ϡ G.ź (λ k↦ ŭ (G.t k)) G.s L C+((S.θ+S.η j)/(S.θ-S.η j))*Ÿ ĳ C-(S.θ/(S.θ-S.η j))*(if (#C:ℝ)≤ S.n j^(1-S.c) then Ÿ ĳ C else 0):=by
      rw [hSY C]; by_cases hC:(#C:ℝ)≤ S.n j^(1-S.c)
      · rw [ŋ hC]; have:=Q C (S.η j) hη0 (Ű.Ὢ C hC); have:((S.θ+S.η j)/(S.θ-S.η j))*Ÿ ĳ C-(S.θ/(S.θ-S.η j))*Ÿ ĳ C=(S.η j/(S.θ-S.η j))*Ÿ ĳ C:=by ring
        linarith
      · simp only [Ō hC,ŏ,Ř]; exact add_le_add_right (Q C (S.θ+S.η j) (by linarith [S.hθ]) (Ű.subset C)) _
    have l:=Ē (s:=ĳ) λ C _↦ Ã (hpt C) (Ἕ (S.Š j) (S.š j) (S.ţ j) (S.Ū j) C)
    change ű (S.m j) G.ἲ≤ _ at l
    simp only [Ŏ,ō,Ā,ÿ] at l
    have hcm (r:ℝ) (f:σ (S.V j)→ ℝ):(∑ C,S.m j C*(r*f C))=r*ű (S.m j) f:=by simp only [ű,ā]; exact ē rfl λ _ _↦ by ring
    simp only [hcm] at l
    have hlo:=Ű.ῳ pη hη0 (S.m j) (὜ (S.Š j) (S.š j) (S.ţ j) (S.Ū j)) (ϴ (S.Š j) (S.š j) (S.ţ j) (S.Ū j)) (῕ _ _ _ _) (ᾌ _ _ _ _ Ű.ἄ)
    have htS:=Ű.℈ (S.Š j) (S.š j) (S.ţ j) (S.Ū j) pη (S.t j) (S.ž j) τ L H (by positivity) (one_div_le_one_div_of_le (by norm_num) hjlog) hτ (Ŋ _ _) (by have:=(Ï hτ).mp hjn; nlinarith) hH
    have hj':D j≤ a j*S.W j+b j*S.A j+e j:=by
      have:=Ä ((one_le_div (ò pη)).mpr (by linarith):1≤ S.θ/(S.θ-S.η j)) (R j)
      change ű (S.m j) G.ἲ≤ ű (S.m j) _+((S.θ+S.η j)/(S.θ-S.η j))*S.W j-(S.θ/(S.θ-S.η j))*D j at l
      change S.W j-(2-2*((S.θ-S.η j)/(S.θ+S.η j/8)))*S.A j≤ ű (S.m j) G.ἲ at hlo
      dsimp [a,b,e,L] at *
      linarith
    have N:0≤ a j:=by have:0≤(S.θ+S.η j)/(S.θ-S.η j)-1:=ñ ((one_le_div (ò pη)).mpr (by linarith)); dsimp [a]; positivity
    have F:0≤ b j:=by
      have:(S.θ-S.η j)/(S.θ+S.η j/8)≤ 1:=(div_le_one (by linarith [S.hθ])).mpr (by linarith)
      have:0≤ 2-2*((S.θ-S.η j)/(S.θ+S.η j/8)):=by linarith
      dsimp [b]
      positivity
    have u:0≤ e j:=by dsimp [e]; positivity
    have v:0≤ S.W j:=ὃ _ _ _ _
    have z:0≤ S.A j:=Ἵ _ _ _ _
    exact ((Ï (g j)).mpr (by nlinarith only [hj',v,z,N,F,u,Å N z,Å F v,Å u v,Å u z])).trans_lt hjlt
  have go {J:ℕ→ Type} [∀ j,υ (J j)] (w:∀ j,J j→ ℝ) (B:∀ j,J j→ σ (S.V j))
      (hw:∀ j i,0≤ w j i) (hW:∀ j,(∑ i,w j i)≤ 1) (o:∀ j i,S.n j^S.γ≤(#(B j i):ℝ))
      (T:∀ j x,(∑ i,w j i*ŭ (B j i) x)≤(2/S.θ)*ŭ ĳ x):
      ϖ (λ j↦ ű (S.m j) (ϋ (w j) (B j) (S.n j^(1-S.c)))/(S.W j+S.A j+1)) ϵ (𝓝 0):=by
    have hcT:ϖ (λ j↦ S.n j^(S.c-S.γ)) ϵ (𝓝 0):=by convert (ý (by linarith [S.ųγ]:0< S.γ-S.c)).comp S.Ţ using 1; ext j; congr 1; ring
    refine squeeze_zero' (Ĺ λ j↦ Æ (Ą λ C _↦ Å (Ἕ _ _ _ _ C) (Ἦ _ _ _ (hw j) C)) (g j).le) ?_
      (by convert (hcT.const_mul (4*(2/S.θ+1))).add (hHS.const_mul (4*(2/S.θ))) using 1; simp)
    filter_upwards [S.Ţ.eventually (Ļ (2:ℝ)),((ü S.hγ).comp S.Ţ).eventually (Ļ (2:ℝ))] with j hjn pγ
    dsimp [Ņ,𝓎.n] at pγ
    have d:0< S.n j:=by linarith
    have O {k:ℝ} (hnk:S.n j^S.γ≤ k):1/(k-1)≤ 2/S.n j^S.γ:=(ï (by linarith) (by linarith)).mpr (by linarith)
    have X:=⅋ _ (Ἕ (S.Š j) (S.š j) (S.ţ j) (S.Ū j)) _ _ (ᾌ _ _ _ _ (by exact_mod_cast hjn))
      (w j) (B j) (S.n j^(1-S.c)) (2/S.θ) (2/S.n j^S.γ) (S.n j^(-S.c)) (hw j) (hW j)
      (Ú (by linarith) (by linarith [S.ųγ,S.hγ1])) (by have:=S.hθ; positivity) (by positivity) (Ù d _)
      (by rw [show S.n j^(-S.c)*S.n j=S.n j^(-S.c)*S.n j^(1:ℝ) by rw [è],←Real.rpow_add d]; exact le_of_eq (by congr 1; ring))
      (λ i↦ by exact_mod_cast pγ.trans (o j i)) (λ i↦ O (o j i)) (O (by simpa using é (by linarith:1≤ S.n j) S.hγ1.le)) (T j)
    rw [show 2*(2/S.n j^S.γ)*(2/S.θ+1)/S.n j^(-S.c)=4*(2/S.θ+1)*S.n j^(S.c-S.γ) by rw [Real.rpow_sub d,Real.rpow_neg d.le]; field_simp; ring] at X
    change _≤ 4*(2/S.θ+1)*S.n j^(S.c-S.γ)*S.W j+4*(2/S.θ)*D j at X
    have hr:=(div_le_one (g j)).mpr (by linarith [Ἵ (S.Š j) (S.š j) (S.ţ j) (S.Ū j)]:S.W j≤ S.W j+S.A j+1)
    have h1:=Ö X (g j).le
    have h2:=Ã hr (show 0≤ 4*(2/S.θ+1)*S.n j^(S.c-S.γ) by have:=S.hθ; positivity)
    rw [add_div,mul_div_assoc,mul_div_assoc] at h1
    linarith
  have q j:0<(S.G j).Ϗ:=(S.Ű j).ὁ (by linarith [S.hηb j,S.hθ])
  have hd j x y:=(S.Ű j).ᾜ S.hθ (S.hηb j) x y
  exact ⟨go (λ j↦(S.G j).ź) (λ j↦(S.G j).t) (λ j↦(S.G j).Ϧ) (λ j↦((S.G j).ἵ (q j)).le) (λ j e↦((S.Ű j).Ϙ e).le) (λ j x↦(S.G j).ᾢ _ (hd j) (S.Ű j).ἄ x),
    go (λ j↦(S.G j).϶ (S.n j^S.γ)) (λ j↦(S.G j).ϥ (S.n j^S.γ)) (λ j y↦(S.G j).ὣ _ y) (λ j↦(S.G j).῍ _ (q j))
      (λ j y↦(S.G j).ᾠ _ (by simpa using é (by exact_mod_cast (by have:=(S.Ű j).ἄ; omega:1≤ card (S.V j)):(1:ℝ)≤ S.n j) S.hγ1.le) y)
      (λ j x↦(S.G j).ℏ _ _ (hd j) (S.Ű j).ἄ x)⟩
lemma 𝒜 (w:I→ ℝ) (B:I→ σ P) (T M κ:ℝ) (d:∀ i,0≤ w i) (q:(∑ i,w i)≤ 1) (o:1≤ T) (hκ:0≤ κ) (j:∀ i,2/(#(B i):ℝ)≤ κ)
    (c:∀ x,(∑ i,w i*ŭ (B i) x)≤ M*ŭ ĳ x) (C:σ P):(∑ i,w i*(Ŭ (B i) C)^2)≤ 2*ϋ w B T C+4*Ÿ ĳ C+κ*M*Ŭ ĳ C:=by
  have a:=Έ w B C M c
  have g:0≤ M*Ŭ ĳ C:=(Ą λ i _↦ Å (d i) (ἑ _ _)).trans a
  unfold ϋ; split_ifs with b
  · have e:2≤ #C:=by exact_mod_cast (show (1:ℝ)< #C from o.trans_lt b)
    have f:=(ύ C e).1
    have p:(∑ i,w i*(Ŭ ĳ C)^2)≤(Ŭ ĳ C)^2:=by rw [←Ă]; nlinarith [ë (Ŭ ĳ C)]
    have l:(∑ i,w i*(Ŭ (B i) C)^2)≤ 2*(∑ i,w i*(Ŭ (B i) C-Ŭ ĳ C)^2)+2*(∑ i,w i*(Ŭ ĳ C)^2):=by
      simp [ā,←ÿ]
      exact Ē λ i _↦ by nlinarith [Ã (show (Ŭ (B i) C)^2≤ 2*(Ŭ (B i) C-Ŭ ĳ C)^2+2*(Ŭ ĳ C)^2 by nlinarith [ë (Ŭ (B i) C-2*Ŭ ĳ C)]) (d i)]
    nlinarith [Å hκ g]
  · have l:(∑ i,w i*(Ŭ (B i) C)^2)≤(∑ i,w i*(if 2/(#(B i):ℝ)≤ Ŭ (B i) C then (Ŭ (B i) C)^2 else 0))+κ*(∑ i,w i*Ŭ (B i) C):=by
      simp [ā,←ÿ]
      refine Ē λ i _↦ ?_
      split_ifs with k
      · nlinarith [Å hκ (Å (d i) (ἑ (B i) C))]
      · have:=Ã ((le_of_lt (Í k)).trans (j i)) (Å (d i) (ἑ (B i) C))
        nlinarith
    have:=Ã a hκ
    nlinarith [ἰ ĳ C]
lemma ℿ {w:I→ ℝ} {B:I→ σ P} (c:I→ P) (T δ:ℝ) (f:∀ i,0≤ w i) (hδ:0< δ) (g:∀ i,2/(#(B i):ℝ)≤ 2*δ) (C:σ P) (p:Ŭ ĳ C≤ δ):
    (∑ i,w i*(if c i∈C then Ŭ (B i) C else 0))≤(∑ i,w i*(if c i∈C∧Ŭ (B i) C< 2*δ then Ŭ (B i) C else 0))+(2/δ)*ϋ w B T C:=by
  let a i:=if T< #C then (Ŭ (B i) C-Ŭ ĳ C)^2 else (1/2)*(if 2/(#(B i):ℝ)≤ Ŭ (B i) C then (Ŭ (B i) C)^2 else 0)
  have j:ϋ w B T C=∑ i,w i*a i:=by unfold ϋ a; split_ifs <;> simp [ā]; exact ē rfl λ _ _↦ by simp [mul_left_comm]
  rw [j,ā,←ÿ]
  refine Ē λ i _↦ ?_
  have e:(if c i∈C then Ŭ (B i) C else 0)≤(if c i∈C∧Ŭ (B i) C< 2*δ then Ŭ (B i) C else 0)+(2/δ)*a i:=by
    by_cases d:c i∈C
    · by_cases b:Ŭ (B i) C< 2*δ
      · have:0≤ a i:=by dsimp [a]; split_ifs <;> positivity
        simp [d,b]
        positivity
      · have k:2*δ≤ Ŭ (B i) C:=Î b
        simp [d,b,and_false,reduceIte]
        rw [show (2/δ)*a i=2*a i/δ by ring]; refine (Ð hδ).mpr ?_
        dsimp [a]; split_ifs with o l
        · nlinarith
        · nlinarith
        · linarith [g i]
    · have:0≤ a i:=by dsimp [a]; split_ifs <;> positivity
      simp [d]
      positivity
  have:=Ã e (f i)
  linarith
def Ἑ (p a b:P→ ℝ):ℝ:=∑ x,∑ y,p x*p y*min (a x) (b y)
namespace Γ
variable (d:Γ P)
def ϻ (p:P→ ℝ) (r:ℝ):ℝ:=∑ x,p x*d.Τ r x
lemma ℠ (Ţ:2≤ card P) (x:P):∃ f:ℝ,f≤ d.M∧(λ r↦ d.Τ r x)=(Ioc f d.M).indicator (λ _↦(1:ℝ)):=by
  have b (r:ℝ):x∈d.Ἒ r↔card P< 2*#(d.ŵ r x):=
    ⟨λ a↦ by obtain ⟨C,j,a⟩:=mem_biUnion.mp a; have ų:=(d.Ἓ r C).mp j; simpa [d.Ἠ ų.1 a] using ų.2,
     λ a↦ by have ų:d.ŵ r x∈d.ſ r:=(d.Ἓ r _).mpr ⟨d.Ὂ _ _,a⟩; rw [d.ὐ ų]; exact d.ὂ r x⟩
  have l (r:ℝ):x∈d.Ἒ r↔∃ C:σ P,card P< 2*#C∧∀ y∈C,d.ύ r x y:=
    (b r).trans ⟨λ ų↦ ⟨d.ŵ r x,ų,λ y i↦ (d.ϫ r x y).mp i⟩,λ ⟨C,ų,hs⟩↦ by have:=Ċ (λ y i↦ (d.ϫ r x y).mpr (hs y i)); omega⟩
  have o:IsClosed {r:ℝ | x∈d.Ἒ r}:=by
    simp_rw [l,ofPred_exists]
    refine isClosed_iUnion_of_finite λ C↦ ?_
    simp [ofPred_and]; refine IsClosed.inter (by grind) ?_
    simp_rw [ofPred_forall]
    refine isClosed_iInter λ y↦ isClosed_iInter λ _↦ ?_
    by_cases c:x=y
    · simp [ύ,c]
    · simp [ύ,c,false_or]
      exact isClosed_le continuous_id continuous_const
  have g {r:ℝ} (a:x∈d.Ἒ r):r≤ d.M:=by obtain ⟨C,j,_⟩:=mem_biUnion.mp a; exact (d.ᾅ Ţ r).mp ⟨C,j⟩
  let f:=sSup {r:ℝ | x∈d.Ἒ r}
  have k:Set.Nonempty {t:ℝ | x∈d.Ἒ t}:=⟨-d.ϐ,(b _).mpr (by rw [d.Ἷ ň,Č]; omega)⟩
  have e:BddAbove {t:ℝ | x∈d.Ἒ t}:=⟨d.M,λ _ ž↦ g ž⟩
  have h (r:ℝ):x∈d.Ἒ r↔r≤ f:=⟨λ a↦ le_csSup e a,λ p↦ (b r).mpr (by have:=Ċ (d.Ὦ p x); have:=(b f).mp (o.csSup_mem k e); omega)⟩
  refine ⟨f,g ((h f).mpr ň),funext λ r↦ ?_⟩
  simp [Τ,d.ᾅ Ţ,h,not_le,Set.indicator,Set.mem_Ioc]
  congr 1
  exact propext and_comm
lemma ᾮ (Ţ:2≤ card P) (x y:P):Integrable (λ r↦ d.Τ r x*d.Τ r y)∧min (d.Ů x) (d.Ů y)=∫ r,d.Τ r x*d.Τ r y:=by
  obtain ⟨j,e,h⟩:=d.℠ Ţ x
  obtain ⟨i,c,g⟩:=d.℠ Ţ y
  have f:(λ r↦ d.Τ r x*d.Τ r y)=(Ioc (max j i) d.M).indicator (λ _↦Á):=by
    funext r; rw [congrFun h r,congrFun g r]; simp [Set.indicator,Set.mem_Ioc]; split_ifs <;> grind
  refine ⟨by rw [f,ĵ ŝ]; simp,?_⟩
  have b {a:ℝ} (k:a≤ d.M):(∫ r:ℝ,(Ioc a d.M).indicator (λ _↦(1:ℝ)) r)=d.M-a:=by simp [k]
  rw [f,b (max_le e c),show d.Ů x=d.M-j by unfold Ů; rw [h,b e],show d.Ů y=d.M-i by unfold Ů; rw [g,b c]]; grind
lemma ℌ (p:P→ ℝ) (r:ℝ):(d.ϻ p r)^2=∑ x,∑ y,p x*p y*(d.Τ r x*d.Τ r y):=by
  unfold ϻ; rw [pow_two,Ă]; simp [ā]; exact ē rfl λ _ _↦ ē rfl λ _ _↦ by ring
lemma 𝒸 (c:Γ P) (Ţ:2≤ card P) (p:P→ ℝ) (v:∀ x,0≤ p x):
    (∑ x,∑ y,p x*p y*min (d.Ů x+c.Ů x) (d.Ů y+c.Ů y))≤ 2*((∫ r,(d.ϻ p r)^2)+(∫ r,(c.ϻ p r)^2)):=by
  have s (e:Γ P):Ἑ p e.Ů e.Ů=∫ r,(e.ϻ p r)^2:=by
    simp [e.ℌ]
    rw [ę _ λ x _↦ Ę _ λ y _↦ (e.ᾮ Ţ x y).1.const_mul _]
    simp_rw [ę _ λ y _↦ (e.ᾮ Ţ _ y).1.const_mul _,Ě]
    simp [Ἑ,(e.ᾮ Ţ _ _).2]
  rw [←s d,←s c]
  let f (a:ℝ):ℝ→ ℝ:=(Ioc 0 a).indicator (λ _↦ 1)
  have j a:Integrable (f a):=by rw [show f a=_ from rfl,ĵ ŝ]; simp
  let h (a:P→ ℝ) (r:ℝ):=∑ x,p x*f (a x) r
  have q (a b:P→ ℝ):(λ r↦ h a r*h b r)=λ r↦ ∑ x,∑ y,(p x*p y)*f (min (a x) (b y)) r:=by
    funext r
    dsimp [h]
    rw [Ă]
    simp [ā]
    refine ē rfl λ x _↦ ē rfl λ y _↦ ?_
    have u:f (a x) r*f (b y) r=f (min (a x) (b y)) r:=by dsimp [f]; simp [Set.indicator,Set.mem_Ioc]; split_ifs <;> grind
    rw [←u]
    ring
  have g (a b:P→ ℝ):Ť (λ r↦ h a r*h b r):=by rw [q]; exact Ę _ λ x _↦ Ę _ λ y _↦ (j _).const_mul _
  have i (a b:P→ ℝ) (l:∀ x,0≤ a x) (k:∀ x,0≤ b x):Ἑ p a b=∫ r,h a r*h b r:=by
    rw [q,ę _ λ x _↦ Ę _ λ y _↦ (j _).const_mul _]
    simp_rw [ę _ λ y _↦ (j _).const_mul _,Ě]
    simp [f,le_min (l _) (k _),Ἑ]
  have o (a b:P→ ℝ) (l:∀ x,0≤ a x) (k:∀ x,0≤ b x):2*Ἑ p a b≤ Ἑ p a a+Ἑ p b b:=by
    rw [i a b l k,i a a l l,i b b k k,←Ě,←Ĝ (g a a) (g b b)]
    exact Ğ ((g a b).const_mul 2) ((g a a).add (g b b)) λ r↦ by dsimp [Ń]; nlinarith [ë (h a r-h b r)]
  have w:Ἑ p (d.Ů+c.Ů) (d.Ů+c.Ů)≤ Ἑ p d.Ů d.Ů+Ἑ p d.Ů c.Ů+Ἑ p c.Ů d.Ů+Ἑ p c.Ů c.Ů:=by
    unfold Ἑ
    simp [←ÿ]
    refine Ē λ x _↦ Ē λ y _↦ ?_
    have t:min (d.Ů x+c.Ů x) (d.Ů y+c.Ů y)≤ min (d.Ů x) (d.Ů y)+min (d.Ů x) (c.Ů y)+min (c.Ů x) (d.Ů y)+min (c.Ů x) (c.Ů y):=by
      have:=d.Ἂ x
      have:=c.Ἂ x
      have:=d.Ἂ y
      have:=c.Ἂ y
      grind
    simpa [Ń,ō] using Ã t (Å (v x) (v y))
  have:=o d.Ů c.Ů d.Ἂ c.Ἂ; have:=o c.Ů d.Ů c.Ἂ d.Ἂ; exact (w.trans (by linarith))
lemma ™ (Ţ:2≤ card P) (w:I→ ℝ) (B:I→ σ P) (T M κ:ℝ)
    (v:∀ i,0≤ w i) (N:(∑ i,w i)≤ 1) (E:1≤ T) (hκ:0≤ κ) (O:∀ i,2≤ #(B i)) (H:∀ i,2/(#(B i):ℝ)≤ κ)
    (g:∀ x,(∑ i,w i*ŭ (B i) x)≤ M*ŭ ĳ x):
    (∑ i,w i*(∫ r,(d.ϻ (ŭ (B i)) r)^2))≤ 2*ű d.ū (ϋ w B T)+4*ű d.ū (Ÿ ĳ)+κ*M*(∑ x,ŭ ĳ x*d.Ů x):=by
  let f C:=2*ϋ w B T C+4*Ÿ ĳ C
  have D C (k:#C≤ 1):f C=0:=by simp [f,ῠ w B T E O C k,ᾱ ĳ C k]
  have e (p:P→ ℝ):Ť (λ r↦ (d.ϻ p r)^2):=by simp only [d.ℌ]; exact Ę _ λ x _↦ Ę _ λ y _↦ (d.ᾮ Ţ x y).1.const_mul _
  have l:Ť (λ r↦ ∑ i,w i*(d.ϻ (ŭ (B i)) r)^2):=Ę _ λ i _↦ (e _).const_mul _
  have b:=d.ᾦ Ţ f D
  have a:Ť (λ r↦ κ*M*d.ϻ (ŭ ĳ) r):=(Ę _ λ x _↦ (d.Ὃ Ţ x).const_mul _).const_mul _
  have t r:(∑ i,w i*(d.ϻ (ŭ (B i)) r)^2)≤ d.ἀ f r+κ*M*d.ϻ (ŭ ĳ) r:=by
    have c C:0≤ f C:=Ç (Å (by norm_num) (Ἦ w B T v C)) (Å (by norm_num) (ἰ _ _))
    by_cases z:(d.ſ r).Nonempty
    · obtain ⟨G,Ű⟩:=z
      have o (A:σ P):d.ϻ (ŭ A) r=Ŭ A Gᶜ:=by
        have J x:ŭ A x*d.Τ r x=if x∈Gᶜ then ŭ A x else 0:=by simp only [Τ,show (d.ſ r).Nonempty from ⟨G,Ű⟩,d.ὐ Ű,true_and]; by_cases F:x∈G <;> simp [F]
        simp only [ϻ,J,ė,Ď,Ἣ]
      simp_rw [o]
      have u:f Gᶜ≤ d.ἀ f r:=by
        rw [d.ι,show d.ſ r={G} by ext C; simp only [mem_singleton]; exact ⟨λ k↦ d.ᾝ k Ű,λ h↦ h ▸ Ű⟩,sum_singleton]
        exact Ë (Ą λ C _↦ by split_ifs <;> first | exact c C | exact ň)
      exact (𝒜 w B T M κ v N E hκ H g Gᶜ).trans (Ø u ň)
    · have q (p:P→ ℝ):d.ϻ p r=0:=by simp [ϻ,Τ,z]
      simp only [q,zero_pow (by norm_num:2≠0),ŏ,ć,Ŗ]
      rw [d.ᾄ]; exact Ą λ C _↦ Å (by unfold count; grind) (c C)
  have j:=Ğ l (b.add a) t
  simp only [Ń] at j
  have s:(∫ r,d.ϻ (ŭ ĳ) r)=∑ x,ŭ ĳ x*d.Ů x:=by simp only [ϻ]; rw [ę _ λ x _↦ (d.Ὃ Ţ x).const_mul _]; simp [Ě,Ů]
  rw [ę _ λ i _↦ (e _).const_mul _,Ĝ b a,Ě,s,d.ὺ Ţ f D] at j
  simp only [Ě] at j
  rwa [show (∑ C,d.ū C*f C)=2*ű d.ū (ϋ w B T)+4*ű d.ū (Ÿ ĳ) by simp only [ű,f,ō,ÿ,ā]; congr 1 <;> exact ē rfl λ _ _↦ by ring] at j
end Γ
omit [χ P] in
lemma ℶ (p S L E:P→ ℝ) (c:ℝ) (g:∀ x,0≤ p x) (a:(∑ x,p x)=1) (d:∀ x,0≤ L x) (b:∀ x,p x≠0→ S x=c+L x-E x):
    (∑ x,p x*S x)-(∑ x,p x*L x)-(∑ x,p x*|E x|)≤ Ἑ p S S:=by
  have h:=Ē (s:=ĳ) λ x _↦ Ē (s:=ĳ) λ y _↦ show p x*p y*((S x+S y)/2-(L x+L y+|E x|+|E y|)/2)≤ p x*p y*min (S x) (S y) by
    by_cases f:p x=0
    · simp [f]
    by_cases e:p y=0
    · simp [e]
    · refine Ã (le_min ?_ ?_) (Å (g x) (g y))
      · have:=b x f
        have:=b y e
        have:=d x
        have:=d y
        have:=í (E x)
        have:=neg_abs_le (E y)
        linarith
      · have:=b x f
        have:=b y e
        have:=d x
        have:=d y
        have:=í (E y)
        have:=neg_abs_le (E x)
        linarith
  have i:(∑ x,∑ y,p x*p y*((S x+S y)/2-(L x+L y+|E x|+|E y|)/2))=(∑ x,p x*S x)-(∑ x,p x*L x)-(∑ x,p x*|E x|):=by
    simp_rw [show ∀ x y,p x*p y*((S x+S y)/2-(L x+L y+|E x|+|E y|)/2)=(p x*S x)*p y/2+p x*(p y*S y)/2-((p x*L x)*p y/2+p x*(p y*L y)/2+(p x*|E x|)*p y/2+p x*(p y*|E y|)/2) by intro x y; ring,
      Ā,ÿ,←ă,←ā,←Ă,a,œ,Œ]; ring
  rwa [i] at h
section
variable (Š š:P→ K) (ţ:ψ Š) (Ū:ψ š)
def Ὕ:σ (Α K):=by classical exact Ϩ Š ţ∪Ϩ š Ū
def Ϝ (f:Γ P→ Γ P→ ℝ):ℝ:=ϩ (Ὕ Š š ţ Ū) (λ v↦∫ ω,f (Ų Š v ω) (Ų š v ω) ∂Ź) (λ v↦ f (Ž Š ţ v) (Ž š Ū v))
def ἥ (f:Γ P→ Γ P→ ℝ):Prop:=∀ v:ℓ K,Ť (λ ω↦ f (Ų Š v ω) (Ų š v ω)) Ź
lemma ℴ {f g:Γ P→ Γ P→ ℝ} (c:ἥ Š š f) (b:ἥ Š š g) (a:∀ d d',f d d'≤ g d d'):Ϝ Š š ţ Ū f≤Ϝ Š š ţ Ū g:=
  ᾙ _ (λ v↦ Ğ (c v) (b v) λ _↦ a _ _) (λ _ _↦ a _ _)
lemma ὀ {f g:Γ P→ Γ P→ ℝ} (c:ἥ Š š f) (b:ἥ Š š g):Ϝ Š š ţ Ū (λ d a↦ f d a+g d a)=Ϝ Š š ţ Ū f+Ϝ Š š ţ Ū g:=by
  classical unfold Ϝ ϩ; simp [Ĝ (c _) (b _),ō,ÿ]; ring
lemma ᾤ (f:Γ P→ Γ P→ ℝ) (c:ℝ):Ϝ Š š ţ Ū (λ d a↦ c*f d a)=c*Ϝ Š š ţ Ū f:=by
  classical unfold Ϝ ϩ; simp [Ě,ā,ō]; congr 1 <;> apply ē rfl <;> intro v _ <;> ring
lemma ℍ {J:Type} [υ J] (f:J→ Γ P→ Γ P→ ℝ) (a:∀ j,ἥ Š š (f j)):Ϝ Š š ţ Ū (λ d b↦∑ j,f j d b)=∑ j,Ϝ Š š ţ Ū (f j):=by
  classical unfold Ϝ ϩ; simp_rw [ę _ (λ j _↦ a j _),ā]; rw [ą,ą (s:=Ὕ Š š ţ Ū)]; simp [ÿ]
lemma 𝒼 (Ţ:2≤ card P) (C:σ P):Ϝ Š š ţ Ū (λ d _↦ d.ū C)=Ἔ Š ţ C:=by
  classical unfold Ϝ ϩ Ἔ; congr 2; exact ῅ ţ Ţ _ subset_union_left C
lemma 𝓂 (Ţ:2≤ card P) (C:σ P):Ϝ Š š ţ Ū (λ _ a↦ a.ū C)=Ἔ š Ū C:=by
  classical unfold Ϝ ϩ Ἔ; congr 2; exact ῅ Ū Ţ _ subset_union_right C
omit [Β K] in
include ţ in
lemma ῡ (Ţ:2≤ card P) (C:σ P):ἥ Š š (λ d _↦ d.ū C):=λ v↦ Γ.ᾎ (Ų Š v) (ἤ Š ţ v) (ϰ Š ţ v) Ţ C
omit [Β K] in
include Ū in
lemma ῢ (Ţ:2≤ card P) (C:σ P):ἥ Š š (λ _ a↦ a.ū C):=λ v↦ Γ.ᾎ (Ų š v) (ἤ š Ū v) (ϰ š Ū v) Ţ C
omit Š š ţ Ū in
def ἡ (p:P→ ℝ) (d a:Γ P):ℝ:=∑ y,p y*(d.Ů y+a.Ů y)
omit Š š ţ Ū in
def ϓ (q:ŕ P) (d a:Γ P):ℝ:=ű d.ū q+ű a.ū q
omit [Β K] in
include ţ Ū in
lemma ᾵ (Ţ:2≤ card P) (p:P→ ℝ):ἥ Š š (ἡ p):=
  λ v↦ Ę (s:=ĳ) λ y _↦((Γ.὘ (Ų Š v) (ἤ Š ţ v) (ϰ Š ţ v) Ţ y).add (Γ.὘ (Ų š v) (ἤ š Ū v) (ϰ š Ū v) Ţ y)).const_mul (p y)
omit [Β K] in
include ţ Ū in
lemma Ἳ (Ţ:2≤ card P) (q:ŕ P):ἥ Š š (ϓ q):=
  λ v↦(Ę (s:=ĳ) λ C _↦(ῡ Š š ţ Ţ C v).mul_const (q C)).add (Ę (s:=ĳ) λ C _↦(ῢ Š š Ū Ţ C v).mul_const (q C))
lemma ῝ (Ţ:2≤ card P) (p:P→ ℝ):Ϝ Š š ţ Ū (ἡ p)=∑ y,p y*ϴ Š š ţ Ū y:=by
  classical
  have c y:ἥ Š š (λ d _↦ d.Ů y):=λ v↦ Γ.὘ (Ų Š v) (ἤ Š ţ v) (ϰ Š ţ v) Ţ y
  have b y:ἥ Š š (λ _ a↦ a.Ů y):=λ v↦ Γ.὘ (Ų š v) (ἤ š Ū v) (ϰ š Ū v) Ţ y
  unfold ἡ
  rw [ℍ Š š ţ Ū _ λ y v↦((c y v).add (b y v)).const_mul (p y)]
  refine ē rfl λ y _↦ ?_
  rw [ᾤ,ὀ Š š ţ Ū (c y) (b y)]
  have f:Ϝ Š š ţ Ū (λ d _↦ d.Ů y)=S Š ţ y:=by unfold Ϝ ϩ S; congr 2; exact ῒ ţ Ţ _ subset_union_left y
  have e:Ϝ Š š ţ Ū (λ _ a↦ a.Ů y)=S š Ū y:=by unfold Ϝ ϩ S; congr 2; exact ῒ Ū Ţ _ subset_union_right y
  rw [f,e]
  rfl
lemma ᾖ (Ţ:2≤ card P) (q:ŕ P):Ϝ Š š ţ Ū (ϓ q)=ű (Ϫ Š š ţ Ū) q:=by
  rw [show ϓ q=(λ d a↦∑ C,q C*(d.ū C+a.ū C)) by funext d a; simp [ϓ,ű,ō,ÿ]; congr 1 <;> apply ē rfl <;> intro C _ <;> ring,
    ℍ Š š ţ Ū _ λ C v↦((ῡ Š š ţ Ţ C v).add (ῢ Š š Ū Ţ C v)).const_mul (q C)]
  refine ē rfl λ C _↦ ?_
  rw [ᾤ,ὀ Š š ţ Ū (ῡ Š š ţ Ţ C) (ῢ Š š Ū Ţ C),𝒼 Š š ţ Ū Ţ,𝓂 Š š ţ Ū Ţ]
  simp [Ϫ]
  ring
end
set_option maxHeartbeats 400000 in
lemma 𝓄 (S:𝓎):∀ᶠ j in ϵ,S.A j≤(64+8/S.θ)*(S.W j+1):=by
  let κ j:=2/S.n j^S.γ
  let g:=2/S.θ
  have hγ:=(ü S.hγ).comp S.Ţ
  have hκ:ϖ κ ϵ (𝓝 0):=by simpa [κ,Ì,Ņ] using tendsto_const_nhds.mul (tendsto_inv_atTop_zero.comp hγ)
  have hδ:ϖ (λ j↦ 2*κ j*g) ϵ (𝓝 0):=by simpa using (tendsto_const_nhds.mul hκ).mul_const g
  filter_upwards [S.Ţ.eventually (Ļ (3:ℝ)),hγ.eventually (Ļ (2:ℝ)),
    hδ.eventually (ļ (by norm_num:À<1/4)),
    (ᾳ S).1.eventually (ļ (by norm_num:À<1/16))] with j hj hjγ hd hv
  classical
  have J:0≤ S.W j:=ὃ _ _ _ _
  have hA0:0≤ S.A j:=Ἵ _ _ _ _
  have hv':=(Ñ (by linarith:0< S.W j+S.A j+1)).mp hv
  have hbal:(1-2*κ j*g)*S.A j≤4*ᾇ S j+(10+g)*S.W j+16:=by
    let G:=S.G j
    let Š:=S.Š j
    let š:=S.š j
    let ţ:=S.ţ j
    let Ū:=S.Ū j
    let T:=S.n j^(1-S.c)
    let w:=G.ź
    let t:=S.t j
    have Ţ:3≤ card (S.V j):=by exact_mod_cast hj
    have b:2≤ card (S.V j):=by omega
    have h0:0< S.n j:=by linarith
    have Ű:0< G.Ϗ:=(S.Ű j).ὁ (by linarith [S.hηb j,S.hθ])
    have hT:1≤ T:=Ú (by linarith) (by linarith [S.ųγ,S.hγ1])
    have hκ0:0≤κ j:=by dsimp [κ]; positivity
    have O i:S.n j^S.γ≤#(G.t i):=(S.Ű j).Ϙ i |>.le
    have hB i:2≤#(G.t i):=by exact_mod_cast hjγ.trans (O i)
    have hk i:2/(#(G.t i):ℝ)≤κ j:=div_le_div_of_nonneg_left (by norm_num) (Ù h0 _) (O i)
    have hdom':=G.ᾢ g ((S.Ű j).ᾜ S.hθ (S.hηb j)) b
    have l:∑ i,w i=1:=G.ἵ Ű
    let p i:=ŭ (G.t i)
    let r y:=∑ i,w i*p i y
    let q:=ἔ w p G.s
    let X:=ϋ w G.t T
    let Z:=Ÿ (ĳ:σ (S.V j))
    let Y:=ŭ (ĳ:σ (S.V j))
    let R (d e:Γ (S.V j)):=4*ϓ X d e+8*ϓ Z d e+2*κ j*g*ἡ Y d e+ϓ q d e
    let f (d e:Γ (S.V j)):=ἡ r d e-R d e
    have hp i y:0≤ p i y:=by dsimp [p,ŭ]; split_ifs <;> positivity
    have B i:∑ y,p i y=1:=ϳ (G.t i) (ĉ (by have:=hB i; omega))
    have hx i:p i (G.s i)=0:=by simp [p,ŭ,G.Ὤ i]
    have ht' i y (o:p i y≠0):(Š (G.s i)-Š y)*(š (G.s i)-š y)=t i:=S.ž j i y (by by_contra hn'; exact o (by simp [p,G,ŭ,hn']))
    have hL:=᾵ Š š ţ Ū b r
    have hV:=Ἳ Š š ţ Ū b X
    have hP:=Ἳ Š š ţ Ū b Z
    have hA:=᾵ Š š ţ Ū b Y
    have hQ:=Ἳ Š š ţ Ū b q
    have hR:ἥ Š š R:=λ v↦((((hV v).const_mul 4).add ((hP v).const_mul 8)).add ((hA v).const_mul (2*κ j*g))).add (hQ v)
    have hf:ἥ Š š f:=λ v↦(hL v).sub (hR v)
    have hbm (d e:Γ (S.V j)):ϓ q d e=∑ i,w i*∑ y,p i y*(ϭ d.ū (G.s i) y+ϭ e.ū (G.s i) y):=by
      have he (m:σ (S.V j)→ ℝ):ű m q=∑ i,w i*∑ y,p i y*ϭ m (G.s i) y:=by
        unfold q ἔ
        rw [ῃ]
        unfold Ἶ
        simp only [Ă]
        calc _=∑ a,∑ i,∑ y,(if G.s i=a then w i*p i y else 0)*ϭ m a y:=ē rfl λ a _↦ ą
          _=∑ i,∑ a,∑ y,(if G.s i=a then w i*p i y else 0)*ϭ m a y:=ą
          _=_:=by simp [ite_mul,sum_ite_irrel,ā,ő]
      simp only [ϓ,he,ō,ÿ]
    have hlm (d e:Γ (S.V j)):ἡ r d e=∑ i,w i*∑ y,p i y*(d.Ů y+e.Ů y):=by simp [ἡ,r,Ă,ā,ő]; exact ą
    have hb (d e:Γ (S.V j)) (a:S.I j→ ℝ):f d e≤∑ i,w i*∑ y,p i y*|d.v (G.s i) y+e.v (G.s i) y-a i|:=by
      have N (D:Γ (S.V j)) x y:0≤ϭ D.ū x y:=Ą λ C _↦ Å (D.Bf C) (by dsimp; split_ifs <;> norm_num)
      have hIC (i:S.I j):=ℶ (p i) (d.Ů+e.Ů) (λ y↦ ϭ d.ū (G.s i) y+ϭ e.ū (G.s i) y) (λ y↦ d.v (G.s i) y+e.v (G.s i) y-a i)
        (d.M+e.M-d.Ů (G.s i)-e.Ů (G.s i)-a i) (hp i) (B i) (λ y↦ Ç (N d _ _) (N e _ _)) (λ y o↦ by
          have hs:y∈G.t i:=by by_contra hm; exact o (by simp [p,ŭ,hm])
          have k:G.s i≠y:=λ h↦ G.Ὤ i (h ▸ hs)
          have H (D:Γ (S.V j)):ϭ D.ū (G.s i) y=D.ϧ (G.s i) y k:=D.ᾁ b _ _ k
          rw [H d,H e]
          simp
          linarith [d.ὴ b (G.s i) y k,e.ὴ b (G.s i) y k])
      have Q:=Ē (s:=ĳ) λ i _↦ Ã (hIC i) (G.Ϧ i)
      have u:=Ē (s:=ĳ) λ i _↦ Ã (d.𝒸 e b (p i) (hp i)) (G.Ϧ i)
      change (∑ i,w i*Ἑ (p i) (d.Ů+e.Ů) (d.Ů+e.Ů))≤ _ at u
      have h1:=d.™ b w G.t T g (κ j) G.Ϧ l.le hT hκ0 hB hk hdom'
      have h2:=e.™ b w G.t T g (κ j) G.Ϧ l.le hT hκ0 hB hk hdom'
      rw [show (∑ i,w i*(2*((∫ r,(d.ϻ (p i) r)^2)+(∫ r,(e.ϻ (p i) r)^2))))=2*((∑ i,w i*(∫ r,(d.ϻ (p i) r)^2))+(∑ i,w i*(∫ r,(e.ϻ (p i) r)^2))) by simp [ā,←ÿ]; exact ē rfl λ i _↦ by ring] at u
      simp [Ŏ,ō,ÿ] at Q u
      refine sub_le_iff_le_add'.mpr ?_
      dsimp only [R]
      rw [hlm,hbm]
      dsimp only [ϓ,ἡ,X,Z,Y,p] at *
      simp only [ō,ÿ] at *
      linarith
    have ha (v:ℓ (S.K j)):(∫ ω,f (Ų Š v ω) (Ų š v ω) ∂Ź)≤16:=by
      let E (ω:Ϲ):=∑ i,w i*∑ y,p i y*|(Ų Š v ω).v (G.s i) y+(Ų š v ω).v (G.s i) y+log (v (t i))|
      have hi:Ť E Ź:=Ę (s:=ĳ) λ i _↦(Ę (s:=ĳ) λ y _↦((((ϰ Š ţ v _ _).add (ϰ š Ū v _ _)).add (Ģ _)).abs.const_mul (p i y))).const_mul (w i)
      exact (Ğ (hf v) hi λ ω↦ by simpa only [ó] using hb (Ų Š v ω) (Ų š v ω) (λ i↦ -log (v (t i)))).trans
        (by simpa only [E,Ř,max_eq_left (È (_:ℝ)),neg_zero,zero_div,Real.exp_zero,œ] using ℒ Š š ţ Ū v w p G.s t G.Ϧ l hp B hx ht' 0 (by norm_num))
    have hvf (v:Α (S.K j)):f (Ž Š ţ v) (Ž š Ū v)≤0:=by
      have he i y:p i y*|(Ž Š ţ v).v (G.s i) y+(Ž š Ū v).v (G.s i) y-(-log (v (t i)))|=0:=by
        by_cases o:p i y=0; simp [o]
        have k:G.s i≠y:=λ h↦ G.Ὤ i (h ▸ by by_contra hm; exact o (by simp [p,ŭ,hm]))
        have F:=ῌ v.val (Š (G.s i)-Š y) (š (G.s i)-š y) (Ŀ (ţ.ne k)) (Ŀ (Ū.ne k))
        rw [ht' i y o] at F
        change -log (v (Š (G.s i)-Š y)) + -log (v (š (G.s i)-š y)) = -log (v (t i)) at F
        simp only [Ž,Ō k,F,sub_self,abs_zero,ŏ]
      simpa only [he,ć,ŏ] using hb (Ž Š ţ v) (Ž š Ū v) (λ i↦ -log (v (t i)))
    have hg:Ϝ Š š ţ Ū (λ d e↦ ἡ r d e-R d e)≤16:=by change ϩ (Ὕ Š š ţ Ū) _ _≤16; have F:=ᾙ (Ὕ Š š ţ Ū) ha (λ v _↦ hvf v); rwa [Ὶ] at F
    have hRe:Ϝ Š š ţ Ū R=4*ű (Ϫ Š š ţ Ū) X+8*ű (Ϫ Š š ţ Ū) Z+2*κ j*g*(∑ y,Y y*ϴ Š š ţ Ū y)+ű (Ϫ Š š ţ Ū) q:=by
      unfold R
      rw [ὀ Š š ţ Ū (λ v↦(((hV v).const_mul 4).add ((hP v).const_mul 8)).add ((hA v).const_mul (2*κ j*g))) hQ,
        ὀ Š š ţ Ū (λ v↦((hV v).const_mul 4).add ((hP v).const_mul 8)) (λ v↦(hA v).const_mul (2*κ j*g)),
        ὀ Š š ţ Ū (λ v↦(hV v).const_mul 4) (λ v↦(hP v).const_mul 8)]; simp only [ᾤ,ᾖ Š š ţ Ū b,῝ Š š ţ Ū b]
    rw [show Ϝ Š š ţ Ū (λ d e↦ ἡ r d e-R d e)=Ϝ Š š ţ Ū (ἡ r)-Ϝ Š š ţ Ū R by unfold Ϝ ϩ; simp [ĝ (hL _) (hR _),Ŏ]; ring,῝ Š š ţ Ū b,hRe] at hg
    have hhb:=sub_le_iff_le_add'.mp hg
    have hr1:∑ y,r y=1:=by dsimp [r]; rw [ą]; simp_rw [←ā,B,œ]; exact l
    have hlo y:S.A j-2*S.W j≤ϴ Š š ţ Ū y:=by
      have hu:S.W j=὜ Š š ţ Ū+2*S.A j:=℉ (Ϫ Š š ţ Ū) (὜ Š š ţ Ū) (ϴ Š š ţ Ū) (ᾌ Š š ţ Ū b) b
      have hs:(∑ z,ϴ Š š ţ Ū z)=S.n j*S.A j:=by
        dsimp [𝓎.A,὎,ŭ,𝓎.n,Š,š,ţ,Ū]; simp only [mem_univ,ite_true]; rw [←ā]; have:(card (S.V j):ℝ)≠0:=by linarith
        field_simp
      have hnn:0≤∑ z∈univ.erase y,(὜ Š š ţ Ū+ϴ Š š ţ Ū y+ϴ Š š ţ Ū z):=
        Ą λ z hz↦ by rw [←ᾌ Š š ţ Ū b y z (ne_of_mem_erase hz).symm]; exact Ą λ C _↦ Å (Ἕ Š š ţ Ū C) (by dsimp; split_ifs <;> norm_num)
      have U:(#(univ.erase y):ℝ)=S.n j-1:=by rw [ċ (mem_univ y),Č,Nat.cast_sub (by omega),Nat.cast_one]
      have hsx:(∑ z∈univ.erase y,ϴ Š š ţ Ū z)=(∑ z,ϴ Š š ţ Ū z)-ϴ Š š ţ Ū y:=by simp
      simp only [ÿ,ĕ,ŀ,U,hsx,hs] at hnn; nlinarith [Å (by linarith:0≤ S.n j-3) J]
    have hr0 y:0≤ r y:=Ą λ i _↦ Å (G.Ϧ i) (hp i y)
    have hl:S.A j-2*S.W j≤∑ y,r y*ϴ Š š ţ Ū y:=by simpa [←Ă,hr1,Œ] using Ē (s:=ĳ) λ y _↦ Ã (hlo y) (hr0 y)
    have hq:ű (Ϫ Š š ţ Ū) q≤ g*S.W j:=by
      rw [show q=G.ἲ by funext C; exact (G.Ὰ C).symm]; simp [ű,ā,𝓎.W,὚]
      calc _≤∑ C,Ϫ Š š ţ Ū C*(g*Ÿ ĳ C):=Ē λ C _↦ Ã (G.ℭ ((S.Ű j).ᾜ S.hθ (S.hηb j)) C) (Ἕ Š š ţ Ū C)
        _=_:=by grind
    change (∑ y,r y*ϴ Š š ţ Ū y)≤4*ᾇ S j+8*S.W j+2*κ j*g*S.A j+ű (Ϫ Š š ţ Ū) q+16 at hhb
    nlinarith
  rw [show (64+8/S.θ)*(S.W j+1)=(64+4*g)*(S.W j+1) by dsimp [g]; ring]
  have hB0:0≤ g:=by have:=S.hθ; positivity
  nlinarith [Å J hB0]
def ώ (δ u:ℝ):ℝ:=max 0 (min (u-δ) (1-δ-u))
lemma ὓ (δ u:ℝ):0≤ώ δ u:=le_max_left _ _
lemma ῄ (δ u:ℝ):ώ δ (1-u)=ώ δ u:=by grind[ώ]
lemma Ὠ {δ u:ℝ} (a:u≤δ):ώ δ u=0:=by grind[ώ]
lemma 𝓊 {δ u:ℝ} (a:1-δ≤ u):ώ δ u=0:=by grind[ώ]
lemma ῱ (δ u v:ℝ):|ώ δ u-ώ δ v|≤ |u-v|:=by grind [ώ]
lemma ῵ {δ u:ℝ} (a:0< ώ δ u):δ< u∧u< 1-δ:=by grind [ώ]
lemma ℬ {δ u:ℝ} (b:2*δ≤ u) (a:u≤ 1-2*δ):δ≤ ώ δ u:=by grind [ώ]
def Ἅ (δ p a:ℝ):ℝ:=|ώ δ p-ώ δ a|+ώ δ a*|p-a|
lemma ῇ (δ p a:ℝ):0≤ Ἅ δ p a:=Ç (È _) (Å (ὓ _ _) (È _))
lemma ℱ (δ p a:ℝ):Ἅ δ (1-p) (1-a)=Ἅ δ p a:=by simp only [Ἅ,ῄ,show 1-p-(1-a)=-(p-a) by ring,abs_neg]
noncomputable def Bl (w:I→ ℝ) (B:I→ σ P) (δ:ℝ) (C:σ P):ℝ:=∑ i,w i*Ἅ δ (Ŭ (B i) C) (Ŭ ĳ C)
lemma 𝓇 (S:𝓎) (δ:ℝ) (hδ:0< δ):
    ϖ (λ j↦ ű (S.m j) (Bl (S.G j).ź (S.G j).t δ)/(S.W j+S.A j+1)) ϵ (𝓝 0)∧
    ϖ (λ j↦ ű (S.m j) (Bl ((S.G j).϶ (S.n j^S.γ)) ((S.G j).ϥ (S.n j^S.γ)) δ)/(S.W j+S.A j+1)) ϵ (𝓝 0):=by
  have T:=ᾳ S
  have U j:0< (S.G j).Ϗ:=(S.Ű j).ὁ (by linarith [S.hηb j,S.hθ])
  have v {u:ℝ} (hu:u≤ 1):ώ δ u≤ 1:=by grind [ώ]
  have x {p a:ℝ} (d:a< δ/2) (O:p≤ 1):Ἅ δ p a≤ (4/δ^2)*(p-a)^2∧Ἅ δ p a≤ (4/δ^2)*(p^2/2):=by
    rw [Ἅ,Ὠ (u:=a) (by linarith),Ř,Ô (ὓ _ _),Ő,Ŗ]
    by_cases D:ώ δ p=0
    · rw [D]; constructor <;> positivity
    · have hpd:=(῵ (lt_of_le_of_ne (ὓ _ _) (ŉ D))).1
      have k:=v O
      have o:=ì hδ
      exact ⟨k.trans ((ð o).mp (by rw [show (4/δ^2)*(p-a)^2*δ^2=4*(p-a)^2 by field_simp]; nlinarith [ë (p-a-δ/2),Å (by linarith:0≤ p-a-δ/2) hδ.le])),
             k.trans ((ð o).mp (by rw [show (4/δ^2)*(p^2/2)*δ^2=2*p^2 by field_simp; ring]; nlinarith [ë (p-δ),Å (by linarith:0≤ p-δ) hδ.le]))⟩
  have X {J:ℕ→ Type} [∀ j,υ (J j)] (w:∀ j,J j→ ℝ) (B:∀ j,J j→ σ (S.V j))
      (g:∀ j i,0≤ w j i) (Z:∀ j,(∑ i,w j i)≤ 1) (l:∀ j i,S.n j^S.γ≤ (#(B j i):ℝ))
      (hV:ϖ (λ j↦ ű (S.m j) (ϋ (w j) (B j) (S.n j^(1-S.c)))/(S.W j+S.A j+1)) ϵ (𝓝 0)):
      ϖ (λ j↦ ű (S.m j) (Bl (w j) (B j) δ)/(S.W j+S.A j+1)) ϵ (𝓝 0):=by
    have H j:0< S.W j+S.A j+1:=by linarith [ὃ (S.Š j) (S.š j) (S.ţ j) (S.Ū j),Ἵ (S.Š j) (S.š j) (S.ţ j) (S.Ū j)]
    refine tendsto_order.mpr ⟨λ a d↦ Ĺ λ j↦ d.trans_le (Æ (Ą λ C _↦ Å (Ἕ _ _ _ _ C) (Ą λ i _↦ Å (g j i) (ῇ _ _ _))) (H j).le),λ ζ hζ↦ ?_⟩
    let ε:=ζ*δ^2/32; have hε:0< ε:=by positivity
    have hv':ϖ (λ j↦ (1/ε+4/δ^2)*(ű (S.m j) (ϋ (w j) (B j) (S.n j^(1-S.c)))/(S.W j+S.A j+1))) ϵ (𝓝 0):=by simpa using hV.const_mul (1/ε+4/δ^2)
    filter_upwards [S.Ţ.eventually (eventually_gt_atTop (4/δ)),((ü S.hγ).comp S.Ţ).eventually (Ļ (2/δ)),
      ((ý S.ų).comp S.Ţ).eventually (gt_mem_nhds (half_pos hδ)),hv'.eventually (ļ (by linarith:À< ζ/2))] with j hj hjγ hjc hjv
    have E:=(by positivity:0< 4/δ).trans hj
    have hn4:4≤ δ*S.n j:=by have:=(Ñ hδ).mp hj; nlinarith
    have hT:S.n j^(1-S.c)< δ*S.n j/2:=by rw [sub_eq_add_neg,Real.rpow_add E,è]; dsimp [𝓎.n] at *; nlinarith
    have Y i:2/(#(B j i):ℝ)≤ δ:=(Ï ((Ù E S.γ).trans_le (l j i))).mpr (by have:=(Ï hδ).mp (hjγ.trans (l j i)); nlinarith)
    have N C:Bl (w j) (B j) δ C≤ (8*ε/δ^2)*Ÿ ĳ C+(1/ε+4/δ^2)*ϋ (w j) (B j) (S.n j^(1-S.c)) C:=by
      have q:=Ἦ (w j) (B j) (S.n j^(1-S.c)) (g j) C
      by_cases d:δ/2≤ Ŭ ĳ C
      · have R:2≤ #C:=by simp [Ŭ] at d; have:=(Ð E).mp d; exact_mod_cast (show (2:ℝ)≤ #C by nlinarith)
        have b:S.n j^(1-S.c)< #C:=by simp [Ŭ] at d; have:=(Ð E).mp d; linarith
        have f:1≤ (8/δ^2)*Ÿ ĳ C:=by rw [show (8/δ^2)*Ÿ ĳ C=(8*Ÿ ĳ C)/δ^2 by ring]; exact (Ð (ì hδ)).mpr (by nlinarith [(ύ C R).1,ἑ (ĳ:σ (S.V j)) C])
        have F:Bl (w j) (B j) δ C≤ ∑ i,w j i*(ε+(Ŭ (B j i) C-Ŭ ĳ C)^2/ε):=Ē λ i _↦ Ã (by
          have z:Ἅ δ (Ŭ (B j i) C) (Ŭ ĳ C)≤ 2*|Ŭ (B j i) C-Ŭ ĳ C|:=by have:=῱ δ (Ŭ (B j i) C) (Ŭ ĳ C); have:=Ä (v (ὡ (ĳ:σ (S.V j)) C)) (È (Ŭ (B j i) C-Ŭ ĳ C)); unfold Ἅ; linarith
          refine z.trans ((ð hε).mp ?_)
          rw [show (ε+(Ŭ (B j i) C-Ŭ ĳ C)^2/ε)*ε=ε^2+(Ŭ (B j i) C-Ŭ ĳ C)^2 by field_simp]
          nlinarith [ë (|Ŭ (B j i) C-Ŭ ĳ C|-ε),sq_abs (Ŭ (B j i) C-Ŭ ĳ C)]) (g j i)
        simp [ō,ÿ,←Ă,←mul_div_assoc,←ă] at F
        rw [show (∑ i,w j i*(Ŭ (B j i) C-Ŭ ĳ C)^2)=ϋ (w j) (B j) (S.n j^(1-S.c)) C by simp [ϋ,ŋ b]] at F
        have he2:(∑ i,w j i)*ε≤ ε:=by nlinarith [Z j]
        have he3:ε≤ (8*ε/δ^2)*Ÿ ĳ C:=by have:=Ã f hε.le; linarith [show ε*((8/δ^2)*Ÿ ĳ C)=(8*ε/δ^2)*Ÿ ĳ C by ring]
        have h4:0≤ (4/δ^2)*ϋ (w j) (B j) (S.n j^(1-S.c)) C:=Å (by positivity) q
        rw [show ϋ (w j) (B j) (S.n j^(1-S.c)) C/ε=(1/ε)*ϋ (w j) (B j) (S.n j^(1-S.c)) C by ring] at F; linarith
      · have r:Ŭ ĳ C< δ/2:=Í d
        have hb:Bl (w j) (B j) δ C≤ (4/δ^2)*ϋ (w j) (B j) (S.n j^(1-S.c)) C:=by
          unfold Bl ϋ; split_ifs
          · rw [ā]
            refine Ē λ i _↦ ?_
            convert mul_le_mul_of_nonneg_left (x r (ὡ (B j i) C)).1 (g j i) using 1
            ring
          · simp [ā]
            refine Ē λ i _↦ ?_
            by_cases e:2/(#(B j i):ℝ)≤ Ŭ (B j i) C
            · rw [ŋ e]
              convert mul_le_mul_of_nonneg_left (x r (ὡ (B j i) C)).2 (g j i) using 1
              ring
            · rw [Ō e]; simp only [Ἅ,Ὠ ((le_of_lt (Í e)).trans (Y i)),Ὠ (show Ŭ ĳ C≤ δ by linarith),sub_self,abs_zero,Ő,Ŗ,ŏ]; norm_num
        nlinarith [Å (by positivity:0≤ 8*ε/δ^2) (ἰ (ĳ:σ (S.V j)) C),Å (by positivity:0≤ 1/ε) q]
    have hJd:ű (S.m j) (Bl (w j) (B j) δ)≤ (8*ε/δ^2)*S.W j+(1/ε+4/δ^2)*ű (S.m j) (ϋ (w j) (B j) (S.n j^(1-S.c))):=by
      have D:=Ē (s:=ĳ) λ C _↦ Ã (N C) (Ἕ (S.Š j) (S.š j) (S.ţ j) (S.Ū j) C)
      refine D.trans_eq ?_; simp [𝓎.W,𝓎.m,὚,ű,ō,ÿ,ā]; congr 1 <;> exact ē rfl λ _ _↦ by ring
    have Q:S.W j≤ S.W j+S.A j+1:=by linarith [Ἵ (S.Š j) (S.š j) (S.ţ j) (S.Ū j)]
    have h1:=Ã Q (show 0≤ 8*ε/δ^2 by positivity)
    have hle:ű (S.m j) (Bl (w j) (B j) δ)/(S.W j+S.A j+1)≤ 8*ε/δ^2+(1/ε+4/δ^2)*(ű (S.m j) (ϋ (w j) (B j) (S.n j^(1-S.c)))/(S.W j+S.A j+1)):=
      (Ï (H j)).mpr (by rw [show (8*ε/δ^2+(1/ε+4/δ^2)*(ű (S.m j) (ϋ (w j) (B j) (S.n j^(1-S.c)))/(S.W j+S.A j+1)))*(S.W j+S.A j+1)=(8*ε/δ^2)*(S.W j+S.A j+1)+(1/ε+4/δ^2)*ű (S.m j) (ϋ (w j) (B j) (S.n j^(1-S.c))) by field_simp [(H j).ne']]; linarith)
    have heq:8*ε/δ^2=ζ/4:=by dsimp [ε]; field_simp; ring
    linarith
  exact ⟨X _ _ (λ j↦ (S.G j).Ϧ) (λ j↦ ((S.G j).ἵ (U j)).le) (λ j i↦ ((S.Ű j).Ϙ i).le) T.1,
    X _ _ (λ j↦ (S.G j).ὣ _) (λ j↦ (S.G j).῍ _ (U j)) (λ j y↦ (S.G j).ᾠ _
      (by simpa using é (by exact_mod_cast (by have:=(S.Ű j).ἄ; omega:1≤ card (S.V j)):(1:ℝ)≤ S.n j) S.hγ1.le) y) T.2⟩
def ᾪ (s:σ (σ P)):Prop:=∀ A∈s,∀ B∈s,A⊆B∨B⊆A∨Disjoint A B
def Ŷ (C:σ P) (x:P):ℝ:=if x∈C then 1 else 0
def ŷ (s:σ (σ P)) (l:ŕ P) (x y:P):ℝ:=∑ C∈s,l C*|Ŷ C x-Ŷ C y|
def ϣ (s:σ (σ P)) (l:ŕ P) (y:P):ℝ:=∑ C∈s,l C*Ŷ C y
def ϝ (s:σ (σ P)) (l:ŕ P) (p q:P→ ℝ):ℝ:=∑ C∈s,l C*|ů p C-ů q C|
def ἳ (s:σ (σ P)) (l:ŕ P) (p:P→ ℝ) (y:P):ℝ:=∑ x',p x'*∑ x,p x*|ŷ s l x y-ŷ s l x' y|
lemma ⅌ (s:σ (σ P)) (E:ᾪ s) (l:ŕ P) (o:∀ C∈s,0≤ l C)
    (p:P→ ℝ) (b:∀ x,0≤ p x) (F:∑ x,p x=1) (η:ℝ) (hη:0≤η) (c:∀ C∈s,0< l C→ η≤ů p C∧η≤1-ů p C):
    η^3*(∑ C∈s,l C)≤∑ y,p y*∑ a,p a*∑ x,p x*|ŷ s l x y-ŷ s l a y|:=by
  let L:=∑ C∈s,l C
  have H:0≤ L:=Ą o
  have j (y a:P):0≤∑ x,p x*|ŷ s l x y-ŷ s l a y|:=Ą λ x _↦ Å (b x) (È _)
  by_cases Ţ:(s.filter (λ C↦0< l C)).Nonempty
  · obtain ⟨C,t,r⟩:=exists_min_image (s.filter (λ C↦0< l C)) Finset.card Ţ
    rcases mem_filter.mp t with ⟨hCs,hCl⟩
    have k x (g:x∈C) y (d:y∈C):ŷ s l x y=0:=Ĕ λ D e↦ by
      by_cases B:0< l D
      · have z:#C≤#D:=r D (mem_filter.mpr ⟨e,B⟩)
        rcases E C hCs D e with hCD|hDC|hdis
        · simp [Ŷ,hCD g,hCD d]
        · have G:C=D:=(eq_of_subset_of_card_le hDC z).symm
          simp [Ŷ,←G,g,d]
        · simp [Ŷ,λ h↦ disjoint_left.mp hdis g h,λ h↦ disjoint_left.mp hdis d h]
      · simp [Ň (Î B) (o D e)]
    have w (y:P):η*L≤∑ x,p x*ŷ s l x y:=by
      simp [L,ŷ,ā]
      rw [ą]
      refine Ē λ D e↦ ?_
      rw [show (∑ x,p x*(l D*|Ŷ D x-Ŷ D y|))=l D*(∑ x,p x*|Ŷ D x-Ŷ D y|) by rw [ā]; exact ē rfl λ x _↦ by ring]
      have v:(∑ x,p x*|Ŷ D x-Ŷ D y|)=if y∈D then 1-ů p D else ů p D:=by
        by_cases d:y∈D
        · simp_rw [show ∀ x,p x*|Ŷ D x-Ŷ D y|=p x-(if x∈D then p x else 0) by intro x; by_cases g:x∈D <;> simp [Ŷ,g,d]]
          simp [F,ŋ d,ů]
        · simp_rw [show ∀ x,p x*|Ŷ D x-Ŷ D y|=if x∈D then p x else 0 by intro x; by_cases g:x∈D <;> simp [Ŷ,g,d]]
          simp [Ō d,ů]
      rw [v]
      by_cases f:0< l D
      · rcases c D e f with ⟨h1,h2⟩
        simpa [Ŕ] using Ã (show η ≤ if y∈D then 1-ů p D else ů p D by split_ifs <;> assumption) (o D e)
      · simp [Ň (Î f) (o D e)]
    have d (y:P) (i:y∈C):ů p C*(η*L)≤∑ a,p a*∑ x,p x*|ŷ s l x y-ŷ s l a y|:=calc
      _=∑ a∈C,p a*(η*L):=by simp [ů,Ă]
      _≤∑ a∈C,p a*∑ x,p x*|ŷ s l x y-ŷ s l a y|:=Ē λ a u↦ Ã
          (by have J x:0≤ŷ s l x y:=Ą λ D e↦ Å (o D e) (È _); simp [k a u y i,Ô (J _)]; exact w y) (b a)
      _≤ _:=Ĉ (subset_univ C) λ a _ _↦ Å (b a) (j y a)
    calc _≤ů p C*(ů p C*(η*L)):=by
          have q:=Ä (mul_le_mul (c C hCs hCl).1 (c C hCs hCl).1 hη (Bf b C)) (Å hη H)
          dsimp [L] at q
          nlinarith only [q]
      _=∑ y∈C,p y*(ů p C*(η*L)):=by simp [ů,Ă]
      _≤∑ y∈C,p y*∑ a,p a*∑ x,p x*|ŷ s l x y-ŷ s l a y|:=Ē λ y i↦ Ã (d y i) (b y)
      _≤ _:=Ĉ (subset_univ C) λ y _ _↦ Å (b y) (Ą λ a _↦ Å (b a) (j y a))
  · rw [show ∑ C∈s,l C=0 from Ĕ λ C t↦ Ň (Î λ ų↦ Ţ ⟨C,mem_filter.mpr ⟨t,ų⟩⟩) (o C t),ŏ]
    exact Ą λ y _↦ Å (b y) (Ą λ a _↦ Å (b a) (j y a))
lemma ℵ (s:σ (σ P)) (hs:ᾪ s) (l:ŕ P) (hl:∀ C∈s,0≤ l C)
    (a t:P→ ℝ) (ρ:P→ P→ ℝ) (w:∀ x,0≤ a x) (Y:∀ y,0≤ t y) (hρ0:∀ y x,0≤ρ y x)
    (E:∑ x,a x=1) (ž:∑ y,t y=1) (hρ:∀ y,∑ x,ρ y x=1) (R:P→ ℝ):
    (∑ y,a y*ἳ s l a y)≤2*(∑ y,t y*∑ x,ρ y x*|ŷ s l x y-R y|)+2*(∑ y,t y*ϝ s l (ρ y) a)+2*ϝ s l t a:=by
  let val (u:σ (σ P)) (d:ŕ P) (c:ℝ) (x:P):=c+∑ C∈u,if x∈C then d C else 0
  have H (u:σ (σ P)) (hu:ᾪ u) (b:P→ ℝ) (hb:∑ x,b x=0) (d:ŕ P) (c:ℝ) (g:ℝ→ ℝ) (hg:∀ x y,|g x-g y|≤|x-y|):
      |∑ x,b x*g (val u d c x)|≤∑ C∈u,|d C| * |ů b C|:=by
    induction u using Finset.strongInductionOn with
    | _ u ih =>
      by_cases F:u.Nonempty
      · obtain ⟨C,k,Q⟩:=exists_min_image u Finset.card F
        let q:=c+∑ D∈u.erase C,if C⊆D then d D else 0
        let Δ:=g (q+d C)-g q
        have hΔ:|Δ|≤|d C|:=by simpa [Δ] using hg (q+d C) q
        have r x (i:x∈C):val (u.erase C) d c x=q:=by
          dsimp [val,q]
          congr 1
          refine ē rfl λ D hD↦ ?_
          have J:=mem_of_mem_erase hD
          have O:¬D⊆C:=λ o↦(mem_erase.mp hD).1 (eq_of_subset_of_card_le o (Q D J))
          by_cases j:C⊆D
          · simp [j,j i]
          · simp [j,λ U↦ disjoint_left.mp (((hu C k D J).resolve_left j).resolve_left O) i U]
        have B x:g (val u d c x)=g (val (u.erase C) d c x)+(if x∈C then Δ else 0):=by
          rw [show val u d c x=val (u.erase C) d c x+(if x∈C then d C else 0) by dsimp [val]; rw [←add_sum_erase _ _ k]; ring]
          by_cases i:x∈C
          · rw [ŋ i,ŋ i,r x i]
            dsimp [Δ,q]
            ring
          · simp [i]
        have hi:=ih (u.erase C) (erase_ssubset k) (λ _ hA _ hB↦ hu _ (mem_of_mem_erase hA) _ (mem_of_mem_erase hB))
        have he':(∑ x,b x*g (val u d c x))=(∑ x,b x*g (val (u.erase C) d c x))+Δ*ů b C:=by
          simp_rw [B,ō,ÿ]
          congr 1
          simp [mul_ite,ů,ā]
          exact ē rfl λ x _↦ by ring
        rw [he',←add_sum_erase _ _ k]
        exact (abs_add_le _ _).trans ((Ø hi (show |Δ*ů b C|≤|d C| * |ů b C| by rw [Ó]; exact Ä hΔ (È _))).trans_eq (add_comm _ _))
      · simp [not_nonempty_iff_eq_empty.mp F,val,←Ă,hb]
  let f (y:P) (C:σ P):=if y∈C then -l C else l C
  have z x y:ŷ s l x y=val s (f y) (ϣ s l y) x:=by
    simp [ŷ,val,ϣ,←ÿ]; refine ē rfl λ C _↦ by by_cases i:x∈C <;> by_cases T:y∈C <;> simp [Ŷ,f,i,T]
  have G (p q:P→ ℝ) (r:∑ x,p x=∑ x,q x) (e y:P):|(∑ x,p x*|ŷ s l x y-ŷ s l e y|)-(∑ x,q x*|ŷ s l x y-ŷ s l e y|)|≤ϝ s l p q:=by
    have o:=H s hs (λ x↦ p x-q x) (by simp [r]) (f y) (ϣ s l y) (λ u↦|u-ŷ s l e y|) (λ u v↦ by simpa using abs_abs_sub_abs_le_abs_sub (u-ŷ s l e y) (v-ŷ s l e y))
    simp [←z,sub_mul,ů] at o
    simp [ϝ,ů]
    convert o using 1; exact ē rfl λ C k↦ by dsimp [f]; split_ifs <;> simp [Ô (hl C k)]
  have Z (x e:P):|(∑ y,a y*|ŷ s l x y-ŷ s l e y|)-(∑ y,t y*|ŷ s l x y-ŷ s l e y|)|≤2*ϝ s l a t:=by
    have o:=H s hs (λ y↦ a y-t y) (by simp [E,ž]) (λ C↦ f x C-f e C) (ϣ s l x-ϣ s l e) abs abs_abs_sub_abs_le_abs_sub
    have B y:val s (λ C↦ f x C-f e C) (ϣ s l x-ϣ s l e) y=ŷ s l x y-ŷ s l e y:=by
      have X:val s (f x) (ϣ s l x) y-val s (f e) (ϣ s l e) y=val s (λ C↦ f x C-f e C) (ϣ s l x-ϣ s l e) y:=by
        simp [val]; rw [show (∑ C∈s,if y∈C then f x C-f e C else 0)=(∑ C∈s,if y∈C then f x C else 0)-(∑ C∈s,if y∈C then f e C else 0) by rw [←sum_sub_distrib]; exact ē rfl λ C _↦ by split_ifs <;> ring]; ring
      rw [←X,←z,←z,show ŷ s l y x=ŷ s l x y from ē rfl λ C _↦ by rw [Ò],show ŷ s l y e=ŷ s l e y from ē rfl λ C _↦ by rw [Ò]]
    simp [B,sub_mul,ů] at o
    refine o.trans ?_
    simp [ϝ,ů,ā]
    refine Ē λ C k↦ (Ä (show |f x C-f e C|≤2*l C by have:=hl C k; dsimp [f]; rw [abs_le]; split_ifs <;> constructor <;> linarith) (È _)).trans_eq (by ring)
  have hlast:(∑ y,a y*ἳ s l a y)≤(∑ y,t y*ἳ s l a y)+2*ϝ s l t a:=by
    have B (b:P→ ℝ):(∑ y,b y*ἳ s l a y)=∑ e,a e*∑ x,a x*∑ y,b y*|ŷ s l x y-ŷ s l e y|:=by
      simp [ἳ,ā]; rw [ą]; refine ē rfl λ e _↦ by rw [ą]; exact ē rfl λ x _↦ ē rfl λ y _↦ by ring
    rw [B a,B t,show ϝ s l t a=ϝ s l a t from ē rfl λ C _↦ by rw [Ò]]
    calc _≤∑ e,a e*∑ x,a x*((∑ y,t y*|ŷ s l x y-ŷ s l e y|)+2*ϝ s l a t):=Ē λ e _↦ Ã
          (Ē λ x _↦ Ã (by have:=(abs_le.mp (Z x e)).2; linarith) (w x)) (w e)
      _=_:=by simp [ō,ÿ,←Ă,E]
  have T (y:P):ἳ s l a y≤2*(∑ x,ρ y x*|ŷ s l x y-R y|)+2*ϝ s l (ρ y) a:=by
    have h1 e:(∑ x,a x*|ŷ s l x y-ŷ s l e y|)≤(∑ x,ρ y x*|ŷ s l x y-ŷ s l e y|)+ϝ s l a (ρ y):=by have:=(abs_le.mp (G a (ρ y) (E.trans (hρ y).symm) e y)).2; linarith
    have h2 x:(∑ e,a e*|ŷ s l x y-ŷ s l e y|)≤(∑ e,ρ y e*|ŷ s l x y-ŷ s l e y|)+ϝ s l a (ρ y):=by
      have:=(abs_le.mp (G a (ρ y) (E.trans (hρ y).symm) x y)).2
      simp_rw [Ò (ŷ s l x y)] at *
      linarith
    have hns:ἳ s l a y≤ἳ s l (ρ y) y+2*ϝ s l (ρ y) a:=by
      rw [show ϝ s l (ρ y) a=ϝ s l a (ρ y) from ē rfl λ C _↦ by rw [Ò]]
      calc _≤∑ e,a e*((∑ x,ρ y x*|ŷ s l x y-ŷ s l e y|)+ϝ s l a (ρ y)):=Ē λ e _↦ Ã (h1 e) (w e)
        _=(∑ x,ρ y x*∑ e,a e*|ŷ s l x y-ŷ s l e y|)+ϝ s l a (ρ y):=by
          simp only [ō,ÿ,←Ă,E,Œ]; congr 1; simp only [ā]; rw [ą]; exact ē rfl λ x _↦ ē rfl λ e _↦ by ring
        _≤(∑ x,ρ y x*((∑ e,ρ y e*|ŷ s l x y-ŷ s l e y|)+ϝ s l a (ρ y)))+ϝ s l a (ρ y):=Ø (Ē λ x _↦ Ã (h2 x) (hρ0 y x)) ň
        _=ἳ s l (ρ y) y+2*ϝ s l a (ρ y):=by
          simp [ἳ,ō,ÿ,←Ă,hρ y]
          rw [show (∑ x,ρ y x*∑ e,ρ y e*|ŷ s l x y-ŷ s l e y|)=∑ x,ρ y x*∑ e,ρ y e*|ŷ s l e y-ŷ s l x y| from ē rfl λ x _↦ Ś _ (ē rfl λ e _↦ by rw [Ò])]; ring
    have hpw:ἳ s l (ρ y) y≤2*∑ x,ρ y x*|ŷ s l x y-R y|:=calc
      _≤∑ e,ρ y e*∑ x,ρ y x*(|ŷ s l x y-R y|+|ŷ s l e y-R y|):=Ē λ e _↦ Ã
        (Ē λ x _↦ Ã (by simpa [Ò (R y)] using Õ (ŷ s l x y) (R y) (ŷ s l e y)) (hρ0 y x)) (hρ0 y e)
      _=_:=by simp [ō,ÿ,←Ă,hρ y]; ring
    linarith
  have N:=Ē (s:=ĳ) λ y _↦ Ã (T y) (Y y)
  rw [show (∑ y,t y*(2*(∑ x,ρ y x*|ŷ s l x y-R y|)+2*ϝ s l (ρ y) a))=2*(∑ y,t y*∑ x,ρ y x*|ŷ s l x y-R y|)+2*(∑ y,t y*ϝ s l (ρ y) a) by
    simp [show ∀ y,t y*(2*(∑ x,ρ y x*|ŷ s l x y-R y|)+2*ϝ s l (ρ y) a)=2*(t y*∑ x,ρ y x*|ŷ s l x y-R y|)+2*(t y*ϝ s l (ρ y) a) by intro y; ring,ÿ,←ā]] at N
  linarith
namespace Γ
variable (d:Γ P)
def Ż:σ (σ P):=by classical exact univ.filter (λ C↦∃ r:ℝ,C∈d.Χ r)
lemma ´:ᾪ d.Ż:=by
  classical
  intro C e B f
  simp only [Ż,mem_filter,mem_univ,true_and] at e f
  rcases e with ⟨r,hr⟩; rcases f with ⟨t,ž⟩
  by_cases c:Disjoint C B
  · exact Or.inr (Or.inr c)
  · obtain ⟨x,a,b⟩:=not_disjoint_iff.mp c
    rw [d.Ἠ hr a,d.Ἠ ž b]
    rcases le_total t r with h|h
    · exact Or.inl (d.Ὦ h x)
    · exact Or.inr (Or.inl (d.Ὦ h x))
def ἓ (f:ŕ P) (C:σ P) (r:ℝ):ℝ:=if C∈d.Χ r then f C else 0
def ϔ (f:ŕ P) (C:σ P):ℝ:=∫ r,d.ἓ f C r
lemma ό (f:ŕ P) (a:f ĳ=0) (b:∀ x,f {x}=0) (C:σ P):Ť (d.ἓ f C):=
  ὼ (C:=|f C|) ((ī (λ s:σ (σ P)↦ if C∈s then f C else 0)).comp d.Ὲ)
    (λ r↦ by unfold ἓ; split_ifs <;> simp [Real.norm_eq_abs,abs_nonneg])
    (λ r c↦ by
      unfold ἓ; split_ifs with ų
      · obtain ⟨x,rfl⟩:=(d.ὄ r C).mp ų
        rcases not_and_or.mp c with hlo|hhi
        · rw [d.Ἷ (le_of_lt (Í hlo)),a]
        · rw [d.ὲ (Í hhi),b]
      · rfl)
lemma ᾩ (f:ŕ P) (a:∀ C,0≤ f C) (C:σ P):0≤ d.ϔ f C:=
  Ġ λ r↦ by unfold ἓ; split_ifs; exact a C; exact ň
lemma ῏ (f:ŕ P) (a:f ĳ=0) (b:∀ x,f {x}=0) (g:ŕ P):
    (∫ r,∑ C∈d.Χ r,f C*g C)=∑ C∈d.Ż,d.ϔ f C*g C:=by
  have c (r:ℝ):(∑ C∈d.Χ r,f C*g C)=∑ C∈d.Ż,d.ἓ f C r*g C:=by
    classical
    simp only [ἓ,ite_mul,Ő,←Ė]
    congr 1
    ext C
    simp only [Ż,mem_filter,mem_univ,true_and]
    exact ⟨λ ų↦ ⟨⟨r,ų⟩,ų⟩,λ ų↦ ų.2⟩
  simp [c]
  rw [ę _ λ C _↦ (d.ό f a b C).mul_const (g C)]
  exact ē rfl λ C _↦ by rw [ě]; rfl
lemma Ω (Ţ:2≤ card P) (f:ŕ P) (b:∀ C,#C≤1→ f C=0) (a:∀ C,f Cᶜ=f C):
    (∑ C,d.ū C*f C)=∑ C∈d.Ż,d.ϔ f C:=by
  have c:f ĳ=0:=by simpa using (a ∅).trans (b ∅ (by simp))
  rw [←d.ὺ Ţ f b]
  have e (r:ℝ):d.ἀ f r=∑ C∈d.Χ r,f C:=by simp [d.Ώ,a,sub_self]
  simp [e]; simpa using d.῏ f c (λ x↦ b {x} (by simp)) (λ _↦1)
lemma 𝒪 (p:P→ ℝ) (b:∀ x,0≤ p x) (e:∑ x,p x=1) (w:ℝ→ ℝ) (c:∀ u,0≤ w u) (η:ℝ) (hη:0≤η)
    (a:∀ u,¬(η≤ u∧η≤1-u)→ w u=0):
    η^3*(∑ C∈d.Ż,d.ϔ (λ B↦ w (ů p B)) C)≤∑ y,p y*ἳ d.Ż (d.ϔ (λ B↦ w (ů p B))) p y:=
  ⅌ d.Ż d.´ _ (λ C _↦ d.ᾩ _ (λ _↦ c _) C) p b e η hη
    (λ C _ g↦ by
      by_contra Ţ; have f:d.ϔ (λ B↦ w (ů p B)) C=0:=by simp [ϔ,ἓ,a _ Ţ]
      linarith)
end Γ
def Ϯ (p:P→ ℝ) (x y z:P):ℝ:=if z=x∨z=y then 0 else p z
lemma 𝒹 (d i:Γ P) (p:P→ ℝ) (hp0:∀ z,0≤ p z) (hp:∑ z,p z=1)
    (w:ℝ→ ℝ) (Λ:ℝ≥0) (hw:LipschitzWith Λ w) (hwu:w 1=0) (hws:∀ z,w (p z)=0) (hwsym:∀ u,w (1-u)=w u)
    (x y:P) (hpx:p x=0) (l:x≠y) (c:ℝ):
    |ŷ d.Ż (d.ϔ (λ C↦ w (ů p C))) x y-ϣ i.Ż (i.ϔ (λ C↦ w (ů p C))) y|≤
      (Λ:ℝ)*∑ z,Ϯ p x y z*|d.v y z-d.v x z-(i.v y z+c)|:=by
  let f (C:σ P):=w (ů p C)
  have hfu:f ĳ=0:=by simpa [f,ů,hp] using hwu
  have Q z:f {z}=0:=by simpa [f,ů] using hws z
  let E z:=d.v y z-d.v x z
  let G z:=i.v y z+c
  let t (u:ℝ):=univ.filter (λ z↦ z=y∨(z≠x∧u≤ E z))
  let F (a:ℝ) (z:P) (r:ℝ):=if a< r then f (d.ŵ r z) else 0
  have R a b z (hab:a≠b) (hbz:b≠z) (haz:a≠z) (O:d.v a b< d.v b z):d.v a z=d.v a b:=by
    have X:=d.὾ a b z hab hbz haz
    rw [min_eq_left O.le] at X
    refine Ň ?_ X
    by_contra! Ţ
    have h2:=d.὾ a z b haz hbz.symm hab
    rw [d.symm z b] at h2
    exact (lt_min Ţ O).not_ge h2
  have hFM:∀ᵐ u:ℝ,w (ů p (t u))=F (d.v x y) y (d.v x y+u)+F (d.v x y) x (d.v x y-u):=by
    filter_upwards [ae_all_iff.mpr (λ z:P↦ volume.ae_ne (d.v x y-d.v x z)),volume.ae_ne (0:ℝ)] with u hne hu
    rcases lt_or_gt_of_ne hu with hu|hu
    · have hJG:(t u)ᶜ=d.ŵ (d.v x y-u) x:=by
        ext z
        simp [t,E,Γ.ϫ,Γ.ύ]
        by_cases B:z=x; subst z; simp [l]
        by_cases o:z=y; grind
        simp [o,eq_comm (a:=x) (b:=z),B]
        constructor
        · intro h; have H:=R y z x (ŉ o) B l.symm (by rw [d.symm z x]; grind); rw [d.symm y x] at H; grind
        · intro h; have H:=R y x z l.symm (ŉ B) (ŉ o) (by rw [d.symm y x]; grind); rw [d.symm y x] at H
          have:=hne z; rw [H]; rcases lt_or_eq_of_le h with h|h <;> grind
      have hm:ů p (t u)ᶜ=1-ů p (t u):=by have:=sum_add_sum_compl (t u) p; rw [hp] at this; dsimp [ů]; linarith
      rw [hJG] at hm; simp only [F,f]; rw [Ō (by linarith),ŋ (by linarith),ŗ,hm,hwsym]
    · have hNK:t u=d.ŵ (d.v x y+u) y:=by
        ext z
        simp [t,E,Γ.ϫ,Γ.ύ]
        by_cases o:z=y; simp [o]
        by_cases B:z=x; subst z; have:¬d.v x y+u≤ d.v y x:=by rw [d.symm y x]; linarith
        · simp [l,l.symm,this]
        simp [B,eq_comm (a:=y) (b:=z),o]
        constructor
        · intro h; have:=R x z y (ŉ B) o l (by rw [d.symm z y]; grind); grind
        · intro h; rw [R x y z l (ŉ o) (ŉ B) (by grind)]; grind
      simp only [F,f]; rw [hNK,ŋ (by linarith),Ō (by linarith),Ŗ]
  have N (z:P):Ť (F (d.v x y) z):=by
    apply Γ.ὼ (Measurable.ite (measurableSet_lt ħ Ĩ) ((ī f).comp (d.ᾆ z)) ħ)
      (C:=∑ C:σ P,|f C|) (a:=-d.ϐ) (b:=d.ϐ)
    · intro r; dsimp [F]; split_ifs
      · simpa [É] using single_le_sum (s:=ĳ) (f:=λ C:σ P↦ |f C|) (λ _ _↦ È _) (mem_univ (d.ŵ r z))
      · simpa using Ą λ C (_:C∈(ĳ:σ (σ P)))↦ È (f C)
    · intro r T; rcases not_and_or.mp T with Y|Z
      · have:¬d.v x y< r:=by have:=Í Y; have:=(abs_le.mp (d.ώ x y)).1; linarith
        simp [this]
      · simp [d.ὲ (Í Z) z,Q]
  have hiY:Ť (λ u↦ F (d.v x y) y (d.v x y+u)):=((measurePreserving_add_left volume (d.v x y)).integrable_comp (N y).aestronglyMeasurable).mpr (N y)
  have hiX:Ť (λ u↦ F (d.v x y) x (d.v x y-u)):=(integrable_comp_sub_left _ _).mpr (N x)
  have hOs r:(∑ C∈d.Χ r,f C*|Ŷ C x-Ŷ C y|)=F (d.v x y) x r+F (d.v x y) y r:=by
    have k z C (D:C∈d.Χ r):z∈C↔C=d.ŵ r z:=⟨λ hz↦ d.Ἠ D hz,λ H↦ by rw [H]; exact d.ὂ r z⟩
    by_cases T:r≤ d.v x y
    · have hce:=d.ᾋ (Or.inr T)
      have hz:∑ C∈d.Χ r,f C*|Ŷ C x-Ŷ C y|=0:=Ĕ λ C D↦ by simp [Ŷ,show x∈C↔y∈C by rw [k x C D,k y C D,hce]]
      simp [hz,F,not_lt.mpr T]
    · have O:=Í T; have hns:¬d.ύ r x y:=by simpa [Γ.ύ,l] using T
      have H C (D:C∈d.Χ r):f C*|Ŷ C x-Ŷ C y|=(if C=d.ŵ r x then f (d.ŵ r x) else 0)+(if C=d.ŵ r y then f (d.ŵ r y) else 0):=by
        by_cases J:x∈C <;> by_cases q:y∈C
        · exact (hns (by rwa [d.Ἠ D J,d.ϫ] at q)).elim
        · have ų:=(k x C D).mp J; simp [Ŷ,ŋ J,Ō q,ŋ ų,Ō (show C≠d.ŵ r y from λ h↦ q ((k y C D).mpr h))]; rw [ų]
        · have ų:=(k y C D).mp q; simp [Ŷ,Ō J,ŋ q,ŋ ų,Ō (show C≠d.ŵ r x from λ h↦ J ((k x C D).mpr h))]; rw [ų]
        · simp [Ŷ,J,q,show C≠d.ŵ r x from λ h↦ J ((k x C D).mpr h),show C≠d.ŵ r y from λ h↦ q ((k y C D).mpr h)]
      rw [ē rfl H,ÿ]
      simp [d.Ὂ,F,O]
  have hRH:ŷ d.Ż (d.ϔ f) x y=∫ u,w (ů p (t u)):=by
    rw [ŷ,←d.῏ f hfu Q (λ C↦ |Ŷ C x-Ŷ C y|)]
    simp only [hOs]
    rw [Ĝ (N x) (N y),ğ hFM,Ĝ hiY hiX,integral_add_left_eq_self,integral_sub_left_eq_self,add_comm]
  let j (a u:ℝ):=if u≤ a then Á else 0
  let e (g:P→ ℝ) (u:ℝ):=p y+∑ z,Ϯ p x y z*j (g z) u
  have hIx u:ů p (t u)=e E u:=by
    rw [Ὗ]; simp [show ∀ z,(if z∈t u then p z else 0)=(if z=y then p y else 0)+Ϯ p x y z*j (E z) u by
      intro z; by_cases q:z=y; subst z; simp [t,Ϯ]; by_cases J:z=x; subst z; simp [t,Ϯ,l]; simp [t,Ϯ,j,J,q,mul_ite],ÿ,e]
  have hNZ u:ů p (i.ŵ (u-c) y)=e G u:=by
    rw [Ὗ]
    have H z:(if z∈i.ŵ (u-c) y then p z else 0)=(if z=y then p y else 0)+Ϯ p x y z*j (G z) u:=by
      by_cases q:z=y
      · subst z
        simp [Ϯ,i.ὂ]
      by_cases J:z=x
      · subst z
        simp [Ϯ,hpx,l]
      · simp [Γ.ϫ,Γ.ύ,Ϯ,j,G,J,q,ŉ q,show u-c≤ i.v y z↔u≤ i.v y z+c by grind,mul_ite]
    simp only [H,ÿ]
    simp [e]
  have hia:Ť (λ u↦ w (e E u)):=by
    have hJt:Ť (λ u↦ w (ů p (t u))):=(hiY.add hiX).congr (by filter_upwards [hFM] with u hu; exact hu.symm)
    simpa [hIx] using hJt
  have U:Ť (λ r↦ f (i.ŵ r y)):=Γ.ὼ ((ī f).comp (i.ᾆ y)) (C:=∑ C:σ P,|f C|) (a:=-i.ϐ) (b:=i.ϐ)
    (λ r↦ by simpa [Ņ,É] using single_le_sum (s:=ĳ) (f:=λ C:σ P↦ |f C|) (λ _ _↦ È _) (mem_univ (i.ŵ r y)))
    (λ r T↦ by exact (not_and_or.mp T).elim (λ Y↦ by rw [i.Ἷ (Í Y).le,hfu]) (λ Z↦ by rw [i.ὲ (Í Z),Q]))
  have hib:Ť (λ u↦ w (e G u)):=by simpa [Ņ,f,←sub_eq_add_neg,hNZ] using ((measurePreserving_add_right volume (-c)).integrable_comp U.aestronglyMeasurable).mpr U
  have hMW:(∫ u,w (e G u))=ϣ i.Ż (i.ϔ f) y:=by
    have X:ϣ i.Ż (i.ϔ f) y=∫ r,f (i.ŵ r y):=by
      rw [ϣ,←i.῏ f hfu Q (λ C↦ Ŷ C y)]
      refine ğ (Ĺ λ r↦ ?_)
      have H C (D:C∈i.Χ r):f C*Ŷ C y=if C=i.ŵ r y then f (i.ŵ r y) else 0:=by
        by_cases q:y∈C; have:=i.Ἠ D q; subst C; simp [Ŷ,i.ὂ]; simp [Ŷ,q,show C≠i.ŵ r y from λ h↦ q (h ▸ i.ὂ r y)]
      change (∑ C∈i.Χ r,f C*Ŷ C y)=f (i.ŵ r y)
      rw [ē rfl H]
      simp [i.Ὂ]
    rw [X]
    simpa [f,←sub_eq_add_neg,hNZ] using integral_add_right_eq_self (μ:=volume) (λ r↦ f (i.ŵ r y)) (-c)
  change |ŷ d.Ż (d.ϔ f) x y-ϣ i.Ż (i.ϔ f) y|≤ _
  rw [hRH,←hMW]
  simp only [hIx]
  rw [←ĝ hia hib]
  have hFV (a b:ℝ):(λ u↦ |j a u-j b u|)=(Ioc (min a b) (max a b)).indicator (1:ℝ→ ℝ):=funext λ u↦ by simp [ř,Set.mem_Ioc]; grind
  have hFu (a b:ℝ):Integrable (λ u↦ |j a u-j b u|):=by rw [hFV,ĵ ŝ]; exact integrableOn_const (by rw [ş]; exact ø)
  have hKd (a b:ℝ):(∫ u,|j a u-j b u|)=|a-b|:=by rw [hFV,Ĵ ŝ]; simp [Measure.real]; grind
  have hLX (g:P→ ℝ):ϕ (e g):=measurable_const.add (Finset.measurable_sum _ λ _ _↦ measurable_const.mul (Measurable.ite (measurableSet_le Ĩ ħ) ħ ħ))
  let h u:=(Λ:ℝ)*∑ z,Ϯ p x y z*|j (E z) u-j (G z) u|
  have hi:Ť h:=(Ę (s:=ĳ) λ z _↦ (hFu _ _).const_mul (Ϯ p x y z)).const_mul _
  have hb u:|w (e E u)-w (e G u)|≤ h u:=by
    have X:=hw.norm_sub_le (e E u) (e G u)
    rw [É] at X
    refine X.trans (Ã ?_ Λ.coe_nonneg)
    rw [show e E u-e G u=∑ z,Ϯ p x y z*(j (E z) u-j (G z) u) by simp only [e,Ŏ,Ā]; ring]
    exact (Ć _ _).trans_eq (ē rfl λ z _↦ by rw [Ó,Ô (by grind [Ϯ])])
  have hi':=hi.mono' (((hw.continuous.measurable.comp (hLX _)).sub (hw.continuous.measurable.comp (hLX _))).abs).aestronglyMeasurable
    (Ĺ λ u↦ by simpa [É,abs_abs] using hb u)
  calc _≤∫ u,|w (e E u)-w (e G u)|:=by simpa [É] using ġ (λ u↦ w (e E u)-w (e G u))
    _≤∫ u,h u:=Ğ hi' hi hb
    _=_:=by simp only [h,Ě]; rw [ę _ λ z _↦ (hFu _ _).const_mul (Ϯ p x y z)]; simp [Ě,hKd,E,G]
omit [υ P] [χ P] [Β K] in
lemma Ὼ (Š š:P→ K) (ţ:ψ Š) (Ū:ψ š) (v:AbsoluteValue K ℝ) (x y z:P)
    (c:x≠y) (d:x≠z) (e:y≠z) (t:K) (g:(Š x-Š y)*(š x-š y)=t) (h:(Š x-Š z)*(š x-š z)=t):
    -log (v (š y-š z))=-log (v (Š y-Š z))-(-log (v (Š x-Š z)))-log (v t)-(-log (v (Š x-Š y))):=by
  have ž:t≠0:=by rw [←g]; exact mul_ne_zero (Ŀ (ţ.ne c)) (Ŀ (Ū.ne c))
  have f (a b:K):v (a-b)=v (b-a):=by rw [←neg_sub b a,map_neg_eq_map]
  have i:=ⅆ (Š x) (š x) (Š y) (š y) (Š z) (š z) t (ţ.ne c.symm) (ţ.ne d.symm) (by convert g using 1; ring) (by convert h using 1; ring)
  have j:=Ś (λ u↦ -log (v u)) i
  rw [map_div₀,map_mul,map_mul,Real.log_div (mul_ne_zero (v.pos ž).ne' (v.pos (Ŀ (ţ.ne e))).ne')
    (mul_ne_zero (v.pos (Ŀ (ţ.ne d.symm))).ne' (v.pos (Ŀ (ţ.ne c.symm))).ne'),
    ç (v.pos ž).ne' (v.pos (Ŀ (ţ.ne e))).ne',
    ç (v.pos (Ŀ (ţ.ne d.symm))).ne' (v.pos (Ŀ (ţ.ne c.symm))).ne',
    f (š z) (š y),f (Š z) (Š x),f (Š y) (Š x)] at j
  linarith
namespace Γ
variable (d:Γ P)
lemma ℜ (f g:ŕ P) (c:f ĳ=0) (e:∀ x,f {x}=0) (a:g ĳ=0) (b:∀ x,g {x}=0) (C:σ P):
    |d.ϔ f C-d.ϔ g C|≤ d.ϔ (λ B↦ |f B-g B|) C:=by
  rw [ϔ,ϔ,←ĝ (d.ό f c e C) (d.ό g a b C),←É]
  exact (ġ _).trans_eq (Ś _ (funext λ r↦ by simp [ἓ,Real.norm_eq_abs]; split_ifs <;> simp))
lemma 𝒵 (f g:ŕ P) (c:f ĳ=0) (e:∀ x,f {x}=0) (a:g ĳ=0) (b:∀ x,g {x}=0) (x y:P):
    |ŷ d.Ż (d.ϔ f) x y-ŷ d.Ż (d.ϔ g) x y|≤∑ C∈d.Ż,d.ϔ (λ B↦ |f B-g B|) C:=by
  unfold ŷ
  rw [←sum_sub_distrib]
  refine (Ć _ _).trans (Ē λ C _↦ ?_)
  rw [←sub_mul,Ó,abs_abs]
  exact (Ä (d.ℜ f g c e a b C) (È _)).trans
    (by simpa using Ã (show |Ŷ C x-Ŷ C y|≤1 by unfold Ŷ; split_ifs <;> norm_num) (d.ᾩ _ (λ _↦ È _) C))
lemma ⅎ (f g:ŕ P) (c:f ĳ=0) (e:∀ x,f {x}=0) (a:g ĳ=0) (b:∀ x,g {x}=0) (y:P):
    |ϣ d.Ż (d.ϔ f) y-ϣ d.Ż (d.ϔ g) y|≤∑ C∈d.Ż,d.ϔ (λ B↦ |f B-g B|) C:=by
  unfold ϣ
  rw [←sum_sub_distrib]
  refine (Ć _ _).trans (Ē λ C _↦ ?_)
  rw [←sub_mul,Ó]
  exact (Ä (d.ℜ f g c e a b C) (È _)).trans
    (by simpa using Ã (show |Ŷ C y|≤1 by unfold Ŷ; split_ifs <;> norm_num) (d.ᾩ _ (λ _↦ È _) C))
lemma ⅄ (f:ŕ P) (p a:P→ ℝ):ϝ d.Ż (d.ϔ f) p a=∑ C∈d.Ż,d.ϔ (λ B↦ f B*|ů p B-ů a B|) C:=
  ē rfl λ C _↦ by unfold ϔ; rw [←ě]; congr 1; funext r; simp [ἓ,ite_mul]
variable {Ω:Type} [ϑ Ω] (D:Ω→ Γ P) (hD:∀ x y,ϕ (λ ω↦(D ω).v x y))
include hD
lemma ℛ {μ:ϱ Ω} (h:∀ x y,Ť (λ ω↦(D ω).v x y) μ) (f g:ŕ P) (a:f ĳ=0) (b:∀ x,f {x}=0):
    Ť (λ ω↦∑ C∈(D ω).Ż,(D ω).ϔ f C*g C) μ:=by
  have e ω:(∑ C∈(D ω).Ż,(D ω).ϔ f C*g C)=∑ C,(D ω).ϔ f C*g C:=sum_subset (subset_univ _) λ C _ j↦ by
    have i (r:ℝ):C∉(D ω).Χ r:=λ ų↦ by classical exact j (mem_filter.mpr ⟨mem_univ _,r,ų⟩)
    simp [ϔ,ἓ,i]
  simp [e]
  refine Ę _ λ C _↦ Integrable.mul_const ?_ (g C)
  have c:ϕ (λ p:Ω×ℝ↦(D p.1).ἓ f C p.2):=(ī (λ s:σ (σ P)↦ if C∈s then f C else 0)).comp
    (῟ (P:=P) (Ω:=Ω×ℝ) (λ p:Ω×ℝ↦ D p.1) (λ x y↦ (hD x y).comp ĩ) Prod.snd Ī)
  refine (((ᾲ D h).const_mul 2).mul_const |f C|).mono' c.stronglyMeasurable.integral_prod_right.measurable.aestronglyMeasurable (Ĺ λ ω↦ ?_)
  rw [É,←É,ϔ]
  refine (ġ _).trans (ᾊ (D ω).ὰ ((D ω).ό f a b C).norm (λ r↦ by unfold ἓ; split_ifs <;> simp [Real.norm_eq_abs,abs_nonneg]) ?_)
  intro r hr; rw [show (D ω).ἓ f C r=0 by
    unfold ἓ; split_ifs with ų
    · obtain ⟨x,rfl⟩:=((D ω).ὄ r C).mp ų; rcases not_and_or.mp hr with hlo|hhi
      · rw [(D ω).Ἷ (le_of_lt (Í hlo)),a]
      · rw [(D ω).ὲ (Í hhi),b]
    · rfl,norm_zero]
lemma 𝓈 {μ:ϱ Ω} (c:∀ x y,Ť (λ ω↦(D ω).v x y) μ) (f:ŕ P) (a:f ĳ=0) (b:∀ x,f {x}=0) (x y:P):
    Ť (λ ω↦ ŷ (D ω).Ż ((D ω).ϔ f) x y) μ:=ℛ D hD c f (λ B↦ |Ŷ B x-Ŷ B y|) a b
lemma 𝓉 {μ:ϱ Ω} (c:∀ x y,Ť (λ ω↦(D ω).v x y) μ) (f:ŕ P) (a:f ĳ=0) (b:∀ x,f {x}=0) (y:P):
    Ť (λ ω↦ ϣ (D ω).Ż ((D ω).ϔ f) y) μ:=ℛ D hD c f (λ B↦ Ŷ B y) a b
end Γ
lemma 𝓁 (δ:ℝ):LipschitzWith 1 (ώ δ):=lipschitzWith_iff_dist_le_mul.mpr λ x y↦ by simpa [dist_eq] using ῱ δ x y
namespace Ξ
variable (G:Ξ V I)
omit [υ V] in
lemma ϲ (B:σ V) (x:V):0≤ŭ B x:=by simp [ŭ]; positivity
def ἒ (y:V):V→ ℝ:=if (G.ϸ y).Nonempty then ŭ (G.ϸ y) else ŭ ĳ
omit [υ I] in
lemma ᾧ (y x:V):0≤ G.ἒ y x:=by unfold ἒ; split_ifs <;> exact ϲ _ _
omit [υ I] in
lemma ῖ (Ţ:2≤ card V) (y:V):∑ x,G.ἒ y x=1:=by
  unfold ἒ; split_ifs with h
  · exact ϳ _ h
  · exact ϳ _ (Đ (ď (by omega)))
omit [υ I] in
lemma ὤ (y:V):0≤ G.Ϣ y:=by unfold Ϣ Ϗ; positivity
omit [υ I] in
lemma ℔ (y x:V):G.Ϣ y*G.ἒ y x=G.ϛ x y:=by
  by_cases h:(G.ϸ y).Nonempty
  · simpa [ἒ,ŋ h] using G.ῑ x y
  · have a:G.Ϣ y=0:=by simp [Ϣ,not_nonempty_iff_eq_empty.mp h]
    simpa [a] using G.ῑ x y
lemma ῁ (F:V→ V→ ℝ):(∑ y,G.Ϣ y*∑ x,G.ἒ y x*F x y)=∑ e,G.ź e*∑ y,ŭ (G.t e) y*F (G.s e) y:=by
  simp [ā,←ő,G.℔,←G.ᾛ,Ă]
  conv_lhs=> arg 2; ext y; rw [ą]
  rw [ą]; exact ē rfl λ e _↦ ē rfl λ y _↦ by simp
def Ἲ (T:ℝ):ℝ:=∑ y,if (#(G.ϸ y):ℝ)< T then G.Ϣ y else 0
omit [υ I] in
lemma ⅉ (T:ℝ):0≤ G.Ἲ T:=Ą λ y _↦ by split_ifs <;> [exact G.ὤ y; rfl]
end Ξ
lemma ℽ (Z š:P→ K) (g:ψ Z) (Ū:ψ š) (C:σ P) (b:1/2<Ŭ ĳ C):Ϫ Z š g Ū C=0:=by
  have e:À< card P:=by
    by_contra! Ţ; have a:card P=0:=by exact_mod_cast Ň Ţ (Ł _)
    simp [Ŭ,a] at b
    linarith
  have f:card P<2*#C:=by simp [Ŭ] at b; exact_mod_cast (show (ń P)<2*#C by linarith [(lt_div_iff₀ e).mp b])
  have c (d:Γ P):d.ū C=0:=by
    have a (r:ℝ):d.count r C=0:=by
      unfold Γ.count
      rw [Multiset.count_eq_zero.mpr λ ų↦ f.not_ge ?_]
      simp
      rw [Γ.Ὣ,Multiset.mem_add] at ų
      rcases ų with ų|ų
      · simp_all
      · obtain ⟨B,h,rfl⟩:=Multiset.mem_map.mp ų
        have:=(d.Ἓ r B).mp h
        rw [card_compl]
        have:=č B
        omega
    simp [Γ.ū,a]
  simp [Ϫ,Ἔ,c,MeasureTheory.integral_zero]
lemma 𝒶 (m:ŕ P) (p:∀ C,0≤ m C) (c:∀ C,1/2<Ŭ ĳ C→ m C=0)
    (w:I→ ℝ) (B:I→ σ P) (a:I→ P) (T δ:ℝ) (d:∀ i,0≤ w i) (r:(∑ i,w i)≤1) (hδ:0<δ) (_hδ4:δ≤1/4) (q:∀ i,2/(#(B i):ℝ)≤4*δ):
    ű m (ἔ w (λ i↦ ŭ (B i)) a)≤ű m (Ϡ w (λ i↦ ŭ (B i)) a (4*δ))+(1/δ)*ű m (ϋ w B T)+(1/δ)*ű m (λ C↦ ώ δ (Ŭ ĳ C)):=by
  have g C:m C*ἔ w (λ i↦ ŭ (B i)) a C≤ m C*(Ϡ w (λ i↦ ŭ (B i)) a (4*δ) C+(1/δ)*ϋ w B T C+(1/δ)*ώ δ (Ŭ ĳ C)):=by
    by_cases e:1/2<Ŭ ĳ C
    · rw [c C e]
      simp
    have x:Ŭ ĳ C≤1/2:=Î e
    refine Ã ?_ (p C)
    by_cases l:Ŭ ĳ C≤2*δ
    · have k:=ℿ (B:=B) a T (2*δ) d (by positivity) (λ i↦ by nlinarith [q i]) C l
      rw [show (∑ i,w i*(if a i∈C then Ŭ (B i) C else 0))=ἔ w (λ i↦ ŭ (B i)) a C by rw [ᾉ]; simp [ů,Ἣ],
        show (∑ i,w i*(if a i∈C∧Ŭ (B i) C<2*(2*δ) then Ŭ (B i) C else 0))=Ϡ w (λ i↦ ŭ (B i)) a (4*δ) C by unfold Ϡ; simp [ů,Ἣ,show (2:ℝ)*(2*δ)=4*δ by ring],
        show (2:ℝ)/(2*δ)=1/δ by ring] at k
      exact k.trans (Ê (Å (by positivity) (ὓ _ _)))
    · have j:1≤(1/δ)*ώ δ (Ŭ ĳ C):=by simpa [hδ.ne'] using Ã (ℬ (le_of_not_ge l) (by linarith)) (show 0≤1/δ by positivity)
      have t:ἔ w (λ i↦ ŭ (B i)) a C≤1:=by
        rw [ᾉ]
        refine (Ē λ i _↦ ?_).trans r
        by_cases o:a i∈C
        · simp [ŋ o,ů,Ἣ]
          nlinarith [Ã (ὡ (B i) C) (d i)]
        · simp [o,d i]
      have u:0≤ Ϡ w (λ i↦ ŭ (B i)) a (4*δ) C:=Ą λ i _↦ Å (d i) (by split_ifs <;> [ (simp [ů,Ἣ]; exact ἑ _ _); exact ň])
      have v:=Å (show 0≤1/δ by positivity) (Ἦ w B T d C)
      linarith
  have e:=Ē (s:=ĳ) λ C _↦ g C
  change ű m (ἔ w (λ i↦ ŭ (B i)) a)≤ _ at e
  convert e using 1
  simp only [ű,ō,ÿ,ā]
  have b (f:ŕ P):(∑ C,(1/δ)*(m C*f C))=∑ C,m C*((1/δ)*f C):=ē rfl λ C _↦ by ring
  rw [b,b]
lemma Ὴ (W A X:ℕ→ ℝ) (C:ℝ) (l:0< C) (i:∀ j,0≤ W j) (k:∀ j,0≤ A j) (d:∀ j,0≤ X j)
    (c:ϖ W ϵ ϵ) (b:∀ᶠ j in ϵ,A j≤ C*(W j+1)) (a:ϖ (λ j↦ X j/(W j+A j+1)) ϵ (𝓝 0)):
    ϖ (λ j↦ X j/W j) ϵ (𝓝 0):=by
  have h:∀ᶠ j in ϵ,X j/W j≤(2+2*C)*(X j/(W j+A j+1)):=by
    filter_upwards [c.eventually (Ļ (1:ℝ)),b] with j hj ų
    have e:0< W j:=by linarith
    have g:0< W j+A j+1:=by linarith [k j]
    refine (Ï e).mpr ?_
    have f:=Ã (show W j+A j+1≤(2+2*C)*W j by nlinarith) (d j)
    convert (Ö f g.le) using 1 <;> field_simp
  exact squeeze_zero' (Ĺ λ j↦ Æ (d j) (i j)) h (by simpa using a.const_mul (2+2*C))
lemma 𝒿 (W A V L Q S a:ℕ→ ℝ) (C δ b:ℝ) (u:0< C) (hδ:0<δ) (x:0≤ b) (v:2*b*C≤1/8)
    (q:∀ j,0≤ W j) (p:∀ j,0≤ A j) (r:∀ j,0≤ V j) (d:ϖ W ϵ ϵ)
    (c:∀ᶠ j in ϵ,A j≤ C*(W j+1)) (i:ϖ a ϵ (𝓝 0))
    (e:ϖ (λ j↦ V j/(W j+A j+1)) ϵ (𝓝 0))
    (t:∀ᶠ j in ϵ,W j-a j*A j≤ Q j) (s:∀ᶠ j in ϵ,S j≤ W j/8+b*A j+32) (f:∀ᶠ j in ϵ,Q j≤ S j+V j/δ+L j/δ):
    ∀ᶠ j in ϵ,(δ/4)*W j≤ L j:=by
  have g:=Ὴ W A V C u q p r d c e
  have o:ϖ (λ j↦|a j|) ϵ (𝓝 0):=by simpa using i.abs
  filter_upwards [d.eventually (Ļ (256:ℝ)),c,
    o.eventually (gt_mem_nhds (show 0<1/(8*C) by positivity)),
    g.eventually (gt_mem_nhds (show 0<δ/8 by positivity)),t,s,f] with j hw ų i g hq hs he
  have k:0< W j:=by linarith
  have l:A j≤2*C*W j:=by nlinarith
  have ha':a j*A j≤ W j/4:=
    (Ä ((í _).trans i.le) (p j)).trans
      ((Ã l (show 0≤1/(8*C) by positivity)).trans_eq (by field_simp; ring))
  have w:b*A j≤ W j/8:=by nlinarith
  have hv':V j/δ≤ W j/8:=(Ï hδ).mpr (by nlinarith [(Ñ k).mp g])
  nlinarith [(Ð hδ).mp (show W j/4≤ L j/δ by linarith)]
set_option maxHeartbeats 600000 in
lemma 𝒴 (G:Ξ V I) (Š š:V→ K) (ţ:ψ Š) (Ū:ψ š)
    (t:I→ K) (ž:∀ e y,y∈G.t e→(Š (G.s e)-Š y)*(š (G.s e)-š y)=t e)
    (δ T:ℝ) (hδ:0≤δ) (hT:0< T) (Ţ:2≤ card V) (Ű:0< G.Ϗ)
    (X:∀ x,ŭ (ĳ:σ V) x≤δ) (Q:∀ e x,ŭ (G.t e) x≤δ) (hpn:∀ e,(G.t e).Nonempty)
    (hrs:∀ y x,ŭ (G.ϥ T y) x≤δ) (hrn:∀ y,(G.ϥ T y).Nonempty):
    δ^3*ű (Ϫ Š š ţ Ū) (λ C↦ ώ δ (Ŭ ĳ C))≤
      48+6*ű (Ϫ Š š ţ Ū) (Bl G.ź G.t δ)+
      2*ű (Ϫ Š š ţ Ū) (Bl (G.϶ T) (G.ϥ T) δ)+
      2*G.Ἲ T*ű (Ϫ Š š ţ Ū) (λ C↦ ώ δ (Ŭ ĳ C)):=by
  classical
  let i:=ŭ (ĳ:σ V)
  let k e:=ŭ (G.t e)
  let F (d:Γ V) (p:V→ ℝ):=d.ϔ (λ B↦ ώ δ (ů p B))
  let By (d o:Γ V):=∑ e,G.ź e*∑ y,k e y*|ŷ d.Ż (F d (k e)) (G.s e) y-ϣ o.Ż (F o (k e)) y|
  let Dr (d:Γ V) (p a:V→ ℝ):=∑ C∈d.Ż,d.ϔ (λ B↦ Ἅ δ (ů p B) (ů a B)) C
  have H:∑ x,i x=1:=ϳ _ (Đ (ď (by omega)))
  have E e:∑ x,k e x=1:=ϳ _ (hpn e)
  have hhk (p:V→ ℝ) (hp:∑ x,p x=1) C:ů p Cᶜ=1-ů p C:=eq_sub_of_add_eq (by unfold ů; rw [sum_compl_add_sum C p,hp])
  have hmw (p:V→ ℝ) (hp:∀ x,p x≤δ) C (hC:#C≤1):ů p C≤δ:=by
    have U:=Ē (s:=C) λ x _↦ hp x
    simp at U
    have:(#C:ℝ)≤1:=by exact_mod_cast hC
    exact U.trans (by nlinarith)
  have hgr (p a:V→ ℝ) (hp:∀ x,p x≤δ) (ha:∀ x,a x≤δ) C (hC:#C≤1):Ἅ δ (ů p C) (ů a C)=0:=by simp [Ἅ,Ὠ (hmw p hp C hC),Ὠ (hmw a ha C hC)]
  have D (p:V→ ℝ) (hp:∑ x,p x=1):ώ δ (ů p ĳ)=0:=by grind [ώ,ů]
  have R (p:V→ ℝ) (hp:∀ x,p x≤δ) x:ώ δ (ů p {x})=0:=by grind [ώ,ů]
  have him (d:Γ V) (f g:ŕ V) (hf:f ĳ=0) (hfs:∀ x,f {x}=0) (hg:g ĳ=0) (hgs:∀ x,g {x}=0) (hfg:∀ C,f C≤ g C) C:d.ϔ f C≤ d.ϔ g C:=
    Ğ (d.ό f hf hfs C) (d.ό g hg hgs C) λ r↦ by simp [Γ.ἓ]; split_ifs <;> [exact hfg C; rfl]
  have hll (d:Γ V) (p:V→ ℝ) (hp:∑ x,p x=1) (hp':∀ x,p x≤δ):ϝ d.Ż (F d i) p i≤ Dr d p i:=by
    dsimp [F]; rw [d.⅄]; refine Ē λ C _↦ him d _ _ (by simp [D _ H]) (λ z↦ by simp [i,R _ X])
      (by simp [D p hp,D _ H]) (λ z↦ hgr p i hp' X _ (by simp)) (λ C↦ Ë (È _)) C
  have hli (d:Γ V):(∑ C∈d.Ż,F d i C)=ű d.ū (λ C↦ ώ δ (Ŭ ĳ C)):=by
    symm; simp [←Ἣ]; change ű d.ū (λ C↦ ώ δ (ů i C))=_; exact d.Ω Ţ _ (λ C hC↦ Ὠ (hmw _ X C hC)) (λ C↦ by rw [hhk _ H,ῄ])
  have hgm (d:Γ V) {J:Type} [υ J] (w:J→ ℝ) (B:J→ σ V) (hBn:∀ j,(B j).Nonempty) (hp':∀ j x,ŭ (B j) x≤δ):
      (∑ j,w j*Dr d (ŭ (B j)) i)=ű d.ū (Bl w B δ):=by
    have hoi j:Dr d (ŭ (B j)) i=ű d.ū (λ C↦ Ἅ δ (ů (ŭ (B j)) C) (ů i C)):=
      (d.Ω Ţ _ (hgr _ _ (hp' j) X) (λ C↦ by rw [hhk _ (ϳ _ (hBn j)),hhk _ H,ℱ])).symm
    simp [hoi,ű,ā,Bl]; rw [ą]; exact ē rfl λ C _↦ ē rfl λ j _↦ by simp [ů,Ἣ,i]; ring
  have hIA (d o:Γ V):δ^3*(∑ C∈d.Ż,F d i C)≤
      2*By d o+4*(∑ e,G.ź e*Dr d (k e) i)+2*(∑ e,G.ź e*Dr o (k e) i)+
      2*(∑ y,G.϶ T y*Dr d (ŭ (G.ϥ T y)) i)+2*G.Ἲ T*(∑ C∈d.Ż,F d i C):=by
    let l:=F d i
    have hl C (_:C∈d.Ż):0≤ l C:=d.ᾩ _ (λ C↦ ὓ _ _) C
    have hlow:=d.𝒪 i (Ξ.ϲ _) H (ώ δ) (ὓ δ) δ hδ (λ u hnu↦ Ň (by by_contra U; have hu:=῵ (Í U); exact hnu ⟨hu.1.le,by linarith [hu.2]⟩) (ὓ δ u))
    have hup:=ℵ d.Ż d.´ l hl i G.Ϣ G.ἒ (Ξ.ϲ _) G.ὤ G.ᾧ H (G.ℐ Ű) (G.ῖ Ţ) (ϣ o.Ż (F o i))
    rw [G.῁] at hup
    have hdm (dd:Γ V) e:∑ C∈dd.Ż,dd.ϔ (λ B↦ |ώ δ (ů (k e) B)-ώ δ (ů i B)|) C≤ Dr dd (k e) i:=
      Ē λ C _↦ him dd _ _ (by simp [D _ (E e),D _ H]) (λ z↦ by simp [k,i,R _ (Q e),R _ X])
        (by simp [D _ (E e),D _ H]) (λ z↦ hgr (k e) i (Q e) X _ (by simp)) (λ C↦ Ê (Å (ὓ _ _) (È _))) C
    have hkl (e:I) (y:V):|ŷ d.Ż l (G.s e) y-ϣ o.Ż (F o i) y|≤|ŷ d.Ż (F d (k e)) (G.s e) y-ϣ o.Ż (F o (k e)) y|+Dr d (k e) i+Dr o (k e) i:=by
      have h1:=(d.𝒵 _ _ (D _ (E e)) (R _ (Q e)) (D _ H) (R _ X) (G.s e) y).trans (hdm d e)
      have h2:=(o.ⅎ _ _ (D _ (E e)) (R _ (Q e)) (D _ H) (R _ X) y).trans (hdm o e)
      rw [Ò] at h1
      linarith [Õ (ŷ d.Ż l (G.s e) y) (ŷ d.Ż (F d (k e)) (G.s e) y) (ϣ o.Ż (F o i) y),
        Õ (ŷ d.Ż (F d (k e)) (G.s e) y) (ϣ o.Ż (F o (k e)) y) (ϣ o.Ż (F o i) y)]
    have hproj:(∑ e,G.ź e*∑ y,k e y*|ŷ d.Ż l (G.s e) y-ϣ o.Ż (F o i) y|)≤ By d o+∑ e,G.ź e*Dr d (k e) i+∑ e,G.ź e*Dr o (k e) i:=by
      simpa [By,ō,ÿ,←Ă,E,Œ,l,k] using Ē (s:=ĳ) λ e _↦ Ã (Ē (s:=ĳ) λ y _↦ Ã (hkl e y) (Ξ.ϲ (G.t e) y)) (G.Ϧ e)
    have hcost:ϝ d.Ż l G.Ϣ i≤∑ e,G.ź e*Dr d (k e) i:=by
      have hsh:G.Ϣ=λ y↦∑ e,G.ź e*k e y:=funext λ y↦ by rw [G.᾿,G.ῐ]
      have hm C:ů (λ y↦∑ e,G.ź e*k e y) C-ů i C=∑ e,G.ź e*(ů (k e) C-ů i C):=by simp [ů,Ŏ,←Ă,G.ἵ Ű]; rw [ą]; simp [ā]
      have hsz:ϝ d.Ż l (λ y↦∑ e,G.ź e*k e y) i≤∑ e,G.ź e*ϝ d.Ż l (k e) i:=by
        unfold ϝ
        simp [hm]
        calc _≤∑ C∈d.Ż,l C*∑ e,G.ź e*|ů (k e) C-ů i C|:=Ē λ C hC↦ Ã ((Ć _ _).trans_eq (ē rfl λ e _↦ by rw [Ó,Ô (G.Ϧ _)])) (hl C hC)
          _=_:=by simp [ā]; rw [ą]; exact ē rfl λ e _↦ ē rfl λ C _↦ by ring
      rw [hsh]
      exact hsz.trans (Ē λ e _↦ Ã (hll d _ (E e) (Q e)) (G.Ϧ e))
    have hse:(∑ y,G.Ϣ y*ϝ d.Ż l (G.ἒ y) i)≤(∑ y,G.϶ T y*Dr d (ŭ (G.ϥ T y)) i)+G.Ἲ T*(∑ C∈d.Ż,l C):=by
      unfold Ξ.Ἲ
      rw [Ă,←ÿ]
      refine Ē λ y _↦ ?_
      by_cases hs:T≤(#(G.ϸ y):ℝ)
      · have hy:(G.ϸ y).Nonempty:=ĉ (by exact_mod_cast hT.trans_le hs)
        have he:G.ϥ T y=G.ϸ y:=by simp [Ξ.ϥ,ŋ hs]
        have U:=hll d (ŭ (G.ϥ T y)) (ϳ _ (hrn y)) (hrs y)
        simp [he] at U
        simpa [Ξ.϶,ŋ hs,Ξ.ἒ,ŋ hy,not_lt_of_ge hs,ite_false,Ő,Ŗ,he] using Ã U (G.ὤ y)
      · have htv:ϝ d.Ż l (G.ἒ y) i≤∑ C∈d.Ż,l C:=Ē λ C hC↦ by
          have qg (p:V→ ℝ) (hp0:∀ x,0≤ p x) (hp:∑ x,p x=1):ů p C≤1:=(Ĉ (subset_univ _) λ x _ _↦ hp0 x).trans_eq hp
          have habs:|ů (G.ἒ y) C-ů i C|≤1:=abs_le.mpr ⟨by linarith [Bf (G.ᾧ y) C,qg i (Ξ.ϲ ĳ) H],by have:=Bf (Ξ.ϲ ĳ) C; dsimp [i]; linarith [qg (G.ἒ y) (G.ᾧ y) (G.ῖ Ţ y)]⟩
          simpa using Ã habs (hl C hC)
        simpa [Ξ.϶,Ō hs,Í hs,ite_true,Ő,ŗ] using Ã htv (G.ὤ y)
    dsimp [l,i,k] at hup hproj hcost hse
    linarith
  have hpt (d o:Γ V):δ^3*ϓ (λ C↦ ώ δ (Ŭ ĳ C)) d o≤2*(By d o+By o d)+6*ϓ (Bl G.ź G.t δ) d o+2*ϓ (Bl (G.϶ T) (G.ϥ T) δ) d o+2*G.Ἲ T*ϓ (λ C↦ ώ δ (Ŭ ĳ C)) d o:=by
    have h1:=hIA d o
    have h2:=hIA o d
    simp [k,hli,hgm _ G.ź G.t hpn Q,hgm _ (G.϶ T) (G.ϥ T) hrn hrs] at h1 h2
    dsimp [ϓ]
    linarith
  have hpx e:k e (G.s e)=0:=by simp [k,ŭ,G.Ὤ e]
  have hKJ (d o:Γ V) e y (Y:G.s e≠y) c:=𝒹 d o (k e) (Ξ.ϲ _) (E e) (ώ δ) 1 (𝓁 δ) (𝓊 (by linarith)) (λ z↦ Ὠ (Q e z)) (ῄ δ) (G.s e) y (hpx e) Y c
  have hhy (b q:V→ K) (N:ψ b) (Z:ψ q)
      (ht':∀ e y,y∈G.t e→(b (G.s e)-b y)*(q (G.s e)-q y)=t e):ἥ b q By ∧ Ϝ b q N Z By≤12:=by
    have hfo (v:ℓ K) e y:Ť (λ ω↦|ŷ (Ų b v ω).Ż (F (Ų b v ω) (k e)) (G.s e) y-ϣ (Ų q v ω).Ż (F (Ų q v ω) (k e)) y|) Ź:=
      ((Γ.𝓈 (Ų b v) (ἤ b N v) (ϰ b N v) _ (D _ (E e)) (R _ (Q e)) (G.s e) y).sub (Γ.𝓉 (Ų q v) (ἤ q Z v) (ϰ q Z v) _ (D _ (E e)) (R _ (Q e)) y)).abs
    refine ⟨λ v↦ Ę _ λ e _↦(Ę _ λ y _↦(hfo v e y).const_mul _).const_mul _,?_⟩
    have hte e z (hz:k e z≠0):(b (G.s e)-b z)*(q (G.s e)-q z)=t e:=ht' e z (by by_contra h; exact hz (by simp [k,ŭ,h]))
    have ha (v:ℓ K):(∫ ω,By (Ų b v ω) (Ų q v ω) ∂Ź)≤12:=by
      dsimp [By]
      rw [ę _ λ e _↦(Ę _ λ y _↦(hfo v e y).const_mul _).const_mul _]
      simp [Ě]
      refine (Ē λ e _↦ Ã (show (∫ ω,∑ y,k e y*|_| ∂Ź)≤12 from ?_) (G.Ϧ e)).trans_eq (by rw [←Ă,G.ἵ Ű,Œ])
      rw [ę _ λ y _↦(hfo v e y).const_mul _]
      simp [Ě]
      refine (Ē λ y _↦ ?_).trans_eq (by rw [←Ă,E e,Œ])
      by_cases hy:k e y=0
      · simp [hy]
      · refine Ã ?_ (Ξ.ϲ _ y)
        have Y:G.s e≠y:=λ h↦ hy (h ▸ hpx e)
        let c:=log (v (t e))-log (v (b (G.s e)-b y))
        have hEi z:Ť (λ ω↦ Ϯ (k e) (G.s e) y z*|(Ų b v ω).v y z-(Ų b v ω).v (G.s e) z-((Ų q v ω).v y z+c)|) Ź:=
          ((((ϰ b N v y z).sub (ϰ b N v (G.s e) z)).sub ((ϰ q Z v y z).add (Ģ c))).abs.const_mul _)
        apply (Ğ (hfo v e y) (Ę _ λ z _↦ hEi z) λ ω↦ by simpa [Pi.sub_apply,NNReal.coe_one,Œ] using hKJ (Ų b v ω) (Ų q v ω) e y Y c).trans
        rw [ę ĳ λ z _↦ hEi z]
        simp [Ě]
        apply (Ē λ z _↦ show Ϯ (k e) (G.s e) y z*_≤12*k e z from ?_).trans_eq (by rw [←ā,E e,œ])
        by_cases hzx:z=G.s e
        · subst z
          simp [Ϯ,hpx e]
        by_cases O:z=y
        · subst z; simp only [Ϯ,or_true,reduceIte,Ő]; exact Å (by norm_num) (Ξ.ϲ _ y)
        by_cases hpz:k e z=0
        · simp [Ϯ,hzx,O,hpz]
        · simp [Ϯ,hzx,O,or_self,reduceIte]
          have hkq:(∫ ω,|(Ų b v ω).v y z-(Ų b v ω).v (G.s e) z-((Ų q v ω).v y z+c)| ∂Ź)≤12:=by
            have hEq:(λ ω↦(Ų b v ω).v y z-(Ų b v ω).v (G.s e) z-((Ų q v ω).v y z+c)) =ᵐ[Ź]
                (λ ω↦ ϙ ω ((ũ v) (b y)) ((ũ v) (b z))-ϙ ω ((ũ v) (b (G.s e))) ((ũ v) (b z))-ϙ ω ((ũ v) (q y)) ((ũ v) (q z))):=by
              have he:=Ὼ b q N Z v.val (G.s e) y z Y (ŉ hzx) (ŉ O) (t e) (hte e y hy) (hte e z hpz)
              filter_upwards [ὖ b N v (ŉ O),ὖ b N v (ŉ hzx),ὖ q Z v (ŉ O)] with ω ha' hb' hc'
              rw [ha',hb',hc']
              simp [ϙ,←map_sub,ł]
              change -log (v (q y-q z)) = -log (v (b y-b z)) - -log (v (b (G.s e)-b z)) - log (v (t e)) - -log (v (b (G.s e)-b y)) at he
              dsimp [c]
              linarith
            have heq:=ğ (hEq.fun_comp (abs:ℝ→ ℝ))
            dsimp [Ņ] at heq
            rw [heq]
            have ha':=Ἧ (Ἀ b N v (ŉ O))
            have hb':=Ἧ (Ἀ b N v (ŉ hzx))
            have hc':=Ἧ (Ἀ q Z v (ŉ O))
            have h3:=Ğ ((ha'.sub hb').sub hc').abs ((ha'.abs.add hb'.abs).add hc'.abs) (λ ω↦(abs_sub _ _).trans (Ø (abs_sub _ _) ň))
            dsimp [Pi.sub_apply,Ń] at h3
            have hA1:=Ĝ (ha'.abs.add hb'.abs) hc'.abs
            have hA2:=Ĝ ha'.abs hb'.abs
            dsimp [Ń] at hA1 hA2
            rw [hA1,hA2] at h3
            linarith [ᾥ (Ἀ b N v (ŉ O)),ᾥ (Ἀ b N v (ŉ hzx)),ᾥ (Ἀ q Z v (ŉ O))]
          simpa [Ŕ] using Ã hkq (Ξ.ϲ _ z)
    have hvf (v:Α K):By (Ž b N v) (Ž q Z v)≤0:=
      sum_nonpos λ e _↦ mul_nonpos_of_nonneg_of_nonpos (G.Ϧ e) (sum_nonpos λ y _↦ by
        by_cases hy:k e y=0
        · simp [hy]
        · refine mul_nonpos_of_nonneg_of_nonpos (Ξ.ϲ _ y) ?_
          have Y:G.s e≠y:=λ h↦ hy (h ▸ hpx e)
          let c:=log (v (t e))-log (v (b (G.s e)-b y))
          have U:=hKJ (Ž b N v) (Ž q Z v) e y Y c
          simp [NNReal.coe_one] at U
          refine U.trans (le_of_eq (Ĕ λ z _↦ ?_))
          by_cases hxz:G.s e=z; subst z; simp [Ϯ]
          by_cases hyz:y=z; subst z; simp [Ϯ]
          by_cases hpz:k e z=0; simp [Ϯ,hpz]
          have he:=Ὼ b q N Z v.val (G.s e) y z Y hxz hyz (t e) (hte e y hy) (hte e z hpz)
          change -log (v (q y-q z)) = -log (v (b y-b z)) - -log (v (b (G.s e)-b z)) - log (v (t e)) - -log (v (b (G.s e)-b y)) at he
          suffices (Ž b N v).v y z-(Ž b N v).v (G.s e) z-((Ž q Z v).v y z+c)=0 by rw [this,abs_zero,ŏ]
          simp [Ž,Ō hyz,Ō hxz,c]
          linarith)
    change ϩ (Ὕ b q N Z) _ _≤12
    have U:=ᾙ (Ὕ b q N Z) ha (λ v _↦ hvf v)
    rwa [Ὶ] at U
  have hL:=Ἳ Š š ţ Ū Ţ (λ C↦ ώ δ (Ŭ ĳ C))
  have hF:=Ἳ Š š ţ Ū Ţ (Bl G.ź G.t δ)
  have hR:=Ἳ Š š ţ Ū Ţ (Bl (G.϶ T) (G.ϥ T) δ)
  obtain ⟨hD,hd⟩:=hhy Š š ţ Ū ž
  obtain ⟨hD',hd'⟩:=hhy š Š Ū ţ (λ e y hy↦ by rw [Ŕ]; exact ž e y hy)
  rw [show Ϝ š Š Ū ţ By=Ϝ Š š ţ Ū (λ d o↦ By o d) by unfold Ϝ Ὕ; rw [union_comm (Ϩ š Ū)]] at hd'
  have U:=ℴ Š š ţ Ū (λ v↦(hL v).const_mul (δ^3)) (λ v↦(((((hD v).add (hD' v)).const_mul 2).add ((hF v).const_mul 6)).add ((hR v).const_mul 2)).add ((hL v).const_mul (2*G.Ἲ T))) hpt
  rw [ὀ Š š ţ Ū (λ v↦((((hD v).add (hD' v)).const_mul 2).add ((hF v).const_mul 6)).add ((hR v).const_mul 2)) (λ v↦(hL v).const_mul (2*G.Ἲ T)),
    ὀ Š š ţ Ū (λ v↦(((hD v).add (hD' v)).const_mul 2).add ((hF v).const_mul 6)) (λ v↦(hR v).const_mul 2),
    ὀ Š š ţ Ū (λ v↦((hD v).add (hD' v)).const_mul 2) (λ v↦(hF v).const_mul 6)] at U
  simp [ᾤ] at U
  rw [ὀ Š š ţ Ū hD (λ v↦ hD' v)] at U
  simp [ᾖ Š š ţ Ū Ţ] at U
  linarith
omit [υ V] in
lemma ` (S:𝓎):ϖ (λ j↦(S.G j).Ἲ (S.n j^S.γ)) ϵ (𝓝 0):=
  ľ (λ j↦(S.G j).ⅉ _) (λ j↦ by
    let n:ℝ:=S.n j
    have Ű:=S.Ű j; have hθ:=S.hθ; have Ţ:2≤ n:=by dsimp [n]; exact_mod_cast Ű.ἄ
    have a:0< n:=by linarith
    have d:=Ű.ὁ (by linarith [S.hηb j])
    have b:(S.θ/4)*n^2≤(S.G j).Ϗ:=by
      have e:=Å (show 0≤ S.θ-S.η j-S.θ/2 by linarith [S.hηb j]) (Å (by linarith:0≤ n-1) a.le)
      have hh':=Å (show 0≤ S.θ/4 by positivity) (show 0≤ n*(n-2) by positivity)
      nlinarith [Ű.ἅ]
    refine ((S.G j).⅏ _ (Real.rpow_nonneg a.le S.γ)).trans ?_
    change n*n^S.γ/(S.G j).Ϗ≤(4/S.θ)*n^(S.γ-1)
    rw [Real.rpow_sub a,è]
    exact (Ï d).mpr (by
      have c:=Ã b (show 0≤(4/S.θ)*(n^S.γ/n) by positivity)
      rwa [show (4/S.θ)*(n^S.γ/n)*((S.θ/4)*n^2)=n*n^S.γ by field_simp [hθ.ne']] at c))
    (by have h:=(ý (show 0< 1-S.γ by linarith [S.hγ1])).comp S.Ţ; rw [show -(1-S.γ)=S.γ-1 by ring] at h; simpa using h.const_mul (4/S.θ))
lemma 𝓀 (S:𝓎) (δ:ℝ) (hδ:0< δ):∀ᶠ j in ϵ,
    (∀ x,ŭ (ĳ:σ (S.V j)) x≤ δ)∧(∀ e,((S.G j).t e).Nonempty)∧(∀ e x,ŭ ((S.G j).t e) x≤ δ)∧
    (∀ y,((S.G j).ϥ (S.n j^S.γ) y).Nonempty)∧(∀ y x,ŭ ((S.G j).ϥ (S.n j^S.γ) y) x≤ δ):=by
  have a {W:Type} [υ W] [χ W] (B:σ W) (f:1/δ≤(#B:ℝ)):B.Nonempty∧∀ x,ŭ B x≤ δ:=by
    have d:0<(#B:ℝ):=(one_div_pos.mpr hδ).trans_le f
    refine ⟨ĉ (by exact_mod_cast d),λ x↦ by unfold ŭ; split_ifs; exact (Ï d).mpr (by have:=(Ï hδ).mp f; nlinarith); exact hδ.le⟩
  filter_upwards [S.Ţ.eventually (Ļ (1/δ)),
    ((ü S.hγ).comp S.Ţ).eventually (Ļ (1/δ))] with j Ţδ Ţγ
  have g:S.n j^S.γ≤ S.n j:=by simpa using é (by exact_mod_cast (by have:=(S.Ű j).ἄ; omega:1≤ card (S.V j)):(1:ℝ)≤ S.n j) S.hγ1.le
  have c e:=a ((S.G j).t e) (Ţγ.trans ((S.Ű j).Ϙ e).le)
  have b y:=a ((S.G j).ϥ (S.n j^S.γ) y) (Ţγ.trans ((S.G j).ᾠ _ g y))
  exact ⟨(a ĳ (by simpa using Ţδ)).2,λ e↦(c e).1,λ e↦(c e).2,λ y↦(b y).1,λ y↦(b y).2⟩
lemma 𝒻 (W F R L o:ℕ→ ℝ) (δ b:ℝ) (hδ:0< δ) (q:0< b) (k:ϖ W ϵ ϵ)
    (s:ϖ (λ j↦ F j/W j) ϵ (𝓝 0)) (r:ϖ (λ j↦ R j/W j) ϵ (𝓝 0))
    (l:ϖ o ϵ (𝓝 0)) (e:∀ᶠ j in ϵ,b*W j≤ L j)
    (d:∀ᶠ j in ϵ,δ^3*L j≤ 48+6*F j+2*R j+2*o j*L j):False:=by
  have p:ϖ (λ j↦(48+6*F j+2*R j)/W j) ϵ (𝓝 0):=by
    convert (((tendsto_inv_atTop_zero.comp k).const_mul 48).add (s.const_mul 6)).add (r.const_mul 2) using 1
    · ext j
      simp [Function.comp_apply]
      ring
    · norm_num
  obtain ⟨j,c,g,i,a,t⟩:=(k.eventually (eventually_gt_atTop À) |>.and
    ((l.eventually (gt_mem_nhds (by positivity:0< δ^3/4))).and
    ((p.eventually (gt_mem_nhds (by positivity:0< δ^3*b/2))).and (e.and d)))).exists
  have f:=(î q c).trans_le a
  have:=Ä g.le f.le
  have:=(Ñ c).mp i
  have:=Ã a (by positivity:0≤ δ^3/2)
  nlinarith
section
variable (Š š:P→ K) (ţ:ψ Š) (Ū:ψ š)
omit Š š ţ Ū in
lemma ᾍ (q:ŕ P) (a:∀ C,0≤ q C) (d b:Γ P):0≤ ϓ q d b:=
  Ç (Ą λ C _↦ Å (d.Bf C) (a C)) (Ą λ C _↦ Å (b.Bf C) (a C))
omit Š š ţ Ū in
def ἕ (d a:Γ P):ℝ:=ϓ (Ÿ ĳ) d a+ἡ (ŭ ĳ) d a
def ϡ (f:Γ P→ Γ P→ ℝ) (v:ℓ K):ℝ:=∫ ω,f (Ų Š v ω) (Ų š v ω) ∂ Ź
omit [υ P] [Β K] in
lemma ᾣ (f:Γ P→ Γ P→ ℝ) (a:∀ d d',0≤ f d d') (v:ℓ K):0≤ ϡ Š š f v:=Ġ λ _↦ a _ _
lemma ℮ (Ţ:2≤ card P) (q:ŕ P) (o:∀ C,0≤ q C) (C ε:ℝ) (u:0≤ C) (hε:0< ε)
    (a:὚ Š š ţ Ū+὎ Š š ţ Ū≤ C) (e:ű (Ϫ Š š ţ Ū) q≤ ε):
    ∃ v:ℓ K,ϡ Š š ἕ v≤ 2*C+1∧ϡ Š š (ϓ q) v≤ 2*ε:=by
  have b d d':0≤ ἕ d d':=Ç (ᾍ _ (λ C↦ ἰ _ _) _ _) (Ą λ x _↦ Å (by simp only [ŭ,mem_univ,ite_true]; positivity) (Ç (d.Ἂ x) (d'.Ἂ x)))
  have c (f:Γ P→ Γ P→ ℝ) (s:∀ d d',0≤ f d d'):(∑ v,ϟ v*ϡ Š š f v)≤ Ϝ Š š ţ Ū f:=
    Ê (Å (by positivity) (Ą λ _ _↦ s _ _))
  have t:(∑ v,ϟ v*ϡ Š š ἕ v)≤ C:=(c _ b).trans (by
    rw [show Ϝ Š š ţ Ū ἕ=὚ Š š ţ Ū+὎ Š š ţ Ū by unfold ἕ; rw [ὀ Š š ţ Ū (Ἳ Š š ţ Ū Ţ _) (᾵ Š š ţ Ū Ţ _),ᾖ Š š ţ Ū Ţ,῝ Š š ţ Ū Ţ]; rfl]
    exact a)
  have j:(∑ v,ϟ v*ϡ Š š (ϓ q) v)≤ ε:=(c _ (ᾍ q o)).trans (by rw [ᾖ Š š ţ Ū Ţ]; exact e)
  have k (v:ℓ K):0< ϟ v:=div_pos (by exact_mod_cast InfinitePlace.mult_pos (w:=v)) (by exact_mod_cast Module.finrank_pos (R:=ℚ) (M:=K))
  have i:(univ:σ (ℓ K)).Nonempty:=by by_contra h; have p:=ᾕ (K:=K); rw [not_nonempty_iff_eq_empty.mp h,sum_empty] at p; norm_num at p
  have r:(∑ v:ℓ K,ϟ v*(ϡ Š š ἕ v+(C+1)/ε*ϡ Š š (ϓ q) v))≤ ∑ v:ℓ K,ϟ v*(2*C+1):=by
    have l:=ᾕ (K:=K)
    simp only [ō,ÿ,←Ă,l,Œ]
    have g:=Ã j (by positivity:0≤(C+1)/ε)
    rw [show (C+1)/ε*ε=C+1 by field_simp] at g
    rw [show (∑ v,ϟ v*((C+1)/ε*ϡ Š š (ϓ q) v))=(C+1)/ε*(∑ v,ϟ v*ϡ Š š (ϓ q) v) by rw [ā]; exact ē rfl λ _ _↦ by ring]
    linarith
  obtain ⟨v,_,g⟩:=exists_le_of_sum_le i r
  have hv':=(mul_le_mul_iff_right₀ (k v)).mp g
  refine ⟨v,(Ê (Å (by positivity) (ᾣ Š š _ (ᾍ q o) v))).trans hv',?_⟩
  by_contra h
  have:=mul_lt_mul_of_pos_left (Í h) (by positivity:0<(C+1)/ε)
  have:(C+1)/ε*(2*ε)=2*(C+1):=by field_simp
  have:=ᾣ Š š _ b v
  linarith
end
def Ἆ (u:P→ ℂ) (x y:P):ℝ:=if x=y then 0 else |log ‖u x-u y‖|
def ὔ (u:P→ ℂ):ℝ:=(∑ x,∑ y,Ἆ u x y)/((ń P)*((ń P)-1))
lemma Ύ (u:P→ ℂ) (C:ℝ) (Ţ:2≤ card P) (a:ὔ u≤ C):∃ x:P,(∑ y,Ἆ u x y)≤ C*(ń P):=by
  have d:(2:ℝ)≤ card P:=by exact_mod_cast Ţ
  have e:0≤ C:=(Æ (Ą λ _ _↦ Ą λ _ _↦ by unfold Ἆ; split_ifs <;> positivity) (Å (by linarith) (by linarith))).trans a
  have b:(∑ x,∑ y,Ἆ u x y)≤ C*ń P*((ń P)-1):=by simpa [ő] using (Ï (î (by linarith) (by linarith))).mp a
  by_contra hnot
  push Not at hnot
  have c:=sum_lt_sum_of_nonempty (ĉ (by omega:0< card P):univ.Nonempty (α:=P)) λ x _↦ hnot x
  simp at c
  nlinarith
def ż (f:P→ P→ ℝ):ℝ:=∑ x,∑ y,΢ ĳ x y*f x y
def Ϸ (u:P→ ℂ) (x y:P):ℝ:=-log ‖u x-u y‖
section
variable (Š š:P→ K) (ţ:ψ Š) (Ū:ψ š)
omit [Β K] in
include ţ Ū in
lemma ℗ (Ţ:2≤ card P) (v:ℓ K):
    ż (λ x y↦ |Ϸ (λ x↦ (ũ v) (Š x)) x y-ż (Ϸ (λ x↦ (ũ v) (Š x)))|)≤ 4*ϡ Š š ἕ v+8:=by
  let u:P→ ℂ:=λ x↦ (ũ v) (Š x)
  let L:=ż (λ x y↦ |Ϸ u x y-ż (Ϸ u)|)
  have t:ψ u:=v.embedding.injective.comp ţ
  have B:(2:ℝ)≤ card P:=by exact_mod_cast Ţ
  have i (x y:P):0≤ ΢ ĳ x y:=by simp only [΢,mem_univ,true_and,Č]; split_ifs; exact Æ zero_le_one (Å (by linarith) (by linarith)); exact ň
  have j:ż (λ _ _:P↦ 1)=1:=by have s:=Ἡ (ĳ:σ P) Ţ; simp [ż,s]; exact ϳ (ĳ:σ P) (ĉ (by omega:0< card P))
  have e {f g:P→ P→ ℝ} (h:∀ x y,x≠y→ f x y≤ g x y):ż f≤ ż g:=Ē λ x _↦ Ē λ y _↦ by by_cases b:x=y; subst y; simp [΢]; exact Ã (h x y b) (i x y)
  have r (f:P→ P→ ℝ) (a:ℝ):ż (λ x y↦ |f x y-ż f|)≤ 2*ż (λ x y↦ |f x y-a|):=by
    have q:(∑ x:P,∑ y:P,΢ ĳ x y)=1:=by simpa [ż] using j
    have G:|a-ż f|≤ ż (λ x y↦ |f x y-a|):=by
      rw [show a-ż f=∑ x,∑ y,΢ ĳ x y*(a-f x y) by simp [ż,Ŏ,←Ă,q]]
      refine (Ć _ _).trans (Ē λ x _↦ (Ć _ _).trans (Ē λ y _↦ ?_))
      rw [Ó,Ô (i x y),Ò]
    calc ż (λ x y↦ |f x y-ż f|)≤ ż (λ x y↦ |f x y-a|+|a-ż f|):=e λ x y _↦ Õ (f x y) a _
      _=ż (λ x y↦ |f x y-a|)+|a-ż f|:=by simp [ż,ō,ÿ,←Ă,q]
      _≤ _:=by linarith
  let BZ (ω:Ϲ) (x y:P):ℝ:=if x=y then 0 else |ϙ ω (u x) (u y)|
  have p (x y:P):Ť (λ ω↦ ΢ ĳ x y*BZ ω x y) Ź:=by
    by_cases b:x=y
    · simp only [BZ,b,ite_true,ŏ]
      exact ģ
    · simpa only [BZ,Ō b] using (Ἧ (t.ne b)).abs.const_mul (΢ ĳ x y)
  have l:Ť (λ ω↦ ż (BZ ω)) Ź:=Ę _ λ x _↦ Ę _ λ y _↦ p x y
  have D:(∫ ω,ż (BZ ω) ∂ Ź)≤ 4:=by
    simp only [ż]
    rw [ę _ λ x _↦ Ę _ λ y _↦ p x y]
    simp_rw [ę _ λ y _↦ p _ y,Ě]
    calc _≤ ∑ x,∑ y,΢ ĳ x y*4:=Ē λ x _↦ Ē λ y _↦ Ã (by by_cases b:x=y; simp only [BZ,b,ite_true,integral_zero]; norm_num; simpa only [BZ,Ō b] using ᾥ (t.ne b)) (i x y)
      _=4:=by have h:=j; simp only [ż,œ] at h; simp only [←Ă,h,Œ]
  have c:∀ᵐ ω ∂ Ź,L≤ 4*ἕ (Ų Š v ω) (Ų š v ω)+2*ż (BZ ω):=by
    filter_upwards [Ᾱ Š ţ v] with ω hgood
    let d:=Ų Š v ω
    have E:ż (λ x y↦ |d.v x y-d.M|)≤ ű d.ū (Ÿ ĳ)+2*(∑ x,ŭ ĳ x*d.Ů x):=by
      calc _≤ ż (λ x y↦ ϭ d.ū x y+d.Ů x+d.Ů y):=e λ x y b↦ by
            rw [show ϭ d.ū x y=d.ϧ x y b from d.ᾁ Ţ x y b,d.ὴ Ţ x y b]
            have:=d.ΐ x y b; have:=d.Ἂ x; have:=d.Ἂ y; exact abs_le.mpr ⟨by linarith,by linarith⟩
        _=ż (ϭ d.ū)+ż (λ x _↦ d.Ů x)+ż (λ _ y↦ d.Ů y):=by simp [ż,ō,ÿ]
        _=_:=by
          rw [show ż (ϭ d.ū)=ű d.ū (Ÿ ĳ) from (ῃ d.ū (΢ ĳ)).symm,show ż (λ x _↦ d.Ů x)=∑ x,ŭ ĳ x*d.Ů x by simp [ż,←Ă,Ἡ ĳ Ţ],
            show ż (λ _ y↦ d.Ů y)=∑ y,ŭ ĳ y*d.Ů y by rw [ż,ą]; simp_rw [έ ĳ _ _,←Ă,Ἡ ĳ Ţ]]; ring
    have H:ż (λ x y↦ |Ϸ u x y-d.M|)≤ ż (λ x y↦ |d.v x y-d.M|)+ż (BZ ω):=by
      rw [show ż (λ x y↦ |d.v x y-d.M|)+ż (BZ ω)=ż (λ x y↦ |d.v x y-d.M|+BZ ω x y) by simp [ż,ō,ÿ]]
      refine e λ x y b↦ ?_
      simp only [BZ,Ō b]
      rw [show Ϸ u x y-d.M=(d.v x y-d.M)-ϙ ω (u x) (u y) by simp [d,Ų,hgood,b,u,Ϸ,ϙ]; ring]
      exact abs_sub _ _
    have q:=r (Ϸ u) d.M
    have F:0≤ ű d.ū (Ÿ ĳ):=Ą λ C _↦ Å (d.Bf C) (ἰ _ _)
    have z:ἕ d (Ų š v ω)=ű d.ū (Ÿ ĳ)+(∑ x,ŭ ĳ x*d.Ů x)+(ű (Ų š v ω).ū (Ÿ ĳ)+∑ x,ŭ ĳ x*(Ų š v ω).Ů x):=by simp [ἕ,ϓ,ἡ,ű,ō,ÿ]; ring
    have w:0≤ ű (Ų š v ω).ū (Ÿ ĳ)+∑ x,ŭ ĳ x*(Ų š v ω).Ů x:=Ç (Ą λ C _↦ Å ((Ų š v ω).Bf C) (ἰ _ _)) (Ą λ x _↦ Å (by simp only [ŭ,mem_univ,ite_true]; positivity) ((Ų š v ω).Ἂ x))
    dsimp only [L]
    linarith
  have k:Ť (λ ω↦ ἕ (Ų Š v ω) (Ų š v ω)) Ź:=(Ἳ Š š ţ Ū Ţ _ v).add (᾵ Š š ţ Ū Ţ _ v)
  have o:=integral_mono_ae (Ģ L) ((k.const_mul 4).add (l.const_mul 2)) c
  simp only [Ń] at o
  rw [Ĝ (k.const_mul 4) (l.const_mul 2),Ě,Ě] at o
  simp only [Ķ,MeasureTheory.probReal_univ,one_smul] at o
  change L≤ 4*ϡ Š š ἕ v+8
  change L≤ 4*ϡ Š š ἕ v+2*(∫ ω,ż (BZ ω) ∂ Ź) at o
  linarith
end
def Ἴ (u:P→ ℂ) (x:P):ℂ:=(exp (ż (Ϸ u)):ℂ)*u x
lemma ℟ (u:P→ ℂ) (a:ψ u):ψ (Ἴ u):=λ x y h↦ a (mul_left_cancel₀ (by exact_mod_cast â (ż (Ϸ u))) h)
lemma ℑ (u:P→ ℂ) (d:ψ u) (_:2≤ card P):ὔ (Ἴ u)=ż (λ x y↦ |Ϸ u x y-ż (Ϸ u)|):=by
  rw [ὔ,ż]
  simp [ă]
  refine ē rfl λ x _↦ ē rfl λ y _↦ ?_
  by_cases a:x=y
  · simp [΢,Ἆ,a]
  · have c:=norm_ne_zero_iff.mpr (Ŀ (d.ne a))
    have b:log ‖Ἴ u x-Ἴ u y‖=ż (Ϸ u)+log ‖u x-u y‖:=by
      simp [Ἴ,←Ŏ]
      rw [ç (â _) c,å]
    rw [Ἆ,Ō a,΢,ŋ ⟨mem_univ _,mem_univ _,a⟩,b,Č,show |ż (Ϸ u)+log ‖u x-u y‖|=|Ϸ u x y-ż (Ϸ u)| by rw [←abs_neg]; congr 1; unfold Ϸ; ring]; ring
section
local instance (p:Prop):Decidable p:=Classical.propDecidable p
local instance:ϑ Ψ:=borel Ψ
local instance:Ζ Ψ:=⟨rfl⟩
variable {V X:Type} [υ V] [ϑ X] [Ο X]
def ἐ (U:V→ X):ϱ X:=Ϟ (λ _↦(ń V)⁻¹) U
def ᾷ (U:V→ X) (Ţ:0< card V):ς X:=
  ⟨ἐ U,ᾯ _ _ (λ _↦ by positivity) (by simp [mul_inv_cancel₀ (by exact_mod_cast Ţ.ne':(ń V)≠0)])⟩
variable {P:ℕ→ Type} [∀ n,υ (P n)] [∀ n,χ (P n)]
lemma ℨ (u:∀ n,P n→ ℂ) (x:∀ n,P n) (J:∀ n,ψ (u n)) (Ţ:∀ n,2≤ card (P n))
    (f:ϖ (λ n↦(card (P n):ℝ)) ϵ ϵ) (C:ℝ) (hC:0≤ C) (l:∀ n,ὔ (u n)≤ C)
    (H:∀ n,(∑ y,Ἆ (u n) (x n) y)≤ C*(card (P n):ℝ)) (β:ς Ψ)
    (ž:ϖ (λ n↦ ᾷ (λ y↦((u n y-u n (x n)):Ψ)) (by have:=Ţ n; omega)) ϵ (𝓝 β)):
    ť (β:ϱ Ψ):=by
  have j {W:Type} [υ W] (U:W→ Ψ) (s:Set Ψ) [DecidablePred (λ y↦ U y∈s)]:ἐ U s=ofReal (((univ.filter (λ y↦ U y∈s)).card:ℝ)/ń W):=by
    simp [ἐ,Ϟ,Measure.finsetSum_apply,Measure.smul_apply,Measure.dirac_apply,ř,mul_ite]
    rw [←Ė,ĕ,ŀ,Ì,ú (Ł _),ENNReal.ofReal_natCast]
  have k n (y z:P n):0≤ Ἆ (u n) y z:=by unfold Ἆ; split_ifs <;> positivity
  apply 𝒧 ž
  · intro ε hε
    let R:=exp (C/ε+1)
    have Z:1< R:=by dsimp [R]; rw [Real.one_lt_exp_iff]; positivity
    refine ⟨R,Ĺ λ n↦ ?_⟩
    change ἐ (λ y↦((u n y-u n (x n)):Ψ)) _≤ _
    rw [j]
    apply ù
    have p:(univ.filter (λ y↦((u n y-u n (x n)):Ψ)∈(ŧ '' closedBall (0:ℂ) R)ᶜ))=univ.filter (λ y↦ R< ‖u n y-u n (x n)‖):=by ext y; simp [Metric.mem_closedBall,dist_eq_norm]
    rw [p]
    let A:=univ.filter (λ y↦ R< ‖u n y-u n (x n)‖)
    have e:=æ Z
    have c:À< card (P n):=by have:=Ţ n; positivity
    have i:(#A:ℝ)*log R≤ ∑ y,Ἆ (u n) (x n) y:=calc
      (#A:ℝ)*log R=∑ y∈A,log R:=by simp
      _≤ ∑ y∈A,Ἆ (u n) (x n) y:=Ē λ y G↦ by
        have d:R< ‖u n (x n)-u n y‖:=by simpa [norm_sub_rev] using (mem_filter.mp G).2
        have w:x n≠y:=by intro q; rw [q] at d; simp at d; linarith
        rw [Ἆ,Ō w]; exact (ä (by linarith) d.le).trans (í _)
      _≤ _:=Ĉ (subset_univ _) λ y _ _↦ k n (x n) y
    have D:(#A:ℝ)/(card (P n):ℝ)≤ C/log R:=(ï c e).mpr (by nlinarith [H n])
    refine D.trans ?_; rw [show log R=C/ε+1 by simp [R]]
    exact (Ï (by positivity:0< C/ε+1)).mpr (by rw [show ε*(C/ε+1)=C+ε by field_simp]; linarith)
  · intro z ε hε
    let T:=2*C/ε^2+1
    let r:=exp (-T)/2
    have o:0< T:=by positivity
    have N:0< r:=by positivity
    have hr2:r< 1/2:=by dsimp [r]; have:=Real.exp_lt_one_iff.mpr (neg_neg_of_pos o); linarith
    have hsmall':∀ᶠ n in ϵ,1/(card (P n):ℝ)≤ ε^2/2:=
      (show ϖ (λ n↦ 1/(card (P n):ℝ)) ϵ (𝓝 0) by simpa [ê,Ņ] using tendsto_inv_atTop_zero.comp f).eventually_le_const (by positivity)
    refine ⟨r,N,hsmall'.mono λ n hn'↦ ?_⟩
    change ἐ (λ y↦((u n y-u n (x n)):Ψ)) _≤ _
    rw [j]
    apply ù
    have p:(univ.filter (λ y↦((u n y-u n (x n)):Ψ)∈ŧ '' ball z r))=univ.filter (λ y↦ ‖u n y-(z+u n (x n))‖< r):=by
      ext y
      simp [mem_filter,mem_univ,true_and,Set.mem_image,exists_eq_right,Metric.mem_ball,dist_eq_norm]
      ring_nf
    rw [p]
    let A:=univ.filter (λ y↦ ‖u n y-(z+u n (x n))‖< r)
    have hnR:(2:ℝ)≤ card (P n):=by exact_mod_cast Ţ n
    have c:À< card (P n):=by linarith
    have ha:(#A:ℝ)≤ card (P n):=by exact_mod_cast č A
    have E:(∑ a,∑ b,Ἆ (u n) a b)≤ C*(card (P n):ℝ)*((card (P n):ℝ)-1):=by
      simpa [ő] using (Ï (î (by linarith) (by linarith))).mp (l n)
    have g:-log (2*r)=T:=by rw [show 2*r=exp (-T) by dsimp [r]; ring,å,neg_neg]
    have v a b:(if a∈A∧b∈A∧a≠b then T else 0)≤ Ἆ (u n) a b:=by
      split_ifs with h
      · have O:=norm_pos_iff.mpr (Ŀ (λ q↦ h.2.2 (J n q)))
        have Y:‖u n a-u n b‖< 2*r:=by
          have h1:=(mem_filter.mp h.1).2
          have h2:=(mem_filter.mp h.2.1).2
          have Q:=norm_sub_le_norm_sub_add_norm_sub (u n a) (z+u n (x n)) (u n b)
          rw [norm_sub_rev (z+u n (x n))] at Q
          linarith
        rw [Ἆ,Ō h.2.2,←g]
        linarith [ä O Y.le,neg_le_abs (log ‖u n a-u n b‖)]
      · exact k n a b
    have i:=Ē (s:=ĳ) λ a _↦ Ē (s:=ĳ) λ b _↦ v a b
    have B:(∑ a:P n,∑ b:P n,if a∈A∧b∈A∧a≠b then T else 0)=(#A:ℝ)*((#A:ℝ)-1)*T:=by
      have t (a:P n):(∑ b:P n,if a∈A∧b∈A∧a≠b then T else 0)=if a∈A then ((#A:ℝ)-1)*T else 0:=by
        by_cases ha':a∈A
        · rw [ŋ ha']
          simp [ha',true_and]
          rw [←Ė,show univ.filter (λ b↦ b∈A∧a≠b)=A.erase a by ext b; simp [ne_comm,and_comm],ĕ,ċ ha',ŀ,Nat.cast_sub (one_le_card.mpr ⟨a,ha'⟩),Nat.cast_one]
        · simp [ha']
      simp_rw [t]
      rw [←Ė]
      simp
      ring
    rw [B] at i
    have F:(#A:ℝ)^2*T≤(card (P n):ℝ)*T+C*(card (P n):ℝ)^2:=by nlinarith
    have hQt:((#A:ℝ)/(card (P n):ℝ))^2≤ 1/(card (P n):ℝ)+C/T:=by
      rw [div_pow]
      refine (Ï (ì c)).mpr ((ð o).mp ?_)
      rwa [show (1/(card (P n):ℝ)+C/T)*(card (P n):ℝ)^2*T=(card (P n):ℝ)*T+C*(card (P n):ℝ)^2 by field_simp [c.ne',o.ne']]
    have hCT:C/T≤ ε^2/2:=(Ï o).mpr (by rw [show ε^2/2*T=C+ε^2/2 by dsimp [T]; field_simp]; linarith [ë ε])
    nlinarith
end
section
variable {X Y:Type} [ϑ X] [ϑ Y]
open Set in
lemma ℅ (j:X→ Y) (b:MeasurableEmbedding j) (μ:ϱ Y) [à μ] (a:∀ᵐ y ∂ μ,y∈range j):à (μ.comap j):=
  ⟨by rw [b.comap_apply,image_univ]; exact (measure_eq_measure_of_null_sdiff (subset_univ _) (by convert ae_iff.mp a using 2; ext y; simp)).trans measure_univ⟩
open Set in
lemma ℃ (j:X→ Y) (b:MeasurableEmbedding j) (μ:ϱ Y) (a:∀ᵐ y ∂ μ,y∈range j):(μ.comap j).map j=μ:=by
  rw [b.map_comap]
  exact Measure.restrict_eq_self_of_ae_mem a
variable [Ι X] [Ι Y] [Ζ X] [Ζ Y]
open Set in
lemma 𝒽 (j:X→ Y) (a:Topology.IsOpenEmbedding j) [Μ Y] (α:ℕ→ ς Y) (β:ς Y)
    (ž:ϖ α ϵ (𝓝 β)) (s:Set X) (b:IsClosed s) (hα:∀ n,(α n:ϱ Y) (j '' sᶜ)=0):
    ∀ᵐ x ∂(β:ϱ Y).comap j,x∈s:=by
  rw [ae_iff,a.measurableEmbedding.comap_apply]
  exact Ň ((ProbabilityMeasure.le_liminf_measure_open_of_tendsto ž (a.isOpenMap _ b.isOpen_compl)).trans (liminf_le_of_frequently_le' (Ĺ λ n↦ le_of_eq (hα n)).frequently)) zero_le
end
lemma ᾞ {A B X Y:Type} [ϑ A] [ϑ B] [ϑ X] [ϑ Y]
    (j:A→ X) (k:B→ Y) (d:ϕ j) (b:MeasurableEmbedding k) (f:A→ B) (g:X→ Y) (h:ϕ f) (e:ϕ g)
    (μ:ϱ A) (ν:ϱ B) (a:k∘f=g∘j) (c:(μ.map j).map g=ν.map k):μ.map f=ν:=by
  apply b.map_injective
  rw [Į b.measurable h,a,←Į e d]
  exact c
lemma Ⅎ {A B:Type} [ϑ A] [ϑ B] (j:A→ B) (a:MeasurableEmbedding j) (μ ν:ϱ A) (h:μ.map j ≪ ν.map j):μ≪ν:=λ s b↦ by
  have hμ:=h (by rw [a.map_apply,a.injective.preimage_image]; exact b); rwa [a.map_apply,a.injective.preimage_image] at hμ
open Set in
lemma Ή {A B:Type} [ϑ A] [ϑ B] (j:A→ B) (a:MeasurableEmbedding j) (μ:ϱ A):∀ᵐ x ∂ μ.map j,x∈range j:=
  (ı a.measurable.aemeasurable a.measurableSet_range).mpr (by simp)
abbrev ἧ:ℂ × ℂ→ Ψ × Ψ:=Prod.map ŧ ŧ
abbrev Ἤ:ο ℂ→ ο Ψ:=Prod.map ŧ (Prod.map ŧ ἧ)
abbrev ἱ:Υ ℂ→ Υ Ψ:=Prod.map Ἤ (Prod.map ἧ ἧ)
lemma ᾶ:Topology.IsOpenEmbedding ἧ:=OnePoint.isOpenEmbedding_coe.prodMap OnePoint.isOpenEmbedding_coe
lemma ℩:Topology.IsOpenEmbedding Ἤ:=OnePoint.isOpenEmbedding_coe.prodMap (OnePoint.isOpenEmbedding_coe.prodMap ᾶ)
lemma ῤ:Topology.IsOpenEmbedding ἱ:=℩.prodMap (ᾶ.prodMap ᾶ)
section
variable (G:Ξ V I)
local instance:ϑ Ψ:=borel Ψ
local instance:Ζ Ψ:=⟨rfl⟩
omit [υ I] in
lemma ᾚ (r:I × V):0≤ ἣ G.ź (λ e↦ ŭ (G.t e)) r:=Å (G.Ϧ _) (Ξ.ϲ _ _)
omit [υ I] in
lemma ℥ (r:I × V × V × V):0≤ Ἱ G.ź (λ e↦ ŭ (G.t e)) r:=Å (Å (Å (G.Ϧ _) (Ξ.ϲ _ _)) (Ξ.ϲ _ _)) (Ξ.ϲ _ _)
def ᾒ (c b:V→ Ψ) (Ű:0< G.Ϗ) (a:∀ e,(G.t e).Nonempty):ς (ο Ψ):=
  ℇ (ἣ G.ź (λ e↦ ŭ (G.t e))) (὇ G.s c b) (ᾚ G) (ῲ _ _ (G.ἵ Ű) (λ e↦ ϳ _ (a e)))
def K (c b:V→ Ψ) (Ű:0< G.Ϗ) (a:∀ e,(G.t e).Nonempty):ς (Υ Ψ):=
  ℇ (Ἱ G.ź (λ e↦ ŭ (G.t e))) (ή G.s c b) (℥ G) (ℾ _ _ (G.ἵ Ű) (λ e↦ ϳ _ (a e)))
lemma 𝒾 (b a:V→ Ψ) (Ű:0< G.Ϗ) (c:∀ e,(G.t e).Nonempty):(K G b a Ű c:ϱ (Υ Ψ)).map Prod.fst=(ᾒ G b a Ű c:ϱ (ο Ψ)):=by
  change (Ϟ _ _).map _=Ϟ _ _
  rw [῀ _ _ _ ĩ]
  unfold Ϟ Ἱ ἣ
  simp [đ,ή]
  refine ē rfl λ i _↦ ē rfl λ x _↦ ?_
  have d:=λ e↦ ϳ _ (c e)
  rw [show (∑ z,∑ t,ofReal (G.ź i*ŭ (G.t i) x*ŭ (G.t i) z*ŭ (G.t i) t)•Measure.dirac (὇ G.s b a (i,x)))=
    ∑ z,ofReal (G.ź i*ŭ (G.t i) x*ŭ (G.t i) z)•Measure.dirac (὇ G.s b a (i,x)) by
      refine ē rfl λ z _↦ ?_
      rw [←sum_smul,←ENNReal.ofReal_sum_of_nonneg (λ t _↦ Å (Å (Å (G.Ϧ i) (Ξ.ϲ _ _)) (Ξ.ϲ _ _)) (Ξ.ϲ _ _)),←ā,d,œ]]
  rw [←sum_smul,←ENNReal.ofReal_sum_of_nonneg (λ z _↦ Å (Å (G.Ϧ i) (Ξ.ϲ _ _)) (Ξ.ϲ _ _)),←ā,d,œ]
lemma ℄ (U:V→ Ψ) (Ű:0< G.Ϗ) (g:∀ e,(G.t e).Nonempty) (Ţ:2≤ card V) (M:ℝ) (d:0≤ M) (a:∀ x y,G.ϛ x y≤ M*΢ ĳ x y):
    Ϟ (ἣ G.ź (λ e↦ ŭ (G.t e))) (λ r↦(U (G.s r.1),U r.2))≤ ofReal (2*M)•(ἐ U).prod (ἐ U):=by
  have c:Ϟ (ἣ G.ź (λ e↦ ŭ (G.t e))) (λ r↦(U (G.s r.1),U r.2))=Ϟ (λ r:V × V↦ G.ϛ r.1 r.2) (λ r↦(U r.1,U r.2)):=by
    let:à (Ϟ (ἣ G.ź (λ e↦ ŭ (G.t e))) (λ r↦(U (G.s r.1),U r.2))):=ᾯ _ _ (ᾚ G) (ῲ _ _ (G.ἵ Ű) (λ e↦ ϳ _ (g e)))
    let:à (Ϟ (λ r:V × V↦ G.ϛ r.1 r.2) (λ r↦(U r.1,U r.2))):=ᾯ _ _ (λ r↦ G.ῷ _ _) (by simpa [đ] using G.᾽ Ű)
    refine ext_of_forall_integral_eq_of_IsFiniteMeasure λ f↦ ?_
    rw [ᾑ _ _ (ᾚ G),ᾑ _ _ (λ r↦ G.ῷ _ _)]
    simp only [ἣ,đ,ő,←ā]
    rw [←G.῁ (λ x y↦ f (U x,U y))]
    simp only [ā,←ő,G.℔]
    exact ą
  rw [c,ἐ,show (Ϟ (λ _↦(ń V)⁻¹) U).prod (Ϟ (λ _↦(ń V)⁻¹) U)=Ϟ (λ r:V × V↦(ń V)⁻¹*(ń V)⁻¹) (λ r↦(U r.1,U r.2)) by
      simp [Ϟ,←Measure.sum_fintype,Measure.prod_sum,Measure.prod_smul_left,Measure.prod_smul_right,Measure.dirac_prod_dirac,smul_smul,ú (by positivity:0≤(ń V)⁻¹)],
    show ofReal (2*M)•Ϟ (λ r:V × V↦(ń V)⁻¹*(ń V)⁻¹) (λ r↦(U r.1,U r.2))=Ϟ (λ r:V × V↦(2*M)*((ń V)⁻¹*(ń V)⁻¹)) (λ r↦(U r.1,U r.2)) by
      simp [Ϟ,ú (by positivity:0≤ 2*M),smul_sum,smul_smul]]
  refine Measure.le_iff.mpr λ s _↦ ?_
  simp only [Ϟ,Measure.finsetSum_apply,Measure.smul_apply,ś]
  refine Ē λ r _↦ ?_
  gcongr
  have h:(2:ℝ)≤ card V:=by exact_mod_cast Ţ
  have b:΢ ĳ r.1 r.2≤ 2*(ń V)⁻¹*(ń V)⁻¹:=by
    simp only [΢,mem_univ,true_and,Č]; split_ifs
    · field_simp; exact (Ï (by linarith:0<ń V-1)).mpr (by nlinarith)
    · positivity
  calc G.ϛ r.1 r.2≤ M*΢ ĳ r.1 r.2:=a _ _
    _≤ M*(2*(ń V)⁻¹*(ń V)⁻¹):=Ã b d
    _=_:=by ring
lemma 𝒩 (b f:V→ Ψ) (Ű:0< G.Ϗ) (c:∀ e,(G.t e).Nonempty) (Ţ:2≤ card V) (M:ℝ) (d:0≤ M) (a:∀ x y,G.ϛ x y≤ M*΢ ĳ x y):
    (ᾒ G b f Ű c:ϱ (ο Ψ)).map (λ q↦(q.1,q.2.2.1))≤ ofReal (2*M)•(ἐ b).prod (ἐ b):=by
  change (Ϟ _ _).map _≤ _; rw [῀ _ _ (λ q:ο Ψ↦(q.1,q.2.2.1)) (by fun_prop)]; exact ℄ G b Ű c Ţ M d a
lemma 𝒭 (f b:V→ Ψ) (Ű:0< G.Ϗ) (c:∀ e,(G.t e).Nonempty) (Ţ:2≤ card V) (M:ℝ) (d:0≤ M) (a:∀ x y,G.ϛ x y≤ M*΢ ĳ x y):
    (ᾒ G f b Ű c:ϱ (ο Ψ)).map (λ q↦(q.2.1,q.2.2.2))≤ ofReal (2*M)•(ἐ b).prod (ἐ b):=by
  change (Ϟ _ _).map _≤ _; rw [῀ _ _ (λ q:ο Ψ↦(q.2.1,q.2.2.2)) (by fun_prop)]; exact ℄ G b Ű c Ţ M d a
end
def Ἐ (ω:Ϲ) (r:ℝ):ℤ:=⌊(-r-ω.1.1)/log 2⌋
def ἆ (ω:Ϲ) (r:ℝ) (z:ℂ):ℤ × ℤ:=(ϒ ((2:ℝ)^Ἐ ω r) (ϯ (Ἐ ω r) ω.2.1) (Ŵ ω.1.1 ω.1.2 z).1,ϒ ((2:ℝ)^Ἐ ω r) (ϯ (Ἐ ω r) ω.2.2) (Ŵ ω.1.1 ω.1.2 z).2)
def ἟ (ω:Ϲ) (r m:ℝ):ℝ:=exp (m+ω.1.1)*(2:ℝ)^Ἐ ω r
lemma ῭ (ω:Ϲ) (r m:ℝ):exp (m-r)/2< ἟ ω r m∧἟ ω r m≤ exp (m-r):=by
  have c:0< log 2:=æ (by norm_num)
  have hl':=(Ð c).mp (ô ((-r-ω.1.1)/log 2))
  have hu':=(Ñ c).mp (õ ((-r-ω.1.1)/log 2))
  have a:0< ἟ ω r m:=by unfold ἟; positivity
  have b:log (἟ ω r m)=m+ω.1.1+(Ἐ ω r:ℝ)*log 2:=by unfold ἟; rw [ç (â _) (by positivity),å,Real.log_zpow]
  change (Ἐ ω r:ℝ)*log 2≤ -r-ω.1.1 at hl'
  change -r-ω.1.1<((Ἐ ω r:ℝ)+1)*log 2 at hu'
  exact ⟨by rw [←Ü (by norm_num:(0:ℝ)< 2),←Þ,←Ü a,Real.exp_lt_exp,b]; linarith,
         by rw [←Ü a,Real.exp_le_exp,b]; linarith⟩
lemma ℸ {ω:Ϲ} {r m:ℝ} {z w:ℂ} (h:ἆ ω r z=ἆ ω r w):‖(exp m:ℂ)*z-(exp m:ℂ)*w‖< 2*἟ ω r m:=by
  have ţ:=ᾀ (by positivity:0<Â^Ἐ ω r) (Ś Prod.fst h)
  have Ū:=ᾀ (by positivity:0<Â^Ἐ ω r) (Ś Prod.snd h)
  have a:=mul_lt_mul_of_pos_left (show exp (-ω.1.1)*‖z-w‖< 2*(2:ℝ)^Ἐ ω r by linarith [(ὠ ω.1.1 ω.1.2 z w).1]) (ß (m+ω.1.1))
  rw [←Ŏ,norm_mul,Complex.norm_real,É,abs_of_pos (ß _)]
  unfold ἟; rw [←ő,show exp (m+ω.1.1)*exp (-ω.1.1)=exp m by rw [←Ý]; congr 1; ring] at a; nlinarith
section
variable (Z:P→ K) (hZ:ψ Z) (v:ℓ K)
omit [Β K] in
include hZ in
lemma ℻:∀ᵐ ω ∂ Ź,∀ r x y,(Ų Z v ω).ύ r x y↔ἆ ω r ((ũ v) (Z x))=ἆ ω r ((ũ v) (Z y)):=by
  have e (z w:ℂ):∀ᵐ ω ∂ Ź,(∃ m,ϊ m ω.2 (Ŵ ω.1.1 ω.1.2 z) (Ŵ ω.1.1 ω.1.2 w))∧(∀ m,ϊ m ω.2 (Ŵ ω.1.1 ω.1.2 z) (Ŵ ω.1.1 ω.1.2 w)→ ϊ (m+1) ω.2 (Ŵ ω.1.1 ω.1.2 z) (Ŵ ω.1.1 ω.1.2 w)):=by
    have c (m:ℤ):Ρ {ω:Ϲ | ϊ m ω.2 (Ŵ ω.1.1 ω.1.2 z) (Ŵ ω.1.1 ω.1.2 w)}:=ὸ Ī ((ᾰ z).comp ĩ) ((ᾰ w).comp ĩ) m
    have f:Ρ {ω:Ϲ | (∃ m,ϊ m ω.2 (Ŵ ω.1.1 ω.1.2 z) (Ŵ ω.1.1 ω.1.2 w))∧(∀ m,ϊ m ω.2 (Ŵ ω.1.1 ω.1.2 z) (Ŵ ω.1.1 ω.1.2 w)→ ϊ (m+1) ω.2 (Ŵ ω.1.1 ω.1.2 z) (Ŵ ω.1.1 ω.1.2 w))}:=by
      simp [ofPred_and,ofPred_exists,ofPred_forall]
      refine (MeasurableSet.iUnion c).inter (ĭ λ m↦ ?_)
      convert (c m).compl.union (c (m+1)) using 1
      ext ω
      exact imp_iff_not_or
    refine (İ f).mpr (Ĺ λ p↦ ?_)
    filter_upwards [ᾐ (Ŵ p.1 p.2 z) (Ŵ p.1 p.2 w),eventually_countable_forall.mpr (λ m↦ ᾫ m (Ŵ p.1 p.2 z) (Ŵ p.1 p.2 w))] with ω d Ţ
    obtain ⟨n,d⟩:=d
    exact ⟨⟨(n:ℤ),d⟩,Ţ⟩
  have b:∀ᵐ ω ∂ Ź,∀ x y,(∃ m,ϊ m ω.2 (Ŵ ω.1.1 ω.1.2 ((ũ v) (Z x))) (Ŵ ω.1.1 ω.1.2 ((ũ v) (Z y))))∧(∀ m,ϊ m ω.2 (Ŵ ω.1.1 ω.1.2 ((ũ v) (Z x))) (Ŵ ω.1.1 ω.1.2 ((ũ v) (Z y)))→ ϊ (m+1) ω.2 (Ŵ ω.1.1 ω.1.2 ((ũ v) (Z x))) (Ŵ ω.1.1 ω.1.2 ((ũ v) (Z y)))):=by
    simp only [Filter.eventually_all]
    exact λ x y↦ e _ _
  filter_upwards [Ᾱ Z hZ v,b] with ω hg b
  intro r x y
  by_cases a:x=y
  · subst y
    simp [Γ.ύ]
  · rw [Γ.ύ,or_iff_right a]
    change (r≤ if ὅ Z v ω∧x≠y then ἃ ω ((ũ v) (Z x)) ((ũ v) (Z y)) else 0)↔_
    rw [ŋ ⟨hg,a⟩]
    symm
    rw [show ἆ ω r ((ũ v) (Z x))=ἆ ω r ((ũ v) (Z y))↔ϊ (Ἐ ω r) ω.2 (Ŵ ω.1.1 ω.1.2 ((ũ v) (Z x))) (Ŵ ω.1.1 ω.1.2 ((ũ v) (Z y))) by simp [ἆ,Prod.mk.injEq,ϊ],
      ᾴ (ἴ _ _ (Ἀ Z hZ v a)) (b x y).1 (b x y).2]
    unfold Ἐ ἃ Ϛ
    rw [Int.le_floor,Ð (æ (by norm_num:(1:ℝ)< 2))]; constructor <;> intro h <;> linarith
end
omit [υ P] [χ P] in
lemma ⅊ (A:σ P) (u:P→ ℂ) (ω:Ϲ) (r m:ℝ) (b:ℂ) (R L:ℝ) (M:ℕ) (F:0≤ R) (E:0< L) (c:L≤ ἟ ω r m)
    (D:2*R/L+1≤ M) (v:∀ x∈A,‖(exp m:ℂ)*u x+b‖≤ R):(A.image (λ x↦ ἆ ω r (u x))).card≤(2*M+1)^2:=by
  classical
  rcases A.eq_empty_or_nonempty with h | ⟨x₀,hx₀⟩
  · simp [h]
  let a:=ἆ ω r (u x₀)
  have e {l:ℝ} (o:0< l) (s x y:ℝ):|(ϒ l s x:ℝ)-(ϒ l s y:ℝ)|< |x-y|/l+1:=by
    have:=ô ((x-s)/l)
    have:=õ ((y-s)/l)
    have:=õ ((x-s)/l)
    have:=ô ((y-s)/l)
    have:(x-s)/l-(y-s)/l=(x-y)/l:=by ring
    have:=Ö (í (x-y)) o.le
    have k:=Ö (neg_abs_le (x-y)) o.le
    rw [neg_div] at k
    unfold ϒ; exact abs_lt.mpr ⟨by linarith,by linarith⟩
  have f z w:exp (-ω.1.1)*‖z-w‖/Â^Ἐ ω r=‖(exp m:ℂ)*z-(exp m:ℂ)*w‖/἟ ω r m:=by
    rw [←Ŏ,norm_mul,Complex.norm_real,É,abs_of_pos (ß _)]
    unfold ἟
    have g:exp (-ω.1.1)*exp (m+ω.1.1)=exp m:=by rw [←Ý]; congr 1; ring
    field_simp
    linear_combination ‖z-w‖*g
  have C (x:P) (i:x∈A):|((ἆ ω r (u x)).1:ℝ)-(a.1:ℝ)|≤ M∧|((ἆ ω r (u x)).2:ℝ)-(a.2:ℝ)|≤ M:=by
    have t:‖(exp m:ℂ)*u x-(exp m:ℂ)*u x₀‖≤ 2*R:=by
      rw [show (exp m:ℂ)*u x-(exp m:ℂ)*u x₀=((exp m:ℂ)*u x+b)-((exp m:ℂ)*u x₀+b) by ring]
      exact (norm_sub_le _ _).trans (by linarith [v x i,v x₀ hx₀])
    have j:‖(exp m:ℂ)*u x-(exp m:ℂ)*u x₀‖/἟ ω r m+1≤ M:=(Ø (div_le_div₀ (by linarith) t E c) ň).trans D
    have d:0<Â^Ἐ ω r:=by positivity
    have ţ:|(Ŵ ω.1.1 ω.1.2 (u x)).1-(Ŵ ω.1.1 ω.1.2 (u x₀)).1|≤ exp (-ω.1.1)*‖u x-u x₀‖:=by
      simpa [←ᾘ ω.1.1 ω.1.2 (u x-u x₀),ᾂ,Ŵ,sub_re] using Complex.abs_re_le_norm (Ἄ ω.1.1 ω.1.2 (u x)-Ἄ ω.1.1 ω.1.2 (u x₀))
    have Ū:|(Ŵ ω.1.1 ω.1.2 (u x)).2-(Ŵ ω.1.1 ω.1.2 (u x₀)).2|≤ exp (-ω.1.1)*‖u x-u x₀‖:=by
      simpa [←ᾘ ω.1.1 ω.1.2 (u x-u x₀),ᾂ,Ŵ,sub_im] using Complex.abs_im_le_norm (Ἄ ω.1.1 ω.1.2 (u x)-Ἄ ω.1.1 ω.1.2 (u x₀))
    exact ⟨((e d _ _ _).trans_le (Ø ((Ö ţ d.le).trans_eq (f _ _)) ň)).le.trans j,
           ((e d _ _ _).trans_le (Ø ((Ö Ū d.le).trans_eq (f _ _)) ň)).le.trans j⟩
  have B:A.image (λ x↦ ἆ ω r (u x))⊆(Icc (a.1-(M:ℤ)) (a.1+(M:ℤ))) ×ˢ (Icc (a.2-(M:ℤ)) (a.2+(M:ℤ))):=by
    intro p d; obtain ⟨x,i,rfl⟩:=mem_image.mp d; have q:=C x i
    rcases abs_le.mp q.1 with ⟨ha,j⟩; rcases abs_le.mp q.2 with ⟨ų,t⟩
    simp only [mem_product,mem_Icc]
    exact ⟨⟨by exact_mod_cast (show (a.1:ℝ)-(M:ℝ)≤((ἆ ω r (u x)).1:ℝ) by linarith),by exact_mod_cast (show ((ἆ ω r (u x)).1:ℝ)≤(a.1:ℝ)+(M:ℝ) by linarith)⟩,
           ⟨by exact_mod_cast (show (a.2:ℝ)-(M:ℝ)≤((ἆ ω r (u x)).2:ℝ) by linarith),by exact_mod_cast (show ((ἆ ω r (u x)).2:ℝ)≤(a.2:ℝ)+(M:ℝ) by linarith)⟩⟩
  refine (Ċ B).trans_eq ?_
  rw [card_product,Int.card_Icc,Int.card_Icc]
  have g (z:ℤ):(z+(M:ℤ)+1-(z-(M:ℤ))).toNat=2*M+1:=by omega
  rw [g,g,pow_two]
lemma 𝒦 (d:Γ P) (r:ℝ) (p a f:P→ ℝ) (w:∀ x,0≤ p x) (z:∀ x,0≤ a x) (j:∑ x,p x=1) (l:∑ x,a x=1)
    (A:σ (σ P)) (B:A⊆d.Χ r) (v:ŕ P) (η H:ℝ) (y:∀ x,|f x-v (d.ŵ r x)|≤ η) (u:∀ C∈d.Χ r,|v C|≤ if C∈A then H else 0):
    |(∑ x,p x*f x)-(∑ x,a x*f x)|≤ 2*η+H*(∑ C∈A,|(∑ x∈C,p x)-(∑ x∈C,a x)|):=by
  have c (q:P→ ℝ):(∑ x,q x*v (d.ŵ r x))=∑ C∈d.Χ r,v C*(∑ x∈C,q x):=by
    have o (g:P→ ℝ):(∑ C∈d.Χ r,∑ x∈C,g x)=∑ x,g x:=calc
      _=∑ C∈d.Χ r,∑ x,if x∈C then g x else 0:=by simp
      _=∑ x,∑ C∈d.Χ r,if x∈C then g x else 0:=ą
      _=_:=ē rfl λ x _↦ by rw [sum_eq_single (d.ŵ r x)]; simp [d.ᾔ]; exact λ C b k↦ Ō (λ h↦ k (d.Ἠ b h)); simp
    rw [←o (λ x↦ q x*v (d.ŵ r x))]
    exact ē rfl λ C b↦ by rw [ā]; exact ē rfl λ x h↦ by rw [←d.Ἠ b h]; ring
  have e (q:P→ ℝ) (s:∀ x,0≤ q x) (i:∑ x,q x=1):|(∑ x,q x*f x)-(∑ x,q x*v (d.ŵ r x))|≤ η:=by
    rw [←sum_sub_distrib]
    calc
      _≤ ∑ x,|q x*f x-q x*v (d.ŵ r x)|:=Ć _ _
      _=∑ x,q x*|f x-v (d.ŵ r x)|:=by simp_rw [←Ŏ,Ó,Ô (s _)]
      _≤ ∑ x,q x*η:=Ē λ x _↦ Ã (y x) (s x)
      _=η:=by rw [←Ă,i,Œ]
  have D:|(∑ x,p x*v (d.ŵ r x))-(∑ x,a x*v (d.ŵ r x))|≤ H*(∑ C∈A,|(∑ x∈C,p x)-(∑ x∈C,a x)|):=by
    rw [c p,c a,←sum_sub_distrib]
    calc
      _≤ ∑ C∈d.Χ r,|v C*(∑ x∈C,p x)-v C*(∑ x∈C,a x)|:=Ć _ _
      _≤ ∑ C∈d.Χ r,if C∈A then H*|(∑ x∈C,p x)-(∑ x∈C,a x)| else 0:=Ē λ C b↦ by rw [←Ŏ,Ó]; simpa [ite_mul,Ő] using Ä (u C b) (È _)
      _=_:=by rw [ė,inter_eq_right.mpr B,ā]
  have ţ:=e p w j
  have Ū:=e a z l
  have t:=abs_add_three ((∑ x,p x*f x)-(∑ x,p x*v (d.ŵ r x))) ((∑ x,p x*v (d.ŵ r x))-(∑ x,a x*v (d.ŵ r x))) ((∑ x,a x*v (d.ŵ r x))-(∑ x,a x*f x))
  rw [Ò (∑ x,a x*v (d.ŵ r x))] at t
  convert t.trans (by linarith:_≤ 2*η+H*(∑ C∈A,|(∑ x∈C,p x)-(∑ x∈C,a x)|)) using 1; congr 1; simp only [sub_add_sub_cancel]
def Ὄ (w:I→ ℝ) (B:I→ σ P) (C:σ P):ℝ:=∑ i,w i*|Ŭ (B i) C-Ŭ ĳ C|
lemma 𝒰 (w:I→ ℝ) (B:I→ σ P) (M T δ:ℝ) (b:∀ i,0≤ w i) (d:∑ i,w i≤ 1) (l:0≤ M) (k:0≤ T) (hδ:0< δ)
    (a:∀ x,(∑ i,w i*ŭ (B i) x)≤ M*ŭ ĳ x) (C:σ P):Ὄ w B C≤ ϋ w B T C/δ+δ+(M+1)*T/card P:=by
  by_cases e:T<(#C:ℝ)
  · have f (t:ℝ):|t|≤ t^2/δ+δ:=by
      have c:|t| *δ≤ t^2+δ*δ:=by nlinarith [ë (|t| -δ),sq_abs t]
      calc |t|=(|t| *δ)/δ:=by field_simp
        _≤(t^2+δ*δ)/δ:=Ö c hδ.le
        _=_:=by field_simp
    have c:Ὄ w B C≤ ϋ w B T C/δ+δ:=by
      rw [ϋ,ŋ e]
      calc
        _≤ ∑ i,w i*((Ŭ (B i) C-Ŭ ĳ C)^2/δ+δ):=Ē λ i _↦ Ã (f _) (b i)
        _=(∑ i,w i*(Ŭ (B i) C-Ŭ ĳ C)^2)/δ+(∑ i,w i)*δ:=by simp [ō,←mul_div_assoc,ÿ,←ă,←Ă]
        _≤ _:=by nlinarith [Ä d hδ.le]
    exact c.trans (Ê (by positivity))
  · have j:Ὄ w B C≤(M+1)*Ŭ ĳ C:=calc
      _≤ ∑ i,w i*(Ŭ (B i) C+Ŭ ĳ C):=Ē λ i _↦ Ã (abs_sub_le_iff.mpr ⟨by linarith [ἑ (ĳ:σ P) C],by linarith [ἑ (B i) C]⟩) (b i)
      _=(∑ i,w i*Ŭ (B i) C)+(∑ i,w i)*Ŭ ĳ C:=by simp [ō,ÿ,Ă]
      _≤(M+1)*Ŭ ĳ C:=by nlinarith [Έ w B C M a,Ä d (ἑ (ĳ:σ P) C)]
    have ų:Ŭ (ĳ:σ P) C≤ T/card P:=by simp [Ŭ]; exact Ö (Î e) (by positivity)
    have g:=Ã ų (show 0≤ M+1 by linarith)
    rw [←mul_div_assoc] at g
    linarith [Æ (Ἦ w B T b C) hδ.le]
namespace Γ
variable (d:Γ P)
def Ὀ (C:σ P):σ P:=if card P< 2*#C then Cᶜ else C
lemma ⅍ (r:ℝ) (f:ŕ P):(∑ C∈d.Χ r,f (Ὀ C))=d.ἀ f r:=by
  classical
  simp only [ἀ,Ὣ,Multiset.map_add,Multiset.sum_add,Multiset.map_map,Ņ,Ὀ]
  simp_rw [apply_ite f]
  rw [sum_ite]
  exact add_comm _ _
end Γ
lemma 𝒺 (w:I→ ℝ) (B:I→ σ P) (b:∀ i,(B i).Nonempty) (Ţ:0< card P) (C:σ P):Ὄ w B (Γ.Ὀ C)=Ὄ w B C:=by
  have a (A:σ P) (c:A.Nonempty):Ŭ A Cᶜ=1-Ŭ A C:=by rw [←Ἣ,←Ἣ,←ϳ A c]; linarith [sum_compl_add_sum C (ŭ A)]
  unfold Γ.Ὀ; split_ifs
  · exact ē rfl λ i _↦ by rw [a (B i) (b i),a ĳ (Đ (ď Ţ)),sub_sub_sub_cancel_left,Ò]
  · rfl
open Set
def ἷ (w:I→ ℝ) (B:I→ σ P) (f:P→ ℝ):ℝ:=∑ i,w i*|(∑ x,ŭ (B i) x*f x)-(∑ x,ŭ ĳ x*f x)|
section
variable {𝓋 Ὥ 𝓌:ℕ→ Type} [∀ n,υ (𝓋 n)] [∀ n,χ (𝓋 n)] [∀ n,υ (Ὥ n)] [∀ n,Field (𝓌 n)] [∀ n,Β (𝓌 n)]
omit [∀ (n:ℕ),Β (𝓌 n)] in
set_option maxHeartbeats 400000 in
lemma ῗ (Š š:∀ n,𝓋 n→ 𝓌 n) (ţ:∀ n,ψ (Š n)) (Ū:∀ n,ψ (š n))
    (v:∀ n,ℓ (𝓌 n)) (m:ℕ→ ℝ) (b:ℕ→ ℂ) (w:∀ n,Ὥ n→ ℝ) (B:∀ n,Ὥ n→ σ (𝓋 n)) (T:ℕ→ ℝ) (M:ℝ)
    (Ţ:∀ n,2≤ card (𝓋 n)) (hT:∀ n,1≤ T n) (hM:0≤ M) (hw:∀ n i,0≤ w n i) (hW:∀ n,∑ i,w n i≤1)
    (hB:∀ n i,2≤#(B n i)) (hdom:∀ n x,(∑ i,w n i*ŭ (B n i) x)≤ M*ŭ ĳ x)
    (hvar:ϖ (λ n↦ ϡ (Š n) (š n) (ϓ (ϋ (w n) (B n) (T n))) (v n)) ϵ (𝓝 0))
    (o:ϖ (λ n↦ T n/card (𝓋 n)) ϵ (𝓝 0)) (f:C(Ψ,ℝ)):
    ϖ (λ n↦ ἷ (w n) (B n) (λ x↦ f (((exp (m n):ℂ)*(v n).embedding (Š n x)+b n):Ψ))) ϵ (𝓝 0):=by
  let U n x:=(exp (m n):ℂ)*(v n).embedding (Š n x)+b n
  let g:C₀(ℂ,ℝ):=⟨⟨λ z↦ f (z:Ψ)-f Ĳ,(f.continuous.comp OnePoint.continuous_coe).sub continuous_const⟩,
    by simpa using ((f.continuous.tendsto Ĳ).comp (OnePoint.tendsto_coe_infty.mono_left cocompact_le_coclosedCompact)).sub_const (f Ĳ)⟩
  suffices ž:ϖ (λ n↦ ἷ (w n) (B n) (λ x↦ g (U n x))) ϵ (𝓝 0) by
    convert ž using 1
    ext n
    symm
    have y (S:σ (𝓋 n)) (hS:S.Nonempty):(∑ x,ŭ S x*(f (U n x:Ψ)-f Ĳ))=(∑ x,ŭ S x*f (U n x:Ψ))-f Ĳ:=by
      simp_rw [Ŏ]
      rw [Ā,←Ă,ϳ S hS,Œ]
    change ἷ (w n) (B n) (λ x↦ f (U n x:Ψ)-f Ĳ)=ἷ (w n) (B n) (λ x↦ f (U n x:Ψ))
    unfold ἷ
    have hh' i:(∑ x,ŭ (B n i) x*(f (U n x:Ψ)-f Ĳ))=(∑ x,ŭ (B n i) x*f (U n x:Ψ))-f Ĳ:=y _ (ĉ (by have:=hB n i; omega))
    simp_rw [hh',y ĳ (Đ (ď (by have:=Ţ n; omega)))]
    simp [sub_sub_sub_cancel_right]
  refine tendsto_order.mpr ⟨λ a ha↦ Ĺ λ n↦ ha.trans_le (Ą λ i _↦ Å (hw n i) (È _)),λ c ų↦ ?_⟩
  let η:=c/8
  let H:=2*‖f‖
  have hη:0<η:=by positivity
  have hH:0≤ H:=by positivity
  have hbound (z:ℂ):|g z|≤ H:=by change |f (z:Ψ)-f Ĳ|≤2*‖f‖; simpa [É,two_mul] using (norm_sub_le (f (z:Ψ)) (f Ĳ)).trans (Ø (f.norm_coe_le_norm _) (f.norm_coe_le_norm _))
  obtain ⟨K0,hK0,hsub⟩:=mem_cocompact.mp (Metric.tendsto_nhds.mp (zero_at_infty g) η hη)
  obtain ⟨R0,hR0⟩:=hK0.isBounded.subset_closedBall (0:ℂ)
  let R:=max R0 0
  have hout (z:ℂ) (hz:R<‖z‖):|g z|≤η:=by
    have hzK:z∉K0:=λ h↦(not_le_of_gt ((le_max_left _ _).trans_lt hz)) (by simpa [dist_zero_right] using Metric.mem_closedBall.mp (hR0 h))
    simpa [dist_eq,Ř] using (show dist (g z) 0<η from hsub hzK).le
  obtain ⟨ε0,hε0,p⟩:=Metric.uniformContinuous_iff.mp (ZeroAtInftyContinuousMap.uniformContinuous g) η hη
  let ε:=ε0/2; have hε:0<ε:=by positivity
  have O (z z':ℂ) (hzw:‖z-z'‖<2*ε):|g z-g z'|≤η:=by simpa [dist_eq] using (p (show dist z z'<ε0 by rw [dist_eq_norm]; dsimp [ε] at hzw; linarith)).le
  obtain ⟨N,hN⟩:=exists_nat_ge (2*R/(ε/(2*exp 1))+1)
  let j:ℝ:=((2*N+1)^2:ℕ)
  let δ:=c/(4*(H*j+1))
  have hNN:0≤ j:=by dsimp [j]; positivity
  have hδ:0<δ:=by positivity
  have hlt:2*η+H*(0/δ+j*(δ+(M+1)*0))< c:=by
    have h1:(H*j+1)*δ=c/4:=by
      dsimp [δ]; have:0< H*j+1:=by linarith [Å hH hNN]
      field_simp
    have h2:2*η+H*(0/δ+j*(δ+(M+1)*0))=c/4+H*j*δ:=by dsimp [η]; ring
    nlinarith [show 0≤ H*j*δ by positivity]
  refine ((tendsto_const_nhds.add ((hvar.div_const δ).add ((tendsto_const_nhds.add (o.const_mul (M+1))).const_mul j) |>.const_mul H)).eventually (ļ hlt)).mono λ n hnlt↦ lt_of_le_of_lt ?_ hnlt
  classical
  let q:=ϋ (w n) (B n) (T n)
  let a:=2*η+H*(j*(δ+(M+1)*(T n/card (𝓋 n))))
  let D:=ἷ (w n) (B n) (λ x↦ g (U n x))
  have F:0< card (𝓋 n):=by have:=Ţ n; omega
  have Z i:(B n i).Nonempty:=ĉ (by have:=hB n i; omega)
  have hq C:0≤ q C:=Ἦ (w n) (B n) (T n) (hw n) C
  have hi:=Ἳ (Š n) (š n) (ţ n) (Ū n) (Ţ n) q (v n)
  have hae:∀ᵐ ω ∂ Ź,D≤ a+(H/δ)*ϓ q (Ų (Š n) (v n) ω) (Ų (š n) (v n) ω):=by
    filter_upwards [℻ (Š n) (ţ n) (v n)] with ω hω
    let d:=Ų (Š n) (v n) ω
    let u x:=(v n).embedding (Š n x)
    have G:=d.ᾦ (Ţ n) q (ῠ (w n) (B n) (T n) (hT n) (hB n))
    have hsum r:0≤ d.ἀ q r:=by rw [d.ᾄ]; exact Ą λ C _↦ Å (d.ᾗ r C) (hq C)
    let t0:=m n-log ε
    have hI (k:ℝ):IntegrableOn (λ _:ℝ↦ k) (Set.Icc t0 (t0+1)):=integrableOn_const isCompact_Icc.measure_lt_top.ne
    have X:D≤ a+(H/δ)*∫ r,d.ἀ q r:=by
      have y:=setIntegral_mono_on (hI D) ((hI a).add (G.integrableOn.const_mul (H/δ))) Ŝ λ r hr↦ ?_
      · simp only [Ń] at y
        rw [Ĝ (hI a) (G.integrableOn.const_mul (H/δ)),Ě] at y
        simp at y
        exact y.trans (Ø ň (Ã (setIntegral_le_integral G (ae_of_all _ hsum)) (by positivity)))
      · have hs1:ε/(2*exp 1)≤ ἟ ω r (m n):=(show exp (log ε-1)/2=ε/(2*exp 1) by rw [Þ,Ü hε]; ring) ▸
            (Ö (Û (by dsimp [t0] at hr; linarith [hr.2])) (by norm_num)).trans (῭ ω r (m n)).1.le
        have hs2:἟ ω r (m n)≤ε:=(῭ ω r (m n)).2.trans (by rw [←Ü hε]; exact Û (by dsimp [t0] at hr; linarith [hr.1]))
        let:Ε (𝓋 n):=ď F
        let DD:σ (𝓋 n):=univ.filter (λ x↦‖U n x‖≤ R)
        let A:=DD.image (d.ŵ r)
        let e (C:σ (𝓋 n)):𝓋 n:=if h:C∈A then (mem_image.mp h).choose else Classical.arbitrary _
        have l C (hC:C∈A):e C∈DD∧d.ŵ r (e C)=C:=by grind
        have hAc:A⊆d.Χ r:=image_subset_image (filter_subset _ _)
        have Q:#A≤(2*N+1)^2:=(card_le_card_of_injOn (λ C↦ ἆ ω r (u (e C))) (t:=DD.image (λ x↦ ἆ ω r (u x)))
            (λ C hC↦ mem_image.mpr ⟨e C,(l C hC).1,rfl⟩)
            (λ C hC E hE he↦ by rw [←(l C hC).2,←(l E hE).2]; exact d.ᾋ ((hω r _ _).mpr he))).trans
            (⅊ DD u ω r (m n) (b n) R (ε/(2*exp 1)) N (le_max_right _ _) (by positivity) hs1 hN (λ x hx↦(mem_filter.mp hx).2))
        let vv C:=if C∈A then g (U n (e C)) else 0
        have hfg x:|g (U n x)-vv (d.ŵ r x)|≤η:=by
          by_cases hx:d.ŵ r x∈A
          · simp only [vv,ŋ hx]
            apply O
            have s:=d.ὂ r (e (d.ŵ r x))
            rw [(l _ hx).2] at s
            have hd:=ℸ (m:=m n) ((hω r _ _).mp ((d.ϫ r _ _).mp s))
            rw [show U n x-U n (e (d.ŵ r x))=(exp (m n):ℂ)*u x-(exp (m n):ℂ)*u (e (d.ŵ r x)) by dsimp [U,u]; ring]
            exact hd.trans_le (by linarith)
          · grind
        have hp (S:σ (𝓋 n)) x:0≤ŭ S x:=by unfold ŭ; split_ifs <;> positivity
        have J:∑ C∈A,Ὄ (w n) (B n) C≤ d.ἀ q r/δ+j*(δ+(M+1)*T n/card (𝓋 n)):=calc
          _=∑ C∈A,Ὄ (w n) (B n) (Γ.Ὀ C):=by simp_rw [𝒺 (w n) (B n) Z F]
          _≤∑ C∈A,(q (Γ.Ὀ C)/δ+(δ+(M+1)*T n/card (𝓋 n))):=
            Ē λ C _↦ by simpa [add_assoc] using 𝒰 (w n) (B n) M (T n) δ (hw n) (hW n) hM (by linarith [hT n]) hδ (hdom n) (Γ.Ὀ C)
          _=(∑ C∈A,q (Γ.Ὀ C))/δ+(#A:ℝ)*(δ+(M+1)*T n/card (𝓋 n)):=by simp [ÿ,ă]; ring
          _≤(∑ C∈d.Χ r,q (Γ.Ὀ C))/δ+j*(δ+(M+1)*T n/card (𝓋 n)):=
            Ø (Ö (Ĉ hAc λ C _ _↦ hq _) hδ.le)
              (Ä (by dsimp [j]; exact_mod_cast Q) (by have:=hT n; positivity))
          _=_:=by rw [d.⅍]
        have Y i:=𝒦 d r (ŭ (B n i)) (ŭ ĳ) (λ x↦ g (U n x)) (hp _) (hp _) (ϳ _ (Z i)) (ϳ _ (Đ (ď F))) A hAc vv η H hfg (λ C _↦ by grind)
        simp only [Ἣ] at Y
        have hiz:D≤2*η+H*(d.ἀ q r/δ+j*(δ+(M+1)*T n/card (𝓋 n))):=calc
          D≤∑ i,w n i*(2*η+H*∑ C∈A,|Ŭ (B n i) C-Ŭ ĳ C|):=Ē λ i _↦ Ã (Y i) (hw n i)
          _=(∑ i,w n i)*(2*η)+H*∑ C∈A,Ὄ (w n) (B n) C:=by simp [ō,ÿ,←Ă,Ὄ,ā]; rw [ą]; exact ē rfl λ C _↦ ē rfl λ i _↦ by ring
          _≤ _:=Ø (by simpa [Œ] using Ä (hW n) (by positivity)) (Ã J hH)
        exact hiz.trans_eq (by dsimp [a,Ń]; ring)
    rw [d.ὺ (Ţ n) q (ῠ (w n) (B n) (T n) (hT n) (hB n))] at X
    exact X.trans (Ø ň (Ã (Ê (Ą λ C _↦ Å ((Ų (š n) (v n) ω).Bf C) (hq C))) (by positivity)))
  have hh':=integral_mono_ae (Ģ D) ((Ģ a).add (hi.const_mul (H/δ))) hae
  simp at hh'
  rw [Ĝ (Ģ a) (hi.const_mul (H/δ)),Ě] at hh'
  simp at hh'
  change D≤ a+(H/δ)*ϡ (Š n) (š n) (ϓ q) (v n) at hh'; exact hh'.trans_eq (by dsimp [a,q]; ring)
end
section
local instance:ϑ Ψ:=borel Ψ
local instance:Ζ Ψ:=⟨rfl⟩
local instance:Ο (ο Ψ):=inferInstance
local instance:Ο ((Ψ × Ψ) × (Ψ × Ψ)):=inferInstance
local instance:Ο (Υ Ψ):=Prod.instMeasurableSingletonClass
lemma Ῑ {V:Type} [υ V] [χ V] (U:V→ Ψ) (f:Ψ→ ℝ):(∫ z,f z ∂ ἐ U)=∑ x,ŭ ĳ x*f (U x):=by
  rw [ἐ,ᾑ _ _ (λ _↦ inv_nonneg.mpr (Ł _))]
  simp [ŭ]
lemma ῜ {V I:Type} [υ V] [χ V] [υ I] (G:Ξ V I) (b a:V→ Ψ) (Ű:0< G.Ϗ) (c:∀ e,(G.t e).Nonempty) (f:ο Ψ→ ℝ):
    (∫ q,f q ∂(ᾒ G b a Ű c:ϱ (ο Ψ)))=∑ e,G.ź e*∑ y,ŭ (G.t e) y*f (὇ G.s b a (e,y)):=by
  change (∫ q,f q ∂ Ϟ _ _)=_
  rw [ᾑ _ _ (ᾚ G)]
  simp [ἣ,đ,ő,←ā]
set_option maxHeartbeats 400000 in
lemma 𝒞 (β₁ β₂:ς Ψ) [ť (β₁:ϱ Ψ)] [ť (β₂:ϱ Ψ)]
    (Q:ϱ (ο Ψ)) (R:ϱ (Υ Ψ)) [à Q] [à R]
    (he:R.map Prod.fst=Q) (x:R.map (λ r↦(r.1,(r.2.1.1,r.2.2.1)))=Q.prod ((β₁:ϱ Ψ).prod β₁))
    (w:R.map (λ r↦(r.1,(r.2.1.2,r.2.2.2)))=Q.prod ((β₂:ϱ Ψ).prod β₂))
    (C:Q.map (λ q↦(q.1,q.2.2))=(β₁:ϱ Ψ).prod (Q.map (λ q↦ q.2.2)))
    (E:Q.map (λ q↦(q.1,q.2.2.1))≪(β₁:ϱ Ψ).prod β₁)
    (D:Q.map (λ q↦(q.2.1,q.2.2.2))≪(β₂:ϱ Ψ).prod β₂)
    (X:∀ᵐ r ∂ R.comap ἱ,(r.2.1.1-r.1.1)*(r.2.1.2-r.1.2.1)=(r.1.2.2.1-r.1.1)*(r.1.2.2.2-r.1.2.1))
    (Y:∀ᵐ r ∂ R.comap ἱ,(r.2.2.1-r.1.1)*(r.2.2.2-r.1.2.1)=(r.1.2.2.1-r.1.1)*(r.1.2.2.2-r.1.2.1)):False:=by
  let μ:=ὒ β₁
  let ν:=ὒ β₂
  have hμ:μ.map ŧ=(β₁:ϱ Ψ):=Ὸ β₁ (measure_singleton _)
  have hν:ν.map ŧ=(β₂:ϱ Ψ):=Ὸ β₂ (measure_singleton _)
  let:à μ:=℞ β₁ (measure_singleton _)
  let:à ν:=℞ β₂ (measure_singleton _)
  let:ť μ:=℘ β₁
  let:ť ν:=℘ β₂
  let c:=℩.measurableEmbedding
  let b:=ᾶ.measurableEmbedding
  let v:=ῤ.measurableEmbedding
  have hac₁':Q.map (λ q↦(q.1,q.2.2.1))≪(μ.map ŧ).prod (μ.map ŧ):=by simpa [hμ] using E
  have hac₂':Q.map (λ q↦(q.2.1,q.2.2.2))≪(ν.map ŧ).prod (ν.map ŧ):=by simpa [hν] using D
  have e:∀ᵐ q ∂ Q,q∈range Ἤ:=by
    have kμ:=Ή ἧ b (μ.prod μ)
    have kν:=Ή ἧ b (ν.prod ν)
    rw [←į _ _ ἞.measurable ἞.measurable] at kμ kν
    have H:=(ı (by fun_prop) b.measurableSet_range).mp (hac₁'.ae_le kμ)
    have G:=(ı (by fun_prop) b.measurableSet_range).mp (hac₂'.ae_le kν)
    exact (H.and G).mono λ q h↦ by simp_all
  let a:=Q.comap Ἤ
  let:à a:=℅ _ c Q e
  have l:a.map Ἤ=Q:=℃ _ c Q e
  have d:∀ᵐ r ∂ R,r∈range ἱ:=by
    have T:=c.prodMap b
    have U (σ:ϱ ℂ) [à σ] (π:Υ Ψ→ ο Ψ × (Ψ × Ψ)) (hπ:ϕ π)
        (h:R.map π=(a.map Ἤ).prod ((σ.map ŧ).prod (σ.map ŧ))):∀ᵐ r ∂ R,π r∈range (Prod.map Ἤ ἧ):=by
      have k:=Ή _ T (a.prod (σ.prod σ))
      rw [←į _ _ c.measurable b.measurable,←į _ _ ἞.measurable ἞.measurable,←h] at k
      exact (ı hπ.aemeasurable T.measurableSet_range).mp k
    exact ((U μ (λ r↦(r.1,(r.2.1.1,r.2.2.1))) (by fun_prop) (by simpa [l,hμ] using x)).and
      (U ν (λ r↦(r.1,(r.2.1.2,r.2.2.2))) (by fun_prop) (by simpa [l,hν] using w))).mono λ r h↦ by simp_all
  let j:=R.comap ἱ
  let:à j:=℅ _ v R d
  have F:j.map ἱ=R:=℃ _ v R d
  have J:j.map Prod.fst=a:=ᾞ ἱ Ἤ v.measurable c Prod.fst Prod.fst ĩ ĩ j a rfl (by rw [F,l,he])
  have B:j.map (λ r↦(r.1,(r.2.1.1,r.2.2.1)))=a.prod (μ.prod μ):=
    ᾞ ἱ (Prod.map Ἤ ἧ) v.measurable (c.prodMap b) (λ r↦(r.1,(r.2.1.1,r.2.2.1))) (λ r↦(r.1,(r.2.1.1,r.2.2.1))) (by fun_prop) (by fun_prop) j (a.prod (μ.prod μ)) rfl
      (by rw [F,x,←į _ _ c.measurable b.measurable,←į _ _ ἞.measurable ἞.measurable,l,hμ])
  have z:j.map (λ r↦(r.1,(r.2.1.2,r.2.2.2)))=a.prod (ν.prod ν):=
    ᾞ ἱ (Prod.map Ἤ ἧ) v.measurable (c.prodMap b) (λ r↦(r.1,(r.2.1.2,r.2.2.2))) (λ r↦(r.1,(r.2.1.2,r.2.2.2))) (by fun_prop) (by fun_prop) j (a.prod (ν.prod ν)) rfl
      (by rw [F,w,←į _ _ c.measurable b.measurable,←į _ _ ἞.measurable ἞.measurable,l,hν])
  have i:(a.map (λ q↦ q.2.2)).map ἧ=Q.map (λ q↦ q.2.2):=by
    rw [Į b.measurable (by fun_prop)]; change a.map ((λ q:ο Ψ↦ q.2.2)∘Ἤ)=_
    rw [←Į (by fun_prop) c.measurable,l]
  have s:a.map (λ q↦(q.1,q.2.2))=μ.prod (a.map (λ q↦ q.2.2)):=
    ᾞ Ἤ (Prod.map ŧ ἧ) c.measurable (἞.prodMap b) (λ q↦(q.1,q.2.2)) (λ q↦(q.1,q.2.2)) (by fun_prop) (by fun_prop) a (μ.prod (a.map (λ q↦ q.2.2))) rfl
      (by rw [l,C,←į _ _ ἞.measurable b.measurable,hμ,i])
  have y (f:ο ℂ→ ℂ × ℂ) (g:ο Ψ→ Ψ × Ψ) (hf:ϕ f) (Z:ϕ g) (N:ἧ∘f=g∘Ἤ) (σ:ϱ ℂ) [à σ] (h:Q.map g≪(σ.map ŧ).prod (σ.map ŧ)):a.map f≪σ.prod σ:=
    Ⅎ ἧ b _ _ (by rw [Į b.measurable hf,N,←Į Z c.measurable,l,←į _ _ ἞.measurable ἞.measurable]; exact h)
  have u:a.map (λ q↦(q.1,q.2.2.1))≪μ.prod μ:=y (λ q↦(q.1,q.2.2.1)) (λ q↦(q.1,q.2.2.1)) (by fun_prop) (by fun_prop) rfl μ hac₁'
  have t:a.map (λ q↦(q.2.1,q.2.2.2))≪ν.prod ν:=y (λ q↦(q.2.1,q.2.2.2)) (λ q↦(q.2.1,q.2.2.2)) (by fun_prop) (by fun_prop) rfl ν hac₂'
  have O:∀ᵐ q ∂ a,q.2.1≠q.2.2.2:=
    (ı (μ:=a) (f:=λ q↦(q.2.1,q.2.2.2)) (p:=λ p:ℂ × ℂ↦ p.1≠p.2) (by fun_prop)
      (Ĭ ĩ Ī).compl).mp (t.ae_le (ῼ ν))
  have o:∀ᵐ q ∂ a,q.2.2.1∈μ.support:=
    (ı (μ:=a) (f:=λ q↦(q.1,q.2.2.1)) (p:=λ p:ℂ × ℂ↦ p.2∈μ.support) (by fun_prop)
      (μ.isClosed_support.measurableSet.preimage Ī)).mp
      (u.ae_le (show ∀ᵐ p ∂ μ.prod μ,p.2∈μ.support by rw [İ (μ.isClosed_support.measurableSet.preimage Ī)]; exact Ĺ λ _↦ μ.support_mem_ae))
  exact ℺ μ ν a j J s B z o O X Y
lemma 𝓃 {𝓋 𝓍:ℕ→ Type} [∀ n,υ (𝓋 n)] [∀ n,χ (𝓋 n)] [∀ n,υ (𝓍 n)]
    (G:∀ n,Ξ (𝓋 n) (𝓍 n)) (i o:∀ n,𝓋 n→ ℂ) (x₁ x₂:∀ n,𝓋 n)
    (hu₁:∀ n,ψ (i n)) (hu₂:∀ n,ψ (o n))
    (Ű:∀ n,0<(G n).Ϗ) (Z:∀ n e,((G n).t e).Nonempty) (Ţ:∀ n,2≤ card (𝓋 n))
    (w:ϖ (λ n↦(card (𝓋 n):ℝ)) ϵ ϵ) (C:ℝ) (hC:0≤ C)
    (X:∀ n,ὔ (i n)≤ C) (U:∀ n,ὔ (o n)≤ C)
    (hx₁:∀ n,(∑ y,Ἆ (i n) (x₁ n) y)≤ C*(card (𝓋 n):ℝ))
    (hx₂:∀ n,(∑ y,Ἆ (o n) (x₂ n) y)≤ C*(card (𝓋 n):ℝ))
    (hd₁:∀ f:C(Ψ,ℝ),ϖ (λ n↦ ἷ (G n).ź (G n).t (λ x↦ f ((i n x-i n (x₁ n)):Ψ))) ϵ (𝓝 0))
    (hd₂:∀ f:C(Ψ,ℝ),ϖ (λ n↦ ἷ (G n).ź (G n).t (λ x↦ f ((o n x-o n (x₂ n)):Ψ))) ϵ (𝓝 0))
    (T:ℕ→ ℝ) (hT:∀ n,0< T n)
    (hdR:∀ f:C(Ψ,ℝ),ϖ (λ n↦ ἷ ((G n).϶ (T n)) ((G n).ϥ (T n)) (λ x↦ f ((i n x-i n (x₁ n)):Ψ))) ϵ (𝓝 0))
    (ho:ϖ (λ n↦(G n).Ἲ (T n)) ϵ (𝓝 0)) (M:ℝ) (hM:0≤ M)
    (H:∀ n x y,(G n).ϛ x y≤ M*΢ ĳ x y)
    (hrel:∀ n e y z,y∈(G n).t e→ z∈(G n).t e→(i n y-i n ((G n).s e))*(o n y-o n ((G n).s e))=(i n z-i n ((G n).s e))*(o n z-o n ((G n).s e))):False:=by
  let:Η Ψ:=inferInstance
  let:Η (ο Ψ):=inferInstance
  let:Η (Ψ × Ψ):=inferInstance
  let:Ν (ο Ψ):=inferInstance
  let:Ν (Υ Ψ):=inferInstance
  let:Η (Υ Ψ):=inferInstance
  let:Ι (ς Ψ):=inferInstance
  let:Ι (ς (ο Ψ)):=inferInstance
  let:Ι (ς (Υ Ψ)):=inferInstance
  let:Ν (ς Ψ):=inferInstance
  let:Ν (ς (ο Ψ)):=inferInstance
  let:Ν (ς (Υ Ψ)):=inferInstance
  let v n x:=i n x-i n (x₁ n)
  let u n x:=o n x-o n (x₂ n)
  let α₁ n:=ᾷ (λ x↦(v n x:Ψ)) (by have:=Ţ n;omega); let α₂ n:=ᾷ (λ x↦(u n x:Ψ)) (by have:=Ţ n;omega)
  let Qn n:=ᾒ (G n) (λ x↦(v n x:Ψ)) (λ x↦(u n x:Ψ)) (Ű n) (Z n)
  let Rn n:=K (G n) (λ x↦(v n x:Ψ)) (λ x↦(u n x:Ψ)) (Ű n) (Z n)
  obtain ⟨l,_,φ,hφ,hl⟩:=isCompact_univ.tendsto_subseq (λ n↦ mem_univ (α₁ n,α₂ n,Qn n,Rn n))
  have E:=continuous_fst.tendsto l |>.comp hl
  have R:=(continuous_fst.comp Ľ).tendsto l |>.comp hl
  have N:=(continuous_fst.comp (continuous_snd.comp Ľ)).tendsto l |>.comp hl
  have hr:=(continuous_snd.comp (continuous_snd.comp Ľ)).tendsto l |>.comp hl
  let G' n:=G (φ n)
  let b n x:=(v (φ n) x:Ψ)
  let d n x:=(u (φ n) x:Ψ)
  let B n:=Qn (φ n)
  let Q n:=Rn (φ n)
  let E' n:=ή (G' n).s (b n) (d n)
  let:ť (l.1:ϱ Ψ):=ℨ (λ n↦ i (φ n)) (λ n↦ x₁ (φ n)) (λ n↦ hu₁ (φ n)) (λ n↦ Ţ (φ n)) (w.comp hφ.tendsto_atTop) C hC (λ n↦ X (φ n)) (λ n↦ hx₁ (φ n)) l.1 E
  let:ť (l.2.1:ϱ Ψ):=ℨ (λ n↦ o (φ n)) (λ n↦ x₂ (φ n)) (λ n↦ hu₂ (φ n)) (λ n↦ Ţ (φ n)) (w.comp hφ.tendsto_atTop) C hC (λ n↦ U (φ n)) (λ n↦ hx₂ (φ n)) l.2.1 R
  have hTd:(l.2.2.2:ϱ (Υ Ψ)).map Prod.fst=(l.2.2.1:ϱ (ο Ψ)):=by
    have O:=ĸ Q l.2.2.2 hr continuous_fst
    have he n:(Q n).map continuous_fst.measurable.aemeasurable=B n:=ProbabilityMeasure.toMeasure_injective (𝒾 (G' n) (b n) (d n) (Ű (φ n)) (Z (φ n)))
    exact Ś ProbabilityMeasure.toMeasure (tendsto_nhds_unique (by simpa [Ņ,he] using O) N)
  have hGw (π:Ψ × Ψ→ Ψ) (hπ:Ŧ π) (β:ς Ψ)
      (hα:ϖ (λ n↦ ᾷ (λ x↦ π (b n x,d n x)) (by have:=Ţ (φ n);omega)) ϵ (𝓝 β))
      (hd:∀ f:C(Ψ,ℝ),ϖ (λ n↦ ἷ (G' n).ź (G' n).t (λ x↦ f (π (b n x,d n x)))) ϵ (𝓝 0)):
      (l.2.2.2:ϱ (Υ Ψ)).map (λ r↦(r.1,(π r.2.1,π r.2.2)))=(l.2.2.1:ϱ (ο Ψ)).prod ((β:ϱ Ψ).prod β):=by
    let k:Υ Ψ→ ο Ψ × (Fin 2→ Ψ):=λ r↦(r.1,![π r.2.1,π r.2.2])
    have hk:Ŧ k:=by fun_prop
    have hm:(l.2.2.2:ϱ (Υ Ψ)).map k=(l.2.2.1:ϱ (ο Ψ)).prod (Measure.pi (λ _:Fin 2↦(β:ϱ Ψ))):=by
      refine Measure.eq_prod_of_integral_mul_prod_boundedContinuousFunction λ f g↦ ?_
      let F:ο Ψ × (Fin 2→ Ψ)→ᵇℝ:=f.compContinuous ⟨Prod.fst,continuous_fst⟩ * ∏ j,(g j).compContinuous ⟨λ p↦ p.2 j,by fun_prop⟩
      have ž:=(ķ (ĸ _ l.2.2.2 hr hk) F).sub
        ((ķ N f).mul (tendsto_finsetProd ĳ λ j _↦ ķ hα (g j)))
      simp only [show ∀ p,F p=f p.1*∏ j,g j (p.2 j) by intro p; simp [F]] at ž; rw [integral_fintype_prod_eq_prod]
      refine sub_eq_zero.mp (tendsto_nhds_unique ž ((tendsto_zero_iff_abs_tendsto_zero _).mpr ?_))
      refine ľ (λ _↦ È _) (λ n↦ ?_) (by simpa only [ŏ,Ŗ] using (((hd (g 0).toContinuousMap).const_mul ‖g 1‖).add ((hd (g 1).toContinuousMap).const_mul ‖g 0‖)).const_mul ‖f‖)
      dsimp only [Ņ]
      rw [show ((Q n).map hk.measurable.aemeasurable:ϱ _)=(Q n:ϱ _).map k from rfl,integral_map_of_stronglyMeasurable hk.measurable (by fun_prop)]
      simp only [Fin.prod_univ_two,k,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_fin_one,←ő]
      change |(∫ r,f r.1*g 0 (π r.2.1)*g 1 (π r.2.2) ∂(Q n:ϱ (Υ Ψ)))-(∫ q,f q ∂(B n:ϱ (ο Ψ)))*(∫ z,g 0 z ∂ ἐ (λ x↦ π (b n x,d n x)))*(∫ z,g 1 z ∂ ἐ (λ x↦ π (b n x,d n x)))|≤ _
      rw [show (∫ r,f r.1*g 0 (π r.2.1)*g 1 (π r.2.2) ∂(Q n:ϱ (Υ Ψ)))=∑ r,Ἱ (G' n).ź (λ e↦ ŭ ((G' n).t e)) r*(f (E' n r).1*g 0 (π (E' n r).2.1)*g 1 (π (E' n r).2.2)) from ᾑ _ _ (℥ _) _,῜,Ῑ,Ῑ]
      have hA:|∑ x,ŭ (ĳ:σ (𝓋 (φ n))) x*g 0 (π (b n x,d n x))|≤ ‖g 0‖:=ᾃ _ _ _ (Ξ.ϲ _) (ϳ _ (Đ (ď (by have:=Ţ (φ n); omega)))) (λ _↦ by simpa [É] using (g 0).norm_coe_le_norm _)
      simpa [E',ή,ἷ,ἣ,đ,ő,←ā] using 𝒳 (G' n).ź (λ e↦ ŭ ((G' n).t e))
        (λ e y↦ f (὇ (G' n).s (b n) (d n) (e,y))) (λ x↦ g 0 (π (b n x,d n x))) (λ x↦ g 1 (π (b n x,d n x)))
        (∑ x,ŭ ĳ x*g 0 (π (b n x,d n x))) (∑ x,ŭ ĳ x*g 1 (π (b n x,d n x))) ‖f‖ ‖g 0‖ ‖g 1‖
        (G' n).Ϧ (λ _↦ Ξ.ϲ _) (λ e↦ ϳ _ (Z (φ n) e)) (ņ _)
        (λ _ _↦ by simpa [É] using f.norm_coe_le_norm _) (λ _↦ by simpa [É] using (g 1).norm_coe_le_norm _) hA
    let e:=MeasurableEquiv.finTwoArrow (α:=Ψ)
    have hh:=Ś (λ m:ϱ (ο Ψ × (Fin 2→ Ψ))↦ m.map (Prod.map id e)) hm
    rwa [Į (measurable_id.prodMap e.measurable) hk.measurable,←į _ _ Ĩ e.measurable,Measure.map_id,(measurePreserving_finTwoArrow (β:ϱ Ψ)).map_eq] at hh
  have hRL:(l.2.2.1:ϱ (ο Ψ)).map (λ q↦(q.1,q.2.2))=(l.1:ϱ Ψ).prod ((l.2.2.1:ϱ (ο Ψ)).map (λ q↦ q.2.2)):=by
    have ų:Ŧ (λ q:ο Ψ↦(q.1,q.2.2)):=by fun_prop
    have ž:Ŧ (λ q:ο Ψ↦ q.2.2):=by fun_prop
    refine Measure.eq_prod_of_integral_mul_boundedContinuousFunction λ f g↦ ?_
    let F:Ψ × (Ψ × Ψ)→ᵇℝ:=f.compContinuous ⟨Prod.fst,continuous_fst⟩ * g.compContinuous ⟨Prod.snd,Ľ⟩
    refine sub_eq_zero.mp (tendsto_nhds_unique ((ķ (ĸ B l.2.2.1 N ų) F).sub
      ((ķ E f).mul (ķ (ĸ B l.2.2.1 N ž) g))) ((tendsto_zero_iff_abs_tendsto_zero _).mpr ?_))
    refine ľ (λ _↦ È _) (λ n↦ ?_) (by simpa only [ŏ,Ŗ] using (((hdR f.toContinuousMap).comp hφ.tendsto_atTop).add ((ho.comp hφ.tendsto_atTop).const_mul (2*‖f‖))).const_mul ‖g‖)
    change |(∫ q,f q.1*g q.2 ∂(B n:ϱ (ο Ψ)).map (λ q↦(q.1,q.2.2)))-(∫ z,f z ∂ ἐ (b n))*(∫ p,g p ∂(B n:ϱ (ο Ψ)).map (λ q↦ q.2.2))|≤ _
    rw [integral_map_of_stronglyMeasurable ų.measurable (by fun_prop),integral_map_of_stronglyMeasurable ž.measurable g.continuous.stronglyMeasurable,῜,῜,Ῑ]
    have hQK:(∑ e,(G' n).ź e*∑ y,ŭ ((G' n).t e) y*g (὇ (G' n).s (b n) (d n) (e,y)).2.2)=∑ y,(G' n).Ϣ y*g (b n y,d n y):=by
      simp only [὇,ā,←ő]; rw [ą]; exact ē rfl λ y _↦ by rw [←Ă,(G' n).᾿,(G' n).ῐ]
    rw [hQK]
    dsimp only [὇]
    rw [←(G' n).῁ (λ x y↦ f (b n x)*g (b n y,d n y))]
    let D y:=(∑ x,(G' n).ἒ y x*f (b n x))-∑ x,ŭ ĳ x*f (b n x)
    have he:(∑ y,(G' n).Ϣ y*∑ x,(G' n).ἒ y x*(f (b n x)*g (b n y,d n y)))-(∑ x,ŭ ĳ x*f (b n x))*(∑ y,(G' n).Ϣ y*g (b n y,d n y))=∑ y,(G' n).Ϣ y*D y*g (b n y,d n y):=by
      simp only [D,Ŏ,sub_mul,ā,Ă,←sum_sub_distrib]; exact ē rfl λ _ _↦ ē rfl λ _ _↦ by ring
    rw [he]
    refine (Ć _ _).trans ((show ∑ y,|(G' n).Ϣ y*D y*g (b n y,d n y)|≤ ‖g‖*∑ y,(G' n).Ϣ y*|D y| by
      rw [ā]
      refine Ē λ y _↦ ?_
      rw [Ó,Ó,Ô ((G' n).ὤ y)]
      have hg':|g (b n y,d n y)|≤ ‖g‖:=by simpa [É] using g.norm_coe_le_norm _
      nlinarith [Ã hg' (Å ((G' n).ὤ y) (È (D y)))]).trans (Ã ?_ (ņ _)))
    have hf' x:|f (b n x)|≤ ‖f‖:=by simpa [É] using f.norm_coe_le_norm _
    have hA:=ᾃ _ _ _ (Ξ.ϲ _) (ϳ _ (Đ (ď (by have:=Ţ (φ n); omega)))) hf'
    dsimp only [Ņ]
    unfold ἷ Ξ.Ἲ
    rw [ā,←ÿ]
    refine Ē λ y _↦ ?_
    dsimp [G',D]; by_cases J:T (φ n)≤(#((G (φ n)).ϸ y):ℝ)
    · simp [Ξ.϶,Ξ.ϥ,Ξ.ἒ,J,ĉ (by exact_mod_cast (hT (φ n)).trans_le J),not_lt_of_ge J]; exact ň
    · have hb:|(∑ x,(G (φ n)).ἒ y x*f (b n x))-∑ x,ŭ ĳ x*f (b n x)|≤ 2*‖f‖:=(abs_sub _ _).trans (by linarith [ᾃ _ _ _ ((G (φ n)).ᾧ y) ((G (φ n)).ῖ (Ţ (φ n)) y) hf',hA])
      simp [Ξ.϶,J,Í J]
      nlinarith [Ã hb ((G (φ n)).ὤ y)]
  have hAC (f:ο Ψ→ Ψ × Ψ) (hf:Ŧ f) (β:ς Ψ) (αn:ℕ→ ς Ψ) (hα:ϖ αn ϵ (𝓝 β))
      (hm:∀ n,(B n:ϱ (ο Ψ)).map f≤ ofReal (2*M)•(αn n:ϱ Ψ).prod (αn n)):(l.2.2.1:ϱ (ο Ψ)).map f≪(β:ϱ Ψ).prod β:=by
    let c:ℝ≥0:=⟨2*M,by linarith⟩
    have ų:(c:ℝ≥0∞)=ofReal (2*M):=by rw [ENNReal.ofReal_eq_coe_nnreal (by linarith)]; rfl
    have O:=ĸ B l.2.2.1 N hf
    have hβ:=ProbabilityMeasure.continuous_prod.tendsto (β,β) |>.comp (hα.prodMk_nhds hα)
    have:á ((c:ℝ≥0∞)•((β.prod β):ϱ (Ψ × Ψ))):=((β.prod β):ϱ (Ψ × Ψ)).smul_finite ENNReal.coe_ne_top
    refine Measure.absolutelyContinuous_of_le_smul (show (l.2.2.1:ϱ (ο Ψ)).map f≤(c:ℝ≥0∞)•((β.prod β):ϱ (Ψ × Ψ)) from Measure.le_iff.mpr λ s hs↦ ?_)
    rw [hs.measure_eq_iSup_isClosed_of_ne_top (Ħ _ s)]
    refine iSup_le λ K↦ iSup_le λ hKs↦ iSup_le λ Y↦ (le_of_tendsto_of_tendsto (HasOuterApproxClosed.tendsto_lintegral_apprSeq Y _) (HasOuterApproxClosed.tendsto_lintegral_apprSeq Y _)
      (Ĺ λ k↦ by
        dsimp
        rw [lintegral_smul_measure]
        exact le_of_tendsto_of_tendsto (ProbabilityMeasure.tendsto_iff_forall_lintegral_tendsto.mp O (Y.apprSeq k))
          (ENNReal.Tendsto.const_mul (ProbabilityMeasure.tendsto_iff_forall_lintegral_tendsto.mp hβ (Y.apprSeq k)) (Or.inr ENNReal.coe_ne_top))
          (Ĺ λ n↦ by
            have hmn:(B n:ϱ (ο Ψ)).map f≤(c:ℝ≥0∞)•(((αn n).prod (αn n)):ϱ (Ψ × Ψ)):=by simpa [ų,ProbabilityMeasure.toMeasure_prod] using hm n
            change ∫⁻ a,((Y.apprSeq k a:ℝ≥0):ℝ≥0∞) ∂(B n:ϱ (ο Ψ)).map f≤(c:ℝ≥0∞)*∫⁻ a,((Y.apprSeq k a:ℝ≥0):ℝ≥0∞) ∂((αn n).prod (αn n):ϱ (Ψ × Ψ))
            simpa only [lintegral_smul_measure,ś] using lintegral_mono' hmn ň))).trans (measure_mono hKs)
  have hHY (s:Set (Υ ℂ)) (ų:IsClosed s) (hs:∀ n r,r.2.1∈(G' n).t r.1→ r.2.2.1∈(G' n).t r.1→ r.2.2.2∈(G' n).t r.1→ ή (G' n).s (v (φ n)) (u (φ n)) r∈s):
      ∀ᵐ r ∂(l.2.2.2:ϱ (Υ Ψ)).comap ἱ,r∈s:=
    𝒽 ἱ ῤ Q l.2.2.2 hr s ų λ n↦ by
      have hh:∀ᵐ r ∂ Ϟ (Ἱ (G' n).ź (λ e↦ ŭ ((G' n).t e))) (E' n),r∉ἱ '' sᶜ:=
        ℳ _ _ λ r hr ⟨q,N,hqe⟩↦ by
          have he:q=ή (G' n).s (v (φ n)) (u (φ n)) r:=ῤ.injective hqe
          subst q
          have jr:r.2.1∈(G' n).t r.1∧r.2.2.1∈(G' n).t r.1∧r.2.2.2∈(G' n).t r.1:=by grind [ŭ,Ἱ]
          exact N (hs n r jr.1 jr.2.1 jr.2.2)
      change (Ϟ (Ἱ (G' n).ź (λ e↦ ŭ ((G' n).t e))) (E' n)) (ἱ '' sᶜ)=0
      simpa only [not_not,Set.ofPred_mem_eq] using ae_iff.mp hh
  have hr' n e y z (J:y∈(G' n).t e) (hz:z∈(G' n).t e):(v (φ n) y-v (φ n) ((G' n).s e))*(u (φ n) y-u (φ n) ((G' n).s e))=(v (φ n) z-v (φ n) ((G' n).s e))*(u (φ n) z-u (φ n) ((G' n).s e)):=by
    simpa [v,u,sub_sub_sub_cancel_right] using hrel (φ n) e y z J hz
  exact 𝒞 l.1 l.2.1 l.2.2.1 l.2.2.2 hTd
    (hGw Prod.fst continuous_fst l.1 E λ f↦(hd₁ f).comp hφ.tendsto_atTop)
    (hGw Prod.snd Ľ l.2.1 R λ f↦(hd₂ f).comp hφ.tendsto_atTop)
    hRL
    (hAC (λ q↦(q.1,q.2.2.1)) (by fun_prop) l.1 (α₁∘φ) E λ n↦ 𝒩 (G' n) (b n) (d n) (Ű (φ n)) (Z (φ n)) (Ţ (φ n)) M hM (H (φ n)))
    (hAC (λ q↦(q.2.1,q.2.2.2)) (by fun_prop) l.2.1 (α₂∘φ) R λ n↦ 𝒭 (G' n) (b n) (d n) (Ű (φ n)) (Z (φ n)) (Ţ (φ n)) M hM (H (φ n)))
    (hHY {r | (r.2.1.1-r.1.1)*(r.2.1.2-r.1.2.1)=(r.1.2.2.1-r.1.1)*(r.1.2.2.2-r.1.2.1)} (isClosed_eq (by fun_prop) (by fun_prop)) λ n r O h2 _↦ hr' n _ _ _ h2 O)
    (hHY {r | (r.2.2.1-r.1.1)*(r.2.2.2-r.1.2.1)=(r.1.2.2.1-r.1.1)*(r.1.2.2.2-r.1.2.1)} (isClosed_eq (by fun_prop) (by fun_prop)) λ n r O _ h3↦ hr' n _ _ _ h3 O)
end
lemma 𝒱 (S:𝓎) (C:ℝ) (hC:0≤ C) (b:∀ j,S.W j+S.A j≤ C):False:=by
  let T j:=S.n j^(1-S.c)
  let U j:=S.n j^S.γ
  let q j:=ϋ (S.G j).ź (S.G j).t (T j)
  let r j:=ϋ ((S.G j).϶ (U j)) ((S.G j).ϥ (U j)) (T j)
  have a j:2≤ card (S.V j):=(S.Ű j).ἄ
  have k j:(2:ℝ)≤ S.n j:=by dsimp [𝓎.n]; exact_mod_cast a j
  have w j:0< S.n j:=by linarith [k j]
  have Y j:0<(S.G j).Ϗ:=(S.Ű j).ὁ (by linarith [S.hηb j,S.hθ])
  have Z j x y:=(S.Ű j).ᾜ S.hθ (S.hηb j) x y
  have hT j:1≤ T j:=Ú (by linarith [k j]) (by linarith [S.ųγ,S.hγ1])
  have hU j:1< U j:=Real.one_lt_rpow (by linarith [k j]) S.hγ
  have hUn j:U j≤ S.n j:=by simpa using é (by linarith [k j]:1≤ S.n j) S.hγ1.le
  have hB j e:2≤#((S.G j).t e):=by have:=(hU j).trans ((S.Ű j).Ϙ e); exact_mod_cast this
  have hR j y:2≤#((S.G j).ϥ (U j) y):=by have:=(hU j).trans_le ((S.G j).ᾠ (U j) (hUn j) y); exact_mod_cast this
  have hv:=ᾳ S
  have fx (x:ℕ→ ℝ) (hx:∀ n,0≤ x n) (ž:ϖ (λ n↦ x n/(S.W n+S.A n+1)) ϵ (𝓝 0)):ϖ x ϵ (𝓝 0):=
    ľ (g:=λ n↦(C+1)*(x n/(S.W n+S.A n+1))) hx (λ n↦ by
      have hp':0< S.W n+S.A n+1:=by linarith [ὃ (S.Š n) (S.š n) (S.ţ n) (S.Ū n),Ἵ (S.Š n) (S.š n) (S.ţ n) (S.Ū n)]
      exact (mul_div_cancel₀ (x n) hp'.ne').symm.trans_le
        (Ä (by linarith [b n]) (Æ (hx n) hp'.le)))
      (by simpa [ŏ] using (ĺ (x:=C+1)).mul ž)
  have R j:0≤ű (S.m j) (q j):=Ą λ D _↦ Å (Ἕ _ _ _ _ _) (Ἦ _ _ _ (S.G j).Ϧ D)
  have Q j:0≤ű (S.m j) (r j):=Ą λ D _↦ Å (Ἕ _ _ _ _ _) (Ἦ _ _ _ ((S.G j).ὣ _) D)
  have hqt:=fx _ R hv.1
  have hrt:=fx _ Q hv.2
  let ε j:=ű (S.m j) (q j)+ű (S.m j) (r j)+1/((j:ℝ)+1)
  have X:ϖ ε ϵ (𝓝 0):=by
    simpa [ε,ê,Ņ] using (hqt.add hrt).add (tendsto_inv_atTop_zero.comp (tendsto_atTop_add_const_right _ (1:ℝ) tendsto_natCast_atTop_atTop))
  choose v hv' hvsum using λ j↦ ℮ (S.Š j) (S.š j) (S.ţ j) (S.Ū j) (a j)
    (λ D↦ q j D+r j D) (λ D↦ Ç (Ἦ _ _ _ (S.G j).Ϧ D) (Ἦ _ _ _ ((S.G j).ὣ _) D)) C (ε j) hC
    (by dsimp [ε]; linarith [R j,Q j,show (0:ℝ)<1/((j:ℝ)+1) by positivity]) (b j)
    (by rw [show ű (S.m j) (λ D↦ q j D+r j D)=ű (S.m j) (q j)+ű (S.m j) (r j) by simp [ű,ō,ÿ]]; dsimp [ε]; linarith [show (0:ℝ)≤1/((j:ℝ)+1) by positivity])
  have N j:0≤ϡ (S.Š j) (S.š j) (ϓ (q j)) (v j):=ᾣ _ _ _ (ᾍ _ (Ἦ _ _ _ (S.G j).Ϧ)) _
  have J j:0≤ϡ (S.Š j) (S.š j) (ϓ (r j)) (v j):=ᾣ _ _ _ (ᾍ _ (Ἦ _ _ _ ((S.G j).ὣ _))) _
  have s j:ϡ (S.Š j) (S.š j) (ϓ (q j)) (v j)+ϡ (S.Š j) (S.š j) (ϓ (r j)) (v j)≤2*ε j:=by
    have h:=hvsum j
    rwa [show ϡ (S.Š j) (S.š j) (ϓ (λ D↦ q j D+r j D)) (v j)=ϡ (S.Š j) (S.š j) (ϓ (q j)) (v j)+ϡ (S.Š j) (S.š j) (ϓ (r j)) (v j) by
      unfold ϡ; simp [show ∀ d d',ϓ (λ D↦ q j D+r j D) d d'=ϓ (q j) d d'+ϓ (r j) d d' by intro d d'; simp [ϓ,ű,ō,ÿ]; ring]
      exact Ĝ (Ἳ _ _ (S.ţ j) (S.Ū j) (a j) (q j) (v j)) (Ἳ _ _ (S.ţ j) (S.Ū j) (a j) (r j) (v j))] at h
  have O:=ľ (g:=λ j↦ 2*ε j) N (λ j↦ by linarith [s j,J j]) (by simpa [ŏ] using X.const_mul 2)
  have hvr':=ľ (g:=λ j↦ 2*ε j) J (λ j↦ by linarith [s j,N j]) (by simpa [ŏ] using X.const_mul 2)
  let l j x:=(v j).embedding (S.Š j x)
  let B j x:=(v j).embedding (S.š j x)
  have H j:ψ (l j):=(v j).embedding.injective.comp (S.ţ j)
  have F j:ψ (B j):=(v j).embedding.injective.comp (S.Ū j)
  let o j:=Ἴ (l j)
  let E j:=Ἴ (B j)
  let D:ℝ:=4*(2*C+1)+8
  have i j:ὔ (o j)≤ D:=by rw [ℑ _ (H j) (a j)]; exact (℗ (S.Š j) (S.š j) (S.ţ j) (S.Ū j) (a j) (v j)).trans (by dsimp [D]; linarith [hv' j])
  have f j:ὔ (E j)≤ D:=by rw [ℑ _ (F j) (a j)]; have h:=℗ (S.š j) (S.Š j) (S.Ū j) (S.ţ j) (a j) (v j); rw [show ϡ (S.š j) (S.Š j) ἕ (v j)=ϡ (S.Š j) (S.š j) ἕ (v j) by unfold ϡ; congr 1; funext ω; simp [ἕ,ϓ,ἡ]; congr 1; exact add_comm _ _; exact ē rfl λ _ _↦ by ring] at h; exact h.trans (by dsimp [D]; linarith [hv' j])
  choose x₁ hx₁ using λ j↦ Ύ (o j) D (a j) (i j)
  choose x₂ hx₂ using λ j↦ Ύ (E j) D (a j) (f j)
  have u:ϖ (λ j↦ T j/S.n j) ϵ (𝓝 0):=by
    convert (ý S.ų).comp S.Ţ using 1
    ext j
    dsimp only [T]; rw [show 1-S.c=1+(-S.c) by ring,Real.rpow_add (w j),è]; simp [Function.comp_apply]; exact mul_div_cancel_left₀ _ (w j).ne'
  have hd₁:=ῗ S.Š S.š S.ţ S.Ū v (λ j↦ ż (Ϸ (l j))) (λ j↦ -o j (x₁ j)) (λ j↦(S.G j).ź) (λ j↦(S.G j).t) T (2/S.θ)
    a hT (by have:=S.hθ; positivity) (λ j↦(S.G j).Ϧ) (λ j↦(S.G j).ἵ (Y j) |>.le) hB (λ j↦(S.G j).ᾢ _ (Z j) (a j)) O u
  have hd₂:=ῗ S.š S.Š S.Ū S.ţ v (λ j↦ ż (Ϸ (B j))) (λ j↦ -E j (x₂ j)) (λ j↦(S.G j).ź) (λ j↦(S.G j).t) T (2/S.θ)
    a hT (by have:=S.hθ; positivity) (λ j↦(S.G j).Ϧ) (λ j↦(S.G j).ἵ (Y j) |>.le) hB (λ j↦(S.G j).ᾢ _ (Z j) (a j)) (by simpa [show ∀ j (p:σ (S.V j)→ ℝ),ϡ (S.š j) (S.Š j) (ϓ p) (v j)=ϡ (S.Š j) (S.š j) (ϓ p) (v j) by intro j p; unfold ϡ; congr 1; funext ω; exact add_comm _ _] using O) u
  have hdR:=ῗ S.Š S.š S.ţ S.Ū v (λ j↦ ż (Ϸ (l j))) (λ j↦ -o j (x₁ j)) (λ j↦(S.G j).϶ (U j)) (λ j↦(S.G j).ϥ (U j)) T (2/S.θ)
    a hT (by have:=S.hθ; positivity) (λ j↦(S.G j).ὣ _) (λ j↦(S.G j).῍ _ (Y j)) hR (λ j↦(S.G j).ℏ _ _ (Z j) (a j)) hvr' u
  refine 𝓃 S.G o E x₁ x₂ (λ j↦ ℟ _ (H j)) (λ j↦ ℟ _ (F j)) Y
    (λ j e↦ ĉ (by have:=hB j e; omega)) a S.Ţ D (by positivity) i f hx₁ hx₂
    (by simpa [sub_eq_add_neg,o,Ἴ,l] using hd₁) (by simpa [sub_eq_add_neg,E,Ἴ,B] using hd₂)
    U (λ j↦ Ù (w j) S.γ) (by simpa [sub_eq_add_neg,o,Ἴ,l] using hdR)
    (` S) (2/S.θ) (by have:=S.hθ; positivity) Z λ j e y z hy hz↦ ?_
  have h:=Ś (v j).embedding ((S.ž j e y hy).trans (S.ž j e z hz).symm)
  simp [map_mul,map_sub] at h
  dsimp [o,E,Ἴ,l,B]
  linear_combination (exp (ż (Ϸ (l j))):ℂ)*(exp (ż (Ϸ (B j))):ℂ)*h
lemma 𝓅 (S:𝓎):False:=by
  have d:=𝓄 S
  have hθ:=S.hθ

  by_cases a:¬ϖ S.W ϵ ϵ
  · rw [ϖ,tendsto_atTop] at a
    push Not at a
    obtain ⟨C,o⟩:=a
    obtain ⟨φ,hφ,r⟩:=exists_seq_forall_of_frequently (o.and_eventually d)
    have E:0< C:=(ὃ _ _ _ _).trans_lt (r 0).1
    refine 𝒱 ⟨λ j↦ S.V (φ j),λ j↦ S.I (φ j),λ j↦ S.K (φ j),λ j↦ S.ῧ (φ j),λ j↦ S.Ῠ (φ j),λ j↦ S.Ῡ (φ j),λ j↦ S.ῦ (φ j),λ j↦ S.ῥ (φ j),λ j↦ S.G (φ j),S.θ,S.γ,S.c,S.η∘φ,
      λ j↦ S.Š (φ j),λ j↦ S.š (φ j),λ j↦ S.ţ (φ j),λ j↦ S.Ū (φ j),
      S.hθ,S.hγ,S.hγ1,S.ų,S.ųγ,S.Ţ.comp hφ,S.hη.comp hφ,λ j↦ S.hη0 (φ j),λ j↦ S.hηb (φ j),
      λ j↦ S.Ű (φ j),λ j↦ S.t (φ j),λ j↦ S.ž (φ j)⟩ (C+(64+8/S.θ)*(C+1)) (by positivity) λ j↦ ?_
    obtain ⟨v,u⟩:=r j
    have:=Ã (add_le_add_right v.le 1) (by positivity:0≤64+8/S.θ)
    change S.W (φ j)+S.A (φ j)≤ _
    linarith
  push Not at a
  let C:ℝ:=64+8/S.θ
  have o:0< C:=by positivity
  let τ:ℝ:=min 1 (S.θ/(64*C))
  have hτ:0<τ:=lt_min one_pos (by positivity)
  have hτC:64*τ*C≤ S.θ:=by have:=(Ð (by positivity:0<64*C)).mp (min_le_right (1:ℝ) (S.θ/(64*C))); dsimp [τ]; nlinarith
  let b:ℝ:=4*τ/S.θ
  have p:2*b*C≤1/8:=(ð hθ).mp (by dsimp [b]; field_simp; linarith)
  let R:ℝ:=8/τ^2+16/S.θ
  let δ:ℝ:=min (1/8) ((1/8)/R)
  have hδ:0<δ:=lt_min (by norm_num) (by positivity)
  have hδR:δ*R≤1/8:=(Ð (by positivity:0< R)).mp (min_le_right _ _)
  have u:ϖ (λ j↦2-2*((S.θ-S.η j)/(S.θ+S.η j/8))) ϵ (𝓝 0):=by
    have h:=(ĺ (x:=Â)).sub ((ĺ (x:=Â)).mul
      (((ĺ (x:=S.θ)).sub S.hη).div ((ĺ (x:=S.θ)).add (S.hη.div_const 8)) (show S.θ+(0:ℝ)/8≠0 by simpa using S.hθ.ne')))
    convert h using 1 <;> first | rfl | simp [S.hθ.ne']
  have k:∀ᶠ j in ϵ,(δ/4)*S.W j≤ű (S.m j) (λ B↦ ώ δ (Ŭ ĳ B)):=by
    refine 𝒿 S.W S.A (ᾇ S) _ (λ j↦ ű (S.m j) (S.G j).ἲ)
      (λ j↦ ű (S.m j) (Ϡ (S.G j).ź (λ e↦ ŭ ((S.G j).t e)) (S.G j).s (4*δ)))
      _ C δ b o hδ (by positivity) p (λ j↦ ὃ _ _ _ _) (λ j↦ Ἵ _ _ _ _)
      (λ j↦ Ą λ B _↦ Å (Ἕ _ _ _ _ B) (Ἦ _ _ _ (S.G j).Ϧ B)) a d u (ᾳ S).1
      (Ĺ λ j↦(S.Ű j).ῳ (by linarith [S.hηb j,S.hθ]) (S.hη0 j) (S.m j)
        (὜ _ _ _ _) (ϴ _ _ _ _) (῕ _ _ _ _) (ᾌ _ _ _ _ (S.Ű j).ἄ)) ?_ ?_
    · filter_upwards [S.Ţ.eventually (Ļ (2/τ))] with j f
      have l:=(S.Ű j).℈ (S.Š j) (S.š j) (S.ţ j) (S.Ū j) (by linarith [S.hηb j,S.hθ])
        (S.t j) (S.ž j) τ (4*δ) 0 (by positivity) (by have:=Ŋ (1/8) ((1/8)/R); dsimp [δ]; linarith)
        hτ (Ŋ _ _) (by have:=(Ï hτ).mp f; nlinarith) ň
      have q:1/(S.θ-S.η j)≤2/S.θ:=(ï (by linarith [S.hηb j,S.hθ]) S.hθ).mpr (by linarith [S.hηb j])
      have D:2*(4*δ)/τ^2+2*(4*δ)/(S.θ-S.η j)≤1/8:=by
        have:=Ã q (by positivity:0≤8*δ); dsimp [R] at hδR; simp [Ì] at hδR this ⊢; nlinarith
      have z:2*τ/(S.θ-S.η j)≤ b:=by
        have:=Ã q (by positivity:0≤2*τ); dsimp [b]; simp [Ì] at this ⊢; nlinarith
      have h1':=Ä D (ὃ (S.Š j) (S.š j) (S.ţ j) (S.Ū j))
      have h2':=Ä z (Ἵ (S.Š j) (S.š j) (S.ţ j) (S.Ū j))
      simp [neg_zero,zero_div,Real.exp_zero] at l
      dsimp [𝓎.W,𝓎.A] at *
      linarith
    · filter_upwards [((ü S.hγ).comp S.Ţ).eventually (Ļ (2/(4*δ)))] with j f
      have w i:2/(#((S.G j).t i):ℝ)≤4*δ:=
        (Ï ((by positivity:0<2/(4*δ)).trans_le (f.trans ((S.Ű j).Ϙ i).le))).mpr
          (by have:=(Ï (by positivity:0<4*δ)).mp (f.trans ((S.Ű j).Ϙ i).le); nlinarith)
      have l:=𝒶 (S.m j) (Ἕ _ _ _ _) (ℽ _ _ _ _) (S.G j).ź (S.G j).t (S.G j).s (S.n j^(1-S.c)) δ
        (S.G j).Ϧ ((S.G j).ἵ ((S.Ű j).ὁ (by linarith [S.hηb j,S.hθ]))).le hδ
        (by have:=Ŋ (1/8) ((1/8)/R); dsimp [δ]; linarith) w
      rw [←funext (S.G j).Ὰ] at l
      simpa [ᾇ,ê,Ŕ,Ì,Œ] using l
  have g:=𝓇 S δ hδ
  refine 𝒻 S.W _ _ (λ j↦ ű (S.m j) (λ C↦ ώ δ (Ŭ ĳ C))) (λ j↦(S.G j).Ἲ (S.n j^S.γ))
    δ (δ/4) hδ (by positivity) a
    (Ὴ S.W S.A _ C (by positivity) (λ j↦ ὃ _ _ _ _) (λ j↦ Ἵ _ _ _ _)
      (λ j↦ Ą λ C _↦ Å (Ἕ _ _ _ _ C) (Ą λ e _↦ Å ((S.G j).Ϧ e) (ῇ _ _ _)))
      a d g.1)
    (Ὴ S.W S.A _ C (by positivity) (λ j↦ ὃ _ _ _ _) (λ j↦ Ἵ _ _ _ _)
      (λ j↦ Ą λ C _↦ Å (Ἕ _ _ _ _ C) (Ą λ y _↦ Å ((S.G j).ὣ _ y) (ῇ _ _ _)))
      a d g.2) (` S) k ?_
  filter_upwards [𝓀 S δ hδ] with j f
  exact 𝒴 (S.G j) (S.Š j) (S.š j) (S.ţ j) (S.Ū j) (S.t j) (S.ž j) δ (S.n j^S.γ) hδ.le
    (Ù (by exact_mod_cast (show 0< card (S.V j) by have:=(S.Ű j).ἄ; omega)) S.γ)
    (S.Ű j).ἄ ((S.Ű j).ὁ (by linarith [S.hηb j,S.hθ])) f.1 f.2.2.1 f.2.1 f.2.2.2.2 f.2.2.2.1
lemma ob:OMA.R_Erdos604_erdos_604_variants_katz_tardos_R1_H1_R1.H1:=by
  intro θ γ c hθ ų ųγ hγ V I K _ _ _ _ _ s T Š š t hl l hZ ž Ű
  let S:𝓎:=⟨V,I,K,inferInstance,inferInstance,inferInstance,inferInstance,inferInstance,λ j↦⟨s j,T j,hl j,l j⟩,θ,γ,c,λ j↦ θ/((j:ℝ)+2),Š,š,λ j↦(hZ j).1,λ j↦(hZ j).2,
    hθ,ų.trans ųγ,hγ,ų,ųγ,tendsto_atTop_mono (λ j↦(Ű j).1.le) tendsto_natCast_atTop_atTop,
    tendsto_const_nhds.div_atTop (tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop),
    λ j↦ by positivity,λ j↦ div_le_div_of_nonneg_left hθ.le (by norm_num) (by grind),
    λ j↦ by
      obtain ⟨-,o,i,d,k,b,a,f⟩:=Ű j
      refine ⟨by exact_mod_cast o,by rw [Ξ.ᾼ]; exact i,by rw [Ξ.ᾼ]; exact d,λ x↦ ?_,b,a,f⟩
      have h (p q:V j→ Prop) [DecidablePred p] [DecidablePred q] (g:∀ y,p y↔q y):(#{y|p y}:ℝ)=#{y|q y}:=by
        congr 2
        ext y
        simp [g y]
      have hd':(Ξ.mk (s j) (T j) (hl j) (l j)).ό (-1) ĳ x=(#{y|∃ e,s j e=x∧y∈T j e}:ℝ)+#{y|∃ e,s j e=y∧x∈T j e}:=by
        unfold Ξ.ό; congr 1 <;> apply h <;> intro y <;> simp [Ξ.Ϥ,Ξ.Ῐ]
      rw [hd']
      exact k x,t,ž⟩
  exact 𝓅 S
end Q
theorem Erdos604_erdos_604_variants_katz_tardos_R1_H1_case1Proof:OMA.R_Erdos604_erdos_604_variants_katz_tardos_R1_H1_R1.H1:=Q.ob

end
end OMACombCase1


namespace OMACombCase2


/-
Adapted from OpenAI math, Apache-2.0.
Source: https://github.com/openai/math/tree/3344da59991ed94f9ba711217b29c1d760badfa6
OAI/Geometry/PinnedDistances. Copyright OpenAI 2026.
Port to Lean 4.33.1 and leaf adaptation to reduction H1.R1: my-other-github-account.
-/

-- Source module OAI.Geometry.PinnedDistances.Model

namespace OAI

noncomputable section
open Filter
open scoped Topology

namespace WeakPinned
abbrev Plane := EuclideanSpace ℝ (Fin 2)

def distanceFiber (P : Finset Plane) (x y : Plane) : Finset Plane :=
  (P.erase x).filter (fun z => dist z x = dist y x)

def k (P : Finset Plane) (x y : Plane) : ℕ :=
  (distanceFiber P x y).card

def richPairs (P : Finset Plane) (s : ℝ) : Finset (Plane × Plane) :=
  (P ×ˢ P).filter (fun xy => xy.1 ≠ xy.2 ∧
    (P.card : ℝ) ^ s ≤ (k P xy.1 xy.2 : ℝ))

def pairFraction (P : Finset Plane) (s : ℝ) : ℝ :=
  (richPairs P s).card / ((P.card : ℝ) * ((P.card : ℝ) - 1))

def F (n : ℕ) (s : ℝ) : ℝ :=
  if 2 ≤ n then sSup {a : ℝ | ∃ P : Finset Plane, P.card = n ∧ a = pairFraction P s}
  else 0

def distances (P : Finset Plane) (x : Plane) : Finset ℝ :=
  (P.erase x).image (fun y => dist y x)

def badPins (P : Finset Plane) (ε : ℝ) : Finset Plane :=
  P.filter (fun x => ((distances P x).card : ℝ) < (P.card : ℝ) ^ (1 - ε))

def badPinFraction (P : Finset Plane) (ε : ℝ) : ℝ :=
  (badPins P ε).card / (P.card : ℝ)

def MainStatement : Prop :=
  ∀ s : ℝ, 0 < s → Tendsto (fun n : ℕ => F n s) atTop (nhds 0)

end WeakPinned

end

end OAI

-- Source module OAI.Geometry.PinnedDistances.ExtremalFractions

namespace OAI

section
noncomputable section
open NumberField
open scoped BigOperators
noncomputable section
open MeasureTheory
open scoped Topology
noncomputable section
open MeasureTheory
open scoped Topology ENNReal
noncomputable section
open MeasureTheory NumberField
open scoped BigOperators
noncomputable section
open scoped BigOperators
open MeasureTheory
noncomputable section
open Filter
open scoped Topology

namespace WeakPinned
open Filter
open scoped Topology

lemma richPairs_subset_offDiag (P : Finset Plane) (s : ℝ) : richPairs P s ⊆ P.offDiag := by
  intro xy h
  obtain ⟨hP,hh,_⟩ := Finset.mem_filter.mp h
  exact Finset.mem_offDiag.mpr ⟨(Finset.mem_product.mp hP).1,(Finset.mem_product.mp hP).2,hh⟩

lemma richPairs_card_le (P : Finset Plane) (s : ℝ) : (richPairs P s).card ≤ P.card*(P.card-1) := by
  calc
    _ ≤ P.offDiag.card := Finset.card_le_card (richPairs_subset_offDiag P s)
    _ = _ := by rw [Finset.offDiag_card,Nat.mul_sub_one]

lemma pairFraction_nonneg (P : Finset Plane) (s : ℝ) : 0 ≤ pairFraction P s := by
  by_cases hn : 1 ≤ P.card
  · exact div_nonneg (Nat.cast_nonneg _) (mul_nonneg (Nat.cast_nonneg _) (sub_nonneg.mpr (by exact_mod_cast hn)))
  · have hz : P.card=0 := by omega
    simp [pairFraction,hz]

lemma pairFraction_le_one (P : Finset Plane) (s : ℝ) : pairFraction P s ≤ 1 := by
  by_cases hn : 2 ≤ P.card
  · have hd : 0 < (P.card : ℝ)*((P.card : ℝ)-1) := by
      have : (2:ℝ) ≤ P.card := by exact_mod_cast hn
      nlinarith
    rw [pairFraction,div_le_one hd]
    have hh := richPairs_card_le P s
    have h1 : 1 ≤ P.card := by omega
    exact_mod_cast (show (richPairs P s).card ≤ P.card*(P.card-1) from hh)
  · have hc : P.card=0 ∨ P.card=1 := by omega
    rcases hc with hc | hc <;> simp [pairFraction,hc]

lemma fraction_values_nonempty (n : ℕ) (s : ℝ) :
    ({a : ℝ | ∃ P : Finset Plane, P.card=n ∧ a=pairFraction P s}).Nonempty := by
  obtain ⟨P,hP⟩ := Finset.exists_card_eq (α:=Plane) n
  exact ⟨_,P,hP,rfl⟩

lemma fraction_values_bddAbove (n : ℕ) (s : ℝ) :
    BddAbove {a : ℝ | ∃ P : Finset Plane, P.card=n ∧ a=pairFraction P s} := by
  refine ⟨1,?_⟩
  rintro a ⟨P,_,rfl⟩
  exact pairFraction_le_one P s

lemma fraction_le_F (P : Finset Plane) (s : ℝ) (hn : 2 ≤ P.card) : pairFraction P s ≤ F P.card s := by
  rw [F,if_pos hn]
  exact le_csSup (fraction_values_bddAbove _ _) ⟨P,rfl,rfl⟩

lemma F_nonneg (n : ℕ) (s : ℝ) : 0 ≤ F n s := by
  by_cases hn : 2 ≤ n
  · obtain ⟨P,hP⟩ := Finset.exists_card_eq (α:=Plane) n
    rw [← hP] at hn ⊢
    exact (pairFraction_nonneg P s).trans (fraction_le_F P s hn)
  · simp [F,hn]

lemma F_le_one (n : ℕ) (s : ℝ) : F n s ≤ 1 := by
  unfold F
  split_ifs
  · exact csSup_le (fraction_values_nonempty _ _) (by rintro a ⟨P,_,rfl⟩; exact pairFraction_le_one P s)
  · norm_num

lemma F_attained (n : ℕ) (hn : 2 ≤ n) (s : ℝ) :
    ∃ P : Finset Plane, P.card=n ∧ F n s=pairFraction P s := by
  classical
  let A : Finset ℕ := (Finset.range (n*(n-1)+1)).filter (fun k => ∃ P : Finset Plane, P.card=n ∧ (richPairs P s).card=k)
  obtain ⟨P,hP⟩ := Finset.exists_card_eq (α:=Plane) n
  have hA : (richPairs P s).card ∈ A := by
    simp only [A,Finset.mem_filter,Finset.mem_range]
    refine ⟨?_,P,hP,rfl⟩
    have hh := richPairs_card_le P s
    rw [hP] at hh
    omega
  obtain ⟨k,hk,hmax⟩ := Finset.exists_max_image A id ⟨_,hA⟩
  obtain ⟨Q,hQ,hkQ⟩ := (Finset.mem_filter.mp hk).2
  refine ⟨Q,hQ,le_antisymm ?_ ?_⟩
  · rw [F,if_pos hn]
    apply csSup_le (fraction_values_nonempty _ _)
    rintro a ⟨R,hR,rfl⟩
    have hm : (richPairs R s).card ∈ A := by
      simp only [A,Finset.mem_filter,Finset.mem_range]
      refine ⟨?_,R,hR,rfl⟩
      have hh := richPairs_card_le R s
      rw [hR] at hh
      omega
    have hh := hmax _ hm
    change (richPairs R s).card ≤ k at hh
    simp only [pairFraction,hR,hQ]
    exact div_le_div_of_nonneg_right (by exact_mod_cast (hkQ ▸ hh)) (by
      have : (2:ℝ) ≤ n := by exact_mod_cast hn
      nlinarith)
  · rw [← hQ]
    exact fraction_le_F Q s (hQ ▸ hn)

lemma k_lt_card {P : Finset Plane} {x y : Plane} (hx : x ∈ P) : k P x y < P.card := by
  calc
    _ ≤ (P.erase x).card := Finset.card_le_card (Finset.filter_subset _ _)
    _ < P.card := Finset.card_erase_lt_of_mem hx

lemma richPairs_antitone {P : Finset Plane} (hn : 1 ≤ P.card) {s t : ℝ} (hst : s ≤ t) :
    richPairs P t ⊆ richPairs P s := by
  intro xy h
  obtain ⟨hP,hne,hk⟩ := Finset.mem_filter.mp h
  apply Finset.mem_filter.mpr
  refine ⟨hP,hne,?_⟩
  exact (Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hn) hst).trans hk

lemma fraction_antitone {P : Finset Plane} (hn : 2 ≤ P.card) : Antitone (pairFraction P) := by
  intro s t hst
  unfold pairFraction
  apply div_le_div_of_nonneg_right
  · exact_mod_cast Finset.card_le_card (richPairs_antitone (by omega) hst)
  · have : (2:ℝ) ≤ P.card := by exact_mod_cast hn
    nlinarith

lemma F_antitone (n : ℕ) : Antitone (F n) := by
  intro s t hst
  by_cases hn : 2 ≤ n
  · obtain ⟨P,hP,hF⟩ := F_attained n hn t
    rw [hF]
    have hPn : 2 ≤ P.card := hP ▸ hn
    calc
      _ ≤ pairFraction P s := fraction_antitone hPn hst
      _ ≤ F n s := by simpa [hP] using fraction_le_F P s hPn
  · simp [F,hn]

lemma F_eq_zero_of_one_le (n : ℕ) {s : ℝ} (hs : 1 ≤ s) : F n s=0 := by
  by_cases hn : 2 ≤ n
  · obtain ⟨P,hP,hF⟩ := F_attained n hn s
    have hz : richPairs P s=∅ := by
      apply Finset.eq_empty_iff_forall_notMem.mpr
      intro xy hh
      obtain ⟨hxy,_,hk⟩ := Finset.mem_filter.mp hh
      have hlt := k_lt_card (x:=xy.1) (y:=xy.2) (Finset.mem_product.mp hxy).1
      have h1 : (1:ℝ) ≤ P.card := by rw [hP]; exact_mod_cast (show 1 ≤ n by omega)
      have hr := Real.rpow_le_rpow_of_exponent_le h1 hs
      rw [Real.rpow_one] at hr
      have hlt' : (k P xy.1 xy.2 : ℝ) < P.card := by exact_mod_cast hlt
      linarith
    rw [hF,pairFraction,hz]
    simp
  · simp [F,hn]

end WeakPinned

end
end
end
end
end
end
end

end OAI

-- Source module OAI.Geometry.PinnedDistances.ExtremalCore

namespace OAI

universe u1 u2 u3 u4 u5 u6

section
noncomputable section
open NumberField
open scoped BigOperators
noncomputable section
open MeasureTheory
open scoped Topology
noncomputable section
open MeasureTheory
open scoped Topology ENNReal
noncomputable section
open MeasureTheory NumberField
open scoped BigOperators
noncomputable section
open scoped BigOperators
open MeasureTheory
noncomputable section
open Filter
open scoped Topology

noncomputable section
open scoped BigOperators
namespace WeakPinned.Core
variable {V : Type u1} {I : Type u2} [Fintype V] [Fintype I] [DecidableEq V]

structure Fibers (V : Type u3) (I : Type u4) [DecidableEq V] where
  source : I → V
  targets : I → Finset V
  no_loop : ∀ e, source e ∉ targets e
  disjoint : ∀ e f, e ≠ f → source e=source f → Disjoint (targets e) (targets f)

namespace Fibers
variable (G : Fibers V I)

def size (C : Finset V) (e : I) : ℕ := (G.targets e ∩ C).card

def contribution (K : ℝ) (C : Finset V) (e : I) : ℝ :=
  if G.source e ∈ C then max ((G.size C e : ℝ)-K) 0 else 0

def score (K : ℝ) (C : Finset V) : ℝ := ∑ e, G.contribution K C e

def active (K : ℝ) (C : Finset V) (e : I) : Prop :=
  G.source e ∈ C ∧ K < (G.size C e : ℝ)

instance (K : ℝ) (C : Finset V) (e : I) : Decidable (G.active K C e) := Classical.propDecidable _

def edge (K : ℝ) (C : Finset V) (x y : V) : Prop :=
  ∃ e, G.active K C e ∧ G.source e=x ∧ y ∈ G.targets e ∩ C

instance (K : ℝ) (C : Finset V) (x y : V) : Decidable (G.edge K C x y) := Classical.propDecidable _

def degree (K : ℝ) (C : Finset V) (v : V) : ℝ :=
  (Finset.univ.filter (G.edge K C v)).card + (Finset.univ.filter (fun x => G.edge K C x v)).card

def fiberDegree (K : ℝ) (C : Finset V) (v : V) (e : I) : ℝ :=
  if G.active K C e then
    (if G.source e=v then (G.size C e : ℝ) else 0) +
    (if v ∈ G.targets e ∩ C then 1 else 0)
  else 0

omit [Fintype V] [Fintype I] in
lemma size_erase (C : Finset V) (v : V) (e : I) :
    G.size (C.erase v) e = G.size C e - if v ∈ G.targets e ∩ C then 1 else 0 := by
  have he : G.targets e ∩ C.erase v=(G.targets e ∩ C).erase v := by
    ext z
    simp only [Finset.mem_inter,Finset.mem_erase]
    tauto
  change (G.targets e ∩ C.erase v).card=_
  rw [he]
  by_cases hv : v ∈ G.targets e ∩ C
  · simp [size,hv,Finset.card_erase_of_mem hv]
  · simp [size,hv]

omit [Fintype V] [Fintype I] in
lemma contribution_nonneg (K : ℝ) (C : Finset V) (e : I) : 0 ≤ G.contribution K C e := by
  unfold contribution
  split_ifs <;> positivity

omit [Fintype V] [Fintype I] in
lemma contribution_erase_loss (K : ℝ) (hK : 0 ≤ K) (C : Finset V) (v : V) (e : I) :
    G.contribution K C e-G.contribution K (C.erase v) e ≤ G.fiberDegree K C v e := by
  by_cases ha : G.active K C e
  · obtain ⟨hs,hk⟩ := ha
    rw [fiberDegree,if_pos ⟨hs,hk⟩]
    by_cases hv : G.source e=v
    · have hno : v ∉ G.targets e ∩ C := by
        intro hh
        exact G.no_loop e (hv ▸ (Finset.mem_inter.mp hh).1)
      have he1 : G.contribution K C e=(G.size C e : ℝ)-K := by
        simp [contribution,hs,max_eq_left (le_of_lt (sub_pos.mpr hk))]
      have he0 : G.contribution K (C.erase v) e=0 := by simp [contribution,hv]
      rw [he1,he0,if_pos hv,if_neg hno]
      linarith
    · have hse : G.source e ∈ C.erase v := Finset.mem_erase.mpr ⟨hv,hs⟩
      simp only [contribution,if_pos hs,if_pos hse,if_neg hv,zero_add,
        max_eq_left (le_of_lt (sub_pos.mpr hk))]
      by_cases hm : v ∈ G.targets e ∩ C
      · rw [if_pos hm,G.size_erase,if_pos hm]
        have hpos : 1 ≤ G.size C e := Finset.one_le_card.mpr ⟨v,hm⟩
        rw [Nat.cast_sub hpos]
        have hh := le_max_left ((G.size C e : ℝ)-1-K) 0
        norm_num only [Nat.cast_one]
        linarith
      · rw [if_neg hm,G.size_erase,if_neg hm,Nat.sub_zero,max_eq_left (le_of_lt (sub_pos.mpr hk))]
        simp
  · have hz : G.contribution K C e=0 := by
      unfold contribution
      by_cases hs : G.source e ∈ C
      · rw [if_pos hs,max_eq_right]
        exact sub_nonpos.mpr (le_of_not_gt (fun hk => ha ⟨hs,hk⟩))
      · rw [if_neg hs]
    rw [hz,fiberDegree,if_neg ha,zero_sub]
    exact neg_nonpos.mpr (G.contribution_nonneg K _ e)

omit [Fintype V] [Fintype I] in
lemma edge_unique (_K : ℝ) (_C : Finset V) (x y : V) {e f : I}
    (he : G.source e=x) (hf : G.source f=x) (hye : y ∈ G.targets e) (hyf : y ∈ G.targets f) : e=f := by
  by_contra hn
  exact Finset.disjoint_left.mp (G.disjoint e f hn (he.trans hf.symm)) hye hyf

lemma sum_fiberDegree (K : ℝ) (C : Finset V) (v : V) :
    (∑ e, G.fiberDegree K C v e)=G.degree K C v := by
  classical
  have hout (e : I) : (if G.active K C e then (if G.source e=v then (G.size C e : ℝ) else 0) else 0)=
      ∑ y : V, if G.active K C e ∧ G.source e=v ∧ y ∈ G.targets e ∩ C then (1:ℝ) else 0 := by
    by_cases ha : G.active K C e <;> by_cases hs : G.source e=v <;>
      simp [ha,hs,size]
    congr 1
    ext y
    simp
  have hin (e : I) : (if G.active K C e then (if v ∈ G.targets e ∩ C then (1:ℝ) else 0) else 0)=
      ∑ x : V, if G.active K C e ∧ G.source e=x ∧ v ∈ G.targets e ∩ C then (1:ℝ) else 0 := by
    by_cases ha : G.active K C e <;> by_cases hv : v ∈ G.targets e ∩ C <;> simp [ha,hv]
  have hone (x y : V) : (∑ e, if G.active K C e ∧ G.source e=x ∧ y ∈ G.targets e ∩ C then (1:ℝ) else 0)=
      if G.edge K C x y then 1 else 0 := by
    by_cases hh : G.edge K C x y
    · obtain ⟨e,he,hs,hy⟩ := hh
      rw [if_pos ⟨e,he,hs,hy⟩]
      rw [Finset.sum_eq_single e]
      · simp [he,hs,hy]
      · intro f _ hfe
        rw [if_neg]
        rintro ⟨_,hfs,hfy⟩
        exact hfe (G.edge_unique K C x y hfs hs (Finset.mem_inter.mp hfy).1 (Finset.mem_inter.mp hy).1)
      · simp
    · have hn : ∀ e, ¬(G.active K C e ∧ G.source e=x ∧ y ∈ G.targets e ∩ C) :=
        fun e he => hh ⟨e,he⟩
      simp only [if_neg (hn _),Finset.sum_const_zero,if_neg hh]
  have hs (e : I) : G.fiberDegree K C v e =
      (if G.active K C e then (if G.source e=v then (G.size C e : ℝ) else 0) else 0)+
      (if G.active K C e then (if v ∈ G.targets e ∩ C then (1:ℝ) else 0) else 0) := by
    unfold fiberDegree
    split_ifs <;> ring
  simp_rw [hs,hout,hin]
  rw [Finset.sum_add_distrib,Finset.sum_comm,Finset.sum_comm (s:=Finset.univ) (t:=Finset.univ) (f:=fun e x => if G.active K C e ∧ G.source e=x ∧ v ∈ G.targets e ∩ C then (1:ℝ) else 0)]
  simp only [hone,degree,← Finset.sum_filter,Finset.sum_const,nsmul_eq_mul,mul_one]

lemma score_erase_loss (K : ℝ) (hK : 0 ≤ K) (C : Finset V) (v : V) :
    G.score K C-G.score K (C.erase v) ≤ G.degree K C v := by
  rw [score,score,← Finset.sum_sub_distrib,← G.sum_fiberDegree K C v]
  exact Finset.sum_le_sum (fun e _ => G.contribution_erase_loss K hK C v e)

def penalty (a : ℝ) (C : Finset V) : ℝ := a*(C.card : ℝ)*((C.card : ℝ)-1)

def objective (K a : ℝ) (C : Finset V) : ℝ := G.score K C-penalty a C

theorem exists_core (K a U : ℝ) (hK : 0 ≤ K) (m₀ : ℕ) (hm : m₀ < Fintype.card V)
    (hboundary : ∀ C : Finset V, C.card=m₀ → G.score K C ≤ U*(m₀ : ℝ)*((m₀ : ℝ)-1))
    (hgap : (U-a)*(m₀ : ℝ)*((m₀ : ℝ)-1) < G.objective K a Finset.univ) :
    ∃ C : Finset V, m₀ < C.card ∧ G.objective K a Finset.univ ≤ G.objective K a C ∧
      ∀ v ∈ C, 2*a*((C.card : ℝ)-1) ≤ G.degree K C v := by
  classical
  let S : Finset (Finset V) := Finset.univ.filter (fun C => m₀ ≤ C.card)
  have hu : (Finset.univ : Finset V) ∈ S := by simp [S,le_of_lt hm]
  obtain ⟨C,hC,hmax⟩ := Finset.exists_max_image S (G.objective K a) ⟨_,hu⟩
  have hmc : m₀ ≤ C.card := (Finset.mem_filter.mp hC).2
  have hge := hmax _ hu
  have hlt : m₀ < C.card := by
    by_contra hh
    have he : C.card=m₀ := le_antisymm (le_of_not_gt hh) hmc
    have hb := hboundary C he
    unfold objective penalty at hge hgap
    rw [he] at hge
    nlinarith
  refine ⟨C,hlt,hge,?_⟩
  intro v hv
  have hce : C.erase v ∈ S := by
    simp only [S,Finset.mem_filter,Finset.mem_univ,true_and,Finset.card_erase_of_mem hv]
    omega
  have hh := hmax _ hce
  have hl := G.score_erase_loss K hK C v
  have hn : 1 ≤ C.card := Finset.one_le_card.mpr ⟨v,hv⟩
  unfold objective penalty at hh
  rw [Finset.card_erase_of_mem hv,Nat.cast_sub hn] at hh
  norm_num at hh
  nlinarith

end Fibers
end WeakPinned.Core

namespace WeakPinned.Core.Fibers
open scoped BigOperators
variable {V : Type u5} {I : Type u6} [Fintype V] [Fintype I] [DecidableEq V]
variable (G : Fibers V I)

def edgeSet (K : ℝ) (C : Finset V) : Finset (V × V) :=
  Finset.univ.filter (fun xy => G.edge K C xy.1 xy.2)

omit [Fintype V] in
lemma edge_indicator (K : ℝ) (C : Finset V) (x y : V) :
    (∑ e, if G.active K C e ∧ G.source e=x ∧ y ∈ G.targets e ∩ C then (1:ℝ) else 0)=
      if G.edge K C x y then 1 else 0 := by
  classical
  by_cases hh : G.edge K C x y
  · obtain ⟨e,he,hs,hy⟩ := hh
    rw [if_pos ⟨e,he,hs,hy⟩,Finset.sum_eq_single e]
    · simp [he,hs,hy]
    · intro f _ hfe
      rw [if_neg]
      rintro ⟨_,hfs,hfy⟩
      exact hfe (G.edge_unique K C x y hfs hs (Finset.mem_inter.mp hfy).1 (Finset.mem_inter.mp hy).1)
    · simp
  · have hn : ∀ e, ¬(G.active K C e ∧ G.source e=x ∧ y ∈ G.targets e ∩ C) :=
      fun e he => hh ⟨e,he⟩
    simp only [if_neg (hn _),Finset.sum_const_zero,if_neg hh]

lemma edgeSet_card (K : ℝ) (C : Finset V) :
    ((G.edgeSet K C).card : ℝ)=∑ e, if G.active K C e then (G.size C e : ℝ) else 0 := by
  classical
  have he (e : I) : (∑ xy : V × V, if G.active K C e ∧ G.source e=xy.1 ∧ xy.2 ∈ G.targets e ∩ C then (1:ℝ) else 0)=
      if G.active K C e then (G.size C e : ℝ) else 0 := by
    by_cases ha : G.active K C e
    · simp only [ha,true_and,Fintype.sum_prod_type]
      rw [Finset.sum_eq_single (G.source e)]
      · simp only [true_and]
        rw [← Finset.sum_filter]
        simp only [Finset.sum_const,nsmul_eq_mul,mul_one]
        change ((Finset.univ.filter (fun y => y ∈ G.targets e ∩ C)).card : ℝ) = (G.size C e : ℝ)
        simp only [size,Finset.mem_inter]
        congr 2
        ext y
        simp
      · intro x _ hx
        simp [Ne.symm hx]
      · simp
    · simp [ha]
  change ((Finset.univ.filter (fun xy : V × V => G.edge K C xy.1 xy.2)).card : ℝ)=_
  rw [← Finset.sum_boole]
  simp_rw [← G.edge_indicator K C]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl (fun e _ => he e)

omit [Fintype V] [Fintype I] in
lemma contribution_formula (K : ℝ) (C : Finset V) (e : I) :
    G.contribution K C e = if G.active K C e then (G.size C e : ℝ)-K else 0 := by
  unfold contribution active
  by_cases hs : G.source e ∈ C
  · by_cases hk : K < (G.size C e : ℝ)
    · simp [hs,hk,max_eq_left (le_of_lt (sub_pos.mpr hk))]
    · simp [hs,hk,max_eq_right (sub_nonpos.mpr (le_of_not_gt hk))]
  · simp [hs]

lemma score_le_edgeSet (K : ℝ) (hK : 0 ≤ K) (C : Finset V) :
    G.score K C ≤ (G.edgeSet K C).card := by
  rw [score,G.edgeSet_card]
  apply Finset.sum_le_sum
  intro e _
  rw [G.contribution_formula]
  split_ifs <;> linarith

lemma score_univ_lower (K : ℝ) :
    (∑ e, (G.targets e).card : ℝ)-K*(Fintype.card I : ℝ) ≤ G.score K Finset.univ := by
  have hh : ∀ e, (G.targets e).card-K ≤ G.contribution K Finset.univ e := by
    intro e
    simp [contribution,size]
  have hs := Finset.sum_le_sum (s:=Finset.univ) (fun e _ => hh e)
  simpa [Finset.sum_sub_distrib,score,mul_comm] using hs

lemma sum_sizes_le_edgeSet_univ (K : ℝ) (h : ∀ e, K < ((G.targets e).card : ℝ)) :
    (∑ e, ((G.targets e).card : ℝ))=(G.edgeSet K Finset.univ).card := by
  rw [G.edgeSet_card]
  apply Finset.sum_congr rfl
  intro e _
  have ha : G.active K Finset.univ e := by simp [active,size,h e]
  simp [ha,size]

lemma number_fibers (L K : ℝ) (hKL : K < L)
    (hL : ∀ e, L ≤ ((G.targets e).card : ℝ)) :
    (Fintype.card I : ℝ)*L ≤ (G.edgeSet K Finset.univ).card := by
  rw [← G.sum_sizes_le_edgeSet_univ K (fun e => hKL.trans_le (hL e))]
  simpa using Finset.sum_le_sum (s:=Finset.univ) (fun e _ => hL e)

end WeakPinned.Core.Fibers

namespace WeakPinned
open WeakPinned.Core

def fiberIndices (P : Finset Plane) (s : ℝ) : Finset (Plane × ℝ) :=
  (richPairs P s).image (fun xy => (xy.1,dist xy.2 xy.1))

lemma index_source_mem (P : Finset Plane) (s : ℝ) (e : fiberIndices P s) : e.val.1 ∈ P := by
  obtain ⟨xy,hxy,he⟩ := Finset.mem_image.mp e.property
  obtain ⟨hP,_,_⟩ := Finset.mem_filter.mp hxy
  rw [← he]
  exact (Finset.mem_product.mp hP).1

lemma index_radius_pos (P : Finset Plane) (s : ℝ) (e : fiberIndices P s) : 0 < e.val.2 := by
  obtain ⟨xy,hxy,he⟩ := Finset.mem_image.mp e.property
  obtain ⟨_,hne,_⟩ := Finset.mem_filter.mp hxy
  rw [← he]
  exact dist_pos.mpr hne.symm

def planarFibers (P : Finset Plane) (s : ℝ) : Core.Fibers P (fiberIndices P s) where
  source e := ⟨e.val.1,index_source_mem P s e⟩
  targets e := Finset.univ.filter (fun y : P => dist y.val e.val.1=e.val.2)
  no_loop e := by
    simp only [Finset.mem_filter,Finset.mem_univ,true_and,dist_self]
    exact (index_radius_pos P s e).ne
  disjoint e f hef hsrc := by
    apply Finset.disjoint_left.mpr
    intro y hye hyf
    have hs : e.val.1=f.val.1 := congrArg Subtype.val hsrc
    have he := (Finset.mem_filter.mp hye).2
    have hf := (Finset.mem_filter.mp hyf).2
    apply hef
    apply Subtype.ext
    apply Prod.ext hs
    rw [← he,← hf,hs]

lemma planar_target_iff (P : Finset Plane) (s : ℝ) (e : fiberIndices P s) (y : P) :
    y ∈ (planarFibers P s).targets e ↔ dist y.val e.val.1=e.val.2 := by
  simp [planarFibers]

lemma planar_fiber_card (P : Finset Plane) (s : ℝ) (e : fiberIndices P s) :
    (P.card : ℝ)^s ≤ ((planarFibers P s).targets e).card := by
  obtain ⟨xy,hxy,he⟩ := Finset.mem_image.mp e.property
  obtain ⟨hP,hne,hk⟩ := Finset.mem_filter.mp hxy
  have hsrc : e.val.1=xy.1 := (congrArg Prod.fst he).symm
  have hrad : e.val.2=dist xy.2 xy.1 := (congrArg Prod.snd he).symm
  have hi : Function.Injective (fun y : P => y.val) := Subtype.val_injective
  have heq : ((planarFibers P s).targets e).image (fun y : P => y.val)=distanceFiber P xy.1 xy.2 := by
    ext y
    simp only [Finset.mem_image,distanceFiber,Finset.mem_filter,Finset.mem_erase]
    constructor
    · rintro ⟨z,hz,rfl⟩
      have hz' := (planar_target_iff P s e z).mp hz
      rw [hsrc,hrad] at hz'
      refine ⟨⟨?_,z.property⟩,hz'⟩
      intro hh
      rw [hh,dist_self] at hz'
      exact (dist_pos.mpr hne.symm).ne hz'
    · rintro ⟨⟨_,hy⟩,hd⟩
      refine ⟨⟨y,hy⟩,?_,rfl⟩
      apply (planar_target_iff _ _ _ _).mpr
      simpa [hsrc,hrad] using hd
  have hc : ((planarFibers P s).targets e).card = k P xy.1 xy.2 := by
    rw [← Finset.card_image_of_injective _ hi,heq]
    rfl
  rw [hc]
  exact hk

def planeSubset (P : Finset Plane) (C : Finset P) : Finset Plane := C.image Subtype.val

lemma planeSubset_card (P : Finset Plane) (C : Finset P) : (planeSubset P C).card=C.card :=
  Finset.card_image_of_injective _ Subtype.val_injective

lemma restricted_targets_subset (P : Finset Plane) (s : ℝ) (C : Finset P)
    (e : fiberIndices P s) (y : P) (hy : y ∈ (planarFibers P s).targets e) :
    (((planarFibers P s).targets e ∩ C).image Subtype.val) ⊆
      distanceFiber (planeSubset P C) e.val.1 y.val := by
  intro z hz
  obtain ⟨w,hw,he⟩ := Finset.mem_image.mp hz
  subst z
  obtain ⟨hzt,hzC⟩ := Finset.mem_inter.mp hw
  apply Finset.mem_filter.mpr
  refine ⟨Finset.mem_erase.mpr ⟨?_,Finset.mem_image.mpr ⟨w,hzC,rfl⟩⟩,?_⟩
  · intro hh
    have hd := (planar_target_iff P s e w).mp hzt
    rw [hh,dist_self] at hd
    exact (index_radius_pos P s e).ne hd
  · rw [(planar_target_iff _ _ _ _).mp hzt,(planar_target_iff _ _ _ _).mp hy]

lemma core_edge_rich (P : Finset Plane) (s K r : ℝ) (C : Finset P)
    (hK : (C.card : ℝ)^r ≤ K) (x y : P)
    (hxy : (planarFibers P s).edge K C x y) :
    (x.val,y.val) ∈ richPairs (planeSubset P C) r := by
  obtain ⟨e,⟨hs,hsize⟩,hsrc,hy⟩ := hxy
  have hxC : x ∈ C := hsrc ▸ hs
  have hyC := (Finset.mem_inter.mp hy).2
  have hyT := (Finset.mem_inter.mp hy).1
  have hne : x ≠ y := by
    intro hh
    exact (planarFibers P s).no_loop e (hsrc ▸ hh ▸ hyT)
  have hsrc' : e.val.1=x.val := congrArg Subtype.val hsrc
  apply Finset.mem_filter.mpr
  refine ⟨Finset.mem_product.mpr ⟨Finset.mem_image.mpr ⟨x,hxC,rfl⟩,
    Finset.mem_image.mpr ⟨y,hyC,rfl⟩⟩,?_,?_⟩
  · exact fun hh => hne (Subtype.ext hh)
  · rw [planeSubset_card]
    have hc := Finset.card_le_card (restricted_targets_subset P s C e y hyT)
    rw [Finset.card_image_of_injective _ Subtype.val_injective,hsrc'] at hc
    have hc' : ((planarFibers P s).size C e : ℝ) ≤ k (planeSubset P C) x.val y.val := by
      exact_mod_cast hc
    exact hK.trans ((le_of_lt hsize).trans hc')

end WeakPinned

namespace WeakPinned
open scoped BigOperators

lemma subtype_pair_injective (P : Finset Plane) :
    Function.Injective (fun xy : P × P => (xy.1.val,xy.2.val)) := by
  intro x y h
  apply Prod.ext <;> apply Subtype.ext
  · exact congrArg Prod.fst h
  · exact congrArg Prod.snd h

lemma core_edge_card (P : Finset Plane) (s K r : ℝ) (C : Finset P)
    (hK : (C.card : ℝ)^r ≤ K) :
    ((planarFibers P s).edgeSet K C).card ≤ (richPairs (planeSubset P C) r).card := by
  rw [← Finset.card_image_of_injective _ (subtype_pair_injective P)]
  apply Finset.card_le_card
  intro z hz
  obtain ⟨xy,he,hval⟩ := Finset.mem_image.mp hz
  subst z
  exact core_edge_rich P s K r C hK xy.1 xy.2 (Finset.mem_filter.mp he).2

lemma core_score_bound (P : Finset Plane) (s K r : ℝ) (C : Finset P)
    (hK0 : 0 ≤ K) (hK : (C.card : ℝ)^r ≤ K) (hn : 2 ≤ C.card) :
    (planarFibers P s).score K C ≤ F C.card r*(C.card : ℝ)*((C.card : ℝ)-1) := by
  have hQ := fraction_le_F (planeSubset P C) r (by simpa [planeSubset_card] using hn)
  have hpos : 0 < (C.card : ℝ)*((C.card : ℝ)-1) := by
    have hh : (2:ℝ) ≤ C.card := by exact_mod_cast hn
    nlinarith
  rw [pairFraction,planeSubset_card,div_le_iff₀ hpos] at hQ
  calc
    _ ≤ (((planarFibers P s).edgeSet K C).card : ℝ) := (planarFibers P s).score_le_edgeSet K hK0 C
    _ ≤ ((richPairs (planeSubset P C) r).card : ℝ) := by exact_mod_cast core_edge_card P s K r C hK
    _ ≤ _ := by simpa only [mul_assoc] using hQ

lemma initial_edge_image (P : Finset Plane) (s K : ℝ) (hK : K < (P.card : ℝ)^s) :
    ((planarFibers P s).edgeSet K Finset.univ).image (fun xy : P × P => (xy.1.val,xy.2.val)) =
      richPairs P s := by
  ext xy
  constructor
  · intro h
    obtain ⟨⟨x,y⟩,hxy,rfl⟩ := Finset.mem_image.mp h
    obtain ⟨e,_,hsrc,hy⟩ := (Finset.mem_filter.mp hxy).2
    have hyT := (Finset.mem_inter.mp hy).1
    have hsrc' : e.val.1=x.val := congrArg Subtype.val hsrc
    have hr : dist y.val e.val.1=e.val.2 := (planar_target_iff P s e y).mp hyT
    have hne : x.val ≠ y.val := by
      intro hh
      rw [hsrc',hh,dist_self] at hr
      exact (index_radius_pos P s e).ne hr
    apply Finset.mem_filter.mpr
    refine ⟨Finset.mem_product.mpr ⟨x.property,y.property⟩,hne,?_⟩
    have hc := planar_fiber_card P s e
    have heq : ((planarFibers P s).targets e).image Subtype.val=distanceFiber P x.val y.val := by
      ext z
      constructor
      · intro hz
        obtain ⟨w,hw,rfl⟩ := Finset.mem_image.mp hz
        have hd := (planar_target_iff P s e w).mp hw
        rw [hsrc'] at hd hr
        apply Finset.mem_filter.mpr
        refine ⟨Finset.mem_erase.mpr ⟨?_,w.property⟩,hd.trans hr.symm⟩
        intro hh
        rw [hh,dist_self] at hd
        exact (index_radius_pos P s e).ne hd
      · intro hz
        obtain ⟨hz,hd⟩ := Finset.mem_filter.mp hz
        have hzP := (Finset.mem_erase.mp hz).2
        refine Finset.mem_image.mpr ⟨⟨z,hzP⟩,?_,rfl⟩
        apply (planar_target_iff P s e _).mpr
        simpa [hsrc'] using hd.trans (by simpa [hsrc'] using hr)
    have hcard : ((planarFibers P s).targets e).card=k P x.val y.val := by
      rw [← Finset.card_image_of_injective _ Subtype.val_injective,heq]
      rfl
    simpa only [hcard] using hc
  · intro hxy
    obtain ⟨hP,hne,hk⟩ := Finset.mem_filter.mp hxy
    obtain ⟨hx,hy⟩ := Finset.mem_product.mp hP
    let x : P := ⟨xy.1,hx⟩
    let y : P := ⟨xy.2,hy⟩
    let e : fiberIndices P s := ⟨(xy.1,dist xy.2 xy.1),Finset.mem_image.mpr ⟨xy,hxy,rfl⟩⟩
    refine Finset.mem_image.mpr ⟨(x,y),Finset.mem_filter.mpr ⟨Finset.mem_univ _,?_⟩,rfl⟩
    refine ⟨e,⟨Finset.mem_univ _,?_⟩,rfl,Finset.mem_inter.mpr ⟨?_,Finset.mem_univ _⟩⟩
    · simpa only [Core.Fibers.size,Finset.inter_univ] using hK.trans_le (planar_fiber_card P s e)
    · exact (planar_target_iff P s e y).mpr rfl

lemma initial_edge_card (P : Finset Plane) (s K : ℝ) (hK : K < (P.card : ℝ)^s) :
    ((planarFibers P s).edgeSet K Finset.univ).card=(richPairs P s).card := by
  rw [← Finset.card_image_of_injective _ (subtype_pair_injective P),initial_edge_image P s K hK]

lemma initial_score_lower (P : Finset Plane) (s K : ℝ) (hK : K < (P.card : ℝ)^s) :
    (richPairs P s).card-K*(Fintype.card (fiberIndices P s) : ℝ) ≤
      (planarFibers P s).score K Finset.univ := by
  have hh := (planarFibers P s).score_univ_lower K
  rw [(planarFibers P s).sum_sizes_le_edgeSet_univ K (fun e => hK.trans_le (planar_fiber_card P s e)),
    initial_edge_card P s K hK] at hh
  exact hh

lemma index_card_bound (P : Finset Plane) (s K : ℝ) (hK : K < (P.card : ℝ)^s) :
    (Fintype.card (fiberIndices P s) : ℝ)*(P.card : ℝ)^s ≤ (richPairs P s).card := by
  have hh := (planarFibers P s).number_fibers ((P.card : ℝ)^s) K hK (planar_fiber_card P s)
  simpa only [initial_edge_card P s K hK] using hh

end WeakPinned

namespace WeakPinned
open scoped BigOperators

lemma initial_score_rate (P : Finset Plane) (s K ρ : ℝ)
    (hρ : 0 ≤ ρ) (hK : K < (P.card : ℝ)^s) (hKL : K ≤ ρ*(P.card : ℝ)^s) :
    (richPairs P s).card-ρ*((P.card : ℝ)*((P.card : ℝ)-1)) ≤
      (planarFibers P s).score K Finset.univ := by
  have hf := index_card_bound P s K hK
  have hc : ((richPairs P s).card : ℝ) ≤ (P.card : ℝ)*((P.card : ℝ)-1) := by
    by_cases hn : 1 ≤ P.card
    · have hh := richPairs_card_le P s
      have hc' : ((richPairs P s).card : ℝ) ≤ (P.card*(P.card-1) : ℕ) := by exact_mod_cast hh
      simpa only [Nat.cast_mul,Nat.cast_sub hn,Nat.cast_one] using hc'
    · have hz : P.card=0 := by omega
      have hzero : (richPairs P s).card=0 := by
        have hh := richPairs_card_le P s
        rw [hz] at hh
        simpa using hh
      simp [hz,hzero]
  have hi0 : 0 ≤ (Fintype.card (fiberIndices P s) : ℝ) := Nat.cast_nonneg _
  have h1 := mul_le_mul_of_nonneg_right hKL hi0
  have h2 := mul_le_mul_of_nonneg_left hf hρ
  have h3 := mul_le_mul_of_nonneg_left hc hρ
  have h4 := initial_score_lower P s K hK
  nlinarith

theorem finite_extremal_core (P : Finset Plane) (s r K θ η : ℝ) (m₀ : ℕ)
    (hn : 2 ≤ P.card) (hm0 : 2 ≤ m₀) (hm : m₀ < P.card)
    (hη : 0 < η) (hK0 : 0 ≤ K) (hK : K < (P.card : ℝ)^s)
    (hloss : K ≤ (η/8)*(P.card : ℝ)^s)
    (hinit : θ-η/8 ≤ pairFraction P s)
    (hboundary : (m₀ : ℝ)*((m₀ : ℝ)-1) ≤ (P.card : ℝ)*((P.card : ℝ)-1)/2)
    (hthreshold : ∀ m : ℕ, m₀ ≤ m → m ≤ P.card → (m : ℝ)^r ≤ K)
    (hext : ∀ m : ℕ, m₀ ≤ m → m ≤ P.card → F m r ≤ θ+η/8) :
    ∃ C : Finset P, m₀ < C.card ∧
      (θ-η)*(C.card : ℝ)*((C.card : ℝ)-1) ≤ ((planarFibers P s).edgeSet K C).card ∧
      (((planarFibers P s).edgeSet K C).card : ℝ) ≤ (θ+η/8)*(C.card : ℝ)*((C.card : ℝ)-1) ∧
      (∀ x ∈ C, 2*(θ-η)*((C.card : ℝ)-1) ≤ (planarFibers P s).degree K C x) := by
  let G := planarFibers P s
  let A : ℝ := (P.card : ℝ)*((P.card : ℝ)-1)
  have hA : 0 < A := by
    have hh : (2:ℝ) ≤ P.card := by exact_mod_cast hn
    dsimp [A]
    nlinarith
  have hinit' : (θ-η/8)*A ≤ (richPairs P s).card := by
    simpa only [pairFraction,A,le_div_iff₀ hA] using hinit
  have hscore := initial_score_rate P s K (η/8) (by positivity) hK hloss
  have hscore' : (θ-η/4)*A ≤ G.score K Finset.univ := by
    change (richPairs P s).card-η/8*A ≤ G.score K Finset.univ at hscore
    nlinarith
  have hobj : 3*η/4*A ≤ G.objective K (θ-η) Finset.univ := by
    simp only [Core.Fibers.objective,Core.Fibers.penalty,Finset.card_univ,Fintype.card_coe]
    unfold A at hscore' ⊢
    nlinarith
  obtain ⟨C,hC,hge,hdeg⟩ := G.exists_core K (θ-η) (θ+η/8) hK0 m₀
    (by simpa using hm) (fun C hCm => by
      have hc := core_score_bound P s K r C hK0 (hCm ▸ hthreshold m₀ le_rfl (le_of_lt hm)) (by omega)
      rw [hCm] at hc
      have hmR : (1:ℝ) ≤ m₀ := by exact_mod_cast (show 1 ≤ m₀ by omega)
      have he := mul_le_mul_of_nonneg_right (hext m₀ le_rfl (le_of_lt hm))
        (mul_nonneg (Nat.cast_nonneg m₀) (sub_nonneg.mpr hmR))
      dsimp [G]
      nlinarith) (by
      have hh := mul_le_mul_of_nonneg_left hboundary (show 0 ≤ 9*η/8 by positivity)
      change _ < G.objective K (θ-η) Finset.univ
      unfold A at hobj
      have hηA := mul_pos hη hA
      unfold A at hηA
      nlinarith)
  have hCn : C.card ≤ P.card := by simpa using Finset.card_le_univ C
  have hCm : m₀ ≤ C.card := le_of_lt hC
  have hC1 : (1:ℝ) ≤ C.card := by exact_mod_cast (show 1 ≤ C.card by omega)
  have hprod : 0 ≤ (C.card : ℝ)*((C.card : ℝ)-1) := mul_nonneg (Nat.cast_nonneg _) (sub_nonneg.mpr hC1)
  have hscore0 : (θ-η)*(C.card : ℝ)*((C.card : ℝ)-1) ≤ G.score K C := by
    have hh : 0 ≤ G.objective K (θ-η) Finset.univ := (le_of_lt (by positivity : 0 < 3*η/4*A)).trans hobj
    unfold Core.Fibers.objective Core.Fibers.penalty at hge hh
    linarith
  have hedge := core_edge_card P s K r C (hthreshold C.card hCm hCn)
  have hQ := fraction_le_F (planeSubset P C) r (by simpa [planeSubset_card] using (show 2 ≤ C.card by omega))
  rw [pairFraction,planeSubset_card] at hQ
  have hp : 0 < (C.card : ℝ)*((C.card : ℝ)-1) := by
    have h2 : (2:ℝ) ≤ C.card := by exact_mod_cast (show 2 ≤ C.card by omega)
    nlinarith
  rw [div_le_iff₀ hp] at hQ
  have he := mul_le_mul_of_nonneg_right (hext C.card hCm hCn) hprod
  refine ⟨C,hC,hscore0.trans (G.score_le_edgeSet K hK0 C),?_,hdeg⟩
  have he' : (((planarFibers P s).edgeSet K C).card : ℝ) ≤ (richPairs (planeSubset P C) r).card := by exact_mod_cast hedge
  nlinarith

end WeakPinned

end
end
end
end
end
end
end
end

end OAI

-- Source module OAI.Geometry.PinnedDistances.UniformCore

namespace OAI

universe u1 u2

section
noncomputable section
open NumberField
open scoped BigOperators
noncomputable section
open MeasureTheory
open scoped Topology
noncomputable section
open MeasureTheory
open scoped Topology ENNReal
noncomputable section
open MeasureTheory NumberField
open scoped BigOperators
noncomputable section
open scoped BigOperators
open MeasureTheory
noncomputable section
open Filter
open scoped Topology
noncomputable section
open scoped BigOperators

namespace WeakPinned.Core.Fibers
open scoped BigOperators
variable {V : Type u1} {I : Type u2} [Fintype V] [Fintype I] [DecidableEq V]
variable (G : Fibers V I)

def retained (D : Finset V) (Q : I → Prop) [DecidablePred Q] : Fibers V I where
  source := G.source
  targets e := if Q e then G.targets e ∩ D else ∅
  no_loop e := by
    split_ifs
    · exact fun h => G.no_loop e (Finset.mem_inter.mp h).1
    · simp
  disjoint e f hef hs := by
    apply Finset.disjoint_left.mpr
    intro y hy hf
    by_cases he : Q e <;> by_cases hh : Q f
    · simp only [he,hh,if_pos] at hy hf
      exact (Finset.disjoint_left.mp (G.disjoint e f hef hs))
        (Finset.mem_inter.mp hy).1 (Finset.mem_inter.mp hf).1
    all_goals simp [he,hh] at hy hf

lemma retained_card (D : Finset V) (Q : I → Prop) [DecidablePred Q] :
    (((G.retained D Q).edgeSet (-1) D).card : ℝ) =
      ∑ e, if Q e ∧ G.source e ∈ D then (G.size D e : ℝ) else 0 := by
  rw [edgeSet_card]
  apply Finset.sum_congr rfl
  intro e _
  have hsize : (G.retained D Q).size D e = if Q e then G.size D e else 0 := by
    by_cases hq : Q e <;> simp [size,retained,hq]
  have ha : (G.retained D Q).active (-1) D e ↔ G.source e ∈ D := by
    change (G.source e ∈ D ∧ (-1:ℝ)<((G.retained D Q).size D e : ℝ)) ↔ _
    have hh : (-1:ℝ)<((G.retained D Q).size D e : ℝ) := by have hh := Nat.cast_nonneg (α:=ℝ) ((G.retained D Q).size D e); linarith
    simp [hh]
  simp only [ha,hsize]
  by_cases hq : Q e <;> by_cases hs : G.source e ∈ D <;> simp [hq,hs]

end WeakPinned.Core.Fibers

namespace WeakPinned
open scoped BigOperators

def heavyFiber (P : Finset Plane) (s K lam : ℝ) (C D : Finset P)
    (e : fiberIndices P s) : Prop :=
  (planarFibers P s).active K C e ∧
    lam*((planarFibers P s).size C e : ℝ) ≤ (planarFibers P s).size D e

instance (P : Finset Plane) (s K lam : ℝ) (C D : Finset P) :
    DecidablePred (heavyFiber P s K lam C D) := Classical.decPred _

lemma heavySubset_edge_rich (P : Finset Plane) (s K lam r : ℝ) (C D : Finset P)
    (hlam : 0 ≤ lam) (hK : (D.card : ℝ)^r ≤ lam*K) (x y : P)
    (hxy : ((planarFibers P s).retained D (heavyFiber P s K lam C D)).edge (-1) D x y) :
    (x.val,y.val) ∈ richPairs (planeSubset P D) r := by
  obtain ⟨e,ha,hsrc,hy⟩ := hxy
  have hxD : x ∈ D := hsrc ▸ ha.1
  have hyD := (Finset.mem_inter.mp hy).2
  have hyT := (Finset.mem_inter.mp hy).1
  change y ∈ (if heavyFiber P s K lam C D e then (planarFibers P s).targets e ∩ D else ∅) at hyT
  split_ifs at hyT with he
  · obtain ⟨hactive,hheavy⟩ := he
    have hsz : (D.card : ℝ)^r ≤ ((planarFibers P s).size D e : ℝ) :=
      hK.trans ((mul_le_mul_of_nonneg_left (le_of_lt hactive.2) hlam).trans hheavy)
    have hyT' := (Finset.mem_inter.mp hyT).1
    have hsrc' : e.val.1=x.val := congrArg Subtype.val hsrc
    have hne : x.val ≠ y.val := by
      intro hh
      have hd := (planar_target_iff P s e y).mp hyT'
      rw [hsrc',hh,dist_self] at hd
      exact (index_radius_pos P s e).ne hd
    apply Finset.mem_filter.mpr
    refine ⟨Finset.mem_product.mpr ⟨Finset.mem_image.mpr ⟨x,hxD,rfl⟩,
      Finset.mem_image.mpr ⟨y,hyD,rfl⟩⟩,hne,?_⟩
    rw [planeSubset_card]
    have hc := Finset.card_le_card (restricted_targets_subset P s D e y hyT')
    rw [Finset.card_image_of_injective _ Subtype.val_injective,hsrc'] at hc
    exact hsz.trans (by exact_mod_cast hc)
  · simp at hyT

theorem heavySubset_count (P : Finset Plane) (s K lam r : ℝ) (C D : Finset P)
    (hlam : 0 ≤ lam) (hK : (D.card : ℝ)^r ≤ lam*K) :
    (∑ e, if heavyFiber P s K lam C D e ∧ (planarFibers P s).source e ∈ D
      then ((planarFibers P s).size D e : ℝ) else 0) ≤
      (richPairs (planeSubset P D) r).card := by
  rw [← (planarFibers P s).retained_card]
  suffices h : (((planarFibers P s).retained D (heavyFiber P s K lam C D)).edgeSet (-1) D).card ≤
      (richPairs (planeSubset P D) r).card by exact_mod_cast h
  rw [← Finset.card_image_of_injective _ (subtype_pair_injective P)]
  apply Finset.card_le_card
  intro z hz
  obtain ⟨xy,he,rfl⟩ := Finset.mem_image.mp hz
  exact heavySubset_edge_rich P s K lam r C D hlam hK xy.1 xy.2 (Finset.mem_filter.mp he).2

end WeakPinned

namespace WeakPinned
open Filter
open scoped Topology

def Theta (s : ℝ) : ℝ := limsup (fun n : ℕ => F n s) atTop

lemma F_bdd (s : ℝ) : IsBoundedUnder (· ≤ ·) atTop (fun n : ℕ => F n s) :=
  isBoundedUnder_of_eventually_le (Eventually.of_forall (fun n => F_le_one n s))
lemma F_cobdd (s : ℝ) : IsCoboundedUnder (· ≤ ·) atTop (fun n : ℕ => F n s) :=
  isCoboundedUnder_le_of_le atTop (fun n => F_nonneg n s)

lemma Theta_nonneg (s : ℝ) : 0 ≤ Theta s := by
  have hh := limsup_le_limsup (f:=atTop) (u:=fun _ : ℕ => (0:ℝ)) (v:=fun n => F n s)
    (Eventually.of_forall (fun n => F_nonneg n s)) (isCoboundedUnder_le_of_le atTop (fun _ => le_refl (0:ℝ))) (F_bdd s)
  change 0 ≤ limsup (fun n : ℕ => F n s) atTop
  simpa only [limsup_const] using hh

lemma Theta_antitone : Antitone Theta := by
  intro s t hst
  exact limsup_le_limsup (Eventually.of_forall (fun n => F_antitone n hst)) (F_cobdd t) (F_bdd s)

lemma Theta_eq_zero_of_one_le {s : ℝ} (hs : 1 ≤ s) : Theta s=0 := by
  simp [Theta,F_eq_zero_of_one_le _ hs]

lemma tendsto_F_of_Theta_zero {s : ℝ} (hs : Theta s=0) : Tendsto (fun n : ℕ => F n s) atTop (𝓝 0) := by
  apply tendsto_order.mpr
  constructor
  · intro a ha
    exact Eventually.of_forall (fun n => ha.trans_le (F_nonneg n s))
  · intro a ha
    exact eventually_lt_of_limsup_lt (by change Theta s < a; simpa [hs] using ha) (F_bdd s)

def criticalExponent : ℝ := sSup {s : ℝ | 0 < s ∧ 0 < Theta s}

lemma positive_exponents_bdd : BddAbove {s : ℝ | 0 < s ∧ 0 < Theta s} := by
  refine ⟨1,?_⟩
  intro s hs
  by_contra hn
  have hz := Theta_eq_zero_of_one_le (le_of_lt (lt_of_not_ge hn))
  linarith [hs.2]

lemma failed_main_nonempty (h : ¬ MainStatement) : {s : ℝ | 0 < s ∧ 0 < Theta s}.Nonempty := by
  by_contra hn
  apply h
  intro s hs
  apply tendsto_F_of_Theta_zero
  have hnp : ¬0 < Theta s := fun hp => hn ⟨s,hs,hp⟩
  exact le_antisymm (le_of_not_gt hnp) (Theta_nonneg s)

lemma critical_pos (h : ¬ MainStatement) : 0 < criticalExponent := by
  obtain ⟨s,hs,hθ⟩ := failed_main_nonempty h
  exact hs.trans_le (le_csSup positive_exponents_bdd ⟨hs,hθ⟩)

lemma critical_le_one (h : ¬ MainStatement) : criticalExponent ≤ 1 :=
  csSup_le (failed_main_nonempty h) (fun s hs => by
    by_contra hn
    have hz := Theta_eq_zero_of_one_le (le_of_lt (lt_of_not_ge hn))
    linarith [hs.2])

lemma Theta_pos_below_critical (h : ¬ MainStatement) {s : ℝ} (hs : s < criticalExponent) : 0 < Theta s := by
  obtain ⟨t,ht,hst⟩ := exists_lt_of_lt_csSup (failed_main_nonempty h) hs
  exact ht.2.trans_le (Theta_antitone (le_of_lt hst))

lemma Theta_zero_above_critical (h : ¬ MainStatement) {s : ℝ} (hs : criticalExponent < s) : Theta s=0 := by
  apply le_antisymm _ (Theta_nonneg s)
  by_contra hn
  have hp : 0 < Theta s := lt_of_not_ge hn
  have hs0 := (critical_pos h).trans hs
  have hh : s ≤ criticalExponent := le_csSup positive_exponents_bdd ⟨hs0,hp⟩
  linarith

theorem extremal_parameters (h : ¬ MainStatement) :
    ∃ c s γ : ℝ, 0 < c ∧ c < criticalExponent/3 ∧
      max c ((1-c)*criticalExponent) < s ∧ s < criticalExponent ∧
      c < γ ∧ γ < s ∧ ContinuousAt Theta s ∧ 0 < Theta s := by
  let c := criticalExponent/4
  have hp := critical_pos h
  have h1 := critical_le_one h
  have hc0 : 0 < c := by dsimp [c]; linarith
  have hc3 : c < criticalExponent/3 := by dsimp [c]; linarith
  have hcm : c < criticalExponent := by dsimp [c]; linarith
  have hm : (1-c)*criticalExponent < criticalExponent := by nlinarith
  have hmax : max c ((1-c)*criticalExponent) < criticalExponent := max_lt hcm hm
  have hd := (Theta_antitone.countable_not_continuousAt).dense_compl ℝ
  obtain ⟨s,hs,hr⟩ := hd.exists_mem_open isOpen_Ioo (Set.nonempty_Ioo.mpr hmax)
  have hcs : c < s := (le_max_left _ _).trans_lt hr.1
  refine ⟨c,s,(c+s)/2,hc0,hc3,hr.1,hr.2,?_,?_,?_,Theta_pos_below_critical h hr.2⟩
  · linarith
  · linarith
  · simpa only [Set.mem_compl_iff,Set.mem_ofPred_eq,not_not] using hs

lemma extremal_subsequence (s : ℝ) :
    ∃ N : ℕ → ℕ, Tendsto N atTop atTop ∧ Tendsto (fun i => F (N i) s) atTop (𝓝 (Theta s)) := by
  obtain ⟨N,hN,hT⟩ := exists_seq_tendsto_limsup (F_cobdd s) (F_bdd s)
  exact ⟨N,hT,hN⟩

end WeakPinned

namespace WeakPinned
open Filter
open scoped Topology

def cutoff (s : ℝ) (N : ℕ) : ℝ := (N : ℝ)^s/Real.log N

lemma eventual_power_below_cutoff {s r : ℝ} (hrs : r < s) :
    ∀ᶠ N : ℕ in atTop, (N : ℝ)^r ≤ cutoff s N := by
  have ho := (isLittleO_log_rpow_atTop (sub_pos.mpr hrs)).bound (show (0:ℝ)<1 by norm_num)
  have hn : Tendsto (fun N : ℕ => (N : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  filter_upwards [hn.eventually ho,hn.eventually (eventually_gt_atTop 1)] with N hN hp
  have hlog : 0 < Real.log N := Real.log_pos hp
  have hpow : 0 ≤ (N : ℝ)^(s-r) := Real.rpow_nonneg (by linarith) _
  simp only [Real.norm_eq_abs,abs_of_nonneg hlog.le,abs_of_nonneg hpow,one_mul] at hN
  unfold cutoff
  apply (le_div_iff₀ hlog).mpr
  calc
    (N : ℝ)^r*Real.log N ≤ (N : ℝ)^r*(N : ℝ)^(s-r) :=
      mul_le_mul_of_nonneg_left hN (Real.rpow_nonneg (by linarith) _)
    _ = (N : ℝ)^s := by rw [← Real.rpow_add (by linarith : (0:ℝ)<N)]; congr 1; ring

lemma eventual_cutoff_loss (s η : ℝ) (hη : 0 < η) :
    ∀ᶠ N : ℕ in atTop, 0 ≤ cutoff s N ∧ cutoff s N < (N : ℝ)^s ∧
      cutoff s N ≤ (η/8)*(N : ℝ)^s := by
  have hn : Tendsto (fun N : ℕ => (N : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have hl := Real.tendsto_log_atTop.comp hn
  filter_upwards [hl.eventually (eventually_gt_atTop (max 1 (8/η))),
    hn.eventually (eventually_gt_atTop 1)] with N hlog hN
  have hlog1 : 1 < Real.log N := (le_max_left _ _).trans_lt hlog
  have hlogη : 8/η < Real.log N := (le_max_right _ _).trans_lt hlog
  have hp : 0 < (N : ℝ)^s := Real.rpow_pos_of_pos (by linarith) _
  have hi : (1:ℝ)/Real.log N ≤ η/8 := by
    apply (div_le_iff₀ (by linarith : 0 < Real.log N)).mpr
    have hh : 8 < Real.log N*η := (div_lt_iff₀ hη).mp hlogη
    nlinarith
  refine ⟨div_nonneg hp.le (by linarith),?_,?_⟩
  · exact (div_lt_iff₀ (by linarith : 0 < Real.log N)).mpr (by nlinarith)
  · unfold cutoff
    calc
      (N : ℝ)^s/Real.log N = (1/Real.log N)*(N : ℝ)^s := by ring
      _ ≤ (η/8)*(N : ℝ)^s := mul_le_mul_of_nonneg_right hi hp.le

lemma continuous_left_tail {s γ ε : ℝ} (hγ : γ < s) (hε : 0 < ε)
    (hs : ContinuousAt Theta s) :
    ∃ r : ℝ, γ < r ∧ r < s ∧ ∃ m₁ : ℕ, ∀ m : ℕ, m₁ ≤ m → F m r ≤ Theta s+ε := by
  obtain ⟨δ,hδ,hcont⟩ := Metric.continuousAt_iff.mp hs (ε/2) (by linarith)
  obtain ⟨r,hrlo,hrhi⟩ := exists_between (show max γ (s-δ) < s by exact max_lt hγ (by linarith))
  have hγr : γ < r := (le_max_left _ _).trans_lt hrlo
  have hdist : dist r s < δ := by
    rw [Real.dist_eq,abs_of_neg (sub_neg.mpr hrhi)]
    have hh := (le_max_right γ (s-δ)).trans_lt hrlo
    linarith
  have ht : Theta r < Theta s+ε := by
    have hh := (abs_lt.mp (show |Theta r-Theta s| < ε/2 from by simpa only [Real.dist_eq] using hcont hdist)).2
    linarith
  obtain ⟨m₁,hm⟩ := eventually_atTop.mp (eventually_lt_of_limsup_lt ht (F_bdd r))
  exact ⟨r,hγr,hrhi,m₁,fun m hm₁ => (hm m hm₁).le⟩

lemma half_boundary (N : ℕ) (hN : 4 ≤ N) :
    let m₀ := (N+1)/2
    2 ≤ m₀ ∧ m₀ < N ∧
      (m₀ : ℝ)*((m₀ : ℝ)-1) ≤ (N : ℝ)*((N : ℝ)-1)/2 := by
  dsimp
  have hm : 2 ≤ (N+1)/2 := by omega
  have hlt : (N+1)/2 < N := by omega
  refine ⟨hm,hlt,?_⟩
  have h2 : 2*((N+1)/2) ≤ N+1 := by omega
  have h2R : (2:ℝ)*((N+1)/2 : ℕ) ≤ (N : ℝ)+1 := by exact_mod_cast h2
  have hNR : (4:ℝ) ≤ N := by exact_mod_cast hN
  have hmR : (2:ℝ) ≤ ((N+1)/2 : ℕ) := by exact_mod_cast hm
  nlinarith

theorem arbitrarily_large_core {s γ : ℝ} (hγ : 0 < γ) (hγs : γ < s)
    (hs : ContinuousAt Theta s) (η : ℝ) (hη : 0 < η) (M : ℕ) :
    ∃ (P : Finset Plane) (C : Finset P), M < C.card ∧
      (P.card+1)/2 < C.card ∧ (C.card : ℝ)^γ ≤ cutoff s P.card ∧
      (Theta s-η)*(C.card : ℝ)*((C.card : ℝ)-1) ≤ ((planarFibers P s).edgeSet (cutoff s P.card) C).card ∧
      (((planarFibers P s).edgeSet (cutoff s P.card) C).card : ℝ) ≤
        (Theta s+η/8)*(C.card : ℝ)*((C.card : ℝ)-1) ∧
      (∀ x ∈ C, 2*(Theta s-η)*((C.card : ℝ)-1) ≤
        (planarFibers P s).degree (cutoff s P.card) C x) := by
  obtain ⟨r,hγr,hrs,m₁,hm₁⟩ := continuous_left_tail hγs (show 0 < η/8 by positivity) hs
  obtain ⟨N,hN,hF⟩ := extremal_subsequence s
  have hlarge : ∀ᶠ i in atTop, 4+2*M+2*m₁ ≤ N i := hN.eventually (eventually_ge_atTop _)
  have happrox : ∀ᶠ i in atTop, Theta s-η/8 ≤ F (N i) s :=
    (hF.eventually_const_lt (by linarith : Theta s-η/8 < Theta s)).mono (fun _ h => h.le)
  obtain ⟨i,hi,hcut,hpow,hinit⟩ := (hlarge.and ((hN.eventually (eventual_cutoff_loss s η hη)).and
    ((hN.eventually (eventual_power_below_cutoff hrs)).and happrox))).exists
  obtain ⟨P,hP,hPF⟩ := F_attained (N i) (by omega) s
  have hn : 4 ≤ P.card := by omega
  obtain ⟨hm0,hm,hbd⟩ := half_boundary P.card hn
  have hm1 : m₁ ≤ (P.card+1)/2 := by omega
  have hη8 := hcut.2.2
  have hpowP : (P.card : ℝ)^r ≤ cutoff s P.card := by simpa [hP] using hpow
  have hthreshold : ∀ m : ℕ, (P.card+1)/2 ≤ m → m ≤ P.card → (m : ℝ)^r ≤ cutoff s P.card := by
    intro m _ hmP
    exact (Real.rpow_le_rpow (Nat.cast_nonneg m) (by exact_mod_cast hmP) (by linarith)).trans hpowP
  obtain ⟨C,hC,hlo,hhi,hdeg⟩ := finite_extremal_core P s r (cutoff s P.card) (Theta s) η ((P.card+1)/2)
    (by omega) hm0 hm hη (by simpa [hP] using hcut.1) (by simpa [hP] using hcut.2.1)
    (by simpa [hP] using hη8) (by simpa [hPF] using hinit) hbd hthreshold
    (fun m hm _ => hm₁ m (hm1.trans hm))
  have hCn : C.card ≤ P.card := by simpa using Finset.card_le_univ C
  have hCpos : (1:ℝ) ≤ C.card := by exact_mod_cast (show 1 ≤ C.card by omega)
  refine ⟨P,C,by omega,hC,?_,hlo,hhi,hdeg⟩
  exact (Real.rpow_le_rpow_of_exponent_le hCpos hγr.le).trans
    (hthreshold C.card hC.le hCn)

end WeakPinned

namespace WeakPinned
open scoped BigOperators

lemma restricted_size_lt_card (P : Finset Plane) (s : ℝ) (D : Finset P)
    (e : fiberIndices P s) (hs : (planarFibers P s).source e ∈ D) :
    (planarFibers P s).size D e < D.card := by
  have hh : (planarFibers P s).targets e ∩ D ⊆ D.erase ((planarFibers P s).source e) := by
    intro y hy
    obtain ⟨hyT,hyD⟩ := Finset.mem_inter.mp hy
    refine Finset.mem_erase.mpr ⟨?_,hyD⟩
    intro he
    subst y
    exact (planarFibers P s).no_loop e hyT
  have hc := Finset.card_le_card hh
  rw [Finset.card_erase_of_mem hs] at hc
  have hp := Finset.card_pos.mpr ⟨_,hs⟩
  change (planarFibers P s).size D e ≤ D.card-1 at hc
  omega

lemma heavySubset_zero (P : Finset Plane) (s K lam : ℝ) (C D : Finset P)
    (hlam : 0 ≤ lam) (hsmall : (D.card : ℝ) ≤ lam*K) :
    (∑ e, if heavyFiber P s K lam C D e ∧ (planarFibers P s).source e ∈ D
      then ((planarFibers P s).size D e : ℝ) else 0) = 0 := by
  apply Finset.sum_eq_zero
  intro e _
  rw [if_neg]
  rintro ⟨⟨ha,hh⟩,hs⟩
  have hk := mul_le_mul_of_nonneg_left (le_of_lt ha.2) hlam
  have hm : ((planarFibers P s).size D e : ℝ) < D.card := by
    exact_mod_cast restricted_size_lt_card P s D e hs
  linarith

theorem heavySubset_uniform (P : Finset Plane) (s K lam r B : ℝ) (C D : Finset P)
    (hlam : 0 ≤ lam) (hB : 0 ≤ B) (m₁ : ℕ) (hm1 : 2 ≤ m₁)
    (hT : (m₁ : ℝ) ≤ lam*K)
    (hthreshold : (D.card : ℝ)^r ≤ lam*K)
    (hext : ∀ m : ℕ, m₁ ≤ m → m ≤ P.card → F m r ≤ B) :
    (∑ e, if heavyFiber P s K lam C D e ∧ (planarFibers P s).source e ∈ D
      then ((planarFibers P s).size D e : ℝ) else 0) ≤
      B*(D.card : ℝ)*((D.card : ℝ)-1) := by
  by_cases hm : D.card < m₁
  · have hDm : (D.card : ℝ) ≤ m₁ := by exact_mod_cast hm.le
    rw [heavySubset_zero P s K lam C D hlam (hDm.trans hT)]
    by_cases hzero : D.card=0
    · simp [hzero]
    · have hh : (1:ℝ) ≤ D.card := by exact_mod_cast (show 1 ≤ D.card by omega)
      positivity
  · have hmge : m₁ ≤ D.card := by omega
    have hDn : D.card ≤ P.card := by simpa using Finset.card_le_univ D
    have hh : (2:ℝ) ≤ D.card := by exact_mod_cast hm1.trans hmge
    have hp : 0 < (D.card : ℝ)*((D.card : ℝ)-1) := by nlinarith
    have hf := fraction_le_F (planeSubset P D) r (by simpa [planeSubset_card] using hm1.trans hmge)
    rw [pairFraction,planeSubset_card,div_le_iff₀ hp] at hf
    have hc := heavySubset_count P s K lam r C D hlam hthreshold
    have he := mul_le_mul_of_nonneg_right (hext D.card hmge hDn) hp.le
    nlinarith

lemma eventual_power_below_logsquare {s r : ℝ} (hrs : r < s) :
    ∀ᶠ N : ℕ in Filter.atTop,
      (N : ℝ)^r ≤ cutoff s N / Real.log N := by
  have ho := (isLittleO_log_rpow_rpow_atTop (2:ℝ) (sub_pos.mpr hrs)).bound (show (0:ℝ)<1 by norm_num)
  have hn : Filter.Tendsto (fun N : ℕ => (N : ℝ)) Filter.atTop Filter.atTop := tendsto_natCast_atTop_atTop
  filter_upwards [hn.eventually ho,hn.eventually (Filter.eventually_gt_atTop 1)] with N hN hp
  have hlog : 0 < Real.log N := Real.log_pos hp
  have hpow : 0 ≤ (N : ℝ)^(s-r) := Real.rpow_nonneg (by linarith) _
  simp only [Real.norm_eq_abs,Real.rpow_two,one_mul,abs_of_nonneg (sq_nonneg (Real.log (N : ℝ))),abs_of_nonneg hpow] at hN
  unfold cutoff
  rw [div_div]
  apply (le_div_iff₀ (mul_pos hlog hlog)).mpr
  calc
    (N : ℝ)^r*(Real.log N*Real.log N) ≤ (N : ℝ)^r*(N : ℝ)^(s-r) := by
      apply mul_le_mul_of_nonneg_left _ (Real.rpow_nonneg (by linarith) _)
      nlinarith
    _ = (N : ℝ)^s := by rw [← Real.rpow_add (by linarith : (0:ℝ)<N)]; congr 1; ring

end WeakPinned

namespace WeakPinned
open Filter
open scoped Topology BigOperators

def heavyCount (P : Finset Plane) (s K lam : ℝ) (C D : Finset P) : ℝ :=
  ∑ e, if heavyFiber P s K lam C D e ∧ (planarFibers P s).source e ∈ D
    then ((planarFibers P s).size D e : ℝ) else 0

structure PreparedCore (s γ c η : ℝ) (P : Finset Plane) (C : Finset P) : Prop where
  card_two : 2 ≤ C.card
  half : (P.card+1)/2 < C.card
  large_fiber : (C.card : ℝ)^γ ≤ cutoff s P.card
  lower : (Theta s-η)*(C.card : ℝ)*((C.card : ℝ)-1) ≤
    ((planarFibers P s).edgeSet (cutoff s P.card) C).card
  upper : (((planarFibers P s).edgeSet (cutoff s P.card) C).card : ℝ) ≤
    (Theta s+η/8)*(C.card : ℝ)*((C.card : ℝ)-1)
  degree : ∀ x ∈ C, 2*(Theta s-η)*((C.card : ℝ)-1) ≤
    (planarFibers P s).degree (cutoff s P.card) C x
  subset : ∀ D : Finset P,
    heavyCount P s (cutoff s P.card) (1/Real.log C.card) C D ≤
      (Theta s+η)*(D.card : ℝ)*((D.card : ℝ)-1)
  small : ∀ D : Finset P, (D.card : ℝ) ≤ (C.card : ℝ)^(1-c) →
    heavyCount P s (cutoff s P.card) (1/Real.log C.card) C D ≤
      η*(D.card : ℝ)*((D.card : ℝ)-1)

lemma choose_above_critical (hfail : ¬ MainStatement) {s c : ℝ}
    (hc : c < 1) (hsc : (1-c)*criticalExponent < s) :
    ∃ t : ℝ, criticalExponent < t ∧ (1-c)*t < s ∧ 0 < t := by
  have hp : 0 < 1-c := by linarith
  have hb : criticalExponent < s/(1-c) := (lt_div_iff₀ hp).mpr (by nlinarith)
  obtain ⟨t,ht,hst⟩ := exists_between hb
  refine ⟨t,ht,?_,(critical_pos hfail).trans ht⟩
  have hh := (lt_div_iff₀ hp).mp hst
  nlinarith

lemma log_cutoff_comparison {N n : ℕ} {s : ℝ} (hn : 2 ≤ n) (hnN : n ≤ N) :
    cutoff s N / Real.log N ≤ (1/Real.log n)*cutoff s N := by
  have hnr : (1:ℝ)<n := by exact_mod_cast (show 1<n by omega)
  have hlog := Real.log_pos hnr
  have hlogs : Real.log n ≤ Real.log N := Real.log_le_log (by linarith) (by exact_mod_cast hnN)
  calc
    cutoff s N / Real.log N ≤ cutoff s N / Real.log n := by
      apply div_le_div_of_nonneg_left _ hlog hlogs
      exact div_nonneg (Real.rpow_nonneg (Nat.cast_nonneg N) _) (hlog.le.trans hlogs)
    _ = (1/Real.log n)*cutoff s N := by ring

theorem arbitrarily_large_prepared (hfail : ¬ MainStatement) {s γ c : ℝ}
    (hγ : 0 < γ) (hγs : γ < s) (_hc : 0 < c) (hc1 : c < 1)
    (hsc : (1-c)*criticalExponent < s) (hs : ContinuousAt Theta s)
    (η : ℝ) (hη : 0 < η) (M : ℕ) :
    ∃ (P : Finset Plane) (C : Finset P), M < C.card ∧ PreparedCore s γ c η P C := by
  obtain ⟨r,hγr,hrs,m₁,hm₁⟩ := continuous_left_tail hγs hη hs
  obtain ⟨t,ht,hst,ht0⟩ := choose_above_critical hfail hc1 hsc
  obtain ⟨m₂,hm₂⟩ := eventually_atTop.mp
    ((tendsto_F_of_Theta_zero (Theta_zero_above_critical hfail ht)).eventually_lt_const hη)
  let m := max 2 (max m₁ m₂)
  have hm2 : 2 ≤ m := le_max_left _ _
  have hmr : m₁ ≤ m := (le_max_left _ _).trans (le_max_right _ _)
  have hmt : m₂ ≤ m := (le_max_right _ _).trans (le_max_right _ _)
  have hr0 : 0 < r := hγ.trans hγr
  have hbig : ∀ᶠ N : ℕ in atTop, (m : ℝ) ≤ (N : ℝ)^r :=
    ((tendsto_rpow_atTop hr0).comp tendsto_natCast_atTop_atTop).eventually (eventually_ge_atTop _)
  obtain ⟨N₀,hN₀⟩ := eventually_atTop.mp
    (hbig.and ((eventual_power_below_logsquare hrs).and (eventual_power_below_logsquare hst)))
  obtain ⟨P,C,hC,hhalf,hpow,hlo,hhi,hdeg⟩ :=
    arbitrarily_large_core hγ hγs hs η hη (max (max M N₀) 2)
  have hn : 2 ≤ C.card := by omega
  have hCn : C.card ≤ P.card := by simpa using Finset.card_le_univ C
  have hg : N₀ ≤ P.card := by omega
  obtain ⟨hbigP,hpr,hpt⟩ := hN₀ P.card hg
  have hcomp := log_cutoff_comparison (s:=s) hn hCn
  have hlam : 0 ≤ 1/Real.log (C.card : ℝ) := by
    have hh := Real.log_pos (show (1:ℝ)<C.card by exact_mod_cast (show 1<C.card by omega))
    positivity
  have hT : (m : ℝ) ≤ (1/Real.log (C.card : ℝ))*cutoff s P.card := hbigP.trans (hpr.trans hcomp)
  refine ⟨P,C,by omega,hn,hhalf,hpow,hlo,hhi,hdeg,?_,?_⟩
  · intro D
    have hDn : D.card ≤ P.card := by simpa using Finset.card_le_univ D
    have hDP : (D.card : ℝ)^r ≤ (P.card : ℝ)^r :=
      Real.rpow_le_rpow (Nat.cast_nonneg _) (by exact_mod_cast hDn) hr0.le
    exact heavySubset_uniform P s (cutoff s P.card) (1/Real.log C.card) r (Theta s+η) C D hlam
      (by linarith [Theta_nonneg s]) m hm2 hT (hDP.trans (hpr.trans hcomp))
      (fun j hj _ => hm₁ j (hmr.trans hj))
  · intro D hD
    have hDP : (D.card : ℝ)^t ≤ (P.card : ℝ)^((1-c)*t) := by
      calc
        (D.card : ℝ)^t ≤ ((C.card : ℝ)^(1-c))^t :=
          Real.rpow_le_rpow (Nat.cast_nonneg _) hD ht0.le
        _ = (C.card : ℝ)^((1-c)*t) := (Real.rpow_mul (Nat.cast_nonneg _) _ _).symm
        _ ≤ (P.card : ℝ)^((1-c)*t) :=
          Real.rpow_le_rpow (Nat.cast_nonneg _) (by exact_mod_cast hCn) (by positivity)
    exact heavySubset_uniform P s (cutoff s P.card) (1/Real.log C.card) t η C D hlam hη.le
      m hm2 hT (hDP.trans (hpt.trans hcomp)) (fun j hj _ => (hm₂ j (hmt.trans hj)).le)

end WeakPinned

end
end
end
end
end
end
end
end

end OAI

-- Source module OAI.Geometry.PinnedDistances.IncomingFibers

namespace OAI

universe u1 u2 u3 u4 u5 u6 u7 u8

section
noncomputable section
open NumberField
open scoped BigOperators
noncomputable section
open MeasureTheory
open scoped Topology
noncomputable section
open MeasureTheory
open scoped Topology ENNReal
noncomputable section
open MeasureTheory NumberField
open scoped BigOperators
noncomputable section
open scoped BigOperators
open MeasureTheory
noncomputable section
open Filter
open scoped Topology
noncomputable section
open scoped BigOperators

namespace WeakPinned.Core.Fibers
open scoped BigOperators
variable {V : Type u1} {I : Type u2} [Fintype V] [Fintype I] [DecidableEq V]
variable (G : Fibers V I)

def edges : Finset (V × V) := G.edgeSet (-1) Finset.univ

def edgeCount : ℝ := G.edges.card

omit [Fintype I] in
lemma active_univ_neg_one (e : I) : G.active (-1) Finset.univ e := by
  refine ⟨Finset.mem_univ _,?_⟩
  have h := Nat.cast_nonneg (α:=ℝ) (G.size Finset.univ e)
  linarith

lemma edgeCount_eq : G.edgeCount = ∑ e, ((G.targets e).card : ℝ) := by
  unfold edgeCount edges
  rw [edgeSet_card]
  simp [G.active_univ_neg_one,size]


end WeakPinned.Core.Fibers

namespace WeakPinned.Core.Fibers
open scoped BigOperators
variable {V : Type u3} {I : Type u4} [Fintype V] [Fintype I] [DecidableEq V]
variable (G : Fibers V I)

abbrev Active (K : ℝ) (C : Finset V) := {e : I // G.active K C e}

instance (K : ℝ) (C : Finset V) : Fintype (G.Active K C) := by
  classical
  exact Fintype.ofFinite _

def onCore (K : ℝ) (C : Finset V) : Fibers C (G.Active K C) where
  source e := ⟨G.source e.val,e.property.1⟩
  targets e := Finset.univ.filter (fun y : C => y.val ∈ G.targets e.val)
  no_loop e := by simpa using G.no_loop e.val
  disjoint e f hef hs := by
    apply Finset.disjoint_left.mpr
    intro y hye hyf
    have hne : e.val ≠ f.val := fun h => hef (Subtype.ext h)
    have hs' : G.source e.val=G.source f.val := congrArg Subtype.val hs
    exact Finset.disjoint_left.mp (G.disjoint _ _ hne hs')
      (Finset.mem_filter.mp hye).2 (Finset.mem_filter.mp hyf).2

omit [Fintype V] [Fintype I] in
lemma onCore_targets (K : ℝ) (C : Finset V) (e : G.Active K C) :
    ((G.onCore K C).targets e).image Subtype.val=G.targets e.val ∩ C := by
  ext y
  simp only [onCore,Finset.mem_image,Finset.mem_filter,Finset.mem_univ,true_and,Finset.mem_inter]
  constructor
  · rintro ⟨z,hz,rfl⟩; exact ⟨hz,z.property⟩
  · rintro ⟨hy,hC⟩; exact ⟨⟨y,hC⟩,hy,rfl⟩

omit [Fintype V] [Fintype I] in
lemma onCore_size (K : ℝ) (C : Finset V) (e : G.Active K C) :
    ((G.onCore K C).targets e).card=G.size C e.val := by
  rw [← Finset.card_image_of_injective _ Subtype.val_injective,G.onCore_targets,size]

omit [Fintype I] in
omit [Fintype V] in
lemma onCore_edge (K : ℝ) (C : Finset V) (x y : C) :
    (G.onCore K C).edge (-1) Finset.univ x y ↔ G.edge K C x.val y.val := by
  simp only [edge,active_univ_neg_one,true_and,Finset.mem_inter,Finset.mem_univ,and_true]
  constructor
  · rintro ⟨e,hs,hy⟩
    refine ⟨e.val,e.property,congrArg Subtype.val hs,?_⟩
    exact ⟨(Finset.mem_filter.mp hy).2,y.property⟩
  · rintro ⟨e,ha,hs,hy⟩
    exact ⟨⟨e,ha⟩,Subtype.ext hs,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hy.1⟩⟩

omit [Fintype I] in
lemma onCore_edges_image (K : ℝ) (C : Finset V) :
    ((G.onCore K C).edges).image (fun xy : C × C => (xy.1.val,xy.2.val))=G.edgeSet K C := by
  ext xy
  simp only [edges,edgeSet,Finset.mem_image,Finset.mem_filter,Finset.mem_univ,true_and]
  constructor
  · rintro ⟨⟨x,y⟩,hxy,rfl⟩
    exact (G.onCore_edge K C x y).mp hxy
  · intro hxy
    obtain ⟨e,ha,hs,hy⟩ := hxy
    have hxC : xy.1 ∈ C := hs ▸ ha.1
    have hyC : xy.2 ∈ C := (Finset.mem_inter.mp hy).2
    refine ⟨(⟨xy.1,hxC⟩,⟨xy.2,hyC⟩),?_,rfl⟩
    exact (G.onCore_edge K C _ _).mpr ⟨e,ha,hs,hy⟩

omit [Fintype I] in
lemma onCore_card (K : ℝ) (C : Finset V) :
    ((G.onCore K C).edges).card=(G.edgeSet K C).card := by
  rw [← G.onCore_edges_image]
  apply (Finset.card_image_of_injective _ _).symm
  intro a b h
  exact Prod.ext (Subtype.ext (congrArg Prod.fst h)) (Subtype.ext (congrArg Prod.snd h))

omit [Fintype I] in
lemma onCore_degree (K : ℝ) (C : Finset V) (x : C) :
    (G.onCore K C).degree (-1) Finset.univ x=G.degree K C x.val := by
  simp only [degree,G.onCore_edge]
  have hsum (f : V → ℝ) (hf : ∀ y, y ∉ C → f y=0) : (∑ y : C, f y.val)=∑ y, f y := by
    rw [Finset.sum_coe_sort]
    apply Finset.sum_subset (Finset.subset_univ _) (fun y _ hy => hf y hy)
  simp only [← Finset.sum_boole,← Finset.sum_add_distrib]
  apply hsum (fun y => (if G.edge K C x.val y then 1 else 0)+(if G.edge K C y x.val then 1 else 0))
  intro y hy
  have h1 : ¬ G.edge K C x.val y := by
    rintro ⟨e,ha,hs,he⟩
    exact hy (Finset.mem_inter.mp he).2
  have h2 : ¬ G.edge K C y x.val := by
    rintro ⟨e,ha,hs,he⟩
    exact hy (hs ▸ ha.1)
  simp [h1,h2]

end WeakPinned.Core.Fibers

namespace WeakPinned.Core.Fibers
open scoped BigOperators
variable {V : Type u5} {I : Type u6} [Fintype V] [Fintype I] [DecidableEq V]
variable (G : Fibers V I)

omit [Fintype V] [Fintype I] in
lemma onCore_size_subset (K : ℝ) (C : Finset V) (D : Finset C) (e : G.Active K C) :
    (G.onCore K C).size D e=G.size (D.image Subtype.val) e.val := by
  unfold size
  rw [← Finset.card_image_of_injective _ Subtype.val_injective]
  congr 1
  ext y
  simp only [Finset.mem_image,Finset.mem_inter]
  constructor
  · rintro ⟨z,⟨hz,hd⟩,rfl⟩
    exact ⟨(Finset.mem_filter.mp hz).2,⟨z,hd,rfl⟩⟩
  · rintro ⟨hy,z,hz,rfl⟩
    exact ⟨z,⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _,hy⟩,hz⟩,rfl⟩

def heavyCount (lam : ℝ) (D : Finset V) : ℝ :=
  ∑ e, if lam*((G.targets e).card : ℝ) ≤ (G.size D e : ℝ) ∧ G.source e ∈ D
    then (G.size D e : ℝ) else 0

omit [Fintype V] in
lemma onCore_heavyCount (K lam : ℝ) (C : Finset V) (D : Finset C) :
    (G.onCore K C).heavyCount lam D =
      ∑ e, if G.active K C e ∧ lam*(G.size C e : ℝ) ≤ (G.size (D.image Subtype.val) e : ℝ) ∧
        G.source e ∈ D.image Subtype.val then (G.size (D.image Subtype.val) e : ℝ) else 0 := by
  classical
  unfold heavyCount
  simp_rw [G.onCore_size_subset,G.onCore_size]
  have hs (e : G.Active K C) : (G.onCore K C).source e ∈ D ↔ G.source e.val ∈ D.image Subtype.val := by
    constructor
    · intro h; exact Finset.mem_image.mpr ⟨_,h,rfl⟩
    · intro h
      obtain ⟨y,hy,he⟩ := Finset.mem_image.mp h
      have hh : y=(G.onCore K C).source e := Subtype.ext he
      simpa only [hh] using hy
  simp_rw [hs]
  rw [← Finset.sum_subtype (p:=G.active K C) (Finset.univ.filter (G.active K C)) (by simp)
    (fun e => if lam*(G.size C e : ℝ) ≤ (G.size (D.image Subtype.val) e : ℝ) ∧
      G.source e ∈ D.image Subtype.val then (G.size (D.image Subtype.val) e : ℝ) else 0), Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro e _
  by_cases he : G.active K C e <;> simp [he]

end WeakPinned.Core.Fibers

namespace WeakPinned
open scoped BigOperators
open WeakPinned.Core

abbrev coreGraph (P : Finset Plane) (s : ℝ) (C : Finset P) :=
  (planarFibers P s).onCore (cutoff s P.card) C

lemma coreGraph_heavy (P : Finset Plane) (s lam : ℝ) (C : Finset P) (D : Finset C) :
    (coreGraph P s C).heavyCount lam D = heavyCount P s (cutoff s P.card) lam C (D.image Subtype.val) := by
  rw [(planarFibers P s).onCore_heavyCount]
  unfold heavyCount heavyFiber
  apply Finset.sum_congr rfl
  intro e _
  simp only [and_assoc]

structure PreparedGraph (V : Type u7) (I : Type u8) [Fintype V] [Fintype I] [DecidableEq V]
    (G : Fibers V I) (θ γ c η : ℝ) : Prop where
  card_ge : 2 ≤ Fintype.card V
  lower : (θ-η)*(Fintype.card V : ℝ)*((Fintype.card V : ℝ)-1) ≤ G.edgeCount
  upper : G.edgeCount ≤ (θ+η/8)*(Fintype.card V : ℝ)*((Fintype.card V : ℝ)-1)
  degree : ∀ x, 2*(θ-η)*((Fintype.card V : ℝ)-1) ≤ G.degree (-1) Finset.univ x
  fiber : ∀ e, (Fintype.card V : ℝ)^γ < ((G.targets e).card : ℝ)
  subset : ∀ D, G.heavyCount (1/Real.log (Fintype.card V : ℝ)) D ≤ (θ+η)*(D.card : ℝ)*((D.card : ℝ)-1)
  small : ∀ D, (D.card : ℝ) ≤ (Fintype.card V : ℝ)^(1-c) →
    G.heavyCount (1/Real.log (Fintype.card V : ℝ)) D ≤ η*(D.card : ℝ)*((D.card : ℝ)-1)

lemma PreparedCore.graph {s γ c η : ℝ} {P : Finset Plane} {C : Finset P}
    (h : PreparedCore s γ c η P C) :
    PreparedGraph C ((planarFibers P s).Active (cutoff s P.card) C) (coreGraph P s C) (Theta s) γ c η := by
  have hn : Fintype.card C=C.card := Fintype.card_coe C
  have he : (coreGraph P s C).edgeCount = ((planarFibers P s).edgeSet (cutoff s P.card) C).card := by
    unfold Core.Fibers.edgeCount
    rw [(planarFibers P s).onCore_card]
  refine ⟨by simpa only [hn] using h.card_two,?_,?_,?_,?_,?_,?_⟩
  · simpa only [he,hn] using h.lower
  · simpa only [he,hn] using h.upper
  · intro x
    simpa only [hn,(planarFibers P s).onCore_degree] using h.degree x.val x.property
  · intro e
    rw [(planarFibers P s).onCore_size,hn]
    exact h.large_fiber.trans_lt e.property.2
  · intro D
    rw [hn,coreGraph_heavy]
    simpa only [Finset.card_image_of_injective _ Subtype.val_injective] using h.subset (D.image Subtype.val)
  · intro D hD
    rw [hn,coreGraph_heavy]
    have hc : (D.image Subtype.val).card=D.card := Finset.card_image_of_injective _ Subtype.val_injective
    simpa only [hc] using h.small (D.image Subtype.val) (by simpa only [hc,hn] using hD)

theorem arbitrarily_large_graph (hfail : ¬ MainStatement) {s γ c : ℝ}
    (hγ : 0<γ) (hγs : γ<s) (hc : 0<c) (hc1 : c<1)
    (hsc : (1-c)*criticalExponent<s) (hs : ContinuousAt Theta s)
    (η : ℝ) (hη : 0<η) (M : ℕ) :
    ∃ (P : Finset Plane) (C : Finset P), M<C.card ∧
      PreparedGraph C ((planarFibers P s).Active (cutoff s P.card) C) (coreGraph P s C) (Theta s) γ c η := by
  obtain ⟨P,C,hM,hC⟩ := arbitrarily_large_prepared hfail hγ hγs hc hc1 hsc hs η hη M
  exact ⟨P,C,hM,hC.graph⟩

end WeakPinned

end
end
end
end
end
end
end
end

end OAI

-- Source module OAI.Geometry.PinnedDistances.ArithmeticSequence

namespace OAI

universe u1 u2 u3 u4 u5 u6 u7 u8 u9 u10 u11

section
noncomputable section
namespace WeakPinned
open Filter
open scoped Topology BigOperators

theorem graph_sequence_of_failure (hfail : ¬ MainStatement) :
    ∃ c s γ : ℝ, 0<c ∧ c<γ ∧ γ<s ∧ s<1 ∧ 0<Theta s ∧
      ∃ (P : ℕ → Finset Plane) (C : ∀ j, Finset (P j)),
        (∀ j, j<(C j).card) ∧
        ∀ j, PreparedGraph (C j) ((planarFibers (P j) s).Active (cutoff s (P j).card) (C j))
          (coreGraph (P j) s (C j)) (Theta s) γ c (Theta s/(j+2)) := by
  classical
  obtain ⟨c,s,γ,hc,hc3,hcs,hs,hcγ,hγs,hct,hθ⟩ := extremal_parameters hfail
  have hcrit := critical_le_one hfail
  have hsc : (1-c)*criticalExponent<s := (le_max_right _ _).trans_lt hcs
  have hc1 : c<1 := by linarith
  have hγ0 : 0<γ := hc.trans hcγ
  have hex (j : ℕ) := arbitrarily_large_graph hfail hγ0 hγs hc hc1 hsc hct
    (Theta s/(j+2)) (div_pos hθ (by positivity)) j
  choose P C hC hG using hex
  exact ⟨c,s,γ,hc,hcγ,hγs,hs.trans_le hcrit,hθ,P,C,hC,hG⟩

end WeakPinned

noncomputable section

namespace WeakPinned.Transfer
open MvPolynomial

theorem equations {ι : Type u1} [Finite ι]
    (S : Set (MvPolynomial ι ℚ)) (x : ι → ℂ)
    (hx : ∀ p ∈ S, aeval x p = 0) :
    ∃ y : ι → AlgebraicClosure ℚ, ∀ p ∈ S, aeval y p = 0 := by
  let I : Ideal (MvPolynomial ι ℚ) := vanishingIdeal ℚ {x}
  have hI : I ≠ ⊤ := by
    intro h
    have h1 : (1 : MvPolynomial ι ℚ) ∈ I := by rw [h]; trivial
    have hz := (mem_vanishingIdeal_singleton_iff x 1).mp h1
    simp at hz
  obtain ⟨M, hM, hIM⟩ := Ideal.exists_le_maximal I hI
  obtain ⟨y, hy⟩ := eq_vanishingIdeal_singleton_of_isMaximal (AlgebraicClosure ℚ) hM
  refine ⟨y, fun p hp => ?_⟩
  apply (mem_vanishingIdeal_singleton_iff y p).mp
  rw [← hy]
  exact hIM ((mem_vanishingIdeal_singleton_iff x p).mpr (hx p hp))

theorem equations_and_inequations {ι : Type u2} [Finite ι]
    (S : Set (MvPolynomial ι ℚ)) (T : Finset (MvPolynomial ι ℚ)) (x : ι → ℂ)
    (hx : ∀ p ∈ S, aeval x p = 0) (hT : ∀ p ∈ T, aeval x p ≠ 0) :
    ∃ y : ι → AlgebraicClosure ℚ,
      (∀ p ∈ S, aeval y p = 0) ∧ (∀ p ∈ T, aeval y p ≠ 0) := by
  let q : MvPolynomial ι ℚ := ∏ p ∈ T, p
  let r : MvPolynomial (Option ι) ℚ := X none * rename some q - 1
  let S' : Set (MvPolynomial (Option ι) ℚ) := (rename some) '' S ∪ {r}
  let x' : Option ι → ℂ := fun j => j.elim (aeval x q)⁻¹ x
  have hq : aeval x q ≠ 0 := by
    simpa [q] using Finset.prod_ne_zero_iff.mpr hT
  have hl (p : MvPolynomial ι ℚ) : aeval x' (rename some p) = aeval x p := by
    simp [aeval_rename, Function.comp_def, x']
  have hx' : ∀ p ∈ S', aeval x' p = 0 := by
    intro p hp
    rcases hp with ⟨p, hp, rfl⟩ | rfl
    · rw [hl]
      exact hx p hp
    · simp [r, hl, x', hq]
  obtain ⟨y', hy'⟩ := equations S' x' hx'
  let y : ι → AlgebraicClosure ℚ := fun i => y' (some i)
  have hl' (p : MvPolynomial ι ℚ) : aeval y' (rename some p) = aeval y p := by
    simp [aeval_rename, Function.comp_def, y]
  refine ⟨y, ?_, ?_⟩
  · intro p hp
    rw [← hl']
    exact hy' _ (Or.inl ⟨p, hp, rfl⟩)
  · have hr := hy' r (Or.inr rfl)
    have hq' : aeval y q ≠ 0 := by
      intro hz
      simp [r, hl', hz] at hr
    have hprod : (∏ p ∈ T, aeval y p) ≠ 0 := by simpa [q] using hq'
    exact Finset.prod_ne_zero_iff.mp hprod

theorem numberField_pattern {ι : Type u3} [Finite ι]
    (S : Set (MvPolynomial ι ℚ)) (T : Finset (MvPolynomial ι ℚ)) (x : ι → ℂ)
    (hx : ∀ p ∈ S, aeval x p = 0) (hT : ∀ p ∈ T, aeval x p ≠ 0) :
    ∃ K : IntermediateField ℚ (AlgebraicClosure ℚ), NumberField K ∧
      ∃ y : ι → K, (∀ p ∈ S, aeval y p = 0) ∧ (∀ p ∈ T, aeval y p ≠ 0) := by
  obtain ⟨y, hy, hTy⟩ := equations_and_inequations S T x hx hT
  let K := IntermediateField.adjoin ℚ (Set.range y)
  have : Finite (Set.range y) := (Set.finite_range y).to_subtype
  have : Algebra.IsAlgebraic ℚ (AlgebraicClosure ℚ) := AlgebraicClosure.isAlgebraic ℚ
  have : Algebra.IsIntegral ℚ (AlgebraicClosure ℚ) := Algebra.IsAlgebraic.isIntegral
  have hfd : FiniteDimensional ℚ K :=
    IntermediateField.finiteDimensional_adjoin (fun z _ => Algebra.IsIntegral.isIntegral z)
  have hnf : NumberField K := { to_charZero := inferInstance, to_finiteDimensional := hfd }
  let z : ι → K := fun i => ⟨y i, IntermediateField.subset_adjoin ℚ (Set.range y) ⟨i, rfl⟩⟩
  have he (p : MvPolynomial ι ℚ) : K.val (aeval z p) = aeval y p :=
    comp_aeval_apply z K.val p
  refine ⟨K, hnf, z, ?_, ?_⟩
  · intro p hp
    apply K.val.injective
    change K.val (aeval z p) = K.val 0
    rw [he, map_zero, hy p hp]
  · intro p hp hz
    apply hTy p hp
    rw [← he, hz, map_zero]

theorem numberField_zero_pattern {ι : Type u4} [Finite ι]
    (T : Finset (MvPolynomial ι ℚ)) (x : ι → ℂ) :
    ∃ K : IntermediateField ℚ (AlgebraicClosure ℚ), NumberField K ∧
      ∃ y : ι → K, ∀ p ∈ T, aeval y p = 0 ↔ aeval x p = 0 := by
  classical
  let S : Set (MvPolynomial ι ℚ) := {p | p ∈ T ∧ aeval x p = 0}
  let U := T.filter (fun p => aeval x p ≠ 0)
  obtain ⟨K, hK, y, hy, hUy⟩ := numberField_pattern S U x
    (fun _ hp => hp.2) (fun p hp => (Finset.mem_filter.mp hp).2)
  refine ⟨K, hK, y, fun p hp => ⟨?_, ?_⟩⟩
  · intro h
    by_contra h'
    exact hUy p (Finset.mem_filter.mpr ⟨hp, h'⟩) h
  · intro h
    exact hy p ⟨hp, h⟩

abbrev Plane := EuclideanSpace ℝ (Fin 2)

abbrev Variables (ι : Type u5) := Option (Bool × ι)

def secondCoord (b : Bool) (z : Plane) : ℂ :=
  if b then ⟨z 0, -z 1⟩ else ⟨z 0, z 1⟩

def complexAssignment {ι : Type u6} (x : ι → Plane) : Variables ι → ℂ :=
  fun j => j.elim Complex.I (fun bi => secondCoord bi.1 (x bi.2))

def distancePoly {ι : Type u7} (a b : ι) : MvPolynomial (Variables ι) ℚ :=
  (X (some (false, a)) - X (some (false, b))) *
  (X (some (true, a)) - X (some (true, b)))

lemma eval_distancePoly {ι : Type u8} (x : ι → Plane) (a b : ι) :
    aeval (complexAssignment x) (distancePoly a b) = ((dist (x a) (x b)) ^ 2 : ℝ) := by
  simp only [distancePoly, map_mul, map_sub, aeval_X, complexAssignment,
    Option.elim_some, secondCoord, Bool.false_eq_true, reduceIte]
  rw [EuclideanSpace.dist_sq_eq]
  simp only [Fin.sum_univ_two, Real.dist_eq, sq_abs]
  apply Complex.ext <;> simp [-Complex.ofReal_pow] <;> ring

theorem planar_factor_model {ι : Type u9} [Finite ι]
    (x : ι → Plane) (hx : Function.Injective x) :
    ∃ K : IntermediateField ℚ (AlgebraicClosure ℚ), NumberField K ∧
      ∃ (ii : K) (Z₁ Z₂ : ι → K), ii ^ 2 = -1 ∧
        Function.Injective Z₁ ∧ Function.Injective Z₂ ∧
        ∀ a b c d, (Z₁ a - Z₁ b) * (Z₂ a - Z₂ b) =
          (Z₁ c - Z₁ d) * (Z₂ c - Z₂ d) ↔ dist (x a) (x b) = dist (x c) (x d) := by
  classical
  let := Fintype.ofFinite ι
  let D := @distancePoly ι
  let root : MvPolynomial (Variables ι) ℚ := X none ^ 2 + 1
  let pairs := Finset.univ.image (fun t : ι × ι => D t.1 t.2)
  let quadruples := Finset.univ.image (fun t : (ι × ι) × (ι × ι) =>
    D t.1.1 t.1.2 - D t.2.1 t.2.2)
  let T := pairs ∪ quadruples ∪ {root}
  obtain ⟨K, hK, y, hy⟩ := numberField_zero_pattern T (complexAssignment x)
  let Z₁ : ι → K := fun a => y (some (false, a))
  let Z₂ : ι → K := fun a => y (some (true, a))
  have he (a b : ι) : aeval y (D a b) = (Z₁ a - Z₁ b) * (Z₂ a - Z₂ b) := by
    simp [D, distancePoly, Z₁, Z₂]
  have hp (a b : ι) : D a b ∈ T := by
    apply Finset.mem_union.mpr
    left
    apply Finset.mem_union.mpr
    left
    exact Finset.mem_image.mpr ⟨(a,b), Finset.mem_univ _, rfl⟩
  have h0 (a b : ι) : (Z₁ a - Z₁ b) * (Z₂ a - Z₂ b) = 0 ↔ a = b := by
    rw [← he, hy _ (hp a b), eval_distancePoly]
    simp [hx.eq_iff]
  have hdist (a b c d : ι) : D a b - D c d ∈ T := by
    apply Finset.mem_union.mpr
    left
    apply Finset.mem_union.mpr
    right
    exact Finset.mem_image.mpr ⟨((a,b),(c,d)), Finset.mem_univ _, rfl⟩
  have hroot : y none ^ 2 + 1 = 0 := by
    have hm : root ∈ T := Finset.mem_union.mpr (Or.inr (Finset.mem_singleton_self _))
    have hc : aeval (complexAssignment x) root = 0 := by
      simp [root, complexAssignment, Complex.I_sq]
    simpa [root] using (hy root hm).mpr hc
  refine ⟨K, hK, y none, Z₁, Z₂, eq_neg_of_add_eq_zero_left hroot, ?_, ?_, ?_⟩
  · intro a b hab
    apply (h0 a b).mp
    rw [hab, sub_self, zero_mul]
  · intro a b hab
    apply (h0 a b).mp
    rw [hab, sub_self, mul_zero]
  · intro a b c d
    rw [← he, ← he]
    have h := hy _ (hdist a b c d)
    rw [map_sub, sub_eq_zero, map_sub, sub_eq_zero, eval_distancePoly,
      eval_distancePoly, Complex.ofReal_inj] at h
    exact h.trans (sq_eq_sq₀ dist_nonneg dist_nonneg)

end WeakPinned.Transfer

namespace WeakPinned
open scoped BigOperators

theorem core_arithmetic_model (P : Finset Plane) (s : ℝ) (C : Finset P)
    (hne : ∀ e, ((coreGraph P s C).targets e).Nonempty) :
    ∃ K : IntermediateField ℚ (AlgebraicClosure ℚ), NumberField K ∧
      ∃ (ii : K) (Z₁ Z₂ : C → K) (t : (planarFibers P s).Active (cutoff s P.card) C → K),
        ii^2 = -1 ∧ Function.Injective Z₁ ∧ Function.Injective Z₂ ∧
        (∀ e, t e ≠ 0) ∧
        (∀ e y, y ∈ (coreGraph P s C).targets e →
          (Z₁ ((coreGraph P s C).source e)-Z₁ y)*(Z₂ ((coreGraph P s C).source e)-Z₂ y)=t e) ∧
        (∀ a b c d : C, (Z₁ a-Z₁ b)*(Z₂ a-Z₂ b)=(Z₁ c-Z₁ d)*(Z₂ c-Z₂ d) ↔
          dist a.val.val b.val.val=dist c.val.val d.val.val) := by
  classical
  let x : C → Plane := fun a => a.val.val
  have hx : Function.Injective x := Subtype.val_injective.comp Subtype.val_injective
  obtain ⟨K,hK,ii,Z₁,Z₂,hii,h₁,h₂,hpat⟩ := Transfer.planar_factor_model x hx
  choose y hy using hne
  let G := coreGraph P s C
  let t := fun e => (Z₁ (G.source e)-Z₁ (y e))*(Z₂ (G.source e)-Z₂ (y e))
  refine ⟨K,hK,ii,Z₁,Z₂,t,hii,h₁,h₂,?_,?_,hpat⟩
  · intro e
    have hxy : G.source e ≠ y e := by intro he; exact G.no_loop e (he ▸ hy e)
    exact mul_ne_zero (sub_ne_zero.mpr (h₁.ne hxy)) (sub_ne_zero.mpr (h₂.ne hxy))
  · intro e z hz
    apply (hpat _ _ _ _).mpr
    have hz' := (Finset.mem_filter.mp hz).2
    have hy' := (Finset.mem_filter.mp (hy e)).2
    have hzdist := (planar_target_iff P s e.val z.val).mp hz'
    have hydist := (planar_target_iff P s e.val (y e).val).mp hy'
    change dist e.val.val.1 z.val.val=dist e.val.val.1 (y e).val.val
    rw [dist_comm,dist_comm e.val.val.1,hzdist,hydist]

lemma PreparedGraph.targets_nonempty {V : Type u10} {I : Type u11} [Fintype V] [Fintype I] [DecidableEq V]
    {G : Core.Fibers V I} {θ γ c η : ℝ} (h : PreparedGraph V I G θ γ c η) :
    ∀ e, (G.targets e).Nonempty := by
  intro e
  have hn : (0:ℝ)<Fintype.card V := by exact_mod_cast (show 0<Fintype.card V by have := h.card_ge; omega)
  have hh : (0:ℝ)<(G.targets e).card := (Real.rpow_pos_of_pos hn γ).trans (h.fiber e)
  exact Finset.card_pos.mp (by exact_mod_cast hh)

theorem sequence_arithmetic_model (hfail : ¬ MainStatement) :
    ∃ c s γ : ℝ, 0<c ∧ c<γ ∧ γ<s ∧ s<1 ∧ 0<Theta s ∧
      ∃ (P : ℕ → Finset Plane) (C : ∀ j, Finset (P j)),
        (∀ j, j<(C j).card) ∧
        (∀ j, PreparedGraph (C j) ((planarFibers (P j) s).Active (cutoff s (P j).card) (C j))
          (coreGraph (P j) s (C j)) (Theta s) γ c (Theta s/(j+2))) ∧
        ∀ j, ∃ K : IntermediateField ℚ (AlgebraicClosure ℚ), NumberField K ∧
          ∃ (ii : K) (Z₁ Z₂ : C j → K) (t : (planarFibers (P j) s).Active (cutoff s (P j).card) (C j) → K),
            ii^2 = -1 ∧ Function.Injective Z₁ ∧ Function.Injective Z₂ ∧
            (∀ e, t e ≠ 0) ∧
            (∀ e y, y ∈ (coreGraph (P j) s (C j)).targets e →
              (Z₁ ((coreGraph (P j) s (C j)).source e)-Z₁ y)*(Z₂ ((coreGraph (P j) s (C j)).source e)-Z₂ y)=t e) := by
  obtain ⟨c,s,γ,hc,hcγ,hγs,hs,hθ,P,C,hC,hG⟩ := graph_sequence_of_failure hfail
  refine ⟨c,s,γ,hc,hcγ,hγs,hs,hθ,P,C,hC,hG,?_⟩
  intro j
  obtain ⟨K,hK,ii,Z₁,Z₂,t,hii,h₁,h₂,ht,hfiber,_⟩ :=
    core_arithmetic_model (P j) s (C j) (hG j).targets_nonempty
  exact ⟨K,hK,ii,Z₁,Z₂,t,hii,h₁,h₂,ht,hfiber⟩

end WeakPinned

end
end
end

end OAI

-- Source module OAI.Geometry.PinnedDistances.Pins

namespace OAI

section
noncomputable section
open Filter
open scoped Topology BigOperators
namespace WeakPinned

def lightTargets (P : Finset Plane) (s : ℝ) (x : Plane) : Finset Plane :=
  (P.erase x).filter (fun y => (k P x y : ℝ) < (P.card : ℝ)^s)

def richTargets (P : Finset Plane) (s : ℝ) (x : Plane) : Finset Plane :=
  (P.erase x).filter (fun y => (P.card : ℝ)^s ≤ (k P x y : ℝ))

lemma light_card_le (P : Finset Plane) (s : ℝ) (x : Plane) :
    ((lightTargets P s x).card : ℝ) ≤ (distances P x).card * (P.card : ℝ)^s := by
  classical
  have hmap : (↑(lightTargets P s x) : Set Plane).MapsTo (fun y => dist y x) (distances P x) := by
    intro y hy
    exact Finset.mem_image_of_mem _ (Finset.mem_filter.mp hy).1
  have hcard := Finset.card_eq_sum_card_fiberwise hmap
  rw [hcard, Nat.cast_sum]
  calc
    _ ≤ ∑ r ∈ distances P x, (P.card : ℝ)^s := by
      apply Finset.sum_le_sum
      intro r _
      let D := (lightTargets P s x).filter (fun y => dist y x = r)
      by_cases hD : D.Nonempty
      · obtain ⟨y,hy⟩ := hD
        have hsub : D ⊆ distanceFiber P x y := by
          intro z hz
          obtain ⟨hzL,hzr⟩ := Finset.mem_filter.mp hz
          obtain ⟨hyL,hyr⟩ := Finset.mem_filter.mp hy
          exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hzL).1, hzr.trans hyr.symm⟩
        have hylt : (k P x y : ℝ) < (P.card : ℝ)^s :=
          (Finset.mem_filter.mp (Finset.mem_filter.mp hy).1).2
        exact (show (D.card : ℝ) ≤ (k P x y : ℝ) by exact_mod_cast Finset.card_le_card hsub).trans hylt.le
      · change (D.card : ℝ) ≤ (P.card : ℝ)^s
        rw [Finset.not_nonempty_iff_eq_empty.mp hD]
        simp only [Finset.card_empty, Nat.cast_zero]
        positivity
    _ = _ := by simp

lemma row_card_split (P : Finset Plane) (s : ℝ) (x : Plane) :
    (lightTargets P s x).card + (richTargets P s x).card = (P.erase x).card := by
  classical
  convert Finset.card_filter_add_card_filter_not (s := P.erase x)
    (fun y => (k P x y : ℝ) < (P.card : ℝ)^s) using 1
  simp [lightTargets,richTargets]

lemma rich_card_sum (P : Finset Plane) (s : ℝ) :
    ∑ x ∈ P, (richTargets P s x).card = (richPairs P s).card := by
  classical
  have hr (x : Plane) : richTargets P s x = P.filter (fun y => x ≠ y ∧ (P.card : ℝ)^s ≤ (k P x y : ℝ)) := by
    ext y
    simp only [richTargets, Finset.mem_filter, Finset.mem_erase]
    tauto
  simp only [hr, richPairs, Finset.card_eq_sum_ones, Finset.sum_filter, Finset.sum_product]

lemma bad_fraction_bound (P : Finset Plane) (ε : ℝ) (hn : 2 ≤ P.card) :
    badPinFraction P ε ≤ 2*pairFraction P (ε/2) +
      2*((P.card : ℝ)^(1-ε/2)/(P.card : ℝ)) := by
  classical
  have hn2 : (2 : ℝ) ≤ P.card := by exact_mod_cast hn
  have hn0 : (0 : ℝ) < P.card := by linarith
  have hm0 : (0 : ℝ) < (P.card : ℝ)-1 := by linarith
  have h1 : 1 ≤ P.card := by omega
  have hlight (x) (hx : x ∈ badPins P ε) :
      ((lightTargets P (ε/2) x).card : ℝ) ≤ (P.card : ℝ)^(1-ε/2) := by
    have hd := (Finset.mem_filter.mp hx).2
    calc
      _ ≤ (distances P x).card * (P.card : ℝ)^(ε/2) := light_card_le _ _ _
      _ ≤ (P.card : ℝ)^(1-ε)*(P.card : ℝ)^(ε/2) :=
        mul_le_mul_of_nonneg_right hd.le (Real.rpow_nonneg (by positivity) _)
      _ = _ := by rw [← Real.rpow_add hn0]; congr 1; ring
  have hrow (x) (hx : x ∈ badPins P ε) :
      (P.card : ℝ)-1 ≤ (richTargets P (ε/2) x).card+(P.card : ℝ)^(1-ε/2) := by
    have hxP : x ∈ P := (Finset.mem_filter.mp hx).1
    have he : ((lightTargets P (ε/2) x).card : ℝ)+(richTargets P (ε/2) x).card=(P.card : ℝ)-1 := by
      rw [← Nat.cast_add, row_card_split, Finset.card_erase_of_mem hxP, Nat.cast_sub h1]
      norm_num
    linarith [hlight x hx]
  have hsum : ((badPins P ε).card : ℝ)*((P.card : ℝ)-1) ≤
      (∑ x ∈ badPins P ε, ((richTargets P (ε/2) x).card : ℝ)) +
      (badPins P ε).card*(P.card : ℝ)^(1-ε/2) := by
    simpa only [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul] using
      Finset.sum_le_sum hrow
  have hRsum : (∑ x ∈ badPins P ε, ((richTargets P (ε/2) x).card : ℝ)) ≤
      ((richPairs P (ε/2)).card : ℝ) := by
    calc
      _ ≤ ∑ x ∈ P, ((richTargets P (ε/2) x).card : ℝ) :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) (by intros; positivity)
      _ = _ := by rw [← Nat.cast_sum, rich_card_sum]
  have hb : ((badPins P ε).card : ℝ) ≤ P.card := by
    exact_mod_cast Finset.card_le_card (Finset.filter_subset (fun x => ((distances P x).card : ℝ)<(P.card : ℝ)^(1-ε)) P)
  have hl0 : (0 : ℝ) ≤ (P.card : ℝ)^(1-ε/2) := Real.rpow_nonneg (by positivity) _
  have htotal : ((badPins P ε).card : ℝ)*((P.card : ℝ)-1) ≤
      (richPairs P (ε/2)).card+(P.card : ℝ)*(P.card : ℝ)^(1-ε/2) := by
    linarith [mul_le_mul_of_nonneg_right hb hl0]
  have hlratio : (P.card : ℝ)^(1-ε/2)/((P.card : ℝ)-1) ≤
      2*((P.card : ℝ)^(1-ε/2)/(P.card : ℝ)) := by
    rw [← mul_div_assoc, div_le_div_iff₀ hm0 hn0]
    nlinarith
  calc
    badPinFraction P ε = ((badPins P ε).card : ℝ)*((P.card : ℝ)-1)/
      ((P.card : ℝ)*((P.card : ℝ)-1)) := by unfold badPinFraction; field_simp
    _ ≤ ((richPairs P (ε/2)).card+(P.card : ℝ)*(P.card : ℝ)^(1-ε/2))/
      ((P.card : ℝ)*((P.card : ℝ)-1)) :=
      div_le_div_of_nonneg_right htotal (mul_pos hn0 hm0).le
    _ = pairFraction P (ε/2)+(P.card : ℝ)^(1-ε/2)/((P.card : ℝ)-1) := by
      unfold pairFraction
      field_simp
    _ ≤ 2*pairFraction P (ε/2)+2*((P.card : ℝ)^(1-ε/2)/(P.card : ℝ)) := by
      linarith [pairFraction_nonneg P (ε/2)]

end WeakPinned
end
end
end OAI
open Filter Finset
open scoped EuclideanGeometry

namespace LeafPort
open Filter Finset OAI.WeakPinned
open scoped Topology

lemma degree_eq {V : Type} {I : Type} [Fintype V] [Fintype I] [DecidableEq V]
    (G : Core.Fibers V I) (x : V) :
    G.degree (-1) univ x = (#{y | ∃ e, G.source e = x ∧ y ∈ G.targets e} : ℝ) +
      #{y | ∃ e, G.source e = y ∧ x ∈ G.targets e} := by
  have h (p q : V → Prop) [DecidablePred p] [DecidablePred q] (hpq : ∀ y, p y ↔ q y) :
      (#{y | p y} : ℝ) = #{y | q y} := by
    congr 2
    ext y
    simp [hpq y]
  unfold Core.Fibers.degree
  congr 1 <;> apply h <;> intro y <;>
    simp [Core.Fibers.edge, G.active_univ_neg_one]

theorem pins_of_main (hm : MainStatement) (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∀ P : Finset Plane, P.card = n →
      ∃ x ∈ P, (P.card : ℝ) ^ (1-ε) ≤ ((distances P x).card : ℝ) := by
  have hw := (tendsto_rpow_neg_atTop (half_pos hε)).comp (tendsto_natCast_atTop_atTop (R:=ℝ))
  filter_upwards [(hm (ε/2) (half_pos hε)).eventually (gt_mem_nhds (by norm_num : (0:ℝ)<1/4)),
    hw.eventually (gt_mem_nhds (by norm_num : (0:ℝ)<1/4)), eventually_ge_atTop 2] with n hf hw hn P hP
  subst n
  have hp : (0:ℝ)<P.card := by exact_mod_cast (show 0<P.card by omega)
  have hratio : (P.card:ℝ)^(1-ε/2)/(P.card:ℝ) < 1/4 := by
    rw [show 1-ε/2=1+(-(ε/2)) by ring, Real.rpow_add hp, Real.rpow_one, mul_div_cancel_left₀ _ hp.ne']
    exact hw
  by_contra h
  have hb : badPins P ε=P := Finset.filter_eq_self.mpr fun x hx => lt_of_not_ge fun hle => h ⟨x,hx,hle⟩
  have hbad := bad_fraction_bound P ε hn
  rw [badPinFraction,hb,div_self hp.ne'] at hbad
  linarith [fraction_le_F P (ε/2) hn]

theorem extraction : OMA.R_Erdos604_erdos_604_variants_katz_tardos_R1_H1_R1.H2 := by
  classical
  intro hb
  have hfail : ¬ MainStatement := by
    intro hm
    apply hb
    intro ε hε
    filter_upwards [pins_of_main hm ε hε] with n hn P hP
    obtain ⟨x, hx, h⟩ := hn P hP
    exact ⟨x, hx, by rw [← hP]; exact h⟩
  obtain ⟨c, s, γ, hc, hcγ, hγs, hs, hθ, P, C, hcard, hG, hmodels⟩ := sequence_arithmetic_model hfail
  choose L hL ii Z₁ Z₂ t hii h₁ h₂ ht0 ht using hmodels
  refine ⟨Theta s, γ, c, hθ, hc, hcγ, hγs.trans hs, fun j => C j,
    fun j => (planarFibers (P j) s).Active (cutoff s (P j).card) (C j), fun j => L j,
    fun j => inferInstance, fun j => inferInstance, fun j => inferInstance, fun j => inferInstance, hL,
    fun j => (coreGraph (P j) s (C j)).source, fun j => (coreGraph (P j) s (C j)).targets, Z₁, Z₂, t,
    fun j => (coreGraph (P j) s (C j)).no_loop, fun j => (coreGraph (P j) s (C j)).disjoint,
    fun j => ⟨h₁ j, h₂ j⟩, ht, fun j => ?_⟩
  have h := hG j
  have hn : Fintype.card (C j) = (C j).card := Fintype.card_coe (C j)
  exact ⟨by rw [hn]; exact_mod_cast hcard j, by exact_mod_cast h.card_ge,
    by rw [← Core.Fibers.edgeCount_eq]; exact h.lower,
    by rw [← Core.Fibers.edgeCount_eq]; exact h.upper,
    fun x => by rw [← degree_eq]; exact h.degree x, h.fiber, h.subset, h.small⟩

end LeafPort

theorem Erdos604_erdos_604_variants_katz_tardos_R1_H1_case2Proof : OMA.R_Erdos604_erdos_604_variants_katz_tardos_R1_H1_R1.H2 :=
  LeafPort.extraction

end OMACombCase2


theorem OMA.solution : OMA.R_Erdos604_erdos_604_variants_katz_tardos_R1.H1 :=
  OMA.R_Erdos604_erdos_604_variants_katz_tardos_R1_H1_R1.main OMACombCase1.Erdos604_erdos_604_variants_katz_tardos_R1_H1_case1Proof OMACombCase2.Erdos604_erdos_604_variants_katz_tardos_R1_H1_case2Proof
