import OMAStatements.S_mo_446869
import Mathlib.Topology.Category.Stonean.Basic
import Mathlib.Analysis.Complex.Basic

open OMA.S_mo_446869
open OnePoint Set Filter Topology

namespace OMA.P_mo_446869

theorem partialEquiv (S X : Type) [TopologicalSpace S] [TopologicalSpace X] [T2Space X] :
    Nonempty ({f : S → OnePoint X // Continuous f} ≃ ProperPartialMap S X) := by
  classical
  let extFn (p : ProperPartialMap S X) (s : S) : OnePoint X :=
    if h : s ∈ p.U then ↑(p.toFun ⟨s,h⟩) else ∞
  have cone (p : ProperPartialMap S X) : Continuous (extFn p) := by
    rw [continuous_def]
    intro V hV
    by_cases hv : ∞ ∈ V
    · let K : Set X := ((↑) ⁻¹' V : Set X)ᶜ
      have hc : IsCompact K := (isOpen_iff_of_mem hv).mp hV |>.2
      have he : extFn p ⁻¹' V = (Subtype.val '' (p.toFun ⁻¹' K))ᶜ := by
        ext s
        by_cases hs : s ∈ p.U
        · simp [extFn, hs, K]
        · simp [extFn, hs, hv, K]
      rw [he]
      exact (p.proper K hc).isOpen_compl
    · have he : extFn p ⁻¹' V = Subtype.val '' (p.toFun ⁻¹' ((↑) ⁻¹' V)) := by
        ext s
        by_cases hs : s ∈ p.U
        · simp [extFn, hs]
        · simp [extFn, hs, hv]
      rw [he]
      exact p.isOpen_U.isOpenMap_subtype_val _ (hV.preimage (continuous_coe.comp p.continuous_toFun))
  let F : ProperPartialMap S X → {f : S → OnePoint X // Continuous f} :=
    fun p => ⟨extFn p, cone p⟩
  have mem (p : ProperPartialMap S X) (s : S) : s ∈ p.U ↔ extFn p s ≠ ∞ := by
    by_cases h : s ∈ p.U <;> simp [extFn,h]
  have inj : Function.Injective F := by
    intro p q h
    have hh : extFn p = extFn q := congrArg Subtype.val h
    have hu : p.U = q.U := by
      ext s
      rw [mem p, mem q, hh]
    cases p with
    | mk U u f cf pf =>
      cases q with
      | mk V v g cg pg =>
        change U = V at hu
        subst V
        have hf : f = g := by
          funext s
          have hs := congrFun hh s.val
          exact coe_injective (by simpa [extFn, s.property] using hs)
        subst g
        rfl
  have surj : Function.Surjective F := by
    intro f
    let U : Set S := f.val ⁻¹' range ((↑) : X → OnePoint X)
    have ho : IsOpen U := isOpen_range_coe.preimage f.property
    let g (s : U) : X := Classical.choose s.property
    have hg (s : U) : (g s : OnePoint X) = f.val s.val := Classical.choose_spec s.property
    have gc : Continuous g := by
      apply isOpenEmbedding_coe.isEmbedding.continuous_iff.mpr
      convert f.property.comp continuous_subtype_val using 1
      funext s
      exact hg s
    have gp (K : Set X) (hk : IsCompact K) : IsClosed (Subtype.val '' (g ⁻¹' K)) := by
      have he : Subtype.val '' (g ⁻¹' K) = f.val ⁻¹' ((↑) '' K) := by
        ext s
        constructor
        · rintro ⟨t,ht,rfl⟩
          exact ⟨g t, ht, hg t⟩
        · rintro ⟨x,hx,he⟩
          let t : U := ⟨s, x, he⟩
          exact ⟨t, by change g t ∈ K; rwa [coe_injective ((hg t).trans he.symm)], rfl⟩
      rw [he]
      exact (isClosed_image_coe.mpr ⟨hk.isClosed,hk⟩).preimage f.property
    refine ⟨⟨U,ho,g,gc,gp⟩, Subtype.ext ?_⟩
    funext s
    by_cases hs : s ∈ U
    · simpa [F,extFn,hs] using hg ⟨s,hs⟩
    · have hn : f.val s = ∞ := notMem_range_coe_iff.mp hs
      simp [F,extFn,hs,hn]
  exact ⟨(Equiv.ofBijective F ⟨inj,surj⟩).symm⟩

abbrev Hom (X : Type) [TopologicalSpace X] :=
  PointedCondHom (pointedCondOfTop (OnePoint X) ∞) (pointedCondOfTop ℂ 0)

def evalPt {X : Type} [TopologicalSpace X] (η : Hom X) (x : OnePoint X) : ℂ :=
  (η.app Unit ⟨fun _ => x, continuous_const⟩).val ()

theorem eval_app {X S : Type} [TopologicalSpace X] [TopologicalSpace S] [CompactSpace S]
    [T2Space S] [TotallyDisconnectedSpace S] (η : Hom X)
    (h : (condOfTop (OnePoint X)).obj S) (s : S) :
    (η.app S h).val s = evalPt η (h.val s) := by
  have hn := η.natural (fun _ : Unit => s) continuous_const h
  exact (congrArg (fun a => a.val ()) hn).symm

theorem eval_zero {X : Type} [TopologicalSpace X] (η : Hom X) : evalPt η ∞ = 0 :=
  congrArg (fun a => a.val ()) (η.map_pt Unit)

theorem eval_cont {X : Type} [TopologicalSpace X] [LocallyCompactSpace X] [T2Space X]
    (η : Hom X) : Continuous (evalPt η) := by
  let Y := CompHaus.of (OnePoint X)
  let S := Y.presentation
  let p : S → OnePoint X := CompHaus.presentation.π Y
  have hc : Continuous p := (CompHaus.presentation.π Y).hom.hom.continuous
  have hs : Function.Surjective p := (CompHaus.epi_iff_surjective _).mp inferInstance
  apply (IsQuotientMap.of_surjective_continuous hs hc).continuous_iff.mpr
  convert (η.app S ⟨p,hc⟩).property using 1
  funext s
  exact (eval_app η ⟨p,hc⟩ s).symm

def toHom {X : Type} [TopologicalSpace X]
    (f : {f : OnePoint X → ℂ // Continuous f ∧ f ∞ = 0}) : Hom X where
  app S _ _ _ _ h := ⟨f.val ∘ h.val, f.property.1.comp h.property⟩
  natural _ _ _ := rfl
  map_pt _ _ _ _ _ := Subtype.ext (funext fun _ => f.property.2)

theorem homEquiv (X : Type) [TopologicalSpace X] [LocallyCompactSpace X] [T2Space X] :
    ∃ E : Hom X ≃ {f : OnePoint X → ℂ // Continuous f ∧ f ∞ = 0},
      ∀ η, (E η).val = evalPt η := by
  classical
  let E (η : Hom X) := (⟨evalPt η, eval_cont η, eval_zero η⟩ :
    {f : OnePoint X → ℂ // Continuous f ∧ f ∞ = 0})
  have left (η : Hom X) : toHom (E η) = η := by
    have he : (toHom (E η)).app = η.app := by
      funext S t c h d f
      apply Subtype.ext
      funext s
      exact (eval_app η f s).symm
    generalize toHom (E η) = ζ at he ⊢
    cases ζ
    cases η
    cases he
    rfl
  exact ⟨⟨E,toHom,left,fun f => Subtype.ext rfl⟩,fun _ => rfl⟩

theorem zeroEquiv (X : Type) [TopologicalSpace X] [T2Space X] :
    ∃ E : {f : OnePoint X → ℂ // Continuous f ∧ f ∞ = 0} ≃
      {g : X → ℂ // VanishesAtInfty X g}, ∀ f x, (E f).val x = f.val x := by
  classical
  have iff_zero (f : OnePoint X → ℂ) (h : f ∞ = 0) :
      Continuous f ↔ VanishesAtInfty X (fun x => f x) := by
    rw [OnePoint.continuous_iff, h, VanishesAtInfty, and_comm]
    apply and_congr_right
    intro _
    rw [Metric.tendsto_nhds]
    simp only [dist_zero_right, hasBasis_coclosedCompact.eventually_iff]
    exact forall_congr' fun ε => forall_congr' fun _ =>
      ⟨fun ⟨K,⟨_,hc⟩,hk⟩ => ⟨K,hc,hk⟩,
       fun ⟨K,hc,hk⟩ => ⟨K,⟨hc.isClosed,hc⟩,hk⟩⟩
  let E (f : {f : OnePoint X → ℂ // Continuous f ∧ f ∞ = 0}) :
      {g : X → ℂ // VanishesAtInfty X g} :=
    ⟨fun x => f.val x, (iff_zero f.val f.property.2).mp f.property.1⟩
  let G (g : {g : X → ℂ // VanishesAtInfty X g}) :
      {f : OnePoint X → ℂ // Continuous f ∧ f ∞ = 0} :=
    ⟨fun x => x.elim 0 g.val, (iff_zero _ rfl).mpr g.property, rfl⟩
  exact ⟨⟨E,G,fun f => Subtype.ext (funext (OnePoint.forall.mpr ⟨f.property.2.symm,fun _ => rfl⟩)),
     fun g => Subtype.ext rfl⟩,fun _ _ => rfl⟩

end OMA.P_mo_446869

open OMA.P_mo_446869

theorem OMA.solution : type_of% @OMA.S_mo_446869.main := by
  constructor
  · intro X _ _ _
    obtain ⟨E,hE⟩ := homEquiv X
    obtain ⟨G,hG⟩ := zeroEquiv X
    refine ⟨fun S _ _ _ _ => partialEquiv S X, ?_, ⟨G,G.bijective,hG⟩⟩
    refine ⟨E.trans G,(E.trans G).bijective,?_⟩
    have ev (η : Hom X) (x : X) : ((E.trans G) η).val x = evalPt η x := by
      change (G (E η)).val x = _
      rw [hG,hE]
    intro a b x
    refine ⟨?_,?_,?_,?_⟩
    · intro S _ _ _ _ h s hs
      rw [eval_app, hs, ev]
    · intro η c ηc hc
      rw [ev,ev]
      exact hc Unit ⟨fun _ => ↑x,continuous_const⟩ ()
    · intro ηs hs
      rw [ev,ev,ev]
      exact hs Unit ⟨fun _ => ↑x,continuous_const⟩ ()
    · intro ηm hm
      rw [ev,ev,ev]
      exact hm Unit ⟨fun _ => ↑x,continuous_const⟩ ()
  · rintro ⟨F,hF,hInf,hn⟩
    have ht := (continuous_iff_from_nat F).mp hF
    simp only [hInf,hn] at ht
    have he := tendsto_const_nhds_iff.mp ht
    exact coe_ne_infty () he

