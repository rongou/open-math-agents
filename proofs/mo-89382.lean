import OMAStatements.S_mo_89382
import Mathlib.Topology.EMetricSpace.Paracompact
import Mathlib.Algebra.BigOperators.Option

/- Crux (Kuiper): For every type H with a normed additive commutative group
   structure, a complex inner product space structure, completeness, and
   separability, if H is not finite-dimensional over ℂ, then there is an
   operator-norm continuous map from [0,1] × UnitaryOperator H to
   UnitaryOperator H whose value at (0,u) is u and at (1,u) is 1 for every
   u : UnitaryOperator H. -/

open OMA.S_mo_89382
open scoped ContinuousFunctionalCalculus Pointwise unitInterval
open Finset

namespace OMA.Mo89382

noncomputable section

universe u

variable {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]


section

open Set

private def conjugate (g : (UnitaryOperator H)) (p : (Projection H)) : (Projection H) :=
  ⟨(g : Operator H) * p.val * star (g : Operator H), by
    refine ⟨?_, ?_, ?_⟩
    · exact (p.property.1.clm_comp _).comp_clm _
    · simp only [star_mul, star_star, p.property.2.1, mul_assoc]
    · let u : Operator H := g
      change (u * p.val * star u) * (u * p.val * star u) = u * p.val * star u
      calc
        _ = u * (p.val * ((star u * u) * (p.val * star u))) := by simp only [mul_assoc]
        _ = _ := by
          rw [Unitary.star_mul_self_of_mem g.property, one_mul, ← mul_assoc p.val p.val,
            p.property.2.2, mul_assoc]⟩

private theorem conjugate_mul (g h : (UnitaryOperator H)) (p : (Projection H)) :
    conjugate (g * h) p = conjugate g (conjugate h p) := by
  apply Subtype.ext
  simp [conjugate, star_mul, mul_assoc]

private theorem conjugate_cont : Continuous (fun x : (UnitaryOperator H) × (Projection H) => conjugate x.1 x.2) := by
  apply Continuous.subtype_mk
  change Continuous (fun x : (UnitaryOperator H) × (Projection H) =>
    (x.1 : Operator H) * (x.2 : Operator H) * star (x.1 : Operator H))
  fun_prop

private def fromGauge {n : ℕ} (p : (Projection H)) (g : Fin (n + 1) → (UnitaryOperator H)) : NerveSimplex H n :=
  ⟨(fun i => conjugate (g i) p, fun i j => if i ≤ j then g j * (g i)⁻¹ else 1), by
    refine ⟨?_, ?_, ?_⟩
    · intro i j hij
      change (if i ≤ j then g j * (g i)⁻¹ else 1) = 1
      split_ifs with h
      · rw [le_antisymm h hij, mul_inv_cancel]
      · rfl
    · intro i j hij
      dsimp only
      rw [if_pos hij]
      change (conjugate (g j * (g i)⁻¹) (conjugate (g i) p)).val = _
      rw [← conjugate_mul, mul_assoc, inv_mul_cancel, mul_one]
    · intro i j k hij hjk
      simp [hij, hjk, hij.trans hjk, mul_assoc]⟩

private theorem fromGauge_cont {n : ℕ} :
    Continuous (fun x : (Projection H) × (Fin (n + 1) → (UnitaryOperator H)) => fromGauge x.1 x.2) := by
  apply Continuous.subtype_mk
  apply Continuous.prodMk
  · apply continuous_pi
    intro i
    have hc : Continuous (fun x : (Projection H) × (Fin (n + 1) → (UnitaryOperator H)) => (x.2 i, x.1)) :=
      ((continuous_apply i).comp continuous_snd).prodMk continuous_fst
    exact conjugate_cont.comp hc
  · apply continuous_pi
    intro i
    apply continuous_pi
    intro j
    by_cases h : i ≤ j
    · simp only [if_pos h]
      fun_prop
    · simp only [if_neg h]
      exact continuous_const

private def gauge {n : ℕ} (s : NerveSimplex H n) (i : Fin (n + 1)) : (UnitaryOperator H) := s.val.2 0 i

private theorem gauge_cont {n : ℕ} (i : Fin (n + 1)) :
    Continuous (fun s : NerveSimplex H n => gauge s i) := by
  unfold gauge
  fun_prop

private theorem gauge_zero {n : ℕ} (s : NerveSimplex H n) : gauge s 0 = 1 :=
  s.property.1 0 0 le_rfl

private theorem gauge_mul {n : ℕ} (s : NerveSimplex H n) {i j : Fin (n + 1)} (h : i ≤ j) :
    s.val.2 i j = gauge s j * (gauge s i)⁻¹ := by
  unfold gauge
  rw [← s.property.2.2 0 i j (Fin.zero_le _) h, mul_assoc, mul_inv_cancel, mul_one]

private theorem vertex_gauge {n : ℕ} (s : NerveSimplex H n) (i : Fin (n + 1)) :
    conjugate (gauge s i) (s.val.1 0) = s.val.1 i :=
  Subtype.ext (s.property.2.1 0 i (Fin.zero_le _))

private theorem fromGauge_gauge {n : ℕ} (s : NerveSimplex H n) :
    fromGauge (s.val.1 0) (gauge s) = s := by
  apply Subtype.ext
  apply Prod.ext
  · funext i
    exact vertex_gauge s i
  · funext i j
    change (if i ≤ j then gauge s j * (gauge s i)⁻¹ else 1) = s.val.2 i j
    split_ifs with h
    · exact (gauge_mul s h).symm
    · exact (s.property.1 _ _ (le_of_not_ge h)).symm

private theorem gauge_restrict {m n : ℕ} (a : Fin (m + 1) →o Fin (n + 1))
    (s : NerveSimplex H n) (i : Fin (m + 1)) :
    gauge (restrictSimplex H a s) i = gauge s (a i) * (gauge s (a 0))⁻¹ :=
  gauge_mul s (a.monotone (Fin.zero_le i))

private theorem fromGauge_shift {n : ℕ} (p : (Projection H)) (g : Fin (n + 1) → (UnitaryOperator H)) (h : (UnitaryOperator H)) :
    fromGauge (conjugate h p) (fun i => g i * h⁻¹) = fromGauge p g := by
  apply Subtype.ext
  apply Prod.ext
  · funext i
    change conjugate (g i * h⁻¹) (conjugate h p) = conjugate (g i) p
    rw [← conjugate_mul, mul_assoc, inv_mul_cancel, mul_one]
  · funext i j
    change (if i ≤ j then (g j * h⁻¹) * (g i * h⁻¹)⁻¹ else 1) =
      (if i ≤ j then g j * (g i)⁻¹ else 1)
    by_cases hij : i ≤ j <;> simp [hij, mul_assoc]

private theorem fromGauge_restrict {m n : ℕ} (a : Fin (m + 1) →o Fin (n + 1))
    (p : (Projection H)) (g : Fin (n + 1) → (UnitaryOperator H)) :
    restrictSimplex H a (fromGauge p g) = fromGauge p (g ∘ a) := by
  apply Subtype.ext
  apply Prod.ext
  · rfl
  · funext i j
    change (if a i ≤ a j then g (a j) * (g (a i))⁻¹ else 1) =
      (if i ≤ j then g (a j) * (g (a i))⁻¹ else 1)
    by_cases h : i ≤ j
    · simp [h, a.monotone h]
    · have h' := a.monotone (le_of_not_ge h)
      rcases lt_or_eq_of_le h' with h' | h'
      · simp [h, not_le.mpr h']
      · simp [h, h']

private def append {n : ℕ} (s : NerveSimplex H n) (v : (UnitaryOperator H)) : NerveSimplex H (n + 1) :=
  fromGauge (s.val.1 0) (Fin.snoc (α := fun _ => (UnitaryOperator H)) (gauge s) v)

private theorem append_cont {n : ℕ} :
    Continuous (fun x : NerveSimplex H n × (UnitaryOperator H) => append x.1 x.2) := by
  have hc : Continuous (fun x : NerveSimplex H n × (UnitaryOperator H) =>
      (x.1.val.1 0, Fin.snoc (α := fun _ => (UnitaryOperator H)) (gauge x.1) x.2)) := by
    apply Continuous.prodMk
    · exact (continuous_apply 0).comp (continuous_fst.comp (continuous_subtype_val.comp continuous_fst))
    · apply Continuous.finSnoc
      · exact continuous_pi fun i => (gauge_cont i).comp continuous_fst
      · exact continuous_snd
  exact fromGauge_cont.comp hc

private def extendOrder {m n : ℕ} (a : Fin (m + 1) →o Fin (n + 1)) :
    Fin (m + 2) →o Fin (n + 2) where
  toFun := Fin.snoc (fun i => (a i).castSucc) (Fin.last _)
  monotone' := by
    intro i j
    induction j using Fin.lastCases with
    | last => intro _; simpa only [Fin.snoc_last] using Fin.le_last _
    | cast j =>
      induction i using Fin.lastCases with
      | last => intro h; exact False.elim (Fin.not_lt.mpr h (Fin.castSucc_lt_last j))
      | cast i =>
        intro h
        simpa only [Fin.snoc_castSucc, Fin.castSucc_le_castSucc_iff] using
          (show (a i).castSucc ≤ (a j).castSucc from Fin.castSucc_le_castSucc_iff.mpr
            (a.monotone (Fin.castSucc_le_castSucc_iff.mp h)))

private theorem extendOrder_castSucc {m n : ℕ} (a : Fin (m + 1) →o Fin (n + 1))
    (i : Fin (m + 1)) : extendOrder a i.castSucc = (a i).castSucc := by
  change Fin.snoc (α := fun _ => Fin (n + 2)) (fun i => (a i).castSucc) (Fin.last _) i.castSucc = _
  simp

private theorem extendOrder_last {m n : ℕ} (a : Fin (m + 1) →o Fin (n + 1)) :
    extendOrder a (Fin.last _) = Fin.last _ := by
  change Fin.snoc (α := fun _ => Fin (n + 2)) (fun i => (a i).castSucc) (Fin.last _) (Fin.last _) = _
  simp

private theorem append_restrict {m n : ℕ} (a : Fin (m + 1) →o Fin (n + 1))
    (s : NerveSimplex H n) (v : (UnitaryOperator H)) :
    restrictSimplex H (extendOrder a) (append s v) =
      append (restrictSimplex H a s) (v * (gauge s (a 0))⁻¹) := by
  rw [append, fromGauge_restrict, append]
  have hv : (restrictSimplex H a s).val.1 0 = conjugate (gauge s (a 0)) (s.val.1 0) :=
    (vertex_gauge s (a 0)).symm
  rw [hv, ← fromGauge_shift _ _ (gauge s (a 0))]
  congr 1
  funext i
  induction i using Fin.lastCases with
  | last =>
    simp only [Function.comp_apply, extendOrder_last, Fin.snoc_last]
  | cast i =>
    simp only [Function.comp_apply, extendOrder_castSucc, Fin.snoc_castSucc, gauge_restrict]

private def coneWeight {n : ℕ} (r : I) (t : stdSimplex ℝ (Fin (n + 1))) :
    stdSimplex ℝ (Fin (n + 2)) :=
  ⟨(1 - (r : ℝ)) • (stdSimplex.map Fin.castSucc t : Fin (n + 2) → ℝ) +
      (r : ℝ) • (stdSimplex.vertex (Fin.last (n + 1)) : Fin (n + 2) → ℝ),
    convex_stdSimplex ℝ _ (stdSimplex.map Fin.castSucc t).property
      (stdSimplex.vertex (Fin.last (n + 1))).property (sub_nonneg.mpr r.property.2)
      r.property.1 (sub_add_cancel 1 _)⟩

private theorem coneWeight_cont {n : ℕ} :
    Continuous (fun x : I × stdSimplex ℝ (Fin (n + 1)) => coneWeight x.1 x.2) := by
  apply Continuous.subtype_mk
  have hc := (stdSimplex.continuous_map (S := ℝ) (Fin.castSucc (n := n + 1))).comp
    (continuous_snd (X := I))
  change Continuous (fun x : I × stdSimplex ℝ (Fin (n + 1)) =>
    (1 - (x.1 : ℝ)) • (stdSimplex.map Fin.castSucc x.2 : Fin (n + 2) → ℝ) +
      (x.1 : ℝ) • (stdSimplex.vertex (Fin.last (n + 1)) : Fin (n + 2) → ℝ))
  exact ((continuous_const.sub (continuous_subtype_val.comp continuous_fst)).smul
    (continuous_subtype_val.comp hc)).add
      ((continuous_subtype_val.comp continuous_fst).smul continuous_const)

private theorem coneWeight_zero {n : ℕ} (t : stdSimplex ℝ (Fin (n + 1))) :
    coneWeight 0 t = stdSimplex.map Fin.castSucc t := by
  apply Subtype.ext
  change (1 - 0 : ℝ) • (stdSimplex.map Fin.castSucc t : Fin (n + 2) → ℝ) +
    (0 : ℝ) • (stdSimplex.vertex (Fin.last (n + 1)) : Fin (n + 2) → ℝ) = _
  simp only [sub_zero, one_smul, zero_smul, add_zero]
  rfl

private theorem coneWeight_one {n : ℕ} (t : stdSimplex ℝ (Fin (n + 1))) :
    coneWeight 1 t = stdSimplex.vertex (Fin.last (n + 1)) := by
  apply Subtype.ext
  change (1 - 1 : ℝ) • (stdSimplex.map Fin.castSucc t : Fin (n + 2) → ℝ) +
    (1 : ℝ) • (stdSimplex.vertex (Fin.last (n + 1)) : Fin (n + 2) → ℝ) = _
  simp

private theorem coneWeight_map {m n : ℕ} (a : Fin (m + 1) →o Fin (n + 1))
    (r : I) (t : stdSimplex ℝ (Fin (m + 1))) :
    stdSimplex.map (extendOrder a) (coneWeight r t) = coneWeight r (stdSimplex.map a t) := by
  have hc : (extendOrder a : Fin (m + 2) → Fin (n + 2)) ∘ Fin.castSucc =
      Fin.castSucc ∘ (a : Fin (m + 1) → Fin (n + 1)) := funext (extendOrder_castSucc a)
  have h₁ : stdSimplex.map (extendOrder a) (stdSimplex.map Fin.castSucc t) =
      stdSimplex.map Fin.castSucc (stdSimplex.map a t) := by
    rw [stdSimplex.map_comp_apply, stdSimplex.map_comp_apply, hc]
  have h₂ : stdSimplex.map (extendOrder a) (stdSimplex.vertex (S := ℝ) (Fin.last _)) =
      stdSimplex.vertex (Fin.last _) := by
    rw [stdSimplex.map_vertex, extendOrder_last]
  apply Subtype.ext
  change FunOnFinite.linearMap ℝ ℝ (extendOrder a)
      ((1 - (r : ℝ)) • (stdSimplex.map Fin.castSucc t : Fin (m + 2) → ℝ) +
        (r : ℝ) • (stdSimplex.vertex (Fin.last (m + 1)) : Fin (m + 2) → ℝ)) =
    (1 - (r : ℝ)) • (stdSimplex.map Fin.castSucc (stdSimplex.map a t) : Fin (n + 2) → ℝ) +
      (r : ℝ) • (stdSimplex.vertex (Fin.last (n + 1)) : Fin (n + 2) → ℝ)
  rw [map_add, map_smul, map_smul]
  exact congrArg₂ (fun x y : Fin (n + 2) → ℝ => (1 - (r : ℝ)) • x + (r : ℝ) • y)
    (congrArg Subtype.val h₁) (congrArg Subtype.val h₂)

private def castOrder (n : ℕ) : Fin (n + 1) →o Fin (n + 2) :=
  Fin.castSuccOrderEmb.toOrderHom

private def lastOrder (n : ℕ) : Fin 1 →o Fin (n + 2) :=
  ⟨fun _ => Fin.last (n + 1), fun _ _ _ => le_rfl⟩

private theorem append_first {n : ℕ} (s : NerveSimplex H n) (v : (UnitaryOperator H)) :
    restrictSimplex H (castOrder n) (append s v) = s := by
  rw [append, fromGauge_restrict]
  have he : Fin.snoc (α := fun _ => (UnitaryOperator H)) (gauge s) v ∘ castOrder n = gauge s :=
    funext (Fin.snoc_castSucc (α := fun _ => (UnitaryOperator H)) _ _)
  rw [he, fromGauge_gauge]

private theorem append_last {n : ℕ} (s : NerveSimplex H n) (v : (UnitaryOperator H)) :
    restrictSimplex H (lastOrder n) (append s v) = vertexSimplex H (conjugate v (s.val.1 0)) := by
  rw [append, fromGauge_restrict]
  apply Subtype.ext
  apply Prod.ext
  · funext i
    change conjugate (Fin.snoc (α := fun _ => (UnitaryOperator H)) (gauge s) v (Fin.last _)) (s.val.1 0) = _
    rw [Fin.snoc_last]
    rfl
  · funext i j
    have h : i = j := Fin.ext (by omega)
    subst j
    change (if i ≤ i then _ else (1 : (UnitaryOperator H))) = 1
    simp

private theorem conjugate_one (p : (Projection H)) : conjugate (1 : (UnitaryOperator H)) p = p := by
  apply Subtype.ext
  simp [conjugate]

private theorem inclusion_of_labels
    (label : ∀ n, NerveSimplex H n × stdSimplex ℝ (Fin (n + 1)) → (UnitaryOperator H))
    (hcont : ∀ n, Continuous (label n))
    (hres : ∀ {m n} (a : Fin (m + 1) →o Fin (n + 1)) (s : NerveSimplex H n)
        (t : stdSimplex ℝ (Fin (m + 1))),
      label m (restrictSimplex H a s, t) =
        label n (s, stdSimplex.map a t) * (gauge s (a 0))⁻¹)
    (hver : ∀ p : (Projection H), label 0 (vertexSimplex H p, stdSimplex.vertex 0) = 1) :
    ∃ e : ContinuousMap.HomotopyEquiv (Projection H) (ClassifyingSpace H), e.toFun = inclusion H := by
  let obj (x : (RealizationPieces H)) : (Projection H) := conjugate (label x.1 x.2) (x.2.1.val.1 0)
  have hobj : ∀ x y, RealizationRel H x y → obj x = obj y := by
    intro x y h
    cases h with
    | glue a s t =>
      change conjugate (label _ (restrictSimplex H a s, t)) (s.val.1 (a 0)) =
        conjugate (label _ (s, stdSimplex.map a t)) (s.val.1 0)
      rw [hres, ← vertex_gauge s (a 0), ← conjugate_mul, mul_assoc, inv_mul_cancel, mul_one]
  have hobjcont : Continuous obj := by
    apply continuous_sigma_iff.mpr
    intro n
    have hc : Continuous (fun x : NerveSimplex H n × stdSimplex ℝ (Fin (n + 1)) =>
        (label n x, x.1.val.1 0)) :=
      (hcont n).prodMk ((continuous_apply 0).comp
        (continuous_fst.comp (continuous_subtype_val.comp continuous_fst)))
    exact conjugate_cont.comp hc
  let inv : C((ClassifyingSpace H), (Projection H)) := ⟨Quot.lift obj hobj, continuous_quot_lift _ hobjcont⟩
  have hleft : inv.comp (inclusion H) = ContinuousMap.id (Projection H) := by
    apply ContinuousMap.ext
    intro p
    change conjugate (label 0 (vertexSimplex H p, stdSimplex.vertex 0)) p = p
    rw [hver, conjugate_one]
  let F (r : I) (x : (RealizationPieces H)) : (ClassifyingSpace H) :=
    Quot.mk _ ⟨x.1 + 1, append x.2.1 (label x.1 x.2), coneWeight r x.2.2⟩
  have hF : ∀ r x y, RealizationRel H x y → F r x = F r y := by
    intro r x y h
    cases h with
    | glue a s t =>
      apply Quot.sound
      change RealizationRel H
        ⟨_ + 1, append (restrictSimplex H a s) (label _ (restrictSimplex H a s, t)), coneWeight r t⟩
        ⟨_ + 1, append s (label _ (s, stdSimplex.map a t)), coneWeight r (stdSimplex.map a t)⟩
      rw [hres, ← append_restrict, ← coneWeight_map]
      exact RealizationRel.glue _ _ _
  let hfun (z : I × (ClassifyingSpace H)) : (ClassifyingSpace H) := Quot.lift (F z.1) (hF z.1) z.2
  have hcont' : Continuous hfun := by
    apply (isQuotientMap_quot_mk (r := RealizationRel H)).continuous_lift_prod_right
    change Continuous fun z : I × (RealizationPieces H) => F z.1 z.2
    suffices hc : Continuous (fun z : (Σ n : ℕ,
      (NerveSimplex H n × stdSimplex ℝ (Fin (n + 1))) × I) =>
        F z.2.2 ⟨z.1, z.2.1⟩) from
      hc.comp (Homeomorph.sigmaProdDistrib.continuous.comp continuous_swap)
    apply continuous_sigma_iff.mpr
    intro n
    let f (x : (NerveSimplex H n × stdSimplex ℝ (Fin (n + 1))) × I) :
        NerveSimplex H (n + 1) × stdSimplex ℝ (Fin (n + 2)) :=
      (append x.1.1 (label n x.1), coneWeight x.2 x.1.2)
    have hf : Continuous f := by
      apply Continuous.prodMk
      · have hp : Continuous (fun x : (NerveSimplex H n × stdSimplex ℝ (Fin (n + 1))) × I =>
            (x.1.1, label n x.1)) :=
          (continuous_fst.comp continuous_fst).prodMk ((hcont n).comp continuous_fst)
        exact append_cont.comp hp
      · have hp : Continuous (fun x : (NerveSimplex H n × stdSimplex ℝ (Fin (n + 1))) × I =>
            (x.2, x.1.2)) := continuous_snd.prodMk (continuous_snd.comp continuous_fst)
        exact coneWeight_cont.comp hp
    have hg : Continuous (fun x => (⟨n + 1, f x⟩ : (RealizationPieces H))) := continuous_sigmaMk.comp hf
    exact continuous_quot_mk.comp hg
  refine ⟨⟨inclusion H, inv, hleft ▸ ContinuousMap.Homotopic.refl _, ?_⟩, rfl⟩
  apply ContinuousMap.Homotopic.symm
  refine ⟨⟨⟨hfun, hcont'⟩, ?_, ?_⟩⟩
  · intro y
    refine Quot.inductionOn y ?_
    rintro ⟨n, s, t⟩
    change Quot.mk (RealizationRel H) ⟨n + 1, append s (label n (s, t)), coneWeight 0 t⟩ = Quot.mk (RealizationRel H) ⟨n, s, t⟩
    symm
    apply Quot.sound
    have hh := RealizationRel.glue (castOrder n) (append s (label n (s, t))) t
    rw [append_first] at hh
    have he : (castOrder n : Fin (n + 1) → Fin (n + 2)) = Fin.castSucc := rfl
    rw [he] at hh
    rwa [coneWeight_zero]
  · intro y
    refine Quot.inductionOn y ?_
    rintro ⟨n, s, t⟩
    change Quot.mk (RealizationRel H) ⟨n + 1, append s (label n (s, t)), coneWeight 1 t⟩ =
      Quot.mk (RealizationRel H) ⟨0, vertexSimplex H (conjugate (label n (s, t)) (s.val.1 0)), stdSimplex.vertex 0⟩
    symm
    apply Quot.sound
    rw [coneWeight_one, ← append_last s (label n (s, t))]
    have hmap := stdSimplex.map_vertex (S := ℝ) (lastOrder n) (0 : Fin 1)
    change stdSimplex.map (lastOrder n) (stdSimplex.vertex 0) = stdSimplex.vertex (Fin.last _) at hmap
    rw [← hmap]
    exact RealizationRel.glue (lastOrder n) _ _

section

open scoped ComplexConjugate InnerProductSpace lp ENNReal
open Submodule

section

private theorem fresh_vector (h : ¬ FiniteDimensional ℂ H) (s : Finset H) :
    ∃ x : H, ‖x‖ = 1 ∧ ∀ y ∈ s, ⟪y, x⟫_ℂ = 0 := by
  let V := Submodule.span ℂ (s : Set H)
  haveI : FiniteDimensional ℂ V := FiniteDimensional.span_finset ℂ s
  have htop : V ≠ ⊤ := fun he => h ((LinearEquiv.ofTop V he).finiteDimensional)
  obtain ⟨x, hx, hx0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot
    (fun he => htop (Submodule.orthogonal_eq_bot_iff.mp he))
  let c : ℂ := (‖x‖ : ℂ)⁻¹
  refine ⟨c • x, ?_, fun y hy => ?_⟩
  · rw [norm_smul, norm_inv, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (norm_nonneg x)]
    exact inv_mul_cancel₀ (norm_ne_zero_iff.mpr hx0)
  · exact (Submodule.mem_orthogonal V _).mp (Vᗮ.smul_mem c hx) y (Submodule.subset_span hy)

private theorem fresh_for {ι : Type*} [Fintype ι] (h : ¬ FiniteDimensional ℂ H)
    (v : ι → H) : ∃ x : H, ‖x‖ = 1 ∧ ∀ i, ⟪v i, x⟫_ℂ = 0 := by
  classical
  obtain ⟨x, hx, h0⟩ := fresh_vector h (Finset.univ.image v)
  exact ⟨x, hx, fun i => h0 (v i) (Finset.mem_image_of_mem v (Finset.mem_univ i))⟩

private theorem snoc_orthonormal {n : ℕ} {v : Fin n → H} (hv : Orthonormal ℂ v)
    {x : H} (hn : ‖x‖ = 1) (hx : ∀ i, ⟪v i, x⟫_ℂ = 0) :
    Orthonormal ℂ (Fin.snoc (α := fun _ => H) v x) := by
  rw [orthonormal_iff_ite]
  intro i j
  induction i using Fin.lastCases with
  | last =>
    induction j using Fin.lastCases with
    | last => simp [inner_self_eq_norm_sq_to_K, hn]
    | cast j =>
      have h := inner_conj_symm (𝕜 := ℂ) x (v j)
      rw [hx j, map_zero] at h
      simp [Ne.symm (Fin.castSucc_ne_last j), h.symm]
  | cast i =>
    induction j using Fin.lastCases with
    | last => simp [Fin.castSucc_ne_last, hx]
    | cast j => simpa only [Fin.snoc_castSucc, Fin.castSucc_inj] using
        orthonormal_iff_ite.mp hv i j

private structure OrthogonalStage {ι : Type*} (T : ι → Operator H) (n : ℕ) where
  e : Fin n → H
  f : Fin n → H
  he : Orthonormal ℂ e
  hf : Orthonormal ℂ f
  hTf : ∀ a i j, ⟪f j, T a (e i)⟫_ℂ = 0

set_option maxHeartbeats 400000 in
private theorem OrthogonalStage.exists_extension {ι : Type*} [Fintype ι]
    {T : ι → Operator H} {n : ℕ} (s : OrthogonalStage T n)
    (h : ¬ FiniteDimensional ℂ H) :
    ∃ t : OrthogonalStage T (n + 1),
      (∀ i, t.e i.castSucc = s.e i) ∧ (∀ i, t.f i.castSucc = s.f i) := by
  classical
  let ge : Fin n ⊕ (ι × Fin n) → H :=
    Sum.elim s.e (fun w => star (T w.1) (s.f w.2))
  obtain ⟨e, he, he0⟩ := fresh_for h ge
  let E := Fin.snoc (α := fun _ => H) s.e e
  have he' : Orthonormal ℂ E := snoc_orthonormal s.he he
    (fun i => he0 (Sum.inl i))
  have hTe : ∀ a i j, ⟪s.f j, T a (E i)⟫_ℂ = 0 := by
    intro a i j
    induction i using Fin.lastCases with
    | last =>
      simp only [E, Fin.snoc_last]
      rw [← ContinuousLinearMap.adjoint_inner_left, ← ContinuousLinearMap.star_eq_adjoint]
      exact he0 (Sum.inr (a, j))
    | cast i => simpa only [E, Fin.snoc_castSucc] using s.hTf a i j
  let gf : Fin n ⊕ (ι × Fin (n + 1)) → H :=
    Sum.elim s.f (fun w => T w.1 (E w.2))
  obtain ⟨f, hf, hf0⟩ := fresh_for h gf
  let F := Fin.snoc (α := fun _ => H) s.f f
  have hf' : Orthonormal ℂ F := snoc_orthonormal s.hf hf
    (fun i => hf0 (Sum.inl i))
  have hTF : ∀ a i j, ⟪F j, T a (E i)⟫_ℂ = 0 := by
    intro a i j
    induction j using Fin.lastCases with
    | last =>
      simp only [F, Fin.snoc_last]
      apply (inner_eq_zero_symm (𝕜 := ℂ)).mp
      exact hf0 (Sum.inr (a, i))
    | cast j => simpa only [F, Fin.snoc_castSucc] using hTe a i j
  exact ⟨⟨E, F, he', hf', hTF⟩, fun i => by simp [E], fun i => by simp [F]⟩

private def orthogonalStages {ι : Type*} [Fintype ι] (T : ι → Operator H)
    (h : ¬ FiniteDimensional ℂ H) : (n : ℕ) → OrthogonalStage T n
  | 0 => ⟨Fin.elim0, Fin.elim0, ⟨fun i => i.elim0, fun {i} => i.elim0⟩, ⟨fun i => i.elim0, fun {i} => i.elim0⟩,
      fun _ i => i.elim0⟩
  | n + 1 => ((orthogonalStages T h n).exists_extension h).choose

private theorem orthogonalStages_compare {ι : Type*} [Fintype ι] (T : ι → Operator H)
    (h : ¬ FiniteDimensional ℂ H) {m n : ℕ} (hmn : m ≤ n) (i : Fin m) :
    (orthogonalStages T h n).e (Fin.castLE hmn i) = (orthogonalStages T h m).e i ∧
    (orthogonalStages T h n).f (Fin.castLE hmn i) = (orthogonalStages T h m).f i := by
  induction hmn with
  | refl => simp
  | @step n hmn ih =>
    have hj : Fin.castLE (Nat.le.step hmn) i = (Fin.castLE hmn i).castSucc := Fin.ext rfl
    rw [hj]
    simp only [orthogonalStages]
    have he := ((orthogonalStages T h n).exists_extension h).choose_spec
    exact ⟨(he.1 _).trans ih.1, (he.2 _).trans ih.2⟩

private theorem orthogonal_families {ι : Type*} [Fintype ι] (T : ι → Operator H)
    (h : ¬ FiniteDimensional ℂ H) :
    ∃ e f : ℕ → H, Orthonormal ℂ e ∧ Orthonormal ℂ f ∧
      ∀ a i j, ⟪f j, T a (e i)⟫_ℂ = 0 := by
  let e (i : ℕ) := (orthogonalStages T h (i + 1)).e (Fin.last i)
  let f (i : ℕ) := (orthogonalStages T h (i + 1)).f (Fin.last i)
  have hN (N : ℕ) (i : Fin N) :
      (orthogonalStages T h N).e i = e i.val ∧
      (orthogonalStages T h N).f i = f i.val := by
    have hi : Fin.castLE (Nat.succ_le_of_lt i.isLt) (Fin.last i.val) = i := Fin.ext rfl
    simpa only [hi] using orthogonalStages_compare T h (Nat.succ_le_of_lt i.isLt) (Fin.last i.val)
  refine ⟨e, f, ?_, ?_, ?_⟩
  · refine ⟨fun i => (orthogonalStages T h (i + 1)).he.1 _, ?_⟩
    intro i j hij
    let N := max i j + 1
    let ii : Fin N := ⟨i, Nat.lt_succ_of_le (le_max_left _ _)⟩
    let J : Fin N := ⟨j, Nat.lt_succ_of_le (le_max_right _ _)⟩
    have hIJ : ii ≠ J := fun he => hij (congrArg Fin.val he)
    exact (hN N ii).1 ▸ (hN N J).1 ▸ (orthogonalStages T h N).he.2 hIJ
  · refine ⟨fun i => (orthogonalStages T h (i + 1)).hf.1 _, ?_⟩
    intro i j hij
    let N := max i j + 1
    let ii : Fin N := ⟨i, Nat.lt_succ_of_le (le_max_left _ _)⟩
    let J : Fin N := ⟨j, Nat.lt_succ_of_le (le_max_right _ _)⟩
    have hIJ : ii ≠ J := fun he => hij (congrArg Fin.val he)
    exact (hN N ii).2 ▸ (hN N J).2 ▸ (orthogonalStages T h N).hf.2 hIJ
  · intro a i j
    let N := max i j + 1
    let ii : Fin N := ⟨i, Nat.lt_succ_of_le (le_max_left _ _)⟩
    let J : Fin N := ⟨j, Nat.lt_succ_of_le (le_max_right _ _)⟩
    exact (hN N ii).1 ▸ (hN N J).2 ▸ (orthogonalStages T h N).hTf a ii J

end

section

private def closedSpan {ι : Type*} (v : ι → H) : Submodule ℂ H :=
  (span ℂ (range v)).topologicalClosure

local instance closedSpanComplete {ι : Type*} (v : ι → H) : CompleteSpace (closedSpan v) :=
  (span ℂ (range v)).isClosed_topologicalClosure.completeSpace_coe

private theorem mem_closedSpan {ι : Type*} (v : ι → H) (i : ι) : v i ∈ closedSpan v :=
  Submodule.le_topologicalClosure _ (subset_span (mem_range_self i))

private theorem mem_orthogonal_span_range {ι : Type*} (v : ι → H) (x : H) :
    x ∈ (span ℂ (range v))ᗮ ↔ ∀ i, ⟪v i, x⟫_ℂ = 0 := by
  refine ⟨fun h i => (mem_orthogonal _ _).mp h _ (subset_span (mem_range_self i)), ?_⟩
  intro h
  have hs : span ℂ (range v) ≤ (ℂ ∙ x)ᗮ := span_le.2 (by
    rintro _ ⟨i, rfl⟩
    exact mem_orthogonal_singleton_iff_inner_left.mpr (h i))
  exact (mem_orthogonal _ _).mpr
    (fun z hz => mem_orthogonal_singleton_iff_inner_left.mp (hs hz))

private theorem map_mem_orthogonal_closedSpan {ι κ : Type*} (e : ι → H) (f : κ → H)
    (T : Operator H) (h : ∀ i j, ⟪f j, T (e i)⟫_ℂ = 0) :
    ∀ x ∈ closedSpan e, T x ∈ (closedSpan f)ᗮ := by
  have hF : (closedSpan f)ᗮ = (span ℂ (range f))ᗮ := by
    rw [closedSpan, ← Submodule.orthogonal_orthogonal_eq_closure,
      Submodule.orthogonal_orthogonal]
  let V : Submodule ℂ H := ((closedSpan f)ᗮ).comap T.toLinearMap
  have hV : IsClosed (V : Set H) :=
    (isClosed_orthogonal (closedSpan f)).preimage T.continuous
  have hle : span ℂ (range e) ≤ V := span_le.2 (by
    rintro _ ⟨i, rfl⟩
    change T (e i) ∈ (closedSpan f)ᗮ
    rw [hF, mem_orthogonal_span_range]
    exact h i)
  intro x hx
  exact (closure_minimal hle hV) hx

private theorem closedSpan_zero_corner {ι κ : Type*} (e : ι → H) (f : κ → H)
    (T : Operator H) (h : ∀ i j, ⟪f j, T (e i)⟫_ℂ = 0) :
    (closedSpan f).starProjection * T * (closedSpan e).starProjection = 0 := by
  apply ContinuousLinearMap.ext
  intro x
  change (closedSpan f).starProjection (T ((closedSpan e).starProjection x)) = 0
  rw [starProjection_apply_eq_zero_iff]
  exact map_mem_orthogonal_closedSpan e f T h _ ((closedSpan e).starProjection_apply_mem x)

private def spanHilbertBasis {ι : Type*} {v : ι → H} (hv : Orthonormal ℂ v) :
    HilbertBasis ι ℂ (closedSpan v) := by
  let w (i : ι) : closedSpan v := ⟨v i, mem_closedSpan v i⟩
  have hw : Orthonormal ℂ w := hv
  refine HilbertBasis.mkOfOrthogonalEqBot hw ?_
  apply eq_bot_iff.mpr
  intro x hx
  have horth : (x : H) ∈ (span ℂ (range v))ᗮ :=
    (mem_orthogonal_span_range v x).mpr (fun i =>
      (mem_orthogonal_span_range w x).mp hx i)
  have hvx : (x : H) ∈ (span ℂ (range v))ᗮᗮ := by
    rw [Submodule.orthogonal_orthogonal_eq_closure]
    exact x.property
  have hzero : (x : H) = 0 :=
    inner_self_eq_zero.mp (inner_right_of_mem_orthogonal horth hvx)
  have hx0 : x = 0 := Subtype.ext hzero
  simp [hx0]

end

section

variable {A : Type*} [Ring A] [Algebra ℝ A]

private def planeRotation (p d : A) (c s : ℝ) : A := 1 + (c - 1) • p + s • d

private theorem planeRotation_mul {p d : A} (hp : p * p = p) (hpd : p * d = d)
    (hdp : d * p = d) (hd : d * d = -p) (c s c' s' : ℝ) :
    planeRotation p d c s * planeRotation p d c' s' =
      planeRotation p d (c * c' - s * s') (c * s' + s * c') := by
  simp only [planeRotation, add_mul, mul_add, smul_mul_assoc, mul_smul_comm,
    smul_smul, one_mul, mul_one, hp, hpd, hdp, hd, smul_neg]
  module

private def rotationUnit {p d : A} (hp : p * p = p) (hpd : p * d = d)
    (hdp : d * p = d) (hd : d * d = -p) (θ : ℝ) : Aˣ where
  val := planeRotation p d (Real.cos θ) (Real.sin θ)
  inv := planeRotation p d (Real.cos θ) (-Real.sin θ)
  val_inv := by
    rw [planeRotation_mul hp hpd hdp hd]
    have h := Real.sin_sq_add_cos_sq θ
    have hC : Real.cos θ * Real.cos θ - Real.sin θ * -Real.sin θ = 1 := by nlinarith [h]
    have hS : Real.cos θ * -Real.sin θ + Real.sin θ * Real.cos θ = 0 := by ring
    rw [hC, hS]
    simp [planeRotation]
  inv_val := by
    rw [planeRotation_mul hp hpd hdp hd]
    have h := Real.sin_sq_add_cos_sq θ
    have hC : Real.cos θ * Real.cos θ - -Real.sin θ * Real.sin θ = 1 := by nlinarith [h]
    have hS : Real.cos θ * Real.sin θ + -Real.sin θ * Real.cos θ = 0 := by ring
    rw [hC, hS]
    simp [planeRotation]

private theorem rotation_conditions {x y : A} (hx : x*x = 0) (hy : y*y = 0)
    (hxy : x*y*x = x) (hyx : y*x*y = y) :
    let p := x*y + y*x
    let d := x-y
    p*p = p ∧ p*d = d ∧ d*p = d ∧ d*d = -p := by
  have hxy' : x * (y*x) = x := by rwa [← mul_assoc]
  have hyx' : y * (x*y) = y := by rwa [← mul_assoc]
  have h1 : (x*y)*(y*x) = 0 := by rw [mul_assoc, ← mul_assoc y y, hy, zero_mul, mul_zero]
  have h2 : (y*x)*(x*y) = 0 := by rw [mul_assoc, ← mul_assoc x x, hx, zero_mul, mul_zero]
  have h3 : (x*y)*y = 0 := by rw [mul_assoc, hy, mul_zero]
  have h4 : (y*x)*x = 0 := by rw [mul_assoc, hx, mul_zero]
  have h5 : x*(x*y) = 0 := by rw [← mul_assoc, hx, zero_mul]
  have h6 : y*(y*x) = 0 := by rw [← mul_assoc, hy, zero_mul]
  dsimp
  refine ⟨?_, ?_, ?_, ?_⟩
  · have h7 : (x*y)*(x*y) = x*y := by rw [← mul_assoc, hxy]
    have h8 : (y*x)*(y*x) = y*x := by rw [← mul_assoc, hyx]
    simp only [add_mul, mul_add, h1, h2, h7, h8, zero_add, add_zero]
  · simp only [add_mul, mul_sub, hxy, h3, h4, hyx]
    abel
  · simp only [sub_mul, mul_add, h5, h6, hxy', hyx']
    abel
  · simp only [sub_mul, mul_sub, hx, hy]
    abel

private theorem planeRotation_zero (p d : A) :
    planeRotation p d (Real.cos 0) (Real.sin 0) = 1 := by simp [planeRotation]

private theorem planeRotation_quarter (p d : A) :
    planeRotation p d (Real.cos (Real.pi / 2)) (Real.sin (Real.pi / 2)) = 1 - p + d := by
  simp [planeRotation, Real.cos_pi_div_two, Real.sin_pi_div_two, sub_eq_add_neg]

private theorem planeRotation_quarter_mul {x y : A} (hy : y*y = 0) (hyx : y*x*y = y) :
    planeRotation (x*y + y*x) (x-y) (Real.cos (Real.pi / 2))
      (Real.sin (Real.pi / 2)) * y = x*y := by
  rw [planeRotation_quarter]
  have h : (x*y)*y = 0 := by rw [mul_assoc, hy, mul_zero]
  simp only [add_mul, sub_mul, one_mul, h, hy, hyx, zero_add, sub_self, sub_zero, zero_add]

private theorem transported_corner {p q j k b c : A}
    (hbc : c*b = 1) (hqj : q*j = j) (hpk : p*k = k) (hkq : k*q = k)
    (hjk : j*k = q) (hkj : k*j = p) (hcorner : q*b*p = 0) :
    let x := j*c*(1-q)
    let y := b*k
    x*x = 0 ∧ y*y = 0 ∧ x*y*x = x ∧ y*x*y = y ∧
      planeRotation (x*y + y*x) (x-y) (Real.cos (Real.pi / 2))
        (Real.sin (Real.pi / 2)) * b * p = j := by
  have hqbk : q*b*k = 0 := calc
    q*b*k = q*b*p*k := by rw [mul_assoc (q*b) p k, hpk]
    _ = 0 := by rw [hcorner, zero_mul]
  have hkBk : k*b*k = 0 := calc
    k*b*k = k*(q*b*k) := by rw [← mul_assoc, ← mul_assoc, hkq]
    _ = 0 := by rw [hqbk, mul_zero]
  have hqj0 : (1-q)*j = 0 := by rw [sub_mul, one_mul, hqj, sub_self]
  have hqbk' : (1-q)*(b*k) = b*k := by rw [sub_mul, one_mul, ← mul_assoc, hqbk, sub_zero]
  let x := j*c*(1-q)
  let y := b*k
  have hx : x*x = 0 := calc
    x*x = (j*c)*((1-q)*j)*c*(1-q) := by dsimp [x]; noncomm_ring
    _ = 0 := by rw [hqj0, mul_zero, zero_mul, zero_mul]
  have hy : y*y = 0 := calc
    y*y = b*(k*b*k) := by dsimp [y]; noncomm_ring
    _ = 0 := by rw [hkBk, mul_zero]
  have hxy : x*y = q := calc
    x*y = j*c*((1-q)*(b*k)) := by dsimp [x, y]; noncomm_ring
    _ = j*(c*b)*k := by rw [hqbk']; noncomm_ring
    _ = q := by rw [hbc, mul_one, hjk]
  have hxyx : x*y*x = x := by rw [hxy]; dsimp [x]; rw [← mul_assoc, ← mul_assoc, hqj]
  have hyxy : y*x*y = y := by rw [mul_assoc, hxy]; dsimp [y]; rw [mul_assoc, hkq]
  refine ⟨hx, hy, hxyx, hyxy, ?_⟩
  let R := planeRotation (x*y + y*x) (x-y) (Real.cos (Real.pi / 2)) (Real.sin (Real.pi / 2))
  have hRy : R*y = q := (planeRotation_quarter_mul hy hyxy).trans hxy
  change R*b*p = j
  calc
    R*b*p = R*y*j := by
      dsimp only [y]
      rw [← hkj]
      simp only [mul_assoc]
    _ = j := by rw [hRy, hqj]

end

section

variable {A : Type*} [Ring A] [Algebra ℝ A]

private theorem squareZero_sub_isUnit {n : A} (hn : n*n = 0) (t : ℝ) :
    IsUnit (1 - t • n) := by
  have hs : (t • n)*(t • n) = 0 := by
    rw [smul_mul_assoc, mul_smul_comm, hn, smul_zero, smul_zero]
  refine ⟨⟨1 - t • n, 1 + t • n, ?_, ?_⟩, rfl⟩
  · simp only [sub_mul, mul_add, mul_one, one_mul, hs]
    abel
  · simp only [add_mul, mul_sub, mul_one, one_mul, hs]
    abel

private theorem delete_shear {p v : A} (hp : p*p = p) (hv : v*p = p) (hu : IsUnit v) :
    let n := p*v*(1-p)
    (∀ t : I, IsUnit (v - (t : ℝ) • n)) ∧ (v-n)*p = p ∧ p*(v-n) = p := by
  let n := p*v*(1-p)
  have hpn : p*n = n := by
    dsimp only [n]
    rw [← mul_assoc, ← mul_assoc, hp]
  have hnp : n*p = 0 := by
    dsimp only [n]
    rw [mul_assoc, sub_mul, one_mul, hp, sub_self, mul_zero]
  have hnn : n*n = 0 := calc
    n*n = n*(p*n) := congrArg (fun z => n*z) hpn.symm
    _ = 0 := by rw [← mul_assoc, hnp, zero_mul]
  have hvn : v*n = n := by
    dsimp only [n]
    rw [← mul_assoc, ← mul_assoc, hv]
  have hn : n = p*v-p := by
    dsimp only [n]
    rw [mul_sub, mul_one, mul_assoc p v p, hv, hp]
  change (∀ t : I, IsUnit (v - (t : ℝ) • n)) ∧ (v-n)*p = p ∧ p*(v-n) = p
  refine ⟨fun t => ?_, ?_, ?_⟩
  · have ht := hu.mul (squareZero_sub_isUnit hnn (t : ℝ))
    simpa only [mul_sub, mul_one, mul_smul_comm, hvn] using ht
  · rw [sub_mul, hv, hnp, sub_zero]
  · rw [mul_sub, hpn, hn]
    abel

end

section

variable {A : Type*} [NormedRing A] [CompleteSpace A] [NormedAlgebra ℝ A]

private theorem compact_corner_net (K : Set Aˣ) (hK : IsCompact K) :
    ∃ S : Finset A, ∀ p q : A, ‖p‖ ≤ 1 → ‖q‖ ≤ 1 →
      (∀ b ∈ S, q * b * p = 0) → ∀ a ∈ K, ∀ t : I,
        IsUnit ((a : A) - (t : ℝ) • (q * (a : A) * p)) := by
  obtain ⟨M, hM⟩ := hK.bddAbove_image
    (Units.continuous_coe_inv : Continuous (fun a : Aˣ => (↑a⁻¹ : A))).norm.continuousOn
  let B := max M 1
  have hB : 0 < B := zero_lt_one.trans_le (le_max_right _ _)
  have hb (a : Aˣ) (ha : a ∈ K) : ‖(↑a⁻¹ : A)‖ ≤ B :=
    (hM (mem_image_of_mem _ ha)).trans (le_max_left _ _)
  obtain ⟨S, _, hSf, hS⟩ := (hK.image Units.continuous_val).finite_cover_balls
    (inv_pos.mpr hB)
  refine ⟨hSf.toFinset, ?_⟩
  intro p q hp hq hzero a ha t
  obtain ⟨b, hbS, hdist⟩ := Set.mem_iUnion₂.mp (hS (mem_image_of_mem _ ha))
  have hnorm : ‖(a : A) - b‖ < B⁻¹ := mem_ball_iff_norm.mp hdist
  have hqb := hzero b (hSf.mem_toFinset.mpr hbS)
  have hrewrite : q * (a : A) * p = q * ((a : A) - b) * p := by
    rw [mul_sub, sub_mul, hqb, sub_zero]
  have hcorner : ‖q * (a : A) * p‖ ≤ ‖(a : A) - b‖ := by
    rw [hrewrite]
    calc
      ‖q * ((a : A) - b) * p‖ ≤ ‖q * ((a : A) - b)‖ * ‖p‖ := norm_mul_le _ _
      _ ≤ ‖q * ((a : A) - b)‖ := mul_le_of_le_one_right (norm_nonneg _) hp
      _ ≤ ‖q‖ * ‖(a : A) - b‖ := norm_mul_le _ _
      _ ≤ ‖(a : A) - b‖ := mul_le_of_le_one_left (norm_nonneg _) hq
  let z := (t : ℝ) • (q * (a : A) * p)
  have hz : ‖z‖ < B⁻¹ := by
    rw [show ‖z‖ = (t : ℝ) * ‖q * (a : A) * p‖ from norm_smul_of_nonneg t.property.1 _]
    exact ((mul_le_of_le_one_left (norm_nonneg _) t.property.2).trans hcorner).trans_lt hnorm
  have hsmall : ‖(↑a⁻¹ : A) * z‖ < 1 := calc
    _ ≤ ‖(↑a⁻¹ : A)‖ * ‖z‖ := norm_mul_le _ _
    _ ≤ B * ‖z‖ := mul_le_mul_of_nonneg_right (hb a ha) (norm_nonneg _)
    _ < B * B⁻¹ := mul_lt_mul_of_pos_left hz hB
    _ = 1 := mul_inv_cancel₀ (ne_of_gt hB)
  have hprod := a.isUnit.mul (isUnit_one_sub_of_norm_lt_one hsmall)
  change IsUnit ((a : A) - z)
  simpa only [mul_sub, mul_one, ← mul_assoc, Units.mul_inv, one_mul] using hprod


end

section

variable {E ι α : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [Fintype α]

local instance : Fact (1 ≤ (2 : ℝ≥0∞)) := ⟨by norm_num⟩

private def diagOp (pick : ι → α) (a : α → E →L[ℂ] E) :
    lp (fun _ : ι => E) 2 →L[ℂ] lp (fun _ : ι => E) 2 :=
  lp.mapCLM 2 (fun i => a (pick i)) (norm_nonneg a) (fun i => norm_le_pi_norm a (pick i))

private theorem diagOp_apply (pick : ι → α) (a : α → E →L[ℂ] E)
    (x : lp (fun _ : ι => E) 2) (i : ι) :
    diagOp pick a x i = a (pick i) (x i) := rfl

private def diagonal (pick : ι → α) :
    (α → E →L[ℂ] E) →L[ℂ] (lp (fun _ : ι => E) 2 →L[ℂ] lp (fun _ : ι => E) 2) :=
  LinearMap.mkContinuous
    { toFun := diagOp pick
      map_add' := by
        intro a b
        ext x i
        change diagOp pick (a+b) x i = diagOp pick a x i + diagOp pick b x i
        simp only [diagOp_apply, ContinuousLinearMap.add_apply, Pi.add_apply]
      map_smul' := by
        intro c a
        ext x i
        change diagOp pick (c • a) x i = c • diagOp pick a x i
        simp only [diagOp_apply, ContinuousLinearMap.smul_apply, Pi.smul_apply] }
    1 (by
      intro a
      change ‖diagOp pick a‖ ≤ 1 * ‖a‖
      rw [one_mul]
      exact lp.norm_mapCLM_le _ _ _ _)

private def diagonalHom (pick : ι → α) :
    (α → E →L[ℂ] E) →+* (lp (fun _ : ι => E) 2 →L[ℂ] lp (fun _ : ι => E) 2) where
  toFun := diagOp pick
  map_one' := by
    ext x i
    simp only [diagOp_apply, Pi.one_apply, ContinuousLinearMap.one_apply]
  map_mul' := by
    intro a b
    ext x i
    simp only [diagOp_apply, Pi.mul_apply, ContinuousLinearMap.mul_apply]
  map_zero' := (diagonal pick).map_zero
  map_add' := (diagonal pick).map_add

end
section

variable {A : Type*} [NormedRing A] [CompleteSpace A] [NormedAlgebra ℝ A]

private def asUnits {X : Type*} [TopologicalSpace X] (f : X → A)
    (hf : Continuous f) (h : ∀ x, IsUnit (f x)) : C(X, Aˣ) where
  toFun x := (h x).unit
  continuous_toFun := Units.isOpenEmbedding_val.isEmbedding.continuous_iff.mpr (by
    simpa only [Function.comp_def, IsUnit.unit_spec] using hf)

private theorem asUnits_apply {X : Type*} [TopologicalSpace X] (f : X → A)
    (hf : Continuous f) (h : ∀ x, IsUnit (f x)) (x : X) :
    (asUnits f hf h x : A) = f x := IsUnit.unit_spec _

private def cornerRotation (b : Aˣ) (p q j k : A) (t : I) : A :=
  let x := j * (↑b⁻¹ : A) * (1-q)
  let y := (b : A)*k
  planeRotation (x*y+y*x) (x-y) (Real.cos ((t : ℝ) * (Real.pi/2)))
    (Real.sin ((t : ℝ) * (Real.pi/2)))

private theorem cornerRotation_cont (p q j k : A) :
    Continuous (fun z : I × Aˣ => cornerRotation z.2 p q j k z.1) := by
  have hc := (continuous_subtype_val.comp continuous_fst : Continuous (fun z : I × Aˣ => (z.1 : ℝ))).mul_const (Real.pi/2)
  have hx : Continuous (fun z : I × Aˣ => j * (↑z.2⁻¹ : A) * (1-q)) :=
    (continuous_const.mul (Units.continuous_coe_inv.comp continuous_snd)).mul_const _
  have hy : Continuous (fun z : I × Aˣ => (z.2 : A)*k) :=
    (Units.continuous_val.comp continuous_snd).mul_const _
  exact (continuous_const.add ((Real.continuous_cos.comp hc).sub continuous_const |>.smul
    ((hx.mul hy).add (hy.mul hx)))).add ((Real.continuous_sin.comp hc).smul (hx.sub hy))

set_option maxHeartbeats 1200000 in
private theorem corner_rotation_homotopy {X : Type*} [TopologicalSpace X]
    (b : C(X, Aˣ)) {p q j k : A}
    (hqj : q*j = j) (hpk : p*k = k) (hkq : k*q = k)
    (hjk : j*k = q) (hkj : k*j = p) (hcorner : ∀ z, q*(b z : A)*p = 0) :
    ∃ v : C(X, Aˣ), Nonempty (b.Homotopy v) ∧ ∀ z, (v z : A)*p = j := by
  let R (z : I × X) := cornerRotation (b z.2) p q j k z.1
  have hPair : Continuous (fun z : I × X => (z.1, b z.2)) :=
    continuous_fst.prodMk (b.continuous.comp continuous_snd)
  have hR : Continuous R := by
    change Continuous ((fun z : I × Aˣ => cornerRotation z.2 p q j k z.1) ∘ (fun z : I × X => (z.1, b z.2)))
    exact Continuous.comp (cornerRotation_cont p q j k) hPair
  have hr z := transported_corner (Units.inv_mul (b z)) hqj hpk hkq hjk hkj (hcorner z)
  have hu (z : I × X) : IsUnit (R z) := by
    let x := j * (↑(b z.2)⁻¹ : A) * (1-q)
    let y := (b z.2 : A)*k
    have hxy : x*x = 0 ∧ y*y = 0 ∧ x*y*x = x ∧ y*x*y = y := by
      exact ⟨(hr z.2).1, (hr z.2).2.1, (hr z.2).2.2.1, (hr z.2).2.2.2.1⟩
    obtain ⟨hp, hd, hd', hdd⟩ := rotation_conditions hxy.1 hxy.2.1 hxy.2.2.1 hxy.2.2.2
    exact (rotationUnit hp hd hd' hdd ((z.1 : ℝ) * (Real.pi/2))).isUnit
  let f := asUnits (fun z => R z * (b z.2 : A))
    (hR.mul (Units.continuous_val.comp (b.continuous.comp continuous_snd)))
    (fun z => (hu z).mul (b z.2).isUnit)
  let v : C(X, Aˣ) := ⟨fun x => f (1,x), f.continuous.comp (continuous_const.prodMk continuous_id)⟩
  refine ⟨v, ⟨⟨f, ?_, fun _ => rfl⟩⟩, ?_⟩
  · intro x
    apply Units.ext
    change (f (0,x) : A) = (b x : A)
    rw [asUnits_apply]
    simp [R, cornerRotation, planeRotation]
  · intro x
    change (f (1,x) : A)*p = j
    rw [asUnits_apply]
    simpa [R, cornerRotation] using (hr x).2.2.2.2

-- A small corner perturbation, two rotations, and a shear produce a fixed summand.
set_option maxHeartbeats 1200000 in
private theorem compact_fixed_corner {X : Type*} [TopologicalSpace X] [CompactSpace X]
    (a : C(X, Aˣ)) {p q j k : A} (hp : p*p = p) (hq : q*q = q) (hpq : p*q = 0)
    (hqp : q*p = 0) (hqj : q*j = j) (hpk : p*k = k) (hkq : k*q = k)
    (hjk : j*k = q) (hkj : k*j = p)
    (hsmall : ∀ (z : X) (t : I), IsUnit ((a z : A) - (t : ℝ) • (q*(a z : A)*p))) :
    ∃ v : C(X, Aˣ), Nonempty (a.Homotopy v) ∧
      ∀ z, (v z : A)*p = p ∧ p*(v z : A) = p := by
  let ca : C(I × X, Aˣ) := asUnits (fun z => (a z.2 : A) - (z.1 : ℝ) • (q*(a z.2 : A)*p))
    (by fun_prop) (fun z => hsmall z.2 z.1)
  let b : C(X, Aˣ) := ⟨fun z => ca (1,z), ca.continuous.comp (continuous_const.prodMk continuous_id)⟩
  have hab : a.Homotopy b := ⟨ca, by
    intro z
    apply Units.ext
    change (ca (0,z) : A) = (a z : A)
    rw [asUnits_apply]
    simp, fun _ => rfl⟩
  have hcorner z : q*(b z : A)*p = 0 := by
    change q*(ca (1,z) : A)*p = 0
    rw [asUnits_apply]
    change q*((a z : A) - (1 : ℝ) • (q*(a z : A)*p))*p = 0
    simp only [one_smul, mul_sub, sub_mul]
    have hh : q*(q*(a z : A)*p)*p = (q*q)*(a z : A)*(p*p) := by noncomm_ring
    rw [hh, hq, hp, sub_self]
  obtain ⟨w, ⟨hbw⟩, hw⟩ := corner_rotation_homotopy b hqj hpk hkq hjk hkj hcorner
  have hkk : k*k = 0 := by
    calc
      k*k = (k*q)*(p*k) := by rw [hkq, hpk]
      _ = k*(q*p)*k := by noncomm_ring
      _ = 0 := by simp [hqp]
  have hjp : j*p = j := by rw [← hkj, ← mul_assoc, hjk, hqj]
  have hjj : j*j = 0 := by
    calc
      j*j = (j*p)*(q*j) := by rw [hjp, hqj]
      _ = j*(p*q)*j := by noncomm_ring
      _ = 0 := by simp [hpq]
  obtain ⟨hP, hPd, hdP, hd⟩ := rotation_conditions hkk hjj (by rw [hkj, hpk]) (by rw [hjk, hqj])
  let rot (t : I) := rotationUnit hP hPd hdP hd ((t : ℝ) * (Real.pi/2))
  have hcrot : Continuous rot := by
    apply Units.isOpenEmbedding_val.isEmbedding.continuous_iff.mpr
    change Continuous (fun t : I => planeRotation (k*j+j*k) (k-j)
      (Real.cos ((t : ℝ) * (Real.pi/2))) (Real.sin ((t : ℝ) * (Real.pi/2))))
    unfold planeRotation
    fun_prop
  let s : C(I × X,Aˣ) := ⟨fun z => rot z.1 * w z.2,
    (hcrot.comp continuous_fst).mul (w.continuous.comp continuous_snd)⟩
  let c : C(X,Aˣ) := ⟨fun z => s (1,z), s.continuous.comp (continuous_const.prodMk continuous_id)⟩
  have hwc : w.Homotopy c := ⟨s, by
    intro z
    apply Units.ext
    change planeRotation (k*j+j*k) (k-j) (Real.cos ((0 : ℝ) * (Real.pi/2)))
      (Real.sin ((0 : ℝ) * (Real.pi/2))) * (w z : A) = w z
    simp [planeRotation], fun _ => rfl⟩
  have hc z : (c z : A)*p = p := by
    change (rot 1 : A) * (w z : A) * p = p
    rw [mul_assoc, hw]
    simpa [rot, rotationUnit, hkj] using
      (planeRotation_quarter_mul hjj (by rw [hjk, hqj]) :
        planeRotation (k*j+j*k) (k-j) (Real.cos (Real.pi/2)) (Real.sin (Real.pi/2)) * j = k*j)
  let n (z : X) := p*(c z : A)*(1-p)
  let d : C(I × X,Aˣ) := asUnits (fun z => (c z.2 : A) - (z.1 : ℝ) • n z.2)
    (by dsimp [n]; fun_prop) (fun z => (delete_shear hp (hc z.2) (c z.2).isUnit).1 z.1)
  let v : C(X,Aˣ) := ⟨fun z => d (1,z), d.continuous.comp (continuous_const.prodMk continuous_id)⟩
  have hcv : c.Homotopy v := ⟨d, by
    intro z
    apply Units.ext
    change (d (0,z) : A) = (c z : A)
    rw [asUnits_apply]
    simp, fun _ => rfl⟩
  refine ⟨v, ⟨((hab.trans hbw).trans hwc).trans hcv⟩, fun z => ?_⟩
  change (d (1,z) : A)*p = p ∧ p*(d (1,z) : A) = p
  rw [asUnits_apply]
  simpa [n] using (delete_shear hp (hc z) (c z).isUnit).2

end
section

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

local instance : Fact (1 ≤ (2 : ℝ≥0∞)) := ⟨by norm_num⟩

private abbrev Seq (E : Type*) [NormedAddCommGroup E] := lp (fun _ : ℕ => E) 2

private def lpReindex {ι κ : Type*} (e : ι ≃ κ) :
    lp (fun _ : κ => E) 2 ≃ₗᵢ[ℂ] lp (fun _ : ι => E) 2 where
  toFun x := ⟨fun i => x (e i), by
    change Memℓp _ (2 : ℝ≥0∞)
    rw [memℓp_gen_iff (by norm_num)]
    exact e.summable_iff.mpr ((memℓp_gen_iff (by norm_num)).mp x.property)⟩
  invFun x := ⟨fun i => x (e.symm i), by
    change Memℓp _ (2 : ℝ≥0∞)
    rw [memℓp_gen_iff (by norm_num)]
    exact e.symm.summable_iff.mpr ((memℓp_gen_iff (by norm_num)).mp x.property)⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  left_inv x := lp.ext (by funext i; change x (e (e.symm i)) = x i; simp)
  right_inv x := lp.ext (by funext i; change x (e.symm (e i)) = x i; simp)
  norm_map' x := by
    rw [lp.norm_eq_tsum_rpow (show 0 < (2 : ℝ≥0∞).toReal by norm_num),
      lp.norm_eq_tsum_rpow (show 0 < (2 : ℝ≥0∞).toReal by norm_num)]
    congr 1
    exact e.tsum_eq (fun i => ‖x i‖ ^ (2 : ℝ≥0∞).toReal)

private def maskHom (m : ℕ → Bool) : (Bool → E →L[ℂ] E) →+* (Seq E →L[ℂ] Seq E) :=
  diagonalHom m

private def maskUnit (m : ℕ → Bool) (a : (E →L[ℂ] E)ˣ) : (Seq E →L[ℂ] Seq E)ˣ :=
  Units.map (maskHom m).toMonoidHom (MulEquiv.piUnits.symm (fun i : Bool => if i then a else 1))

private theorem maskUnit_apply (m : ℕ → Bool) (a : (E →L[ℂ] E)ˣ) (x : Seq E) (n : ℕ) :
    (maskUnit m a : Seq E →L[ℂ] Seq E) x n =
      if m n then (a : E →L[ℂ] E) (x n) else x n := by
  change ((↑(if m n then a else 1) : E →L[ℂ] E) (x n)) = _
  split <;> rfl

private theorem maskUnit_cont (m : ℕ → Bool) [CompleteSpace E] :
    Continuous (maskUnit (E := E) m) := by
  apply Units.isOpenEmbedding_val.isEmbedding.continuous_iff.mpr
  change Continuous (fun a : (E →L[ℂ] E)ˣ => diagonal m (fun i => (↑(if i then a else 1) : E →L[ℂ] E)))
  refine (diagonal m).continuous.comp (continuous_pi fun i => ?_)
  cases i
  · exact continuous_const
  · exact Units.continuous_val

private def paritySwap (offset : ℕ) (n : ℕ) : ℕ :=
  if n < offset then n else if (n-offset) % 2 = 0 then n+1 else n-1

private def swapPerm (offset : ℕ) : Equiv.Perm ℕ :=
  (show Function.Involutive (paritySwap offset) from by
    intro n
    by_cases h : n < offset
    · simp [paritySwap, h]
    · by_cases h' : (n-offset)%2 = 0
      · have hn : ¬ n+1 < offset := by omega
        have hn' : ¬ ((n+1-offset)%2 = 0) := by omega
        simp [paritySwap, h, h', hn, hn']
      · have hn : ¬ n-1 < offset := by omega
        have hn' : (n-1-offset)%2 = 0 := by omega
        simp [paritySwap, h, h', hn, hn', show n-1+1=n by omega]).toPerm _

private def leftMask (k : ℕ) (n : ℕ) : Bool := decide (k ≤ n ∧ (n-k)%2 = 0)

private def rightMask (k : ℕ) (n : ℕ) : Bool := decide (k ≤ n ∧ (n-k)%2 = 1)

private def swapMap (k : ℕ) : Seq E →L[ℂ] Seq E :=
  (lpReindex (E := E) (swapPerm k)).toLinearIsometry.toContinuousLinearMap

private def maskProj (m : ℕ → Bool) : Seq E →L[ℂ] Seq E :=
  maskHom m (fun b => if b then 1 else 0)

private theorem maskProj_apply (m : ℕ → Bool) (x : Seq E) (n : ℕ) :
    maskProj m x n = if m n then x n else 0 := by
  change (if m n then (1 : E →L[ℂ] E) else 0) (x n) = _
  split <;> rfl

private theorem swapMap_apply (k : ℕ) (x : Seq E) (n : ℕ) :
    swapMap k x n = x (paritySwap k n) := rfl

private def swapL (k : ℕ) : Seq E →L[ℂ] Seq E := maskProj (leftMask k) * swapMap k
private def swapR (k : ℕ) : Seq E →L[ℂ] Seq E := maskProj (rightMask k) * swapMap k

private theorem leftMask_swap (k n : ℕ) : leftMask k (paritySwap k n) = rightMask k n := by
  unfold leftMask rightMask paritySwap
  apply Bool.decide_congr
  split
  · omega
  · split <;> omega

private theorem rightMask_swap (k n : ℕ) : rightMask k (paritySwap k n) = leftMask k n := by
  unfold leftMask rightMask paritySwap
  apply Bool.decide_congr
  split
  · omega
  · split <;> omega

private theorem paritySwap_sq (k n : ℕ) : paritySwap k (paritySwap k n) = n :=
  (swapPerm k).left_inv n

private theorem masks_cases (k n : ℕ) :
    (leftMask k n = true ∧ rightMask k n = false) ∨
      (leftMask k n = false ∧ rightMask k n = true) ∨
      (leftMask k n = false ∧ rightMask k n = false) := by
  simp only [leftMask, rightMask, decide_eq_true_eq, decide_eq_false_iff_not]
  omega

private theorem swapL_apply (k : ℕ) (x : Seq E) (n : ℕ) :
    swapL k x n = if leftMask k n then x (paritySwap k n) else 0 := by
  rw [swapL, ContinuousLinearMap.mul_apply, maskProj_apply, swapMap_apply]

private theorem swapR_apply (k : ℕ) (x : Seq E) (n : ℕ) :
    swapR k x n = if rightMask k n then x (paritySwap k n) else 0 := by
  rw [swapR, ContinuousLinearMap.mul_apply, maskProj_apply, swapMap_apply]

private theorem swap_conditions (k : ℕ) :
    let x := swapL (E := E) k
    let y := swapR (E := E) k
    x*x = 0 ∧ y*y = 0 ∧ x*y*x = x ∧ y*x*y = y := by
  dsimp only
  refine ⟨?_, ?_, ?_, ?_⟩ <;> apply ContinuousLinearMap.ext <;> intro v <;>
    apply lp.ext <;> funext n <;>
    rcases masks_cases k n with h | h | h <;>
    simp [ContinuousLinearMap.mul_apply, swapL_apply, swapR_apply, leftMask_swap,
      rightMask_swap, paritySwap_sq, h.1, h.2, lp.coeFn_zero]

private def blockRotation (k : ℕ) (t : I) : (Seq E →L[ℂ] Seq E)ˣ :=
  let h := swap_conditions (E := E) k
  let h' := rotation_conditions h.1 h.2.1 h.2.2.1 h.2.2.2
  rotationUnit h'.1 h'.2.1 h'.2.2.1 h'.2.2.2 ((t : ℝ) * (Real.pi/2))

private theorem blockRotation_cont (k : ℕ) [CompleteSpace E] :
    Continuous (blockRotation (E := E) k) := by
  apply Units.isOpenEmbedding_val.isEmbedding.continuous_iff.mpr
  change Continuous (fun t : I => planeRotation _ _ (Real.cos ((t : ℝ) * (Real.pi/2)))
    (Real.sin ((t : ℝ) * (Real.pi/2))))
  unfold planeRotation
  fun_prop

private theorem blockRotation_zero (k : ℕ) : blockRotation (E := E) k 0 = 1 := by
  apply Units.ext
  change planeRotation _ _ (Real.cos ((0 : ℝ) * (Real.pi/2)))
    (Real.sin ((0 : ℝ) * (Real.pi/2))) = 1
  rw [zero_mul, planeRotation_zero]

private theorem blockRotation_one_commute (k : ℕ) (a : (E →L[ℂ] E)ˣ) :
    blockRotation k 1 * maskUnit (rightMask k) a =
      maskUnit (leftMask k) a * blockRotation k 1 := by
  apply Units.ext
  have h (x : Seq E) (n : ℕ) :
      (↑(blockRotation (E := E) k 1) : Seq E →L[ℂ] Seq E) x n =
        if leftMask k n then x (paritySwap k n) else
          if rightMask k n then -x (paritySwap k n) else x n := by
    change planeRotation (A := Seq E →L[ℂ] Seq E) (swapL k*swapR k+swapR k*swapL k) (swapL k-swapR k)
      (Real.cos ((1 : ℝ) * (Real.pi/2))) (Real.sin ((1 : ℝ) * (Real.pi/2))) x n = _
    rw [one_mul, planeRotation_quarter]
    rcases masks_cases k n with hh | hh | hh <;>
      simp [ContinuousLinearMap.mul_apply, swapL_apply, swapR_apply, leftMask_swap,
          rightMask_swap, paritySwap_sq, hh.1, hh.2, ContinuousLinearMap.sub_apply,
          ContinuousLinearMap.add_apply, lp.coeFn_add, lp.coeFn_sub, Pi.add_apply, Pi.sub_apply]
  apply ContinuousLinearMap.ext
  intro x
  apply lp.ext
  funext n
  change (↑(blockRotation (E := E) k 1) : Seq E →L[ℂ] Seq E) ((maskUnit (rightMask k) a : Seq E →L[ℂ] Seq E) x) n =
    (maskUnit (leftMask k) a : Seq E →L[ℂ] Seq E) ((↑(blockRotation (E := E) k 1) : Seq E →L[ℂ] Seq E) x) n
  simp only [h, maskUnit_apply]
  rcases masks_cases k n with hh | hh | hh <;>
    simp [hh.1, hh.2, rightMask_swap]

private def pairedCancellation (k : ℕ) (z : I × (E →L[ℂ] E)ˣ) : (Seq E →L[ℂ] Seq E)ˣ :=
  maskUnit (leftMask k) z.2 * blockRotation k z.1 * maskUnit (rightMask k) z.2⁻¹ *
    (blockRotation k z.1)⁻¹

private theorem pairedCancellation_cont (k : ℕ) [CompleteSpace E] :
    Continuous (pairedCancellation (E := E) k) := by
  have h : Continuous (fun z : I × (E →L[ℂ] E)ˣ => blockRotation (E := E) k z.1) :=
    (blockRotation_cont (E := E) k).comp continuous_fst
  exact (((maskUnit_cont _).comp continuous_snd).mul h |>.mul
    ((maskUnit_cont _).comp continuous_snd.inv)).mul h.inv

private theorem maskUnit_mul (m : ℕ → Bool) (a b : (E →L[ℂ] E)ˣ) :
    maskUnit m (a*b) = maskUnit m a * maskUnit m b := by
  apply Units.ext
  apply ContinuousLinearMap.ext
  intro x
  apply lp.ext
  funext n
  change (maskUnit m (a*b) : Seq E →L[ℂ] Seq E) x n =
    (maskUnit m a : Seq E →L[ℂ] Seq E) ((maskUnit m b : Seq E →L[ℂ] Seq E) x) n
  cases hh : m n <;> simp [maskUnit_apply, hh, ContinuousLinearMap.mul_apply]

private theorem maskUnit_one (m : ℕ → Bool) :
    maskUnit m (1 : (E →L[ℂ] E)ˣ) = 1 := by
  apply Units.ext
  apply ContinuousLinearMap.ext
  intro x
  apply lp.ext
  funext n
  change (↑(maskUnit (E := E) m 1) : Seq E →L[ℂ] Seq E) x n = x n
  simp [maskUnit_apply]

private theorem pairedCancellation_one (k : ℕ) (a : (E →L[ℂ] E)ˣ) :
    pairedCancellation k (1,a) = 1 := by
  change maskUnit (leftMask k) a * blockRotation k 1 * maskUnit (rightMask k) a⁻¹ *
    (blockRotation k 1)⁻¹ = 1
  rw [mul_assoc (maskUnit _ a), blockRotation_one_commute, ← mul_assoc, ← maskUnit_mul]
  simp [maskUnit_one]

/-- Cancel the two alternating diagonals, one starting at coordinate zero and one at one. -/
private def cancelHead (z : I × (E →L[ℂ] E)ˣ) : (Seq E →L[ℂ] Seq E)ˣ :=
  pairedCancellation 0 z * pairedCancellation 1 z

private theorem cancelHead_cont [CompleteSpace E] :
    Continuous (cancelHead (E := E)) :=
  (pairedCancellation_cont 0).mul (pairedCancellation_cont 1)

private theorem cancelHead_zero (a : (E →L[ℂ] E)ˣ) :
    cancelHead (0,a) = maskUnit (fun n => decide (n = 0)) a := by
  have h (k : ℕ) : pairedCancellation k (0,a) =
      maskUnit (leftMask k) a * maskUnit (rightMask k) a⁻¹ := by
    simp [pairedCancellation, blockRotation_zero]
  rw [cancelHead, h, h]
  apply Units.ext
  apply ContinuousLinearMap.ext
  intro x
  apply lp.ext
  funext n
  simp only [Units.val_mul, ContinuousLinearMap.mul_apply, maskUnit_apply]
  by_cases h0 : n = 0
  · subst n
    simp [leftMask, rightMask]
  · have h1 : rightMask 0 n = leftMask 1 n := by
      simp only [rightMask, leftMask, decide_eq_decide]
      omega
    have h2 : leftMask 0 n = rightMask 1 n := by
      simp only [rightMask, leftMask, decide_eq_decide]
      omega
    rw [← h1, ← h2]
    rcases masks_cases 0 n with hh | hh | hh <;> simp [hh.1, hh.2, h0]
    · exact DFunLike.congr_fun (Units.mul_inv a) (x n)
    · exact DFunLike.congr_fun (Units.inv_mul a) (x n)

end
section

local instance : Fact (1 ≤ (2 : ℝ≥0∞)) := ⟨by norm_num⟩

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]

private theorem countable_orthonormal [TopologicalSpace.SeparableSpace E] {ι : Type*}
    {b : ι → E} (hb : Orthonormal ℂ b) : Countable ι := by
  let s (i : ι) := Metric.ball (b i) (1/2)
  refine Pairwise.countable_of_isOpen_disjoint (s := s) ?_ (fun _ => Metric.isOpen_ball)
    (fun i => ⟨b i, Metric.mem_ball_self (by norm_num)⟩)
  intro i j hij
  apply Set.disjoint_left.mpr
  intro x hi hj
  have hi' : dist (b i) x < 1/2 := by simpa [s, Metric.mem_ball, dist_comm] using hi
  have hj' : dist x (b j) < 1/2 := hj
  have hlt := (dist_triangle (b i) x (b j)).trans_lt (add_lt_add hi' hj')
  have hsq : dist (b i) (b j) ^ 2 = 2 := by
    rw [dist_eq_norm, @norm_sub_sq ℂ, hb.1 i, hb.1 j, hb.2 hij]
    norm_num
  nlinarith [dist_nonneg (x := b i) (y := b j)]

private def seqBasis {ι : Type*} (b : HilbertBasis ι ℂ E) :
    HilbertBasis (ℕ × ι) ℂ (Seq E) := by
  classical
  let v (p : ℕ × ι) : Seq E := lp.single 2 p.1 (b p.2)
  have hv : Orthonormal ℂ v := by
    rw [orthonormal_iff_ite]
    intro i j
    rcases i with ⟨i,p⟩
    rcases j with ⟨j,q⟩
    by_cases h : i = j
    · subst j
      simpa [v, lp.inner_single_left, lp.single_apply_self] using
        (orthonormal_iff_ite.mp b.orthonormal p q)
    · simp [v, lp.inner_single_left, lp.single_apply_ne _ _ _ (Ne.symm h), h]
  refine HilbertBasis.mkOfOrthogonalEqBot hv (eq_bot_iff.mpr fun x hx => ?_)
  have h := (mem_orthogonal_span_range v x).mp hx
  change x = 0
  apply lp.ext
  funext i
  have hb (p : ι) : b.repr (x i) p = 0 := by
    rw [HilbertBasis.repr_apply_apply]
    simpa [v, lp.inner_single_left] using h (i,p)
  have he : b.repr (x i) = 0 := lp.ext (funext hb)
  exact b.repr.injective (by simpa using he)

private def fixedToTail {f : ℕ → H} (hf : Orthonormal ℂ f)
    [Nontrivial E] [TopologicalSpace.SeparableSpace E] :
    closedSpan f ≃ₗᵢ[ℂ] Seq E := by
  classical
  let ι := (exists_hilbertBasis (𝕜 := ℂ) (E := E)).choose
  let b := (exists_hilbertBasis (𝕜 := ℂ) (E := E)).choose_spec.choose
  haveI : Countable ι := countable_orthonormal b.orthonormal
  haveI : Nonempty ι := by
    by_contra h
    haveI : IsEmpty ι := not_nonempty_iff.mp h
    haveI : Subsingleton (lp (fun _ : ι => ℂ) 2) :=
      ⟨fun x y => lp.ext (funext fun i => isEmptyElim i)⟩
    exact not_subsingleton E b.repr.injective.subsingleton
  let e : (ℕ × ι) ≃ ℕ := nonempty_equiv_of_countable.some
  exact (spanHilbertBasis hf).repr.trans ((lpReindex e).trans (seqBasis b).repr.symm)

private def lpInject (n : ℕ) : E →ₗᵢ[ℂ] Seq E where
  toLinearMap := lp.lsingle (E := fun _ : ℕ => E) 2 n
  norm_map' x := lp.norm_single (E := fun _ : ℕ => E) (by norm_num) n x

private def blockInclusion (F : Submodule ℂ H) [CompleteSpace F]
    (e : F ≃ₗᵢ[ℂ] Seq Fᗮ) (n : ℕ) : Fᗮ →ₗᵢ[ℂ] H :=
  match n with
  | 0 => Fᗮ.subtypeₗᵢ
  | n+1 => F.subtypeₗᵢ.comp (e.symm.toLinearIsometry.comp (lpInject (E := Fᗮ) n))

private theorem block_isHilbertSum (F : Submodule ℂ H) [CompleteSpace F]
    (e : F ≃ₗᵢ[ℂ] Seq Fᗮ) :
    IsHilbertSum ℂ (fun _ : ℕ => Fᗮ) (blockInclusion F e) := by
  classical
  refine IsHilbertSum.mk ?_ ?_
  · intro i j hij v w
    cases i with
    | zero =>
      cases j with
      | zero => exact (hij rfl).elim
      | succ j =>
        change ⟪(v : H), ((e.symm (lp.single 2 j w)) : H)⟫_ℂ = 0
        exact inner_left_of_mem_orthogonal (e.symm (lp.single 2 j w)).property v.property
    | succ i =>
      cases j with
      | zero =>
        change ⟪((e.symm (lp.single 2 i v)) : H), (w : H)⟫_ℂ = 0
        exact inner_right_of_mem_orthogonal (e.symm (lp.single 2 i v)).property w.property
      | succ j =>
        change ⟪((e.symm (lp.single 2 i v)) : H), ((e.symm (lp.single 2 j w)) : H)⟫_ℂ = 0
        show ⟪e.symm (lp.single 2 i v), e.symm (lp.single 2 j w)⟫_ℂ = 0
        rw [LinearIsometryEquiv.inner_map_map, lp.inner_single_left,
          lp.single_apply_ne _ _ _ (fun h => hij (congrArg Nat.succ h)), inner_zero_right]
  · let K := (⨆ i, LinearMap.range (blockInclusion F e i).toLinearMap).topologicalClosure
    have hk (i : ℕ) (x : Fᗮ) : blockInclusion F e i x ∈ K :=
      Submodule.le_topologicalClosure _ (le_iSup (fun i => LinearMap.range
        (blockInclusion F e i).toLinearMap) i (LinearMap.mem_range_self _ x))
    have hW : Fᗮ ≤ K := by
      intro x hx
      exact hk 0 ⟨x,hx⟩
    have hK : IsClosed (K : Set H) := Submodule.isClosed_topologicalClosure _
    have hF : F ≤ K := by
      intro x hx
      let y : F := ⟨x,hx⟩
      let L : Seq Fᗮ →L[ℂ] H :=
        F.subtypeₗᵢ.toContinuousLinearMap.comp e.symm.toLinearIsometry.toContinuousLinearMap
      have hsum := (lp.hasSum_single (by norm_num) (e y)).mapL L
      have hy : L (e y) = x := by change (e.symm (e y) : H) = x; rw [e.symm_apply_apply]
      rw [hy] at hsum
      refine hK.mem_of_tendsto hsum ?_
      exact Filter.Eventually.of_forall fun t => Submodule.sum_mem K (fun i _ => hk (i+1) (e y i))
    exact (F.isCompl_orthogonal.sup_eq_top.ge).trans (sup_le hF hW)

private def cornerRestrict (F : Submodule ℂ H) [CompleteSpace F] :
    (H →L[ℂ] H) →L[ℂ] (Fᗮ →L[ℂ] Fᗮ) :=
  let W : Submodule ℂ H := Fᗮ
  (ContinuousLinearMap.compL ℂ W H W (Fᗮ.orthogonalProjectionOnto)).comp
    (ContinuousLinearMap.flip (ContinuousLinearMap.compL ℂ W H H)
      (Fᗮ : Submodule ℂ H).subtypeₗᵢ.toContinuousLinearMap)

private theorem cornerRestrict_apply (F : Submodule ℂ H) [CompleteSpace F]
    (a : Operator H) (x : Fᗮ) :
    cornerRestrict F a x = Fᗮ.orthogonalProjectionOnto (a x) := rfl

private theorem act_orthogonal {F : Submodule ℂ H} [CompleteSpace F] {a : Operator H}
    (ha : F.starProjection * a = F.starProjection) (x : Fᗮ) : a x ∈ Fᗮ := by
  rw [← F.starProjection_apply_eq_zero_iff, ← ContinuousLinearMap.mul_apply, ha,
    F.starProjection_apply_eq_zero_iff]
  exact x.property

private theorem act_fixed {F : Submodule ℂ H} [CompleteSpace F] {a : Operator H}
    (ha : a * F.starProjection = F.starProjection) (x : F) : a x = x := by
  have hx : F.starProjection x = x := F.starProjection_eq_self_iff.mpr x.property
  simpa only [ContinuousLinearMap.mul_apply, hx] using DFunLike.congr_fun ha (x : H)

private def restrictUnit (F : Submodule ℂ H) [CompleteSpace F] (a : (Operator H)ˣ)
    (ha : F.starProjection * (a : Operator H) = F.starProjection) : (Fᗮ →L[ℂ] Fᗮ)ˣ where
  val := cornerRestrict F a
  inv := cornerRestrict F (↑a⁻¹ : Operator H)
  val_inv := by
    have ha' : F.starProjection * (↑a⁻¹ : Operator H) = F.starProjection := by
      conv_lhs => rw [← ha, mul_assoc, Units.mul_inv, mul_one]
    apply ContinuousLinearMap.ext
    intro x
    apply Subtype.ext
    simp only [ContinuousLinearMap.mul_apply, cornerRestrict_apply,
      Submodule.coe_orthogonalProjectionOnto_apply, ContinuousLinearMap.one_apply]
    rw [Fᗮ.starProjection_eq_self_iff.mpr (act_orthogonal ha' x)]
    have h := DFunLike.congr_fun (Units.mul_inv a) (x : H)
    rw [ContinuousLinearMap.mul_apply, ContinuousLinearMap.one_apply] at h
    rw [h, Fᗮ.starProjection_eq_self_iff.mpr x.property]
  inv_val := by
    apply ContinuousLinearMap.ext
    intro x
    apply Subtype.ext
    simp only [ContinuousLinearMap.mul_apply, cornerRestrict_apply,
      Submodule.coe_orthogonalProjectionOnto_apply, ContinuousLinearMap.one_apply]
    rw [Fᗮ.starProjection_eq_self_iff.mpr (act_orthogonal ha x)]
    have h := DFunLike.congr_fun (Units.inv_mul a) (x : H)
    rw [ContinuousLinearMap.mul_apply, ContinuousLinearMap.one_apply] at h
    rw [h, Fᗮ.starProjection_eq_self_iff.mpr x.property]

private theorem conjugated_fixed (F : Submodule ℂ H) [CompleteSpace F]
    (e : F ≃ₗᵢ[ℂ] Seq Fᗮ) (a : (Operator H)ˣ)
    (ha : F.starProjection * (a : Operator H) = F.starProjection)
    (hb : (a : Operator H) * F.starProjection = F.starProjection) :
    let Ψ := (block_isHilbertSum F e).linearIsometryEquiv.toContinuousLinearEquiv
    Units.map Ψ.conjContinuousAlgEquiv.toAlgEquiv.toMonoidHom a =
      maskUnit (fun n => decide (n = 0)) (restrictUnit F a ha) := by
  classical
  intro Ψ
  apply Units.ext
  apply lp.ext_continuousLinearMap (by norm_num : (2 : ℝ≥0∞) ≠ ⊤)
  intro n
  apply ContinuousLinearMap.ext
  intro x
  apply (block_isHilbertSum F e).linearIsometryEquiv.symm.injective
  change (block_isHilbertSum F e).linearIsometryEquiv.symm (Ψ ((a : Operator H) (Ψ.symm (lp.single 2 n x)))) =
    (block_isHilbertSum F e).linearIsometryEquiv.symm
      ((maskUnit (fun n : ℕ => decide (n = 0)) (restrictUnit F a ha) : Seq Fᗮ →L[ℂ] Seq Fᗮ) (lp.single 2 n x))
  change (block_isHilbertSum F e).linearIsometryEquiv.symm
      ((block_isHilbertSum F e).linearIsometryEquiv
      ((a : Operator H) ((block_isHilbertSum F e).linearIsometryEquiv.symm (lp.single 2 n x)))) = _
  rw [LinearIsometryEquiv.symm_apply_apply, IsHilbertSum.linearIsometryEquiv_symm_apply_single]
  have hm : (maskUnit (fun n : ℕ => decide (n = 0)) (restrictUnit F a ha) : Seq Fᗮ →L[ℂ] Seq Fᗮ)
      (lp.single 2 n x) =
      lp.single 2 n (if n = 0 then cornerRestrict F a x else x) := by
    apply lp.ext
    funext m
    rw [maskUnit_apply]
    by_cases h : m = n
    · subst m
      simp [restrictUnit]
    · simp [lp.single_apply_ne _ _ _ h, h]
  rw [hm, IsHilbertSum.linearIsometryEquiv_symm_apply_single]
  cases n with
  | zero =>
    simp only [ite_true, blockInclusion]
    exact (Fᗮ.starProjection_eq_self_iff.mpr (act_orthogonal ha x)).symm
  | succ n =>
    simp only [Nat.succ_ne_zero, if_false, blockInclusion]
    exact act_fixed hb (e.symm (lp.single 2 n x))

end
section

open TopologicalSpace

local instance finishClosedSpanComplete {ι : Type*} (v : ι → H) :
    CompleteSpace (closedSpan v) := closedSpanComplete v

private def partialSwap (F G : Submodule ℂ H) [CompleteSpace F] [CompleteSpace G]
    (e : F ≃ₗᵢ[ℂ] G) : Operator H :=
  G.subtypeL.comp (e.toLinearIsometry.toContinuousLinearMap.comp F.orthogonalProjectionOnto)

private theorem partialSwap_left (F G : Submodule ℂ H) [CompleteSpace F] [CompleteSpace G]
    (e : F ≃ₗᵢ[ℂ] G) : G.starProjection * partialSwap F G e = partialSwap F G e := by
  ext x
  exact G.starProjection_eq_self_iff.mpr (e (F.orthogonalProjectionOnto x)).property

private theorem partialSwap_right (F G : Submodule ℂ H) [CompleteSpace F] [CompleteSpace G]
    (e : F ≃ₗᵢ[ℂ] G) : partialSwap F G e * F.starProjection = partialSwap F G e := by
  ext x
  change (e (F.orthogonalProjectionOnto (F.starProjection x)) : H) =
    (e (F.orthogonalProjectionOnto x) : H)
  rw [Submodule.orthogonalProjectionOnto_starProjection_of_le le_rfl]

private theorem partialSwap_mul (F G : Submodule ℂ H) [CompleteSpace F] [CompleteSpace G]
    (e : F ≃ₗᵢ[ℂ] G) :
    partialSwap G F e.symm * partialSwap F G e = F.starProjection := by
  ext x
  change (e.symm (G.orthogonalProjectionOnto (e (F.orthogonalProjectionOnto x))) : H) =
    (F.orthogonalProjectionOnto x : H)
  simp

private theorem fixed_cancel {X : Type*} [TopologicalSpace X]
    (a : C(X, (Operator H)ˣ)) {f : ℕ → H} (hf : Orthonormal ℂ f)
    [SeparableSpace H] (ha : ∀ x, (a x : Operator H) * (closedSpan f).starProjection = (closedSpan f).starProjection ∧
      (closedSpan f).starProjection * (a x : Operator H) = (closedSpan f).starProjection)
    [Nontrivial ((closedSpan f)ᗮ : Submodule ℂ H)] :
    Nonempty (a.Homotopy (ContinuousMap.const X 1)) := by
  let F := closedSpan f
  letI : CompleteSpace F := closedSpanComplete f
  let e := fixedToTail (E := Fᗮ) hf
  let Φ := (block_isHilbertSum F e).linearIsometryEquiv.toContinuousLinearEquiv
  let M := Φ.conjContinuousAlgEquiv
  let forward := Units.map M.toAlgEquiv.toMonoidHom
  let backward := Units.map M.symm.toAlgEquiv.toMonoidHom
  have hback : Continuous backward := by
    apply Units.isOpenEmbedding_val.isEmbedding.continuous_iff.mpr
    exact M.symm.continuous.comp Units.continuous_val
  let b (x : X) := restrictUnit F (a x) (ha x).2
  have hb : Continuous b := by
    apply (Units.isOpenEmbedding_val (R := Fᗮ →L[ℂ] Fᗮ)).isEmbedding.continuous_iff.mpr
    exact (cornerRestrict F).continuous.comp (Units.continuous_val.comp a.continuous)
  have hbc : Continuous (cancelHead (E := Fᗮ)) := cancelHead_cont
  refine ⟨⟨⟨fun z => backward (cancelHead (z.1,b z.2)),
    hback.comp (hbc.comp (continuous_fst.prodMk (hb.comp continuous_snd)))⟩, ?_, ?_⟩⟩
  · intro x
    change backward (cancelHead (0,b x)) = a x
    rw [cancelHead_zero]
    have he : forward (a x) = maskUnit (fun n => decide (n = 0)) (b x) :=
      conjugated_fixed F e (a x) (ha x).2 (ha x).1
    rw [← he]
    apply Units.ext
    exact M.symm_apply_apply (a x : Operator H)
  · intro x
    change backward (pairedCancellation 0 (1,b x) * pairedCancellation 1 (1,b x)) = 1
    rw [pairedCancellation_one, pairedCancellation_one, mul_one, map_one]

set_option maxHeartbeats 1200000 in
private theorem compact_family_null [SeparableSpace H] (hH : ¬ FiniteDimensional ℂ H)
    {X : Type*} [TopologicalSpace X] [CompactSpace X] (a : C(X, (Operator H)ˣ)) :
    Nonempty (a.Homotopy (ContinuousMap.const X 1)) := by
  classical
  obtain ⟨S,hS⟩ := compact_corner_net (Set.range a) (isCompact_range a.continuous)
  let T (b : (insert (1 : Operator H) S : Finset (Operator H))) : Operator H := b
  obtain ⟨e,f,he,hf,hzero⟩ := orthogonal_families T hH
  let F := closedSpan e
  let G := closedSpan f
  letI : CompleteSpace F := closedSpanComplete e
  letI : CompleteSpace G := closedSpanComplete f
  let p := F.starProjection
  let q := G.starProjection
  have hT (b : Operator H) (hb : b ∈ insert (1 : Operator H) S) : q*b*p = 0 :=
    closedSpan_zero_corner e f b (fun i j => hzero ⟨b,hb⟩ i j)
  have hqp : q*p = 0 := by simpa using hT 1 (Finset.mem_insert_self _ _)
  have hGF : G ⟂ F := (Submodule.starProjection_comp_starProjection_eq_zero_iff.mp hqp)
  have hpq : p*q = 0 := hGF.symm.starProjection_comp_starProjection
  let L := (spanHilbertBasis he).repr.trans (spanHilbertBasis hf).repr.symm
  let j := partialSwap F G L
  let k := partialSwap G F L.symm
  have hjk : j*k = q := partialSwap_mul G F L.symm
  have hkj : k*j = p := partialSwap_mul F G L
  have ht (x : X) (t : I) : IsUnit ((a x : Operator H) - (t : ℝ) • (q*(a x : Operator H)*p)) :=
    hS p q F.starProjection_norm_le G.starProjection_norm_le
      (fun b hb => hT b (Finset.mem_insert_of_mem hb)) (a x) (mem_range_self _) t
  obtain ⟨v,⟨hv⟩,hv'⟩ := compact_fixed_corner a F.isIdempotentElem_starProjection
    G.isIdempotentElem_starProjection hpq hqp (partialSwap_left F G L)
    (partialSwap_left G F L.symm) (partialSwap_right G F L.symm) hjk hkj ht
  have hf0 : f 0 ∈ Fᗮ := hGF (mem_closedSpan f 0)
  haveI : Nontrivial (Fᗮ : Submodule ℂ H) := ⟨⟨⟨f 0,hf0⟩, 0, fun hz =>
    (norm_ne_zero_iff.mp (by rw [hf.1 0]; exact one_ne_zero)) (congrArg Subtype.val hz)⟩⟩
  obtain ⟨hu⟩ := fixed_cancel v he hv'
  exact ⟨hv.trans hu⟩

end

end

section

open Topology Filter

private def face {ι : Type*} (s : Finset ι) : Set (ι → ℝ) :=
  {x | (∀ i ∈ s, 0 ≤ x i) ∧ (∀ i ∉ s, x i = 0) ∧ ∑ i ∈ s, x i = 1}

private def faceBoundary {ι : Type*} (s : Finset ι) : Set (ι → ℝ) :=
  {x ∈ face s | ∃ i ∈ s, x i = 0}

private theorem face_isClosed {ι : Type*} (s : Finset ι) : IsClosed (face s) := by
  have h : face s =
      ((⋂ i : s, {x : ι → ℝ | 0 ≤ x i}) ∩ (⋂ i : {i // i ∉ s}, {x : ι → ℝ | x i = 0})) ∩
        {x : ι → ℝ | ∑ i ∈ s, x i = 1} := by ext x; simp [face, and_assoc]
  rw [h]
  exact ((isClosed_iInter fun _ => isClosed_le continuous_const (continuous_apply _)).inter
    (isClosed_iInter fun _ => isClosed_eq (continuous_apply _) continuous_const)).inter
    (isClosed_eq (continuous_finset_sum _ fun _ _ => continuous_apply _) continuous_const)

private theorem face_isCompact {ι : Type*} (s : Finset ι) : IsCompact (face s) := by
  classical
  let f (i : ι) : Set ℝ := if i ∈ s then Icc 0 1 else {0}
  have hc : IsCompact (Set.pi univ f) :=
    isCompact_univ_pi fun i => by by_cases hi : i ∈ s <;> simp [f, hi, isCompact_Icc]
  refine hc.of_isClosed_subset (face_isClosed s) ?_
  rintro x ⟨hx, hx', hsum⟩ i -
  by_cases hi : i ∈ s
  · change x i ∈ f i
    simp only [f, if_pos hi, Set.mem_Icc]
    refine ⟨hx i hi, ?_⟩
    rw [← hsum]
    exact Finset.single_le_sum hx hi
  · simp [f, hi, hx' i hi]

private theorem faceBoundary_isClosed {ι : Type*} (s : Finset ι) : IsClosed (faceBoundary s) := by
  change IsClosed (face s ∩ {x | ∃ i ∈ s, x i = 0})
  refine (face_isClosed s).inter ?_
  have h : {x : ι → ℝ | ∃ i ∈ s, x i = 0} = ⋃ i : s, {x | x i = 0} := by ext x; simp
  rw [h]
  exact isClosed_iUnion_of_finite fun _ => isClosed_eq (continuous_apply _) continuous_const

private def faceCone {ι : Type*} (s : Finset ι) (hs : s.Nonempty)
    (z : I × faceBoundary s) : face s := by
  classical
  let r := (z.1 : ℝ)
  have hc : 0 < (s.card : ℝ) := by exact_mod_cast hs.card_pos
  let f (i : ι) := (1-r) * z.2.val i + if i ∈ s then r / s.card else 0
  refine ⟨f, fun i hi => ?_, fun i hi => ?_, ?_⟩
  · simp only [f, if_pos hi]
    exact add_nonneg (mul_nonneg (sub_nonneg.mpr z.1.property.2) (z.2.property.1.1 i hi))
      (div_nonneg z.1.property.1 hc.le)
  · simp [f, hi, z.2.property.1.2.1 i hi]
  · simp only [f, Finset.sum_add_distrib, ← Finset.mul_sum]
    have h : (∑ i ∈ s, if i ∈ s then r / (s.card : ℝ) else 0) = r := by
      rw [Finset.sum_congr rfl (g := fun _ => r / (s.card : ℝ)) (fun i hi => if_pos hi)]
      simp [hc.ne', mul_div_cancel₀]
    rw [h, z.2.property.1.2.2, mul_one, sub_add_cancel]

private theorem faceCone_cont {ι : Type*} (s : Finset ι) (hs : s.Nonempty) :
    Continuous (faceCone s hs) := by
  classical
  apply Continuous.subtype_mk
  apply continuous_pi
  intro i
  change Continuous (fun z : I × faceBoundary s =>
    (1-(z.1 : ℝ)) * z.2.val i + if i ∈ s then (z.1 : ℝ) / s.card else 0)
  have hc : Continuous (fun z : I × faceBoundary s => (z.1 : ℝ)) :=
    continuous_subtype_val.comp continuous_fst
  have hw : Continuous (fun z : I × faceBoundary s => z.2.val i) :=
    (continuous_apply i).comp (continuous_subtype_val.comp continuous_snd)
  have hm : Continuous (fun z : I × faceBoundary s => (1-(z.1 : ℝ)) * z.2.val i) :=
    (continuous_const.sub hc).mul hw
  by_cases hi : i ∈ s
  · simp only [if_pos hi]
    exact hm.add (hc.div_const _)
  · simpa only [if_neg hi, add_zero] using hm

private theorem faceCone_zero {ι : Type*} (s : Finset ι) (hs : s.Nonempty)
    (x : faceBoundary s) : (faceCone s hs (0,x)).val = x.val := by
  classical
  funext i
  by_cases hi : i ∈ s <;>
    change (1-(0 : ℝ))*x.val i + (if i ∈ s then 0 / (s.card : ℝ) else 0) = x.val i <;>
    simp [hi]

private theorem faceCone_fiber {ι : Type*} (s : Finset ι) (hs : s.Nonempty)
    (z w : I × faceBoundary s) (h : faceCone s hs z = faceCone s hs w) :
    z = w ∨ z.1 = 1 ∧ w.1 = 1 := by
  classical
  have hc : 0 < (s.card : ℝ) := by exact_mod_cast hs.card_pos
  have hcoord (i : ι) (hi : i ∈ s) :
      (1-(z.1 : ℝ))*z.2.val i + (z.1 : ℝ)/s.card =
      (1-(w.1 : ℝ))*w.2.val i + (w.1 : ℝ)/s.card := by
    have hh := congrArg (fun v : face s => v.val i) h
    exact (by simpa only [faceCone, hi, if_pos] using hh)
  obtain ⟨i, hi, hzi⟩ := z.2.property.2
  obtain ⟨j, hj, hwj⟩ := w.2.property.2
  have hz := hcoord i hi
  have hw := hcoord j hj
  rw [hzi, mul_zero, zero_add] at hz
  rw [hwj, mul_zero, zero_add] at hw
  have hi₀ := mul_nonneg (sub_nonneg.mpr w.1.property.2) (w.2.property.1.1 i hi)
  have hj₀ := mul_nonneg (sub_nonneg.mpr z.1.property.2) (z.2.property.1.1 j hj)
  have he : z.1 = w.1 := by
    apply Subtype.ext
    apply le_antisymm <;> apply (div_le_div_iff_of_pos_right hc).mp <;> linarith
  by_cases h1 : z.1 = 1
  · exact Or.inr ⟨h1, he.symm.trans h1⟩
  · refine Or.inl (Prod.ext he (Subtype.ext ?_))
    have hn : 1-(z.1 : ℝ) ≠ 0 := by
      intro hz
      apply h1
      apply Subtype.ext
      change (z.1 : ℝ) = 1
      linarith
    funext k
    by_cases hk : k ∈ s
    · have hh := hcoord k hk
      rw [← he] at hh
      exact mul_left_cancel₀ hn (add_right_cancel hh)
    · rw [z.2.property.1.2.1 k hk, w.2.property.1.2.1 k hk]

private theorem faceCone_surjective {ι : Type*} (s : Finset ι) (hs : s.Nonempty)
    (hb : 1 < s.card) : Function.Surjective (faceCone s hs) := by
  classical
  intro x
  obtain ⟨i, hi, hmin⟩ := s.exists_min_image x.val hs
  let m := x.val i
  let C : ℝ := s.card
  have hc : 0 < C := by dsimp [C]; exact_mod_cast hs.card_pos
  have hmc : C*m ≤ 1 := by
    calc
      _ = ∑ _ ∈ s, m := by simp [C]
      _ ≤ ∑ j ∈ s, x.val j := Finset.sum_le_sum hmin
      _ = 1 := x.property.2.2
  let t : I := ⟨C*m, mul_nonneg hc.le (x.property.1 i hi), hmc⟩
  have ht : (t : ℝ)/C = m := mul_div_cancel_left₀ _ hc.ne'
  by_cases htop : C*m = 1
  · obtain ⟨j, hj, hji⟩ := Finset.exists_mem_ne (by omega : 1 < s.card) i
    let w : ι → ℝ := fun k => if k = j then 1 else 0
    have hw : w ∈ faceBoundary s := by
      refine ⟨⟨fun k _ => by by_cases h : k = j <;> simp [w, h],
        fun k hk => if_neg (fun e : k = j => hk (e.symm ▸ hj)), ?_⟩, i, hi, if_neg hji.symm⟩
      simpa only [w, eq_comm] using (Finset.sum_ite_eq' s j (fun _ => (1 : ℝ))).trans (if_pos hj)
    have hall (k : ι) (hk : k ∈ s) : x.val k = m := by
      have hh := Finset.single_le_sum (f := fun j => x.val j - m)
        (fun j hj => sub_nonneg.mpr (hmin j hj)) hk
      rw [Finset.sum_sub_distrib, x.property.2.2] at hh
      simp only [Finset.sum_const, nsmul_eq_mul, ← show C = (s.card : ℝ) from rfl, htop, sub_self] at hh
      exact le_antisymm (sub_nonpos.mp hh) (hmin k hk)
    refine ⟨(t,⟨w,hw⟩), Subtype.ext ?_⟩
    funext k
    change (1 - C*m)*w k + (if k ∈ s then (t : ℝ)/C else 0) = x.val k
    by_cases hk : k ∈ s <;> simp [htop, hk, ht, hall, x.property.2.1]
  · have ht0 : 0 < 1-C*m := sub_pos.mpr (lt_of_le_of_ne hmc htop)
    let w (j : ι) := if j ∈ s then (x.val j-m)/(1-C*m) else 0
    have hw : w ∈ faceBoundary s := by
      refine ⟨⟨fun j hj => by simp only [w, if_pos hj]; exact div_nonneg (sub_nonneg.mpr (hmin j hj)) ht0.le,
        fun j hj => if_neg hj, ?_⟩, i, hi, ?_⟩
      · have he : (∑ j ∈ s, w j) = ∑ j ∈ s, (x.val j-m)/(1-C*m) :=
          Finset.sum_congr rfl fun j hj => if_pos hj
        rw [he, ← Finset.sum_div, Finset.sum_sub_distrib, x.property.2.2,
          Finset.sum_const, nsmul_eq_mul, div_self ht0.ne']
      · simp [w, hi, m]
    refine ⟨(t,⟨w,hw⟩), Subtype.ext ?_⟩
    funext j
    change (1-C*m)*w j + (if j ∈ s then (t : ℝ)/C else 0) = x.val j
    by_cases hj : j ∈ s
    · simp only [w, if_pos hj, ht]
      field_simp
      <;> ring
    · simp [w, hj, x.property.2.1 j hj]

private theorem fill_face {ι Y : Type*} [TopologicalSpace Y]
    (s : Finset ι) (hs : 1 < s.card) (f : C(faceBoundary s,Y)) (y : Y)
    (h : Nonempty (f.Homotopy (ContinuousMap.const _ y))) :
    ∃ g : C(face s,Y), ∀ x : faceBoundary s, g ⟨x.val,x.property.1⟩ = f x := by
  classical
  let hs' : s.Nonempty := Finset.card_pos.mp (by omega)
  haveI : CompactSpace (faceBoundary s) :=
    isCompact_iff_compactSpace.mp ((face_isCompact s).of_isClosed_subset (faceBoundary_isClosed s) fun x hx => hx.1)
  obtain ⟨h⟩ := h
  have hsur := faceCone_surjective s hs' hs
  let g (x : face s) := h (hsur x).choose
  have he (z : I × faceBoundary s) : g (faceCone s hs' z) = h z := by
    rcases faceCone_fiber s hs' _ _ (hsur (faceCone s hs' z)).choose_spec with he | ⟨h1,h2⟩
    · exact congrArg h he
    · change h (hsur (faceCone s hs' z)).choose = h z
      change h ((hsur (faceCone s hs' z)).choose.1, (hsur (faceCone s hs' z)).choose.2) =
        h (z.1,z.2)
      rw [h1,h2]
      rw [h.apply_one, h.apply_one]
      rfl
  have hgc : Continuous g := (IsQuotientMap.of_surjective_continuous hsur
    (faceCone_cont s hs')).continuous_iff.mpr (by convert h.continuous using 1; funext z; exact he z)
  refine ⟨⟨g,hgc⟩, fun x => ?_⟩
  have h0 : faceCone s hs' (0,x) = ⟨x.val,x.property.1⟩ := Subtype.ext (faceCone_zero s hs' x)
  change g ⟨x.val,x.property.1⟩ = f x
  simpa only [h0, h.apply_zero] using he (0,x)

private def faceSupport {ι : Type*} (x : ι → ℝ) : Finset ι := by
  classical
  exact if h : (Function.support x).Finite then h.toFinset else ∅

private theorem faceSupport_spec {ι : Type*} {s : Finset ι} {x : ι → ℝ}
    (hx : x ∈ face s) (i : ι) : i ∈ faceSupport x ↔ x i ≠ 0 := by
  classical
  have h : (Function.support x).Finite := s.finite_toSet.subset fun j hj =>
    not_imp_comm.mp (hx.2.1 j) hj
  simp only [faceSupport, dif_pos h, Set.Finite.mem_toFinset, Function.mem_support]

private theorem faceSupport_subset {ι : Type*} {s : Finset ι} {x : ι → ℝ}
    (hx : x ∈ face s) : faceSupport x ⊆ s :=
  fun i hi => by by_contra hh; exact (faceSupport_spec hx i).mp hi (hx.2.1 i hh)

private theorem mem_faceSupport {ι : Type*} {s : Finset ι} {x : ι → ℝ}
    (hx : x ∈ face s) : x ∈ face (faceSupport x) := by
  classical
  refine ⟨fun i hi => hx.1 i (faceSupport_subset hx hi), fun i hi => ?_, ?_⟩
  · by_contra hh
    exact hi ((faceSupport_spec hx i).mpr hh)
  · rw [Finset.sum_subset (faceSupport_subset hx) (fun i _ hi => by
      by_contra hh
      exact hi ((faceSupport_spec hx i).mpr hh))]
    exact hx.2.2

private theorem face_mono {ι : Type*} {s t : Finset ι} (hst : s ⊆ t) :
    face s ⊆ face t := by
  classical
  intro x hx
  refine ⟨fun i hi => ?_, fun i hi => hx.2.1 i (fun h => hi (hst h)), ?_⟩
  · by_cases h : i ∈ s
    · exact hx.1 i h
    · simp [hx.2.1 i h]
  · rw [← Finset.sum_subset hst (fun i _ hi => hx.2.1 i hi)]
    exact hx.2.2

private theorem faceBoundary_eq {ι : Type*} [DecidableEq ι] (s : Finset ι) :
    faceBoundary s = ⋃ i : s, face (s.erase i) := by
  ext x
  constructor
  · rintro ⟨hx, i, hi, hz⟩
    refine mem_iUnion.mpr ⟨⟨i,hi⟩, ?_⟩
    apply face_mono (t := s.erase i) _ (mem_faceSupport hx)
    intro j hj
    exact Finset.mem_erase.mpr ⟨fun he => (faceSupport_spec hx j).mp hj (he ▸ hz),
      faceSupport_subset hx hj⟩
  · intro hx
    obtain ⟨i, hi⟩ := mem_iUnion.mp hx
    exact ⟨face_mono (Finset.erase_subset _ _) hi, i, i.property,
      hi.2.1 i (Finset.notMem_erase _ _)⟩

private theorem boundary_card {ι : Type*} {s : Finset ι} {x : ι → ℝ}
    (hx : x ∈ faceBoundary s) : (faceSupport x).card < s.card := by
  obtain ⟨i, hi, hz⟩ := hx.2
  apply Finset.card_lt_card
  exact Finset.ssubset_iff_subset_ne.mpr ⟨faceSupport_subset hx.1,
    fun he => (faceSupport_spec hx.1 i).mp (he.symm ▸ hi) hz⟩

private theorem continuousOn_faceBoundary {ι Y : Type*} [TopologicalSpace Y] {s : Finset ι}
    {f : (ι → ℝ) → Y} (h : ∀ t ⊆ s, t.card < s.card → ContinuousOn f (face t)) :
    ContinuousOn f (faceBoundary s) := by
  classical
  rw [faceBoundary_eq]
  apply (locallyFinite_of_finite (fun i : s => face (s.erase i))).continuousOn_iUnion
    (fun _ => face_isClosed _)
  exact fun i => h _ (Finset.erase_subset _ _) (Finset.card_erase_lt_of_mem i.property)

/-- At stage n the function is continuous on each face with at most n vertices. -/
private structure FaceStage {ι Y : Type*} [TopologicalSpace Y]
    (Good Fixed : Finset ι → Prop) (seed : (ι → ℝ) → Y) (n : ℕ) where
  run : (ι → ℝ) → Y
  cont : ∀ ⦃s⦄, Good s → s.card ≤ n → ContinuousOn run (face s)
  agrees : ∀ ⦃s⦄, Good s → Fixed s → s.card ≤ n → ∀ x ∈ face s, run x = seed x

private def advanceFaceStage {ι Y : Type u} [TopologicalSpace Y]
    {Good Fixed : Finset ι → Prop} {seed : (ι → ℝ) → Y} {n : ℕ}
    (hd : ∀ ⦃s t⦄, s ⊆ t → Good t → Good s)
    (hf : ∀ ⦃s t⦄, s ⊆ t → Fixed t → Fixed s)
    (h₁ : ∀ s : Finset ι, s.card ≤ 1 → Fixed s)
    (hc : ∀ s, Good s → Fixed s → ContinuousOn seed (face s))
    (y : Y)
    (hn : ∀ {X : Type u} [TopologicalSpace X] [CompactSpace X] (f : C(X,Y)),
      Nonempty (f.Homotopy (ContinuousMap.const X y)))
    (p : FaceStage Good Fixed seed n) :
    {q : FaceStage Good Fixed seed (n+1) // ∀ x, (faceSupport x).card ≤ n → q.run x = p.run x} := by
  classical
  have cell (s : Finset ι) (hs : Good s ∧ s.card = n+1) :
      ∃ (g : C(face s,Y)), (∀ x : faceBoundary s, g ⟨x.val,x.property.1⟩ = p.run x) ∧
        (Fixed s → ∀ x : face s, g x = seed x) := by
    by_cases h : Fixed s
    · refine ⟨⟨_, continuousOn_iff_continuous_restrict.mp (hc s hs.1 h)⟩, ?_, fun _ _ => rfl⟩
      intro x
      have hsub := faceSupport_subset x.property.1
      have hcard := boundary_card x.property
      exact (p.agrees (hd hsub hs.1) (hf hsub h) (by omega : (faceSupport x.val).card ≤ n)
        x.val (mem_faceSupport x.property.1)).symm
    · have hb : 1 < s.card := lt_of_not_ge (fun hle => h (h₁ s hle))
      let f : C(faceBoundary s,Y) :=
        ⟨_, continuousOn_iff_continuous_restrict.mp
          (continuousOn_faceBoundary (fun t hst hlt => p.cont (hd hst hs.1) (by omega)))⟩
      haveI : CompactSpace (faceBoundary s) :=
        isCompact_iff_compactSpace.mp ((face_isCompact s).of_isClosed_subset
          (faceBoundary_isClosed s) fun _ hx => hx.1)
      obtain ⟨g,hg⟩ := fill_face s hb f y (hn f)
      exact ⟨g,hg, fun hh => (h hh).elim⟩
  let run (x : ι → ℝ) : Y :=
    if h : Good (faceSupport x) ∧ (faceSupport x).card = n+1 ∧ x ∈ face (faceSupport x)
    then (cell _ ⟨h.1,h.2.1⟩).choose ⟨x,h.2.2⟩ else p.run x
  have stable (x : ι → ℝ) (hx : (faceSupport x).card ≤ n) : run x = p.run x := by
    dsimp only [run]
    exact dif_neg (fun h => by have := h.2.1; omega)
  have onCell {s : Finset ι} (hs : Good s ∧ s.card = n+1) (x : face s) :
      run x = (cell s hs).choose x := by
    have hm := faceSupport_subset x.property
    by_cases h : faceSupport x.val = s
    · unfold run
      split
      · next he =>
        revert he
        rw [h]
        intro he
        rfl
      · next he =>
        exfalso
        exact he (by rw [h]; exact ⟨hs.1,hs.2,x.property⟩)
    · have hlt := Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨hm,h⟩)
      rw [stable _ (by omega)]
      obtain ⟨i,hi,hni⟩ := Finset.exists_of_ssubset (Finset.ssubset_iff_subset_ne.mpr ⟨hm,h⟩)
      have hz : x.val i = 0 := by
        by_contra hn
        exact hni ((faceSupport_spec x.property i).mpr hn)
      exact ((cell s hs).choose_spec.1 ⟨x.val,x.property,i,hi,hz⟩).symm
  refine ⟨⟨run, ?_, ?_⟩, stable⟩
  · intro s hs hle
    by_cases he : s.card = n+1
    · rw [continuousOn_iff_continuous_restrict]
      exact ((cell s ⟨hs,he⟩).choose.continuous).congr (fun x => (onCell ⟨hs,he⟩ x).symm)
    · refine (p.cont hs (by omega : s.card ≤ n)).congr (fun x hx => ?_)
      exact stable x ((Finset.card_le_card (faceSupport_subset hx)).trans (by omega))
  · intro s hs hfix hle x hx
    by_cases he : s.card = n+1
    · exact (onCell ⟨hs,he⟩ ⟨x,hx⟩).trans ((cell s ⟨hs,he⟩).choose_spec.2 hfix ⟨x,hx⟩)
    · rw [stable x ((Finset.card_le_card (faceSupport_subset hx)).trans (by omega))]
      exact p.agrees hs hfix (by omega) x hx

private theorem extend_faces {ι Y : Type u} [TopologicalSpace Y]
    (Good Fixed : Finset ι → Prop) (seed : (ι → ℝ) → Y)
    (hd : ∀ ⦃s t⦄, s ⊆ t → Good t → Good s)
    (hf : ∀ ⦃s t⦄, s ⊆ t → Fixed t → Fixed s)
    (h₁ : ∀ s : Finset ι, s.card ≤ 1 → Fixed s)
    (hc : ∀ s, Good s → Fixed s → ContinuousOn seed (face s))
    (y : Y)
    (hn : ∀ {X : Type u} [TopologicalSpace X] [CompactSpace X] (f : C(X,Y)),
      Nonempty (f.Homotopy (ContinuousMap.const X y))) :
    ∃ f : (ι → ℝ) → Y, (∀ s, Good s → ContinuousOn f (face s)) ∧
      ∀ s, Good s → Fixed s → Set.EqOn f seed (face s) := by
  let p : (n : ℕ) → FaceStage Good Fixed seed n
    := Nat.rec (⟨seed, fun {s} hg hle => hc s hg (h₁ s (hle.trans (Nat.zero_le 1))),
      fun {s} _ _ _ _ _ => rfl⟩)
      (fun _ q => (advanceFaceStage hd hf h₁ hc y hn q).val)
  have step (n : ℕ) (x : ι → ℝ) (hx : (faceSupport x).card ≤ n) :
      (p (n+1)).run x = (p n).run x :=
    (advanceFaceStage hd hf h₁ hc y hn (p n)).property x hx
  have stable (x : ι → ℝ) {n m : ℕ} (hn : (faceSupport x).card ≤ n) (hm : n ≤ m) :
      (p n).run x = (p m).run x := by
    induction m, hm using Nat.le_induction with
    | base => rfl
    | succ m hm ih => exact ih.trans (step m x (hn.trans hm)).symm
  let f (x : ι → ℝ) := (p (faceSupport x).card).run x
  have hEq (s : Finset ι) : Set.EqOn f (p s.card).run (face s) :=
    fun x hx => stable x le_rfl (Finset.card_le_card (faceSupport_subset hx))
  exact ⟨f, fun s hg => ((p s.card).cont hg le_rfl).congr (hEq s),
    fun s hg hf x hx => (hEq s hx).trans ((p s.card).agrees hg hf le_rfl x hx)⟩

section

variable {A : Type u} [NormedRing A] [NormedAlgebra ℝ A] [CompleteSpace A] [Nontrivial A]

private def nonunits (A : Type*) [Monoid A] : Set A := (Set.range (Units.val : Aˣ → A))ᶜ

private theorem nonunits_closed : IsClosed (nonunits A) :=
  Units.isOpenEmbedding_val.isOpen_range.isClosed_compl

private theorem clearance_pos (a : Aˣ) : 0 < Metric.infDist (a : A) (nonunits A) := by
  apply ((nonunits_closed (A := A)).notMem_iff_infDist_pos ⟨0, ?_⟩).mp
  · exact fun h => h ⟨a,rfl⟩
  · rintro ⟨u,hu⟩
    exact u.isUnit.ne_zero hu

private theorem clearance_unit (a : Aˣ) (b : A)
    (h : ‖b - (a : A)‖ < Metric.infDist (a : A) (nonunits A)) : IsUnit b := by
  by_contra hu
  have hb : b ∈ nonunits A := fun ⟨u,he⟩ => hu ⟨u,he⟩
  exact h.not_ge (by simpa [dist_comm, dist_eq_norm] using Metric.infDist_le_dist_of_mem (x := (a : A)) hb)

private def kuiperCover (a : Aˣ) : Set Aˣ :=
  (Units.val : Aˣ → A) ⁻¹' Metric.ball (a : A) (Metric.infDist (a : A) (nonunits A) / 4)

private theorem cover_close {a b : Aˣ} (hb : b ∈ kuiperCover a) :
    ‖(a : A) - (b : A)‖ ≤ Metric.infDist (b : A) (nonunits A) / 2 := by
  have h : dist (b : A) (a : A) < Metric.infDist (a : A) (nonunits A) / 4 := hb
  have hle := Metric.infDist_le_infDist_add_dist (x := (a : A)) (y := (b : A)) (s := nonunits A)
  rw [dist_comm (a : A) (b : A)] at hle
  rw [← dist_eq_norm, dist_comm (a : A) (b : A)]
  linarith [Metric.infDist_nonneg (x := (b : A)) (s := nonunits A)]

private theorem barycenter_close {ι : Type*} (s : Finset ι) {w : ι → ℝ}
    (hw : ∀ i ∈ s, 0 ≤ w i) (hsum : ∑ i ∈ s, w i = 1) (v : ι → A)
    (a : A) (r : ℝ) (hv : ∀ i ∈ s, ‖v i-a‖ ≤ r) :
    ‖(∑ i ∈ s, w i • v i) - a‖ ≤ r := by
  have he : (∑ i ∈ s, w i • v i) - a = ∑ i ∈ s, w i • (v i-a) := by
    rw [Finset.sum_congr rfl (g := fun i => w i • v i - w i • a) (fun i _ => smul_sub ..),
      Finset.sum_sub_distrib, ← Finset.sum_smul, hsum, one_smul]
  rw [he]
  calc
    _ ≤ ∑ i ∈ s, ‖w i • (v i-a)‖ := norm_sum_le _ _
    _ ≤ ∑ i ∈ s, w i * r := by
      apply Finset.sum_le_sum
      intro i hi
      rw [norm_smul, Real.norm_of_nonneg (hw i hi)]
      exact mul_le_mul_of_nonneg_left (hv i hi) (hw i hi)
    _ = r := by rw [← Finset.sum_mul, hsum, one_mul]

private def coneVertex : Option Aˣ → A
  | none => 1
  | some a => a

private def coneGood (s : Finset (Option Aˣ)) : Prop :=
  ∃ b : Aˣ, ∀ a : Aˣ, some a ∈ s → b ∈ kuiperCover a

private def coneFixed (s : Finset (Option Aˣ)) : Prop := none ∉ s ∨ s.card ≤ 1

private def faceAverage (x : Option Aˣ → ℝ) : A := ∑ᶠ i, x i • coneVertex i

private theorem faceAverage_eq {s : Finset (Option Aˣ)} {x : Option Aˣ → ℝ}
    (hx : x ∈ face s) : faceAverage x = ∑ i ∈ s, x i • coneVertex i := by
  apply finsum_eq_sum_of_support_subset
  intro i hi
  by_contra hn
  exact hi (by simp [hx.2.1 i hn])

private theorem faceAverage_unit {s : Finset (Option Aˣ)} (hs : coneGood s) (hf : coneFixed s)
    {x : Option Aˣ → ℝ} (hx : x ∈ face s) : IsUnit (faceAverage x) := by
  classical
  rw [faceAverage_eq hx]
  by_cases hnone : none ∈ s
  · have he : s = {none} := Finset.eq_singleton_iff_unique_mem.mpr
      ⟨hnone, fun i hi => by
        by_contra hne
        have hh : ({i, none} : Finset (Option Aˣ)) ⊆ s := by simpa [Finset.insert_subset, hi, hnone]
        have h := Finset.card_le_card hh
        simp [hne] at h
        have := hf.resolve_left (not_not_intro hnone)
        omega⟩
    subst s
    have h : x none = 1 := by simpa using hx.2.2
    simp [h, coneVertex, isUnit_one]
  · obtain ⟨b,hb⟩ := hs
    apply clearance_unit b
    have he : ∀ i ∈ s, ‖coneVertex i - (b : A)‖ ≤ Metric.infDist (b : A) (nonunits A)/2 := by
      intro i hi
      cases i with
      | none => exact (hnone hi).elim
      | some a => exact cover_close (hb a hi)
    exact (barycenter_close s hx.1 hx.2.2 _ _ _ he).trans_lt (by linarith [clearance_pos b])

private def coneSeed (x : Option Aˣ → ℝ) : Aˣ := by
  classical
  exact if h : IsUnit (faceAverage x) then h.unit else 1

private theorem coneSeed_val {x : Option Aˣ → ℝ} (h : IsUnit (faceAverage x)) :
    (coneSeed x : A) = faceAverage x := by
  simp [coneSeed, h, IsUnit.unit_spec]

private theorem coneSeed_cont (s : Finset (Option Aˣ)) (hs : coneGood s) (hf : coneFixed s) :
    ContinuousOn (coneSeed (A := A)) (face s) := by
  rw [continuousOn_iff_continuous_restrict]
  apply Units.isOpenEmbedding_val.isEmbedding.continuous_iff.mpr
  have h : Continuous (fun x : face s => ∑ i ∈ s, x.val i • (coneVertex (A := A) i)) :=
    continuous_finsetSum _ fun i _ => ((continuous_apply i).comp continuous_subtype_val).smul continuous_const
  exact h.congr (fun x => ((coneSeed_val (faceAverage_unit hs hf x.property)).trans (faceAverage_eq x.property)).symm)

private def coneCoordinates (ρ : PartitionOfUnity Aˣ Aˣ univ)
    (z : I × Aˣ) : Option Aˣ → ℝ
  | none => z.1
  | some i => (1-(z.1 : ℝ)) * ρ i z.2

private theorem coneCoordinates_cont (ρ : PartitionOfUnity Aˣ Aˣ univ) :
    Continuous (coneCoordinates ρ) := by
  apply continuous_pi
  intro i
  have ht : Continuous (fun z : I × Aˣ => (z.1 : ℝ)) := continuous_subtype_val.comp continuous_fst
  cases i with
  | none => exact ht
  | some i => exact (continuous_const.sub ht).mul ((ρ i).continuous.comp continuous_snd)

private theorem coordinate_face (ρ : PartitionOfUnity Aˣ Aˣ univ) (t : I) (x : Aˣ)
    (s : Finset Aˣ) (hs : Function.support (ρ · x) ⊆ s) :
    coneCoordinates ρ (t,x) ∈ face s.insertNone := by
  classical
  have hsum : ∑ i ∈ s, ρ i x = 1 := by
    rw [← finsum_eq_sum_of_support_subset (ρ · x) hs]
    exact ρ.sum_eq_one (mem_univ x)
  refine ⟨?_, ?_, ?_⟩
  · intro i _
    cases i with
    | none => exact t.property.1
    | some i => exact mul_nonneg (sub_nonneg.mpr t.property.2) (ρ.nonneg i x)
  · intro i hi
    cases i with
    | none => exact (hi Finset.none_mem_insertNone).elim
    | some i =>
      have hn : i ∉ s := fun hh => hi (Finset.some_mem_insertNone.mpr hh)
      have hz : ρ i x = 0 := Function.notMem_support.mp (fun hh => hn (hs hh))
      simp [coneCoordinates, hz]
  · rw [Finset.sum_insertNone]
    simp only [coneCoordinates, ← Finset.mul_sum, hsum, mul_one]
    ring

private theorem coordinate_local_face (ρ : PartitionOfUnity Aˣ Aˣ univ)
    (hρ : ρ.IsSubordinate kuiperCover) (z : I × Aˣ) :
    ∃ s, coneGood s ∧ ∀ᶠ w in 𝓝 z, coneCoordinates ρ w ∈ face s := by
  classical
  obtain ⟨s,n,hn,hsub,hsupp⟩ := ρ.exists_finset_nhds_support_subset hρ
    (fun _ => Metric.isOpen_ball.preimage Units.continuous_val) z.2
  let s' := s.insertNone
  refine ⟨s', ⟨z.2, ?_⟩, ?_⟩
  · intro a ha
    have hmem : a ∈ s := by simpa [s'] using ha
    exact Set.mem_iInter₂.mp (hsub (mem_of_mem_nhds hn)) a hmem
  · have he : ∀ᶠ w in 𝓝 z, w.2 ∈ n := continuous_snd.continuousAt.preimage_mem_nhds hn
    exact he.mono fun w hw => coordinate_face ρ w.1 w.2 s (hsupp w.2 hw)

private theorem coordinate_base (ρ : PartitionOfUnity Aˣ Aˣ univ) (hρ : ρ.IsSubordinate kuiperCover)
    (x : Aˣ) : ∃ s, coneGood s ∧ coneFixed s ∧ coneCoordinates ρ (0,x) ∈ face s := by
  classical
  obtain ⟨s, hgood, he⟩ := coordinate_local_face ρ hρ ((0 : I),x)
  let w := coneCoordinates ρ (0,x)
  have hw := he.self_of_nhds
  exact ⟨faceSupport w, ⟨hgood.choose, fun a ha =>
      hgood.choose_spec a (faceSupport_subset hw ha)⟩,
    Or.inl (fun hh => (faceSupport_spec hw none).mp hh rfl), mem_faceSupport hw⟩

private theorem coordinate_apex (ρ : PartitionOfUnity Aˣ Aˣ univ) (x : Aˣ) :
    coneCoordinates ρ (1,x) ∈ face {none} := by
  classical
  refine ⟨?_, ?_, ?_⟩
  · intro i hi
    have : i = none := Finset.mem_singleton.mp hi
    subst i
    exact zero_le_one
  · intro i hi
    cases i with
    | none => exact (hi (Finset.mem_singleton_self _)).elim
    | some _ => simp [coneCoordinates]
  · simp [coneCoordinates]

private theorem approximate_close (ρ : PartitionOfUnity Aˣ Aˣ univ)
    (hρ : ρ.IsSubordinate kuiperCover) (x : Aˣ) :
    ‖faceAverage (coneCoordinates ρ (0,x)) - (x : A)‖ ≤
      Metric.infDist (x : A) (nonunits A)/2 := by
  classical
  obtain ⟨s,he⟩ := ρ.exists_finset_nhds x
  have hs := he.self_of_nhds
  let s' := s.filter (fun i => ρ i x ≠ 0)
  have hs' : Function.support (ρ · x) ⊆ s' := fun i hi => Finset.mem_filter.mpr ⟨hs.2 hi,hi⟩
  have h : ∑ i ∈ s', ρ i x = 1 := by
    rw [← finsum_eq_sum_of_support_subset (ρ · x) hs']
    exact ρ.sum_eq_one (mem_univ x)
  rw [faceAverage_eq (coordinate_face ρ 0 x s' hs'), Finset.sum_insertNone]
  have hzero : ((0 : I) : ℝ) = 0 := rfl
  simp only [coneCoordinates, hzero, zero_smul,
    zero_add, sub_zero, one_mul, coneVertex]
  refine barycenter_close s' (fun i _ => ρ.nonneg i x) h _ _ _ fun i hi => ?_
  exact cover_close (hρ i (subset_tsupport _ (Finset.mem_filter.mp hi).2))

/-- The partition coordinates are locally contained in a finite face of the cone. -/
private theorem units_contract
    (hn : ∀ {X : Type u} [TopologicalSpace X] [CompactSpace X] (f : C(X,Aˣ)),
      Nonempty (f.Homotopy (ContinuousMap.const X 1))) :
    Nonempty ((ContinuousMap.id Aˣ).Homotopy (ContinuousMap.const Aˣ 1)) := by
  classical
  haveI : TopologicalSpace.MetrizableSpace Aˣ := Units.isOpenEmbedding_val.isEmbedding.metrizableSpace
  letI : MetricSpace Aˣ := TopologicalSpace.metrizableSpaceMetric Aˣ
  obtain ⟨ρ,hρ⟩ := PartitionOfUnity.exists_isSubordinate isClosed_univ (kuiperCover (A := A))
    (fun _ => Metric.isOpen_ball.preimage Units.continuous_val)
    (fun x _ => mem_iUnion.mpr ⟨x, Metric.mem_ball_self (by linarith [clearance_pos x])⟩)
  obtain ⟨f,hf,hEq⟩ := extend_faces coneGood coneFixed coneSeed
    (fun {s t} hst ⟨b,hb⟩ => ⟨b,fun i hi => hb i (hst hi)⟩)
    (fun {s t} hst ht => ht.elim (fun h => Or.inl (fun hh => h (hst hh)))
      (fun h => Or.inr ((Finset.card_le_card hst).trans h)))
    (fun _ h => Or.inr h) coneSeed_cont 1 hn
  let v (z : I × Aˣ) := f (coneCoordinates ρ z)
  have hv : Continuous v := by
    apply continuous_iff_continuousAt.mpr
    intro z
    obtain ⟨s,hs,he⟩ := coordinate_local_face ρ hρ z
    have hg : Filter.Tendsto (coneCoordinates ρ) (𝓝 z) (𝓝[face s] coneCoordinates ρ z) :=
      tendsto_nhdsWithin_iff.mpr ⟨(coneCoordinates_cont ρ).continuousAt, he⟩
    exact Filter.Tendsto.comp (hf s hs _ he.self_of_nhds) hg
  let g : C(Aˣ,Aˣ) := ⟨fun x => v (0,x), hv.comp (continuous_const.prodMk continuous_id)⟩
  have v_one (x : Aˣ) : v (1,x) = 1 := by
    have hs : coneGood ({none} : Finset (Option Aˣ)) := ⟨x, by simp⟩
    change f (coneCoordinates ρ (1,x)) = 1
    rw [hEq _ hs (Or.inr (by simp)) (coordinate_apex ρ x)]
    apply Units.ext
    rw [coneSeed_val (faceAverage_unit hs (Or.inr (by simp)) (coordinate_apex ρ x)),
      faceAverage_eq (coordinate_apex ρ x)]
    simp [coneCoordinates, coneVertex]
  have g_val (x : Aˣ) : (g x : A) = faceAverage (coneCoordinates ρ (0,x)) := by
    obtain ⟨s,hs,ht,hx⟩ := coordinate_base ρ hρ x
    change (f (coneCoordinates ρ (0,x)) : A) = _
    rw [hEq s hs ht hx, coneSeed_val (faceAverage_unit hs ht hx)]
  let line (z : I × Aˣ) : A := (z.2 : A) + (z.1 : ℝ) • ((g z.2 : A)-(z.2 : A))
  have hline : Continuous line := by
    have ht : Continuous (fun z : I × Aˣ => (z.1 : ℝ)) := continuous_subtype_val.comp continuous_fst
    have hx : Continuous (fun z : I × Aˣ => (z.2 : A)) := Units.continuous_val.comp continuous_snd
    have hg : Continuous (fun z : I × Aˣ => (g z.2 : A)) :=
      Units.continuous_val.comp (g.continuous.comp continuous_snd)
    exact hx.add (ht.smul (hg.sub hx))
  have hunit (z : I × Aˣ) : IsUnit (line z) := by
    apply clearance_unit z.2
    change ‖(z.2 : A) + (z.1 : ℝ) • ((g z.2 : A)-(z.2 : A)) - (z.2 : A)‖ < _
    rw [add_sub_cancel_left, norm_smul, Real.norm_of_nonneg z.1.property.1, g_val]
    have h := approximate_close ρ hρ z.2
    exact ((mul_le_of_le_one_left (norm_nonneg _) z.1.property.2).trans h).trans_lt
      (by linarith [clearance_pos z.2])
  let path := asUnits line hline hunit
  have first : (ContinuousMap.id Aˣ).Homotopy g := by
    refine ⟨path, ?_, ?_⟩
    · intro x
      apply Units.ext
      change (path (0,x) : A) = x
      simp [path, asUnits_apply, line]
    · intro x
      apply Units.ext
      change (path (1,x) : A) = g x
      rw [asUnits_apply]
      change (x : A) + (1 : ℝ) • ((g x : A)-(x : A)) = g x
      rw [one_smul]
      abel
  exact ⟨first.trans ⟨⟨v,hv⟩, fun _ => rfl, v_one⟩⟩

end

end

private def unitPolarFactor (a : Operator H) : Operator H := (a * star a) ^ (-(1 / 2) : ℝ)

private theorem unitPolarFactor_strict (a : Operator H) (ha : IsUnit a) :
    IsStrictlyPositive (a * star a) :=
  (ha.mul (isUnit_star.mpr ha)).isStrictlyPositive (mul_star_self_nonneg a)

private def polarOfUnit (a : Operator H) (ha : IsUnit a) : UnitaryOperator H :=
  ⟨unitPolarFactor a * a, by
    have hs := unitPolarFactor_strict a ha
    have hsf : 0 ≤ unitPolarFactor a := CFC.rpow_nonneg
    have hu : IsUnit (unitPolarFactor a) := (IsStrictlyPositive.rpow (a * star a) (-(1 / 2) : ℝ) hs).isUnit
    apply (hu.mul ha).mem_unitary_of_mul_star_self
    rw [star_mul, (IsSelfAdjoint.of_nonneg hsf).star_eq, mul_assoc,
      ← mul_assoc a (star a), ← mul_assoc (unitPolarFactor a)]
    exact CFC.conjugate_rpow_neg_one_half _ hs⟩

set_option maxHeartbeats 700000 in
private theorem polarOfUnit_cont :
    Continuous (fun a : (Operator H)ˣ => polarOfUnit (a : Operator H) a.isUnit) := by
  have hv : Continuous (fun a : (Operator H)ˣ => (a : Operator H)) := Units.continuous_val
  have hs (a : (Operator H)ˣ) : IsStrictlyPositive ((a : Operator H) * star (a : Operator H)) :=
    unitPolarFactor_strict _ a.isUnit
  have hc : Continuous (fun a : (Operator H)ˣ => unitPolarFactor a) :=
    (CFC.continuousOn_rpow (A := Operator H) (-(1 / 2) : ℝ)).comp_continuous
      (hv.mul hv.star) hs
  exact (hc.mul hv).subtype_mk _

private theorem polarOfUnit_unitary (u : UnitaryOperator H) :
    polarOfUnit (u : Operator H) Unitary.isUnit_coe = u := by
  apply Subtype.ext
  change unitPolarFactor (u : Operator H) * (u : Operator H) = _
  simp [unitPolarFactor, Unitary.mul_star_self_of_mem u.property]

private theorem unitaryToUnits_cont :
    Continuous (fun u : UnitaryOperator H => Unitary.toUnits u) := by
  apply Units.isOpenEmbedding_val.isEmbedding.continuous_iff.mpr
  exact continuous_subtype_val

private theorem unitary_contraction_of_units
    (c : (ContinuousMap.id ((Operator H)ˣ)).Homotopy
      (ContinuousMap.const ((Operator H)ˣ) 1)) :
    Nonempty ((ContinuousMap.id (UnitaryOperator H)).Homotopy
      (ContinuousMap.const (UnitaryOperator H) 1)) := by
  let g : C(I × UnitaryOperator H, (Operator H)ˣ) :=
    ⟨fun x => c (x.1, Unitary.toUnits x.2),
      c.continuous.comp (continuous_fst.prodMk (unitaryToUnits_cont.comp continuous_snd))⟩
  refine ⟨⟨⟨fun x => polarOfUnit (g x : Operator H) (g x).isUnit,
    polarOfUnit_cont.comp g.continuous⟩, ?_, ?_⟩⟩
  · intro u
    have hu : g (0, u) = Unitary.toUnits u := c.apply_zero _
    change polarOfUnit (g (0, u) : Operator H) (g (0, u)).isUnit = u
    rw [hu]
    exact polarOfUnit_unitary u
  · intro u
    have hu : g (1, u) = 1 := c.apply_one _
    change polarOfUnit (g (1, u) : Operator H) (g (1, u)).isUnit = 1
    rw [hu]
    exact polarOfUnit_unitary (1 : UnitaryOperator H)

private theorem kuiper [TopologicalSpace.SeparableSpace H] (h : ¬ FiniteDimensional ℂ H) :
    Nonempty ((ContinuousMap.id (UnitaryOperator H)).Homotopy
      (ContinuousMap.const (UnitaryOperator H) (1 : UnitaryOperator H))) := by
  haveI : Nontrivial H := by
    by_contra hn
    letI : Subsingleton H := not_nontrivial_iff_subsingleton.mp hn
    exact h inferInstance
  obtain ⟨c⟩ := units_contract (compact_family_null h)
  exact unitary_contraction_of_units c

end

private def cut (n k : ℕ) : Finset (Fin n) := univ.filter fun i => i.val < k

private def cumulative {n : ℕ} (x : Fin n → ℝ) (k : ℕ) : ℝ := ∑ i ∈ cut n k, x i

private theorem prefix_zero {n : ℕ} (x : Fin n → ℝ) : cumulative x 0 = 0 := by
  simp [cumulative, cut]

private theorem prefix_step {n : ℕ} (x : Fin n → ℝ) (i : Fin n) :
    cumulative x (i.val + 1) = cumulative x i.val + x i := by
  have he : cut n (i.val + 1) = insert i (cut n i.val) := by
    ext j
    simp only [cut, mem_filter, mem_univ, true_and, mem_insert, Fin.ext_iff]
    omega
  rw [cumulative, he, sum_insert]
  · exact add_comm _ _
  · simp [cut]

private theorem prefix_trim_fun {n : ℕ} (F : ℕ → ℝ) {k : ℕ} (hk : k ≤ n) :
    cumulative (fun i : Fin n => F (i.val + 1) - F i.val) k = F k - F 0 := by
  induction k with
  | zero => rw [prefix_zero, sub_self]
  | succ k ih =>
    have hkn : k < n := by omega
    rw [prefix_step _ (⟨k, hkn⟩ : Fin n), ih (by omega)]
    ring

private def trim {n : ℕ} (δ : ℝ) (x : Fin n → ℝ) (i : Fin n) : ℝ :=
  min δ (cumulative x (i.val + 1)) - min δ (cumulative x i.val)

private theorem trim_prefix {n : ℕ} (x : Fin n → ℝ) {δ : ℝ} (hδ : 0 ≤ δ)
    {k : ℕ} (hk : k ≤ n) :
    cumulative (trim δ x) k = min δ (cumulative x k) := by
  unfold trim
  rw [prefix_trim_fun (fun j => min δ (cumulative x j)) hk, prefix_zero, min_eq_right hδ, sub_zero]

private theorem exists_cut {n : ℕ} (p : Fin n → Prop) [DecidablePred p]
    (hp : ∀ i j, i ≤ j → p j → p i) :
    ∃ k ≤ n, univ.filter p = cut n k := by
  by_cases h : (univ.filter fun i => ¬ p i).Nonempty
  · let i := (univ.filter fun i => ¬ p i).min' h
    have hi : ¬ p i := (mem_filter.mp (min'_mem _ h)).2
    refine ⟨i.val, i.isLt.le, ?_⟩
    ext j
    simp only [cut, mem_filter, mem_univ, true_and]
    constructor
    · intro hj
      exact lt_of_not_ge (fun hij => hi (hp i j hij hj))
    · intro hj
      by_contra hnj
      have hmin : i ≤ j := min'_le (univ.filter fun i => ¬ p i) j (mem_filter.mpr ⟨mem_univ _, hnj⟩)
      exact (not_le_of_gt hj) hmin
  · refine ⟨n, le_rfl, ?_⟩
    ext j
    simp only [cut, mem_filter, mem_univ, true_and, j.isLt, iff_true]
    by_contra hj
    exact h ⟨j, mem_filter.mpr ⟨mem_univ _, hj⟩⟩

private theorem prefix_push {m n : ℕ} (a : Fin m → Fin n) (x : Fin m → ℝ) (k : ℕ) :
    cumulative (FunOnFinite.linearMap ℝ ℝ a x) k =
      ∑ i ∈ univ.filter (fun i => (a i).val < k), x i := by
  unfold cumulative
  simp only [FunOnFinite.linearMap_apply_apply]
  simpa [cut] using sum_fiberwise_eq_sum_filter univ (cut n k) a x

private theorem trim_push {m n : ℕ} (a : Fin m →o Fin n) (x : Fin m → ℝ)
    {δ : ℝ} (hδ : 0 ≤ δ) :
    trim δ (FunOnFinite.linearMap ℝ ℝ a x) =
      FunOnFinite.linearMap ℝ ℝ a (trim δ x) := by
  set y := FunOnFinite.linearMap ℝ ℝ a x
  set z := FunOnFinite.linearMap ℝ ℝ a (trim δ x)
  have hp (k : ℕ) (hk : k ≤ n) : cumulative (trim δ y) k = cumulative z k := by
    obtain ⟨l, hl, he⟩ := exists_cut (fun i : Fin m => (a i).val < k)
      (fun i j hij hj => lt_of_le_of_lt (a.monotone hij) hj)
    rw [trim_prefix _ hδ hk, show cumulative y k = _ from prefix_push a x k,
      show cumulative z k = _ from prefix_push a (trim δ x) k, he]
    exact (trim_prefix x hδ hl).symm
  funext i
  have h₁ := hp i.val i.isLt.le
  have h₂ := hp (i.val + 1) i.isLt
  rw [prefix_step _ i, prefix_step _ i] at h₂
  linarith

private theorem prefix_mono {n : ℕ} {x : Fin n → ℝ} (hx : ∀ i, 0 ≤ x i) :
    Monotone (cumulative x) := by
  intro a b hab
  apply sum_le_sum_of_subset_of_nonneg
  · intro i hi
    simp only [cut, mem_filter, mem_univ, true_and] at hi ⊢
    exact lt_of_lt_of_le hi hab
  · intro i _ _
    exact hx i

private theorem trim_single {n : ℕ} (t : stdSimplex ℝ (Fin n)) :
    ∃ i : Fin n, 0 < t i ∧ ∀ δ : ℝ, 0 ≤ δ → δ ≤ t i → trim δ t = Pi.single i δ := by
  let s := univ.filter (fun i : Fin n => 0 < t i)
  have hs : s.Nonempty := by
    by_contra h
    have hz (i : Fin n) : t i = 0 := by
      have hn : ¬ 0 < t i := fun hi => h ⟨i, mem_filter.mpr ⟨mem_univ _, hi⟩⟩
      exact le_antisymm (le_of_not_gt hn) ((stdSimplex.zero_le t) i)
    simpa [hz] using (stdSimplex.sum_eq_one t)
  let i := s.min' hs
  refine ⟨i, (mem_filter.mp (min'_mem _ hs)).2, ?_⟩
  have hz : cumulative t i.val = 0 := by
    apply sum_eq_zero
    intro j hj
    have hji : j < i := (mem_filter.mp hj).2
    have hn : ¬ 0 < t j := fun h => (not_le_of_gt hji)
      (min'_le s j (mem_filter.mpr ⟨mem_univ _, h⟩))
    exact le_antisymm (le_of_not_gt hn) ((stdSimplex.zero_le t) j)
  have hm := prefix_mono (stdSimplex.zero_le t)
  have hi : cumulative t (i.val + 1) = t i := by rw [prefix_step _ i, hz, zero_add]
  have hn (k : ℕ) : 0 ≤ cumulative t k := by
    simpa only [prefix_zero] using hm (Nat.zero_le k)
  intro δ hδ hd
  funext j
  rcases lt_trichotomy j i with h | rfl | h
  · have h₀ : cumulative t j.val = 0 :=
      le_antisymm ((hm h.le).trans_eq hz) (hn _)
    have h₁ : cumulative t (j.val + 1) = 0 :=
      le_antisymm ((hm h).trans_eq hz) (hn _)
    simp [trim, h₀, h₁, Pi.single_eq_of_ne h.ne]
  · simp [trim, hz, hi, min_eq_left hd, min_eq_right hδ]
  · have h₀ : δ ≤ cumulative t j.val := hd.trans (hi.symm.trans_le (hm h))
    have h₁ : δ ≤ cumulative t (j.val + 1) := h₀.trans (hm (Nat.le_succ _))
    simp [trim, min_eq_left h₀, min_eq_left h₁, Pi.single_eq_of_ne h.ne.symm]

private theorem trim_first {n : ℕ} (t : stdSimplex ℝ (Fin n)) :
    ∃ (i : Fin n) (k : ℕ), trim (1 / (k + 1 : ℝ)) t = Pi.single i (1 / (k + 1 : ℝ)) := by
  obtain ⟨i, hi, htrim⟩ := trim_single t
  obtain ⟨k, hk⟩ := exists_nat_one_div_lt hi
  exact ⟨i, k, htrim _ (by positivity) hk.le⟩



private def average {n : ℕ} (g : Fin n → UnitaryOperator H)
    (t : stdSimplex ℝ (Fin n)) (k : ℕ) : Operator H :=
  ∑ i, ((k + 1 : ℝ) * trim (1 / (k + 1 : ℝ)) t i) • (g i : Operator H)

private theorem cumulative_cont {n : ℕ} (k : ℕ) :
    Continuous (fun t : stdSimplex ℝ (Fin n) => cumulative t k) := by
  unfold cumulative
  exact continuous_finset_sum _ fun i _ => (continuous_apply i).comp continuous_subtype_val

private theorem average_cont {n : ℕ} (k : ℕ) :
    Continuous (fun x : (Fin n → UnitaryOperator H) × stdSimplex ℝ (Fin n) =>
      average x.1 x.2 k) := by
  unfold average
  apply continuous_finset_sum
  intro i _
  have h₁ := (cumulative_cont (n := n) (i.val + 1)).comp
    (show Continuous (fun x : (Fin n → UnitaryOperator H) × stdSimplex ℝ (Fin n) => x.2) from
      continuous_snd)
  have h₂ := (cumulative_cont (n := n) i.val).comp
    (show Continuous (fun x : (Fin n → UnitaryOperator H) × stdSimplex ℝ (Fin n) => x.2) from
      continuous_snd)
  have ht : Continuous (fun x : (Fin n → UnitaryOperator H) × stdSimplex ℝ (Fin n) =>
      trim (1 / (k + 1 : ℝ)) x.2 i) :=
    (continuous_const.min h₁).sub (continuous_const.min h₂)
  exact (continuous_const.mul ht).smul
    (continuous_subtype_val.comp ((continuous_apply i).comp continuous_fst))

private theorem average_mul {n : ℕ} (g : Fin n → UnitaryOperator H)
    (t : stdSimplex ℝ (Fin n)) (k : ℕ) (v : UnitaryOperator H) :
    average (fun i => g i * v) t k = average g t k * (v : Operator H) := by
  simp only [average, Submonoid.coe_mul, Finset.sum_mul, smul_mul_assoc]

private theorem average_push {m n : ℕ} (a : Fin m →o Fin n)
    (g : Fin n → UnitaryOperator H) (t : stdSimplex ℝ (Fin m)) (k : ℕ) :
    average g (stdSimplex.map a t) k = average (g ∘ a) t k := by
  let z := trim (1 / (k + 1 : ℝ)) (t : Fin m → ℝ)
  have ht : trim (1 / (k + 1 : ℝ)) (stdSimplex.map a t : Fin n → ℝ) =
      FunOnFinite.linearMap ℝ ℝ a z :=
    trim_push a t (by positivity)
  unfold average
  rw [ht]
  simp only [FunOnFinite.linearMap_apply_apply, mul_sum, sum_smul]
  change _ = ∑ i, ((k + 1 : ℝ) * z i) • (g (a i) : Operator H)
  rw [← Finset.sum_fiberwise univ (a : Fin m → Fin n)
    (fun i => ((k + 1 : ℝ) * z i) • (g (a i) : Operator H))]
  apply sum_congr rfl
  intro j _
  apply sum_congr rfl
  intro i hi
  rw [(mem_filter.mp hi).2]

private theorem average_single {n : ℕ} (g : Fin n → UnitaryOperator H)
    (t : stdSimplex ℝ (Fin n)) (k : ℕ) (i : Fin n)
    (ht : trim (1 / (k + 1 : ℝ)) t = Pi.single i (1 / (k + 1 : ℝ))) :
    average g t k = g i := by
  unfold average
  rw [ht, Finset.sum_eq_single i]
  · simp only [Pi.single_eq_same, one_div]
    rw [mul_inv_cancel₀ (by positivity), one_smul]
  · intro j _ hji
    simp [Pi.single_eq_of_ne hji]
  · simp

private theorem average_has_unitary {n : ℕ} (g : Fin n → UnitaryOperator H)
    (t : stdSimplex ℝ (Fin n)) :
    ∃ (k : ℕ) (i : Fin n), average g t k = g i := by
  obtain ⟨i, k, hi⟩ := trim_first t
  exact ⟨k, i, average_single g t k i hi⟩

private theorem average_fin_one (g : Fin 1 → UnitaryOperator H)
    (t : stdSimplex ℝ (Fin 1)) : average g t 0 = g 0 := by
  obtain ⟨i, _, hi⟩ := trim_single t
  have h0 : i = 0 := Fin.eq_zero i
  subst i
  have h1 : t 0 = 1 := by simpa using stdSimplex.sum_eq_one t
  exact average_single g t 0 0 (hi _ (by positivity) (by simp [h1]))

private def defect (a : Operator H) : ℝ :=
  max ‖a * star a - 1‖ ‖star a * a - 1‖

private theorem defect_cont : Continuous (defect (H := H)) := by
  unfold defect
  fun_prop

private theorem defect_unitary (u : UnitaryOperator H) : defect (u : Operator H) = 0 := by
  simp [defect, Unitary.coe_mul_star_self, Unitary.coe_star_mul_self]

private theorem mul_star_mul_unitary (a : Operator H) (u : UnitaryOperator H) :
    (a * (u : Operator H)) * star (a * (u : Operator H)) = a * star a := by
  rw [star_mul, mul_assoc, ← mul_assoc (u : Operator H), Unitary.mul_star_self_of_mem u.property, one_mul]

private theorem defect_mul (a : Operator H) (u : UnitaryOperator H) :
    defect (a * (u : Operator H)) = defect a := by
  unfold defect
  rw [mul_star_mul_unitary, star_mul]
  have he : (star (u : Operator H) * star a) * (a * (u : Operator H)) - 1 =
      star (u : Operator H) * (star a * a - 1) * (u : Operator H) := by
    rw [mul_sub, sub_mul, mul_one, Unitary.coe_star_mul_self]
    simp only [mul_assoc]
  rw [he]
  change max _ ‖(star u : Operator H) * (star a * a - 1) * (u : Operator H)‖ = _
  rw [CStarRing.norm_mul_coe_unitary]
  exact congrArg (max _) (CStarRing.norm_coe_unitary_mul (star u) _)

private theorem defect_units {a : Operator H} (ha : defect a < 1) :
    IsUnit (a * star a) ∧ IsUnit a := by
  have hl := (le_max_left _ _).trans_lt ha
  have hr := (le_max_right _ _).trans_lt ha
  have hL : IsUnit (a * star a) := by
    simpa only [sub_sub_cancel] using
      (isUnit_one_sub_of_norm_lt_one (x := 1 - a * star a) (by rwa [norm_sub_rev] : ‖1 - a * star a‖ < 1))
  have hR : IsUnit (star a * a) := by
    simpa only [sub_sub_cancel] using
      (isUnit_one_sub_of_norm_lt_one (x := 1 - star a * a) (by rwa [norm_sub_rev] : ‖1 - star a * a‖ < 1))
  refine ⟨hL, ?_⟩
  obtain ⟨l, hl⟩ := hL
  obtain ⟨r, hr⟩ := hR
  let x : Operator H := star a * (l⁻¹ : (Operator H)ˣ)
  let y : Operator H := ↑r⁻¹ * star a
  have hx : a * x = 1 := by simp [x, ← mul_assoc, ← hl]
  have hy : y * a = 1 := by simp [y, mul_assoc, ← hr]
  have he : y = x := by
    rw [← mul_one y, ← hx, ← mul_assoc, hy, one_mul]
  exact ⟨⟨a, x, hx, he ▸ hy⟩, rfl⟩

private def polarFactor (a : Operator H) : Operator H := (a * star a) ^ (-(1 / 2) : ℝ)

private def polar (a : Operator H) (ha : defect a < 1) : UnitaryOperator H :=
  ⟨polarFactor a * a, by
    have hs := (defect_units ha).1.isStrictlyPositive (mul_star_self_nonneg a)
    have hsf : 0 ≤ polarFactor a := CFC.rpow_nonneg
    have hu : IsUnit (polarFactor a) := (IsStrictlyPositive.rpow (a * star a) (-(1 / 2) : ℝ) hs).isUnit
    apply (hu.mul (defect_units ha).2).mem_unitary_of_mul_star_self
    rw [star_mul, (IsSelfAdjoint.of_nonneg hsf).star_eq, mul_assoc,
      ← mul_assoc a (star a), ← mul_assoc (polarFactor a)]
    exact CFC.conjugate_rpow_neg_one_half _ hs⟩

set_option maxHeartbeats 800000 in
private theorem polar_cont :
    Continuous (fun a : {a : Operator H // defect a < 1} => polar a.val a.property) := by
  have hs : ∀ a : {a : Operator H // defect a < 1},
      IsStrictlyPositive ((a : Operator H) * star (a : Operator H)) :=
    fun a => (defect_units a.property).1.isStrictlyPositive (mul_star_self_nonneg _)
  have hc : Continuous (fun a : {a : Operator H // defect a < 1} => polarFactor a) :=
    (CFC.continuousOn_rpow (A := Operator H) (-(1 / 2) : ℝ)).comp_continuous
      (continuous_subtype_val.mul continuous_subtype_val.star) hs
  have hp : Continuous (fun a : {a : Operator H // defect a < 1} =>
      polarFactor a.val * a.val) := hc.mul continuous_subtype_val
  exact hp.subtype_mk _

private theorem polar_mul (a : Operator H) (u : UnitaryOperator H)
    (ha : defect a < 1) (hau : defect (a * (u : Operator H)) < 1) :
    polar (a * (u : Operator H)) hau = polar a ha * u := by
  apply Subtype.ext
  change polarFactor (a * (u : Operator H)) * (a * (u : Operator H)) =
    polarFactor a * a * (u : Operator H)
  unfold polarFactor
  rw [mul_star_mul_unitary, mul_assoc]

private theorem polar_unitary (u : UnitaryOperator H) (h : defect (u : Operator H) < 1) :
    polar (u : Operator H) h = u := by
  apply Subtype.ext
  change polarFactor (u : Operator H) * (u : Operator H) = u.val
  simp [polarFactor, Unitary.coe_mul_star_self, CFC.one_rpow]

private def weight (a : Operator H) : I :=
  ⟨min 1 (max 0 (2 - 8 * defect a)), le_min zero_le_one (le_max_left _ _), min_le_left _ _⟩

private theorem weight_cont : Continuous (weight (H := H)) := by
  apply Continuous.subtype_mk
  exact continuous_const.min (continuous_const.max
    (continuous_const.sub (continuous_const.mul defect_cont)))

private theorem weight_zero (a : Operator H) (ha : 1 / 4 ≤ defect a) : weight a = 0 := by
  apply Subtype.ext
  change min 1 (max 0 (2 - 8 * defect a)) = 0
  rw [max_eq_left (by linarith), min_eq_right zero_le_one]

private theorem weight_one (a : Operator H) (ha : defect a < 1 / 8) : weight a = 1 := by
  apply Subtype.ext
  change min 1 (max 0 (2 - 8 * defect a)) = 1
  rw [max_eq_right (by linarith), min_eq_left (by linarith)]

private abbrev UnitaryContraction (H : Type u) [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] :=
  (ContinuousMap.id (UnitaryOperator H)).Homotopy
    (ContinuousMap.const (UnitaryOperator H) (1 : UnitaryOperator H))

private def chartStep (c : UnitaryContraction H) (a : Operator H) (y : UnitaryOperator H) :
    UnitaryOperator H :=
  if h : defect a < 1 then c (weight a, y * (polar a h)⁻¹) * polar a h else y

private theorem chartStep_of_large (c : UnitaryContraction H) (a : Operator H)
    (y : UnitaryOperator H) (ha : 1 / 4 ≤ defect a) : chartStep c a y = y := by
  unfold chartStep
  split_ifs with h
  · rw [weight_zero _ ha, ContinuousMap.Homotopy.apply_zero, ContinuousMap.id_apply,
      mul_assoc, inv_mul_cancel, mul_one]
  · rfl

private theorem chartStep_of_small (c : UnitaryContraction H) (a : Operator H)
    (y : UnitaryOperator H) (ha : defect a < 1 / 8) :
    chartStep c a y = polar a (by linarith) := by
  rw [chartStep, dif_pos (show defect a < 1 by linarith), weight_one _ ha,
      ContinuousMap.Homotopy.apply_one, ContinuousMap.const_apply, one_mul]

private theorem chartStep_cont (c : UnitaryContraction H) :
    Continuous (fun x : Operator H × UnitaryOperator H => chartStep c x.1 x.2) := by
  let U : Set (Operator H × UnitaryOperator H) := {x | defect x.1 < 1}
  have hU : IsOpen U := isOpen_lt (defect_cont.comp continuous_fst) continuous_const
  have hUs : ContinuousOn (fun x : Operator H × UnitaryOperator H => chartStep c x.1 x.2) U := by
    rw [continuousOn_iff_continuous_restrict]
    let q (x : U) : {a : Operator H // defect a < 1} := ⟨x.val.1, x.property⟩
    have hq : Continuous q := (continuous_fst.comp continuous_subtype_val).subtype_mk _
    have hp : Continuous (fun x : U => polar x.val.1 x.property) := polar_cont.comp hq
    have hv : Continuous (fun x : U => x.val) := continuous_subtype_val
    have hw : Continuous (fun x : U => weight x.val.1) := weight_cont.comp (continuous_fst.comp hv)
    have hy : Continuous (fun x : U => x.val.2) := continuous_snd.comp hv
    have hh : Continuous (fun x : U =>
        c (weight x.val.1, x.val.2 * (polar x.val.1 x.property)⁻¹) *
          polar x.val.1 x.property) :=
      (c.continuous.comp (hw.prodMk (hy.mul hp.inv))).mul hp
    convert hh using 1
    funext x
    exact dif_pos x.property
  apply continuous_iff_continuousAt.mpr
  intro x
  by_cases hx : x ∈ U
  · exact hUs.continuousAt (hU.mem_nhds hx)
  · have hx' : 1 / 4 < defect x.1 := by
      change ¬ defect x.1 < 1 at hx
      linarith
    apply continuous_snd.continuousAt.congr
    filter_upwards [(isOpen_lt continuous_const (defect_cont.comp continuous_fst)).mem_nhds hx']
      with y hy
    exact (chartStep_of_large c y.1 y.2 hy.le).symm

private theorem chartStep_mul (c : UnitaryContraction H) (a : Operator H)
    (y u : UnitaryOperator H) :
    chartStep c (a * (u : Operator H)) (y * u) = chartStep c a y * u := by
  by_cases h : defect a < 1
  · have hu : defect (a * (u : Operator H)) < 1 := by rwa [defect_mul]
    unfold chartStep
    rw [dif_pos h, dif_pos hu, polar_mul a u h hu]
    have hw : weight (a * (u : Operator H)) = weight a := by
      apply Subtype.ext
      exact congrArg (fun x : ℝ => min 1 (max 0 (2 - 8 * x))) (defect_mul a u)
    rw [hw]
    simp [mul_assoc]
  · have hu : ¬ defect (a * (u : Operator H)) < 1 := by rwa [defect_mul]
    simp only [chartStep, dif_neg h, dif_neg hu]

private def combine (c : UnitaryContraction H) (a : ℕ → Operator H) :
    ℕ → UnitaryOperator H → UnitaryOperator H
  | 0, y => y
  | k + 1, y => combine c a k (chartStep c (a k) y)

set_option maxHeartbeats 2500000 in
private theorem combine_cont {X : Type*} [TopologicalSpace X] (c : UnitaryContraction H)
    (a : ℕ → X → Operator H) (ha : ∀ k, Continuous (a k)) (k : ℕ)
    (y : X → UnitaryOperator H) (hy : Continuous y) :
    Continuous (fun x => combine c (fun j => a j x) k (y x)) := by
  induction k generalizing y with
  | zero => exact hy
  | succ k ih =>
    let f : X → Operator H × UnitaryOperator H := fun x => (a k x, y x)
    have hf : Continuous f := (ha k).prodMk hy
    exact ih ((fun z : Operator H × UnitaryOperator H => chartStep c z.1 z.2) ∘ f)
      ((chartStep_cont c).comp hf)

private theorem combine_mul (c : UnitaryContraction H) (a : ℕ → Operator H)
    (k : ℕ) (y u : UnitaryOperator H) :
    combine c (fun j => a j * (u : Operator H)) k (y * u) = combine c a k y * u := by
  induction k generalizing y with
  | zero => rfl
  | succ k ih =>
    simp only [combine, chartStep_mul, ih]

private theorem combine_stable (c : UnitaryContraction H) (a : ℕ → Operator H)
    {j k : ℕ} (hj : defect (a j) < 1 / 8) (hk : j + 1 ≤ k) (y z : UnitaryOperator H) :
    combine c a k y = combine c a (j + 1) z := by
  induction k, hk using Nat.le_induction generalizing y with
  | base =>
    simp only [combine, chartStep_of_small c _ _ hj]
  | succ k hk ih =>
    exact ih (chartStep c (a k) y)

private def chooseUnitary (c : UnitaryContraction H) (a : ℕ → Operator H)
    (h : ∃ j, defect (a j) < 1 / 8) : UnitaryOperator H :=
  combine c a (Nat.find h + 1) 1

private theorem chooseUnitary_eq (c : UnitaryContraction H) (a : ℕ → Operator H)
    (h : ∃ j, defect (a j) < 1 / 8) (j : ℕ) (hj : defect (a j) < 1 / 8)
    (y : UnitaryOperator H) : chooseUnitary c a h = combine c a (j + 1) y := by
  let k := Nat.find h
  let n := max (k + 1) (j + 1)
  have hl := combine_stable c a (Nat.find_spec h) (le_max_left (k + 1) (j + 1)) 1 1
  have hr := combine_stable c a hj (le_max_right (k + 1) (j + 1)) 1 y
  exact hl.symm.trans hr

private theorem chooseUnitary_cont {X : Type*} [TopologicalSpace X] (c : UnitaryContraction H)
    (a : ℕ → X → Operator H) (ha : ∀ k, Continuous (a k))
    (hd : ∀ x, ∃ j, defect (a j x) < 1 / 8) :
    Continuous (fun x => chooseUnitary c (fun j => a j x) (hd x)) := by
  apply continuous_iff_continuousAt.mpr
  intro x
  obtain ⟨j, hj⟩ := hd x
  apply (combine_cont c a ha (j + 1) (fun _ => 1) continuous_const).continuousAt.congr
  filter_upwards [(isOpen_lt (defect_cont.comp (ha j)) continuous_const).mem_nhds hj] with z hz
  exact (chooseUnitary_eq c _ (hd z) _ hz _).symm

private theorem chooseUnitary_mul (c : UnitaryContraction H) (a : ℕ → Operator H)
    (h : ∃ j, defect (a j) < 1 / 8) (u : UnitaryOperator H)
    (hu : ∃ j, defect (a j * (u : Operator H)) < 1 / 8) :
    chooseUnitary c (fun j => a j * (u : Operator H)) hu = chooseUnitary c a h * u := by
  let j := Nat.find h
  have hj : defect (a j) < 1 / 8 := Nat.find_spec h
  have hju : defect (a j * (u : Operator H)) < 1 / 8 := by rwa [defect_mul]
  rw [chooseUnitary_eq c _ hu j hju ((1 : UnitaryOperator H) * u),
    chooseUnitary_eq c _ h j hj 1, combine_mul]

private theorem chooseUnitary_of_unitary (c : UnitaryContraction H) (a : ℕ → Operator H)
    (h : ∃ j, defect (a j) < 1 / 8) (u : UnitaryOperator H) (h0 : a 0 = (u : Operator H)) :
    chooseUnitary c a h = u := by
  have hj : defect (a 0) < 1 / 8 := by rw [h0, defect_unitary]; norm_num
  rw [chooseUnitary_eq c _ h 0 hj 1]
  change chartStep c (a 0) 1 = _
  rw [chartStep_of_small c _ _ hj]
  apply Subtype.ext
  change polarFactor (a 0) * (a 0) = u.val
  rw [h0]
  exact congrArg Subtype.val (polar_unitary u (by rw [defect_unitary]; norm_num))

set_option maxHeartbeats 1100000 in
private theorem compatible_labels
    (c : (ContinuousMap.id (UnitaryOperator H)).Homotopy
      (ContinuousMap.const (UnitaryOperator H) (1 : UnitaryOperator H))) :
    ∃ label : ∀ n, NerveSimplex H n × stdSimplex ℝ (Fin (n + 1)) → UnitaryOperator H,
      (∀ n, Continuous (label n)) ∧
      (∀ {m n} (a : Fin (m + 1) →o Fin (n + 1)) (s : NerveSimplex H n)
        (t : stdSimplex ℝ (Fin (m + 1))),
        label m (restrictSimplex H a s, t) =
          label n (s, stdSimplex.map a t) * (gauge s (a 0))⁻¹) ∧
      (∀ p : Projection H, label 0 (vertexSimplex H p, stdSimplex.vertex 0) = 1) := by
  let a (n k : ℕ) (x : NerveSimplex H n × stdSimplex ℝ (Fin (n + 1))) : Operator H :=
    average (gauge x.1) x.2 k
  have ha (n k : ℕ) : Continuous (a n k) := by
    have hpair : Continuous (fun x : NerveSimplex H n × stdSimplex ℝ (Fin (n + 1)) =>
        (gauge x.1, x.2)) :=
      (continuous_pi (fun i => (gauge_cont i).comp continuous_fst)).prodMk continuous_snd
    have hc := average_cont (H := H) (n := n + 1) k
    have hcomp := hc.comp hpair
    exact hcomp
  have hd (n : ℕ) (x : NerveSimplex H n × stdSimplex ℝ (Fin (n + 1))) :
      ∃ k, defect (a n k x) < 1 / 8 := by
    obtain ⟨k, i, hi⟩ := average_has_unitary (gauge x.1) x.2
    refine ⟨k, ?_⟩
    change defect (average (gauge x.1) x.2 k) < _
    rw [hi, defect_unitary]
    norm_num
  let label (n : ℕ) (x : NerveSimplex H n × stdSimplex ℝ (Fin (n + 1))) :=
    chooseUnitary c (fun k => a n k x) (hd n x)
  refine ⟨label, fun n => chooseUnitary_cont c (a n) (ha n) (hd n), ?_, ?_⟩
  · intro m n α s t
    let u := (gauge s (α 0))⁻¹
    have he : (fun k => a m k (restrictSimplex H α s, t)) =
        (fun k => a n k (s, stdSimplex.map α t) * (u : Operator H)) := by
      funext k
      change average (gauge (restrictSimplex H α s)) t k =
        average (gauge s) (stdSimplex.map α t) k * (u : Operator H)
      have hg : gauge (restrictSimplex H α s) = fun i => (gauge s ∘ α) i * u :=
        funext (gauge_restrict α s)
      rw [hg, average_mul, average_push]
    have hdu : ∃ k, defect (a n k (s, stdSimplex.map α t) * (u : Operator H)) < 1 / 8 := by
      obtain ⟨k, hk⟩ := hd n (s, stdSimplex.map α t)
      exact ⟨k, by rwa [defect_mul]⟩
    have hcong (x y : ℕ → Operator H) (hxy : x = y) (hx : ∃ j, defect (x j) < 1 / 8)
        (hy : ∃ j, defect (y j) < 1 / 8) : chooseUnitary c x hx = chooseUnitary c y hy := by
      subst y
      rfl
    exact (hcong _ _ he _ hdu).trans (chooseUnitary_mul c _ _ u hdu)
  · intro p
    apply chooseUnitary_of_unitary c _ _ 1
    change average (gauge (vertexSimplex H p)) (stdSimplex.vertex 0) 0 =
      ((1 : UnitaryOperator H) : Operator H)
    rw [average_fin_one, gauge_zero]

end

end OMA.Mo89382

theorem OMA.solution : type_of% @OMA.S_mo_89382.main := by
  intro H _ _ _ _ h
  obtain ⟨c⟩ := OMA.Mo89382.kuiper (H := H) h
  obtain ⟨label, hcont, hres, hver⟩ := OMA.Mo89382.compatible_labels c
  exact OMA.Mo89382.inclusion_of_labels label hcont hres hver
