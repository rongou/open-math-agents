import OMAStatements.S_mo_281718

/- Crux. Let D be the discrete space Bool × ULift ℝ. For every family
   row : ℕ → OnePoint D → ℂ with ∀ n : ℕ, Continuous (row n), and every
   family col : D → OnePoint ℕ → ℂ with ∀ a : D, Continuous (col a),
   there exist a : D and n : ℕ such that
   col a n - row n a ≠ if a.1 then (n : ℂ) else 0.

   A finite model checked the difference on 500 rows. -/

open OMA.S_mo_281718
open Set Filter Topology

section

universe u

private abbrev Label := ULift.{u} ℝ
private abbrev Columns := Bool × Label.{u}

local instance : TopologicalSpace Columns.{u} := ⊥
local instance : DiscreteTopology Columns.{u} := ⟨rfl⟩

namespace OMA
namespace Mo281718

noncomputable section

private lemma coe_tendsto {A : Type*} [TopologicalSpace A] [DiscreteTopology A] :
    Tendsto (fun a : A => (a : OnePoint A)) cofinite (𝓝 OnePoint.infty) := by
  simpa only [coclosedCompact_eq_cocompact, cocompact_eq_cofinite] using
    (OnePoint.tendsto_coe_infty (X := A))

-- A continuous row agrees with its value at infinity except on a countable set.
private lemma row_exception (f : OnePoint Columns.{u} → ℂ) (hf : Continuous f)
    (b : Bool) : {a : Label.{u} | f (↑(b,a) : OnePoint Columns.{u}) ≠ f OnePoint.infty}.Countable := by
  have h := (hf.continuousAt (x := OnePoint.infty)).tendsto.comp
    (coe_tendsto (A := Columns.{u}))
  let S (n : ℕ) : Set Columns.{u} :=
    {p | ¬ dist (f (↑p : OnePoint Columns.{u})) (f OnePoint.infty) < 1 / ((n : ℝ) + 1)}
  have hs (n : ℕ) : (S n).Finite := by
    have h' := h.eventually (Metric.ball_mem_nhds (f OnePoint.infty)
      (show (0 : ℝ) < 1 / ((n : ℝ) + 1) by positivity))
    exact mem_cofinite.mp h'
  have hi : Function.Injective (fun a : Label.{u} => (b,a)) := fun _ _ h => congrArg Prod.snd h
  have hcount (n : ℕ) : ((fun a : Label.{u} => (b,a)) ⁻¹' S n).Countable :=
    ((hs n).preimage hi.injOn).countable
  apply (countable_iUnion hcount).mono
  intro a ha
  have hpos : 0 < dist (f (↑(b,a) : OnePoint Columns.{u})) (f OnePoint.infty) :=
    dist_pos.mpr ha
  obtain ⟨n, hn⟩ := exists_nat_one_div_lt hpos
  exact mem_iUnion.mpr ⟨n, not_lt.mpr hn.le⟩

private lemma choose_label (s : Set Label.{u}) (hs : s.Countable) : ∃ a, a ∉ s := by
  by_contra! h
  have h' : (Set.univ : Set Label.{u}).Countable := hs.mono (fun a _ => h a)
  have hr : (Set.univ : Set ℝ).Countable := (h'.image ULift.down).mono (by
    intro r hr
    exact ⟨ULift.up r, mem_univ _, rfl⟩)
  exact Set.not_countable_univ hr

private theorem no_split_scalars
    (row : ℕ → OnePoint Columns.{u} → ℂ) (col : Columns.{u} → OnePoint ℕ → ℂ)
    (hr : ∀ n, Continuous (row n)) (hc : ∀ a, Continuous (col a)) :
    ¬ ∀ (a : Columns.{u}) (n : ℕ),
      col a (↑n : OnePoint ℕ) - row n (↑a : OnePoint Columns.{u}) =
        if a.1 then (n : ℂ) else 0 := by
  intro heq
  have pick (b : Bool) : ∃ a : Label.{u}, ∀ n,
      row n (↑(b,a) : OnePoint Columns.{u}) = row n OnePoint.infty := by
    obtain ⟨a, ha⟩ := choose_label _ (countable_iUnion fun n => row_exception (row n) (hr n) b)
    exact ⟨a, fun n => not_not.mp (fun h => ha (mem_iUnion.mpr ⟨n, h⟩))⟩
  obtain ⟨a, ha⟩ := pick false
  obtain ⟨b, hb⟩ := pick true
  have ht (p : Columns.{u}) : Tendsto (fun n : ℕ => col p (↑n : OnePoint ℕ)) atTop
      (𝓝 (col p OnePoint.infty)) := by
    rw [← Nat.cofinite_eq_atTop]
    exact (hc p).continuousAt.tendsto.comp coe_tendsto
  have hd (n : ℕ) : col (true,b) (↑n : OnePoint ℕ) -
      col (false,a) (↑n : OnePoint ℕ) = (n : ℂ) := by
    have h₀ := heq (false,a) n
    have h₁ := heq (true,b) n
    change col (false,a) (↑n : OnePoint ℕ) -
      row n (↑(false,a) : OnePoint Columns.{u}) = 0 at h₀
    change col (true,b) (↑n : OnePoint ℕ) -
      row n (↑(true,b) : OnePoint Columns.{u}) = (n : ℂ) at h₁
    rw [ha] at h₀
    rw [hb] at h₁
    linear_combination h₁ - h₀
  have hlim := Complex.continuous_re.continuousAt.tendsto.comp
    ((ht (true,b)).sub (ht (false,a)))
  have hnat : Tendsto (fun n : ℕ => (n : ℝ)) atTop
      (𝓝 ((col (true,b) OnePoint.infty - col (false,a) OnePoint.infty).re)) := by
    refine hlim.congr (fun n => ?_)
    change (col (true,b) (↑n : OnePoint ℕ) - col (false,a) (↑n : OnePoint ℕ)).re = _
    rw [hd, Complex.natCast_re]
  exact not_tendsto_atTop_of_tendsto_nhds hnat tendsto_natCast_atTop_atTop

-- Use countably many copies of the product with its corner removed.
private abbrev Ambient := (OnePoint Columns.{u} × OnePoint ℕ) × ℕ

private abbrev Plank :=
  {p : Ambient.{u} // p.1.1 ≠ OnePoint.infty ∨ p.1.2 ≠ OnePoint.infty}

private instance : LocallyCompactSpace Plank.{u} :=
  ((isOpen_ne.preimage (continuous_fst.comp continuous_fst)).union
    (isOpen_ne.preimage (continuous_snd.comp continuous_fst))).locallyCompactSpace

private def chartSet (i : Bool) : Set Plank.{u} :=
  if i then {p | p.val.1.1 ≠ OnePoint.infty} else {p | p.val.1.2 ≠ OnePoint.infty}

private lemma chart_open (i : Bool) : IsOpen (chartSet i : Set Plank.{u}) := by
  cases i
  · exact isOpen_ne.preimage (continuous_snd.comp (continuous_fst.comp continuous_subtype_val))
  · exact isOpen_ne.preimage (continuous_fst.comp (continuous_fst.comp continuous_subtype_val))

private lemma chart_cover (x : Plank.{u}) : ∃ i : Bool, x ∈ chartSet i :=
  x.property.elim (fun h => ⟨true,h⟩) (fun h => ⟨false,h⟩)

private def transition (x : Plank.{u}) : ℂ :=
  x.val.1.1.elim 0 (fun a => if a.1 then x.val.1.2.elim 0 (fun n => (n : ℂ)) else 0)

private def shear (z : ℂ) : Coord 2 ≃ₗ[ℂ] Coord 2 where
  toFun v := ![v 0 + z * v 1, v 1]
  invFun v := ![v 0 - z * v 1, v 1]
  left_inv v := by ext i; fin_cases i <;> simp
  right_inv v := by ext i; fin_cases i <;> simp
  map_add' v w := by ext i; fin_cases i <;> simp [mul_add] <;> ring
  map_smul' c v := by ext i; fin_cases i <;> simp [mul_add] <;> ring

private lemma shear_cont {Y : Type*} [TopologicalSpace Y] {z : Y → ℂ} {v : Y → Coord 2}
    (hz : Continuous z) (hv : Continuous v) : Continuous (fun x => shear (z x) (v x)) := by
  apply continuous_pi
  intro i
  fin_cases i
  · exact ((continuous_apply 0).comp hv).add (hz.mul ((continuous_apply 1).comp hv))
  · change Continuous (fun x => v x 1)
    exact (continuous_apply 1).comp hv

private lemma shear_inv_cont {Y : Type*} [TopologicalSpace Y] {z : Y → ℂ} {v : Y → Coord 2}
    (hz : Continuous z) (hv : Continuous v) : Continuous (fun x => (shear (z x)).symm (v x)) := by
  apply continuous_pi
  intro i
  fin_cases i
  · exact ((continuous_apply 0).comp hv).sub (hz.mul ((continuous_apply 1).comp hv))
  · change Continuous (fun x => v x 1)
    exact (continuous_apply 1).comp hv

section Glue

variable {X : Type u} [TopologicalSpace X] {r : ℕ}
variable (B : Bool → Set X) (L : Bool → X → Coord r ≃ₗ[ℂ] Coord r)

private def chartMap (i : Bool) (p : B i × Coord r) : Σ _ : X, Coord r :=
  ⟨p.1.val, (L i p.1.val).symm p.2⟩

-- The final topology for the chart maps glues the two trivializations.
private def gluedTopology : TopologicalSpace (Σ _ : X, Coord r) :=
  ⨆ i, TopologicalSpace.coinduced (chartMap B L i) inferInstance

private lemma continuous_glued {Y : Type*} [TopologicalSpace Y] {f : (Σ _ : X, Coord r) → Y}
    (hf : ∀ i, Continuous (f ∘ chartMap B L i)) :
    @Continuous _ Y (gluedTopology B L) _ f := by
  apply continuous_def.mpr
  intro s hs
  apply isOpen_iSup_iff.mpr
  intro i
  exact continuous_def.mp (hf i) s hs

private lemma chartMap_continuous (i : Bool) :
    @Continuous _ _ _ (gluedTopology B L) (chartMap B L i) := by
  exact continuous_def.mpr fun _ hs => isOpen_iSup_iff.mp hs i

private lemma chartMap_injective (i : Bool) : Function.Injective (chartMap B L i) := by
  rintro ⟨⟨x,hx⟩,v⟩ ⟨⟨y,hy⟩,w⟩ h
  have hxy := congrArg Sigma.fst h
  dsimp [chartMap] at hxy
  subst y
  have hvw := congrArg (fun p : Σ _ : X, Coord r => p.2) h
  exact congrArg (fun a : Coord r => ((⟨x,hx⟩ : B i),a)) ((L i x).symm.injective hvw)

private abbrev Overlap (j i : Bool) :=
  {p : B j × Coord r // p.1.val ∈ B i}

private def chartChange (j i : Bool) (p : Overlap B (r := r) j i) : B i × Coord r :=
  (⟨p.val.1.val,p.property⟩, L i p.val.1.val ((L j p.val.1.val).symm p.val.2))

private lemma chart_embedding (hB : ∀ i, IsOpen (B i))
    (hL : ∀ j i, Continuous (chartChange B L j i)) (i : Bool) :
    @IsOpenEmbedding _ _ _ (gluedTopology B L) (chartMap B L i) := by
  letI := gluedTopology B L
  refine IsOpenEmbedding.of_continuous_injective_isOpenMap
    (chartMap_continuous B L i) (chartMap_injective B L i) ?_
  intro s hs
  apply isOpen_iSup_iff.mpr
  intro j
  have hO : IsOpen {p : B j × Coord r | p.1.val ∈ B i} :=
    (hB i).preimage (continuous_subtype_val.comp continuous_fst)
  have hchange (p : Overlap B (r := r) j i) :
      chartMap B L i (chartChange B L j i p) = chartMap B L j p.val := by
    simp [chartMap, chartChange]
  change IsOpen (chartMap B L j ⁻¹' (chartMap B L i '' s))
  have hpre : chartMap B L j ⁻¹' (chartMap B L i '' s) =
      Subtype.val '' (chartChange B L j i ⁻¹' s) := by
    ext p
    constructor
    · rintro ⟨q,hq,he⟩
      have hb := congrArg Sigma.fst he
      change q.1.val = p.1.val at hb
      have hp : p.1.val ∈ B i := hb ▸ q.1.property
      refine ⟨⟨p,hp⟩, ?_, rfl⟩
      have heq : chartChange B L j i ⟨p,hp⟩ = q :=
        chartMap_injective B L i ((hchange ⟨p,hp⟩).trans he.symm)
      change chartChange B L j i ⟨p,hp⟩ ∈ s
      rw [heq]
      exact hq
    · rintro ⟨q,hq,rfl⟩
      exact ⟨_,hq,hchange q⟩
  rw [hpre]
  exact hO.isOpenMap_subtype_val _ (hs.preimage (hL j i))

private def chartEquiv (i : Bool) :
    B i × Coord r ≃ {p : (Σ _ : X, Coord r) // p.1 ∈ B i} where
  toFun p := ⟨chartMap B L i p, p.1.property⟩
  invFun p := (⟨p.val.1,p.property⟩, L i p.val.1 p.val.2)
  left_inv p := by simp [chartMap]
  right_inv p := by
    rcases p with ⟨⟨x,v⟩,hx⟩
    simp [chartMap]

private def chartHomeo (hB : ∀ i, IsOpen (B i))
    (hL : ∀ j i, Continuous (chartChange B L j i)) (i : Bool) :
    @Homeomorph (B i × Coord r) {p : (Σ _ : X, Coord r) // p.1 ∈ B i}
      _ (TopologicalSpace.induced Subtype.val (gluedTopology B L)) := by
  letI := gluedTopology B L
  refine (chartEquiv B L i).toHomeomorphOfIsInducing ⟨?_⟩
  change _ = TopologicalSpace.induced (chartEquiv B L i)
    (TopologicalSpace.induced Subtype.val (gluedTopology B L))
  rw [induced_compose]
  exact (chart_embedding B L hB hL i).isInducing.eq_induced

private abbrev gluedBundle (hB : ∀ i, IsOpen (B i)) (hCover : ∀ x, ∃ i, x ∈ B i)
    (hL : ∀ j i, Continuous (chartChange B L j i)) : ComplexBundle X where
  rank _ := r
  topology := gluedTopology B L
  continuous_proj := continuous_glued B L (fun _ => continuous_subtype_val.comp continuous_fst)
  locallyTrivial x := by
    letI := gluedTopology B L
    obtain ⟨i,hi⟩ := hCover x
    exact ⟨B i,hB i,hi,r,(chartHomeo B L hB hL i).symm,fun y => L i y.val,fun _ => rfl⟩

end Glue

private def middleLin (i : Bool) (x : Plank.{u}) : Coord 2 ≃ₗ[ℂ] Coord 2 :=
  shear (if i then transition x else 0)

private lemma transition_cont (i j : Bool) (hij : i ≠ j) :
    Continuous (fun p : Overlap (chartSet : Bool → Set Plank.{u}) (r := 2) i j =>
      transition p.val.1.val) := by
  rw [continuous_iff_continuousAt]
  intro p
  have h₁ : p.val.1.val.val.1.1 ≠ OnePoint.infty := by
    cases i <;> cases j <;> first | contradiction | exact p.property | exact p.val.1.property
  have h₂ : p.val.1.val.val.1.2 ≠ OnePoint.infty := by
    cases i <;> cases j <;> first | contradiction | exact p.property | exact p.val.1.property
  obtain ⟨a,ha⟩ := Classical.not_not.mp (OnePoint.notMem_range_coe_iff.not.mpr h₁)
  obtain ⟨n,hn⟩ := Classical.not_not.mp (OnePoint.notMem_range_coe_iff.not.mpr h₂)
  have hs₁ : IsOpen ({(a : OnePoint Columns.{u})} : Set (OnePoint Columns.{u})) := by
    simpa using OnePoint.isOpenEmbedding_coe.isOpenMap {a} (isOpen_discrete _)
  have hs₂ : IsOpen ({(n : OnePoint ℕ)} : Set (OnePoint ℕ)) := by
    simpa using OnePoint.isOpenEmbedding_coe.isOpenMap {n} (isOpen_discrete _)
  have hp : Continuous (fun q : Overlap (chartSet : Bool → Set Plank.{u}) (r := 2) i j =>
      q.val.1.val.val.1) :=
    continuous_fst.comp (continuous_subtype_val.comp (continuous_subtype_val.comp
      (continuous_fst.comp continuous_subtype_val)))
  have he₁ : {q | q.val.1.val.val.1.1 = (a : OnePoint Columns.{u})} ∈ 𝓝 p :=
    (hs₁.preimage (continuous_fst.comp hp)).mem_nhds ha.symm
  have he₂ : {q | q.val.1.val.val.1.2 = (n : OnePoint ℕ)} ∈ 𝓝 p :=
    (hs₂.preimage (continuous_snd.comp hp)).mem_nhds hn.symm
  apply tendsto_const_nhds.congr'
  filter_upwards [he₁,he₂] with q hq₁ hq₂
  change q.val.1.val.val.1.1 = (a : OnePoint Columns.{u}) at hq₁
  change q.val.1.val.val.1.2 = (n : OnePoint ℕ) at hq₂
  simp only [transition, hq₁, hq₂, ← ha, ← hn]

private lemma middle_change (j i : Bool) :
    Continuous (chartChange (chartSet : Bool → Set Plank.{u}) middleLin j i) := by
  have hb : Continuous (fun p : Overlap (chartSet : Bool → Set Plank.{u}) (r := 2) j i =>
      p.val.1.val) := continuous_subtype_val.comp (continuous_fst.comp continuous_subtype_val)
  refine (hb.subtype_mk _).prodMk ?_
  by_cases h : j = i
  · subst i
    simpa only [chartChange, LinearEquiv.apply_symm_apply, Function.comp_def] using
      (continuous_snd.comp continuous_subtype_val :
        Continuous (fun p : Overlap (chartSet : Bool → Set Plank.{u}) (r := 2) j j => p.val.2))
  · have ht := transition_cont j i h
    exact shear_cont (by cases i <;> [exact continuous_const; exact ht])
      (shear_inv_cont (by cases j <;> [exact continuous_const; exact ht])
        (continuous_snd.comp continuous_subtype_val))

private abbrev middle : ComplexBundle Plank.{u} :=
  gluedBundle chartSet middleLin chart_open chart_cover middle_change

private abbrev trivial (r : ℕ) : ComplexBundle Plank.{u} :=
  gluedBundle chartSet (fun _ _ => LinearEquiv.refl ℂ (Coord r)) chart_open chart_cover
    (fun _ _ => ((continuous_subtype_val.comp (continuous_fst.comp continuous_subtype_val)).subtype_mk _).prodMk
      (continuous_snd.comp continuous_subtype_val))

variable {X : Type u} [TopologicalSpace X]
variable {U : Set X} {E F G H : ComplexBundle X}

-- Fiber maps on a common base subset transport right splittings.
private abbrev FiberMap (U : Set X) (E F : ComplexBundle X) :=
  ∀ x : U, E.Fiber x.val → F.Fiber x.val

private def totalMap (f : FiberMap U E F) (p : E.TotalOn U) : F.TotalOn U :=
  ⟨⟨p.val.1, f ⟨p.val.1,p.property⟩ p.val.2⟩, p.property⟩

private abbrev CMap (f : FiberMap U E F) :=
  @Continuous (E.TotalOn U) (F.TotalOn U)
    (TopologicalSpace.induced Subtype.val E.topology)
    (TopologicalSpace.induced Subtype.val F.topology) (totalMap f)

private lemma CMap.comp {f : FiberMap U F G} {g : FiberMap U E F}
    (hf : CMap f) (hg : CMap g) : CMap (fun x v => f x (g x v)) := by
  letI := E.topology
  letI := F.topology
  letI := G.topology
  exact Continuous.comp hf hg

private lemma CMap.of_global (f : ∀ x, E.Fiber x → F.Fiber x)
    (hf : @Continuous E.Total F.Total E.topology F.topology
      (fun p => ⟨p.1, f p.1 p.2⟩)) :
    CMap (U := U) (fun x => f x.val) := by
  letI := E.topology
  letI := F.topology
  exact (hf.comp continuous_subtype_val).subtype_mk _

private lemma CMap.iso (e : E.Iso F) : CMap (U := U) (fun x v => e.fiber x.val v) :=
  by
    letI := E.topology
    letI := F.topology
    exact CMap.of_global (fun x v => e.fiber x v) e.inducing.continuous

private lemma CMap.iso_inv (e : E.Iso F) :
    CMap (U := U) (fun x v => (e.fiber x.val).symm v) := by
  refine CMap.of_global (fun x v => (e.fiber x).symm v) ?_
  letI := E.topology
  letI := F.topology
  apply e.inducing.continuous_iff.mpr
  convert continuous_id using 1
  funext p
  rcases p with ⟨x,v⟩
  simp

private lemma CMap.id : CMap (U := U) (E := E) (F := E) (fun _ v => v) :=
  @continuous_id _ (TopologicalSpace.induced Subtype.val E.topology)

private lemma CMap.to_continuousOnTotal {f : ∀ x : U, E.Fiber x.val →ₗ[ℂ] F.Fiber x.val}
    (hf : CMap (fun x v => f x v)) : ComplexBundle.ContinuousOnTotal f := by
  letI := E.topology
  letI := F.topology
  exact continuous_subtype_val.comp hf

private lemma CMap.zero : CMap (U := U) (E := E) (F := F) (fun _ _ => 0) := by
  letI := E.topology
  letI := F.topology
  have hz : Continuous (fun x : X => (⟨x,0⟩ : F.Total)) := by
    rw [continuous_iff_continuousAt]
    intro x
    obtain ⟨V, hV, hx, r, e, l, he⟩ := F.locallyTrivial x
    apply ContinuousOn.continuousAt _ (hV.mem_nhds hx)
    apply continuousOn_iff_continuous_restrict.mpr
    have hh := continuous_subtype_val.comp
      (e.symm.continuous.comp (continuous_id.prodMk (@continuous_const V (Coord r) _ _ 0)))
    convert hh using 1
    funext y
    have hy : e.symm (y, 0) = ⟨⟨y.val, 0⟩, y.property⟩ := by
      apply e.injective
      rw [e.apply_symm_apply, he]
      simp
    change _ = (e.symm (y,0)).val
    rw [hy]
    rfl
  have hp : Continuous (fun x : E.TotalOn U => x.val.1) :=
    E.continuous_proj.comp continuous_subtype_val
  exact (hz.comp hp).subtype_mk _

private lemma CMap.sum_left (e : G.SumIso E F) :
    CMap (U := U) (fun x v => (e.fiber x.val v).1) := by
  letI := E.topology
  letI := F.topology
  letI := G.topology
  exact CMap.of_global (fun x v => (e.fiber x v).1) e.inducing.continuous.fst

private lemma CMap.sum_right (e : G.SumIso E F) :
    CMap (U := U) (fun x v => (e.fiber x.val v).2) := by
  letI := E.topology
  letI := F.topology
  letI := G.topology
  exact CMap.of_global (fun x v => (e.fiber x v).2) e.inducing.continuous.snd

private lemma CMap.sum_mk (e : G.SumIso E F) {f : FiberMap U H E} {g : FiberMap U H F}
    (hf : CMap f) (hg : CMap g) :
    CMap (fun x v => (e.fiber x.val).symm (f x v, g x v)) := by
  letI := E.topology
  letI := F.topology
  letI := G.topology
  letI := H.topology
  apply Continuous.subtype_mk
  apply e.inducing.continuous_iff.mpr
  convert (continuous_subtype_val.comp hf).prodMk (continuous_subtype_val.comp hg) using 1
  funext p
  simp [totalMap, Function.comp_def]

private def SplitsOn (S : BundleSequence X 1) (U : Set X)
    (h : ∀ x : U, x.val ∉ S.compactSet) : Prop :=
  ∃ f : FiberMap U (S.bundle 2) (S.bundle 1), CMap f ∧
    ∀ x v, S.differential (Fin.last 1) ⟨x.val, h x⟩ (f x v) = v

private theorem split_iso {S T : BundleSequence X 1}
    (e : ∀ i, (S.bundle i).Iso (T.bundle i))
    (hs : ∀ x : U, x.val ∉ S.compactSet) (ht : ∀ x : U, x.val ∉ T.compactSet)
    (h : ∀ (x : U) (v : (S.bundle 1).Fiber x.val),
      (e 2).fiber x.val (S.differential (Fin.last 1) ⟨x.val,hs x⟩ v) =
        T.differential (Fin.last 1) ⟨x.val,ht x⟩ ((e 1).fiber x.val v)) :
    SplitsOn S U hs ↔ SplitsOn T U ht := by
  constructor
  · rintro ⟨f,hf,hdf⟩
    refine ⟨_, (CMap.iso (e 1)).comp (hf.comp (CMap.iso_inv (e 2))), ?_⟩
    intro x v
    rw [← h, hdf, LinearEquiv.apply_symm_apply]
  · rintro ⟨f,hf,hdf⟩
    refine ⟨_, (CMap.iso_inv (e 1)).comp (hf.comp (CMap.iso (e 2))), ?_⟩
    intro x v
    apply (e 2).fiber x.val |>.injective
    rw [h, LinearEquiv.apply_symm_apply, hdf]

private theorem split_sum {S T W : BundleSequence X 1}
    (e : ∀ i, (W.bundle i).SumIso (S.bundle i) (T.bundle i))
    (hs : ∀ x : U, x.val ∉ S.compactSet) (ht : ∀ x : U, x.val ∉ T.compactSet)
    (hw : ∀ x : U, x.val ∉ W.compactSet)
    (h : ∀ (x : U) (v : (W.bundle 1).Fiber x.val),
      (e 2).fiber x.val (W.differential (Fin.last 1) ⟨x.val,hw x⟩ v) =
        (S.differential (Fin.last 1) ⟨x.val,hs x⟩ ((e 1).fiber x.val v).1,
         T.differential (Fin.last 1) ⟨x.val,ht x⟩ ((e 1).fiber x.val v).2)) :
    SplitsOn W U hw ↔ SplitsOn S U hs ∧ SplitsOn T U ht := by
  constructor
  · rintro ⟨f,hf,hdf⟩
    have hiS : CMap (U := U) (fun x (v : (S.bundle 2).Fiber x.val) =>
        ((e 2).fiber x.val).symm (v,0)) :=
      CMap.sum_mk (e 2) CMap.id CMap.zero
    have hiT : CMap (U := U) (fun x (v : (T.bundle 2).Fiber x.val) =>
        ((e 2).fiber x.val).symm (0,v)) :=
      CMap.sum_mk (e 2) CMap.zero CMap.id
    constructor
    · refine ⟨_, (CMap.sum_left (e 1)).comp (hf.comp hiS), ?_⟩
      intro x v
      have h' := congrArg Prod.fst (h x (f x (((e 2).fiber x.val).symm (v,0))))
      simpa only [hdf, LinearEquiv.apply_symm_apply] using h'.symm
    · refine ⟨_, (CMap.sum_right (e 1)).comp (hf.comp hiT), ?_⟩
      intro x v
      have h' := congrArg Prod.snd (h x (f x (((e 2).fiber x.val).symm (0,v))))
      simpa only [hdf, LinearEquiv.apply_symm_apply] using h'.symm
  · rintro ⟨⟨f,hf,hdf⟩,⟨g,hg,hdg⟩⟩
    refine ⟨_, CMap.sum_mk (e 1) (hf.comp (CMap.sum_left (e 2)))
      (hg.comp (CMap.sum_right (e 2))), ?_⟩
    intro x v
    apply ((e 2).fiber x.val).injective
    rw [h, LinearEquiv.apply_symm_apply, hdf, hdg, Prod.eta]

private theorem split_elementary {S : BundleSequence X 1} {i : Fin 2}
    (e : (S.bundle i.castSucc).Iso (S.bundle i.succ))
    (hr : ∀ j, j ≠ i.castSucc → j ≠ i.succ → ∀ x, (S.bundle j).rank x = 0)
    (hs : ∀ x : U, x.val ∉ S.compactSet)
    (h : ∀ (x : U) (v : (S.bundle i.castSucc).Fiber x.val),
      S.differential i ⟨x.val, hs x⟩ v = e.fiber x.val v) :
    SplitsOn S U hs := by
  fin_cases i
  · refine ⟨fun _ _ => 0, CMap.zero, ?_⟩
    intro x v
    have hz : (S.bundle 2).rank x.val = 0 := hr 2 (by decide) (by decide) _
    ext j
    exact (Fin.elim0 (Fin.cast hz j))
  · refine ⟨_, CMap.iso_inv e, ?_⟩
    intro x v
    exact (h x _).trans (LinearEquiv.apply_symm_apply _ _)

private def slice (t : ℕ) : Set Plank.{u} := {x | x.val.2 = t}

private lemma eventually_avoid (K : Set Plank.{u}) (hK : IsCompact K) :
    ∀ᶠ t : ℕ in cofinite, ∀ x : slice t, x.val ∉ K := by
  have hn : Continuous (fun x : Plank.{u} => x.val.2) :=
    continuous_snd.comp continuous_subtype_val
  have hf := (hK.image hn).finite_of_discrete
  filter_upwards [show ∀ᶠ t in cofinite, t ∉ (fun x : Plank.{u} => x.val.2) '' K from
    (eventually_cofinite.mpr (by simpa only [not_not, setOf_mem_eq] using hf))] with t ht x hx
  exact ht ⟨x.val,hx,x.property⟩

-- Each compact set meets only finitely many slices.
private def EventuallySplit (S : BundleSequence Plank.{u} 1) : Prop :=
  ∀ᶠ t : ℕ in cofinite, ∃ h, SplitsOn S (slice t) h

private theorem eventually_iso {S T : BundleSequence Plank.{u} 1} (h : S.Isomorphic T) :
    EventuallySplit S ↔ EventuallySplit T := by
  obtain ⟨e,K,hK,he⟩ := h
  have hlocal : ∀ᶠ t : ℕ in cofinite,
      ∀ (hs : ∀ x : slice t, x.val ∉ S.compactSet) (ht : ∀ x : slice t, x.val ∉ T.compactSet),
        SplitsOn S (slice t) hs ↔ SplitsOn T (slice t) ht := by
    filter_upwards [eventually_avoid K hK] with t hk hs ht
    exact split_iso e hs ht (fun x v => he x.val (hk x) (hs x) (ht x) (Fin.last 1) v)
  constructor <;> intro hh
  · filter_upwards [hh, hlocal, eventually_avoid T.compactSet T.isCompact] with t hS hl ht
    obtain ⟨hs,hS⟩ := hS
    exact ⟨ht,(hl hs ht).mp hS⟩
  · filter_upwards [hh, hlocal, eventually_avoid S.compactSet S.isCompact] with t hT hl hs
    obtain ⟨ht,hT⟩ := hT
    exact ⟨hs,(hl hs ht).mpr hT⟩

private theorem eventually_sum {W S T : BundleSequence Plank.{u} 1} (h : W.IsSum S T) :
    EventuallySplit W ↔ EventuallySplit S ∧ EventuallySplit T := by
  obtain ⟨e,K,hK,he⟩ := h
  have hlocal : ∀ᶠ t : ℕ in cofinite,
      ∀ (hw : ∀ x : slice t, x.val ∉ W.compactSet)
        (hs : ∀ x : slice t, x.val ∉ S.compactSet) (ht : ∀ x : slice t, x.val ∉ T.compactSet),
        SplitsOn W (slice t) hw ↔ SplitsOn S (slice t) hs ∧ SplitsOn T (slice t) ht := by
    filter_upwards [eventually_avoid K hK] with t hk hw hs ht
    exact split_sum e hs ht hw (fun x v => he x.val (hk x) (hw x) (hs x) (ht x) (Fin.last 1) v)
  constructor
  · intro hW
    have hh : ∀ᶠ t : ℕ in cofinite,
        (∃ hs, SplitsOn S (slice t) hs) ∧ (∃ ht, SplitsOn T (slice t) ht) := by
      filter_upwards [hW, hlocal, eventually_avoid S.compactSet S.isCompact,
        eventually_avoid T.compactSet T.isCompact] with t hw hl hs ht
      obtain ⟨hw,hW⟩ := hw
      obtain ⟨hS,hT⟩ := (hl hw hs ht).mp hW
      exact ⟨⟨hs,hS⟩,⟨ht,hT⟩⟩
    exact ⟨hh.mono fun _ h => h.1, hh.mono fun _ h => h.2⟩
  · rintro ⟨hS,hT⟩
    filter_upwards [hS, hT, hlocal, eventually_avoid W.compactSet W.isCompact] with t hs ht hl hw
    obtain ⟨hs,hS⟩ := hs
    obtain ⟨ht,hT⟩ := ht
    exact ⟨hw,(hl hw hs ht).mpr ⟨hS,hT⟩⟩

private theorem eventually_elementary {S : BundleSequence Plank.{u} 1} (h : S.IsElementary) :
    EventuallySplit S := by
  obtain ⟨i,e,K,hK,hr,he⟩ := h
  filter_upwards [eventually_avoid S.compactSet S.isCompact, eventually_avoid K hK] with t hs hk
  exact ⟨hs,split_elementary e hr hs (fun x v => he x.val (hk x) (hs x) v)⟩

-- Elementary stabilization preserves eventual splitting in both directions.
private def splitClass : lClasses Plank.{u} 1 → Prop :=
  Quot.lift EventuallySplit (by
    intro S T h
    apply propext
    rcases h with hi | ⟨P,hP,hT⟩
    · exact eventually_iso hi
    · exact (and_iff_left (eventually_elementary hP)).symm.trans (eventually_sum hT).symm)

private lemma splitClass_of_add {a b c : lClasses Plank.{u} 1} (h : lAdd a b c)
    (hc : splitClass c) : splitClass a := by
  obtain ⟨S,T,W,rfl,rfl,rfl,hW⟩ := h
  exact ((eventually_sum hW).mp hc).1

private def includeFirst : Coord 1 →ₗ[ℂ] Coord 2 where
  toFun v := ![v 0, 0]
  map_add' v w := by ext i; fin_cases i <;> simp
  map_smul' c v := by ext i; fin_cases i <;> simp

private def projectSecond : Coord 2 →ₗ[ℂ] Coord 1 where
  toFun v _ := v 1
  map_add' v w := rfl
  map_smul' c v := rfl

private lemma include_continuous : Continuous includeFirst := by
  apply continuous_pi
  intro i
  fin_cases i
  · exact continuous_apply 0
  · exact continuous_const

private lemma project_continuous : Continuous projectSecond := by
  apply continuous_pi
  intro i
  exact continuous_apply 1

private lemma include_chart (z : ℂ) (v : Coord 1) :
    (shear z).symm (includeFirst v) = includeFirst v := by
  ext i
  fin_cases i <;> simp [includeFirst, shear]

private lemma project_chart (z : ℂ) (v : Coord 2) :
    projectSecond ((shear z).symm v) = projectSecond v := by
  ext i
  rfl

private lemma include_global :
    @Continuous (trivial 1 : ComplexBundle Plank.{u}).Total middle.Total
      (trivial 1).topology middle.topology
      (fun p => ⟨p.1, includeFirst p.2⟩) := by
  letI : TopologicalSpace (Σ _ : Plank.{u}, Coord 2) := gluedTopology chartSet middleLin
  apply continuous_glued chartSet (fun _ _ => LinearEquiv.refl ℂ (Coord 1))
  intro i
  have h := (chartMap_continuous chartSet middleLin i).comp
    (continuous_id.prodMap include_continuous)
  convert h using 2
  funext p
  change (⟨p.1.val, includeFirst p.2⟩ : (Σ _ : Plank.{u}, Coord 2)) =
    ⟨p.1.val, (middleLin i p.1.val).symm (includeFirst p.2)⟩
  rw [middleLin, include_chart]

private lemma project_global :
    @Continuous (middle : ComplexBundle Plank.{u}).Total (trivial 1).Total
      middle.topology (trivial 1).topology
      (fun p => ⟨p.1, projectSecond p.2⟩) := by
  let L := fun (_ : Bool) (_ : Plank.{u}) => LinearEquiv.refl ℂ (Coord 1)
  letI : TopologicalSpace (Σ _ : Plank.{u}, Coord 1) := gluedTopology chartSet L
  apply continuous_glued chartSet middleLin
  intro i
  have h := (chartMap_continuous chartSet L i).comp
    (continuous_id.prodMap project_continuous)
  convert h using 2
  funext p
  change (⟨p.1.val, projectSecond ((middleLin i p.1.val).symm p.2)⟩ :
    (Σ _ : Plank.{u}, Coord 1)) = ⟨p.1.val, projectSecond p.2⟩
  rw [middleLin, project_chart]

-- Inclusion into the first coordinate and projection onto the second
-- coordinate descend through the shear transition.
private def badBundles : Fin 3 → ComplexBundle Plank.{u} :=
  ![trivial 1, middle, trivial 1]

private def badDifferential (i : Fin 2) (x : ↥(∅ : Set Plank.{u})ᶜ) :
    (badBundles i.castSucc).Fiber x.val →ₗ[ℂ] (badBundles i.succ).Fiber x.val :=
  Fin.cases (motive := fun j =>
    (badBundles j.castSucc).Fiber x.val →ₗ[ℂ] (badBundles j.succ).Fiber x.val)
    includeFirst (fun j => Fin.cases projectSecond (fun k => Fin.elim0 k) j) i

private lemma bad_continuous (i : Fin 2) :
    ComplexBundle.ContinuousOnTotal (badDifferential.{u} i) := by
  fin_cases i
  · exact CMap.to_continuousOnTotal (E := trivial 1) (F := middle)
      (U := (∅ : Set Plank.{u})ᶜ) (f := fun _ => includeFirst)
      (CMap.of_global (E := trivial 1) (F := middle) (fun _ v => includeFirst v) include_global)
  · exact CMap.to_continuousOnTotal (E := middle) (F := trivial 1)
      (U := (∅ : Set Plank.{u})ᶜ) (f := fun _ => projectSecond)
      (CMap.of_global (E := middle) (F := trivial 1) (fun _ v => projectSecond v) project_global)

private def badSequence : BundleSequence Plank.{u} 1 where
  bundle := badBundles
  compactSet := ∅
  isCompact := isCompact_empty
  differential := badDifferential
  continuous_differential := bad_continuous
  injective_first := by
    intro x v w h
    change includeFirst v = includeFirst w at h
    have hv := congrFun h 0
    funext i
    fin_cases i
    exact hv
  exact_middle := by
    intro i x
    fin_cases i
    change Function.Exact includeFirst projectSecond
    intro v
    constructor
    · intro hv
      have h₁ : v 1 = 0 := congrFun hv 0
      refine ⟨fun _ => v 0, ?_⟩
      ext j
      fin_cases j
      · rfl
      · exact h₁.symm
    · rintro ⟨w,rfl⟩
      rfl
  surjective_last := by
    intro x v
    change Coord 1 at v
    change ∃ w : Coord 2, projectSecond w = v
    refine ⟨![0,v 0], ?_⟩
    funext i
    fin_cases i
    rfl

private lemma coord_zero_eq (v w : Coord 0) : v = w :=
  funext fun i => Fin.elim0 i

private def zeroSequence : BundleSequence Plank.{u} 1 where
  bundle _ := trivial 0
  compactSet := ∅
  isCompact := isCompact_empty
  differential _ _ := 0
  continuous_differential _ := CMap.zero.to_continuousOnTotal
  injective_first _ _ _ _ := coord_zero_eq _ _
  exact_middle _ _ := by
    intro v
    constructor
    · intro _
      exact ⟨0,coord_zero_eq _ _⟩
    · intro _
      rfl
  surjective_last _ v := ⟨0,coord_zero_eq _ v⟩

private theorem eventually_zero : EventuallySplit (zeroSequence.{u}) :=
  Eventually.of_forall fun _ => ⟨(fun _ => notMem_empty _),
    fun _ _ => 0, CMap.zero, fun _ _ => coord_zero_eq _ _⟩

private def rowPoint (t n : ℕ) (a : OnePoint Columns.{u}) : slice t :=
  ⟨⟨((a, ↑n),t),Or.inr (OnePoint.coe_ne_infty n)⟩,rfl⟩

private def colPoint (t : ℕ) (a : Columns.{u}) (n : OnePoint ℕ) : slice t :=
  ⟨⟨((↑a,n),t),Or.inl (OnePoint.coe_ne_infty a)⟩,rfl⟩

private lemma rowPoint_continuous (t n : ℕ) :
    Continuous (rowPoint.{u} t n) :=
  (((continuous_id.prodMk continuous_const).prodMk continuous_const).subtype_mk _).subtype_mk _

private lemma colPoint_continuous (t : ℕ) (a : Columns.{u}) :
    Continuous (colPoint t a) :=
  (((continuous_const.prodMk continuous_id).prodMk continuous_const).subtype_mk _).subtype_mk _

private def unitCoord : Coord 1 := fun _ => 1

private lemma unit_chart_continuous {Y : Type*} [TopologicalSpace Y]
    (i : Bool) (p : Y → (chartSet i : Set Plank.{u})) (hp : Continuous p) :
    @Continuous Y (trivial 1 : ComplexBundle Plank.{u}).Total _ (trivial 1).topology
      (fun y => ⟨(p y).val, unitCoord⟩) := by
  let L := fun (_ : Bool) (_ : Plank.{u}) => LinearEquiv.refl ℂ (Coord 1)
  have hc : Continuous (fun _ : Y => unitCoord) := continuous_const
  exact @Continuous.comp _ _ _ _ _ (trivial 1).topology _ _
    (chartMap_continuous chartSet L i) (hp.prodMk hc)

private lemma eval_unit_continuous {Y : Type*} [TopologicalSpace Y] {t : ℕ}
    (f : FiberMap (slice t : Set Plank.{u}) (trivial 1) middle) (hf : CMap f)
    (i : Bool) (p : Y → (slice t : Set Plank.{u})) (hp : Continuous p)
    (hi : ∀ y, (p y).val ∈ chartSet i) :
    @Continuous Y (middle : ComplexBundle Plank.{u}).Total _ middle.topology
      (fun y => ⟨(p y).val, f (p y) unitCoord⟩) := by
  let T₁ := (trivial 1 : ComplexBundle Plank.{u}).topology
  let T₂ := (middle : ComplexBundle Plank.{u}).topology
  let T₁s := TopologicalSpace.induced
    (Subtype.val : (trivial 1 : ComplexBundle Plank.{u}).TotalOn (slice t) → (trivial 1).Total) T₁
  let T₂s := TopologicalSpace.induced
    (Subtype.val : (middle : ComplexBundle Plank.{u}).TotalOn (slice t) → middle.Total) T₂
  have hbase : Continuous (fun y => (⟨(p y).val, hi y⟩ : chartSet i)) :=
    (continuous_subtype_val.comp hp).subtype_mk hi
  have hinput := unit_chart_continuous i _ hbase
  have hsource : @Continuous Y ((trivial 1 : ComplexBundle Plank.{u}).TotalOn (slice t)) _ T₁s
      (fun y => ⟨⟨(p y).val, unitCoord⟩, (p y).property⟩) :=
    @Continuous.subtype_mk _ _ T₁ _ _ _ hinput (fun y => (p y).property)
  have hval : @Continuous ((middle : ComplexBundle Plank.{u}).TotalOn (slice t))
      middle.Total T₂s T₂ Subtype.val :=
    @continuous_subtype_val _ T₂ _
  exact @Continuous.comp _ _ _ _ T₂s T₂ _ _ hval
    (@Continuous.comp _ _ _ _ T₁s T₂s _ _ hf hsource)

private lemma middle_coordinate_continuous {Y : Type*} [TopologicalSpace Y]
    (i : Bool) (q : Y → (middle : ComplexBundle Plank.{u}).Total)
    (hq : @Continuous Y (middle : ComplexBundle Plank.{u}).Total _ middle.topology q)
    (hi : ∀ y, (q y).1 ∈ chartSet i) :
    Continuous (fun y => middleLin i (q y).1 (q y).2 0) := by
  let T₂ := (middle : ComplexBundle Plank.{u}).topology
  let T₂c := TopologicalSpace.induced
    (Subtype.val : (middle : ComplexBundle Plank.{u}).TotalOn (chartSet i) → middle.Total) T₂
  have hsub : @Continuous Y ((middle : ComplexBundle Plank.{u}).TotalOn (chartSet i)) _ T₂c
      (fun y => ⟨q y, hi y⟩) :=
    @Continuous.subtype_mk _ _ T₂ _ _ _ hq hi
  have hchart : Continuous (fun y => ((⟨(q y).1, hi y⟩ : chartSet i),
      middleLin i (q y).1 (q y).2)) :=
    @Continuous.comp _ _ _ _ T₂c _ _ _
      (chartHomeo chartSet middleLin chart_open middle_change i).symm.continuous hsub
  exact (continuous_apply (0 : Fin 2)).comp hchart.snd

private lemma section_coordinate_continuous {Y : Type*} [TopologicalSpace Y] {t : ℕ}
    (f : FiberMap (slice t : Set Plank.{u}) (trivial 1) middle) (hf : CMap f)
    (i : Bool) (p : Y → (slice t : Set Plank.{u})) (hp : Continuous p)
    (hi : ∀ y, (p y).val ∈ chartSet i) :
    Continuous (fun y => middleLin i (p y).val (f (p y) (fun _ => 1)) 0) :=
  middle_coordinate_continuous i (fun y => ⟨(p y).val, f (p y) unitCoord⟩)
    (eval_unit_continuous f hf i p hp hi) hi

-- Evaluate a putative right inverse on the constant unit section.
private theorem bad_never_splits (t : ℕ) (h : ∀ x : (slice t : Set Plank.{u}),
    x.val ∉ (badSequence.{u}).compactSet) :
    ¬ SplitsOn badSequence (slice t) h := by
  rintro ⟨f,hf,hs⟩
  change FiberMap (slice t) (trivial 1) middle at f
  have hs' (x : (slice t : Set Plank.{u})) : f x (fun _ => 1) 1 = 1 := by
    have hp := hs x (fun _ => 1)
    change projectSecond (f x (fun _ => 1)) = (fun _ : Fin 1 => 1) at hp
    exact congrFun hp 0
  let row (n : ℕ) (a : OnePoint Columns.{u}) :=
    middleLin false (rowPoint t n a).val (f (rowPoint t n a) (fun _ => 1)) 0
  let col (a : Columns.{u}) (n : OnePoint ℕ) :=
    middleLin true (colPoint t a n).val (f (colPoint t a n) (fun _ => 1)) 0
  refine no_split_scalars row col ?_ ?_ ?_
  · intro n
    exact section_coordinate_continuous f hf false _ (rowPoint_continuous t n)
      (fun _ => OnePoint.coe_ne_infty n)
  · intro a
    exact section_coordinate_continuous f hf true _ (colPoint_continuous t a)
      (fun _ => OnePoint.coe_ne_infty a)
  · intro a n
    let x := rowPoint t n (a : OnePoint Columns.{u})
    have hx : colPoint t a (n : OnePoint ℕ) = x := rfl
    have htrans : transition x.val = if a.1 then (n : ℂ) else 0 := rfl
    change middleLin true _ _ 0 - middleLin false _ _ 0 = _
    rw [hx]
    change f x (fun _ => 1) 0 + transition x.val * f x (fun _ => 1) 1 -
      (f x (fun _ => 1) 0 + 0 * f x (fun _ => 1) 1) = _
    rw [hs', htrans, mul_one, zero_mul, add_zero, add_sub_cancel_left]

private theorem not_eventually_bad : ¬ EventuallySplit (badSequence.{u}) := by
  intro h
  obtain ⟨t,ht,hs⟩ := Filter.Eventually.exists h
  exact bad_never_splits t ht hs

end
end Mo281718
end OMA

open OMA.Mo281718

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_281718.main) := by
  intro h
  obtain ⟨e,he⟩ := h Plank 1
  let a := Quot.mk BundleSequence.Stabilizes badSequence
  let c := Quot.mk BundleSequence.Stabilizes zeroSequence
  -- A group would allow the nonsplit class to be a summand of the split class.
  let b := e.symm (e c - e a)
  have hsum : lAdd a b c := (he a b c).mpr (by
    rw [show e b = e c - e a from e.apply_symm_apply _]
    abel)
  exact not_eventually_bad (splitClass_of_add hsum eventually_zero)

end
