import OMAStatements.S_mo_497722
import Mathlib

/- Lines 5-2750 below are adapted from proofs/mo-498625.lean and statements/mo-498625.lean of the Left to Solve repository (Apache License 2.0), proof by GitHub account evnsnclr (PR 250225; statement PR 246615). Changes: namespaces renamed; omitted are the donor statement's IsConnectedBySphereTests, IsConnectedByPLSphereTests and main, the proof's header comment, and its OMA.solution; the code is otherwise unchanged. -/
namespace OMA.Mo497722.Donor
/-- The geometric realization in barycentric coordinates on the vertex set. -/
def realization {m : ℕ} (T : AbstractSimplicialComplex (Fin m)) :
    Set (Fin m → ℝ) :=
  { x | x ∈ stdSimplex ℝ (Fin m) ∧ ∃ s ∈ T.faces, ∀ v ∉ s, x v = 0 }

abbrev Ambient (n : ℕ) := EuclideanSpace ℝ (Fin n)

abbrev SphereTriangulation {m : ℕ} (n : ℕ) (T : AbstractSimplicialComplex (Fin m)) :=
  ↥(realization T) ≃ₜ ↥(Metric.sphere (0 : Ambient n) 1)

def IsPLSphere {m : ℕ} (n : ℕ) (T : AbstractSimplicialComplex (Fin m)) : Prop :=
  ∃ (G : Geometry.SimplicialComplex ℝ (Fin (n + 1) → ℝ))
    (p : Fin m ↪ (Fin (n + 1) → ℝ)),
    G.faces = (fun s : Finset (Fin m) => s.map p) '' T.faces ∧
    G.space = { x | x ∈ stdSimplex ℝ (Fin (n + 1)) ∧ ∃ a, x a = 0 } ∧
    ∀ s ∈ G.faces, ∃ a : Fin (n + 1), ∀ x ∈ s, x a = 0

/-- The ball homeomorphism carries the embedded realization of T onto its entire boundary. -/
def TriangulatesBallWithBoundary {m l : ℕ} (n : ℕ)
    (T : AbstractSimplicialComplex (Fin m)) (U : AbstractSimplicialComplex (Fin l))
    (e : SphereTriangulation n T) (j : Fin m ↪ Fin l) : Prop :=
  (∀ s ∈ T.faces, s.map j ∈ U.faces) ∧
  ∃ h : ↥(realization U) ≃ₜ ↥(Metric.closedBall (0 : Ambient n) 1),
    ∀ y : realization U, (h y : Ambient n) ∈ Metric.sphere (0 : Ambient n) 1 ↔
      ∃ x : realization T,
        y.val = Function.extend j x.val 0 ∧ (h y : Ambient n) = (e x : Ambient n)

def IsSimplicialMap {V W : Type*} (T : AbstractSimplicialComplex V)
    (C : AbstractSimplicialComplex W) (f : V → W) : Prop := by
  classical
  exact ∀ s ∈ T.faces, s.image f ∈ C.faces

def ExtendsOverBall {m : ℕ} {V : Type*} (n : ℕ)
    (T : AbstractSimplicialComplex (Fin m)) (C : AbstractSimplicialComplex V)
    (e : SphereTriangulation n T) (f : Fin m → V) : Prop :=
  ∃ (l : ℕ) (U : AbstractSimplicialComplex (Fin l)) (j : Fin m ↪ Fin l) (g : Fin l → V),
    TriangulatesBallWithBoundary n T U e j ∧ IsSimplicialMap U C g ∧
    ∀ v : Fin m, g (j v) = f v

open scoped BigOperators

noncomputable section

variable {ι κ : Type*} [Fintype ι] [Fintype κ]

private def poly (K : AbstractSimplicialComplex ι) : Set (ι → ℝ) :=
  {x | x ∈ stdSimplex ℝ ι ∧ ∃ s ∈ K.faces, ∀ v ∉ s, x v = 0}

private def posSupport (x : ι → ℝ) : Finset ι := by
  classical
  exact Finset.univ.filter fun v => 0 < x v

private theorem mem_posSupport {x : ι → ℝ} {v : ι} :
    v ∈ posSupport x ↔ 0 < x v := by
  classical
  simp [posSupport]

private theorem posSupport_nonempty {x : ι → ℝ} (h : x ∈ stdSimplex ℝ ι) :
    (posSupport x).Nonempty := by
  classical
  by_contra hn
  have hz : ∀ v, x v = 0 := fun v =>
    le_antisymm (le_of_not_gt (fun hp => hn ⟨v, mem_posSupport.mpr hp⟩)) (h.1 v)
  have hs := h.2
  simp [hz] at hs

private theorem mem_poly_iff (K : AbstractSimplicialComplex ι) {x : ι → ℝ} :
    x ∈ poly K ↔ x ∈ stdSimplex ℝ ι ∧ posSupport x ∈ K.faces := by
  constructor
  · rintro ⟨hx, s, hs, hzero⟩
    refine ⟨hx, (K.isRelLowerSet_faces hs).2 ?_ (posSupport_nonempty hx)⟩
    intro v hv
    by_contra hn
    exact (ne_of_gt (mem_posSupport.mp hv)) (hzero v hn)
  · rintro ⟨hx, hs⟩
    exact ⟨hx, _, hs, fun v hv => le_antisymm
      (le_of_not_gt (fun hp => hv (mem_posSupport.mpr hp))) (hx.1 v)⟩

private theorem compact_poly (K : AbstractSimplicialComplex ι) : IsCompact (poly K) := by
  classical
  have hEq : poly K =
      ⋃ s ∈ K.faces, (stdSimplex ℝ ι ∩ ⋂ v ∈ (s : Set ι)ᶜ, {x : ι → ℝ | x v = 0}) := by
    ext x
    simp only [poly, Set.mem_setOf_eq, Set.mem_iUnion, Set.mem_inter_iff, Set.mem_iInter,
      Set.mem_compl_iff, Finset.mem_coe]
    exact ⟨fun ⟨hx, s, hs, hp⟩ => ⟨s, hs, hx, hp⟩,
      fun ⟨s, hs, hx, hp⟩ => ⟨hx, s, hs, hp⟩⟩
  rw [hEq]
  apply (Set.toFinite K.faces).isCompact_biUnion
  intro s hs
  exact (isCompact_stdSimplex ℝ ι).inter_right
    (isClosed_iInter fun v => isClosed_iInter fun _ => isClosed_eq (continuous_apply v) continuous_const)

private def pushCoords (f : ι → κ) (x : ι → ℝ) (v : κ) : ℝ := by
  classical
  exact ∑ u ∈ Finset.univ.filter (fun u => f u = v), x u

private theorem pushCoords_nonneg (f : ι → κ) {x : ι → ℝ} (h : ∀ u, 0 ≤ x u) (v : κ) :
    0 ≤ pushCoords f x v :=
  Finset.sum_nonneg fun u _ => h u

private theorem sum_pushCoords (f : ι → κ) (x : ι → ℝ) :
    ∑ v, pushCoords f x v = ∑ u, x u := by
  classical
  exact Finset.sum_fiberwise Finset.univ f x

private theorem pushCoords_pos_iff (f : ι → κ) {x : ι → ℝ} (h : ∀ u, 0 ≤ x u) (v : κ) :
    0 < pushCoords f x v ↔ ∃ u, f u = v ∧ 0 < x u := by
  classical
  constructor
  · intro hp
    by_contra! hn
    have hzero : pushCoords f x v = 0 := by
      apply Finset.sum_eq_zero
      intro u hu
      exact le_antisymm (hn u (Finset.mem_filter.mp hu).2) (h u)
    exact hp.ne' hzero
  · rintro ⟨u, rfl, hu⟩
    apply hu.trans_le
    exact Finset.single_le_sum (fun a _ => h a) (Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩)

private theorem pushCoords_support (f : ι → κ) {x : ι → ℝ} (h : ∀ u, 0 ≤ x u) :
    posSupport (pushCoords f x) = @Finset.image ι κ (Classical.decEq κ) f (posSupport x) := by
  classical
  ext v
  simp only [mem_posSupport, pushCoords_pos_iff f h, Finset.mem_image]
  exact exists_congr fun u => and_comm

private theorem continuous_pushCoords (f : ι → κ) : Continuous (pushCoords f) := by
  classical
  apply continuous_pi
  intro v
  exact continuous_finset_sum _ fun u _ => continuous_apply u

private def polyMap {K : AbstractSimplicialComplex ι} {L : AbstractSimplicialComplex κ}
    {f : ι → κ} (h : IsSimplicialMap K L f) (x : poly K) : poly L := by
  refine ⟨pushCoords f x.val, (mem_poly_iff L).mpr ⟨?_, ?_⟩⟩
  · exact ⟨pushCoords_nonneg f x.property.1.1, (sum_pushCoords f x.val).trans x.property.1.2⟩
  · rw [pushCoords_support f x.property.1.1]
    exact h _ ((mem_poly_iff K).mp x.property).2

private theorem continuous_polyMap {K : AbstractSimplicialComplex ι} {L : AbstractSimplicialComplex κ}
    {f : ι → κ} (h : IsSimplicialMap K L f) : Continuous (polyMap h) :=
  ((continuous_pushCoords f).comp continuous_subtype_val).subtype_mk _

private theorem pushCoords_embedding (j : ι ↪ κ) (x : ι → ℝ) :
    pushCoords j x = Function.extend j x 0 := by
  classical
  funext v
  by_cases hv : ∃ u, j u = v
  · obtain ⟨u, rfl⟩ := hv
    rw [j.injective.extend_apply]
    have hfilter : Finset.univ.filter (fun w => j w = j u) = {u} := by
      ext w
      simp [j.injective.eq_iff]
    change (∑ w ∈ Finset.univ.filter (fun w => j w = j u), x w) = x u
    rw [hfilter, Finset.sum_singleton]
  · rw [Function.extend_apply' _ _ _ hv]
    apply Finset.sum_eq_zero
    intro u hu
    exact (hv ⟨u, (Finset.mem_filter.mp hu).2⟩).elim

private theorem pushCoords_comp {η : Type*} [Fintype η] (f : ι → κ) (g : κ → η) (x : ι → ℝ) :
    pushCoords g (pushCoords f x) = pushCoords (g ∘ f) x := by
  classical
  funext v
  simpa only [pushCoords, Finset.mem_filter, Finset.mem_univ, true_and, Function.comp_apply] using
    Finset.sum_fiberwise_eq_sum_filter Finset.univ (Finset.univ.filter fun w => g w = v) f x

private abbrev Sphere (n : ℕ) := ↥(Metric.sphere (0 : Ambient n) 1)

private abbrev Ball (n : ℕ) := ↥(Metric.closedBall (0 : Ambient n) 1)

private def intoBall {n : ℕ} (z : Sphere n) : Ball n :=
  ⟨z.val, Metric.sphere_subset_closedBall z.property⟩

private def fillsContinuously {n m : ℕ} (T : AbstractSimplicialComplex (Fin m))
    (C : AbstractSimplicialComplex κ) (e : SphereTriangulation n T) {f : Fin m → κ}
    (hf : IsSimplicialMap T C f) : Prop :=
  ∃ F : Ball n → poly C, Continuous F ∧
    ∀ x : realization T, F (intoBall (e x)) = polyMap hf x

private theorem extends_continuously {n m : ℕ} (T : AbstractSimplicialComplex (Fin m))
    (C : AbstractSimplicialComplex κ) (e : SphereTriangulation n T) {f : Fin m → κ}
    (hf : IsSimplicialMap T C f) (hext : ExtendsOverBall n T C e f) :
    fillsContinuously T C e hf := by
  obtain ⟨l, U, j, g, ⟨hj, h, hh⟩, hg, hgj⟩ := hext
  refine ⟨polyMap hg ∘ h.symm, (continuous_polyMap hg).comp h.symm.continuous, ?_⟩
  have hj' : IsSimplicialMap T U j := by
    classical
    intro s hs
    have heq : @Finset.image (Fin m) (Fin l)
        (fun a b => Classical.propDecidable (a = b)) j s = s.map j := by
      ext v
      simp
    exact heq.symm ▸ hj s hs
  intro x
  let y : realization U := polyMap hj' x
  have hy : y.val = Function.extend j x.val 0 := pushCoords_embedding j x.val
  have hSphere : (h (h.symm (intoBall (e x))) : Ambient n) ∈
      Metric.sphere 0 1 := by
    rw [h.apply_symm_apply]
    exact (e x).property
  obtain ⟨x', hx', hxe⟩ := (hh _).mp hSphere
  rw [h.apply_symm_apply] at hxe
  have he' : e x = e x' := Subtype.ext hxe
  have hxy : h.symm (intoBall (e x)) = y := by
    apply Subtype.ext
    exact hx'.trans (by rw [← e.injective he']; exact hy.symm)
  apply Subtype.ext
  change pushCoords g (h.symm (intoBall (e x))).val = pushCoords f x.val
  rw [hxy]
  change pushCoords g (pushCoords j x.val) = pushCoords f x.val
  rw [pushCoords_comp]
  congr 1
  funext v
  exact hgj v

private def uniformCoords (s : Finset ι) (v : ι) : ℝ := by
  classical
  exact if v ∈ s then (s.card : ℝ)⁻¹ else 0

private theorem uniformCoords_pos {s : Finset ι} {v : ι} (hv : v ∈ s) :
    0 < uniformCoords s v := by
  classical
  simp [uniformCoords, hv, Finset.card_pos.mpr ⟨v, hv⟩]

private theorem uniformCoords_mem {K : AbstractSimplicialComplex ι} {s : Finset ι} (hs : s ∈ K.faces) :
    uniformCoords s ∈ poly K := by
  classical
  have hcard : (s.card : ℝ) ≠ 0 := by
    exact_mod_cast (K.isRelLowerSet_faces hs).1.card_ne_zero
  refine ⟨⟨fun v => ?_, ?_⟩, s, hs, fun v hv => ?_⟩
  · by_cases hv : v ∈ s <;> simp [uniformCoords, hv, inv_nonneg]
  · change (∑ v, if v ∈ s then (s.card : ℝ)⁻¹ else 0) = 1
    rw [← Finset.sum_filter]
    simp [Finset.filter_mem_eq_inter, hcard, nsmul_eq_mul]
  · simp [uniformCoords, hv]

private theorem simplicial_of_star {K : AbstractSimplicialComplex ι}
    {C : AbstractSimplicialComplex κ} (f : ι → κ) (F : poly K → poly C)
    (hstar : ∀ (x : poly K) v, 0 < x.val v → 0 < (F x).val (f v)) :
    IsSimplicialMap K C f := by
  classical
  intro s hs
  let x : poly K := ⟨uniformCoords s, uniformCoords_mem hs⟩
  refine (C.isRelLowerSet_faces ((mem_poly_iff C).mp (F x).property).2).2 ?_ ?_
  · intro w hw
    obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hw
    exact mem_posSupport.mpr (hstar x v (uniformCoords_pos hv))
  · exact Finset.image_nonempty.mpr (K.isRelLowerSet_faces hs).1

private theorem spheremem_iff {n : ℕ} {z : Ambient n} :
    z ∈ Metric.sphere (0 : Ambient n) 1 ↔ ‖z‖ = 1 := by
  rw [Metric.mem_sphere, dist_zero_right]

private theorem ballmem_iff {n : ℕ} {z : Ambient n} :
    z ∈ Metric.closedBall (0 : Ambient n) 1 ↔ ‖z‖ ≤ 1 := by
  rw [Metric.mem_closedBall, dist_zero_right]

private def interpolate {C : AbstractSimplicialComplex κ} (p q : poly C)
    (t : ℝ) (ht₀ : 0 ≤ t) (ht₁ : t ≤ 1)
    (h : ∀ v, 0 < p.val v → 0 < q.val v) : poly C := by
  refine ⟨(1 - t) • p.val + t • q.val, ?_⟩
  obtain ⟨hq, s, hs, hs₀⟩ := q.property
  refine ⟨convex_stdSimplex ℝ κ p.property.1 hq (sub_nonneg.mpr ht₁) ht₀ (by ring),
    s, hs, fun v hv => ?_⟩
  have hqz : q.val v = 0 := hs₀ v hv
  have hpz : p.val v = 0 := le_antisymm
    (le_of_not_gt fun hp => (ne_of_gt (h v hp)) hqz) (p.property.1.1 v)
  simp [hpz, hqz]

private def glueClosed {X Y : Type*} [TopologicalSpace X] {A B : Set X}
    (hcover : A ∪ B = Set.univ) (F : A → Y) (G : B → Y) (x : X) : Y := by
  classical
  exact if hx : x ∈ A then F ⟨x, hx⟩ else G ⟨x, (hcover.symm ▸ Set.mem_univ x).resolve_left hx⟩

private theorem glueClosed_left {X Y : Type*} [TopologicalSpace X] {A B : Set X}
    (hcover : A ∪ B = Set.univ) (F : A → Y) (G : B → Y) (x : A) :
    glueClosed hcover F G x.val = F x := by
  simp [glueClosed, x.property]

private theorem glueClosed_right {X Y : Type*} [TopologicalSpace X] {A B : Set X}
    (hcover : A ∪ B = Set.univ) (F : A → Y) (G : B → Y)
    (h : ∀ (a : A) (b : B), a.val = b.val → F a = G b) (x : B) :
    glueClosed hcover F G x.val = G x := by
  classical
  by_cases hx : x.val ∈ A
  · simpa only [glueClosed, dif_pos hx] using h ⟨x.val, hx⟩ x rfl
  · simp [glueClosed, hx]

private theorem continuous_glueClosed {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    {A B : Set X} (hA : IsClosed A) (hB : IsClosed B)
    (hcover : A ∪ B = Set.univ) {F : A → Y} {G : B → Y}
    (hF : Continuous F) (hG : Continuous G)
    (h : ∀ (a : A) (b : B), a.val = b.val → F a = G b) :
    Continuous (glueClosed hcover F G) := by
  rw [← continuousOn_univ, ← hcover]
  apply ContinuousOn.union_of_isClosed _ _ hA hB
  · rw [continuousOn_iff_continuous_restrict]
    convert hF using 1
    funext x
    exact glueClosed_left hcover F G x
  · rw [continuousOn_iff_continuous_restrict]
    convert hG using 1
    funext x
    exact glueClosed_right hcover F G h x

private theorem fill_of_approx {n : ℕ} {C : AbstractSimplicialComplex κ}
    (p q : Sphere n → poly C) (hp : Continuous p) (hq : Continuous q)
    (hs : ∀ z v, 0 < (p z).val v → 0 < (q z).val v)
    (F : Ball n → poly C) (hF : Continuous F) (heq : ∀ z, F (intoBall z) = p z) :
    ∃ G : Ball n → poly C, Continuous G ∧ ∀ z, G (intoBall z) = q z := by
  let A : Set (Ball n) := {z | ‖z.val‖ ≤ 1 / 2}
  let B : Set (Ball n) := {z | 1 / 2 ≤ ‖z.val‖}
  have hcover : A ∪ B = Set.univ := by
    ext z
    exact iff_true_intro (le_total ‖z.val‖ (1 / 2))
  let inner : A → Ball n := fun z =>
    ⟨(2 : ℝ) • z.val.val, ballmem_iff.mpr (by
      rw [norm_smul, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
      have hz := z.property
      change ‖z.val.val‖ ≤ 1 / 2 at hz
      linarith)⟩
  let radial : B → Sphere n := fun z =>
    ⟨‖z.val.val‖⁻¹ • z.val.val, spheremem_iff.mpr (by
      have hz := z.property
      change 1 / 2 ≤ ‖z.val.val‖ at hz
      have hpos : 0 < ‖z.val.val‖ := by linarith
      rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hpos.le), inv_mul_cancel₀ hpos.ne'])⟩
  let t : B → ℝ := fun z => 2 * ‖z.val.val‖ - 1
  let outer : B → poly C := fun z =>
    interpolate (p (radial z)) (q (radial z)) (t z)
      (by have hz := z.property; change 1 / 2 ≤ ‖z.val.val‖ at hz; dsimp [t]; linarith)
      (by have hz := ballmem_iff.mp z.val.property; dsimp [t]; linarith) (hs (radial z))
  have hcval {D : Set (Ball n)} : Continuous fun z : D => z.val.val :=
    continuous_subtype_val.comp continuous_subtype_val
  have hcinner : Continuous inner := by
    apply Continuous.subtype_mk
    exact (continuous_const (y := (2 : ℝ))).smul (hcval (D := A))
  have hcradial : Continuous radial := by
    apply Continuous.subtype_mk
    have hinv : Continuous fun z : B => ‖z.val.val‖⁻¹ := by
      apply (hcval (D := B)).norm.inv₀
      intro z
      have hz := z.property
      change 1 / 2 ≤ ‖z.val.val‖ at hz
      linarith
    exact hinv.smul (hcval (D := B))
  have hct : Continuous t := (continuous_const.mul hcval.norm).sub continuous_const
  have hcouter : Continuous outer := by
    apply Continuous.subtype_mk
    exact ((continuous_const.sub hct).smul
      (continuous_subtype_val.comp (hp.comp hcradial))).add
      (hct.smul (continuous_subtype_val.comp (hq.comp hcradial)))
  have hagree : ∀ (a : A) (b : B), a.val = b.val → F (inner a) = outer b := by
    intro a b hab
    have ha := a.property
    change ‖a.val.val‖ ≤ 1 / 2 at ha
    rw [hab] at ha
    have hb := b.property
    change 1 / 2 ≤ ‖b.val.val‖ at hb
    have hr := le_antisymm ha hb
    have hit : inner a = intoBall (radial b) := by
      apply Subtype.ext
      change (2 : ℝ) • a.val.val = ‖b.val.val‖⁻¹ • b.val.val
      rw [hab, hr]
      norm_num
    rw [hit, heq]
    apply Subtype.ext
    change (p (radial b)).val =
        (1 - t b) • (p (radial b)).val + t b • (q (radial b)).val
    have ht : t b = 0 := by dsimp [t]; rw [hr]; norm_num
    simp [ht]
  refine ⟨glueClosed hcover (F ∘ inner) outer,
    continuous_glueClosed (isClosed_le continuous_subtype_val.norm continuous_const)
      (isClosed_le continuous_const continuous_subtype_val.norm) hcover
      (hF.comp hcinner) hcouter hagree, ?_⟩
  intro z
  have hz : ‖z.val‖ = 1 := spheremem_iff.mp z.property
  let b : B := ⟨intoBall z, by change (1 / 2 : ℝ) ≤ ‖z.val‖; rw [hz]; norm_num⟩
  change glueClosed hcover (F ∘ inner) outer b.val = q z
  rw [glueClosed_right hcover (F ∘ inner) outer hagree b]
  have hrad : radial b = z := by
    apply Subtype.ext
    change ‖z.val‖⁻¹ • z.val = z.val
    simp [hz]
  have ht : t b = 1 := by change 2 * ‖z.val‖ - 1 = 1; rw [hz]; norm_num
  apply Subtype.ext
  change (1 - t b) • (p (radial b)).val + t b • (q (radial b)).val = (q z).val
  simp [ht, hrad]

private def vertex (K : AbstractSimplicialComplex ι) (v : ι) : poly K :=
  ⟨uniformCoords {v}, uniformCoords_mem (K.singleton_mem v)⟩

private def coneTail {m : ℕ} (s : Finset (Fin (m + 1))) : Finset (Fin m) :=
  Finset.univ.filter fun v => v.succ ∈ s

private theorem mem_coneTail {m : ℕ} {s : Finset (Fin (m + 1))} {v : Fin m} :
    v ∈ coneTail s ↔ v.succ ∈ s := by simp [coneTail]

private def coneComplex {m : ℕ} (T : AbstractSimplicialComplex (Fin m)) :
    AbstractSimplicialComplex (Fin (m + 1)) where
  faces := {s | s.Nonempty ∧ (coneTail s = ∅ ∨ coneTail s ∈ T.faces)}
  isRelLowerSet_faces := by
    rintro s ⟨hs, htail⟩
    refine ⟨hs, ?_⟩
    intro t hts ht
    refine ⟨ht, ?_⟩
    have hsub : coneTail t ⊆ coneTail s := fun v hv => mem_coneTail.mpr (hts (mem_coneTail.mp hv))
    by_cases hn : coneTail t = ∅
    · exact Or.inl hn
    · refine Or.inr ?_
      rcases htail with hempty | hface
      · exact (hn (Finset.subset_empty.mp (hempty ▸ hsub))).elim
      · exact (T.isRelLowerSet_faces hface).2 hsub (Finset.nonempty_iff_ne_empty.mpr hn)
  singleton_mem := by
    intro v
    refine ⟨Finset.singleton_nonempty _, ?_⟩
    refine Fin.cases ?_ (fun w => ?_) v
    · left
      ext w
      simp [mem_coneTail, Fin.succ_ne_zero]
    · right
      have heq : coneTail {w.succ} = {w} := by
        ext u
        simp [mem_coneTail]
      rw [heq]
      exact T.singleton_mem w

private theorem cone_support {m : ℕ} (z : Fin (m + 1) → ℝ) :
    coneTail (posSupport z) = posSupport (fun v : Fin m => z v.succ) := by
  ext v
  simp [mem_coneTail, mem_posSupport]

private theorem mem_cone_iff {m : ℕ} (T : AbstractSimplicialComplex (Fin m))
    (z : Fin (m + 1) → ℝ) :
    z ∈ realization (coneComplex T) ↔ z ∈ stdSimplex ℝ (Fin (m + 1)) ∧
      (posSupport (fun v : Fin m => z v.succ) = ∅ ∨
        posSupport (fun v : Fin m => z v.succ) ∈ T.faces) := by
  change z ∈ poly (coneComplex T) ↔ _
  rw [mem_poly_iff]
  constructor
  · rintro ⟨hz, _, ht⟩
    exact ⟨hz, cone_support z ▸ ht⟩
  · rintro ⟨hz, ht⟩
    exact ⟨hz, posSupport_nonempty hz, (cone_support z).symm ▸ ht⟩

private def coneRadius {m : ℕ} {T : AbstractSimplicialComplex (Fin m)}
    (z : realization (coneComplex T)) : ℝ := 1 - z.val 0

private theorem coneRadius_eq_sum {m : ℕ} {T : AbstractSimplicialComplex (Fin m)}
    (z : realization (coneComplex T)) : coneRadius z = ∑ v : Fin m, z.val v.succ := by
  have hz := z.property.1.2
  rw [Fin.sum_univ_succ] at hz
  dsimp [coneRadius]
  linarith

private theorem coneRadius_nonneg {m : ℕ} {T : AbstractSimplicialComplex (Fin m)}
    (z : realization (coneComplex T)) : 0 ≤ coneRadius z := by
  rw [coneRadius_eq_sum]
  exact Finset.sum_nonneg fun v _ => z.property.1.1 v.succ

private theorem coneRadius_le_one {m : ℕ} {T : AbstractSimplicialComplex (Fin m)}
    (z : realization (coneComplex T)) : coneRadius z ≤ 1 :=
  sub_le_self _ (z.property.1.1 0)

private theorem continuous_coneRadius {m : ℕ} {T : AbstractSimplicialComplex (Fin m)} :
    Continuous (coneRadius (T := T)) :=
  continuous_const.sub ((continuous_apply 0).comp continuous_subtype_val)

private theorem cone_tail_le_radius {m : ℕ} {T : AbstractSimplicialComplex (Fin m)}
    (z : realization (coneComplex T)) (v : Fin m) : z.val v.succ ≤ coneRadius z := by
  rw [coneRadius_eq_sum]
  exact Finset.single_le_sum (fun u _ => z.property.1.1 u.succ) (Finset.mem_univ v)

private def coneDirection {m : ℕ} {T : AbstractSimplicialComplex (Fin m)}
    (z : realization (coneComplex T)) (hz : 0 < coneRadius z) : realization T := by
  change ↑(poly T)
  apply Subtype.mk (fun v : Fin m => z.val v.succ / coneRadius z)
  rw [mem_poly_iff]
  have hStd : (fun v : Fin m => z.val v.succ / coneRadius z) ∈ stdSimplex ℝ (Fin m) := by
    refine ⟨fun v => div_nonneg (z.property.1.1 v.succ) hz.le, ?_⟩
    change (∑ v : Fin m, z.val v.succ / coneRadius z) = 1
    rw [← Finset.sum_div, ← coneRadius_eq_sum, div_self hz.ne']
  have hEq : posSupport (fun v : Fin m => z.val v.succ / coneRadius z) =
      posSupport (fun v : Fin m => z.val v.succ) := by
    ext v
    simp only [mem_posSupport, div_pos_iff]
    exact ⟨fun h => h.elim And.left (fun h => (not_lt_of_gt hz h.2).elim), fun h => Or.inl ⟨h, hz⟩⟩
  refine ⟨hStd, ?_⟩
  rcases ((mem_cone_iff T z.val).mp z.property).2 with h | h
  · exact ((posSupport_nonempty hStd).ne_empty (hEq.trans h)).elim
  · exact hEq.symm ▸ h

private def conePoint {m : ℕ} {T : AbstractSimplicialComplex (Fin m)}
    (r : ℝ) (hr₀ : 0 ≤ r) (hr₁ : r ≤ 1) (x : realization T) :
    realization (coneComplex T) := by
  refine ⟨Fin.cons (1-r) (fun i => r * x.val i), (mem_cone_iff T _).mpr ⟨?_, ?_⟩⟩
  · refine ⟨Fin.cases (sub_nonneg.mpr hr₁) (fun i => mul_nonneg hr₀ (x.property.1.1 i)), ?_⟩
    rw [Fin.sum_univ_succ]
    simp only [Fin.cons_zero, Fin.cons_succ]
    rw [← Finset.mul_sum, x.property.1.2]
    ring
  · by_cases h : r = 0
    · left
      ext v
      simp [mem_posSupport, h]
    · right
      have hr : 0 < r := lt_of_le_of_ne hr₀ (Ne.symm h)
      have hEq : posSupport (fun v : Fin m => Fin.cons (α := fun _ => ℝ) (1-r) (fun i => r*x.val i) v.succ) =
          posSupport x.val := by
        ext v
        simp only [Fin.cons_succ, mem_posSupport, mul_pos_iff]
        exact ⟨fun h => h.elim And.right (fun h => (not_lt_of_gt hr h.1).elim), fun h => Or.inl ⟨hr,h⟩⟩
      rw [hEq]
      exact ((mem_poly_iff T).mp x.property).2

private def apex {m : ℕ} (T : AbstractSimplicialComplex (Fin m)) :
    realization (coneComplex T) :=
  ⟨Pi.single 0 1, ⟨single_mem_stdSimplex ℝ 0, {0}, (coneComplex T).singleton_mem 0,
    fun v hv => Pi.single_eq_of_ne (by simpa using hv) _⟩⟩

private theorem apex_radius {m : ℕ} (T : AbstractSimplicialComplex (Fin m)) :
    coneRadius (apex T) = 0 := by simp [coneRadius, apex]

private def coneIntoBall {m n : ℕ} {T : AbstractSimplicialComplex (Fin m)}
    (e : SphereTriangulation n T) (z : realization (coneComplex T)) : Ambient n :=
  if hz : 0 < coneRadius z then coneRadius z • (e (coneDirection z hz)).val else 0

private theorem norm_coneIntoBall {m n : ℕ} {T : AbstractSimplicialComplex (Fin m)}
    (e : SphereTriangulation n T) (z : realization (coneComplex T)) :
    ‖coneIntoBall e z‖ = coneRadius z := by
  by_cases h : 0 < coneRadius z
  · simp only [coneIntoBall, dif_pos h, norm_smul, Real.norm_of_nonneg h.le,
      spheremem_iff.mp (e (coneDirection z h)).property, mul_one]
  · simp [coneIntoBall, h, le_antisymm (le_of_not_gt h) (coneRadius_nonneg z)]

private theorem continuous_coneIntoBall {m n : ℕ} {T : AbstractSimplicialComplex (Fin m)}
    (e : SphereTriangulation n T) : Continuous (coneIntoBall e) := by
  rw [continuous_iff_continuousAt]
  intro z
  by_cases hz : 0 < coneRadius z
  · have hO : IsOpen {z : realization (coneComplex T) | 0 < coneRadius z} :=
      isOpen_lt continuous_const continuous_coneRadius
    apply ContinuousOn.continuousAt _ (hO.mem_nhds hz)
    rw [continuousOn_iff_continuous_restrict]
    have hdir : Continuous (fun z : {z : realization (coneComplex T) | 0 < coneRadius z} =>
        coneDirection z.val z.property) := by
      apply Continuous.subtype_mk
      apply continuous_pi
      intro v
      have hv : Continuous fun z : {z : realization (coneComplex T) | 0 < coneRadius z} =>
          z.val.val v.succ :=
        (continuous_apply v.succ).comp (continuous_subtype_val.comp continuous_subtype_val)
      exact hv.div (continuous_coneRadius.comp continuous_subtype_val) fun y => y.property.ne'
    let U : Set (realization (coneComplex T)) := {z | 0 < coneRadius z}
    have hrad : Continuous (fun u : U => coneRadius u.val) :=
      continuous_coneRadius.comp continuous_subtype_val
    have H : Continuous (fun u : U => coneRadius u.val •
        (e (coneDirection u.val u.property)).val) :=
      hrad.smul (continuous_subtype_val.comp (e.continuous.comp hdir))
    change Continuous (fun u : U => coneIntoBall e u.val)
    convert H using 1
    funext u
    exact dif_pos u.property
  · rw [Metric.continuousAt_iff]
    intro ε hε
    have hrad := Metric.continuousAt_iff.mp (continuous_coneRadius.continuousAt (x := z))
    obtain ⟨δ, hδ, hδε⟩ := hrad ε hε
    refine ⟨δ, hδ, fun y hy => ?_⟩
    have hz₀ : coneRadius z = 0 := le_antisymm (le_of_not_gt hz) (coneRadius_nonneg z)
    have H := hδε hy
    rwa [hz₀, dist_zero_right, Real.norm_of_nonneg (coneRadius_nonneg y),
      ← norm_coneIntoBall e y, ← dist_zero_right, ← show coneIntoBall e z = 0 from dif_neg hz] at H

private def coneBallMap {m n : ℕ} {T : AbstractSimplicialComplex (Fin m)}
    (e : SphereTriangulation n T) (z : realization (coneComplex T)) : Ball n :=
  ⟨coneIntoBall e z, ballmem_iff.mpr ((norm_coneIntoBall e z).trans_le (coneRadius_le_one z))⟩

private theorem coneBall_bijective {m n : ℕ} {T : AbstractSimplicialComplex (Fin m)}
    (e : SphereTriangulation n T) : Function.Bijective (coneBallMap e) := by
  constructor
  · intro x y h
    have hF : coneIntoBall e x = coneIntoBall e y := congrArg Subtype.val h
    have hR : coneRadius x = coneRadius y := by simpa only [norm_coneIntoBall] using congrArg norm hF
    have h0 : x.val 0 = y.val 0 := by
      unfold coneRadius at hR
      linarith only [hR]
    by_cases hx : 0 < coneRadius x
    · have hy : 0 < coneRadius y := hR ▸ hx
      have hS : e (coneDirection x hx) = e (coneDirection y hy) := by
        apply Subtype.ext
        simp only [coneIntoBall, dif_pos hx, dif_pos hy, ← hR] at hF
        have hscaled := congrArg (fun a : Ambient n => (coneRadius x)⁻¹ • a) hF
        simpa only [smul_smul, inv_mul_cancel₀ hx.ne', one_smul] using hscaled
      have hd := e.injective hS
      apply Subtype.ext
      funext v
      refine Fin.cases h0 (fun u => ?_) v
      have hdu : x.val u.succ / coneRadius x = y.val u.succ / coneRadius y :=
        congrFun (congrArg Subtype.val hd) u
      rw [← hR] at hdu
      exact (div_left_inj' hx.ne').mp hdu
    · have hR0 : coneRadius x = 0 := le_antisymm (le_of_not_gt hx) (coneRadius_nonneg x)
      apply Subtype.ext
      funext v
      refine Fin.cases h0 (fun u => ?_) v
      have hx0 := le_antisymm ((cone_tail_le_radius x u).trans_eq hR0) (x.property.1.1 u.succ)
      have hy0 := le_antisymm ((cone_tail_le_radius y u).trans_eq (hR.symm.trans hR0))
        (y.property.1.1 u.succ)
      exact hx0.trans hy0.symm
  · intro y
    let r : ℝ := ‖y.val‖
    by_cases hr : 0 < r
    · let s : Sphere n := ⟨r⁻¹ • y.val, spheremem_iff.mpr (by
        rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hr.le)]
        exact inv_mul_cancel₀ hr.ne')⟩
      let x := e.symm s
      let z := conePoint r hr.le (ballmem_iff.mp y.property) x
      have hz : coneRadius z = r := by
        change 1 - (1 - r) = r
        ring
      have hzp : 0 < coneRadius z := hz.symm ▸ hr
      have hx : coneDirection z hzp = x := by
        apply Subtype.ext
        funext v
        change r * x.val v / coneRadius z = x.val v
        rw [hz, mul_comm, mul_div_cancel_right₀ _ hr.ne']
      refine ⟨z, Subtype.ext ?_⟩
      change coneIntoBall e z = y.val
      rw [coneIntoBall, dif_pos hzp, hx, e.apply_symm_apply, hz]
      change r • (r⁻¹ • y.val) = y.val
      rw [smul_smul, mul_inv_cancel₀ hr.ne', one_smul]
    · have hy : y.val = 0 := norm_eq_zero.mp (le_antisymm (le_of_not_gt hr) (norm_nonneg _))
      refine ⟨apex T, Subtype.ext ?_⟩
      change coneIntoBall e (apex T) = y.val
      simp [coneIntoBall, apex_radius, hy]

private def coneHomeomorph {m n : ℕ} {T : AbstractSimplicialComplex (Fin m)}
    (e : SphereTriangulation n T) : realization (coneComplex T) ≃ₜ Ball n := by
  letI : CompactSpace (realization (coneComplex T)) :=
    isCompact_iff_compactSpace.mp (compact_poly (coneComplex T))
  let f := Equiv.ofBijective (coneBallMap e) (coneBall_bijective e)
  exact Continuous.homeoOfEquivCompactToT2 (f := f) ((continuous_coneIntoBall e).subtype_mk _)

private theorem coneBoundary {m n : ℕ} {T : AbstractSimplicialComplex (Fin m)}
    (e : SphereTriangulation n T) (z : realization (coneComplex T)) :
    (coneHomeomorph e z : Ambient n) ∈ Metric.sphere 0 1 ↔
      ∃ x : realization T, z.val = Function.extend (Fin.succEmb m) x.val 0 ∧
        (coneHomeomorph e z : Ambient n) = (e x : Ambient n) := by
  change coneIntoBall e z ∈ Metric.sphere 0 1 ↔ _
  rw [spheremem_iff, norm_coneIntoBall]
  constructor
  · intro hz
    have hzp : 0 < coneRadius z := by rw [hz]; norm_num
    refine ⟨coneDirection z hzp, ?_, ?_⟩
    · funext v
      refine Fin.cases ?_ (fun u => ?_) v
      · rw [Function.extend_apply']
        · unfold coneRadius at hz
          change z.val 0 = 0
          linarith
        · rintro ⟨u, hu⟩
          exact Fin.succ_ne_zero u hu
      · change z.val u.succ = Function.extend (Fin.succEmb m) _ 0 ((Fin.succEmb m) u)
        rw [(Fin.succEmb m).injective.extend_apply]
        change z.val u.succ = z.val u.succ / coneRadius z
        simp [hz]
    · change coneIntoBall e z = (e (coneDirection z hzp)).val
      rw [coneIntoBall, dif_pos hzp, hz, one_smul]
  · rintro ⟨x, hx, _⟩
    unfold coneRadius
    rw [hx, Function.extend_apply']
    · norm_num
    · rintro ⟨u, hu⟩
      exact Fin.succ_ne_zero u hu

private theorem coneTriangulates {m n : ℕ} {T : AbstractSimplicialComplex (Fin m)}
    (e : SphereTriangulation n T) :
    TriangulatesBallWithBoundary n T (coneComplex T) e (Fin.succEmb m) := by
  refine ⟨?_, coneHomeomorph e, coneBoundary e⟩
  · intro s hs
    have hsN := (T.isRelLowerSet_faces hs).1
    have ht : coneTail (s.map (Fin.succEmb m)) = s := by
      ext v
      simp [mem_coneTail, Fin.succEmb]
    exact ⟨hsN.map, Or.inr (ht.symm ▸ hs)⟩

open scoped Classical in
private theorem cone_fill {m n : ℕ} {T : AbstractSimplicialComplex (Fin m)}
    (e : SphereTriangulation n T) (C : AbstractSimplicialComplex κ) (f : Fin m → κ)
    (c : κ) (hf : IsSimplicialMap T C f)
    (hc : ∀ s ∈ T.faces, insert c (s.image f) ∈ C.faces) :
    ExtendsOverBall n T C e f := by
  classical
  let g : Fin (m + 1) → κ := Fin.cons c f
  refine ⟨m + 1, coneComplex T, Fin.succEmb m, g, coneTriangulates e, ?_, fun _ => rfl⟩
  intro s hs
  obtain ⟨hsN, htail⟩ := hs
  have hsub : s.image g ⊆ insert c ((coneTail s).image f) := by
    intro v hv
    obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hv
    revert hu
    refine Fin.cases ?_ (fun t ht => ?_) u
    · intro _
      exact Finset.mem_insert_self _ _
    · exact Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨t, mem_coneTail.mpr ht, rfl⟩)
  have himage : (s.image g).Nonempty := Finset.image_nonempty.mpr hsN
  rcases htail with h | h
  · apply (C.isRelLowerSet_faces (C.singleton_mem c)).2 _ himage
    simpa [h] using hsub
  · exact (C.isRelLowerSet_faces (hc _ h)).2 hsub himage

private theorem zeroSphere_empty : IsEmpty (Sphere 0) := by
  constructor
  intro z
  have h : z.val = 0 := Subsingleton.elim _ _
  have hz := spheremem_iff.mp z.property
  simp [h] at hz

private theorem zeroSphere_vertices_empty {m : ℕ} {T : AbstractSimplicialComplex (Fin m)}
    (e : SphereTriangulation 0 T) : IsEmpty (Fin m) := by
  letI := zeroSphere_empty
  constructor
  intro v
  let x : realization T := ⟨Pi.single v 1, single_mem_stdSimplex ℝ v, {v},
    T.singleton_mem v, fun u hu => Pi.single_eq_of_ne (by simpa using hu) _⟩
  exact isEmptyElim (e x)

private theorem zeroSphere_fill {m : ℕ} (T : AbstractSimplicialComplex (Fin m))
    (C : AbstractSimplicialComplex κ) (e : SphereTriangulation 0 T) {f : Fin m → κ}
    (hf : IsSimplicialMap T C f) (hF : fillsContinuously T C e hf) :
    ExtendsOverBall 0 T C e f := by
  letI := zeroSphere_vertices_empty e
  obtain ⟨F, -, -⟩ := hF
  let z : Ball 0 := ⟨0, ballmem_iff.mpr (by simp)⟩
  obtain ⟨c, -⟩ := posSupport_nonempty (F z).property.1
  apply cone_fill e C f c hf
  intro s hs
  obtain ⟨v, -⟩ := (T.isRelLowerSet_faces hs).1
  exact isEmptyElim v

private theorem zeroSphere_small :
    ∃ (m : ℕ) (S : AbstractSimplicialComplex (Fin m)) (d : SphereTriangulation 0 S),
      IsPLSphere 0 S := by
  letI := zeroSphere_empty
  let S : AbstractSimplicialComplex (Fin 0) := ⊤
  letI : IsEmpty (realization S) := ⟨fun x => by
    have hx := x.property.1.2
    simp at hx⟩
  let d : SphereTriangulation 0 S :=
    { toEquiv := Equiv.equivOfIsEmpty _ _
      continuous_toFun := continuous_iff_continuousAt.mpr fun x => isEmptyElim x
      continuous_invFun := continuous_iff_continuousAt.mpr fun x => isEmptyElim x }
  refine ⟨0, S, d, ⊥, ⟨isEmptyElim, fun v => isEmptyElim v⟩, ?_, ?_, ?_⟩
  · change ∅ = _
    symm
    apply Set.eq_empty_of_forall_notMem
    rintro s ⟨t, ht, -⟩
    obtain ⟨v, -⟩ := (S.isRelLowerSet_faces ht).1
    exact isEmptyElim v
  · rw [Geometry.SimplicialComplex.space_bot]
    symm
    apply Set.eq_empty_of_forall_notMem
    rintro x ⟨hx, v, hv⟩
    have hsum := hx.2
    rw [Fin.sum_univ_succ] at hsum
    have hveq : v = 0 := Fin.eq_of_val_eq (by have := v.isLt; simpa using (show v.val = 0 by omega))
    rw [hveq] at hv
    simp [hv] at hsum
  · intro s hs
    exact (Set.notMem_empty _ hs).elim

private def ballPinch {n : ℕ} (z : Ball n) : Ball n := by
  let r := max (1 / 2 : ℝ) ‖z.val‖
  have hr : 0 < r := (by norm_num : (0 : ℝ) < 1 / 2).trans_le (le_max_left _ _)
  refine ⟨r⁻¹ • z.val, ballmem_iff.mpr ?_⟩
  rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr hr.le), ← div_eq_inv_mul]
  exact (div_le_one hr).mpr (le_max_right _ _)

private theorem continuous_ballPinch (n : ℕ) : Continuous (ballPinch (n := n)) := by
  apply Continuous.subtype_mk
  have hc : Continuous fun z : Ball n => max (1 / 2 : ℝ) ‖z.val‖ :=
    continuous_const.max continuous_subtype_val.norm
  exact (hc.inv₀ fun z => ne_of_gt ((by norm_num : (0 : ℝ) < 1 / 2).trans_le
    (le_max_left _ _))).smul continuous_subtype_val

private def coneFillPinched {n m : ℕ} {T : AbstractSimplicialComplex (Fin m)}
    {C : AbstractSimplicialComplex κ} (e : SphereTriangulation n T) (F : Ball n → poly C)
    (z : poly (coneComplex T)) : poly C :=
  F (ballPinch (coneHomeomorph e z))

private theorem continuous_coneFillPinched {n m : ℕ} {T : AbstractSimplicialComplex (Fin m)}
    {C : AbstractSimplicialComplex κ} (e : SphereTriangulation n T) {F : Ball n → poly C}
    (hF : Continuous F) : Continuous (coneFillPinched e F) :=
  hF.comp ((continuous_ballPinch n).comp (coneHomeomorph e).continuous)

private theorem coneFillPinched_positive {n m : ℕ} {T : AbstractSimplicialComplex (Fin m)}
    {C : AbstractSimplicialComplex κ} (e : SphereTriangulation n T)
    {f : Fin m → κ} (hf : IsSimplicialMap T C f) {F : Ball n → poly C}
    (hF : ∀ x : realization T, F (intoBall (e x)) = polyMap hf x)
    {z : poly (coneComplex T)} (hz : z.val 0 ≤ 1 / 2) {v : Fin m}
    (hv : 0 < z.val v.succ) : 0 < (coneFillPinched e F z).val (f v) := by
  have hc : (1 / 2 : ℝ) ≤ coneRadius z := by
    unfold coneRadius
    linarith
  have hc' : 0 < coneRadius z := (by norm_num : (0 : ℝ) < 1 / 2).trans_le hc
  let x := coneDirection z hc'
  have he : ballPinch (coneHomeomorph e z) = intoBall (e x) := by
    apply Subtype.ext
    change (max (1 / 2 : ℝ) ‖coneIntoBall e z‖)⁻¹ • coneIntoBall e z = (e x).val
    have hnorm : ‖coneIntoBall e z‖ = coneRadius z := norm_coneIntoBall e z
    have hradial : coneIntoBall e z = coneRadius z • (e x).val := by
      unfold coneIntoBall
      rw [dif_pos hc']
    rw [hnorm, max_eq_right hc, hradial, smul_smul, inv_mul_cancel₀ hc'.ne', one_smul]
  change 0 < (F (ballPinch (coneHomeomorph e z))).val (f v)
  rw [he, hF]
  exact (pushCoords_pos_iff f x.property.1.1 (f v)).mpr ⟨v, rfl, div_pos hv hc'⟩


private def flatten (w : Finset ι → ℝ) (v : ι) : ℝ := by
  classical
  exact ∑ s, if v ∈ s then w s else 0

private def subdivisionSupport (A : PreAbstractSimplicialComplex ι)
    (w : Finset ι → ℝ) (b : Finset ι) : Prop :=
  (b = ∅ ∨ b ∈ A.faces) ∧
  (∀ s, 0 < w s → s.Nonempty) ∧
  (∀ s, 0 < w s → s ∈ A.faces → ∃ v ∈ b, s = {v}) ∧
  (∀ s, 0 < w s → s ∉ A.faces → b ⊆ s) ∧
  (∀ s t, 0 < w s → 0 < w t → s ∉ A.faces → t ∉ A.faces → s ⊆ t ∨ t ⊆ s)

private theorem flatten_pos_iff {w : Finset ι → ℝ} (hw : ∀ s, 0 ≤ w s) (v : ι) :
    0 < flatten w v ↔ ∃ s, 0 < w s ∧ v ∈ s := by
  classical
  constructor
  · intro hv
    by_contra! hn
    have h : flatten w v = 0 := by
      apply Finset.sum_eq_zero
      intro s _
      by_cases hs : v ∈ s
      · rw [if_pos hs]
        exact le_antisymm (le_of_not_gt (fun h => hn s h hs)) (hw s)
      · simp [hs]
    exact hv.ne' h
  · rintro ⟨s, hs, hv⟩
    have h : w s ≤ flatten w v := by
      change w s ≤ ∑ s, if v ∈ s then w s else 0
      calc
        w s = (if v ∈ s then w s else 0) := (if_pos hv).symm
        _ ≤ _ := Finset.single_le_sum (f := fun t => if v ∈ t then w t else 0)
          (fun t _ => ite_nonneg (hw t) le_rfl) (Finset.mem_univ s)
    exact hs.trans_le h

private def singletonWeight (x : ι → ℝ) (s : Finset ι) : ℝ := by
  classical
  exact if h : ∃ v, s = {v} then x h.choose else 0

private theorem singletonWeight_singleton (x : ι → ℝ) (v : ι) :
    singletonWeight x {v} = x v := by
  classical
  let h : ∃ u, ({v} : Finset ι) = {u} := ⟨v, rfl⟩
  rw [singletonWeight, dif_pos h]
  have hv : v = h.choose := Finset.singleton_inj.mp h.choose_spec
  exact congrArg x hv.symm

private theorem singletonWeight_pos {x : ι → ℝ} {s : Finset ι} (h : 0 < singletonWeight x s) :
    ∃ v, s = {v} ∧ 0 < x v := by
  classical
  by_cases hs : ∃ v, s = {v}
  · exact ⟨hs.choose, hs.choose_spec, by simpa only [singletonWeight, dif_pos hs] using h⟩
  · simp [singletonWeight, hs] at h

private theorem flatten_singletonWeight (x : ι → ℝ) : flatten (singletonWeight x) = x := by
  classical
  funext v
  dsimp [flatten]
  rw [Finset.sum_eq_single {v}]
  · simp [singletonWeight_singleton]
  · intro s _ hne
    by_cases hv : v ∈ s
    · rw [if_pos hv, singletonWeight, dif_neg]
      rintro ⟨u, rfl⟩
      have huv := Finset.mem_singleton.mp hv
      subst u
      exact hne rfl
    · exact if_neg hv
  · simp

open scoped Classical in
private theorem flatten_add_indicator (w : Finset ι → ℝ) (S : Finset ι) (a : ℝ) (v : ι) :
    flatten (fun s => w s + if s = S then a else 0) v =
      flatten w v + if v ∈ S then a else 0 := by
  classical
  have hterm (s : Finset ι) :
      (if v ∈ s then w s + (if s = S then a else 0) else 0) =
        (if v ∈ s then w s else 0) + if s = S then (if v ∈ S then a else 0) else 0 := by
    by_cases h : s = S <;> by_cases hv : v ∈ s <;> simp_all
  simp_rw [flatten, hterm]
  rw [Finset.sum_add_distrib]
  simp

private theorem subdivisionWeights (A : PreAbstractSimplicialComplex ι)
    (x : ι → ℝ) (hx : ∀ v, 0 ≤ x v) :
    ∃ (w : Finset ι → ℝ) (b : Finset ι), (∀ s, 0 ≤ w s) ∧
      flatten w = x ∧ subdivisionSupport A w b ∧ b ⊆ posSupport x := by
  classical
  induction hsize : (posSupport x).card using Nat.strong_induction_on generalizing x with
  | h d ih =>
    let S := posSupport x
    by_cases hS : S = ∅ ∨ S ∈ A.faces
    · refine ⟨singletonWeight x, S, ?_, flatten_singletonWeight x, ?_, fun _ h => h⟩
      · intro s
        unfold singletonWeight
        split
        · exact hx _
        · exact le_rfl
      · have hsub {s} (hs : 0 < singletonWeight x s) : ∃ v ∈ S, s = {v} := by
          obtain ⟨v, hv, hp⟩ := singletonWeight_pos hs
          exact ⟨v, mem_posSupport.mpr hp, hv⟩
        have hin {s} (hs : 0 < singletonWeight x s) : s ∈ A.faces := by
          obtain ⟨v, hv, rfl⟩ := hsub hs
          rcases hS with h | h
          · simp [h] at hv
          · exact (A.isRelLowerSet_faces h).2 (Finset.singleton_subset_iff.mpr hv) (by simp)
        exact ⟨hS, fun s hs => by obtain ⟨v, -, rfl⟩ := hsub hs; simp,
          fun _ hs _ => hsub hs, fun _ hs hn => (hn (hin hs)).elim,
          fun _ _ hs _ hn _ => (hn (hin hs)).elim⟩
    · have hne : S.Nonempty := Finset.nonempty_iff_ne_empty.mpr fun h => hS (Or.inl h)
      have hnot : S ∉ A.faces := fun h => hS (Or.inr h)
      obtain ⟨a, ha, hmin⟩ := Finset.exists_min_image S x hne
      have hpos : 0 < x a := mem_posSupport.mp ha
      let y : ι → ℝ := fun v => if v ∈ S then x v - x a else 0
      have hy (v : ι) : 0 ≤ y v := by
        by_cases hv : v ∈ S
        · simpa only [y, if_pos hv] using sub_nonneg.mpr (hmin v hv)
        · simp [y, hv]
      have hsub : posSupport y ⊆ S := by
        intro v hv
        by_contra hn
        simpa [y, hn] using mem_posSupport.mp hv
      have hlt : (posSupport y).card < d := by
        rw [← hsize]
        apply Finset.card_lt_card (ssubset_of_subset_of_ne hsub ?_)
        intro heq
        have hya : a ∈ posSupport y := heq ▸ ha
        simpa [y, ha] using mem_posSupport.mp hya
      obtain ⟨w, b, hw, hflat, ⟨hb, hnonempty, hsing, hbase, hchain⟩, hbsub⟩ :=
        ih _ hlt y hy rfl
      let W (s : Finset ι) := w s + if s = S then x a else 0
      have hwS {s : Finset ι} (hs : 0 < w s) : s ⊆ posSupport y := by
        intro v hv
        apply mem_posSupport.mpr
        rw [← hflat]
        exact (flatten_pos_iff hw v).mpr ⟨s, hs, hv⟩
      have hW {s : Finset ι} (hs : 0 < W s) : s = S ∨ 0 < w s := by
        by_cases he : s = S
        · exact Or.inl he
        · exact Or.inr (by simpa [W, he] using hs)
      refine ⟨W, b, fun s => add_nonneg (hw s) (ite_nonneg hpos.le le_rfl), ?_,
        ⟨hb, ?_, ?_, ?_, ?_⟩, hbsub.trans hsub⟩
      · funext v
        change flatten (fun s => w s + if s = S then x a else 0) v = x v
        rw [flatten_add_indicator, hflat]
        by_cases hv : v ∈ S
        · simp [y, hv]
        · have hz : x v = 0 :=
            le_antisymm (le_of_not_gt fun h => hv (mem_posSupport.mpr h)) (hx v)
          simp [y, hv, hz]
      · intro s hs
        rcases hW hs with rfl | hp
        · exact hne
        · exact hnonempty s hp
      · intro s hs hA
        rcases hW hs with rfl | hp
        · exact (hnot hA).elim
        · exact hsing s hp hA
      · intro s hs hA
        rcases hW hs with rfl | hp
        · exact hbsub.trans hsub
        · exact hbase s hp hA
      · intro s t hs ht hsA htA
        rcases hW hs with rfl | hp
        · rcases hW ht with rfl | hq
          · exact Or.inl Finset.Subset.rfl
          · exact Or.inr ((hwS hq).trans hsub)
        · rcases hW ht with rfl | hq
          · exact Or.inl ((hwS hp).trans hsub)
          · exact hchain s t hp hq hsA htA

private theorem weight_mem_support {w : Finset ι → ℝ} (hw : ∀ s, 0 ≤ w s)
    {s : Finset ι} (hs : 0 < w s) : s ⊆ posSupport (flatten w) :=
  fun v hv => mem_posSupport.mpr ((flatten_pos_iff hw v).mpr ⟨s, hs, hv⟩)

private theorem weight_le_flatten {w : Finset ι → ℝ} (hw : ∀ s, 0 ≤ w s)
    {s : Finset ι} {v : ι} (hv : v ∈ s) : w s ≤ flatten w v := by
  classical
  calc
    w s = (if v ∈ s then w s else 0) := (if_pos hv).symm
    _ ≤ _ := Finset.single_le_sum (f := fun t => if v ∈ t then w t else 0)
          (fun t _ => ite_nonneg (hw t) le_rfl) (Finset.mem_univ s)

private theorem maximal_weight {A : PreAbstractSimplicialComplex ι} {w : Finset ι → ℝ}
    {b : Finset ι} (hw : ∀ s, 0 ≤ w s) (hb : subdivisionSupport A w b)
    (S : Finset ι) (hS : S = posSupport (flatten w)) (hne : S.Nonempty) (hA : S ∉ A.faces) :
    0 < w S ∧ ∃ a ∈ S, ∀ t, 0 < w t → a ∈ t → t = S := by
  classical
  subst S
  let N : Finset (Finset ι) := Finset.univ.filter fun s => 0 < w s ∧ s ∉ A.faces
  have hmem (s : Finset ι) : s ∈ N ↔ 0 < w s ∧ s ∉ A.faces := by simp [N]
  obtain ⟨hbA, hnonempty, hsing, hbase, hchain⟩ := hb
  have hn : N.Nonempty := by
    by_contra hN
    have hsub : posSupport (flatten w) ⊆ b := by
      intro v hv
      obtain ⟨s, hs, hvs⟩ := (flatten_pos_iff hw v).mp (mem_posSupport.mp hv)
      have hin : s ∈ A.faces := by
        by_contra hout
        exact hN ⟨s, (hmem s).mpr ⟨hs, hout⟩⟩
      obtain ⟨u, hu, rfl⟩ := hsing s hs hin
      simpa [Finset.mem_singleton.mp hvs] using hu
    rcases hbA with hempty | hin
    · obtain ⟨v, hv⟩ := hne
      simpa [hempty] using hsub hv
    · exact hA ((A.isRelLowerSet_faces hin).2 hsub hne)
  obtain ⟨S, hSN, hmax⟩ := Finset.exists_max_image N Finset.card hn
  obtain ⟨hwp, hSA⟩ := (hmem S).mp hSN
  have hcontained {t : Finset ι} (ht : t ∈ N) : t ⊆ S := by
    obtain ⟨htp, htA⟩ := (hmem t).mp ht
    rcases hchain t S htp hwp htA hSA with h | h
    · exact h
    · exact (Finset.eq_of_subset_of_card_le h (hmax t ht)).ge
  have hbS : b ⊆ S := hbase S hwp hSA
  have hSeq : S = posSupport (flatten w) := by
    apply Finset.Subset.antisymm (weight_mem_support hw hwp)
    intro v hv
    obtain ⟨t, ht, hvt⟩ := (flatten_pos_iff hw v).mp (mem_posSupport.mp hv)
    by_cases htA : t ∈ A.faces
    · obtain ⟨u, hu, rfl⟩ := hsing t ht htA
      exact hbS (by simpa [Finset.mem_singleton.mp hvt] using hu)
    · exact hcontained ((hmem t).mpr ⟨ht, htA⟩) hvt
  rw [← hSeq]
  refine ⟨hwp, ?_⟩
  by_cases hother : (N.erase S).Nonempty
  · obtain ⟨R, hRN, hRmax⟩ := Finset.exists_max_image (N.erase S) Finset.card hother
    obtain ⟨hRSne, hRN'⟩ := Finset.mem_erase.mp hRN
    have hRS : R ⊆ S := hcontained hRN'
    have hnotSub : ¬ S ⊆ R := fun h => hRSne (Finset.Subset.antisymm hRS h)
    obtain ⟨a, ha, haR⟩ : ∃ a ∈ S, a ∉ R := by simpa [Finset.subset_iff] using hnotSub
    refine ⟨a, ha, fun t ht hat => ?_⟩
    by_contra htS
    apply haR
    by_cases htA : t ∈ A.faces
    · obtain ⟨u, hu, rfl⟩ := hsing t ht htA
      have hbR := hbase R ((hmem R).mp hRN').1 ((hmem R).mp hRN').2
      exact hbR (by simpa [Finset.mem_singleton.mp hat] using hu)
    · have htN : t ∈ N.erase S := Finset.mem_erase.mpr ⟨htS, (hmem t).mpr ⟨ht, htA⟩⟩
      have hsub : t ⊆ R := by
        rcases hchain t R ht ((hmem R).mp hRN').1 htA ((hmem R).mp hRN').2 with h | h
        · exact h
        · exact (Finset.eq_of_subset_of_card_le h (hRmax t htN)).ge
      exact hsub hat
  · have hnotSub : ¬ S ⊆ b := by
      intro h
      have heq : S = b := Finset.Subset.antisymm h hbS
      rcases hbA with hempty | hin
      · simpa [heq, hempty] using hnonempty S hwp
      · exact hSA (heq.symm ▸ hin)
    obtain ⟨a, ha, hab⟩ : ∃ a ∈ S, a ∉ b := by simpa [Finset.subset_iff] using hnotSub
    refine ⟨a, ha, fun t ht hat => ?_⟩
    by_contra htS
    by_cases htA : t ∈ A.faces
    · obtain ⟨u, hu, rfl⟩ := hsing t ht htA
      exact hab (by simpa [Finset.mem_singleton.mp hat] using hu)
    · exact hother ⟨t, Finset.mem_erase.mpr ⟨htS, (hmem t).mpr ⟨ht, htA⟩⟩⟩

private theorem exclusive_weight {w : Finset ι → ℝ} (hw : ∀ s, 0 ≤ w s)
    {S : Finset ι} {v : ι} (hv : v ∈ S) (he : ∀ t, 0 < w t → v ∈ t → t = S) :
    flatten w v = w S := by
  classical
  dsimp [flatten]
  rw [Finset.sum_eq_single S]
  · exact if_pos hv
  · intro t _ ht
    by_cases hvt : v ∈ t
    · exact (if_pos hvt).trans
        (le_antisymm (le_of_not_gt fun hp => ht (he t hp hvt)) (hw t))
    · exact if_neg hvt
  · simp

open scoped Classical in
private theorem flatten_erase (w : Finset ι → ℝ) (S : Finset ι) (v : ι) :
    flatten (fun s => if s = S then 0 else w s) v =
      flatten w v - if v ∈ S then w S else 0 := by
  classical
  have h (s : Finset ι) : (if s = S then 0 else w s) + (if s = S then w S else 0) = w s := by
    by_cases hs : s = S <;> simp [hs]
  have heq := flatten_add_indicator (fun s => if s = S then 0 else w s) S (w S) v
  have hh : (fun s => (if s = S then 0 else w s) + (if s = S then w S else 0)) = w := funext h
  rw [hh] at heq
  linarith

private theorem subdivisionWeights_unique {A : PreAbstractSimplicialComplex ι}
    (w w' : Finset ι → ℝ) (hw : ∀ s, 0 ≤ w s) (hw' : ∀ s, 0 ≤ w' s)
    {b b' : Finset ι} (hb : subdivisionSupport A w b) (hb' : subdivisionSupport A w' b')
    (he : flatten w = flatten w') : w = w' := by
  classical
  induction hsize : (posSupport (flatten w)).card using Nat.strong_induction_on generalizing w w' b b' with
  | h d ih =>
    let S := posSupport (flatten w)
    have hS' : S = posSupport (flatten w') := congrArg posSupport he
    by_cases hne : S.Nonempty
    · by_cases hA : S ∈ A.faces
      · have hsingle {u : Finset ι → ℝ} {c : Finset ι} (hu : ∀ s, 0 ≤ u s)
            (hc : subdivisionSupport A u c) (hSu : S = posSupport (flatten u))
            {s : Finset ι} (hs : 0 < u s) : ∃ v, s = {v} := by
          have hsub := weight_mem_support hu hs
          rw [← hSu] at hsub
          have hin := (A.isRelLowerSet_faces hA).2 hsub (hc.2.1 s hs)
          obtain ⟨v, _, hv⟩ := hc.2.2.1 s hs hin
          exact ⟨v, hv⟩
        funext s
        by_cases hs : ∃ v, s = {v}
        · obtain ⟨v, rfl⟩ := hs
          have hfun {u : Finset ι → ℝ} (hu : ∀ t, 0 ≤ u t)
              (hp : ∀ t, 0 < u t → ∃ v, t = {v}) :
              flatten u v = u {v} := by
            apply exclusive_weight hu (Finset.mem_singleton_self v)
            intro t ht hvt
            obtain ⟨a, rfl⟩ := hp t ht
            rw [Finset.mem_singleton.mp hvt]
          exact (hfun hw (fun _ hp => hsingle hw hb rfl hp)).symm.trans
            ((congrFun he v).trans (hfun hw' (fun _ hp => hsingle hw' hb' hS' hp)))
        · have h0 := le_antisymm (le_of_not_gt (fun hp => hs (hsingle hw hb rfl hp))) (hw s)
          have h0' := le_antisymm (le_of_not_gt (fun hp => hs (hsingle hw' hb' hS' hp))) (hw' s)
          exact h0.trans h0'.symm
      · obtain ⟨hwp, a, ha, hex⟩ := maximal_weight hw hb S rfl hne hA
        obtain ⟨hwp', a', ha', hex'⟩ := maximal_weight hw' hb' S hS' hne hA
        have haeq := exclusive_weight hw ha hex
        have haeq' := exclusive_weight hw' ha' hex'
        have hww : w S = w' S := by
          apply le_antisymm
          · calc
              w S ≤ flatten w a' := weight_le_flatten hw ha'
              _ = flatten w' a' := congrFun he a'
              _ = w' S := haeq'
          · calc
              w' S ≤ flatten w' a := weight_le_flatten hw' ha
              _ = flatten w a := (congrFun he a).symm
              _ = w S := haeq
        let erase (u : Finset ι → ℝ) (s : Finset ι) := if s = S then 0 else u s
        have hErase {u : Finset ι → ℝ} {s : Finset ι} (h : 0 < erase u s) : 0 < u s := by
          by_cases hs : s = S <;> simpa [erase, hs] using h
        have hE {u : Finset ι → ℝ} {c : Finset ι} (h : subdivisionSupport A u c) :
            subdivisionSupport A (erase u) c :=
          ⟨h.1, fun s hs => h.2.1 s (hErase hs), fun s hs => h.2.2.1 s (hErase hs),
            fun s hs => h.2.2.2.1 s (hErase hs),
            fun s t hs ht => h.2.2.2.2 s t (hErase hs) (hErase ht)⟩
        have hey : flatten (erase w) = flatten (erase w') := by
          funext v
          change flatten (fun s => if s = S then 0 else w s) v =
            flatten (fun s => if s = S then 0 else w' s) v
          rw [flatten_erase, flatten_erase, he, hww]
        have hnonneg {u : Finset ι → ℝ} (hu : ∀ s, 0 ≤ u s) (s : Finset ι) :
            0 ≤ erase u s := ite_nonneg le_rfl (hu s)
        have hsub : posSupport (flatten (erase w)) ⊆ S := by
          intro v hv
          obtain ⟨s, hs, hvs⟩ := (flatten_pos_iff (hnonneg hw) v).mp (mem_posSupport.mp hv)
          exact weight_mem_support hw (hErase hs) hvs
        have ha0 : a ∉ posSupport (flatten (erase w)) := by
          intro hpos
          obtain ⟨s, hs, hsa⟩ := (flatten_pos_iff (hnonneg hw) a).mp (mem_posSupport.mp hpos)
          have hsS := hex s (hErase hs) hsa
          simp [erase, hsS] at hs
        have hlt : (posSupport (flatten (erase w))).card < d := by
          rw [← hsize]
          exact Finset.card_lt_card (ssubset_of_subset_of_ne hsub
            fun h => ha0 (h.symm ▸ ha))
        have hp := ih _ hlt (erase w) (erase w') (hnonneg hw) (hnonneg hw')
          (hE hb) (hE hb') hey rfl
        funext s
        by_cases hs : s = S
        · simpa [hs] using hww
        · simpa only [erase, if_neg hs] using congrFun hp s
    · funext s
      have hz {u : Finset ι → ℝ} {c : Finset ι} (hu : ∀ t, 0 ≤ u t)
          (hc : subdivisionSupport A u c) (hSu : S = posSupport (flatten u)) : u s = 0 := by
        apply le_antisymm _ (hu s)
        apply le_of_not_gt
        intro hs
        obtain ⟨v, hv⟩ := hc.2.1 s hs
        apply hne
        exact ⟨v, hSu.symm ▸ weight_mem_support hu hs hv⟩
      exact (hz hw hb rfl).trans (hz hw' hb' hS').symm

private def SdVertex (K : AbstractSimplicialComplex ι) (A : PreAbstractSimplicialComplex ι) :=
  {s : Finset ι // s ∈ K.faces ∧ (s.card = 1 ∨ s ∉ A.faces)}

private instance (K : AbstractSimplicialComplex ι) (A : PreAbstractSimplicialComplex ι) :
    Fintype (SdVertex K A) := by
  unfold SdVertex
  exact Fintype.ofFinite _

private def mark (K : AbstractSimplicialComplex ι) (A : PreAbstractSimplicialComplex ι)
    (P : Finset (SdVertex K A)) (s : Finset ι) : ℝ := by
  classical
  exact if ∃ t ∈ P, t.val = s then 1 else 0

private theorem mark_pos {K : AbstractSimplicialComplex ι} {A : PreAbstractSimplicialComplex ι}
    {P : Finset (SdVertex K A)} {s : Finset ι} :
    0 < mark K A P s ↔ ∃ t ∈ P, t.val = s := by
  classical
  by_cases h : ∃ t ∈ P, t.val = s <;> simp [mark, h]

private theorem subdivisionSupport_mono {A : PreAbstractSimplicialComplex ι}
    {w w' : Finset ι → ℝ} {b : Finset ι} (h : subdivisionSupport A w b)
    (hle : ∀ s, 0 < w' s → 0 < w s) : subdivisionSupport A w' b :=
  ⟨h.1, fun s hs => h.2.1 s (hle s hs), fun s hs => h.2.2.1 s (hle s hs),
    fun s hs => h.2.2.2.1 s (hle s hs),
    fun s t hs ht => h.2.2.2.2 s t (hle s hs) (hle t ht)⟩

private def subdivision (K : AbstractSimplicialComplex ι) (A : PreAbstractSimplicialComplex ι) :
    AbstractSimplicialComplex (SdVertex K A) where
  faces := {P | P.Nonempty ∧ (∃ s ∈ K.faces, ∀ t ∈ P, t.val ⊆ s) ∧
    ∃ b, subdivisionSupport A (mark K A P) b}
  isRelLowerSet_faces := by
    rintro P ⟨hP, ⟨s, hs, hcar⟩, b, hb⟩
    refine ⟨hP, ?_⟩
    intro Q hQP hQ
    refine ⟨hQ, ⟨s, hs, fun t ht => hcar t (hQP ht)⟩, b, ?_⟩
    apply subdivisionSupport_mono hb
    intro s hs
    obtain ⟨t, ht, heq⟩ := mark_pos.mp hs
    exact mark_pos.mpr ⟨t, hQP ht, heq⟩
  singleton_mem := by
    classical
    intro t
    refine ⟨Finset.singleton_nonempty t, ⟨t.val, t.property.1, ?_⟩, ?_⟩
    · intro u hu
      rw [Finset.mem_singleton.mp hu]
    have ht {s : Finset ι} (hp : 0 < mark K A {t} s) : s = t.val := by
      obtain ⟨u, hu, rfl⟩ := mark_pos.mp hp
      rw [Finset.mem_singleton.mp hu]
    by_cases hA : t.val ∈ A.faces
    · refine ⟨t.val, Or.inr hA, ?_, ?_, ?_, ?_⟩
      · intro s h
        rw [ht h]
        exact (K.isRelLowerSet_faces t.property.1).1
      · intro s hp _
        obtain ⟨v, hv⟩ := Finset.card_eq_one.mp (t.property.2.resolve_right (not_not.mpr hA))
        refine ⟨v, ?_, (ht hp).trans hv⟩
        rw [hv]
        exact Finset.mem_singleton_self v
      · intro s hp hs
        exact (hs ((ht hp).symm ▸ hA)).elim
      · intro s u hs hu hsA huA
        exact (hsA ((ht hs).symm ▸ hA)).elim
    · refine ⟨∅, Or.inl rfl, ?_, ?_, ?_, ?_⟩
      · intro s h
        rw [ht h]
        exact (K.isRelLowerSet_faces t.property.1).1
      · intro s hp hs
        exact (hA (ht hp ▸ hs)).elim
      · intro s hs hsA
        exact Finset.empty_subset _
      · intro s u hs hu hsA huA
        rw [ht hs, ht hu]
        exact Or.inl Finset.Subset.rfl

private def sdWeight {K : AbstractSimplicialComplex ι} {A : PreAbstractSimplicialComplex ι}
    (x : SdVertex K A → ℝ) : Finset ι → ℝ :=
  pushCoords (fun t : SdVertex K A => t.val) (fun t => x t / (t.val.card : ℝ))

private theorem sdVertex_card_pos {K : AbstractSimplicialComplex ι}
    {A : PreAbstractSimplicialComplex ι} (s : SdVertex K A) : 0 < (s.val.card : ℝ) := by
  exact_mod_cast (K.isRelLowerSet_faces s.property.1).1.card_pos

private theorem sdWeight_nonneg {K : AbstractSimplicialComplex ι}
    {A : PreAbstractSimplicialComplex ι} {x : SdVertex K A → ℝ} (hx : ∀ t, 0 ≤ x t) :
    ∀ s, 0 ≤ sdWeight x s :=
  pushCoords_nonneg _ (fun t => div_nonneg (hx t) (sdVertex_card_pos t).le)

private theorem sdWeight_pos {K : AbstractSimplicialComplex ι}
    {A : PreAbstractSimplicialComplex ι} {x : SdVertex K A → ℝ} (hx : ∀ t, 0 ≤ x t)
    (s : Finset ι) : 0 < sdWeight x s ↔ ∃ t, t.val = s ∧ 0 < x t := by
  unfold sdWeight
  rw [pushCoords_pos_iff _ (fun t => div_nonneg (hx t) (sdVertex_card_pos t).le)]
  refine exists_congr (fun t => and_congr_right (fun _ => ?_))
  constructor
  · intro h
    rcases div_pos_iff.mp h with h | h
    · exact h.1
    · exact (not_lt_of_gt (sdVertex_card_pos t) h.2).elim
  · intro h
    exact div_pos h (sdVertex_card_pos t)

private theorem sum_flatten (w : Finset ι → ℝ) :
    ∑ v, flatten w v = ∑ s, (s.card : ℝ) * w s := by
  classical
  simp only [flatten]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro s _
  rw [← Finset.sum_filter]
  simp [Finset.filter_mem_eq_inter, nsmul_eq_mul]

private theorem sum_sdWeight {K : AbstractSimplicialComplex ι} {A : PreAbstractSimplicialComplex ι}
    (x : SdVertex K A → ℝ) :
    ∑ s, (s.card : ℝ) * sdWeight x s = ∑ t, x t := by
  classical
  trans ∑ s, pushCoords (fun t : SdVertex K A => t.val) x s
  · apply Finset.sum_congr rfl
    intro s _
    simp only [sdWeight, pushCoords, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro t ht
    rw [← (Finset.mem_filter.mp ht).2, mul_div_cancel₀ _ (sdVertex_card_pos t).ne']
  · exact sum_pushCoords _ _

private theorem sdWeight_at {K : AbstractSimplicialComplex ι} {A : PreAbstractSimplicialComplex ι}
    (x : SdVertex K A → ℝ) (t : SdVertex K A) :
    sdWeight x t.val = x t / (t.val.card : ℝ) := by
  let j : SdVertex K A ↪ Finset ι := ⟨Subtype.val, Subtype.val_injective⟩
  change pushCoords j (fun u => x u / (u.val.card : ℝ)) (j t) = _
  rw [pushCoords_embedding, j.injective.extend_apply]

private def sdMap {K : AbstractSimplicialComplex ι}
    {A : PreAbstractSimplicialComplex ι} (x : poly (subdivision K A)) : poly K := by
  classical
  refine ⟨flatten (sdWeight x.val), ?_⟩
  obtain ⟨hx, P, hP, hzero⟩ := x.property
  obtain ⟨_, ⟨s, hs, hcar⟩, _⟩ := hP
  have hw := sdWeight_nonneg hx.1
  have hStd : flatten (sdWeight x.val) ∈ stdSimplex ℝ ι := by
    refine ⟨fun v => ?_, ?_⟩
    · apply Finset.sum_nonneg
      exact fun t _ => ite_nonneg (hw t) le_rfl
    · change ∑ v, flatten (sdWeight x.val) v = 1
      rw [sum_flatten, sum_sdWeight]
      exact hx.2
  refine ⟨hStd, s, hs, fun v hv => ?_⟩
  refine le_antisymm (le_of_not_gt fun hp => ?_) (hStd.1 v)
  obtain ⟨t, ht, hvt⟩ := (flatten_pos_iff hw v).mp hp
  obtain ⟨u, rfl, hu⟩ := (sdWeight_pos hx.1 t).mp ht
  have huP : u ∈ P := by
    by_contra h
    exact hu.ne' (hzero u h)
  exact hv (hcar u huP hvt)

private theorem sdMap_continuous {K : AbstractSimplicialComplex ι}
    {A : PreAbstractSimplicialComplex ι} : Continuous (sdMap (K := K) (A := A)) := by
  classical
  have hW : Continuous (sdWeight (K := K) (A := A)) := by
    unfold sdWeight
    apply (continuous_pushCoords _).comp
    exact continuous_pi fun t => (continuous_apply t).div_const _
  have hflat : Continuous (flatten (ι := ι)) := by
    apply continuous_pi
    intro v
    apply continuous_finset_sum
    intro s _
    by_cases hs : v ∈ s
    · simpa only [if_pos hs] using continuous_apply (A := fun _ : Finset ι => ℝ) s
    · simpa only [if_neg hs] using (continuous_const (X := Finset ι → ℝ) (y := (0 : ℝ)))
  exact (hflat.comp (hW.comp continuous_subtype_val)).subtype_mk _

private theorem sdMap_injective {K : AbstractSimplicialComplex ι}
    {A : PreAbstractSimplicialComplex ι} : Function.Injective (sdMap (K := K) (A := A)) := by
  have hSupp (x : poly (subdivision K A)) : ∃ b, subdivisionSupport A (sdWeight x.val) b := by
    obtain ⟨hx, P, ⟨_, _, b, hb⟩, hzero⟩ := x.property
    refine ⟨b, subdivisionSupport_mono hb fun s hs => ?_⟩
    obtain ⟨t, ht, hp⟩ := (sdWeight_pos hx.1 s).mp hs
    exact mark_pos.mpr ⟨t, Classical.byContradiction fun hn => hp.ne' (hzero t hn), ht⟩
  intro x y h
  obtain ⟨b, hb⟩ := hSupp x
  obtain ⟨c, hc⟩ := hSupp y
  have hw := subdivisionWeights_unique _ _ (sdWeight_nonneg x.property.1.1)
    (sdWeight_nonneg y.property.1.1) hb hc (congrArg Subtype.val h)
  apply Subtype.ext
  funext t
  have ht := congrFun hw t.val
  rw [sdWeight_at, sdWeight_at] at ht
  exact (div_left_inj' (sdVertex_card_pos t).ne').mp ht

private theorem sdMap_surjective {K : AbstractSimplicialComplex ι}
    {A : PreAbstractSimplicialComplex ι} : Function.Surjective (sdMap (K := K) (A := A)) := by
  classical
  intro x
  obtain ⟨w, b, hw, hflat, hb, _⟩ := subdivisionWeights A x.val x.property.1.1
  have hface := ((mem_poly_iff K).mp x.property).2
  have hv (s : Finset ι) (hs : 0 < w s) : s ∈ K.faces ∧ (s.card = 1 ∨ s ∉ A.faces) := by
    have hsub := weight_mem_support hw hs
    rw [hflat] at hsub
    refine ⟨(K.isRelLowerSet_faces hface).2 hsub (hb.2.1 s hs), ?_⟩
    by_cases h : s ∈ A.faces
    · obtain ⟨v, hv, rfl⟩ := hb.2.2.1 s hs h
      exact Or.inl (Finset.card_singleton _)
    · exact Or.inr h
  let y (t : SdVertex K A) : ℝ := (t.val.card : ℝ) * w t.val
  have hy : sdWeight y = w := by
    funext s
    by_cases h : 0 < w s
    · let t : SdVertex K A := ⟨s, hv s h⟩
      change sdWeight y t.val = _
      rw [sdWeight_at]
      exact mul_div_cancel_left₀ _ (sdVertex_card_pos t).ne'
    · have hz := le_antisymm (le_of_not_gt h) (hw s)
      have hy₀ : ∀ t, 0 ≤ y t := fun t => mul_nonneg (sdVertex_card_pos t).le (hw t.val)
      refine (le_antisymm (le_of_not_gt (fun hp => ?_)) (sdWeight_nonneg hy₀ s)).trans hz.symm
      obtain ⟨t, ht, hp⟩ := (sdWeight_pos hy₀ s).mp hp
      simp [y, ht, hz] at hp
  have hstd : y ∈ stdSimplex ℝ (SdVertex K A) := by
    refine ⟨fun t => mul_nonneg (sdVertex_card_pos t).le (hw t.val), ?_⟩
    have hh := x.property.1.2
    rw [← hflat, sum_flatten, ← hy, sum_sdWeight] at hh
    exact hh
  have hpoly : y ∈ poly (subdivision K A) := by
    refine (mem_poly_iff _).mpr ⟨hstd, posSupport_nonempty hstd, ⟨posSupport x.val, hface, ?_⟩, b, ?_⟩
    · intro t ht
      have ht' : 0 < w t.val := by
        have hp := mem_posSupport.mp ht
        exact ((mul_pos_iff.mp hp).resolve_right
          (fun h => (not_lt_of_gt (sdVertex_card_pos t) h.1))).2
      simpa only [hflat] using weight_mem_support hw ht'
    · apply subdivisionSupport_mono hb
      intro s hs
      obtain ⟨t, ht, rfl⟩ := mark_pos.mp hs
      have hp := mem_posSupport.mp ht
      exact ((mul_pos_iff.mp hp).resolve_right
        (fun h => (not_lt_of_gt (sdVertex_card_pos t) h.1))).2
  exact ⟨⟨y, hpoly⟩, Subtype.ext (by show flatten (sdWeight y) = x.val; rw [hy, hflat])⟩

private def subdivisionHomeomorph (K : AbstractSimplicialComplex ι)
    (A : PreAbstractSimplicialComplex ι) : poly (subdivision K A) ≃ₜ poly K := by
  letI : CompactSpace (poly (subdivision K A)) := isCompact_iff_compactSpace.mp (compact_poly _)
  let e := Equiv.ofBijective (sdMap (K := K) (A := A)) ⟨sdMap_injective, sdMap_surjective⟩
  exact Continuous.homeoOfEquivCompactToT2 (f := e) sdMap_continuous

private theorem sd_face_card_le {K : AbstractSimplicialComplex ι}
    {A : PreAbstractSimplicialComplex ι} {P : Finset (SdVertex K A)}
    (hP : P ∈ (subdivision K A).faces) :
    ∃ s ∈ K.faces, (∀ t ∈ P, t.val ⊆ s) ∧ P.card ≤ s.card := by
  classical
  obtain ⟨_, ⟨s, hs, hcar⟩, b, hb, hn, hsing, hbase, hchain⟩ := hP
  let P₀ := P.filter fun t => t.val ∈ A.faces
  let P₁ := P.filter fun t => t.val ∉ A.faces
  let c := b ∩ s
  have hp (t : SdVertex K A) (ht : t ∈ P) : 0 < mark K A P t.val :=
    mark_pos.mpr ⟨t, ht, rfl⟩
  have h₀ : P₀.card ≤ c.card := by
    have hinj (u v : ι) : ({u} : Finset ι) = {v} → u = v := fun h => Finset.singleton_inj.mp h
    have hh : P₀.card ≤ (c.image fun u => ({u} : Finset ι)).card := by
      apply Finset.card_le_card_of_injOn (fun t : SdVertex K A => t.val)
      · intro t ht
        obtain ⟨htP, htA⟩ := Finset.mem_filter.mp ht
        obtain ⟨v, hv, hvt⟩ := hsing _ (hp t htP) htA
        exact Finset.mem_image.mpr ⟨v, Finset.mem_inter.mpr
          ⟨hv, hcar t htP (hvt.symm ▸ Finset.mem_singleton_self v)⟩, hvt.symm⟩
      · exact Subtype.val_injective.injOn
    exact hh.trans Finset.card_image_le
  have h₁ : P₁.card ≤ s.card - c.card := by
    have hh : P₁.card ≤ (Finset.Ioc c.card s.card).card := by
      apply Finset.card_le_card_of_injOn (fun t : SdVertex K A => t.val.card)
      · intro t ht
        obtain ⟨htP, htA⟩ := Finset.mem_filter.mp ht
        have hc : c ⊆ t.val := Finset.inter_subset_left.trans (hbase _ (hp t htP) htA)
        have hstrict : c ≠ t.val := by
          intro he
          have hsub : t.val ⊆ b := he ▸ Finset.inter_subset_left
          rcases hb with h | h
          · exact (hn _ (hp t htP)).ne_empty (Finset.subset_empty.mp (h ▸ hsub))
          · exact htA ((A.isRelLowerSet_faces h).2 hsub (hn _ (hp t htP)))
        exact Finset.mem_Ioc.mpr ⟨Finset.card_lt_card (ssubset_of_subset_of_ne hc hstrict),
          Finset.card_le_card (hcar t htP)⟩
      · intro t ht u hu he
        obtain ⟨htP, htA⟩ := Finset.mem_filter.mp ht
        obtain ⟨huP, huA⟩ := Finset.mem_filter.mp hu
        apply Subtype.ext
        rcases hchain _ _ (hp t htP) (hp u huP) htA huA with h | h
        · exact Finset.eq_of_subset_of_card_le h he.ge
        · exact (Finset.eq_of_subset_of_card_le h he.le).symm
    simpa only [Nat.card_Ioc] using hh
  have ht : P₀.card + P₁.card = P.card := Finset.card_filter_add_card_filter_not _
  have hc : c.card ≤ s.card := Finset.card_le_card (Finset.inter_subset_right (s₁ := b))
  exact ⟨s, hs, hcar, by omega⟩

private def sdEmb {X : Type*} (K : AbstractSimplicialComplex ι)
    (A : PreAbstractSimplicialComplex ι) (j : X ↪ ι) : X ↪ SdVertex K A :=
  ⟨fun v => ⟨{j v}, K.singleton_mem _, Or.inl (Finset.card_singleton _)⟩,
    fun _ _ h => j.injective (Finset.singleton_inj.mp (congrArg Subtype.val h))⟩

private theorem sdEmb_face {X : Type*} (K : AbstractSimplicialComplex ι)
    (A : PreAbstractSimplicialComplex ι) (j : X ↪ ι) {s : Finset X} (hne : s.Nonempty)
    (hK : s.map j ∈ K.faces) (hA : s.map j ∈ A.faces) :
    s.map (sdEmb K A j) ∈ (subdivision K A).faces := by
  classical
  have hex {t : Finset ι} (ht : 0 < mark K A (s.map (sdEmb K A j)) t) :
      ∃ v ∈ s, t = {j v} := by
    obtain ⟨u, hu, rfl⟩ := mark_pos.mp ht
    obtain ⟨v, hv, rfl⟩ := Finset.mem_map.mp hu
    exact ⟨v, hv, rfl⟩
  refine ⟨hne.map, ⟨s.map j, hK, ?_⟩, s.map j, Or.inr hA, ?_, ?_, ?_, ?_⟩
  · intro t ht
    obtain ⟨v, hv, rfl⟩ := Finset.mem_map.mp ht
    exact Finset.singleton_subset_iff.mpr (Finset.mem_map.mpr ⟨v, hv, rfl⟩)
  · intro t ht
    obtain ⟨v, -, rfl⟩ := hex ht
    exact Finset.singleton_nonempty (j v)
  · intro t ht _
    obtain ⟨v, hv, rfl⟩ := hex ht
    exact ⟨j v, Finset.mem_map.mpr ⟨v, hv, rfl⟩, rfl⟩
  · intro t ht htA
    obtain ⟨v, hv, rfl⟩ := hex ht
    exact (htA ((A.isRelLowerSet_faces hA).2
      (Finset.singleton_subset_iff.mpr (Finset.mem_map.mpr ⟨v, hv, rfl⟩))
      (Finset.singleton_nonempty _))).elim
  · intro t u ht hu htA huA
    obtain ⟨v, hv, rfl⟩ := hex ht
    exact (htA ((A.isRelLowerSet_faces hA).2
      (Finset.singleton_subset_iff.mpr (Finset.mem_map.mpr ⟨v, hv, rfl⟩))
      (Finset.singleton_nonempty _))).elim

open scoped Classical in
private theorem sd_coords {K : AbstractSimplicialComplex ι}
    {A : PreAbstractSimplicialComplex ι} (x : SdVertex K A → ℝ) (v : ι) :
    flatten (sdWeight x) v =
      ∑ t : SdVertex K A, if v ∈ t.val then x t / (t.val.card : ℝ) else 0 := by
  classical
  have he := Finset.sum_fiberwise Finset.univ
    (fun t : SdVertex K A => t.val) (fun t => if v ∈ t.val then x t / (t.val.card : ℝ) else 0)
  rw [← he]
  unfold flatten
  apply Finset.sum_congr rfl
  intro s _
  by_cases hv : v ∈ s
  · rw [if_pos hv]
    unfold sdWeight pushCoords
    apply Finset.sum_congr
    · ext t
      simp
    · intro t ht
      simp [(Finset.mem_filter.mp ht).2, hv]
  · rw [if_neg hv]
    symm
    apply Finset.sum_eq_zero
    intro t ht
    simp [(Finset.mem_filter.mp ht).2, hv]

private theorem sd_positive_iff {K : AbstractSimplicialComplex ι}
    {A : PreAbstractSimplicialComplex ι} (x : poly (subdivision K A)) (v : ι) :
    0 < (sdMap x).val v ↔ ∃ t, 0 < x.val t ∧ v ∈ t.val := by
  change 0 < flatten (sdWeight x.val) v ↔ _
  constructor
  · intro h
    obtain ⟨s, hs, hv⟩ := (flatten_pos_iff (sdWeight_nonneg x.property.1.1) v).mp h
    obtain ⟨t, rfl, ht⟩ := (sdWeight_pos x.property.1.1 s).mp hs
    exact ⟨t, ht, hv⟩
  · rintro ⟨t, ht, hv⟩
    exact (flatten_pos_iff (sdWeight_nonneg x.property.1.1) v).mpr
      ⟨t.val, (sdWeight_pos x.property.1.1 t.val).mpr ⟨t, rfl, ht⟩, hv⟩

private theorem sd_extend {X : Type*} [Fintype X] (K : AbstractSimplicialComplex ι)
    (A : PreAbstractSimplicialComplex ι) (j : X ↪ ι) (x : X → ℝ) :
    flatten (sdWeight (Function.extend (sdEmb K A j) x 0)) = Function.extend j x 0 := by
  classical
  funext v
  rw [sd_coords]
  have he : Function.extend j x 0 v = ∑ u, if j u = v then x u else 0 := by
    rw [← pushCoords_embedding]
    unfold pushCoords
    rw [Finset.sum_filter]
  have hsum := Finset.sum_fiberwise Finset.univ (sdEmb K A j)
    (fun u => if j u = v then x u else 0)
  rw [he, ← hsum]
  apply Finset.sum_congr rfl
  intro t _
  by_cases ht : ∃ u, sdEmb K A j u = t
  · obtain ⟨u, rfl⟩ := ht
    rw [(sdEmb K A j).injective.extend_apply]
    have hfilter : Finset.univ.filter (fun a => sdEmb K A j a = sdEmb K A j u) = {u} := by
      ext a
      simp [(sdEmb K A j).injective.eq_iff]
    rw [hfilter, Finset.sum_singleton]
    change (if v ∈ ({j u} : Finset ι) then x u / (({j u} : Finset ι).card : ℝ) else 0) =
      (if j u = v then x u else 0)
    simp [eq_comm]
  · rw [Function.extend_apply' _ _ _ ht]
    have hfilter : Finset.univ.filter (fun a => sdEmb K A j a = t) = ∅ := by
      apply Finset.eq_empty_iff_forall_notMem.mpr
      intro a ha
      exact ht ⟨a, (Finset.mem_filter.mp ha).2⟩
    rw [hfilter, Finset.sum_empty]
    simp


open Set

private def tailChart (n : ℕ) (z : Ambient n) : Fin (n + 1) → ℝ :=
  Fin.cons (1 - ∑ i, WithLp.ofLp z i) (WithLp.ofLp z)

private theorem continuous_tailChart (n : ℕ) : Continuous (tailChart n) := by
  let E := PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin n => ℝ)
  have h (i : Fin n) : Continuous fun z : Ambient n => WithLp.ofLp z i :=
    (continuous_apply i).comp E.continuous
  apply continuous_pi
  intro i
  refine Fin.cases ?_ h i
  exact continuous_const.sub (continuous_finset_sum _ fun i _ => h i)

private theorem sum_tailChart (n : ℕ) (z : Ambient n) : ∑ i, tailChart n z i = 1 := by
  simp [tailChart, Fin.sum_univ_succ]

private def tailBody (n : ℕ) : Set (Ambient n) := {z | ∀ i, 0 ≤ tailChart n z i}

private theorem tailBody_closed (n : ℕ) : IsClosed (tailBody n) := by
  rw [show tailBody n = ⋂ i, {z | 0 ≤ tailChart n z i} by ext; simp [tailBody]]
  exact isClosed_iInter fun i =>
    isClosed_le continuous_const ((continuous_apply i).comp (continuous_tailChart n))

private theorem tailBody_convex (n : ℕ) : Convex ℝ (tailBody n) := by
  intro x hx y hy a b ha hb hab
  have he (i : Fin (n + 1)) :
      tailChart n (a • x + b • y) i = a * tailChart n x i + b * tailChart n y i := by
    refine Fin.cases ?_ (fun j => ?_) i
    · simp only [tailChart, Fin.cons_zero, WithLp.ofLp_add, WithLp.ofLp_smul,
        Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib, ← Finset.mul_sum]
      linarith
    · rfl
  intro i
  rw [he]
  exact add_nonneg (mul_nonneg ha (hx i)) (mul_nonneg hb (hy i))

private theorem open_tailCoord {n : ℕ} [Nonempty (Fin n)] (i : Fin (n + 1)) :
    IsOpenMap (fun z : Ambient n => tailChart n z i) := by
  let E := PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin n => ℝ)
  let sumL : (Fin n → ℝ) →L[ℝ] ℝ := ∑ j, ContinuousLinearMap.proj j
  refine Fin.cases ?_ (fun j => ?_) i
  · have hsum : Function.Surjective sumL := by
      classical
      obtain ⟨j⟩ := ‹Nonempty (Fin n)›
      intro r
      refine ⟨Pi.single j r, ?_⟩
      simp [sumL]
    have ha : IsOpenMap (fun x : ℝ => 1 - x) := (Homeomorph.subLeft 1).isOpenMap
    have he : (fun z : Ambient n => tailChart n z 0) =
        (fun x : ℝ => 1 - x) ∘ sumL ∘ E := by
      funext z
      simp [tailChart, sumL, E]
    rw [he]
    exact ha.comp (sumL.isOpenMap hsum |>.comp E.toHomeomorph.isOpenMap)
  · let pr : (Fin n → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj j
    have hpr : Function.Surjective pr := fun r => ⟨fun _ => r, rfl⟩
    exact (pr.isOpenMap hpr).comp E.toHomeomorph.isOpenMap

private theorem tailBody_interior {n : ℕ} [Nonempty (Fin n)] :
    interior (tailBody n) = {z | ∀ i, 0 < tailChart n z i} := by
  have h (i : Fin (n + 1)) :
      interior ((fun z => tailChart n z i) ⁻¹' Ici 0) =
        (fun z => tailChart n z i) ⁻¹' Ioi 0 := by
    rw [← interior_Ici, (open_tailCoord i).preimage_interior_eq_interior_preimage
      ((continuous_apply i).comp (continuous_tailChart n))]
  rw [show tailBody n = ⋂ i, (fun z => tailChart n z i) ⁻¹' Ici 0 by
    ext z; simp [tailBody, mem_preimage]]
  rw [interior_iInter_of_finite]
  simp only [h]
  ext z
  simp

private theorem tailBody_compact (n : ℕ) : IsCompact (tailBody n) := by
  let E := PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin n => ℝ)
  let drop : (Fin (n+1) → ℝ) → Ambient n := fun x => E.symm (fun j => x j.succ)
  have hd : Continuous drop := E.symm.continuous.comp (continuous_pi fun i => continuous_apply i.succ)
  have ht : tailBody n = drop '' stdSimplex ℝ (Fin (n+1)) := by
    ext z
    constructor
    · intro hz
      exact ⟨tailChart n z, ⟨hz, sum_tailChart n z⟩, by
        change E.symm (E z) = z
        exact E.symm_apply_apply z⟩
    · rintro ⟨x, hx, rfl⟩
      have he : tailChart n (drop x) = x := by
        funext i
        refine Fin.cases ?_ (fun j => ?_) i
        · have hs := hx.2
          rw [Fin.sum_univ_succ] at hs
          change 1 - ∑ j, E (E.symm (fun j => x j.succ)) j = x 0
          rw [E.apply_symm_apply]
          linarith
        · change E (E.symm (fun j => x j.succ)) j = x j.succ
          rw [E.apply_symm_apply]
      exact he ▸ hx.1
  rw [ht]
  exact (isCompact_stdSimplex ℝ (Fin (n+1))).image hd

private theorem tailBody_nonemptyInterior {n : ℕ} [Nonempty (Fin n)] :
    (interior (tailBody n)).Nonempty := by
  rw [tailBody_interior]
  let c : ℝ := (n + 1 : ℝ)⁻¹
  have hn : 0 < (n + 1 : ℝ) := by positivity
  have hc : 0 < c := inv_pos.mpr hn
  refine ⟨WithLp.toLp 2 (fun _ : Fin n => c), fun i => ?_⟩
  refine Fin.cases ?_ (fun _ => hc) i
  change 0 < 1 - ∑ _ : Fin n, c
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have he : (n + 1 : ℝ) * c = 1 := mul_inv_cancel₀ hn.ne'
  linarith

private def standardBoundary (n : ℕ) : Set (Fin (n+1) → ℝ) :=
  {x | x ∈ stdSimplex ℝ (Fin (n+1)) ∧ ∃ i, x i = 0}

private def standardBoundaryHomeomorph (n : ℕ) [Nonempty (Fin n)] :
    standardBoundary n ≃ₜ Metric.sphere (0 : Ambient n) 1 := by
  classical
  let E := PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin n => ℝ)
  have hmem (z : Ambient n) : z ∈ frontier (tailBody n) ↔
      tailChart n z ∈ standardBoundary n := by
    rw [frontier, (tailBody_closed n).closure_eq, tailBody_interior]
    change ((∀ i, 0 ≤ tailChart n z i) ∧ ¬∀ i, 0 < tailChart n z i) ↔ _
    simp only [not_forall]
    constructor
    · rintro ⟨hp, i, hi⟩
      exact ⟨⟨hp, sum_tailChart n z⟩, i, le_antisymm (le_of_not_gt hi) (hp i)⟩
    · rintro ⟨hp, i, hi⟩
      exact ⟨hp.1, i, by simp [hi]⟩
  let drop : (Fin (n+1) → ℝ) → Ambient n := fun x => E.symm (fun j => x j.succ)
  have hl (x : standardBoundary n) : tailChart n (drop x.val) = x.val := by
    funext i
    refine Fin.cases ?_ (fun j => ?_) i
    · have hs := x.property.1.2
      rw [Fin.sum_univ_succ] at hs
      change 1 - ∑ j, E (E.symm (fun j => x.val j.succ)) j = x.val 0
      rw [E.apply_symm_apply]
      linarith
    · change E (E.symm (fun j => x.val j.succ)) j = x.val j.succ
      rw [E.apply_symm_apply]
  let c : standardBoundary n ≃ₜ frontier (tailBody n) :=
    { toFun := fun x => ⟨drop x.val, (hmem _).mpr (hl x ▸ x.property)⟩
      invFun := fun z => ⟨tailChart n z.val, (hmem _).mp z.property⟩
      left_inv := fun x => Subtype.ext (hl x)
      right_inv := fun z => Subtype.ext (E.symm_apply_apply z.val)
      continuous_toFun := (E.symm.continuous.comp (continuous_pi fun i =>
        (continuous_apply i.succ).comp continuous_subtype_val)).subtype_mk _
      continuous_invFun := ((continuous_tailChart n).comp continuous_subtype_val).subtype_mk _ }
  have hex := exists_homeomorph_image_interior_closure_frontier_eq_unitBall
    (tailBody_convex n) tailBody_nonemptyInterior (tailBody_compact n).isBounded
  let h := Classical.choose hex
  have hh := (Classical.choose_spec hex).2.2
  exact c.trans ((h.image _).trans (Homeomorph.setCongr hh))

private def boundaryComplex (n : ℕ) [Nonempty (Fin n)] :
    AbstractSimplicialComplex (Fin (n+1)) where
  faces := {s | s.Nonempty ∧ ∃ j, j ∉ s}
  isRelLowerSet_faces := by
    rintro s ⟨hn, j, hj⟩
    exact ⟨hn, fun t ht htne => ⟨htne, j, fun h => hj (ht h)⟩⟩
  singleton_mem := by
    intro i
    letI : Nontrivial (Fin (n + 1)) := Fin.nontrivial_iff_two_le.mpr (by
      have := Fintype.card_pos (α := Fin n)
      simp at this
      omega)
    obtain ⟨j, hj⟩ := exists_ne i
    exact ⟨Finset.singleton_nonempty i, j, by simpa using hj⟩

private theorem realization_boundaryComplex (n : ℕ) [Nonempty (Fin n)] :
    realization (boundaryComplex n) = standardBoundary n := by
  classical
  ext x
  constructor
  · rintro ⟨hx, s, ⟨_, j, hj⟩, hz⟩
    exact ⟨hx, j, hz j hj⟩
  · rintro ⟨hx, j, hj⟩
    let s := Finset.univ.filter fun i => 0 < x i
    have hne : s.Nonempty := by
      by_contra h
      have hz (i : Fin (n + 1)) : x i = 0 := by
        by_contra hi
        exact h ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, (hx.1 i).lt_of_ne (Ne.symm hi)⟩⟩
      have hs := hx.2
      simp [hz] at hs
    exact ⟨hx, s, ⟨hne, j, by simp [s, hj]⟩, fun i hi =>
      le_antisymm (le_of_not_gt fun hp => hi (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hp⟩))
        (hx.1 i)⟩

private def boundarySphere (n : ℕ) [Nonempty (Fin n)] :
    SphereTriangulation n (boundaryComplex n) :=
  (Homeomorph.setCongr (realization_boundaryComplex n)).trans (standardBoundaryHomeomorph n)


private theorem mapped_faces {a : Type*} [DecidableEq a] (K : PreAbstractSimplicialComplex ι) (j : ι ↪ a) :
    (K.map j).faces = (fun s : Finset ι => s.map j) '' K.faces := by
  classical
  ext s
  simp [PreAbstractSimplicialComplex.map, Finset.map_eq_image]

private def relabel (K : AbstractSimplicialComplex ι) (e : ι ≃ κ) :
    AbstractSimplicialComplex κ := by
  classical
  refine PreAbstractSimplicialComplex.toAbstractSimplicialComplex κ
    (K.toPreAbstractSimplicialComplex.map e) ?_
  intro w
  exact ⟨{e.symm w}, K.singleton_mem _, by simp⟩

private theorem relabel_faces (K : AbstractSimplicialComplex ι) (e : ι ≃ κ) :
    (relabel K e).faces = (fun s : Finset ι => s.map e.toEmbedding) '' K.faces := by
  classical
  exact mapped_faces K.toPreAbstractSimplicialComplex e.toEmbedding

private theorem relabel_simplicial (K : AbstractSimplicialComplex ι) (e : ι ≃ κ) :
    IsSimplicialMap K (relabel K e) e := by
  classical
  intro s hs
  exact ⟨s, hs, rfl⟩

private theorem relabel_simplicial_symm (K : AbstractSimplicialComplex ι) (e : ι ≃ κ) :
    IsSimplicialMap (relabel K e) K e.symm := by
  classical
  rintro _ ⟨s, hs, rfl⟩
  simpa [Finset.image_image, Function.comp_def] using hs

private theorem pushCoords_equiv (e : ι ≃ κ) (x : ι → ℝ) :
    pushCoords e x = x ∘ e.symm := by
  rw [show (e : ι → κ) = e.toEmbedding from rfl, pushCoords_embedding]
  funext v
  have h := e.toEmbedding.injective.extend_apply x (0 : κ → ℝ) (e.symm v)
  simpa using h

private def relabelHomeomorph (K : AbstractSimplicialComplex ι) (e : ι ≃ κ) :
    poly K ≃ₜ poly (relabel K e) where
  toFun := polyMap (relabel_simplicial K e)
  invFun := polyMap (relabel_simplicial_symm K e)
  left_inv := by
    intro x
    apply Subtype.ext
    change pushCoords e.symm (pushCoords e x.val) = x.val
    rw [pushCoords_equiv, pushCoords_equiv]
    simp [Function.comp_def]
  right_inv := by
    intro x
    apply Subtype.ext
    change pushCoords e (pushCoords e.symm x.val) = x.val
    rw [pushCoords_equiv, pushCoords_equiv]
    simp [Function.comp_def]
  continuous_toFun := continuous_polyMap _
  continuous_invFun := continuous_polyMap _

private theorem relabel_extend {X : Type*} (j : X ↪ ι) (e : ι ≃ κ) (x : X → ℝ) :
    pushCoords e (Function.extend j x 0) = Function.extend (j.trans e.toEmbedding) x 0 := by
  rw [pushCoords_equiv]
  funext v
  by_cases hv : ∃ u, j u = e.symm v
  · obtain ⟨u, hu⟩ := hv
    have hv' : (j.trans e.toEmbedding) u = v := by
      change e (j u) = v
      simp [hu]
    change Function.extend j x 0 (e.symm v) = _
    rw [← hu, j.injective.extend_apply, ← hv', (j.trans e.toEmbedding).injective.extend_apply]
  · have hn : ¬∃ u, (j.trans e.toEmbedding) u = v := by
      rintro ⟨u, hu⟩
      exact hv ⟨u, by simpa using congrArg e.symm hu⟩
    change Function.extend j x 0 (e.symm v) = _
    rw [Function.extend_apply' _ _ _ hv, Function.extend_apply' _ _ _ hn]
    rfl


section

open Metric

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

private def faceCenter (p : ι → E) (s : Finset ι) : E :=
  (s.card : ℝ)⁻¹ • ∑ i ∈ s, p i

private theorem faceCenter_mem {p : ι → E} {s b : Finset ι}
    (hb : b.Nonempty) (hbs : b ⊆ s) :
    faceCenter p b ∈ convexHull ℝ (p '' (s : Set ι)) := by
  have hcard : 0 < (b.card : ℝ) := by exact_mod_cast hb.card_pos
  simpa [faceCenter, Finset.centerMass] using
    (Finset.centerMass_mem_convexHull b (w := fun _ => (1 : ℝ))
      (z := p) (fun _ _ => zero_le_one)
      (by simpa using hcard) (fun i hi => mem_image_of_mem _ (hbs hi)))

private theorem faceCenter_dist {p : ι → E} {s b c : Finset ι}
    (hb : b.Nonempty) (hbc : b ⊆ c) (hcs : c ⊆ s)
    {D d : ℝ} (hD : 1 ≤ D) (hcD : (c.card : ℝ) ≤ D) (hd : 0 ≤ d)
    (hp : ∀ i ∈ s, ∀ j ∈ s, dist (p i) (p j) ≤ d) :
    dist (faceCenter p b) (faceCenter p c) ≤ (1 - D⁻¹) * d := by
  classical
  by_cases hbe : b = c
  · subst c
    rw [dist_self]
    exact mul_nonneg (sub_nonneg.mpr (inv_le_one_of_one_le₀ hD)) hd
  let a := c \ b
  have ha : a.Nonempty := Finset.sdiff_nonempty.mpr fun hcb =>
    hbe (Finset.Subset.antisymm hbc hcb)
  have hac : a ⊆ c := Finset.sdiff_subset
  have hc : c.Nonempty := hb.mono hbc
  have hbpos : 0 < (b.card : ℝ) := by exact_mod_cast hb.card_pos
  have hapos : 0 < (a.card : ℝ) := by exact_mod_cast ha.card_pos
  have hcpos : 0 < (c.card : ℝ) := by exact_mod_cast hc.card_pos
  have hcards : (a.card : ℝ) + (b.card : ℝ) = (c.card : ℝ) := by
    exact_mod_cast Finset.card_sdiff_add_card_eq_card hbc
  have hsum : (∑ i ∈ a, p i) + (∑ i ∈ b, p i) = ∑ i ∈ c, p i :=
    Finset.sum_sdiff hbc
  have he :
      faceCenter p b - faceCenter p c =
        ((a.card : ℝ) / (c.card : ℝ)) • (faceCenter p b - faceCenter p a) := by
    have hcoe : (b.card : ℝ)⁻¹ - (c.card : ℝ)⁻¹ =
        ((a.card : ℝ) / (c.card : ℝ)) * (b.card : ℝ)⁻¹ := by
      field_simp
      linarith
    have hcoe' : (c.card : ℝ)⁻¹ =
        ((a.card : ℝ) / (c.card : ℝ)) * (a.card : ℝ)⁻¹ := by field_simp
    rw [faceCenter, faceCenter, faceCenter, ← hsum, smul_add, smul_sub, smul_smul,
      smul_smul, ← hcoe, ← hcoe', sub_smul]
    abel
  have hb₁ : (1 : ℝ) ≤ b.card := by exact_mod_cast hb.card_pos
  have hl : D⁻¹ ≤ (b.card : ℝ) / (c.card : ℝ) := by
    calc
      D⁻¹ ≤ (c.card : ℝ)⁻¹ := inv_anti₀ hcpos hcD
      _ ≤ (b.card : ℝ) / (c.card : ℝ) := by
        simpa only [div_eq_mul_inv, one_mul] using
          mul_le_mul_of_nonneg_right hb₁ (inv_nonneg.mpr hcpos.le)
  have hq : (a.card : ℝ) / (c.card : ℝ) ≤ 1 - D⁻¹ := by
    have h : (a.card : ℝ) / (c.card : ℝ) + (b.card : ℝ) / (c.card : ℝ) = 1 := by
      rw [← add_div, hcards, div_self hcpos.ne']
    linarith
  have hdist : dist (faceCenter p b) (faceCenter p a) ≤ d := by
    have hbound : Bornology.IsBounded (p '' (s : Set ι)) :=
      (s.finite_toSet.image p).isBounded
    have hbdiam : diam (p '' (s : Set ι)) ≤ d := by
      apply diam_le_of_forall_dist_le hd
      rintro _ ⟨i, hi, rfl⟩ _ ⟨j, hj, rfl⟩
      exact hp i hi j hj
    calc
      _ ≤ diam (convexHull ℝ (p '' (s : Set ι))) :=
        dist_le_diam_of_mem (isBounded_convexHull.mpr hbound) (faceCenter_mem hb (hbc.trans hcs))
          (faceCenter_mem ha (hac.trans hcs))
      _ = diam (p '' (s : Set ι)) := convexHull_diam _
      _ ≤ d := hbdiam
  rw [dist_eq_norm, he, norm_smul, Real.norm_eq_abs, abs_of_nonneg (div_nonneg hapos.le hcpos.le),
    ← dist_eq_norm]
  exact (mul_le_mul_of_nonneg_left hdist (div_nonneg hapos.le hcpos.le)).trans
    (mul_le_mul_of_nonneg_right hq hd)

private theorem faceCenter_height {p : ι → ℝ} {s : Finset ι} {D H : ℝ}
    (hD : (s.card : ℝ) ≤ D) (hH : 0 ≤ H)
    (hp : ∀ i ∈ s, p i ≤ H) (hz : ∃ i ∈ s, p i = 0) :
    faceCenter p s ≤ (1 - D⁻¹) * H := by
  classical
  obtain ⟨i, hi, hzero⟩ := hz
  have hpos : 0 < (s.card : ℝ) := by exact_mod_cast (Finset.card_pos.mpr ⟨i, hi⟩)
  have hsum : ∑ j ∈ s, p j ≤ ((s.card : ℝ) - 1) * H := by
    rw [← Finset.sum_erase_add _ _ hi, hzero, add_zero]
    calc
      _ ≤ ∑ j ∈ s.erase i, H := Finset.sum_le_sum fun j hj => hp j (Finset.mem_of_mem_erase hj)
      _ = ((s.card : ℝ) - 1) * H := by
        simp only [Finset.sum_const, nsmul_eq_mul]
        congr 1
        rw [Finset.card_erase_of_mem hi, Nat.cast_sub (Finset.card_pos.mpr ⟨i, hi⟩), Nat.cast_one]
  change (s.card : ℝ)⁻¹ * (∑ j ∈ s, p j) ≤ _
  calc
    _ ≤ (s.card : ℝ)⁻¹ * (((s.card : ℝ) - 1) * H) :=
      mul_le_mul_of_nonneg_left hsum (inv_nonneg.mpr hpos.le)
    _ = (1 - (s.card : ℝ)⁻¹) * H := by
      rw [← mul_assoc, mul_sub, inv_mul_cancel₀ hpos.ne', mul_one]
    _ ≤ _ := mul_le_mul_of_nonneg_right (sub_le_sub_left (inv_anti₀ hpos hD) _) hH


private def weighted (p : ι → E) (x : ι → ℝ) : E := ∑ u, x u • p u

open scoped Classical in
private theorem weighted_restrict (p : ι → E) (s : Finset ι) {x : ι → ℝ}
    (hx : ∀ u ∉ s, x u = 0) :
    weighted p x = ∑ u ∈ s, x u • p u := by
  unfold weighted
  exact (Finset.sum_subset (Finset.subset_univ _) (fun u _ hu => by simp [hx u hu])).symm

private def basisCoords (u : ι) : ι → ℝ := by
  classical
  exact Pi.single u 1

private theorem sum_basisCoords (v : ι) : ∑ i, basisCoords v i = 1 := by
  classical
  exact Fintype.sum_pi_single' v (1 : ℝ)

private theorem weighted_id (x : ι → ℝ) :
    weighted basisCoords x = x := by
  classical
  funext v
  simp [weighted, basisCoords, Finset.sum_apply, Pi.single_apply, Pi.smul_apply, smul_eq_mul]

private theorem weighted_vertex (K : AbstractSimplicialComplex ι) (p : ι → E) (v : ι) :
    weighted p (vertex K v).val = p v := by
  classical
  rw [weighted_restrict p {v}]
  · simp [vertex, uniformCoords]
  · intro u hu
    simp [vertex, uniformCoords, hu]

private theorem weighted_sd {K : AbstractSimplicialComplex ι}
    {A : PreAbstractSimplicialComplex ι} (p : ι → E) (x : SdVertex K A → ℝ) :
    weighted p (flatten (sdWeight x)) = weighted (fun t : SdVertex K A => faceCenter p t.val) x := by
  classical
  unfold weighted
  simp only [sd_coords, Finset.sum_smul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro t _
  simp only [ite_smul, zero_smul, ← Finset.sum_filter]
  rw [show Finset.univ.filter (fun u => u ∈ t.val) = t.val by ext u; simp]
  rw [← Finset.smul_sum, faceCenter, smul_smul, div_eq_mul_inv]

private theorem weighted_mem (p : ι → E) {s : Finset ι} {x : ι → ℝ}
    (hx : x ∈ stdSimplex ℝ ι) (hzero : ∀ u ∉ s, x u = 0) :
    weighted p x ∈ convexHull ℝ (p '' (s : Set ι)) := by
  classical
  have hsum : ∑ u ∈ s, x u = 1 :=
    (Finset.sum_subset (Finset.subset_univ _) (fun u _ hu => hzero u hu)).trans hx.2
  rw [weighted_restrict p s hzero]
  simpa only [Finset.centerMass, hsum, inv_one, one_smul] using
    s.centerMass_mem_convexHull (w := x) (z := p) (fun i _ => hx.1 i)
      (hsum.symm ▸ zero_lt_one) (fun i hi => mem_image_of_mem _ hi)

private theorem weighted_height (p : ι → E) (L : E →ₗ[ℝ] ℝ) (x : ι → ℝ) :
    L (weighted p x) = weighted (L ∘ p) x := by
  simp [weighted, map_sum]

private theorem center_height (p : ι → E) (L : E →ₗ[ℝ] ℝ) (s : Finset ι) :
    L (faceCenter p s) = faceCenter (L ∘ p) s := by
  simp [faceCenter, map_sum]

private theorem weighted_le {p : ι → ℝ} {s : Finset ι} {x : ι → ℝ} {H : ℝ}
    (hx : x ∈ stdSimplex ℝ ι) (hzero : ∀ u ∉ s, x u = 0) (hp : ∀ u ∈ s, p u ≤ H) :
    weighted p x ≤ H := by
  classical
  have hsum : ∑ u ∈ s, x u = 1 :=
    (Finset.sum_subset (Finset.subset_univ _) (fun u _ hu => hzero u hu)).trans hx.2
  rw [weighted_restrict p s hzero]
  simp only [smul_eq_mul]
  calc
    _ ≤ ∑ u ∈ s, x u * H :=
      Finset.sum_le_sum fun u hu => mul_le_mul_of_nonneg_left (hp u hu) (hx.1 u)
    _ = H := by rw [← Finset.sum_mul, hsum, one_mul]

private theorem center_le {p : ι → ℝ} {s : Finset ι} {H : ℝ}
    (hs : s.Nonempty) (hp : ∀ u ∈ s, p u ≤ H) : faceCenter p s ≤ H := by
  have hc : 0 < (s.card : ℝ) := by exact_mod_cast hs.card_pos
  have hsum : ∑ u ∈ s, p u ≤ (s.card : ℝ) * H := by
    simpa only [Finset.sum_const, nsmul_eq_mul] using
      (Finset.sum_le_sum hp : ∑ u ∈ s, p u ≤ ∑ _ ∈ s, H)
  change (s.card : ℝ)⁻¹ * (∑ u ∈ s, p u) ≤ H
  calc
    _ ≤ (s.card : ℝ)⁻¹ * ((s.card : ℝ) * H) :=
      mul_le_mul_of_nonneg_left hsum (inv_nonneg.mpr hc.le)
    _ = H := by rw [← mul_assoc, inv_mul_cancel₀ hc.ne', one_mul]

private theorem hull_dist {p : ι → E} {s : Finset ι} {x y : E} {d : ℝ} (hd : 0 ≤ d)
    (hp : ∀ i ∈ s, ∀ j ∈ s, dist (p i) (p j) ≤ d)
    (hx : x ∈ convexHull ℝ (p '' (s : Set ι))) (hy : y ∈ convexHull ℝ (p '' (s : Set ι))) :
    dist x y ≤ d := by
  have hb : Bornology.IsBounded (p '' (s : Set ι)) := (s.finite_toSet.image p).isBounded
  calc
    _ ≤ diam (convexHull ℝ (p '' (s : Set ι))) :=
      dist_le_diam_of_mem (isBounded_convexHull.mpr hb) hx hy
    _ = diam (p '' (s : Set ι)) := convexHull_diam _
    _ ≤ d := by
      apply diam_le_of_forall_dist_le hd
      rintro _ ⟨i, hi, rfl⟩ _ ⟨j, hj, rfl⟩
      exact hp i hi j hj

private theorem subdivision_bounds {K : AbstractSimplicialComplex ι}
    {A : PreAbstractSimplicialComplex ι} {P : Finset (SdVertex K A)}
    (hP : P ∈ (subdivision K A).faces)
    {p : ι → E} {h : ι → ℝ} {D : ℝ} (hD : 1 ≤ D)
    (hcard : ∀ s ∈ K.faces, (s.card : ℝ) ≤ D)
    (hzero : ∀ i : ι, ({i} : Finset ι) ∈ A.faces → h i = 0) :
    ∃ s ∈ K.faces, ∀ {d H : ℝ}, 0 ≤ d → 0 ≤ H →
      (∀ i ∈ s, ∀ j ∈ s, dist (p i) (p j) ≤ d) →
      (∀ i ∈ s, h i ≤ H) →
      ((∀ u ∈ P, ∀ v ∈ P, dist (faceCenter p u.val) (faceCenter p v.val) ≤ (1 - D⁻¹) * d) ∧
        (∀ u ∈ P, faceCenter h u.val ≤ H)) ∨
      ((∀ u ∈ P, ∀ v ∈ P, dist (faceCenter p u.val) (faceCenter p v.val) ≤ d) ∧
        (∀ u ∈ P, faceCenter h u.val ≤ (1 - D⁻¹) * H)) := by
  classical
  obtain ⟨_, ⟨s, hs, hcar⟩, b, hb, hn, hsing, hbase, hchain⟩ := hP
  refine ⟨s, hs, ?_⟩
  intro d H hd hH hdiam hheight
  have hp (u : SdVertex K A) (hu : u ∈ P) := mark_pos.mpr ⟨u, hu, rfl⟩
  have hn' (u : SdVertex K A) : u.val.Nonempty := (K.isRelLowerSet_faces u.property.1).1
  by_cases he : ∃ u ∈ P, u.val ∈ A.faces
  · right
    refine ⟨fun u hu v hv => hull_dist hd hdiam (faceCenter_mem (hn' u) (hcar u hu))
      (faceCenter_mem (hn' v) (hcar v hv)), ?_⟩
    obtain ⟨v, hv, hvA⟩ := he
    obtain ⟨i, hi, hvi⟩ := hsing v.val (hp v hv) hvA
    have hz : h i = 0 := hzero i (hvi ▸ hvA)
    intro u hu
    apply faceCenter_height (hcard _ u.property.1) hH (fun j hj => hheight j (hcar u hu hj))
    by_cases huA : u.val ∈ A.faces
    · obtain ⟨j, -, huj⟩ := hsing u.val (hp u hu) huA
      exact ⟨j, huj.symm ▸ Finset.mem_singleton_self j, hzero j (huj ▸ huA)⟩
    · exact ⟨i, hbase u.val (hp u hu) huA hi, hz⟩
  · left
    have ha (u : SdVertex K A) (hu : u ∈ P) : u.val ∉ A.faces := fun h => he ⟨u, hu, h⟩
    refine ⟨?_, fun u hu => center_le (hn' u) (fun j hj => hheight j (hcar u hu hj))⟩
    intro u hu v hv
    rcases hchain u.val v.val (hp u hu) (hp v hv) (ha u hu) (ha v hv) with huv | hvu
    · exact faceCenter_dist (hn' u) huv (hcar v hv) hD (hcard _ v.property.1) hd hdiam
    · rw [dist_comm]
      exact faceCenter_dist (hn' v) hvu (hcar u hu) hD (hcard _ u.property.1) hd hdiam


end

private theorem extend_vertex {X I : Type*} [Fintype X] [Fintype I]
    (T : AbstractSimplicialComplex X) (K : AbstractSimplicialComplex I)
    (j : X ↪ I) (v : X) :
    Function.extend j (vertex T v).val 0 = (vertex K (j v)).val := by
  classical
  funext u
  by_cases hu : ∃ w, j w = u
  · obtain ⟨w, rfl⟩ := hu
    rw [j.injective.extend_apply]
    simp [vertex, uniformCoords, j.injective.eq_iff]
  · rw [Function.extend_apply' _ _ _ hu]
    have hv : u ≠ j v := fun h => hu ⟨v, h.symm⟩
    simp [vertex, uniformCoords, hv]

private def embedPoly {X I : Type*} [Fintype X] [Fintype I]
    {T : AbstractSimplicialComplex X} {K : AbstractSimplicialComplex I}
    {j : X ↪ I} (hj : ∀ s ∈ T.faces, s.map j ∈ K.faces) : poly T → poly K :=
  polyMap (f := j) (by classical simpa only [IsSimplicialMap, Finset.map_eq_image] using hj)

private theorem embedPoly_val {X I : Type*} [Fintype X] [Fintype I]
    {T : AbstractSimplicialComplex X} {K : AbstractSimplicialComplex I}
    {j : X ↪ I} (hj : ∀ s ∈ T.faces, s.map j ∈ K.faces) (x : poly T) :
    (embedPoly hj x).val = Function.extend j x.val 0 :=
  pushCoords_embedding j x.val

open scoped Classical in
private theorem subdivision_embedPoly {X I : Type*} [Fintype X] [Fintype I]
    {T : AbstractSimplicialComplex X} {K : AbstractSimplicialComplex I}
    {j : X ↪ I} (hj : ∀ s ∈ T.faces, s.map j ∈ K.faces)
    (x : poly T) :
    ∃ hj' : ∀ s ∈ T.faces,
        s.map (sdEmb K (T.toPreAbstractSimplicialComplex.map j) j) ∈
          (subdivision K (T.toPreAbstractSimplicialComplex.map j)).faces,
      subdivisionHomeomorph K (T.toPreAbstractSimplicialComplex.map j) (embedPoly hj' x) =
        embedPoly hj x := by
  let A := T.toPreAbstractSimplicialComplex.map j
  have hj' : ∀ s ∈ T.faces, s.map (sdEmb K A j) ∈ (subdivision K A).faces := by
    intro s hs
    apply sdEmb_face K A j (T.isRelLowerSet_faces hs).1 (hj s hs)
    change s.map j ∈ (T.toPreAbstractSimplicialComplex.map j).faces
    rw [mapped_faces]
    exact ⟨s, hs, rfl⟩
  refine ⟨hj', Subtype.ext ?_⟩
  change flatten (sdWeight (embedPoly hj' x).val) = (embedPoly hj x).val
  rw [embedPoly_val, embedPoly_val, sd_extend]

private theorem iter_refine {M X : ℕ} (K : AbstractSimplicialComplex (Fin M))
    (T : AbstractSimplicialComplex (Fin X)) (j₀ : Fin X ↪ Fin M)
    (hj₀ : ∀ s ∈ T.faces, s.map j₀ ∈ K.faces)
    (L : (Fin M → ℝ) →ₗ[ℝ] ℝ)
    (hzero : ∀ v, L ((embedPoly hj₀ (vertex T v)).val) = 0)
    (D B H : ℝ) (hD : 1 ≤ D) (hB : 0 ≤ B) (hH : 0 ≤ H)
    (hcard : ∀ s ∈ K.faces, (s.card : ℝ) ≤ D)
    (hdiam : ∀ i j : Fin M, dist (basisCoords i) (basisCoords j) ≤ B)
    (hheight : ∀ i : Fin M, L (basisCoords i) ≤ H) (N : ℕ) :
    ∃ (I : Type) (inst : Fintype I), letI := inst
      ∃ (K' : AbstractSimplicialComplex I) (j : Fin X ↪ I)
        (hj : ∀ s ∈ T.faces, s.map j ∈ K'.faces)
        (e : poly K' ≃ₜ poly K) (p : I → (Fin M → ℝ)),
        (∀ x : poly T, e (embedPoly hj x) = embedPoly hj₀ x) ∧
        (∀ x : poly K', (e x).val = weighted p x.val) ∧
        (∀ s ∈ K'.faces, (s.card : ℝ) ≤ D) ∧
        (∀ s ∈ K'.faces, ∃ a b : ℕ, a + b = N ∧
          (∀ i ∈ s, ∀ j ∈ s, dist (p i) (p j) ≤ (1 - D⁻¹)^a * B) ∧
          (∀ i ∈ s, L (p i) ≤ (1 - D⁻¹)^b * H)) := by
  classical
  let q := 1 - D⁻¹
  have hq : 0 ≤ q := sub_nonneg.mpr (inv_le_one_of_one_le₀ hD)
  induction N with
  | zero =>
    refine ⟨Fin M, inferInstance, K, j₀, hj₀, Homeomorph.refl _, _, fun _ => rfl,
      fun x => (weighted_id x.val).symm, hcard, ?_⟩
    intro s hs
    exact ⟨0, 0, rfl, fun i _ j _ => by simpa using hdiam i j,
      fun i _ => by simpa using hheight i⟩
  | succ N ih =>
    obtain ⟨I, inst, K', j, hj, e, p, he, hp, hcard', hN⟩ := ih
    let A := T.toPreAbstractSimplicialComplex.map j
    let j' := sdEmb K' A j
    have hj' : ∀ s ∈ T.faces, s.map j' ∈ (subdivision K' A).faces := by
      intro s hs
      apply sdEmb_face K' A j (T.isRelLowerSet_faces hs).1 (hj s hs)
      change s.map j ∈ (T.toPreAbstractSimplicialComplex.map j).faces
      rw [mapped_faces]
      exact ⟨s, hs, rfl⟩
    refine ⟨SdVertex K' A, inferInstance, subdivision K' A, j', hj',
      (subdivisionHomeomorph K' A).trans e, fun t => faceCenter p t.val, ?_, ?_, ?_, ?_⟩
    · intro x
      obtain ⟨_, hx⟩ := subdivision_embedPoly hj x
      change e (subdivisionHomeomorph K' A (embedPoly hj' x)) = _
      rw [hx, he]
    · intro x
      change (e (sdMap x)).val = _
      rw [hp, show (sdMap x).val = flatten (sdWeight x.val) from rfl, weighted_sd]
    · intro s hs
      obtain ⟨t, ht, -, hst⟩ := sd_face_card_le hs
      exact (by exact_mod_cast hst : (s.card : ℝ) ≤ t.card).trans (hcard' t ht)
    · intro s hs
      have hz (i : I) (hi : ({i} : Finset I) ∈ A.faces) : (L ∘ p) i = 0 := by
        change ({i} : Finset I) ∈ (T.toPreAbstractSimplicialComplex.map j).faces at hi
        rw [mapped_faces] at hi
        obtain ⟨t, ht, htj⟩ := hi
        obtain ⟨v, hv⟩ := (T.isRelLowerSet_faces ht).1
        have hjv : j v = i := Finset.mem_singleton.mp (htj ▸ Finset.mem_map.mpr ⟨v, hv, rfl⟩)
        have hpt : (e (vertex K' (j v))).val = p (j v) :=
          (hp _).trans (weighted_vertex K' p _)
        have hb : embedPoly hj (vertex T v) = vertex K' (j v) := by
          apply Subtype.ext
          rw [embedPoly_val, extend_vertex]
        change L (p i) = 0
        rw [← hjv, ← hpt, ← hb, he]
        exact hzero v
      obtain ⟨t, ht, hstep⟩ := subdivision_bounds (p := p) (h := L ∘ p) hs hD hcard' hz
      obtain ⟨a, b, hab, hd, hh⟩ := hN t ht
      rcases hstep (mul_nonneg (pow_nonneg hq _) hB) (mul_nonneg (pow_nonneg hq _) hH)
          hd hh with ⟨hd', hh'⟩ | ⟨hd', hh'⟩
      · refine ⟨a+1, b, by omega, ?_, ?_⟩
        · intro u hu v hv
          calc
            _ ≤ q * (q^a * B) := hd' u hu v hv
            _ = q^(a+1) * B := by rw [pow_succ']; ring
        · intro u hu
          rw [center_height]
          exact hh' u hu
      · refine ⟨a, b+1, by omega, hd', ?_⟩
        intro u hu
        rw [center_height]
        calc
          _ ≤ q * (q^b * H) := hh' u hu
          _ = q^(b+1) * H := by rw [pow_succ']; ring

private theorem single_dist_le_one {M : ℕ} (i j : Fin M) :
    dist (basisCoords i) (basisCoords j) ≤ 1 := by
  apply (dist_pi_le_iff zero_le_one).2
  intro u
  rw [Real.dist_eq]
  simp only [basisCoords, Pi.single_apply]
  split_ifs <;> norm_num

private theorem fine_refinement {M X : ℕ} (K : AbstractSimplicialComplex (Fin M))
    (T : AbstractSimplicialComplex (Fin X)) (j₀ : Fin X ↪ Fin M)
    (hj₀ : ∀ s ∈ T.faces, s.map j₀ ∈ K.faces)
    (L : (Fin M → ℝ) →ₗ[ℝ] ℝ)
    (hzero : ∀ v, L ((embedPoly hj₀ (vertex T v)).val) = 0)
    (hheight : ∀ i : Fin M, L (basisCoords i) ≤ 1)
    (ε : ℝ) (hε : 0 < ε) :
    ∃ (I : Type) (inst : Fintype I), letI := inst
      ∃ (K' : AbstractSimplicialComplex I) (j : Fin X ↪ I)
        (hj : ∀ s ∈ T.faces, s.map j ∈ K'.faces)
        (e : poly K' ≃ₜ poly K) (p : I → (Fin M → ℝ)),
        (∀ x : poly T, e (embedPoly hj x) = embedPoly hj₀ x) ∧
        (∀ x : poly K', (e x).val = weighted p x.val) ∧
        (∀ s ∈ K'.faces,
          (∀ i ∈ s, ∀ j ∈ s, dist (p i) (p j) ≤ ε) ∨ (∀ i ∈ s, L (p i) ≤ ε)) := by
  let D : ℝ := (M : ℝ) + 1
  have hD : 1 ≤ D := by dsimp [D]; linarith [Nat.cast_nonneg (α := ℝ) M]
  have hD' : 0 < D := zero_lt_one.trans_le hD
  let q := 1 - D⁻¹
  have hq : 0 ≤ q := sub_nonneg.mpr (inv_le_one_of_one_le₀ hD)
  have hq' : q < 1 := sub_lt_self _ (inv_pos.mpr hD')
  have hsmall := (tendsto_pow_atTop_nhds_zero_of_lt_one hq hq').eventually
    (gt_mem_nhds hε)
  obtain ⟨N, hN⟩ := hsmall.exists
  have hN' : q^N < ε := hN
  have hc (s : Finset (Fin M)) : (s.card : ℝ) ≤ D := by
    have hs : s.card ≤ M := by simpa using s.card_le_univ
    have hs' : (s.card : ℝ) ≤ M := by exact_mod_cast hs
    dsimp [D]
    linarith
  obtain ⟨I, inst, K', j, hj, e, p, he, hp, -, hh⟩ :=
    iter_refine K T j₀ hj₀ L hzero D 1 1 hD zero_le_one zero_le_one
      (fun s _ => hc s) single_dist_le_one hheight (N+N)
  refine ⟨I, inst, K', j, hj, e, p, he, hp, ?_⟩
  intro s hs
  obtain ⟨a, b, hab, ha, hb⟩ := hh s hs
  have hpow (i : ℕ) (hi : N ≤ i) : q^i * 1 ≤ ε := by
    rw [mul_one]
    exact (pow_le_pow_of_le_one hq hq'.le hi).trans hN'.le
  by_cases h : N ≤ a
  · exact Or.inl (fun i hi j hj => (ha i hi j hj).trans (hpow a h))
  · exact Or.inr (fun i hi => (hb i hi).trans (hpow b (by omega)))

private theorem weighted_coord_positive {M : ℕ} {p : ι → (Fin M → ℝ)} {x : ι → ℝ}
    (hx : ∀ i, 0 ≤ x i) (hp : ∀ i u, 0 ≤ p i u) {v : ι} {u : Fin M}
    (hv : 0 < x v) (hu : 0 < p v u) :
    0 < weighted p x u := by
  classical
  simp only [weighted, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  exact (mul_pos hv hu).trans_le
    (Finset.single_le_sum (fun i _ => mul_nonneg (hx i) (hp i u)) (Finset.mem_univ v))

private theorem lebesgue_poly {K : AbstractSimplicialComplex ι}
    {C : AbstractSimplicialComplex κ} (F : poly K → poly C) (hF : Continuous F) :
    ∃ δ > 0, ∀ z : poly K, ∃ c : κ, ∀ y : poly K, dist y z < δ → 0 < (F y).val c := by
  let O (v : κ) : Set (poly K) := {z | 0 < (F z).val v}
  have hOpen (v : κ) : IsOpen (O v) :=
    isOpen_lt continuous_const ((continuous_apply v).comp (continuous_subtype_val.comp hF))
  have hCover : (Set.univ : Set (poly K)) ⊆ ⋃ v, O v := by
    intro z _
    obtain ⟨v, hv⟩ := posSupport_nonempty (F z).property.1
    exact Set.mem_iUnion.mpr ⟨v, mem_posSupport.mp hv⟩
  letI : CompactSpace (poly K) := isCompact_iff_compactSpace.mp (compact_poly K)
  obtain ⟨δ, hδ, hballs⟩ := lebesgue_number_lemma_of_metric isCompact_univ hOpen hCover
  exact ⟨δ, hδ, fun z => by
    obtain ⟨v, hv⟩ := hballs z (Set.mem_univ _)
    exact ⟨v, fun y hy => hv (Metric.mem_ball.mpr hy)⟩⟩

private theorem relative_simplicial_approx {n m : ℕ} (T : AbstractSimplicialComplex (Fin m))
    (C : AbstractSimplicialComplex κ) (e : SphereTriangulation n T) {f : Fin m → κ}
    (hf : IsSimplicialMap T C f) (hF : fillsContinuously T C e hf) :
    ExtendsOverBall n T C e f := by
  classical
  obtain ⟨F, hF, hFb⟩ := hF
  let K := coneComplex T
  let j₀ := Fin.succEmb m
  have hj₀ : ∀ s ∈ T.faces, s.map j₀ ∈ K.faces := (coneTriangulates e).1
  let L : (Fin (m + 1) → ℝ) →ₗ[ℝ] ℝ := LinearMap.proj 0
  have hzero (v : Fin m) : L (embedPoly hj₀ (vertex T v)).val = 0 := by
    rw [embedPoly_val]
    change Function.extend j₀ (vertex T v).val 0 0 = 0
    rw [Function.extend_apply' _ _ _ (by
      rintro ⟨u, hu⟩
      exact Fin.succ_ne_zero u hu)]
    rfl
  have hheight (u : Fin (m + 1)) : L (basisCoords u) ≤ 1 := by
    change basisCoords u 0 ≤ 1
    simp only [basisCoords, Pi.single_apply]
    split_ifs <;> norm_num
  let Q := coneFillPinched e F
  obtain ⟨δ, hδ, hball⟩ := lebesgue_poly Q (continuous_coneFillPinched e hF)
  let ε := min (δ / 2) (1 / 4 : ℝ)
  have hε : 0 < ε := lt_min (half_pos hδ) (by norm_num)
  have hεδ : ε < δ := (min_le_left _ _).trans_lt (by linarith)
  have hε₄ : ε ≤ 1 / 4 := min_le_right _ _
  obtain ⟨I, inst, U, j, hj, r, p, hr, hp, hsmall⟩ :=
    fine_refinement K T j₀ hj₀ L hzero hheight ε hε
  have hpv (v : I) : (r (vertex U v)).val = p v :=
    (hp _).trans (weighted_vertex U p _)
  have hpv' (v : I) : p v ∈ stdSimplex ℝ (Fin (m+1)) :=
    hpv v ▸ (r (vertex U v)).property.1
  have hpj (w : Fin m) : p (j w) = (vertex K (j₀ w)).val := by
    have h₁ : embedPoly hj (vertex T w) = vertex U (j w) := by
      apply Subtype.ext
      rw [embedPoly_val, extend_vertex]
    have h₂ : embedPoly hj₀ (vertex T w) = vertex K (j₀ w) := by
      apply Subtype.ext
      rw [embedPoly_val, extend_vertex]
    rw [← hpv, ← h₁, hr, h₂]
  have hpj₀ (w : Fin m) : L (p (j w)) = 0 := by
    rw [← hpv]
    have hh : vertex U (j w) = embedPoly hj (vertex T w) := by
      apply Subtype.ext
      rw [embedPoly_val, extend_vertex]
    rw [hh, hr]
    exact hzero w
  have hstar (v : I) : ∃ c : κ, (∀ w : Fin m, j w = v → c = f w) ∧
      ∀ x : poly U, 0 < x.val v → 0 < (Q (r x)).val c := by
    by_cases hv : L (p v) ≤ 1 / 4
    · have hno : ∃ w : Fin m, 0 < p v w.succ := by
        by_contra! h
        have hzero' (w : Fin m) : p v w.succ = 0 :=
          le_antisymm (h w) ((hpv' v).1 w.succ)
        have hh := (hpv' v).2
        rw [Fin.sum_univ_succ] at hh
        simp [hzero'] at hh
        change p v 0 ≤ 1 / 4 at hv
        linarith
      obtain ⟨w, hu'⟩ := hno
      refine ⟨f w, ?_, ?_⟩
      · intro a ha
        rw [← ha, hpj] at hu'
        have hwa : w = a := by
          by_contra hwa
          have hneq : w.succ ≠ j₀ a := fun h => hwa (Fin.succ_injective _ h)
          simpa [vertex, uniformCoords, hneq] using hu'
        rw [hwa]
      · intro x hx
        apply coneFillPinched_positive e hf hFb (v := w)
        · let s := posSupport x.val
          have hs := ((mem_poly_iff U).mp x.property).2
          have hvs : v ∈ s := mem_posSupport.mpr hx
          have hz (a : I) (ha : a ∉ s) : x.val a = 0 :=
            le_antisymm (le_of_not_gt fun h => ha (mem_posSupport.mpr h)) (x.property.1.1 a)
          change L (r x).val ≤ 1 / 2
          rw [hp, weighted_height]
          refine weighted_le x.property.1 hz (fun a ha => ?_)
          rcases hsmall s hs with hd | hh
          · have hd' := (dist_pi_le_iff hε.le).mp (hd a ha v hvs) 0
            have hh' := (abs_le.mp (by simpa [Real.dist_eq] using hd')).2
            change p v 0 ≤ 1 / 4 at hv
            change p a 0 ≤ 1 / 2
            linarith
          · exact (hh a ha).trans (hε₄.trans (by norm_num))
        · rw [hp]
          exact weighted_coord_positive x.property.1.1 (fun i => (hpv' i).1) hx hu'
    · obtain ⟨c, hc⟩ := hball (r (vertex U v))
      refine ⟨c, ?_, ?_⟩
      · intro w hw
        exact (hv (hw ▸ (hpj₀ w).le.trans (by norm_num))).elim
      · intro x hx
        apply hc
        let s := posSupport x.val
        have hs := ((mem_poly_iff U).mp x.property).2
        have hvs : v ∈ s := mem_posSupport.mpr hx
        have hz (a : I) (ha : a ∉ s) : x.val a = 0 :=
          le_antisymm (le_of_not_gt fun h => ha (mem_posSupport.mpr h)) (x.property.1.1 a)
        change dist (r x).val (r (vertex U v)).val < δ
        rw [hpv, hp]
        rcases hsmall s hs with hd | hh
        · exact (hull_dist hε.le hd (weighted_mem p x.property.1 hz)
            (subset_convexHull ℝ _ (mem_image_of_mem _ hvs))).trans_lt hεδ
        · exact (hv ((hh v hvs).trans hε₄)).elim
  choose g hgj hgstar using hstar
  have hg : IsSimplicialMap U C g := simplicial_of_star g (Q ∘ r) (fun x v => hgstar v x)
  let a := Fintype.equivFin I
  let U' := relabel U a
  let j' := j.trans a.toEmbedding
  let r' := relabelHomeomorph U a
  have hcoord (x : poly T) :
      (r' (embedPoly hj x)).val = Function.extend j' x.val 0 := by
    change pushCoords a (embedPoly hj x).val = _
    rw [embedPoly_val, relabel_extend]
  refine ⟨Fintype.card I, U', j', g ∘ a.symm, ?_, ?_, ?_⟩
  · refine ⟨?_, r'.symm.trans (r.trans (coneHomeomorph e)), ?_⟩
    · intro s hs
      change s.map j' ∈ (relabel U a).faces
      rw [relabel_faces]
      exact ⟨s.map j, hj s hs, Finset.map_map j a.toEmbedding s⟩
    · intro y
      change (coneHomeomorph e (r (r'.symm y)) : Ambient n) ∈ Metric.sphere 0 1 ↔ _
      rw [coneBoundary e (r (r'.symm y))]
      refine exists_congr (fun x => and_congr_left' ?_)
      constructor
      · intro hx
        have hx' : r (r'.symm y) = embedPoly hj₀ x :=
          Subtype.ext (hx.trans (embedPoly_val hj₀ x).symm)
        have hxy : y = r' (embedPoly hj x) :=
          (r'.apply_symm_apply y).symm.trans (congrArg r' (r.injective (hx'.trans (hr x).symm)))
        rw [hxy]
        exact hcoord x
      · intro hx
        have hx' : y = r' (embedPoly hj x) := Subtype.ext (hx.trans (hcoord x).symm)
        rw [hx', r'.symm_apply_apply]
        exact (congrArg Subtype.val (hr x)).trans (embedPoly_val hj₀ x)
  · intro s hs
    rw [← Finset.image_image]
    exact hg _ (relabel_simplicial_symm U a _ hs)
  · intro w
    change g (a.symm (a (j w))) = f w
    rw [a.symm_apply_apply]
    exact hgj (j w) w rfl
section

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

private theorem weighted_push {X : Type*} [Fintype X] (f : X → ι)
    (p : ι → E) (x : X → ℝ) :
    weighted p (pushCoords f x) = weighted (p ∘ f) x := by
  classical
  unfold weighted pushCoords
  rw [← Finset.sum_fiberwise Finset.univ f (fun u => x u • (p ∘ f) u)]
  apply Finset.sum_congr rfl
  intro v _
  rw [Finset.sum_smul]
  apply Finset.sum_congr rfl
  intro u hu
  simp [(Finset.mem_filter.mp hu).2]

private theorem weighted_sub (p : ι → E) (a b : ι → ℝ) :
    weighted p (fun i => a i - b i) = weighted p a - weighted p b := by
  simp only [weighted, sub_smul, Finset.sum_sub_distrib]

private theorem weighted_mul (p : ι → E) (c : ℝ) (a : ι → ℝ) :
    weighted p (fun i => c * a i) = c • weighted p a := by
  simp only [weighted, mul_smul, Finset.smul_sum]

private theorem weighted_independent {U : AbstractSimplicialComplex ι} {p : ι → E}
    (hinj : Function.Injective (fun x : poly U => weighted p x.val))
    {s : Finset ι} (hs : s ∈ U.faces) :
    AffineIndependent ℝ (fun i : s => p i.val) := by
  classical
  let j : s ↪ ι := Function.Embedding.subtype _
  let p' : s → E := p ∘ j
  change AffineIndependent ℝ p'
  rw [affineIndependent_iff_of_fintype]
  intro w hw hwp
  rw [Finset.weightedVSub_eq_linear_combination _ hw] at hwp
  let a (i : s) := max (w i) 0 + 1
  let b (i : s) := a i - w i
  have ha (i : s) : 0 < a i := by dsimp [a]; linarith [le_max_right (w i) 0]
  have hb (i : s) : 0 < b i := by dsimp [a, b]; linarith [le_max_left (w i) 0]
  let A := ∑ i, a i
  have hA : 0 < A := by
    obtain ⟨i, hi⟩ := (U.isRelLowerSet_faces hs).1
    exact (ha ⟨i, hi⟩).trans_le (Finset.single_le_sum (fun j _ => (ha j).le) (Finset.mem_univ _))
  have hB : ∑ i, b i = A := by
    change (∑ i, (a i - w i)) = A
    rw [Finset.sum_sub_distrib, hw, sub_zero]
  have hlin : weighted p' b = weighted p' a := by rw [weighted_sub, show weighted p' w = 0 from hwp, sub_zero]
  let x (u : s → ℝ) := pushCoords j (fun i => A⁻¹ * u i)
  have hpx (u : s → ℝ) (hu : ∀ i, 0 < u i) (hAu : ∑ i, u i = A) :
      x u ∈ poly U := by
    refine ⟨⟨pushCoords_nonneg j (fun i => mul_nonneg (inv_nonneg.mpr hA.le) (hu i).le), ?_⟩,
      s, hs, ?_⟩
    · change (∑ i, pushCoords j (fun i => A⁻¹ * u i) i) = 1
      rw [sum_pushCoords, ← Finset.mul_sum, hAu, inv_mul_cancel₀ hA.ne']
    · intro i hi
      change pushCoords j (fun i => A⁻¹ * u i) i = 0
      rw [pushCoords_embedding, Function.extend_apply' _ _ _ (by
        rintro ⟨v, rfl⟩
        exact hi v.property)]
      rfl
  let x₁ : poly U := ⟨x a, hpx a ha rfl⟩
  let x₂ : poly U := ⟨x b, hpx b hb hB⟩
  have he : x₁ = x₂ := by
    apply hinj
    change weighted p (x a) = weighted p (x b)
    simp only [x, weighted_push, weighted_mul]
    rw [show p ∘ j = p' from rfl, hlin]
  intro i
  have hi := congrArg (fun y : poly U => y.val (j i)) he
  change pushCoords j (fun t => A⁻¹ * a t) (j i) = pushCoords j (fun t => A⁻¹ * b t) (j i) at hi
  simp only [pushCoords_embedding, j.injective.extend_apply] at hi
  have h := mul_left_cancel₀ (inv_ne_zero hA.ne') hi
  dsimp [b] at h
  linarith

private theorem hull_lift {U : AbstractSimplicialComplex ι} (p : ι ↪ E)
    {s : Finset ι} (hs : s ∈ U.faces) {z : E} (hz : z ∈ convexHull ℝ (s.map p : Set E)) :
    ∃ x : poly U, (∀ i ∉ s, x.val i = 0) ∧ weighted p x.val = z := by
  classical
  obtain ⟨w, hw, hsum, hz⟩ := Finset.mem_convexHull'.mp hz
  let u (i : ι) := if i ∈ s then w (p i) else 0
  have hu₀ (i : ι) (hi : i ∉ s) : u i = 0 := if_neg hi
  have hu : u ∈ stdSimplex ℝ ι := by
    refine ⟨fun i => ?_, ?_⟩
    · by_cases hi : i ∈ s
      · simp only [u, if_pos hi]
        exact hw _ (Finset.mem_map.mpr ⟨i, hi, rfl⟩)
      · rw [hu₀ i hi]
    · change (∑ i, u i) = 1
      simp only [u, ← Finset.sum_filter, show Finset.univ.filter (fun i => i ∈ s) = s by ext i; simp]
      simpa only [Finset.sum_map] using hsum
  refine ⟨⟨u, hu, s, hs, hu₀⟩, hu₀, ?_⟩
  rw [weighted_restrict p s hu₀]
  rw [Finset.sum_map] at hz
  exact (Finset.sum_congr rfl fun i hi => by simp only [u, if_pos hi]).trans hz

end

set_option maxHeartbeats 1200000 in
private theorem pl_of_affine {n m : ℕ} (U : AbstractSimplicialComplex (Fin m))
    (e : poly U ≃ₜ standardBoundary n) (p : Fin m → (Fin (n+1) → ℝ))
    (hp : ∀ x : poly U, (e x).val = weighted p x.val) :
    IsPLSphere n U := by
  classical
  have h_inj : Function.Injective (fun x : poly U => weighted p x.val) := by
    intro x y h
    apply e.injective
    apply Subtype.ext
    rw [hp, hp]
    exact h
  have hpv (i : Fin m) : (e (vertex U i)).val = p i :=
    (hp _).trans (weighted_vertex U p _)
  have hinjp : Function.Injective p := by
    intro i j hij
    have h := congrArg (fun x : poly U => x.val i)
      (h_inj ((weighted_vertex U p i).trans (hij.trans (weighted_vertex U p j).symm)))
    by_contra hne
    simpa [vertex, uniformCoords, hne] using h
  let j : Fin m ↪ (Fin (n+1) → ℝ) := ⟨p, hinjp⟩
  let G : Geometry.SimplicialComplex ℝ (Fin (n+1) → ℝ) :=
    { toPreAbstractSimplicialComplex := U.toPreAbstractSimplicialComplex.map j
      indep := by
        intro s hs
        change s ∈ (U.toPreAbstractSimplicialComplex.map j).faces at hs
        rw [mapped_faces] at hs
        obtain ⟨t, ht, rfl⟩ := hs
        rw [← affineIndependent_equiv (t.equivMap j)]
        exact weighted_independent h_inj ht
      inter_subset_convexHull := by
        intro s t hs ht z hz
        change s ∈ (U.toPreAbstractSimplicialComplex.map j).faces at hs
        change t ∈ (U.toPreAbstractSimplicialComplex.map j).faces at ht
        rw [mapped_faces] at hs ht
        obtain ⟨s, hs, rfl⟩ := hs
        obtain ⟨t, ht, rfl⟩ := ht
        obtain ⟨x, hx, hxz⟩ := hull_lift j hs hz.1
        obtain ⟨y, hy, hyz⟩ := hull_lift j ht hz.2
        have hxy : x = y := h_inj (hxz.trans hyz.symm)
        change z ∈ convexHull ℝ ((s.map j : Set _) ∩ (t.map j : Set _))
        rw [← hxz, ← Finset.coe_inter, ← Finset.map_inter, Finset.coe_map]
        exact weighted_mem j x.property.1 (fun v hv => by
          by_cases hvs : v ∈ s
          · exact hxy.symm ▸ hy v (fun hvt => hv (Finset.mem_inter.mpr ⟨hvs, hvt⟩))
          · exact hx v hvs) }
  refine ⟨G, j, mapped_faces _ _, ?_, ?_⟩
  · change G.space = standardBoundary n
    ext z
    rw [Geometry.SimplicialComplex.mem_space_iff]
    constructor
    · rintro ⟨s, hs, hz⟩
      change s ∈ (U.toPreAbstractSimplicialComplex.map j).faces at hs
      rw [mapped_faces] at hs
      obtain ⟨t, ht, rfl⟩ := hs
      obtain ⟨x, -, hx⟩ := hull_lift j ht hz
      exact (hp x |>.trans hx) ▸ (e x).property
    · intro hz
      let x := e.symm ⟨z, hz⟩
      obtain ⟨hx, s, hs, hzero⟩ := x.property
      refine ⟨s.map j, ?_, ?_⟩
      · change s.map j ∈ (U.toPreAbstractSimplicialComplex.map j).faces
        rw [mapped_faces]
        exact ⟨s, hs, rfl⟩
      · have he : (e x).val = z := congrArg Subtype.val (e.apply_symm_apply ⟨z, hz⟩)
        rw [← he, hp, Finset.coe_map]
        exact weighted_mem j hx hzero
  · intro s hs
    change s ∈ (U.toPreAbstractSimplicialComplex.map j).faces at hs
    rw [mapped_faces] at hs
    obtain ⟨t, ht, rfl⟩ := hs
    let x : poly U := ⟨uniformCoords t, uniformCoords_mem ht⟩
    obtain ⟨a, ha⟩ := (e x).property.2
    refine ⟨a, ?_⟩
    intro z hz
    obtain ⟨i, hi, rfl⟩ := Finset.mem_map.mp hz
    have hnon (v : Fin m) (b : Fin (n+1)) : 0 ≤ p v b :=
      hpv v ▸ (e (vertex U v)).property.1.1 b
    refine le_antisymm (le_of_not_gt fun h => ?_) (hnon i a)
    have hpos := weighted_coord_positive x.property.1.1 hnon (uniformCoords_pos hi) h
    rw [← hp, ha] at hpos
    exact (lt_irrefl _ hpos)

private theorem pl_small_sphere (n : ℕ) (δ : ℝ) (hδ : 0 < δ) :
    ∃ (m : ℕ) (S : AbstractSimplicialComplex (Fin m)) (d : SphereTriangulation n S),
      IsPLSphere n S ∧
      ∀ (x : realization S) v, 0 < x.val v → dist (d x) (d (vertex S v)) < δ := by
  classical
  by_cases hn : n = 0
  · subst n
    obtain ⟨m, S, d, hS⟩ := zeroSphere_small
    letI := zeroSphere_empty
    exact ⟨m, S, d, hS, fun x _ _ => isEmptyElim (d x)⟩
  letI : Nonempty (Fin n) := ⟨⟨0, Nat.pos_of_ne_zero hn⟩⟩
  let K := boundaryComplex n
  let d₀ := boundarySphere n
  letI : CompactSpace (realization K) := isCompact_iff_compactSpace.mp (compact_poly K)
  obtain ⟨η, hη, hcont⟩ := Metric.uniformContinuous_iff.mp
    (CompactSpace.uniformContinuous_of_continuous d₀.continuous) δ hδ
  let ε := min (η / 2) (1 / 2 : ℝ)
  have hε : 0 < ε := lt_min (half_pos hη) (by norm_num)
  have hεη : ε < η := (min_le_left _ _).trans_lt (by linarith)
  have hε₁ : ε < 1 := (min_le_right _ _).trans_lt (by norm_num)
  let T : AbstractSimplicialComplex (Fin 0) := ⊤
  let j₀ : Fin 0 ↪ Fin (n+1) := ⟨isEmptyElim, fun v _ _ => isEmptyElim v⟩
  have hj₀ : ∀ s ∈ T.faces, s.map j₀ ∈ K.faces := by
    intro s hs
    obtain ⟨i, hi⟩ := (T.isRelLowerSet_faces hs).1
    exact isEmptyElim i
  let L : (Fin (n+1) → ℝ) →ₗ[ℝ] ℝ := ∑ i, LinearMap.proj i
  have hL (x : Fin (n+1) → ℝ) : L x = ∑ i, x i := by simp [L, LinearMap.sum_apply]
  have hheight (v : Fin (n+1)) : L (basisCoords v) ≤ 1 := by
    rw [hL, sum_basisCoords]
  obtain ⟨I, inst, U, j, hj, r, p, hr, hp, hsmall⟩ :=
    fine_refinement K T j₀ hj₀ L (fun v => isEmptyElim v) hheight ε hε
  have hpv (i : I) : (r (vertex U i)).val = p i :=
    (hp _).trans (weighted_vertex U p _)
  have hd (s : Finset I) (hs : s ∈ U.faces) :
      ∀ i ∈ s, ∀ j ∈ s, dist (p i) (p j) ≤ ε := by
    rcases hsmall s hs with h | h
    · exact h
    · obtain ⟨i, hi⟩ := (U.isRelLowerSet_faces hs).1
      have h' := h i hi
      rw [← hpv, hL] at h'
      exact (hε₁.not_ge ((r (vertex U i)).property.1.2 ▸ h')).elim
  let a := Fintype.equivFin I
  let S := relabel U a
  let r' := (relabelHomeomorph U a).symm.trans r
  let p' := p ∘ a.symm
  have hp' (x : poly S) : (r' x).val = weighted p' x.val := by
    change (r ((relabelHomeomorph U a).symm x)).val = _
    rw [hp]
    change weighted p (pushCoords a.symm x.val) = _
    exact weighted_push a.symm p x.val
  let d := r'.trans d₀
  refine ⟨Fintype.card I, S, d, ?_, ?_⟩
  · exact pl_of_affine S (r'.trans (Homeomorph.setCongr (realization_boundaryComplex n))) p' hp'
  · intro x v hv
    change dist (d₀ (r' x)) (d₀ (r' (vertex S v))) < δ
    apply hcont
    let s := posSupport x.val
    have hs := ((mem_poly_iff S).mp x.property).2
    have hvs : v ∈ s := mem_posSupport.mpr hv
    have hz (i : Fin (Fintype.card I)) (hi : i ∉ s) : x.val i = 0 :=
      le_antisymm (le_of_not_gt fun h => hi (mem_posSupport.mpr h)) (x.property.1.1 i)
    have hds : ∀ i ∈ s, ∀ j ∈ s, dist (p' i) (p' j) ≤ ε := by
      intro i hi j hj
      exact hd _ (relabel_simplicial_symm U a s hs) _ (Finset.mem_image.mpr ⟨i, hi, rfl⟩)
        _ (Finset.mem_image.mpr ⟨j, hj, rfl⟩)
    change dist (r' x).val (r' (vertex S v)).val < η
    rw [hp' (show poly S from x), hp' (vertex S v), weighted_vertex]
    exact (hull_dist hε.le hds (weighted_mem p' x.property.1 hz)
      (subset_convexHull ℝ _ (mem_image_of_mem _ hvs))).trans_lt hεη

private theorem pl_star_approx {n : ℕ} {C : AbstractSimplicialComplex κ}
    (q : Sphere n → poly C) (hq : Continuous q) :
    ∃ (m : ℕ) (S : AbstractSimplicialComplex (Fin m)) (d : SphereTriangulation n S)
      (g : Fin m → κ), IsPLSphere n S ∧
      ∀ (x : realization S) v, 0 < x.val v → 0 < (q (d x)).val (g v) := by
  classical
  let O (v : κ) : Set (Sphere n) := {z | 0 < (q z).val v}
  have hOpen (v : κ) : IsOpen (O v) :=
    isOpen_lt continuous_const ((continuous_apply v).comp (continuous_subtype_val.comp hq))
  have hCover : (Set.univ : Set (Sphere n)) ⊆ ⋃ v, O v := by
    intro z _
    obtain ⟨v, hv⟩ := posSupport_nonempty (q z).property.1
    exact Set.mem_iUnion.mpr ⟨v, mem_posSupport.mp hv⟩
  letI : CompactSpace (Sphere n) :=
    isCompact_iff_compactSpace.mp (isCompact_sphere (0 : Ambient n) 1)
  obtain ⟨δ, hδ, hballs⟩ := lebesgue_number_lemma_of_metric isCompact_univ hOpen hCover
  obtain ⟨m, S, d, hpl, hsmall⟩ := pl_small_sphere n δ hδ
  choose g hg using fun v : Fin m => hballs (d (vertex S v)) (Set.mem_univ _)
  exact ⟨m, S, d, g, hpl, fun x v hv => hg v (Metric.mem_ball.mpr (hsmall x v hv))⟩

end
end OMA.Mo497722.Donor

open OMA.S_mo_497722
open scoped Topology

universe u v

private abbrev Slice {V : Type u} (K : AbstractSimplicialComplex V)
    (A : Finset V) :=
  {x : Realization K // ∀ v ∉ A, x.val v = 0}

-- Product-subspace model of the donor's poly on the induced complex.
private def FinitePoly {V : Type u} (K : AbstractSimplicialComplex V)
    (A : Finset V) : Set (↥A → ℝ) := by
  classical
  exact {z | z ∈ stdSimplex ℝ ↥A ∧
    ∃ s : Finset ↥A, s.image (fun a : ↥A => a.val) ∈ K.faces ∧
      ∀ a ∉ s, z a = 0}

section
variable {V U : Type u} {K : AbstractSimplicialComplex V}
variable {T : AbstractSimplicialComplex U}

private lemma faceInclusion_val_of_mem (s : K.faces) (y : stdSimplex ℝ s.val)
    {v : V} (hv : v ∈ s.val) :
    (faceInclusion s y).val v = y.val ⟨v, hv⟩ := by
  simp [faceInclusion, hv]

private lemma faceInclusion_val_of_not_mem (s : K.faces) (y : stdSimplex ℝ s.val)
    {v : V} (hv : v ∉ s.val) :
    (faceInclusion s y).val v = 0 := by
  simp [faceInclusion, hv]

private lemma continuous_faceInclusion (s : K.faces) :
    Continuous (faceInclusion (K := K) s) := by
  change Continuous[inferInstance,
    ⨆ t : K.faces, TopologicalSpace.coinduced (faceInclusion t) inferInstance] (faceInclusion s)
  exact continuous_iSup_rng continuous_coinduced_rng

private theorem L1 :
    Continuous (fun x : Realization K => x.val) := by
  change Continuous[⨆ s : K.faces, TopologicalSpace.coinduced (faceInclusion s) inferInstance,
    inferInstance] (fun x : Realization K => x.val)
  rw [continuous_iSup_dom]
  intro s
  rw [continuous_coinduced_dom]
  refine continuous_pi fun v => ?_
  by_cases hv : v ∈ s.val
  · have hEq : (fun y : stdSimplex ℝ s.val => (faceInclusion s y).val v) =
        fun y => y.val ⟨v, hv⟩ := by
      funext y
      exact faceInclusion_val_of_mem s y hv
    dsimp only [Function.comp_apply]
    rw [hEq]
    exact (continuous_apply (⟨v, hv⟩ : s.val)).comp continuous_subtype_val
  · have hEq : (fun y : stdSimplex ℝ s.val => (faceInclusion s y).val v) =
        fun _ => (0 : ℝ) := by
      funext y
      exact faceInclusion_val_of_not_mem s y hv
    dsimp only [Function.comp_apply]
    rw [hEq]
    exact continuous_const

private theorem L2 (s : Set (Realization K)) (hs : IsCompact s) :
    ∃ A : Finset V, ∀ x ∈ s, ∀ v ∉ A, x.val v = 0 := by
  classical
  let ε : V → ℝ := fun v =>
    if h : ∃ x ∈ s, x.val v ≠ 0 then |h.choose.val v| else 1
  have hε : ∀ v, 0 < ε v := by
    intro v
    dsimp only [ε]
    split_ifs with h
    · exact abs_pos.mpr h.choose_spec.2
    · exact zero_lt_one
  let O : Finset V → Set (Realization K) := fun A =>
    {x | ∀ v ∉ A, |x.val v| < ε v}
  have hOpen : ∀ A : Finset V, IsOpen (O A) := by
    intro A
    change IsOpen[⨆ t : K.faces, TopologicalSpace.coinduced (faceInclusion t) inferInstance] (O A)
    rw [isOpen_iSup_iff]
    intro t
    rw [isOpen_coinduced]
    have hpre : faceInclusion t ⁻¹' O A =
        ⋂ v ∈ t.val.filter (· ∉ A),
          {y : stdSimplex ℝ t.val | |(faceInclusion t y).val v| < ε v} := by
      ext y
      simp only [Set.mem_preimage, Set.mem_iInter, Set.mem_ofPred_eq, Finset.mem_filter, O]
      constructor
      · intro hy v hv
        exact hy v hv.2
      · intro hy v hvA
        by_cases hvt : v ∈ t.val
        · exact hy v ⟨hvt, hvA⟩
        · rw [faceInclusion_val_of_not_mem t y hvt, abs_zero]
          exact hε v
    rw [hpre]
    refine Set.Finite.isOpen_biInter (Finset.finite_toSet _) fun v hv => ?_
    have hvt : v ∈ t.val := (Finset.mem_filter.mp hv).1
    have hset : {y : stdSimplex ℝ t.val | |(faceInclusion t y).val v| < ε v} =
        {y : stdSimplex ℝ t.val | |y.val ⟨v, hvt⟩| < ε v} := by
      ext y
      simp only [Set.mem_ofPred_eq, faceInclusion_val_of_mem t y hvt]
    rw [hset]
    exact isOpen_lt
      (continuous_abs.comp ((continuous_apply (⟨v, hvt⟩ : t.val)).comp continuous_subtype_val))
      continuous_const
  have hCover : s ⊆ ⋃ A : Finset V, O A := by
    intro x hx
    obtain ⟨t, ht0, _⟩ := x.property
    refine Set.mem_iUnion.mpr ⟨t.val, ?_⟩
    intro v hv
    rw [ht0 v hv, abs_zero]
    exact hε v
  have hDir : Directed (· ⊆ ·) O := by
    intro A B
    refine ⟨A ∪ B, ?_, ?_⟩
    · intro x hx v hv
      exact hx v (fun h => hv (Finset.mem_union_left B h))
    · intro x hx v hv
      exact hx v (fun h => hv (Finset.mem_union_right A h))
  obtain ⟨A, hA⟩ := hs.elim_directed_cover O hOpen hCover hDir
  refine ⟨A, fun x hx v hv => ?_⟩
  by_contra hxv
  have hex : ∃ x ∈ s, x.val v ≠ 0 := ⟨x, hx, hxv⟩
  have hlt : |hex.choose.val v| < ε v := hA hex.choose_spec.1 v hv
  have hεeq : ε v = |hex.choose.val v| := dif_pos hex
  rw [hεeq] at hlt
  exact lt_irrefl _ hlt

private lemma slice_mem_face_inter (A : Finset V) (x : Slice K A) :
    ∃ t : K.faces, t.val ⊆ A ∧
      (∀ v ∉ t.val, x.val.val v = 0) ∧
      (fun v : t.val => x.val.val v) ∈ stdSimplex ℝ t.val := by
  classical
  obtain ⟨t, ht0, ht_simp⟩ := x.val.property
  have hsum_inter : ∑ v ∈ t.val ∩ A, x.val.val v = 1 := by
    have h1 : ∑ v ∈ t.val ∩ A, x.val.val v = ∑ v ∈ t.val, x.val.val v := by
      refine Finset.sum_subset Finset.inter_subset_left fun v hvt hvnot => ?_
      have hvA : v ∉ A := fun hvA => hvnot (Finset.mem_inter.mpr ⟨hvt, hvA⟩)
      exact x.property v hvA
    rw [h1, ← Finset.sum_coe_sort t.val (fun v => x.val.val v)]
    exact ht_simp.2
  have hne : (t.val ∩ A).Nonempty := by
    by_contra hemp
    rw [Finset.not_nonempty_iff_eq_empty.mp hemp, Finset.sum_empty] at hsum_inter
    exact zero_ne_one hsum_inter
  have hface : t.val ∩ A ∈ K.faces :=
    (K.isRelLowerSet_faces t.property).2 Finset.inter_subset_left hne
  refine ⟨⟨t.val ∩ A, hface⟩, Finset.inter_subset_right, ?_, ?_, ?_⟩
  · intro v hv
    by_cases hvt : v ∈ t.val
    · have hvA : v ∉ A := fun hvA => hv (Finset.mem_inter.mpr ⟨hvt, hvA⟩)
      exact x.property v hvA
    · exact ht0 v hvt
  · intro v
    exact ht_simp.1 ⟨v.val, (Finset.mem_inter.mp v.property).1⟩
  · rw [Finset.sum_coe_sort (t.val ∩ A) (fun v => x.val.val v)]
    exact hsum_inter

private theorem L3 (A : Finset V) :
    ∃ h : Slice K A ≃ₜ FinitePoly K A,
      ∀ (x : Slice K A) (a : ↥A), (h x).val a = x.val.val a := by
  classical
  let toFun : Slice K A → FinitePoly K A := fun x =>
    ⟨fun a => x.val.val a.val, by
      obtain ⟨t, htA, ht0, ht_simp⟩ := slice_mem_face_inter A x
      refine ⟨⟨?_, ?_⟩, ?_⟩
      · intro a
        by_cases hat : a.val ∈ t.val
        · exact ht_simp.1 ⟨a.val, hat⟩
        · dsimp only
          rw [ht0 a.val hat]
      · let s : Finset ↥A := Finset.univ.filter (fun a : ↥A => a.val ∈ t.val)
        have himg : s.image (fun a : ↥A => a.val) = t.val := by
          ext v
          simp only [s, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
          constructor
          · rintro ⟨a, hat, rfl⟩
            exact hat
          · intro hvt
            exact ⟨⟨v, htA hvt⟩, hvt, rfl⟩
        calc
          ∑ a : ↥A, x.val.val a.val = ∑ a ∈ s, x.val.val a.val := by
            symm
            refine Finset.sum_subset (Finset.subset_univ s) fun a _ has => ?_
            have hat : a.val ∉ t.val := by
              simpa [s] using has
            exact ht0 a.val hat
          _ = ∑ v ∈ s.image (fun a : ↥A => a.val), x.val.val v := by
            rw [Finset.sum_image (fun a _ b _ hab => Subtype.ext hab)]
          _ = ∑ v ∈ t.val, x.val.val v := by rw [himg]
          _ = ∑ v : t.val, x.val.val v := (Finset.sum_coe_sort t.val (fun v => x.val.val v)).symm
          _ = 1 := ht_simp.2
      · let s : Finset ↥A := Finset.univ.filter (fun a : ↥A => a.val ∈ t.val)
        have himg : s.image (fun a : ↥A => a.val) = t.val := by
          ext v
          simp only [s, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
          constructor
          · rintro ⟨a, hat, rfl⟩
            exact hat
          · intro hvt
            exact ⟨⟨v, htA hvt⟩, hvt, rfl⟩
        refine ⟨s, ?_, ?_⟩
        · rw [himg]
          exact t.property
        · intro a has
          have hat : a.val ∉ t.val := by
            simpa [s] using has
          exact ht0 a.val hat⟩
  let invFun : FinitePoly K A → Slice K A := fun z =>
    ⟨⟨fun v => if h : v ∈ A then z.val ⟨v, h⟩ else 0, by
      obtain ⟨hz_simp, s, hs_face, hs0⟩ := z.property
      refine ⟨⟨s.image (fun a : ↥A => a.val), hs_face⟩, ?_, ?_, ?_⟩
      · intro v hv
        dsimp only
        split_ifs with hvA
        · apply hs0
          intro hmem
          exact hv (Finset.mem_image.mpr ⟨⟨v, hvA⟩, hmem, rfl⟩)
        · rfl
      · intro v
        have hvA : v.val ∈ A := by
          obtain ⟨a, _, ha⟩ := Finset.mem_image.mp v.property
          rw [← ha]
          exact a.property
        simp only [dif_pos hvA]
        exact hz_simp.1 ⟨v.val, hvA⟩
      · rw [Finset.sum_coe_sort (s.image (fun a : ↥A => a.val))
          (fun v => if h : v ∈ A then z.val ⟨v, h⟩ else 0)]
        rw [Finset.sum_image (fun a _ b _ hab => Subtype.ext hab)]
        have hEq : ∑ a ∈ s, (if h : a.val ∈ A then z.val ⟨a.val, h⟩ else 0) =
            ∑ a ∈ s, z.val a := by
          refine Finset.sum_congr rfl fun a _ => ?_
          simp only [dif_pos a.property]
        rw [hEq]
        calc
          ∑ a ∈ s, z.val a = ∑ a : ↥A, z.val a :=
            Finset.sum_subset (Finset.subset_univ s) fun a _ has => hs0 a has
          _ = 1 := hz_simp.2⟩,
      fun v hv => dif_neg hv⟩
  let e : Slice K A ≃ FinitePoly K A :=
    { toFun := toFun
      invFun := invFun
      left_inv := fun x => by
        apply Subtype.ext
        apply Subtype.ext
        funext v
        change (if h : v ∈ A then x.val.val v else 0) = x.val.val v
        split_ifs with hv
        · rfl
        · exact (x.property v hv).symm
      right_inv := fun z => by
        apply Subtype.ext
        funext a
        change (if h : a.val ∈ A then z.val ⟨a.val, h⟩ else 0) = z.val a
        exact dif_pos a.property }
  have hcont : Continuous e := by
    refine Continuous.subtype_mk ?_ _
    refine continuous_pi fun a => ?_
    exact ((continuous_apply a.val).comp (L1 (K := K))).comp continuous_subtype_val
  have hcomp_set : IsCompact {x : Realization K | ∀ v ∉ A, x.val v = 0} := by
    have hEq : {x : Realization K | ∀ v ∉ A, x.val v = 0} =
        ⋃ s : {s : K.faces // s.val ⊆ A}, Set.range (faceInclusion s.val) := by
      ext x
      simp only [Set.mem_ofPred_eq, Set.mem_iUnion, Set.mem_range]
      constructor
      · intro hx
        obtain ⟨t, htA, ht0, ht_simp⟩ := slice_mem_face_inter A ⟨x, hx⟩
        refine ⟨⟨t, htA⟩, ⟨fun v : t.val => x.val v, ht_simp⟩, ?_⟩
        apply Subtype.ext
        funext v
        by_cases hvt : v ∈ t.val
        · exact faceInclusion_val_of_mem t _ hvt
        · rw [faceInclusion_val_of_not_mem t _ hvt, ht0 v hvt]
      · rintro ⟨⟨t, htA⟩, y, rfl⟩ v hvA
        exact faceInclusion_val_of_not_mem t y (fun hvt => hvA (htA hvt))
    rw [hEq]
    have hfin : Finite {s : K.faces // s.val ⊆ A} := by
      refine Finite.of_injective
        (fun s : {s : K.faces // s.val ⊆ A} =>
          (⟨s.val.val, Finset.mem_powerset.mpr s.property⟩ : ↥A.powerset)) ?_
      intro s₁ s₂ h
      dsimp only at h
      apply Subtype.ext
      apply Subtype.ext
      exact Subtype.mk.inj h
    exact isCompact_iUnion fun s => isCompact_range (continuous_faceInclusion s.val)
  have : CompactSpace (Slice K A) := isCompact_iff_compactSpace.mp hcomp_set
  exact ⟨hcont.homeoOfEquivCompactToT2, fun _ _ => rfl⟩

private theorem L5 {X : Type v} [TopologicalSpace X] [CompactSpace X]
    (chart : Realization T ≃ₜ X) : Finite U := by
  classical
  have : CompactSpace (Realization T) := chart.symm.compactSpace
  obtain ⟨A, hA⟩ := L2 (K := T) Set.univ isCompact_univ
  have hmem : ∀ u : U, u ∈ A := by
    intro u
    by_contra hu
    let s : T.faces := ⟨{u}, T.singleton_mem u⟩
    let y : stdSimplex ℝ s.val := ⟨fun _ => 1, fun _ => zero_le_one, by simp [s]⟩
    let x : Realization T := faceInclusion s y
    have hx0 : x.val u = 0 := hA x (Set.mem_univ x) u hu
    have hx1 : x.val u = 1 := faceInclusion_val_of_mem s y (Finset.mem_singleton_self u)
    exact zero_ne_one (hx0.symm.trans hx1)
  exact Finite.of_injective (fun u : U => (⟨u, hmem u⟩ : ↥A))
    (fun _ _ h => congrArg Subtype.val h)

end

section GlueLeaves
open OMA.Mo497722

private structure Models (d : ℕ) where
  sphere : Sphere d ≃ₜ Donor.Sphere d
  ball : Ball d ≃ₜ Donor.Ball d
  rim : ∀ x : Sphere d, (ball (boundary x)).val = (sphere x).val

private def ExtendedBoundary {d : ℕ} {U W : Type u}
    {T : AbstractSimplicialComplex U} {B : AbstractSimplicialComplex W}
    (e : U ↪ W) (t : Realization T ≃ₜ Sphere d)
    (b : Realization B ≃ₜ Ball d) : Prop :=
  (∀ s ∈ T.faces, s.map e ∈ B.faces) ∧
  ∀ y : Realization B, (b y).val ∈ Sphere d ↔
    ∃ x : Realization T,
      y.val = Function.extend e x.val 0 ∧ b y = boundary (t x)

variable {V U W : Type u} {K : AbstractSimplicialComplex V}
variable {T : AbstractSimplicialComplex U} {B : AbstractSimplicialComplex W}
variable {d : ℕ} {k : ℤ}

private theorem L4 (n : ℕ) : Nonempty (Models n) := by
  let e : (Fin n → ℝ) ≃ₜ Donor.Ambient n := (PiLp.homeomorph 2 (fun _ : Fin n => ℝ)).symm
  have hnorm_sq : ∀ x : Fin n → ℝ, ‖e x‖ ^ 2 = ∑ j, (x j) ^ 2 := fun x =>
    EuclideanSpace.real_norm_sq_eq (e x)
  have hsphere : ∀ x : Fin n → ℝ, x ∈ Sphere n ↔ e x ∈ Metric.sphere (0 : Donor.Ambient n) 1 := by
    intro x
    rw [Metric.mem_sphere, dist_zero_right]
    constructor
    · intro hx
      have h1 : ‖e x‖ ^ 2 = (1 : ℝ) ^ 2 := by rw [hnorm_sq, one_pow]; exact hx
      nlinarith [norm_nonneg (e x)]
    · intro hx
      change ∑ j, (x j) ^ 2 = 1
      rw [← hnorm_sq, hx, one_pow]
  have hball : ∀ x : Fin n → ℝ, x ∈ Ball n ↔ e x ∈ Metric.closedBall (0 : Donor.Ambient n) 1 := by
    intro x
    rw [Metric.mem_closedBall, dist_zero_right]
    constructor
    · intro hx
      have h1 : ‖e x‖ ^ 2 ≤ (1 : ℝ) ^ 2 := by rw [hnorm_sq, one_pow]; exact hx
      nlinarith [norm_nonneg (e x)]
    · intro hx
      change ∑ j, (x j) ^ 2 ≤ 1
      rw [← hnorm_sq]
      nlinarith [norm_nonneg (e x)]
  refine ⟨{
    sphere :=
      { toFun := fun x => ⟨e x.val, (hsphere x.val).mp x.property⟩
        invFun := fun y => ⟨e.symm y.val, (hsphere (e.symm y.val)).mpr (by simp)⟩
        left_inv := fun x => Subtype.ext (e.symm_apply_apply x.val)
        right_inv := fun y => Subtype.ext (e.apply_symm_apply y.val)
        continuous_toFun := (e.continuous.comp continuous_subtype_val).subtype_mk _
        continuous_invFun := (e.symm.continuous.comp continuous_subtype_val).subtype_mk _ }
    ball :=
      { toFun := fun x => ⟨e x.val, (hball x.val).mp x.property⟩
        invFun := fun y => ⟨e.symm y.val, (hball (e.symm y.val)).mpr (by simp)⟩
        left_inv := fun x => Subtype.ext (e.symm_apply_apply x.val)
        right_inv := fun y => Subtype.ext (e.apply_symm_apply y.val)
        continuous_toFun := (e.continuous.comp continuous_subtype_val).subtype_mk _
        continuous_invFun := (e.symm.continuous.comp continuous_subtype_val).subtype_mk _ }
    rim := fun _ => rfl }⟩

private lemma models_ball_boundary (models : Models d) (x : Sphere d) :
    models.ball (boundary x) = Donor.intoBall (models.sphere x) :=
  Subtype.ext (models.rim x)

private lemma models_onSphere_iff (models : Models d) (y : Ball d) :
    y.val ∈ Sphere d ↔ (models.ball y).val ∈ Metric.sphere (0 : Donor.Ambient d) 1 := by
  constructor
  · intro hy
    let x : Sphere d := ⟨y.val, hy⟩
    have hxy : boundary x = y := Subtype.ext rfl
    rw [← hxy, models.rim x]
    exact (models.sphere x).property
  · intro hy
    let z : Donor.Sphere d := ⟨(models.ball y).val, hy⟩
    let x : Sphere d := models.sphere.symm z
    have hEq : models.ball (boundary x) = models.ball y := by
      apply Subtype.ext
      rw [models.rim x]
      exact congrArg Subtype.val (models.sphere.apply_symm_apply z)
    have hby : boundary x = y := models.ball.injective hEq
    rw [← hby]
    exact x.property

private lemma sameBoundaryPoint_iff_extend (e : U ↪ W)
    (x : Realization T) (y : Realization B) :
    SameBoundaryPoint e x y ↔ y.val = Function.extend e x.val 0 := by
  constructor
  · rintro ⟨h1, h2⟩
    funext w
    by_cases hw : w ∈ Set.range e
    · obtain ⟨v, rfl⟩ := hw
      rw [e.injective.extend_apply]
      exact h1 v
    · rw [Function.extend_apply' _ _ _ (by simpa [Set.mem_range] using hw)]
      exact h2 w hw
  · intro hy
    refine ⟨fun v => ?_, fun w hw => ?_⟩
    · rw [hy]
      exact e.injective.extend_apply x.val 0 v
    · rw [hy]
      exact Function.extend_apply' _ _ _ (by simpa [Set.mem_range] using hw)

private theorem L6 (e : U ↪ W) (t : Realization T ≃ₜ Sphere d)
    (b : Realization B ≃ₜ Ball d) :
    AgreesOnBoundary e t b ↔ ExtendedBoundary e t b := by
  constructor
  · rintro ⟨hfaces, hfwd, hbwd⟩
    refine ⟨hfaces, fun y => ⟨?_, ?_⟩⟩
    · intro hy
      obtain ⟨x, hxy⟩ := hbwd y hy
      obtain ⟨y', hxy', hby'⟩ := hfwd x
      have hyEq : y = y' := by
        apply Subtype.ext
        rw [(sameBoundaryPoint_iff_extend e x y).mp hxy,
          (sameBoundaryPoint_iff_extend e x y').mp hxy']
      subst hyEq
      exact ⟨x, (sameBoundaryPoint_iff_extend e x y).mp hxy, hby'⟩
    · rintro ⟨x, _, hby⟩
      rw [hby]
      exact (t x).property
  · rintro ⟨hfaces, hiff⟩
    refine ⟨hfaces, ?_, ?_⟩
    · intro x
      let y : Realization B := b.symm (boundary (t x))
      have hby : b y = boundary (t x) := b.apply_symm_apply _
      have hySph : (b y).val ∈ Sphere d := by
        rw [hby]
        exact (t x).property
      obtain ⟨x', hy', hby'⟩ := (hiff y).mp hySph
      have htx : t x = t x' := by
        apply Subtype.ext
        exact congrArg (Subtype.val : Ball d → Fin d → ℝ) (hby.symm.trans hby')
      have hxEq : x' = x := (t.injective htx).symm
      subst hxEq
      exact ⟨y, (sameBoundaryPoint_iff_extend e x' y).mpr hy', hby⟩
    · intro y hy
      obtain ⟨x, hx, _⟩ := (hiff y).mp hy
      exact ⟨x, (sameBoundaryPoint_iff_extend e x y).mpr hx⟩

private def inducedComplex (K : AbstractSimplicialComplex V) (A : Finset V) :
    AbstractSimplicialComplex ↥A where
  faces := by
    classical
    exact {s : Finset ↥A | s.image (fun a : ↥A => a.val) ∈ K.faces}
  isRelLowerSet_faces := by
    classical
    intro s hs
    refine ⟨Finset.image_nonempty.mp (K.isRelLowerSet_faces hs).1, ?_⟩
    intro t hts htne
    exact (K.isRelLowerSet_faces hs).2 (Finset.image_subset_image hts) (Finset.image_nonempty.mpr htne)
  singleton_mem := by
    classical
    intro a
    simpa using K.singleton_mem a.val

private lemma mem_inducedComplex_faces (K : AbstractSimplicialComplex V) (A : Finset V)
    [DecidableEq V] (s : Finset ↥A) :
    s ∈ (inducedComplex K A).faces ↔ s.image (fun a : ↥A => a.val) ∈ K.faces := by
  classical
  simp only [inducedComplex, Set.mem_ofPred_eq]
  convert Iff.rfl

private lemma finitePoly_eq_donorPoly (K : AbstractSimplicialComplex V) (A : Finset V) :
    FinitePoly K A = Donor.poly (inducedComplex K A) := by
  classical
  ext z
  simp [FinitePoly, Donor.poly, inducedComplex]

private noncomputable def finitePolyHomeoDonor (K : AbstractSimplicialComplex V) (A : Finset V) :
    FinitePoly K A ≃ₜ Donor.poly (inducedComplex K A) :=
  Homeomorph.setCongr (finitePoly_eq_donorPoly K A)

private def mapComplex {U' : Type v} (T : AbstractSimplicialComplex U) (σ : U ≃ U') :
    AbstractSimplicialComplex U' where
  faces := {s : Finset U' | s.map σ.symm.toEmbedding ∈ T.faces}
  isRelLowerSet_faces := by
    intro s hs
    refine ⟨Finset.map_nonempty.mp (T.isRelLowerSet_faces hs).1, ?_⟩
    intro t hts htne
    exact (T.isRelLowerSet_faces hs).2 (Finset.map_subset_map.mpr hts) (Finset.map_nonempty.mpr htne)
  singleton_mem := by
    intro u'
    simpa using T.singleton_mem (σ.symm u')

private lemma mapComplex_mapComplex_symm {U' : Type v} (T : AbstractSimplicialComplex U) (σ : U ≃ U') :
    mapComplex (mapComplex T σ) σ.symm = T := by
  ext s
  change (s.map σ.toEmbedding).map σ.symm.toEmbedding ∈ T.faces ↔ s ∈ T.faces
  have hEq : (s.map σ.toEmbedding).map σ.symm.toEmbedding = s := by
    ext u
    simp
  rw [hEq]

private theorem realization_homeo_donor [Fintype U]
    (T : AbstractSimplicialComplex U) {m : ℕ} (σ : U ≃ Fin m) :
    ∃ h : Realization T ≃ₜ Donor.realization (mapComplex T σ),
      ∀ (x : Realization T) (i : Fin m), (h x).val i = x.val (σ.symm i) := by
  classical
  let hSlice : Realization T ≃ₜ Slice T Finset.univ :=
    { toFun := fun x => ⟨x, fun v hv => (hv (Finset.mem_univ v)).elim⟩
      invFun := fun y => y.val
      left_inv := fun _ => rfl
      right_inv := fun _ => Subtype.ext rfl
      continuous_toFun := continuous_id.subtype_mk _
      continuous_invFun := continuous_subtype_val }
  obtain ⟨h3, hh3⟩ := L3 (K := T) Finset.univ
  let eFin : Fin m ≃ ↥(Finset.univ : Finset U) :=
    { toFun := fun i => ⟨σ.symm i, Finset.mem_univ _⟩
      invFun := fun a => σ a.val
      left_inv := fun i => σ.apply_symm_apply i
      right_inv := fun a => Subtype.ext (σ.symm_apply_apply a.val) }
  let hIdx : FinitePoly T Finset.univ ≃ₜ Donor.realization (mapComplex T σ) :=
    { toFun := fun z =>
        ⟨fun i => z.val (eFin i), by
          obtain ⟨hz_simp, s, hs_face, hs0⟩ := z.property
          refine ⟨⟨fun i => hz_simp.1 (eFin i), ?_⟩, ?_⟩
          · rw [Equiv.sum_comp eFin z.val]
            exact hz_simp.2
          · let s' : Finset (Fin m) := (s.image (fun a : ↥(Finset.univ : Finset U) => a.val)).map σ.toEmbedding
            refine ⟨s', ?_, ?_⟩
            · change s'.map σ.symm.toEmbedding ∈ T.faces
              have hEq : s'.map σ.symm.toEmbedding = s.image (fun a : ↥(Finset.univ : Finset U) => a.val) := by
                ext u
                simp [s']
              rw [hEq]
              exact hs_face
            · intro i hi
              apply hs0
              intro hmem
              apply hi
              refine Finset.mem_map.mpr ⟨σ.symm i, ?_, σ.apply_symm_apply i⟩
              exact Finset.mem_image.mpr ⟨eFin i, hmem, rfl⟩⟩
      invFun := fun y =>
        ⟨fun a => y.val (eFin.symm a), by
          obtain ⟨hy_simp, s', hs'_face, hs'0⟩ := y.property
          refine ⟨⟨fun a => hy_simp.1 (eFin.symm a), ?_⟩, ?_⟩
          · rw [Equiv.sum_comp eFin.symm y.val]
            exact hy_simp.2
          · let t : Finset U := s'.map σ.symm.toEmbedding
            let s : Finset ↥(Finset.univ : Finset U) := Finset.univ.filter (fun a => a.val ∈ t)
            refine ⟨s, ?_, ?_⟩
            · have himg : s.image (fun a : ↥(Finset.univ : Finset U) => a.val) = t := by
                ext u
                simp [s]
              rw [himg]
              exact hs'_face
            · intro a ha
              apply hs'0
              intro hmem
              apply ha
              refine Finset.mem_filter.mpr ⟨Finset.mem_univ a, ?_⟩
              exact Finset.mem_map.mpr ⟨σ a.val, hmem, σ.symm_apply_apply a.val⟩⟩
      left_inv := fun z => by
        apply Subtype.ext
        funext a
        dsimp only
        rw [eFin.apply_symm_apply]
      right_inv := fun y => by
        apply Subtype.ext
        funext i
        dsimp only
        rw [eFin.symm_apply_apply]
      continuous_toFun := by
        refine Continuous.subtype_mk ?_ _
        refine continuous_pi fun i => ?_
        exact (continuous_apply (eFin i)).comp continuous_subtype_val
      continuous_invFun := by
        refine Continuous.subtype_mk ?_ _
        refine continuous_pi fun a => ?_
        exact (continuous_apply (eFin.symm a)).comp continuous_subtype_val }
  refine ⟨(hSlice.trans h3).trans hIdx, fun x i => ?_⟩
  exact hh3 (hSlice x) (eFin i)

private theorem realization_ulift_homeo_donor {m : ℕ}
    (T' : AbstractSimplicialComplex (Fin m)) :
    ∃ h : Realization (mapComplex T' Equiv.ulift.{u}.symm) ≃ₜ Donor.realization T',
      ∀ (x : Realization (mapComplex T' Equiv.ulift.{u}.symm)) (i : Fin m),
        (h x).val i = x.val (ULift.up.{u} i) := by
  let _ : Fintype (ULift.{u} (Fin m)) := Fintype.ofEquiv (Fin m) Equiv.ulift.{u}.symm
  obtain ⟨h, hh⟩ := realization_homeo_donor (mapComplex T' Equiv.ulift.{u}.symm) Equiv.ulift.{u}
  have hT : mapComplex (mapComplex T' Equiv.ulift.{u}.symm) Equiv.ulift.{u} = T' :=
    mapComplex_mapComplex_symm T' Equiv.ulift.{u}.symm
  let hEq : Donor.realization (mapComplex (mapComplex T' Equiv.ulift.{u}.symm) Equiv.ulift.{u}) ≃ₜ
      Donor.realization T' :=
    Homeomorph.setCongr (by rw [hT])
  exact ⟨h.trans hEq, fun x i => hh x i⟩

private def inducedInc {A A' : Finset V} (hAA' : A ⊆ A') : ↥A ↪ ↥A' :=
  ⟨fun a => ⟨a.val, hAA' a.property⟩, fun _ _ h => Subtype.ext (congrArg (Subtype.val : ↥A' → V) h)⟩

private lemma inducedInc_simplicial (K : AbstractSimplicialComplex V) {A A' : Finset V}
    (hAA' : A ⊆ A') :
    Donor.IsSimplicialMap (inducedComplex K A) (inducedComplex K A') (inducedInc hAA') := by
  classical
  intro s hs
  rw [mem_inducedComplex_faces] at hs ⊢
  convert hs using 1
  ext v
  simp only [Finset.mem_image, inducedInc]
  constructor
  · rintro ⟨a', ⟨a, ha, rfl⟩, rfl⟩
    exact ⟨a, ha, rfl⟩
  · rintro ⟨a, ha, rfl⟩
    exact ⟨⟨a.val, hAA' a.property⟩, ⟨a, ha, rfl⟩, rfl⟩

private lemma enlargePoly_val_mem (K : AbstractSimplicialComplex V) {A A' : Finset V}
    (hAA' : A ⊆ A') (z : Donor.poly (inducedComplex K A)) (a : ↥A) :
    (Donor.polyMap (inducedInc_simplicial K hAA') z).val (inducedInc hAA' a) = z.val a := by
  change Donor.pushCoords (inducedInc hAA') z.val (inducedInc hAA' a) = z.val a
  rw [Donor.pushCoords_embedding (inducedInc hAA') z.val]
  exact (inducedInc hAA').injective.extend_apply z.val 0 a

private lemma enlargePoly_val_not_mem (K : AbstractSimplicialComplex V) {A A' : Finset V}
    (hAA' : A ⊆ A') (z : Donor.poly (inducedComplex K A)) (a' : ↥A') (ha : a'.val ∉ A) :
    (Donor.polyMap (inducedInc_simplicial K hAA') z).val a' = 0 := by
  change Donor.pushCoords (inducedInc hAA') z.val a' = 0
  rw [Donor.pushCoords_embedding (inducedInc hAA') z.val]
  refine Function.extend_apply' _ _ _ ?_
  rintro ⟨a, hEq⟩
  exact ha (hEq ▸ a.property)

private theorem L7 [Finite U] (models : Models d)
    (extendMap : ∀ f : C(Sphere d, Realization K),
      ∃ g : C(Ball d, Realization K), ∀ z, g (boundary z) = f z)
    (t : Realization T ≃ₜ Sphere d) (f : U → V) (hf : IsSimplicial T K f) :
    ∃ (W : Type u) (B : AbstractSimplicialComplex W)
      (b : Realization B ≃ₜ Ball d) (e : U ↪ W) (g : W → V),
      ExtendedBoundary e t b ∧ IsSimplicial B K g ∧
        ∀ v, g (e v) = f v := by
  classical
  let _ : Fintype U := Fintype.ofFinite U
  let m : ℕ := Fintype.card U
  let σ : U ≃ Fin m := Fintype.equivFin U
  let T' : AbstractSimplicialComplex (Fin m) := mapComplex T σ
  obtain ⟨hT, hhT⟩ := realization_homeo_donor T σ
  let eDonor : Donor.SphereTriangulation d T' := hT.symm.trans (t.trans models.sphere)
  let A₀ : Finset V := Finset.univ.image f
  let f₀ : Fin m → ↥A₀ := fun i => ⟨f (σ.symm i), Finset.mem_image_of_mem f (Finset.mem_univ _)⟩
  have hf₀ : Donor.IsSimplicialMap T' (inducedComplex K A₀) f₀ := by
    intro s hs
    rw [mem_inducedComplex_faces]
    convert hf (s.map σ.symm.toEmbedding) hs using 1
    ext v
    simp only [Finset.mem_image, Finset.mem_map, Equiv.coe_toEmbedding, f₀]
    constructor
    · rintro ⟨a, ⟨i, hi, rfl⟩, rfl⟩
      exact ⟨σ.symm i, ⟨i, hi, rfl⟩, rfl⟩
    · rintro ⟨u, ⟨i, hi, rfl⟩, rfl⟩
      exact ⟨⟨f (σ.symm i), Finset.mem_image_of_mem f (Finset.mem_univ _)⟩, ⟨i, hi, rfl⟩, rfl⟩
  obtain ⟨coord₀, hcoord₀⟩ := L3 (K := K) A₀
  let φ : C(Sphere d, Realization K) :=
    ⟨fun z =>
        (coord₀.symm ((finitePolyHomeoDonor K A₀).symm (Donor.polyMap hf₀ (hT (t.symm z))))).val,
      continuous_subtype_val.comp
        (coord₀.symm.continuous.comp
          ((finitePolyHomeoDonor K A₀).symm.continuous.comp
            ((Donor.continuous_polyMap hf₀).comp (hT.continuous.comp t.symm.continuous))))⟩
  obtain ⟨G_top, hG_top⟩ := extendMap φ
  let _ : CompactSpace (Donor.Ball d) :=
    isCompact_iff_compactSpace.mp (isCompact_closedBall (0 : Donor.Ambient d) 1)
  let _ : CompactSpace (Ball d) := models.ball.symm.compactSpace
  obtain ⟨A₁, hA₁⟩ := L2 (Set.range G_top) (isCompact_range G_top.continuous)
  let A : Finset V := A₀ ∪ A₁
  have hA₀A : A₀ ⊆ A := Finset.subset_union_left
  have hGA : ∀ y : Ball d, ∀ v ∉ A, (G_top y).val v = 0 := fun y v hv =>
    hA₁ (G_top y) ⟨y, rfl⟩ v (fun hv1 => hv (Finset.mem_union_right A₀ hv1))
  obtain ⟨coord, hcoord⟩ := L3 (K := K) A
  let F_donor : Donor.Ball d → Donor.poly (inducedComplex K A) := fun z =>
    finitePolyHomeoDonor K A
      (coord ⟨G_top (models.ball.symm z), hGA (models.ball.symm z)⟩)
  have hF_cont : Continuous F_donor :=
    (finitePolyHomeoDonor K A).continuous.comp
      (coord.continuous.comp
        ((G_top.continuous.comp models.ball.symm.continuous).subtype_mk _))
  let fA : Fin m → ↥A := inducedInc hA₀A ∘ f₀
  have hfA : Donor.IsSimplicialMap T' (inducedComplex K A) fA := by
    intro s hs
    rw [mem_inducedComplex_faces]
    convert hf (s.map σ.symm.toEmbedding) hs using 1
    ext v
    simp only [Finset.mem_image, Finset.mem_map, fA, Function.comp_apply,
      inducedInc, Function.Embedding.coeFn_mk, f₀]
    constructor
    · rintro ⟨a, ⟨i, hi, rfl⟩, rfl⟩
      exact ⟨σ.symm i, ⟨i, hi, rfl⟩, rfl⟩
    · rintro ⟨u, ⟨i, hi, rfl⟩, rfl⟩
      exact ⟨⟨f (σ.symm i), hA₀A (Finset.mem_image_of_mem f (Finset.mem_univ _))⟩, ⟨i, hi, rfl⟩, rfl⟩
  have hF_bdry : ∀ x' : Donor.realization T',
      F_donor (Donor.intoBall (eDonor x')) = Donor.polyMap hfA x' := by
    intro x'
    let x : Realization T := hT.symm x'
    have hbd : models.ball.symm (Donor.intoBall (eDonor x')) = boundary (t x) := by
      apply models.ball.injective
      rw [models.ball.apply_symm_apply, models_ball_boundary]
      rfl
    apply Subtype.ext
    funext a
    have hLHS : (F_donor (Donor.intoBall (eDonor x'))).val a = (φ (t x)).val a.val := by
      change (coord ⟨G_top (models.ball.symm (Donor.intoBall (eDonor x'))), _⟩).val a = _
      rw [hcoord]
      change (G_top (models.ball.symm (Donor.intoBall (eDonor x')))).val a.val = _
      rw [hbd, hG_top (t x)]
    have hRHS : (Donor.polyMap hfA x').val a =
        (Donor.polyMap (inducedInc_simplicial K hA₀A) (Donor.polyMap hf₀ x')).val a := by
      change Donor.pushCoords (inducedInc hA₀A ∘ f₀) x'.val a =
        Donor.pushCoords (inducedInc hA₀A) (Donor.pushCoords f₀ x'.val) a
      rw [Donor.pushCoords_comp]
    rw [hLHS, hRHS]
    let s₀ : Slice K A₀ :=
      coord₀.symm ((finitePolyHomeoDonor K A₀).symm (Donor.polyMap hf₀ x'))
    have hφeq : φ (t x) = s₀.val := by
      change (coord₀.symm ((finitePolyHomeoDonor K A₀).symm (Donor.polyMap hf₀ (hT (t.symm (t x)))))).val = _
      rw [t.symm_apply_apply, hT.apply_symm_apply]
    rw [hφeq]
    by_cases ha : a.val ∈ A₀
    · let a₀ : ↥A₀ := ⟨a.val, ha⟩
      have haEq : a = inducedInc hA₀A a₀ := Subtype.ext rfl
      rw [haEq, enlargePoly_val_mem K hA₀A (Donor.polyMap hf₀ x') a₀]
      have hc := hcoord₀ s₀ a₀
      rw [coord₀.apply_symm_apply] at hc
      exact hc.symm
    · rw [enlargePoly_val_not_mem K hA₀A (Donor.polyMap hf₀ x') a ha]
      exact s₀.property a.val ha
  obtain ⟨l, U', j, g', ⟨hj_faces, h_ball, hh_ball⟩, hg', hgj⟩ :=
    Donor.relative_simplicial_approx T' (inducedComplex K A) eDonor hfA ⟨F_donor, hF_cont, hF_bdry⟩
  let W : Type u := ULift.{u} (Fin l)
  let B : AbstractSimplicialComplex W := mapComplex U' Equiv.ulift.{u}.symm
  obtain ⟨hB, hhB⟩ := realization_ulift_homeo_donor.{u} U'
  let b : Realization B ≃ₜ Ball d := hB.trans (h_ball.trans models.ball.symm)
  let e : U ↪ W := σ.toEmbedding.trans (j.trans Equiv.ulift.{u}.symm.toEmbedding)
  let g : W → V := fun w => (g' w.down).val
  refine ⟨W, B, b, e, g, ⟨?_, ?_⟩, ?_, ?_⟩
  · intro s hs
    have hs1 : s.map σ.toEmbedding ∈ T'.faces := by
      change (s.map σ.toEmbedding).map σ.symm.toEmbedding ∈ T.faces
      have hEq : (s.map σ.toEmbedding).map σ.symm.toEmbedding = s := by ext u; simp
      rw [hEq]
      exact hs
    have hs2 : (s.map σ.toEmbedding).map j ∈ U'.faces := hj_faces _ hs1
    change (s.map e).map Equiv.ulift.{u}.toEmbedding ∈ U'.faces
    have hEq : (s.map e).map Equiv.ulift.{u}.toEmbedding = (s.map σ.toEmbedding).map j := by
      ext i
      simp only [Finset.mem_map, Equiv.coe_toEmbedding, e, Function.Embedding.trans_apply,
        Equiv.ulift_apply, Equiv.ulift_symm_apply]
      constructor
      · rintro ⟨w, ⟨u, hu, rfl⟩, rfl⟩
        exact ⟨σ u, ⟨u, hu, rfl⟩, rfl⟩
      · rintro ⟨k, ⟨u, hu, rfl⟩, rfl⟩
        exact ⟨ULift.up (j (σ u)), ⟨u, hu, rfl⟩, rfl⟩
    rw [hEq]
    exact hs2
  · intro y
    rw [models_onSphere_iff models (b y)]
    have hmb : models.ball (b y) = h_ball (hB y) := models.ball.apply_symm_apply _
    rw [hmb, hh_ball (hB y)]
    constructor
    · rintro ⟨x', hy', hballEq⟩
      let x : Realization T := hT.symm x'
      refine ⟨x, ?_, ?_⟩
      · funext w
        obtain ⟨i⟩ := w
        have h1 : y.val (ULift.up i) = (hB y).val i := (hhB y i).symm
        rw [h1, hy']
        by_cases hi : ∃ k : Fin m, j k = i
        · obtain ⟨k, rfl⟩ := hi
          rw [j.injective.extend_apply]
          have hek : e (σ.symm k) = ULift.up (j k) := by
            simp [e]
          rw [← hek, e.injective.extend_apply]
          have hkx : x'.val k = (hT x).val k := by simp [x]
          rw [hkx, hhT x k]
        · rw [Function.extend_apply' _ _ _ hi]
          have hnot : ¬∃ u : U, e u = ULift.up i := by
            rintro ⟨u, hu⟩
            exact hi ⟨σ u, congrArg ULift.down hu⟩
          rw [Function.extend_apply' _ _ _ hnot]
          rfl
      · apply models.ball.injective
        rw [hmb, models_ball_boundary]
        apply Subtype.ext
        change (h_ball (hB y)).val = (models.sphere (t x)).val
        exact hballEq
    · rintro ⟨x, hy', hby⟩
      refine ⟨hT x, ?_, ?_⟩
      · funext i
        rw [hhB y i, hy']
        by_cases hi : ∃ k : Fin m, j k = i
        · obtain ⟨k, rfl⟩ := hi
          rw [j.injective.extend_apply]
          have hek : e (σ.symm k) = ULift.up (j k) := by simp [e]
          rw [← hek, e.injective.extend_apply, hhT x k]
        · rw [Function.extend_apply' _ _ _ hi]
          refine Function.extend_apply' _ _ _ ?_
          rintro ⟨u, hu⟩
          exact hi ⟨σ u, congrArg ULift.down hu⟩
      · have hEq : models.ball (b y) = Donor.intoBall (eDonor (hT x)) := by
          rw [hby, models_ball_boundary]
          simp [eDonor]
        rw [← hmb]
        exact congrArg (Subtype.val : Donor.Ball d → Donor.Ambient d) hEq
  · intro s hs
    have hs1 : s.map Equiv.ulift.{u}.toEmbedding ∈ U'.faces := hs
    have hs2 := hg' _ hs1
    rw [mem_inducedComplex_faces] at hs2
    change Finset.image g s ∈ K.faces
    convert hs2 using 1
    ext v
    simp only [Finset.mem_image, Finset.mem_map, Equiv.coe_toEmbedding, Equiv.ulift_apply, g]
    constructor
    · rintro ⟨w, hw, rfl⟩
      exact ⟨g' w.down, ⟨w.down, ⟨w, hw, rfl⟩, rfl⟩, rfl⟩
    · rintro ⟨a, ⟨i, ⟨w, hw, rfl⟩, rfl⟩, rfl⟩
      exact ⟨w, hw, rfl⟩
  · intro v
    have h1 := hgj (σ v)
    change (g' (j (σ v))).val = f v
    rw [h1]
    change f (σ.symm (σ v)) = f v
    rw [σ.symm_apply_apply]

private theorem L8 (models : Models d) (hs : SimpliciallyConnected K k)
    (hd : (d : ℤ) ≤ k + 1) (f : C(Sphere d, Realization K))
    (A : Finset V) (hA : ∀ z, ∀ v ∉ A, (f z).val v = 0)
    (q : C(Sphere d, FinitePoly K A))
    (hq : ∀ z (a : ↥A), (q z).val a = (f z).val a) :
    ∃ g : C(Ball d, Realization K), ∀ z, g (boundary z) = f z := by
  classical
  let qDonor : Donor.Sphere d → Donor.poly (inducedComplex K A) :=
    fun z => finitePolyHomeoDonor K A (q (models.sphere.symm z))
  have hqDonor : Continuous qDonor :=
    (finitePolyHomeoDonor K A).continuous.comp (q.continuous.comp models.sphere.symm.continuous)
  obtain ⟨m, S', dDonor, gS, _, hstar⟩ := Donor.pl_star_approx qDonor hqDonor
  have hgS : Donor.IsSimplicialMap S' (inducedComplex K A) gS :=
    Donor.simplicial_of_star gS (qDonor ∘ dDonor) hstar
  let S : AbstractSimplicialComplex (ULift.{u} (Fin m)) := mapComplex S' Equiv.ulift.{u}.symm
  obtain ⟨hS, hhS⟩ := realization_ulift_homeo_donor.{u} S'
  let tS : Realization S ≃ₜ Sphere d := hS.trans (dDonor.trans models.sphere.symm)
  let gSU : ULift.{u} (Fin m) → V := fun u => (gS u.down).val
  have hgSU : IsSimplicial S K gSU := by
    intro s hs'
    have h1 := hgS _ hs'
    rw [mem_inducedComplex_faces] at h1
    change Finset.image gSU s ∈ K.faces
    convert h1 using 1
    ext v
    simp only [Finset.mem_image, Finset.mem_map, Equiv.coe_toEmbedding, gSU]
    constructor
    · rintro ⟨w, hw, rfl⟩
      exact ⟨gS w.down, ⟨w.down, ⟨w, hw, rfl⟩, rfl⟩, rfl⟩
    · rintro ⟨a, ⟨i, ⟨w, hw, rfl⟩, rfl⟩, rfl⟩
      exact ⟨w, hw, rfl⟩
  obtain ⟨W, B, bB, eSB, gB, hAgrees, hgB, hge⟩ :=
    hs d hd (ULift.{u} (Fin m)) S tS gSU hgSU
  let _ : CompactSpace (Donor.Ball d) :=
    isCompact_iff_compactSpace.mp (isCompact_closedBall (0 : Donor.Ambient d) 1)
  let _ : CompactSpace (Ball d) := models.ball.symm.compactSpace
  let _ : Finite W := L5 bB
  let _ : Fintype W := Fintype.ofFinite W
  let A' : Finset V := A ∪ Finset.univ.image gB
  have hAA' : A ⊆ A' := Finset.subset_union_left
  let inc : ↥A ↪ ↥A' := inducedInc hAA'
  have hinc : Donor.IsSimplicialMap (inducedComplex K A) (inducedComplex K A') inc :=
    inducedInc_simplicial K hAA'
  let q' : Donor.Sphere d → Donor.poly (inducedComplex K A') :=
    fun z => Donor.polyMap hinc (qDonor z)
  have hq' : Continuous q' := (Donor.continuous_polyMap hinc).comp hqDonor
  let gS' : Fin m → ↥A' := inc ∘ gS
  have hgS' : Donor.IsSimplicialMap S' (inducedComplex K A') gS' := by
    intro s hs'
    have h1 := hinc _ (hgS _ hs')
    convert h1 using 1
    ext a
    simp [gS']
  let p' : Donor.Sphere d → Donor.poly (inducedComplex K A') :=
    Donor.polyMap hgS' ∘ dDonor.symm
  have hp' : Continuous p' := (Donor.continuous_polyMap hgS').comp dDonor.symm.continuous
  have hsub : ∀ z (a' : ↥A'), 0 < (p' z).val a' → 0 < (q' z).val a' := by
    intro z a' ha'
    obtain ⟨u, rfl, hu⟩ := (Donor.pushCoords_pos_iff gS' (dDonor.symm z).property.1.1 a').mp ha'
    change 0 < (Donor.polyMap hinc (qDonor z)).val (inc (gS u))
    rw [enlargePoly_val_mem K hAA' (qDonor z) (gS u)]
    simpa only [dDonor.apply_symm_apply] using hstar (dDonor.symm z) u hu
  let l : ℕ := Fintype.card W
  let τ : W ≃ Fin l := Fintype.equivFin W
  let B' : AbstractSimplicialComplex (Fin l) := mapComplex B τ
  obtain ⟨hB, hhB⟩ := realization_homeo_donor B τ
  let gB' : Fin l → ↥A' := fun r =>
    ⟨gB (τ.symm r), Finset.mem_union_right A (Finset.mem_image_of_mem gB (Finset.mem_univ _))⟩
  have hgB' : Donor.IsSimplicialMap B' (inducedComplex K A') gB' := by
    intro s hs'
    rw [mem_inducedComplex_faces]
    convert hgB (s.map τ.symm.toEmbedding) hs' using 1
    ext v
    simp only [Finset.mem_image, Finset.mem_map, Equiv.coe_toEmbedding, gB']
    constructor
    · rintro ⟨a, ⟨r, hr, rfl⟩, rfl⟩
      exact ⟨τ.symm r, ⟨r, hr, rfl⟩, rfl⟩
    · rintro ⟨w, ⟨r, hr, rfl⟩, rfl⟩
      exact ⟨⟨gB (τ.symm r), Finset.mem_union_right A (Finset.mem_image_of_mem gB (Finset.mem_univ _))⟩,
        ⟨r, hr, rfl⟩, rfl⟩
  let F : Donor.Ball d → Donor.poly (inducedComplex K A') :=
    fun z => Donor.polyMap hgB' (hB (bB.symm (models.ball.symm z)))
  have hF : Continuous F :=
    (Donor.continuous_polyMap hgB').comp
      (hB.continuous.comp (bB.symm.continuous.comp models.ball.symm.continuous))
  let jSB : Fin m ↪ Fin l := Equiv.ulift.{u}.symm.toEmbedding.trans (eSB.trans τ.toEmbedding)
  have hgB'_comp : gB' ∘ jSB = gS' := by
    funext i
    apply Subtype.ext
    change gB (τ.symm (τ (eSB (ULift.up i)))) = (gS i).val
    rw [τ.symm_apply_apply]
    exact hge (ULift.up i)
  have hFeq : ∀ z : Donor.Sphere d, F (Donor.intoBall z) = p' z := by
    intro z
    let x' : Donor.realization S' := dDonor.symm z
    let x : Realization S := hS.symm x'
    have htSx : tS x = models.sphere.symm z := by
      simp [tS, x, x']
    obtain ⟨y, hSame, hby⟩ := hAgrees.2.1 x
    have hyBall : bB.symm (models.ball.symm (Donor.intoBall z)) = y := by
      apply bB.injective
      apply models.ball.injective
      rw [bB.apply_symm_apply, models.ball.apply_symm_apply, hby, models_ball_boundary, htSx,
        models.sphere.apply_symm_apply]
    have hBy_eq : (hB y).val = Donor.pushCoords jSB x'.val := by
      rw [Donor.pushCoords_embedding jSB x'.val]
      funext r
      rw [hhB y r]
      have hyExt : y.val = Function.extend eSB x.val 0 :=
        (sameBoundaryPoint_iff_extend eSB x y).mp hSame
      rw [hyExt]
      by_cases hr : ∃ i : Fin m, jSB i = r
      · obtain ⟨i, rfl⟩ := hr
        rw [jSB.injective.extend_apply]
        have hτ : τ.symm (jSB i) = eSB (ULift.up i) := by simp [jSB]
        rw [hτ, eSB.injective.extend_apply]
        have h1 : (hS x).val i = x.val (ULift.up i) := hhS x i
        rw [← h1]
        simp [x]
      · rw [Function.extend_apply' _ _ _ hr]
        refine Function.extend_apply' _ _ _ ?_
        rintro ⟨u, hu⟩
        refine hr ⟨u.down, ?_⟩
        apply τ.symm.injective
        simpa [jSB] using hu
    apply Subtype.ext
    change Donor.pushCoords gB' (hB (bB.symm (models.ball.symm (Donor.intoBall z)))).val =
      Donor.pushCoords gS' x'.val
    rw [hyBall, hBy_eq, Donor.pushCoords_comp, hgB'_comp]
  obtain ⟨G_donor, hG_cont, hG_bdry⟩ := Donor.fill_of_approx p' q' hp' hq' hsub F hF hFeq
  obtain ⟨coord', hcoord'⟩ := L3 (K := K) A'
  let G : C(Ball d, Realization K) :=
    ⟨fun y => (coord'.symm ((finitePolyHomeoDonor K A').symm (G_donor (models.ball y)))).val,
      continuous_subtype_val.comp
        (coord'.symm.continuous.comp
          ((finitePolyHomeoDonor K A').symm.continuous.comp
            (hG_cont.comp models.ball.continuous)))⟩
  refine ⟨G, fun z => ?_⟩
  apply Subtype.ext
  funext v
  let s' : Slice K A' :=
    coord'.symm ((finitePolyHomeoDonor K A').symm (G_donor (models.ball (boundary z))))
  change s'.val.val v = (f z).val v
  by_cases hv' : v ∈ A'
  · let a' : ↥A' := ⟨v, hv'⟩
    have hc' := hcoord' s' a'
    rw [coord'.apply_symm_apply] at hc'
    have hval : s'.val.val v = (G_donor (models.ball (boundary z))).val a' := hc'.symm
    rw [hval, models_ball_boundary, hG_bdry (models.sphere z)]
    by_cases hv : v ∈ A
    · let a : ↥A := ⟨v, hv⟩
      have haEq : a' = inc a := Subtype.ext rfl
      rw [haEq]
      change (Donor.polyMap hinc (qDonor (models.sphere z))).val (inc a) = (f z).val v
      rw [enlargePoly_val_mem K hAA' (qDonor (models.sphere z)) a]
      change (q (models.sphere.symm (models.sphere z))).val a = (f z).val v
      rw [models.sphere.symm_apply_apply]
      exact hq z a
    · change (Donor.polyMap hinc (qDonor (models.sphere z))).val a' = (f z).val v
      rw [enlargePoly_val_not_mem K hAA' (qDonor (models.sphere z)) a' hv]
      exact (hA z v hv).symm
  · rw [s'.property v hv']
    exact (hA z v (fun hv => hv' (hAA' hv))).symm

end GlueLeaves

theorem OMA.solution : type_of% @OMA.S_mo_497722.main := by
  classical
  intro V K k _hk
  constructor
  · intro ht d hd U T t f hf
    obtain ⟨models⟩ := L4 d
    let _ : CompactSpace (Sphere d) := models.sphere.symm.compactSpace
    let _ : Finite U := L5 t
    obtain ⟨W, B, b, e, g, hr, hg, he⟩ := L7 models (ht d hd) t f hf
    exact ⟨W, B, b, e, g, (L6 e t b).2 hr, hg, he⟩
  · intro hs d hd f
    obtain ⟨models⟩ := L4 d
    let _ : CompactSpace (Sphere d) := models.sphere.symm.compactSpace
    obtain ⟨A, h⟩ := L2 (Set.range f) (isCompact_range f.continuous)
    have hA (z : Sphere d) : ∀ v ∉ A, (f z).val v = 0 :=
      h (f z) ⟨z, rfl⟩
    obtain ⟨coord, hcoord⟩ := L3 (K := K) A
    let lift : C(Sphere d, Slice K A) :=
      ⟨fun z => ⟨f z, hA z⟩, f.continuous.subtype_mk hA⟩
    let q : C(Sphere d, FinitePoly K A) :=
      ⟨fun z => coord (lift z), coord.continuous.comp lift.continuous⟩
    exact L8 models hs hd f A hA q (fun z a => hcoord (lift z) a)
