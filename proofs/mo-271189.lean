import OMAStatements.S_mo_271189
import Mathlib

-- Problem: mo-271189
-- Upstream: https://mathoverflow.net/questions/271189
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)

open scoped ContinuousMap
open Function Topology


namespace OMA.Aux_mo_271189

open OMA.S_mo_271189 Set
open scoped unitInterval

noncomputable section

private theorem homotopic_in {A : Type*} [TopologicalSpace A] {U : Set A}
    (hU : IsSimplyConnected U) {x y : A} (p q : Path x y)
    (hp : ∀ t, p t ∈ U) (hq : ∀ t, q t ∈ U) : p.Homotopic q := by
  let : SimplyConnectedSpace U := hU
  let x' : U := ⟨x, p.source ▸ hp 0⟩
  let y' : U := ⟨y, p.target ▸ hp 1⟩
  let p' : Path x' y' :=
    ⟨⟨fun t => ⟨p t, hp t⟩, p.continuous.subtype_mk _⟩,
      Subtype.ext p.source, Subtype.ext p.target⟩
  let q' : Path x' y' :=
    ⟨⟨fun t => ⟨q t, hq t⟩, q.continuous.subtype_mk _⟩,
      Subtype.ext q.source, Subtype.ext q.target⟩
  have ep : p'.map continuous_subtype_val = p := by ext t; rfl
  have eq : q'.map continuous_subtype_val = q := by ext t; rfl
  rw [← ep, ← eq]
  exact (SimplyConnectedSpace.paths_homotopic p' q').map ⟨_, continuous_subtype_val⟩

open Path.Homotopic.Quotient in
private theorem simplyConnected_of_two_opens {A : Type*} [TopologicalSpace A]
    {U V : Set A} (oU : IsOpen U) (oV : IsOpen V) (cover : U ∪ V = univ)
    (sU : IsSimplyConnected U) (sV : IsSimplyConnected V)
    (sUV : IsPathConnected (U ∩ V)) : SimplyConnectedSpace A := by
  classical
  have allmem (x : A) : x ∈ U ∨ x ∈ V := show x ∈ U ∪ V by simp [cover]
  obtain ⟨a, ha⟩ := sUV.nonempty
  have legs (x : A) : ∃ p : Path a x,
      (x ∈ U → ∀ t, p t ∈ U) ∧ (x ∈ V → ∀ t, p t ∈ V) := by
    by_cases hU : x ∈ U
    · by_cases hV : x ∈ V
      · let j := sUV.joinedIn a ha x ⟨hU, hV⟩
        exact ⟨j.somePath, fun _ t => (j.somePath_mem t).1,
          fun _ t => (j.somePath_mem t).2⟩
      · let j := sU.isPathConnected.joinedIn a ha.1 x hU
        exact ⟨j.somePath, fun _ => j.somePath_mem, fun h => (hV h).elim⟩
    · let j := sV.isPathConnected.joinedIn a ha.2 x ((allmem x).resolve_left hU)
      exact ⟨j.somePath, fun h => (hU h).elim, fun _ => j.somePath_mem⟩
  choose leg hleg using legs
  have step {W : Set A} (sW : IsSimplyConnected W)
      (hW : ∀ x ∈ W, ∀ t, leg x t ∈ W) {x y : A} (p : Path x y)
      (hp : ∀ t, p t ∈ W) : (mk (leg x)).trans (mk p) = mk (leg y) := by
    have hx : x ∈ W := by simpa using hp 0
    have hy : y ∈ W := by simpa using hp 1
    apply Quotient.sound
    apply homotopic_in sW _ _ _ (hW y hy)
    intro t
    rw [Path.trans_apply]
    split <;> solve
      | apply hW x hx
      | apply hp
  apply simply_connected_iff_loops_nullhomotopic.mpr
  refine ⟨⟨⟨a⟩, fun x y => ⟨(leg x).symm.trans (leg y)⟩⟩, ?_⟩
  intro x γ
  let W : Bool → Set A := fun b => if b then U else V
  obtain ⟨t, ht₀, hmono, ⟨n, hn⟩, hsub⟩ :=
    exists_monotone_Icc_subset_open_cover_unitInterval
      (c := fun b => γ ⁻¹' W b)
      (fun b => by cases b <;> simp [W, oU.preimage γ.continuous, oV.preimage γ.continuous])
      (fun t _ => by
        rcases allmem (γ t) with h | h
        · exact mem_iUnion.mpr ⟨true, by simpa [W] using h⟩
        · exact mem_iUnion.mpr ⟨false, by simpa [W] using h⟩)
  have initial (k : ℕ) :
      (mk (leg (γ (t 0)))).trans (mk (γ.subpath (t 0) (t k))) = mk (leg (γ (t k))) := by
    induction k with
    | zero => simp [Path.subpath_self]
    | succ k ih =>
      have hjoin : (mk (γ.subpath (t 0) (t k))).trans
          (mk (γ.subpath (t k) (t (k + 1)))) = mk (γ.subpath (t 0) (t (k + 1))) :=
        Quotient.sound ⟨Path.Homotopy.subpathTransSubpath γ _ _ _⟩
      rw [← hjoin, ← trans_assoc, ih]
      obtain ⟨b, hb⟩ := hsub k
      have hmem (s : I) : γ.subpath (t k) (t (k + 1)) s ∈ W b := by
        apply hb
        change Set.Icc.convexComb (t k) (t (k + 1)) s ∈ _
        rw [← uIcc_of_le (hmono (Nat.le_succ k)), ← Path.range_subpathAux]
        exact mem_range_self s
      cases b
      · exact step sV (fun z hz => (hleg z).2 hz) _ (by simpa [W] using hmem)
      · exact step sU (fun z hz => (hleg z).1 hz) _ (by simpa [W] using hmem)
  have h := initial n
  rw [ht₀, hn n le_rfl, Path.subpath_zero_one] at h
  have transport {y z : A} (hy : y = x) (hz : z = x)
      (e : (mk (leg y)).trans (mk (γ.cast hy hz)) = mk (leg z)) :
      (mk (leg x)).trans (mk γ) = mk (leg x) := by
    subst y
    subst z
    simpa using e
  have h' := transport γ.source γ.target h
  apply Path.Homotopic.Quotient.eq.mp
  change mk γ = refl x
  simpa only [← trans_assoc, symm_trans, refl_trans] using
    congrArg (fun p => (mk (leg x)).symm.trans p) h'

private theorem c2_cases (g : C₂) : g = 1 ∨ g = c₂Generator := by
  change g.toAdd = (0 : ZMod 2) ∨ g.toAdd = 1
  generalize g.toAdd = h
  fin_cases h <;> first | exact Or.inl rfl | exact Or.inr rfl

private theorem generator_ne : c₂Generator ≠ 1 := by decide
private theorem generator_sq : c₂Generator * c₂Generator = 1 := by decide

private theorem c2_sq (g : C₂) : g * g = 1 := by
  rcases c2_cases g with rfl | rfl
  · simp
  · exact generator_sq

private theorem smul_sphere {d : ℕ} (x : Sphere d) : c₂Generator • x = -x := by
  change (if c₂Generator = 1 then x else -x) = -x
  rw [if_neg generator_ne]

private theorem sphere_neg_ne {d : ℕ} (x : Sphere d) : -x ≠ x := by
  intro h
  have he : -(x : EuclideanSpace ℝ (Fin (d + 1))) = x := congrArg Subtype.val h
  have hz : (x : EuclideanSpace ℝ (Fin (d + 1))) = 0 := by
    have ht : (2 : ℝ) • (x : EuclideanSpace ℝ (Fin (d + 1))) = 0 := by
      rw [two_smul]
      exact (congrArg (fun y => (x : EuclideanSpace ℝ (Fin (d + 1))) + y) he.symm).trans
        (add_neg_cancel _)
    exact (smul_eq_zero.mp ht).resolve_left (by norm_num)
  simpa [hz] using norm_eq_of_mem_sphere x

private instance sphere_smul_continuous (d : ℕ) : ContinuousConstSMul C₂ (Sphere d) where
  continuous_const_smul g := by
    rcases c2_cases g with rfl | rfl
    · show Continuous (fun x : Sphere d => (1 : C₂) • x)
      simp only [one_smul]
      exact continuous_id
    · simp only [smul_sphere]
      exact continuous_subtype_val.neg.subtype_mk _

private instance sphere_smul_free (d : ℕ) : IsCancelSMul C₂ (Sphere d) where
  right_cancel' g h x e := by
    rcases c2_cases g with rfl | rfl <;> rcases c2_cases h with rfl | rfl
    · rfl
    · simp only [one_smul, smul_sphere] at e
      exact (sphere_neg_ne x e.symm).elim
    · simp only [one_smul, smul_sphere] at e
      exact (sphere_neg_ne x e).elim
    · rfl

private theorem orbitCover (X : Type*) [TopologicalSpace X] [T2Space X]
    [LocallyCompactSpace X] [MulAction C₂ X] [ContinuousConstSMul C₂ X]
    [IsCancelSMul C₂ X] : IsQuotientCoveringMap (π X) C₂ := by
  let : Finite C₂ := inferInstanceAs (Finite (ZMod 2))
  exact isQuotientCoveringMap_quotientMk_of_properlyDiscontinuousSMul

private def puncturedSphere (d : ℕ) (x : Sphere d) :
    ({x}ᶜ : Set (Sphere d)) ≃ₜ (ℝ ∙ (x : EuclideanSpace ℝ (Fin (d + 1))))ᗮ := by
  let e := stereographic (norm_eq_of_mem_sphere x)
  exact (Homeomorph.setCongr (stereographic_source (norm_eq_of_mem_sphere x)).symm).trans
    (e.toHomeomorphSourceTarget.trans
      ((Homeomorph.setCongr (stereographic_target (norm_eq_of_mem_sphere x))).trans
        (Homeomorph.Set.univ _)))

private theorem sphere_simple {d : ℕ} (hd : 2 ≤ d) :
    SimplyConnectedSpace (Sphere d) := by
  let E := EuclideanSpace ℝ (Fin (d + 1))
  let a : Sphere d := ⟨EuclideanSpace.single 0 1, by simp⟩
  let b : Sphere d := -a
  have hba : b ≠ a := sphere_neg_ne a
  let U : Set (Sphere d) := {a}ᶜ
  let V : Set (Sphere d) := {b}ᶜ
  have hU : IsOpen U := isClosed_singleton.isOpen_compl
  have hV : IsOpen V := isClosed_singleton.isOpen_compl
  have cover : U ∪ V = univ := by
    ext x
    simp only [U, V, mem_union, mem_compl_iff, mem_singleton_iff, mem_univ, iff_true]
    by_cases h : x = a
    · exact Or.inr (h ▸ Ne.symm hba)
    · exact Or.inl h
  have s (x : Sphere d) : IsSimplyConnected ({x}ᶜ : Set (Sphere d)) :=
    (puncturedSphere d x).toHomotopyEquiv.simplyConnectedSpace
  refine simplyConnected_of_two_opens hU hV cover (s a) (s b) ?_
  let e := puncturedSphere d a
  let b' : U := ⟨b, hba⟩
  have hdim : 1 < Module.rank ℝ (ℝ ∙ (a : E))ᗮ := by
    let : Fact (Module.finrank ℝ E = d + 1) := ⟨by simp [E]⟩
    have ha0 : (a : E) ≠ 0 := by
      intro h
      simpa [h] using norm_eq_of_mem_sphere a
    have hd' := Submodule.finrank_orthogonal_span_singleton (𝕜 := ℝ) (n := d) ha0
    rw [← Module.finrank_eq_rank, hd']
    exact_mod_cast hd
  have hpre : IsPathConnected ({b'}ᶜ : Set U) := by
    rw [← e.isPathConnected_image]
    convert isPathConnected_compl_singleton_of_one_lt_rank hdim (e b') using 1
    ext z
    constructor
    · rintro ⟨x, hx, rfl⟩
      exact fun he => hx (mem_singleton_iff.mpr (e.injective he))
    · intro hz
      exact ⟨e.symm z, fun he => hz (mem_singleton_iff.mpr
        (by simpa using congrArg e (mem_singleton_iff.mp he))), e.apply_symm_apply z⟩
  convert hpre.image (continuous_subtype_val : Continuous (Subtype.val : U → Sphere d)) using 1
  ext x
  constructor
  · rintro ⟨hx, hx'⟩
    exact ⟨⟨x, hx⟩, fun h => hx' (mem_singleton_iff.mpr
      (congrArg Subtype.val (mem_singleton_iff.mp h))), rfl⟩
  · rintro ⟨y, hy, rfl⟩
    exact ⟨y.property, fun h => hy (mem_singleton_iff.mpr
      (Subtype.ext (mem_singleton_iff.mp h)))⟩

private theorem sphere_locallyPathConnected (d : ℕ) :
    LocallyPathConnectedSpace (Sphere d) := by
  let : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin (d + 1))) = d + 1) := ⟨by simp⟩
  exact ChartedSpace.locallyPathConnectedSpace (EuclideanSpace ℝ (Fin d)) (Sphere d)


private theorem orbit_surj (X : Type*) [TopologicalSpace X] [MulAction C₂ X] :
    Surjective (π X) := @Quotient.mk'_surjective X (MulAction.orbitRel C₂ X)

private theorem orbit_smul {X : Type*} [TopologicalSpace X] [MulAction C₂ X]
    (g : C₂) (x : X) : π X (g • x) = π X x :=
  Quotient.sound (MulAction.orbitRel_apply.mpr ⟨g, rfl⟩)

private def descend {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] [MulAction C₂ X]
    (f : C(X, Y)) (h : ∀ x, f (c₂Generator • x) = f x) : C(Orbit X, Y) := by
  have invariant (x y : X) (e : MulAction.orbitRel C₂ X x y) : f x = f y := by
    obtain ⟨g, rfl⟩ := MulAction.orbitRel_apply.mp e
    rcases c2_cases g with rfl | rfl
    · simp
    · exact h y
  exact ⟨Quotient.lift f invariant, f.continuous.quotient_lift invariant⟩

private theorem descend_apply {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    [MulAction C₂ X] (f : C(X, Y)) (h : ∀ x, f (c₂Generator • x) = f x)
    (x : X) : descend f h (π X x) = f x := rfl

private theorem projective_null {d : ℕ} (hd : 2 ≤ d)
    {Z E G : Type*} [TopologicalSpace Z] [TopologicalSpace E] [ContractibleSpace E]
    [Group G] [MulAction G E] {p : E → Z} (hp : IsQuotientCoveringMap p G)
    (ht : ∀ g : G, g * g = 1 → g = 1) (q : C(Projective d, Z)) : q.Nullhomotopic := by
  let : SimplyConnectedSpace (Sphere d) := sphere_simple hd
  let : LocallyPathConnectedSpace (Sphere d) := sphere_locallyPathConnected d
  let a : Sphere d := Classical.choice inferInstance
  obtain ⟨e, he⟩ := hp.surjective (q (π (Sphere d) a))
  obtain ⟨f, ⟨_, hf⟩, _⟩ :=
    hp.isCoveringMap.existsUnique_continuousMap_lifts (q.comp (π (Sphere d))) a e he
  have lifts (x : Sphere d) : p (f x) = q (π (Sphere d) x) := congrFun hf x
  have lift_neg (x : Sphere d) : p (f (-x)) = p (f x) := by
    rw [lifts, lifts, ← smul_sphere, orbit_smul]
  obtain ⟨g, hg⟩ := hp.apply_eq_iff_mem_orbit.mp (lift_neg a)
  have heq : (fun x : Sphere d => f (-x)) = fun x => g • f x :=
    hp.isCoveringMap.eq_of_comp_eq
      (f.continuous.comp (continuous_subtype_val.neg.subtype_mk _))
      ((hp.continuous_const_smul g).comp f.continuous)
      (funext fun x => (lift_neg x).trans (hp.map_smul g).symm) a hg.symm
  have hneg (x : Sphere d) : f (-x) = g • f x := congrFun heq x
  have hg_sq : g * g = 1 := by
    apply hp.isCancelSMul.right_cancel' _ _ (f a)
    rw [mul_smul, ← hneg, ← hneg, neg_neg, one_smul]
  have hinv (x : Sphere d) : f (c₂Generator • x) = f x := by
    rw [smul_sphere, hneg, ht g hg_sq, one_smul]
  let F := descend f hinv
  let P : C(E, Z) := ⟨p, hp.continuous⟩
  have hq : P.comp F = q := by
    ext z
    obtain ⟨x, rfl⟩ := orbit_surj (Sphere d) z
    exact lifts x
  rw [← hq]
  exact ((id_nullhomotopic E).comp_left F).comp_right P

private theorem no_homotopy_equiv {d : ℕ} {Y Z : Type*} [TopologicalSpace Y]
    [TopologicalSpace Z] (q : C(Projective d, Y))
    (hq : ∀ g : C(Projective d, Y), q.Homotopic g → Surjective g)
    (hnull : ∀ f : C(Projective d, Z), f.Nullhomotopic) (hz : ¬ SimplyConnectedSpace Z) :
    IsEmpty (Y ≃ₕ Z) := by
  refine ⟨fun e => ?_⟩
  have hy : q.Nullhomotopic := by
    have h := (hnull (e.toFun.comp q)).comp_right e.invFun
    exact ⟨_, (e.left_inv.comp (.refl q)).symm.trans h.choose_spec⟩
  have hy' := hq _ hy.choose_spec
  have hs : Subsingleton Y := ⟨fun a b => by
    obtain ⟨x, hx⟩ := hy' a
    obtain ⟨y, hy⟩ := hy' b
    exact hx.symm.trans hy⟩
  let y := hy.choose
  have hc : ContractibleSpace Y := (contractible_iff_id_nullhomotopic Y).mpr <| by
    refine ⟨y, ?_⟩
    have e : ContinuousMap.const Y y = ContinuousMap.id Y :=
      ContinuousMap.ext fun _ => hs.elim _ _
    rw [e]
  exact hz e.symm.simplyConnectedSpace

private theorem cover_not_simple {Z E G : Type*} [TopologicalSpace Z] [TopologicalSpace E]
    [ContractibleSpace E] [Group G] [MulAction G E] {p : E → Z}
    (hp : IsQuotientCoveringMap p G) (hg : Nontrivial G) : ¬ SimplyConnectedSpace Z := by
  intro hZ
  let e : E := Classical.choice inferInstance
  have h := hp.fundamentalGroupToMulOpposite_surjective (x := p e) ⟨e, rfl⟩
  have hs : Subsingleton Gᵐᵒᵖ := h.subsingleton
  obtain ⟨a, b, hab⟩ := hg.exists_pair_ne
  exact hab (MulOpposite.op_injective (hs.elim (MulOpposite.op a) (MulOpposite.op b)))

private theorem circle_cover_order
    (g : Multiplicative (AddSubgroup.zmultiples (1 : ℝ))) (hg : g * g = 1) : g = 1 := by
  have h : (g.toAdd : ℝ) + (g.toAdd : ℝ) = 0 :=
    congrArg (fun z : Multiplicative (AddSubgroup.zmultiples (1 : ℝ)) => (z.toAdd : ℝ)) hg
  apply Multiplicative.ofAdd.symm.injective
  apply Subtype.ext
  change (g.toAdd : ℝ) = 0
  linarith

private theorem circle_deck_nontrivial :
    Nontrivial (Multiplicative (AddSubgroup.zmultiples (1 : ℝ))) := by
  let g : AddSubgroup.zmultiples (1 : ℝ) := ⟨1, AddSubgroup.mem_zmultiples_iff.mpr ⟨1, by simp⟩⟩
  refine ⟨⟨Multiplicative.ofAdd g, 1, fun h => ?_⟩⟩
  have h' := congrArg (fun z : Multiplicative (AddSubgroup.zmultiples (1 : ℝ)) => (z.toAdd : ℝ)) h
  change (1 : ℝ) = 0 at h'
  exact one_ne_zero h'

universe u v w t

private theorem projective_restriction (d : ℕ) (hd : 2 ≤ d) (Y : Type u) [TopologicalSpace Y] :
    ProjectiveRestriction.{u, v, w, t} d Y := by
  let : SimplyConnectedSpace (Sphere d) := sphere_simple hd
  intro q hq
  refine ⟨(hq q (.refl q)).pathConnectedSpace q.continuous, ?_, ?_⟩
  · have hp := IsAddQuotientCoveringMap.toMultiplicative
      ((↑) : ℝ → UnitAddCircle) (AddSubgroup.zmultiples (1 : ℝ))
      (AddCircle.isAddQuotientCoveringMap_coe (1 : ℝ))
    exact no_homotopy_equiv q hq (projective_null hd hp circle_cover_order)
      (cover_not_simple hp circle_deck_nontrivial)
  · intro Z _ E _ _ G _ _ p hp ht hg
    exact no_homotopy_equiv q hq (projective_null hd hp ht) (cover_not_simple hp hg)


private theorem homotopic_orbit_surj {d : ℕ} {X : Type*} [TopologicalSpace X]
    [MulAction C₂ X] (hp : IsQuotientCoveringMap (π X) C₂)
    [PathConnectedSpace (Sphere d)]
    (f : C(Sphere d, X)) (hf : Equivariant f)
    (hs : ∀ f' : C(Sphere d, X), Equivariant f' → Surjective f')
    {q : C(Projective d, Orbit X)} (hq : ∀ x, q (π (Sphere d) x) = π X (f x))
    (g : C(Projective d, Orbit X)) (H : q.Homotopic g) : Surjective g := by
  obtain ⟨H⟩ := H
  let B : C(I × Sphere d, Orbit X) :=
    H.toContinuousMap.comp ((ContinuousMap.id I).prodMap (π (Sphere d)))
  have hB (x : Sphere d) : B (0, x) = π X (f x) :=
    (H.apply_zero _).trans (hq x)
  let F := hp.isCoveringMap.liftHomotopy B f hB
  have FL (z : I × Sphere d) : π X (F z) = B z :=
    congrFun (hp.isCoveringMap.liftHomotopy_lifts B f _) z
  have F0 (x : Sphere d) : F (0, x) = f x :=
    hp.isCoveringMap.liftHomotopy_zero B f _ x
  let a : Sphere d := Classical.choice inferInstance
  have feq : (fun z : I × Sphere d => F (z.1, -z.2)) =
      fun z => c₂Generator • F z := by
    refine hp.isCoveringMap.eq_of_comp_eq
      (F.continuous.comp (continuous_fst.prodMk
        ((continuous_subtype_val.neg.subtype_mk _).comp continuous_snd)))
      ((hp.continuous_const_smul c₂Generator).comp F.continuous) ?_ (0, a) ?_
    · funext z
      change π X (F (z.1, -z.2)) = π X (c₂Generator • F z)
      rw [hp.map_smul, FL, FL]
      change H (z.1, π (Sphere d) (-z.2)) = H (z.1, π (Sphere d) z.2)
      rw [← smul_sphere, orbit_smul]
    · change F (0, -a) = c₂Generator • F (0, a)
      rw [F0, F0]
      exact hf a
  let f' : C(Sphere d, X) :=
    ⟨fun x => F (1, x), F.continuous.comp (continuous_const.prodMk continuous_id)⟩
  have hf' : Equivariant f' := fun x => congrFun feq (1, x)
  intro y
  obtain ⟨x, hx⟩ := orbit_surj X y
  obtain ⟨s, hs⟩ := hs f' hf' x
  refine ⟨π (Sphere d) s, ?_⟩
  calc
    g (π (Sphere d) s) = B (1, s) := (H.apply_one _).symm
    _ = π X (f' s) := (FL (1, s)).symm
    _ = y := (congrArg (π X) hs).trans hx

open Path.Homotopic.Quotient in
private theorem path_map_eq_cast {A B : Type*} [TopologicalSpace A] [TopologicalSpace B]
    {a b : A} (p : Path.Homotopic.Quotient a b) {f g : C(A, B)} (h : f = g)
    (ha : f a = g a) (hb : f b = g b) :
    p.map f = (p.map g).cast ha hb := by
  subst g
  exact (cast_rfl_rfl _).symm

open Path.Homotopic.Quotient in
private theorem equivariant_split {d : ℕ} {X : Type*} [TopologicalSpace X] [MulAction C₂ X]
    (hp : IsQuotientCoveringMap (π X) C₂) [SimplyConnectedSpace (Sphere d)]
    (f : C(Sphere d, X)) (hf : Equivariant f)
    {q : C(Projective d, Orbit X)} (hq : ∀ x, q (π (Sphere d) x) = π X (f x)) :
    ∃ x : X, ∃ χ : FundamentalGroup (Orbit X) (π X x) →* C₂ᵐᵒᵖ,
      Injective (FundamentalGroup.map (π X) x) ∧
      χ.ker = (FundamentalGroup.map (π X) x).range ∧
      ∃ γ : FundamentalGroup (Orbit X) (π X x), χ γ ≠ 1 ∧ γ * γ = 1 := by
  let a : Sphere d := Classical.choice inferInstance
  let x := f a
  let e : (π X) ⁻¹' {π X x} := ⟨x, rfl⟩
  let χ := hp.fundamentalGroupToMulOpposite e
  refine ⟨x, χ, ?_, ?_, ?_⟩
  · exact hp.isCoveringMap.injective_path_homotopic_map x x
  · rw [hp.ker_fundamentalGroupToMulOpposite, hp.ker_monodromyPerm e]
    congr 1
    ext1 γ
    change FundamentalGroup.mapOfEq (π X) (x := x) (y := π X x) rfl γ =
      FundamentalGroup.map (π X) x γ
    rw [FundamentalGroup.mapOfEq_apply, FundamentalGroup.map_apply, cast_rfl_rfl]
  · let P := π (Sphere d)
    have hpa : P (-a) = P a := by
      change π (Sphere d) (-a) = π (Sphere d) a
      rw [← smul_sphere, orbit_smul]
    let p : Path a (-a) := PathConnectedSpace.somePath _ _
    let γ₀ : FundamentalGroup (Projective d) (P a) :=
      ((mk p).map P).cast rfl hpa.symm
    let ψ := FundamentalGroup.mapOfEq q (hq a)
    let γ := ψ γ₀
    refine ⟨γ, ?_, ?_⟩
    · have hlast : π X (f (-a)) = π X x := by rw [hf a, orbit_smul]
      let e' : (π X) ⁻¹' {π X x} := ⟨f (-a), hlast⟩
      have hmon : hp.isCoveringMap.monodromy γ e = e' := by
        apply hp.isCoveringMap.monodromy_eq_of_map_eq ((mk p).map f)
        have hcomm : (π X).comp f = q.comp P :=
          ContinuousMap.ext fun s => (hq s).symm
        change ((mk p).map f).map (π X) = Path.Homotopic.Quotient.cast (ψ γ₀) rfl hlast
        dsimp only [ψ, γ₀]
        rw [FundamentalGroup.mapOfEq_apply, map_cast, Path.Homotopic.Quotient.cast_cast,
          Path.Homotopic.Quotient.cast_cast, ← map_comp, ← map_comp]
        exact path_map_eq_cast (mk p) hcomm _ _
      intro heq
      have he := (hp.fundamentalGroupToMulOpposite_eq_one_iff.mp heq).symm.trans hmon
      have hc : x = c₂Generator • x := (congrArg Subtype.val he).trans (hf a)
      exact generator_ne ((hp.isCancelSMul.right_cancel' _ _ x ((one_smul C₂ x).trans hc)).symm)
    · have hcov := orbitCover (Sphere d)
      let ea : (π (Sphere d)) ⁻¹' {P a} := ⟨a, rfl⟩
      let χ₀ := hcov.fundamentalGroupToMulOpposite ea
      have hsq : γ₀ * γ₀ = 1 := by
        apply hcov.fundamentalGroupToMulOpposite_injective (e := ea)
        change χ₀ (γ₀ * γ₀) = χ₀ 1
        rw [map_mul, map_one]
        exact MulOpposite.unop_injective (by simpa using c2_sq (χ₀ γ₀).unop)
      change ψ γ₀ * ψ γ₀ = 1
      rw [← map_mul, hsq, map_one]

private theorem equivariant_restriction : EquivariantRestriction.{u} := by
  intro d hd X _ _ _ _ _ _ f hf hs
  let : SimplyConnectedSpace (Sphere d) := sphere_simple hd
  let : PathConnectedSpace X := (hs f hf).pathConnectedSpace f.continuous
  let hp := orbitCover X
  have hinv (s : Sphere d) : ((π X).comp f) (c₂Generator • s) = ((π X).comp f) s := by
    change π X (f (c₂Generator • s)) = π X (f s)
    rw [smul_sphere, hf s, orbit_smul]
  let q := descend ((π X).comp f) hinv
  have hq (s : Sphere d) : q (π (Sphere d) s) = π X (f s) :=
    descend_apply _ _ s
  have hsurj := homotopic_orbit_surj hp f hf hs hq
  refine ⟨inferInstance, inferInstance, ⟨q, hq, hsurj⟩, ?_, ?_,
    equivariant_split hp f hf hq⟩
  · intro v hv y
    have H : q.Homotopic (v.comp q) := by
      simpa only [ContinuousMap.id_comp] using hv.comp (.refl q)
    obtain ⟨s, hs⟩ := hsurj (v.comp q) H y
    exact ⟨q s, hs⟩
  · intro v hv y
    have h : Equivariant (v.comp f) := fun s => by
      change v (f (-s)) = c₂Generator • v (f s)
      rw [hf, hv]
    obtain ⟨s, hs⟩ := hs (v.comp f) h y
    exact ⟨f s, hs⟩

end

end OMA.Aux_mo_271189

theorem OMA.solution : type_of% @OMA.S_mo_271189.main := by
  exact ⟨OMA.Aux_mo_271189.projective_restriction, OMA.Aux_mo_271189.equivariant_restriction⟩
