import OMAStatements.S_mo_375449
import Mathlib
-- Credit: @pankajarm

namespace OMA.S_mo_375449

universe u

open Topology

section General

variable {Obj Y : Type u} [TopologicalSpace Obj] [T2Space Obj] [TopologicalSpace Y]

/-- Intersect a patch with a clopen set. -/
def LocalPatch.interClopen {p : Y → Obj} (hp : Continuous p) (U : LocalPatch p) (C : Set Y)
    (hC : IsClopen C) : LocalPatch p where
  carrier := U.carrier ∩ C
  isCompact_carrier := U.isCompact_carrier.inter_right hC.isClosed
  isOpen_carrier := U.isOpen_carrier.inter hC.isOpen
  isOpen_image := by
    have : p '' (U.carrier ∩ C) = p '' U.carrier \ p '' (U.carrier ∩ Cᶜ) := by
      ext x
      constructor
      · rintro ⟨y, ⟨hyU, hyC⟩, rfl⟩
        refine ⟨⟨y, hyU, rfl⟩, ?_⟩
        rintro ⟨z, ⟨hzU, hzC⟩, hz⟩
        exact hzC ((U.injOn hzU hyU hz) ▸ hyC)
      · rintro ⟨⟨y, hyU, rfl⟩, h⟩
        by_cases hyC : y ∈ C
        · exact ⟨y, ⟨hyU, hyC⟩, rfl⟩
        · exact absurd ⟨y, ⟨hyU, hyC⟩, rfl⟩ h
    rw [this]
    exact U.isOpen_image.sdiff
      ((U.isCompact_carrier.inter_right hC.compl.isClosed).image hp).isClosed
  injOn := U.injOn.mono Set.inter_subset_left

omit [TopologicalSpace Y] in
theorem mem_ite_iff {U : Set Y} {y z : Y} [Decidable (y ∈ U)]
    (h : z ∈ (if y ∈ U then U else Uᶜ)) : z ∈ U ↔ y ∈ U := by
  by_cases hy : y ∈ U
  · rw [if_pos hy] at h; exact ⟨fun _ => hy, fun _ => h⟩
  · rw [if_neg hy] at h; exact ⟨fun hz => absurd hz h, fun h' => absurd h' hy⟩

end General

section Core

variable {Obj Mor Y T : Type u} [TopologicalSpace Obj] [T2Space Obj]
  [TopologicalSpace Mor] {G : TopGroupoid Obj Mor}
  [TopologicalSpace Y] [T2Space Y] [TopologicalSpace T] [DiscreteTopology T]
  {n : ℕ} {K : TypedGSimplicialComplex G Y T n}

theorem gr_val_nonneg (η : GeomRealization K) (y : Y) : 0 ≤ η.val y := by
  by_cases h : y ∈ η.supp
  · exact (η.pos_of_mem y h).le
  · rw [η.zero_of_not_mem y h]

theorem gr_mem_supp_iff (η : GeomRealization K) (y : Y) : y ∈ η.supp ↔ 0 < η.val y := by
  constructor
  · exact η.pos_of_mem y
  · intro h
    by_contra hn
    rw [η.zero_of_not_mem y hn] at h
    exact lt_irrefl _ h

theorem gr_supp_nonempty (η : GeomRealization K) : η.supp.Nonempty := by
  by_contra h
  rw [Finset.not_nonempty_iff_eq_empty] at h
  have := η.sum_eq_one
  rw [h, Finset.sum_empty] at this
  exact zero_ne_one this

theorem gr_ext {η1 η2 : GeomRealization K} (h : η1.val = η2.val) : η1 = η2 := by
  have hs : η1.supp = η2.supp := by
    ext y
    rw [gr_mem_supp_iff, gr_mem_supp_iff, h]
  have hb : η1.base = η2.base := by
    obtain ⟨y, hy⟩ := gr_supp_nonempty η1
    rw [← η1.supp_fiber y hy, η2.supp_fiber y (hs ▸ hy)]
  cases η1
  cases η2
  simp only at h hs hb
  subst h hs hb
  rfl

theorem cont_base : Continuous (fun η : GeomRealization K => η.base) :=
  continuous_iff_le_induced.2 inf_le_left

theorem cont_pw (U : LocalPatch K.p) : Continuous (fun η : GeomRealization K => patchWeight U η) :=
  continuous_iff_le_induced.2 (inf_le_right.trans (iInf_le _ U))

theorem cont_into {X : Type*} [TopologicalSpace X] (f : X → GeomRealization K)
    (h1 : Continuous (fun x => (f x).base))
    (h2 : ∀ U : LocalPatch K.p, Continuous (fun x => patchWeight U (f x))) : Continuous f :=
  continuous_inf_rng.2 ⟨continuous_induced_rng.2 (show Continuous (GeomRealization.base ∘ f) from h1),
    (continuous_iInf_rng (t₂ := fun U : LocalPatch K.p =>
      TopologicalSpace.induced (patchWeight U) (inferInstance : TopologicalSpace ℝ))).2 fun U => continuous_induced_rng.2 (show Continuous (patchWeight U ∘ f) from h2 U)⟩

/-! ### Groupoid action lemmas -/

theorem act_congr {g1 g2 : Mor} {y1 y2 : Y} (hg : g1 = g2) (hy : y1 = y2)
    (h1 : K.p y1 = G.src g1) (h2 : K.p y2 = G.src g2) : K.act g1 y1 h1 = K.act g2 y2 h2 := by
  subst hg
  subst hy
  rfl

theorem p_act_inv (g : Mor) (y : Y) (h : K.p y = G.rng g) :
    K.p (K.act (G.inv g) y (h.trans (G.src_inv g).symm)) = G.src g :=
  (K.p_act _ _ _).trans (G.rng_inv g)

theorem act_act_inv (g : Mor) (y : Y) (h : K.p y = G.rng g) :
    K.act g (K.act (G.inv g) y (h.trans (G.src_inv g).symm)) (p_act_inv g y h) = y :=
  (act_congr (G.inv_inv g).symm rfl _ _).trans
    (K.act_inv (G.inv g) y (h.trans (G.src_inv g).symm))

theorem gact_mem {g : Mor} {η η' : GeomRealization K} (hg : IsGAct K g η η') (y : Y)
    (hy : K.p y = G.src g) : y ∈ η.supp ↔ K.act g y hy ∈ η'.supp := by
  rw [gr_mem_supp_iff, gr_mem_supp_iff, hg.2.2 y hy]

theorem gact_fib {g : Mor} {η η' : GeomRealization K} (hg : IsGAct K g η η') {y : Y}
    (hy : y ∈ η.supp) : K.p y = G.src g := (η.supp_fiber y hy).trans hg.1

theorem gact_fib' {g : Mor} {η η' : GeomRealization K} (hg : IsGAct K g η η') {y : Y}
    (hy : y ∈ η'.supp) : K.p y = G.rng g := (η'.supp_fiber y hy).trans hg.2.1

theorem gact_inv_mem {g : Mor} {η η' : GeomRealization K} (hg : IsGAct K g η η') {y' : Y}
    (hy' : y' ∈ η'.supp) :
    K.act (G.inv g) y' ((gact_fib' hg hy').trans (G.src_inv g).symm) ∈ η.supp := by
  rw [gact_mem hg _ (p_act_inv g y' (gact_fib' hg hy')), act_act_inv g y' (gact_fib' hg hy')]
  exact hy'

theorem gact_sum {g : Mor} {η η' : GeomRealization K} (hg : IsGAct K g η η')
    (F : Y → ℝ → ℝ) (hF : ∀ y hy, F (K.act g y hy) = F y) :
    ∑ y ∈ η'.supp, F y (η'.val y) = ∑ y ∈ η.supp, F y (η.val y) := by
  symm
  refine Finset.sum_bij' (fun y hy => K.act g y (gact_fib hg hy))
    (fun y' hy' => K.act (G.inv g) y' ((gact_fib' hg hy').trans (G.src_inv g).symm))
    (fun y hy => (gact_mem hg y _).1 hy) (fun y' hy' => gact_inv_mem hg hy')
    (fun y hy => K.act_inv g y _) (fun y' hy' => act_act_inv g y' (gact_fib' hg hy'))
    (fun y hy => ?_)
  rw [hF, hg.2.2]

theorem gact_card {g : Mor} {η η' : GeomRealization K} (hg : IsGAct K g η η') :
    η'.supp.card = η.supp.card := by
  have := gact_sum hg (fun _ _ => (1 : ℝ)) (fun _ _ => rfl)
  simp only [Finset.sum_const, nsmul_eq_mul, mul_one] at this
  exact_mod_cast this

theorem gact_unique {g : Mor} {η η1 η2 : GeomRealization K} (h1 : IsGAct K g η η1)
    (h2 : IsGAct K g η η2) : η1 = η2 := by
  apply gr_ext
  funext y'
  by_cases hp : K.p y' = G.rng g
  · have := act_act_inv g y' hp
    rw [← this, h1.2.2, h2.2.2]
  · have n1 : y' ∉ η1.supp := fun h => hp (gact_fib' h1 h)
    have n2 : y' ∉ η2.supp := fun h => hp (gact_fib' h2 h)
    rw [η1.zero_of_not_mem y' n1, η2.zero_of_not_mem y' n2]

theorem gact_exists (g : Mor) (η : GeomRealization K) (hb : η.base = G.src g) :
    ∃ η', IsGAct K g η η' := by
  classical
  have hfib : ∀ y ∈ η.supp, K.p y = G.src g := fun y hy => (η.supp_fiber y hy).trans hb
  obtain ⟨σ', hσ'mem, hσ'fib, hσ'iff⟩ := K.simplex_act g η.supp η.supp_mem hfib
  let v : Y → ℝ := fun y' => if h : K.p y' = G.rng g then
    η.val (K.act (G.inv g) y' (h.trans (G.src_inv g).symm)) else 0
  have hv : ∀ y (hy : K.p y = G.src g), v (K.act g y hy) = η.val y := by
    intro y hy
    simp only [v, dif_pos (K.p_act g y hy)]
    exact congrArg η.val (K.act_inv g y hy)
  have hvnn : ∀ y, 0 ≤ v y := by
    intro y
    simp only [v]
    split_ifs
    · exact gr_val_nonneg _ _
    · exact le_rfl
  have hmem : ∀ y', y' ∈ σ' ↔ 0 < v y' := by
    intro y'
    constructor
    · intro h
      have hp := hσ'fib y' h
      have hxy := act_act_inv g y' hp
      have hxs : K.act (G.inv g) y' (hp.trans (G.src_inv g).symm) ∈ η.supp :=
        (hσ'iff _ (p_act_inv g y' hp)).2 (by rw [hxy]; exact h)
      rw [← hxy, hv _ (p_act_inv g y' hp)]
      exact η.pos_of_mem _ hxs
    · intro h
      by_cases hp : K.p y' = G.rng g
      · have hxy := act_act_inv g y' hp
        have hpos : 0 < η.val (K.act (G.inv g) y' (hp.trans (G.src_inv g).symm)) := by
          simpa [v, hp] using h
        have hxs := (gr_mem_supp_iff η _).2 hpos
        have := (hσ'iff _ (p_act_inv g y' hp)).1 hxs
        rw [hxy] at this
        exact this
      · simp [v, hp] at h
  have hsumaux : ∑ y ∈ η.supp, η.val y = ∑ y ∈ σ', v y := Finset.sum_bij' (fun y hy => K.act g y (hfib y hy))
      (fun y' hy' => K.act (G.inv g) y' ((hσ'fib y' hy').trans (G.src_inv g).symm))
      (fun y hy => (hσ'iff y _).1 hy)
      (fun y' hy' => by
        have hxy := act_act_inv g y' (hσ'fib y' hy')
        exact (hσ'iff _ (p_act_inv g y' (hσ'fib y' hy'))).2 (by rw [hxy]; exact hy'))
      (fun y hy => K.act_inv g y _) (fun y' hy' => act_act_inv g y' (hσ'fib y' hy'))
      (fun y hy => (hv y _).symm)
  have hzero : ∀ y, y ∉ σ' → v y = 0 := by
    intro y h
    by_contra hne
    exact h ((hmem y).2 (lt_of_le_of_ne (hvnn y) (Ne.symm hne)))
  have hsum : ∑ y ∈ σ', v y = 1 := by
    rw [← η.sum_eq_one]
    symm
    exact hsumaux
  exact ⟨⟨v, σ', G.rng g, hσ'mem, hσ'fib, fun y h => (hmem y).1 h, hzero, hsum⟩, hb, rfl, hv⟩


/-! ### Patches and the core neighbourhood lemma -/

variable (K) in
/-- A chosen local patch around each point. -/
noncomputable def pt (y : Y) : LocalPatch K.p := Classical.choose (K.local_patch y)

variable (K) in
theorem mem_pt (y : Y) : y ∈ (pt K y).carrier := Classical.choose_spec (K.local_patch y)

theorem clopen_patch (U : LocalPatch K.p) : IsClopen U.carrier :=
  ⟨U.isCompact_carrier.isClosed, U.isOpen_carrier⟩

theorem core (η0 : GeomRealization K) (D : Y → Set Y) (hD : ∀ y, IsClopen (D y))
    (hyD : ∀ y, y ∈ D y) :
    ∃ P : Y → LocalPatch K.p, ∃ N ∈ 𝓝 η0, ∀ η ∈ N,
      η0.supp.card ≤ η.supp.card ∧
      (η.supp.card ≤ η0.supp.card → ∃ e : Y → Y, Set.BijOn e η0.supp η.supp ∧
        ∀ y ∈ η0.supp, e y ∈ D y ∧ K.typeMap (e y) = K.typeMap y ∧
          η.val (e y) = patchWeight (P y) η) := by
  classical
  set S := η0.supp with hS
  let C : Y → Set Y := fun y =>
    D y ∩ (K.typeMap ⁻¹' {K.typeMap y} ∩ ⋂ z ∈ S.erase y, (pt K z).carrierᶜ)
  have hC : ∀ y, IsClopen (C y) := fun y =>
    (hD y).inter (((isClopen_discrete _).preimage K.continuous_typeMap).inter
      (isClopen_biInter_finset fun z _ => (clopen_patch (pt K z)).compl))
  let P : Y → LocalPatch K.p := fun y => (pt K y).interClopen K.continuous_p (C y) (hC y)
  have hPsub : ∀ y z, z ∈ (P y).carrier → z ∈ (pt K y).carrier ∧ z ∈ D y ∧
      K.typeMap z = K.typeMap y ∧ ∀ w ∈ S.erase y, z ∉ (pt K w).carrier := by
    intro y z hz
    obtain ⟨h1, h2, h3, h4⟩ := hz
    exact ⟨h1, h2, h3, fun w hw => Set.mem_iInter₂.1 h4 w hw⟩
  have hyP : ∀ y ∈ S, y ∈ (P y).carrier := by
    intro y hy
    refine ⟨mem_pt K y, hyD y, rfl, Set.mem_iInter₂.2 fun z hz => ?_⟩
    intro hyz
    have hzS := Finset.mem_of_mem_erase hz
    have hne := Finset.ne_of_mem_erase hz
    apply hne
    exact (pt K z).injOn (mem_pt K z) hyz
      ((η0.supp_fiber z hzS).trans (η0.supp_fiber y hy).symm)
  have hdisj : ∀ y ∈ S, ∀ y' ∈ S, ∀ z, z ∈ (P y).carrier → z ∈ (P y').carrier → y = y' := by
    intro y hy y' hy' z hz hz'
    by_contra hne
    exact (hPsub y' z hz').2.2.2 y (Finset.mem_erase.2 ⟨hne, hy⟩) (hPsub y z hz).1
  refine ⟨P, {η | ∀ y ∈ S, 0 < patchWeight (P y) η}, ?_, ?_⟩
  · apply IsOpen.mem_nhds
    · have : {η : GeomRealization K | ∀ y ∈ S, 0 < patchWeight (P y) η} =
          ⋂ y ∈ S, (fun η => patchWeight (P y) η) ⁻¹' Set.Ioi 0 := by
        ext η
        simp
      rw [this]
      exact isOpen_biInter_finset fun y _ => isOpen_Ioi.preimage (cont_pw (P y))
    · intro y hy
      show 0 < patchWeight (P y) η0
      unfold patchWeight
      refine lt_of_lt_of_le (η0.pos_of_mem y hy) ?_
      refine le_trans (le_of_eq ?_) (Finset.single_le_sum (f := fun z =>
        if z ∈ (P y).carrier then η0.val z else 0) (fun z _ => ?_) hy)
      · exact (if_pos (hyP y hy)).symm
      · split_ifs
        · exact gr_val_nonneg _ _
        · exact le_rfl
  · intro η hη
    have hex : ∀ y ∈ S, ∃ z ∈ η.supp, z ∈ (P y).carrier := by
      intro y hy
      by_contra hno
      push Not at hno
      have := hη y hy
      unfold patchWeight at this
      rw [Finset.sum_eq_zero (fun z hz => if_neg (hno z hz))] at this
      exact lt_irrefl _ this
    choose! e he using hex
    have hinj : Set.InjOn e S := by
      intro y hy y' hy' hyy
      exact hdisj y hy y' hy' (e y) (he y hy).2 (hyy ▸ (he y' hy').2)
    have hmaps : Set.MapsTo e S η.supp := fun y hy => (he y hy).1
    refine ⟨Finset.card_le_card_of_injOn e hmaps hinj, fun hle => ?_⟩
    have hsurj : Set.SurjOn e S η.supp := Finset.surjOn_of_injOn_of_card_le e hmaps hinj hle
    refine ⟨e, ⟨hmaps, hinj, hsurj⟩, fun y hy => ?_⟩
    obtain ⟨_, hz2, hz3, _⟩ := hPsub y (e y) (he y hy).2
    refine ⟨hz2, hz3, ?_⟩
    symm
    unfold patchWeight
    rw [Finset.sum_eq_single (e y)]
    · exact if_pos (he y hy).2
    · intro z hz hne
      apply if_neg
      intro hzP
      obtain ⟨y', hy', hzz⟩ := hsurj (Finset.mem_coe.2 hz)
      subst hzz
      exact hne (by rw [hdisj y hy y' hy' (e y') hzP (he y' hy').2])
    · intro hn
      exact absurd (he y hy).1 hn

theorem skel_closed (j : ℕ) : IsClosed (skeleton K j) := by
  rw [← isOpen_compl_iff, isOpen_iff_mem_nhds]
  intro η hη
  obtain ⟨P, N, hN, hP⟩ := core η (fun _ => Set.univ) (fun _ => isClopen_univ)
    (fun _ => Set.mem_univ _)
  filter_upwards [hN] with η' hη'
  simp only [Set.mem_compl_iff, skeleton, Set.mem_ofPred_eq, not_le] at hη ⊢
  exact lt_of_lt_of_le hη (hP η' hη').1

theorem mem_stratum_iff (j : ℕ) (η : GeomRealization K) :
    η ∈ stratum K j ↔ η.supp.card = j + 1 := by
  have hpos := Finset.card_pos.2 (gr_supp_nonempty η)
  cases j with
  | zero =>
    simp only [stratum, skeleton, Set.mem_ofPred_eq]
    omega
  | succ m =>
    simp only [stratum, skeleton, Set.mem_sdiff, Set.mem_ofPred_eq]
    omega

end Core

section Order

variable {T : Type u} [LinearOrder T]

/-- The `k`-th element of a sorted finset. -/
def emF {j : ℕ} (s : Finset T) (h : s.card = j + 1) (k : Fin (j + 1)) : T := s.orderEmbOfFin h k

/-- The rank of an element of a finset. -/
noncomputable def rkF {j : ℕ} (s : Finset T) (h : s.card = j + 1) (τ : T) : Fin (j + 1) :=
  if hτ : τ ∈ s then (s.orderIsoOfFin h).symm ⟨τ, hτ⟩ else 0

theorem emF_mem {j : ℕ} (s : Finset T) (h : s.card = j + 1) (k : Fin (j + 1)) :
    emF s h k ∈ s := s.orderEmbOfFin_mem h k

theorem emF_rkF {j : ℕ} (s : Finset T) (h : s.card = j + 1) (τ : T) (hτ : τ ∈ s) :
    emF s h (rkF s h τ) = τ := by
  unfold emF rkF
  rw [dif_pos hτ, ← Finset.coe_orderIsoOfFin_apply, OrderIso.apply_symm_apply]

theorem rkF_emF {j : ℕ} (s : Finset T) (h : s.card = j + 1) (k : Fin (j + 1)) :
    rkF s h (emF s h k) = k := by
  unfold rkF
  rw [dif_pos (emF_mem s h k)]
  have : (⟨emF s h k, emF_mem s h k⟩ : s) = s.orderIsoOfFin h k :=
    Subtype.ext (Finset.coe_orderIsoOfFin_apply s h k).symm
  rw [this, OrderIso.symm_apply_apply]

theorem emF_congr {j : ℕ} {s s' : Finset T} (hs : s = s') (h : s.card = j + 1)
    (h' : s'.card = j + 1) : emF s h = emF s' h' := by
  subst hs
  rfl

theorem rkF_congr {j : ℕ} {s s' : Finset T} (hs : s = s') (h : s.card = j + 1)
    (h' : s'.card = j + 1) : rkF s h = rkF s' h' := by
  subst hs
  rfl

theorem sum_emF {j : ℕ} (s : Finset T) (h : s.card = j + 1) (f : T → ℝ) :
    ∑ k : Fin (j + 1), f (emF s h k) = ∑ τ ∈ s, f τ :=
  Finset.sum_nbij' (emF s h) (rkF s h) (fun k _ => emF_mem s h k) (fun _ _ => Finset.mem_univ _)
    (fun k _ => rkF_emF s h k) (fun τ hτ => emF_rkF s h τ hτ) (fun _ _ => rfl)

theorem sum_rkF {j : ℕ} (s : Finset T) (h : s.card = j + 1) (f : Fin (j + 1) → ℝ) :
    ∑ τ ∈ s, f (rkF s h τ) = ∑ k : Fin (j + 1), f k := by
  rw [← sum_emF s h (fun τ => f (rkF s h τ))]
  exact Finset.sum_congr rfl fun k _ => by rw [rkF_emF]

end Order

section Strat

variable {Obj Mor Y T : Type u} [TopologicalSpace Obj] [T2Space Obj]
  [TopologicalSpace Mor] {G : TopGroupoid Obj Mor}
  [TopologicalSpace Y] [T2Space Y] [TopologicalSpace T] [DiscreteTopology T]
  {n : ℕ} {K : TypedGSimplicialComplex G Y T n} [LinearOrder T] [DecidableEq Y]

/-- The set of types of the support. -/
def typesOf (η : GeomRealization K) : Finset T := η.supp.image K.typeMap

/-- Weight of a type. -/
noncomputable def wF (η : GeomRealization K) (τ : T) : ℝ :=
  ∑ y ∈ η.supp, if K.typeMap y = τ then η.val y else 0

theorem wF_of_mem (η : GeomRealization K) {y : Y} (hy : y ∈ η.supp) :
    wF η (K.typeMap y) = η.val y := by
  unfold wF
  rw [Finset.sum_eq_single y]
  · exact if_pos rfl
  · intro z hz hne
    apply if_neg
    intro hzy
    exact hne (K.typeMap_inj _ η.supp_mem hz hy hzy)
  · intro hn
    exact absurd hy hn

theorem types_card_of (η : GeomRealization K) {j : ℕ} (hc : η.supp.card = j + 1) :
    (typesOf η).card = j + 1 :=
  (Finset.card_image_of_injOn (K.typeMap_inj _ η.supp_mem)).trans hc

theorem sum_wF (η : GeomRealization K) :
    ∑ τ ∈ typesOf η, wF η τ = 1 := by
  unfold wF
  rw [Finset.sum_comm, ← η.sum_eq_one]
  refine Finset.sum_congr rfl fun y hy => ?_
  rw [Finset.sum_ite_eq]
  exact if_pos (Finset.mem_image_of_mem _ hy)

theorem wF_pos (η : GeomRealization K) {τ : T} (hτ : τ ∈ typesOf η) : 0 < wF η τ := by
  obtain ⟨y, hy, rfl⟩ := Finset.mem_image.1 hτ
  rw [wF_of_mem η hy]
  exact η.pos_of_mem y hy

/-- First component of the chart. -/
noncomputable def phi1 (j : ℕ) (η : GeomRealization K) (h : (typesOf η).card = j + 1) :
    OpenSimplex j :=
  ⟨fun k => wF η (emF (typesOf η) h k), fun k => wF_pos η (emF_mem _ h k),
    by rw [sum_emF (typesOf η) h (wF η), sum_wF]⟩

/-- The barycenter of the support simplex. -/
noncomputable def bary (j : ℕ) (η : GeomRealization K) (hc : η.supp.card = j + 1) :
    GeomRealization K where
  val y := if y ∈ η.supp then ((j + 1 : ℕ) : ℝ)⁻¹ else 0
  supp := η.supp
  base := η.base
  supp_mem := η.supp_mem
  supp_fiber := η.supp_fiber
  pos_of_mem y hy := by
    rw [if_pos hy]
    positivity
  zero_of_not_mem y hy := if_neg hy
  sum_eq_one := by
    rw [Finset.sum_congr rfl (fun y hy => if_pos hy), Finset.sum_const, hc, nsmul_eq_mul]
    exact mul_inv_cancel₀ (Nat.cast_ne_zero.2 (Nat.succ_ne_zero j))

theorem bary_mem (j : ℕ) (η : GeomRealization K) (hc : η.supp.card = j + 1) :
    bary j η hc ∈ Barycenters K j :=
  ⟨hc, fun _ hy => if_pos hy⟩

/-- The inverse chart. -/
noncomputable def psiG (j : ℕ) (t : OpenSimplex j) (b : GeomRealization K)
    (hb : (typesOf b).card = j + 1) : GeomRealization K where
  val y := if y ∈ b.supp then t.1 (rkF (typesOf b) hb (K.typeMap y)) else 0
  supp := b.supp
  base := b.base
  supp_mem := b.supp_mem
  supp_fiber := b.supp_fiber
  pos_of_mem y hy := by
    rw [if_pos hy]
    exact t.2.1 _
  zero_of_not_mem y hy := if_neg hy
  sum_eq_one := by
    rw [Finset.sum_congr rfl (fun y hy => if_pos hy)]
    have := Finset.sum_image (s := b.supp) (g := K.typeMap)
      (f := fun τ => t.1 (rkF (typesOf b) hb τ)) (K.typeMap_inj _ b.supp_mem)
    rw [← this]
    exact (sum_rkF (typesOf b) hb t.1).trans t.2.2

theorem hcS {j : ℕ} (η : stratum K j) : η.1.supp.card = j + 1 :=
  (mem_stratum_iff j η.1).1 η.2

/-- The chart. -/
noncomputable def phiF (j : ℕ) (η : stratum K j) : OpenSimplex j × Barycenters K j :=
  (phi1 j η.1 (types_card_of η.1 (hcS η)), ⟨bary j η.1 (hcS η), bary_mem j η.1 (hcS η)⟩)

/-- The inverse chart. -/
noncomputable def psiF (j : ℕ) (x : OpenSimplex j × Barycenters K j) : stratum K j :=
  ⟨psiG j x.1 x.2.1 (types_card_of x.2.1 x.2.2.1), (mem_stratum_iff j _).2 x.2.2.1⟩

theorem psiF_phiF (j : ℕ) (η : stratum K j) : psiF j (phiF j η) = η := by
  apply Subtype.ext
  apply gr_ext
  funext y
  show (if y ∈ η.1.supp then wF η.1 (emF (typesOf η.1) (types_card_of η.1 (hcS η))
    (rkF (typesOf η.1) (types_card_of η.1 (hcS η)) (K.typeMap y))) else 0) = η.1.val y
  by_cases hy : y ∈ η.1.supp
  · rw [if_pos hy, emF_rkF (typesOf η.1) _ _ (Finset.mem_image_of_mem _ hy), wF_of_mem η.1 hy]
  · rw [if_neg hy, η.1.zero_of_not_mem y hy]

theorem phiF_psiF (j : ℕ) (x : OpenSimplex j × Barycenters K j) : phiF j (psiF j x) = x := by
  have hb := types_card_of x.2.1 x.2.2.1
  apply Prod.ext
  · apply Subtype.ext
    funext k
    show wF (psiG j x.1 x.2.1 hb) (emF (typesOf x.2.1) hb k) = x.1.1 k
    obtain ⟨y, hy, hτ⟩ := Finset.mem_image.1 (emF_mem (typesOf x.2.1) hb k)
    rw [← hτ]
    rw [wF_of_mem (psiG j x.1 x.2.1 hb) (show y ∈ (psiG j x.1 x.2.1 hb).supp from hy)]
    show (if y ∈ x.2.1.supp then x.1.1 (rkF (typesOf x.2.1) hb (K.typeMap y)) else 0) = _
    rw [if_pos hy, hτ, rkF_emF]
  · apply Subtype.ext
    apply gr_ext
    funext y
    show (if y ∈ x.2.1.supp then ((j + 1 : ℕ) : ℝ)⁻¹ else 0) = x.2.1.val y
    by_cases hy : y ∈ x.2.1.supp
    · rw [if_pos hy, x.2.2.2 y hy]
    · rw [if_neg hy, x.2.1.zero_of_not_mem y hy]

theorem types_eq_of_bij {η η0 : GeomRealization K} {e : Y → Y}
    (hb : Set.BijOn e η0.supp η.supp) (ht : ∀ y ∈ η0.supp, K.typeMap (e y) = K.typeMap y) :
    typesOf η = typesOf η0 := by
  ext τ
  simp only [typesOf, Finset.mem_image]
  constructor
  · rintro ⟨z, hz, rfl⟩
    obtain ⟨y, hy, rfl⟩ := hb.surjOn (Finset.mem_coe.2 hz)
    exact ⟨y, hy, (ht y hy).symm⟩
  · rintro ⟨y, hy, rfl⟩
    exact ⟨e y, hb.mapsTo hy, ht y hy⟩

theorem wF_eq_of_bij {η η0 : GeomRealization K} {e : Y → Y}
    (hb : Set.BijOn e η0.supp η.supp) (ht : ∀ y ∈ η0.supp, K.typeMap (e y) = K.typeMap y)
    (c : Y → ℝ) (hv : ∀ y ∈ η0.supp, η.val (e y) = c y) (τ : T) :
    wF η τ = ∑ y ∈ η0.supp, if K.typeMap y = τ then c y else 0 := by
  unfold wF
  symm
  apply Finset.sum_nbij e (fun y hy => hb.mapsTo hy) hb.injOn hb.surjOn
  intro y hy
  rw [ht y hy, hv y hy]

open Classical in
theorem pw_eq_of_bij (U : LocalPatch K.p) {η : GeomRealization K} {S0 : Finset Y} {e : Y → Y}
    (hb : Set.BijOn e S0 η.supp) (hU : ∀ y ∈ S0, e y ∈ U.carrier ↔ y ∈ U.carrier) :
    patchWeight U η = ∑ y ∈ S0, if y ∈ U.carrier then η.val (e y) else 0 := by
  unfold patchWeight
  symm
  apply Finset.sum_nbij e (fun y hy => hb.mapsTo hy) hb.injOn hb.surjOn
  intro y hy
  by_cases h : y ∈ U.carrier
  · rw [if_pos h, if_pos ((hU y hy).2 h)]
  · rw [if_neg h, if_neg (fun h' => h ((hU y hy).1 h'))]

theorem cont_phi1 (j : ℕ) :
    Continuous (fun η : stratum K j => phi1 j η.1 (types_card_of η.1 (hcS η))) := by
  apply continuous_induced_rng.2
  show Continuous fun η : stratum K j => fun k => wF η.1 (emF (typesOf η.1)
    (types_card_of η.1 (hcS η)) k)
  apply continuous_pi
  intro k
  rw [continuous_iff_continuousAt]
  intro η0
  obtain ⟨P, N, hN, hP⟩ := core η0.1 (fun _ => Set.univ) (fun _ => isClopen_univ)
    (fun _ => Set.mem_univ _)
  have hcont : Continuous (fun η : stratum K j => ∑ y ∈ η0.1.supp,
      if K.typeMap y = emF (typesOf η0.1) (types_card_of η0.1 (hcS η0)) k then
        patchWeight (P y) η.1 else 0) := by
    apply continuous_finsetSum
    intro y _
    split_ifs
    · exact (cont_pw (P y)).comp continuous_subtype_val
    · exact continuous_const
  refine hcont.continuousAt.congr ?_
  filter_upwards [continuous_subtype_val.continuousAt.preimage_mem_nhds hN] with η hη
  obtain ⟨e, hbij, he⟩ := (hP η.1 hη).2 (by rw [hcS η, hcS η0])
  have htyp : typesOf η.1 = typesOf η0.1 := types_eq_of_bij hbij (fun y hy => (he y hy).2.1)
  show _ = wF η.1 (emF (typesOf η.1) (types_card_of η.1 (hcS η)) k)
  rw [emF_congr htyp _ (types_card_of η0.1 (hcS η0))]
  exact (wF_eq_of_bij hbij (fun y hy => (he y hy).2.1) _ (fun y hy => (he y hy).2.2) _).symm

theorem clopen_ite (U : LocalPatch K.p) (y : Y) [Decidable (y ∈ U.carrier)] :
    IsClopen (if y ∈ U.carrier then U.carrier else U.carrierᶜ) := by
  split_ifs
  · exact clopen_patch U
  · exact (clopen_patch U).compl

theorem mem_ite_self (U : Set Y) (y : Y) [Decidable (y ∈ U)] :
    y ∈ (if y ∈ U then U else Uᶜ) := by
  split_ifs with h
  · exact h
  · exact h

theorem cont_bary (j : ℕ) :
    Continuous (fun η : stratum K j => bary j η.1 (hcS η)) := by
  classical
  apply cont_into
  · exact (cont_base.comp continuous_subtype_val : Continuous fun η : stratum K j => η.1.base)
  · intro U
    rw [continuous_iff_continuousAt]
    intro η0
    obtain ⟨P, N, hN, hP⟩ := core η0.1 (fun y => if y ∈ U.carrier then U.carrier else U.carrierᶜ)
      (fun y => clopen_ite U y) (fun y => mem_ite_self U.carrier y)
    have key : ∀ η : stratum K j, η.1 ∈ N → patchWeight U (bary j η.1 (hcS η)) =
        ∑ y ∈ η0.1.supp, if y ∈ U.carrier then ((j + 1 : ℕ) : ℝ)⁻¹ else 0 := by
      intro η hη
      obtain ⟨e, hbij, he⟩ := (hP η.1 hη).2 (by rw [hcS η, hcS η0])
      rw [pw_eq_of_bij U (η := bary j η.1 (hcS η)) hbij (fun y hy => mem_ite_iff (he y hy).1)]
      refine Finset.sum_congr rfl fun y hy => ?_
      by_cases h : y ∈ U.carrier
      · rw [if_pos h, if_pos h]
        exact if_pos (hbij.mapsTo hy)
      · rw [if_neg h, if_neg h]
    refine ContinuousAt.congr (f := fun _ => ∑ y ∈ η0.1.supp,
      if y ∈ U.carrier then ((j + 1 : ℕ) : ℝ)⁻¹ else 0) continuousAt_const ?_
    filter_upwards [continuous_subtype_val.continuousAt.preimage_mem_nhds hN] with η hη
    exact (key η hη).symm

theorem cont_psi (j : ℕ) :
    Continuous (fun x : OpenSimplex j × Barycenters K j =>
      psiG j x.1 x.2.1 (types_card_of x.2.1 x.2.2.1)) := by
  classical
  apply cont_into
  · exact (cont_base.comp (continuous_subtype_val.comp continuous_snd) :
      Continuous fun x : OpenSimplex j × Barycenters K j => x.2.1.base)
  · intro U
    rw [continuous_iff_continuousAt]
    intro x0
    have hb0 := types_card_of x0.2.1 x0.2.2.1
    obtain ⟨P, N, hN, hP⟩ := core x0.2.1
      (fun y => if y ∈ U.carrier then U.carrier else U.carrierᶜ)
      (fun y => clopen_ite U y) (fun y => mem_ite_self U.carrier y)
    have hcont : Continuous (fun x : OpenSimplex j × Barycenters K j =>
        ∑ y ∈ x0.2.1.supp, if y ∈ U.carrier then
          x.1.1 (rkF (typesOf x0.2.1) hb0 (K.typeMap y)) else 0) := by
      apply continuous_finsetSum
      intro y _
      split_ifs
      · exact (continuous_apply _).comp (continuous_subtype_val.comp continuous_fst)
      · exact continuous_const
    refine hcont.continuousAt.congr ?_
    filter_upwards [(continuous_subtype_val.comp continuous_snd).continuousAt.preimage_mem_nhds
      hN] with x hx
    have hcard : x.2.1.supp.card ≤ x0.2.1.supp.card := by rw [x.2.2.1, x0.2.2.1]
    obtain ⟨e, hbij, he⟩ := (hP x.2.1 hx).2 hcard
    have htyp : typesOf x.2.1 = typesOf x0.2.1 :=
      types_eq_of_bij hbij (fun y hy => (he y hy).2.1)
    symm
    rw [pw_eq_of_bij U (η := psiG j x.1 x.2.1 (types_card_of x.2.1 x.2.2.1)) hbij
      (fun y hy => mem_ite_iff (he y hy).1)]
    refine Finset.sum_congr rfl fun y hy => ?_
    by_cases h : y ∈ U.carrier
    · rw [if_pos h, if_pos h]
      have hm : e y ∈ x.2.1.supp := Finset.mem_coe.1 (hbij.mapsTo hy)
      dsimp only [psiG]
      rw [if_pos hm, (he y hy).2.1, rkF_congr htyp _ hb0]
    · rw [if_neg h, if_neg h]

theorem phiF_equiv1 (j : ℕ) {g : Mor} {η η' : stratum K j} (hg : IsGAct K g η.1 η'.1) :
    (phiF j η').1 = (phiF j η).1 := by
  apply Subtype.ext
  funext k
  show wF η'.1 (emF (typesOf η'.1) (types_card_of η'.1 (hcS η')) k) =
    wF η.1 (emF (typesOf η.1) (types_card_of η.1 (hcS η)) k)
  have ht : typesOf η'.1 = typesOf η.1 := by
    unfold typesOf
    ext τ
    simp only [Finset.mem_image]
    constructor
    · rintro ⟨y', hy', rfl⟩
      exact ⟨_, gact_inv_mem hg hy', (K.typeMap_inv g _ _).symm.trans
        (congrArg K.typeMap (act_act_inv g y' (gact_fib' hg hy')))⟩
    · rintro ⟨y, hy, rfl⟩
      exact ⟨_, (gact_mem hg y (gact_fib hg hy)).1 hy, K.typeMap_inv g y _⟩
  rw [emF_congr ht _ (types_card_of η.1 (hcS η))]
  unfold wF
  exact gact_sum hg (fun y v => if K.typeMap y = _ then v else 0)
    (fun y hy => by simp only [K.typeMap_inv])

theorem phiF_equiv2 (j : ℕ) {g : Mor} {η η' : stratum K j} (hg : IsGAct K g η.1 η'.1) :
    IsGAct K g (phiF j η).2.1 (phiF j η').2.1 := by
  refine ⟨hg.1, hg.2.1, fun y hy => ?_⟩
  show (if K.act g y hy ∈ η'.1.supp then ((j + 1 : ℕ) : ℝ)⁻¹ else 0) =
    (if y ∈ η.1.supp then ((j + 1 : ℕ) : ℝ)⁻¹ else 0)
  by_cases h : y ∈ η.1.supp
  · rw [if_pos h, if_pos ((gact_mem hg y hy).1 h)]
  · rw [if_neg h, if_neg (fun h' => h ((gact_mem hg y hy).2 h'))]

/-- The stratum chart as a homeomorphism. -/
noncomputable def phiH (j : ℕ) : (stratum K j) ≃ₜ (OpenSimplex j × Barycenters K j) where
  toFun := phiF j
  invFun := psiF j
  left_inv := psiF_phiF j
  right_inv := phiF_psiF j
  continuous_toFun := (cont_phi1 j).prodMk ((cont_bary j).subtype_mk _)
  continuous_invFun := (cont_psi j).subtype_mk _

end Strat

end OMA.S_mo_375449

theorem OMA.solution : type_of% @OMA.S_mo_375449.main := by
  intro Obj Mor Y T _ _ _ G _ _ _ _ n K
  classical
  let _ : LinearOrder T := IsWellOrder.linearOrder WellOrderingRel
  refine ⟨fun g η hb => ?_, fun j η hη => ?_, ?_, fun j => OMA.S_mo_375449.skel_closed j,
    fun j g η η' hg hη => ?_, fun j η hη => (OMA.S_mo_375449.mem_stratum_iff j η).1 hη,
    fun j _ => ⟨OMA.S_mo_375449.phiH j, fun g η η' hg =>
      ⟨OMA.S_mo_375449.phiF_equiv1 j hg, OMA.S_mo_375449.phiF_equiv2 j hg⟩⟩⟩
  · obtain ⟨η', h⟩ := OMA.S_mo_375449.gact_exists g η hb
    exact ⟨η', h, fun η'' h'' => OMA.S_mo_375449.gact_unique h'' h⟩
  · show η.supp.card ≤ j + 1 + 1
    exact le_trans hη (Nat.le_succ _)
  · ext η
    simp only [Set.mem_univ, iff_true]
    exact K.simplex_card_le _ η.supp_mem
  · show η'.supp.card ≤ j + 1
    rw [OMA.S_mo_375449.gact_card hg]
    exact hη
