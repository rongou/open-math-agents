import OMAStatements.S_mo_366685
import Mathlib

-- Problem: mo-366685
-- Upstream: https://mathoverflow.net/questions/366685
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



namespace OMA.Aux_mo_366685
open Set Matroid SimpleGraph OMA.S_mo_366685

lemma hyper_dual {α : Type*} (M : Matroid α) (H : Set α) :
    IsHyperplane M H ↔ H ⊆ M.E ∧ M✶.IsCircuit (M.E \ H) := by
  classical
  change IsHyperplane M H ↔ H ⊆ M.E ∧ M.IsCocircuit (M.E \ H)
  rw [isCocircuit_iff_minimal_compl_nonspanning, minimal_iff_forall_ssubset]
  constructor
  · rintro ⟨hF, hne, hmax⟩
    refine ⟨hF.subset_ground, ?_, ?_⟩
    · rwa [sdiff_sdiff_cancel_left hF.subset_ground, spanning_iff_closure_eq, hF.closure]
    intro T hT
    have hs : H ⊂ M.E \ T := by
      rw [ssubset_iff_subset_ne]
      refine ⟨?_, ?_⟩
      · intro x hx
        exact ⟨hF.subset_ground hx, fun ht => (hT.subset ht).2 hx⟩
      · intro heq
        apply hT.ne
        rw [heq, sdiff_sdiff_cancel_left (hT.subset.trans sdiff_subset)]
    have hcl : H ⊂ M.closure (M.E \ T) :=
      hs.trans_subset (M.subset_closure _ sdiff_subset)
    have hh := hmax _ (M.isFlat_closure _) hcl
    simp [spanning_iff_closure_eq sdiff_subset, hh]
  · rintro ⟨hH, hn, hmin⟩
    simp only [not_not] at hmin
    rw [sdiff_sdiff_cancel_left hH, spanning_iff_closure_eq] at hn
    have hf : M.closure H = H := by
      by_contra hne
      have hs : M.E \ M.closure H ⊂ M.E \ H := by
        rw [ssubset_iff_subset_ne]
        refine ⟨sdiff_subset_sdiff_right (M.subset_closure H hH), ?_⟩
        intro he
        apply hne
        have := congrArg (fun X : Set α => M.E \ X) he
        simpa [sdiff_sdiff_cancel_left (M.closure_subset_ground H),
          sdiff_sdiff_cancel_left hH] using this
      have hh := hmin hs
      rw [sdiff_sdiff_cancel_left (M.closure_subset_ground H),
        spanning_iff_closure_eq, closure_closure] at hh
      exact hn hh
    refine ⟨isFlat_iff_closure_eq.mpr hf, ?_, ?_⟩
    · intro he
      exact hn (by rw [hf, he])
    intro F hF hHF
    have hs : M.E \ F ⊂ M.E \ H := by
      rw [ssubset_iff_subset_ne]
      refine ⟨sdiff_subset_sdiff_right hHF.subset, ?_⟩
      intro he
      apply hHF.ne
      have := congrArg (fun X : Set α => M.E \ X) he.symm
      simpa [sdiff_sdiff_cancel_left hF.subset_ground, sdiff_sdiff_cancel_left hH] using this
    have hh := hmin hs
    rwa [sdiff_sdiff_cancel_left hF.subset_ground, spanning_iff_closure_eq, hF.closure] at hh

lemma spanning_hyper {α : Type*} (M : Matroid α) {X : Set α} (hX : X ⊆ M.E) :
    M.Spanning X ↔ ∀ H, IsHyperplane M H → ¬ X ⊆ H := by
  rw [spanning_iff_compl_coindep hX, coindep_iff_forall_subset_not_isCocircuit]
  refine ⟨?_, ?_⟩
  · rintro ⟨h, _⟩ H hH hXH
    exact h _ (sdiff_subset_sdiff_right hXH) ((hyper_dual M H).1 hH).2
  · intro h
    refine ⟨fun K hK hC => ?_, sdiff_subset⟩
    have hKE : K ⊆ M.E := hK.trans sdiff_subset
    have hH : IsHyperplane M (M.E \ K) :=
      (hyper_dual M _).2 ⟨sdiff_subset, by rwa [sdiff_sdiff_cancel_left hKE]⟩
    exact h _ hH (fun x hx => ⟨hX hx, fun hk => (hK hk).2 hx⟩)

def liftSet {α : Type*} (E : Set α) (X : Set E) : Set α := Subtype.val '' X

lemma lift_sub {α : Type*} {E : Set α} (X : Set E) : liftSet E X ⊆ E := by
  rintro _ ⟨x, _, rfl⟩
  exact x.property

lemma lift_le {α : Type*} {E : Set α} {X Y : Set E} :
    liftSet E X ⊆ liftSet E Y ↔ X ⊆ Y :=
  Set.image_subset_image_iff Subtype.val_injective

lemma lift_eq {α : Type*} {E : Set α} {X Y : Set E} :
    liftSet E X = liftSet E Y ↔ X = Y :=
  ⟨fun h => le_antisymm (lift_le.mp h.le) (lift_le.mp h.ge), congrArg _⟩

lemma lift_lt {α : Type*} {E : Set α} {X Y : Set E} :
    liftSet E X ⊂ liftSet E Y ↔ X ⊂ Y := by
  simp [ssubset_iff_subset_ne, lift_le, lift_eq]

lemma lift_full {α : Type*} (E : Set α) : liftSet E univ = E := by
  ext x
  simp [liftSet]

lemma lift_back {α : Type*} {E S : Set α} (h : S ⊆ E) :
    liftSet E (Subtype.val ⁻¹' S) = S := by
  ext x
  constructor
  · rintro ⟨y, hy, rfl⟩
    exact hy
  · intro hx
    exact ⟨⟨x, h hx⟩, hx, rfl⟩

lemma lift_mem {α : Type*} {E : Set α} (x : E) (X : Set E) :
    x.val ∈ liftSet E X ↔ x ∈ X := by
  simp [liftSet]


lemma img_le {α β : Type*} (e : α ≃ β) {X Y : Set α} :
    e '' X ⊆ e '' Y ↔ X ⊆ Y :=
  Set.image_subset_image_iff e.injective

lemma img_eq {α β : Type*} (e : α ≃ β) {X Y : Set α} :
    e '' X = e '' Y ↔ X = Y :=
  ⟨fun h => le_antisymm ((img_le e).mp h.le) ((img_le e).mp h.ge), congrArg _⟩

lemma img_lt {α β : Type*} (e : α ≃ β) {X Y : Set α} :
    e '' X ⊂ e '' Y ↔ X ⊂ Y := by
  simp [ssubset_iff_subset_ne]

lemma img_full {α β : Type*} (e : α ≃ β) :
    e '' (univ : Set α) = univ := by simp

lemma img_back {α β : Type*} (e : α ≃ β) (Y : Set β) :
    e '' (e.symm '' Y) = Y := by simp [image_image]

lemma all_img {α β : Type*} (e : α ≃ β) (P : Set β → Prop) :
    (∀ Y, P Y) ↔ ∀ X : Set α, P (e '' X) :=
  ⟨fun h _ => h _, fun h Y => by simpa only [img_back] using h (e.symm '' Y)⟩

lemma ex_img {α β : Type*} (e : α ≃ β) (P : Set β → Prop) :
    (∃ Y, P Y) ↔ ∃ X : Set α, P (e '' X) :=
  ⟨fun ⟨Y, hy⟩ => ⟨e.symm '' Y, by simpa only [img_back]⟩,
    fun ⟨X, hx⟩ => ⟨_, hx⟩⟩

def Agrees {α β : Type*} {E : Set α} {F : Set β} (e : E ≃ F)
    (P : Set α → Prop) (Q : Set β → Prop) : Prop :=
  ∀ X : Set E, P (liftSet E X) ↔ Q (liftSet F (e '' X))

lemma adj_lr {α : Type*} {E : Set α} {P : Set (Set α)}
    (x : E) (S : P) :
    (bipartiteIncidenceGraph E P).Adj (Sum.inl x) (Sum.inr S) ↔ x.val ∈ S.val := by
  simp [bipartiteIncidenceGraph]

lemma adj_rl {α : Type*} {E : Set α} {P : Set (Set α)}
    (x : E) (S : P) :
    (bipartiteIncidenceGraph E P).Adj (Sum.inr S) (Sum.inl x) ↔ x.val ∈ S.val := by
  simp [bipartiteIncidenceGraph]

noncomputable def blockEquiv {α β : Type*} {E : Set α} {F : Set β}
    {P : Set α → Prop} {Q : Set β → Prop}
    (e : E ≃ F) (h : Agrees e P Q)
    (hp : ∀ S, P S → S ⊆ E) (hq : ∀ T, Q T → T ⊆ F) :
    {S : Set α // P S} ≃ {T : Set β // Q T} where
  toFun S := ⟨liftSet F (e '' (Subtype.val ⁻¹' S.val)), (h _).1 (by
    rw [lift_back (hp _ S.property)]; exact S.property)⟩
  invFun T := ⟨liftSet E (e.symm '' (Subtype.val ⁻¹' T.val)), (h _).2 (by
    rw [img_back, lift_back (hq _ T.property)]; exact T.property)⟩
  left_inv S := by
    apply Subtype.ext
    change liftSet E (e.symm '' (Subtype.val ⁻¹' liftSet F (e '' (Subtype.val ⁻¹' S.val)))) = S.val
    have hl (X : Set F) : Subtype.val ⁻¹' liftSet F X = X := by ext x; exact lift_mem x X
    rw [hl, image_image]
    simp [lift_back (hp _ S.property)]
  right_inv T := by
    apply Subtype.ext
    change liftSet F (e '' (Subtype.val ⁻¹' liftSet E (e.symm '' (Subtype.val ⁻¹' T.val)))) = T.val
    have hl (X : Set E) : Subtype.val ⁻¹' liftSet E X = X := by ext x; exact lift_mem x X
    rw [hl, img_back, lift_back (hq _ T.property)]

lemma graph_iff {α β : Type*} {E : Set α} {F : Set β}
    (P : Set α → Prop) (Q : Set β → Prop)
    (hp : ∀ S, P S → S ⊆ E) (hq : ∀ T, Q T → T ⊆ F) :
    ColorPreservingBipartiteIso E {S | P S} F {T | Q T} ↔
      ∃ e : E ≃ F, Agrees e P Q := by
  classical
  constructor
  · rintro ⟨φ, hl, hr⟩
    choose f hf using hl
    choose g hg using hr
    have fi : Function.Injective f := by
      intro x y hxy
      have hh : φ (Sum.inl x) = φ (Sum.inl y) := by rw [hf, hf, hxy]
      exact Sum.inl.inj (φ.injective hh)
    have fs : Function.Surjective f := by
      intro y
      obtain ⟨a, ha⟩ := φ.surjective (Sum.inl y)
      cases a with
      | inl x => exact ⟨x, Sum.inl.inj ((hf x).symm.trans ha)⟩
      | inr S => rw [hg] at ha; cases ha
    have gs : Function.Surjective g := by
      intro y
      obtain ⟨a, ha⟩ := φ.surjective (Sum.inr y)
      cases a with
      | inl x => rw [hf] at ha; cases ha
      | inr S => exact ⟨S, Sum.inr.inj ((hg S).symm.trans ha)⟩
    let e : E ≃ F := Equiv.ofBijective f ⟨fi, fs⟩
    refine ⟨e, fun X => ?_⟩
    have hm (x : E) (S : {S | P S}) : x.val ∈ S.val ↔ (e x).val ∈ (g S).val := by
      change x.val ∈ S.val ↔ (f x).val ∈ (g S).val
      rw [← adj_lr, ← adj_lr, ← hf, ← hg]
      exact φ.map_rel_iff.symm
    have hset (S : {S | P S}) (X : Set E) (hS : S.val = liftSet E X) :
        (g S).val = liftSet F (e '' X) := by
      ext y
      constructor
      · intro hy
        have hyF : y ∈ F := hq _ (g S).property hy
        let x := e.symm ⟨y, hyF⟩
        have he : e x = ⟨y, hyF⟩ := e.apply_symm_apply _
        have hx : x.val ∈ S.val := (hm x S).2 (by rwa [he])
        rw [hS, lift_mem] at hx
        exact ⟨e x, ⟨x, hx, rfl⟩, congrArg Subtype.val he⟩
      · rintro ⟨_, ⟨x, hx, rfl⟩, rfl⟩
        apply (hm x S).1
        rw [hS, lift_mem]
        exact hx
    constructor
    · intro hX
      let S : {S | P S} := ⟨liftSet E X, hX⟩
      rw [← hset S X rfl]
      exact (g S).property
    · intro hX
      obtain ⟨S, hS⟩ := gs ⟨liftSet F (e '' X), hX⟩
      have hh : (g S).val = liftSet F (e '' (Subtype.val ⁻¹' S.val)) :=
        hset S _ (lift_back (hp _ S.property)).symm
      rw [hS] at hh
      have he := (img_eq e).1 (lift_eq.1 hh)
      rw [he, lift_back (hp _ S.property)]
      exact S.property
  · rintro ⟨e, h⟩
    let b := blockEquiv e h hp hq
    let φ : bipartiteIncidenceGraph E {S | P S} ≃g bipartiteIncidenceGraph F {T | Q T} :=
      { toEquiv := Equiv.sumCongr e b
        map_rel_iff' := by
          intro u v
          cases u with
          | inl x =>
            cases v with
            | inl y => simp [bipartiteIncidenceGraph]
            | inr S =>
              change (bipartiteIncidenceGraph F {T | Q T}).Adj (Sum.inl (e x)) (Sum.inr (b S)) ↔ _
              rw [adj_lr, adj_lr]
              change (e x).val ∈ liftSet F (e '' (Subtype.val ⁻¹' S.val)) ↔ _
              rw [lift_mem]
              simp
          | inr S =>
            cases v with
            | inl x =>
              change (bipartiteIncidenceGraph F {T | Q T}).Adj (Sum.inr (b S)) (Sum.inl (e x)) ↔ _
              rw [adj_rl, adj_rl]
              change (e x).val ∈ liftSet F (e '' (Subtype.val ⁻¹' S.val)) ↔ _
              rw [lift_mem]
              simp
            | inr T => simp [bipartiteIncidenceGraph] }
    exact ⟨φ, fun x => ⟨e x, rfl⟩, fun S => ⟨b S, rfl⟩⟩


lemma lifted_indep {α : Type*} (M : Matroid α) (X : Set M.E) :
    M.Indep (liftSet M.E X) ↔ ∃ B : Set M.E, M.IsBase (liftSet M.E B) ∧ X ⊆ B := by
  rw [indep_iff]
  constructor
  · rintro ⟨B, hB, hXB⟩
    refine ⟨Subtype.val ⁻¹' B, ?_, ?_⟩
    · rwa [lift_back hB.subset_ground]
    · apply lift_le.mp
      rwa [lift_back hB.subset_ground]
  · rintro ⟨B, hB, hXB⟩
    exact ⟨_, hB, lift_le.mpr hXB⟩

lemma lifted_indep_circuit {α : Type*} (M : Matroid α) (X : Set M.E) :
    M.Indep (liftSet M.E X) ↔ ∀ C : Set M.E, C ⊆ X → ¬ M.IsCircuit (liftSet M.E C) := by
  rw [indep_iff_forall_subset_not_isCircuit (lift_sub X)]
  constructor
  · intro h C hCX
    exact h _ (lift_le.mpr hCX)
  · intro h C hCX hC
    have hh := lift_back hC.subset_ground
    apply h (Subtype.val ⁻¹' C) (lift_le.mp (by rwa [hh]))
    rwa [hh]

lemma lifted_base {α : Type*} (M : Matroid α) (X : Set M.E) :
    M.IsBase (liftSet M.E X) ↔
      M.Indep (liftSet M.E X) ∧
        ∀ Y : Set M.E, M.Indep (liftSet M.E Y) → X ⊆ Y → X = Y := by
  rw [isBase_iff_maximal_indep, maximal_subset_iff]
  refine and_congr_right fun _ => ⟨?_, ?_⟩
  · intro h Y hy hXY
    exact lift_eq.mp (h hy (lift_le.mpr hXY))
  · intro h Y hy hXY
    have hh := lift_back hy.subset_ground
    have h' := h (Subtype.val ⁻¹' Y) (by rwa [hh]) (lift_le.mp (by rwa [hh]))
    rw [h', hh]

lemma lifted_circuit {α : Type*} (M : Matroid α) (X : Set M.E) :
    M.IsCircuit (liftSet M.E X) ↔
      ¬ M.Indep (liftSet M.E X) ∧
        ∀ Y : Set M.E, Y ⊂ X → M.Indep (liftSet M.E Y) := by
  rw [isCircuit_iff_forall_ssubset, ← not_indep_iff (lift_sub X)]
  refine and_congr_right fun _ => ⟨?_, ?_⟩
  · intro h Y hy
    exact h (lift_lt.mpr hy)
  · intro h Y hy
    have hh := lift_back (hy.subset.trans (lift_sub X))
    rw [← hh]
    apply h
    exact lift_lt.mp (by rwa [hh])

lemma lifted_basis {α : Type*} (M : Matroid α) (I X : Set M.E) :
    M.IsBasis (liftSet M.E I) (liftSet M.E X) ↔
      (M.Indep (liftSet M.E I) ∧ I ⊆ X) ∧
        ∀ J : Set M.E, (M.Indep (liftSet M.E J) ∧ J ⊆ X) → I ⊆ J → I = J := by
  rw [isBasis_iff_maximal (lift_sub X), maximal_subset_iff, lift_le]
  refine and_congr_right fun _ => ⟨?_, ?_⟩
  · intro h J hj hij
    exact lift_eq.mp (h ⟨hj.1, lift_le.mpr hj.2⟩ (lift_le.mpr hij))
  · intro h J hj hij
    have hh := lift_back hj.1.subset_ground
    have he := h (Subtype.val ⁻¹' J) ⟨by rw [hh]; exact hj.1, lift_le.mp (by rw [hh]; exact hj.2)⟩
      (lift_le.mp (by rwa [hh]))
    rw [he, hh]

lemma lifted_flat {α : Type*} (M : Matroid α) (X : Set M.E) :
    M.IsFlat (liftSet M.E X) ↔
      ∀ I Y : Set M.E, M.IsBasis (liftSet M.E I) (liftSet M.E X) →
        M.IsBasis (liftSet M.E I) (liftSet M.E Y) → Y ⊆ X := by
  constructor
  · intro h I Y hi hy
    exact lift_le.mp (h.1 hi hy)
  · intro h
    refine ⟨?_, lift_sub X⟩
    intro I Y hi hy
    have hi' := lift_back hi.indep.subset_ground
    have hy' := lift_back hy.subset_ground
    rw [← hy']
    apply lift_le.mpr
    exact h (Subtype.val ⁻¹' I) (Subtype.val ⁻¹' Y) (by rwa [hi']) (by rwa [hi', hy'])

lemma lifted_hyper {α : Type*} (M : Matroid α) (X : Set M.E) :
    IsHyperplane M (liftSet M.E X) ↔
      M.IsFlat (liftSet M.E X) ∧ X ≠ univ ∧
        ∀ Y : Set M.E, M.IsFlat (liftSet M.E Y) → X ⊂ Y → Y = univ := by
  unfold IsHyperplane
  have heq : liftSet M.E X ≠ M.E ↔ X ≠ univ := by
    constructor
    · intro h he
      exact h (by rw [he, lift_full])
    · intro h he
      apply h
      exact lift_eq.mp (he.trans (lift_full M.E).symm)
  rw [heq]
  refine and_congr_right fun _ => and_congr_right fun _ => ⟨?_, ?_⟩
  · intro h Y hy hXY
    exact lift_eq.mp ((h _ hy (lift_lt.mpr hXY)).trans (lift_full M.E).symm)
  · intro h Y hy hXY
    have hh := lift_back hy.subset_ground
    have he := h (Subtype.val ⁻¹' Y) (by rwa [hh]) (lift_lt.mp (by rwa [hh]))
    rw [← hh, he, lift_full]

lemma lifted_spanning {α : Type*} (M : Matroid α) (X : Set M.E) :
    M.Spanning (liftSet M.E X) ↔
      ∀ H : Set M.E, IsHyperplane M (liftSet M.E H) → ¬ X ⊆ H := by
  rw [spanning_hyper M (lift_sub X)]
  constructor
  · intro h H hh hXH
    exact h _ hh (lift_le.mpr hXH)
  · intro h H hh hXH
    have he := lift_back hh.1.subset_ground
    exact h (Subtype.val ⁻¹' H) (by rwa [he]) (lift_le.mp (by rwa [he]))

lemma lifted_base_span {α : Type*} (M : Matroid α) (X : Set M.E) :
    M.IsBase (liftSet M.E X) ↔
      M.Spanning (liftSet M.E X) ∧
        ∀ Y : Set M.E, M.Spanning (liftSet M.E Y) → Y ⊆ X → X = Y := by
  rw [isBase_iff_minimal_spanning, minimal_subset_iff]
  refine and_congr_right fun _ => ⟨?_, ?_⟩
  · intro h Y hy hYX
    exact lift_eq.mp (h hy (lift_le.mpr hYX))
  · intro h Y hy hYX
    have hh := lift_back hy.subset_ground
    have he := h (Subtype.val ⁻¹' Y) (by rwa [hh]) (lift_le.mp (by rwa [hh]))
    rw [he, hh]

section Transport
variable {α β : Type*} {M : Matroid α} {N : Matroid β} (e : M.E ≃ N.E)

lemma base_indep_agree (h : Agrees e M.IsBase N.IsBase) : Agrees e M.Indep N.Indep := by
  unfold Agrees at h
  intro X
  rw [lifted_indep, lifted_indep, ex_img e]
  simp only [img_le, h]

lemma circuit_indep_agree (h : Agrees e M.IsCircuit N.IsCircuit) : Agrees e M.Indep N.Indep := by
  unfold Agrees at h
  intro X
  rw [lifted_indep_circuit, lifted_indep_circuit, all_img e]
  simp only [img_le, h]

lemma indep_base_agree (h : Agrees e M.Indep N.Indep) : Agrees e M.IsBase N.IsBase := by
  unfold Agrees at h
  intro X
  rw [lifted_base, lifted_base]
  rw [all_img e (fun Y => N.Indep (liftSet N.E Y) → e '' X ⊆ Y → e '' X = Y)]
  simp only [img_le, img_eq, h]

lemma indep_circuit_agree (h : Agrees e M.Indep N.Indep) : Agrees e M.IsCircuit N.IsCircuit := by
  unfold Agrees at h
  intro X
  rw [lifted_circuit, lifted_circuit]
  rw [all_img e (fun Y => Y ⊂ e '' X → N.Indep (liftSet N.E Y))]
  simp only [img_lt, h]

lemma indep_basis_agree (h : Agrees e M.Indep N.Indep) (I X : Set M.E) :
    M.IsBasis (liftSet M.E I) (liftSet M.E X) ↔
      N.IsBasis (liftSet N.E (e '' I)) (liftSet N.E (e '' X)) := by
  unfold Agrees at h
  rw [lifted_basis, lifted_basis]
  rw [all_img e (fun J => (N.Indep (liftSet N.E J) ∧ J ⊆ e '' X) → e '' I ⊆ J → e '' I = J)]
  simp only [img_le, img_eq, h]

lemma indep_flat_agree (h : Agrees e M.Indep N.Indep) : Agrees e M.IsFlat N.IsFlat := by
  unfold Agrees at h
  intro X
  rw [lifted_flat, lifted_flat, all_img e]
  simp only [all_img e, img_le, indep_basis_agree e h]

lemma flat_hyper_agree (h : Agrees e M.IsFlat N.IsFlat) :
    Agrees e (IsHyperplane M) (IsHyperplane N) := by
  unfold Agrees at h
  intro X
  rw [lifted_hyper, lifted_hyper]
  rw [all_img e (fun Y => N.IsFlat (liftSet N.E Y) → e '' X ⊂ Y → Y = univ)]
  simp only [← img_full e, ne_eq, img_eq, img_lt, h]

lemma hyper_span_agree (h : Agrees e (IsHyperplane M) (IsHyperplane N)) :
    Agrees e M.Spanning N.Spanning := by
  unfold Agrees at h
  intro X
  rw [lifted_spanning, lifted_spanning, all_img e]
  simp only [img_le, h]

lemma span_base_agree (h : Agrees e M.Spanning N.Spanning) : Agrees e M.IsBase N.IsBase := by
  unfold Agrees at h
  intro X
  rw [lifted_base_span, lifted_base_span]
  rw [all_img e (fun Y => N.Spanning (liftSet N.E Y) → Y ⊆ e '' X → e '' X = Y)]
  simp only [img_le, img_eq, h]

end Transport

lemma encodings {α β : Type*} (M : Matroid α) (N : Matroid β) :
      (IsMatroidIso M N ↔
        ColorPreservingBipartiteIso M.E {H | IsHyperplane M H} N.E {H | IsHyperplane N H}) ∧
      (IsMatroidIso M N ↔
        ColorPreservingBipartiteIso M.E {B | M.IsBase B} N.E {B | N.IsBase B}) ∧
      (IsMatroidIso M N ↔
        ColorPreservingBipartiteIso M.E {C | M.IsCircuit C} N.E {C | N.IsCircuit C}) ∧
      (IsMatroidIso M N ↔
        ColorPreservingBipartiteIso M.E {F | M.IsFlat F} N.E {F | N.IsFlat F}) := by
  have hH := graph_iff (IsHyperplane M) (IsHyperplane N)
    (fun _ h => h.1.subset_ground) (fun _ h => h.1.subset_ground)
  have hB := graph_iff M.IsBase N.IsBase (fun _ h => h.subset_ground) (fun _ h => h.subset_ground)
  have hC := graph_iff M.IsCircuit N.IsCircuit (fun _ h => h.subset_ground) (fun _ h => h.subset_ground)
  have hF := graph_iff M.IsFlat N.IsFlat (fun _ h => h.subset_ground) (fun _ h => h.subset_ground)
  rw [hH, hB, hC, hF]
  change ((∃ e, Agrees e M.IsBase N.IsBase) ↔ _) ∧
    ((∃ e, Agrees e M.IsBase N.IsBase) ↔ _) ∧
    ((∃ e, Agrees e M.IsBase N.IsBase) ↔ _) ∧
    ((∃ e, Agrees e M.IsBase N.IsBase) ↔ _)
  refine ⟨⟨?_, ?_⟩, Iff.rfl, ⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
  · rintro ⟨e, h⟩
    exact ⟨e, flat_hyper_agree e (indep_flat_agree e (base_indep_agree e h))⟩
  · rintro ⟨e, h⟩
    exact ⟨e, span_base_agree e (hyper_span_agree e h)⟩
  · rintro ⟨e, h⟩
    exact ⟨e, indep_circuit_agree e (base_indep_agree e h)⟩
  · rintro ⟨e, h⟩
    exact ⟨e, indep_base_agree e (circuit_indep_agree e h)⟩
  · rintro ⟨e, h⟩
    exact ⟨e, indep_flat_agree e (base_indep_agree e h)⟩
  · rintro ⟨e, h⟩
    exact ⟨e, span_base_agree e (hyper_span_agree e (flat_hyper_agree e h))⟩


noncomputable def uniformFive (r : ℕ) (hr : r ≤ 5) : Matroid (Fin 5) :=
  Matroid.ofIsBaseOfFinite (E := univ) finite_univ (fun B => B.ncard = r)
    (by
      have h : r ≤ (univ : Set (Fin 5)).ncard := by simpa
      obtain ⟨B, _, hB⟩ := exists_subset_card_eq h
      exact ⟨B, hB⟩)
    (by
      intro B B' hB hB' a ha
      have hne : B' \ B ≠ ∅ := by
        intro hem
        have hsub : B' ⊆ B := sdiff_eq_empty.mp hem
        have hss : B' ⊂ B := ssubset_iff_subset_ne.mpr ⟨hsub, by
          intro he
          exact ha.2 (he.symm ▸ ha.1)⟩
        have := ncard_lt_ncard hss
        omega
      obtain ⟨b, hb⟩ := nonempty_iff_ne_empty.mpr hne
      refine ⟨b, hb, ?_⟩
      change (insert b (B \ {a})).ncard = r
      rw [ncard_insert_of_notMem (fun h => hb.2 h.1)]
      have := ncard_sdiff_singleton_add_one ha.1
      omega)
    (fun _ _ => subset_univ _)

lemma uf_ground (r : ℕ) (hr : r ≤ 5) : (uniformFive r hr).E = univ := rfl

lemma uf_base (r : ℕ) (hr : r ≤ 5) (B : Set (Fin 5)) :
    (uniformFive r hr).IsBase B ↔ B.ncard = r := Iff.rfl

lemma base_card_indep (M : Matroid (Fin 5)) (r : ℕ) (hr : r ≤ 5)
    (hB : ∀ B, M.IsBase B ↔ B.ncard = r) (X : Set (Fin 5)) :
    M.Indep X ↔ X.ncard ≤ r := by
  rw [indep_iff]
  constructor
  · rintro ⟨B, hb, hXB⟩
    have := ncard_le_ncard hXB
    rw [(hB _).1 hb] at this
    exact this
  · intro h
    have hr' : r ≤ (univ : Set (Fin 5)).ncard := by simpa
    obtain ⟨B, hXB, _, hb⟩ := exists_subsuperset_card_eq (subset_univ X) h hr'
    exact ⟨B, (hB _).2 hb, hXB⟩

lemma base_card_circuit (M : Matroid (Fin 5)) (r : ℕ) (hr : r ≤ 5)
    (hE : M.E = univ) (hB : ∀ B, M.IsBase B ↔ B.ncard = r) (X : Set (Fin 5)) :
    M.IsCircuit X ↔ X.ncard = r + 1 := by
  rw [isCircuit_iff_forall_ssubset, ← not_indep_iff (by rw [hE]; exact subset_univ X)]
  simp only [base_card_indep M r hr hB]
  constructor
  · rintro ⟨hn, hmin⟩
    have hXne : X.Nonempty := by
      by_contra h
      rw [not_nonempty_iff_eq_empty.mp h, ncard_empty] at hn
      omega
    obtain ⟨x, hx⟩ := hXne
    have h := hmin (sdiff_singleton_ssubset.mpr hx)
    have := ncard_sdiff_singleton_add_one hx
    omega
  · intro h
    refine ⟨by omega, fun Y hy => ?_⟩
    have := ncard_lt_ncard hy
    omega

lemma count_of_card (r : ℕ) : {B : Set (Fin 5) | B.ncard = r}.ncard = Nat.choose 5 r := by
  simpa using (ncard_powerset_ncard (s := (univ : Set (Fin 5))) finite_univ r)

lemma examples : ∃ M₁ M₂ : Matroid (Fin 5),
      M₁.E = Set.univ ∧ M₂.E = Set.univ ∧ M₂ = M₁✶ ∧
      {H | IsHyperplane M₁ H}.ncard < {B | M₁.IsBase B}.ncard ∧
      {H | IsHyperplane M₁ H}.ncard < {C | M₁.IsCircuit C}.ncard ∧
      {C | M₂.IsCircuit C}.ncard < {B | M₂.IsBase B}.ncard ∧
      {C | M₂.IsCircuit C}.ncard < {H | IsHyperplane M₂ H}.ncard := by
  classical
  let M := uniformFive 2 (by decide)
  have hE : M.E = univ := rfl
  have hdE : M✶.E = univ := hE
  have hB : ∀ B, M.IsBase B ↔ B.ncard = 2 := uf_base 2 _
  have hdB (B : Set (Fin 5)) : M✶.IsBase B ↔ B.ncard = 3 := by
    rw [dual_isBase_iff (by rw [hE]; exact subset_univ B), hB, hE, ← compl_eq_univ_sdiff, ncard_compl]
    have hle := ncard_le_card B
    rw [Nat.card_fin] at hle ⊢
    omega
  have hC := base_card_circuit M 2 (by decide) hE hB
  have hdC := base_card_circuit M✶ 3 (by decide) hdE hdB
  have hH (H : Set (Fin 5)) : IsHyperplane M H ↔ H.ncard = 1 := by
    rw [hyper_dual, hdC, hE, ← compl_eq_univ_sdiff, and_iff_right (subset_univ H), ncard_compl]
    have hle := ncard_le_card H
    rw [Nat.card_fin] at hle ⊢
    omega
  have hdH (H : Set (Fin 5)) : IsHyperplane M✶ H ↔ H.ncard = 2 := by
    rw [hyper_dual, dual_dual, hC, hdE, ← compl_eq_univ_sdiff, and_iff_right (subset_univ H), ncard_compl]
    have hle := ncard_le_card H
    rw [Nat.card_fin] at hle ⊢
    omega
  refine ⟨M, M✶, hE, hdE, rfl, ?_⟩
  have heB : {B | M.IsBase B} = {B : Set (Fin 5) | B.ncard = 2} := Set.ext hB
  have hedB : {B | M✶.IsBase B} = {B : Set (Fin 5) | B.ncard = 3} := Set.ext hdB
  have heC : {C | M.IsCircuit C} = {C : Set (Fin 5) | C.ncard = 3} := Set.ext hC
  have hedC : {C | M✶.IsCircuit C} = {C : Set (Fin 5) | C.ncard = 4} := Set.ext hdC
  have heH : {H | IsHyperplane M H} = {H : Set (Fin 5) | H.ncard = 1} := Set.ext hH
  have hedH : {H | IsHyperplane M✶ H} = {H : Set (Fin 5) | H.ncard = 2} := Set.ext hdH
  rw [heB, hedB, heC, hedC, heH, hedH]
  simp only [count_of_card]
  decide

end OMA.Aux_mo_366685

theorem OMA.solution : type_of% @OMA.S_mo_366685.main := by
  exact ⟨fun M H => OMA.Aux_mo_366685.hyper_dual M H,
    fun M N _ _ => OMA.Aux_mo_366685.encodings M N, OMA.Aux_mo_366685.examples⟩
