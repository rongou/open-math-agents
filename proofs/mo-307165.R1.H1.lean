import OMAReductions.R_mo_307165_R1
import Mathlib

open Set
open scoped BigOperators

namespace Poly307165H1

open OMA.S_mo_307165

noncomputable section

variable {E D : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup D] [InnerProductSpace ℝ D]

private def Preserves (S : Set E) (g : E ≃ₗᵢ[ℝ] E) : Prop :=
  g '' S = S

private theorem preserves_trans {S : Set E} {g k : E ≃ₗᵢ[ℝ] E}
    (hg : Preserves S g) (hk : Preserves S k) : Preserves S (g.trans k) := by
  change (fun x => k (g x)) '' S = S
  calc
    _ = k '' (g '' S) := (image_image k g S).symm
    _ = S := by rw [show g '' S = S from hg, show k '' S = S from hk]

private theorem preserves_symm {S : Set E} {g : E ≃ₗᵢ[ℝ] E}
    (hg : Preserves S g) : Preserves S g.symm := by
  change g.symm '' S = S
  calc
    g.symm '' S = g.symm '' (g '' S) := congrArg (g.symm '' ·) hg.symm
    _ = S := by rw [image_image]; simp

private structure MaxPair (S : Set E) (x y : E) : Prop where
  ne : x ≠ y
  left_mem : x ∈ S
  right_mem : y ∈ S
  max : ∃ (l : E →ₗ[ℝ] ℝ) (c : ℝ),
    (∀ z ∈ S, l z ≤ c) ∧ l x = c ∧ l y = c ∧
    (∀ z ∈ S, l z = c → z = x ∨ z = y)

private theorem MaxPair.pull {S : Set E} {T : Set D} {x y : E}
    (e : E →ₗ[ℝ] D) (he : Function.Injective e) (hm : MapsTo e S T)
    (hx : x ∈ S) (hy : y ∈ S) (h : MaxPair T (e x) (e y)) :
    MaxPair S x y := by
  refine ⟨fun hxy => h.ne (congrArg e hxy), hx, hy, ?_⟩
  obtain ⟨l, c, hb, h₁, h₂, huniq⟩ := h.max
  exact ⟨l.comp e, c, fun z hz => hb _ (hm hz), h₁, h₂,
    fun z hz hzc => (huniq _ (hm hz) hzc).imp (fun h => he h) (fun h => he h)⟩

private theorem vertices_eq_of_norm {d : ℕ} (V : Finset (EuclideanSpace ℝ (Fin d)))
    (r : ℝ) (hr : ∀ x ∈ V, ‖x‖ = r) : vertices V = (V : Set _) := by
  refine Subset.antisymm extremePoints_convexHull_subset ?_
  intro x hx
  have hball : polytope V ⊆ Metric.closedBall 0 r :=
    convexHull_min (fun z hz => by simp [hr z hz]) (convex_closedBall _ _)
  have hxball : x ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) r := by
    simp [hr x hx]
  by_cases h : r = 0
  · change x ∈ (polytope V).extremePoints ℝ
    rw [mem_extremePoints_iff_left]
    refine ⟨subset_convexHull ℝ _ hx, fun u hu _ _ _ => ?_⟩
    have hu' := hball hu
    rw [h, Metric.closedBall_zero, Set.mem_singleton_iff] at hu'
    have hx' := hxball
    rw [h, Metric.closedBall_zero, Set.mem_singleton_iff] at hx'
    exact hu'.trans hx'.symm
  have hxint : x ∉ interior (Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) r) := by
    rw [interior_closedBall _ h]
    simp [hr x hx]
  have hex : x ∈ (Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) r).extremePoints ℝ :=
    (strictConvex_closedBall ℝ (0 : EuclideanSpace ℝ (Fin d)) r).sdiff_interior_subset_extremePoints
      ⟨hxball, hxint⟩
  change x ∈ (polytope V).extremePoints ℝ
  rw [mem_extremePoints_iff_left] at hex ⊢
  exact ⟨subset_convexHull ℝ _ hx, fun u hu v hv hs =>
    hex.2 u (hball hu) v (hball hv) hs⟩

private theorem edge_max {d : ℕ} {V : Finset (EuclideanSpace ℝ (Fin d))}
    {x y : EuclideanSpace ℝ (Fin d)} (hv : vertices V = (V : Set _))
    (h : IsEdge V x y) : MaxPair (V : Set _) x y := by
  obtain ⟨hne, hx, hy, l, c, hb, he⟩ := h
  have left : x ∈ {z ∈ polytope V | l z = c} := by
    rw [he]
    exact left_mem_segment ℝ x y
  have right : y ∈ {z ∈ polytope V | l z = c} := by
    rw [he]
    exact right_mem_segment ℝ x y
  refine ⟨hne, hv ▸ hx, hv ▸ hy, l, c, ?_, left.2, right.2, ?_⟩
  · exact fun z hz => hb z (subset_convexHull ℝ _ hz)
  · intro z hz hzc
    have hs : z ∈ segment ℝ x y :=
      he ▸ (show z ∈ {w ∈ polytope V | l w = c} from
        ⟨subset_convexHull ℝ _ hz, hzc⟩)
    have hz' : z ∈ vertices V := hv.symm ▸ hz
    exact (mem_extremePoints_iff_forall_segment.mp hz').2 x left.1 y right.1 hs |>.imp Eq.symm Eq.symm

private theorem affine_top_of_direction {S : Set E} (hne : S.Nonempty)
    (h : (affineSpan ℝ S).direction = ⊤) : affineSpan ℝ S = ⊤ := by
  obtain ⟨p, hp⟩ := hne
  refine top_unique fun x _ => ?_
  have hp' := (subset_affineSpan ℝ S) hp
  have hx : x -ᵥ p ∈ (affineSpan ℝ S).direction := by rw [h]; trivial
  simpa using AffineSubspace.vadd_mem_of_mem_direction hx hp'

private theorem difference_mem {S : Set E} {x y : E} (hx : x ∈ S) (hy : y ∈ S) :
    x - y ∈ (affineSpan ℝ S).direction :=
  AffineSubspace.vsub_mem_direction (subset_affineSpan ℝ S hx) (subset_affineSpan ℝ S hy)

private def realize {d : ℕ} {A : Type*} [Fintype A]
    (e : E ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin d)) (f : A → E)
    (hf : Function.Injective f) : Finset (EuclideanSpace ℝ (Fin d)) :=
  Finset.univ.map (⟨e ∘ f, e.injective.comp hf⟩ : A ↪ _)

private theorem realize_spec {d : ℕ} {A : Type*} [Fintype A]
    (e : E ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin d)) (f : A → E) (hf : Function.Injective f)
    (hr : ∃ r : ℝ, ∀ a, ‖f a‖ = r)
    (hs : affineSpan ℝ (range f) = ⊤)
    (ht : ∀ x ∈ range f, ∀ y ∈ range f, ∃ g, Preserves (range f) g ∧ g x = y)
    (he : ∀ x y u v, MaxPair (range f) x y → MaxPair (range f) u v →
      ∃ g, Preserves (range f) g ∧ g x = u ∧ g y = v) :
    let V := realize e f hf
    vertices V = range (e ∘ f) ∧
      IsFullDim V ∧ IsVertexTransitive V ∧ IsEdgeTransitive V ∧
      (vertices V).ncard = Fintype.card A := by
  classical
  let V := realize e f hf
  have hV : (V : Set _) = range (e ∘ f) := by simp [V, realize, Function.comp_def]
  have hV' : (V : Set _) = e '' range f := hV.trans (range_comp e f)
  obtain ⟨r, hr⟩ := hr
  have hv : vertices V = (V : Set _) := by
    apply vertices_eq_of_norm V r
    intro x hx
    change x ∈ (V : Set _) at hx
    rw [hV] at hx
    obtain ⟨a, rfl⟩ := hx
    simpa using hr a
  have pull_mem (x) (hx : x ∈ vertices V) : e.symm x ∈ range f := by
    rw [hv, hV'] at hx
    obtain ⟨z, hz, rfl⟩ := hx
    simpa using hz
  have lift_g (g : E ≃ₗᵢ[ℝ] E) (hg : Preserves (range f) g) :
      ((e.symm.trans g).trans e).toIsometryEquiv '' polytope V = polytope V := by
    let k := (e.symm.trans g).trans e
    change k '' convexHull ℝ (V : Set _) = convexHull ℝ (V : Set _)
    rw [show k '' convexHull ℝ (V : Set _) = convexHull ℝ (k '' (V : Set _))
      from k.toLinearEquiv.toLinearMap.image_convexHull _]
    congr 1
    rw [hV', image_image]
    have eq : (k ∘ e) = e ∘ g := by funext x; simp [k]
    change (k ∘ e) '' range f = e '' range f
    rw [eq]
    have him : (e ∘ g) '' range f = e '' (g '' range f) := (image_image e g _).symm
    rw [him, show g '' range f = range f from hg]
  refine ⟨hv.trans hV, ?_, ?_, ?_, ?_⟩
  · unfold IsFullDim
    rw [hV']
    rw [← show AffineSubspace.map e.toLinearEquiv.toLinearMap.toAffineMap
        (affineSpan ℝ (range f)) = affineSpan ℝ (e '' range f)
        from AffineSubspace.map_span _ _]
    rw [hs]
    ext x
    exact ⟨fun _ => trivial, fun _ => ⟨e.symm x, trivial, e.apply_symm_apply x⟩⟩
  · intro x hx y hy
    obtain ⟨g, hg, hxy⟩ := ht _ (pull_mem x hx) _ (pull_mem y hy)
    refine ⟨_, lift_g g hg, ?_⟩
    change e (g (e.symm x)) = y
    simp [hxy]
  · intro x y u v hxy huv
    have pull (a b) (h : IsEdge V a b) : MaxPair (range f) (e.symm a) (e.symm b) := by
      apply MaxPair.pull (T := (V : Set _)) e.toLinearEquiv.toLinearMap e.injective
        (fun z hz => by rw [hV']; exact mem_image_of_mem e hz)
        (pull_mem a h.2.1) (pull_mem b h.2.2.1)
      simpa using edge_max hv h
    obtain ⟨g, hg, hxu, hyv⟩ := he _ _ _ _ (pull x y hxy) (pull u v huv)
    refine ⟨_, lift_g g hg, ?_⟩
    change ({e (g (e.symm x)), e (g (e.symm y))} : Set _) = {u, v}
    simp [hxu, hyv]
  · rw [hv, hV, ncard_range_of_injective (e.injective.comp hf), Nat.card_eq_fintype_card]


section Hypersimplex

private abbrev EE (n : ℕ) := EuclideanSpace ℝ (Fin n)

private def sumCoord (n : ℕ) : EE n →ₗ[ℝ] ℝ :=
  ∑ i, PiLp.projₗ 2 (fun _ : Fin n => ℝ) i

@[simp] private theorem sumCoord_apply {n : ℕ} (x : EE n) :
    sumCoord n x = ∑ i, x i := by simp [sumCoord]

private abbrev HS (n : ℕ) := (sumCoord n).ker

private abbrev HSIndex (n k : ℕ) :=
  ↥((Finset.univ : Finset (Fin n)).powersetCard k)

private theorem idx_card {n k : ℕ} (s : HSIndex n k) : s.val.card = k :=
  (Finset.mem_powersetCard.mp s.property).2

private def hsIndex {n k : ℕ} (s : Finset (Fin n)) (h : s.card = k) : HSIndex n k :=
  ⟨s, Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, h⟩⟩

private def hsPoint {n k : ℕ} (s : HSIndex n k) : HS n := by
  refine ⟨WithLp.toLp 2 (fun i => (if i ∈ s.val then 1 else 0) - (k : ℝ) / n), ?_⟩
  rw [LinearMap.mem_ker, sumCoord_apply]
  change (∑ i : Fin n, ((if i ∈ s.val then (1 : ℝ) else 0) - (k : ℝ) / n)) = 0
  rw [Finset.sum_sub_distrib, Finset.sum_ite_mem]
  simp [idx_card]
  by_cases hn : n = 0
  · subst n
    have h := (Finset.card_le_univ s.val).trans (by simp : Fintype.card (Fin 0) ≤ 0)
    rw [idx_card] at h
    have hk : k = 0 := by omega
    simp [hk]
  · field_simp <;> ring

@[simp] private theorem hsPoint_apply {n k : ℕ} (s : HSIndex n k) (i : Fin n) :
    (hsPoint s).val i = (if i ∈ s.val then 1 else 0) - (k : ℝ) / n := rfl

private theorem hsPoint_injective {n k : ℕ} : Function.Injective (hsPoint : HSIndex n k → HS n) := by
  intro s t h
  apply Subtype.ext
  ext i
  have he := congrArg (fun z : HS n => z.val i) h
  simp only [hsPoint_apply] at he
  by_cases p : i ∈ s.val <;> by_cases q : i ∈ t.val <;> simp_all <;> linarith

private def hsPermAmbient {n : ℕ} (e : Equiv.Perm (Fin n)) : EE n ≃ₗᵢ[ℝ] EE n :=
  LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ e

@[simp] private theorem hsPermAmbient_apply {n : ℕ} (e : Equiv.Perm (Fin n)) (x : EE n) (i : Fin n) :
    hsPermAmbient e x i = x (e.symm i) := rfl

private theorem hsSum_perm {n : ℕ} (e : Equiv.Perm (Fin n)) (x : EE n) :
    sumCoord n (hsPermAmbient e x) = sumCoord n x := by
  simp only [sumCoord_apply, hsPermAmbient_apply]
  exact Fintype.sum_equiv e.symm _ _ fun _ => rfl

private def hsPerm {n : ℕ} (e : Equiv.Perm (Fin n)) : HS n ≃ₗᵢ[ℝ] HS n where
  toLinearEquiv :=
    { toFun := fun x => ⟨hsPermAmbient e x.val, by
        rw [LinearMap.mem_ker, hsSum_perm]
        exact x.property⟩
      invFun := fun x => ⟨hsPermAmbient e.symm x.val, by
        rw [LinearMap.mem_ker, hsSum_perm]
        exact x.property⟩
      left_inv := fun x => Subtype.ext (PiLp.ext (fun i => by simp))
      right_inv := fun x => Subtype.ext (PiLp.ext (fun i => by simp))
      map_add' := fun x y => Subtype.ext (map_add (hsPermAmbient e) _ _)
      map_smul' := fun c x => Subtype.ext (map_smul (hsPermAmbient e) _ _) }
  norm_map' := fun x => (hsPermAmbient e).norm_map x.val

@[simp] private theorem hsPerm_apply {n : ℕ} (e : Equiv.Perm (Fin n)) (x : HS n) (i : Fin n) :
    (hsPerm e x).val i = x.val (e.symm i) := rfl

private def hsIndexPerm {n k : ℕ} (e : Equiv.Perm (Fin n)) (s : HSIndex n k) : HSIndex n k :=
  hsIndex (s.val.map e.toEmbedding) (by rw [Finset.card_map, idx_card])

private theorem hsPerm_point {n k : ℕ} (e : Equiv.Perm (Fin n)) (s : HSIndex n k) :
    hsPerm e (hsPoint s) = hsPoint (hsIndexPerm e s) := by
  apply Subtype.ext
  apply PiLp.ext
  intro i
  simp [hsIndexPerm, hsIndex, Finset.mem_map, e.symm_apply_eq]

private theorem hsPreserves {n k : ℕ} (e : Equiv.Perm (Fin n)) :
    Preserves (range (hsPoint : HSIndex n k → HS n)) (hsPerm e) := by
  apply Subset.antisymm
  · rintro _ ⟨_, ⟨s, rfl⟩, rfl⟩
    exact ⟨hsIndexPerm e s, (hsPerm_point e s).symm⟩
  · rintro _ ⟨s, rfl⟩
    refine ⟨hsPoint (hsIndexPerm e.symm s), mem_range_self _, ?_⟩
    rw [hsPerm_point]
    congr 1
    apply Subtype.ext
    exact by simp [hsIndexPerm, hsIndex, Finset.map_map]

private def membershipPair {n : ℕ} (s t : Finset (Fin n)) (i : Fin n) : Bool × Bool :=
  (decide (i ∈ s), decide (i ∈ t))

private theorem perm_of_fibers {A B : Type*} [Fintype A] [DecidableEq B]
    (f g : A → B) (h : ∀ b, Fintype.card {a // f a = b} = Fintype.card {a // g a = b}) :
    ∃ e : Equiv.Perm A, ∀ a, f a = g (e a) := by
  classical
  let q (b : B) := Fintype.equivOfCardEq (h b)
  let e := (Equiv.sigmaFiberEquiv f).symm.trans
    ((Equiv.sigmaCongrRight q).trans (Equiv.sigmaFiberEquiv g))
  refine ⟨e, fun a => ?_⟩
  exact (q (f a) ⟨a, rfl⟩).property.symm

private theorem matching_perm {n : ℕ} (s t u v : Finset (Fin n))
    (hsu : s.card = u.card) (htv : t.card = v.card)
    (hiv : (s ∩ t).card = (u ∩ v).card) :
    ∃ e : Equiv.Perm (Fin n), (∀ i, i ∈ s ↔ e i ∈ u) ∧ (∀ i, i ∈ t ↔ e i ∈ v) := by
  have hfib : ∀ b, Fintype.card {i // membershipPair s t i = b} =
      Fintype.card {i // membershipPair u v i = b} := by
    intro b
    rw [Fintype.card_subtype, Fintype.card_subtype]
    obtain ⟨a, b⟩ := b
    have f₁ : (s \ t).card = (u \ v).card := by
      have hs := Finset.card_inter_add_card_sdiff s t
      have hu := Finset.card_inter_add_card_sdiff u v
      omega
    have f₂ : (t \ s).card = (v \ u).card := by
      have hs := Finset.card_inter_add_card_sdiff t s
      have hu := Finset.card_inter_add_card_sdiff v u
      rw [Finset.inter_comm t s] at hs
      rw [Finset.inter_comm v u] at hu
      omega
    have f₃ : (s ∪ t).card = (u ∪ v).card := by
      have hs := Finset.card_union_add_card_inter s t
      have hu := Finset.card_union_add_card_inter u v
      omega
    cases a <;> cases b
    · have hcomp (a b : Finset (Fin n)) :
          Finset.univ.filter (fun i => membershipPair a b i = (false, false)) = (a ∪ b)ᶜ := by
        ext i
        simp [membershipPair, not_or]
      rw [hcomp, hcomp, Finset.card_compl, Finset.card_compl, f₃]
    · convert f₂ using 1 <;> congr 1 <;> ext i <;> simp [membershipPair, and_comm]
    · convert f₁ using 1 <;> congr 1 <;> ext i <;> simp [membershipPair, and_comm]
    · convert hiv using 1 <;> congr 1 <;> ext i <;> simp [membershipPair]
  obtain ⟨e, he⟩ := perm_of_fibers (membershipPair s t) (membershipPair u v) hfib
  use e
  constructor
  · intro i
    exact decide_eq_decide.mp (congrArg Prod.fst (he i))
  · intro i
    exact decide_eq_decide.mp (congrArg Prod.snd (he i))

private theorem hs_pair_move {n k : ℕ} (s t u v : HSIndex n k)
    (h : (s.val ∩ t.val).card = (u.val ∩ v.val).card) :
    ∃ g, Preserves (range (hsPoint : HSIndex n k → HS n)) g ∧
      g (hsPoint s) = hsPoint u ∧ g (hsPoint t) = hsPoint v := by
  obtain ⟨e, h₁, h₂⟩ := matching_perm s.val t.val u.val v.val
    ((idx_card s).trans (idx_card u).symm) ((idx_card t).trans (idx_card v).symm) h
  have go (a b : HSIndex n k) (he : ∀ i, i ∈ a.val ↔ e i ∈ b.val) :
      hsPerm e (hsPoint a) = hsPoint b := by
    apply Subtype.ext
    apply PiLp.ext
    intro i
    simp [he (e.symm i)]
  exact ⟨hsPerm e, hsPreserves e, go s u h₁, go t v h₂⟩

private theorem hs_vertex_move {n k : ℕ} (s t : HSIndex n k) :
    ∃ g, Preserves (range (hsPoint : HSIndex n k → HS n)) g ∧ g (hsPoint s) = hsPoint t := by
  obtain ⟨g, hg, h, _⟩ := hs_pair_move s s t t (by simp [idx_card])
  exact ⟨g, hg, h⟩

private theorem hs_edge_inter {n k : ℕ} (s t : HSIndex n k)
    (h : MaxPair (range (hsPoint : HSIndex n k → HS n)) (hsPoint s) (hsPoint t)) :
    (s.val ∩ t.val).card = k - 1 := by
  classical
  have hdiff (a b : HSIndex n k) (hn : a ≠ b) : (a.val \ b.val).Nonempty := by
    apply Finset.sdiff_nonempty.mpr
    intro hsub
    exact hn (Subtype.ext (Finset.eq_of_subset_of_card_le hsub (by simp [idx_card])))
  have hst : s ≠ t := fun e => h.ne (congrArg hsPoint e)
  obtain ⟨i, hi⟩ := hdiff s t hst
  obtain ⟨j, hj⟩ := hdiff t s hst.symm
  obtain ⟨his, hit⟩ := Finset.mem_sdiff.mp hi
  obtain ⟨hjt, hjs⟩ := Finset.mem_sdiff.mp hj
  have hij : i ≠ j := fun he => hjs (he ▸ his)
  let s' := hsIndex (k := k) (insert j (s.val.erase i))
    (by rw [Finset.card_insert_of_notMem (by simp [hjs]), Finset.card_erase_of_mem his, idx_card]
        have hh := Finset.card_pos.mpr ⟨i, his⟩
        rw [idx_card] at hh
        omega)
  let t' := hsIndex (k := k) (insert i (t.val.erase j))
    (by rw [Finset.card_insert_of_notMem (by simp [hit]), Finset.card_erase_of_mem hjt, idx_card]
        have hh := Finset.card_pos.mpr ⟨j, hjt⟩
        rw [idx_card] at hh
        omega)
  have eq : hsPoint s' + hsPoint t' = hsPoint s + hsPoint t := by
    apply Subtype.ext
    apply PiLp.ext
    intro z
    change (hsPoint s').val z + (hsPoint t').val z = (hsPoint s).val z + (hsPoint t).val z
    by_cases hi' : z = i
    · subst z
      simp [s', t', hsIndex, his, hit, hij]
      ring
    by_cases hj' : z = j
    · subst z
      simp [s', t', hsIndex, hjs, hjt, hi']
      ring
    · simp [s', t', hsIndex, hi', hj']
  obtain ⟨l, c, hle, hs, ht, hu⟩ := h.max
  have hs' := hle _ (mem_range_self s')
  have ht' := hle _ (mem_range_self t')
  have hsum := congrArg l eq
  simp only [map_add, hs, ht] at hsum
  have hst' := hu _ (mem_range_self s') (by linarith)
  have hh : s' = t := by
    rcases hst' with hleft | hright
    · have hval := congrArg (fun a : HSIndex n k => j ∈ a.val) (hsPoint_injective hleft)
      simp [s', hsIndex, hjs] at hval
    · exact hsPoint_injective hright
  have eqInter : s.val ∩ t.val = s.val.erase i := by
    rw [← hh]
    ext x
    simp only [s', hsIndex, Finset.mem_inter, Finset.mem_insert, Finset.mem_erase]
    aesop
  rw [eqInter, Finset.card_erase_of_mem his, idx_card]

private def hsAxis {n : ℕ} (i j : Fin n) : HS n :=
  ⟨EuclideanSpace.single i 1 - EuclideanSpace.single j 1, by
    simp [PiLp.single_apply, EuclideanSpace.single_apply, Finset.sum_sub_distrib]⟩

private theorem hsAxis_apply {n : ℕ} (i j a : Fin n) :
    (hsAxis i j).val a = (if a = i then 1 else 0) - (if a = j then 1 else 0) := by
  simp [hsAxis, EuclideanSpace.single_apply]

private theorem hs_span {n k : ℕ} (hn : 0 < n) (hk : 0 < k) (hkn : k < n) :
    affineSpan ℝ (range (hsPoint : HSIndex n k → HS n)) = ⊤ := by
  classical
  obtain ⟨s, _, hs⟩ := Finset.exists_subset_card_eq (s := (Finset.univ : Finset (Fin n)))
    (show k ≤ Finset.univ.card by simpa using hkn.le)
  let W := (affineSpan ℝ (range (hsPoint : HSIndex n k → HS n))).direction
  apply affine_top_of_direction ⟨hsPoint (hsIndex s hs), mem_range_self _⟩
  have haxis (i j : Fin n) : hsAxis i j ∈ W := by
    by_cases hij : i = j
    · subst j
      have hzero : hsAxis i i = 0 := Subtype.ext (sub_self _)
      rw [hzero]
      exact W.zero_mem
    let p : Finset (Fin n) := {i, j}
    have hp : p.card = 2 := by simp [p, hij]
    obtain ⟨s₀, hsub, hcard⟩ := Finset.exists_subset_card_eq (s := pᶜ)
      (show k - 1 ≤ pᶜ.card by rw [Finset.card_compl, hp, Fintype.card_fin]; omega)
    have hi : i ∉ s₀ := fun h => by simpa [p] using hsub h
    have hj : j ∉ s₀ := fun h => by simpa [p] using hsub h
    let a := hsIndex (k := k) (insert i s₀) (by rw [Finset.card_insert_of_notMem hi, hcard]; omega)
    let b := hsIndex (k := k) (insert j s₀) (by rw [Finset.card_insert_of_notMem hj, hcard]; omega)
    have hd : hsPoint a - hsPoint b ∈ W := difference_mem (mem_range_self a) (mem_range_self b)
    convert hd using 1
    apply Subtype.ext
    apply PiLp.ext
    intro z
    change (hsAxis i j).val z = (hsPoint a).val z - (hsPoint b).val z
    rw [hsAxis_apply, hsPoint_apply, hsPoint_apply]
    by_cases h₁ : z = i
    · subst z
      simp [a, b, hsIndex, hi, hj, hij] <;> ring
    by_cases h₂ : z = j
    · subst z
      simp [a, b, hsIndex, hi, hj, h₁] <;> ring
    · simp [a, b, hsIndex, h₁, h₂]
  let j : Fin n := ⟨0, hn⟩
  refine top_unique (fun x _ => ?_)
  have hx : ∑ i, x.val i = 0 := by
    have hz : sumCoord n x.val = 0 := x.property
    simpa only [sumCoord_apply] using hz
  have eq : (∑ i, x.val i • hsAxis i j) = x := by
    apply Subtype.ext
    apply PiLp.ext
    intro a
    let l := (PiLp.projₗ 2 (𝕜 := ℝ) (fun _ : Fin n => ℝ) a).comp (sumCoord n).ker.subtype
    change l (∑ i, x.val i • hsAxis i j) = x.val a
    simp only [map_sum, map_smul, smul_eq_mul]
    change (∑ i, x.val i * (hsAxis i j).val a) = x.val a
    simp only [hsAxis_apply, mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, hx, zero_mul, sub_zero]
    simp [eq_comm, mul_ite]
  rw [← eq]
  exact Submodule.sum_mem W (fun i _ => W.smul_mem _ (haxis i j))

private theorem hs_finrank (d : ℕ) : Module.finrank ℝ (HS (d + 1)) = d := by
  have hsurj : Function.Surjective (sumCoord (d + 1)) := by
    intro r
    refine ⟨EuclideanSpace.single (0 : Fin (d + 1)) r, ?_⟩
    simp [EuclideanSpace.single_apply]
  have hr := (sumCoord (d + 1)).finrank_range_add_finrank_ker
  rw [LinearMap.range_eq_top.mpr hsurj, finrank_top] at hr
  have hdim : Module.finrank ℝ (EE (d + 1)) = d + 1 := by simp
  rw [Module.finrank_self, hdim] at hr
  exact Nat.add_left_cancel (hr.trans (Nat.add_comm d 1))

private def hsIso (d : ℕ) : HS (d + 1) ≃ₗᵢ[ℝ] EE d :=
  ((stdOrthonormalBasis ℝ (HS (d + 1))).reindex
    (finCongr (hs_finrank d))).repr

private theorem h1_proof : OMA.R_mo_307165_R1.H1 := by
  intro d k hk hkd
  have hk_lt : k < d + 1 := by omega
  obtain ⟨s₀, _, hs₀⟩ := Finset.exists_subset_card_eq (s := (Finset.univ : Finset (Fin (d + 1))))
    (show k ≤ Finset.univ.card by simpa using hk_lt.le)
  let a₀ := hsIndex (k := k) s₀ hs₀
  have hr : ∃ r : ℝ, ∀ s : HSIndex (d + 1) k, ‖hsPoint s‖ = r := by
    refine ⟨‖hsPoint a₀‖, fun s => ?_⟩
    obtain ⟨g, _, hg⟩ := hs_vertex_move s a₀
    rw [← hg, g.norm_map]
  let V := realize (hsIso d) (hsPoint (k := k)) hsPoint_injective
  have hspec := realize_spec (hsIso d) (hsPoint (k := k)) hsPoint_injective hr
    (hs_span (by omega) (by omega) hk_lt)
    (by rintro _ ⟨a, rfl⟩ _ ⟨b, rfl⟩; exact hs_vertex_move a b)
    (by rintro x y u v hxy huv
        obtain ⟨a, rfl⟩ := hxy.left_mem
        obtain ⟨b, rfl⟩ := hxy.right_mem
        obtain ⟨c, rfl⟩ := huv.left_mem
        obtain ⟨e, rfl⟩ := huv.right_mem
        exact hs_pair_move a b c e ((hs_edge_inter a b hxy).trans (hs_edge_inter c e huv).symm))
  have hv_range : vertices V = range (fun s : HSIndex (d + 1) k => hsIso d (hsPoint s)) :=
    hspec.1
  have hfull : IsFullDim V := hspec.2.1
  have hvt : IsVertexTransitive V := hspec.2.2.1
  have het : IsEdgeTransitive V := hspec.2.2.2.1
  have hcard : (vertices V).ncard = (d + 1).choose k := by
    simpa [V, HSIndex, Finset.card_powersetCard] using hspec.2.2.2.2
  let c₀ : EE (d + 1) := WithLp.toLp 2 (fun _ : Fin (d + 1) => (k : ℝ) / ((d + 1 : ℕ) : ℝ))
  let L : EE d →ₗ[ℝ] EE (d + 1) :=
    (HS (d + 1)).subtype.comp (hsIso d).symm.toLinearEquiv.toLinearMap
  let a : EE d →ᵃ[ℝ] EE (d + 1) :=
    { toFun := fun x => L x + c₀
      linear := L
      map_vadd' := fun p v => by
        simp only [vadd_eq_add, map_add, add_assoc] }
  have ha_iso : Isometry a := by
    rw [isometry_iff_dist_eq]
    intro x y
    change dist (L x + c₀) (L y + c₀) = dist x y
    rw [dist_eq_norm, dist_eq_norm,
      show (L x + c₀) - (L y + c₀) = L (x - y) by rw [map_sub]; abel]
    exact (hsIso d).symm.norm_map (x - y)
  have ha_pt (s : HSIndex (d + 1) k) (i : Fin (d + 1)) :
      a (hsIso d (hsPoint s)) i = if i ∈ s.val then 1 else 0 := by
    change (((hsIso d).symm (hsIso d (hsPoint s))).val + c₀) i = _
    rw [(hsIso d).symm_apply_apply, PiLp.add_apply, hsPoint_apply]
    change ((if i ∈ s.val then (1 : ℝ) else 0) - (k : ℝ) / ((d + 1 : ℕ) : ℝ)) +
      (k : ℝ) / ((d + 1 : ℕ) : ℝ) = _
    exact sub_add_cancel _ _
  have ha_img : a '' vertices V =
      {x : EE (d + 1) | (∀ i, x i = 0 ∨ x i = 1) ∧ ∑ i, (x i : ℝ) = (k : ℝ)} := by
    ext x
    constructor
    · rintro ⟨y, hy, rfl⟩
      rw [hv_range] at hy
      obtain ⟨s, rfl⟩ := hy
      refine ⟨fun i => ?_, ?_⟩
      · rw [ha_pt s i]
        split_ifs <;> simp
      · simp_rw [ha_pt s]
        rw [Finset.sum_ite_mem]
        simp [idx_card s]
    · rintro ⟨h01, hsum⟩
      letI : DecidablePred (fun i : Fin (d + 1) => x i = 1) := Classical.decPred _
      let t : Finset (Fin (d + 1)) := Finset.univ.filter (fun i => x i = 1)
      have hmem_t (i : Fin (d + 1)) : i ∈ t ↔ x i = 1 := by
        simp [t]
      have hx_ite (i : Fin (d + 1)) : x i = if i ∈ t then (1 : ℝ) else 0 := by
        rcases h01 i with h0 | h1
        · have hnot : i ∉ t := by rw [hmem_t]; linarith
          simp [h0, hnot]
        · have hmem : i ∈ t := (hmem_t i).mpr h1
          simp [h1, hmem]
      have ht_real : (t.card : ℝ) = (k : ℝ) := by
        have h : (∑ i : Fin (d + 1), if i ∈ t then (1 : ℝ) else 0) = (k : ℝ) := by
          rw [← hsum]
          exact Finset.sum_congr rfl (fun i _ => (hx_ite i).symm)
        rw [Finset.sum_ite_mem] at h
        simpa using h
      have ht_card : t.card = k := Nat.cast_inj.mp ht_real
      let s : HSIndex (d + 1) k := hsIndex t ht_card
      refine ⟨hsIso d (hsPoint s), ?_, ?_⟩
      · rw [hv_range]
        exact mem_range_self s
      · apply PiLp.ext
        intro i
        rw [ha_pt s i, hx_ite i]
        rfl
  exact ⟨V, a, ha_iso, ha_img, hfull, hvt, het, hcard⟩

end Hypersimplex

end

end Poly307165H1

theorem OMA.solution : OMA.R_mo_307165_R1.H1 :=
  Poly307165H1.h1_proof
