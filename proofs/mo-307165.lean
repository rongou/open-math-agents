import OMAStatements.S_mo_307165
import Mathlib

/- Crux. For every integer q ≥ 1, every real-linear map l : ℂ → ℝ,
   every c : ℝ, and every distinct a,b : ℤ/(4q), write
   r(j) = exp(2πij/(4q)) for the root indexed by j : ℤ/(4q).
   If for every j : ℤ/(4q), l(r(j)) ≤ c and
   l(r(j)) = c if and only if j = a or j = b, then
   b - a = 1 or b - a = -1 in ℤ/(4q). -/

open Set
open scoped BigOperators

namespace Poly307165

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
  refine ⟨?_, ?_, ?_, ?_⟩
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

private theorem choose_step (n k : ℕ) (h : 2 * k + 1 < n) :
    n.choose k < n.choose (k + 1) := by
  have hp := Nat.choose_pos (n := n) (k := k) (by omega)
  have hl : k + 1 < n - k := by omega
  have eq := Nat.choose_succ_right_eq n k
  by_contra! hn
  have hmul := Nat.mul_le_mul_right (k + 1) hn
  rw [eq] at hmul
  exact (not_lt_of_ge hmul) (Nat.mul_lt_mul_of_pos_left hl hp)

private theorem first_half :
    ∀ d : ℕ, 2 ≤ d →
      ∃ F : Fin ((d + 1) / 2) → Finset (EuclideanSpace ℝ (Fin d)),
        (∀ i, IsFullDim (F i) ∧ IsVertexTransitive (F i) ∧ IsEdgeTransitive (F i)) ∧
        Function.Injective (fun i => (vertices (F i)).ncard) := by
  intro d hd
  let F (i : Fin ((d + 1) / 2)) := realize (hsIso d) (hsPoint (k := i.val + 1)) hsPoint_injective
  have hF (i : Fin ((d + 1) / 2)) : IsFullDim (F i) ∧ IsVertexTransitive (F i) ∧
      IsEdgeTransitive (F i) ∧ (vertices (F i)).ncard = (d + 1).choose (i.val + 1) := by
    have hk : i.val + 1 < d + 1 := by have := i.isLt; omega
    obtain ⟨s, _, hs⟩ := Finset.exists_subset_card_eq (s := (Finset.univ : Finset (Fin (d + 1))))
      (show i.val + 1 ≤ Finset.univ.card by simpa using hk.le)
    let a₀ := hsIndex (k := i.val + 1) s hs
    have hr : ∃ r : ℝ, ∀ a : HSIndex (d+1) (i.val+1), ‖hsPoint a‖ = r := by
      refine ⟨‖hsPoint a₀‖, fun a => ?_⟩
      obtain ⟨g, _, hg⟩ := hs_vertex_move a a₀
      rw [← hg, g.norm_map]
    have h := realize_spec (hsIso d) (hsPoint (k := i.val + 1)) hsPoint_injective hr
      (hs_span (by omega) (by omega) hk)
      (by rintro _ ⟨a, rfl⟩ _ ⟨b, rfl⟩; exact hs_vertex_move a b)
      (by rintro x y u v hxy huv
          obtain ⟨a, rfl⟩ := hxy.left_mem
          obtain ⟨b, rfl⟩ := hxy.right_mem
          obtain ⟨c, rfl⟩ := huv.left_mem
          obtain ⟨d, rfl⟩ := huv.right_mem
          exact hs_pair_move a b c d ((hs_edge_inter a b hxy).trans (hs_edge_inter c d huv).symm))
    simpa [F, HSIndex, Finset.card_powersetCard] using h
  refine ⟨F, fun i => ⟨(hF i).1, (hF i).2.1, (hF i).2.2.1⟩, ?_⟩
  have mono : StrictMonoOn (fun j => (d + 1).choose j) (Set.Icc 1 ((d + 1) / 2)) := by
    apply strictMonoOn_of_lt_succ Set.ordConnected_Icc
    intro k _ hk hk'
    exact choose_step _ _ (by
      have h := hk'.2
      change k + 1 ≤ (d + 1) / 2 at h
      omega)
  intro i j hij
  change (vertices (F i)).ncard = (vertices (F j)).ncard at hij
  rw [(hF i).2.2.2, (hF j).2.2.2] at hij
  apply Fin.ext
  have hi := i.isLt
  have hj := j.isLt
  have eq := mono.injOn (show i.val + 1 ∈ Set.Icc 1 ((d + 1) / 2) from ⟨by omega, by omega⟩)
    (show j.val + 1 ∈ Set.Icc 1 ((d + 1) / 2) from ⟨by omega, by omega⟩) hij
  omega

end Hypersimplex

section Polygon

open Complex

private def arc (t : ℝ) : ℂ := Complex.exp ((t : ℂ) * I)

private theorem arc_add (s t : ℝ) : arc (s + t) = arc s * arc t := by
  simp [arc, add_mul, Complex.exp_add]

private theorem linear_arc (l : ℂ →ₗ[ℝ] ℝ) (h t : ℝ) :
    l (arc t) = Real.cos (t - h) * l (arc h) + Real.sin (t - h) * l (arc h * I) := by
  have ht : arc t = arc h * arc (t - h) := by rw [← arc_add]; congr 1; ring
  have ha : arc (t - h) = (Real.cos (t - h) : ℂ) + (Real.sin (t - h) : ℂ) * I := by
    apply Complex.ext
    · rw [arc, Complex.exp_ofReal_mul_I_re]
      simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.ofReal_im,
        Complex.I_re, Complex.I_im, mul_zero, zero_mul, sub_zero, add_zero]
    · rw [arc, Complex.exp_ofReal_mul_I_im]
      simp only [Complex.add_im, Complex.ofReal_re, Complex.mul_im, Complex.ofReal_im,
        Complex.I_re, Complex.I_im, mul_one, zero_mul, add_zero, zero_add]
  have hp : arc t = Real.cos (t - h) • arc h + Real.sin (t - h) • (arc h * I) := by
    rw [ht, ha]
    change _ = (Real.cos (t - h) : ℂ) * arc h + (Real.sin (t - h) : ℂ) * (arc h * I)
    ring
  rw [hp, map_add, map_smul, map_smul]
  rfl

variable {n : ℕ} [NeZero n]

private def root (a : ZMod n) : ℂ := (ZMod.toCircle a : ℂ)

private theorem root_injective : Function.Injective (root : ZMod n → ℂ) :=
  Subtype.coe_injective.comp ZMod.injective_toCircle

@[simp] private theorem root_zero : root (0 : ZMod n) = 1 := by simp [root]

private theorem root_add (a b : ZMod n) : root (a + b) = root a * root b := by
  simp [root, AddChar.map_add_eq_mul]

private theorem root_norm (a : ZMod n) : ‖root a‖ = 1 := Circle.norm_coe _

private theorem root_arc (a : ZMod n) :
    root a = arc (2 * Real.pi * (a.val / (n : ℝ))) := by
  rw [root, ZMod.toCircle_apply, arc]
  congr 1
  push_cast
  ring

private def rot (a : ZMod n) : ℂ ≃ₗᵢ[ℝ] ℂ where
  toLinearEquiv :=
    { toFun := fun z => root a * z
      invFun := fun z => root (-a) * z
      left_inv := fun z => by dsimp; rw [← mul_assoc, ← root_add, neg_add_cancel, root_zero, one_mul]
      right_inv := fun z => by dsimp; rw [← mul_assoc, ← root_add, add_neg_cancel, root_zero, one_mul]
      map_add' := fun x y => mul_add _ _ _
      map_smul' := fun c x => by change root a * ((c : ℂ) * x) = (c : ℂ) * (root a * x); ring }
  norm_map' := fun z => by change ‖root a * z‖ = ‖z‖; rw [norm_mul, root_norm, one_mul]

private theorem rot_root (a b : ZMod n) : rot a (root b) = root (a + b) :=
  (root_add a b).symm

private theorem rot_preserves (a : ZMod n) : Preserves (range (root : ZMod n → ℂ)) (rot a) := by
  apply Subset.antisymm
  · rintro _ ⟨_, ⟨b, rfl⟩, rfl⟩
    exact ⟨a + b, (rot_root a b).symm⟩
  · rintro _ ⟨b, rfl⟩
    refine ⟨root (b - a), mem_range_self _, ?_⟩
    rw [rot_root, add_comm, sub_add_cancel]

private theorem polygon_quarters (q : ℕ) [NeZero (4 * q)] (hq : 0 < q) :
    root ((q : ℕ) : ZMod (4 * q)) = I ∧
    root ((2 * q : ℕ) : ZMod (4 * q)) = -1 ∧
    root ((3 * q : ℕ) : ZMod (4 * q)) = -I := by
  have hn : (4 * (q : ℝ)) ≠ 0 := by positivity
  have angle (j : ℕ) (hj : j < 4) :
      root ((j * q : ℕ) : ZMod (4 * q)) = arc (j * (Real.pi / 2)) := by
    rw [root_arc, ZMod.val_natCast, Nat.mod_eq_of_lt (Nat.mul_lt_mul_of_pos_right hj hq)]
    push_cast
    field_simp
    ring
  have a₁ := angle 1 (by decide)
  have a₂ := angle 2 (by decide)
  have a₃ := angle 3 (by decide)
  have h₁ : arc (Real.pi / 2) = I := by
    rw [arc, Complex.exp_mul_I]
    simp
  have h₂ : arc Real.pi = -1 := by simp [arc, Complex.exp_pi_mul_I]
  have h₃ : arc (3 * (Real.pi / 2)) = -I := by
    rw [show 3 * (Real.pi / 2) = Real.pi + Real.pi / 2 by ring, arc_add, h₂, h₁]
    simp
  refine ⟨?_, ?_, a₃.trans h₃⟩
  · simpa [h₁] using a₁
  · exact a₂.trans ((congrArg arc (by ring : (2 : ℝ) * (Real.pi / 2) = Real.pi)).trans h₂)

private theorem polygon_forward (q : ℕ) [NeZero (4 * q)] (hq : 0 < q) (b : ZMod (4 * q))
    (hb : 2 * b.val ≤ 4 * q)
    (h : MaxPair (range (root : ZMod (4 * q) → ℂ)) (root (0 : ZMod (4 * q))) (root b)) :
    b = 1 := by
  obtain ⟨l, c, hle, hleft, hright, huniq⟩ := h.max
  have hposval : 0 < b.val := by
    by_contra! hh
    have hz : b.val = 0 := by omega
    have heq : b = 0 := by simpa [hz] using (ZMod.natCast_zmod_val b).symm
    exact h.ne (congrArg (root (n := 4 * q)) heq.symm)
  obtain ⟨hq₁, hq₂, hq₃⟩ := polygon_quarters q hq
  have hpos : 0 < c := by
    by_contra! hc
    have hp := hle _ (show I ∈ range (root : ZMod (4 * q) → ℂ) from ⟨_, hq₁⟩)
    have hm := hle _ (show -I ∈ range (root : ZMod (4 * q) → ℂ) from ⟨_, hq₃⟩)
    rw [map_neg] at hm
    have hz : l I = 0 := by linarith
    have hc0 : c = 0 := by linarith
    have ha := huniq I ⟨_, hq₁⟩ (hz.trans hc0.symm)
    have hb' := huniq (-I) ⟨_, hq₃⟩ (by simp [hz, hc0])
    have impossible (z : ℂ) (hz : z.im ≠ 0) : z ≠ root (0 : ZMod (4 * q)) := by
      rw [root_zero]
      intro he
      exact hz (by simp [he])
    have ha' := ha.resolve_left (impossible I (by simp))
    have hb'' := hb'.resolve_left (impossible (-I) (by simp))
    have := congrArg Complex.im (ha'.trans hb''.symm)
    norm_num at this
  let t : ℝ := 2 * Real.pi * (b.val / ((4 * q : ℕ) : ℝ))
  let s : ℝ := 2 * Real.pi * (1 / ((4 * q : ℕ) : ℝ))
  have ht0 : 0 < t := by dsimp [t]; positivity
  have htπ : t ≤ Real.pi := by
    have hbr : (2 : ℝ) * b.val ≤ ((4 * q : ℕ) : ℝ) := by exact_mod_cast hb
    have hd : (0 : ℝ) < ((4 * q : ℕ) : ℝ) := by positivity
    dsimp [t]
    rw [← mul_div_assoc]
    apply (div_le_iff₀ hd).2
    nlinarith [mul_nonneg Real.pi_pos.le (sub_nonneg.mpr hbr)]
  have hsin : 0 < Real.sin (t / 2) := Real.sin_pos_of_pos_of_lt_pi
    (by linarith) (by linarith [Real.pi_pos])
  let hl (u : ℝ) := linear_arc l (t / 2) u
  have h0 : arc 0 = 1 := by simp [arc]
  have h₀ := hl 0
  have hₜ := hl t
  rw [h0, ← root_zero (n := 4 * q), hleft, zero_sub, Real.cos_neg, Real.sin_neg] at h₀
  rw [show t - t / 2 = t / 2 by ring, ← show root b = arc t from root_arc b, hright] at hₜ
  have him : l (arc (t / 2) * I) = 0 := by nlinarith
  have hbase : c = Real.cos (t / 2) * l (arc (t / 2)) := by simpa [him] using hₜ
  have hcos : 0 ≤ Real.cos (t / 2) := Real.cos_nonneg_of_mem_Icc (by constructor <;> linarith)
  have hlpos : 0 < l (arc (t / 2)) := by nlinarith
  by_contra hne
  have hv1 : b.val ≠ 1 := by
    intro hv
    apply hne
    simpa [hv] using (ZMod.natCast_zmod_val b).symm
  have hst : s < t := by
    have h : (1 : ℝ) < b.val := by exact_mod_cast (show 1 < b.val by omega)
    dsimp [s, t]
    exact mul_lt_mul_of_pos_left (div_lt_div_of_pos_right h (by positivity)) (by positivity)
  have hs0 : 0 < s := by dsimp [s]; positivity
  have hdist : |s - t / 2| < t / 2 := abs_lt.mpr ⟨by linarith, by linarith⟩
  have hcomp : Real.cos (t / 2) < Real.cos (s - t / 2) := by
    rw [← Real.cos_abs (s - t / 2)]
    exact Real.cos_lt_cos_of_nonneg_of_le_pi (abs_nonneg _) (by linarith [Real.pi_pos]) hdist
  have hroot : root (1 : ZMod (4 * q)) = arc s := by
    rw [root_arc]
    have hval : (1 : ZMod (4 * q)).val = 1 := by
      simpa only [Nat.cast_one] using
        (ZMod.val_natCast (n := 4 * q) 1).trans (Nat.mod_eq_of_lt (by omega))
    rw [hval, Nat.cast_one]
  have hbound := hle _ (mem_range_self (1 : ZMod (4 * q)))
  rw [hroot, hl s, him, mul_zero, add_zero] at hbound
  nlinarith [mul_lt_mul_of_pos_right hcomp hlpos]


private def reflect : ℂ ≃ₗᵢ[ℝ] ℂ := RCLike.conjLIE

private theorem reflect_root (a : ZMod n) : reflect (root a) = root (-a) := by
  change (starRingEnd ℂ) (ZMod.toCircle a : ℂ) = _
  rw [← Circle.coe_inv_eq_conj]
  simp [root, AddChar.map_neg_eq_inv]

private theorem reflect_preserves : Preserves (range (root : ZMod n → ℂ)) reflect := by
  apply Subset.antisymm
  · rintro _ ⟨_, ⟨a, rfl⟩, rfl⟩
    exact ⟨-a, (reflect_root a).symm⟩
  · rintro _ ⟨a, rfl⟩
    exact ⟨root (-a), mem_range_self _, by rw [reflect_root, neg_neg]⟩

private theorem rot_maps (a : ZMod n) : MapsTo (rot a) (range (root : ZMod n → ℂ)) (range (root : ZMod n → ℂ)) := by
  intro x hx
  exact rot_preserves a ▸ mem_image_of_mem (rot a) hx

private theorem polygon_adjacent (q : ℕ) [NeZero (4 * q)] (hq : 0 < q)
    (a b : ZMod (4 * q)) (h : MaxPair (range (root : ZMod (4 * q) → ℂ)) (root a) (root b)) :
    b - a = 1 ∨ b - a = -1 := by
  let j := b - a
  have normedge : MaxPair (range (root : ZMod (4 * q) → ℂ)) (root (0 : ZMod (4 * q))) (root j) := by
    apply MaxPair.pull (rot a).toLinearEquiv.toLinearMap (rot a).injective
      (rot_maps a) (mem_range_self _) (mem_range_self _)
    change MaxPair _ (rot a (root (0 : ZMod (4 * q)))) (rot a (root j))
    rw [rot_root, rot_root, add_zero, show a + j = b by dsimp [j]; abel]
    exact h
  by_cases hj : 2 * j.val ≤ 4 * q
  · exact Or.inl (polygon_forward q hq j hj normedge)
  · have hj0 : j ≠ 0 := by
      intro he
      rw [he, ZMod.val_zero] at hj
      omega
    letI : NeZero j := ⟨hj0⟩
    have hnegval : (-j).val = 4 * q - j.val := ZMod.val_neg_of_ne_zero j
    have href : MaxPair (range (root : ZMod (4 * q) → ℂ)) (root (0 : ZMod (4 * q))) (root (-j)) := by
      apply MaxPair.pull (T := range (root : ZMod (4 * q) → ℂ))
        reflect.toLinearEquiv.toLinearMap reflect.injective
        (fun z hz => reflect_preserves (n := 4 * q) ▸ mem_image_of_mem reflect hz)
        (mem_range_self _) (mem_range_self _)
      change MaxPair _ (reflect (root (0 : ZMod (4 * q)))) (reflect (root (-j)))
      simpa only [reflect_root, neg_zero, neg_neg] using normedge
    have h1 := polygon_forward q hq (-j) (by rw [hnegval]; omega) href
    exact Or.inr (neg_eq_iff_eq_neg.mp h1)

private theorem poly_vertex_move (a b : ZMod n) :
    ∃ g, Preserves (range (root : ZMod n → ℂ)) g ∧ g (root a) = root b := by
  exact ⟨rot (b - a), rot_preserves _, by rw [rot_root, sub_add_cancel]⟩

private theorem poly_edge_move (q : ℕ) [NeZero (4 * q)] (hq : 0 < q)
    (a b c d : ZMod (4 * q)) (h₁ : MaxPair (range (root : ZMod (4 * q) → ℂ)) (root a) (root b))
    (h₂ : MaxPair (range (root : ZMod (4 * q) → ℂ)) (root c) (root d)) :
    ∃ g, Preserves (range (root : ZMod (4 * q) → ℂ)) g ∧
      g (root a) = root c ∧ g (root b) = root d := by
  have canonical (x y : ZMod (4 * q)) (h : MaxPair (range (root : ZMod (4 * q) → ℂ)) (root x) (root y)) :
      ∃ g, Preserves (range (root : ZMod (4 * q) → ℂ)) g ∧ g (root (0 : ZMod (4 * q))) = root x ∧ g (root (1 : ZMod (4 * q))) = root y := by
    obtain hxy | hxy := polygon_adjacent q hq x y h
    · refine ⟨rot x, rot_preserves x, by rw [rot_root, add_zero], ?_⟩
      rw [rot_root, ← hxy, add_comm, sub_add_cancel]
    · refine ⟨reflect.trans (rot x), ?_, ?_, ?_⟩
      · exact preserves_trans reflect_preserves (rot_preserves x)
      · change rot x (reflect (root (0 : ZMod (4 * q)))) = root x
        rw [reflect_root, neg_zero, rot_root, add_zero]
      · change rot x (reflect (root (1 : ZMod (4 * q)))) = root y
        rw [reflect_root, rot_root, ← hxy, add_comm, sub_add_cancel]
  obtain ⟨g, hg, hga, hgb⟩ := canonical a b h₁
  obtain ⟨k, hk, hkc, hkd⟩ := canonical c d h₂
  refine ⟨g.symm.trans k, preserves_trans (preserves_symm hg) hk, ?_, ?_⟩
  · change k (g.symm (root a)) = root c
    rwa [← hga, LinearIsometryEquiv.symm_apply_apply]
  · change k (g.symm (root b)) = root d
    rwa [← hgb, LinearIsometryEquiv.symm_apply_apply]

end Polygon


section Product

private abbrev CP (m : ℕ) := PiLp 2 (fun _ : Fin m => ℂ)

private def prodRoot {m n : ℕ} [NeZero n] (a : Fin m → ZMod n) : CP m :=
  WithLp.toLp 2 fun i => root (a i)

@[simp] private theorem prodRoot_apply {m n : ℕ} [NeZero n]
    (a : Fin m → ZMod n) (i : Fin m) : prodRoot a i = root (a i) := rfl

private theorem prodRoot_injective {m n : ℕ} [NeZero n] :
    Function.Injective (prodRoot : (Fin m → ZMod n) → CP m) := by
  intro a b h
  funext i
  exact root_injective (congrArg (fun v : CP m => v i) h)

private def block {m : ℕ} (i : Fin m) : ℂ →ₗ[ℝ] CP m where
  toFun := PiLp.single (β := fun _ : Fin m => ℂ) 2 i
  map_add' := by
    intro x y
    apply PiLp.ext
    intro j
    change PiLp.single (β := fun _ : Fin m => ℂ) 2 i (x + y) j = PiLp.single (β := fun _ : Fin m => ℂ) 2 i x j + PiLp.single (β := fun _ : Fin m => ℂ) 2 i y j
    by_cases h : j = i <;> simp [PiLp.single_apply, h]
  map_smul' := by
    intro c x
    apply PiLp.ext
    intro j
    change PiLp.single (β := fun _ : Fin m => ℂ) 2 i (c • x) j = c • (PiLp.single (β := fun _ : Fin m => ℂ) 2 i x j)
    by_cases h : j = i <;> simp [PiLp.single_apply, h]

@[simp] private theorem block_apply {m : ℕ} (i j : Fin m) (z : ℂ) :
    block i z j = if j = i then z else 0 := PiLp.single_apply 2 ℂ i z j

private theorem prod_update {m n : ℕ} [NeZero n]
    (a : Fin m → ZMod n) (i : Fin m) (z : ZMod n) :
    prodRoot (Function.update a i z) = prodRoot a - block i (root (a i)) + block i (root z) := by
  apply PiLp.ext
  intro j
  by_cases h : j = i <;> simp [h, Function.update_of_ne]

private theorem prod_pair {m n : ℕ} [NeZero n] (a b : Fin m → ZMod n)
    (h : MaxPair (range (prodRoot : (Fin m → ZMod n) → CP m)) (prodRoot a) (prodRoot b)) :
    ∃ i, MaxPair (range (root : ZMod n → ℂ)) (root (a i)) (root (b i)) ∧ ∀ j ≠ i, a j = b j := by
  obtain ⟨l, c, hle, h₁, h₂, huniq⟩ := h.max
  have hab : a ≠ b := fun eq => h.ne (congrArg prodRoot eq)
  obtain ⟨i, hi⟩ : ∃ i, a i ≠ b i := by
    by_contra! he
    exact hab (funext he)
  let a' := Function.update a i (b i)
  let b' := Function.update b i (a i)
  have eq : l (prodRoot a') + l (prodRoot b') = 2 * c := by
    dsimp [a', b']
    simp only [prod_update, map_add, map_sub, h₁, h₂]
    ring
  have ha' := hle _ (mem_range_self a')
  have hb' := hle _ (mem_range_self b')
  have hab' := huniq _ (mem_range_self a') (by linarith)
  have he : a' = b := by
    rcases hab' with hl | hr
    · have hval := congrFun (prodRoot_injective hl) i
      simp [a'] at hval
      exact (hi hval.symm).elim
    · exact prodRoot_injective hr
  have hother (j : Fin m) (hj : j ≠ i) : a j = b j := by
    simpa [a', Function.update_of_ne hj] using congrFun he j
  let l' := l.comp (block i)
  let c' := l (block i (root (a i)))
  have how (z : ZMod n) : l (prodRoot (Function.update a i z)) = c - c' + l' (root z) := by
    simp [prod_update, h₁, l', c']
  refine ⟨i, ⟨fun e => hi (root_injective e), mem_range_self _, mem_range_self _, ?_⟩, hother⟩
  refine ⟨l', c', ?_, rfl, ?_, ?_⟩
  · rintro _ ⟨z, rfl⟩
    have hb := hle _ (mem_range_self (Function.update a i z))
    rw [how] at hb
    linarith
  · have hb := how (b i)
    change l (prodRoot a') = _ at hb
    rw [he, h₂] at hb
    linarith
  · rintro _ ⟨z, rfl⟩ hz
    have hu := huniq _ (mem_range_self (Function.update a i z)) (by rw [how, hz]; ring)
    rcases hu with ha | hb
    · left
      have hh := congrFun (prodRoot_injective ha) i
      simpa using congrArg root hh
    · right
      have hh := congrFun (prodRoot_injective hb) i
      simpa using congrArg root hh

private def coordMove {m : ℕ} (g : Fin m → ℂ ≃ₗᵢ[ℝ] ℂ) : CP m ≃ₗᵢ[ℝ] CP m :=
  LinearIsometryEquiv.piLpCongrRight 2 g

private theorem coordMove_apply {m : ℕ} (g : Fin m → ℂ ≃ₗᵢ[ℝ] ℂ) (z : CP m) (i : Fin m) :
    coordMove g z i = g i (z i) := rfl

private theorem coordMove_preserves {m n : ℕ} [NeZero n] (g : Fin m → ℂ ≃ₗᵢ[ℝ] ℂ)
    (hg : ∀ i, Preserves (range (root : ZMod n → ℂ)) (g i)) :
    Preserves (range (prodRoot : (Fin m → ZMod n) → CP m)) (coordMove g) := by
  classical
  apply Subset.antisymm
  · rintro _ ⟨_, ⟨a, rfl⟩, rfl⟩
    have hx (i : Fin m) : g i (root (a i)) ∈ range (root : ZMod n → ℂ) :=
      hg i ▸ mem_image_of_mem (g i) (mem_range_self (a i))
    choose b hb using hx
    exact ⟨b, PiLp.ext (fun i => hb i)⟩
  · rintro _ ⟨a, rfl⟩
    have hx (i : Fin m) : (g i).symm (root (a i)) ∈ range (root : ZMod n → ℂ) :=
      preserves_symm (hg i) ▸ mem_image_of_mem (g i).symm (mem_range_self (a i))
    choose b hb using hx
    refine ⟨prodRoot b, mem_range_self _, PiLp.ext (fun i => ?_)⟩
    rw [coordMove_apply, prodRoot_apply, hb, LinearIsometryEquiv.apply_symm_apply, prodRoot_apply]

private def reindexCP {m : ℕ} (e : Equiv.Perm (Fin m)) : CP m ≃ₗᵢ[ℝ] CP m :=
  LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℂ e

private theorem reindexCP_root {m n : ℕ} [NeZero n] (e : Equiv.Perm (Fin m))
    (a : Fin m → ZMod n) : reindexCP e (prodRoot a) = prodRoot (a ∘ e.symm) := rfl

private theorem reindexCP_preserves {m n : ℕ} [NeZero n] (e : Equiv.Perm (Fin m)) :
    Preserves (range (prodRoot : (Fin m → ZMod n) → CP m)) (reindexCP e) := by
  apply Subset.antisymm
  · rintro _ ⟨_, ⟨a, rfl⟩, rfl⟩
    exact ⟨a ∘ e.symm, (reindexCP_root e a).symm⟩
  · rintro _ ⟨a, rfl⟩
    refine ⟨prodRoot (a ∘ e), mem_range_self _, ?_⟩
    rw [reindexCP_root]
    congr 1
    funext j
    simp

private theorem prod_vertex_move {m n : ℕ} [NeZero n] (a b : Fin m → ZMod n) :
    ∃ g, Preserves (range (prodRoot : (Fin m → ZMod n) → CP m)) g ∧ g (prodRoot a) = prodRoot b := by
  let g := fun i => rot (b i - a i)
  exact ⟨coordMove g, coordMove_preserves g (fun _ => rot_preserves _),
    PiLp.ext (fun i => by simpa [g, coordMove_apply, rot_root])⟩

private theorem prod_edge_move {m : ℕ} (q : ℕ) [NeZero (4 * q)] (hq : 0 < q)
    (a b c d : Fin m → ZMod (4 * q)) (h₁ : MaxPair (range (prodRoot : (Fin m → ZMod (4 * q)) → CP m)) (prodRoot a) (prodRoot b))
    (h₂ : MaxPair (range (prodRoot : (Fin m → ZMod (4 * q)) → CP m)) (prodRoot c) (prodRoot d)) :
    ∃ g, Preserves (range (prodRoot : (Fin m → ZMod (4 * q)) → CP m)) g ∧ g (prodRoot a) = prodRoot c ∧ g (prodRoot b) = prodRoot d := by
  classical
  obtain ⟨i, hi, hrest⟩ := prod_pair a b h₁
  obtain ⟨j, hj, hrest'⟩ := prod_pair c d h₂
  let e := Equiv.swap i j
  have he : e i = j := Equiv.swap_apply_left i j
  have he' : e.symm j = i := e.symm_apply_eq.mpr he.symm
  have choices (k : Fin m) : ∃ g, Preserves (range (root : ZMod (4 * q) → ℂ)) g ∧
      g (root (a (e.symm k))) = root (c k) ∧ g (root (b (e.symm k))) = root (d k) := by
    by_cases hk : k = j
    · subst k
      rw [he']
      exact poly_edge_move q hq _ _ _ _ hi hj
    · have hk' : e.symm k ≠ i := by
        intro h
        exact hk ((e.symm_apply_eq.mp h).trans he)
      rw [← hrest _ hk', ← hrest' _ hk]
      obtain ⟨g, hg, hmove⟩ := poly_vertex_move (a (e.symm k)) (c k)
      exact ⟨g, hg, hmove, hmove⟩
  choose g hg hx hy using choices
  refine ⟨(reindexCP e).trans (coordMove g),
    preserves_trans (reindexCP_preserves e) (coordMove_preserves g hg), ?_, ?_⟩
  · apply PiLp.ext
    intro k
    change coordMove g (reindexCP e (prodRoot a)) k = _
    simpa [reindexCP_root, coordMove_apply] using hx k
  · apply PiLp.ext
    intro k
    change coordMove g (reindexCP e (prodRoot b)) k = _
    simpa [reindexCP_root, coordMove_apply] using hy k

private theorem prod_span {m : ℕ} (q : ℕ) [NeZero (4 * q)] (hq : 0 < q) :
    affineSpan ℝ (range (prodRoot : (Fin m → ZMod (4 * q)) → CP m)) = ⊤ := by
  let a : Fin m → ZMod (4 * q) := fun _ => 0
  let W := (affineSpan ℝ (range (prodRoot : (Fin m → ZMod (4 * q)) → CP m))).direction
  apply affine_top_of_direction ⟨prodRoot a, mem_range_self a⟩
  suffices hblock : ∀ (i : Fin m) (z : ℂ), block i z ∈ W by
    refine top_unique fun x _ => ?_
    have hx : (∑ i, block i (x i)) = x := by
      apply PiLp.ext
      intro j
      change (PiLp.projₗ 2 (𝕜 := ℝ) (fun _ : Fin m => ℂ) j) (∑ i, block i (x i)) = x j
      rw [map_sum]
      simpa [block_apply]
    rw [← hx]
    exact Submodule.sum_mem W (fun i _ => hblock i (x i))
  intro i z
  obtain ⟨h₁, h₂, h₃⟩ := polygon_quarters q hq
  have diff (u v : ZMod (4 * q)) : block i (root u - root v) ∈ W := by
    have hd := difference_mem (mem_range_self (f := prodRoot) (Function.update a i u))
      (mem_range_self (f := prodRoot) (Function.update a i v))
    simp only [prod_update] at hd
    convert hd using 1
    rw [map_sub]
    abel
  have hr := diff 0 (2 * q : ℕ)
  have hi := diff (q : ℕ) (3 * q : ℕ)
  rw [root_zero, h₂] at hr
  rw [h₁, h₃] at hi
  have hz : z = (z.re / 2) • ((1 : ℂ) - -1) +
      (z.im / 2) • (Complex.I - -Complex.I) := by
    apply Complex.ext <;> simp <;> ring
  rw [hz, map_add, map_smul, map_smul]
  exact Submodule.add_mem W (W.smul_mem _ hr) (W.smul_mem _ hi)

private def cpIso (m : ℕ) : CP m ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin (2 * m)) :=
  (Pi.orthonormalBasis (fun _ : Fin m => Complex.orthonormalBasisOneI)).repr.trans
    (LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ
      (Fintype.equivOfCardEq (by simp [Fintype.card_sigma, Nat.mul_comm])))

private theorem second_half :
    ∀ m : ℕ, 1 ≤ m → ∀ N : ℕ,
      ∃ V : Finset (EuclideanSpace ℝ (Fin (2 * m))),
        IsFullDim V ∧ IsVertexTransitive V ∧ IsEdgeTransitive V ∧
        N ≤ (vertices V).ncard := by
  intro m hm N
  let q := N + 1
  have hq : 0 < q := by omega
  letI : NeZero (4 * q) := ⟨by omega⟩
  let f : (Fin m → ZMod (4 * q)) → CP m := prodRoot
  have hr : ∃ r : ℝ, ∀ a, ‖f a‖ = r := by
    let a₀ : Fin m → ZMod (4 * q) := fun _ => 0
    refine ⟨‖f a₀‖, fun a => ?_⟩
    obtain ⟨g, _, hg⟩ := prod_vertex_move a a₀
    change g (f a) = f a₀ at hg
    rw [← hg, g.norm_map]
  let V := realize (cpIso m) f prodRoot_injective
  have ⟨hd, hv, he, hc⟩ := realize_spec (cpIso m) f prodRoot_injective hr (prod_span q hq)
    (by rintro _ ⟨a, rfl⟩ _ ⟨b, rfl⟩; exact prod_vertex_move a b)
    (by rintro x y u v hxy huv
        obtain ⟨a, rfl⟩ := hxy.left_mem
        obtain ⟨b, rfl⟩ := hxy.right_mem
        obtain ⟨c, rfl⟩ := huv.left_mem
        obtain ⟨d, rfl⟩ := huv.right_mem
        exact prod_edge_move q hq a b c d hxy huv)
  refine ⟨V, hd, hv, he, ?_⟩
  change N ≤ (vertices V).ncard
  change (vertices V).ncard = _ at hc
  rw [hc, Fintype.card_fun, ZMod.card, Fintype.card_fin]
  exact (show N ≤ 4 * q by dsimp [q]; omega).trans (Nat.le_self_pow (by omega : m ≠ 0) (4 * q))

end Product

end

end Poly307165

theorem OMA.solution : type_of% @OMA.S_mo_307165.main := by
  constructor
  · exact Poly307165.first_half
  · exact Poly307165.second_half

