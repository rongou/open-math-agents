import OMAReductions.R_mo_307165_R1
import Mathlib

open Set
open scoped BigOperators

namespace Poly307165H2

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


private theorem poly_vertex_move (a b : ZMod n) :
    ∃ g, Preserves (range (root : ZMod n → ℂ)) g ∧ g (root a) = root b := by
  exact ⟨rot (b - a), rot_preserves _, by rw [rot_root, sub_add_cancel]⟩


private theorem polygon_forward (n : ℕ) [NeZero n] (hn : 3 ≤ n) (b : ZMod n)
    (hb : 2 * b.val ≤ n)
    (h : MaxPair (range (root : ZMod n → ℂ)) (root (0 : ZMod n)) (root b)) :
    b = 1 := by
  have hn_pos : 0 < n := by omega
  obtain ⟨l, c, hle, hleft, hright, huniq⟩ := h.max
  have hposval : 0 < b.val := by
    by_contra! hh
    have hz : b.val = 0 := by omega
    have heq : b = 0 := by simpa [hz] using (ZMod.natCast_zmod_val b).symm
    exact h.ne (congrArg (root (n := n)) heq.symm)
  have hval1 : (1 : ZMod n).val = 1 := by
    simpa only [Nat.cast_one] using
      (ZMod.val_natCast (n := n) 1).trans (Nat.mod_eq_of_lt (by omega))
  have hval2 : ((2 : ℕ) : ZMod n).val = 2 :=
    (ZMod.val_natCast (n := n) 2).trans (Nat.mod_eq_of_lt (by omega))
  have h1ne0 : (1 : ZMod n) ≠ 0 := by
    intro h0
    have := congrArg ZMod.val h0
    rw [hval1, ZMod.val_zero] at this
    omega
  have hsum : (∑ j : ZMod n, root j) = 0 := by
    have hmul : root (1 : ZMod n) * ∑ j : ZMod n, root j = ∑ j : ZMod n, root j := by
      rw [Finset.mul_sum]
      simp_rw [← root_add]
      exact Fintype.sum_equiv (Equiv.addLeft (1 : ZMod n)) _ _ (fun _ => rfl)
    have h1ne : root (1 : ZMod n) ≠ 1 := by
      rw [← root_zero (n := n)]
      exact fun he => h1ne0 (root_injective he)
    have hsub : (root (1 : ZMod n) - 1) * ∑ j : ZMod n, root j = 0 := by
      rw [sub_mul, one_mul, hmul, sub_self]
    exact (mul_eq_zero.mp hsub).resolve_left (sub_ne_zero.mpr h1ne)
  have hpos : 0 < c := by
    have hex : ∃ k : ZMod n, k ≠ 0 ∧ k ≠ b := by
      by_cases hb1 : b = 1
      · refine ⟨((2 : ℕ) : ZMod n), ?_, ?_⟩
        · intro h20
          have := congrArg ZMod.val h20
          rw [hval2, ZMod.val_zero] at this
          omega
        · intro h2b
          rw [hb1] at h2b
          have := congrArg ZMod.val h2b
          rw [hval2, hval1] at this
          omega
      · exact ⟨1, h1ne0, fun h1b => hb1 h1b.symm⟩
    obtain ⟨k, hk0, hkb⟩ := hex
    have hlk : l (root k) < c := by
      refine lt_of_le_of_ne (hle _ (mem_range_self k)) fun hkeq => ?_
      rcases huniq _ (mem_range_self k) hkeq with h0 | hb'
      · exact hk0 (root_injective h0)
      · exact hkb (root_injective hb')
    have hlt : (∑ j : ZMod n, l (root j)) < ∑ _j : ZMod n, c :=
      Finset.sum_lt_sum (fun j _ => hle _ (mem_range_self j)) ⟨k, Finset.mem_univ k, hlk⟩
    have hl0 : (∑ j : ZMod n, l (root j)) = 0 := by
      rw [← map_sum, hsum, map_zero]
    have hconst : (∑ _j : ZMod n, c) = (n : ℝ) * c := by
      rw [Finset.sum_const, Finset.card_univ, ZMod.card, nsmul_eq_mul]
    rw [hl0, hconst] at hlt
    have hn_r : (0 : ℝ) < (n : ℝ) := by positivity
    nlinarith
  let t : ℝ := 2 * Real.pi * (b.val / (n : ℝ))
  let s : ℝ := 2 * Real.pi * (1 / (n : ℝ))
  have ht0 : 0 < t := by dsimp [t]; positivity
  have htπ : t ≤ Real.pi := by
    have hbr : (2 : ℝ) * b.val ≤ (n : ℝ) := by exact_mod_cast hb
    have hd : (0 : ℝ) < (n : ℝ) := by positivity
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
  rw [h0, ← root_zero (n := n), hleft, zero_sub, Real.cos_neg, Real.sin_neg] at h₀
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
  have hroot : root (1 : ZMod n) = arc s := by
    rw [root_arc, hval1, Nat.cast_one]
  have hbound := hle _ (mem_range_self (1 : ZMod n))
  rw [hroot, hl s, him, mul_zero, add_zero] at hbound
  nlinarith [mul_lt_mul_of_pos_right hcomp hlpos]

private theorem polygon_adjacent (n : ℕ) [NeZero n] (hn : 3 ≤ n)
    (a b : ZMod n) (h : MaxPair (range (root : ZMod n → ℂ)) (root a) (root b)) :
    b - a = 1 ∨ b - a = -1 := by
  let j := b - a
  have normedge : MaxPair (range (root : ZMod n → ℂ)) (root (0 : ZMod n)) (root j) := by
    apply MaxPair.pull (rot a).toLinearEquiv.toLinearMap (rot a).injective
      (rot_maps a) (mem_range_self _) (mem_range_self _)
    change MaxPair _ (rot a (root (0 : ZMod n))) (rot a (root j))
    rw [rot_root, rot_root, add_zero, show a + j = b by dsimp [j]; abel]
    exact h
  by_cases hj : 2 * j.val ≤ n
  · exact Or.inl (polygon_forward n hn j hj normedge)
  · have hj0 : j ≠ 0 := by
      intro he
      rw [he, ZMod.val_zero] at hj
      omega
    letI : NeZero j := ⟨hj0⟩
    have hnegval : (-j).val = n - j.val := ZMod.val_neg_of_ne_zero j
    have href : MaxPair (range (root : ZMod n → ℂ)) (root (0 : ZMod n)) (root (-j)) := by
      apply MaxPair.pull (T := range (root : ZMod n → ℂ))
        reflect.toLinearEquiv.toLinearMap reflect.injective
        (fun z hz => reflect_preserves (n := n) ▸ mem_image_of_mem reflect hz)
        (mem_range_self _) (mem_range_self _)
      change MaxPair _ (reflect (root (0 : ZMod n))) (reflect (root (-j)))
      simpa only [reflect_root, neg_zero, neg_neg] using normedge
    have h1 := polygon_forward n hn (-j) (by rw [hnegval]; omega) href
    exact Or.inr (neg_eq_iff_eq_neg.mp h1)

private theorem poly_edge_move (n : ℕ) [NeZero n] (hn : 3 ≤ n)
    (a b c d : ZMod n) (h₁ : MaxPair (range (root : ZMod n → ℂ)) (root a) (root b))
    (h₂ : MaxPair (range (root : ZMod n → ℂ)) (root c) (root d)) :
    ∃ g, Preserves (range (root : ZMod n → ℂ)) g ∧
      g (root a) = root c ∧ g (root b) = root d := by
  have canonical (x y : ZMod n) (h : MaxPair (range (root : ZMod n → ℂ)) (root x) (root y)) :
      ∃ g, Preserves (range (root : ZMod n → ℂ)) g ∧
        g (root (0 : ZMod n)) = root x ∧ g (root (1 : ZMod n)) = root y := by
    obtain hxy | hxy := polygon_adjacent n hn x y h
    · refine ⟨rot x, rot_preserves x, by rw [rot_root, add_zero], ?_⟩
      rw [rot_root, ← hxy, add_comm, sub_add_cancel]
    · refine ⟨reflect.trans (rot x), ?_, ?_, ?_⟩
      · exact preserves_trans reflect_preserves (rot_preserves x)
      · change rot x (reflect (root (0 : ZMod n))) = root x
        rw [reflect_root, neg_zero, rot_root, add_zero]
      · change rot x (reflect (root (1 : ZMod n))) = root y
        rw [reflect_root, rot_root, ← hxy, add_comm, sub_add_cancel]
  obtain ⟨g, hg, hga, hgb⟩ := canonical a b h₁
  obtain ⟨k, hk, hkc, hkd⟩ := canonical c d h₂
  refine ⟨g.symm.trans k, preserves_trans (preserves_symm hg) hk, ?_, ?_⟩
  · change k (g.symm (root a)) = root c
    rwa [← hga, LinearIsometryEquiv.symm_apply_apply]
  · change k (g.symm (root b)) = root d
    rwa [← hgb, LinearIsometryEquiv.symm_apply_apply]

private theorem poly_span (n : ℕ) [NeZero n] (hn : 3 ≤ n) :
    affineSpan ℝ (range (root : ZMod n → ℂ)) = ⊤ := by
  let W := (affineSpan ℝ (range (root : ZMod n → ℂ))).direction
  apply affine_top_of_direction ⟨root (0 : ZMod n), mem_range_self 0⟩
  let θ : ℝ := 2 * Real.pi / (n : ℝ)
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
  have hθ0 : 0 < θ := by dsimp [θ]; positivity
  have hθπ : θ < Real.pi := by
    have hn3 : (3 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    dsimp [θ]
    rw [div_lt_iff₀ hn_pos]
    nlinarith [Real.pi_pos]
  have hsin : 0 < Real.sin θ := Real.sin_pos_of_pos_of_lt_pi hθ0 hθπ
  have hcos : Real.cos θ < 1 := by
    rw [← Real.cos_zero]
    exact Real.cos_lt_cos_of_nonneg_of_le_pi le_rfl hθπ.le hθ0
  have hval1 : (1 : ZMod n).val = 1 := by
    simpa only [Nat.cast_one] using
      (ZMod.val_natCast (n := n) 1).trans (Nat.mod_eq_of_lt (by omega))
  have hr1 : root (1 : ZMod n) = arc θ := by
    rw [root_arc, hval1, Nat.cast_one]
    congr 1
    dsimp [θ]
    ring
  have hrm1 : root (-1 : ZMod n) = starRingEnd ℂ (arc θ) := by
    rw [← reflect_root (1 : ZMod n), hr1]
    rfl
  have hv1 : root (1 : ZMod n) - root (0 : ZMod n) ∈ W :=
    difference_mem (mem_range_self _) (mem_range_self _)
  have hv2 : root (-1 : ZMod n) - root (0 : ZMod n) ∈ W :=
    difference_mem (mem_range_self _) (mem_range_self _)
  have hadd : (root (1 : ZMod n) - root (0 : ZMod n)) +
      (root (-1 : ZMod n) - root (0 : ZMod n)) ∈ W := W.add_mem hv1 hv2
  have hsub : (root (1 : ZMod n) - root (0 : ZMod n)) -
      (root (-1 : ZMod n) - root (0 : ZMod n)) ∈ W := W.sub_mem hv1 hv2
  have hadd_eq : (root (1 : ZMod n) - root (0 : ZMod n)) +
      (root (-1 : ZMod n) - root (0 : ZMod n)) = ((2 * (Real.cos θ - 1) : ℝ) : ℂ) := by
    rw [hr1, hrm1, root_zero]
    apply Complex.ext
    · simp only [Complex.add_re, Complex.sub_re, Complex.one_re, Complex.conj_re,
        Complex.ofReal_re, arc, Complex.exp_ofReal_mul_I_re]
      ring
    · simp only [Complex.add_im, Complex.sub_im, Complex.one_im, Complex.conj_im,
        Complex.ofReal_im, arc, Complex.exp_ofReal_mul_I_im]
      ring
  have hsub_eq : (root (1 : ZMod n) - root (0 : ZMod n)) -
      (root (-1 : ZMod n) - root (0 : ZMod n)) = ((2 * Real.sin θ : ℝ) : ℂ) * I := by
    rw [hr1, hrm1, root_zero]
    apply Complex.ext
    · simp only [Complex.sub_re, Complex.one_re, Complex.conj_re, Complex.mul_re,
        Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im,
        arc, Complex.exp_ofReal_mul_I_re]
      ring
    · simp only [Complex.sub_im, Complex.one_im, Complex.conj_im, Complex.mul_im,
        Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im,
        arc, Complex.exp_ofReal_mul_I_im]
      ring
  rw [hadd_eq] at hadd
  rw [hsub_eq] at hsub
  refine top_unique fun z _ => ?_
  have hre_ne : 2 * (Real.cos θ - 1) ≠ 0 := by linarith
  have him_ne : 2 * Real.sin θ ≠ 0 := by linarith
  have hz : z = (z.re / (2 * (Real.cos θ - 1))) • ((2 * (Real.cos θ - 1) : ℝ) : ℂ) +
      (z.im / (2 * Real.sin θ)) • (((2 * Real.sin θ : ℝ) : ℂ) * I) := by
    apply Complex.ext
    · simp only [Complex.add_re, Complex.real_smul, Complex.mul_re, Complex.mul_im,
        Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im,
        mul_zero, zero_mul, sub_zero, add_zero, zero_add, mul_one]
      exact (div_mul_cancel₀ z.re hre_ne).symm
    · simp only [Complex.add_im, Complex.real_smul, Complex.mul_re, Complex.mul_im,
        Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im,
        mul_zero, zero_mul, sub_zero, add_zero, zero_add, mul_one]
      exact (div_mul_cancel₀ z.im him_ne).symm
  rw [hz]
  exact W.add_mem (W.smul_mem _ hadd) (W.smul_mem _ hsub)

private def complexIso : ℂ ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 2) where
  toLinearEquiv :=
    { toFun := fun z => WithLp.toLp 2 (![z.re, z.im] : Fin 2 → ℝ)
      invFun := fun x => ⟨x 0, x 1⟩
      left_inv := fun z => by apply Complex.ext <;> rfl
      right_inv := fun x => by
        apply PiLp.ext
        intro i
        fin_cases i <;> rfl
      map_add' := fun x y => by
        apply PiLp.ext
        intro i
        fin_cases i <;> rfl
      map_smul' := fun c x => by
        apply PiLp.ext
        intro i
        change (WithLp.toLp 2 (![(c • x).re, (c • x).im] : Fin 2 → ℝ)) i =
          (c • WithLp.toLp 2 (![x.re, x.im] : Fin 2 → ℝ)) i
        rw [PiLp.smul_apply, PiLp.toLp_apply, PiLp.toLp_apply, smul_eq_mul, Complex.real_smul]
        fin_cases i <;> simp }
  norm_map' := fun z => by
    change ‖WithLp.toLp 2 (![z.re, z.im] : Fin 2 → ℝ)‖ = ‖z‖
    rw [EuclideanSpace.norm_eq, Complex.norm_def, Complex.normSq_apply]
    simp [Fin.sum_univ_two, PiLp.toLp_apply, Real.norm_eq_abs, sq_abs, sq]

private theorem h2_proof : OMA.R_mo_307165_R1.H2 := by
  intro n hn
  letI : NeZero n := ⟨by omega⟩
  have hr : ∃ r : ℝ, ∀ a : ZMod n, ‖root a‖ = r := ⟨1, root_norm⟩
  let V := realize complexIso (root : ZMod n → ℂ) root_injective
  have hspec := realize_spec complexIso (root : ZMod n → ℂ) root_injective hr
    (poly_span n hn)
    (by rintro _ ⟨a, rfl⟩ _ ⟨b, rfl⟩; exact poly_vertex_move a b)
    (by rintro x y u v hxy huv
        obtain ⟨a, rfl⟩ := hxy.left_mem
        obtain ⟨b, rfl⟩ := hxy.right_mem
        obtain ⟨c, rfl⟩ := huv.left_mem
        obtain ⟨d, rfl⟩ := huv.right_mem
        exact poly_edge_move n hn a b c d hxy huv)
  have hv_range : vertices V = range (complexIso ∘ (root : ZMod n → ℂ)) := hspec.1
  have hfull : IsFullDim V := hspec.2.1
  have hvt : IsVertexTransitive V := hspec.2.2.1
  have het : IsEdgeTransitive V := hspec.2.2.2.1
  have hcard : (vertices V).ncard = n := by
    simpa [ZMod.card] using hspec.2.2.2.2
  have hroot_pt (a : ZMod n) :
      complexIso (root a) =
        WithLp.toLp 2 (![Real.cos (2 * Real.pi * (a.val : ℝ) / (n : ℝ)),
          Real.sin (2 * Real.pi * (a.val : ℝ) / (n : ℝ))] : Fin 2 → ℝ) := by
    have harg : 2 * Real.pi * ((a.val : ℝ) / (n : ℝ)) = 2 * Real.pi * (a.val : ℝ) / (n : ℝ) := by
      ring
    rw [root_arc, harg]
    apply PiLp.ext
    intro i
    fin_cases i
    · change (arc (2 * Real.pi * (a.val : ℝ) / (n : ℝ))).re = _
      rw [arc, Complex.exp_ofReal_mul_I_re]
      simp
    · change (arc (2 * Real.pi * (a.val : ℝ) / (n : ℝ))).im = _
      rw [arc, Complex.exp_ofReal_mul_I_im]
      simp
  have hv_eq : vertices V = Set.range (fun j : Fin n =>
      let t : ℝ := 2 * Real.pi * (j.val : ℝ) / (n : ℝ)
      WithLp.toLp 2 (![Real.cos t, Real.sin t] : Fin 2 → ℝ)) := by
    rw [hv_range]
    ext x
    constructor
    · rintro ⟨a, rfl⟩
      refine ⟨⟨a.val, ZMod.val_lt a⟩, ?_⟩
      exact (hroot_pt a).symm
    · rintro ⟨j, rfl⟩
      refine ⟨(j.val : ZMod n), ?_⟩
      change complexIso (root (j.val : ZMod n)) = _
      rw [hroot_pt, ZMod.val_natCast, Nat.mod_eq_of_lt j.isLt]
  exact ⟨V, hv_eq, hfull, hvt, het, hcard⟩

end Polygon

end

end Poly307165H2

theorem OMA.solution : OMA.R_mo_307165_R1.H2 :=
  Poly307165H2.h2_proof
