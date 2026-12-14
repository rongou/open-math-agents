import OMAStatements.S_mo_374010

/- Crux: ∃ a : ℕ → CurveClass 2,
    (∀ n : ℕ, geometricIntersection (a n) (a n) = 0) ∧
    ∀ m n : ℕ, m ≠ n → 0 < geometricIntersection (a m) (a n).
-/

open OMA.S_mo_374010
open CategoryTheory Topology
open scoped NNReal

namespace Mo374010Geometry

open Set
open scoped unitInterval

noncomputable section

abbrev Turn := AddCircle (1 : ℝ)

def turn : C(ℝ, Turn) := ⟨fun x => (x : Turn), AddCircle.continuous_mk' 1⟩

def turnOfInterval : C(unitInterval, Turn) :=
  ⟨fun t => turn t.val, turn.continuous.comp continuous_subtype_val⟩

lemma turn_end : turnOfInterval 0 = turnOfInterval 1 := by
  change ((0 : ℝ) : Turn) = ((1 : ℝ) : Turn)
  rw [AddCircle.coe_period, QuotientAddGroup.mk_zero]

lemma turnOfInterval_surjective : Function.Surjective turnOfInterval := by
  intro x
  have h : x ∈ ((↑) : ℝ → Turn) '' Set.Icc (0 : ℝ) (0 + 1) := by
    rw [AddCircle.coe_image_Icc_eq]
    exact Set.mem_univ _
  obtain ⟨y, hy, rfl⟩ := h
  exact ⟨⟨y, by simpa [unitInterval] using hy⟩, rfl⟩

lemma turn_fiber {x y : unitInterval} (h : turnOfInterval x = turnOfInterval y) :
    x = y ∨ (x = 0 ∧ y = 1) ∨ (x = 1 ∧ y = 0) := by
  have hx0 : 0 ≤ x.val := x.property.1
  have hx1 : x.val ≤ 1 := x.property.2
  have hy0 : 0 ≤ y.val := y.property.1
  have hy1 : y.val ≤ 1 := y.property.2
  have hz : ((x.val - y.val : ℝ) : Turn) = 0 := by
    rw [AddCircle.coe_sub, sub_eq_zero]
    exact h
  obtain ⟨n, hn⟩ := (AddCircle.coe_eq_zero_iff (p := (1 : ℝ))).mp hz
  have hn' : (n : ℝ) = x.val - y.val := by simpa [zsmul_eq_mul] using hn
  have hmin : (-1 : ℝ) ≤ n := by linarith
  have hmax : (n : ℝ) ≤ 1 := by linarith
  have hnlo : -1 ≤ n := by exact_mod_cast hmin
  have hnhi : n ≤ 1 := by exact_mod_cast hmax
  interval_cases n
  · right; left
    norm_num at hn'
    exact ⟨Subtype.ext (by change x.val = 0; linarith),
      Subtype.ext (by change y.val = 1; linarith)⟩
  · left
    norm_num at hn'
    exact Subtype.ext (by linarith)
  · right; right
    norm_num at hn'
    exact ⟨Subtype.ext (by change x.val = 1; linarith),
      Subtype.ext (by change y.val = 0; linarith)⟩

theorem turnQuotient : IsQuotientMap turnOfInterval :=
  IsQuotientMap.of_surjective_continuous turnOfInterval_surjective turnOfInterval.continuous

lemma turnLoopFactors {X : Type*} [TopologicalSpace X] (f : C(unitInterval, X))
    (hf : f 0 = f 1) : Function.FactorsThrough f turnOfInterval := by
  intro x y h
  rcases turn_fiber h with rfl | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  exacts [rfl, hf, hf.symm]

def turnLoop {X : Type*} [TopologicalSpace X] (f : C(unitInterval, X)) (hf : f 0 = f 1) :
    C(Turn, X) := turnQuotient.lift f (turnLoopFactors f hf)

@[simp] lemma turnLoop_apply {X : Type*} [TopologicalSpace X] (f : C(unitInterval, X))
    (hf : f 0 = f 1) (t : unitInterval) : turnLoop f hf (turnOfInterval t) = f t :=
  DFunLike.congr_fun (turnQuotient.lift_comp f (turnLoopFactors f hf)) t

lemma turn_winding_homotopic {f₀ f₁ : C(Turn, Turn)} (H : f₀.Homotopy f₁)
    {L₀ L₁ : C(unitInterval, ℝ)}
    (h₀ : ∀ t, turn (L₀ t) = f₀ (turnOfInterval t))
    (h₁ : ∀ t, turn (L₁ t) = f₁ (turnOfInterval t)) :
    L₀ 1 - L₀ 0 = L₁ 1 - L₁ 0 := by
  let cov : IsCoveringMap (fun t : ℝ => (t : Turn)) := AddCircle.isCoveringMap_coe 1
  let H' : C(unitInterval × unitInterval, Turn) := H.toContinuousMap.comp
    ⟨fun z => (z.1, turnOfInterval z.2), continuous_fst.prodMk
      (turnOfInterval.continuous.comp continuous_snd)⟩
  have hstart (t : unitInterval) : H' (0, t) = turn (L₀ t) :=
    (H.apply_zero _).trans (h₀ t).symm
  let F := cov.liftHomotopy H' L₀ hstart
  have hF (t s : unitInterval) : turn (F (t, s)) = H (t, turnOfInterval s) :=
    congr_fun (cov.liftHomotopy_lifts H' L₀ hstart) (t, s)
  have hdiff (t : unitInterval) : turn (F (t, 1) - F (t, 0)) = 0 := by
    change ((F (t, 1) - F (t, 0) : ℝ) : Turn) = 0
    rw [AddCircle.coe_sub, sub_eq_zero]
    change turn (F (t, 1)) = turn (F (t, 0))
    rw [hF, hF, turn_end]
  have heq := cov.const_of_comp (g := fun t => F (t, 1) - F (t, 0))
    ((F.continuous.comp (continuous_id.prodMk continuous_const)).sub
      (F.continuous.comp (continuous_id.prodMk continuous_const)))
    (fun t s => (hdiff t).trans (hdiff s).symm) 0 1
  change F (0, 1) - F (0, 0) = F (1, 1) - F (1, 0) at heq
  rw [show F (0, 1) = L₀ 1 from cov.liftHomotopy_zero H' L₀ hstart 1,
    show F (0, 0) = L₀ 0 from cov.liftHomotopy_zero H' L₀ hstart 0] at heq
  have hdiff' (t : unitInterval) : turn (F (1, t) - L₁ t) = 0 := by
    change ((F (1, t) - L₁ t : ℝ) : Turn) = 0
    rw [AddCircle.coe_sub, sub_eq_zero]
    change turn (F (1, t)) = turn (L₁ t)
    rw [hF, H.apply_one, h₁]
  have heq' := cov.const_of_comp (g := fun t => F (1, t) - L₁ t)
    ((F.continuous.comp (continuous_const.prodMk continuous_id)).sub L₁.continuous)
    (fun t s => (hdiff' t).trans (hdiff' s).symm) 0 1
  linarith

lemma turn_id_not_null (x : Turn) :
    ¬ (ContinuousMap.id Turn).Homotopic (ContinuousMap.const Turn x) := by
  rintro ⟨H⟩
  obtain ⟨y, hy⟩ := turnOfInterval_surjective x
  have h := turn_winding_homotopic H (L₀ := ⟨Subtype.val, continuous_subtype_val⟩)
    (L₁ := ContinuousMap.const _ y.val) (fun _ => rfl) (fun _ => hy)
  change (1 : ℝ) - 0 = y.val - y.val at h
  linarith

abbrev turnCircle : Turn ≃ₜ Circle := AddCircle.homeomorphCircle one_ne_zero

def boundaryDisk : C(Turn, Disk) where
  toFun t := ⟨(turnCircle t : ℂ), by
    rw [Metric.mem_closedBall, dist_zero_right, Circle.norm_coe]⟩
  continuous_toFun := (continuous_subtype_val.comp turnCircle.continuous).subtype_mk (fun t => by
    change dist (turnCircle t : ℂ) 0 ≤ 1
    rw [dist_zero_right, Circle.norm_coe])

lemma boundaryDisk_injective : Function.Injective boundaryDisk := by
  intro x y h
  exact turnCircle.injective (Subtype.ext (congrArg (fun d : Disk => d.val) h))

lemma edgePoint_turn (e : ℕ) (t : unitInterval) :
    edgePoint 2 e t = boundaryDisk (turn (((e : ℝ) + t.val) / 8)) := by
  apply Subtype.ext
  change (Circle.exp (2 * Real.pi * ((e : ℝ) + t.val) / ((4 : ℝ) * ((2 : ℕ) : ℝ))) : ℂ) =
    (turnCircle ((((e : ℝ) + t.val) / 8 : ℝ) : Turn) : ℂ)
  rw [AddCircle.homeomorphCircle_apply, AddCircle.toCircle_apply_mk]
  apply congrArg (fun r : ℝ => (Circle.exp r : ℂ))
  norm_num
  ring

lemma boundaryDisk_norm (t : Turn) : ‖(boundaryDisk t).val‖ = 1 := Circle.norm_coe _

def clampOne (t : ℝ) : ℝ := min 1 (max 0 t)

def height (t : ℝ) : ℝ := clampOne (8*t-1) - clampOne (8*t-3)

def boundaryHeightInterval : C(unitInterval, ℝ) := ⟨fun t => height t.val, by
  unfold height clampOne
  fun_prop⟩

def boundaryHeight : C(Turn, ℝ) := turnLoop boundaryHeightInterval (by
  change height 0 = height 1
  norm_num [height, clampOne])

lemma boundaryHeight_edge (e : ℕ) (he : e ≤ 7) (t : unitInterval) :
    boundaryHeight (turn (((e : ℝ) + t.val) / 8)) =
    clampOne ((e : ℝ) + t.val - 1) - clampOne ((e : ℝ) + t.val - 3) := by
  let s : unitInterval := ⟨((e : ℝ) + t.val) / 8, by
    have h0 : 0 ≤ t.val := t.property.1
    have h1 : t.val ≤ 1 := t.property.2
    have he0 : 0 ≤ (e : ℝ) := Nat.cast_nonneg e
    have he1 : (e : ℝ) ≤ 7 := by exact_mod_cast he
    constructor <;> linarith⟩
  change boundaryHeight (turnOfInterval s) = _
  rw [boundaryHeight, turnLoop_apply]
  change height (((e : ℝ) + t.val) / 8) = _
  unfold height
  congr 2 <;> ring

lemma height_eq (t : unitInterval) :
    clampOne (t.val - 1) - clampOne (t.val - 3) = 0 ∧
    clampOne t.val - clampOne (t.val - 2) = t.val ∧
    clampOne (1 + t.val) - clampOne (t.val - 1) = 1 ∧
    clampOne (2 + t.val) - clampOne t.val = 1 - t.val ∧
    ∀ a : ℝ, 4 ≤ a → clampOne (a + t.val - 1) - clampOne (a + t.val - 3) = 0 := by
  have h0 : 0 ≤ t.val := t.property.1
  have h1 : t.val ≤ 1 := t.property.2
  have z {x : ℝ} (hx : x ≤ 0) : clampOne x = 0 := by
    rw [clampOne, max_eq_left hx, min_eq_right (by norm_num)]
  have o {x : ℝ} (hx : 1 ≤ x) : clampOne x = 1 := by
    rw [clampOne, max_eq_right (by linarith), min_eq_left hx]
  have hm : clampOne t.val = t.val := by rw [clampOne, max_eq_right h0, min_eq_right h1]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [z (by linarith), z (by linarith), sub_self]
  · rw [hm, z (by linarith), sub_zero]
  · rw [o (by linarith), z (by linarith), sub_zero]
  · rw [o (by linarith), hm]
  · intro a ha
    rw [o (by linarith), o (by linarith), sub_self]

lemma boundaryHeight_vals (t : unitInterval) :
    boundaryHeight (turn (t.val / 8)) = 0 ∧
    boundaryHeight (turn ((1 + t.val) / 8)) = t.val ∧
    boundaryHeight (turn ((2 + t.val) / 8)) = 1 ∧
    boundaryHeight (turn ((3 + t.val) / 8)) = 1 - t.val ∧
    ∀ e : ℕ, 4 ≤ e → e ≤ 7 → boundaryHeight (turn (((e : ℝ) + t.val) / 8)) = 0 := by
  obtain ⟨h0,h1,h2,h3,h4⟩ := height_eq t
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · simpa using (boundaryHeight_edge 0 (by decide) t).trans (by simpa using h0)
  · simpa only [Nat.cast_one, add_sub_cancel_left, show 1 + t.val - 3 = t.val - 2 by ring] using
      (boundaryHeight_edge 1 (by decide) t).trans (by simpa only [Nat.cast_one,
        add_sub_cancel_left, show 1 + t.val - 3 = t.val - 2 by ring] using h1)
  · rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, boundaryHeight_edge 2 (by decide)]
    push_cast
    convert h2 using 2 <;> congr 1 <;> ring
  · rw [show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, boundaryHeight_edge 3 (by decide)]
    push_cast
    convert h3 using 2 <;> congr 1 <;> ring
  · intro e he he'
    exact (boundaryHeight_edge e he' t).trans (h4 _ (by exact_mod_cast he))

def otherEnd (s : unitInterval) : unitInterval :=
  ⟨1 - s.val, sub_nonneg.mpr s.property.2, sub_le_self _ s.property.1⟩

def chord (x y : Disk) : C(unitInterval, Disk) :=
  ⟨fun t => ⟨(1 - t.val) • x.val + t.val • y.val,
    convex_closedBall (0 : ℂ) 1 x.property y.property
      (sub_nonneg.mpr t.property.2) t.property.1 (sub_add_cancel _ _)⟩,
    (by fun_prop : Continuous fun t : unitInterval => (1 - t.val) • x.val + t.val • y.val).subtype_mk _⟩

@[simp] lemma chord_zero (x y : Disk) : chord x y 0 = x := by
  apply Subtype.ext
  change (1 - (0 : ℝ)) • x.val + (0 : ℝ) • y.val = x.val
  simp

@[simp] lemma chord_one (x y : Disk) : chord x y 1 = y := by
  apply Subtype.ext
  change (1 - (1 : ℝ)) • x.val + (1 : ℝ) • y.val = y.val
  simp

lemma chord_open {x y : Disk} (hxy : x ≠ y) {t : unitInterval}
    (h0 : 0 < t.val) (h1 : t.val < 1) : ‖(chord x y t).val‖ < 1 := by
  have h := combo_mem_ball_of_ne x.property y.property (fun h => hxy (Subtype.ext h))
    (sub_pos.mpr h1) h0 (sub_add_cancel _ _)
  simpa [Metric.mem_ball, dist_zero_right, chord] using h

lemma chord_injective {x y : Disk} (hxy : x ≠ y) : Function.Injective (chord x y) := by
  intro t s h
  have heq := congrArg (fun z : Disk => z.val) h
  change (1 - t.val) • x.val + t.val • y.val = (1 - s.val) • x.val + s.val • y.val at heq
  have hzero : (t.val - s.val) • (y.val - x.val) = 0 := by
    calc
      _ = ((1 - t.val) • x.val + t.val • y.val) -
          ((1 - s.val) • x.val + s.val • y.val) := by module
      _ = 0 := sub_eq_zero.mpr heq
  exact Subtype.ext ((smul_eq_zero.mp hzero).resolve_right (sub_ne_zero.mpr fun h =>
    hxy (Subtype.ext h.symm)) |> sub_eq_zero.mp)

lemma exist_extension_on_ranges
    {A B D : Type*} [TopologicalSpace A] [TopologicalSpace B] [TopologicalSpace D]
    [CompactSpace A] [CompactSpace B] [T2Space D] [NormalSpace D]
    (a : C(A,D)) (b : C(B,D)) (u : C(A,ℝ)) (v : C(B,ℝ))
    (ha : Function.Injective a) (hb : Function.Injective b)
    (hab : ∀ x y, a x = b y → u x = v y) :
    ∃ w : C(D,ℝ), w.comp a = u ∧ w.comp b = v := by
  let m : C(A ⊕ B, D) := ⟨Sum.elim a b, a.continuous.sumElim b.continuous⟩
  let n : C(A ⊕ B, ℝ) := ⟨Sum.elim u v, u.continuous.sumElim v.continuous⟩
  let q : C(A ⊕ B, Set.range m) :=
    ⟨fun z => ⟨m z, z, rfl⟩, m.continuous.subtype_mk (fun z => ⟨z, rfl⟩)⟩
  have hq : IsQuotientMap q := .of_surjective_continuous
    (fun ⟨_, x, hx⟩ => ⟨x, Subtype.ext hx⟩) q.continuous
  have hfac : Function.FactorsThrough n q := by
    intro x y e
    have he : m x = m y := congrArg (fun z : Set.range m => z.val) e
    rcases x with x | x <;> rcases y with y | y
    · exact congrArg u (ha he)
    · exact hab _ _ he
    · exact (hab _ _ he.symm).symm
    · exact congrArg v (hb he)
  let w₀ := hq.lift n hfac
  obtain ⟨w, hw⟩ := w₀.exists_restrict_eq (isCompact_range m.continuous).isClosed
  have hcomp (z : A ⊕ B) : w (m z) = n z := by
    have hwz := DFunLike.congr_fun hw (q z)
    have hw₀ := DFunLike.congr_fun (hq.lift_comp n hfac) z
    exact hwz.trans hw₀
  exact ⟨w, ContinuousMap.ext fun x => hcomp (Sum.inl x),
    ContinuousMap.ext fun x => hcomp (Sum.inr x)⟩

lemma firstEnds_ne (s : unitInterval) : edgePoint 2 0 s ≠ edgePoint 2 2 (otherEnd s) := by
  intro h
  have hs0 : 0 ≤ s.val := s.property.1
  have hs1 : s.val ≤ 1 := s.property.2
  let x : unitInterval := ⟨s.val / 8, by constructor <;> linarith⟩
  let y : unitInterval := ⟨(3 - s.val) / 8, by constructor <;> linarith⟩
  rw [edgePoint_turn, edgePoint_turn] at h
  have ht := boundaryDisk_injective h
  have ht' : turnOfInterval x = turnOfInterval y := by
    convert ht using 1 <;> simp [turnOfInterval, x, y, otherEnd] <;> congr 2 <;> ring
  rcases turn_fiber ht' with hxy | ⟨_, hy⟩ | ⟨hx, _⟩
  · have he := congrArg (fun z : unitInterval => z.val) hxy
    change s.val / 8 = (3 - s.val) / 8 at he
    linarith
  · have he := congrArg (fun z : unitInterval => z.val) hy
    change (3 - s.val) / 8 = 1 at he
    linarith
  · have he := congrArg (fun z : unitInterval => z.val) hx
    change s.val / 8 = 1 at he
    linarith

lemma firstChord_height (s : unitInterval) :
    ∃ w : C(Disk, ℝ), w.comp boundaryDisk = boundaryHeight ∧
      w.comp (chord (edgePoint 2 0 s) (edgePoint 2 2 (otherEnd s))) =
        ⟨Subtype.val, continuous_subtype_val⟩ := by
  let x := edgePoint 2 0 s
  let y := edgePoint 2 2 (otherEnd s)
  refine exist_extension_on_ranges boundaryDisk (chord x y) boundaryHeight
    ⟨Subtype.val, continuous_subtype_val⟩ boundaryDisk_injective
    (chord_injective (firstEnds_ne s)) ?_
  intro u t hut
  change boundaryHeight u = t.val
  have ht0 : 0 ≤ t.val := t.property.1
  have ht1 : t.val ≤ 1 := t.property.2
  have ht : t.val = 0 ∨ t.val = 1 := by
    by_contra! he
    have h := chord_open (firstEnds_ne s) (lt_of_le_of_ne ht0 he.1.symm)
      (lt_of_le_of_ne ht1 he.2)
    change ‖(chord x y t).val‖ < 1 at h
    rw [← hut, boundaryDisk_norm] at h
    exact (lt_irrefl _ h)
  rcases ht with ht | ht
  · have ht' : t = 0 := Subtype.ext ht
    subst t
    rw [chord_zero] at hut
    change boundaryDisk u = edgePoint 2 0 s at hut
    rw [edgePoint_turn] at hut
    rw [boundaryDisk_injective hut]
    simpa using (boundaryHeight_vals s).1
  · have ht' : t = 1 := Subtype.ext ht
    subst t
    rw [chord_one] at hut
    change boundaryDisk u = edgePoint 2 2 (otherEnd s) at hut
    rw [edgePoint_turn] at hut
    rw [boundaryDisk_injective hut]
    simpa using (boundaryHeight_vals (otherEnd s)).2.2.1

lemma boundaryHeight_glues {w : C(Disk, ℝ)} (hw : w.comp boundaryDisk = boundaryHeight)
    {x y : Disk} (hxy : edgeGluing 2 x y) : turn (w x) = turn (w y) := by
  obtain ⟨i, j, t, u, htu, rfl, rfl⟩ := hxy
  rw [edgePoint_turn, edgePoint_turn]
  change turn ((w.comp boundaryDisk) _) = turn ((w.comp boundaryDisk) _)
  rw [hw]
  revert i j
  intro i j
  fin_cases i <;> fin_cases j <;> norm_num
  · rw [(boundaryHeight_vals t).1, (boundaryHeight_vals u).2.2.1]
    exact turn_end
  · rw [(boundaryHeight_vals t).2.1, (boundaryHeight_vals u).2.2.2.1]
    exact congrArg turn (by linarith)
  · have hf := (boundaryHeight_vals t).2.2.2.2 4 (by decide) (by decide)
    have hg := (boundaryHeight_vals u).2.2.2.2 6 (by decide) (by decide)
    push_cast at hf hg
    rw [hf, hg]
  · have hf := (boundaryHeight_vals t).2.2.2.2 5 (by decide) (by decide)
    have hg := (boundaryHeight_vals u).2.2.2.2 7 (by decide) (by decide)
    push_cast at hf hg
    rw [hf, hg]

def surfaceMk : C(Disk, Surface 2) := ⟨Quot.mk _, continuous_quot_mk⟩

def firstChordPath (s : unitInterval) : C(unitInterval, Surface 2) :=
  surfaceMk.comp (chord (edgePoint 2 0 s) (edgePoint 2 2 (otherEnd s)))

lemma firstChordPath_ends (s : unitInterval) : firstChordPath s 0 = firstChordPath s 1 := by
  simp only [firstChordPath, ContinuousMap.comp_apply, chord_zero, chord_one]
  exact Quot.sound (⟨(0 : Fin 2), (0 : Fin 2), s, otherEnd s, by
    change s.val + (1 - s.val) = 1
    ring, rfl, rfl⟩ : edgeGluing 2 _ _)

def firstChordLoop (s : unitInterval) : C(Turn, Surface 2) :=
  turnLoop (firstChordPath s) (firstChordPath_ends s)

lemma firstChord_retraction (s : unitInterval) :
    ∃ P : C(Surface 2, Turn), P.comp (firstChordLoop s) = ContinuousMap.id _ := by
  obtain ⟨w, hw, hc⟩ := firstChord_height s
  have h (x y : Disk) : edgeGluing 2 x y → (turn.comp w) x = (turn.comp w) y :=
    boundaryHeight_glues hw
  let P : C(Surface 2, Turn) := ⟨Quot.lift (turn.comp w) h,
    continuous_quot_lift h (turn.comp w).continuous⟩
  refine ⟨P, ContinuousMap.ext ?_⟩
  intro z
  obtain ⟨t, rfl⟩ := turnOfInterval_surjective z
  change P (turnLoop (firstChordPath s) (firstChordPath_ends s) (turnOfInterval t)) = _
  rw [turnLoop_apply]
  change turn ((w.comp (chord (edgePoint 2 0 s) (edgePoint 2 2 (otherEnd s)))) t) =
    turnOfInterval t
  rw [hc]
  rfl

def firstChordCurve (s : unitInterval) : C(Circle, Surface 2) :=
  (firstChordLoop s).comp ⟨turnCircle.symm, turnCircle.symm.continuous⟩

lemma firstChord_simple (s : unitInterval) : IsEmbedding (firstChordCurve s) ∧
    Essential (firstChordCurve s) := by
  obtain ⟨P, hP⟩ := firstChord_retraction s
  have h := fun z => DFunLike.congr_fun hP z
  constructor
  · apply IsEmbedding.of_comp (firstChordCurve s).continuous P.continuous
    have he : P ∘ firstChordCurve s = turnCircle.symm := by
      funext z
      exact h (turnCircle.symm z)
    rw [he]
    exact turnCircle.symm.isEmbedding
  · rintro ⟨x, hx⟩
    let e : C(Turn, Circle) := ⟨turnCircle, turnCircle.continuous⟩
    have hh := (ContinuousMap.Homotopic.refl P).comp
      (hx.comp (ContinuousMap.Homotopic.refl e))
    apply turn_id_not_null (P x)
    convert hh using 1
    · ext z
      change z = P (firstChordLoop s (turnCircle.symm (turnCircle z)))
      rw [Homeomorph.symm_apply_apply]
      exact (h z).symm
    · ext z
      rfl

lemma edgePoint_inside_unique {e f : ℕ} (he : e ≤ 7) (hf : f ≤ 7)
    {t u : unitInterval} (h₀ : 0 < t.val) (h₁ : t.val < 1)
    (heq : edgePoint 2 e t = edgePoint 2 f u) : e = f ∧ t = u := by
  have hu₀ : 0 ≤ u.val := u.property.1
  have hu₁ : u.val ≤ 1 := u.property.2
  have he₀ : 0 ≤ (e : ℝ) := Nat.cast_nonneg _
  have hf₀ : 0 ≤ (f : ℝ) := Nat.cast_nonneg _
  have he₁ : (e : ℝ) ≤ 7 := by exact_mod_cast he
  have hf₁ : (f : ℝ) ≤ 7 := by exact_mod_cast hf
  let s : unitInterval := ⟨((e : ℝ) + t.val) / 8, by constructor <;> linarith⟩
  let v : unitInterval := ⟨((f : ℝ) + u.val) / 8, by constructor <;> linarith⟩
  rw [edgePoint_turn, edgePoint_turn] at heq
  have hh : turnOfInterval s = turnOfInterval v := boundaryDisk_injective heq
  rcases turn_fiber hh with h | ⟨h, _⟩ | ⟨h, _⟩
  · have h' := congrArg (fun z : unitInterval => z.val) h
    change ((e : ℝ) + t.val) / 8 = ((f : ℝ) + u.val) / 8 at h'
    have hₑ : e = f := by
      rcases lt_trichotomy e f with hlt | rfl | hgt
      · have hcast : (e : ℝ) + 1 ≤ f := by exact_mod_cast hlt
        linarith
      · rfl
      · have hcast : (f : ℝ) + 1 ≤ e := by exact_mod_cast hgt
        linarith
    subst f
    exact ⟨rfl, Subtype.ext (by linarith)⟩
  · have h' := congrArg (fun z : unitInterval => z.val) h
    change ((e : ℝ) + t.val) / 8 = 0 at h'
    linarith
  · have h' := congrArg (fun z : unitInterval => z.val) h
    change ((e : ℝ) + t.val) / 8 = 1 at h'
    linarith

def vertices : Set Disk :=
  {x | ∃ e ≤ 7, x = edgePoint 2 e 0 ∨ x = edgePoint 2 e 1}

lemma vertices_finite : vertices.Finite := by
  have hs : Set.Finite (Set.Iic (7 : ℕ)) := Set.finite_Iic _
  have hu := (hs.image (fun e => edgePoint 2 e 0)).union (hs.image (fun e => edgePoint 2 e 1))
  apply hu.subset
  rintro x ⟨e, he, h | h⟩
  · exact Or.inl ⟨e, he, h.symm⟩
  · exact Or.inr ⟨e, he, h.symm⟩

lemma edgePoint_mem_vertices_iff {e : ℕ} (he : e ≤ 7) (t : unitInterval) :
    edgePoint 2 e t ∈ vertices ↔ t = 0 ∨ t = 1 := by
  constructor
  · rintro ⟨f, hf, h | h⟩
    · by_contra! h'
      have h₀ : 0 < t.val := lt_of_le_of_ne t.property.1 (fun heq => h'.1 (Subtype.ext heq.symm))
      have h₁ : t.val < 1 := lt_of_le_of_ne t.property.2 (fun heq => h'.2 (Subtype.ext heq))
      exact h'.1 (edgePoint_inside_unique he hf h₀ h₁ h).2
    · by_contra! h'
      have h₀ : 0 < t.val := lt_of_le_of_ne t.property.1 (fun heq => h'.1 (Subtype.ext heq.symm))
      have h₁ : t.val < 1 := lt_of_le_of_ne t.property.2 (fun heq => h'.2 (Subtype.ext heq))
      exact h'.2 (edgePoint_inside_unique he hf h₀ h₁ h).2
  · rintro (rfl | rfl)
    · exact ⟨e, he, Or.inl rfl⟩
    · exact ⟨e, he, Or.inr rfl⟩

def partner (e : ℕ) : ℕ := if e % 4 < 2 then e + 2 else e - 2

lemma partner_low (i j : ℕ) (hj : j < 2) : partner (4*i+j) = 4*i+j+2 := by
  unfold partner
  rw [if_pos (by omega)]

lemma partner_high (i j : ℕ) (hj : j < 2) : partner (4*i+j+2) = 4*i+j := by
  unfold partner
  rw [if_neg (by omega)]
  omega

lemma partner_le {e : ℕ} (he : e ≤ 7) : partner e ≤ 7 := by
  unfold partner
  split <;> omega

abbrev adjacent (x y : Disk) : Prop := edgeGluing 2 x y ∨ edgeGluing 2 y x

lemma adjacent_endpoints {x y : Disk} (h : adjacent x y) :
    ∃ e ≤ 7, ∃ t : unitInterval, x = edgePoint 2 e t ∧ y = edgePoint 2 (partner e) (otherEnd t) := by
  rcases h with ⟨i,j,s,t,hst,rfl,rfl⟩ | ⟨i,j,s,t,hst,rfl,rfl⟩
  · refine ⟨4*i.val+j.val, by have := i.isLt; have := j.isLt; omega, s, rfl, ?_⟩
    rw [partner_low _ _ j.isLt]
    have h : t = otherEnd s := Subtype.ext (by change t.val = 1 - s.val; linarith)
    rw [← h]
  · refine ⟨4*i.val+j.val+2, by have := i.isLt; have := j.isLt; omega, t, rfl, ?_⟩
    rw [partner_high _ _ j.isLt]
    have h : s = otherEnd t := Subtype.ext (by change s.val = 1 - t.val; linarith)
    rw [← h]

lemma adjacency_preserves_vertices {x y : Disk} (h : adjacent x y) (hx : x ∈ vertices) :
    y ∈ vertices := by
  obtain ⟨e, he, t, rfl, rfl⟩ := adjacent_endpoints h
  apply (edgePoint_mem_vertices_iff (partner_le he) _).mpr
  rcases (edgePoint_mem_vertices_iff he t).mp hx with rfl | rfl
  · exact Or.inr (Subtype.ext (by norm_num [otherEnd]))
  · exact Or.inl (Subtype.ext (by norm_num [otherEnd]))

lemma adjacency_unique_at_nonvertex {x y z : Disk} (hx : x ∉ vertices)
    (hy : adjacent x y) (hz : adjacent x z) : y = z := by
  obtain ⟨e, he, t, rfl, rfl⟩ := adjacent_endpoints hy
  obtain ⟨f, hf, u, h, rfl⟩ := adjacent_endpoints hz
  have hn : ¬ (t = 0 ∨ t = 1) := fun h' => hx ((edgePoint_mem_vertices_iff he t).mpr h')
  have h₀ : 0 < t.val := lt_of_le_of_ne t.property.1 (fun heq => hn (Or.inl (Subtype.ext heq.symm)))
  have h₁ : t.val < 1 := lt_of_le_of_ne t.property.2 (fun heq => hn (Or.inr (Subtype.ext heq)))
  obtain ⟨rfl, rfl⟩ := edgePoint_inside_unique he hf h₀ h₁ h
  rfl

lemma surfaceMk_eq_iff {x y : Disk} : surfaceMk x = surfaceMk y ↔
    x = y ∨ adjacent x y ∨ (x ∈ vertices ∧ y ∈ vertices ∧ surfaceMk x = surfaceMk y) := by
  let R (x y : Disk) := x = y ∨ adjacent x y ∨
    (x ∈ vertices ∧ y ∈ vertices ∧ surfaceMk x = surfaceMk y)
  have back (x y : Disk) (h : R x y) : surfaceMk x = surfaceMk y := by
    rcases h with rfl | h | ⟨_, _, h⟩
    · rfl
    · rcases h with h | h
      · exact Quot.sound h
      · exact (Quot.sound h).symm
    · exact h
  have hSymm : Symmetric R := by
    intro x y h
    rcases h with rfl | h | ⟨hx, hy, h⟩
    · exact Or.inl rfl
    · exact Or.inr (Or.inl h.symm)
    · exact Or.inr (Or.inr ⟨hy, hx, h.symm⟩)
  have hp (x y : Disk) (hx : x ∈ vertices) (h : R x y) : y ∈ vertices := by
    rcases h with rfl | h | h
    · exact hx
    · exact adjacency_preserves_vertices h hx
    · exact h.2.1
  refine ⟨?_, back x y⟩
  intro h
  have h' := Quot.eqvGen_exact (r := edgeGluing 2) h
  clear h
  change R x y
  induction h' with
  | rel _ _ h => exact Or.inr (Or.inl (Or.inl h))
  | refl _ => exact Or.inl rfl
  | symm _ _ _ ih => exact hSymm ih
  | trans a b c _ _ hab hbc =>
    by_cases hv : b ∈ vertices
    · exact Or.inr (Or.inr ⟨hp _ _ hv (hSymm hab), hp _ _ hv hbc,
        (back _ _ hab).trans (back _ _ hbc)⟩)
    · rcases hab with rfl | h₁ | h₁
      · exact hbc
      · rcases hbc with rfl | h₂ | h₂
        · exact Or.inr (Or.inl h₁)
        · exact Or.inl (adjacency_unique_at_nonvertex hv h₁.symm h₂)
        · exact (hv h₂.1).elim
      · exact (hv h₁.2.1).elim

lemma edgePoint_continuous (e : ℕ) : Continuous (edgePoint 2 e) := by
  rw [show edgePoint 2 e = _ from funext (edgePoint_turn e)]
  exact boundaryDisk.continuous.comp (turn.continuous.comp (by fun_prop))

lemma edgeGluing_closed : IsClosed {p : Disk × Disk | edgeGluing 2 p.1 p.2} := by
  let pair (i j : Fin 2) (t : unitInterval) : Disk × Disk :=
    (edgePoint 2 (4*i.val+j.val) t, edgePoint 2 (4*i.val+j.val+2) (otherEnd t))
  have hc (i j : Fin 2) : Continuous (pair i j) := by
    exact (edgePoint_continuous _).prodMk ((edgePoint_continuous _).comp
      ((continuous_const.sub continuous_subtype_val).subtype_mk (fun t => (otherEnd t).property)))
  have heq : {p : Disk × Disk | edgeGluing 2 p.1 p.2} = ⋃ i : Fin 2, ⋃ j : Fin 2, range (pair i j) := by
    ext ⟨x,y⟩
    simp only [mem_setOf_eq, mem_iUnion, mem_range]
    constructor
    · rintro ⟨i,j,t,u,htu,hx,hy⟩
      have hu : u = otherEnd t := Subtype.ext (by change u.val = 1 - t.val; linarith)
      exact ⟨i,j,t,Prod.ext hx.symm (by simpa only [pair, ← hu] using hy.symm)⟩
    · rintro ⟨i,j,t,h⟩
      refine ⟨i,j,t,otherEnd t,?_,(congrArg Prod.fst h).symm,(congrArg Prod.snd h).symm⟩
      change t.val + (1 - t.val) = 1
      ring
  rw [heq]
  exact isClosed_iUnion_of_finite fun i => isClosed_iUnion_of_finite fun j =>
    (isCompact_range (hc i j)).isClosed

lemma surfaceMk_closed_kernel : IsClosed {p : Disk × Disk | surfaceMk p.1 = surfaceMk p.2} := by
  have hver : IsClosed {p : Disk × Disk | p.1 ∈ vertices ∧ p.2 ∈ vertices ∧ surfaceMk p.1 = surfaceMk p.2} :=
    ((vertices_finite.prod vertices_finite).subset (fun _ h => ⟨h.1,h.2.1⟩)).isClosed
  have hu : {p : Disk × Disk | surfaceMk p.1 = surfaceMk p.2} =
      {p : Disk × Disk | p.1 = p.2} ∪
        (({p : Disk × Disk | edgeGluing 2 p.1 p.2} ∪ {p : Disk × Disk | edgeGluing 2 p.2 p.1}) ∪
          {p : Disk × Disk | p.1 ∈ vertices ∧ p.2 ∈ vertices ∧ surfaceMk p.1 = surfaceMk p.2}) := by
    ext p
    exact surfaceMk_eq_iff
  rw [hu]
  exact (isClosed_eq continuous_fst continuous_snd).union
    ((edgeGluing_closed.union (edgeGluing_closed.preimage continuous_swap)).union hver)

lemma surfaceMk_quotient : IsQuotientMap surfaceMk := isQuotientMap_quot_mk

lemma surfaceMk_closed : IsClosedMap surfaceMk := by
  intro s hs
  apply ((isQuotientMap_iff_isClosed.mp surfaceMk_quotient).2 _).mpr
  have h : surfaceMk ⁻¹' (surfaceMk '' s) =
      Prod.fst '' ({p : Disk × Disk | surfaceMk p.1 = surfaceMk p.2} ∩ (Set.univ ×ˢ s)) := by
    ext x
    constructor
    · rintro ⟨y, hy, hxy⟩
      exact ⟨(x,y), ⟨hxy.symm, Set.mem_univ _, hy⟩, rfl⟩
    · rintro ⟨⟨z,y⟩, ⟨hzy, _, hy⟩, rfl⟩
      exact ⟨y,hy,hzy.symm⟩
  rw [h]
  exact ((surfaceMk_closed_kernel.inter (isClosed_univ.prod hs)).isCompact.image continuous_fst).isClosed

lemma surfaceTwo_t2 : T2Space (Surface 2) := by
  constructor
  intro x y hxy
  obtain ⟨a,ha⟩ := surfaceMk_quotient.surjective x
  obtain ⟨b,hb⟩ := surfaceMk_quotient.surjective y
  have closed_fiber (z : Disk) : IsClosed (surfaceMk ⁻¹' {surfaceMk z}) :=
    surfaceMk_closed_kernel.preimage (continuous_id.prodMk continuous_const)
  obtain ⟨U,V,hU,hV,hUx,hVy,hUV⟩ := normal_separation (closed_fiber a) (closed_fiber b)
    (Set.disjoint_left.mpr (fun z h1 h2 => hxy (ha.symm.trans
      ((Set.mem_singleton_iff.mp h1).symm.trans ((Set.mem_singleton_iff.mp h2).trans hb)))))
  refine ⟨kernImage surfaceMk U, kernImage surfaceMk V,
    isClosedMap_iff_kernImage.mp surfaceMk_closed hU,
    isClosedMap_iff_kernImage.mp surfaceMk_closed hV, ?_, ?_, ?_⟩
  · rw [← ha]
    exact hUx
  · rw [← hb]
    exact hVy
  · refine Set.disjoint_left.mpr fun z hzU hzV => ?_
    obtain ⟨w,hw⟩ := surfaceMk_quotient.surjective z
    exact Set.disjoint_left.mp hUV (hzU (Set.mem_singleton_iff.mpr hw))
      (hzV (Set.mem_singleton_iff.mpr hw))

lemma edgePoint_norm (e : ℕ) (t : unitInterval) : ‖(edgePoint 2 e t).val‖ = 1 := by
  rw [edgePoint_turn, boundaryDisk_norm]

lemma surfaceMk_eq_of_interior {x y : Disk} (hx : ‖x.val‖ < 1)
    (h : surfaceMk x = surfaceMk y) : x = y := by
  rcases surfaceMk_eq_iff.mp h with h | ha | ⟨hv, _, _⟩
  · exact h
  · obtain ⟨e,_,t,rfl,_⟩ := adjacent_endpoints ha
    exact (hx.ne (edgePoint_norm e t)).elim
  · obtain ⟨e, _, hv | hv⟩ := hv <;>
      rw [hv, edgePoint_norm] at hx <;> exact (lt_irrefl _ hx).elim

def firstChordCoord (z : ℂ) : ℝ :=
  ((Circle.exp (-(3 * Real.pi / 8)) : ℂ) * z).re

lemma firstChordCoord_ends (s : unitInterval) :
    firstChordCoord (edgePoint 2 0 s).val = Real.cos (Real.pi * (3 - 2*s.val)/8) ∧
    firstChordCoord (edgePoint 2 2 (otherEnd s)).val =
      Real.cos (Real.pi * (3 - 2*s.val)/8) := by
  have h (e : ℕ) (t : unitInterval) : firstChordCoord (edgePoint 2 e t).val =
      Real.cos (-(3 * Real.pi / 8) + 2 * Real.pi * ((e : ℝ) + t.val) / 8) := by
    change ((Circle.exp (-(3 * Real.pi / 8)) : ℂ) *
      (Circle.exp (2 * Real.pi * ((e : ℝ) + t.val) / (4 * (2 : ℕ) : ℝ)) : ℂ)).re = _
    rw [← Circle.coe_mul, ← Circle.exp_add, Circle.coe_exp, Complex.exp_ofReal_mul_I_re]
    norm_num
  constructor
  · rw [h, ← Real.cos_neg]
    push_cast
    congr 1
    ring
  · rw [h]
    change Real.cos (-(3 * Real.pi / 8) + 2 * Real.pi * (2 + (1 - s.val)) / 8) = _
    congr 1
    ring

lemma firstChordCoord_chord (s t : unitInterval) :
    firstChordCoord (chord (edgePoint 2 0 s) (edgePoint 2 2 (otherEnd s)) t).val =
      Real.cos (Real.pi * (3 - 2*s.val)/8) := by
  let a := (edgePoint 2 0 s).val
  let b := (edgePoint 2 2 (otherEnd s)).val
  let c : ℂ := Circle.exp (-(3 * Real.pi / 8))
  change (c * ((1 - t.val) • a + t.val • b)).re = _
  rw [mul_add, Complex.add_re, mul_smul_comm, mul_smul_comm, Complex.smul_re, Complex.smul_re]
  change (1 - t.val) * firstChordCoord a + t.val * firstChordCoord b = _
  rw [(firstChordCoord_ends s).1, (firstChordCoord_ends s).2]
  ring

lemma firstChordCoords_ne {s u : unitInterval} (hsu : s ≠ u) :
    Real.cos (Real.pi * (3 - 2*s.val)/8) ≠ Real.cos (Real.pi * (3 - 2*u.val)/8) := by
  have bounds (x : unitInterval) : Real.pi * (3 - 2*x.val)/8 ∈ Icc 0 Real.pi := by
    constructor <;> nlinarith [x.property.1, x.property.2, Real.pi_pos,
      mul_nonneg Real.pi_pos.le x.property.1, mul_nonneg Real.pi_pos.le (sub_nonneg.mpr x.property.2)]
  intro hc
  have h := (Real.strictAntiOn_cos).injOn (bounds s) (bounds u) hc
  apply hsu
  apply Subtype.ext
  have hp : Real.pi ≠ 0 := Real.pi_ne_zero
  apply mul_left_cancel₀ hp
  linarith

lemma firstChordDisk_ne {s u : unitInterval} (hsu : s ≠ u) (t v : unitInterval) :
    chord (edgePoint 2 0 s) (edgePoint 2 2 (otherEnd s)) t ≠
    chord (edgePoint 2 0 u) (edgePoint 2 2 (otherEnd u)) v := by
  intro h
  apply firstChordCoords_ne hsu
  rw [← firstChordCoord_chord s t, ← firstChordCoord_chord u v, h]

lemma firstEdge_quot_ne {s u : unitInterval} (hs0 : 0 < s.val) (hs1 : s.val < 1)
    (hsu : s ≠ u) :
    surfaceMk (edgePoint 2 0 s) ≠ surfaceMk (edgePoint 2 0 u) := by
  intro h
  have hn : edgePoint 2 0 s ∉ vertices := by
    rw [edgePoint_mem_vertices_iff (by decide : 0 ≤ 7)]
    exact fun h => h.elim (fun he => hs0.ne' (congrArg Subtype.val he))
      (fun he => hs1.ne (congrArg Subtype.val he))
  rcases surfaceMk_eq_iff.mp h with he | ha | ⟨hv, _, _⟩
  · exact hsu (edgePoint_inside_unique (by decide) (by decide) hs0 hs1 he).2
  · obtain ⟨e, he, t, hx, hy⟩ := adjacent_endpoints ha
    obtain ⟨rfl,rfl⟩ := edgePoint_inside_unique (by decide) he hs0 hs1 hx
    have hy' : edgePoint 2 2 (otherEnd s) = edgePoint 2 0 u := hy.symm
    have h0 : 0 < (otherEnd s).val := sub_pos.mpr hs1
    have h1 : (otherEnd s).val < 1 := by change 1 - s.val < 1; linarith
    exact (by decide : (2 : ℕ) ≠ 0)
      (edgePoint_inside_unique (by decide) (by decide) h0 h1 hy').1
  · exact hn hv

lemma firstChordPaths_disjoint {s u : unitInterval} (hs0 : 0 < s.val) (hs1 : s.val < 1)
    (hsu : s ≠ u) : Disjoint (range (firstChordPath s)) (range (firstChordPath u)) := by
  refine Set.disjoint_left.mpr ?_
  rintro _ ⟨t,rfl⟩ ⟨v,hv⟩
  have endpoints (z : unitInterval) : z = 0 ∨ z = 1 ∨ (0 < z.val ∧ z.val < 1) := by
    by_cases h0 : z.val = 0
    · exact Or.inl (Subtype.ext h0)
    by_cases h1 : z.val = 1
    · exact Or.inr (Or.inl (Subtype.ext h1))
    exact Or.inr (Or.inr ⟨lt_of_le_of_ne z.property.1 (Ne.symm h0), lt_of_le_of_ne z.property.2 h1⟩)
  have atInterior (z w : unitInterval) (hw0 : 0 < w.val) (hw1 : w.val < 1)
      (hs : firstChordPath s z = firstChordPath u w) : False :=
    firstChordDisk_ne hsu z w
      (surfaceMk_eq_of_interior (chord_open (firstEnds_ne u) hw0 hw1) hs.symm).symm
  rcases endpoints t with rfl | rfl | ⟨ht0,ht1⟩
  · rcases endpoints v with rfl | rfl | ⟨hv0,hv1⟩
    · exact firstEdge_quot_ne hs0 hs1 hsu
        (by simpa only [firstChordPath, ContinuousMap.comp_apply, chord_zero] using hv.symm)
    · rw [← firstChordPath_ends] at hv
      exact firstEdge_quot_ne hs0 hs1 hsu
        (by simpa only [firstChordPath, ContinuousMap.comp_apply, chord_zero] using hv.symm)
    · exact atInterior 0 v hv0 hv1 hv.symm
  · rw [← firstChordPath_ends] at hv
    rcases endpoints v with rfl | rfl | ⟨hv0,hv1⟩
    · exact firstEdge_quot_ne hs0 hs1 hsu
        (by simpa only [firstChordPath, ContinuousMap.comp_apply, chord_zero] using hv.symm)
    · rw [← firstChordPath_ends u] at hv
      exact firstEdge_quot_ne hs0 hs1 hsu
        (by simpa only [firstChordPath, ContinuousMap.comp_apply, chord_zero] using hv.symm)
    · exact atInterior 0 v hv0 hv1 hv.symm
  · exact firstChordDisk_ne hsu t v
      (surfaceMk_eq_of_interior (chord_open (firstEnds_ne s) ht0 ht1) hv.symm)

def interpolate (s u t : unitInterval) : unitInterval :=
  ⟨(1 - t.val) * s.val + t.val * u.val,
    ⟨add_nonneg (mul_nonneg (sub_nonneg.mpr t.property.2) s.property.1)
        (mul_nonneg t.property.1 u.property.1),
    calc
      _ ≤ (1 - t.val) * 1 + t.val * 1 :=
        add_le_add (mul_le_mul_of_nonneg_left s.property.2 (sub_nonneg.mpr t.property.2))
          (mul_le_mul_of_nonneg_left u.property.2 t.property.1)
      _ = 1 := by ring⟩⟩

lemma interpolate_continuous (s u : unitInterval) : Continuous (interpolate s u) :=
  (by fun_prop : Continuous fun t : unitInterval => (1 - t.val) * s.val + t.val * u.val).subtype_mk _

lemma interpolate_zero (s u : unitInterval) : interpolate s u 0 = s := by
  apply Subtype.ext
  change (1 - 0) * s.val + 0 * u.val = s.val
  ring

lemma interpolate_one (s u : unitInterval) : interpolate s u 1 = u := by
  apply Subtype.ext
  change (1 - 1) * s.val + 1 * u.val = u.val
  ring

lemma chord_family_continuous {A : Type*} [TopologicalSpace A] {a b : A → Disk}
    (ha : Continuous a) (hb : Continuous b) :
    Continuous (fun p : A × unitInterval => chord (a p.1) (b p.1) p.2) := by
  have ha' : Continuous fun p : A × unitInterval => (a p.1).val :=
    continuous_subtype_val.comp (ha.comp continuous_fst)
  have hb' : Continuous fun p : A × unitInterval => (b p.1).val :=
    continuous_subtype_val.comp (hb.comp continuous_fst)
  have ht : Continuous fun p : A × unitInterval => p.2.val :=
    continuous_subtype_val.comp continuous_snd
  exact (((continuous_const.sub ht).smul ha').add (ht.smul hb')).subtype_mk _

lemma otherEnd_continuous : Continuous otherEnd :=
  (continuous_const.sub continuous_subtype_val).subtype_mk _

def firstChordFamily : C(unitInterval × unitInterval, Surface 2) :=
  ⟨fun p => firstChordPath p.1 p.2,
    surfaceMk.continuous.comp
      (chord_family_continuous (edgePoint_continuous 0)
        ((edgePoint_continuous 2).comp otherEnd_continuous))⟩

lemma turnLoop_family {X A : Type*} [TopologicalSpace X] [TopologicalSpace A]
    [CompactSpace A] [T2Space A]
    (F : C(A × unitInterval, X)) (hF : ∀ a, F (a, 0) = F (a, 1)) :
    ∃ G : C(A × Turn, X), ∀ a t, G (a, turnOfInterval t) = F (a, t) := by
  let q : C(A × unitInterval, A × Turn) :=
    ⟨fun p => (p.1, turnOfInterval p.2), continuous_fst.prodMk
      (turnOfInterval.continuous.comp continuous_snd)⟩
  have hq : IsQuotientMap q := by
    refine IsQuotientMap.of_surjective_continuous ?_ q.continuous
    rintro ⟨a,z⟩
    obtain ⟨t,rfl⟩ := turnOfInterval_surjective z
    exact ⟨(a,t),rfl⟩
  have h : Function.FactorsThrough F q := by
    rintro ⟨a,t⟩ ⟨b,w⟩ hw
    have hab : a = b := congrArg Prod.fst hw
    subst b
    have htw : turnOfInterval t = turnOfInterval w := congrArg Prod.snd hw
    rcases turn_fiber htw with rfl | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
    exacts [rfl, hF a, (hF a).symm]
  exact ⟨hq.lift F h, fun a t => DFunLike.congr_fun (hq.lift_comp F h) (a,t)⟩

lemma firstChordLoop_homotopic (s u : unitInterval) :
    (firstChordLoop s).Homotopic (firstChordLoop u) := by
  obtain ⟨G, hG⟩ := turnLoop_family firstChordFamily firstChordPath_ends
  let h : C(unitInterval × Turn, unitInterval × Turn) :=
    ⟨fun p => (interpolate s u p.1, p.2),
      ((interpolate_continuous s u).comp continuous_fst).prodMk continuous_snd⟩
  refine ⟨⟨G.comp h, ?_, ?_⟩⟩
  · intro z
    obtain ⟨t,rfl⟩ := turnOfInterval_surjective z
    change G (interpolate s u 0, turnOfInterval t) = firstChordLoop s (turnOfInterval t)
    rw [interpolate_zero, hG, firstChordLoop, turnLoop_apply]
    rfl
  · intro z
    obtain ⟨t,rfl⟩ := turnOfInterval_surjective z
    change G (interpolate s u 1, turnOfInterval t) = firstChordLoop u (turnOfInterval t)
    rw [interpolate_one, hG, firstChordLoop, turnLoop_apply]
    rfl

def firstSimpleCurve (s : unitInterval) : SimpleCurve 2 :=
  ⟨firstChordCurve s, firstChord_simple s⟩

lemma firstSimpleCurve_same (s u : unitInterval) : SameCurve (firstSimpleCurve s) (firstSimpleCurve u) := by
  use Homeomorph.refl Circle
  have h := (firstChordLoop_homotopic s u).comp
    (ContinuousMap.Homotopic.refl (⟨turnCircle.symm, turnCircle.symm.continuous⟩ : C(Circle, Turn)))
  change (firstChordCurve s).Homotopic ((firstChordCurve u).comp (ContinuousMap.id Circle))
  rw [ContinuousMap.comp_id]
  exact h

lemma firstSimpleCurve_image (s : unitInterval) :
    curveImage (firstSimpleCurve s) = range (firstChordPath s) := by
  ext x
  constructor
  · rintro ⟨z,rfl⟩
    obtain ⟨t,ht⟩ := turnOfInterval_surjective (turnCircle.symm z)
    refine ⟨t,?_⟩
    change firstChordPath s t = firstChordLoop s (turnCircle.symm z)
    rw [← ht, firstChordLoop, turnLoop_apply]
  · rintro ⟨t,rfl⟩
    refine ⟨turnCircle (turnOfInterval t), ?_⟩
    change firstChordLoop s (turnCircle.symm (turnCircle (turnOfInterval t))) = firstChordPath s t
    rw [Homeomorph.symm_apply_apply, firstChordLoop, turnLoop_apply]

lemma geometricIntersection_eq_zero_of_disjoint {g : ℕ} (c d : SimpleCurve g)
    (h : Disjoint (curveImage c) (curveImage d)) :
    geometricIntersection (curveClass c) (curveClass d) = 0 := by
  have he := Set.disjoint_iff_inter_eq_empty.mp h
  apply Nat.eq_zero_of_le_zero
  unfold geometricIntersection
  apply csInf_le (OrderBot.bddBelow _)
  exact ⟨c, d, rfl, rfl, by rw [he]; exact Set.finite_empty, by rw [he, Set.ncard_empty]⟩

lemma firstSimpleCurve_self_intersection {s u : unitInterval} (hs0 : 0 < s.val)
    (hs1 : s.val < 1) (hsu : s ≠ u) :
    geometricIntersection (curveClass (firstSimpleCurve s)) (curveClass (firstSimpleCurve s)) = 0 := by
  have hclass : curveClass (firstSimpleCurve s) = curveClass (firstSimpleCurve u) :=
    Quot.sound (firstSimpleCurve_same s u)
  nth_rw 2 [hclass]
  apply geometricIntersection_eq_zero_of_disjoint
  rw [firstSimpleCurve_image, firstSimpleCurve_image]
  exact firstChordPaths_disjoint hs0 hs1 hsu

open AffineSubspace in
lemma chord_mem_line (a b : Disk) (t : unitInterval) :
    (chord a b t).val ∈ line[ℝ, a.val, b.val] := by
  apply mem_affineSpan_pair_iff_exists_lineMap_eq.mpr
  exact ⟨t.val, by rw [AffineMap.lineMap_apply_module]; rfl⟩

open AffineSubspace in
lemma boundary_not_on_chord_line {a b c : Disk} (ha : ‖a.val‖ = 1) (hb : ‖b.val‖ = 1)
    (hc : ‖c.val‖ = 1) (hab : a ≠ b) (hca : c ≠ a) (hcb : c ≠ b) :
    c.val ∉ line[ℝ, a.val, b.val] := by
  intro h
  have hcol : Collinear ℝ ({a.val,c.val,b.val} : Set ℂ) := by
    rw [Set.insert_comm]
    exact collinear_insert_of_mem_affineSpan_pair h
  have hw : Wbtw ℝ a.val c.val b.val :=
    hcol.wbtw_of_dist_eq_of_dist_le (p := (0 : ℂ)) (r := 1) (by simpa only [dist_zero_right] using ha)
      (by simpa only [dist_zero_right] using hc.le)
      (by simpa only [dist_zero_right] using hb) (fun h => hab (Subtype.ext h))
  have hs : Sbtw ℝ a.val c.val b.val :=
    ⟨hw, fun h => hca (Subtype.ext h), fun h => hcb (Subtype.ext h)⟩
  have hf := hs.dist_lt_max_dist 0
  rw [dist_zero_right, dist_zero_right, dist_zero_right, ha, hb, hc, max_self] at hf
  exact (lt_irrefl _ hf)

open AffineSubspace in
lemma chord_common_subsingleton {a b c d : Disk} (ha : ‖a.val‖ = 1) (hb : ‖b.val‖ = 1)
    (hc : ‖c.val‖ = 1) (hab : a ≠ b) (hca : c ≠ a) (hcb : c ≠ b) :
    (range (chord a b) ∩ range (chord c d)).Subsingleton := by
  rintro p ⟨⟨p₁,rfl⟩,⟨p₂,hp⟩⟩ q ⟨⟨q₁,rfl⟩,⟨q₂,hq⟩⟩
  by_contra hpq
  have h₁ : (chord a b p₁).val ∈ line[ℝ, c.val, d.val] := by
    rw [← hp]
    exact chord_mem_line _ _ _
  have h₂ : (chord a b q₁).val ∈ line[ℝ, c.val, d.val] := by
    rw [← hq]
    exact chord_mem_line _ _ _
  have hne : (chord a b p₁).val ≠ (chord a b q₁).val := fun h => hpq (Subtype.ext h)
  have hline := (affineSpan_pair_eq_of_mem_of_mem_of_ne
      (chord_mem_line a b p₁) (chord_mem_line a b q₁) hne).symm.trans
    (affineSpan_pair_eq_of_mem_of_mem_of_ne h₁ h₂ hne)
  apply boundary_not_on_chord_line ha hb hc hab hca hcb
  rw [hline]
  exact left_mem_affineSpan_pair ℝ _ _

lemma endpoint_or_interior (z : unitInterval) :
    z = 0 ∨ z = 1 ∨ (0 < z.val ∧ z.val < 1) := by
  by_cases h0 : z.val = 0
  · exact Or.inl (Subtype.ext h0)
  by_cases h1 : z.val = 1
  · exact Or.inr (Or.inl (Subtype.ext h1))
  exact Or.inr (Or.inr ⟨lt_of_le_of_ne z.property.1 (Ne.symm h0),
    lt_of_le_of_ne z.property.2 h1⟩)

lemma chord_projected_finite_intersection {a b c d : Disk}
    (ha : ‖a.val‖ = 1) (hb : ‖b.val‖ = 1) (hc : ‖c.val‖ = 1)
    (hab : a ≠ b) (hca : c ≠ a) (hcb : c ≠ b) :
    (range (surfaceMk.comp (chord a b)) ∩ range (surfaceMk.comp (chord c d))).Finite := by
  have h := (chord_common_subsingleton (d := d) ha hb hc hab hca hcb).finite.image surfaceMk
  apply (h.union ((Set.finite_singleton (surfaceMk b)).insert (surfaceMk a))).subset
  rintro _ ⟨⟨t,rfl⟩,⟨u,hu⟩⟩
  rcases endpoint_or_interior t with rfl | rfl | ⟨ht0,ht1⟩
  · right
    change surfaceMk (chord a b 0) ∈ {surfaceMk a, surfaceMk b}
    rw [chord_zero]
    exact Set.mem_insert _ _
  · right
    change surfaceMk (chord a b 1) ∈ {surfaceMk a, surfaceMk b}
    rw [chord_one]
    exact Set.mem_insert_of_mem _ (Set.mem_singleton _)
  · left
    have htu := surfaceMk_eq_of_interior (chord_open hab ht0 ht1) hu.symm
    exact ⟨chord a b t, ⟨⟨t,rfl⟩,⟨u,htu.symm⟩⟩, rfl⟩

lemma geometricIntersection_pos_of_representatives {g : ℕ} {a b : CurveClass g}
    (hfinite : ∃ c d : SimpleCurve g, curveClass c = a ∧ curveClass d = b ∧
      (curveImage c ∩ curveImage d).Finite)
    (hmeet : ∀ c d : SimpleCurve g, curveClass c = a → curveClass d = b →
      (curveImage c ∩ curveImage d).Nonempty) :
    0 < geometricIntersection a b := by
  change 1 ≤ _
  unfold geometricIntersection
  apply le_csInf
  · obtain ⟨c,d,hc,hd,h⟩ := hfinite
    exact ⟨_, c, d, hc, hd, h, rfl⟩
  · rintro _ ⟨c,d,hc,hd,h,rfl⟩
    exact Nat.one_le_iff_ne_zero.mpr ((Set.ncard_pos h).mpr (hmeet c d hc hd)).ne'

def segmentTime {N : ℕ} [NeZero N] (p : Fin N × unitInterval) : unitInterval :=
  ⟨((p.1.val : ℝ) + p.2.val) / N, by
    have hN : 0 < (N : ℝ) := Nat.cast_pos.mpr (NeZero.pos N)
    have hi : (p.1.val : ℝ) + 1 ≤ N := by exact_mod_cast p.1.isLt
    exact ⟨div_nonneg (add_nonneg (Nat.cast_nonneg _) p.2.property.1) hN.le,
      (div_le_iff₀ hN).mpr (by linarith [p.2.property.2])⟩⟩

lemma segmentTime_continuous {N : ℕ} [NeZero N] : Continuous (@segmentTime N _) := by
  have h : Continuous fun p : Fin N × unitInterval => (p.1.val : ℝ) :=
    (continuous_of_discreteTopology (f := fun i : Fin N => (i.val : ℝ))).comp continuous_fst
  exact ((h.add (continuous_subtype_val.comp continuous_snd)).div_const _).subtype_mk _

def segmentTurn {N : ℕ} [NeZero N] : C(Fin N × unitInterval, Turn) :=
  ⟨fun p => turnOfInterval (segmentTime p), turnOfInterval.continuous.comp segmentTime_continuous⟩

def nextSegment {N : ℕ} [NeZero N] (i : Fin N) : Fin N :=
  ⟨(i.val + 1) % N, Nat.mod_lt _ (NeZero.pos N)⟩

lemma segmentTurn_next {N : ℕ} [NeZero N] (i : Fin N) :
    segmentTurn (i, 1) = segmentTurn (nextSegment i, 0) := by
  by_cases hi : i.val + 1 < N
  · have hn : (nextSegment i).val = i.val + 1 := Nat.mod_eq_of_lt hi
    change turnOfInterval (segmentTime (i, 1)) = turnOfInterval (segmentTime (nextSegment i, 0))
    congr 1
    apply Subtype.ext
    change ((i.val : ℝ) + 1) / N = (((nextSegment i).val : ℝ) + 0) / N
    rw [hn]
    push_cast
    ring
  · have he : i.val + 1 = N := by omega
    have he' : (i.val : ℝ) + 1 = N := by exact_mod_cast he
    have hn : (nextSegment i).val = 0 := by rw [nextSegment]; simp [he]
    change turnOfInterval (segmentTime (i, 1)) = turnOfInterval (segmentTime (nextSegment i, 0))
    rw [show segmentTime (i, 1) = 1 from Subtype.ext (by
      change ((i.val : ℝ) + 1) / N = 1
      rw [he', div_self (Nat.cast_ne_zero.mpr (NeZero.ne N))]),
      show segmentTime (nextSegment i, 0) = 0 from Subtype.ext (by
        change (((nextSegment i).val : ℝ) + 0) / N = 0
        simp [hn]), turn_end]

lemma segmentTime_surjective {N : ℕ} [NeZero N] : Function.Surjective (@segmentTime N _) := by
  intro t
  have hN : 0 < (N : ℝ) := Nat.cast_pos.mpr (NeZero.pos N)
  let x : ℝ := t.val * N
  have hx0 : 0 ≤ x := mul_nonneg t.property.1 hN.le
  have hxn : x ≤ N := by
    change t.val * ↑N ≤ ↑N
    simpa only [one_mul] using mul_le_mul_of_nonneg_right t.property.2 hN.le
  by_cases hx : x = N
  · have hi : N - 1 < N := by have := NeZero.pos N; omega
    have he : t.val = 1 := by
      change t.val * (N : ℝ) = N at hx
      exact mul_right_cancel₀ hN.ne' (by simpa only [one_mul] using hx)
    refine ⟨(⟨N - 1, hi⟩, 1), Subtype.ext ?_⟩
    change (((N - 1 : ℕ) : ℝ) + 1) / N = t.val
    rw [he, Nat.cast_sub (NeZero.pos N), Nat.cast_one, sub_add_cancel, div_self hN.ne']
  · let j : ℕ := ⌊x⌋₊
    have hj : j < N := by
      exact (Nat.floor_lt (ha := hx0)).mpr (lt_of_le_of_ne hxn hx)
    have hxj : (j : ℝ) ≤ x := Nat.floor_le hx0
    have hxj' : x < (j : ℝ) + 1 := Nat.lt_floor_add_one x
    let u : unitInterval := ⟨x - j, ⟨sub_nonneg.mpr hxj, by linarith⟩⟩
    refine ⟨(⟨j,hj⟩, u), Subtype.ext ?_⟩
    change ((j : ℝ) + (x - j)) / N = t.val
    rw [show (j : ℝ) + (x - j) = x by ring]
    exact (mul_div_cancel_right₀ t.val hN.ne')

lemma segmentTurn_surjective {N : ℕ} [NeZero N] : Function.Surjective (segmentTurn (N := N)) :=
  turnOfInterval_surjective.comp segmentTime_surjective

lemma segmentTurn_fiber {N : ℕ} [NeZero N] {i j : Fin N} {s t : unitInterval}
    (h : segmentTurn (i,s) = segmentTurn (j,t)) :
    (i = j ∧ s = t) ∨ (nextSegment i = j ∧ s = 1 ∧ t = 0) ∨
      (nextSegment j = i ∧ s = 0 ∧ t = 1) := by
  have hiN : (i.val : ℝ) + 1 ≤ N := by exact_mod_cast i.isLt
  have hjN : (j.val : ℝ) + 1 ≤ N := by exact_mod_cast j.isLt
  have hN : 0 < (N : ℝ) := Nat.cast_pos.mpr (NeZero.pos N)
  have hs := s.property
  have ht := t.property
  have hs0 := hs.1
  have hs1 := hs.2
  have ht0 := ht.1
  have ht1 := ht.2
  have hi0 : 0 ≤ (i.val : ℝ) := Nat.cast_nonneg _
  have hj0 : 0 ≤ (j.val : ℝ) := Nat.cast_nonneg _
  have frac (k : Fin N) (u : unitInterval) : (segmentTime (k,u)).val =
      ((k.val : ℝ) + u.val) / N := rfl
  have zero (k : Fin N) (u : unitInterval) (hz : segmentTime (k,u) = 0) :
      k.val = 0 ∧ u = 0 := by
    have hk : 0 ≤ (k.val : ℝ) := Nat.cast_nonneg _
    have hu := u.property.1
    have he := congrArg Subtype.val hz
    change ((k.val : ℝ) + u.val) / N = 0 at he
    rw [div_eq_iff hN.ne', zero_mul] at he
    exact ⟨by exact_mod_cast (show (k.val : ℝ) = 0 by linarith),
      Subtype.ext (by change u.val = 0; linarith)⟩
  have top (k : Fin N) (u : unitInterval) (hz : segmentTime (k,u) = 1) :
      k.val + 1 = N ∧ u = 1 := by
    have hk : (k.val : ℝ) + 1 ≤ N := by exact_mod_cast k.isLt
    have hu := u.property.2
    have he := congrArg Subtype.val hz
    change ((k.val : ℝ) + u.val) / N = 1 at he
    rw [div_eq_iff hN.ne', one_mul] at he
    exact ⟨by exact_mod_cast (show (k.val : ℝ) + 1 = N by linarith),
      Subtype.ext (by change u.val = 1; linarith)⟩
  change turnOfInterval (segmentTime (i,s)) = turnOfInterval (segmentTime (j,t)) at h
  rcases turn_fiber h with he | ⟨hiz,hjt⟩ | ⟨hit,hjz⟩
  · have he' := congrArg Subtype.val he
    rw [frac, frac] at he'
    have huv : (i.val : ℝ) + s.val = (j.val : ℝ) + t.val := (div_left_inj' hN.ne').mp he'
    rcases lt_trichotomy i.val j.val with hij | hij | hij
    · have hb : (i.val : ℝ) + 1 ≤ j.val := by exact_mod_cast hij
      have hj : i.val + 1 = j.val := by exact_mod_cast
        (show (i.val : ℝ) + 1 = j.val by linarith)
      have hn : nextSegment i = j := Fin.ext (by
        change (i.val + 1) % N = j.val
        rw [hj, Nat.mod_eq_of_lt j.isLt])
      exact Or.inr (Or.inl ⟨hn, Subtype.ext (by change s.val = 1; linarith),
        Subtype.ext (by change t.val = 0; linarith)⟩)
    · have hr : (i.val : ℝ) = j.val := by exact_mod_cast hij
      exact Or.inl ⟨Fin.ext hij, Subtype.ext (by linarith)⟩
    · have hb : (j.val : ℝ) + 1 ≤ i.val := by exact_mod_cast hij
      have hj : j.val + 1 = i.val := by exact_mod_cast
        (show (j.val : ℝ) + 1 = i.val by linarith)
      have hn : nextSegment j = i := Fin.ext (by
        change (j.val + 1) % N = i.val
        rw [hj, Nat.mod_eq_of_lt i.isLt])
      exact Or.inr (Or.inr ⟨hn, Subtype.ext (by change s.val = 0; linarith),
        Subtype.ext (by change t.val = 1; linarith)⟩)
  · obtain ⟨hi,hs⟩ := zero i s hiz
    obtain ⟨hj,ht⟩ := top j t hjt
    refine Or.inr (Or.inr ⟨Fin.ext ?_,hs,ht⟩)
    change (j.val + 1) % N = i.val
    rw [hi,hj,Nat.mod_self]
  · obtain ⟨hi,hs⟩ := top i s hit
    obtain ⟨hj,ht⟩ := zero j t hjz
    refine Or.inr (Or.inl ⟨Fin.ext ?_,hs,ht⟩)
    change (i.val + 1) % N = j.val
    rw [hi,hj,Nat.mod_self]

lemma segmentTurn_quotient {N : ℕ} [NeZero N] :
    IsQuotientMap (segmentTurn (N := N)) :=
  IsQuotientMap.of_surjective_continuous segmentTurn_surjective segmentTurn.continuous

def segmentFamily {X : Type*} [TopologicalSpace X] {N : ℕ}
    (f : Fin N → C(unitInterval, X)) : C(Fin N × unitInterval, X) :=
  ⟨fun p => f p.1 p.2, continuous_prod_of_discrete_left.mpr fun i => (f i).continuous⟩

lemma segmentFamily_factors {X : Type*} [TopologicalSpace X] {N : ℕ} [NeZero N]
    (f : Fin N → C(unitInterval, X))
    (h : ∀ i, f i 1 = f (nextSegment i) 0) :
    Function.FactorsThrough (segmentFamily f) (segmentTurn (N := N)) := by
  rintro ⟨i,s⟩ ⟨j,t⟩ he
  rcases segmentTurn_fiber he with ⟨rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩
  exacts [rfl, h i, (h j).symm]

def segmentLoop {X : Type*} [TopologicalSpace X] {N : ℕ} [NeZero N]
    (f : Fin N → C(unitInterval, X)) (h : ∀ i, f i 1 = f (nextSegment i) 0) : C(Turn, X) :=
  segmentTurn_quotient.lift (segmentFamily f) (segmentFamily_factors f h)

lemma segmentLoop_apply {X : Type*} [TopologicalSpace X] {N : ℕ} [NeZero N]
    (f : Fin N → C(unitInterval, X)) (h : ∀ i, f i 1 = f (nextSegment i) 0)
    (i : Fin N) (t : unitInterval) : segmentLoop f h (segmentTurn (i,t)) = f i t :=
  DFunLike.congr_fun (segmentTurn_quotient.lift_comp (segmentFamily f)
    (segmentFamily_factors f h)) (i,t)

lemma segmentLoop_range {X : Type*} [TopologicalSpace X] {N : ℕ} [NeZero N]
    (f : Fin N → C(unitInterval, X)) (h : ∀ i, f i 1 = f (nextSegment i) 0) :
    range (segmentLoop f h) = ⋃ i, range (f i) := by
  ext x
  rw [Set.mem_iUnion]
  constructor
  · rintro ⟨z,rfl⟩
    obtain ⟨⟨i,t⟩,rfl⟩ := segmentTurn_surjective (N := N) z
    exact ⟨i,t,(segmentLoop_apply f h i t).symm⟩
  · rintro ⟨i,t,rfl⟩
    exact ⟨segmentTurn (i,t), segmentLoop_apply f h i t⟩

lemma segmentLoop_homotopic {X : Type*} [TopologicalSpace X] {N : ℕ} [NeZero N]
    (f : Fin N → C(unitInterval × unitInterval, X))
    (h : ∀ t i, f i (t,1) = f (nextSegment i) (t,0)) :
    (segmentLoop (fun i => (f i).comp ⟨fun x => (0,x),
      continuous_const.prodMk continuous_id⟩) (h 0)).Homotopic
    (segmentLoop (fun i => (f i).comp ⟨fun x => (1,x),
      continuous_const.prodMk continuous_id⟩) (h 1)) := by
  let q : C(unitInterval × (Fin N × unitInterval), unitInterval × Turn) :=
    ⟨fun p => (p.1, segmentTurn p.2), continuous_fst.prodMk
      (segmentTurn.continuous.comp continuous_snd)⟩
  have hq : IsQuotientMap q := by
    refine IsQuotientMap.of_surjective_continuous ?_ q.continuous
    rintro ⟨a,z⟩
    obtain ⟨p,rfl⟩ := segmentTurn_surjective (N := N) z
    exact ⟨(a,p),rfl⟩
  let F : C(unitInterval × (Fin N × unitInterval), X) :=
    ⟨fun p => f p.2.1 (p.1,p.2.2), by
      let G : C(Fin N × (unitInterval × unitInterval), X) :=
        ⟨fun p => f p.1 p.2, continuous_prod_of_discrete_left.mpr fun i => (f i).continuous⟩
      exact G.continuous.comp ((continuous_fst.comp continuous_snd).prodMk
        (continuous_fst.prodMk (continuous_snd.comp continuous_snd)))⟩
  have hc : Function.FactorsThrough F q := by
    rintro ⟨a,i,s⟩ ⟨b,j,t⟩ he
    have hab : a = b := congrArg Prod.fst he
    subst b
    have h' : segmentTurn (i,s) = segmentTurn (j,t) := congrArg Prod.snd he
    rcases segmentTurn_fiber h' with ⟨rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩
    exacts [rfl, h a i, (h a j).symm]
  let G := hq.lift F hc
  have hG (a : unitInterval) (i : Fin N) (t : unitInterval) :
      G (a, segmentTurn (i,t)) = f i (a,t) :=
    DFunLike.congr_fun (hq.lift_comp F hc) (a,i,t)
  refine ⟨⟨G, ?_, ?_⟩⟩
  · intro z
    obtain ⟨⟨i,t⟩,rfl⟩ := segmentTurn_surjective (N := N) z
    rw [segmentLoop_apply]
    exact hG 0 i t
  · intro z
    obtain ⟨⟨i,t⟩,rfl⟩ := segmentTurn_surjective (N := N) z
    rw [segmentLoop_apply]
    exact hG 1 i t

lemma segmentLoop_embedding_of_fibers {X : Type*} [TopologicalSpace X] [T2Space X]
    {N : ℕ} [NeZero N] (f : Fin N → C(unitInterval, X)) (h : ∀ i, f i 1 = f (nextSegment i) 0)
    (hf : ∀ i j s t, f i s = f j t → segmentTurn (i,s) = segmentTurn (j,t)) :
    IsEmbedding (segmentLoop f h) := by
  refine ((segmentLoop f h).continuous.isClosedEmbedding ?_).isEmbedding
  intro x y hxy
  obtain ⟨⟨i,s⟩,rfl⟩ := segmentTurn_surjective (N := N) x
  obtain ⟨⟨j,t⟩,rfl⟩ := segmentTurn_surjective (N := N) y
  apply hf
  simpa only [segmentLoop_apply] using hxy

def arcDisk (x : ℝ) : Disk :=
  ⟨Circle.exp x, by rw [Metric.mem_closedBall, dist_zero_right, Circle.norm_coe]⟩

lemma edgePoint_arcDisk (e : ℕ) (t : unitInterval) :
    edgePoint 2 e t = arcDisk (Real.pi * ((e : ℝ) + t.val) / 4) := by
  apply Subtype.ext
  change (Circle.exp (2 * Real.pi * ((e : ℝ) + t.val) / (4 * (2 : ℕ) : ℝ)) : ℂ) =
    (Circle.exp (Real.pi * ((e : ℝ) + t.val) / 4) : ℂ)
  norm_num
  congr 2
  ring

def arcChordCoordinate (m : ℝ) (z : Disk) : ℝ :=
  ((Circle.exp (-m) : ℂ) * z.val).re

lemma arcChordCoordinate_endpoint (m x : ℝ) :
    arcChordCoordinate m (arcDisk x) = Real.cos (x - m) := by
  change ((Circle.exp (-m) : ℂ) * (Circle.exp x : ℂ)).re = _
  rw [← Circle.coe_mul, ← Circle.exp_add, Circle.coe_exp, Complex.exp_ofReal_mul_I_re]
  congr 1
  ring

lemma arcChordCoordinate_chord (m : ℝ) (a b : Disk) (t : unitInterval) :
    arcChordCoordinate m (chord a b t) =
      (1-t.val) * arcChordCoordinate m a + t.val * arcChordCoordinate m b := by
  let c : ℂ := Circle.exp (-m)
  change (c * ((1 - t.val) • a.val + t.val • b.val)).re = _
  rw [mul_add, Complex.add_re, mul_smul_comm, mul_smul_comm, Complex.smul_re, Complex.smul_re]
  rfl

lemma arcChordCoordinate_constant (a b : ℝ) (t : unitInterval) :
    arcChordCoordinate ((a+b)/2) (chord (arcDisk a) (arcDisk b) t) = Real.cos ((b-a)/2) := by
  rw [arcChordCoordinate_chord, arcChordCoordinate_endpoint, arcChordCoordinate_endpoint,
    show a - (a+b)/2 = -((b-a)/2) by ring, Real.cos_neg, show b - (a+b)/2 = (b-a)/2 by ring]
  ring

lemma arcChordCoord_inside {a b x : ℝ} (ha : 0 ≤ a) (hb : b ≤ Real.pi) (hax : a < x) (hxb : x < b) :
    Real.cos ((b-a)/2) < arcChordCoordinate ((a+b)/2) (arcDisk x) := by
  rw [arcChordCoordinate_endpoint, ← Real.cos_abs (x - (a+b)/2)]
  have hx : |x-(a+b)/2| < (b-a)/2 := abs_lt.mpr ⟨by linarith, by linarith⟩
  have hbnd : (b-a)/2 ≤ Real.pi := by linarith [Real.pi_pos]
  exact Real.strictAntiOn_cos ⟨abs_nonneg _,hx.le.trans hbnd⟩
    ⟨(abs_nonneg _).trans hx.le,hbnd⟩ hx

lemma arcChordCoord_outside {a b x : ℝ} (ha : 0 ≤ a) (hb : b ≤ Real.pi)
    (hab : a < b) (hx0 : 0 ≤ x) (hx1 : x ≤ Real.pi) (hx : x < a ∨ b < x) :
    arcChordCoordinate ((a+b)/2) (arcDisk x) < Real.cos ((b-a)/2) := by
  rw [arcChordCoordinate_endpoint, ← Real.cos_abs (x - (a+b)/2)]
  have hx' : (b-a)/2 < |x-(a+b)/2| := by
    rcases hx with hx | hx
    · have hz : x-(a+b)/2 ≤ 0 := by linarith
      rw [abs_of_nonpos hz]
      linarith
    · have hz : 0 ≤ x-(a+b)/2 := by linarith
      rw [abs_of_nonneg hz]
      linarith
  have hbnd : |x-(a+b)/2| ≤ Real.pi := abs_le.mpr ⟨by linarith,by linarith⟩
  exact Real.strictAntiOn_cos ⟨by linarith,hx'.le.trans hbnd⟩
    ⟨abs_nonneg _,hbnd⟩ hx'

lemma arcChords_disjoint_of_separated {a b c d : ℝ}
    (ha : 0 ≤ a) (hb : b ≤ Real.pi) (hab : a < b)
    (hc : c ∈ Icc 0 Real.pi) (hd : d ∈ Icc 0 Real.pi)
    (hseparated : (c ∈ Ioo a b ∧ d ∈ Ioo a b) ∨
      ((c < a ∨ b < c) ∧ (d < a ∨ b < d))) :
    Disjoint (range (chord (arcDisk a) (arcDisk b))) (range (chord (arcDisk c) (arcDisk d))) := by
  refine Set.disjoint_left.mpr ?_
  rintro _ ⟨s,rfl⟩ ⟨t,ht⟩
  have h := congrArg (arcChordCoordinate ((a+b)/2)) ht
  rw [arcChordCoordinate_constant, arcChordCoordinate_chord] at h
  have ht0 := t.property.1
  have ht1 := t.property.2
  let x := arcChordCoordinate ((a+b)/2) (arcDisk c)
  let y := arcChordCoordinate ((a+b)/2) (arcDisk d)
  change (1-t.val)*x + t.val*y = Real.cos ((b-a)/2) at h
  rcases hseparated with ⟨hc',hd'⟩ | ⟨hc',hd'⟩
  · have hc'' : Real.cos ((b-a)/2) < x := arcChordCoord_inside ha hb hc'.1 hc'.2
    have hd'' : Real.cos ((b-a)/2) < y := arcChordCoord_inside ha hb hd'.1 hd'.2
    have hmin := lt_min hc'' hd''
    have hle := add_le_add (mul_le_mul_of_nonneg_left (min_le_left x y) (sub_nonneg.mpr ht1))
      (mul_le_mul_of_nonneg_left (min_le_right x y) ht0)
    rw [h] at hle
    linarith
  · have hc'' : x < Real.cos ((b-a)/2) := arcChordCoord_outside ha hb hab hc.1 hc.2 hc'
    have hd'' : y < Real.cos ((b-a)/2) := arcChordCoord_outside ha hb hab hd.1 hd.2 hd'
    have hmax := max_lt hc'' hd''
    have hle := add_le_add (mul_le_mul_of_nonneg_left (le_max_left x y) (sub_nonneg.mpr ht1))
      (mul_le_mul_of_nonneg_left (le_max_right x y) ht0)
    rw [h] at hle
    linarith

def slopeBase (ε : unitInterval) : unitInterval :=
  ⟨1/2 + ε.val/10, by constructor <;> linarith [ε.property.1, ε.property.2]⟩

def slopeTick (n j : ℕ) (hj0 : 0 < j) (hj : j ≤ n) (ε : unitInterval) : unitInterval :=
  ⟨((j : ℝ) - ε.val/10) / (n + 1), by
    have h0 : (1 : ℝ) ≤ j := by exact_mod_cast hj0
    have h1 : (j : ℝ) ≤ n := by exact_mod_cast hj
    have hn : 0 < (n : ℝ) + 1 := by positivity
    exact ⟨div_nonneg (by linarith [ε.property.2]) hn.le,
      (div_le_iff₀ hn).mpr (by linarith [ε.property.1])⟩⟩

def slopeStart (n : ℕ) (i : Fin (n + 1)) (ε : unitInterval) : Disk :=
  if hi : i.val = 0 then edgePoint 2 0 (slopeBase ε)
  else edgePoint 2 3 (otherEnd (slopeTick n i.val (Nat.pos_of_ne_zero hi) (by omega) ε))

def slopeEnd (n : ℕ) (i : Fin (n + 1)) (ε : unitInterval) : Disk :=
  if hi : i.val < n then edgePoint 2 1 (slopeTick n (i.val + 1) (by omega) (by omega) ε)
  else edgePoint 2 2 (otherEnd (slopeBase ε))

def slopePart (n : ℕ) (ε : unitInterval) (i : Fin (n + 1)) : C(unitInterval, Surface 2) :=
  surfaceMk.comp (chord (slopeStart n i ε) (slopeEnd n i ε))

lemma firstHandle_gluing (j : Fin 2) (t : unitInterval) :
    surfaceMk (edgePoint 2 j.val t) = surfaceMk (edgePoint 2 (j.val+2) (otherEnd t)) := by
  apply Quot.sound
  refine ⟨(0 : Fin 2), j, t, otherEnd t, ?_, ?_, ?_⟩
  · change t.val + (1 - t.val) = 1
    ring
  · simp
  · simp

lemma slopeParts_join (n : ℕ) (ε : unitInterval) (i : Fin (n + 1)) :
    slopePart n ε i 1 = slopePart n ε (nextSegment i) 0 := by
  simp only [slopePart, ContinuousMap.comp_apply, chord_one, chord_zero]
  by_cases hi : i.val < n
  · have hnext : (nextSegment i).val = i.val + 1 := Nat.mod_eq_of_lt (by omega)
    have hnz : (nextSegment i).val ≠ 0 := by omega
    rw [slopeEnd, dif_pos hi, slopeStart, dif_neg hnz]
    have he : slopeTick n (nextSegment i).val (Nat.pos_of_ne_zero hnz) (by
        have := (nextSegment i).isLt; omega) ε =
        slopeTick n (i.val + 1) (by omega) (by omega) ε := by
      apply Subtype.ext
      change (((nextSegment i).val : ℝ) - ε.val / 10) / ((n : ℝ) + 1) = _
      rw [hnext]
      rfl
    rw [he]
    exact firstHandle_gluing 1 _
  · have hlast : i.val + 1 = n + 1 := by omega
    have hnext : (nextSegment i).val = 0 := by
      change (i.val + 1) % (n+1) = 0
      rw [hlast,Nat.mod_self]
    rw [slopeEnd, dif_neg hi, slopeStart, dif_pos hnext]
    exact (firstHandle_gluing 0 _).symm

def slopeLoop (n : ℕ) (ε : unitInterval) : C(Turn, Surface 2) :=
  segmentLoop (slopePart n ε) (slopeParts_join n ε)

lemma slopeBase_continuous : Continuous slopeBase :=
  (by fun_prop : Continuous fun ε : unitInterval => 1/2 + ε.val/10).subtype_mk _

lemma slopeTick_continuous (n j : ℕ) (h0 : 0 < j) (hj : j ≤ n) :
    Continuous (slopeTick n j h0 hj) :=
  (by fun_prop : Continuous fun ε : unitInterval => ((j : ℝ) - ε.val/10) / (n+1)).subtype_mk _

lemma slopeStart_continuous (n : ℕ) (i : Fin (n + 1)) : Continuous (slopeStart n i) := by
  change Continuous (fun ε => slopeStart n i ε)
  by_cases hi : i.val = 0
  · simp only [slopeStart, dif_pos hi]
    exact (edgePoint_continuous 0).comp slopeBase_continuous
  · simp only [slopeStart, dif_neg hi]
    exact (edgePoint_continuous 3).comp
      (otherEnd_continuous.comp (slopeTick_continuous n i.val (Nat.pos_of_ne_zero hi)
        (by have := i.isLt; omega)))

lemma slopeEnd_continuous (n : ℕ) (i : Fin (n + 1)) : Continuous (slopeEnd n i) := by
  change Continuous (fun ε => slopeEnd n i ε)
  by_cases hi : i.val < n
  · simp only [slopeEnd, dif_pos hi]
    exact (edgePoint_continuous 1).comp
      (slopeTick_continuous n (i.val+1) (by omega) (by omega))
  · simp only [slopeEnd, dif_neg hi]
    exact (edgePoint_continuous 2).comp
      (otherEnd_continuous.comp slopeBase_continuous)

lemma slopeLoop_homotopic (n : ℕ) : (slopeLoop n 0).Homotopic (slopeLoop n 1) := by
  let f (i : Fin (n+1)) : C(unitInterval × unitInterval, Surface 2) :=
    ⟨fun p => slopePart n p.1 i p.2, surfaceMk.continuous.comp
      (chord_family_continuous (slopeStart_continuous n i) (slopeEnd_continuous n i))⟩
  exact segmentLoop_homotopic f (slopeParts_join n)

lemma slopeBase_inside (ε : unitInterval) : 0 < (slopeBase ε).val ∧ (slopeBase ε).val < 1 := by
  change 0 < 1/2 + ε.val/10 ∧ 1/2 + ε.val/10 < 1
  constructor <;> linarith [ε.property.1, ε.property.2]

lemma slopeTick_inside (n j : ℕ) (h0 : 0 < j) (hj : j ≤ n) (ε : unitInterval) :
    0 < (slopeTick n j h0 hj ε).val ∧ (slopeTick n j h0 hj ε).val < 1 := by
  have hj0 : (1 : ℝ) ≤ j := by exact_mod_cast h0
  have hj1 : (j : ℝ) ≤ n := by exact_mod_cast hj
  have hn : 0 < (n : ℝ) + 1 := by positivity
  change 0 < ((j : ℝ) - ε.val/10) / (n+1) ∧ ((j : ℝ) - ε.val/10) / (n+1) < 1
  exact ⟨div_pos (by linarith [ε.property.2]) hn,
    (div_lt_iff₀ hn).mpr (by linarith [ε.property.1])⟩

lemma otherEnd_inside {s : unitInterval} (h : 0 < s.val ∧ s.val < 1) :
    0 < (otherEnd s).val ∧ (otherEnd s).val < 1 := by
  change 0 < 1 - s.val ∧ 1 - s.val < 1
  exact ⟨by linarith [h.2], by linarith [h.1]⟩

lemma slopeEnds_ne (n : ℕ) (ε : unitInterval) (i : Fin (n+1)) :
    slopeStart n i ε ≠ slopeEnd n i ε := by
  intro he
  by_cases hs : i.val = 0 <;> by_cases ht : i.val < n
  · rw [slopeEnd, dif_pos ht, slopeStart, dif_pos hs] at he
    exact (by decide : (0 : ℕ) ≠ 1)
      (edgePoint_inside_unique (by decide) (by decide) (slopeBase_inside ε).1
        (slopeBase_inside ε).2 he).1
  · rw [slopeEnd, dif_neg ht, slopeStart, dif_pos hs] at he
    exact (by decide : (0 : ℕ) ≠ 2)
      (edgePoint_inside_unique (by decide) (by decide) (slopeBase_inside ε).1
        (slopeBase_inside ε).2 he).1
  · rw [slopeEnd, dif_pos ht, slopeStart, dif_neg hs] at he
    have h := otherEnd_inside (slopeTick_inside n i.val (Nat.pos_of_ne_zero hs) (by omega) ε)
    exact (by decide : (3 : ℕ) ≠ 1)
      (edgePoint_inside_unique (by decide) (by decide) h.1 h.2 he).1
  · rw [slopeEnd, dif_neg ht, slopeStart, dif_neg hs] at he
    have h := otherEnd_inside (slopeTick_inside n i.val (Nat.pos_of_ne_zero hs) (by omega) ε)
    exact (by decide : (3 : ℕ) ≠ 2)
      (edgePoint_inside_unique (by decide) (by decide) h.1 h.2 he).1

lemma slopeStart_norm (n : ℕ) (ε : unitInterval) (i : Fin (n+1)) :
    ‖(slopeStart n i ε).val‖ = 1 := by
  unfold slopeStart
  split <;> exact edgePoint_norm _ _

lemma slopeEnd_norm (n : ℕ) (ε : unitInterval) (i : Fin (n+1)) :
    ‖(slopeEnd n i ε).val‖ = 1 := by
  unfold slopeEnd
  split <;> exact edgePoint_norm _ _

lemma slopeTick_lt (n : ℕ) {j k : ℕ} (hj : 0 < j) (hjk : j < k) (hk : k ≤ n)
    (ε η : unitInterval) :
    (slopeTick n j hj (hjk.le.trans hk) ε).val <
      (slopeTick n k (hj.trans hjk) hk η).val := by
  change ((j : ℝ) - ε.val/10) / ((n : ℝ) + 1) <
    ((k : ℝ) - η.val/10) / ((n : ℝ) + 1)
  have h : (j : ℝ) + 1 ≤ k := by exact_mod_cast hjk
  apply div_lt_div_of_pos_right _ (by positivity)
  linarith [ε.property.1, η.property.2]

lemma slopeTick_antitone (n j : ℕ) (h0 : 0 < j) (hj : j ≤ n)
    {ε η : unitInterval} (he : ε.val < η.val) :
    (slopeTick n j h0 hj η).val < (slopeTick n j h0 hj ε).val := by
  change ((j : ℝ) - η.val/10) / ((n : ℝ)+1) <
    ((j : ℝ) - ε.val/10) / ((n : ℝ)+1)
  apply div_lt_div_of_pos_right _ (by positivity)
  linarith

lemma chord_swap (a b : Disk) (t : unitInterval) :
    chord a b t = chord b a (otherEnd t) := by
  apply Subtype.ext
  change (1-t.val) • a.val + t.val • b.val = (1-(1-t.val)) • b.val + (1-t.val) • a.val
  module

lemma chord_range_swap (a b : Disk) : range (chord a b) = range (chord b a) := by
  ext z
  constructor <;> rintro ⟨t,rfl⟩ <;> exact ⟨otherEnd t, (chord_swap _ _ _).symm⟩

def slopeEndPosition (n : ℕ) (i : Fin (n+1)) (ε : unitInterval) : ℝ :=
  if hi : i.val < n then 1 + (slopeTick n (i.val+1) (by omega) (by omega) ε).val
  else 3 - (slopeBase ε).val

def slopeStartPosition (n : ℕ) (i : Fin (n+1)) (ε : unitInterval) : ℝ :=
  if hi : i.val = 0 then (slopeBase ε).val
  else 4 - (slopeTick n i.val (Nat.pos_of_ne_zero hi) (by omega) ε).val

lemma slopeEnd_position (n : ℕ) (i : Fin (n+1)) (ε : unitInterval) :
    slopeEnd n i ε = arcDisk (Real.pi * slopeEndPosition n i ε / 4) := by
  unfold slopeEnd slopeEndPosition
  split
  · simpa only [Nat.cast_one] using edgePoint_arcDisk 1 _
  · rw [edgePoint_arcDisk]
    congr 1
    change Real.pi * (2 + (1 - (slopeBase ε).val)) / 4 = _
    ring

lemma slopeStart_position (n : ℕ) (i : Fin (n+1)) (ε : unitInterval) :
    slopeStart n i ε = arcDisk (Real.pi * slopeStartPosition n i ε / 4) := by
  unfold slopeStart slopeStartPosition
  split
  · rw [edgePoint_arcDisk]
    simp
  · rw [edgePoint_arcDisk]
    congr 1
    change Real.pi * (3 + (1 - (slopeTick n i.val _ _ ε).val)) / 4 = _
    ring

lemma slopeEndPosition_bounds (n : ℕ) (i : Fin (n+1)) (ε : unitInterval) :
    1 < slopeEndPosition n i ε ∧ slopeEndPosition n i ε < 3 := by
  unfold slopeEndPosition
  split
  · rename_i hi
    have h := slopeTick_inside n (i.val+1) (by omega) (by omega) ε
    constructor <;> linarith [h.1,h.2]
  · have h := slopeBase_inside ε
    constructor <;> linarith [h.1,h.2]

lemma slopeStartPosition_initial (n : ℕ) (i : Fin (n+1)) (h0 : i.val = 0) (ε : unitInterval) :
    0 < slopeStartPosition n i ε ∧ slopeStartPosition n i ε < 1 := by
  rw [slopeStartPosition, dif_pos h0]
  exact slopeBase_inside ε

lemma slopeStartPosition_later (n : ℕ) (i : Fin (n+1)) (h0 : i.val ≠ 0) (ε : unitInterval) :
    3 < slopeStartPosition n i ε ∧ slopeStartPosition n i ε < 4 := by
  rw [slopeStartPosition, dif_neg h0]
  have h := slopeTick_inside n i.val (Nat.pos_of_ne_zero h0) (by omega) ε
  constructor <;> linarith [h.1,h.2]

lemma slopeEndPosition_strict (n : ℕ) {i j : Fin (n+1)} (hij : i.val < j.val)
    (ε η : unitInterval) : slopeEndPosition n i ε < slopeEndPosition n j η := by
  have hi : i.val < n := by have := j.isLt; omega
  unfold slopeEndPosition
  rw [dif_pos hi]
  split
  · rename_i hj
    have h := slopeTick_lt n (j := i.val+1) (k := j.val+1) (by omega) (by omega) (by omega) ε η
    exact add_lt_add_right h 1
  · have ha := slopeBase_inside η
    have hb := slopeTick_inside n (i.val+1) (by omega) (by omega) ε
    linarith [ha.2,hb.2]

lemma slopeStartPosition_later_strict (n : ℕ) {i j : Fin (n+1)}
    (hi : i.val ≠ 0) (hij : i.val < j.val) (ε η : unitInterval) :
    slopeStartPosition n j η < slopeStartPosition n i ε := by
  have hj : j.val ≠ 0 := by omega
  rw [slopeStartPosition, dif_neg hj, slopeStartPosition, dif_neg hi]
  have h := slopeTick_lt n (Nat.pos_of_ne_zero hi) hij (by have := j.isLt; omega) ε η
  linarith

lemma arcChords_disjoint_scaled {a b c d : ℝ}
    (ha : 0 ≤ a) (hb : b ≤ 4) (hab : a < b)
    (hc : c ∈ Icc 0 4) (hd : d ∈ Icc 0 4)
    (hs : (c ∈ Ioo a b ∧ d ∈ Ioo a b) ∨ ((c < a ∨ b < c) ∧ (d < a ∨ b < d))) :
    Disjoint (range (chord (arcDisk (Real.pi*a/4)) (arcDisk (Real.pi*b/4))))
      (range (chord (arcDisk (Real.pi*c/4)) (arcDisk (Real.pi*d/4)))) := by
  have hp : 0 < Real.pi := Real.pi_pos
  have inc {x y : ℝ} (h : x < y) : Real.pi*x/4 < Real.pi*y/4 :=
    div_lt_div_of_pos_right (mul_lt_mul_of_pos_left h hp) (by norm_num)
  have bound (x : ℝ) (h : x ∈ Icc 0 4) : Real.pi*x/4 ∈ Icc 0 Real.pi :=
    ⟨div_nonneg (mul_nonneg hp.le h.1) (by norm_num),
      by nlinarith [mul_nonneg hp.le (sub_nonneg.mpr h.2)]⟩
  apply arcChords_disjoint_of_separated (div_nonneg (mul_nonneg hp.le ha) (by norm_num))
    (by nlinarith [mul_nonneg hp.le (sub_nonneg.mpr hb)]) (inc hab) (bound c hc) (bound d hd)
  rcases hs with ⟨⟨hac,hcb⟩,⟨had,hdb⟩⟩ | ⟨hc,hd⟩
  · exact Or.inl ⟨⟨inc hac,inc hcb⟩,⟨inc had,inc hdb⟩⟩
  · exact Or.inr ⟨hc.imp inc inc, hd.imp inc inc⟩

lemma slopeChords_disjoint_lt (n : ℕ) {i j : Fin (n+1)} (hij : i.val < j.val)
    (ε η : unitInterval) :
    Disjoint (range (chord (slopeStart n i ε) (slopeEnd n i ε)))
      (range (chord (slopeStart n j η) (slopeEnd n j η))) := by
  have hj : j.val ≠ 0 := by omega
  have hjs := slopeStartPosition_later n j hj η
  have hie := slopeEndPosition_bounds n i ε
  have hje := slopeEndPosition_bounds n j η
  have he := slopeEndPosition_strict n hij ε η
  rw [slopeStart_position, slopeEnd_position, slopeStart_position, slopeEnd_position]
  by_cases hi : i.val = 0
  · have his := slopeStartPosition_initial n i hi ε
    apply arcChords_disjoint_scaled his.1.le (by linarith [hie.2]) (his.2.trans hie.1)
      ⟨by linarith [hjs.1],hjs.2.le⟩ ⟨by linarith [hje.1],by linarith [hje.2]⟩
    exact Or.inr ⟨Or.inr (hie.2.trans hjs.1),Or.inr he⟩
  · have his := slopeStartPosition_later n i hi ε
    rw [chord_range_swap (arcDisk (Real.pi * slopeStartPosition n i ε / 4))]
    apply arcChords_disjoint_scaled (by linarith [hie.1]) his.2.le (hie.2.trans his.1)
      ⟨by linarith [hjs.1],hjs.2.le⟩ ⟨by linarith [hje.1],by linarith [hje.2]⟩
    exact Or.inl ⟨⟨hie.2.trans hjs.1,slopeStartPosition_later_strict n hi hij ε η⟩,
      ⟨he,hje.2.trans his.1⟩⟩

lemma slopeEndPosition_antitone (n : ℕ) (i : Fin (n+1)) {ε η : unitInterval}
    (h : ε.val < η.val) : slopeEndPosition n i η < slopeEndPosition n i ε := by
  unfold slopeEndPosition
  split
  · rename_i hi
    exact add_lt_add_right (slopeTick_antitone n (i.val+1) (by omega) (by omega) h) 1
  · change 3 - (1/2 + η.val/10) < 3 - (1/2 + ε.val/10)
    linarith

lemma slopeStartPosition_monotone (n : ℕ) (i : Fin (n+1)) {ε η : unitInterval}
    (h : ε.val < η.val) : slopeStartPosition n i ε < slopeStartPosition n i η := by
  unfold slopeStartPosition
  split
  · change 1/2 + ε.val/10 < 1/2 + η.val/10
    linarith
  · rename_i hi
    have h' := slopeTick_antitone n i.val (Nat.pos_of_ne_zero hi) (by have := i.isLt; omega) h
    linarith

lemma slopeChords_disjoint_shift (n : ℕ) (i : Fin (n+1)) {ε η : unitInterval}
    (h : ε.val < η.val) :
    Disjoint (range (chord (slopeStart n i ε) (slopeEnd n i ε)))
      (range (chord (slopeStart n i η) (slopeEnd n i η))) := by
  have he := slopeEndPosition_antitone n i h
  have hs := slopeStartPosition_monotone n i h
  have heε := slopeEndPosition_bounds n i ε
  have heη := slopeEndPosition_bounds n i η
  rw [slopeStart_position, slopeEnd_position, slopeStart_position, slopeEnd_position]
  by_cases hi : i.val = 0
  · have hsε := slopeStartPosition_initial n i hi ε
    have hsη := slopeStartPosition_initial n i hi η
    apply arcChords_disjoint_scaled hsε.1.le (by linarith [heε.2]) (hsε.2.trans heε.1)
      ⟨hsη.1.le, by linarith [hsη.2]⟩ ⟨by linarith [heη.1], by linarith [heη.2]⟩
    exact Or.inl ⟨⟨hs,hsη.2.trans heε.1⟩,⟨hsε.2.trans heη.1,he⟩⟩
  · have hsε := slopeStartPosition_later n i hi ε
    have hsη := slopeStartPosition_later n i hi η
    rw [chord_range_swap (arcDisk (Real.pi * slopeStartPosition n i η / 4))]
    symm
    apply arcChords_disjoint_scaled (by linarith [heη.1]) hsη.2.le (heη.2.trans hsη.1)
      ⟨by linarith [hsε.1],hsε.2.le⟩ ⟨by linarith [heε.1],by linarith [heε.2]⟩
    exact Or.inl ⟨⟨heη.2.trans hsε.1,hs⟩,⟨he,heε.2.trans hsη.1⟩⟩

lemma slopeChords_disjoint_parallel (n : ℕ) (i j : Fin (n+1)) :
    Disjoint (range (chord (slopeStart n i 0) (slopeEnd n i 0)))
      (range (chord (slopeStart n j 1) (slopeEnd n j 1))) := by
  rcases lt_trichotomy i.val j.val with h | h | h
  · exact slopeChords_disjoint_lt n h 0 1
  · have hij := Fin.ext h
    subst j
    apply slopeChords_disjoint_shift
    norm_num
  · exact (slopeChords_disjoint_lt n h 1 0).symm

lemma slopeStart_location (n : ℕ) (i : Fin (n+1)) (ε : unitInterval) :
    ∃ (e : ℕ) (t : unitInterval), (e = 0 ∨ e = 3) ∧
      0 < t.val ∧ t.val < 1 ∧ slopeStart n i ε = edgePoint 2 e t := by
  unfold slopeStart
  split
  · exact ⟨0, slopeBase ε, Or.inl rfl, (slopeBase_inside ε).1, (slopeBase_inside ε).2, rfl⟩
  · rename_i hi
    let t := slopeTick n i.val (Nat.pos_of_ne_zero hi) (by have := i.isLt; omega) ε
    have h := otherEnd_inside (slopeTick_inside n i.val (Nat.pos_of_ne_zero hi)
      (by have := i.isLt; omega) ε)
    exact ⟨3, otherEnd t, Or.inr rfl, h.1, h.2, rfl⟩

lemma slopeStart_eq_of_quot_eq {n : ℕ} {i j : Fin (n+1)} {ε η : unitInterval}
    (h : surfaceMk (slopeStart n i ε) = surfaceMk (slopeStart n j η)) :
    slopeStart n i ε = slopeStart n j η := by
  obtain ⟨e,s,he,hs0,hs1,his⟩ := slopeStart_location n i ε
  obtain ⟨f,t,hf,ht0,ht1,hjt⟩ := slopeStart_location n j η
  have he7 : e ≤ 7 := by obtain rfl | rfl := he <;> decide
  have hf7 : f ≤ 7 := by obtain rfl | rfl := hf <;> decide
  rw [his,hjt] at h ⊢
  rcases surfaceMk_eq_iff.mp h with h | hadj | ⟨hv,_,_⟩
  · exact h
  · obtain ⟨k,hk,u,hx,hy⟩ := adjacent_endpoints hadj
    obtain ⟨rfl,rfl⟩ := edgePoint_inside_unique he7 hk hs0 hs1 hx
    have hsed := edgePoint_inside_unique hf7 (partner_le he7) ht0 ht1 hy
    obtain rfl | rfl := he <;> obtain rfl | rfl := hf <;> norm_num [partner] at hsed
  · rcases (edgePoint_mem_vertices_iff he7 s).mp hv with rfl | rfl
    · exact (lt_irrefl _ hs0).elim
    · exact (lt_irrefl _ hs1).elim

lemma slopeParts_disk_disjoint {n : ℕ} {i j : Fin (n+1)} (h : i ≠ j)
    (ε η : unitInterval) :
    Disjoint (range (chord (slopeStart n i ε) (slopeEnd n i ε)))
      (range (chord (slopeStart n j η) (slopeEnd n j η))) := by
  rcases lt_trichotomy i.val j.val with hij | hij | hij
  · exact slopeChords_disjoint_lt n hij ε η
  · exact (h (Fin.ext hij)).elim
  · exact (slopeChords_disjoint_lt n hij η ε).symm

lemma slopeParts_start_injective (n : ℕ) (ε : unitInterval) :
    Function.Injective (fun i : Fin (n+1) => slopePart n ε i 0) := by
  intro i j h
  by_contra hn
  have h' := slopeStart_eq_of_quot_eq (n := n) (i := i) (j := j) (ε := ε) (η := ε)
    (by simpa only [slopePart,ContinuousMap.comp_apply,chord_zero] using h)
  exact Set.disjoint_left.mp (slopeParts_disk_disjoint hn ε ε)
    ⟨0,chord_zero _ _⟩ ⟨0,(chord_zero _ _).trans h'.symm⟩

lemma slopeParts_disk_eq {n : ℕ} {ε : unitInterval}
    {i j : Fin (n+1)} {s t : unitInterval}
    (he : chord (slopeStart n i ε) (slopeEnd n i ε) s =
      chord (slopeStart n j ε) (slopeEnd n j ε) t) :
    segmentTurn (i,s) = segmentTurn (j,t) := by
  by_cases hij : i = j
  · subst j
    rw [chord_injective (slopeEnds_ne n ε i) he]
  · exact (Set.disjoint_left.mp (slopeParts_disk_disjoint hij ε ε)
      ⟨s,rfl⟩ ⟨t,he.symm⟩).elim

lemma slopeLoop_embedding (n : ℕ) (ε : unitInterval) : IsEmbedding (slopeLoop n ε) := by
  letI : T2Space (Surface 2) := surfaceTwo_t2
  apply segmentLoop_embedding_of_fibers
  intro i j s t h
  have handle {i j : Fin (n+1)} {s t : unitInterval} (hs0 : 0 < s.val) (hs1 : s.val < 1)
      (h : slopePart n ε i s = slopePart n ε j t) :
      segmentTurn (i,s) = segmentTurn (j,t) :=
    slopeParts_disk_eq (surfaceMk_eq_of_interior (chord_open (slopeEnds_ne n ε i) hs0 hs1) h)
  have handleStart {i j : Fin (n+1)} (h : slopePart n ε i 0 = slopePart n ε j 0) :
      segmentTurn (i,0) = segmentTurn (j,0) := by rw [slopeParts_start_injective n ε h]
  rcases endpoint_or_interior s with rfl | rfl | ⟨hs0,hs1⟩
  · rcases endpoint_or_interior t with rfl | rfl | ⟨ht0,ht1⟩
    · exact handleStart h
    · rw [segmentTurn_next]
      exact handleStart (h.trans (slopeParts_join n ε j))
    · exact (handle ht0 ht1 h.symm).symm
  · rcases endpoint_or_interior t with rfl | rfl | ⟨ht0,ht1⟩
    · rw [segmentTurn_next]
      exact handleStart ((slopeParts_join n ε i).symm.trans h)
    · rw [segmentTurn_next,segmentTurn_next]
      exact handleStart ((slopeParts_join n ε i).symm.trans (h.trans (slopeParts_join n ε j)))
    · exact (handle ht0 ht1 h.symm).symm
  · exact handle hs0 hs1 h

lemma segmentTime_forward {N : ℕ} [NeZero N] {i j : Fin N}
    (h : segmentTime (i,1) = segmentTime (j,0)) : i.val + 1 = j.val := by
  have he := congrArg Subtype.val h
  change ((i.val : ℝ)+1) / N = ((j.val : ℝ)+0) / N at he
  have hN : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne N)
  have he' := (div_left_inj' hN).mp he
  rw [add_zero] at he'
  exact_mod_cast he'

lemma segmentInterval_lift {X : Type*} [TopologicalSpace X] {N : ℕ} [NeZero N]
    (f : Fin N → C(unitInterval, X))
    (h : ∀ i j : Fin N, i.val + 1 = j.val → f i 1 = f j 0) :
    ∃ L : C(unitInterval, X), ∀ i t, L (segmentTime (i,t)) = f i t := by
  let q : C(Fin N × unitInterval, unitInterval) := ⟨segmentTime,segmentTime_continuous⟩
  have hq : IsQuotientMap q :=
    IsQuotientMap.of_surjective_continuous segmentTime_surjective q.continuous
  have hc : Function.FactorsThrough (segmentFamily f) q := by
    rintro ⟨i,s⟩ ⟨j,t⟩ he
    have hv : segmentTurn (i,s) = segmentTurn (j,t) := congrArg turnOfInterval he
    rcases segmentTurn_fiber hv with ⟨rfl,rfl⟩ | ⟨_,rfl,rfl⟩ | ⟨_,rfl,rfl⟩
    · rfl
    · exact h i j (segmentTime_forward he)
    · exact (h j i (segmentTime_forward he.symm)).symm
  exact ⟨hq.lift (segmentFamily f) hc, fun i t =>
    DFunLike.congr_fun (hq.lift_comp (segmentFamily f) hc) (i,t)⟩

lemma slopeLoop_winding (n : ℕ) (ε : unitInterval) :
    ∃ P : C(Surface 2, Turn), ∃ L : C(unitInterval, ℝ),
      (∀ t, turn (L t) = P (slopeLoop n ε (turnOfInterval t))) ∧ L 0 = 0 ∧ L 1 = 1 := by
  obtain ⟨w,hw⟩ := boundaryHeight.exists_extension
    (boundaryDisk.continuous.isClosedEmbedding boundaryDisk_injective)
  have hg (x y : Disk) : edgeGluing 2 x y → (turn.comp w) x = (turn.comp w) y :=
    boundaryHeight_glues hw
  let P : C(Surface 2, Turn) := ⟨Quot.lift (turn.comp w) hg,
    continuous_quot_lift hg (turn.comp w).continuous⟩
  have hv (e : ℕ) (t : unitInterval) : w (edgePoint 2 e t) =
      boundaryHeight (turn (((e : ℝ) + t.val)/8)) := by
    rw [edgePoint_turn]
    exact DFunLike.congr_fun hw _
  have h0 (t : unitInterval) : w (edgePoint 2 0 t) = 0 := by rw [hv]; convert (boundaryHeight_vals t).1 using 2 <;> push_cast <;> ring
  have h1 (t : unitInterval) : w (edgePoint 2 1 t) = t.val := by rw [hv]; convert (boundaryHeight_vals t).2.1 using 2 <;> push_cast <;> ring
  have h2 (t : unitInterval) : w (edgePoint 2 2 t) = 1 := by rw [hv]; convert (boundaryHeight_vals t).2.2.1 using 2 <;> push_cast <;> ring
  have h3 (t : unitInterval) : w (edgePoint 2 3 t) = 1 - t.val := by rw [hv]; convert (boundaryHeight_vals t).2.2.2.1 using 2 <;> push_cast <;> ring
  let f (i : Fin (n+1)) := w.comp (chord (slopeStart n i ε) (slopeEnd n i ε))
  have hjoin (i j : Fin (n+1)) (he : i.val+1 = j.val) : f i 1 = f j 0 := by
    have hi : i.val < n := by have := j.isLt; omega
    have hj : j.val ≠ 0 := by omega
    change w (chord _ _ 1) = w (chord _ _ 0)
    rw [chord_one,chord_zero,slopeEnd,dif_pos hi,slopeStart,dif_neg hj,h1,h3]
    change (((i.val+1 : ℕ) : ℝ) - ε.val/10) / ((n : ℝ)+1) =
      1 - (1 - ((j.val : ℝ) - ε.val/10) / ((n : ℝ)+1))
    rw [← he]
    ring
  obtain ⟨L,hL⟩ := segmentInterval_lift f hjoin
  refine ⟨P,L,?_,?_,?_⟩
  · intro t
    obtain ⟨⟨i,u⟩,rfl⟩ := segmentTime_surjective (N := n+1) t
    rw [hL]
    change turn (f i u) = P (segmentLoop _ _ (segmentTurn (i,u)))
    rw [segmentLoop_apply]
    rfl
  · let i : Fin (n+1) := ⟨0,Nat.zero_lt_succ n⟩
    have he : segmentTime (i,0) = 0 := Subtype.ext (by change ((i.val : ℝ)+0)/((n+1 : ℕ) : ℝ) = 0; simp [i])
    rw [← he,hL]
    change w (chord _ _ 0) = 0
    rw [chord_zero,slopeStart,dif_pos (show i.val = 0 from rfl),h0]
  · let i : Fin (n+1) := ⟨n,by omega⟩
    have he : segmentTime (i,1) = 1 := Subtype.ext (by
      change ((n:ℝ)+1)/((n+1 : ℕ) : ℝ) = 1
      push_cast
      exact div_self (by positivity))
    rw [← he,hL]
    change w (chord _ _ 1) = 1
    rw [chord_one,slopeEnd,dif_neg (show ¬ i.val < n from lt_irrefl n),h2]

lemma slopeLoops_parallel (n : ℕ) :
    Disjoint (range (slopeLoop n 0)) (range (slopeLoop n 1)) := by
  rw [slopeLoop, slopeLoop, segmentLoop_range, segmentLoop_range]
  refine Set.disjoint_left.mpr ?_
  intro p hp hq
  obtain ⟨i,s,hs⟩ := Set.mem_iUnion.mp hp
  obtain ⟨j,t,ht⟩ := Set.mem_iUnion.mp hq
  have he := hs.trans ht.symm
  have disk {i j : Fin (n+1)} {s t : unitInterval}
      (h : chord (slopeStart n i 0) (slopeEnd n i 0) s =
        chord (slopeStart n j 1) (slopeEnd n j 1) t) : False :=
    Set.disjoint_left.mp (slopeChords_disjoint_parallel n i j) ⟨s,rfl⟩ ⟨t,h.symm⟩
  have start {i j : Fin (n+1)} (h : slopePart n 0 i 0 = slopePart n 1 j 0) : False := by
    have hh : slopeStart n i 0 = slopeStart n j 1 :=
      slopeStart_eq_of_quot_eq (by simpa only [slopePart,ContinuousMap.comp_apply,chord_zero] using h)
    apply disk (i := i) (j := j) (s := 0) (t := 0)
    simpa only [chord_zero] using hh
  have rightInterior {i j : Fin (n+1)} {s t : unitInterval} (h : slopePart n 0 i s = slopePart n 1 j t)
      (h0 : 0 < t.val) (h1 : t.val < 1) : False :=
    disk (surfaceMk_eq_of_interior (chord_open (slopeEnds_ne n 1 j) h0 h1) h.symm).symm
  rcases endpoint_or_interior s with rfl | rfl | ⟨hs0,hs1⟩
  · rcases endpoint_or_interior t with rfl | rfl | ⟨ht0,ht1⟩
    · exact start he
    · exact start (he.trans (slopeParts_join n 1 j))
    · exact rightInterior he ht0 ht1
  · rcases endpoint_or_interior t with rfl | rfl | ⟨ht0,ht1⟩
    · exact start ((slopeParts_join n 0 i).symm.trans he)
    · exact start ((slopeParts_join n 0 i).symm.trans (he.trans (slopeParts_join n 1 j)))
    · exact rightInterior he ht0 ht1
  · exact disk (surfaceMk_eq_of_interior (chord_open (slopeEnds_ne n 0 i) hs0 hs1) he)

def slopeCurve (n : ℕ) (ε : unitInterval) : C(Circle, Surface 2) :=
  (slopeLoop n ε).comp ⟨turnCircle.symm,turnCircle.symm.continuous⟩

lemma slopeCurve_essential (n : ℕ) (ε : unitInterval) : Essential (slopeCurve n ε) := by
  rintro ⟨x,hx⟩
  obtain ⟨P,L,hL,h0,h1⟩ := slopeLoop_winding n ε
  let e : C(Turn, Circle) := ⟨turnCircle,turnCircle.continuous⟩
  obtain ⟨H⟩ : (P.comp (slopeLoop n ε)).Homotopic (ContinuousMap.const Turn (P x)) := by
    have he := (ContinuousMap.Homotopic.refl P).comp
      (hx.comp (ContinuousMap.Homotopic.refl e))
    convert he using 1
    · ext z
      change P (slopeLoop n ε z) = P (slopeLoop n ε (turnCircle.symm (turnCircle z)))
      rw [Homeomorph.symm_apply_apply]
    · ext z
      rfl
  obtain ⟨y,hy⟩ := turnOfInterval_surjective (P x)
  have he := turn_winding_homotopic H hL (L₁ := ContinuousMap.const _ y.val) (fun _ => hy)
  change L 1 - L 0 = y.val - y.val at he
  linarith

def slopeSimple (n : ℕ) (ε : unitInterval) : SimpleCurve 2 :=
  ⟨slopeCurve n ε, (slopeLoop_embedding n ε).comp turnCircle.symm.isEmbedding,
    slopeCurve_essential n ε⟩

lemma slopeImage (n : ℕ) (ε : unitInterval) :
    curveImage (slopeSimple n ε) = range (slopeLoop n ε) := by
  change range (slopeLoop n ε ∘ turnCircle.symm) = _
  rw [turnCircle.symm.surjective.range_comp]

lemma slopeClass_parallel (n : ℕ) : curveClass (slopeSimple n 0) = curveClass (slopeSimple n 1) := by
  apply Quot.sound
  use Homeomorph.refl Circle
  change (slopeCurve n 0).Homotopic ((slopeCurve n 1).comp (ContinuousMap.id Circle))
  rw [ContinuousMap.comp_id]
  exact (slopeLoop_homotopic n).comp (ContinuousMap.Homotopic.refl
    (⟨turnCircle.symm,turnCircle.symm.continuous⟩ : C(Circle, Turn)))

lemma slopeClass_diagonal (n : ℕ) :
    geometricIntersection (curveClass (slopeSimple n 0)) (curveClass (slopeSimple n 0)) = 0 := by
  nth_rw 2 [slopeClass_parallel n]
  apply geometricIntersection_eq_zero_of_disjoint
  rw [slopeImage,slopeImage]
  exact slopeLoops_parallel n

lemma slopeEnd_location (n : ℕ) (i : Fin (n+1)) (ε : unitInterval) :
    ∃ (e : ℕ) (t : unitInterval), (e = 1 ∨ e = 2) ∧
      0 < t.val ∧ t.val < 1 ∧ slopeEnd n i ε = edgePoint 2 e t := by
  unfold slopeEnd
  split
  · rename_i hi
    let t := slopeTick n (i.val + 1) (by omega) (by omega) ε
    have ht := slopeTick_inside n (i.val + 1) (by omega) (by omega) ε
    exact ⟨1, t, Or.inl rfl, ht.1, ht.2, rfl⟩
  · have ht := otherEnd_inside (slopeBase_inside ε)
    exact ⟨2, otherEnd (slopeBase ε), Or.inr rfl, ht.1, ht.2, rfl⟩

lemma slopeStart_ne_end (m n : ℕ) (i : Fin (m+1)) (j : Fin (n+1))
    (ε η : unitInterval) : slopeStart m i ε ≠ slopeEnd n j η := by
  obtain ⟨e,s,he,hs0,hs1,hi⟩ := slopeStart_location m i ε
  obtain ⟨f,t,hf,_,_,hj⟩ := slopeEnd_location n j η
  rw [hi,hj]
  intro h
  have he7 : e ≤ 7 := by omega
  have hf7 : f ≤ 7 := by omega
  have := (edgePoint_inside_unique he7 hf7 hs0 hs1 h).1
  omega

lemma slopeStarts_ne_cross (m n : ℕ) (hm : m % 10 = 0)
    (i : Fin (m+1)) (j : Fin (n+1)) : slopeStart m i 0 ≠ slopeStart n j 1 := by
  intro h
  unfold slopeStart at h
  by_cases hi : i.val = 0 <;> by_cases hj : j.val = 0 <;>
    simp only [hi, hj, ↓reduceDIte] at h
  · have heq := h
    have ht := (edgePoint_inside_unique (by decide) (by decide)
      (slopeBase_inside 0).1 (slopeBase_inside 0).2 heq).2
    have hreal := congrArg Subtype.val ht
    change (1 : ℝ)/2 + 0/10 = 1/2 + 1/10 at hreal
    norm_num at hreal
  · have heq := h
    have ht := (edgePoint_inside_unique (by decide) (by decide)
      (slopeBase_inside 0).1 (slopeBase_inside 0).2 heq).1
    omega
  · have heq := h.symm
    have ht := (edgePoint_inside_unique (by decide) (by decide)
      (slopeBase_inside 1).1 (slopeBase_inside 1).2 heq).1
    omega
  · have heq := h
    have hs := otherEnd_inside (slopeTick_inside m i.val (Nat.pos_of_ne_zero hi) (by omega) 0)
    have ht := (edgePoint_inside_unique (by decide) (by decide) hs.1 hs.2 heq).2
    have hreal := congrArg Subtype.val ht
    change 1 - ((i.val : ℝ)-0/10)/((m : ℝ)+1) =
      1 - ((j.val : ℝ)-1/10)/((n : ℝ)+1) at hreal
    norm_num only [zero_div, sub_zero] at hreal
    have hd : (i.val : ℝ)/((m : ℝ)+1) = ((j.val : ℝ)-1/10)/((n : ℝ)+1) := by linarith
    have hx : (i.val : ℝ)*((n : ℝ)+1) =
        ((j.val : ℝ)-1/10)*((m : ℝ)+1) :=
      (div_eq_div_iff (by positivity) (by positivity)).mp hd
    have hx' : (m : ℝ)+1 + 10*((i.val : ℝ)*((n : ℝ)+1)) =
        10*((j.val : ℝ)*((m : ℝ)+1)) := by linarith
    have hnat : m+1+10*(i.val*(n+1)) = 10*(j.val*(m+1)) := by exact_mod_cast hx'
    have hmod := congrArg (fun k : ℕ => k % 10) hnat
    simp [Nat.add_mod, Nat.mul_mod, hm] at hmod

lemma slopeFiniteInter (m n : ℕ) (hm : m % 10 = 0) :
    (curveImage (slopeSimple m 0) ∩ curveImage (slopeSimple n 1)).Finite := by
  rw [slopeImage,slopeImage,slopeLoop,slopeLoop,segmentLoop_range,segmentLoop_range]
  rw [iUnion_inter]
  apply Set.finite_iUnion
  intro i
  rw [inter_iUnion]
  apply Set.finite_iUnion
  intro j
  exact chord_projected_finite_intersection
    (slopeStart_norm m 0 i) (slopeEnd_norm m 0 i) (slopeStart_norm n 1 j)
    (slopeEnds_ne m 0 i) (slopeStarts_ne_cross m n hm i j).symm
    (slopeStart_ne_end n m j i 1 0)

def circleDirection (z : {z : ℂ // z ≠ 0}) : Circle :=
  ⟨z.val / (‖z.val‖ : ℂ), by
    simp only [Submonoid.unitSphere, Submonoid.mem_mk, Subsemigroup.mem_mk, Metric.mem_sphere, dist_zero_right]
    rw [norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _)]
    exact div_self (norm_ne_zero_iff.mpr z.property)⟩

lemma circleDirection_continuous : Continuous circleDirection := by
  apply Continuous.subtype_mk
  have hz : Continuous (fun z : {z : ℂ // z ≠ 0} => (‖z.val‖ : ℂ)) :=
    Complex.continuous_ofReal.comp continuous_subtype_val.norm
  apply continuous_subtype_val.div hz
  intro z
  exact Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr z.property)

lemma circleDirection_scale (R : ℝ) (hR : 0 < R) (z : Circle)
    (hn : (R : ℂ) * (z : ℂ) ≠ 0) :
    circleDirection ⟨(R : ℂ) * (z : ℂ), hn⟩ = z := by
  apply Subtype.ext
  change ((R : ℂ) * z) / (‖(R : ℂ) * z‖ : ℂ) = z
  rw [norm_mul, Circle.norm_coe, mul_one, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hR]
  field_simp [Complex.ofReal_ne_zero.mpr hR.ne']

lemma circle_id_not_null (x : Circle) :
    ¬ (ContinuousMap.id Circle).Homotopic (ContinuousMap.const Circle x) := by
  intro h
  let e : C(Turn, Circle) := ⟨turnCircle, turnCircle.continuous⟩
  let d : C(Circle, Turn) := ⟨turnCircle.symm, turnCircle.symm.continuous⟩
  have hh := (ContinuousMap.Homotopic.refl d).comp
    (h.comp (ContinuousMap.Homotopic.refl e))
  apply turn_id_not_null (turnCircle.symm x)
  convert hh using 1
  · ext z
    exact (turnCircle.symm_apply_apply z).symm
  · ext z
    rfl

def planarSlope (m t : ℝ) : ℂ := (t : ℂ) + ((m*t : ℝ) : ℂ) * Complex.I

def planarTime (m n : ℝ) (z : ℂ) : ℝ := (z.im - m*z.re) / (m-n)

lemma planarSlope_sub (m n : ℝ) (hmn : m ≠ n) (z : ℂ) :
    planarSlope m (z.re + planarTime m n z) - planarSlope n (planarTime m n z) = z := by
  apply Complex.ext
  · simp [planarSlope, Complex.mul_re]
  · simp only [planarSlope, Complex.sub_im, Complex.add_im, Complex.ofReal_im,
      Complex.mul_im, Complex.ofReal_re, Complex.I_im, mul_one, Complex.I_re, mul_zero,
      add_zero, zero_add]
    unfold planarTime
    field_simp [sub_ne_zero.mpr hmn]
    <;> ring

lemma planar_slopes_meet (m n : ℝ) (hmn : m ≠ n) (f g : C(ℝ, ℂ))
    (A B : ℝ) (hf : ∀ t : ℝ, ‖f t - planarSlope m t‖ ≤ A)
    (hg : ∀ s : ℝ, ‖g s - planarSlope n s‖ ≤ B) :
    ∃ t s : ℝ, f t = g s := by
  by_contra! hab
  let F : C(ℂ, ℂ) :=
    ⟨fun z => f (z.re + planarTime m n z) - g (planarTime m n z), by
      have ht : Continuous (planarTime m n) := by unfold planarTime; fun_prop
      exact (f.continuous.comp (Complex.continuous_re.add ht)).sub (g.continuous.comp ht)⟩
  have hF0 (z : ℂ) : F z ≠ 0 := sub_ne_zero.mpr (hab _ _)
  have hF (z : ℂ) : ‖F z - z‖ ≤ A + B := by
    let s := planarTime m n z
    let t := z.re + s
    change ‖f t - g s - z‖ ≤ A+B
    rw [← planarSlope_sub m n hmn z]
    change ‖f t - g s - (planarSlope m t - planarSlope n s)‖ ≤ A+B
    rw [show f t - g s - (planarSlope m t - planarSlope n s) =
      (f t - planarSlope m t) - (g s - planarSlope n s) by abel]
    exact (norm_sub_le _ _).trans (add_le_add (hf t) (hg s))
  let R : ℝ := A + B + 1
  have hA : 0 ≤ A := (norm_nonneg _).trans (hf 0)
  have hB : 0 ≤ B := (norm_nonneg _).trans (hg 0)
  have hR : 0 < R := by dsimp [R]; linarith
  let base : C(Circle, ℂ) := ⟨fun z => (R : ℂ) * (z : ℂ),
    continuous_const.mul continuous_subtype_val⟩
  have hbase (z : Circle) : ‖base z‖ = R := by
    change ‖(R : ℂ) * (z : ℂ)‖ = R
    rw [norm_mul, Circle.norm_coe, mul_one, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hR]
  let G : C(unitInterval × Circle, ℂ) :=
    ⟨fun p => base p.2 + p.1.val • (F (base p.2) - base p.2), by
      have hb := base.continuous.comp (@continuous_snd unitInterval Circle _ _)
      exact hb.add (continuous_subtype_val.comp continuous_fst |>.smul
        ((F.continuous.comp hb).sub hb))⟩
  have hG (p : unitInterval × Circle) : G p ≠ 0 := by
    rintro he
    have hnorm : ‖p.1.val • (F (base p.2) - base p.2)‖ ≤ A+B := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg p.1.property.1]
      exact (mul_le_of_le_one_left (norm_nonneg _) p.1.property.2).trans (hF _)
    change base p.2 + p.1.val • (F (base p.2) - base p.2) = 0 at he
    have hs := eq_neg_of_add_eq_zero_right he
    rw [hs, norm_neg, hbase] at hnorm
    dsimp [R] at hnorm
    linarith
  let F' : C(Circle, Circle) :=
    ⟨fun z => circleDirection ⟨F (base z), hF0 _⟩,
      circleDirection_continuous.comp ((F.continuous.comp base.continuous).subtype_mk _)⟩
  have H : (ContinuousMap.id Circle).Homotopic F' := by
    refine ⟨⟨⟨fun p => circleDirection ⟨G p,hG p⟩,
      circleDirection_continuous.comp (G.continuous.subtype_mk hG)⟩, ?_, ?_⟩⟩
    · intro z
      have he : G (0,z) = (R : ℂ) * (z : ℂ) := by
        change base z + (0 : ℝ) • (F (base z) - base z) = _
        rw [zero_smul,add_zero]
        rfl
      change circleDirection ⟨G (0,z), hG (0,z)⟩ = z
      exact (congrArg circleDirection (Subtype.ext he)).trans
        (circleDirection_scale R hR z (he ▸ hG (0,z)))
    · intro z
      change circleDirection ⟨G (1,z), hG (1,z)⟩ = F' z
      apply congrArg circleDirection
      apply Subtype.ext
      change base z + (1 : ℝ) • (F (base z) - base z) = F (base z)
      rw [one_smul, add_comm, sub_add_cancel]
  let K : C(unitInterval × Circle, ℂ) :=
    ⟨fun p => F ((1-p.1.val) • base p.2), F.continuous.comp
      ((continuous_const.sub (continuous_subtype_val.comp continuous_fst)).smul
        (base.continuous.comp continuous_snd))⟩
  let x := circleDirection ⟨F 0, hF0 0⟩
  apply circle_id_not_null x
  apply H.trans
  refine ⟨⟨⟨fun p => circleDirection ⟨K p,hF0 _⟩,
      circleDirection_continuous.comp (K.continuous.subtype_mk _)⟩, ?_, ?_⟩⟩
  · intro z
    change circleDirection ⟨K (0,z),hF0 _⟩ = circleDirection ⟨F (base z),hF0 _⟩
    apply congrArg circleDirection
    apply Subtype.ext
    change F ((1-(0:ℝ)) • base z) = F (base z)
    rw [sub_zero,one_smul]
  · intro z
    change circleDirection ⟨K (1,z),hF0 _⟩ = circleDirection ⟨F 0,hF0 _⟩
    apply congrArg circleDirection
    apply Subtype.ext
    change F ((1-(1:ℝ)) • base z) = F 0
    rw [sub_self,zero_smul]

lemma turn_add_one (t : ℝ) : turn (t+1) = turn t := by
  change ((t + 1 : ℝ) : Turn) = (t : Turn)
  rw [AddCircle.coe_add, AddCircle.coe_period]
  exact add_zero _

lemma planarSlope_add_one (m t : ℝ) :
    planarSlope m (t+1) = planarSlope m t + planarSlope m 1 := by
  rw [planarSlope, planarSlope, planarSlope, mul_add]
  push_cast
  ring

lemma planar_periodic_bound (m : ℝ) (f : C(ℝ, ℂ))
    (hf : ∀ t : ℝ, f (t+1) = f t + planarSlope m 1) :
    ∃ A : ℝ, ∀ t : ℝ, ‖f t - planarSlope m t‖ ≤ A := by
  have hp : Function.Periodic (fun t : ℝ => ‖f t - planarSlope m t‖) 1 := by
    intro t
    change ‖f (t+1) - planarSlope m (t+1)‖ = ‖f t - planarSlope m t‖
    rw [hf, planarSlope_add_one, add_sub_add_right_eq_sub]
  have hc : Continuous (fun t : ℝ => ‖f t - planarSlope m t‖) := by
    apply Continuous.norm
    exact f.continuous.sub (by unfold planarSlope; fun_prop)
  obtain ⟨A,hA⟩ := (hp.compact_of_continuous one_ne_zero hc).bddAbove
  exact ⟨A, fun t => hA (mem_range_self t)⟩

lemma lifted_loop_period {X E : Type*} [TopologicalSpace X] [TopologicalSpace E]
    (p : E → X) (hp : IsCoveringMap p) (τ : C(E,E)) (hτ : ∀ e : E, p (τ e) = p e)
    (f : C(Turn,X)) (a : C(unitInterval,E))
    (ha : ∀ t : unitInterval, p (a t) = f (turnOfInterval t)) (hends : a 1 = τ (a 0)) :
    ∃ b : C(ℝ,E), (∀ t : ℝ, p (b t) = f (turn t)) ∧ ∀ t : ℝ, b (t+1) = τ (b t) := by
  let q : C(ℝ,X) := f.comp turn
  have hqa : p (a 0) = q 0 := ha 0
  obtain ⟨b, ⟨hb0,hb⟩, _⟩ := hp.existsUnique_continuousMap_lifts q 0 (a 0) hqa
  have hbl (t : ℝ) : p (b t) = f (turn t) := congr_fun hb t
  have hba : (fun t : unitInterval => b t.val) = a := by
    refine hp.eq_of_comp_eq (b.continuous.comp continuous_subtype_val)
      a.continuous (funext fun t => (hbl t.val).trans (ha t).symm) 0 hb0
  have hb1 : b 1 = τ (b 0) := by
    rw [hb0, ← hends]
    exact congr_fun hba (1 : unitInterval)
  refine ⟨b,hbl,fun t => ?_⟩
  have he : (fun t : ℝ => b (t+1)) = (fun t : ℝ => τ (b t)) := by
    refine hp.eq_of_comp_eq (b.continuous.comp (continuous_id.add continuous_const))
      (τ.continuous.comp b.continuous) (funext fun s => ?_) (0:ℝ) (by simpa only [zero_add] using hb1)
    change p (b (s+1)) = p (τ (b s))
    rw [hτ,hbl,hbl,turn_add_one]
  exact congr_fun he t

lemma lift_homotopic_with_period {X E : Type*} [TopologicalSpace X] [TopologicalSpace E]
    (p : E → X) (hp : IsCoveringMap p) (τ : C(E,E)) (hτ : ∀ e : E, p (τ e) = p e)
    {f g : C(Turn,X)} (H : f.Homotopy g)
    (b : C(ℝ,E)) (hb : ∀ t : ℝ, p (b t) = f (turn t))
    (hperiod : ∀ t : ℝ, b (t+1) = τ (b t)) :
    ∃ d : C(ℝ,E), (∀ t : ℝ, p (d t) = g (turn t)) ∧ ∀ t : ℝ, d (t+1) = τ (d t) := by
  let H' : C(unitInterval × ℝ,X) := H.toContinuousMap.comp
    ⟨fun v => (v.1,turn v.2), continuous_fst.prodMk (turn.continuous.comp continuous_snd)⟩
  have hstart (t : ℝ) : H' (0,t) = p (b t) := (H.apply_zero _).trans (hb t).symm
  let F := hp.liftHomotopy H' b hstart
  have hF (s : unitInterval) (t : ℝ) : p (F (s,t)) = H (s,turn t) :=
    congr_fun (hp.liftHomotopy_lifts H' b hstart) (s,t)
  let d : C(ℝ,E) := ⟨fun t => F (1,t), F.continuous.comp (continuous_const.prodMk continuous_id)⟩
  refine ⟨d, fun t => (hF 1 t).trans (H.apply_one _), fun t => ?_⟩
  have he : (fun s : unitInterval => F (s,t+1)) = fun s : unitInterval => τ (F (s,t)) := by
    refine hp.eq_of_comp_eq (F.continuous.comp (continuous_id.prodMk continuous_const))
      (τ.continuous.comp (F.continuous.comp (continuous_id.prodMk continuous_const)))
      (funext fun s => ?_) 0 ?_
    · change p (F (s,t+1)) = p (τ (F (s,t)))
      rw [hτ,hF,hF,turn_add_one]
    · change F (0,t+1) = τ (F (0,t))
      rw [hp.liftHomotopy_zero,hp.liftHomotopy_zero,hperiod]
  exact congr_fun he (1 : unitInterval)

lemma sameCurve_equivalence (g : ℕ) : Equivalence (@SameCurve g) := by
  constructor
  · intro a
    exact ⟨Homeomorph.refl _, by
      change a.val.Homotopic (a.val.comp (ContinuousMap.id _))
      rw [ContinuousMap.comp_id]⟩
  · intro a b
    rintro ⟨r,hr⟩
    refine ⟨r.symm, ?_⟩
    have hh := hr.symm.comp (ContinuousMap.Homotopic.refl (continuousMapOfHomeo r.symm))
    have he : (b.val.comp (continuousMapOfHomeo r)).comp (continuousMapOfHomeo r.symm) = b.val := by
      ext z
      change b.val (r (r.symm z)) = b.val z
      rw [r.apply_symm_apply]
    rw [he] at hh
    exact hh
  · intro a b c
    rintro ⟨r,hr⟩ ⟨s,hs⟩
    refine ⟨r.trans s, hr.trans ?_⟩
    have hh := hs.comp (ContinuousMap.Homotopic.refl (continuousMapOfHomeo r))
    exact hh

lemma homotopic_curve_quot {g : ℕ} {a b : SimpleCurve g}
    (h : curveClass a = curveClass b) : SameCurve a b := by
  have he := sameCurve_equivalence g
  have hgen := Quot.eqvGen_exact (r := @SameCurve g) h
  clear h
  induction hgen with
  | rel _ _ h => exact h
  | refl _ => exact he.refl _
  | symm _ _ _ ih => exact he.symm ih
  | trans _ _ _ _ _ ih1 ih2 => exact he.trans ih1 ih2

abbrev UpperDisk := {x : Disk // 0 ≤ x.val.im}

lemma first_edges_upper (e : ℕ) (he : e ≤ 3) (t : unitInterval) :
    0 ≤ (edgePoint 2 e t).val.im := by
  change 0 ≤ (Circle.exp (2 * Real.pi * ((e : ℝ) + t.val) / (4 * (2 : ℕ) : ℝ)) : ℂ).im
  rw [Circle.coe_exp, Complex.exp_mul_I]
  rw [← Complex.ofReal_cos, ← Complex.ofReal_sin]
  simp only [Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.ofReal_re,
    Complex.I_im, Complex.I_re, mul_zero, mul_one, add_zero, zero_add]
  apply Real.sin_nonneg_of_nonneg_of_le_pi
  · apply div_nonneg _ (by norm_num)
    exact mul_nonneg (mul_nonneg (by norm_num) Real.pi_pos.le)
      (add_nonneg (Nat.cast_nonneg _) t.property.1)
  · have h := t.property.2
    have hc : (e : ℝ) ≤ 3 := by exact_mod_cast he
    push_cast
    nlinarith [mul_nonneg Real.pi_pos.le (show 0 ≤ 4 - ((e : ℝ) + t.val) by linarith)]

def upperEdge (e : Fin 4) (t : unitInterval) : UpperDisk :=
  ⟨edgePoint 2 e.val t, first_edges_upper _ (by omega) _⟩

structure FirstHandleCover (E : Type) [TopologicalSpace E] where
  coordinate : C(E, ℂ)
  coordinate_injective : Function.Injective coordinate
  projection : C(E, Surface 2)
  covering : IsCoveringMap projection
  right : C(E, E)
  up : C(E, E)
  right_val : ∀ z : E, coordinate (right z) = coordinate z + 1
  up_val : ∀ z : E, coordinate (up z) = coordinate z + Complex.I
  right_proj : ∀ z : E, projection (right z) = projection z
  up_proj : ∀ z : E, projection (up z) = projection z
  tile : C(UpperDisk, E)
  tile_proj : ∀ z : UpperDisk, projection (tile z) = surfaceMk z.val
  tile_right : ∀ t : unitInterval, tile (upperEdge 2 (otherEnd t)) = right (tile (upperEdge 0 t))
  tile_up : ∀ t : unitInterval, tile (upperEdge 1 t) = up (tile (upperEdge 3 (otherEnd t)))

def upperChord (x y : UpperDisk) : C(unitInterval, UpperDisk) :=
  ⟨fun t => ⟨chord x.val y.val t, by
    change 0 ≤ ((1 - t.val) • x.val.val + t.val • y.val.val).im
    simp only [Complex.add_im, Complex.smul_im]
    exact add_nonneg (mul_nonneg (sub_nonneg.mpr t.property.2) x.property)
      (mul_nonneg t.property.1 y.property)⟩, (chord x.val y.val).continuous.subtype_mk _⟩

lemma upperChord_zero (x y : UpperDisk) : upperChord x y 0 = x :=
  Subtype.ext (chord_zero _ _)

lemma upperChord_one (x y : UpperDisk) : upperChord x y 1 = y :=
  Subtype.ext (chord_one _ _)

lemma slopeStart_upper (n : ℕ) (i : Fin (n+1)) (ε : unitInterval) :
    0 ≤ (slopeStart n i ε).val.im := by
  unfold slopeStart
  split <;> apply first_edges_upper <;> decide

lemma slopeEnd_upper (n : ℕ) (i : Fin (n+1)) (ε : unitInterval) :
    0 ≤ (slopeEnd n i ε).val.im := by
  unfold slopeEnd
  split <;> apply first_edges_upper <;> decide

variable {E : Type} [TopologicalSpace E]

def FirstHandleCover.upIter (D : FirstHandleCover E) (n : ℕ) : C(E,E) :=
  ⟨D.up^[n], D.up.continuous.iterate n⟩

lemma FirstHandleCover.upIter_val (D : FirstHandleCover E) (n : ℕ) (z : E) :
    D.coordinate (D.upIter n z) = D.coordinate z + (n : ℂ) * Complex.I := by
  change D.coordinate ((D.up^[n]) z) = _
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply', D.up_val, ih]
    push_cast
    ring

lemma FirstHandleCover.upIter_proj (D : FirstHandleCover E) (n : ℕ) (z : E) :
    D.projection (D.upIter n z) = D.projection z := by
  change D.projection ((D.up^[n]) z) = _
  induction n with
  | zero => rfl
  | succ n ih => rw [Function.iterate_succ_apply', D.up_proj, ih]

def FirstHandleCover.liftPart (D : FirstHandleCover E) (n : ℕ) (i : Fin (n+1)) (ε : unitInterval) :
    C(unitInterval, E) :=
  (D.upIter i.val).comp (D.tile.comp (upperChord
    ⟨slopeStart n i ε, slopeStart_upper n i ε⟩ ⟨slopeEnd n i ε, slopeEnd_upper n i ε⟩))

lemma FirstHandleCover.liftPart_proj (D : FirstHandleCover E) (n : ℕ) (i : Fin (n+1))
    (ε t : unitInterval) : D.projection (D.liftPart n i ε t) = slopePart n ε i t := by
  unfold FirstHandleCover.liftPart
  simp only [ContinuousMap.comp_apply, D.upIter_proj, D.tile_proj]
  rfl

lemma FirstHandleCover.liftPart_join (D : FirstHandleCover E) (n : ℕ) (ε : unitInterval)
    (i j : Fin (n+1)) (hij : i.val + 1 = j.val) :
    D.liftPart n i ε 1 = D.liftPart n j ε 0 := by
  have hi : i.val < n := by have := j.isLt; omega
  have hj : j.val ≠ 0 := by omega
  let t := slopeTick n (i.val+1) (by omega) (by omega) ε
  have hi' : (⟨slopeEnd n i ε, slopeEnd_upper n i ε⟩ : UpperDisk) = upperEdge 1 t :=
    Subtype.ext (by change slopeEnd n i ε = edgePoint 2 1 t; rw [slopeEnd, dif_pos hi])
  have hj' : (⟨slopeStart n j ε, slopeStart_upper n j ε⟩ : UpperDisk) = upperEdge 3 (otherEnd t) := by
    apply Subtype.ext
    change slopeStart n j ε = edgePoint 2 3 (otherEnd t)
    rw [slopeStart, dif_neg hj]
    change edgePoint 2 3 (otherEnd (slopeTick n j.val _ _ ε)) = edgePoint 2 3 (otherEnd t)
    congr 2
    apply Subtype.ext
    change (((j.val : ℝ) - ε.val/10) / (n+1)) = ((((i.val+1 : ℕ) : ℝ) - ε.val/10) / (n+1))
    rw [hij]
  unfold FirstHandleCover.liftPart
  simp only [ContinuousMap.comp_apply, upperChord_one, upperChord_zero,hi',hj',D.tile_up]
  apply D.coordinate_injective
  rw [D.upIter_val,D.upIter_val,D.up_val,← hij]
  push_cast
  ring

lemma FirstHandleCover.liftSlope (D : FirstHandleCover E) (n : ℕ) (ε : unitInterval) :
    ∃ a : C(unitInterval, E),
      (∀ t : unitInterval, D.projection (a t) = slopeLoop n ε (turnOfInterval t)) ∧
      a 1 = D.right (D.upIter n (a 0)) := by
  obtain ⟨a,ha⟩ := segmentInterval_lift (fun i => D.liftPart n i ε) (D.liftPart_join n ε)
  refine ⟨a, ?_, ?_⟩
  · intro t
    obtain ⟨⟨i,u⟩,rfl⟩ := segmentTime_surjective (N := n+1) t
    rw [ha, D.liftPart_proj]
    exact (segmentLoop_apply (slopePart n ε) (slopeParts_join n ε) i u).symm
  · let i : Fin (n+1) := ⟨0, Nat.zero_lt_succ _⟩
    let j : Fin (n+1) := ⟨n, Nat.lt_succ_self _⟩
    have hi : segmentTime (i,0) = 0 := Subtype.ext (by
      change ((i.val : ℝ)+0)/((n+1 : ℕ) : ℝ) = 0
      simp [i])
    have hj : segmentTime (j,1) = 1 := Subtype.ext (by
      change ((n:ℝ)+1)/((n+1 : ℕ) : ℝ) = 1
      push_cast
      exact div_self (by positivity))
    have hstart : (⟨slopeStart n i ε, slopeStart_upper n i ε⟩ : UpperDisk) =
        upperEdge 0 (slopeBase ε) := Subtype.ext (by
      change slopeStart n i ε = edgePoint 2 0 (slopeBase ε)
      rw [slopeStart, dif_pos (show i.val = 0 from rfl)])
    have hend : (⟨slopeEnd n j ε, slopeEnd_upper n j ε⟩ : UpperDisk) =
        upperEdge 2 (otherEnd (slopeBase ε)) := by
      apply Subtype.ext
      change slopeEnd n j ε = edgePoint 2 2 (otherEnd (slopeBase ε))
      rw [slopeEnd, dif_neg (show ¬ j.val < n from lt_irrefl n)]
    rw [← hi, ← hj,ha,ha]
    unfold FirstHandleCover.liftPart
    simp only [ContinuousMap.comp_apply, upperChord_one, upperChord_zero,hstart,hend,D.tile_right]
    have he (z : E) : D.upIter 0 z = z := rfl
    change D.upIter n (D.right (D.tile (upperEdge 0 (slopeBase ε)))) =
      D.right (D.upIter n (D.upIter 0 (D.tile (upperEdge 0 (slopeBase ε)))))
    apply D.coordinate_injective
    rw [he,D.upIter_val,D.right_val,D.right_val,D.upIter_val]
    ring

lemma FirstHandleCover.representative_lift (D : FirstHandleCover E) (n : ℕ) (c : SimpleCurve 2)
    (hc : curveClass c = curveClass (slopeSimple n 0)) :
    ∃ f : C(ℝ,E), (∀ t : ℝ, D.projection (f t) ∈ curveImage c) ∧
      ∀ t : ℝ, D.coordinate (f (t+1)) = D.coordinate (f t) + planarSlope n 1 := by
  obtain ⟨r,hr⟩ := homotopic_curve_quot hc.symm
  let e : C(Turn,Circle) := ⟨turnCircle,turnCircle.continuous⟩
  let g : C(Turn,Surface 2) := (c.val.comp (continuousMapOfHomeo r)).comp e
  have h : (slopeLoop n 0).Homotopic g := by
    have hh := hr.comp (ContinuousMap.Homotopic.refl e)
    have he : (slopeSimple n 0).val.comp e = slopeLoop n 0 := by
      ext z
      change slopeLoop n 0 (turnCircle.symm (turnCircle z)) = slopeLoop n 0 z
      rw [turnCircle.symm_apply_apply]
    rw [he] at hh
    exact hh
  obtain ⟨H⟩ := h
  let τ := D.right.comp (D.upIter n)
  have hτ (z : E) : D.projection (τ z) = D.projection z := by
    unfold τ
    rw [ContinuousMap.comp_apply,D.right_proj,D.upIter_proj]
  obtain ⟨a,ha,haend⟩ := D.liftSlope n 0
  obtain ⟨b,hb,hbper⟩ := lifted_loop_period D.projection D.covering τ hτ (slopeLoop n 0) a ha haend
  obtain ⟨f,hf,hfper⟩ := lift_homotopic_with_period D.projection D.covering τ hτ H b hb hbper
  refine ⟨f,fun t => ⟨r (turnCircle (turn t)), (hf t).symm⟩,fun t => ?_⟩
  rw [hfper]
  change D.coordinate (D.right (D.upIter n (f t))) = _
  rw [D.right_val,D.upIter_val]
  simp [planarSlope, add_assoc, add_comm, add_left_comm]

lemma FirstHandleCover.slopeRepresentativesMeet (D : FirstHandleCover E) {m n : ℕ} (hmn : m ≠ n)
    (c d : SimpleCurve 2) (hc : curveClass c = curveClass (slopeSimple m 0))
    (hd : curveClass d = curveClass (slopeSimple n 0)) :
    (curveImage c ∩ curveImage d).Nonempty := by
  obtain ⟨f,hf,hfp⟩ := D.representative_lift m c hc
  obtain ⟨g,hg,hgp⟩ := D.representative_lift n d hd
  let f' : C(ℝ,ℂ) := D.coordinate.comp f
  let g' : C(ℝ,ℂ) := D.coordinate.comp g
  obtain ⟨A,hA⟩ := planar_periodic_bound m f' hfp
  obtain ⟨B,hB⟩ := planar_periodic_bound n g' hgp
  have hmn' : (m : ℝ) ≠ n := by exact_mod_cast hmn
  obtain ⟨t,s,hts⟩ := planar_slopes_meet m n hmn' f' g' A B hA hB
  have he : f t = g s := D.coordinate_injective hts
  exact ⟨D.projection (f t), hf t, he ▸ hg s⟩

namespace NestedPlane

/- Each sheet is the exterior of the triangular holes centered at the lattice points.
   Inversion in the triangular gauge places a fresh sheet inside each hole and fixes
   its boundary. Admissible words record successive placements. -/

def gauge (z : ℂ) : ℝ :=
  max (-4*z.re+2*z.im) (max (2*z.re-4*z.im) (2*z.re+2*z.im))

lemma gauge_spec (z : ℂ) :
    -4*z.re+2*z.im ≤ gauge z ∧ 2*z.re-4*z.im ≤ gauge z ∧ 2*z.re+2*z.im ≤ gauge z :=
  ⟨le_max_left .., (le_max_left ..).trans (le_max_right ..),
    (le_max_right ..).trans (le_max_right ..)⟩

lemma norm_le_gauge (z : ℂ) : ‖z‖ ≤ gauge z := by
  obtain ⟨h₁,h₂,h₃⟩ := gauge_spec z
  have hx : |z.re| ≤ gauge z/2 := by
    apply abs_le.mpr
    constructor <;> linarith
  have hy : |z.im| ≤ gauge z/2 := by
    apply abs_le.mpr
    constructor <;> linarith
  have hn : ‖z‖ ≤ |z.re| + |z.im| := by
    calc
      ‖z‖ = ‖(z.re : ℂ) + (z.im : ℂ)*Complex.I‖ := congrArg norm (Complex.re_add_im z).symm
      _ ≤ ‖(z.re : ℂ)‖ + ‖(z.im : ℂ)*Complex.I‖ := norm_add_le ..
      _ = |z.re| + |z.im| := by simp [norm_mul]
  linarith

lemma gauge_pos {z : ℂ} (hz : z ≠ 0) : 0 < gauge z :=
  (norm_pos_iff.mpr hz).trans_le (norm_le_gauge z)

lemma gauge_continuous : Continuous gauge := by
  unfold gauge
  fun_prop

lemma gauge_smul {r : ℝ} (hr : 0 ≤ r) (z : ℂ) : gauge (r • z) = r * gauge z := by
  simp only [gauge, Complex.smul_re, Complex.smul_im, smul_eq_mul, mul_max_of_nonneg _ _ hr]
  congr 1
  · ring
  · congr 1 <;> ring

lemma gauge_zero : gauge 0 = 0 := by norm_num [gauge]


lemma gauge_translate_large {z : ℂ} (h : 1 < ‖z‖) : 1 < gauge z :=
  h.trans_le (norm_le_gauge z)

def radialInv (z : ℂ) : ℂ := ((gauge z)^2)⁻¹ • z

lemma gauge_radialInv (z : ℂ) : gauge (radialInv z) = (gauge z)⁻¹ := by
  rw [radialInv, gauge_smul (inv_nonneg.mpr (sq_nonneg _))]
  by_cases h : gauge z = 0
  · simp [h]
  · field_simp

lemma radialInv_radialInv (z : ℂ) : radialInv (radialInv z) = z := by
  by_cases hz : z = 0
  · simp [hz, radialInv]
  have h := (gauge_pos hz).ne'
  rw [radialInv, gauge_radialInv, radialInv, smul_smul]
  have he : (((gauge z)⁻¹)^2)⁻¹ * ((gauge z)^2)⁻¹ = 1 := by field_simp
  rw [he,one_smul]

lemma radialInv_seam {z : ℂ} (h : gauge z = 1) : radialInv z = z := by
  simp [radialInv, h]

abbrev Lattice := ℤ × ℤ

def center (a : Lattice) : ℂ := 4 * ((a.1 : ℂ) + (a.2 : ℂ) * Complex.I)

lemma center_zero : center 0 = 0 := by simp [center]

lemma center_add (a b : Lattice) : center (a+b) = center a + center b := by
  simp only [center, Prod.fst_add, Prod.snd_add, Int.cast_add]
  ring

lemma center_neg (a : Lattice) : center (-a) = -center a := by
  simp only [center, Prod.fst_neg, Prod.snd_neg, Int.cast_neg]
  ring

lemma center_sep {a b : Lattice} (h : a ≠ b) : 4 ≤ ‖center a - center b‖ := by
  have hre : (center a - center b).re = 4 * ((a.1 : ℝ) - (b.1 : ℝ)) := by
    simp [center, Complex.mul_re, Complex.mul_im]
    ring
  have him : (center a - center b).im = 4 * ((a.2 : ℝ) - (b.2 : ℝ)) := by
    simp [center, Complex.mul_re, Complex.mul_im]
    ring
  have hfac {r s : ℤ} (hne : r ≠ s) : (4 : ℝ) ≤ |4 * ((r : ℝ) - (s : ℝ))| := by
    rw [abs_mul, abs_of_nonneg (by norm_num : (0:ℝ) ≤ 4)]
    have hh : (1 : ℤ) ≤ |r-s| := by
      rw [abs_eq_max_neg]
      omega
    have hh' : (1 : ℝ) ≤ |(r : ℝ)-(s : ℝ)| := by exact_mod_cast hh
    linarith
  by_cases hh : a.1 = b.1
  · have h₂ : a.2 ≠ b.2 := fun h₂ => h (Prod.ext hh h₂)
    exact ((hfac h₂).trans_eq (congrArg abs him).symm).trans (Complex.abs_im_le_norm _)
  · exact ((hfac hh).trans_eq (congrArg abs hre).symm).trans (Complex.abs_re_le_norm _)

lemma center_re (a : Lattice) : (center a).re = 4 * (a.1 : ℝ) := by
  simp [center, Complex.mul_re, Complex.mul_im]

lemma center_im (a : Lattice) : (center a).im = 4 * (a.2 : ℝ) := by
  simp [center, Complex.mul_re, Complex.mul_im]

def sheet : Set ℂ := {z | ∀ a : Lattice, 1 ≤ gauge (z - center a)}

lemma sheet_away (z : sheet) : 1 ≤ gauge z.val := by
  simpa only [center_zero, sub_zero] using z.property 0

lemma sheet_ne_zero (z : sheet) : z.val ≠ 0 := by
  intro hz
  have hh := sheet_away z
  rw [hz,gauge_zero] at hh
  norm_num at hh

def inside (a : Lattice) (z : ℂ) : ℂ := center a + radialInv z

lemma inside_dist (a : Lattice) (z : ℂ) : gauge (inside a z - center a) = (gauge z)⁻¹ := by
  rw [inside, add_comm, add_sub_cancel_right,gauge_radialInv]

lemma inside_injective (a : Lattice) : Function.Injective (inside a) := by
  intro x y h
  have he : radialInv x = radialInv y := add_left_cancel h
  simpa only [radialInv_radialInv] using congrArg radialInv he

lemma inside_bound (a : Lattice) {z : ℂ} (hz : 1 ≤ gauge z) :
    ‖inside a z - center a‖ ≤ 1 := by
  apply (norm_le_gauge _).trans
  rw [inside_dist]
  exact inv_le_one_of_one_le₀ hz

lemma inside_origin_far {a : Lattice} (ha : a ≠ 0) {z : ℂ} (hz : 1 ≤ gauge z) :
    3 ≤ ‖inside a z‖ := by
  have hsep : 4 ≤ ‖center a‖ := by simpa [center_zero] using center_sep ha
  have hb := inside_bound a hz
  have ht := norm_sub_le (center a - inside a z) (-(inside a z))
  rw [sub_neg_eq_add, sub_add_cancel, norm_neg, norm_sub_rev] at ht
  linarith

def place : List Lattice → ℂ → ℂ
  | [], z => z
  | a :: w, z => inside a (place w z)

lemma place_far {w : List Lattice} (hw : ∀ a ∈ w, a ≠ 0) (z : sheet) :
    1 ≤ gauge (place w z.val) := by
  induction w with
  | nil => exact sheet_away z
  | cons a w ih =>
    have hh := ih (fun b hb => hw b (List.mem_cons_of_mem _ hb))
    have ha := hw a (List.mem_cons_self ..)
    change 1 ≤ gauge (inside a (place w z.val))
    exact (by norm_num : (1:ℝ) ≤ 3).trans ((inside_origin_far ha hh).trans (norm_le_gauge _))

lemma place_far_cons {a : Lattice} {w : List Lattice} (ha : a ≠ 0)
    (hw : ∀ b ∈ w, b ≠ 0) (z : sheet) :
    3 ≤ ‖place (a::w) z.val‖ :=
  inside_origin_far ha (place_far hw z)

lemma place_bound {a : Lattice} {w : List Lattice} (hw : ∀ b ∈ w, b ≠ 0) (z : sheet) :
    ‖place (a::w) z.val - center a‖ ≤ 1 :=
  inside_bound a (place_far hw z)

def Admissible (w : List Lattice) : Prop := ∀ a ∈ w.tail, a ≠ 0

lemma admissible_tail {a : Lattice} {w : List Lattice} (h : Admissible (a::w)) :
    Admissible w := by
  intro k hk
  exact h k (List.mem_of_mem_tail hk)

lemma place_continuous {w : List Lattice} (hw : Admissible w) :
    Continuous (fun z : sheet => place w z.val) := by
  induction w with
  | nil => exact continuous_subtype_val
  | cons a w ih =>
    have hc := ih (admissible_tail hw)
    have hne (z : sheet) : gauge (place w z.val) ^ 2 ≠ 0 :=
      pow_ne_zero _ (by have h : 1 ≤ gauge (place w z.val) := place_far hw z; linarith)
    change Continuous (fun z : sheet => center a + ((gauge (place w z.val))^2)⁻¹ • place w z.val)
    exact continuous_const.add (((gauge_continuous.comp hc).pow 2 |>.inv₀ hne).smul hc)

lemma place_sheet_meet {a : Lattice} {w : List Lattice} (hw : ∀ b ∈ w, b ≠ 0)
    (x y : sheet) (h : x.val = place (a::w) y.val) :
    w = [] ∧ gauge y.val = 1 ∧ x.val = inside a y.val := by
  have h₁ := x.property a
  rw [h] at h₁
  change 1 ≤ gauge (inside a (place w y.val) - center a) at h₁
  rw [inside_dist] at h₁
  have h₂ := place_far hw y
  have he : gauge (place w y.val) = 1 := le_antisymm
    ((one_le_inv₀ (by linarith : 0 < gauge (place w y.val))).mp h₁) h₂
  cases w with
  | nil => exact ⟨rfl,he,h⟩
  | cons b w =>
    have hf := place_far_cons (hw b (List.mem_cons_self ..))
      (fun k hk => hw k (List.mem_cons_of_mem _ hk)) y
    have hf := hf.trans (norm_le_gauge _)
    rw [he] at hf
    norm_num at hf

inductive Matches : List Lattice → sheet → List Lattice → sheet → Prop
  | same (w : List Lattice) (z : sheet) : Matches w z w z
  | up (w : List Lattice) (a : Lattice) (x y : sheet)
      (hn : gauge y.val = 1) (he : x.val = inside a y.val) : Matches w x (w ++ [a]) y
  | down (w : List Lattice) (a : Lattice) (x y : sheet)
      (hn : gauge y.val = 1) (he : x.val = inside a y.val) : Matches (w ++ [a]) y w x

lemma Matches.cons {w v : List Lattice} {x y : sheet} (h : Matches w x v y)
    (a : Lattice) : Matches (a::w) x (a::v) y := by
  cases h with
  | same => exact Matches.same _ _
  | up w b x y hn he => exact Matches.up (a::w) b x y hn he
  | down =>
    exact (Matches.down (a::v) _ _ _ (by assumption) (by assumption))

lemma place_matches {w v : List Lattice} (hw : Admissible w) (hv : Admissible v)
    (x y : sheet) (h : place w x.val = place v y.val) : Matches w x v y := by
  induction w generalizing v with
  | nil =>
    cases v with
    | nil =>
      have he : x = y := Subtype.ext h
      subst y
      exact Matches.same _ _
    | cons b v =>
      obtain ⟨rfl,hn,he⟩ := place_sheet_meet hv x y h
      exact Matches.up [] b x y hn he
  | cons a w ih =>
    cases v with
    | nil =>
      obtain ⟨rfl,hn,he⟩ := place_sheet_meet hw y x h.symm
      exact Matches.down [] a y x hn he
    | cons b v =>
      have hab : a = b := by
        by_contra hne
        have hsep := center_sep hne
        have hleft := place_bound (a := a) (w := w) hw x
        have hright := place_bound (a := b) (w := v) hv y
        rw [← h] at hright
        have ht := norm_sub_le (center a - place (a::w) x.val) (center b - place (a::w) x.val)
        rw [sub_sub_sub_cancel_right, norm_sub_rev (center a), norm_sub_rev (center b) (center a)] at ht
        rw [norm_sub_rev (center a) (place (a::w) x.val),
          norm_sub_rev (center b) (place (a::w) x.val)] at ht
        linarith
      subst b
      exact (ih (admissible_tail hw) (admissible_tail hv) (inside_injective a h)).cons a

abbrev Part := {w : List Lattice // Admissible w} × sheet

instance : TopologicalSpace {w : List Lattice // Admissible w} := ⊥

instance : DiscreteTopology {w : List Lattice // Admissible w} := ⟨rfl⟩

def location (p : Part) : ℂ := place p.1.val p.2.val

lemma location_continuous : Continuous location := by
  exact continuous_prod_of_discrete_left.mpr (fun w => place_continuous w.property)

def Plane := Quotient (Setoid.ker location)

instance : TopologicalSpace Plane := instTopologicalSpaceQuotient

def embed : C(Plane,ℂ) :=
  ⟨Quotient.lift location (fun _ _ h => h), continuous_quot_lift _ location_continuous⟩

lemma embed_injective : Function.Injective embed := by
  intro p q
  refine Quotient.inductionOn₂ p q ?_
  intro p q h
  exact Quotient.sound h


lemma place_append (w v : List Lattice) (z : ℂ) :
    place (w ++ v) z = place w (place v z) := by
  induction w with
  | nil => rfl
  | cons a w ih => change inside a (place (w ++ v) z) = inside a (place w (place v z)); rw [ih]

lemma Matches.place_eq {w v : List Lattice} {x y : sheet} (h : Matches w x v y) :
    place w x.val = place v y.val := by
  cases h with
  | same => rfl
  | up _ _ _ _ _ he => rw [place_append, he]; rfl
  | down _ _ _ _ _ he => rw [place_append, he]; rfl

def root : C(sheet, Plane) :=
  ⟨fun z => @Quotient.mk' Part (Setoid.ker location) (⟨[], by simp [Admissible]⟩, z),
    continuous_quotient_mk'.comp (continuous_const.prodMk continuous_id)⟩

def shiftPoint (a : Lattice) (z : sheet) : sheet :=
  ⟨z.val + center a, fun b => by
    have h := z.property (b + -a)
    rw [center_add, center_neg] at h
    convert h using 2 <;> abel⟩

lemma shiftPoint_continuous (a : Lattice) : Continuous (shiftPoint a) :=
  (continuous_subtype_val.add continuous_const).subtype_mk _

def shiftPart (a : Lattice) : Part → Part
  | (⟨[], _⟩, z) => (⟨[], by simp [Admissible]⟩, shiftPoint a z)
  | (⟨b::w, hw⟩, z) => (⟨(b+a)::w, hw⟩, z)

lemma shiftPart_continuous (a : Lattice) : Continuous (shiftPart a) := by
  apply continuous_prod_of_discrete_left.mpr
  rintro ⟨w,hw⟩
  cases w with
  | nil => exact continuous_const.prodMk (shiftPoint_continuous a)
  | cons b w => exact continuous_const.prodMk continuous_id

lemma location_shiftPart (a : Lattice) (p : Part) :
    location (shiftPart a p) = location p + center a := by
  obtain ⟨⟨w,hw⟩,z⟩ := p
  cases w with
  | nil => rfl
  | cons b w =>
    change center (b+a) + radialInv (place w z.val) = (center b + radialInv (place w z.val)) + center a
    rw [center_add]
    abel

def shift (a : Lattice) : C(Plane,Plane) :=
  ⟨Quotient.map' (shiftPart a) (by
    intro p q h
    change location p = location q at h
    change location (shiftPart a p) = location (shiftPart a q)
    rw [location_shiftPart,location_shiftPart,h]),
    (shiftPart_continuous a).quotient_map' _⟩

lemma embed_shift (a : Lattice) (x : Plane) :
    embed (shift a x) = embed x + center a := by
  induction x using Quotient.inductionOn with
  | _ p => exact location_shiftPart a p

lemma shift_root (a : Lattice) (x : sheet) :
    shift a (root x) = root (shiftPoint a x) := rfl

end NestedPlane

namespace NestedPlane

/- Lattice translation gives a torus with one triangular hole. The two copies of
   this torus are realized by the signed distance to the boundary. Their union
   identifies the two copies exactly along the boundary. -/

abbrev Torus := AddCircle (4 : ℝ) × AddCircle (4 : ℝ)

def tor (z : ℂ) : Torus := ((z.re : AddCircle (4 : ℝ)), (z.im : AddCircle (4 : ℝ)))

lemma tor_continuous : Continuous tor :=
  ((AddCircle.continuous_mk' 4).comp Complex.continuous_re).prodMk
    ((AddCircle.continuous_mk' 4).comp Complex.continuous_im)

lemma tor_eq_iff {z w : ℂ} : tor z = tor w ↔ ∃ a : Lattice, z = w + center a := by
  have key (x y : ℝ) : (x : AddCircle (4 : ℝ)) = (y : AddCircle (4 : ℝ)) ↔
      ∃ a : ℤ, x = y + 4 * a := by
    rw [← sub_eq_zero, ← AddCircle.coe_sub, AddCircle.coe_eq_zero_iff]
    constructor <;> rintro ⟨a, ha⟩ <;> refine ⟨a, ?_⟩ <;> simp [zsmul_eq_mul] at * <;> linarith
  change ((z.re : AddCircle (4 : ℝ)), (z.im : AddCircle (4 : ℝ))) = (_, _) ↔ _
  rw [Prod.mk.injEq, key, key]
  constructor
  · rintro ⟨⟨a, ha⟩, ⟨b, hb⟩⟩
    exact ⟨(a,b), Complex.ext (by simpa [center_re] using ha) (by simpa [center_im] using hb)⟩
  · rintro ⟨⟨a,b⟩, rfl⟩
    exact ⟨⟨a, by simp [center_re]⟩, ⟨b, by simp [center_im]⟩⟩

lemma tor_add_center (z : ℂ) (a : Lattice) : tor (z + center a) = tor z :=
  tor_eq_iff.mpr ⟨a,rfl⟩

lemma center_injective : Function.Injective center := by
  intro a b h
  by_contra hn
  have hs := center_sep hn
  rw [h,sub_self,norm_zero] at hs
  norm_num at hs

lemma tor_open : IsOpenMap tor :=
  ((QuotientAddGroup.isOpenMap_coe.prodMap QuotientAddGroup.isOpenMap_coe).comp
    Complex.equivRealProdCLM.toHomeomorph.isOpenMap)

lemma add_center_mem_sheet (z : ℂ) (a : Lattice) :
    z + center a ∈ sheet ↔ z ∈ sheet := by
  constructor
  · intro h
    have he (b : Lattice) : z + center a - center (b+a) = z - center b := by
      rw [center_add]; abel
    intro b
    exact he b ▸ h (b+a)
  · intro h b
    have he : z - center (b + -a) = z + center a - center b := by
      rw [center_add,center_neg]; abel
    exact he ▸ h (b + -a)

abbrev B := Set.range (fun z : sheet => tor z.val)

def base (z : sheet) : B := ⟨tor z.val, ⟨z,rfl⟩⟩

lemma base_continuous : Continuous base :=
  (tor_continuous.comp continuous_subtype_val).subtype_mk _

lemma base_surjective : Function.Surjective base := by
  rintro ⟨x, z,rfl⟩
  exact ⟨z,rfl⟩

lemma base_eq_iff {z w : sheet} : base z = base w ↔ ∃ a : Lattice, z.val = w.val + center a := by
  rw [Subtype.ext_iff]
  exact tor_eq_iff

lemma base_open : IsOpenMap base := by
  have hp : tor ⁻¹' B = sheet := by
    ext z
    constructor
    · rintro ⟨w,hw⟩
      obtain ⟨a,ha⟩ := tor_eq_iff.mp hw.symm
      rw [ha,add_center_mem_sheet]
      exact w.property
    · intro hz
      exact ⟨⟨z,hz⟩,rfl⟩
  exact (tor_open.restrictPreimage B).comp (Homeomorph.setCongr hp.symm).isOpenMap

def seamT : Set Torus := tor '' {z : ℂ | gauge z = 1}

lemma seamT_nonempty : seamT.Nonempty := by
  refine ⟨tor (⟨1/2,0⟩ : ℂ), ⟨1/2,0⟩, ?_, rfl⟩
  norm_num [gauge]

lemma seamT_closed : IsClosed seamT := by
  apply IsCompact.isClosed
  apply IsCompact.image _ tor_continuous
  apply (isCompact_closedBall (0 : ℂ) 1).of_isClosed_subset
    (isClosed_eq gauge_continuous continuous_const)
  intro z hz
  rw [Metric.mem_closedBall,dist_zero_right]
  exact (norm_le_gauge z).trans_eq hz

lemma tor_seam_iff {z : ℂ} : tor z ∈ seamT ↔ ∃ a : Lattice, gauge (z - center a) = 1 := by
  constructor
  · rintro ⟨w,hw,hzw⟩
    obtain ⟨a,ha⟩ := tor_eq_iff.mp hzw.symm
    exact ⟨a,by rwa [ha,add_sub_cancel_right]⟩
  · rintro ⟨a,ha⟩
    refine ⟨z - center a, ha, tor_eq_iff.mpr ⟨-a, ?_⟩⟩
    rw [center_neg,sub_eq_add_neg]

def seamDist (x : Torus) : ℝ := Metric.infDist x seamT

lemma seamDist_zero (x : Torus) : seamDist x = 0 ↔ x ∈ seamT :=
  (seamT_closed.mem_iff_infDist_zero seamT_nonempty).symm

def signed (b : Bool) (x : Torus) : ℝ := if b then -seamDist x else seamDist x

lemma signed_continuous (b : Bool) : Continuous (signed b) := by
  cases b
  · exact Metric.continuous_infDist_pt (s := seamT)
  · exact (Metric.continuous_infDist_pt (s := seamT)).neg

lemma signed_eq_iff {b c : Bool} {x : Torus} : signed b x = signed c x ↔
    b = c ∨ x ∈ seamT := by
  rw [← seamDist_zero]
  cases b <;> cases c <;> simp [signed] <;> constructor <;> intro h <;> linarith

def doubleApply (p : Bool × B) : Torus × ℝ := (p.2.val, signed p.1 p.2.val)

abbrev Double := Set.range doubleApply

def doubleMk (p : Bool × B) : Double := ⟨doubleApply p,p,rfl⟩

lemma doubleMk_continuous : Continuous doubleMk := by
  apply Continuous.subtype_mk
  apply continuous_prod_of_discrete_left.mpr
  intro b
  exact continuous_subtype_val.prodMk ((signed_continuous b).comp continuous_subtype_val)

lemma doubleMk_surjective : Function.Surjective doubleMk := by
  rintro ⟨x,p,rfl⟩
  exact ⟨p,rfl⟩

lemma doubleMk_eq_iff {b c : Bool} {z w : B} : doubleMk (b,z) = doubleMk (c,w) ↔
    z = w ∧ (b = c ∨ z.val ∈ seamT) := by
  rw [Subtype.ext_iff]
  change ((z.val,signed b z.val) = (w.val,signed c w.val)) ↔ _
  rw [Prod.mk.injEq]
  constructor
  · intro h
    have he : z = w := Subtype.ext h.1
    subst w
    exact ⟨rfl,signed_eq_iff.mp h.2⟩
  · rintro ⟨rfl,h⟩
    exact ⟨rfl,signed_eq_iff.mpr h⟩

def doubleBase (p : Double) : B := ⟨p.val.1, by
  obtain ⟨q,hq⟩ := p.property
  exact (congrArg Prod.fst hq) ▸ q.2.property⟩

lemma doubleBase_continuous : Continuous doubleBase :=
  (continuous_fst.comp continuous_subtype_val).subtype_mk _

@[simp] lemma doubleBase_mk (p : Bool × B) : doubleBase (doubleMk p) = p.2 := rfl

lemma doubleMk_quotient [CompactSpace B] : IsQuotientMap doubleMk :=
  IsQuotientMap.of_surjective_continuous doubleMk_surjective doubleMk_continuous

def wordSide (w : List Lattice) : Bool := decide (w.length % 2 = 1)

lemma wordSide_append (w : List Lattice) (a : Lattice) :
    wordSide (w ++ [a]) = !(wordSide w) := by
  unfold wordSide
  simp only [List.length_append,List.length_singleton]
  by_cases h : w.length % 2 = 1
  · have h' : ¬ (w.length + 1) % 2 = 1 := by omega
    simp [h,h']
  · have h' : (w.length + 1) % 2 = 1 := by omega
    simp [h,h']

lemma wordSide_append_ne (w : List Lattice) (a : Lattice) :
    wordSide (w ++ [a]) ≠ wordSide w := by
  rw [wordSide_append]
  cases wordSide w <;> decide

def partForward (p : Part) : Double := doubleMk (wordSide p.1.val, base p.2)

lemma partForward_continuous : Continuous partForward := by
  apply doubleMk_continuous.comp
  exact ((continuous_of_discreteTopology (f := fun w : {w : List Lattice // Admissible w} =>
    wordSide w.val)).comp continuous_fst).prodMk (base_continuous.comp continuous_snd)

lemma partForward_factors : Function.FactorsThrough partForward location := by
  intro p q hp
  obtain ⟨⟨w,hw⟩,z⟩ := p
  obtain ⟨⟨v,hv⟩,y⟩ := q
  have hm := place_matches hw hv z y hp
  suffices hs : doubleMk (wordSide w, base z) = doubleMk (wordSide v, base y) from hs
  have partner {a : Lattice} {x y : sheet} {b c : Bool}
      (hn : gauge y.val = 1) (he : x.val = inside a y.val) :
      doubleMk (b,base x) = doubleMk (c,base y) := by
    have hs : x.val = y.val + center a := by rw [he, inside, radialInv_seam hn, add_comm]
    exact doubleMk_eq_iff.mpr ⟨base_eq_iff.mpr ⟨a,hs⟩,
      Or.inr (tor_seam_iff.mpr ⟨a, by rwa [hs,add_sub_cancel_right]⟩)⟩
  cases hm with
  | same => rfl
  | up => exact partner (by assumption) (by assumption)
  | down => exact (partner (by assumption) (by assumption)).symm

def project : C(Plane,Double) :=
  ⟨Quotient.lift partForward (fun _ _ h => partForward_factors h),
    continuous_quot_lift _ partForward_continuous⟩

def planeMk (p : Part) : Plane := @Quotient.mk' Part (Setoid.ker location) p

lemma planeMk_quotient : IsQuotientMap planeMk := isQuotientMap_quotient_mk'

@[simp] lemma project_mk (p : Part) : project (planeMk p) = partForward p := rfl

@[simp] lemma project_root (z : sheet) : project (root z) = doubleMk (false,base z) := rfl

lemma project_shift (a : Lattice) (z : Plane) : project (shift a z) = project z := by
  induction z using Quotient.inductionOn with
  | _ p =>
    obtain ⟨⟨w,hw⟩,x⟩ := p
    cases w with
    | nil => exact doubleMk_eq_iff.mpr ⟨base_eq_iff.mpr ⟨a,rfl⟩,Or.inl rfl⟩
    | cons b w => rfl

end NestedPlane

private lemma squareTranslateCoordinate {x y : ℝ} {a : ℤ}
    (hx : x ∈ Set.Icc 0 4) (hy : y ∈ Set.Icc 0 4) (h : x = y + 4*(a : ℝ)) :
    x = y ∨ x = 0 ∧ y = 4 ∨ x = 4 ∧ y = 0 := by
  have hl : (-1 : ℝ) ≤ (a : ℝ) := by linarith [hx.1,hy.2]
  have hu : (a : ℝ) ≤ 1 := by linarith [hx.2,hy.1]
  have hl' : (-1 : ℤ) ≤ a := by exact_mod_cast hl
  have hu' : a ≤ (1 : ℤ) := by exact_mod_cast hu
  have ha : a = -1 ∨ a = 0 ∨ a = 1 := by omega
  rcases ha with rfl | rfl | rfl <;> norm_num at h
  · exact Or.inr (Or.inl ⟨by linarith [hx.1,hy.2], by linarith [hx.1,hy.2]⟩)
  · exact Or.inl h
  · exact Or.inr (Or.inr ⟨by linarith [hx.2,hy.1], by linarith [hx.2,hy.1]⟩)

namespace HandleTile

def diskX (x : ℝ) : ℝ := 1 - 2 * Real.arccos x / Real.pi
def diskHeight (x : ℝ) : ℝ := Real.sqrt (1 - x^2)
def trapHeight (u : ℝ) : ℝ := min 1 (2 * (1 - |u|))

abbrev Trapezoid := {p : ℝ × ℝ // |p.1| ≤ 1 ∧ 0 ≤ p.2 ∧ p.2 ≤ trapHeight p.1}

lemma diskX_bounds (x : ℝ) : |diskX x| ≤ 1 := by
  have hp := Real.pi_pos
  rw [abs_le]
  constructor
  · have le := (div_le_iff₀ hp).mpr (show 2 * Real.arccos x ≤ 2 * Real.pi by
      linarith [Real.arccos_le_pi x])
    unfold diskX
    linarith
  · exact sub_le_self _ (div_nonneg (by linarith [Real.arccos_nonneg x]) hp.le)

lemma trapHeight_nonneg {u : ℝ} (hu : |u| ≤ 1) : 0 ≤ trapHeight u := by
  unfold trapHeight
  apply le_min <;> linarith

lemma trapHeight_pos {u : ℝ} (hu : |u| < 1) : 0 < trapHeight u := by
  unfold trapHeight
  apply lt_min <;> linarith

lemma disk_re_mem (z : UpperDisk) : z.val.val.re ∈ Icc (-1 : ℝ) 1 := by
  have hb : ‖z.val.val‖ ≤ 1 := by
    have := z.val.property
    simpa only [Metric.mem_closedBall, dist_zero_right] using this
  exact abs_le.mp ((Complex.abs_re_le_norm _).trans hb)

lemma disk_im_le_height (z : UpperDisk) : z.val.val.im ≤ diskHeight z.val.val.re := by
  have hb : ‖z.val.val‖ ≤ 1 := by
    have := z.val.property
    simpa only [Metric.mem_closedBall, dist_zero_right] using this
  have h2 : ‖z.val.val‖ ^ 2 ≤ 1 := by nlinarith [norm_nonneg z.val.val]
  have hs := Complex.sq_norm_sub_sq_re z.val.val
  apply (Real.le_sqrt z.property (by nlinarith [sq_nonneg z.val.val.im])).mpr
  linarith

lemma diskHeight_zero_iff {x : ℝ} (hx : x ∈ Icc (-1 : ℝ) 1) :
    diskHeight x = 0 ↔ x = -1 ∨ x = 1 := by
  unfold diskHeight
  rw [Real.sqrt_eq_zero']
  constructor
  · intro h
    by_contra hn
    push_neg at hn
    have hlo : -1 < x := lt_of_le_of_ne hx.1 (Ne.symm hn.1)
    have hhi : x < 1 := lt_of_le_of_ne hx.2 hn.2
    nlinarith [mul_pos (show 0 < 1+x by linarith) (show 0 < 1-x by linarith)]
  · rintro (rfl | rfl) <;> norm_num

lemma diskX_one : diskX 1 = 1 := by simp [diskX, Real.arccos_one]
lemma diskX_neg_one : diskX (-1) = -1 := by
  rw [diskX,Real.arccos_neg_one,mul_div_cancel_right₀ _ Real.pi_ne_zero]
  norm_num

lemma diskX_inj : InjOn diskX (Icc (-1 : ℝ) 1) := by
  intro a ha b hb h
  have hc : Real.arccos a = Real.arccos b := by
    unfold diskX at h
    have hs : 2 * Real.arccos a / Real.pi = 2 * Real.arccos b / Real.pi := by linarith
    have hd := (div_left_inj' Real.pi_ne_zero).mp hs
    linarith
  exact Real.strictAntiOn_arccos.injOn ha hb hc

lemma roof_zero_of_diskHeight_zero {x : ℝ} (hx : x ∈ Icc (-1 : ℝ) 1)
    (h : diskHeight x = 0) : trapHeight (diskX x) = 0 := by
  obtain (rfl | rfl) := (diskHeight_zero_iff hx).mp h
  · rw [diskX_neg_one]; norm_num [trapHeight]
  · rw [diskX_one]; norm_num [trapHeight]

lemma roof_pos_of_diskHeight_ne {x : ℝ} (hx : x ∈ Icc (-1 : ℝ) 1)
    (h : diskHeight x ≠ 0) : 0 < trapHeight (diskX x) := by
  apply trapHeight_pos
  refine lt_of_le_of_ne (diskX_bounds x) (fun he => h ?_)
  apply (diskHeight_zero_iff hx).mpr
  rcases (abs_eq (show (0 : ℝ) ≤ 1 by norm_num)).mp he with he' | he'
  · exact Or.inr (diskX_inj hx (by norm_num) (he'.trans diskX_one.symm))
  · exact Or.inl (diskX_inj hx (by norm_num) (he'.trans diskX_neg_one.symm))

def trapY (z : UpperDisk) : ℝ :=
  trapHeight (diskX z.val.val.re) * (z.val.val.im / diskHeight z.val.val.re)

lemma trapY_bounds (z : UpperDisk) : 0 ≤ trapY z ∧ trapY z ≤ trapHeight (diskX z.val.val.re) := by
  have hr := trapHeight_nonneg (diskX_bounds z.val.val.re)
  have hh : 0 ≤ diskHeight z.val.val.re := Real.sqrt_nonneg _
  have hi : z.val.val.im / diskHeight z.val.val.re ≤ 1 := by
    rcases hh.eq_or_lt with he | hl
    · simp [← he]
    · exact (div_le_iff₀ hl).mpr (by simpa using disk_im_le_height z)
  constructor
  · exact mul_nonneg hr (div_nonneg z.property hh)
  · exact mul_le_of_le_one_right hr hi

lemma continuous_diskX : Continuous diskX := by
  unfold diskX
  fun_prop

lemma continuous_diskHeight : Continuous diskHeight := by
  unfold diskHeight
  fun_prop

lemma continuous_trapHeight : Continuous trapHeight := by
  unfold trapHeight
  fun_prop

lemma continuous_trapY : Continuous trapY := by
  have hre : Continuous (fun z : UpperDisk => z.val.val.re) :=
    Complex.continuous_re.comp (continuous_subtype_val.comp continuous_subtype_val)
  have him : Continuous (fun z : UpperDisk => z.val.val.im) :=
    Complex.continuous_im.comp (continuous_subtype_val.comp continuous_subtype_val)
  have hroof := continuous_trapHeight.comp (continuous_diskX.comp hre)
  rw [continuous_iff_continuousAt]
  intro z
  by_cases hz : diskHeight z.val.val.re = 0
  · have hz' := roof_zero_of_diskHeight_zero (disk_re_mem z) hz
    have hy : trapY z = 0 := le_antisymm ((trapY_bounds z).2.trans_eq hz') (trapY_bounds z).1
    have htop := hroof.continuousAt (x := z)
    change Filter.Tendsto (fun w : UpperDisk => trapHeight (diskX w.val.val.re))
      (𝓝 z) (𝓝 (trapHeight (diskX z.val.val.re))) at htop
    rw [hz'] at htop
    show Filter.Tendsto trapY (𝓝 z) (𝓝 (trapY z))
    rw [hy]
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds htop
      (fun w => (trapY_bounds w).1) (fun w => (trapY_bounds w).2)
  · exact hroof.continuousAt.mul (him.continuousAt.div
      (continuous_diskHeight.comp hre).continuousAt hz)

def toTrap (z : UpperDisk) : Trapezoid :=
  ⟨(diskX z.val.val.re, trapY z), diskX_bounds _, trapY_bounds z⟩

lemma toTrap_continuous : Continuous toTrap :=
  ((continuous_diskX.comp (Complex.continuous_re.comp
    (continuous_subtype_val.comp continuous_subtype_val))).prodMk continuous_trapY).subtype_mk _

lemma toTrap_injective : Function.Injective toTrap := by
  intro z w h
  have hx : z.val.val.re = w.val.val.re := diskX_inj (disk_re_mem z) (disk_re_mem w)
    (congrArg (fun x : Trapezoid => x.val.1) h)
  have he := congrArg (fun x : Trapezoid => x.val.2) h
  change trapY z = trapY w at he
  apply Subtype.ext
  apply Subtype.ext
  apply Complex.ext hx
  by_cases hz : diskHeight z.val.val.re = 0
  · have hw := (disk_im_le_height w)
    rw [← hx,hz] at hw
    have hh := disk_im_le_height z
    rw [hz] at hh
    linarith [z.property,w.property]
  · unfold trapY at he
    rw [← hx] at he
    exact (div_left_inj' hz).mp
      (mul_left_cancel₀ (roof_pos_of_diskHeight_ne (disk_re_mem z) hz).ne' he)

lemma toTrap_surjective : Function.Surjective toTrap := by
  intro p
  obtain ⟨⟨u,v⟩,hu,hv,hvr⟩ := p
  change |u| ≤ 1 at hu
  change 0 ≤ v at hv
  change v ≤ trapHeight u at hvr
  let θ := Real.pi * (1-u)/2
  let x := Real.cos θ
  have hu' := abs_le.mp hu
  have hθ : 0 ≤ θ ∧ θ ≤ Real.pi := by
    unfold θ
    constructor <;> nlinarith [mul_nonneg Real.pi_pos.le (show 0 ≤ 1-u by linarith),
      mul_nonneg Real.pi_pos.le (show 0 ≤ 1+u by linarith)]
  have hdx : diskX x = u := by
    change diskX (Real.cos θ) = u
    rw [diskX, Real.arccos_cos hθ.1 hθ.2]
    unfold θ
    field_simp
    <;> ring
  let y := diskHeight x * (v / trapHeight u)
  have hh : 0 ≤ diskHeight x := Real.sqrt_nonneg _
  have hr := trapHeight_nonneg hu
  have hy : 0 ≤ y ∧ y ≤ diskHeight x := by
    have ht : v / trapHeight u ≤ 1 := by
      rcases hr.eq_or_lt with he | hl
      · simp [← he]
      · exact (div_le_iff₀ hl).mpr (by simpa using hvr)
    exact ⟨mul_nonneg hh (div_nonneg hv hr), mul_le_of_le_one_right hh ht⟩
  let w : ℂ := ⟨x,y⟩
  have hx : x^2 ≤ 1 := by
    have h := Real.abs_cos_le_one θ
    have hh := abs_le.mp h
    nlinarith [mul_nonneg (show 0 ≤ 1-x by exact sub_nonneg.mpr hh.2)
      (show 0 ≤ 1+x by have : -1 ≤ x := hh.1; linarith)]
  have hz : ‖w‖ ≤ 1 := by
    have he := Real.sq_sqrt (sub_nonneg.mpr hx)
    have hsq := Complex.sq_norm w
    change ‖w‖ ^ 2 = x*x+y*y at hsq
    change diskHeight x ^ 2 = _ at he
    by_contra! hn
    nlinarith [mul_nonneg (sub_nonneg.mpr hy.2)
        (add_nonneg hh hy.1), mul_pos (sub_pos.mpr hn) (show 0 < ‖w‖+1 by positivity)]
  let z : UpperDisk := ⟨⟨w, by simpa only [Metric.mem_closedBall, dist_zero_right] using hz⟩, hy.1⟩
  refine ⟨z,Subtype.ext (Prod.ext hdx ?_)⟩
  change trapHeight (diskX x) * (y / diskHeight x) = v
  rw [hdx]
  by_cases hh' : diskHeight x = 0
  · have hroof := roof_zero_of_diskHeight_zero (disk_re_mem z) hh'
    change trapHeight (diskX x) = 0 at hroof
    rw [hdx] at hroof
    rw [hroof] at hvr ⊢
    simpa using le_antisymm hv hvr
  · by_cases hr' : trapHeight u = 0
    · rw [hr'] at hvr ⊢
      simpa using le_antisymm hv hvr
    · dsimp [y]
      field_simp

instance : CompactSpace UpperDisk :=
  isCompact_iff_compactSpace.mp (isClosed_le continuous_const
    (Complex.continuous_im.comp continuous_subtype_val)).isCompact

def toTrapHomeo : UpperDisk ≃ₜ Trapezoid :=
  Continuous.homeoOfEquivCompactToT2
    (f := Equiv.ofBijective toTrap ⟨toTrap_injective,toTrap_surjective⟩) toTrap_continuous

lemma trapX_of_edge {e : ℕ} (he : e ≤ 3) (t : unitInterval) :
    diskX (edgePoint 2 e t).val.re = 1 - ((e : ℝ) + t.val)/2 := by
  let θ := 2 * Real.pi * ((e : ℝ) + t.val)/(4 * (2 : ℕ) : ℝ)
  have hθ : 0 ≤ θ ∧ θ ≤ Real.pi := by
    have hc : (e : ℝ) ≤ 3 := by exact_mod_cast he
    change 0 ≤ 2 * Real.pi * ((e : ℝ) + t.val)/(4 * (2 : ℕ) : ℝ) ∧
      2 * Real.pi * ((e : ℝ) + t.val)/(4 * (2 : ℕ) : ℝ) ≤ Real.pi
    norm_num
    constructor
    · exact div_nonneg (mul_nonneg (mul_nonneg (by norm_num) Real.pi_pos.le)
        (add_nonneg (Nat.cast_nonneg _) t.2.1)) (by norm_num)
    · nlinarith [mul_nonneg Real.pi_pos.le (show 0 ≤ 4-((e : ℝ) + t.val) by linarith [t.2.2])]
  change diskX (Circle.exp θ : ℂ).re = _
  rw [Circle.coe_exp,Complex.exp_mul_I,← Complex.ofReal_cos,← Complex.ofReal_sin]
  simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re,
    Complex.ofReal_im, mul_zero, zero_mul, sub_zero, add_zero]
  rw [diskX,Real.arccos_cos hθ.1 hθ.2]
  dsimp [θ]
  norm_num
  field_simp
  <;> ring

lemma trapY_of_edge (z : UpperDisk) (hz : ‖z.val.val‖ = 1) :
    trapY z = trapHeight (diskX z.val.val.re) := by
  have h : diskHeight z.val.val.re = z.val.val.im := by
    have he := Complex.sq_norm_sub_sq_re z.val.val
    rw [hz,one_pow] at he
    rw [diskHeight,he,Real.sqrt_sq z.property]
  unfold trapY
  by_cases hh : diskHeight z.val.val.re = 0
  · rw [roof_zero_of_diskHeight_zero (disk_re_mem z) hh,zero_mul]
  · conv_lhs => rw [← h]
    rw [div_self hh,mul_one]

end HandleTile

namespace HandleTile

def sourceTriangle (i : Fin 5) (p : ℝ × ℝ) : Prop :=
  match i with
  | 0 => 6*p.1 - p.2 ≥ 2 ∧ 0 ≤ p.2 ∧ 2*p.1 + p.2 ≤ 2
  | 1 => 3*p.1 + p.2 ≥ 1 ∧ 6*p.1 - p.2 ≤ 2 ∧ p.2 ≤ 1
  | 2 => 0 ≤ p.2 ∧ 3*p.1 + p.2 ≤ 1 ∧ -3*p.1 + p.2 ≤ 1
  | 3 => -3*p.1 + p.2 ≥ 1 ∧ -6*p.1 - p.2 ≤ 2 ∧ p.2 ≤ 1
  | 4 => -6*p.1 - p.2 ≥ 2 ∧ 0 ≤ p.2 ∧ -2*p.1 + p.2 ≤ 2

def targetTriangle (i : Fin 5) (p : ℝ × ℝ) : Prop :=
  match i with
  | 0 => 0 ≤ p.1 ∧ 2*p.1 ≤ p.2 ∧ 6*p.1 + p.2 ≤ 4
  | 1 => p.2 ≤ 4 ∧ 6*p.1 + 4 ≤ 7*p.2 ∧ 4 ≤ 6*p.1 + p.2
  | 2 => 3 ≤ 2*p.1 + 2*p.2 ∧ 14*p.2 ≤ 12*p.1 + 8 ∧ 14*p.1 ≤ 12*p.2 + 8
  | 3 => p.1 ≤ 4 ∧ 6*p.2 + 4 ≤ 7*p.1 ∧ 4 ≤ 6*p.2 + p.1
  | 4 => 0 ≤ p.2 ∧ 2*p.2 ≤ p.1 ∧ 6*p.2 + p.1 ≤ 4

/- Five affine pieces identify the upper half of the polygon with a fundamental
   square minus the interior of its triangular hole. -/

def affineTile (i : Fin 5) (p : ℝ × ℝ) : ℝ × ℝ :=
  match i with
  | 0 => (-3*p.1/4 - 3*p.2/8 + 3/4, -3*p.1/2 + 13*p.2/4 + 3/2)
  | 1 => (-8*p.1 + 5*p.2/6 + 19/6, 3*p.2 + 1)
  | 2 => (-3*p.1/4 + 13*p.2/4 + 3/4, 3*p.1/4 + 13*p.2/4 + 3/4)
  | 3 => (3*p.2 + 1, 8*p.1 + 5*p.2/6 + 19/6)
  | 4 => (3*p.1/2 + 13*p.2/4 + 3/2, 3*p.1/4 - 3*p.2/8 + 3/4)

def affineTileInv (i : Fin 5) (p : ℝ × ℝ) : ℝ × ℝ :=
  match i with
  | 0 => (-13*p.1/12 - p.2/8 + 1, -p.1/2 + p.2/4)
  | 1 => (-p.1/8 + 5*p.2/144 + 13/36, p.2/3 - 1/3)
  | 2 => (-2*p.1/3 + 2*p.2/3, 2*p.1/13 + 2*p.2/13 - 3/13)
  | 3 => (-5*p.1/144 + p.2/8 - 13/36, p.1/3 - 1/3)
  | 4 => (p.1/8 + 13*p.2/12 - 1, p.1/4 - p.2/2)

lemma sourceTriangle_closed (i : Fin 5) : IsClosed {p | sourceTriangle i p} := by
  fin_cases i <;> simp [sourceTriangle, setOf_and]
  all_goals apply IsClosed.inter
  all_goals
    first
    | apply IsClosed.inter <;> apply isClosed_le <;> fun_prop
    | apply isClosed_le <;> fun_prop

lemma affineTile_continuous (i : Fin 5) : Continuous (affineTile i) := by
  change Continuous (fun p => affineTile i p)
  fin_cases i <;> simp [affineTile] <;> constructor <;> fun_prop

lemma affineTile_on_overlap {i j : Fin 5} {p : ℝ × ℝ}
    (hi : sourceTriangle i p) (hj : sourceTriangle j p) :
    affineTile i p = affineTile j p := by
  fin_cases i <;> fin_cases j <;>
    simp only [sourceTriangle, affineTile, Fin.reduceFinMk] at hi hj ⊢
  all_goals first | rfl | (apply Prod.ext <;> dsimp <;> linarith [hi.1,hi.2.1,hi.2.2,hj.1,hj.2.1,hj.2.2])

lemma trapezoid_triangles (p : Trapezoid) : ∃ i, sourceTriangle i p.val := by
  obtain ⟨⟨x,y⟩, hx, hy, ht⟩ := p
  change |x| ≤ 1 at hx
  change 0 ≤ y at hy
  change y ≤ min 1 (2*(1-|x|)) at ht
  have htop := le_min_iff.mp ht
  have hr : 2*x+y ≤ 2 := by linarith [le_abs_self x]
  have hl : -2*x+y ≤ 2 := by linarith [neg_le_abs x]
  by_cases h0 : 2 ≤ 6*x-y
  · exact ⟨0,h0,hy,hr⟩
  by_cases h4 : 2 ≤ -6*x-y
  · exact ⟨4,h4,hy,hl⟩
  by_cases h1 : 1 ≤ 3*x+y
  · exact ⟨1,h1,le_of_not_ge h0,htop.1⟩
  by_cases h3 : 1 ≤ -3*x+y
  · exact ⟨3,h3,le_of_not_ge h4,htop.1⟩
  exact ⟨2,hy,le_of_not_ge h1,le_of_not_ge h3⟩

def toHoleTile (p : Trapezoid) : ℝ × ℝ :=
  affineTile (trapezoid_triangles p).choose p.val

lemma toHoleTile_eq (p : Trapezoid) {i : Fin 5} (h : sourceTriangle i p.val) :
    toHoleTile p = affineTile i p.val :=
  affineTile_on_overlap (trapezoid_triangles p).choose_spec h

lemma continuous_on_closed_finite_cover {A B J : Type*} [TopologicalSpace A] [TopologicalSpace B]
    [Finite J] {s : J → Set A} (hs : ∀ j, IsClosed (s j)) (hu : ⋃ j, s j = univ)
    {f : A → B} (hf : ∀ j, ContinuousOn f (s j)) : Continuous f := by
  rw [continuous_iff_isClosed]
  intro t ht
  rw [← univ_inter (f ⁻¹' t),← hu,iUnion_inter]
  exact isClosed_iUnion_of_finite (fun j => (hf j).preimage_isClosed_of_isClosed (hs j) ht)

lemma toHoleTile_continuous : Continuous toHoleTile := by
  let s (i : Fin 5) : Set Trapezoid := Subtype.val ⁻¹' {p | sourceTriangle i p}
  apply continuous_on_closed_finite_cover (s := s)
  · exact fun i => (sourceTriangle_closed i).preimage continuous_subtype_val
  · exact iUnion_eq_univ_iff.mpr trapezoid_triangles
  · intro i
    exact ((affineTile_continuous i).comp continuous_subtype_val).continuousOn.congr
      (fun p hp => toHoleTile_eq p hp)

lemma affineTile_target (i : Fin 5) {p : ℝ × ℝ} (h : sourceTriangle i p) :
    targetTriangle i (affineTile i p) := by
  fin_cases i <;> simp only [sourceTriangle, targetTriangle, affineTile, Fin.reduceFinMk] at h ⊢
  all_goals rcases h with ⟨h₁,h₂,h₃⟩
  all_goals constructor
  all_goals first | linarith | (constructor <;> linarith)

lemma affineTile_source (i : Fin 5) {p : ℝ × ℝ} (h : targetTriangle i p) :
    sourceTriangle i (affineTileInv i p) := by
  fin_cases i <;> simp only [sourceTriangle, targetTriangle, affineTileInv, Fin.reduceFinMk] at h ⊢
  all_goals rcases h with ⟨h₁,h₂,h₃⟩
  all_goals constructor
  all_goals first | linarith | (constructor <;> linarith)

lemma affineTile_left_inv (i : Fin 5) (p : ℝ × ℝ) :
    affineTileInv i (affineTile i p) = p := by
  fin_cases i <;> simp [affineTile,affineTileInv,Prod.ext_iff] <;> constructor <;> ring

lemma affineTile_right_inv (i : Fin 5) (p : ℝ × ℝ) :
    affineTile i (affineTileInv i p) = p := by
  fin_cases i <;> simp [affineTile,affineTileInv,Prod.ext_iff] <;> constructor <;> ring

lemma targetOverlap {i j : Fin 5} {p : ℝ × ℝ}
    (hi : targetTriangle i p) (hj : targetTriangle j p) :
    affineTileInv i p = affineTileInv j p ∨ p = (0,0) := by
  fin_cases i <;> fin_cases j <;>
    simp only [targetTriangle,affineTileInv,Fin.reduceFinMk] at hi hj ⊢
  all_goals rcases hi with ⟨h₁,h₂,h₃⟩
  all_goals rcases hj with ⟨h₄,h₅,h₆⟩
  all_goals
    first
    | left; trivial
    | left; apply Prod.ext <;> dsimp <;> linarith
    | right; apply Prod.ext <;> dsimp <;> linarith

def HoleTile : Set (ℝ × ℝ) :=
  {p | 0 ≤ p.1 ∧ p.1 ≤ 4 ∧ 0 ≤ p.2 ∧ p.2 ≤ 4 ∧
    (2*p.1 ≤ p.2 ∨ 2*p.2 ≤ p.1 ∨ 3 ≤ 2*p.1+2*p.2)}

lemma targetTriangle_mem (i : Fin 5) {p : ℝ × ℝ} (h : targetTriangle i p) : p ∈ HoleTile := by
  fin_cases i <;> simp [targetTriangle, HoleTile] at h ⊢ <;>
    rcases h with ⟨h₁,h₂,h₃⟩
  all_goals refine ⟨by linarith,by linarith,by linarith,by linarith,?_⟩
  all_goals
    first
    | left; linarith
    | right; left; linarith
    | right; right; linarith

lemma targetTriangle_cover {p : ℝ × ℝ} (h : p ∈ HoleTile) : ∃ i, targetTriangle i p := by
  obtain ⟨x,y⟩ := p
  rcases h with ⟨hx,hX,hy,hY,hh⟩
  dsimp at hx hX hy hY hh
  by_cases h0 : 2*x ≤ y ∧ 6*x+y ≤ 4
  · exact ⟨0,hx,h0.1,h0.2⟩
  by_cases h4 : 2*y ≤ x ∧ 6*y+x ≤ 4
  · exact ⟨4,hy,h4.1,h4.2⟩
  by_cases h₁ : 6*x+4 ≤ 7*y
  · refine ⟨1,hY,h₁,?_⟩
    change 4 ≤ 6*x+y
    by_contra! he
    apply h0
    constructor <;> linarith
  by_cases h₃ : 6*y+4 ≤ 7*x
  · refine ⟨3,hX,h₃,?_⟩
    change 4 ≤ 6*y+x
    by_contra! he
    apply h4
    constructor <;> linarith
  refine ⟨2,?_,by change 14*y ≤ 12*x+8; linarith,by change 14*x ≤ 12*y+8; linarith⟩
  change 3 ≤ 2*x+2*y
  by_contra! hsum
  rcases hh with h | h | h
  · exact h0 ⟨h,by linarith⟩
  · exact h4 ⟨h,by linarith⟩
  · exact (not_le_of_gt hsum) h

lemma sourceTriangle_mem (i : Fin 5) {p : ℝ × ℝ} (h : sourceTriangle i p) :
     |p.1| ≤ 1 ∧ 0 ≤ p.2 ∧ p.2 ≤ trapHeight p.1 := by
  fin_cases i <;> simp [sourceTriangle,trapHeight,abs_le,le_min_iff] at h ⊢ <;>
    rcases h with ⟨h₁,h₂,h₃⟩
  all_goals refine ⟨⟨by linarith,by linarith⟩,by linarith,by linarith,?_⟩
  all_goals rw [abs_eq_max_neg]
  all_goals rcases le_total p.1 (-p.1) with h | h
  all_goals first | (rw [max_eq_right h]; linarith) | (rw [max_eq_left h]; linarith)

lemma toHoleTile_range : range toHoleTile = HoleTile := by
  ext p
  constructor
  · rintro ⟨q,rfl⟩
    exact targetTriangle_mem _ (affineTile_target _ (trapezoid_triangles q).choose_spec)
  · intro hp
    obtain ⟨i,hi⟩ := targetTriangle_cover hp
    have h := affineTile_source i hi
    let q : Trapezoid := ⟨_,sourceTriangle_mem _ h⟩
    exact ⟨q,(toHoleTile_eq q h).trans (affineTile_right_inv i p)⟩

lemma toHoleTile_fiber {a b : Trapezoid} (h : toHoleTile a = toHoleTile b) :
    a = b ∨ toHoleTile a = (0,0) := by
  obtain ⟨i,hi⟩ := trapezoid_triangles a
  obtain ⟨j,hj⟩ := trapezoid_triangles b
  have ha := toHoleTile_eq a hi
  have hb := toHoleTile_eq b hj
  have hti := affineTile_target i hi
  have htj := affineTile_target j hj
  rw [← ha] at hti
  rw [← hb,← h] at htj
  exact (targetOverlap hti htj).imp (fun he => Subtype.ext (by
    calc
      a.val = affineTileInv i (toHoleTile a) := by rw [ha,affineTile_left_inv]
      _ = affineTileInv j (toHoleTile a) := he
      _ = b.val := by rw [h,hb,affineTile_left_inv])) id

lemma edge0_toHoleTile (z : UpperDisk) (t : unitInterval)
    (hz : z.val = edgePoint 2 0 t) : toHoleTile (toTrap z) = (0,4*t.val) := by
  have hx := trapX_of_edge (e := 0) (by decide) t
  rw [← hz] at hx
  have hn : ‖z.val.val‖ = 1 := by rw [hz]; exact Circle.norm_coe _
  have hy := trapY_of_edge z hn
  change (toTrap z).val.1 = _ at hx
  change (toTrap z).val.2 = trapHeight (toTrap z).val.1 at hy
  norm_num at hx
  rw [hx] at hy
  have hp : 0 ≤ 1-t.val/2 := by linarith [t.2.2]
  rw [trapHeight,abs_of_nonneg hp,show 2*(1-(1-t.val/2)) = t.val by ring,
    min_eq_right t.2.2] at hy
  have hs : sourceTriangle 0 (toTrap z).val := by
    simp only [sourceTriangle,hx,hy]
    exact ⟨by linarith [t.2.1,t.2.2], by linarith [t.2.1,t.2.2], by linarith [t.2.1,t.2.2]⟩
  rw [toHoleTile_eq _ hs,affineTile,Prod.ext_iff]
  simp only [hx,hy]
  constructor <;> ring

lemma edge1_toHoleTile (z : UpperDisk) (t : unitInterval)
    (hz : z.val = edgePoint 2 1 t) : toHoleTile (toTrap z) = (4*t.val,4) := by
  have hx := trapX_of_edge (e := 1) (by decide) t
  rw [← hz] at hx
  have hn : ‖z.val.val‖ = 1 := by rw [hz]; exact Circle.norm_coe _
  have hy := trapY_of_edge z hn
  change (toTrap z).val.1 = _ at hx
  change (toTrap z).val.2 = trapHeight (toTrap z).val.1 at hy
  have hx' : (toTrap z).val.1 = 1/2-t.val/2 := by
    push_cast at hx
    linarith
  clear hx
  rw [hx'] at hy
  have hp : 0 ≤ 1/2-t.val/2 := by linarith [t.2.1,t.2.2]
  rw [trapHeight,abs_of_nonneg hp,min_eq_left (by linarith [t.2.1,t.2.2])] at hy
  have hy' : (toTrap z).val.2 = 1 := by linarith
  clear hy
  have hs : sourceTriangle 1 (toTrap z).val := by
    simp only [sourceTriangle,hx',hy']
    exact ⟨by linarith [t.2.1,t.2.2], by linarith [t.2.1,t.2.2], by linarith [t.2.1,t.2.2]⟩
  rw [toHoleTile_eq _ hs,affineTile,Prod.ext_iff]
  simp only [hx',hy']
  constructor <;> ring

lemma edge2_toHoleTile (z : UpperDisk) (t : unitInterval)
    (hz : z.val = edgePoint 2 2 t) : toHoleTile (toTrap z) = (4,4-4*t.val) := by
  have hx := trapX_of_edge (e := 2) (by decide) t
  rw [← hz] at hx
  have hn : ‖z.val.val‖ = 1 := by rw [hz]; exact Circle.norm_coe _
  have hy := trapY_of_edge z hn
  change (toTrap z).val.1 = _ at hx
  change (toTrap z).val.2 = trapHeight (toTrap z).val.1 at hy
  have hx' : (toTrap z).val.1 = -t.val/2 := by
    push_cast at hx
    linarith
  clear hx
  rw [hx'] at hy
  have hp : -t.val/2 ≤ 0 := by linarith [t.2.1,t.2.2]
  rw [trapHeight,abs_of_nonpos hp,min_eq_left (by linarith [t.2.1,t.2.2])] at hy
  have hy' : (toTrap z).val.2 = 1 := by linarith
  clear hy
  have hs : sourceTriangle 3 (toTrap z).val := by
    simp only [sourceTriangle,hx',hy']
    exact ⟨by linarith [t.2.1,t.2.2], by linarith [t.2.1,t.2.2], by linarith [t.2.1,t.2.2]⟩
  rw [toHoleTile_eq _ hs,affineTile,Prod.ext_iff]
  simp only [hx',hy']
  constructor <;> ring

lemma edge3_toHoleTile (z : UpperDisk) (t : unitInterval)
    (hz : z.val = edgePoint 2 3 t) : toHoleTile (toTrap z) = (4-4*t.val,0) := by
  have hx := trapX_of_edge (e := 3) (by decide) t
  rw [← hz] at hx
  have hn : ‖z.val.val‖ = 1 := by rw [hz]; exact Circle.norm_coe _
  have hy := trapY_of_edge z hn
  change (toTrap z).val.1 = _ at hx
  change (toTrap z).val.2 = trapHeight (toTrap z).val.1 at hy
  have hx' : (toTrap z).val.1 = -1/2-t.val/2 := by
    push_cast at hx
    linarith
  clear hx
  rw [hx'] at hy
  have hp : -1/2-t.val/2 ≤ 0 := by linarith [t.2.1,t.2.2]
  rw [trapHeight,abs_of_nonpos hp,min_eq_right (by linarith [t.2.1,t.2.2])] at hy
  have hy' : (toTrap z).val.2 = 1-t.val := by linarith
  clear hy
  have hs : sourceTriangle 4 (toTrap z).val := by
    simp only [sourceTriangle,hx',hy']
    exact ⟨by linarith [t.2.1,t.2.2], by linarith [t.2.1,t.2.2], by linarith [t.2.1,t.2.2]⟩
  rw [toHoleTile_eq _ hs,affineTile,Prod.ext_iff]
  simp only [hx',hy']
  constructor <;> ring

def holeSeam (p : ℝ × ℝ) : Prop :=
  p.2 ≤ 2*p.1 ∧ p.1 ≤ 2*p.2 ∧ 2*p.1 + 2*p.2 ≤ 3

lemma affineTile_seam (i : Fin 5) {p : ℝ × ℝ} (h : sourceTriangle i p) :
    holeSeam (affineTile i p) ↔ p.2 = 0 := by
  fin_cases i <;> simp only [holeSeam,sourceTriangle,affineTile,Fin.reduceFinMk] at h ⊢ <;>
    rcases h with ⟨h₁,h₂,h₃⟩
  all_goals constructor
  all_goals
    first
    | rintro ⟨ha,hb,hc⟩; linarith
    | intro hp; exact ⟨by linarith,by linarith,by linarith⟩

lemma toHoleTile_seam (p : Trapezoid) : holeSeam (toHoleTile p) ↔ p.val.2 = 0 := by
  obtain ⟨i,hi⟩ := trapezoid_triangles p
  rw [toHoleTile_eq _ hi]
  exact affineTile_seam i hi

lemma toHoleTile_origin {p : Trapezoid} (h : toHoleTile p = (0,0)) :
    p.val = (1,0) ∨ p.val = (-1,0) := by
  obtain ⟨i,hi⟩ := trapezoid_triangles p
  rw [toHoleTile_eq _ hi] at h
  have ht := affineTile_target i hi
  rw [h] at ht
  have hp := affineTile_left_inv i p.val
  rw [h] at hp
  fin_cases i <;> norm_num [targetTriangle] at ht <;> norm_num [affineTileInv] at hp
  · exact Or.inl hp.symm
  · exact Or.inr hp.symm

end HandleTile

namespace HandleTile

open NestedPlane

def xy (z : UpperDisk) : ℝ × ℝ := toHoleTile (toTrap z)

lemma xy_range : range xy = HoleTile := by
  rw [← toHoleTile_range]
  exact toTrap_surjective.range_comp toHoleTile

lemma xy_mem (z : UpperDisk) : xy z ∈ HoleTile :=
  xy_range ▸ mem_range_self z

def atCenter (p : ℝ × ℝ) : ℂ := ⟨p.1 - 1/2, p.2 - 1/2⟩

lemma gauge_le_one_iff (p : ℝ × ℝ) : gauge (atCenter p) ≤ 1 ↔ holeSeam p := by
  simp only [NestedPlane.gauge, atCenter, max_le_iff,holeSeam]
  constructor <;> rintro ⟨h₁,h₂,h₃⟩ <;> exact ⟨by linarith,by linarith,by linarith⟩

lemma one_le_gauge_iff (p : ℝ × ℝ) : 1 ≤ gauge (atCenter p) ↔
    (2*p.1 ≤ p.2 ∨ 2*p.2 ≤ p.1 ∨ 3 ≤ 2*p.1+2*p.2) := by
  simp only [NestedPlane.gauge, atCenter, le_max_iff]
  constructor
  · rintro (h | h | h)
    · exact Or.inl (by linarith)
    · exact Or.inr (Or.inl (by linarith))
    · exact Or.inr (Or.inr (by linarith))
  · rintro (h | h | h)
    · exact Or.inl (by linarith)
    · exact Or.inr (Or.inl (by linarith))
    · exact Or.inr (Or.inr (by linarith))

lemma gauge_coord (z : ℂ) : |z.re| ≤ gauge z/2 ∧ |z.im| ≤ gauge z/2 := by
  obtain ⟨h₁,h₂,h₃⟩ := gauge_spec z
  constructor <;> rw [abs_le] <;> constructor <;> linarith

lemma centered_sheet {p : ℝ × ℝ} (hp : p ∈ HoleTile) : atCenter p ∈ sheet := by
  intro a
  by_cases ha : a = 0
  · subst a
    rw [center_zero,sub_zero]
    exact (one_le_gauge_iff p).mpr hp.2.2.2.2
  by_contra! hlt
  have h := gauge_coord (atCenter p - center a)
  rw [abs_le,abs_le] at h
  have hcast (x : ℝ) (j : ℤ) (hx : 0 ≤ x) (hX : x ≤ 4)
      (h₁ : -gauge (atCenter p - center a)/2 ≤ x - 1/2 - 4*(j:ℝ))
      (h₂ : x - 1/2 - 4*(j:ℝ) ≤ gauge (atCenter p - center a)/2) : j = 0 := by
    have hL : (-1:ℝ) < j := by linarith
    have hU : (j:ℝ) < 1 := by linarith
    have hL' : (-1:ℤ) < j := by exact_mod_cast hL
    have hU' : j < 1 := by exact_mod_cast hU
    omega
  simp only [Complex.sub_re,Complex.sub_im,center_re,center_im,atCenter] at h
  exact ha (Prod.ext (hcast _ _ hp.1 hp.2.1 (by simpa only [atCenter,neg_div] using h.1.1) h.1.2)
    (hcast _ _ hp.2.2.1 hp.2.2.2.1 (by simpa only [atCenter,neg_div] using h.2.1) h.2.2))

def tileSheet : C(UpperDisk,sheet) :=
  ⟨fun z => ⟨atCenter (xy z),centered_sheet (xy_mem z)⟩,
    (show Continuous (fun p : ℝ × ℝ => atCenter p) by
      exact Complex.equivRealProdCLM.symm.continuous.comp
        ((continuous_fst.sub continuous_const).prodMk (continuous_snd.sub continuous_const))).comp (toHoleTile_continuous.comp toTrap_continuous) |>.subtype_mk _⟩

def tileBase : C(UpperDisk,B) := (⟨base,base_continuous⟩ : C(sheet,B)).comp tileSheet

lemma tileBase_surjective : Function.Surjective tileBase := by
  intro b
  obtain ⟨z,rfl⟩ := base_surjective b
  let a : Lattice := (⌊(z.val.re+1/2)/4⌋,⌊(z.val.im+1/2)/4⌋)
  let p : ℝ × ℝ := ((z.val-center a).re+1/2,(z.val-center a).im+1/2)
  have he : atCenter p = z.val - center a := by apply Complex.ext <;> simp [atCenter,p]
  have hp : p ∈ HoleTile := by
    have hr₀ := Int.floor_le ((z.val.re+1/2)/4)
    have hi₀ := Int.floor_le ((z.val.im+1/2)/4)
    have hr₁ := Int.lt_floor_add_one ((z.val.re+1/2)/4)
    have hi₁ := Int.lt_floor_add_one ((z.val.im+1/2)/4)
    refine ⟨?_,?_,?_,?_, (one_le_gauge_iff p).mp (he.symm ▸ z.property a)⟩
    all_goals simp only [p, Complex.sub_re,Complex.sub_im,center_re,center_im,a]
    all_goals linarith
  obtain ⟨x,hx⟩ := (show p ∈ range xy from xy_range.symm ▸ hp)
  refine ⟨x, base_eq_iff.mpr ⟨-a,?_⟩⟩
  change atCenter (xy x) = z.val + center (-a)
  rw [hx,he,center_neg,sub_eq_add_neg]

instance : CompactSpace B := by
  rw [← isCompact_univ_iff, ← tileBase_surjective.range_eq]
  exact isCompact_range tileBase.continuous

lemma xy_edge0 (t : unitInterval) : xy (upperEdge 0 t) = (0,4*t.val) :=
  edge0_toHoleTile _ _ rfl

lemma xy_edge1 (t : unitInterval) : xy (upperEdge 1 t) = (4*t.val,4) :=
  edge1_toHoleTile _ _ rfl

lemma xy_edge2 (t : unitInterval) : xy (upperEdge 2 t) = (4,4-4*t.val) :=
  edge2_toHoleTile _ _ rfl

lemma xy_edge3 (t : unitInterval) : xy (upperEdge 3 t) = (4-4*t.val,0) :=
  edge3_toHoleTile _ _ rfl

lemma tileSheet_right (t : unitInterval) :
    tileSheet (upperEdge 2 (otherEnd t)) = shiftPoint (1,0) (tileSheet (upperEdge 0 t)) := by
  apply Subtype.ext
  change atCenter (xy _) = atCenter (xy _) + center (1,0)
  rw [xy_edge0,xy_edge2]
  apply Complex.ext <;> simp [atCenter,center_re,center_im,otherEnd] <;> ring

lemma tileSheet_up (t : unitInterval) :
    tileSheet (upperEdge 1 t) = shiftPoint (0,1) (tileSheet (upperEdge 3 (otherEnd t))) := by
  apply Subtype.ext
  change atCenter (xy _) = atCenter (xy _) + center (0,1)
  rw [xy_edge1,xy_edge3]
  apply Complex.ext <;> simp [atCenter,center_re,center_im,otherEnd] <;> ring

lemma edge_next (e : ℕ) : edgePoint 2 e 1 = edgePoint 2 (e+1) 0 := by
  rw [edgePoint_turn, edgePoint_turn]
  congr 2
  push_cast
  norm_num

lemma otherEnd_zero : otherEnd 0 = 1 := Subtype.ext (by norm_num [otherEnd])
lemma otherEnd_one : otherEnd 1 = 0 := Subtype.ext (by norm_num [otherEnd])

lemma upperEnds_surface_eq :
    surfaceMk (upperEdge 0 0).val = surfaceMk (upperEdge 3 1).val := by
  change surfaceMk (edgePoint 2 0 0) = surfaceMk (edgePoint 2 3 1)
  have h₀ := firstHandle_gluing 0 0
  have h₁ := firstHandle_gluing 1 1
  have h₂ := firstHandle_gluing 0 1
  have h₃ := firstHandle_gluing 1 0
  rw [otherEnd_zero, edge_next] at h₀
  rw [otherEnd_zero] at h₃
  rw [otherEnd_one, edge_next] at h₁ h₂
  exact h₀.trans (h₁.symm.trans (h₂.symm.trans h₃))

lemma xy_fiber_surface {x y : UpperDisk} (h : xy x = xy y) :
    surfaceMk x.val = surfaceMk y.val := by
  rcases toHoleTile_fiber h with he | he
  · rw [toTrap_injective he]
  have hz (z : UpperDisk) (hz : xy z = (0,0)) :
      z = upperEdge 0 0 ∨ z = upperEdge 3 1 := by
    have h₀ := toHoleTile_origin (show toHoleTile (toTrap (upperEdge 0 0)) = (0,0) from by
      simpa [xy] using xy_edge0 0)
    have h₃ := toHoleTile_origin (show toHoleTile (toTrap (upperEdge 3 1)) = (0,0) from by
      simpa [xy] using xy_edge3 1)
    have hx₀ := trapX_of_edge (e := 0) (by decide) 0
    have hx₃ := trapX_of_edge (e := 3) (by decide) 1
    rcases toHoleTile_origin hz with h | h
    · left
      apply toTrap_injective
      apply Subtype.ext
      rw [h]
      rcases h₀ with h' | h'
      · exact h'.symm
      · change (toTrap (upperEdge 0 0)).val.1 = _ at hx₀
        rw [h'] at hx₀
        norm_num at hx₀
    · right
      apply toTrap_injective
      apply Subtype.ext
      rw [h]
      rcases h₃ with h' | h'
      · change (toTrap (upperEdge 3 1)).val.1 = _ at hx₃
        rw [h'] at hx₃
        norm_num at hx₃
      · exact h'.symm
  rcases hz x he with rfl | rfl <;> rcases hz y (h.symm.trans he) with rfl | rfl
  · rfl
  · exact upperEnds_surface_eq
  · exact upperEnds_surface_eq.symm
  · rfl

def quarter (r : ℝ) (h₀ : 0 ≤ r) (h₁ : r ≤ 4) : unitInterval :=
  ⟨r/4, by constructor <;> linarith⟩

lemma tile_horizontal {x y : UpperDisk} (hx : (xy x).1 = 0) (hy : (xy y).1 = 4)
    (h : (xy x).2 = (xy y).2) : surfaceMk x.val = surfaceMk y.val := by
  let t := quarter (xy x).2 (xy_mem x).2.2.1 (xy_mem x).2.2.2.1
  have ht : 4*t.val = (xy x).2 := by dsimp [t,quarter]; ring
  have h₀ : xy x = xy (upperEdge 0 t) := by rw [xy_edge0,ht]; exact Prod.ext hx rfl
  have h₂ : xy y = xy (upperEdge 2 (otherEnd t)) := by
    rw [xy_edge2]
    apply Prod.ext
    · exact hy
    · change (xy y).2 = 4-4*(1-t.val)
      linarith
  exact (xy_fiber_surface h₀).trans ((firstHandle_gluing 0 t).trans (xy_fiber_surface h₂).symm)

lemma tile_vertical {x y : UpperDisk} (hx : (xy x).2 = 4) (hy : (xy y).2 = 0)
    (h : (xy x).1 = (xy y).1) : surfaceMk x.val = surfaceMk y.val := by
  let t := quarter (xy x).1 (xy_mem x).1 (xy_mem x).2.1
  have ht : 4*t.val = (xy x).1 := by dsimp [t,quarter]; ring
  have h₁ : xy x = xy (upperEdge 1 t) := by rw [xy_edge1,ht]; exact Prod.ext rfl hx
  have h₃ : xy y = xy (upperEdge 3 (otherEnd t)) := by
    rw [xy_edge3]
    apply Prod.ext
    · change (xy y).1 = 4-4*(1-t.val)
      linarith
    · exact hy
  exact (xy_fiber_surface h₁).trans ((firstHandle_gluing 1 t).trans (xy_fiber_surface h₃).symm)

lemma tile_corners {x : UpperDisk} (hx : (xy x).1 = 0 ∨ (xy x).1 = 4)
    (hy : (xy x).2 = 0 ∨ (xy x).2 = 4) :
    surfaceMk x.val = surfaceMk (upperEdge 0 0).val := by
  have h₀ : xy (upperEdge 0 0) = (0,0) := by simp [xy_edge0]
  have h₁ : xy (upperEdge 0 1) = (0,4) := by simp [xy_edge0]
  rcases hx with hx | hx <;> rcases hy with hy | hy
  · exact xy_fiber_surface (h₀ ▸ Prod.ext hx hy)
  · exact tile_vertical hy (by rw [h₀]) (by rwa [h₀])
  · exact (tile_horizontal (by rw [h₀]) hx (by rw [h₀,hy])).symm
  · exact (tile_horizontal (by rw [h₁]) hx (by rw [h₁,hy])).symm.trans
      (tile_vertical (by rw [h₁]) (by rw [h₀]) (by rw [h₁,h₀]))

lemma tileBase_fiber_surface {x y : UpperDisk} (h : tileBase x = tileBase y) :
    surfaceMk x.val = surfaceMk y.val := by
  obtain ⟨a,ha⟩ := base_eq_iff.mp h
  change atCenter (xy x) = atCenter (xy y) + center a at ha
  have hx : (xy x).1 = (xy y).1 + 4*(a.1:ℝ) := by
    have hh := congrArg Complex.re ha
    simp only [atCenter,Complex.add_re,center_re] at hh
    linarith
  have hy : (xy x).2 = (xy y).2 + 4*(a.2:ℝ) := by
    have hh := congrArg Complex.im ha
    simp only [atCenter,Complex.add_im,center_im] at hh
    linarith
  have hxr := squareTranslateCoordinate ⟨(xy_mem x).1,(xy_mem x).2.1⟩
    ⟨(xy_mem y).1,(xy_mem y).2.1⟩ hx
  have hyr := squareTranslateCoordinate ⟨(xy_mem x).2.2.1,(xy_mem x).2.2.2.1⟩
    ⟨(xy_mem y).2.2.1,(xy_mem y).2.2.2.1⟩ hy
  rcases hxr with hx | hx | hx <;> rcases hyr with hy | hy | hy
  · exact xy_fiber_surface (Prod.ext hx hy)
  · exact (tile_vertical hy.2 hy.1 hx.symm).symm
  · exact tile_vertical hy.1 hy.2 hx
  · exact tile_horizontal hx.1 hx.2 hy
  · exact (tile_corners (Or.inl hx.1) (Or.inl hy.1)).trans
      (tile_corners (Or.inr hx.2) (Or.inr hy.2)).symm
  · exact (tile_corners (Or.inl hx.1) (Or.inr hy.1)).trans
      (tile_corners (Or.inr hx.2) (Or.inl hy.2)).symm
  · exact (tile_horizontal hx.2 hx.1 hy.symm).symm
  · exact (tile_corners (Or.inr hx.1) (Or.inl hy.1)).trans
      (tile_corners (Or.inl hx.2) (Or.inr hy.2)).symm
  · exact (tile_corners (Or.inr hx.1) (Or.inr hy.1)).trans
      (tile_corners (Or.inl hx.2) (Or.inl hy.2)).symm

lemma toTrap_zero_iff (z : UpperDisk) : (toTrap z).val.2 = 0 ↔ z.val.val.im = 0 := by
  change trapHeight (diskX z.val.val.re) * (z.val.val.im / diskHeight z.val.val.re) = 0 ↔ _
  constructor
  · intro h
    by_contra hn
    have him := lt_of_le_of_ne z.property (Ne.symm hn)
    have hh := him.trans_le (disk_im_le_height z)
    have hr := roof_pos_of_diskHeight_ne (disk_re_mem z) hh.ne'
    exact (mul_pos hr (div_pos him hh)).ne' h
  · intro h
    rw [h,zero_div,mul_zero]

lemma tileBase_seam (x : UpperDisk) (hx : x.val.val.im = 0) : (tileBase x).val ∈ seamT := by
  have hle := (gauge_le_one_iff _).mpr ((toHoleTile_seam (toTrap x)).mpr ((toTrap_zero_iff x).mpr hx))
  have hge := (one_le_gauge_iff _).mpr (xy_mem x).2.2.2.2
  exact tor_seam_iff.mpr ⟨0, by rw [center_zero,sub_zero]; exact le_antisymm hle hge⟩

lemma seam_has_diameter (b : B) (h : b.val ∈ seamT) :
    ∃ x : UpperDisk, tileBase x = b ∧ x.val.val.im = 0 := by
  obtain ⟨z,hz,hb⟩ := h
  let p : ℝ × ℝ := (z.re+1/2,z.im+1/2)
  have he : atCenter p = z := by apply Complex.ext <;> simp [atCenter,p]
  have hc := gauge_coord z
  change gauge z = 1 at hz
  rw [hz,abs_le,abs_le] at hc
  have hp : p ∈ HoleTile := by
    refine ⟨?_,?_,?_,?_, (one_le_gauge_iff p).mp (he.symm ▸ hz.ge)⟩
    all_goals dsimp [p]; linarith [hc.1.1,hc.1.2,hc.2.1,hc.2.2]
  obtain ⟨x,hx⟩ := (show p ∈ range xy from xy_range.symm ▸ hp)
  refine ⟨x, Subtype.ext ?_, (toTrap_zero_iff x).mp ((toHoleTile_seam (toTrap x)).mp ?_)⟩
  · change tor (atCenter (xy x)) = b.val
    rw [hx,he,hb]
  · change holeSeam (xy x)
    rw [hx, ← gauge_le_one_iff, he, hz]

end HandleTile

namespace HandleTile

open NestedPlane

def reflect (x : Disk) : Disk :=
  ⟨star x.val, by
    rw [Metric.mem_closedBall,dist_zero_right,norm_star]
    have hx : dist x.val 0 ≤ 1 := x.property
    rwa [dist_zero_right] at hx⟩

lemma reflect_reflect (x : Disk) : reflect (reflect x) = x :=
  Subtype.ext (star_star _)

lemma reflect_im (x : Disk) : (reflect x).val.im = -x.val.im := rfl

lemma reflect_diameter {x : Disk} (hx : x.val.im = 0) : reflect x = x := by
  apply Subtype.ext
  apply Complex.ext
  · rfl
  · rw [reflect_im,hx,neg_zero]

lemma reflect_edge (e : ℕ) (he : e ≤ 7) (t : unitInterval) :
    reflect (edgePoint 2 e t) = edgePoint 2 (7-e) (otherEnd t) := by
  apply Subtype.ext
  let a : ℝ := 2 * Real.pi * ((e : ℝ) + t.val) / (4 * (2 : ℕ) : ℝ)
  let b : ℝ := 2 * Real.pi * (((7-e : ℕ) : ℝ) + (otherEnd t).val) / (4 * (2 : ℕ) : ℝ)
  change star (Circle.exp a : ℂ) = (Circle.exp b : ℂ)
  have h : b = -a + 2 * Real.pi := by
    dsimp [a,b,otherEnd]
    rw [Nat.cast_sub (by omega)]
    push_cast
    ring
  have hp : Circle.exp (2*Real.pi) = 1 := by
    apply Subtype.ext
    rw [Circle.coe_exp,Complex.exp_mul_I]
    simp
  rw [h,Circle.exp_add,hp,mul_one,Circle.exp_neg,Circle.coe_inv_eq_conj]
  rfl

lemma reflect_gluing {x y : Disk} (h : edgeGluing 2 x y) :
    edgeGluing 2 (reflect y) (reflect x) := by
  obtain ⟨i,j,t,u,htu,rfl,rfl⟩ := h
  let i' : Fin 2 := ⟨1-i.val,by omega⟩
  let j' : Fin 2 := ⟨1-j.val,by omega⟩
  have he : 7-(4*i.val+j.val+2) = 4*i'.val+j'.val := by dsimp [i',j']; omega
  have he' : 7-(4*i.val+j.val) = 4*i'.val+j'.val+2 := by dsimp [i',j']; omega
  refine ⟨i',j',otherEnd u,otherEnd t,?_,?_,?_⟩
  · change (1-u.val)+(1-t.val)=1
    linarith
  · rw [reflect_edge _ (by omega),he]
  · rw [reflect_edge _ (by omega),he']

def reflectSurface : Surface 2 → Surface 2 :=
  Quot.lift (fun x => surfaceMk (reflect x)) (fun _ _ h => (Quot.sound (reflect_gluing h)).symm)

@[simp] lemma reflectSurface_mk (x : Disk) :
    reflectSurface (surfaceMk x) = surfaceMk (reflect x) := rfl

def fold : C(Disk,UpperDisk) := by
  let f (x : Disk) : ℂ := ⟨x.val.re,|x.val.im|⟩
  have h (x : Disk) : f x ∈ (Metric.closedBall (0:ℂ) 1) := by
    by_cases hx : 0 ≤ x.val.im
    · have he : f x = x.val := Complex.ext rfl (abs_of_nonneg hx)
      exact he.symm ▸ x.property
    · have he : f x = (reflect x).val := Complex.ext rfl (abs_of_neg (lt_of_not_ge hx))
      exact he.symm ▸ (reflect x).property
  refine ⟨fun x => ⟨⟨f x,h x⟩, abs_nonneg _⟩, ?_⟩
  apply (Continuous.subtype_mk _ _).subtype_mk
  exact Complex.equivRealProdCLM.symm.continuous.comp
    ((Complex.continuous_re.comp continuous_subtype_val).prodMk
      (Complex.continuous_im.comp continuous_subtype_val).abs)

lemma fold_upper (x : Disk) (h : 0 ≤ x.val.im) : (fold x).val = x := by
  apply Subtype.ext
  exact Complex.ext rfl (abs_of_nonneg h)

lemma fold_lower (x : Disk) (h : x.val.im ≤ 0) : (fold x).val = reflect x := by
  apply Subtype.ext
  exact Complex.ext rfl (abs_of_nonpos h)

def onDouble (x : Disk) : Double :=
  doubleMk (decide (x.val.im < 0), tileBase (fold x))

lemma onDouble_upper (x : UpperDisk) : onDouble x.val = doubleMk (false,tileBase x) := by
  have h : fold x.val = x := Subtype.ext (fold_upper x.val x.property)
  simp [onDouble, not_lt_of_ge x.property,h]

lemma onDouble_lower (x : UpperDisk) : onDouble (reflect x.val) = doubleMk (true,tileBase x) := by
  have hx : (reflect x.val).val.im ≤ 0 := by rw [reflect_im]; linarith [x.property]
  have he : fold (reflect x.val) = x := Subtype.ext
    ((fold_lower _ hx).trans (reflect_reflect x.val))
  apply doubleMk_eq_iff.mpr
  refine ⟨by rw [he], ?_⟩
  by_cases h : x.val.val.im = 0
  · exact Or.inr (he.symm ▸ tileBase_seam x h)
  · left
    rw [reflect_im]
    simp [lt_of_le_of_ne x.property (Ne.symm h)]

lemma onDouble_continuous : Continuous onDouble := by
  let s (b : Bool) : Set Disk := {x | if b then x.val.im ≤ 0 else 0 ≤ x.val.im}
  apply continuous_on_closed_finite_cover (s := s)
  · intro b
    cases b
    · exact isClosed_le continuous_const (Complex.continuous_im.comp continuous_subtype_val)
    · exact isClosed_le (Complex.continuous_im.comp continuous_subtype_val) continuous_const
  · apply iUnion_eq_univ_iff.mpr
    intro x
    rcases le_total x.val.im 0 with h | h
    · exact ⟨true,h⟩
    · exact ⟨false,h⟩
  · intro b
    have h : Continuous fun x : Disk => doubleMk (b,tileBase (fold x)) :=
      doubleMk_continuous.comp (continuous_const.prodMk (tileBase.continuous.comp fold.continuous))
    apply h.continuousOn.congr
    intro x hx
    cases b
    · have hx' : 0 ≤ x.val.im := hx
      change onDouble x = doubleMk (false,tileBase (fold x))
      rw [show fold x = ⟨x,hx'⟩ from Subtype.ext (fold_upper x hx')]
      exact onDouble_upper ⟨x,hx'⟩
    · have hx' : x.val.im ≤ 0 := hx
      have he : reflect (fold x).val = x := by rw [fold_lower x hx',reflect_reflect]
      conv_lhs => rw [← he]
      exact onDouble_lower (fold x)

lemma onDouble_glue_upper (j : Fin 2) (t : unitInterval) :
    onDouble (edgePoint 2 j.val t) = onDouble (edgePoint 2 (j.val+2) (otherEnd t)) := by
  fin_cases j
  · change onDouble (upperEdge 0 t).val = onDouble (upperEdge 2 (otherEnd t)).val
    rw [onDouble_upper,onDouble_upper]
    exact doubleMk_eq_iff.mpr ⟨base_eq_iff.mpr ⟨(1,0), congrArg Subtype.val
      (tileSheet_right t)⟩ |>.symm,Or.inl rfl⟩
  · change onDouble (upperEdge 1 t).val = onDouble (upperEdge 3 (otherEnd t)).val
    rw [onDouble_upper,onDouble_upper]
    exact doubleMk_eq_iff.mpr ⟨base_eq_iff.mpr ⟨(0,1), congrArg Subtype.val
      (tileSheet_up t)⟩,Or.inl rfl⟩

lemma onDouble_glues {x y : Disk} (h : edgeGluing 2 x y) : onDouble x = onDouble y := by
  obtain ⟨i,j,t,u,htu,rfl,rfl⟩ := h
  have hu : u = otherEnd t := Subtype.ext (by change u.val = 1-t.val; linarith)
  subst u
  have htt : otherEnd (otherEnd t) = t := Subtype.ext (by dsimp [otherEnd]; ring)
  fin_cases i
  · simpa using onDouble_glue_upper j t
  · let j' : Fin 2 := ⟨1-j.val,by omega⟩
    have he₀ : 7-(4+j.val+2) = j'.val := by dsimp [j']; omega
    have he₂ : 7-(4+j.val) = j'.val+2 := by dsimp [j']; omega
    have hx (e : ℕ) (k : Fin 4) (s : unitInterval) (h₁ : e ≤ 7) (h₂ : 7-e = k.val) :
        onDouble (edgePoint 2 e s) = doubleMk (true,tileBase (upperEdge k (otherEnd s))) := by
      have he : edgePoint 2 e s = reflect (upperEdge k (otherEnd s)).val := by
        rw [← reflect_reflect (edgePoint 2 e s), reflect_edge e h₁ s,h₂]
        rfl
      rw [he,onDouble_lower]
    change onDouble (edgePoint 2 (4+j.val) t) = onDouble (edgePoint 2 (4+j.val+2) (otherEnd t))
    rw [hx _ ⟨j'.val+2,by omega⟩ _ (by omega) he₂,
      hx _ ⟨j'.val,by omega⟩ _ (by omega) he₀,htt]
    have hh := onDouble_glue_upper j' t
    change onDouble (upperEdge ⟨j'.val,by omega⟩ t).val =
      onDouble (upperEdge ⟨j'.val+2,by omega⟩ (otherEnd t)).val at hh
    rw [onDouble_upper,onDouble_upper] at hh
    exact doubleMk_eq_iff.mpr ⟨(doubleMk_eq_iff.mp hh).1.symm,Or.inl rfl⟩

/- The upper and lower halves descend to the two copies of the torus. The edge
   equations identify exactly the fibers prescribed by the pinned polygon gluing. -/

def surfaceDouble : C(Surface 2,Double) :=
  ⟨Quot.lift onDouble (fun _ _ h => onDouble_glues h), continuous_quot_lift _ onDouble_continuous⟩

@[simp] lemma surfaceDouble_mk (x : Disk) : surfaceDouble (surfaceMk x) = onDouble x := rfl

lemma surfaceDouble_surjective : Function.Surjective surfaceDouble := by
  intro p
  obtain ⟨⟨b,x⟩,rfl⟩ := doubleMk_surjective p
  obtain ⟨z,rfl⟩ := tileBase_surjective x
  cases b
  · exact ⟨surfaceMk z.val,onDouble_upper z⟩
  · exact ⟨surfaceMk (reflect z.val),onDouble_lower z⟩

lemma surfaceDouble_injective : Function.Injective surfaceDouble := by
  have hh (x : Disk) :
      x = (if decide (x.val.im < 0) = true then reflect (fold x).val else (fold x).val) := by
    by_cases hx : x.val.im < 0
    · simp [hx,fold_lower x hx.le, reflect_reflect]
    · simp [hx,fold_upper x (le_of_not_gt hx)]
  intro p q
  obtain ⟨x,rfl⟩ := surfaceMk_quotient.surjective p
  obtain ⟨y,rfl⟩ := surfaceMk_quotient.surjective q
  intro h
  have h' := doubleMk_eq_iff.mp (show onDouble x = onDouble y from h)
  have hz := tileBase_fiber_surface h'.1
  rw [hh x, hh y]
  rcases h'.2 with hside | hseam
  · rw [hside]
    split
    · exact congrArg reflectSurface hz
    · exact hz
  · obtain ⟨z,hz₀,hz₁⟩ := seam_has_diameter _ hseam
    have hfoldx := tileBase_fiber_surface hz₀.symm
    have hfoldy := tileBase_fiber_surface (h'.1.symm.trans hz₀.symm)
    have hreflect := reflect_diameter hz₁
    have hs (w : UpperDisk) (h : surfaceMk w.val = surfaceMk z.val) (b : Prop) [Decidable b] :
        surfaceMk (if b then reflect w.val else w.val) = surfaceMk z.val := by
      split
      · exact (congrArg reflectSurface h).trans (congrArg surfaceMk hreflect)
      · exact h
    exact (hs _ hfoldx _).trans (hs _ hfoldy _).symm

lemma surfaceTwo_compact : CompactSpace (Surface 2) :=
  surfaceMk_quotient.surjective.compactSpace surfaceMk.continuous

def surfaceDoubleHomeo : Surface 2 ≃ₜ Double := by
  letI := surfaceTwo_compact
  exact Continuous.homeoOfEquivCompactToT2
    (f := Equiv.ofBijective surfaceDouble ⟨surfaceDouble_injective,surfaceDouble_surjective⟩)
    surfaceDouble.continuous

end HandleTile
namespace QuotientCharts

variable {A B E X Z ι : Type*}
variable [TopologicalSpace A] [TopologicalSpace B] [TopologicalSpace E]
  [TopologicalSpace X] [TopologicalSpace Z] [TopologicalSpace ι]

lemma quotientProdId [DiscreteTopology ι] {q : B → X} (hq : IsQuotientMap q) :
    IsQuotientMap (Prod.map q (@id ι)) := by
  refine ⟨?_, hq.surjective.prodMap Function.surjective_id⟩
  apply IsCoinducing.of_isOpen_preimage_iff_isOpen
  intro U
  refine ⟨?_, fun hU => hU.preimage (hq.continuous.prodMap continuous_id)⟩
  intro hU
  rw [isOpen_prod_iff]
  intro x i hxi
  let V := {x : X | (x,i) ∈ U}
  have hV : IsOpen V := hq.isCoinducing.isOpen_preimage.mp <|
    hU.preimage (continuous_id.prodMk continuous_const)
  refine ⟨V, {i}, hV, isOpen_discrete _, hxi, rfl, ?_⟩
  rintro ⟨y,j⟩ ⟨hy,hj⟩
  have he : j = i := hj
  subst j
  exact hy

def homeomorphOfSameFiber {q : A → E} {r : A → Z} (hq : IsQuotientMap q)
    (hr : IsQuotientMap r) (h : ∀ a b, q a = q b ↔ r a = r b) : E ≃ₜ Z := by
  let e (x : E) : Z := r (hq.surjective x).choose
  have he (a : A) : e (q a) = r a :=
    (h _ _).mp (hq.surjective (q a)).choose_spec
  let g (z : Z) : E := q (hr.surjective z).choose
  have hg (a : A) : g (r a) = q a :=
    (h _ _).mpr (hr.surjective (r a)).choose_spec
  exact
    { toFun := e
      invFun := g
      left_inv := fun x => by obtain ⟨a,rfl⟩ := hq.surjective x; rw [he,hg]
      right_inv := fun z => by obtain ⟨a,rfl⟩ := hr.surjective z; rw [hg,he]
      continuous_toFun := hq.continuous_iff.mpr (hr.continuous.congr (fun a => (he a).symm))
      continuous_invFun := hr.continuous_iff.mpr (hq.continuous.congr (fun a => (hg a).symm)) }

lemma homeomorphOfSameFiber_apply_mk {q : A → E} {r : A → Z} (hq : IsQuotientMap q)
    (hr : IsQuotientMap r) (h : ∀ a b, q a = q b ↔ r a = r b) (a : A) :
    homeomorphOfSameFiber hq hr h (q a) = r a :=
  (h _ _).mp (hq.surjective (q a)).choose_spec

lemma evenlyCovered [DiscreteTopology ι] {f : E → X} (hf : Continuous f)
    {q : A → E} (hq : IsQuotientMap q) {r : B → X} (hr : IsQuotientMap r)
    {U : Set X} (hU : IsOpen U) {x : X} (hx : x ∈ U)
    (H : q ⁻¹' (f ⁻¹' U) ≃ₜ (r ⁻¹' U) × ι)
    (hproj : ∀ a, r (H a).1.val = f (q a.val))
    (hlabel : ∀ a b, q a.val = q b.val ↔
      r (H a).1.val = r (H b).1.val ∧ (H a).2 = (H b).2) :
    IsEvenlyCovered f x ι := by
  have hUf : IsOpen (f ⁻¹' U) := hU.preimage hf
  let q' := (f ⁻¹' U).restrictPreimage q
  let r' := U.restrictPreimage r
  let c := (Prod.map r' (@id ι)) ∘ H
  have hq' : IsQuotientMap q' := hq.restrictPreimage_isOpen hUf
  have hc : IsQuotientMap c := (quotientProdId (hr.restrictPreimage_isOpen hU)).comp H.isQuotientMap
  have hk (a b : q ⁻¹' (f ⁻¹' U)) : q' a = q' b ↔ c a = c b := by
    change _ ↔ (r' (H a).1, (H a).2) = (r' (H b).1, (H b).2)
    rw [Subtype.ext_iff, Prod.mk.injEq, Subtype.ext_iff]
    exact hlabel a b
  let e := homeomorphOfSameFiber hq' hc hk
  refine ⟨inferInstance, U, hx, hU, hUf, e, ?_⟩
  intro y
  obtain ⟨a,rfl⟩ := hq'.surjective y
  change (e (q' a)).1.val = f (q a.val)
  rw [homeomorphOfSameFiber_apply_mk]
  exact hproj a

end QuotientCharts

namespace NestedPlane

abbrev Word := {w : List Lattice // Admissible w}
abbrev Index := Word × Lattice

lemma admissible_append {w : List Lattice} {a : Lattice} (hw : Admissible w)
    (ha : w = [] ∨ a ≠ 0) : Admissible (w ++ [a]) := by
  cases w with
  | nil => simp [Admissible]
  | cons k w =>
    intro j hj
    change j ∈ w ++ [a] at hj
    rcases List.mem_append.mp hj with hj | hj
    · exact hw j hj
    · have he : j = a := List.mem_singleton.mp hj
      subst j
      exact ha.resolve_left (by simp)

lemma admissible_before_append {w : List Lattice} {a : Lattice}
    (h : Admissible (w ++ [a])) : Admissible w := by
  cases w with
  | nil => simp [Admissible]
  | cons k w =>
    intro j hj
    exact h j (List.mem_append_left _ hj)

lemma admissible_last {w : List Lattice} {a : Lattice}
    (h : Admissible (w ++ [a])) : w = [] ∨ a ≠ 0 := by
  cases w with
  | nil => exact Or.inl rfl
  | cons k w => exact Or.inr (h a (List.mem_append_right _ (List.mem_singleton_self _)))

/- In a small neighborhood of at most one seam, crossing that seam pairs the
   pieces indexed by a word and a lattice translate. Each pair contains one piece
   on each side of the double. -/

def neighbor (b : Lattice) (i : Index) : Index :=
  if h : i.1.val ≠ [] ∧ b+i.2 = 0 then
    (⟨i.1.val.dropLast, admissible_before_append
      (a := i.1.val.getLast h.1) (by rw [List.dropLast_append_getLast]; exact i.1.property)⟩,
      i.1.val.getLast h.1 - b)
  else
    (⟨i.1.val ++ [b+i.2], admissible_append i.1.property (by
      by_contra! h'
      exact h h')⟩,-b)

lemma neighbor_up (b : Lattice) (i : Index) (h : ¬ (i.1.val ≠ [] ∧ b+i.2 = 0)) :
    neighbor b i = (⟨i.1.val ++ [b+i.2], admissible_append i.1.property (by
      by_contra! h'
      exact h h')⟩,-b) := dif_neg h

lemma neighbor_down (b : Lattice) (w : Word) (a : Lattice) (h : Admissible (w.val ++ [a])) :
    neighbor b (⟨w.val ++ [a],h⟩,-b) = (w,a-b) := by
  unfold neighbor
  rw [dif_pos (by simp)]
  simp

lemma neighbor_involutive (b : Lattice) : Function.Involutive (neighbor b) := by
  rintro ⟨⟨w,hw⟩,a⟩
  by_cases h : w ≠ [] ∧ b+a=0
  · obtain hnil | ⟨v,k,hv⟩ := List.eq_nil_or_concat' w
    · exact (h.1 hnil).elim
    subst w
    have haa : a = -b := eq_neg_of_add_eq_zero_right h.2
    subst a
    rw [neighbor_down b ⟨v,admissible_before_append hw⟩ k hw]
    have he : b + (k-b) = k := by abel
    have hh : ¬ (v ≠ [] ∧ b+(k-b)=0) := by
      rw [he]
      exact fun h' => (admissible_last hw).elim h'.1 (fun hk => hk h'.2)
    rw [neighbor_up _ _ hh]
    exact Prod.ext (Subtype.ext (by simp [he])) rfl
  · rw [neighbor_up b ((⟨w,hw⟩,a) : Index) h, neighbor_down]
    congr 1
    abel

def side (i : Index) : Bool := wordSide i.1.val

lemma side_neighbor (b : Lattice) (i : Index) : side (neighbor b i) = !(side i) := by
  by_cases h : i.1.val ≠ [] ∧ b+i.2=0
  · obtain hnil | ⟨v,k,hv⟩ := List.eq_nil_or_concat' i.1.val
    · exact (h.1 hnil).elim
    obtain ⟨⟨w,hw⟩,a⟩ := i
    change w = v ++ [k] at hv
    subst w
    have haa : a = -b := eq_neg_of_add_eq_zero_right h.2
    subst a
    rw [neighbor_down b ⟨v,admissible_before_append hw⟩ k hw]
    simp [side,wordSide_append]
  · rw [neighbor_up _ _ h]
    exact wordSide_append _ _

abbrev EvenIndex := {i : Index // side i = false}

def chartIndex (b : Lattice) : Index ≃ Bool × EvenIndex where
  toFun i :=
    (side i, if h : side i = false then ⟨i,h⟩ else
      ⟨neighbor b i, by rw [side_neighbor]; cases hi : side i <;> simp_all⟩)
  invFun p := if p.1 then neighbor b p.2.val else p.2.val
  left_inv i := by
    by_cases hi : side i = false
    · simp [hi]
    · have ht : side i = true := Bool.eq_true_of_not_eq_false hi
      simp [ht,neighbor_involutive b i]
  right_inv p := by
    obtain ⟨s,i,hi⟩ := p
    cases s <;> simp [hi, side_neighbor, neighbor_involutive b i]

lemma chartIndex_fst (b : Lattice) (i : Index) : (chartIndex b i).1 = side i := rfl

lemma chartIndex_snd_eq {b : Lattice} {i j : Index} :
    (chartIndex b i).2 = (chartIndex b j).2 ↔ i = j ∨ neighbor b i = j := by
  have hn (k : Index) : (chartIndex b (neighbor b k)).2 = (chartIndex b k).2 := by
    have hk := side_neighbor b k
    cases h : side k <;> simp [chartIndex,h,hk,neighbor_involutive b k]
  constructor
  · intro h
    by_cases hside : side i = side j
    · exact Or.inl ((chartIndex b).injective (Prod.ext hside h))
    · right
      apply (chartIndex b).injective
      refine Prod.ext ?_ ((hn i).trans h)
      simp only [chartIndex_fst,side_neighbor]
      cases hi : side i <;> cases hj : side j <;> simp_all
  · rintro (rfl | rfl)
    · rfl
    · exact (hn i).symm

end NestedPlane

namespace NestedPlane

def localSheet (o : sheet) : Set sheet :=
  Subtype.val ⁻¹' Metric.ball o.val (1/2)

lemma localSheet_open (o : sheet) : IsOpen (localSheet o) :=
  Metric.isOpen_ball.preimage continuous_subtype_val

lemma localSheet_self (o : sheet) : o ∈ localSheet o := Metric.mem_ball_self (by norm_num)

lemma localSheet_near {o : sheet} (x y : localSheet o) : ‖x.val.val - y.val.val‖ < 1 := by
  have hx : ‖x.val.val-o.val‖ < 1/2 := by
    have hx : x.val.val ∈ Metric.ball o.val (1/2) := x.property
    rwa [Metric.mem_ball,dist_eq_norm] at hx
  have hy : ‖o.val-y.val.val‖ < 1/2 := by
    have hy : y.val.val ∈ Metric.ball o.val (1/2) := y.property
    rwa [Metric.mem_ball,dist_eq_norm,norm_sub_rev] at hy
  have ht := dist_triangle x.val.val o.val y.val.val
  simp only [dist_eq_norm] at ht
  linarith

lemma local_base_injective (o : sheet) : Function.Injective (fun v : localSheet o => base v.val) := by
  intro x y h
  obtain ⟨a,ha⟩ := base_eq_iff.mp h
  have he : a = 0 := by
    by_contra hn
    have hs := center_sep hn
    rw [center_zero,sub_zero] at hs
    have ht := localSheet_near x y
    rw [ha,add_sub_cancel_left] at ht
    linarith
  subst a
  rw [center_zero,add_zero] at ha
  exact Subtype.ext (Subtype.ext ha)

lemma local_seam_unique {o : sheet} (x y : localSheet o) {a b : Lattice}
    (ha : gauge (x.val.val-center a) = 1) (hb : gauge (y.val.val-center b) = 1) : a = b := by
  by_contra hn
  have hsep := center_sep hn
  have hx := norm_le_gauge (x.val.val-center a)
  have hy := norm_le_gauge (y.val.val-center b)
  rw [ha,norm_sub_rev] at hx
  rw [hb] at hy
  have h₁ := dist_triangle (center a) x.val.val (center b)
  have h₂ := dist_triangle x.val.val y.val.val (center b)
  simp only [dist_eq_norm] at h₁ h₂
  have hh := localSheet_near x y
  linarith

lemma local_seam (o : sheet) :
    ∃ b : Lattice, ∀ (v : localSheet o) (a : Lattice), gauge (v.val.val-center a) = 1 → a = b := by
  by_cases h : ∃ (v : localSheet o) (a : Lattice), gauge (v.val.val-center a) = 1
  · obtain ⟨v,a,ha⟩ := h
    exact ⟨a,fun w b hb => local_seam_unique w v hb ha⟩
  · exact ⟨0,fun v a ha => (h ⟨v,a,ha⟩).elim⟩

def baseOpen (o : sheet) : Set B := range (fun v : localSheet o => base v.val)

lemma baseOpen_open (o : sheet) : IsOpen (baseOpen o) :=
  (base_open.domRestrict (localSheet_open o)).isOpen_range

def baseLocal (o : sheet) : localSheet o ≃ₜ baseOpen o :=
  (IsOpenEmbedding.of_continuous_injective_isOpenMap
    (base_continuous.comp continuous_subtype_val) (local_base_injective o)
    (base_open.domRestrict (localSheet_open o))).toIsEmbedding.toHomeomorph

def doubleOpen (o : sheet) : Set Double := doubleBase ⁻¹' baseOpen o

lemma doubleOpen_open (o : sheet) : IsOpen (doubleOpen o) :=
  (baseOpen_open o).preimage doubleBase_continuous

def localDouble (o : sheet) : localSheet o × Bool ≃ₜ doubleMk ⁻¹' doubleOpen o where
  toFun p := ⟨(p.2,base p.1.val),⟨p.1,rfl⟩⟩
  invFun p := ((baseLocal o).symm ⟨p.val.2,p.property⟩,p.val.1)
  left_inv p := Prod.ext ((baseLocal o).symm_apply_apply _) rfl
  right_inv p := Subtype.ext (Prod.ext rfl (congrArg Subtype.val ((baseLocal o).apply_symm_apply _)))
  continuous_toFun :=
    (continuous_snd.prodMk (base_continuous.comp (continuous_subtype_val.comp continuous_fst))).subtype_mk _
  continuous_invFun := ((baseLocal o).symm.continuous.comp
    ((continuous_snd.comp continuous_subtype_val).subtype_mk _)).prodMk
    (continuous_fst.comp continuous_subtype_val)

def normalPart (v : sheet) (i : Index) : Part := (i.1,shiftPoint i.2 v)

lemma shiftPoint_base (v : sheet) (a : Lattice) : base (shiftPoint a v) = base v :=
  base_eq_iff.mpr ⟨a,rfl⟩

lemma normalPart_project (v : sheet) (i : Index) :
    partForward (normalPart v i) = doubleMk (side i,base v) := by
  unfold normalPart partForward side
  rw [shiftPoint_base]

lemma shiftPoint_shiftPoint (a b : Lattice) (v : sheet) :
    shiftPoint a (shiftPoint b v) = shiftPoint (b+a) v := by
  apply Subtype.ext
  change (v.val+center b)+center a = v.val+center (b+a)
  rw [center_add,add_assoc]

lemma shiftPoint_zero (v : sheet) : shiftPoint 0 v = v :=
  Subtype.ext (by change v.val + center 0 = v.val; rw [center_zero,add_zero])

def shiftHomeo (a : Lattice) : sheet ≃ₜ sheet where
  toFun := shiftPoint a
  invFun := shiftPoint (-a)
  left_inv v := by rw [shiftPoint_shiftPoint,add_neg_cancel,shiftPoint_zero]
  right_inv v := by rw [shiftPoint_shiftPoint,neg_add_cancel,shiftPoint_zero]
  continuous_toFun := shiftPoint_continuous a
  continuous_invFun := shiftPoint_continuous (-a)

def normalMap (o : sheet) (p : localSheet o × Index) : Part := normalPart p.1.val p.2

lemma normalMap_injective (o : sheet) : Function.Injective (normalMap o) := by
  rintro ⟨v, w,a⟩ ⟨v', w',a'⟩ h
  have ww : w = w' := congrArg Prod.fst h
  have hz : shiftPoint a v.val = shiftPoint a' v'.val := congrArg Prod.snd h
  have he : v = v' := local_base_injective o (by simpa only [shiftPoint_base] using congrArg base hz)
  subst v'
  subst w'
  have ha : v.val.val + center a = v.val.val + center a' := congrArg Subtype.val hz
  exact Prod.ext rfl (Prod.ext rfl (center_injective (add_left_cancel ha)))

lemma normalMap_continuous (o : sheet) : Continuous (normalMap o) :=
  continuous_prod_of_discrete_right.mpr (fun i => by
    change Continuous (fun v : localSheet o => (i.1, shiftPoint i.2 v.val))
    exact continuous_const.prodMk ((shiftPoint_continuous i.2).comp continuous_subtype_val))

lemma normalMap_open (o : sheet) : IsOpenMap (normalMap o) := by
  apply isOpenMap_prod_of_discrete_right.mpr
  intro i
  have hw : IsOpenMap (fun v : sheet => (i.1,v)) := by
    intro s hs
    have h : (fun v : sheet => (i.1,v)) '' s = {i.1} ×ˢ s := by
      ext p
      simp only [mem_image,mem_prod,mem_singleton_iff,Prod.mk.injEq]
      constructor
      · rintro ⟨v,hv,rfl⟩
        exact ⟨rfl,hv⟩
      · rintro ⟨h₁,h₂⟩
        exact ⟨p.2,h₂,Prod.ext h₁.symm rfl⟩
    rw [h]
    exact (isOpen_discrete _).prod hs
  exact hw.comp ((shiftHomeo i.2).isOpenMap.domRestrict (localSheet_open o))

lemma normalMap_range (o : sheet) :
    range (normalMap o) = planeMk ⁻¹' (project ⁻¹' doubleOpen o) := by
  ext p
  constructor
  · rintro ⟨⟨v,i⟩,rfl⟩
    change doubleBase (partForward (normalPart v.val i)) ∈ baseOpen o
    rw [normalPart_project,doubleBase_mk]
    exact ⟨v,rfl⟩
  · intro h
    change base p.2 ∈ baseOpen o at h
    obtain ⟨v,hv⟩ := h
    obtain ⟨a,ha⟩ := base_eq_iff.mp hv.symm
    exact ⟨(v,(p.1,a)),Prod.ext rfl (Subtype.ext ha.symm)⟩

def localPlane (o : sheet) : localSheet o × Index ≃ₜ planeMk ⁻¹' (project ⁻¹' doubleOpen o) :=
  (IsOpenEmbedding.of_continuous_injective_isOpenMap
    (normalMap_continuous o) (normalMap_injective o) (normalMap_open o)).toIsEmbedding.toHomeomorph.trans
      (Homeomorph.setCongr (normalMap_range o))

lemma localPlane_val (o : sheet) (v : localSheet o) (i : Index) :
    (localPlane o (v,i)).val = normalPart v.val i := rfl

def arrange (o : sheet) (b : Lattice) :
    localSheet o × Index ≃ₜ (doubleMk ⁻¹' doubleOpen o) × EvenIndex :=
  ((Homeomorph.refl _).prodCongr (chartIndex b).toHomeomorphOfDiscrete).trans
    ((Homeomorph.prodAssoc _ _ _).symm.trans ((localDouble o).prodCongr (Homeomorph.refl _)))

lemma arrange_apply (o : sheet) (b : Lattice) (v : localSheet o) (i : Index) :
    arrange o b (v,i) = (localDouble o (v,side i),(chartIndex b i).2) := rfl

lemma normal_match_up {o : sheet} {b : Lattice}
    (hb : ∀ (v : localSheet o) (a : Lattice), gauge (v.val.val-center a)=1 → a=b)
    (v : localSheet o) (i j : Index) (a : Lattice)
    (hw : j.1.val = i.1.val ++ [a])
    (hn : gauge (shiftPoint j.2 v.val).val = 1)
    (he : (shiftPoint i.2 v.val).val = inside a (shiftPoint j.2 v.val).val) :
    gauge (v.val.val-center b) = 1 ∧ neighbor b i = j := by
  have hc : gauge (v.val.val-center (-j.2)) = 1 := by
    rw [center_neg,sub_neg_eq_add]
    exact hn
  have hj : -j.2 = b := hb v _ hc
  have hj' : j.2 = -b := by rw [← hj, neg_neg]
  rw [hj] at hc
  have ha : i.2 = j.2 + a := by
    rw [inside, radialInv_seam hn] at he
    apply center_injective
    rw [center_add]
    change v.val.val + center i.2 = center a + (v.val.val + center j.2) at he
    apply add_left_cancel (a := v.val.val)
    calc
      _ = center a + (v.val.val + center j.2) := he
      _ = _ := by abel
  have hba : b+i.2 = a := by rw [ha,hj']; abel
  have hw' : Admissible (i.1.val ++ [a]) := hw ▸ j.1.property
  have hup : ¬ (i.1.val ≠ [] ∧ b+i.2=0) := by
    rw [hba]
    exact fun h => (admissible_last hw').elim h.1 (fun hn => hn h.2)
  refine ⟨hc,?_⟩
  rw [neighbor_up _ _ hup]
  exact Prod.ext (Subtype.ext (by change i.1.val ++ [b+i.2] = j.1.val; rw [hba,hw])) hj'.symm

lemma normal_neighbor (b : Lattice) (v : sheet) (i : Index)
    (hv : gauge (v.val-center b) = 1) :
    location (normalPart v i) = location (normalPart v (neighbor b i)) := by
  have h_up (i : Index) (hi : ¬ (i.1.val ≠ [] ∧ b+i.2=0)) :
      location (normalPart v i) = location (normalPart v (neighbor b i)) := by
    rw [neighbor_up _ _ hi]
    have hn : gauge (shiftPoint (-b) v).val = 1 := by
      change gauge (v.val + center (-b)) = 1
      rwa [center_neg,← sub_eq_add_neg]
    have he : (shiftPoint i.2 v).val = inside (b+i.2) (shiftPoint (-b) v).val := by
      rw [inside,radialInv_seam hn]
      change v.val + center i.2 = center (b+i.2) + (v.val + center (-b))
      rw [center_add,center_neg]
      abel
    exact (Matches.up i.1.val _ _ _ hn he).place_eq
  by_cases hi : i.1.val ≠ [] ∧ b+i.2=0
  · obtain hh | ⟨w,a,hw⟩ := List.eq_nil_or_concat' i.1.val
    · exact (hi.1 hh).elim
    obtain ⟨⟨k,hk⟩,c⟩ := i
    change k = w ++ [a] at hw
    subst k
    have he : c = -b := eq_neg_of_add_eq_zero_right hi.2
    subst c
    have hh : ¬ (w ≠ [] ∧ b+(a-b)=0) := by
      have he : b+(a-b)=a := by abel
      rw [he]
      exact fun h => (admissible_last hk).elim h.1 (fun hn => hn h.2)
    let w' : Word := ⟨w, admissible_before_append hk⟩
    have hd := neighbor_down b w' a hk
    change location (normalPart v ((⟨w'.val ++ [a],hk⟩,-b) : Index)) = _
    rw [hd]
    have hu := h_up (w',a-b) hh
    have he : neighbor b (w',a-b) = (⟨w'.val ++ [a],hk⟩,-b) :=
      (congrArg (neighbor b) hd).symm.trans (neighbor_involutive b _)
    rw [he] at hu
    exact hu.symm
  · exact h_up i hi

lemma normal_fiber {o : sheet} {b : Lattice}
    (hb : ∀ (v : localSheet o) (a : Lattice), gauge (v.val.val-center a)=1 → a=b)
    (v w : localSheet o) (i j : Index) :
    planeMk (normalPart v.val i) = planeMk (normalPart w.val j) ↔
      doubleMk (side i,base v.val) = doubleMk (side j,base w.val) ∧
        (chartIndex b i).2 = (chartIndex b j).2 := by
  constructor
  · intro h
    have hp := congrArg project h
    simp only [project_mk,normalPart_project] at hp
    have hv := local_base_injective o (doubleMk_eq_iff.mp hp).1
    subst w
    refine ⟨hp,chartIndex_snd_eq.mpr ?_⟩
    have hk : location (normalPart v.val i) = location (normalPart v.val j) :=
      Quotient.exact h
    have hm := place_matches i.1.property j.1.property _ _ hk
    have h_aux (i j : Index) (hn : Matches i.1.val (shiftPoint i.2 v.val)
        j.1.val (shiftPoint j.2 v.val)) : i = j ∨ neighbor b i = j := by
      generalize hiw : i.1.val = iw at hn
      generalize hjw : j.1.val = jw at hn
      generalize hiv : shiftPoint i.2 v.val = iv at hn
      generalize hjv : shiftPoint j.2 v.val = jv at hn
      cases hn with
      | same =>
        have h₁ : i.1 = j.1 := Subtype.ext (hiw.trans hjw.symm)
        have hvv : v.val.val+center i.2 = v.val.val+center j.2 :=
          congrArg Subtype.val (hiv.trans hjv.symm)
        exact Or.inl (Prod.ext h₁ (center_injective (add_left_cancel hvv)))
      | up a k x y hz he =>
        exact Or.inr (normal_match_up hb v i j k
          (by rw [hiw,hjw]) (by rwa [hjv]) (by rwa [hiv,hjv])).2
      | down a k x y hz he =>
        have he' := (normal_match_up hb v j i k
          (by rw [hiw,hjw]) (by rwa [hiv]) (by rwa [hiv,hjv])).2
        exact Or.inr (by rw [← he',neighbor_involutive])
    exact h_aux i j hm
  · rintro ⟨hp,hi⟩
    have hv := local_base_injective o (doubleMk_eq_iff.mp hp).1
    subst w
    rcases chartIndex_snd_eq.mp hi with rfl | h
    · rfl
    subst j
    have hs : side i ≠ side (neighbor b i) := by rw [side_neighbor]; cases side i <;> decide
    have hc := ((doubleMk_eq_iff.mp hp).2.resolve_left hs)
    obtain ⟨a,ha⟩ := tor_seam_iff.mp hc
    have ha' := hb v a ha
    subst a
    exact Quotient.sound (normal_neighbor b v.val i ha)

/- The two local quotient maps have the same fibers after indexing each pair by
   its even member. This gives the product chart with discrete fiber EvenIndex. -/

lemma project_covering [CompactSpace B] : IsCoveringMap project := by
  intro x
  obtain ⟨o,ho⟩ := base_surjective (doubleBase x)
  obtain ⟨b,hb⟩ := local_seam o
  let H := (localPlane o).symm.trans (arrange o b)
  have hx : x ∈ doubleOpen o := by
    change doubleBase x ∈ baseOpen o
    exact ⟨⟨o,localSheet_self o⟩,ho⟩
  apply (QuotientCharts.evenlyCovered (f := project) project.continuous
    planeMk_quotient doubleMk_quotient (doubleOpen_open o) hx H ?_ ?_).to_isEvenlyCovered_preimage
  · intro a
    obtain ⟨⟨v,i⟩,rfl⟩ := (localPlane o).surjective a
    change doubleMk (arrange o b ((localPlane o).symm (localPlane o (v,i)))).1.val =
      project (planeMk (normalPart v.val i))
    rw [Homeomorph.symm_apply_apply,arrange_apply,project_mk,normalPart_project]
    rfl
  · intro a c
    obtain ⟨⟨v,i⟩,rfl⟩ := (localPlane o).surjective a
    obtain ⟨⟨w,j⟩,rfl⟩ := (localPlane o).surjective c
    change planeMk (normalPart v.val i) = planeMk (normalPart w.val j) ↔
      doubleMk (arrange o b ((localPlane o).symm (localPlane o (v,i)))).1.val =
        doubleMk (arrange o b ((localPlane o).symm (localPlane o (w,j)))).1.val ∧
      (arrange o b ((localPlane o).symm (localPlane o (v,i)))).2 =
        (arrange o b ((localPlane o).symm (localPlane o (w,j)))).2
    simp only [Homeomorph.symm_apply_apply,arrange_apply]
    exact normal_fiber hb v w i j

end NestedPlane

def genusTwoFirstHandleCover : FirstHandleCover NestedPlane.Plane := by
  let e := HandleTile.surfaceDoubleHomeo
  let π := NestedPlane.project
  let proj : C(NestedPlane.Plane,Surface 2) := (continuousMapOfHomeo e.symm).comp π
  let coord : C(NestedPlane.Plane,ℂ) := ⟨fun p => NestedPlane.embed p / 4,
    NestedPlane.embed.continuous.div_const _⟩
  refine
    { coordinate := coord
      coordinate_injective := ?_
      projection := proj
      covering := NestedPlane.project_covering.homeomorph_comp e.symm
      right := NestedPlane.shift (1,0)
      up := NestedPlane.shift (0,1)
      right_val := ?_
      up_val := ?_
      right_proj := ?_
      up_proj := ?_
      tile := NestedPlane.root.comp HandleTile.tileSheet
      tile_proj := ?_
      tile_right := ?_
      tile_up := ?_ }
  · intro x y h
    apply NestedPlane.embed_injective
    exact (div_left_inj' (by norm_num : (4:ℂ) ≠ 0)).mp h
  · intro p
    change (NestedPlane.embed (NestedPlane.shift (1,0) p) / 4 : ℂ) = NestedPlane.embed p / 4 + 1
    rw [NestedPlane.embed_shift,add_div]
    norm_num [NestedPlane.center]
  · intro p
    change (NestedPlane.embed (NestedPlane.shift (0,1) p) / 4 : ℂ) = NestedPlane.embed p / 4 + Complex.I
    rw [NestedPlane.embed_shift,add_div]
    have he : (4 * Complex.I : ℂ) / 4 = Complex.I := by ring
    simpa [NestedPlane.center] using congrArg (NestedPlane.embed p / 4 + ·) he
  · intro p
    change e.symm (π (NestedPlane.shift (1,0) p)) = e.symm (π p)
    rw [NestedPlane.project_shift]
  · intro p
    change e.symm (π (NestedPlane.shift (0,1) p)) = e.symm (π p)
    rw [NestedPlane.project_shift]
  · intro z
    apply e.injective
    change e (e.symm (π (NestedPlane.root (HandleTile.tileSheet z)))) = e (surfaceMk z.val)
    rw [e.apply_symm_apply,NestedPlane.project_root]
    exact (HandleTile.onDouble_upper z).symm
  · intro t
    change NestedPlane.root (HandleTile.tileSheet (upperEdge 2 (otherEnd t))) =
      NestedPlane.shift (1,0) (NestedPlane.root (HandleTile.tileSheet (upperEdge 0 t)))
    rw [HandleTile.tileSheet_right,NestedPlane.shift_root]
  · intro t
    change NestedPlane.root (HandleTile.tileSheet (upperEdge 1 t)) =
      NestedPlane.shift (0,1) (NestedPlane.root (HandleTile.tileSheet (upperEdge 3 (otherEnd t))))
    rw [HandleTile.tileSheet_up,NestedPlane.shift_root]

end

end Mo374010Geometry

open Mo374010Geometry in
private theorem genusTwoSlopes : ∃ a : ℕ → CurveClass 2,
    (∀ n : ℕ, geometricIntersection (a n) (a n) = 0) ∧
    ∀ m n : ℕ, m ≠ n → 0 < geometricIntersection (a m) (a n) := by
  let a (n : ℕ) := curveClass (slopeSimple (10*n) 0)
  refine ⟨a, fun n => slopeClass_diagonal _, ?_⟩
  intro m n hmn
  apply geometricIntersection_pos_of_representatives
  · exact ⟨slopeSimple (10*m) 0, slopeSimple (10*n) 1, rfl,
      (slopeClass_parallel (10*n)).symm,
      slopeFiniteInter _ _ (by omega)⟩
  · intro c d hc hd
    exact genusTwoFirstHandleCover.slopeRepresentativesMeet (by omega : 10*m ≠ 10*n) c d hc hd

private noncomputable def identityHomeo (g : ℕ) : OrientedHomeo g :=
  ⟨1, by
    unfold PreservesOrientation
    have h : continuousMapOfHomeo (1 : Homeo g) = ContinuousMap.id _ := by
      ext x
      rfl
    rw [h, TopCat.ofHom_id]
    exact CategoryTheory.Functor.map_id _ _⟩

private theorem identityFixes {g : ℕ} (r : PMF g) :
    Fixed (mappingClass (identityHomeo g)) r := by
  obtain ⟨p, _, _, hr⟩ := r.property
  have hp : p ∈ r.val := by
    rw [hr]
    exact ⟨1, zero_lt_one, by simp⟩
  refine ⟨identityHomeo g, rfl, p, hp, p, hp, ?_⟩
  intro c
  rfl

private theorem infiniteIdentityFixed :
    {r : PMF 2 | Fixed (mappingClass (identityHomeo 2)) r}.Infinite := by
  obtain ⟨a, hdiag, hoff⟩ := genusTwoSlopes
  let p (n : ℕ) : Profile 2 := fun b => geometricIntersection (a n) b
  have hpm (n : ℕ) : p n ∈ measuredFoliations 2 := by
    apply subset_closure
    exact ⟨a n, 1, by ext b; simp [p]⟩
  have hpn (n : ℕ) : p n ≠ 0 := by
    intro h
    have hz : p n (a (n + 1)) = 0 := by rw [h]; rfl
    have hpos : 0 < geometricIntersection (a n) (a (n + 1)) :=
      hoff _ _ (by omega)
    change (geometricIntersection (a n) (a (n + 1)) : ℝ≥0) = 0 at hz
    exact hpos.ne' (by exact_mod_cast hz)
  let r (n : ℕ) : PMF 2 := ⟨ray (p n), p n, hpm n, hpn n, rfl⟩
  have hinj : Function.Injective r := by
    intro m n h
    by_contra hne
    have hm : p m ∈ (r m).val := ⟨1, zero_lt_one, by simp⟩
    rw [h] at hm
    obtain ⟨w, _, hw⟩ := hm
    have hz : p m (a n) = 0 := by
      rw [hw]
      exact mul_eq_zero.mpr (Or.inr (by simp [p, hdiag]))
    change (geometricIntersection (a m) (a n) : ℝ≥0) = 0 at hz
    exact (hoff m n hne).ne' (by exact_mod_cast hz)
  exact (Set.infinite_range_of_injective hinj).mono (by
    rintro _ ⟨n, rfl⟩
    exact identityFixes (r n))

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_374010.main) := by
  intro hh
  apply infiniteIdentityFixed
  apply hh 2 (by decide) (mappingClass (identityHomeo 2))
  refine ⟨identityHomeo 2, 2, rfl, by decide, one_pow _, ?_⟩
  let s : unitInterval := ⟨1 / 2, by constructor <;> norm_num⟩
  let c : SimpleCurve 2 := ⟨Mo374010Geometry.firstChordCurve s,
    Mo374010Geometry.firstChord_simple s⟩
  refine ⟨1, fun _ => c, by decide, ?_, ?_, ?_⟩
  · intro i j _
    exact Subsingleton.elim _ _
  · intro i j h
    exact (h (Subsingleton.elim _ _)).elim
  · intro i
    exact ⟨i, Set.image_id _⟩
