import OMAStatements.S_mo_306923

open Set Topology unitInterval
open ContinuousMap

noncomputable section

namespace OMA.S_mo_306923

private def clip (t : ℝ) : I := projIcc 0 1 zero_le_one t

-- This auxiliary deformation contracts the prescribed faces within themselves.
private def expand (n : ℕ) (t : I) (z : Cylinder n) : Cylinder n :=
  (clip (2 * (t : ℝ) - 1) * z.1, fun i => clip (2 * (t : ℝ)) * z.2 i)

private theorem clip_eq_zero {t : ℝ} (ht : t ≤ 0) : clip t = 0 :=
  projIcc_of_le_left zero_le_one ht

private theorem clip_eq_one {t : ℝ} (ht : 1 ≤ t) : clip t = 1 :=
  projIcc_of_right_le zero_le_one ht

private theorem clip_zero : clip 0 = 0 := clip_eq_zero le_rfl

private theorem clip_one : clip 1 = 1 := clip_eq_one le_rfl

private theorem continuous_clip : Continuous clip :=
  continuous_projIcc (h := zero_le_one)

private theorem expand_zero (n : ℕ) (z : Cylinder n) :
    expand n 0 z = corner n := by
  have h : clip (-1) = 0 := clip_eq_zero (by norm_num)
  simp [expand, corner, clip_zero, h]

private theorem expand_one (n : ℕ) (z : Cylinder n) :
    expand n 1 z = z := by
  have h : clip 2 = 1 := clip_eq_one (by norm_num)
  norm_num [expand, clip_one, h]

private theorem continuous_expand (n : ℕ) :
    Continuous (fun tz : I × Cylinder n => expand n tz.1 tz.2) := by
  have hv : Continuous (fun tz : I × Cylinder n => clip (2 * (tz.1 : ℝ) - 1)) :=
    continuous_clip.comp (by fun_prop)
  have hh : Continuous (fun tz : I × Cylinder n => clip (2 * (tz.1 : ℝ))) :=
    continuous_clip.comp (by fun_prop)
  exact (hv.mul continuous_snd.fst).prodMk
    (continuous_pi fun i => hh.mul ((continuous_apply i).comp continuous_snd.snd))

private theorem expand_horn {n : ℕ} (t : I) (z : horn n) :
    expand n t z.1 ∈ horn n := by
  rcases z.2 with hz | ⟨i, hi⟩
  · exact Or.inl (by simp [expand, hz])
  · by_cases ht : (t : ℝ) ≤ 1 / 2
    · have hv : clip (2 * (t : ℝ) - 1) = 0 :=
        clip_eq_zero (by linarith)
      exact Or.inl (by simp [expand, hv])
    · have hh : clip (2 * (t : ℝ)) = 1 :=
        clip_eq_one (by linarith [lt_of_not_ge ht])
      exact Or.inr ⟨i, by simpa [expand, hh] using hi⟩

private theorem closed_rim (n : ℕ) : IsClosed (rim n) := by
  classical
  have he : rim n = ⋃ i : Fin n, {x : Cube n | x i = 0} ∪ {x : Cube n | x i = 1} := by
    ext x
    simp [rim]
  rw [he]
  exact isClosed_iUnion_of_finite fun i =>
    (isClosed_eq (continuous_apply i) continuous_const).union
      (isClosed_eq (continuous_apply i) continuous_const)

private theorem closed_horn (n : ℕ) : IsClosed (horn n) :=
  (isClosed_eq continuous_fst continuous_const).union ((closed_rim n).preimage continuous_snd)

/-- Paste continuous maps defined on a pair of closed pieces. -/
private theorem glue {A Y : Type*} [TopologicalSpace A] [TopologicalSpace Y]
    (S T : Set A) (hS : IsClosed S) (hT : IsClosed T)
    (cover : ∀ a : A, a ∈ S ∨ a ∈ T)
    (f : C(S, Y)) (g : C(T, Y))
    (h : ∀ (a : A) (ha : a ∈ S) (hb : a ∈ T), f ⟨a, ha⟩ = g ⟨a, hb⟩) :
    ∃ r : C(A, Y), (∀ a : S, r a.1 = f a) ∧ (∀ b : T, r b.1 = g b) := by
  classical
  let r (a : A) := if ha : a ∈ S then f ⟨a, ha⟩ else g ⟨a, (cover a).resolve_left ha⟩
  have hf (a : A) (ha : a ∈ S) : r a = f ⟨a, ha⟩ := dif_pos ha
  have hg (a : A) (hb : a ∈ T) : r a = g ⟨a, hb⟩ := by
    by_cases ha : a ∈ S
    · exact (hf a ha).trans (h a ha hb)
    · exact dif_neg ha
  have cS : ContinuousOn r S := by
    apply continuousOn_iff_continuous_domRestrict.mpr
    rw [show S.domRestrict r = ⇑f from funext fun x => hf x.1 x.2]
    exact f.continuous
  have cT : ContinuousOn r T := by
    apply continuousOn_iff_continuous_domRestrict.mpr
    rw [show T.domRestrict r = ⇑g from funext fun x => hg x.1 x.2]
    exact g.continuous
  have hu : S ∪ T = univ := Set.eq_univ_of_forall cover
  have cr : Continuous r := by
    rw [← continuousOn_univ, ← hu]
    exact cS.union_of_isClosed cT hS hT
  exact ⟨⟨r, cr⟩, fun a => hf a a.2, fun b => hg b b.2⟩

variable {E X : Type*} [TopologicalSpace E] [TopologicalSpace X]

private theorem liftBoundary {p : C(E, X)} {n : ℕ}
    (hp : ∀ (m : ℕ) (base : C(Cylinder m, X)) (partialLift : C(horn m, E)),
      (∀ z : horn m, p (partialLift z) = base z.1) →
        ∃ fullLift : C(Cylinder m, E), (∀ z, p (fullLift z) = base z) ∧
          (∀ z : horn m, fullLift z.1 = partialLift z))
    (base : C(I × boundary n, X)) (H : C(I × horn n, E)) (fE : C(boundary n, E))
    (hH : ∀ t z, p (H (t, z)) = base (t, hornInclusion n z))
    (hf : ∀ z, p (fE z) = base (0, z))
    (hzero : ∀ z, H (0, z) = fE (hornInclusion n z)) :
    ∃ lift : C(I × boundary n, E), (∀ tz, p (lift tz) = base tz) ∧
      (∀ z, lift (0, z) = fE z) ∧ (∀ t z, lift (t, hornInclusion n z) = H (t, z)) := by
  let top : C(Cube n, boundary n) :=
    ⟨fun x => ⟨(1, x), Or.inr rfl⟩, (continuous_const.prodMk continuous_id).subtype_mk _⟩
  let topBaseMap : C(Cylinder n, X) :=
    base.comp ⟨fun tx => (tx.1, top tx.2),
      continuous_fst.prodMk (top.continuous.comp continuous_snd)⟩
  -- Prescribe the initial and lateral data for lifting over the top disk.
  let B₀ : Set (horn n) := {z | z.1.1 = 0}
  let Bₛ : Set (horn n) := {z | z.1.2 ∈ rim n}
  let initial : C(B₀, E) :=
    ⟨fun z => fE (top z.1.1.2), fE.continuous.comp
      (top.continuous.comp ((continuous_snd.comp continuous_subtype_val).comp
        continuous_subtype_val))⟩
  let lateral : C(Bₛ, E) :=
    ⟨fun z => H (z.1.1.1, ⟨(1, z.1.1.2), Or.inr z.2⟩),
      H.continuous.comp (((continuous_fst.comp continuous_subtype_val).comp
        continuous_subtype_val).prodMk ((continuous_const.prodMk
          ((continuous_snd.comp continuous_subtype_val).comp
            continuous_subtype_val)).subtype_mk _))⟩
  obtain ⟨part, part₀, partₛ⟩ := glue B₀ Bₛ
    (isClosed_eq (continuous_fst.comp continuous_subtype_val) continuous_const)
    ((closed_rim n).preimage (continuous_snd.comp continuous_subtype_val))
    (fun z => z.2) initial lateral (by
      intro z hz₀ hzₛ
      change fE (top z.1.2) = H (z.1.1, ⟨(1, z.1.2), Or.inr hzₛ⟩)
      have hz : z.1.1 = 0 := hz₀
      rw [hz]
      exact (hzero ⟨(1, z.1.2), Or.inr hzₛ⟩).symm)
  have hpart (z : horn n) : p (part z) = topBaseMap z.1 := by
    rcases z.2 with hz₀ | hzₛ
    · rw [part₀ ⟨z, hz₀⟩]
      change p (fE (top z.1.2)) = base (z.1.1, top z.1.2)
      rw [hz₀]
      exact hf _
    · rw [partₛ ⟨z, hzₛ⟩]
      exact hH _ _
  obtain ⟨topLift, topBase, topBoundary⟩ := hp n topBaseMap part hpart
  have top_initial (x : Cube n) : topLift (0, x) = fE (top x) := by
    let z : horn n := ⟨(0, x), Or.inl rfl⟩
    exact (topBoundary z).trans (part₀ ⟨z, rfl⟩)
  have top_lateral (t : I) (x : Cube n) (hx : x ∈ rim n) :
      topLift (t, x) = H (t, ⟨(1, x), Or.inr hx⟩) := by
    let z : horn n := ⟨(t, x), Or.inr hx⟩
    exact (topBoundary z).trans (partₛ ⟨z, hx⟩)
  -- Paste the top disk lift to the lift on the prescribed faces.
  let S : Set (I × boundary n) := {z | z.2.1 ∈ horn n}
  let T : Set (I × boundary n) := {z | z.2.1.1 = 1}
  let lS : C(S, E) :=
    ⟨fun z => H (z.1.1, ⟨z.1.2.1, z.2⟩),
      H.continuous.comp ((continuous_fst.comp continuous_subtype_val).prodMk
        ((continuous_subtype_val.comp (continuous_snd.comp continuous_subtype_val)).subtype_mk _))⟩
  let lT : C(T, E) :=
    ⟨fun z => topLift (z.1.1, z.1.2.1.2),
      topLift.continuous.comp ((continuous_fst.comp continuous_subtype_val).prodMk
        (continuous_snd.comp (continuous_subtype_val.comp
          (continuous_snd.comp continuous_subtype_val))))⟩
  obtain ⟨lift, liftS, liftT⟩ := glue S T
    ((closed_horn n).preimage (continuous_subtype_val.comp continuous_snd))
    (isClosed_eq (continuous_fst.comp (continuous_subtype_val.comp continuous_snd))
      continuous_const)
    (fun z => z.2.2) lS lT (by
      intro z hzS hzT
      have ht : z.2.1.1 = 1 := hzT
      have hx : z.2.1.2 ∈ rim n := by
        rcases hzS with h | h
        · exact (zero_ne_one (h.symm.trans ht)).elim
        · exact h
      change H (z.1, ⟨z.2.1, hzS⟩) = topLift (z.1, z.2.1.2)
      rw [top_lateral _ _ hx]
      exact congrArg (fun u : horn n => H (z.1, u))
        (Subtype.ext (Prod.ext ht rfl)))
  refine ⟨lift, ?_, ?_, ?_⟩
  · rintro ⟨t, z⟩
    rcases z.2 with hzS | hzT
    · rw [liftS ⟨(t, z), hzS⟩]
      exact hH t ⟨z.1, hzS⟩
    · rw [liftT ⟨(t, z), hzT⟩]
      change p (topLift (t, z.1.2)) = _
      rw [topBase]
      exact congrArg (fun b : boundary n => base (t, b))
        (Subtype.ext (Prod.ext hzT.symm rfl))
  · intro z
    rcases z.2 with hzS | hzT
    · rw [liftS ⟨(0, z), hzS⟩]
      exact hzero ⟨z.1, hzS⟩
    · rw [liftT ⟨(0, z), hzT⟩]
      change topLift (0, z.1.2) = fE z
      rw [top_initial]
      exact fE.congr_arg (Subtype.ext (Prod.ext hzT.symm rfl))
  · intro t z
    exact liftS ⟨(t, hornInclusion n z), z.2⟩

private theorem radial_zero (n : ℕ) (z : Cylinder n) : radial n 0 z = z := by
  exact Prod.ext (Subtype.ext (by simp [radial, radialCoord])) (funext fun i =>
    Subtype.ext (by simp [radial, radialCoord]))

private theorem radial_one (n : ℕ) (z : Cylinder n) : radial n 1 z = center n := by
  exact Prod.ext (Subtype.ext (by simp [radial, radialCoord, center, midpoint]))
    (funext fun i => Subtype.ext (by simp [radial, radialCoord, center, midpoint]))

private theorem continuous_radial (n : ℕ) :
    Continuous (fun tz : I × Cylinder n => radial n tz.1 tz.2) := by
  have cr : Continuous (fun tx : I × I => radialCoord tx.1 tx.2) := by
    apply Continuous.subtype_mk
    change Continuous (fun tx : I × I =>
      (1 - (tx.1 : ℝ)) * (tx.2 : ℝ) + (tx.1 : ℝ) / 2)
    fun_prop
  exact (cr.comp (continuous_fst.prodMk continuous_snd.fst)).prodMk
    (continuous_pi fun i => cr.comp (continuous_fst.prodMk
      ((continuous_apply i).comp continuous_snd.snd)))

private def centered {n : ℕ} (z : Cylinder n) : Fin n → ℝ :=
  fun i => 2 * (z.2 i : ℝ) - 1

private def projectionScale {n : ℕ} (z : Cylinder n) : ℝ :=
  max (1 - (z.1 : ℝ) / 2) ‖centered z‖

private theorem norm_centered_le {n : ℕ} (z : Cylinder n) : ‖centered z‖ ≤ 1 :=
  (pi_norm_le_iff_of_nonneg zero_le_one).2 fun i => by
    rw [Real.norm_eq_abs, abs_le]
    unfold centered
    constructor <;> linarith [(z.2 i).2.1, (z.2 i).2.2]

private theorem scale_pos {n : ℕ} (z : Cylinder n) : 0 < projectionScale z :=
  lt_of_lt_of_le (by linarith [z.1.2.2]) (le_max_left _ _)

/-- Project from the point above the middle of the top face onto the open box. -/
private def projectHorn {n : ℕ} (z : Cylinder n) : Cylinder n :=
  (clip (2 - (2 - (z.1 : ℝ)) / projectionScale z),
    fun i => clip ((1 + centered z i / projectionScale z) / 2))

private theorem project_mem {n : ℕ} (z : Cylinder n) : projectHorn z ∈ horn n := by
  by_cases h : ‖centered z‖ ≤ 1 - (z.1 : ℝ) / 2
  · left
    apply clip_eq_zero
    rw [show projectionScale z = _ from max_eq_left h]
    have hd : 0 < 1 - (z.1 : ℝ) / 2 := by linarith [z.1.2.2]
    have he : (2 - (z.1 : ℝ)) / (1 - (z.1 : ℝ) / 2) = 2 :=
      (div_eq_iff hd.ne').2 (by ring)
    rw [he, sub_self]
  · right
    have hd : projectionScale z = ‖centered z‖ := max_eq_right (le_of_not_ge h)
    have hn : 0 < ‖centered z‖ := hd ▸ scale_pos z
    have hi : ∃ i, |centered z i| = ‖centered z‖ := by
      by_contra! hne
      apply (lt_irrefl ‖centered z‖)
      apply (pi_norm_lt_iff hn).2
      intro i
      rw [Real.norm_eq_abs]
      exact lt_of_le_of_ne (by simpa only [Real.norm_eq_abs] using norm_le_pi_norm (centered z) i)
        (hne i)
    obtain ⟨i, hi⟩ := hi
    refine ⟨i, ?_⟩
    change clip ((1 + centered z i / projectionScale z) / 2) = 0 ∨
      clip ((1 + centered z i / projectionScale z) / 2) = 1
    rw [hd]
    rcases le_total 0 (centered z i) with hp | hm
    · right
      rw [← hi, abs_of_nonneg hp]
      have hne : centered z i ≠ 0 := by
        rw [abs_of_nonneg hp] at hi
        exact hi.trans_ne hn.ne'
      rw [div_self hne]
      exact clip_eq_one (by norm_num)
    · left
      rw [← hi, abs_of_nonpos hm]
      have hne : -(centered z i) ≠ 0 := by
        rw [abs_of_nonpos hm] at hi
        exact hi.trans_ne hn.ne'
      have he : centered z i / -(centered z i) = -1 :=
        (div_eq_iff hne).2 (by ring)
      rw [he]
      exact clip_eq_zero (by norm_num)

private theorem project_fixed {n : ℕ} (z : horn n) : projectHorn z.1 = z.1 := by
  have hd : projectionScale z.1 = 1 := by
    apply le_antisymm
    · exact max_le (by linarith [z.1.1.2.1]) (norm_centered_le z.1)
    · rcases z.2 with h | ⟨i, h | h⟩
      · apply le_trans _ (le_max_left _ _)
        simp [h]
      · apply le_trans _ (le_max_right _ _)
        have hi := norm_le_pi_norm (centered z.1) i
        norm_num [centered, h, Real.norm_eq_abs] at hi ⊢
        exact hi
      · apply le_trans _ (le_max_right _ _)
        have hi := norm_le_pi_norm (centered z.1) i
        norm_num [centered, h, Real.norm_eq_abs] at hi ⊢
        exact hi
  unfold projectHorn
  rw [hd]
  refine Prod.ext ?_ (funext fun i => ?_)
  · rw [show (2 - (2 - (z.1.1 : ℝ)) / 1) = (z.1.1 : ℝ) by ring]
    exact projIcc_of_mem zero_le_one z.1.1.2
  · change clip ((1 + centered z.1 i / 1) / 2) = z.1.2 i
    rw [show (1 + centered z.1 i / 1) / 2 = (z.1.2 i : ℝ) by unfold centered; ring]
    exact projIcc_of_mem zero_le_one (z.1.2 i).2

private def hornRetract (n : ℕ) : C(Cylinder n, horn n) := by
  have ch : Continuous (centered (n := n)) := by
    apply continuous_pi
    intro i
    change Continuous (fun z : Cylinder n => 2 * (z.2 i : ℝ) - 1)
    fun_prop
  have cd : Continuous (projectionScale (n := n)) := by
    unfold projectionScale
    exact (by fun_prop : Continuous (fun z : Cylinder n => 1 - (z.1 : ℝ) / 2)).max ch.norm
  have cdiv (f : Cylinder n → ℝ) (hf : Continuous f) :
      Continuous (fun z => f z / projectionScale z) :=
    hf.div cd fun z => (scale_pos z).ne'
  refine ⟨fun z => ⟨projectHorn z, project_mem z⟩, ?_⟩
  apply Continuous.subtype_mk
  apply Continuous.prodMk
  · exact continuous_clip.comp (continuous_const.sub (cdiv _ (by fun_prop)))
  · exact continuous_pi fun i => continuous_clip.comp
      ((continuous_const.add (cdiv _ ((continuous_apply i).comp ch))).div_const 2)

private theorem extendFiberHomotopy {Y : Type*} [TopologicalSpace Y] {n : ℕ}
    (f : C(boundary n, Y)) (H : C(I × horn n, Y))
    (hH : ∀ z, H (0, z) = f (hornInclusion n z)) :
    ∃ G : C(I × boundary n, Y),
      (∀ b, G (0, b) = f b) ∧ (∀ t z, G (t, hornInclusion n z) = H (t, z)) := by
  let p : C(Y, Unit) := const _ ()
  obtain ⟨G, _, h₀, hU⟩ := liftBoundary (p := p)
    (fun m _ partialLift _ => ⟨partialLift.comp (hornRetract m),
      fun _ => Subsingleton.elim _ _, fun z =>
        partialLift.congr_arg (Subtype.ext (project_fixed z))⟩)
    (const _ ()) H f (fun _ _ => rfl) (fun _ => rfl) hH
  exact ⟨G, h₀, hU⟩

private theorem hornHomotopy {Y : Type*} [TopologicalSpace Y] {n : ℕ}
    (a b : C(horn n, Y)) (h : Joined (a (hornCorner n)) (b (hornCorner n))) :
    a.Homotopic b := by
  let r : C(I × horn n, horn n) := ⟨fun tz => ⟨expand n tz.1 tz.2.1, expand_horn tz.1 tz.2⟩,
    ((continuous_expand n).comp (continuous_fst.prodMk
      (continuous_subtype_val.comp continuous_snd))).subtype_mk _⟩
  have r_zero (z : horn n) : r (0, z) = hornCorner n := Subtype.ext (expand_zero n z.1)
  have r_one (z : horn n) : r (1, z) = z := Subtype.ext (expand_one n z.1)
  let contract (k : C(horn n, Y)) : Homotopy (const _ (k (hornCorner n))) k := {
    toFun tz := k (r tz)
    continuous_toFun := k.continuous.comp r.continuous
    map_zero_left z := congrArg k (r_zero z)
    map_one_left z := congrArg k (r_one z) }
  let γ := h.somePath
  let pathHomotopy :
      Homotopy (const (horn n) (a (hornCorner n))) (const (horn n) (b (hornCorner n))) := {
    toFun tz := γ tz.1
    continuous_toFun := γ.continuous.comp continuous_fst
    map_zero_left _ := γ.source
    map_one_left _ := γ.target }
  exact ⟨((contract a).symm.trans pathHomotopy).trans (contract b)⟩

private def atCenter {p : C(E, X)} {n : ℕ} {φ : C(Cylinder n, X)} {s : C(horn n, E)}
    (L : HornLift p φ s) : C(horn n, Fiber p (φ (center n))) :=
  ⟨fun z => ⟨L.lift (1, z), (L.projects 1 z).trans (congrArg φ (radial_one n z.1))⟩,
    (L.lift.continuous.comp (continuous_const.prodMk continuous_id)).subtype_mk _⟩

private theorem constructHornLift {p : C(E, X)} (hp : Serre p) {n : ℕ}
    (φ : C(Cylinder n, X)) (s : C(horn n, E)) (hs : ∀ z : horn n, p (s z) = φ z.1) :
    Nonempty (HornLift p φ s) := by
  obtain ⟨S, hS, hSU⟩ := hp.1 n φ s hs
  let base : C(I × Cylinder n, X) :=
    ⟨fun tz => φ (radial n tz.1 tz.2), φ.continuous.comp (continuous_radial n)⟩
  have h₀ (z : Cylinder n) : p (S z) = base (0, z) := by
    change p (S z) = φ (radial n 0 z)
    rw [radial_zero, hS]
  obtain ⟨L, hL, hL₀⟩ := hp.2 n base S h₀
  exact ⟨⟨L.comp ⟨fun tz => (tz.1, tz.2.1),
    continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd)⟩,
    fun t z => hL (t, z.1), fun z => (hL₀ z.1).trans (hSU z)⟩⟩

private theorem realizeRadial {p : C(E, X)} (hp : Serre p) {n : ℕ}
    {φ : C(Cylinder n, X)} {s : C(horn n, E)} (L : HornLift p φ s)
    (f : C(boundary n, Fiber p (φ (center n))))
    (hf : Joined (f (boundaryCorner n)) (atCenter L (hornCorner n))) :
    Prescribes p φ s f := by
  -- Adjust the representative within the center fiber to match the prescribed faces.
  obtain ⟨H⟩ := hornHomotopy (f.comp (hornInclusion n)) (atCenter L) hf
  obtain ⟨G, hG₀, hGU⟩ := extendFiberHomotopy f H.toContinuousMap H.apply_zero
  let g : C(boundary n, Fiber p (φ (center n))) :=
    ⟨fun b => G (1, b), G.continuous.comp (continuous_const.prodMk continuous_id)⟩
  have hgU (z : horn n) : g (hornInclusion n z) = atCenter L z :=
    (hGU 1 z).trans (H.apply_one z)
  let homotopy : Homotopy f g := {
    toFun := G
    continuous_toFun := G.continuous
    map_zero_left := hG₀
    map_one_left := fun _ => rfl }
  let gE : C(boundary n, E) := ⟨fun b => (g b).1, continuous_subtype_val.comp g.continuous⟩
  -- Lift the reverse radial contraction from this representative, then reverse its time.
  let reverse {Y : Type} [TopologicalSpace Y] : C(I × Y, I × Y) :=
    ⟨fun tz => (σ tz.1, tz.2), (continuous_symm.comp continuous_fst).prodMk continuous_snd⟩
  let base : C(I × boundary n, X) :=
    ⟨fun tz => φ (radial n tz.1 tz.2.1),
      φ.continuous.comp ((continuous_radial n).comp
        (continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd)))⟩
  let Lrev := L.lift.comp reverse
  have hbase₀ (z : boundary n) : p (gE z) = (base.comp reverse) (0, z) := by
    change p (g z).1 = φ (radial n (σ (0 : I)) z.1)
    rw [symm_zero, radial_one]
    exact (g z).2
  have hLrev₀ (z : horn n) : Lrev (0, z) = gE (hornInclusion n z) := by
    change L.lift (σ (0 : I), z) = (g (hornInclusion n z)).1
    rw [symm_zero, hgU]
    rfl
  obtain ⟨M, hM, hM₀, hMU⟩ := liftBoundary hp.1 (base.comp reverse) Lrev gE
    (fun t z => L.projects (σ t) z) hbase₀ hLrev₀
  let lift := M.comp reverse
  let extended : C(boundary n, E) :=
    ⟨fun z => lift (0, z), lift.continuous.comp (continuous_const.prodMk continuous_id)⟩
  have hproj (t : I) (z : boundary n) : p (lift (t, z)) = φ (radial n t z.1) := by
    change p (M (σ t, z)) = _
    rw [hM (σ t, z)]
    change φ (radial n (σ (σ t)) z.1) = _
    rw [symm_symm]
  refine ⟨extended, lift, g, fun z => ?_, fun z => ?_, hproj, fun _ => rfl,
    fun z => ?_, ⟨homotopy.symm⟩⟩
  · change p (lift (0, z)) = φ z.1
    simpa only [radial_zero] using hproj 0 z
  · change M (σ (0 : I), hornInclusion n z) = s z
    rw [hMU]
    change L.lift (σ (σ (0 : I)), z) = s z
    rw [symm_symm, L.initial]
  · change M (σ (1 : I), z) = gE z
    rw [symm_one, hM₀]

end OMA.S_mo_306923

open OMA.S_mo_306923 in
theorem OMA.solution : type_of% @OMA.S_mo_306923.main := by
  intro E X _ _ p hp n φ s hs f
  have sufficient (L : HornLift p φ s)
      (h : Joined (f (boundaryCorner n)) (atCenter L (hornCorner n))) :
      Prescribes p φ s f := realizeRadial hp L f h
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · rintro ⟨extended, lift, g, _, he, hl, h₀, h₁, ⟨H⟩⟩
    let L : HornLift p φ s := {
      lift := lift.comp ⟨fun tz => (tz.1, hornInclusion n tz.2),
        continuous_fst.prodMk ((hornInclusion n).continuous.comp continuous_snd)⟩
      projects := fun t z => hl t (hornInclusion n z)
      initial := fun z => (h₀ (hornInclusion n z)).trans (he z) }
    have heq : g (boundaryCorner n) = atCenter L (hornCorner n) :=
      Subtype.ext (h₁ (boundaryCorner n)).symm
    let path : Path (g (boundaryCorner n)) (f (boundaryCorner n)) :=
      ⟨⟨fun t => H (t, boundaryCorner n),
        H.continuous.comp (continuous_id.prodMk continuous_const)⟩,
        H.apply_zero _, H.apply_one _⟩
    refine ⟨L, (atCenter L (hornCorner n)).2, ?_⟩
    change Joined (f (boundaryCorner n)) (atCenter L (hornCorner n))
    rw [← heq]
    exact Joined.symm ⟨path⟩
  · rintro ⟨L, _, h⟩
    exact sufficient L h
  · intro h
    obtain ⟨L⟩ := constructHornLift hp φ s hs
    exact sufficient L (h _ _)
