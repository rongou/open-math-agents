import OMAStatements.S_mo_206436

/-
Finite cubical subdivision crux. {n : ℕ}
    (K U : Set (Box (Fin n))) (hK : IsCompact K) (hU : IsOpen U) (hKU : K ⊆ U) :
    ∃ (ι : Type) (_ : Fintype ι) (Q : ι → Set (Box (Fin n))) (rank : ι → ℕ),
      (∀ i, IsClosed (Q i)) ∧ (∀ i, Q i ⊆ U) ∧ K ⊆ (⋃ i, Q i) ∧
      ∃ e : ∀ i, Box (Fin (rank i)) ≃ₜ Q i,
        (∀ i z, z ∈ Cube.boundary (Fin (rank i)) →
          ∃ j, rank j < rank i ∧ (e i z).1 ∈ Q j) ∧
        (∀ i, Q i ⊆ Cube.boundary (Fin n) ∨ ∀ z,
          (e i z).1 ∈ Cube.boundary (Fin n) → z ∈ Cube.boundary (Fin (rank i))) ∧
        ∀ i j, i ≠ j → rank j ≤ rank i → ∀ z,
          (e i z).1 ∈ Q j → z ∈ Cube.boundary (Fin (rank i))
-/

open scoped unitInterval Topology
open Set Topology
open OMA.S_mo_206436

namespace SuspensionProof

universe u v

private abbrev Box (N : Type) := N → I

private theorem closed_boundary (N : Type) [Finite N] : IsClosed (Cube.boundary N) := by
  classical
  have h : Cube.boundary N = ⋃ i : N, (fun x : Box N => x i) ⁻¹' ({0, 1} : Set I) := by
    ext x
    simp [Cube.boundary]
  rw [h]
  apply isClosed_iUnion_of_finite
  intro i
  exact (isClosed_singleton.union isClosed_singleton).preimage (continuous_apply i)

private def centered {N : Type} (z : Box N) (i : N) : ℝ := 2 * (z i : ℝ) - 1

private theorem continuous_centered {N : Type} : Continuous (@centered N) := by
  exact continuous_pi fun i => by
    unfold centered
    fun_prop

private theorem radius_le {N : Type} [Fintype N] (z : Box N) : ‖centered z‖ ≤ 1 := by
  apply (pi_norm_le_iff_of_nonneg (by norm_num : (0 : ℝ) ≤ 1)).2
  intro i
  rw [Real.norm_eq_abs, abs_le]
  have ha := unitInterval.nonneg (z i)
  have hb := unitInterval.le_one (z i)
  unfold centered
  constructor <;> linarith

private theorem boundary_radius {N : Type} [Fintype N] (z : Box N) :
    z ∈ Cube.boundary N ↔ ‖centered z‖ = 1 := by
  constructor
  · rintro ⟨i, hi⟩
    apply le_antisymm (radius_le z)
    have h := norm_le_pi_norm (centered z) i
    rcases hi with hi | hi <;> norm_num [centered, hi, Real.norm_eq_abs] at h <;> exact h
  · intro h
    by_contra hn
    have ht : ‖centered z‖ < 1 := (pi_norm_lt_iff (by norm_num : (0 : ℝ) < 1)).2 (fun i => by
      have h0 : (z i : ℝ) ≠ 0 := fun hi => hn ⟨i, Or.inl (Subtype.ext hi)⟩
      have h1 : (z i : ℝ) ≠ 1 := fun hi => hn ⟨i, Or.inr (Subtype.ext hi)⟩
      have ha := lt_of_le_of_ne (unitInterval.nonneg (z i)) (Ne.symm h0)
      have hb := lt_of_le_of_ne (unitInterval.le_one (z i)) h1
      rw [Real.norm_eq_abs, abs_lt]
      unfold centered
      constructor <;> linarith)
    linarith

private def cylinderSide (N : Type) : Set (I × Box N) :=
  {p | p.1 = 0 ∨ p.2 ∈ Cube.boundary N}

private noncomputable def rayDenom {N : Type} [Fintype N] (p : I × Box N) : ℝ :=
  max ‖centered p.2‖ ((2 - (p.1 : ℝ)) / 2)

private theorem rayDenom_pos {N : Type} [Fintype N] (p : I × Box N) : 0 < rayDenom p := by
  have h := unitInterval.le_one p.1
  exact lt_of_lt_of_le (by linarith : (0 : ℝ) < (2 - (p.1 : ℝ)) / 2) (le_max_right ..)

private theorem rayDenom_le {N : Type} [Fintype N] (p : I × Box N) : rayDenom p ≤ 1 := by
  have h := unitInterval.nonneg p.1
  exact max_le (radius_le p.2) (by linarith)

private noncomputable def rayTime {N : Type} [Fintype N] (p : I × Box N) : I :=
  ⟨2 - (2 - (p.1 : ℝ)) / rayDenom p, by
    have h := unitInterval.le_one p.1
    have hq := rayDenom_pos p
    constructor
    · have hh : (2 - (p.1 : ℝ)) / rayDenom p ≤ 2 := by
        apply (div_le_iff₀ hq).2
        have hm : (2 - (p.1 : ℝ)) / 2 ≤ rayDenom p := le_max_right .. 
        linarith
      linarith
    · have hh : 1 ≤ (2 - (p.1 : ℝ)) / rayDenom p := by
        apply (le_div_iff₀ hq).2
        have hm := rayDenom_le p
        linarith
      linarith⟩

private theorem ray_ratio_abs {N : Type} [Fintype N] (p : I × Box N) (i : N) :
    |centered p.2 i / rayDenom p| ≤ 1 := by
  rw [abs_div, abs_of_pos (rayDenom_pos p), div_le_iff₀ (rayDenom_pos p), one_mul]
  exact (Real.norm_eq_abs _ ▸ norm_le_pi_norm (centered p.2) i).trans (le_max_left ..)

private noncomputable def rayBox {N : Type} [Fintype N] (p : I × Box N) : Box N :=
  fun i => ⟨(1 + centered p.2 i / rayDenom p) / 2, by
    obtain ⟨hl, hu⟩ := abs_le.mp (ray_ratio_abs p i)
    constructor <;> linarith⟩

private theorem ray_hits {N : Type} [Fintype N] (p : I × Box N) :
    (rayTime p, rayBox p) ∈ cylinderSide N := by
  by_cases h : ‖centered p.2‖ ≤ (2 - (p.1 : ℝ)) / 2
  · left
    apply Subtype.ext
    change 2 - (2 - (p.1 : ℝ)) / rayDenom p = 0
    rw [rayDenom, max_eq_right h]
    have hp := unitInterval.le_one p.1
    have hn : (2 - (p.1 : ℝ)) ≠ 0 := by linarith
    field_simp
    <;> ring
  · right
    have hp := rayDenom_pos p
    by_contra hn
    have hlt : ‖centered p.2‖ < rayDenom p := (pi_norm_lt_iff hp).2 (fun i => by
      have ha := ray_ratio_abs p i
      have he : |centered p.2 i / rayDenom p| ≠ 1 := by
        intro he
        rcases abs_eq (by norm_num : (0 : ℝ) ≤ 1) |>.mp he with he | he
        · apply hn
          refine ⟨i, Or.inr (Subtype.ext ?_)⟩
          change (1 + centered p.2 i / rayDenom p) / 2 = 1
          rw [he]
          norm_num
        · apply hn
          refine ⟨i, Or.inl (Subtype.ext ?_)⟩
          change (1 + centered p.2 i / rayDenom p) / 2 = 0
          rw [he]
          norm_num
      have hh := lt_of_le_of_ne ha he
      rwa [abs_div, abs_of_pos hp, div_lt_iff₀ hp, one_mul, ← Real.norm_eq_abs] at hh)
    rw [rayDenom, max_eq_left (le_of_not_ge h)] at hlt
    exact (lt_irrefl _ hlt)

private noncomputable def cylinderRetract {N : Type} [Fintype N] :
    C(I × Box N, cylinderSide N) :=
  ⟨fun p => ⟨(rayTime p, rayBox p), ray_hits p⟩, by
    have hc : Continuous (@rayDenom N _) := by
      unfold rayDenom
      exact ((continuous_centered.comp continuous_snd).norm).max (by fun_prop)
    apply Continuous.subtype_mk
    apply Continuous.prodMk
    · apply Continuous.subtype_mk
      exact continuous_const.sub ((continuous_const.sub (continuous_subtype_val.comp continuous_fst)).div hc
        (fun p => (rayDenom_pos p).ne'))
    · apply continuous_pi
      intro i
      apply Continuous.subtype_mk
      exact (continuous_const.add (((continuous_apply i).comp (continuous_centered.comp continuous_snd)).div hc
        (fun p => (rayDenom_pos p).ne'))).div_const 2⟩

private theorem cylinderRetract_fixed {N : Type} [Fintype N] (p : I × Box N)
    (hp : p ∈ cylinderSide N) : (cylinderRetract p : I × Box N) = p := by
  have h : rayDenom p = 1 := by
    rcases hp with h | h
    · have ht : (p.1 : ℝ) = 0 := congrArg Subtype.val h
      rw [rayDenom, ht]
      norm_num
      exact radius_le p.2
    · rw [rayDenom, (boundary_radius _).1 h]
      exact max_eq_left (by linarith [unitInterval.nonneg p.1])
  apply Prod.ext
  · apply Subtype.ext
    change 2 - (2 - (p.1 : ℝ)) / rayDenom p = (p.1 : ℝ)
    rw [h]
    ring
  · funext i
    apply Subtype.ext
    change (1 + centered p.2 i / rayDenom p) / 2 = (p.2 i : ℝ)
    rw [h, centered]
    ring

variable {X : Type u} {Y : Type v} [TopologicalSpace X] [TopologicalSpace Y]

private theorem extend_homotopy {N : Type} [Fintype N]
    (a : C(Box N, X)) (h : C(I × Cube.boundary N, X))
    (ha : ∀ z : Cube.boundary N, h (0, z) = a z) :
    ∃ H : C(I × Box N, X), (∀ z, H (0, z) = a z) ∧
      ∀ t (z : Cube.boundary N), H (t, z) = h (t, z) := by
  classical
  let data : cylinderSide N → X := fun p =>
    if hp : p.1.2 ∈ Cube.boundary N then h (p.1.1, ⟨p.1.2, hp⟩)
    else a p.1.2
  have hd : Continuous data := by
    apply continuousOn_univ.mp
    let bottom : Set (cylinderSide N) := {p | p.1.1 = 0}
    let side : Set (cylinderSide N) := {p | p.1.2 ∈ Cube.boundary N}
    have hcover : bottom ∪ side = univ := eq_univ_of_forall fun p => p.2
    rw [← hcover]
    apply ContinuousOn.union_of_isClosed
    · apply (a.continuous.comp (continuous_snd.comp continuous_subtype_val)).continuousOn.congr
      intro p hp
      change p.1.1 = 0 at hp
      by_cases hz : p.1.2 ∈ Cube.boundary N
      · simp only [data, dif_pos hz, hp]
        exact ha _
      · simp [data, hz]
    · apply continuousOn_iff_continuous_restrict.mpr
      have hc : Continuous (fun p : side => (p.1.1.1, (⟨p.1.1.2, p.2⟩ : Cube.boundary N))) := by
        exact (continuous_fst.comp (continuous_subtype_val.comp continuous_subtype_val)).prodMk
          ((continuous_snd.comp (continuous_subtype_val.comp continuous_subtype_val)).subtype_mk _)
      convert h.continuous.comp hc using 1
      funext p
      exact dif_pos p.2
    · exact isClosed_singleton.preimage (continuous_fst.comp continuous_subtype_val)
    · exact (closed_boundary N).preimage (continuous_snd.comp continuous_subtype_val)
  let H : C(I × Box N, X) := (⟨data, hd⟩ : C(cylinderSide N, X)).comp cylinderRetract
  have at_fixed (p : I × Box N) (hp : p ∈ cylinderSide N) : H p = data ⟨p, hp⟩ := by
    change data (cylinderRetract p) = _
    congr 1
    exact Subtype.ext (cylinderRetract_fixed p hp)
  refine ⟨H, fun z => ?_, fun t z => ?_⟩
  · rw [at_fixed _ (Or.inl rfl)]
    by_cases hz : z ∈ Cube.boundary N
    · simpa [data, hz] using ha ⟨z, hz⟩
    · simp [data, hz]
  · rw [at_fixed _ (Or.inr z.2)]
    exact dif_pos z.2

private theorem paste_closed {D : Type*} [TopologicalSpace D] {s t : Set D}
    (hs : IsClosed s) (ht : IsClosed t) (hcover : s ∪ t = univ)
    (a : C(s, X)) (b : C(t, X)) (hab : ∀ p (hp : p ∈ s) (hq : p ∈ t), a ⟨p, hp⟩ = b ⟨p, hq⟩) :
    ∃ c : C(D, X), (∀ p : s, c p = a p) ∧ (∀ p : t, c p = b p) := by
  classical
  have cover (p : D) : p ∈ s ∨ p ∈ t := by
    have : p ∈ s ∪ t := by rw [hcover]; exact mem_univ p
    exact this
  let c : D → X := fun p => if hp : p ∈ s then a ⟨p, hp⟩ else b ⟨p, (cover p).resolve_left hp⟩
  have cs (p : s) : c p = a p := dif_pos p.2
  have ct (p : t) : c p = b p := by
    by_cases hp : (p : D) ∈ s
    · exact (dif_pos hp).trans (hab p hp p.2)
    · exact dif_neg hp
  have hc : Continuous c := by
    apply continuousOn_univ.mp
    rw [← hcover]
    apply ContinuousOn.union_of_isClosed _ _ hs ht
    · exact continuousOn_iff_continuous_restrict.mpr
        (a.continuous.congr fun p => (cs p).symm)
    · exact continuousOn_iff_continuous_restrict.mpr
        (b.continuous.congr fun p => (ct p).symm)
  exact ⟨⟨c, hc⟩, cs, ct⟩

private def fullSide (N : Type) : Set (I × Box N) :=
  {p | p.1 = 0 ∨ p.1 = 1 ∨ p.2 ∈ Cube.boundary N}

private noncomputable def splitCube (n : ℕ) : Box (Fin (n + 1)) ≃ₜ I × Box (Fin n) where
  toFun z := (z 0, fun i => z i.succ)
  invFun p := Fin.cons p.1 p.2
  left_inv z := by funext i; refine Fin.cases ?_ (fun j => ?_) i <;> simp
  right_inv p := by ext <;> simp
  continuous_toFun := (continuous_apply 0).prodMk (continuous_pi fun i => continuous_apply i.succ)
  continuous_invFun := by
    apply continuous_pi
    intro i
    induction i using Fin.cases with
    | zero => simpa only [Fin.cons_zero] using
        (continuous_fst : Continuous fun p : I × Box (Fin n) => p.1)
    | succ j =>
        simp only [Fin.cons_succ]
        exact (continuous_apply j).comp continuous_snd

private theorem splitCube_boundary {n : ℕ} (z : Box (Fin (n + 1))) :
    splitCube n z ∈ fullSide (Fin n) ↔ z ∈ Cube.boundary (Fin (n + 1)) := by
  change z 0 = 0 ∨ z 0 = 1 ∨ (∃ i : Fin n, z i.succ = 0 ∨ z i.succ = 1) ↔
    ∃ i : Fin (n + 1), z i = 0 ∨ z i = 1
  rw [Fin.exists_fin_succ, or_assoc]

private theorem closed_fullSide {N : Type} [Finite N] : IsClosed (fullSide N) :=
  (isClosed_singleton.preimage continuous_fst).union
    ((isClosed_singleton.preimage continuous_fst).union ((closed_boundary _).preimage continuous_snd))

private def optionSplit (N : Type) : Box (Option N) ≃ₜ I × Box N where
  toFun z := (z none, fun i => z (some i))
  invFun p := fun i => i.elim p.1 p.2
  left_inv z := by funext i; cases i <;> rfl
  right_inv p := by rfl
  continuous_toFun := (continuous_apply none).prodMk (continuous_pi fun i => continuous_apply (some i))
  continuous_invFun := continuous_pi fun i => by
    cases i
    · exact continuous_fst
    · exact (continuous_apply _).comp continuous_snd

private theorem optionSplit_boundary {N : Type} (z : Box (Option N)) :
    optionSplit N z ∈ fullSide N ↔ z ∈ Cube.boundary (Option N) := by
  change (z none = 0 ∨ z none = 1 ∨ ∃ i, z (some i) = 0 ∨ z (some i) = 1) ↔
    ∃ i, z i = 0 ∨ z i = 1
  constructor
  · rintro (h | h | ⟨i, hi⟩)
    · exact ⟨none, Or.inl h⟩
    · exact ⟨none, Or.inr h⟩
    · exact ⟨some i, hi⟩
  · rintro ⟨_ | i, hi⟩
    · exact hi.imp_right Or.inl
    · exact Or.inr (Or.inr ⟨i, hi⟩)

private theorem extend_cylinder_homotopy {N : Type} [Fintype N]
    (a : C(I × Box N, X)) (h : C(I × fullSide N, X))
    (ha : ∀ z : fullSide N, h (0, z) = a z) :
    ∃ H : C(I × (I × Box N), X), (∀ z, H (0, z) = a z) ∧
      ∀ t (z : fullSide N), H (t, z) = h (t, z) := by
  let e := optionSplit N
  let toSide : C(Cube.boundary (Option N), fullSide N) :=
    ⟨fun z => ⟨e z, (optionSplit_boundary z.1).2 z.2⟩,
      (e.continuous.comp continuous_subtype_val).subtype_mk _⟩
  let a' := a.comp ⟨e, e.continuous⟩
  let h' := h.comp ((ContinuousMap.id I).prodMap toSide)
  obtain ⟨H, h0, hb⟩ := extend_homotopy a' h' (fun z => ha (toSide z))
  refine ⟨H.comp ((ContinuousMap.id I).prodMap ⟨e.symm, e.symm.continuous⟩), ?_, ?_⟩
  · intro z
    change H (0, e.symm z) = a z
    simpa [a'] using h0 (e.symm z)
  · intro t z
    have hz : e.symm z ∈ Cube.boundary (Option N) :=
      (optionSplit_boundary (e.symm z)).1 (by simpa [e] using z.2)
    change H (t, e.symm z) = _
    rw [hb t ⟨_, hz⟩]
    change h (t, toSide ⟨e.symm z, hz⟩) = h (t, z)
    rw [show toSide ⟨e.symm z, hz⟩ = z from Subtype.ext (e.apply_symm_apply z)]

private noncomputable def segment (t a b : I) : I :=
  ⟨(1 - (t : ℝ)) * (a : ℝ) + (t : ℝ) * (b : ℝ), by
    have ht := unitInterval.nonneg t
    have ht' := sub_nonneg.mpr (unitInterval.le_one t)
    have ha := unitInterval.nonneg a
    have hb := unitInterval.nonneg b
    constructor
    · positivity
    · nlinarith [mul_nonneg ht' (sub_nonneg.mpr (unitInterval.le_one a)),
        mul_nonneg ht (sub_nonneg.mpr (unitInterval.le_one b))]⟩

private theorem continuous_segment {D : Type*} [TopologicalSpace D] {t a b : D → I}
    (ht : Continuous t) (ha : Continuous a) (hb : Continuous b) :
    Continuous (fun p => segment (t p) (a p) (b p)) := by
  apply Continuous.subtype_mk
  change Continuous (fun p => (1 - (t p : ℝ)) * (a p : ℝ) + (t p : ℝ) * (b p : ℝ))
  fun_prop

@[simp] private theorem segment_zero (a b : I) : segment 0 a b = a := by
  apply Subtype.ext
  change (1 - 0) * (a : ℝ) + 0 * (b : ℝ) = _
  ring

@[simp] private theorem segment_one (a b : I) : segment 1 a b = b := by
  apply Subtype.ext
  change (1 - 1) * (a : ℝ) + 1 * (b : ℝ) = _
  ring

private noncomputable def boxContract (N : Type) : C(I × Box N, Box N) :=
  ⟨fun p i => segment p.1 (p.2 i) 0, continuous_pi fun i =>
    continuous_segment continuous_fst ((continuous_apply i).comp continuous_snd) continuous_const⟩

@[simp] private theorem boxContract_zero {N : Type} (z : Box N) : boxContract N (0, z) = z := by
  funext i
  exact segment_zero _ _

@[simp] private theorem boxContract_one {N : Type} (z : Box N) :
    boxContract N (1, z) = fun _ => 0 := by
  funext i
  exact segment_one _ _

private theorem on_side {N : Type} {p : I × Box N} (hp : p ∈ cylinderSide N) :
    p ∈ fullSide N := hp.imp_right Or.inr

private theorem fullSide_cover {N : Type} {p : I × Box N} (hp : p ∈ fullSide N) :
    p ∈ cylinderSide N ∨ p.1 = 1 := by
  rcases hp with h | h | h
  · exact Or.inl (Or.inl h)
  · exact Or.inr h
  · exact Or.inl (Or.inr h)

private def sideToFull {N : Type} : C(cylinderSide N, fullSide N) :=
  ⟨fun p => ⟨p, on_side p.2⟩, continuous_subtype_val.subtype_mk _⟩

private def topToFull {N : Type} : C(Box N, fullSide N) :=
  ⟨fun z => ⟨(1, z), Or.inr (Or.inl rfl)⟩, (continuous_const.prodMk continuous_id).subtype_mk _⟩

private noncomputable def sideContract {N : Type} [Fintype N] : C(I × cylinderSide N, cylinderSide N) :=
  cylinderRetract.comp
    ⟨fun p => (segment p.1 p.2.1.1 0, boxContract N (p.1, p.2.1.2)),
      (continuous_segment continuous_fst (continuous_fst.comp (continuous_subtype_val.comp
        continuous_snd)) continuous_const).prodMk ((boxContract N).continuous.comp
          (continuous_fst.prodMk (continuous_snd.comp (continuous_subtype_val.comp continuous_snd))))⟩

private theorem sideContract_zero {N : Type} [Fintype N] (p : cylinderSide N) :
    sideContract (0, p) = p := by
  apply Subtype.ext
  change (cylinderRetract (segment 0 p.1.1 0, boxContract N (0, p.1.2)) : I × Box N) = p
  rw [segment_zero, boxContract_zero, show (p.1.1, p.1.2) = p.1 from rfl]
  exact cylinderRetract_fixed p.1 p.2

private theorem sideContract_one {N : Type} [Fintype N] (p : cylinderSide N) :
    sideContract (1, p) = ⟨(0, fun _ => 0), Or.inl rfl⟩ := by
  apply Subtype.ext
  change (cylinderRetract (segment 1 p.1.1 0, boxContract N (1, p.1.2)) : I × Box N) = _
  rw [segment_one, boxContract_one]
  exact cylinderRetract_fixed _ (Or.inl rfl)

private theorem glue_fullSide {N : Type} [Finite N] {D : Type*} [TopologicalSpace D]
    (a : C(D × cylinderSide N, X)) (b : C(D × Box N, X))
    (hab : ∀ t (z : Cube.boundary N), a (t, ⟨(1, z), Or.inr z.2⟩) = b (t, z)) :
    ∃ H : C(D × fullSide N, X),
      (∀ t p, H (t, sideToFull p) = a (t, p)) ∧
      ∀ t z, H (t, topToFull z) = b (t, z) := by
  let s : Set (D × fullSide N) := {p | p.2.1 ∈ cylinderSide N}
  let t : Set (D × fullSide N) := {p | p.2.1.1 = 1}
  have hs : IsClosed s := ((isClosed_singleton.preimage continuous_fst).union
    ((closed_boundary N).preimage continuous_snd)).preimage (continuous_subtype_val.comp continuous_snd)
  have ht : IsClosed t := isClosed_singleton.preimage
    (continuous_fst.comp (continuous_subtype_val.comp continuous_snd))
  have hcover : s ∪ t = univ := eq_univ_of_forall fun p => fullSide_cover p.2.2
  let a' : C(s, X) := a.comp ⟨fun p => (p.1.1, ⟨p.1.2, p.2⟩), by
    exact (continuous_fst.comp continuous_subtype_val).prodMk
      ((continuous_subtype_val.comp (continuous_snd.comp continuous_subtype_val)).subtype_mk _)⟩
  let b' : C(t, X) := b.comp ⟨fun p => (p.1.1, p.1.2.1.2), by
    exact (continuous_fst.comp continuous_subtype_val).prodMk
      (continuous_snd.comp (continuous_subtype_val.comp (continuous_snd.comp continuous_subtype_val)))⟩
  have hab' (p : D × fullSide N) (hp : p ∈ s) (hq : p ∈ t) : a' ⟨p, hp⟩ = b' ⟨p, hq⟩ := by
    have he : p.2.1.1 = 1 := hq
    have hz : p.2.1.2 ∈ Cube.boundary N := by
      rcases hp with h | h
      · exact (zero_ne_one (h.symm.trans he)).elim
      · exact h
    obtain ⟨q, ⟨r, z⟩, h⟩ := p
    dsimp at he
    subst r
    exact hab q ⟨z, hz⟩
  obtain ⟨H, Ha, Hb⟩ := paste_closed hs ht hcover a' b' hab'
  exact ⟨H, fun q p => Ha ⟨(q, sideToFull p), p.2⟩,
    fun q z => Hb ⟨(q, topToFull z), rfl⟩⟩

private theorem collapse_side {N : Type} [Fintype N] (a : C(fullSide N, X)) :
    ∃ H : C(I × fullSide N, X), (∀ p, H (0, p) = a p) ∧
      ∀ p, H (1, sideToFull p) = a (sideToFull ⟨(0, fun _ => 0), Or.inl rfl⟩) := by
  let aS := (a.comp sideToFull).comp sideContract
  let aT := a.comp topToFull
  let hT : C(I × Cube.boundary N, X) := aS.comp ⟨fun p => (p.1, ⟨(1, p.2), Or.inr p.2.2⟩),
    continuous_fst.prodMk ((continuous_const.prodMk (continuous_subtype_val.comp
      continuous_snd)).subtype_mk _)⟩
  obtain ⟨HT, hT0, hTside⟩ := extend_homotopy aT hT (fun z => by
    change a (sideToFull (sideContract (0, ⟨(1, z), Or.inr z.2⟩))) = a (topToFull z)
    rw [sideContract_zero]
    rfl)
  obtain ⟨H, hS, hT⟩ := glue_fullSide aS HT (fun t z => (hTside t z).symm)
  refine ⟨H, fun p => ?_, fun p => ?_⟩
  · rcases fullSide_cover p.2 with hp | hp
    · exact (hS 0 ⟨p, hp⟩).trans (by simp [aS, sideContract_zero, sideToFull])
    · obtain ⟨⟨t, z⟩, ht⟩ := p
      change t = 1 at hp
      subst t
      exact (hT 0 z).trans (hT0 z)
  · rw [hS]
    change a (sideToFull (sideContract (1, p))) = _
    rw [sideContract_one]

private def endMap {D : Type*} [TopologicalSpace D] (t : I) (h : C(I × D, X)) : C(D, X) :=
  h.comp ⟨fun z => (t, z), continuous_const.prodMk continuous_id⟩

private def reverseTime {D : Type*} [TopologicalSpace D] (h : C(I × D, X)) :
    C(I × D, X) :=
  h.comp ((⟨unitInterval.symm, unitInterval.continuous_symm⟩ : C(I, I)).prodMap (ContinuousMap.id D))

private theorem glue_cylinderSide {N : Type} [Finite N] {D : Type*} [TopologicalSpace D]
    (a : C(D × Box N, X)) (b : C(D × (I × Cube.boundary N), X))
    (hab : ∀ t (z : Cube.boundary N), a (t, z) = b (t, (0, z))) :
    ∃ H : C(D × cylinderSide N, X),
      (∀ t z, H (t, ⟨(0, z), Or.inl rfl⟩) = a (t, z)) ∧
      ∀ t r (z : Cube.boundary N), H (t, ⟨(r, z), Or.inr z.2⟩) = b (t, (r, z)) := by
  let s : Set (D × cylinderSide N) := {p | p.2.1.1 = 0}
  let t : Set (D × cylinderSide N) := {p | p.2.1.2 ∈ Cube.boundary N}
  have hs : IsClosed s := isClosed_singleton.preimage
    (continuous_fst.comp (continuous_subtype_val.comp continuous_snd))
  have ht : IsClosed t := (closed_boundary N).preimage
    (continuous_snd.comp (continuous_subtype_val.comp continuous_snd))
  let a' : C(s, X) := a.comp ⟨fun p => (p.1.1, p.1.2.1.2), by
    exact (continuous_fst.comp continuous_subtype_val).prodMk
      (continuous_snd.comp (continuous_subtype_val.comp (continuous_snd.comp continuous_subtype_val)))⟩
  let b' : C(t, X) := b.comp ⟨fun p => (p.1.1, p.1.2.1.1, ⟨p.1.2.1.2, p.2⟩), by
    let cp := continuous_subtype_val.comp (continuous_snd.comp
      (continuous_subtype_val : Continuous fun p : t => p.1))
    exact (continuous_fst.comp continuous_subtype_val).prodMk
      ((continuous_fst.comp cp).prodMk ((continuous_snd.comp cp).subtype_mk _))⟩
  have hab' (p : D × cylinderSide N) (hp : p ∈ s) (hq : p ∈ t) : a' ⟨p, hp⟩ = b' ⟨p, hq⟩ := by
    change a (p.1, p.2.1.2) = b (p.1, (p.2.1.1, ⟨p.2.1.2, hq⟩))
    rw [show p.2.1.1 = 0 from hp]
    exact hab p.1 ⟨p.2.1.2, hq⟩
  obtain ⟨H, Ha, Hb⟩ := paste_closed hs ht (eq_univ_of_forall fun p => p.2.2) a' b' hab'
  exact ⟨H, fun r z => Ha ⟨(r, ⟨(0, z), Or.inl rfl⟩), rfl⟩,
    fun q r z => Hb ⟨(q, ⟨(r, z), Or.inr z.2⟩), z.2⟩⟩

private theorem extend_square {N : Type} [Fintype N]
    (E : C(I × Box N, X))
    (bot top : C(I × Box N, X))
    (side : C(I × (I × Cube.boundary N), X))
    (hbot : ∀ s (z : Cube.boundary N), bot (s, z) = side (s, (0, z)))
    (htop : ∀ s (z : Cube.boundary N), top (s, z) = side (s, (1, z)))
    (hEbot : ∀ z, E (0, z) = bot (0, z))
    (hEtop : ∀ z, E (1, z) = top (0, z))
    (hEside : ∀ t (z : Cube.boundary N), E (t, z) = side (0, (t, z))) :
    ∃ H : C(I × Box N, X), (∀ z, H (0, z) = bot (1, z)) ∧
      (∀ z, H (1, z) = top (1, z)) ∧
      ∀ t (z : Cube.boundary N), H (t, z) = side (1, (t, z)) := by
  obtain ⟨a, abot, aside⟩ := glue_cylinderSide bot side hbot
  obtain ⟨B, hBs, hBt⟩ := glue_fullSide a top (fun s z => (aside s 1 z).trans (htop s z).symm)
  have ha (p : fullSide N) : B (0, p) = E p := by
    obtain ⟨⟨t, z⟩, ht | ht | hz⟩ := p
    · change t = 0 at ht
      subst t
      exact (hBs 0 ⟨(0, z), Or.inl rfl⟩).trans ((abot 0 z).trans (hEbot z).symm)
    · change t = 1 at ht
      subst t
      exact (hBt 0 z).trans (hEtop z).symm
    · exact (hBs 0 ⟨(t, z), Or.inr hz⟩).trans ((aside 0 t ⟨z, hz⟩).trans (hEside t ⟨z, hz⟩).symm)
  obtain ⟨K, _, hK⟩ := extend_cylinder_homotopy E B ha
  refine ⟨endMap 1 K, ?_, ?_, ?_⟩
  · intro z
    exact (hK 1 (sideToFull ⟨(0, z), Or.inl rfl⟩)).trans
      ((hBs 1 ⟨(0, z), Or.inl rfl⟩).trans (abot 1 z))
  · intro z
    exact (hK 1 (topToFull z)).trans (hBt 1 z)
  · intro t z
    exact (hK 1 (sideToFull ⟨(t, z), Or.inr z.2⟩)).trans
      ((hBs 1 ⟨(t, z), Or.inr z.2⟩).trans (aside 1 t z))

private def relHomotopy {D : Type*} [TopologicalSpace D] {S : Set D}
    {a b : C(D, X)} (H : C(I × D, X)) (h0 : ∀ z, H (0, z) = a z)
    (h1 : ∀ z, H (1, z) = b z) (hS : ∀ t (z : S), H (t, z) = a z) :
    a.HomotopyRel b S where
  toHomotopy := ⟨H, h0, h1⟩
  prop' := fun t z hz => hS t ⟨z, hz⟩

private def imageLoop {N : Type} (f : C(X, Y)) {x : X} (a : GenLoop N X x) :
    GenLoop N Y (f x) :=
  ⟨f.comp a.1, fun z hz => congrArg f (a.2 z hz)⟩

private theorem loops_inj {n : ℕ} {x : X} {f : C(X, Y)} (hf : WeakHomotopyEquivalence f)
    (hn : 0 < n) (a b : GenLoop (Fin n) X x)
    (H : (f.comp a.1).HomotopicRel (f.comp b.1) (Cube.boundary (Fin n))) :
    a.1.HomotopicRel b.1 (Cube.boundary (Fin n)) := by
  have h : (Quotient.mk _ (imageLoop f a) : π_ n Y (f x)) = Quotient.mk _ (imageLoop f b) :=
    Quotient.sound H
  have h' : (Quotient.mk _ a : π_ n X x) = Quotient.mk _ b :=
    (hf.2 x n hn).1 h
  exact Quotient.exact h'

private theorem loops_surj {n : ℕ} {x : X} {f : C(X, Y)} (hf : WeakHomotopyEquivalence f)
    (hn : 0 < n) (b : GenLoop (Fin n) Y (f x)) :
    ∃ a : GenLoop (Fin n) X x,
      (f.comp a.1).HomotopicRel b.1 (Cube.boundary (Fin n)) := by
  obtain ⟨a, ha⟩ := (hf.2 x n hn).2 (Quotient.mk _ b)
  induction a using Quotient.inductionOn with
  | _ a =>
    exact ⟨a, Quotient.exact (show (Quotient.mk _ (imageLoop f a) : π_ n Y (f x)) = _ from ha)⟩

private theorem pc_inj {x y : X} {f : C(X, Y)} (hf : WeakHomotopyEquivalence f)
    (p : Path (f x) (f y)) : Nonempty (Path x y) := by
  have h : ZerothHomotopy.mk x = ZerothHomotopy.mk y :=
    hf.1.1 (ZerothHomotopy.sound p)
  exact Quotient.exact h

private theorem pc_surj {f : C(X, Y)} (hf : WeakHomotopyEquivalence f) (y : Y) :
    ∃ x : X, Nonempty (Path (f x) y) := by
  obtain ⟨a, ha⟩ := hf.1.2 (ZerothHomotopy.mk y)
  induction a using Quotient.inductionOn with
  | _ x => exact ⟨x, Quotient.exact (show ZerothHomotopy.mk (f x) = _ from ha)⟩

private theorem boundary_fill {n : ℕ} {f : C(X, Y)} (hf : WeakHomotopyEquivalence f)
    (g : C(I × Box (Fin n), Y)) (a : C(fullSide (Fin n), X)) (ha : ∀ z : fullSide (Fin n), f (a z) = g z) :
    ∃ b : C(I × Box (Fin n), X), ∀ z : fullSide (Fin n), b z = a z := by
  obtain ⟨A, A0, A1⟩ := collapse_side a
  obtain ⟨G, _, Gside⟩ := extend_cylinder_homotopy g (f.comp A)
    (fun z => by change f (A (0, z)) = g z; rw [A0]; exact ha z)
  let x : X := a (sideToFull ⟨(0, fun _ => 0), Or.inl rfl⟩)
  let btop : C(Box (Fin n), X) := (endMap 1 A).comp topToFull
  have btop_const (z : Cube.boundary (Fin n)) : btop z = x :=
    A1 ⟨(1, z), Or.inr z.2⟩
  let G1 := endMap 1 G
  have Gbot (z : Box (Fin n)) : G1 (0, z) = f x :=
    (Gside 1 (sideToFull ⟨(0, z), Or.inl rfl⟩)).trans (congrArg f (A1 _))
  have Gtop (z : Box (Fin n)) : G1 (1, z) = f (btop z) :=
    Gside 1 (topToFull z)
  have Gbd (t : I) (z : Cube.boundary (Fin n)) : G1 (t, z) = f x :=
    (Gside 1 (sideToFull ⟨(t, z), Or.inr z.2⟩)).trans (congrArg f (A1 _))
  have lift1 : ∃ B : C(I × Box (Fin n), X),
      (∀ z, B (0, z) = x) ∧ (∀ z, B (1, z) = btop z) ∧
      ∀ t (z : Cube.boundary (Fin n)), B (t, z) = x := by
    by_cases hn : 0 < n
    · let q : GenLoop (Fin n) X x := ⟨ContinuousMap.const _ x, fun _ _ => rfl⟩
      let r : GenLoop (Fin n) X x := ⟨btop, fun z hz => btop_const ⟨z, hz⟩⟩
      obtain ⟨B⟩ := loops_inj hf hn q r ⟨relHomotopy G1 Gbot Gtop Gbd⟩
      exact ⟨B.toContinuousMap, B.map_zero_left, B.map_one_left, fun t z => B.eq_fst t z.2⟩
    · have he : n = 0 := by omega
      subst n
      let z0 : Box (Fin 0) := fun _ => 0
      let P : Path (f x) (f (btop z0)) :=
        ⟨G1.comp ⟨fun t => (t, z0), continuous_id.prodMk continuous_const⟩, Gbot z0, Gtop z0⟩
      obtain ⟨p⟩ := pc_inj hf P
      refine ⟨p.toContinuousMap.comp ⟨Prod.fst, continuous_fst⟩, fun _ => p.source, fun z => ?_, ?_⟩
      · change p 1 = btop z
        rw [Subsingleton.elim z z0]
        exact p.target
      · intro t z
        obtain ⟨i, _⟩ := z.2
        exact Fin.elim0 i
  obtain ⟨B, Bbot, Btop, Bside⟩ := lift1
  have hB (z : fullSide (Fin n)) : reverseTime A (0, z) = B z := by
    change A (unitInterval.symm 0, z) = _
    rw [unitInterval.symm_zero]
    obtain ⟨⟨t, p⟩, ht | ht | hp⟩ := z
    · change t = 0 at ht
      subst t
      exact (A1 ⟨(0, p), Or.inl rfl⟩).trans (Bbot p).symm
    · change t = 1 at ht
      subst t
      exact (Btop p).symm
    · exact (A1 ⟨(t, p), Or.inr hp⟩).trans (Bside t ⟨p, hp⟩).symm
  obtain ⟨K, _, hK⟩ := extend_cylinder_homotopy B (reverseTime A) hB
  refine ⟨endMap 1 K, fun z => (hK 1 z).trans ?_⟩
  change A (unitInterval.symm 1, z) = a z
  simpa only [unitInterval.symm_one] using A0 z

private theorem strict_cube_lift {n : ℕ} {f : C(X, Y)} (hf : WeakHomotopyEquivalence f)
    (g : C(Box (Fin n), Y)) (a : C(Cube.boundary (Fin n), X))
    (ha : ∀ z : Cube.boundary (Fin n), f (a z) = g z) :
    ∃ b : C(Box (Fin n), X), (∀ z : Cube.boundary (Fin n), b z = a z) ∧
      (f.comp b).HomotopicRel g (Cube.boundary (Fin n)) := by
  cases n with
  | zero =>
    let z0 : Box (Fin 0) := fun _ => 0
    obtain ⟨x, ⟨p⟩⟩ := pc_surj hf (g z0)
    let b := ContinuousMap.const (Box (Fin 0)) x
    refine ⟨b, ?_, ⟨relHomotopy (p.toContinuousMap.comp ⟨Prod.fst, continuous_fst⟩) ?_ ?_ ?_⟩⟩
    · rintro ⟨_, i, _⟩
      exact Fin.elim0 i
    · intro z
      exact p.source
    · intro z
      change p 1 = g z
      rw [Subsingleton.elim z z0]
      exact p.target
    · rintro t ⟨_, i, _⟩
      exact Fin.elim0 i
  | succ n =>
    let e := splitCube n
    let toBd : C(fullSide (Fin n), Cube.boundary (Fin (n + 1))) :=
      ⟨fun p => ⟨e.symm p, (splitCube_boundary (n := n) (e.symm p.1)).1
        (by simpa [e] using p.2)⟩, (e.symm.continuous.comp continuous_subtype_val).subtype_mk _⟩
    obtain ⟨b', hB⟩ := boundary_fill hf (g.comp ⟨e.symm, e.symm.continuous⟩) (a.comp toBd)
      (fun p => ha (toBd p))
    let b0 := b'.comp ⟨e, e.continuous⟩
    have hb0 (z : Cube.boundary (Fin (n + 1))) : b0 z = a z := by
      have h := hB ⟨e z, (splitCube_boundary (n := n) z.1).2 z.2⟩
      change b0 z = a (toBd ⟨e z, _⟩) at h
      have hz : toBd ⟨e z, (splitCube_boundary (n := n) z.1).2 z.2⟩ = z :=
        Subtype.ext (e.symm_apply_apply z)
      rwa [hz] at h
    let B0 := b0.comp (boxContract (Fin (n + 1)))
    let embed : C(I × Cube.boundary (Fin (n + 1)), I × Box (Fin (n + 1))) :=
      (ContinuousMap.id I).prodMap ⟨Subtype.val, continuous_subtype_val⟩
    obtain ⟨G, G0, Gbd⟩ := extend_homotopy g ((f.comp B0).comp embed) (fun z => by
      change f (b0 (boxContract _ (0, z))) = g z
      rw [boxContract_zero, hb0 z]
      exact ha z)
    let x := b0 (fun _ => 0)
    let g1 : GenLoop (Fin (n + 1)) Y (f x) := ⟨endMap 1 G, fun z hz => by
      have h := Gbd 1 ⟨z, hz⟩
      change G (1, z) = f (b0 (boxContract _ (1, z))) at h
      change G (1, z) = _
      simpa [x] using h⟩
    obtain ⟨b1, ⟨K⟩⟩ := loops_surj hf (Nat.succ_pos n) g1
    obtain ⟨B, Bstart, Bbd⟩ := extend_homotopy b1.1 ((reverseTime B0).comp embed) (fun z => by
      change b0 (boxContract _ (unitInterval.symm 0, z)) = b1.1 z
      rw [unitInterval.symm_zero, boxContract_one]
      exact (b1.2 z z.2).symm)
    let b := endMap 1 B
    have bbd (z : Cube.boundary (Fin (n + 1))) : b z = a z := by
      have h := Bbd 1 z
      change b z = b0 (boxContract _ (unitInterval.symm 1, z)) at h
      rw [unitInterval.symm_one, boxContract_zero] at h
      exact h.trans (hb0 z)
    let L := ((f.comp (reverseTime B0)).comp embed)
    let side : C(I × (I × Cube.boundary (Fin (n + 1))), Y) :=
      L.comp ⟨fun p => (p.1, p.2.2), continuous_fst.prodMk (continuous_snd.comp continuous_snd)⟩
    obtain ⟨H, H0, H1, Hbd⟩ := extend_square K.toContinuousMap (f.comp B) (reverseTime G) side
      (fun s z => congrArg f (Bbd s z)) (fun s z => Gbd (unitInterval.symm s) z)
      (fun z => (K.map_zero_left z).trans (congrArg f (Bstart z).symm))
      (fun z => by
        change K (1, z) = G (unitInterval.symm 0, z)
        rw [unitInterval.symm_zero]
        exact K.map_one_left z)
      (fun t z => by
        change K (t, z) = f (b0 (boxContract _ (unitInterval.symm 0, z)))
        rw [unitInterval.symm_zero, boxContract_one, K.eq_fst t z.2]
        exact congrArg f (b1.2 z z.2))
    refine ⟨b, bbd, ⟨relHomotopy H H0 (fun z => (H1 z).trans ?_) (fun t z => ?_)⟩⟩
    · change G (unitInterval.symm 1, z) = g z
      rw [unitInterval.symm_one]
      exact G0 z
    · rw [Hbd]
      exact congrArg f (Bbd 1 z).symm

private def CubeLift {N : Type} (f : C(X, Y)) : Prop :=
  ∀ (g : C(Box N, Y)) (a : C(Cube.boundary N, X)) (h : C(I × Cube.boundary N, Y)),
    (∀ z : Cube.boundary N, h (0, z) = f (a z)) →
    (∀ z : Cube.boundary N, h (1, z) = g z) →
    ∃ b : C(Box N, X), ∃ H : C(I × Box N, Y),
      (∀ z : Cube.boundary N, b z = a z) ∧
      (∀ z, H (0, z) = f (b z)) ∧ (∀ z, H (1, z) = g z) ∧
      ∀ t (z : Cube.boundary N), H (t, z) = h (t, z)

private theorem relative_cube_lift_fin {n : ℕ} {f : C(X, Y)} (hf : WeakHomotopyEquivalence f) :
    CubeLift (N := Fin n) f := by
  intro g a h h0 h1
  obtain ⟨G, G0, Gbd⟩ := extend_homotopy g (reverseTime h) (fun z => by
    change h (unitInterval.symm 0, z) = g z
    rw [unitInterval.symm_zero]
    exact h1 z)
  let g0 := endMap 1 G
  have hg0 (z : Cube.boundary (Fin n)) : f (a z) = g0 z := by
    have hz := Gbd 1 z
    change g0 z = h (unitInterval.symm 1, z) at hz
    rw [unitInterval.symm_one, h0] at hz
    exact hz.symm
  obtain ⟨b, bbd, ⟨K⟩⟩ := strict_cube_lift hf g0 a hg0
  let bot : C(I × Box (Fin n), Y) := (f.comp b).comp ⟨Prod.snd, continuous_snd⟩
  let side : C(I × (I × Cube.boundary (Fin n)), Y) := h.comp
    ⟨fun p => (segment p.1 0 p.2.1, p.2.2),
      (continuous_segment continuous_fst continuous_const (continuous_fst.comp continuous_snd)).prodMk
        (continuous_snd.comp continuous_snd)⟩
  have zeroSeg (s : I) : segment s 0 0 = 0 := by
    apply Subtype.ext
    change (1 - (s : ℝ)) * 0 + (s : ℝ) * 0 = 0
    ring
  have oneSeg (s : I) : segment s 0 1 = s := by
    apply Subtype.ext
    change (1 - (s : ℝ)) * 0 + (s : ℝ) * 1 = (s : ℝ)
    ring
  obtain ⟨H, H0, H1, Hbd⟩ := extend_square K.toContinuousMap bot (reverseTime G) side
    (fun s z => by
      change f (b z) = h (segment s 0 0, z)
      rw [bbd, zeroSeg, h0])
    (fun s z => by
      change G (unitInterval.symm s, z) = h (segment s 0 1, z)
      rw [oneSeg, Gbd (unitInterval.symm s) z]
      change h (unitInterval.symm (unitInterval.symm s), z) = _
      rw [unitInterval.symm_symm])
    (fun z => K.map_zero_left z)
      (fun z => by
        change K (1, z) = G (unitInterval.symm 0, z)
        rw [unitInterval.symm_zero]
        exact K.map_one_left z)
    (fun t z => by
      change K (t, z) = h (segment 0 0 t, z)
      rw [segment_zero, h0, K.eq_fst t z.2]
      exact congrArg f (bbd z))
  refine ⟨b, H, bbd, H0, fun z => (H1 z).trans ?_,
    fun t z => (Hbd t z).trans (congrArg (fun r => h (r, z)) (segment_one 0 t))⟩
  change G (unitInterval.symm 1, z) = g z
  rw [unitInterval.symm_one]
  exact G0 z

private def StrictLift {N : Type} (f : C(X, Y)) : Prop :=
  ∀ (g : C(Box N, Y)) (a : C(Cube.boundary N, X)),
    (∀ z : Cube.boundary N, f (a z) = g z) →
    ∃ b : C(Box N, X), (∀ z : Cube.boundary N, b z = a z) ∧
      (f.comp b).HomotopicRel g (Cube.boundary N)

private theorem reflect_homotopy {n : ℕ} {f : C(X, Y)} (hl : StrictLift (N := Fin (n + 1)) f)
    {a b : C(Box (Fin n), X)} (hab : ∀ z : Cube.boundary (Fin n), a z = b z)
    (G : (f.comp a).HomotopyRel (f.comp b) (Cube.boundary (Fin n))) :
    a.HomotopicRel b (Cube.boundary (Fin n)) := by
  let bot : C(PUnit.{1} × Box (Fin n), X) := a.comp ⟨Prod.snd, continuous_snd⟩
  let top : C(PUnit.{1} × Box (Fin n), X) := b.comp ⟨Prod.snd, continuous_snd⟩
  let side : C(PUnit.{1} × (I × Cube.boundary (Fin n)), X) :=
    a.comp ⟨fun p => p.2.2, continuous_subtype_val.comp (continuous_snd.comp continuous_snd)⟩
  obtain ⟨s, hs0, hsbd⟩ := glue_cylinderSide bot side (fun _ _ => rfl)
  obtain ⟨c, cs, ct⟩ := glue_fullSide s top (fun t z => (hsbd t 1 z).trans (hab z))
  let d := c.comp ⟨fun p => (PUnit.unit, p), continuous_const.prodMk continuous_id⟩
  have hd (z : fullSide (Fin n)) : f (d z) = G z := by
    obtain ⟨⟨t, p⟩, ht | ht | hp⟩ := z
    · change t = 0 at ht
      subst t
      exact (congrArg f ((cs PUnit.unit ⟨(0, p), Or.inl rfl⟩).trans (hs0 _ p))).trans
        (G.map_zero_left p).symm
    · change t = 1 at ht
      subst t
      exact (congrArg f (ct PUnit.unit p)).trans (G.map_one_left p).symm
    · exact (congrArg f ((cs PUnit.unit ⟨(t, p), Or.inr hp⟩).trans (hsbd _ t ⟨p, hp⟩))).trans
        (G.eq_fst t hp).symm
  let e := splitCube n
  let reindex : C(Cube.boundary (Fin (n + 1)), fullSide (Fin n)) :=
    ⟨fun z => ⟨e z, (splitCube_boundary (n := n) z.1).2 z.2⟩,
      (e.continuous.comp continuous_subtype_val).subtype_mk _⟩
  obtain ⟨B, hB, _⟩ := hl (G.toContinuousMap.comp ⟨e, e.continuous⟩) (d.comp reindex)
    (fun z => hd (reindex z))
  let H := B.comp ⟨e.symm, e.symm.continuous⟩
  have Hbd (p : fullSide (Fin n)) : H p = d p := by
    have hp : e.symm p ∈ Cube.boundary (Fin (n + 1)) :=
      (splitCube_boundary (n := n) (e.symm p.1)).1 (by simpa [e] using p.2)
    have h := hB ⟨e.symm p, hp⟩
    change H p = d (reindex ⟨e.symm p, hp⟩) at h
    rwa [show reindex ⟨e.symm p, hp⟩ = p from Subtype.ext (e.apply_symm_apply p)] at h
  exact ⟨relHomotopy H
    (fun z => (Hbd (sideToFull ⟨(0, z), Or.inl rfl⟩)).trans ((cs _ _).trans (hs0 _ z)))
    (fun z => (Hbd (topToFull z)).trans (ct _ z))
    (fun t z => (Hbd (sideToFull ⟨(t, z), Or.inr z.2⟩)).trans ((cs _ _).trans (hsbd _ t z)))⟩

private theorem weak_of_strict_lift {f : C(X, Y)} (hl : ∀ n : ℕ, StrictLift (N := Fin n) f) :
    WeakHomotopyEquivalence f := by
  let z0 : Box (Fin 0) := fun i => Fin.elim0 i
  have emptyBd (z : Cube.boundary (Fin 0)) : False := by
    obtain ⟨i, _⟩ := z.2
    exact Fin.elim0 i
  constructor
  · constructor
    · intro x y
      induction x using Quotient.inductionOn with
      | _ x =>
        induction y using Quotient.inductionOn with
        | _ y =>
          intro h
          have h' : ZerothHomotopy.mk (f x) = ZerothHomotopy.mk (f y) := h
          obtain ⟨p⟩ := Quotient.exact h'
          let a := ContinuousMap.const (Box (Fin 0)) x
          let b := ContinuousMap.const (Box (Fin 0)) y
          let G : C(I × Box (Fin 0), Y) := p.toContinuousMap.comp ⟨Prod.fst, continuous_fst⟩
          obtain ⟨H⟩ := reflect_homotopy (hl 1) (a := a) (b := b)
            (fun z => (emptyBd z).elim)
            (relHomotopy G (fun _ => p.source) (fun _ => p.target) (fun _ z => (emptyBd z).elim))
          exact ZerothHomotopy.sound
            ⟨H.toContinuousMap.comp ⟨fun t => (t, z0), continuous_id.prodMk continuous_const⟩,
              H.map_zero_left z0, H.map_one_left z0⟩
    · intro y
      induction y using Quotient.inductionOn with
      | _ y =>
        let a : C(Cube.boundary (Fin 0), X) := ⟨fun z => (emptyBd z).elim,
          continuous_of_discreteTopology⟩
        obtain ⟨b, _, ⟨H⟩⟩ := hl 0 (ContinuousMap.const _ y) a (fun z => (emptyBd z).elim)
        exact ⟨ZerothHomotopy.mk (b z0), ZerothHomotopy.sound
          ⟨H.toContinuousMap.comp ⟨fun t => (t, z0), continuous_id.prodMk continuous_const⟩,
            H.map_zero_left z0, H.map_one_left z0⟩⟩
  · intro x n _
    constructor
    · intro p q
      induction p using Quotient.inductionOn with
      | _ p =>
        induction q using Quotient.inductionOn with
        | _ q =>
          intro h
          have h' : (Quotient.mk _ (imageLoop f p) : π_ n Y (f x)) = Quotient.mk _ (imageLoop f q) := h
          obtain ⟨H⟩ := Quotient.exact h'
          exact Quotient.sound (reflect_homotopy (hl (n + 1))
            (fun z => (p.2 z z.2).trans (q.2 z z.2).symm) H)
    · intro p
      induction p using Quotient.inductionOn with
      | _ p =>
        obtain ⟨b, hb, H⟩ := hl n p.1 (ContinuousMap.const _ x) (fun z => (p.2 z z.2).symm)
        let q : GenLoop (Fin n) X x := ⟨b, fun z hz => hb ⟨z, hz⟩⟩
        exact ⟨Quotient.mk _ q, Quotient.sound H⟩


private abbrev Sus (X : Type*) := UnreducedSuspension X

private def pole {X : Type*} (b : Bool) : Sus X := Quot.mk _ (Sum.inr b)

private def meridian {X : Type*} [TopologicalSpace X] : C(X × I, Sus X) :=
  ⟨fun p => Quot.mk _ (Sum.inl p), continuous_quot_mk.comp continuous_inl⟩

@[simp] private theorem meridian_zero (x : X) : meridian (x, 0) = pole false :=
  Quot.sound (SuspensionRel.lower x)

@[simp] private theorem meridian_one (x : X) : meridian (x, 1) = pole true :=
  Quot.sound (SuspensionRel.upper x)

private def poleHeight (b : Bool) : I := if b then 1 else 0

private theorem continuous_bool {D : Type*} [TopologicalSpace D] (g : Bool → D) : Continuous g :=
  continuous_of_discreteTopology

private def height : C(Sus X, I) where
  toFun := Quot.lift (Sum.elim Prod.snd poleHeight) (by
    intro a b h
    cases h <;> rfl)
  continuous_toFun := continuous_quot_lift _ (continuous_snd.sumElim (continuous_bool _))

@[simp] private theorem height_pole (b : Bool) : height (pole b : Sus X) = poleHeight b := rfl

@[simp] private theorem height_meridian (x : X) (t : I) : height (meridian (x, t)) = t := rfl

@[simp] private theorem suspensionMap_pole (f : C(X, Y)) (b : Bool) :
    suspensionMap f (pole b) = pole b := rfl

@[simp] private theorem suspensionMap_meridian (f : C(X, Y)) (x : X) (t : I) :
    suspensionMap f (meridian (x, t)) = meridian (f x, t) := rfl

@[simp] private theorem height_suspensionMap (f : C(X, Y)) (z : Sus X) :
    height (suspensionMap f z) = height z := by
  induction z using Quot.inductionOn with
  | _ a => cases a <;> rfl

private def middle (X : Type*) [TopologicalSpace X] : Set (Sus X) :=
  height ⁻¹' Ioo 0 1

private theorem open_middle : IsOpen (middle X) :=
  isOpen_Ioo.preimage height.continuous

private noncomputable def coordinateOption : Sus X → Option X := by
  classical
  refine Quot.lift (Sum.elim (fun p => if 0 < p.2 ∧ p.2 < 1 then some p.1 else none)
    (fun _ => none)) ?_
  intro a b h
  cases h <;> simp

private theorem coordinate_exists (p : middle X) : ∃ x, coordinateOption p.1 = some x := by
  obtain ⟨p, hp⟩ := p
  induction p using Quot.inductionOn with
  | _ s =>
    cases s with
    | inl z =>
      refine ⟨z.1, ?_⟩
      have hz : 0 < z.2 ∧ z.2 < 1 := hp
      simp [coordinateOption, hz]
    | inr b =>
      change 0 < poleHeight b ∧ poleHeight b < 1 at hp
      cases b <;> simp [poleHeight] at hp

private noncomputable def coordinate (p : middle X) : X := (coordinate_exists p).choose

private theorem coordinate_meridian (x : X) (t : I) (h : meridian (x, t) ∈ middle X) :
    coordinate ⟨meridian (x, t), h⟩ = x := by
  have ht : 0 < t ∧ t < 1 := h
  have hc := (coordinate_exists ⟨meridian (x, t), h⟩).choose_spec
  change coordinateOption (Quot.mk _ (Sum.inl (x, t))) = some (coordinate ⟨_, h⟩) at hc
  simpa [coordinateOption, ht] using hc.symm

private theorem coordinate_rep (p : middle X) : meridian (coordinate p, height p.1) = p.1 := by
  obtain ⟨p, hp⟩ := p
  induction p using Quot.inductionOn with
  | _ p =>
    cases p with
    | inl z =>
      have h := coordinate_meridian z.1 z.2 hp
      change meridian (coordinate ⟨meridian z, hp⟩, z.2) = meridian z
      rw [h]
    | inr b =>
      change 0 < poleHeight b ∧ poleHeight b < 1 at hp
      cases b <;> simp [poleHeight] at hp

private theorem continuous_coordinate : Continuous (@coordinate X _) := by
  let q : (X × I) ⊕ Bool → Sus X := Quot.mk _
  have hq : IsQuotientMap q := isQuotientMap_quot_mk
  apply (hq.restrictPreimage_isOpen open_middle).continuous_iff.mpr
  cases isEmpty_or_nonempty X with
  | inl he =>
    letI : IsEmpty (q ⁻¹' middle X) := ⟨fun p => he.false (coordinate ⟨q p, p.2⟩)⟩
    exact continuous_of_discreteTopology
  | inr he =>
    obtain ⟨x0⟩ := he
    let g : (X × I) ⊕ Bool → X := Sum.elim Prod.fst (fun _ => x0)
    have hg : Continuous g := continuous_fst.sumElim continuous_const
    apply (hg.comp continuous_subtype_val).congr
    rintro ⟨p, hp⟩
    cases p with
    | inl w => exact (coordinate_meridian w.1 w.2 hp).symm
    | inr b =>
      change 0 < poleHeight b ∧ poleHeight b < 1 at hp
      cases b <;> simp [poleHeight] at hp

private theorem coordinate_natural (f : C(X, Y)) (p : middle X)
    (hp : suspensionMap f p ∈ middle Y) :
    coordinate ⟨suspensionMap f p, hp⟩ = f (coordinate p) := by
  have h := congrArg (suspensionMap f) (coordinate_rep p)
  rw [suspensionMap_meridian] at h
  have hc := coordinate_meridian (f (coordinate p)) (height p.1) (h ▸ hp)
  -- The interior coordinate is uniquely determined by the suspension point.
  exact (congrArg coordinate (Subtype.ext h.symm)).trans hc

private noncomputable def cut (t : I) : I :=
  ⟨max 0 (min 1 (2 * (t : ℝ) - 1 / 2)), by constructor <;> simp⟩

private theorem continuous_cut : Continuous cut := by
  apply Continuous.subtype_mk
  change Continuous (fun t : I => max (0 : ℝ) (min 1 (2 * (t : ℝ) - 1 / 2)))
  fun_prop

private theorem cut_low {t : I} (ht : (t : ℝ) ≤ 1 / 4) : cut t = 0 := by
  apply Subtype.ext
  change max 0 (min 1 (2 * (t : ℝ) - 1 / 2)) = 0
  exact max_eq_left ((min_le_right ..).trans (by linarith))

private theorem cut_high {t : I} (ht : 3 / 4 ≤ (t : ℝ)) : cut t = 1 := by
  apply Subtype.ext
  change max 0 (min 1 (2 * (t : ℝ) - 1 / 2)) = 1
  rw [min_eq_left (by linarith), max_eq_right (by norm_num)]

private noncomputable def deform (s : I) : Sus X → Sus X :=
  Quot.lift (Sum.elim (fun p => meridian (p.1, segment s p.2 (cut p.2))) pole) (by
    intro a b h
    cases h with
    | lower x =>
      change meridian (x, segment s 0 (cut 0)) = pole false
      rw [cut_low (by norm_num : (0 : ℝ) ≤ 1 / 4), show segment s 0 0 = 0 by
        apply Subtype.ext; change (1 - (s : ℝ)) * 0 + (s : ℝ) * 0 = 0; ring]
      exact meridian_zero x
    | upper x =>
      change meridian (x, segment s 1 (cut 1)) = pole true
      rw [cut_high (by norm_num : (3 : ℝ) / 4 ≤ 1), show segment s 1 1 = 1 by
        apply Subtype.ext; change (1 - (s : ℝ)) * 1 + (s : ℝ) * 1 = 1; ring]
      exact meridian_one x)

private theorem continuous_deform : Continuous (fun p : I × Sus X => deform p.1 p.2) := by
  apply (isQuotientMap_quot_mk (r := SuspensionRel X)).continuous_lift_prod_right
  let aux : ((X × I) ⊕ Bool) × I → Sus X := fun p =>
    match p.1 with
    | Sum.inl z => meridian (z.1, segment p.2 z.2 (cut z.2))
    | Sum.inr b => pole b
  have ha : Continuous aux := by
    let F : ((X × I) × I) ⊕ (Bool × I) → Sus X :=
      Sum.elim (fun p => meridian (p.1.1, segment p.2 p.1.2 (cut p.1.2))) (pole ∘ Prod.fst)
    have hF : Continuous F := by
      apply Continuous.sumElim
      · exact meridian.continuous.comp ((continuous_fst.comp continuous_fst).prodMk
          (continuous_segment continuous_snd (continuous_snd.comp continuous_fst)
            (continuous_cut.comp (continuous_snd.comp continuous_fst))))
      · exact (continuous_bool pole).comp continuous_fst
    apply (hF.comp Homeomorph.sumProdDistrib.continuous).congr
    rintro ⟨p, t⟩
    cases p <;> rfl
  apply (ha.comp continuous_swap).congr
  rintro ⟨s, p⟩
  cases p <;> rfl

@[simp] private theorem deform_zero (p : Sus X) : deform 0 p = p := by
  induction p using Quot.inductionOn with
  | _ a =>
    cases a with
    | inr b => rfl
    | inl z =>
      change meridian (z.1, segment 0 z.2 (cut z.2)) = meridian z
      rw [segment_zero]

private theorem deform_low (p : Sus X) (hp : (height p : ℝ) ≤ 1 / 4) :
    deform 1 p = pole false := by
  induction p using Quot.inductionOn with
  | _ a =>
    cases a with
    | inl z =>
      change meridian (z.1, segment 1 z.2 (cut z.2)) = pole false
      rw [segment_one, cut_low (show (z.2 : ℝ) ≤ 1 / 4 from hp), meridian_zero]
    | inr b =>
      change (poleHeight b : ℝ) ≤ 1 / 4 at hp
      cases b
      · rfl
      · norm_num [poleHeight] at hp

private theorem deform_high (p : Sus X) (hp : 3 / 4 ≤ (height p : ℝ)) :
    deform 1 p = pole true := by
  induction p using Quot.inductionOn with
  | _ a =>
    cases a with
    | inl z =>
      change meridian (z.1, segment 1 z.2 (cut z.2)) = pole true
      rw [segment_one, cut_high (show 3 / 4 ≤ (z.2 : ℝ) from hp), meridian_one]
    | inr b =>
      change 3 / 4 ≤ (poleHeight b : ℝ) at hp
      cases b
      · norm_num [poleHeight] at hp
      · rfl

private theorem deform_middle (p : middle X) :
    deform 1 p.1 = meridian (coordinate p, cut (height p.1)) := by
  conv_lhs => rw [← coordinate_rep p]
  change meridian (coordinate p, segment 1 (height p.1) (cut (height p.1))) = _
  rw [segment_one]

private theorem deform_natural (f : C(X, Y)) (s : I) (p : Sus X) :
    suspensionMap f (deform s p) = deform s (suspensionMap f p) := by
  induction p using Quot.inductionOn with
  | _ a => cases a <;> rfl

private def slab {D : Type*} [TopologicalSpace D] (r : C(D, I)) : Set D :=
  {p | 1 / 4 ≤ (r p : ℝ) ∧ (r p : ℝ) ≤ 3 / 4}

private theorem suspension_paste {D : Type} [TopologicalSpace D]
    (r : C(D, I)) {T : Set D} (hT : IsClosed T) (hK : slab r ⊆ T) (a : C(T, X)) :
    ∃ b : C(D, Sus X),
      (∀ z : T, b z = meridian (a z, cut (r z))) ∧
      (∀ z, (r z : ℝ) ≤ 1 / 4 → b z = pole false) ∧
      (∀ z, 3 / 4 ≤ (r z : ℝ) → b z = pole true) := by
  classical
  let lo : Set D := {p | (r p : ℝ) ≤ 1 / 4}
  let hi : Set D := {p | 3 / 4 ≤ (r p : ℝ)}
  have hr := continuous_subtype_val.comp r.continuous
  have hlo : IsClosed lo := isClosed_le hr continuous_const
  have hhi : IsClosed hi := isClosed_le continuous_const hr
  let ends : Set D := lo ∪ hi
  let c : C(ends, Sus X) := ⟨fun p => if (p : D) ∈ lo then pole false else pole true, by
    have hL : IsClosed (Subtype.val ⁻¹' lo : Set ends) := hlo.preimage continuous_subtype_val
    have hR : IsClosed (Subtype.val ⁻¹' hi : Set ends) := hhi.preimage continuous_subtype_val
    apply continuousOn_univ.mp
    rw [← (eq_univ_of_forall (fun p : ends => p.2) :
      (Subtype.val ⁻¹' lo : Set ends) ∪ (Subtype.val ⁻¹' hi : Set ends) = univ)]
    apply ContinuousOn.union_of_isClosed _ _ hL hR
    · exact continuousOn_const.congr (fun p hp => if_pos hp)
    · apply continuousOn_const.congr
      intro p hp
      apply if_neg
      intro h
      change (r p : ℝ) ≤ 1 / 4 at h
      change 3 / 4 ≤ (r p : ℝ) at hp
      linarith⟩
  let b : C(T, Sus X) := meridian.comp
    (a.prodMk ((⟨cut, continuous_cut⟩ : C(I, I)).comp (r.comp ⟨Subtype.val, continuous_subtype_val⟩)))
  have hcover : T ∪ ends = univ := by
    apply eq_univ_of_forall
    intro z
    by_cases h : z ∈ T
    · exact Or.inl h
    · right
      change (r z : ℝ) ≤ 1 / 4 ∨ 3 / 4 ≤ (r z : ℝ)
      have hn : z ∉ slab r := fun hz => h (hK hz)
      change ¬ (1 / 4 ≤ (r z : ℝ) ∧ (r z : ℝ) ≤ 3 / 4) at hn
      rcases not_and_or.mp hn with hn | hn
      · exact Or.inl (le_of_not_ge hn)
      · exact Or.inr (le_of_not_ge hn)
  have clo (z : ends) (h : (r z : ℝ) ≤ 1 / 4) : c z = pole false := if_pos h
  have chi (z : ends) (h : 3 / 4 ≤ (r z : ℝ)) : c z = pole true :=
    if_neg (fun h' : (r z : ℝ) ≤ 1 / 4 => by linarith)
  have hbc (z : D) (hz : z ∈ T) (he : z ∈ ends) : b ⟨z, hz⟩ = c ⟨z, he⟩ := by
    change meridian (a ⟨z, hz⟩, cut (r z)) = _
    rcases he with he | he
    · rw [cut_low (show (r z : ℝ) ≤ 1 / 4 from he), meridian_zero, clo ⟨z, Or.inl he⟩ he]
    · rw [cut_high (show 3 / 4 ≤ (r z : ℝ) from he), meridian_one, chi ⟨z, Or.inr he⟩ he]
  obtain ⟨B, H, HE⟩ := paste_closed hT (hlo.union hhi) hcover b c hbc
  exact ⟨B, H, fun z hz => (HE ⟨z, Or.inl hz⟩).trans (clo _ hz),
    fun z hz => (HE ⟨z, Or.inr hz⟩).trans (chi _ hz)⟩

private def regionPart {D : Type} (U B : Set D) : Set D := U ∩ B

private def inclusionMap {D : Type} [TopologicalSpace D] {P Q : Set D} (h : P ⊆ Q) : C(P, Q) :=
  ⟨inclusion h, continuous_subtype_val.subtype_mk _⟩

private def RegionLift {D : Type} [TopologicalSpace D] (f : C(X, Y)) {U B : Set D}
    (g : C(U, Y)) (a : C(regionPart U B, X)) {P : Set D} (hPU : P ⊆ U) : Prop :=
  ∃ (b : C(P, X)) (H : C(I × P, Y)),
    (∀ z : P, H (0, z) = f (b z)) ∧ (∀ z : P, H (1, z) = g ⟨z.1, hPU z.2⟩) ∧
    ∀ (z : P) (hz : z.1 ∈ B), b z = a ⟨z.1, hPU z.2, hz⟩ ∧
      ∀ t, H (t, z) = g ⟨z.1, hPU z.2⟩

private theorem attach_cell {D : Type} [TopologicalSpace D] {f : C(X, Y)} {U B P Q : Set D}
    (g : C(U, Y)) (a : C(regionPart U B, X)) (hPU : P ⊆ U) (hQU : Q ⊆ U)
    (hP : IsClosed P) (hQ : IsClosed Q) (hB : Q ∩ B ⊆ P)
    {k : ℕ} (e : Box (Fin k) ≃ₜ Q)
    (he : ∀ z, (e z).1 ∈ P ↔ z ∈ Cube.boundary (Fin k))
    (hf : CubeLift (N := Fin k) f) (L : RegionLift f g a hPU) :
    RegionLift f g a (union_subset hPU hQU) := by
  obtain ⟨b, H, H0, H1, Hbd⟩ := L
  let em : C(Box (Fin k), Q) := ⟨e, e.continuous⟩
  let eP : C(Cube.boundary (Fin k), P) :=
    ⟨fun z => ⟨e z, (he z).2 z.2⟩, (continuous_subtype_val.comp (e.continuous.comp
      continuous_subtype_val)).subtype_mk _⟩
  let gQ := g.comp (inclusionMap hQU)
  obtain ⟨b', H', hbd, h0, h1, hh⟩ := hf (gQ.comp em) (b.comp eP)
    (H.comp ((ContinuousMap.id I).prodMap eP)) (fun z => H0 (eP z)) (fun z => H1 (eP z))
  let bQ := b'.comp ⟨e.symm, e.symm.continuous⟩
  let HQ := H'.comp ((ContinuousMap.id I).prodMap ⟨e.symm, e.symm.continuous⟩)
  have bmatch (z : Q) (hz : z.1 ∈ P) : bQ z = b ⟨z, hz⟩ := by
    have hz' : e.symm z ∈ Cube.boundary (Fin k) := (he _).1 (by simpa using hz)
    have h := hbd ⟨e.symm z, hz'⟩
    change bQ z = b (eP ⟨e.symm z, hz'⟩) at h
    rwa [show eP ⟨e.symm z, hz'⟩ = ⟨z, hz⟩ from
      Subtype.ext (congrArg (fun x : Q => x.1) (e.apply_symm_apply z))] at h
  have Hmatch (t : I) (z : Q) (hz : z.1 ∈ P) : HQ (t, z) = H (t, ⟨z, hz⟩) := by
    have hz' : e.symm z ∈ Cube.boundary (Fin k) := (he _).1 (by simpa using hz)
    have h := hh t ⟨e.symm z, hz'⟩
    change HQ (t, z) = H (t, eP ⟨e.symm z, hz'⟩) at h
    rwa [show eP ⟨e.symm z, hz'⟩ = ⟨z, hz⟩ from
      Subtype.ext (congrArg (fun x : Q => x.1) (e.apply_symm_apply z))] at h
  let PS : Set ↑(P ∪ Q) := Subtype.val ⁻¹' P
  let QS : Set ↑(P ∪ Q) := Subtype.val ⁻¹' Q
  let pMap : C(PS, P) := ⟨fun z => ⟨z.1.1, z.2⟩,
    (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _⟩
  let qMap : C(QS, Q) := ⟨fun z => ⟨z.1.1, z.2⟩,
    (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _⟩
  obtain ⟨c, cp, cq⟩ := paste_closed (hP.preimage continuous_subtype_val)
    (hQ.preimage continuous_subtype_val) (eq_univ_of_forall fun z : ↑(P ∪ Q) => z.2)
    (b.comp pMap) (bQ.comp qMap) (fun z hp hq => (bmatch ⟨z.1, hq⟩ hp).symm)
  let PT : Set (I × ↑(P ∪ Q)) := Prod.snd ⁻¹' PS
  let QT : Set (I × ↑(P ∪ Q)) := Prod.snd ⁻¹' QS
  let pTime : C(PT, I × P) := ⟨fun z => (z.1.1, ⟨z.1.2.1, z.2⟩), by
    exact (continuous_fst.comp continuous_subtype_val).prodMk
      ((continuous_subtype_val.comp (continuous_snd.comp continuous_subtype_val)).subtype_mk _)⟩
  let qTime : C(QT, I × Q) := ⟨fun z => (z.1.1, ⟨z.1.2.1, z.2⟩), by
    exact (continuous_fst.comp continuous_subtype_val).prodMk
      ((continuous_subtype_val.comp (continuous_snd.comp continuous_subtype_val)).subtype_mk _)⟩
  obtain ⟨F, Fp, Fq⟩ := paste_closed ((hP.preimage continuous_subtype_val).preimage continuous_snd)
    ((hQ.preimage continuous_subtype_val).preimage continuous_snd)
    (eq_univ_of_forall fun z : I × ↑(P ∪ Q) => z.2.2)
    (H.comp pTime) (HQ.comp qTime) (fun z hp hq => (Hmatch z.1 ⟨z.2.1, hq⟩ hp).symm)
  refine ⟨c, F, ?_, ?_, ?_⟩
  · intro z
    rcases z.2 with hz | hz
    · exact (Fp ⟨(0, z), hz⟩).trans ((H0 ⟨z.1, hz⟩).trans (congrArg f (cp ⟨z, hz⟩).symm))
    · exact (Fq ⟨(0, z), hz⟩).trans ((h0 (e.symm ⟨z.1, hz⟩)).trans
        (congrArg f (cq ⟨z, hz⟩).symm))
  · intro z
    rcases z.2 with hz | hz
    · exact (Fp ⟨(1, z), hz⟩).trans (H1 ⟨z.1, hz⟩)
    · refine (Fq ⟨(1, z), hz⟩).trans ((h1 (e.symm ⟨z.1, hz⟩)).trans ?_)
      change gQ (e (e.symm ⟨z.1, hz⟩)) = _
      rw [e.apply_symm_apply]
      rfl
  · intro z hz
    have hp : z.1 ∈ P := z.2.elim id fun hq => hB ⟨hq, hz⟩
    exact ⟨(cp ⟨z, hp⟩).trans (Hbd ⟨z.1, hp⟩ hz).1,
      fun t => (Fp ⟨(t, z), hp⟩).trans ((Hbd ⟨z.1, hp⟩ hz).2 t)⟩

private theorem lift_finite_complex {D : Type} [TopologicalSpace D] {f : C(X, Y)}
    (fLift : ∀ k : ℕ, CubeLift (N := Fin k) f) {U B : Set D} (Bcl : IsClosed B)
    (g : C(U, Y)) (a : C(regionPart U B, X))
    (ha : ∀ z : regionPart U B, f (a z) = g ⟨z.1, z.2.1⟩)
    {ι : Type} [Fintype ι] (Q : ι → Set D) (rank : ι → ℕ)
    (Qcl : ∀ i, IsClosed (Q i)) (QU : ∀ i, Q i ⊆ U)
    (e : ∀ i, Box (Fin (rank i)) ≃ₜ Q i)
    (faces : ∀ i z, z ∈ Cube.boundary (Fin (rank i)) →
      ∃ j, rank j < rank i ∧ (e i z).1 ∈ Q j)
    (base : ∀ i, Q i ⊆ B ∨ ∀ z, (e i z).1 ∈ B → z ∈ Cube.boundary (Fin (rank i)))
    (overlap : ∀ i j, i ≠ j → rank j ≤ rank i → ∀ z,
      (e i z).1 ∈ Q j → z ∈ Cube.boundary (Fin (rank i))) :
    RegionLift f g a (show (⋃ i, Q i) ⊆ U from iUnion_subset QU) := by
  classical
  let T := ⋃ i, Q i
  have hTU : T ⊆ U := iUnion_subset QU
  let A := T ∩ B
  have hA : IsClosed A := (isClosed_iUnion_of_finite Qcl).inter Bcl
  have hAU : A ⊆ U := fun _ hz => hTU hz.1
  let P : Finset ι → Set D := fun s => A ∪ ⋃ i ∈ s, Q i
  have Pcl (s : Finset ι) : IsClosed (P s) :=
    hA.union (isClosed_iUnion_of_finite fun i => isClosed_iUnion_of_finite fun _ => Qcl i)
  have PU (s : Finset ι) : P s ⊆ U := union_subset hAU (iUnion_subset fun i => iUnion_subset fun _ => QU i)
  have lift (s : Finset ι) (sD : ∀ i ∈ s, ∀ j, rank j < rank i → j ∈ s) :
      RegionLift f g a (PU s) := by
    induction s using Finset.strongInductionOn with
    | _ s ih =>
      by_cases hs : s.Nonempty
      · obtain ⟨i, hi, imax⟩ := Finset.exists_max_image s rank hs
        let s' := s.erase i
        have s'lt : s' ⊂ s := Finset.erase_ssubset hi
        have s'D (k : ι) (hk : k ∈ s') (j : ι) (hjk : rank j < rank k) : j ∈ s' := by
          obtain ⟨hne, hks⟩ := Finset.mem_erase.mp hk
          exact Finset.mem_erase.mpr ⟨fun h => (not_lt_of_ge (imax k hks)) (h ▸ hjk), sD k hks j hjk⟩
        have L := ih s' s'lt s'D
        have seq : P s = P s' ∪ Q i := by
          ext z
          change (z ∈ A ∨ z ∈ ⋃ k ∈ s, Q k) ↔ (z ∈ A ∨ z ∈ ⋃ k ∈ s', Q k) ∨ z ∈ Q i
          simp only [mem_iUnion]
          constructor
          · rintro (h | ⟨j, hj, hz⟩)
            · exact Or.inl (Or.inl h)
            · by_cases hji : j = i
              · exact Or.inr (hji ▸ hz)
              · exact Or.inl (Or.inr ⟨j, Finset.mem_erase.mpr ⟨hji, hj⟩, hz⟩)
          · rintro ((h | ⟨j, hj, hz⟩) | h)
            · exact Or.inl h
            · exact Or.inr ⟨j, Finset.mem_of_mem_erase hj, hz⟩
            · exact Or.inr ⟨i, hi, h⟩
        have QB : Q i ∩ B ⊆ P s' := fun z hz => Or.inl ⟨mem_iUnion.mpr ⟨i, hz.1⟩, hz.2⟩
        rcases base i with hbase | hbase
        · have same : P s = P s' := by
            rw [seq, union_eq_left]
            exact fun z hz => QB ⟨hz, hbase hz⟩
          simpa only [same] using L
        · have hface (z : Box (Fin (rank i))) : (e i z).1 ∈ P s' ↔ z ∈ Cube.boundary (Fin (rank i)) := by
            constructor
            · intro hm
              rcases hm with hA | hQ
              · exact hbase z hA.2
              · obtain ⟨j, hj⟩ := mem_iUnion.mp hQ
                obtain ⟨hj, hQ⟩ := mem_iUnion.mp hj
                obtain ⟨hne, hjs⟩ := Finset.mem_erase.mp hj
                exact overlap i j hne.symm (imax j hjs) z hQ
            · intro hz
              obtain ⟨j, hji, hj⟩ := faces i z hz
              exact Or.inr (mem_iUnion.mpr ⟨j, mem_iUnion.mpr
                ⟨Finset.mem_erase.mpr ⟨fun h => (lt_irrefl _ (h ▸ hji)), sD i hi j hji⟩, hj⟩⟩)
          have h := attach_cell g a (PU s') (QU i) (Pcl s') (Qcl i) QB (e i) hface (fLift _) L
          simpa only [seq] using h
      · have hs0 : s = ∅ := Finset.not_nonempty_iff_eq_empty.mp hs
        subst s
        let m : C(P ∅, regionPart U B) := inclusionMap (fun z hz => by
          have hz' : z ∈ A := by simpa [P] using hz
          exact ⟨hAU hz', hz'.2⟩)
        let b := a.comp m
        let H := (g.comp (inclusionMap (PU ∅))).comp (⟨Prod.snd, continuous_snd⟩ : C(I × P ∅, P ∅))
        exact ⟨b, H, fun z => (ha (m z)).symm, fun _ => rfl, fun _ _ => ⟨rfl, fun _ => rfl⟩⟩
  have univP : P Finset.univ = T := by
    change (T ∩ B) ∪ ⋃ i ∈ (Finset.univ : Finset ι), Q i = T
    simp only [Finset.mem_univ, iUnion_true]
    exact union_eq_right.mpr inter_subset_left
  simpa only [univP] using lift Finset.univ (fun _ _ _ _ => Finset.mem_univ _)


private abbrev GridAxis (m : ℕ) :=
  {p : Fin (m + 1) × Fin (m + 1) // p.1.val ≤ p.2.val ∧ p.2.val ≤ p.1.val + 1}

private abbrev GridCell (n m : ℕ) := Fin n → GridAxis m

private def lo {m : ℕ} (p : GridAxis m) : ℕ := p.1.1.val
private def hi {m : ℕ} (p : GridAxis m) : ℕ := p.1.2.val

private theorem ax_le {m : ℕ} (p : GridAxis m) : lo p ≤ hi p := p.2.1
private theorem ax_width {m : ℕ} (p : GridAxis m) : hi p ≤ lo p + 1 := p.2.2
private theorem ax_max {m : ℕ} (p : GridAxis m) : hi p ≤ m := Nat.le_of_lt_succ p.1.2.isLt

private def gridSet {n m : ℕ} (c : GridCell n m) : Set (Box (Fin n)) :=
  {z | ∀ i, (lo (c i) : ℝ) ≤ (m : ℝ) * (z i : ℝ) ∧ (m : ℝ) * (z i : ℝ) ≤ hi (c i)}

private theorem grid_closed {n m : ℕ} (c : GridCell n m) : IsClosed (gridSet c) := by
  have he : gridSet c = ⋂ i : Fin n, {z : Box (Fin n) | (lo (c i) : ℝ) ≤ (m : ℝ) * (z i : ℝ)} ∩
    {z : Box (Fin n) | (m : ℝ) * (z i : ℝ) ≤ hi (c i)} := by
    ext z
    simp only [gridSet, mem_setOf_eq, mem_iInter, mem_inter_iff]
  rw [he]
  exact isClosed_iInter fun i => (isClosed_le continuous_const (by fun_prop)).inter
    (isClosed_le (by fun_prop) continuous_const)

private def active {n m : ℕ} (c : GridCell n m) : Finset (Fin n) :=
  Finset.univ.filter fun i => lo (c i) < hi (c i)

private theorem mem_active {n m : ℕ} (c : GridCell n m) (i : Fin n) :
    i ∈ active c ↔ lo (c i) < hi (c i) := by simp [active]

private theorem ax_open {m : ℕ} (p : GridAxis m) (h : lo p < hi p) : hi p = lo p + 1 := by
  have := ax_width p
  omega

private theorem ax_fixed {m : ℕ} (p : GridAxis m) (h : ¬ lo p < hi p) : hi p = lo p := by
  have := ax_le p
  omega

private noncomputable def activeIndex {n m : ℕ} (c : GridCell n m) :
    Fin (active c).card ≃ {i // i ∈ active c} :=
  (Fintype.equivFinOfCardEq (Fintype.card_coe (active c))).symm

private noncomputable def gridCoord {n m : ℕ} (c : GridCell n m)
    (t : Box (Fin (active c).card)) (i : Fin n) : ℝ :=
  if h : i ∈ active c then (t ((activeIndex c).symm ⟨i, h⟩) : ℝ) else 0

private theorem gridCoord_bound {n m : ℕ} (c : GridCell n m)
    (t : Box (Fin (active c).card)) (i : Fin n) :
    0 ≤ gridCoord c t i ∧ gridCoord c t i ≤ (hi (c i) : ℝ) - lo (c i) := by
  unfold gridCoord
  split
  · rename_i h
    have he : hi (c i) = lo (c i) + 1 := ax_open _ ((mem_active c i).mp h)
    rw [he, Nat.cast_add, Nat.cast_one, add_sub_cancel_left]
    exact (t _).2
  · rename_i h
    rw [ax_fixed _ (fun hh => h ((mem_active c i).mpr hh)), sub_self]
    exact ⟨le_rfl, le_rfl⟩

private noncomputable def gridPoint {n m : ℕ} (hm : 0 < m) (c : GridCell n m)
    (t : Box (Fin (active c).card)) : gridSet c := by
  have hmR : 0 < (m : ℝ) := by exact_mod_cast hm
  let v (i : Fin n) := ((lo (c i) : ℝ) + gridCoord c t i) / m
  have hb (i : Fin n) : (lo (c i) : ℝ) ≤ (m : ℝ) * v i ∧ (m : ℝ) * v i ≤ hi (c i) := by
    have hv : (m : ℝ) * v i = (lo (c i) : ℝ) + gridCoord c t i := by
      dsimp [v]
      field_simp
    rw [hv]
    have := gridCoord_bound c t i
    constructor <;> linarith
  let p : Box (Fin n) := fun i => ⟨v i, by
    have hmax : (hi (c i) : ℝ) ≤ m := by exact_mod_cast ax_max (c i)
    have hnon : 0 ≤ (lo (c i) : ℝ) := Nat.cast_nonneg _
    exact ⟨nonneg_of_mul_nonneg_right (hnon.trans (hb i).1) hmR,
      (by by_contra! h; have := mul_lt_mul_of_pos_left h hmR; linarith [(hb i).2.trans hmax])⟩⟩
  exact ⟨p, hb⟩

private theorem gridPoint_scaled {n m : ℕ} (hm : 0 < m) (c : GridCell n m)
    (t : Box (Fin (active c).card)) (i : Fin n) :
    (m : ℝ) * ((gridPoint hm c t).1 i : ℝ) = (lo (c i) : ℝ) + gridCoord c t i := by
  change (m : ℝ) * (((lo (c i) : ℝ) + gridCoord c t i) / m) = _
  have hmR : (m : ℝ) ≠ 0 := by exact_mod_cast hm.ne'
  field_simp

private theorem point_coord_active {n m : ℕ} (hm : 0 < m) (c : GridCell n m)
    (t : Box (Fin (active c).card)) (j : Fin (active c).card) :
    (m : ℝ) * ((gridPoint hm c t).1 (activeIndex c j).1 : ℝ) =
      (lo (c (activeIndex c j).1) : ℝ) + (t j : ℝ) := by
  rw [gridPoint_scaled]
  have ha := (activeIndex c j).2
  simp only [gridCoord, dif_pos ha, Subtype.eta, Equiv.symm_apply_apply]

private noncomputable def gridInverse {n m : ℕ} (c : GridCell n m) (z : gridSet c) :
    Box (Fin (active c).card) := fun j =>
  let i := (activeIndex c j).1
  ⟨(m : ℝ) * (z.1 i : ℝ) - lo (c i), by
    have hw := ax_open (c i) ((mem_active c i).mp (activeIndex c j).2)
    have hz := z.2 i
    rw [hw, Nat.cast_add, Nat.cast_one] at hz
    constructor <;> linarith [hz.1, hz.2]⟩

private noncomputable def gridHomeo {n m : ℕ} (hm : 0 < m) (c : GridCell n m) :
    Box (Fin (active c).card) ≃ₜ gridSet c where
  toFun := gridPoint hm c
  invFun := gridInverse c
  left_inv t := by
    funext j
    apply Subtype.ext
    change (m : ℝ) * ((gridPoint hm c t).1 (activeIndex c j).1 : ℝ) -
      lo (c (activeIndex c j).1) = (t j : ℝ)
    rw [point_coord_active, add_sub_cancel_left]
  right_inv z := by
    apply Subtype.ext
    funext i
    apply Subtype.ext
    have hmR : 0 < (m : ℝ) := by exact_mod_cast hm
    apply (mul_right_inj' hmR.ne').mp
    rw [gridPoint_scaled]
    by_cases h : i ∈ active c
    · simp only [gridCoord, dif_pos h]
      change (lo (c i) : ℝ) + ((m : ℝ) * (z.1 (activeIndex c ((activeIndex c).symm ⟨i, h⟩)).1 : ℝ)
        - lo (c (activeIndex c ((activeIndex c).symm ⟨i, h⟩)).1)) = _
      rw [Equiv.apply_symm_apply]
      dsimp
      ring
    · rw [gridCoord, dif_neg h, add_zero]
      have hz := z.2 i
      rw [ax_fixed _ (fun hh => h ((mem_active c i).mpr hh))] at hz
      exact le_antisymm hz.1 hz.2
  continuous_toFun := by
    apply Continuous.subtype_mk
    apply continuous_pi
    intro i
    apply Continuous.subtype_mk
    change Continuous (fun t => ((lo (c i) : ℝ) + gridCoord c t i) / (m : ℝ))
    apply Continuous.div_const
    apply continuous_const.add
    by_cases h : i ∈ active c
    · simp only [gridCoord, dif_pos h]
      exact continuous_subtype_val.comp (continuous_apply ((activeIndex c).symm ⟨i, h⟩))
    · simp only [gridCoord, dif_neg h]
      exact continuous_const
  continuous_invFun := by
    apply continuous_pi
    intro j
    apply Continuous.subtype_mk
    change Continuous (fun z : gridSet c =>
      (m : ℝ) * (z.1 (activeIndex c j).1 : ℝ) - lo (c (activeIndex c j).1))
    exact (continuous_const.mul (continuous_subtype_val.comp
      ((continuous_apply _).comp continuous_subtype_val))).sub continuous_const

private theorem grid_coe_zero : ((0 : I) : ℝ) = 0 := rfl
private theorem grid_coe_one : ((1 : I) : ℝ) = 1 := rfl

private theorem grid_boundaries {n m : ℕ} (hm : 0 < m) (c : GridCell n m)
    (t : Box (Fin (active c).card)) :
    t ∈ Cube.boundary (Fin (active c).card) ↔ ∃ i ∈ active c,
      (m : ℝ) * ((gridPoint hm c t).1 i : ℝ) = lo (c i) ∨
      (m : ℝ) * ((gridPoint hm c t).1 i : ℝ) = hi (c i) := by
  change (∃ j, t j = 0 ∨ t j = 1) ↔ _
  have coord (j : Fin (active c).card) :
      let i := (activeIndex c j).1
      (t j = 0 ∨ t j = 1) ↔
        (m : ℝ) * ((gridPoint hm c t).1 i : ℝ) = lo (c i) ∨
        (m : ℝ) * ((gridPoint hm c t).1 i : ℝ) = hi (c i) := by
    dsimp
    rw [point_coord_active, ax_open _ ((mem_active c _).mp (activeIndex c j).2),
      Nat.cast_add, Nat.cast_one]
    simp only [Subtype.ext_iff, grid_coe_zero, grid_coe_one, add_right_inj]
    constructor <;> rintro (h | h)
    · left; linarith
    · exact Or.inr h
    · left; linarith
    · exact Or.inr h
  constructor
  · rintro ⟨j, hj⟩
    exact ⟨_, (activeIndex c j).2, (coord j).mp hj⟩
  · rintro ⟨i, hi, hz⟩
    refine ⟨(activeIndex c).symm ⟨i, hi⟩, (coord _).mpr ?_⟩
    simpa only [Equiv.apply_symm_apply] using hz

private theorem grid_face {n m : ℕ} (c : GridCell n m) (x : gridSet c)
    (i : Fin n) (ha : i ∈ active c) (p : Fin (m + 1))
    (hp : p = (c i).1.1 ∨ p = (c i).1.2)
    (hx : (m : ℝ) * (x.1 i : ℝ) = (p.val : ℝ)) :
    ∃ d : GridCell n m, gridSet d ⊆ gridSet c ∧
      (active d).card < (active c).card ∧ x.1 ∈ gridSet d := by
  let q : GridAxis m := ⟨(p, p), le_rfl, Nat.le_succ _⟩
  let d := Function.update c i q
  have di : d i = q := Function.update_self ..
  have dj (j) (h : j ≠ i) : d j = c j := Function.update_of_ne h ..
  have bounds (z : Box (Fin n)) :
      (lo (d i) : ℝ) ≤ (m : ℝ) * (z i : ℝ) ∧ (m : ℝ) * (z i : ℝ) ≤ hi (d i) ↔
        (m : ℝ) * (z i : ℝ) = (p.val : ℝ) := by
    rw [di]
    exact ⟨fun h => le_antisymm h.2 h.1, fun h => ⟨h.ge, h.le⟩⟩
  have hsub : gridSet d ⊆ gridSet c := by
    intro z hz j
    by_cases hji : j = i
    · subst j
      rw [(bounds z).mp (hz i)]
      rcases hp with hp | hp <;> rw [hp]
      · exact ⟨le_rfl, by exact_mod_cast ax_le (c i)⟩
      · exact ⟨by exact_mod_cast ax_le (c i), le_rfl⟩
    · have h := hz j
      rwa [dj _ hji] at h
  have ac : active d = (active c).erase i := by
    ext j
    rw [mem_active, Finset.mem_erase, mem_active]
    by_cases hji : j = i
    · subst j
      simp [di, q, lo, hi]
    · simp [dj _ hji, hji]
  refine ⟨d, hsub, ?_, ?_⟩
  · rw [ac, Finset.card_erase_of_mem ha]
    have := Finset.card_pos.mpr ⟨i, ha⟩
    omega
  · intro j
    by_cases hji : j = i
    · subst j
      exact (bounds x.1).mpr hx
    · have h := x.2 j
      rwa [dj _ hji]

private theorem grid_overlap {n m : ℕ} (hm : 0 < m) (c d : GridCell n m)
    (hr : (active d).card ≤ (active c).card) (t : Box (Fin (active c).card))
    (hd : (gridPoint hm c t).1 ∈ gridSet d)
    (ht : t ∉ Cube.boundary (Fin (active c).card)) : c = d := by
  let x := (gridPoint hm c t).1
  have axis i (ha : i ∈ active c) : c i = d i := by
    have hc := (gridPoint hm c t).2 i
    have hh := hd i
    have hn : ¬ ((m : ℝ) * (x i : ℝ) = lo (c i) ∨
        (m : ℝ) * (x i : ℝ) = hi (c i)) :=
      fun h => ht ((grid_boundaries hm c t).mpr ⟨i, ha, h⟩)
    have hlo : lo (d i) < hi (c i) := by
      exact_mod_cast hh.1.trans_lt (lt_of_le_of_ne hc.2 (fun h => hn (Or.inr h)))
    have hhi : lo (c i) < hi (d i) := by
      exact_mod_cast (lt_of_le_of_ne hc.1 (fun h => hn (Or.inl h.symm))).trans_le hh.2
    have he := ax_open _ ((mem_active c i).mp ha)
    have hw := ax_width (d i)
    have leq : lo (c i) = lo (d i) := by omega
    have heq : hi (c i) = hi (d i) := by omega
    exact Subtype.ext (Prod.ext (Fin.ext leq) (Fin.ext heq))
  have sub : active c ⊆ active d := by
    intro i hi
    rw [mem_active] at hi ⊢
    rwa [← axis i ((mem_active c i).mpr hi)]
  have eq := Finset.eq_of_subset_of_card_le sub hr
  funext i
  by_cases h : i ∈ active c
  · exact axis i h
  · have hn : i ∉ active d := eq ▸ h
    have hec := ax_fixed _ fun h' => h ((mem_active c i).mpr h')
    have hed := ax_fixed _ fun h' => hn ((mem_active d i).mpr h')
    have hc := (gridPoint hm c t).2 i
    have hdi := hd i
    rw [hec] at hc
    rw [hed] at hdi
    have hreal : (lo (c i) : ℝ) = lo (d i) := by linarith [hc.1, hc.2, hdi.1, hdi.2]
    have he : lo (c i) = lo (d i) := by exact_mod_cast hreal
    exact Subtype.ext (Prod.ext (Fin.ext he) (Fin.ext (hec.trans (he.trans hed.symm))))

private theorem grid_base {n m : ℕ} (hm : 0 < m) (c : GridCell n m) :
    gridSet c ⊆ Cube.boundary (Fin n) ∨ ∀ t,
      (gridPoint hm c t).1 ∈ Cube.boundary (Fin n) → t ∈ Cube.boundary (Fin (active c).card) := by
  by_cases hc : gridSet c ⊆ Cube.boundary (Fin n)
  · exact Or.inl hc
  · right
    intro t ht
    obtain ⟨i, hiB⟩ := ht
    let x := gridPoint hm c t
    have hscale : (m : ℝ) * (x.1 i : ℝ) = lo (c i) ∨
        (m : ℝ) * (x.1 i : ℝ) = hi (c i) := by
      have h := x.2 i
      rcases hiB with hiB | hiB
      · left
        rw [show x.1 i = 0 from hiB, grid_coe_zero, mul_zero] at h ⊢
        exact le_antisymm (Nat.cast_nonneg _) h.1
      · right
        rw [show x.1 i = 1 from hiB, grid_coe_one, mul_one] at h ⊢
        exact le_antisymm h.2 (by exact_mod_cast ax_max (c i))
    apply (grid_boundaries hm c t).mpr
    refine ⟨i, ?_, hscale⟩
    by_contra hn
    have he := ax_fixed _ fun h' => hn ((mem_active c i).mpr h')
    apply hc
    intro z hz
    have hs := hz i
    rw [he] at hs
    rw [he] at hscale
    have hz' : z i = x.1 i := by
      apply Subtype.ext
      have hmR : 0 < (m : ℝ) := by exact_mod_cast hm
      apply (mul_right_inj' hmR.ne').mp
      exact (le_antisymm hs.2 hs.1).trans ((hscale.elim id id).symm)
    exact ⟨i, hz' ▸ hiB⟩


private theorem grid_contains {n m : ℕ} (z : Box (Fin n)) :
    ∃ c : GridCell n m, z ∈ gridSet c := by
  have axis (i : Fin n) : ∃ p : GridAxis m,
      (lo p : ℝ) ≤ (m : ℝ) * (z i : ℝ) ∧ (m : ℝ) * (z i : ℝ) ≤ hi p := by
    let r := (m : ℝ) * (z i : ℝ)
    have hnon : 0 ≤ r := mul_nonneg (Nat.cast_nonneg _) (z i).2.1
    have hcap : r ≤ (m : ℝ) := by
      dsimp [r]
      simpa using mul_le_mul_of_nonneg_left (z i).2.2 (Nat.cast_nonneg m : (0 : ℝ) ≤ m)
    by_cases h : r = m
    · refine ⟨⟨(⟨m, Nat.lt_succ_self m⟩, ⟨m, Nat.lt_succ_self m⟩), le_rfl, Nat.le_succ _⟩, ?_⟩
      change (m : ℝ) ≤ r ∧ r ≤ m
      exact ⟨h.ge, hcap⟩
    · let p := ⌊r⌋₊
      have hp : (p : ℝ) ≤ r := Nat.floor_le hnon
      have hpm : p < m := by exact_mod_cast hp.trans_lt (lt_of_le_of_ne hcap h)
      refine ⟨⟨(⟨p, by omega⟩, ⟨p + 1, by omega⟩), Nat.le_succ _, le_rfl⟩, hp, ?_⟩
      change r ≤ ((p + 1 : ℕ) : ℝ)
      exact_mod_cast (Nat.lt_floor_add_one r).le
  choose c hc using axis
  exact ⟨c, hc⟩

private theorem grid_cover {n : ℕ} (K U : Set (Box (Fin n)))
    (hK : IsCompact K) (hU : IsOpen U) (hKU : K ⊆ U) :
    ∃ m : ℕ, 0 < m ∧ K ⊆ ⋃ c : {c : GridCell n m // gridSet c ⊆ U}, gridSet c.1 := by
  obtain ⟨δ, hδ, hb⟩ := lebesgue_number_lemma_of_metric
    (c := fun _ : Unit => U) hK (fun _ => hU) (hKU.trans (subset_iUnion (fun _ : Unit => U) ()))
  obtain ⟨m, hm⟩ := exists_nat_gt (1 / δ)
  have hmR : 0 < (m : ℝ) := (div_pos zero_lt_one hδ).trans hm
  have hmN : 0 < m := by exact_mod_cast hmR
  have hmδ : 1 < (m : ℝ) * δ := (div_lt_iff₀ hδ).mp hm
  refine ⟨m, hmN, ?_⟩
  intro x hx
  obtain ⟨c, hc⟩ := grid_contains (m := m) x
  obtain ⟨_, hu⟩ := hb x hx
  have hcu : gridSet c ⊆ U := by
    intro z hz
    apply hu
    apply Metric.mem_ball.mpr
    rw [dist_pi_lt_iff hδ]
    intro i
    change dist (z i : ℝ) (x i : ℝ) < δ
    rw [Real.dist_eq, abs_lt]
    have hwidth : (hi (c i) : ℝ) ≤ (lo (c i) : ℝ) + 1 := by exact_mod_cast ax_width (c i)
    have zc := hz i
    have xc := hc i
    constructor <;> by_contra! h
    · have hm' := mul_le_mul_of_nonneg_left h hmR.le
      nlinarith [zc.1, xc.2]
    · have hm' := mul_le_mul_of_nonneg_left h hmR.le
      nlinarith [zc.2, xc.1]
  exact mem_iUnion.mpr ⟨⟨c, hcu⟩, hc⟩


private theorem finite_cells_in_open {n : ℕ}
    (K U : Set (Box (Fin n))) (hK : IsCompact K) (hU : IsOpen U) (hKU : K ⊆ U) :
    ∃ (ι : Type) (_ : Fintype ι) (Q : ι → Set (Box (Fin n))) (rank : ι → ℕ),
      (∀ i, IsClosed (Q i)) ∧ (∀ i, Q i ⊆ U) ∧ K ⊆ (⋃ i, Q i) ∧
      ∃ e : ∀ i, Box (Fin (rank i)) ≃ₜ Q i,
        (∀ i z, z ∈ Cube.boundary (Fin (rank i)) →
          ∃ j, rank j < rank i ∧ (e i z).1 ∈ Q j) ∧
        (∀ i, Q i ⊆ Cube.boundary (Fin n) ∨ ∀ z,
          (e i z).1 ∈ Cube.boundary (Fin n) → z ∈ Cube.boundary (Fin (rank i))) ∧
        ∀ i j, i ≠ j → rank j ≤ rank i → ∀ z,
          (e i z).1 ∈ Q j → z ∈ Cube.boundary (Fin (rank i)) := by
  classical
  obtain ⟨m, hm, hcover⟩ := grid_cover K U hK hU hKU
  let ι := {c : GridCell n m // gridSet c ⊆ U}
  let Q (c : ι) := gridSet c.1
  refine ⟨ι, Fintype.ofFinite ι, Q, fun c => (active c.1).card,
    fun c => grid_closed c.1, fun c => c.2, hcover, fun c => gridHomeo hm c.1, ?_, ?_, ?_⟩
  · intro c t ht
    obtain ⟨i, hi, he⟩ := (grid_boundaries hm c.1 t).mp ht
    let x := gridPoint hm c.1 t
    have face (p : Fin (m + 1)) (hp : p = (c.1 i).1.1 ∨ p = (c.1 i).1.2)
        (hz : (m : ℝ) * (x.1 i : ℝ) = (p.val : ℝ)) :
        ∃ d : ι, (active d.1).card < (active c.1).card ∧ x.1 ∈ Q d := by
      obtain ⟨d, hs, hr, hx⟩ := grid_face c.1 x i hi p hp hz
      exact ⟨⟨d, hs.trans c.2⟩, hr, hx⟩
    exact he.elim (face _ (Or.inl rfl)) (face _ (Or.inr rfl))
  · intro c
    exact grid_base hm c.1
  · intro c d hcd hr t hz
    by_contra h
    exact hcd (Subtype.ext (grid_overlap hm c.1 d.1 hr t hz h))



private def alongBoundary {n : ℕ} (U : Set (Box (Fin n))) : Set (Box (Fin n)) :=
  U ∩ Cube.boundary (Fin n)

private theorem compact_region_lift {n : ℕ} {f : C(X, Y)} (hf : WeakHomotopyEquivalence f)
    (K U : Set (Box (Fin n))) (hK : IsCompact K) (hU : IsOpen U) (hKU : K ⊆ U)
    (g : C(U, Y)) (a : C(alongBoundary U, X))
    (ha : ∀ z : alongBoundary U, f (a z) = g ⟨z.1, z.2.1⟩) :
    ∃ (T : Set (Box (Fin n))) (hTU : T ⊆ U),
      IsClosed T ∧ K ⊆ T ∧
      ∃ (b : C(T, X)) (H : C(I × T, Y)),
        (∀ z : T, H (0, z) = f (b z)) ∧ (∀ z : T, H (1, z) = g ⟨z.1, hTU z.2⟩) ∧
        ∀ (z : T) (hz : z.1 ∈ Cube.boundary (Fin n)),
          b z = a ⟨z.1, hTU z.2, hz⟩ ∧ ∀ t, H (t, z) = g ⟨z.1, hTU z.2⟩ := by
  obtain ⟨ι, inst, Q, rank, Qcl, QU, KQ, e, faces, base, overlap⟩ :=
    finite_cells_in_open K U hK hU hKU
  letI : Fintype ι := inst
  refine ⟨⋃ i, Q i, iUnion_subset QU, isClosed_iUnion_of_finite Qcl, KQ, ?_⟩
  exact lift_finite_complex (fun _ => relative_cube_lift_fin hf)
    (closed_boundary (Fin n)) g a ha Q rank Qcl QU e faces base overlap

private theorem cut_suspension_lift {n : ℕ} {f : C(X, Y)} (hf : WeakHomotopyEquivalence f)
    (g : C(Box (Fin n), Sus Y)) (a : C(Cube.boundary (Fin n), Sus X))
    (ha : ∀ z : Cube.boundary (Fin n), suspensionMap f (a z) = g z) :
    ∃ (b : C(Box (Fin n), Sus X)) (H : C(I × Box (Fin n), Sus Y)),
      (∀ z : Cube.boundary (Fin n), b z = deform 1 (a z)) ∧
      (∀ z, H (0, z) = suspensionMap f (b z)) ∧ (∀ z, H (1, z) = deform 1 (g z)) ∧
      ∀ t (z : Cube.boundary (Fin n)), H (t, z) = deform 1 (g z) := by
  let r := height.comp g
  let K := slab r
  let U := g ⁻¹' middle Y
  have hK : IsCompact K := ((isClosed_le continuous_const (continuous_subtype_val.comp r.continuous)).inter
    (isClosed_le (continuous_subtype_val.comp r.continuous) continuous_const)).isCompact
  have hU : IsOpen U := open_middle.preimage g.continuous
  have hKU : K ⊆ U := by
    intro z hz
    change (0 : ℝ) < (r z : ℝ) ∧ (r z : ℝ) < 1
    have hz' : 1 / 4 ≤ (r z : ℝ) ∧ (r z : ℝ) ≤ 3 / 4 := hz
    constructor <;> linarith [hz'.1, hz'.2]
  let gU : C(U, Y) := (⟨coordinate, continuous_coordinate⟩ : C(middle Y, Y)).comp
    (⟨fun z => ⟨g z, z.2⟩, (g.continuous.comp continuous_subtype_val).subtype_mk _⟩ : C(U, middle Y))
  have aMid (z : alongBoundary U) : a ⟨z.1, z.2.2⟩ ∈ middle X := by
    change height (a ⟨z.1, z.2.2⟩) ∈ Ioo 0 1
    rw [← height_suspensionMap f, ha]
    exact z.2.1
  let aU : C(alongBoundary U, X) :=
    (⟨coordinate, continuous_coordinate⟩ : C(middle X, X)).comp
      ⟨fun z => ⟨a ⟨z.1, z.2.2⟩, aMid z⟩, (a.continuous.comp (continuous_subtype_val.subtype_mk _)).subtype_mk _⟩
  have haU (z : alongBoundary U) : f (aU z) = gU ⟨z.1, z.2.1⟩ := by
    let p : middle X := ⟨a ⟨z.1, z.2.2⟩, aMid z⟩
    have hp : suspensionMap f p ∈ middle Y := by
      change suspensionMap f (a ⟨z.1, z.2.2⟩) ∈ _
      rw [ha]
      exact z.2.1
    have eqp : (⟨suspensionMap f p, hp⟩ : middle Y) = ⟨g z, z.2.1⟩ := Subtype.ext (ha _)
    exact (coordinate_natural f p hp).symm.trans (congrArg coordinate eqp)
  obtain ⟨T, hTU, hT, hKT, b, H, H0, H1, Hbd⟩ := compact_region_lift hf K U hK hU hKU gU aU haU
  obtain ⟨B, Binside, Blow, Bhigh⟩ := suspension_paste r hT hKT b
  let S : Set (I × Box (Fin n)) := Prod.snd ⁻¹' T
  let R := r.comp (⟨Prod.snd, continuous_snd⟩ : C(I × Box (Fin n), Box (Fin n)))
  let HH : C(S, Y) := H.comp ⟨fun p => (p.1.1, ⟨p.1.2, p.2⟩),
    (continuous_fst.comp continuous_subtype_val).prodMk
      ((continuous_snd.comp continuous_subtype_val).subtype_mk _)⟩
  obtain ⟨F, Finside, Flow, Fhigh⟩ := suspension_paste R (hT.preimage continuous_snd)
    (fun _ hz => hKT hz) HH
  have outside (z : Box (Fin n)) (hz : z ∉ T) : (r z : ℝ) ≤ 1 / 4 ∨ 3 / 4 ≤ (r z : ℝ) := by
    have hn : ¬ (1 / 4 ≤ (r z : ℝ) ∧ (r z : ℝ) ≤ 3 / 4) := fun h => hz (hKT h)
    exact (not_and_or.mp hn).imp le_of_not_ge le_of_not_ge
  have heightA (z : Cube.boundary (Fin n)) : height (a z) = r z := by
    nth_rw 1 [← height_suspensionMap f (a z), ha z]
    rfl
  have Hdeform (t : I) (z : Box (Fin n)) (hz : z ∈ T)
      (he : H (t, ⟨z, hz⟩) = gU ⟨z, hTU hz⟩) : F (t, z) = deform 1 (g z) := by
    exact (Finside ⟨(t, z), hz⟩).trans ((congrArg (fun y => meridian (y, cut (r z))) he).trans
      (deform_middle ⟨g z, hTU hz⟩).symm)
  refine ⟨B, F, ?_, ?_, ?_, ?_⟩
  · intro z
    by_cases hz : z.1 ∈ T
    · have h := Binside ⟨z.1, hz⟩
      change B z = meridian (b ⟨z.1, hz⟩, cut (r z)) at h
      rw [(Hbd ⟨z.1, hz⟩ z.2).1, ← heightA] at h
      exact h.trans (deform_middle ⟨a z, aMid ⟨z.1, hTU hz, z.2⟩⟩).symm
    · rcases outside z hz with hl | hh
      · exact (Blow z hl).trans (deform_low (a z) (by simpa only [heightA] using hl)).symm
      · exact (Bhigh z hh).trans (deform_high (a z) (by simpa only [heightA] using hh)).symm
  · intro z
    by_cases hz : z ∈ T
    · have h := Finside ⟨(0, z), hz⟩
      change F (0, z) = meridian (H (0, ⟨z, hz⟩), cut (r z)) at h
      rw [h, H0, Binside ⟨z, hz⟩, suspensionMap_meridian]
    · rcases outside z hz with hl | hh
      · rw [Flow (0, z) hl, Blow z hl, suspensionMap_pole]
      · rw [Fhigh (0, z) hh, Bhigh z hh, suspensionMap_pole]
  · intro z
    by_cases hz : z ∈ T
    · exact Hdeform 1 z hz (H1 ⟨z, hz⟩)
    · rcases outside z hz with hl | hh
      · exact (Flow (1, z) hl).trans (deform_low (g z) hl).symm
      · exact (Fhigh (1, z) hh).trans (deform_high (g z) hh).symm
  · intro t z
    by_cases hz : z.1 ∈ T
    · exact Hdeform t z hz ((Hbd ⟨z.1, hz⟩ z.2).2 t)
    · rcases outside z hz with hl | hh
      · exact (Flow (t, z) hl).trans (deform_low (g z) hl).symm
      · exact (Fhigh (t, z) hh).trans (deform_high (g z) hh).symm

private theorem strict_suspension_lift {n : ℕ} {f : C(X, Y)} (hf : WeakHomotopyEquivalence f) :
    StrictLift (N := Fin n) (suspensionMap f) := by
  intro g a ha
  obtain ⟨b, H, bbd, H0, H1, Hbd⟩ := cut_suspension_lift hf g a ha
  let A : C(I × Cube.boundary (Fin n), Sus X) := ⟨fun p => deform (unitInterval.symm p.1) (a p.2),
    continuous_deform.comp ((unitInterval.continuous_symm.comp continuous_fst).prodMk
      (a.continuous.comp continuous_snd))⟩
  let G : C(I × Box (Fin n), Sus Y) := ⟨fun p => deform (unitInterval.symm p.1) (g p.2),
    continuous_deform.comp ((unitInterval.continuous_symm.comp continuous_fst).prodMk
      (g.continuous.comp continuous_snd))⟩
  obtain ⟨B, B0, Bbd⟩ := extend_homotopy b A (fun z => by
    change deform (unitInterval.symm 0) (a z) = b z
    rw [unitInterval.symm_zero, bbd])
  let side : C(I × (I × Cube.boundary (Fin n)), Sus Y) := G.comp
    ⟨fun p => (p.1, p.2.2), continuous_fst.prodMk
      (continuous_subtype_val.comp (continuous_snd.comp continuous_snd))⟩
  obtain ⟨F, F0, F1, Fbd⟩ := extend_square H ((suspensionMap f).comp B) G side
    (fun t z => by
      change suspensionMap f (B (t, z)) = G (t, z)
      rw [Bbd t z]
      change suspensionMap f (deform (unitInterval.symm t) (a z)) = deform (unitInterval.symm t) (g z)
      rw [deform_natural, ha])
    (fun _ _ => rfl)
    (fun z => (H0 z).trans (congrArg (suspensionMap f) (B0 z).symm))
    (fun z => by
      change H (1, z) = deform (unitInterval.symm 0) (g z)
      rw [unitInterval.symm_zero, H1])
    (fun t z => by
      change H (t, z) = deform (unitInterval.symm 0) (g z)
      rw [unitInterval.symm_zero, Hbd])
  have hb (z : Cube.boundary (Fin n)) : endMap 1 B z = a z := by
    have h := Bbd 1 z
    change endMap 1 B z = deform (unitInterval.symm 1) (a z) at h
    simpa only [unitInterval.symm_one, deform_zero] using h
  have gend (z : Box (Fin n)) : G (1, z) = g z := by
    change deform (unitInterval.symm 1) (g z) = g z
    rw [unitInterval.symm_one, deform_zero]
  exact ⟨endMap 1 B, hb, ⟨relHomotopy F F0 (fun z => (F1 z).trans (gend z))
    (fun t z => (Fbd t z).trans ((gend z).trans ((ha z).symm.trans (congrArg (suspensionMap f) (hb z).symm))))⟩⟩

end SuspensionProof

theorem OMA.solution : type_of% @OMA.S_mo_206436.main := by
  intro X Y _ _ f hf
  exact SuspensionProof.weak_of_strict_lift fun _ => SuspensionProof.strict_suspension_lift hf
