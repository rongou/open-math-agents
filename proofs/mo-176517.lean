import OMAStatements.S_mo_176517

open OMA.S_mo_176517
open CategoryTheory Opposite Limits Simplicial
open scoped unitInterval Topology

namespace OMA.P_mo_176517

universe u v w

/-!
### Section 1: Homotopy equivalences induce weak homotopy equivalences
-/

section WeakEquivOfHomotopyEquiv

variable {X Y : Type u} [TopologicalSpace X] [TopologicalSpace Y]

lemma pathComponentsMap_comp {Z : Type u} [TopologicalSpace Z]
    (f : C(X, Y)) (g : C(Y, Z)) (x : ZerothHomotopy X) :
    pathComponentsMap (g.comp f) x = pathComponentsMap g (pathComponentsMap f x) := by
  induction x using Quotient.ind with
  | _ a => rfl

lemma pathComponentsMap_id (x : ZerothHomotopy X) :
    pathComponentsMap (ContinuousMap.id X) x = x := by
  induction x using Quotient.ind with
  | _ a => rfl

lemma pathComponentsMap_congr_homotopy {f g : C(X, Y)}
    (H : ContinuousMap.Homotopy f g) (x : ZerothHomotopy X) :
    pathComponentsMap f x = pathComponentsMap g x := by
  induction x using Quotient.ind with
  | _ a =>
    exact Quotient.sound ⟨
      { toFun := fun t => H (t, a)
        continuous_toFun := H.continuous.comp (continuous_id.prodMk continuous_const)
        source' := H.map_zero_left a
        target' := H.map_one_left a }⟩

lemma pathComponentsMap_bijective_of_homotopyEquiv (e : ContinuousMap.HomotopyEquiv X Y) :
    Function.Bijective (pathComponentsMap e.toFun) := by
  refine Function.bijective_iff_has_inverse.mpr ⟨pathComponentsMap e.invFun, ?_, ?_⟩
  · intro x
    obtain ⟨H⟩ := e.left_inv
    rw [← pathComponentsMap_comp, pathComponentsMap_congr_homotopy H, pathComponentsMap_id]
  · intro y
    obtain ⟨H⟩ := e.right_inv
    rw [← pathComponentsMap_comp, pathComponentsMap_congr_homotopy H, pathComponentsMap_id]

noncomputable def clampI (r : ℝ) : I :=
  ⟨max 0 (min 1 r), le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩

lemma continuous_clampI : Continuous clampI :=
  Continuous.subtype_mk (continuous_const.max (continuous_const.min continuous_id)) _

lemma clampI_of_mem {r : ℝ} (h0 : 0 ≤ r) (h1 : r ≤ 1) : (clampI r : ℝ) = r := by
  simp [clampI, min_eq_right h1, max_eq_right h0]

lemma clampI_zero : clampI 0 = 0 := by
  ext; simp [clampI]

lemma clampI_one : clampI 1 = 1 := by
  ext; simp [clampI]

lemma clampI_of_le_zero {r : ℝ} (h : r ≤ 0) : clampI r = 0 := by
  ext
  simp [clampI, min_eq_right (h.trans zero_le_one), max_eq_left h]

lemma clampI_of_one_le {r : ℝ} (h : 1 ≤ r) : clampI r = 1 := by
  ext
  simp [clampI, min_eq_left h]

lemma continuous_finset_sup' {α ι : Type*} [TopologicalSpace α]
    (s : Finset ι) (hs : s.Nonempty) (f : ι → α → ℝ) (hf : ∀ i ∈ s, Continuous (f i)) :
    Continuous (fun x => s.sup' hs (fun i => f i x)) := by
  classical
  induction s using Finset.induction with
  | empty => exact absurd hs Finset.not_nonempty_empty
  | @insert a s ha ih =>
    by_cases hse : s.Nonempty
    · simp_rw [Finset.sup'_insert hse]
      exact (hf a (Finset.mem_insert_self a s)).max
        (ih hse (fun i hi => hf i (Finset.mem_insert_of_mem hi)))
    · have hs_eq := Finset.not_nonempty_iff_eq_empty.mp hse
      subst hs_eq
      simpa using hf a (Finset.mem_insert_self a ∅)

noncomputable def cubeMaxDist {m : ℕ} (y : I^(Fin (m + 1))) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty (fun i => abs (2 * (y i : ℝ) - 1))

lemma continuous_cubeMaxDist {m : ℕ} : Continuous (@cubeMaxDist m) := by
  unfold cubeMaxDist
  refine continuous_finset_sup' _ _ (fun i (y : I^(Fin (m + 1))) => abs (2 * (y i : ℝ) - 1))
    (fun i _ => ?_)
  exact ((continuous_const.mul (continuous_subtype_val.comp (continuous_apply i))).sub
    continuous_const).abs

lemma cubeMaxDist_nonneg {m : ℕ} (y : I^(Fin (m + 1))) : 0 ≤ cubeMaxDist y := by
  unfold cubeMaxDist
  exact le_trans (abs_nonneg _)
    (Finset.le_sup' (fun i => abs (2 * (y i : ℝ) - 1)) (Finset.mem_univ 0))

lemma cubeMaxDist_le_one {m : ℕ} (y : I^(Fin (m + 1))) : cubeMaxDist y ≤ 1 := by
  unfold cubeMaxDist
  refine Finset.sup'_le _ _ (fun i _ => ?_)
  rw [abs_le]
  have h0 : (0 : ℝ) ≤ (y i : ℝ) := (y i).2.1
  have h1 : (y i : ℝ) ≤ 1 := (y i).2.2
  constructor <;> linarith

lemma cubeMaxDist_eq_one_iff {m : ℕ} (y : I^(Fin (m + 1))) :
    cubeMaxDist y = 1 ↔ y ∈ Cube.boundary (Fin (m + 1)) := by
  constructor
  · intro h
    obtain ⟨i, _, hi⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty
      (fun i => abs (2 * (y i : ℝ) - 1))
    change cubeMaxDist y = _ at hi
    rw [h] at hi
    refine ⟨i, ?_⟩
    have h0 : (0 : ℝ) ≤ (y i : ℝ) := (y i).2.1
    have h1 : (y i : ℝ) ≤ 1 := (y i).2.2
    rcases eq_or_eq_neg_of_abs_eq hi.symm with hpos | hneg
    · right; ext; change (y i : ℝ) = 1; linarith
    · left; ext; change (y i : ℝ) = 0; linarith
  · rintro ⟨i, hi | hi⟩
    · apply le_antisymm (cubeMaxDist_le_one y)
      refine le_trans ?_
        (Finset.le_sup' (fun j => abs (2 * (y j : ℝ) - 1)) (Finset.mem_univ i))
      simp [hi]
    · apply le_antisymm (cubeMaxDist_le_one y)
      refine le_trans ?_
        (Finset.le_sup' (fun j => abs (2 * (y j : ℝ) - 1)) (Finset.mem_univ i))
      simp [hi]; norm_num

noncomputable def rescaleCube {m : ℕ} (r : ℝ) (y : I^(Fin (m + 1))) : I^(Fin (m + 1)) :=
  fun i => clampI (((y i : ℝ) - 1 / 2) / r + 1 / 2)

lemma continuous_rescaleCube {m : ℕ} {T : Type*} [TopologicalSpace T]
    (r : T → ℝ) (hr : Continuous r) (hrpos : ∀ t, 0 < r t) :
    Continuous (fun p : T × I^(Fin (m + 1)) => rescaleCube (r p.1) p.2) := by
  refine continuous_pi (fun i => ?_)
  refine continuous_clampI.comp ?_
  refine Continuous.add ?_ continuous_const
  refine Continuous.div ?_ (hr.comp continuous_fst) (fun p => ne_of_gt (hrpos p.1))
  exact (continuous_subtype_val.comp ((continuous_apply i).comp continuous_snd)).sub continuous_const

lemma rescaleCube_one {m : ℕ} (y : I^(Fin (m + 1))) : rescaleCube 1 y = y := by
  ext i
  have h0 : (0 : ℝ) ≤ (y i : ℝ) := (y i).2.1
  have h1 : (y i : ℝ) ≤ 1 := (y i).2.2
  simp only [rescaleCube, div_one, sub_add_cancel]
  exact clampI_of_mem h0 h1

lemma rescaleCube_mem_boundary {m : ℕ} {r : ℝ} (hr : 0 < r) {y : I^(Fin (m + 1))}
    (hy : r ≤ cubeMaxDist y) : rescaleCube r y ∈ Cube.boundary (Fin (m + 1)) := by
  obtain ⟨i, _, hi⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty
    (fun j => abs (2 * (y j : ℝ) - 1))
  change cubeMaxDist y = _ at hi
  rw [hi] at hy
  refine ⟨i, ?_⟩
  rcases le_or_gt (2 * (y i : ℝ) - 1) 0 with hneg | hpos
  · left
    rw [abs_of_nonpos hneg] at hy
    apply clampI_of_le_zero
    have hdiv : ((y i : ℝ) - 1 / 2) / r ≤ -(1 / 2) := by
      rw [div_le_iff₀ hr]; linarith
    linarith
  · right
    rw [abs_of_pos hpos] at hy
    apply clampI_of_one_le
    have hdiv : 1 / 2 ≤ ((y i : ℝ) - 1 / 2) / r := by
      rw [le_div_iff₀ hr]; linarith
    linarith

lemma rescaleCube_half_apply {m : ℕ} {y : I^(Fin (m + 1))} (hy : cubeMaxDist y ≤ 1 / 2)
    (i : Fin (m + 1)) : (rescaleCube (1 / 2) y i : ℝ) = 2 * (y i : ℝ) - 1 / 2 := by
  have hi : abs (2 * (y i : ℝ) - 1) ≤ 1 / 2 :=
    le_trans (Finset.le_sup' (fun j => abs (2 * (y j : ℝ) - 1)) (Finset.mem_univ i)) hy
  rw [abs_le] at hi
  have hval : ((y i : ℝ) - 1 / 2) / (1 / 2 : ℝ) + 1 / 2 = 2 * (y i : ℝ) - 1 / 2 := by ring
  dsimp only [rescaleCube]
  rw [hval]
  exact clampI_of_mem (by linarith) (by linarith)

lemma cubeMaxDist_rescaleCube_half {m : ℕ} {y : I^(Fin (m + 1))} (hy : cubeMaxDist y ≤ 1 / 2) :
    cubeMaxDist (rescaleCube (1 / 2) y) = 2 * cubeMaxDist y := by
  unfold cubeMaxDist
  have hcongr : ∀ i : Fin (m + 1),
      abs (2 * (rescaleCube (1 / 2) y i : ℝ) - 1) = 2 * abs (2 * (y i : ℝ) - 1) := by
    intro i
    rw [rescaleCube_half_apply hy i]
    have : 2 * (2 * (y i : ℝ) - 1 / 2) - 1 = 2 * (2 * (y i : ℝ) - 1) := by ring
    rw [this, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
  apply le_antisymm
  · refine Finset.sup'_le _ _ (fun i _ => ?_)
    rw [hcongr i]
    exact mul_le_mul_of_nonneg_left
      (Finset.le_sup' (fun j => abs (2 * (y j : ℝ) - 1)) (Finset.mem_univ i)) (by norm_num)
  · obtain ⟨i, _, hi⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty
      (fun j => abs (2 * (y j : ℝ) - 1))
    rw [hi, ← hcongr i]
    exact Finset.le_sup' (fun j => abs (2 * (rescaleCube (1 / 2) y j : ℝ) - 1)) (Finset.mem_univ i)

lemma rescaleCube_half_half {m : ℕ} {y : I^(Fin (m + 1))} (hy : cubeMaxDist y ≤ 1 / 4) :
    rescaleCube (1 / 2) (rescaleCube (1 / 2) y) = rescaleCube (1 / 4) y := by
  ext i
  have hy2 : cubeMaxDist y ≤ 1 / 2 := by linarith
  have hy3 : cubeMaxDist (rescaleCube (1 / 2) y) ≤ 1 / 2 := by
    rw [cubeMaxDist_rescaleCube_half hy2]; linarith
  rw [rescaleCube_half_apply hy3 i, rescaleCube_half_apply hy2 i]
  have hi : abs (2 * (y i : ℝ) - 1) ≤ 1 / 4 :=
    le_trans (Finset.le_sup' (fun j => abs (2 * (y j : ℝ) - 1)) (Finset.mem_univ i)) hy
  rw [abs_le] at hi
  have hval : ((y i : ℝ) - 1 / 2) / (1 / 4 : ℝ) + 1 / 2 = 2 * (2 * (y i : ℝ) - 1 / 2) - 1 / 2 := by
    ring
  dsimp only [rescaleCube]
  rw [hval, clampI_of_mem (by linarith) (by linarith)]

noncomputable def conjLoop {m : ℕ} {x₀ x₁ : X} (γ : Path x₀ x₁)
    (p : GenLoop (Fin (m + 1)) X x₀) : GenLoop (Fin (m + 1)) X x₁ :=
  ⟨⟨fun y => if cubeMaxDist y ≤ 1 / 2 then p (rescaleCube (1 / 2) y)
              else γ (clampI (2 * cubeMaxDist y - 1)), by
    refine Continuous.if_le ?_ ?_ continuous_cubeMaxDist continuous_const ?_
    · exact p.1.continuous.comp
        ((continuous_rescaleCube (fun _ : Unit => (1 / 2 : ℝ)) continuous_const
          (fun _ => by norm_num)).comp ((continuous_const (y := ())).prodMk continuous_id))
    · exact γ.continuous.comp (continuous_clampI.comp
        ((continuous_const.mul continuous_cubeMaxDist).sub continuous_const))
    · intro y hy
      have hmem : rescaleCube (1 / 2) y ∈ Cube.boundary (Fin (m + 1)) :=
        rescaleCube_mem_boundary (by norm_num) (le_of_eq hy.symm)
      have hp : p (rescaleCube (1 / 2) y) = x₀ := p.2 _ hmem
      rw [hp]
      have h0 : clampI (2 * cubeMaxDist y - 1) = 0 := by
        rw [hy]; norm_num; exact clampI_zero
      rw [h0, γ.source]⟩,
   fun y hy => by
     have h1 : cubeMaxDist y = 1 := (cubeMaxDist_eq_one_iff y).mpr hy
     have hnot : ¬ (cubeMaxDist y ≤ 1 / 2) := by linarith
     change (if cubeMaxDist y ≤ 1 / 2 then p (rescaleCube (1 / 2) y)
         else γ (clampI (2 * cubeMaxDist y - 1))) = x₁
     rw [if_neg hnot]
     have hc : clampI (2 * cubeMaxDist y - 1) = 1 := by
       rw [h1]; norm_num; exact clampI_one
     rw [hc, γ.target]⟩

lemma conjLoop_homotopicRel {m : ℕ} {x₀ x₁ : X} (γ : Path x₀ x₁)
    {p q : GenLoop (Fin (m + 1)) X x₀}
    (h : ContinuousMap.HomotopicRel p.1 q.1 (Cube.boundary (Fin (m + 1)))) :
    ContinuousMap.HomotopicRel (conjLoop γ p).1 (conjLoop γ q).1
      (Cube.boundary (Fin (m + 1))) := by
  obtain ⟨H⟩ := h
  refine ⟨⟨⟨fun s =>
      if cubeMaxDist s.2 ≤ 1 / 2 then H (s.1, rescaleCube (1 / 2) s.2)
      else γ (clampI (2 * cubeMaxDist s.2 - 1)), by
    refine Continuous.if_le ?_ ?_ (continuous_cubeMaxDist.comp continuous_snd) continuous_const ?_
    · refine H.continuous.comp (continuous_fst.prodMk ?_)
      exact (continuous_rescaleCube (fun _ : Unit => (1 / 2 : ℝ)) continuous_const
        (fun _ => by norm_num)).comp ((continuous_const (y := ())).prodMk continuous_snd)
    · exact γ.continuous.comp (continuous_clampI.comp
        ((continuous_const.mul (continuous_cubeMaxDist.comp continuous_snd)).sub continuous_const))
    · intro s hs
      have hmem : rescaleCube (1 / 2) s.2 ∈ Cube.boundary (Fin (m + 1)) :=
        rescaleCube_mem_boundary (by norm_num) (le_of_eq hs.symm)
      rw [H.eq_fst s.1 hmem, p.2 _ hmem]
      have h0 : clampI (2 * cubeMaxDist s.2 - 1) = 0 := by
        rw [hs]; norm_num; exact clampI_zero
      rw [h0, γ.source]⟩,
    fun y => by
      change (if cubeMaxDist y ≤ 1 / 2 then H (0, rescaleCube (1 / 2) y)
          else γ (clampI (2 * cubeMaxDist y - 1))) =
        if cubeMaxDist y ≤ 1 / 2 then p (rescaleCube (1 / 2) y)
          else γ (clampI (2 * cubeMaxDist y - 1))
      by_cases hy : cubeMaxDist y ≤ 1 / 2
      · rw [if_pos hy, if_pos hy]; exact H.apply_zero _
      · rw [if_neg hy, if_neg hy],
    fun y => by
      change (if cubeMaxDist y ≤ 1 / 2 then H (1, rescaleCube (1 / 2) y)
          else γ (clampI (2 * cubeMaxDist y - 1))) =
        if cubeMaxDist y ≤ 1 / 2 then q (rescaleCube (1 / 2) y)
          else γ (clampI (2 * cubeMaxDist y - 1))
      by_cases hy : cubeMaxDist y ≤ 1 / 2
      · rw [if_pos hy, if_pos hy]; exact H.apply_one _
      · rw [if_neg hy, if_neg hy]⟩,
    fun t y hy => by
      have h1 : cubeMaxDist y = 1 := (cubeMaxDist_eq_one_iff y).mpr hy
      have hnot : ¬ (cubeMaxDist y ≤ 1 / 2) := by linarith
      change (if cubeMaxDist y ≤ 1 / 2 then H (t, rescaleCube (1 / 2) y)
          else γ (clampI (2 * cubeMaxDist y - 1))) =
        if cubeMaxDist y ≤ 1 / 2 then p (rescaleCube (1 / 2) y)
          else γ (clampI (2 * cubeMaxDist y - 1))
      rw [if_neg hnot, if_neg hnot]⟩

noncomputable def changeBasepoint {m : ℕ} {x₀ x₁ : X} (γ : Path x₀ x₁) :
    HomotopyGroup.Pi (m + 1) X x₀ → HomotopyGroup.Pi (m + 1) X x₁ :=
  Quotient.map (conjLoop γ) (fun _ _ h => conjLoop_homotopicRel γ h)

lemma homotopyGroupMap_homotopy_rel {m : ℕ} {f₀ f₁ : C(X, Y)}
    (H : ContinuousMap.Homotopy f₀ f₁) (x : X) (p : GenLoop (Fin (m + 1)) X x) :
    let γ : Path (f₀ x) (f₁ x) :=
      { toFun := fun t => H (t, x)
        continuous_toFun := H.continuous.comp (continuous_id.prodMk continuous_const)
        source' := H.map_zero_left x
        target' := H.map_one_left x }
    let pf₀ : GenLoop (Fin (m + 1)) Y (f₀ x) := ⟨f₀.comp p.1, fun y hy => congrArg f₀ (p.2 y hy)⟩
    let pf₁ : GenLoop (Fin (m + 1)) Y (f₁ x) := ⟨f₁.comp p.1, fun y hy => congrArg f₁ (p.2 y hy)⟩
    ContinuousMap.HomotopicRel pf₁.1 (conjLoop γ pf₀).1 (Cube.boundary (Fin (m + 1))) := by
  intro γ pf₀ pf₁
  let r : I → ℝ := fun s => 1 - (s : ℝ) / 2
  have hr_cont : Continuous r := continuous_const.sub (continuous_subtype_val.div_const 2)
  have hr_pos : ∀ s : I, 0 < r s := fun s => by
    have : (s : ℝ) ≤ 1 := s.2.2
    dsimp [r]; linarith
  refine ⟨⟨⟨fun sy =>
      if cubeMaxDist sy.2 ≤ r sy.1 then
        H (clampI (1 - (sy.1 : ℝ)), p (rescaleCube (r sy.1) sy.2))
      else
        H (clampI (2 * cubeMaxDist sy.2 - 1), x), by
    refine Continuous.if_le ?_ ?_ (continuous_cubeMaxDist.comp continuous_snd)
      (hr_cont.comp continuous_fst) ?_
    · refine H.continuous.comp ?_
      refine Continuous.prodMk ?_ ?_
      · exact continuous_clampI.comp (continuous_const.sub (continuous_subtype_val.comp continuous_fst))
      · exact p.1.continuous.comp (continuous_rescaleCube r hr_cont hr_pos)
    · refine H.continuous.comp (Continuous.prodMk ?_ continuous_const)
      exact continuous_clampI.comp
        ((continuous_const.mul (continuous_cubeMaxDist.comp continuous_snd)).sub continuous_const)
    · intro sy hsy
      have hmem : rescaleCube (r sy.1) sy.2 ∈ Cube.boundary (Fin (m + 1)) :=
        rescaleCube_mem_boundary (hr_pos sy.1) (le_of_eq hsy.symm)
      have hp : p (rescaleCube (r sy.1) sy.2) = x := p.2 _ hmem
      rw [hp]
      congr 2
      have : 2 * cubeMaxDist sy.2 - 1 = 1 - (sy.1 : ℝ) := by
        rw [hsy]; dsimp [r]; ring
      rw [this]⟩,
    fun y => by
      dsimp only
      have hle : cubeMaxDist y ≤ r 0 := by
        dsimp [r]; norm_num; exact cubeMaxDist_le_one y
      rw [if_pos hle]
      have hr0 : r 0 = 1 := by dsimp [r]; norm_num
      rw [hr0, rescaleCube_one]
      have hc1 : clampI (1 - ((0 : I) : ℝ)) = 1 := by norm_num; exact clampI_one
      rw [hc1, H.apply_one]
      rfl,
    fun y => by
      have hr1 : r 1 = 1 / 2 := by dsimp [r]; norm_num
      have hc0 : clampI (1 - ((1 : I) : ℝ)) = 0 := by norm_num; exact clampI_zero
      change (if cubeMaxDist y ≤ r 1 then H (clampI (1 - ((1 : I) : ℝ)), p (rescaleCube (r 1) y))
          else H (clampI (2 * cubeMaxDist y - 1), x)) =
        if cubeMaxDist y ≤ 1 / 2 then f₀ (p (rescaleCube (1 / 2) y))
          else H (clampI (2 * cubeMaxDist y - 1), x)
      rw [hr1]
      by_cases h : cubeMaxDist y ≤ 1 / 2
      · rw [if_pos h, if_pos h, hc0, H.apply_zero]
      · rw [if_neg h, if_neg h]⟩,
    fun s y hy => by
      change (if cubeMaxDist y ≤ r s then H (clampI (1 - (s : ℝ)), p (rescaleCube (r s) y))
          else H (clampI (2 * cubeMaxDist y - 1), x)) = pf₁.1 y
      have h1 : cubeMaxDist y = 1 := (cubeMaxDist_eq_one_iff y).mpr hy
      have hc1 : clampI (2 * cubeMaxDist y - 1) = 1 := by
        rw [h1]; norm_num; exact clampI_one
      by_cases hle : cubeMaxDist y ≤ r s
      · rw [if_pos hle]
        have hs0 : (s : ℝ) = 0 := by
          have : (0 : ℝ) ≤ (s : ℝ) := s.2.1
          dsimp [r] at hle; linarith
        have hmem : rescaleCube (r s) y ∈ Cube.boundary (Fin (m + 1)) :=
          rescaleCube_mem_boundary (hr_pos s) (by dsimp [r]; rw [h1, hs0]; norm_num)
        have hp : p (rescaleCube (r s) y) = x := p.2 _ hmem
        rw [hp, hs0]
        have : clampI (1 - (0 : ℝ)) = 1 := by norm_num; exact clampI_one
        rw [this, H.apply_one]
        exact (pf₁.2 y hy).symm
      · rw [if_neg hle, hc1, H.apply_one]
        exact (pf₁.2 y hy).symm⟩

lemma homotopyGroupMap_homotopy {m : ℕ} {f₀ f₁ : C(X, Y)}
    (H : ContinuousMap.Homotopy f₀ f₁) (x : X) (z : HomotopyGroup.Pi (m + 1) X x) :
    let γ : Path (f₀ x) (f₁ x) :=
      { toFun := fun t => H (t, x)
        continuous_toFun := H.continuous.comp (continuous_id.prodMk continuous_const)
        source' := H.map_zero_left x
        target' := H.map_one_left x }
    homotopyGroupMap f₁ (m + 1) x z = changeBasepoint γ (homotopyGroupMap f₀ (m + 1) x z) := by
  intro γ
  induction z using Quotient.ind with
  | _ p =>
    exact Quotient.sound (homotopyGroupMap_homotopy_rel H x p)

lemma changeBasepoint_refl {m : ℕ} (x : X) (z : HomotopyGroup.Pi (m + 1) X x) :
    changeBasepoint (Path.refl x) z = z := by
  induction z using Quotient.ind with
  | _ p =>
    apply Quotient.sound
    exact (homotopyGroupMap_homotopy_rel (ContinuousMap.Homotopy.refl (ContinuousMap.id X)) x p).symm

lemma changeBasepoint_symm_comp {m : ℕ} {x₀ x₁ : X} (γ : Path x₀ x₁)
    (z : HomotopyGroup.Pi (m + 1) X x₀) :
    changeBasepoint γ.symm (changeBasepoint γ z) = z := by
  induction z using Quotient.ind with
  | _ p =>
    have h1 : ContinuousMap.HomotopicRel
        (conjLoop γ.symm (conjLoop γ p)).1
        (conjLoop (Path.refl x₀) (conjLoop (Path.refl x₀) p)).1
        (Cube.boundary (Fin (m + 1))) := by
      refine ⟨⟨⟨fun sy =>
          if cubeMaxDist sy.2 ≤ 1 / 4 then
            p (rescaleCube (1 / 4) sy.2)
          else
            γ (clampI ((1 - (sy.1 : ℝ)) * min (4 * cubeMaxDist sy.2 - 1) (2 - 2 * cubeMaxDist sy.2))), by
        refine Continuous.if_le ?_ ?_ (continuous_cubeMaxDist.comp continuous_snd) continuous_const ?_
        · exact p.1.continuous.comp
            ((continuous_rescaleCube (fun _ : Unit => (1 / 4 : ℝ)) continuous_const
              (fun _ => by norm_num)).comp ((continuous_const (y := ())).prodMk continuous_snd))
        · refine γ.continuous.comp (continuous_clampI.comp ?_)
          refine Continuous.mul
            (continuous_const.sub (continuous_subtype_val.comp continuous_fst)) ?_
          exact ((continuous_const.mul (continuous_cubeMaxDist.comp continuous_snd)).sub
            continuous_const).min
            (continuous_const.sub (continuous_const.mul (continuous_cubeMaxDist.comp continuous_snd)))
        · intro sy hsy
          have hmem : rescaleCube (1 / 4) sy.2 ∈ Cube.boundary (Fin (m + 1)) :=
            rescaleCube_mem_boundary (by norm_num) (le_of_eq hsy.symm)
          have hmin : min (4 * cubeMaxDist sy.2 - 1) (2 - 2 * cubeMaxDist sy.2) = 0 := by
            rw [hsy]; norm_num
          rw [hmin, mul_zero, clampI_zero, γ.source]
          exact p.2 _ hmem⟩,
        fun y => by
          dsimp only [conjLoop, Path.symm]
          change (if cubeMaxDist y ≤ 1 / 4 then p (rescaleCube (1 / 4) y)
            else γ (clampI ((1 - (0 : ℝ)) * min (4 * cubeMaxDist y - 1) (2 - 2 * cubeMaxDist y)))) =
            if cubeMaxDist y ≤ 1 / 2 then
              if cubeMaxDist (rescaleCube (1 / 2) y) ≤ 1 / 2 then
                p (rescaleCube (1 / 2) (rescaleCube (1 / 2) y))
              else γ (clampI (2 * cubeMaxDist (rescaleCube (1 / 2) y) - 1))
            else γ (unitInterval.symm (clampI (2 * cubeMaxDist y - 1)))
          by_cases h14 : cubeMaxDist y ≤ 1 / 4
          · have h12 : cubeMaxDist y ≤ 1 / 2 := by linarith
            have hr12 : cubeMaxDist (rescaleCube (1 / 2) y) ≤ 1 / 2 := by
              rw [cubeMaxDist_rescaleCube_half h12]; linarith
            rw [if_pos h14, if_pos h12, if_pos hr12, rescaleCube_half_half h14]
          · rw [if_neg h14]
            by_cases h12 : cubeMaxDist y ≤ 1 / 2
            · have hr12 : ¬ (cubeMaxDist (rescaleCube (1 / 2) y) ≤ 1 / 2) := by
                rw [cubeMaxDist_rescaleCube_half h12]; linarith
              rw [if_pos h12, if_neg hr12, cubeMaxDist_rescaleCube_half h12]
              congr 1
              have hmin : min (4 * cubeMaxDist y - 1) (2 - 2 * cubeMaxDist y) =
                  4 * cubeMaxDist y - 1 := min_eq_left (by linarith)
              rw [hmin]
              congr 1; ring
            · rw [if_neg h12]
              have hmin : min (4 * cubeMaxDist y - 1) (2 - 2 * cubeMaxDist y) =
                  2 - 2 * cubeMaxDist y := min_eq_right (by linarith)
              rw [hmin]
              congr 1
              ext
              rw [unitInterval.coe_symm_eq]
              have h0 : 0 ≤ 2 * cubeMaxDist y - 1 := by linarith
              have h1 : 2 * cubeMaxDist y - 1 ≤ 1 := by
                have := cubeMaxDist_le_one y; linarith
              rw [clampI_of_mem (by linarith) (by linarith), clampI_of_mem h0 h1]
              ring,
        fun y => by
          change (if cubeMaxDist y ≤ 1 / 4 then p (rescaleCube (1 / 4) y)
            else γ (clampI ((1 - (1 : ℝ)) * min (4 * cubeMaxDist y - 1) (2 - 2 * cubeMaxDist y)))) =
            if cubeMaxDist y ≤ 1 / 2 then
              if cubeMaxDist (rescaleCube (1 / 2) y) ≤ 1 / 2 then
                p (rescaleCube (1 / 2) (rescaleCube (1 / 2) y))
              else x₀
            else x₀
          by_cases h14 : cubeMaxDist y ≤ 1 / 4
          · have h12 : cubeMaxDist y ≤ 1 / 2 := by linarith
            have hr12 : cubeMaxDist (rescaleCube (1 / 2) y) ≤ 1 / 2 := by
              rw [cubeMaxDist_rescaleCube_half h12]; linarith
            rw [if_pos h14, if_pos h12, if_pos hr12, rescaleCube_half_half h14]
          · rw [if_neg h14, sub_self, zero_mul, clampI_zero, γ.source]
            by_cases h12 : cubeMaxDist y ≤ 1 / 2
            · have hr12 : ¬ (cubeMaxDist (rescaleCube (1 / 2) y) ≤ 1 / 2) := by
                rw [cubeMaxDist_rescaleCube_half h12]; linarith
              rw [if_pos h12, if_neg hr12]
            · rw [if_neg h12]⟩,
        fun s y hy => by
          have h1 : cubeMaxDist y = 1 := (cubeMaxDist_eq_one_iff y).mpr hy
          have hnot : ¬ (cubeMaxDist y ≤ 1 / 4) := by linarith
          change (if cubeMaxDist y ≤ 1 / 4 then p (rescaleCube (1 / 4) y)
            else γ (clampI ((1 - (s : ℝ)) * min (4 * cubeMaxDist y - 1) (2 - 2 * cubeMaxDist y)))) =
            (conjLoop γ.symm (conjLoop γ p)).1 y
          rw [if_neg hnot]
          have hmin : min (4 * cubeMaxDist y - 1) (2 - 2 * cubeMaxDist y) = 0 := by
            rw [h1]; norm_num
          rw [hmin, mul_zero, clampI_zero, γ.source]
          exact ((conjLoop γ.symm (conjLoop γ p)).2 y hy).symm⟩
    exact (Quotient.sound h1).trans (by
      let z : π_ (m + 1) X x₀ := ⟦p⟧
      exact (changeBasepoint_refl x₀ (changeBasepoint (Path.refl x₀) z)).trans
        (changeBasepoint_refl x₀ z))

lemma changeBasepoint_bijective {m : ℕ} {x₀ x₁ : X} (γ : Path x₀ x₁) :
    Function.Bijective (@changeBasepoint X _ m x₀ x₁ γ) :=
  Function.bijective_iff_has_inverse.mpr
    ⟨changeBasepoint γ.symm, changeBasepoint_symm_comp γ,
      fun z => by simpa [Path.symm_symm] using changeBasepoint_symm_comp γ.symm z⟩

lemma homotopyGroupMap_comp {Z : Type u} [TopologicalSpace Z]
    (f : C(X, Y)) (g : C(Y, Z)) (m : ℕ) (x : X) (z : HomotopyGroup.Pi m X x) :
    homotopyGroupMap (g.comp f) m x z =
      homotopyGroupMap g m (f x) (homotopyGroupMap f m x z) := by
  induction z using Quotient.ind with
  | _ p => rfl

lemma homotopyGroupMap_id (m : ℕ) (x : X) (z : HomotopyGroup.Pi m X x) :
    homotopyGroupMap (ContinuousMap.id X) m x z = z := by
  induction z using Quotient.ind with
  | _ p => rfl

lemma homotopyGroupMap_bijective_of_homotopyEquiv (e : ContinuousMap.HomotopyEquiv X Y)
    (m : ℕ) (x : X) :
    Function.Bijective (homotopyGroupMap e.toFun (m + 1) x) := by
  have hcomp_bij : ∀ {A B : Type u} [TopologicalSpace A] [TopologicalSpace B]
      (e' : ContinuousMap.HomotopyEquiv A B) (a : A),
      Function.Bijective (homotopyGroupMap e'.invFun (m + 1) (e'.toFun a) ∘
        homotopyGroupMap e'.toFun (m + 1) a) := by
    intro A B _ _ e' a
    obtain ⟨H⟩ := e'.left_inv
    let γ : Path (e'.invFun (e'.toFun a)) a :=
      { toFun := fun t => H (t, a)
        continuous_toFun := H.continuous.comp (continuous_id.prodMk continuous_const)
        source' := H.map_zero_left a
        target' := H.map_one_left a }
    have heq : changeBasepoint γ ∘
        (homotopyGroupMap e'.invFun (m + 1) (e'.toFun a) ∘
          homotopyGroupMap e'.toFun (m + 1) a) = id := by
      ext z
      change changeBasepoint γ (homotopyGroupMap e'.invFun (m + 1) (e'.toFun a)
        (homotopyGroupMap e'.toFun (m + 1) a z)) = z
      rw [← homotopyGroupMap_comp]
      exact (homotopyGroupMap_homotopy H a z).symm.trans (homotopyGroupMap_id _ _ _)
    have hcb : Function.Bijective (changeBasepoint (m := m) γ) := changeBasepoint_bijective γ
    have hcomp : Function.Bijective (changeBasepoint (m := m) γ ∘
        (homotopyGroupMap e'.invFun (m + 1) (e'.toFun a) ∘
          homotopyGroupMap e'.toFun (m + 1) a)) := by
      rw [heq]; exact Function.bijective_id
    exact ⟨fun a1 a2 h => hcomp.1 (congrArg (changeBasepoint γ) h),
      fun b => let ⟨a', ha'⟩ := hcomp.2 (changeBasepoint γ b); ⟨a', hcb.1 ha'⟩⟩
  have h1 := hcomp_bij e x
  have h2 := hcomp_bij e.symm (e.toFun x)
  have hinv_inj : Function.Injective (homotopyGroupMap e.invFun (m + 1) (e.toFun x)) :=
    h2.1.of_comp
  exact ⟨h1.1.of_comp,
    fun b => let ⟨a', ha'⟩ := h1.2 (homotopyGroupMap e.invFun (m + 1) (e.toFun x) b); ⟨a', hinv_inj ha'⟩⟩

lemma weakHomotopyEquivalence_of_homotopyEquiv (e : ContinuousMap.HomotopyEquiv X Y) :
    weakHomotopyEquivalence e.toFun :=
  ⟨pathComponentsMap_bijective_of_homotopyEquiv e,
   homotopyGroupMap_bijective_of_homotopyEquiv e⟩

end WeakEquivOfHomotopyEquiv

/-!
### Section 2: Homotopy Extension Property (HEP) and geometric realization of monomorphisms
-/

section HEP

def ev0 (Z : TopCat.{u}) : TopCat.of C(I, Z) ⟶ Z :=
  TopCat.ofHom ⟨fun f => f 0, continuous_eval_const 0⟩

def HasHEP {A B : TopCat.{u}} (i : A ⟶ B) : Prop :=
  ∀ (Z : TopCat.{u}), HasLiftingProperty i (ev0 Z)

lemma hasHEP_iff_extend {A B : TopCat.{u}} (i : A ⟶ B) :
    HasHEP i ↔ ∀ (Z : TopCat.{u}) (f : B ⟶ Z) (H : C(I × A, Z)),
      (∀ a, H (0, a) = f (i a)) →
      ∃ H' : C(I × B, Z), (∀ b, H' (0, b) = f b) ∧ (∀ t a, H' (t, i a) = H (t, a)) := by
  constructor
  · intro hi Z f H hH
    let g : A ⟶ TopCat.of C(I, Z) :=
      TopCat.ofHom (ContinuousMap.curry (H.comp (ContinuousMap.prodSwap)))
    have hsq : CommSq g i (ev0 Z) f := ⟨by
      ext a
      exact hH a⟩
    have : HasLiftingProperty i (ev0 Z) := hi Z
    let l : B ⟶ TopCat.of C(I, Z) := hsq.lift
    let H' : C(I × B, Z) := (ContinuousMap.uncurry l.hom).comp ContinuousMap.prodSwap
    refine ⟨H', ?_, ?_⟩
    · intro b
      have hfac := ConcreteCategory.congr_hom hsq.fac_right b
      exact hfac
    · intro t a
      have hfac := ConcreteCategory.congr_hom hsq.fac_left a
      exact congrArg (fun φ : C(I, Z) => φ t) hfac
  · intro h Z
    refine ⟨fun {g f} sq => ⟨⟨⟨?_, ?_, ?_⟩⟩⟩⟩
    · let H : C(I × A, Z) := (ContinuousMap.uncurry g.hom).comp ContinuousMap.prodSwap
      have hH : ∀ a, H (0, a) = f (i a) := fun a =>
        ConcreteCategory.congr_hom sq.w a
      let H' := Classical.choose (h Z f H hH)
      exact TopCat.ofHom (ContinuousMap.curry (H'.comp ContinuousMap.prodSwap))
    · let H : C(I × A, Z) := (ContinuousMap.uncurry g.hom).comp ContinuousMap.prodSwap
      have hH : ∀ a, H (0, a) = f (i a) := fun a =>
        ConcreteCategory.congr_hom sq.w a
      have hspec := Classical.choose_spec (h Z f H hH)
      ext a t
      exact hspec.2 t a
    · let H : C(I × A, Z) := (ContinuousMap.uncurry g.hom).comp ContinuousMap.prodSwap
      have hH : ∀ a, H (0, a) = f (i a) := fun a =>
        ConcreteCategory.congr_hom sq.w a
      have hspec := Classical.choose_spec (h Z f H hH)
      ext b
      exact hspec.1 b

lemma HasHEP.extend {A B : TopCat.{u}} {i : A ⟶ B} (hi : HasHEP i)
    {Z : TopCat.{u}} (f : B ⟶ Z) (H : C(I × A, Z)) (hH : ∀ a, H (0, a) = f (i a)) :
    ∃ H' : C(I × B, Z), (∀ b, H' (0, b) = f b) ∧ (∀ t a, H' (t, i a) = H (t, a)) :=
  (hasHEP_iff_extend i).mp hi Z f H hH

lemma HasHEP.of_isIso {A B : TopCat.{u}} (i : A ⟶ B) [IsIso i] : HasHEP i :=
  fun _ => inferInstance

lemma HasHEP.comp {A B C : TopCat.{u}} {i : A ⟶ B} {j : B ⟶ C}
    (hi : HasHEP i) (hj : HasHEP j) : HasHEP (i ≫ j) := by
  intro Z
  have := hi Z
  have := hj Z
  infer_instance

lemma HasHEP.of_arrow_iso {A B A' B' : TopCat.{u}} {i : A ⟶ B} {i' : A' ⟶ B'}
    (eA : A ≅ A') (eB : B ≅ B') (h : i ≫ eB.hom = eA.hom ≫ i') (hi : HasHEP i) :
    HasHEP i' := by
  have heq : i' = eA.inv ≫ i ≫ eB.hom := by rw [h, Iso.inv_hom_id_assoc]
  rw [heq]
  exact (HasHEP.of_isIso eA.inv).comp (hi.comp (HasHEP.of_isIso eB.hom))

lemma HasHEP.of_isPushout {A B C D : TopCat.{u}} {i : A ⟶ B} {g : A ⟶ C}
    {j : B ⟶ D} {k : C ⟶ D} (hpo : IsPushout i g j k) (hi : HasHEP i) : HasHEP k := by
  intro Z
  have : HasLiftingProperty i (ev0 Z) := hi Z
  refine ⟨fun {u v} sq => ?_⟩
  have hsq : CommSq (g ≫ u) i (ev0 Z) (j ≫ v) :=
    ⟨by rw [Category.assoc, sq.w, ← Category.assoc, ← hpo.w, Category.assoc]⟩
  let lB : B ⟶ TopCat.of C(I, Z) := hsq.lift
  let lD : D ⟶ TopCat.of C(I, Z) := hpo.desc lB u hsq.fac_left
  refine ⟨⟨⟨lD, hpo.inr_desc _ _ _, ?_⟩⟩⟩
  refine hpo.hom_ext ?_ ?_
  · rw [← Category.assoc, hpo.inl_desc, hsq.fac_right]
  · rw [← Category.assoc, hpo.inr_desc, sq.w]

lemma HasHEP.of_coproduct {J : Type u} {A B : J → TopCat.{u}}
    (i : ∀ j, A j ⟶ B j) (hi : ∀ j, HasHEP (i j)) :
    HasHEP (Limits.Sigma.map i) := by
  intro Z
  refine ⟨fun {u v} sq => ?_⟩
  have hι : ∀ j, Limits.Sigma.ι A j ≫ Limits.Sigma.map i = i j ≫ Limits.Sigma.ι B j :=
    fun j => by simp
  have hsq : ∀ j, CommSq (Limits.Sigma.ι A j ≫ u) (i j) (ev0 Z) (Limits.Sigma.ι B j ≫ v) := fun j =>
    ⟨by rw [Category.assoc, sq.w, ← Category.assoc, hι j, Category.assoc]⟩
  let l : ∀ j, B j ⟶ TopCat.of C(I, Z) := fun j =>
    haveI : HasLiftingProperty (i j) (ev0 Z) := hi j Z
    (hsq j).lift
  let L : ∐ B ⟶ TopCat.of C(I, Z) := Limits.Sigma.desc l
  refine ⟨⟨⟨L, ?_, ?_⟩⟩⟩
  · refine Limits.Sigma.hom_ext _ _ (fun j => ?_)
    have : HasLiftingProperty (i j) (ev0 Z) := hi j Z
    rw [← Category.assoc, hι j, Category.assoc, Limits.colimit.ι_desc]
    exact (hsq j).fac_left
  · refine Limits.Sigma.hom_ext _ _ (fun j => ?_)
    have : HasLiftingProperty (i j) (ev0 Z) := hi j Z
    rw [← Category.assoc, Limits.colimit.ι_desc]
    exact (hsq j).fac_right

lemma HasHEP.of_nat_colimit (F : ℕ ⥤ TopCat.{u}) (c : Cocone F) (hc : IsColimit c)
    (hstep : ∀ n : ℕ, HasHEP (F.map (homOfLE (Nat.le_succ n)))) :
    HasHEP (c.ι.app 0) := by
  intro Z
  refine ⟨fun {g f} sq => ?_⟩
  let hrec : ∀ n : ℕ, { l : F.obj n ⟶ TopCat.of C(I, Z) //
      l ≫ ev0 Z = c.ι.app n ≫ f } := by
    intro n
    induction n with
    | zero => exact ⟨g, sq.w⟩
    | succ n ih =>
      have hsq : CommSq ih.1 (F.map (homOfLE (Nat.le_succ n))) (ev0 Z) (c.ι.app (n + 1) ≫ f) :=
        ⟨by rw [ih.2, c.w_assoc]⟩
      haveI := hstep n Z
      exact ⟨hsq.lift, hsq.fac_right⟩
  let l : ∀ n : ℕ, F.obj n ⟶ TopCat.of C(I, Z) := fun n => (hrec n).1
  have hl_step : ∀ n : ℕ, F.map (homOfLE (Nat.le_succ n)) ≫ l (n + 1) = l n := by
    intro n
    have : HasLiftingProperty (F.map (homOfLE (Nat.le_succ n))) (ev0 Z) := hstep n Z
    dsimp only [l, hrec]
    exact CommSq.fac_left _
  have hl_le : ∀ {m n : ℕ} (h : m ≤ n), F.map (homOfLE h) ≫ l n = l m := by
    intro m n h
    induction h with
    | refl => simp
    | @step k hmk ih =>
      rw [← homOfLE_comp hmk (Nat.le_succ k), F.map_comp, Category.assoc, hl_step k, ih]
  let coc : Cocone F :=
    { pt := TopCat.of C(I, Z)
      ι := { app := l
             naturality := fun {m n} h => by
               have hmn : m ≤ n := leOfHom h
               have heq : h = homOfLE hmn := rfl
               simp [heq, hl_le hmn] } }
  refine ⟨⟨⟨hc.desc coc, ?_, ?_⟩⟩⟩
  · exact hc.fac coc 0
  · refine hc.hom_ext (fun n => ?_)
    rw [hc.fac_assoc coc n]
    exact (hrec n).2

/-!
### Radial retraction for standard topological simplices and `HasHEP` for `|∂Δ[d]| → |Δ[d]|`
-/

abbrev topBoundary (k : ℕ) : Type :=
  {x : stdSimplex ℝ (Fin (k + 2)) // ∃ i, x.1 i = 0}

noncomputable def stdSimplexDropCoord {k : ℕ} (i : Fin (k + 2))
    (x : {x : stdSimplex ℝ (Fin (k + 2)) // x.1 i = 0}) : stdSimplex ℝ (Fin (k + 1)) :=
  ⟨fun j => x.1.1 (i.succAbove j),
   fun j => x.1.2.1 (i.succAbove j), by
      have hsum := x.1.2.2
      rw [Fin.sum_univ_succAbove _ i, x.2, zero_add] at hsum
      exact hsum⟩

lemma continuous_stdSimplexDropCoord {k : ℕ} (i : Fin (k + 2)) :
    Continuous (stdSimplexDropCoord i) := by
  refine Continuous.subtype_mk (continuous_pi (fun j => ?_)) _
  exact (continuous_apply (i.succAbove j)).comp (continuous_subtype_val.comp continuous_subtype_val)

lemma stdSimplex_map_succAbove_dropCoord {k : ℕ} (i : Fin (k + 2))
    (x : {x : stdSimplex ℝ (Fin (k + 2)) // x.1 i = 0}) :
    stdSimplex.map i.succAbove (stdSimplexDropCoord i x) = x.1 := by
  ext j
  simp only [stdSimplex.map_coe, FunOnFinite.linearMap_apply_apply]
  by_cases hj : j = i
  · subst hj
    refine (Finset.sum_eq_zero (fun l hl => ?_)).trans x.2.symm
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hl
    exact absurd hl (Fin.succAbove_ne j l)
  · obtain ⟨l, rfl⟩ := Fin.exists_succAbove_eq hj
    rw [Finset.sum_eq_single l]
    · rfl
    · intro l' hl' hne
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hl'
      exact absurd (Fin.succAbove_right_injective hl') hne
    · intro hl
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_true_eq_false] at hl

lemma stdSimplex_map_face_mem_boundary {k m : ℕ}
    (s : (∂Δ[k + 1] : SSet.{u}) _⦋m⦌) (x : stdSimplex ℝ (Fin (m + 1))) :
    ∃ i : Fin (k + 2), (stdSimplex.map (SSet.stdSimplex.objEquiv s.1) x).1 i = 0 := by
  obtain ⟨j, hj⟩ := (SSet.mem_boundary_iff_notMem_range s.1).mp s.2
  refine ⟨j, ?_⟩
  change (FunOnFinite.linearMap ℝ ℝ (⇑(SSet.stdSimplex.objEquiv s.1)) x.1) j = 0
  rw [FunOnFinite.linearMap_apply_apply]
  apply Finset.sum_eq_zero
  intro l hl
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hl
  exact absurd ⟨l, hl⟩ hj

noncomputable def boundaryToTopBoundary (k : ℕ) :
    |(∂Δ[k + 1] : SSet.{u})| ⟶ TopCat.of (ULift.{u} (topBoundary k)) :=
  (sSetTopAdj.homEquiv _ _).symm
    { app := fun m => ↾fun s =>
        ((TopCat.of (ULift.{u} (topBoundary k))).toSSetObjEquiv m).symm
          ⟨fun x => ULift.up ⟨stdSimplex.map (SSet.stdSimplex.objEquiv s.1) x,
            stdSimplex_map_face_mem_boundary s x⟩,
           continuous_uliftUp.comp (Continuous.subtype_mk (stdSimplex.continuous_map _) _)⟩
      naturality := fun {m₁ m₂} f => by
        apply ConcreteCategory.hom_ext
        intro s
        apply ((TopCat.of (ULift.{u} (topBoundary k))).toSSetObjEquiv m₂).injective
        apply ContinuousMap.ext
        intro x
        apply ULift.down_injective
        apply Subtype.ext
        ext j
        change (stdSimplex.map (SSet.stdSimplex.objEquiv
            ((∂Δ[k + 1] : SSet.{u}).map f s).1) x).1 j =
          (stdSimplex.map (SSet.stdSimplex.objEquiv s.1)
            (stdSimplex.map f.unop x)).1 j
        rw [stdSimplex.map_comp_apply]
        rfl }

lemma boundaryToTopBoundary_comp_incl (k : ℕ) :
    boundaryToTopBoundary.{u} k ≫
      TopCat.ofHom ⟨fun x => ⦋k + 1⦌.toTopHomeo.symm x.down.1,
        ⦋k + 1⦌.toTopHomeo.symm.continuous.comp
          (continuous_subtype_val.comp continuous_uliftDown)⟩ =
    SSet.toTop.map (∂Δ[k + 1].ι) := by
  apply (sSetTopAdj.homEquiv _ _).injective
  ext m s
  apply (|Δ[k + 1]|.toSSetObjEquiv m).injective
  ext x
  simp only [boundaryToTopBoundary, Adjunction.homEquiv_naturality_right,
    Equiv.apply_symm_apply]
  have hunit : (|Δ[k + 1]|.toSSetObjEquiv m
      ((TopCat.toSSet.map (SSet.toTop.map (∂Δ[k + 1].ι))).app m
        ((sSetTopAdj.unit.app (∂Δ[k + 1] : SSet.{u})).app m s))) x =
      SSet.toTop.map (∂Δ[k + 1].ι)
        (SSet.toTop.map (SSet.yonedaEquiv.symm s) (m.unop.toTopHomeo.symm x)) := by
    have h1 := sSetTopAdj_unit_app_app_down (∂Δ[k + 1] : SSet.{u}) m s
    change SSet.toTop.map (∂Δ[k + 1].ι)
      (ConcreteCategory.hom (((sSetTopAdj.unit.app (∂Δ[k + 1] : SSet.{u})).app m s).down :
        SimplexCategory.toTop.obj m.unop ⟶ |(∂Δ[k + 1] : SSet.{u})|) (ULift.up x)) = _
    rw [h1]
    rfl
  change ⦋k + 1⦌.toTopHomeo.symm (stdSimplex.map (SSet.stdSimplex.objEquiv s.1) x) =
    (|Δ[k + 1]|.toSSetObjEquiv m
      ((TopCat.toSSet.map (SSet.toTop.map (∂Δ[k + 1].ι))).app m
        ((sSetTopAdj.unit.app (∂Δ[k + 1] : SSet.{u})).app m s))) x
  rw [SimplexCategory.toTopHomeo_symm_naturality_apply, hunit,
    ← ConcreteCategory.comp_apply, ← Functor.map_comp]
  apply congrArg (fun u : (SSet.stdSimplex.obj m.unop : SSet.{u}) ⟶ Δ[k + 1] =>
    SSet.toTop.map u (m.unop.toTopHomeo.symm x))
  ext p f
  rfl

noncomputable def deltaToBoundary {k : ℕ} (i : Fin (k + 2)) :
    (Δ[k] : SSet.{u}) ⟶ ∂Δ[k + 1] :=
  SSet.Subcomplex.lift (SSet.stdSimplex.δ i) (by
    intro m x hx
    rcases hx with ⟨s, rfl⟩
    rw [SSet.mem_boundary_iff_notMem_range]
    refine ⟨i, ?_⟩
    rintro ⟨j, hj⟩
    exact Fin.succAbove_ne i _ hj)

lemma deltaToBoundary_comp_ι {k : ℕ} (i : Fin (k + 2)) :
    deltaToBoundary.{u} i ≫ ∂Δ[k + 1].ι = SSet.stdSimplex.δ i :=
  SSet.Subcomplex.lift_ι _ _

lemma deltaToBoundary_face_agree {k : ℕ} {i j : Fin (k + 2)}
    (x : stdSimplex ℝ (Fin (k + 2))) (hi : x.1 i = 0) (hj : x.1 j = 0) :
    SSet.toTop.map (deltaToBoundary.{u} i) (⦋k⦌.toTopHomeo.symm (stdSimplexDropCoord i ⟨x, hi⟩)) =
    SSet.toTop.map (deltaToBoundary.{u} j) (⦋k⦌.toTopHomeo.symm (stdSimplexDropCoord j ⟨x, hj⟩)) := by
  wlog hij : i < j generalizing i j
  · rcases eq_or_lt_of_le (not_lt.mp hij) with rfl | hji
    · rfl
    · exact (this hj hi hji).symm
  cases k with
  | zero =>
    fin_cases i <;> fin_cases j
    · exact absurd hij (lt_irrefl _)
    · have hsum := x.2.2
      rw [Fin.sum_univ_two] at hsum
      have h0 : x.1 0 = 0 := hi
      have h1 : x.1 1 = 0 := hj
      linarith
    · exact absurd hij (by decide)
    · exact absurd hij (lt_irrefl _)
  | succ k' =>
    let j' : Fin (k' + 2) := j.pred (Fin.ne_zero_of_lt hij)
    let i' : Fin (k' + 2) := i.castPred (Fin.ne_last_of_lt hij)
    have hsucc : i.succAbove j' = j := by
      rw [Fin.succAbove_of_le_castSucc _ _ (by show i.val ≤ j'.val; dsimp [j']; omega)]
      exact Fin.succ_pred j (Fin.ne_zero_of_lt hij)
    have hsucc2 : j.succAbove i' = i := by
      rw [Fin.succAbove_of_castSucc_lt _ _ (by show i'.val < j.val; dsimp [i']; omega)]
      exact Fin.castSucc_castPred i (Fin.ne_last_of_lt hij)
    have hji' : i'.val ≤ j'.val := by
      dsimp [i', j']; omega
    have hj'_zero : (stdSimplexDropCoord i ⟨x, hi⟩).1 j' = 0 := by
      change x.1 (i.succAbove j') = 0; rw [hsucc, hj]
    let x' : stdSimplex ℝ (Fin (k' + 1)) :=
      stdSimplexDropCoord j' ⟨stdSimplexDropCoord i ⟨x, hi⟩, hj'_zero⟩
    have hx_i : stdSimplexDropCoord i ⟨x, hi⟩ = stdSimplex.map j'.succAbove x' :=
      (stdSimplex_map_succAbove_dropCoord j' ⟨stdSimplexDropCoord i ⟨x, hi⟩, hj'_zero⟩).symm
    have hx_j : stdSimplexDropCoord j ⟨x, hj⟩ = stdSimplex.map i'.succAbove x' := by
      have hi'_zero : (stdSimplexDropCoord j ⟨x, hj⟩).1 i' = 0 := by
        change x.1 (j.succAbove i') = 0; rw [hsucc2, hi]
      refine (stdSimplex_map_succAbove_dropCoord i' ⟨stdSimplexDropCoord j ⟨x, hj⟩, hi'_zero⟩).symm.trans ?_
      congr 1; ext l
      change x.1 (j.succAbove (i'.succAbove l)) = x.1 (i.succAbove (j'.succAbove l))
      have hcomm : j.succAbove (i'.succAbove l) = i.succAbove (j'.succAbove l) := by
        have hval : ∀ {m : ℕ} (p : Fin (m + 1)) (q : Fin m),
            (p.succAbove q).val = if q.val < p.val then q.val else q.val + 1 := fun p q => by
          by_cases h : q.val < p.val
          · rw [if_pos h, Fin.succAbove_of_castSucc_lt _ _ h]; rfl
          · rw [if_neg h, Fin.succAbove_of_le_castSucc _ _ (Nat.le_of_not_lt h)]; rfl
        apply Fin.ext
        rw [hval, hval, hval, hval]
        have hi'_val : i'.val = i.val := rfl
        have hj'_val : j'.val = j.val - 1 := Fin.val_pred j _
        rw [hi'_val, hj'_val]
        have hij_val : i.val < j.val := hij
        by_cases h1 : l.val < i.val <;> by_cases h2 : l.val < j.val - 1 <;>
          simp only [h1, h2, ↓reduceIte] <;> split_ifs <;> omega
      rw [hcomm]
    rw [hx_i, hx_j]
    have hnat_j' := SimplexCategory.toTopHomeo_symm_naturality_apply (SimplexCategory.δ j') x'
    have hnat_i' := SimplexCategory.toTopHomeo_symm_naturality_apply (SimplexCategory.δ i') x'
    change SSet.toTop.map (deltaToBoundary.{u} i)
        (⦋k' + 1⦌.toTopHomeo.symm (stdSimplex.map (SimplexCategory.δ j') x')) =
      SSet.toTop.map (deltaToBoundary.{u} j)
        (⦋k' + 1⦌.toTopHomeo.symm (stdSimplex.map (SimplexCategory.δ i') x'))
    rw [hnat_j', hnat_i',
      ← ConcreteCategory.comp_apply, ← ConcreteCategory.comp_apply,
      ← Functor.map_comp, ← Functor.map_comp]
    apply congrArg (fun f : (Δ[k'] : SSet.{u}) ⟶ ∂Δ[k' + 2] =>
      SSet.toTop.map f (⦋k'⦌.toTopHomeo.symm x'))
    rw [← cancel_mono (∂Δ[k' + 2].ι), Category.assoc, Category.assoc,
      deltaToBoundary_comp_ι, deltaToBoundary_comp_ι]
    have hi_eq : i'.castSucc = i := Fin.castSucc_castPred i (Fin.ne_last_of_lt hij)
    have hj_eq : j'.succ = j := Fin.succ_pred j (Fin.ne_zero_of_lt hij)
    rw [← hi_eq, ← hj_eq]
    exact (SSet.stdSimplex.δ_comp_δ (n := k') hji').symm

noncomputable def topBoundaryToBoundary (k : ℕ) :
    TopCat.of (ULift.{u} (topBoundary k)) ⟶ |(∂Δ[k + 1] : SSet.{u})| :=
  TopCat.ofHom
    ⟨fun x =>
      let i := Classical.choose x.down.2
      SSet.toTop.map (deltaToBoundary.{u} i)
        (⦋k⦌.toTopHomeo.symm (stdSimplexDropCoord i ⟨x.down.1, Classical.choose_spec x.down.2⟩)), by
      rw [continuous_iff_isClosed]
      intro s hs
      let f : ULift.{u} (topBoundary k) → |(∂Δ[k + 1] : SSet.{u})| := fun x =>
        let i := Classical.choose x.down.2
        SSet.toTop.map (deltaToBoundary.{u} i)
          (⦋k⦌.toTopHomeo.symm (stdSimplexDropCoord i ⟨x.down.1, Classical.choose_spec x.down.2⟩))
      let F : Fin (k + 2) → Set (ULift.{u} (topBoundary k)) :=
        fun i => {x | x.down.1.1 i = 0}
      have hF_closed : ∀ i, IsClosed (F i) := fun i =>
        isClosed_eq ((continuous_apply i).comp
          (continuous_subtype_val.comp (continuous_subtype_val.comp continuous_uliftDown)))
          continuous_const
      have hunion : f ⁻¹' s = ⋃ i : Fin (k + 2),
          Subtype.val '' ((fun y : F i => SSet.toTop.map (deltaToBoundary.{u} i)
            (⦋k⦌.toTopHomeo.symm (stdSimplexDropCoord i ⟨y.1.down.1, y.2⟩))) ⁻¹' s) := by
        ext x
        simp only [Set.mem_preimage, Set.mem_iUnion, Set.mem_image, Subtype.exists]
        constructor
        · intro hx
          refine ⟨Classical.choose x.down.2, x, Classical.choose_spec x.down.2, ?_, rfl⟩
          exact hx
        · rintro ⟨i, y, hy, hys, rfl⟩
          change SSet.toTop.map (deltaToBoundary.{u} (Classical.choose y.down.2))
            (⦋k⦌.toTopHomeo.symm (stdSimplexDropCoord (Classical.choose y.down.2)
              ⟨y.down.1, Classical.choose_spec y.down.2⟩)) ∈ s
          rw [deltaToBoundary_face_agree y.down.1 (Classical.choose_spec y.down.2) hy]
          exact hys
      rw [hunion]
      refine isClosed_iUnion_of_finite (fun i => ?_)
      refine (hF_closed i).isClosedEmbedding_subtypeVal.isClosedMap _ ?_
      refine hs.preimage ?_
      exact (SSet.toTop.map (deltaToBoundary.{u} i)).hom.continuous.comp
        (⦋k⦌.toTopHomeo.symm.continuous.comp
          ((continuous_stdSimplexDropCoord i).comp
            (Continuous.subtype_mk
              (continuous_subtype_val.comp (continuous_uliftDown.comp continuous_subtype_val)) _)))⟩

lemma boundaryToTopBoundary_comp_inv (k : ℕ) :
    topBoundaryToBoundary.{u} k ≫ boundaryToTopBoundary.{u} k = 𝟙 _ := by
  apply ConcreteCategory.hom_ext
  intro x
  let i := Classical.choose x.down.2
  have hi : x.down.1.1 i = 0 := Classical.choose_spec x.down.2
  apply ULift.down_injective
  apply Subtype.ext
  apply ⦋k + 1⦌.toTopHomeo.symm.injective
  have h1 := ConcreteCategory.congr_hom (boundaryToTopBoundary_comp_incl.{u} k)
    (topBoundaryToBoundary.{u} k x)
  change ⦋k + 1⦌.toTopHomeo.symm ((boundaryToTopBoundary.{u} k (topBoundaryToBoundary.{u} k x)).down.1) =
    SSet.toTop.map (∂Δ[k + 1].ι) (topBoundaryToBoundary.{u} k x) at h1
  simp only [ConcreteCategory.comp_apply, ConcreteCategory.id_apply]
  rw [h1]
  change SSet.toTop.map (∂Δ[k + 1].ι)
      (SSet.toTop.map (deltaToBoundary.{u} i)
        (⦋k⦌.toTopHomeo.symm (stdSimplexDropCoord i ⟨x.down.1, hi⟩))) = _
  rw [← ConcreteCategory.comp_apply, ← Functor.map_comp, deltaToBoundary_comp_ι]
  exact (SimplexCategory.toTopHomeo_symm_naturality_apply (SimplexCategory.δ i)
    (stdSimplexDropCoord i ⟨x.down.1, hi⟩)).symm.trans
    (congrArg ⦋k + 1⦌.toTopHomeo.symm (stdSimplex_map_succAbove_dropCoord i ⟨x.down.1, hi⟩))

lemma boundaryToTopBoundary_inv_comp (k : ℕ) :
    boundaryToTopBoundary.{u} k ≫ topBoundaryToBoundary.{u} k = 𝟙 _ := by
  apply (sSetTopAdj.homEquiv _ _).injective
  ext m s
  apply (|(∂Δ[k + 1] : SSet.{u})|.toSSetObjEquiv m).injective
  ext x
  obtain ⟨i, hi⟩ := (SSet.mem_boundary_iff_notMem_range s.1).mp s.2
  have hfac : ∃ g : m.unop ⟶ ⦋k⦌, g ≫ SimplexCategory.δ i = SSet.stdSimplex.objEquiv s.1 := by
    have hi' : ∀ l : Fin (m.unop.len + 1), (SSet.stdSimplex.objEquiv s.1) l ≠ i :=
      fun l h => hi ⟨l, h⟩
    refine ⟨SimplexCategory.Hom.mk
      { toFun := fun l => (Fin.exists_succAbove_eq (hi' l)).choose
        monotone' := fun a b hab => by
          have ha := (Fin.exists_succAbove_eq (hi' a)).choose_spec
          have hb := (Fin.exists_succAbove_eq (hi' b)).choose_spec
          rw [← Fin.succAbove_le_succAbove_iff (p := i), ha, hb]
          exact (SSet.stdSimplex.objEquiv s.1).toOrderHom.monotone hab }, ?_⟩
    apply SimplexCategory.Hom.ext
    ext l
    exact congrArg Fin.val (Fin.exists_succAbove_eq (hi' l)).choose_spec
  obtain ⟨g, hg⟩ := hfac
  have hcomp : stdSimplex.map (SSet.stdSimplex.objEquiv s.1) x =
      stdSimplex.map i.succAbove (stdSimplex.map g x) := by
    rw [← hg]
    exact (stdSimplex.map_comp_apply (⇑(ConcreteCategory.hom g)) i.succAbove x).symm
  have hzero : (stdSimplex.map (SSet.stdSimplex.objEquiv s.1) x).1 i = 0 := by
    rw [hcomp]
    change (FunOnFinite.linearMap ℝ ℝ i.succAbove (stdSimplex.map g x).1) i = 0
    rw [FunOnFinite.linearMap_apply_apply]
    apply Finset.sum_eq_zero
    intro l hl
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hl
    exact absurd hl (Fin.succAbove_ne i l)
  have hdrop : stdSimplexDropCoord i ⟨stdSimplex.map (SSet.stdSimplex.objEquiv s.1) x, hzero⟩ =
      stdSimplex.map g x := by
    ext l
    change (stdSimplex.map (SSet.stdSimplex.objEquiv s.1) x).1 (i.succAbove l) =
      (stdSimplex.map g x).1 l
    rw [hcomp]
    change (FunOnFinite.linearMap ℝ ℝ i.succAbove (stdSimplex.map g x).1) (i.succAbove l) =
      (stdSimplex.map g x).1 l
    rw [FunOnFinite.linearMap_apply_apply, Finset.sum_eq_single l]
    · intro l' hl' hne
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hl'
      exact absurd (Fin.succAbove_right_injective hl') hne
    · intro hl
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_true_eq_false] at hl
  simp only [Adjunction.homEquiv_naturality_right, boundaryToTopBoundary, Equiv.apply_symm_apply]
  have hunit : (|(∂Δ[k + 1] : SSet.{u})|.toSSetObjEquiv m
      ((sSetTopAdj.unit.app (∂Δ[k + 1] : SSet.{u})).app m s)) x =
      SSet.toTop.map (SSet.yonedaEquiv.symm s) (m.unop.toTopHomeo.symm x) := by
    have h1 := sSetTopAdj_unit_app_app_down (∂Δ[k + 1] : SSet.{u}) m s
    change ConcreteCategory.hom (((sSetTopAdj.unit.app (∂Δ[k + 1] : SSet.{u})).app m s).down :
        SimplexCategory.toTop.obj m.unop ⟶ |(∂Δ[k + 1] : SSet.{u})|) (ULift.up x) = _
    rw [h1]
    rfl
  change topBoundaryToBoundary.{u} k
      (ULift.up ⟨stdSimplex.map (SSet.stdSimplex.objEquiv s.1) x,
        stdSimplex_map_face_mem_boundary s x⟩) =
    (|(∂Δ[k + 1] : SSet.{u})|.toSSetObjEquiv m
      ((sSetTopAdj.unit.app (∂Δ[k + 1] : SSet.{u})).app m s)) x
  rw [hunit]
  change SSet.toTop.map (deltaToBoundary.{u} _)
      (⦋k⦌.toTopHomeo.symm (stdSimplexDropCoord _ ⟨_, _⟩)) =
    SSet.toTop.map (SSet.yonedaEquiv.symm s) (m.unop.toTopHomeo.symm x)
  rw [deltaToBoundary_face_agree _ _ hzero, hdrop,
    SimplexCategory.toTopHomeo_symm_naturality_apply,
    ← ConcreteCategory.comp_apply, ← Functor.map_comp]
  apply congrArg (fun u : (SSet.stdSimplex.obj m.unop : SSet.{u}) ⟶ ∂Δ[k + 1] =>
    SSet.toTop.map u (m.unop.toTopHomeo.symm x))
  rw [← cancel_mono (∂Δ[k + 1].ι), Category.assoc, deltaToBoundary_comp_ι]
  have hlhs : SSet.stdSimplex.map g ≫ SSet.stdSimplex.δ i =
      SSet.stdSimplex.map (SSet.stdSimplex.objEquiv s.1) := by
    rw [← hg]
    exact (SSet.stdSimplex.map_comp g (SimplexCategory.δ i)).symm
  rw [hlhs]
  apply SSet.yonedaEquiv.injective
  rw [SSet.yonedaEquiv_comp, Equiv.apply_symm_apply]
  apply SSet.stdSimplex.objEquiv.injective
  change (𝟙 m.unop ≫ SSet.stdSimplex.objEquiv s.1) = SSet.stdSimplex.objEquiv s.1
  exact Category.id_comp _

noncomputable def radialLambda {k : ℕ} (x : stdSimplex ℝ (Fin (k + 2))) (t : I) : ℝ :=
  max (1 - (t : ℝ) / 2)
    (1 - ((k + 2 : ℕ) : ℝ) * Finset.univ.inf' Finset.univ_nonempty x.1)

lemma continuous_finset_inf' {α ι : Type*} [TopologicalSpace α] (s : Finset ι) (hs : s.Nonempty)
    (f : ι → α → ℝ) (hf : ∀ i ∈ s, Continuous (f i)) :
    Continuous (fun a => s.inf' hs (fun i => f i a)) := by
  induction s using Finset.cons_induction with
  | empty => exact absurd hs Finset.not_nonempty_empty
  | cons a s ha ih =>
    rcases s.eq_empty_or_nonempty with rfl | hs'
    · simpa using hf a (Finset.mem_cons_self a ∅)
    · have heq : (fun x => (Finset.cons a s ha).inf' hs (fun i => f i x)) =
          fun x => min (f a x) (s.inf' hs' (fun i => f i x)) := by
        funext x
        exact Finset.inf'_cons hs' _
      rw [heq]
      exact (hf a (Finset.mem_cons_self a s)).min
        (ih hs' (fun i hi => hf i (Finset.mem_cons_of_mem hi)))

lemma continuous_radialLambda {k : ℕ} :
    Continuous (fun p : I × stdSimplex ℝ (Fin (k + 2)) => radialLambda p.2 p.1) := by
  unfold radialLambda
  refine Continuous.max ?_ ?_
  · exact continuous_const.sub ((continuous_subtype_val.comp continuous_fst).div_const 2)
  · refine continuous_const.sub (continuous_const.mul ?_)
    refine continuous_finset_inf' _ _ (fun i (p : I × stdSimplex ℝ (Fin (k + 2))) => p.2.1 i) (fun i _ => ?_)
    exact (continuous_apply i).comp (continuous_subtype_val.comp continuous_snd)

lemma radialLambda_ge_half {k : ℕ} (x : stdSimplex ℝ (Fin (k + 2))) (t : I) :
    1 / 2 ≤ radialLambda x t := by
  have ht : (t : ℝ) ≤ 1 := t.2.2
  exact le_trans (by linarith) (le_max_left _ _)

lemma radialLambda_le_one {k : ℕ} (x : stdSimplex ℝ (Fin (k + 2))) (t : I) :
    radialLambda x t ≤ 1 := by
  apply max_le
  · have ht : (0 : ℝ) ≤ (t : ℝ) := t.2.1; linarith
  · have hinf : 0 ≤ Finset.univ.inf' Finset.univ_nonempty x.1 :=
      Finset.le_inf' _ _ (fun i _ => x.2.1 i)
    have hk : (0 : ℝ) ≤ ((k + 2 : ℕ) : ℝ) := Nat.cast_nonneg _
    nlinarith

noncomputable def radialRetractX {k : ℕ} (x : stdSimplex ℝ (Fin (k + 2))) (t : I) :
    stdSimplex ℝ (Fin (k + 2)) :=
  let b : ℝ := 1 / ((k + 2 : ℕ) : ℝ)
  let lam := radialLambda x t
  ⟨fun i => b + (x.1 i - b) / lam,
   fun i => by
     have hlam_pos : 0 < lam := lt_of_lt_of_le (by norm_num) (radialLambda_ge_half x t)
     have hk_pos : (0 : ℝ) < ((k + 2 : ℕ) : ℝ) := by positivity
     have hinf_le : Finset.univ.inf' Finset.univ_nonempty x.1 ≤ x.1 i :=
       Finset.inf'_le x.1 (Finset.mem_univ i)
     have hlam_ge : 1 - ((k + 2 : ℕ) : ℝ) * x.1 i ≤ lam :=
       le_trans (by nlinarith) (le_max_right _ _)
     dsimp only
     rw [add_div_eq_mul_add_div _ _ (ne_of_gt hlam_pos)]
     refine div_nonneg ?_ (le_of_lt hlam_pos)
     have hb_mul : ((k + 2 : ℕ) : ℝ) * b = 1 := mul_one_div_cancel (ne_of_gt hk_pos)
     have hmul : b * (1 - ((k + 2 : ℕ) : ℝ) * x.1 i) ≤ b * lam :=
       mul_le_mul_of_nonneg_left hlam_ge (by positivity)
     have hsimp : b * (1 - ((k + 2 : ℕ) : ℝ) * x.1 i) = b - x.1 i := by
       rw [mul_sub, mul_one, ← mul_assoc, mul_comm b, hb_mul, one_mul]
     linarith,
   by
     have hlam_pos : 0 < lam := lt_of_lt_of_le (by norm_num) (radialLambda_ge_half x t)
     have hk_pos : (0 : ℝ) < ((k + 2 : ℕ) : ℝ) := by positivity
     simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
       nsmul_eq_mul, ← Finset.sum_div, Finset.sum_sub_distrib]
     have h1 : ((k + 2 : ℕ) : ℝ) * b = 1 := mul_one_div_cancel (ne_of_gt hk_pos)
     rw [h1, x.2.2, sub_self, zero_div, add_zero]⟩

noncomputable def radialRetractT {k : ℕ} (x : stdSimplex ℝ (Fin (k + 2))) (t : I) : I :=
  let lam := radialLambda x t
  ⟨2 - (2 - (t : ℝ)) / lam, by
     have hlam_pos : 0 < lam := lt_of_lt_of_le (by norm_num) (radialLambda_ge_half x t)
     have hlam_ge : 1 - (t : ℝ) / 2 ≤ lam := le_max_left _ _
     have hdiv : (2 - (t : ℝ)) / lam ≤ 2 := by
       rw [div_le_iff₀ hlam_pos]; linarith
     linarith,
   by
     have hlam_pos : 0 < lam := lt_of_lt_of_le (by norm_num) (radialLambda_ge_half x t)
     have hlam_le : lam ≤ 1 := radialLambda_le_one x t
     have ht : (t : ℝ) ≤ 1 := t.2.2
     have hdiv : 2 - (t : ℝ) ≤ (2 - (t : ℝ)) / lam := by
       rw [le_div_iff₀ hlam_pos]; nlinarith
     linarith⟩

lemma continuous_radialRetractX {k : ℕ} :
    Continuous (fun p : I × stdSimplex ℝ (Fin (k + 2)) => radialRetractX p.2 p.1) := by
  refine Continuous.subtype_mk (continuous_pi (fun i => ?_)) _
  refine continuous_const.add (Continuous.div ?_ continuous_radialLambda (fun p =>
    ne_of_gt (lt_of_lt_of_le (by norm_num) (radialLambda_ge_half p.2 p.1))))
  exact ((continuous_apply i).comp (continuous_subtype_val.comp continuous_snd)).sub continuous_const

lemma continuous_radialRetractT {k : ℕ} :
    Continuous (fun p : I × stdSimplex ℝ (Fin (k + 2)) => radialRetractT p.2 p.1) := by
  refine Continuous.subtype_mk (continuous_const.sub (Continuous.div ?_ continuous_radialLambda
    (fun p => ne_of_gt (lt_of_lt_of_le (by norm_num) (radialLambda_ge_half p.2 p.1))))) _
  exact continuous_const.sub (continuous_subtype_val.comp continuous_fst)

lemma hasHEP_boundary_incl (d : ℕ) : HasHEP (SSet.toTop.map (∂Δ[d].ι : (∂Δ[d] : SSet.{u}) ⟶ Δ[d])) := by
  cases d with
  | zero =>
    rw [hasHEP_iff_extend]
    intro Z f H _
    refine ⟨⟨fun p => f p.2, f.hom.continuous.comp continuous_snd⟩, fun _ => rfl, fun t a => ?_⟩
    exfalso
    have hbot : (∂Δ[0] : (Δ[0] : SSet.{u}).Subcomplex) = ⊥ := SSet.boundary_zero
    have hemp : IsEmpty |(∂Δ[0] : SSet.{u})| := by
      refine ⟨fun x => ?_⟩
      let c : |(∂Δ[0] : SSet.{u})| ⟶ TopCat.of PEmpty.{u + 1} :=
        (sSetTopAdj.homEquiv _ _).symm
          { app := fun m => ↾fun s => by
              exfalso
              obtain ⟨s, hs⟩ := s
              rw [hbot] at hs
              exact hs
            naturality := fun {m₁ m₂} _ => by
              apply ConcreteCategory.hom_ext
              intro s
              obtain ⟨s, hs⟩ := s
              rw [hbot] at hs
              exact False.elim hs }
      exact (c x).elim
    exact hemp.false a
  | succ k =>
    let eB : |(∂Δ[k + 1] : SSet.{u})| ≅ TopCat.of (ULift.{u} (topBoundary k)) :=
      { hom := boundaryToTopBoundary.{u} k
        inv := topBoundaryToBoundary.{u} k
        hom_inv_id := boundaryToTopBoundary_inv_comp.{u} k
        inv_hom_id := boundaryToTopBoundary_comp_inv.{u} k }
    let eD : |(Δ[k + 1] : SSet.{u})| ≅ TopCat.of (ULift.{u} (stdSimplex ℝ (Fin (k + 2)))) :=
      TopCat.isoOfHomeo (⦋k + 1⦌.toTopHomeo.trans Homeomorph.ulift.symm)
    let j : TopCat.of (ULift.{u} (topBoundary k)) ⟶
        TopCat.of (ULift.{u} (stdSimplex ℝ (Fin (k + 2)))) :=
      TopCat.ofHom ⟨fun x => ULift.up x.down.1,
        continuous_uliftUp.comp (continuous_subtype_val.comp continuous_uliftDown)⟩
    have hcomm : SSet.toTop.map (∂Δ[k + 1].ι) ≫ eD.hom = eB.hom ≫ j := by
      rw [← boundaryToTopBoundary_comp_incl.{u} k, Category.assoc]
      congr 1
      ext x i
      change (⦋k + 1⦌.toTopHomeo (⦋k + 1⦌.toTopHomeo.symm x.down.1)).1 i = x.down.1.1 i
      simp
    refine HasHEP.of_arrow_iso (i := j) eB.symm eD.symm (by
      change j ≫ eD.inv = eB.inv ≫ SSet.toTop.map (∂Δ[k + 1].ι)
      rw [Iso.comp_inv_eq, Category.assoc, hcomm, Iso.inv_hom_id_assoc]) ?_
    rw [hasHEP_iff_extend]
    intro Z f H hH
    let g1 : I × stdSimplex ℝ (Fin (k + 2)) → ℝ :=
      fun p => 1 - ((k + 2 : ℕ) : ℝ) * Finset.univ.inf' Finset.univ_nonempty p.2.1
    let g2 : I × stdSimplex ℝ (Fin (k + 2)) → ℝ :=
      fun p => 1 - (p.1 : ℝ) / 2
    have hg1_cont : Continuous g1 :=
      continuous_const.sub (continuous_const.mul (continuous_finset_inf' _ _
        (fun i (p : I × stdSimplex ℝ (Fin (k + 2))) => p.2.1 i)
        (fun i _ => (continuous_apply i).comp (continuous_subtype_val.comp continuous_snd))))
    have hg2_cont : Continuous g2 :=
      continuous_const.sub ((continuous_subtype_val.comp continuous_fst).div_const 2)
    have hmem_bdry : ∀ p : I × stdSimplex ℝ (Fin (k + 2)), g2 p ≤ g1 p →
        ∃ i, (radialRetractX p.2 p.1).1 i = 0 := by
      intro p hle
      obtain ⟨i, _, hi⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty p.2.1
      refine ⟨i, ?_⟩
      have hlam : radialLambda p.2 p.1 = g1 p := max_eq_right hle
      change 1 / ((k + 2 : ℕ) : ℝ) + (p.2.1 i - 1 / ((k + 2 : ℕ) : ℝ)) / radialLambda p.2 p.1 = 0
      rw [hlam]
      have hk_pos : (0 : ℝ) < ((k + 2 : ℕ) : ℝ) := by positivity
      have hlam_pos : 0 < g1 p := by
        rw [← hlam]; exact lt_of_lt_of_le (by norm_num) (radialLambda_ge_half p.2 p.1)
      dsimp only [g1] at *
      rw [← hi]
      field_simp [ne_of_gt hk_pos, ne_of_gt hlam_pos]
      ring
    have ht_zero : ∀ p : I × stdSimplex ℝ (Fin (k + 2)), g1 p ≤ g2 p →
        radialRetractT p.2 p.1 = 0 := by
      intro p hle
      ext
      have hlam : radialLambda p.2 p.1 = g2 p := max_eq_left hle
      change 2 - (2 - (p.1 : ℝ)) / radialLambda p.2 p.1 = ((0 : I) : ℝ)
      rw [hlam]
      have hlam_pos : 0 < g2 p := by
        rw [← hlam]; exact lt_of_lt_of_le (by norm_num) (radialLambda_ge_half p.2 p.1)
      dsimp only [g2] at *
      have h0 : ((0 : I) : ℝ) = 0 := rfl
      have h2 : 2 - (p.1 : ℝ) ≠ 0 := by linarith
      rw [h0]
      field_simp [ne_of_gt hlam_pos, h2]
      ring
    let H'fun : I × ULift.{u} (stdSimplex ℝ (Fin (k + 2))) → Z := fun p =>
      if h : g1 (p.1, p.2.down) ≤ g2 (p.1, p.2.down) then
        f (ULift.up (radialRetractX p.2.down p.1))
      else
        H (radialRetractT p.2.down p.1,
          ULift.up (⟨radialRetractX p.2.down p.1, hmem_bdry (p.1, p.2.down) (le_of_not_ge h)⟩ : topBoundary k))
    have hH'_cont : Continuous H'fun := by
      let S1 : Set (I × ULift.{u} (stdSimplex ℝ (Fin (k + 2)))) :=
        {p | g1 (p.1, p.2.down) ≤ g2 (p.1, p.2.down)}
      let S2 : Set (I × ULift.{u} (stdSimplex ℝ (Fin (k + 2)))) :=
        {p | g2 (p.1, p.2.down) ≤ g1 (p.1, p.2.down)}
      have hS1 : IsClosed S1 := isClosed_le
        (hg1_cont.comp (continuous_fst.prodMk (continuous_uliftDown.comp continuous_snd)))
        (hg2_cont.comp (continuous_fst.prodMk (continuous_uliftDown.comp continuous_snd)))
      have hS2 : IsClosed S2 := isClosed_le
        (hg2_cont.comp (continuous_fst.prodMk (continuous_uliftDown.comp continuous_snd)))
        (hg1_cont.comp (continuous_fst.prodMk (continuous_uliftDown.comp continuous_snd)))
      rw [continuous_iff_isClosed]
      intro s hs
      have hunion : H'fun ⁻¹' s =
          (Subtype.val '' ((fun q : S1 =>
            f (ULift.up (radialRetractX q.1.2.down q.1.1))) ⁻¹' s)) ∪
          (Subtype.val '' ((fun q : S2 =>
            H (radialRetractT q.1.2.down q.1.1,
              ULift.up (⟨radialRetractX q.1.2.down q.1.1,
                hmem_bdry (q.1.1, q.1.2.down) q.2⟩ : topBoundary k))) ⁻¹' s)) := by
        ext p
        simp only [Set.mem_preimage, Set.mem_union, Set.mem_image, Subtype.exists]
        constructor
        · intro hp
          by_cases h : g1 (p.1, p.2.down) ≤ g2 (p.1, p.2.down)
          · left; refine ⟨p, h, ?_, rfl⟩
            simpa [H'fun, h] using hp
          · right; refine ⟨p, le_of_not_ge h, ?_, rfl⟩
            simpa [H'fun, h] using hp
        · rintro (⟨q, hq, hqs, rfl⟩ | ⟨q, hq, hqs, rfl⟩)
          · have hq' : g1 (q.1, q.2.down) ≤ g2 (q.1, q.2.down) := hq
            dsimp only [H'fun]
            rw [dif_pos hq']
            exact hqs
          · by_cases h : g1 (q.1, q.2.down) ≤ g2 (q.1, q.2.down)
            · have ht0 := ht_zero (q.1, q.2.down) h
              rw [ht0, hH] at hqs
              dsimp only [H'fun]
              rw [dif_pos h]
              exact hqs
            · dsimp only [H'fun]
              rw [dif_neg h]
              exact hqs
      rw [hunion]
      refine IsClosed.union
        (hS1.isClosedEmbedding_subtypeVal.isClosedMap _ (hs.preimage ?_))
        (hS2.isClosedEmbedding_subtypeVal.isClosedMap _ (hs.preimage ?_))
      · exact f.hom.continuous.comp (continuous_uliftUp.comp
          (continuous_radialRetractX.comp
            ((continuous_fst.comp continuous_subtype_val).prodMk
              (continuous_uliftDown.comp (continuous_snd.comp continuous_subtype_val)))))
      · refine H.continuous.comp (Continuous.prodMk ?_ ?_)
        · exact continuous_radialRetractT.comp
            ((continuous_fst.comp continuous_subtype_val).prodMk
              (continuous_uliftDown.comp (continuous_snd.comp continuous_subtype_val)))
        · exact continuous_uliftUp.comp (Continuous.subtype_mk
            (continuous_radialRetractX.comp
              ((continuous_fst.comp continuous_subtype_val).prodMk
                (continuous_uliftDown.comp (continuous_snd.comp continuous_subtype_val)))) _)
    refine ⟨⟨H'fun, hH'_cont⟩, ?_, ?_⟩
    · intro b
      have hg2 : g2 (0, b.down) = 1 := by dsimp [g2]; norm_num
      have hle : g1 (0, b.down) ≤ g2 (0, b.down) := by
        rw [hg2]
        have hinf : 0 ≤ Finset.univ.inf' Finset.univ_nonempty b.down.1 :=
          Finset.le_inf' _ _ (fun i _ => b.down.2.1 i)
        have hk : (0 : ℝ) ≤ ((k + 2 : ℕ) : ℝ) := Nat.cast_nonneg _
        dsimp [g1]; nlinarith
      have hlam : radialLambda b.down 0 = 1 := by
        unfold radialLambda; rw [max_eq_left hle]; exact hg2
      have hrx : radialRetractX b.down 0 = b.down := by
        ext i
        change 1 / ((k + 2 : ℕ) : ℝ) + (b.down.1 i - 1 / ((k + 2 : ℕ) : ℝ)) / radialLambda b.down 0 =
          b.down.1 i
        rw [hlam]; ring
      change H'fun (0, b) = f b
      simp only [H'fun, hle, ↓reduceDIte, hrx]
    · intro t a
      have hinf0 : Finset.univ.inf' Finset.univ_nonempty a.down.1.1 = 0 := by
        apply le_antisymm
        · obtain ⟨i, hi⟩ := a.down.2
          exact le_trans (Finset.inf'_le a.down.1.1 (Finset.mem_univ i)) (le_of_eq hi)
        · exact Finset.le_inf' _ _ (fun i _ => a.down.1.2.1 i)
      have hg1 : g1 (t, a.down.1) = 1 := by dsimp [g1]; rw [hinf0]; ring
      have hge : g2 (t, a.down.1) ≤ g1 (t, a.down.1) := by
        rw [hg1]; have ht : (0 : ℝ) ≤ (t : ℝ) := t.2.1; dsimp [g2]; linarith
      have hlam : radialLambda a.down.1 t = 1 := by
        unfold radialLambda; rw [max_eq_right hge]; exact hg1
      have hrx : radialRetractX a.down.1 t = a.down.1 := by
        ext i
        change 1 / ((k + 2 : ℕ) : ℝ) + (a.down.1.1 i - 1 / ((k + 2 : ℕ) : ℝ)) / radialLambda a.down.1 t =
          a.down.1.1 i
        rw [hlam]; ring
      have hrt : radialRetractT a.down.1 t = t := by
        ext
        change 2 - (2 - (t : ℝ)) / radialLambda a.down.1 t = (t : ℝ)
        rw [hlam]; ring
      change H'fun (t, ULift.up a.down.1) = H (t, a)
      by_cases hle : g1 (t, a.down.1) ≤ g2 (t, a.down.1)
      · have ht0 : t = 0 := by
          ext; rw [hg1] at hle; dsimp [g2] at hle
          have ht : (0 : ℝ) ≤ (t : ℝ) := t.2.1
          have h0 : ((0 : I) : ℝ) = 0 := rfl
          linarith
        simp only [H'fun, hle, ↓reduceDIte, hrx]
        rw [ht0]
        exact (hH a).symm
      · simp only [H'fun, hle, ↓reduceDIte, hrt]
        congr 1
        exact Prod.ext rfl (ULift.down_injective (Subtype.ext hrx))

lemma hasHEP_toTop_map_of_mono {X Y : SSet.{u}} (i : X ⟶ Y) [Mono i] :
    HasHEP (SSet.toTop.map i) := by
  let c := SSet.relativeCellComplexOfMono i
  have hstep : ∀ d : ℕ, HasHEP (SSet.toTop.map (c.F.map (homOfLE (Nat.le_succ d)))) := by
    intro d
    let ac := c.attachCells d (by simp)
    have hpo : IsPushout (SSet.toTop.map ac.g₁) (SSet.toTop.map ac.m)
        (SSet.toTop.map (c.F.map (homOfLE (Nat.le_succ d)))) (SSet.toTop.map ac.g₂) :=
      ac.isPushout.map SSet.toTop
    have hcop_hep : HasHEP (SSet.toTop.map ac.m) := by
      have hm_iso : HasHEP (Limits.Sigma.map (fun _ : ac.ι => SSet.toTop.map (∂Δ[d].ι))) :=
        HasHEP.of_coproduct _ (fun _ => hasHEP_boundary_incl d)
      let hcol1 : IsColimit (SSet.toTop.mapCocone ac.cofan₁) :=
        isColimitOfPreserves SSet.toTop ac.isColimit₁
      let hcol2 : IsColimit (SSet.toTop.mapCocone ac.cofan₂) :=
        isColimitOfPreserves SSet.toTop ac.isColimit₂
      let F1 : ac.ι → TopCat.{u} := fun _ => SSet.toTop.obj (∂Δ[d] : SSet.{u})
      let F2 : ac.ι → TopCat.{u} := fun _ => SSet.toTop.obj (Δ[d] : SSet.{u})
      let coc1 : Cocone (Discrete.functor (fun _ : ac.ι => (∂Δ[d] : SSet.{u})) ⋙ SSet.toTop) :=
        { pt := ∐ F1, ι := Discrete.natTrans (fun x => Sigma.ι F1 x.as) }
      let coc2 : Cocone (Discrete.functor (fun _ : ac.ι => (Δ[d] : SSet.{u})) ⋙ SSet.toTop) :=
        { pt := ∐ F2, ι := Discrete.natTrans (fun x => Sigma.ι F2 x.as) }
      let e1 : (∐ F1) ≅ SSet.toTop.obj ac.cofan₁.pt :=
        { hom := Sigma.desc (f := F1) (fun j => SSet.toTop.map (ac.cofan₁.inj j))
          inv := hcol1.desc coc1
          hom_inv_id := by
            apply Sigma.hom_ext; intro j
            rw [Category.comp_id, ← Category.assoc, Sigma.ι_desc]
            exact hcol1.fac coc1 ⟨j⟩
          inv_hom_id := by
            refine hcol1.hom_ext (fun ⟨j⟩ => ?_)
            rw [← Category.assoc, hcol1.fac coc1 ⟨j⟩]
            exact (Sigma.ι_desc _ j).trans (Category.comp_id _).symm }
      let e2 : (∐ F2) ≅ SSet.toTop.obj ac.cofan₂.pt :=
        { hom := Sigma.desc (f := F2) (fun j => SSet.toTop.map (ac.cofan₂.inj j))
          inv := hcol2.desc coc2
          hom_inv_id := by
            apply Sigma.hom_ext; intro j
            rw [Category.comp_id, ← Category.assoc, Sigma.ι_desc]
            exact hcol2.fac coc2 ⟨j⟩
          inv_hom_id := by
            refine hcol2.hom_ext (fun ⟨j⟩ => ?_)
            rw [← Category.assoc, hcol2.fac coc2 ⟨j⟩]
            exact (Sigma.ι_desc _ j).trans (Category.comp_id _).symm }
      refine HasHEP.of_arrow_iso e1 e2 ?_ hm_iso
      apply Sigma.hom_ext
      intro j
      dsimp only [e1, e2]
      rw [← Category.assoc, Sigma.ι_map, Category.assoc, Sigma.ι_desc,
        ← Category.assoc, Sigma.ι_desc, ← Functor.map_comp, ← Functor.map_comp]
      congr 1
      exact (ac.hm j).symm
    exact HasHEP.of_isPushout hpo.flip hcop_hep
  have hcolim := HasHEP.of_nat_colimit (c.F ⋙ SSet.toTop)
    (SSet.toTop.mapCocone { pt := Y, ι := c.incl })
    (isColimitOfPreserves SSet.toTop c.isColimit) hstep
  refine HasHEP.of_arrow_iso (SSet.toTop.mapIso c.isoBot) (Iso.refl _) ?_ hcolim
  simp only [Iso.refl_hom, Category.comp_id, Functor.mapIso_hom, ← Functor.map_comp]
  change SSet.toTop.map (c.incl.app 0) = SSet.toTop.map (c.isoBot.hom ≫ i)
  congr 1
  exact ((Iso.eq_inv_comp c.isoBot).mp c.fac.symm).symm

end HEP

/-!
### Section 3: Brown's Gluing Theorem for Homotopy Equivalences
-/

section GluingTheorem

def IsHtpyEquiv {X Y : TopCat.{u}} (f : X ⟶ Y) : Prop :=
  ∃ g : Y ⟶ X,
    Nonempty (ContinuousMap.Homotopy (f ≫ g).hom (ContinuousMap.id X)) ∧
    Nonempty (ContinuousMap.Homotopy (g ≫ f).hom (ContinuousMap.id Y))

lemma isHtpyEquiv_iff_nonempty {X Y : TopCat.{u}} (f : X ⟶ Y) :
    IsHtpyEquiv f ↔ Nonempty {e : ContinuousMap.HomotopyEquiv X Y // e.toFun = f.hom} := by
  constructor
  · rintro ⟨g, ⟨H⟩, ⟨K⟩⟩
    exact ⟨⟨⟨f.hom, g.hom, ⟨H⟩, ⟨K⟩⟩, rfl⟩⟩
  · rintro ⟨⟨e, he⟩⟩
    refine ⟨TopCat.ofHom e.invFun, ?_, ?_⟩
    · change Nonempty ((e.invFun.comp f.hom).Homotopy (ContinuousMap.id X))
      rw [← he]; exact e.left_inv
    · change Nonempty ((f.hom.comp e.invFun).Homotopy (ContinuousMap.id Y))
      rw [← he]; exact e.right_inv

lemma weakHomotopyEquivalence_of_isHtpyEquiv {X Y : TopCat.{u}} {f : X ⟶ Y}
    (hf : IsHtpyEquiv f) : weakHomotopyEquivalence f.hom := by
  obtain ⟨⟨e, he⟩⟩ := (isHtpyEquiv_iff_nonempty f).mp hf
  rw [← he]
  exact weakHomotopyEquivalence_of_homotopyEquiv e

lemma isHtpyEquiv_of_iso {X Y : TopCat.{u}} (e : X ≅ Y) : IsHtpyEquiv e.hom :=
  ⟨e.inv, ⟨by rw [e.hom_inv_id]; exact ContinuousMap.Homotopy.refl _⟩,
   ⟨by rw [e.inv_hom_id]; exact ContinuousMap.Homotopy.refl _⟩⟩

lemma isHtpyEquiv_comp {X Y Z : TopCat.{u}} {f : X ⟶ Y} {g : Y ⟶ Z}
    (hf : IsHtpyEquiv f) (hg : IsHtpyEquiv g) : IsHtpyEquiv (f ≫ g) := by
  obtain ⟨f', ⟨Hf⟩, ⟨Kf⟩⟩ := hf
  obtain ⟨g', ⟨Hg⟩, ⟨Kg⟩⟩ := hg
  refine ⟨g' ≫ f', ⟨?_⟩, ⟨?_⟩⟩
  · exact ContinuousMap.Homotopy.trans
      ⟨⟨fun p => f' (Hg (p.1, f p.2)),
        f'.hom.continuous.comp (Hg.continuous.comp (continuous_fst.prodMk (f.hom.continuous.comp continuous_snd)))⟩,
       fun x => by simp,
       fun x => by simp⟩
      Hf
  · exact ContinuousMap.Homotopy.trans
      ⟨⟨fun p => g (Kf (p.1, g' p.2)),
        g.hom.continuous.comp (Kf.continuous.comp (continuous_fst.prodMk (g'.hom.continuous.comp continuous_snd)))⟩,
       fun z => by simp,
       fun z => by simp⟩
      Kg

lemma isHtpyEquiv_of_homotopy {X Y : TopCat.{u}} {f₁ f₂ : X ⟶ Y}
    (H : ContinuousMap.Homotopy f₁.hom f₂.hom) (hf₁ : IsHtpyEquiv f₁) : IsHtpyEquiv f₂ := by
  obtain ⟨g, ⟨Hg₁⟩, ⟨Hg₂⟩⟩ := hf₁
  refine ⟨g, ⟨?_⟩, ⟨?_⟩⟩
  · exact ContinuousMap.Homotopy.trans
      ⟨⟨fun p => g (H.symm (p.1, p.2)),
        g.hom.continuous.comp H.symm.continuous⟩,
       fun x => by simp,
       fun x => by simp⟩
      Hg₁
  · exact ContinuousMap.Homotopy.trans
      ⟨⟨fun p => H.symm (p.1, g p.2),
        H.symm.continuous.comp (continuous_fst.prodMk (g.hom.continuous.comp continuous_snd))⟩,
       fun y => by simp,
       fun y => by simp⟩
      Hg₂

lemma isHtpyEquiv_of_comp_right {X Y Z : TopCat.{u}} {f : X ⟶ Y} {g : Y ⟶ Z}
    (hf : IsHtpyEquiv f) (hfg : IsHtpyEquiv (f ≫ g)) : IsHtpyEquiv g := by
  obtain ⟨f', ⟨Hf⟩, ⟨Kf⟩⟩ := hf
  have h : IsHtpyEquiv (f' ≫ f ≫ g) := isHtpyEquiv_comp ⟨f, ⟨Kf⟩, ⟨Hf⟩⟩ hfg
  refine isHtpyEquiv_of_homotopy ?_ h
  exact ⟨⟨fun p => g (Kf (p.1, p.2)), g.hom.continuous.comp Kf.continuous⟩,
    fun y => by simp,
    fun y => by simp⟩

lemma isHtpyEquiv_of_comp_left {X Y Z : TopCat.{u}} {f : X ⟶ Y} {g : Y ⟶ Z}
    (hg : IsHtpyEquiv g) (hfg : IsHtpyEquiv (f ≫ g)) : IsHtpyEquiv f := by
  obtain ⟨g', ⟨Hg⟩, ⟨Kg⟩⟩ := hg
  have h : IsHtpyEquiv ((f ≫ g) ≫ g') := isHtpyEquiv_comp hfg ⟨g, ⟨Kg⟩, ⟨Hg⟩⟩
  refine isHtpyEquiv_of_homotopy ?_ h
  exact ⟨⟨fun p => Hg (p.1, f p.2),
    Hg.continuous.comp (continuous_fst.prodMk (f.hom.continuous.comp continuous_snd))⟩,
    fun x => by simp,
    fun x => by simp⟩

lemma isHtpyEquiv_of_left_and_right_inv {X Y : TopCat.{u}} (f : X ⟶ Y)
    (l r : Y ⟶ X)
    (hl : Nonempty (ContinuousMap.Homotopy (f ≫ l).hom (ContinuousMap.id X)))
    (hr : Nonempty (ContinuousMap.Homotopy (r ≫ f).hom (ContinuousMap.id Y))) :
    IsHtpyEquiv f := by
  obtain ⟨Hl⟩ := hl
  obtain ⟨Hr⟩ := hr
  refine ⟨l, ⟨Hl⟩, ⟨?_⟩⟩
  have hlr : ContinuousMap.Homotopy l.hom r.hom :=
    ContinuousMap.Homotopy.trans (f₁ := (r ≫ f ≫ l).hom)
      ⟨⟨fun p => l (Hr.symm (p.1, p.2)), l.hom.continuous.comp Hr.symm.continuous⟩,
       fun y => by simp,
       fun y => by simp⟩
      ⟨⟨fun p => Hl (p.1, r p.2),
        Hl.continuous.comp (continuous_fst.prodMk (r.hom.continuous.comp continuous_snd))⟩,
       fun y => by simp,
       fun y => by simp⟩
  exact ContinuousMap.Homotopy.trans
    ⟨⟨fun p => f (hlr (p.1, p.2)), f.hom.continuous.comp hlr.continuous⟩,
     fun y => by simp,
     fun y => by simp⟩
    Hr

lemma isHtpyEquiv_of_isEmpty {X Y : TopCat.{u}} [IsEmpty X] [IsEmpty Y] (f : X ⟶ Y) :
    IsHtpyEquiv f := by
  let g : Y ⟶ X := TopCat.ofHom ⟨fun y => (IsEmpty.false y).elim, continuous_of_discreteTopology⟩
  refine ⟨g, ⟨⟨⟨fun p => (IsEmpty.false p.2).elim, continuous_of_discreteTopology⟩,
    fun x => (IsEmpty.false x).elim, fun x => (IsEmpty.false x).elim⟩⟩,
    ⟨⟨⟨fun p => (IsEmpty.false p.2).elim, continuous_of_discreteTopology⟩,
    fun y => (IsEmpty.false y).elim, fun y => (IsEmpty.false y).elim⟩⟩⟩

lemma isHtpyEquiv_coproduct {J : Type u} {X Y : J → TopCat.{u}}
    (f : ∀ j, X j ⟶ Y j) (hf : ∀ j, IsHtpyEquiv (f j)) :
    IsHtpyEquiv (Limits.Sigma.map f) := by
  choose g hleft hright using hf
  refine ⟨Limits.Sigma.map g, ⟨?_⟩, ⟨?_⟩⟩
  · let H : ∀ j, ContinuousMap.Homotopy (f j ≫ g j).hom (ContinuousMap.id (X j)) :=
      fun j => Classical.choice (hleft j)
    let φ : (∐ X) ⟶ TopCat.of C(I, (∐ X : TopCat.{u})) :=
      Sigma.desc (fun j => TopCat.ofHom
        (ContinuousMap.curry
          (((Sigma.ι X j).hom.comp (H j).toContinuousMap).comp ContinuousMap.prodSwap)))
    let Hbig : C(I × (∐ X : TopCat.{u}), (∐ X : TopCat.{u})) :=
      (ContinuousMap.uncurry φ.hom).comp ContinuousMap.prodSwap
    refine ⟨Hbig, ?_, ?_⟩
    · intro x
      have h0 : φ ≫ ev0 (∐ X) = Limits.Sigma.map f ≫ Limits.Sigma.map g := by
        apply Sigma.hom_ext
        intro j
        rw [← Category.assoc, Sigma.ι_desc, ← Category.assoc, Sigma.ι_map, Category.assoc, Sigma.ι_map]
        ext a
        change (Sigma.ι X j) ((H j) (0, a)) = (Sigma.ι X j) (g j (f j a))
        rw [(H j).apply_zero]
        rfl
      exact ConcreteCategory.congr_hom h0 x
    · intro x
      have h1 : φ ≫ TopCat.ofHom ⟨fun ψ => ψ 1, continuous_eval_const 1⟩ = 𝟙 (∐ X) := by
        apply Sigma.hom_ext
        intro j
        rw [← Category.assoc, Sigma.ι_desc, Category.comp_id]
        ext a
        change (Sigma.ι X j) ((H j) (1, a)) = (Sigma.ι X j) a
        rw [(H j).apply_one]
        rfl
      exact ConcreteCategory.congr_hom h1 x
  · let K : ∀ j, ContinuousMap.Homotopy (g j ≫ f j).hom (ContinuousMap.id (Y j)) :=
      fun j => Classical.choice (hright j)
    let φ : (∐ Y) ⟶ TopCat.of C(I, (∐ Y : TopCat.{u})) :=
      Sigma.desc (fun j => TopCat.ofHom
        (ContinuousMap.curry
          (((Sigma.ι Y j).hom.comp (K j).toContinuousMap).comp ContinuousMap.prodSwap)))
    let Kbig : C(I × (∐ Y : TopCat.{u}), (∐ Y : TopCat.{u})) :=
      (ContinuousMap.uncurry φ.hom).comp ContinuousMap.prodSwap
    refine ⟨Kbig, ?_, ?_⟩
    · intro y
      have h0 : φ ≫ ev0 (∐ Y) = Limits.Sigma.map g ≫ Limits.Sigma.map f := by
        apply Sigma.hom_ext
        intro j
        rw [← Category.assoc, Sigma.ι_desc, ← Category.assoc, Sigma.ι_map, Category.assoc, Sigma.ι_map]
        ext a
        change (Sigma.ι Y j) ((K j) (0, a)) = (Sigma.ι Y j) (f j (g j a))
        rw [(K j).apply_zero]
        rfl
      exact ConcreteCategory.congr_hom h0 y
    · intro y
      have h1 : φ ≫ TopCat.ofHom ⟨fun ψ => ψ 1, continuous_eval_const 1⟩ = 𝟙 (∐ Y) := by
        apply Sigma.hom_ext
        intro j
        rw [← Category.assoc, Sigma.ι_desc, Category.comp_id]
        ext a
        change (Sigma.ι Y j) ((K j) (1, a)) = (Sigma.ι Y j) a
        rw [(K j).apply_one]
        rfl
      exact ConcreteCategory.congr_hom h1 y

/-- Glue two homotopies on a pushout in `TopCat`. -/
noncomputable def pushoutHomotopy {A B C D Z : TopCat.{u}}
    {i : A ⟶ B} {g : A ⟶ C} {j : B ⟶ D} {k : C ⟶ D}
    (hpo : IsPushout i g j k)
    {f₀ f₁ : D ⟶ Z}
    (HB : ContinuousMap.Homotopy (j ≫ f₀).hom (j ≫ f₁).hom)
    (HC : ContinuousMap.Homotopy (k ≫ f₀).hom (k ≫ f₁).hom)
    (hagree : ∀ t a, HB (t, i a) = HC (t, g a)) :
    ContinuousMap.Homotopy f₀.hom f₁.hom :=
  let φB : B ⟶ TopCat.of C(I, Z) :=
    TopCat.ofHom (ContinuousMap.curry (HB.toContinuousMap.comp ContinuousMap.prodSwap))
  let φC : C ⟶ TopCat.of C(I, Z) :=
    TopCat.ofHom (ContinuousMap.curry (HC.toContinuousMap.comp ContinuousMap.prodSwap))
  have hcomm : i ≫ φB = g ≫ φC := by
    ext a t
    exact hagree t a
  let φD : D ⟶ TopCat.of C(I, Z) := hpo.desc φB φC hcomm
  { toContinuousMap := (ContinuousMap.uncurry φD.hom).comp ContinuousMap.prodSwap
    map_zero_left := fun d => by
      have h0 : φD ≫ ev0 Z = f₀ := by
        refine hpo.hom_ext ?_ ?_
        · rw [hpo.inl_desc_assoc]; ext b; exact HB.map_zero_left b
        · rw [hpo.inr_desc_assoc]; ext c; exact HC.map_zero_left c
      exact ConcreteCategory.congr_hom h0 d
    map_one_left := fun d => by
      have h1 : φD ≫ TopCat.ofHom ⟨fun ψ => ψ 1, continuous_eval_const 1⟩ = f₁ := by
        refine hpo.hom_ext ?_ ?_
        · rw [hpo.inl_desc_assoc]; ext b; exact HB.map_one_left b
        · rw [hpo.inr_desc_assoc]; ext c; exact HC.map_one_left c
      exact ConcreteCategory.congr_hom h1 d }

/-- If `i : A ⟶ B` has HEP, and `R : I × B → Z` is a homotopy from `f₀` to `f₁`
whose restriction to `A` is homotopic rel `{0, 1}` to a constant homotopy `h : A → Z`,
then `f₀` is homotopic to `f₁` rel `A` (constant `h` on `A`). -/
lemma homotopy_rel_of_nullhomotopic_on_subspace {A B Z : TopCat.{u}} {i : A ⟶ B}
    (hi : HasHEP i) {f₀ f₁ : B ⟶ Z} (h : A ⟶ Z)
    (R : ContinuousMap.Homotopy f₀.hom f₁.hom)
    (P : C(I × I × A, Z))
    (hP0 : ∀ t a, P (0, t, a) = R (t, i a))
    (hP1 : ∀ t a, P (1, t, a) = h a)
    (hPt0 : ∀ u a, P (u, 0, a) = h a)
    (hPt1 : ∀ u a, P (u, 1, a) = h a) :
    ∃ H : ContinuousMap.Homotopy f₀.hom f₁.hom, ∀ t a, H (t, i a) = h a := by
  let fB : B ⟶ TopCat.of C(I, Z) :=
    TopCat.ofHom (ContinuousMap.curry (R.toContinuousMap.comp ContinuousMap.prodSwap))
  let PA : C(I × A, TopCat.of C(I, Z)) :=
    ContinuousMap.curry ⟨fun p : (I × A) × I => P (p.1.1, p.2, p.1.2),
      P.continuous.comp
        ((continuous_fst.comp continuous_fst).prodMk
          (continuous_snd.prodMk (continuous_snd.comp continuous_fst)))⟩
  have hPA0 : ∀ a, PA (0, a) = fB (i a) := by
    intro a; ext t; exact hP0 t a
  obtain ⟨P', hP'0, hP'A⟩ := hi.extend fB PA hPA0
  let H1 : ContinuousMap.Homotopy f₀.hom ⟨fun b => (P' (1, b)) 0,
      (continuous_eval_const 0).comp
        (P'.continuous.comp (continuous_const.prodMk continuous_id))⟩ :=
    ⟨⟨fun p => (P' (p.1, p.2)) 0,
      (continuous_eval_const 0).comp P'.continuous⟩,
     fun b => by dsimp only; rw [hP'0 b]; exact R.apply_zero b,
     fun _ => rfl⟩
  let H2 : ContinuousMap.Homotopy
      ⟨fun b => (P' (1, b)) 0,
        (continuous_eval_const 0).comp
          (P'.continuous.comp (continuous_const.prodMk continuous_id))⟩
      ⟨fun b => (P' (1, b)) 1,
        (continuous_eval_const 1).comp
          (P'.continuous.comp (continuous_const.prodMk continuous_id))⟩ :=
    ⟨⟨fun p => (P' (1, p.2)) p.1,
      (ContinuousMap.uncurry (P'.comp (ContinuousMap.prodMk (ContinuousMap.const B 1) (ContinuousMap.id B)))).continuous.comp
        continuous_swap⟩,
     fun _ => rfl,
     fun _ => rfl⟩
  let H3 : ContinuousMap.Homotopy
      ⟨fun b => (P' (1, b)) 1,
        (continuous_eval_const 1).comp
          (P'.continuous.comp (continuous_const.prodMk continuous_id))⟩
      f₁.hom :=
    ⟨⟨fun p => (P' (σ p.1, p.2)) 1,
      (continuous_eval_const 1).comp
        (P'.continuous.comp ((unitInterval.continuous_symm.comp continuous_fst).prodMk continuous_snd))⟩,
     fun _ => by simp,
     fun b => by dsimp only; simp only [unitInterval.symm_one, hP'0 b]; exact R.apply_one b⟩
  refine ⟨(H1.trans H2).trans H3, ?_⟩
  intro t a
  have hH1 : ∀ s, H1 (s, i a) = h a := fun s => by
    change (P' (s, i a)) 0 = h a
    rw [hP'A s a]
    exact hPt0 s a
  have hH2 : ∀ s, H2 (s, i a) = h a := fun s => by
    change (P' (1, i a)) s = h a
    rw [hP'A 1 a]
    exact hP1 s a
  have hH3 : ∀ s, H3 (s, i a) = h a := fun s => by
    change (P' (σ s, i a)) 1 = h a
    rw [hP'A (σ s) a]
    exact hPt1 (σ s) a
  change ((H1.trans H2).trans H3) (t, i a) = h a
  simp only [ContinuousMap.Homotopy.trans_apply]
  split_ifs
  · exact hH1 _
  · exact hH2 _
  · exact hH3 _

/-- Homotopy of a loop `γ.symm.trans γ` to the constant path, parameterized by `A`. -/
lemma symm_trans_nullhomotopy {A Z : TopCat.{u}} (H : C(I × A, Z)) :
    ∃ P : C(I × I × A, Z),
      (∀ t a, P (0, t, a) = if (t : ℝ) ≤ 1 / 2 then H (clampI (1 - 2 * (t : ℝ)), a)
                            else H (clampI (2 * (t : ℝ) - 1), a)) ∧
      (∀ t a, P (1, t, a) = H (1, a)) ∧
      (∀ u a, P (u, 0, a) = H (1, a)) ∧
      (∀ u a, P (u, 1, a) = H (1, a)) := by
  let φ : I × I → I := fun ut =>
    clampI (1 - (1 - (ut.1 : ℝ)) * (1 - abs (2 * (ut.2 : ℝ) - 1)))
  have hφ_cont : Continuous φ :=
    continuous_clampI.comp (continuous_const.sub
      ((continuous_const.sub (continuous_subtype_val.comp continuous_fst)).mul
        (continuous_const.sub
          (((continuous_const.mul (continuous_subtype_val.comp continuous_snd)).sub
            continuous_const).abs))))
  refine ⟨⟨fun p => H (φ (p.1, p.2.1), p.2.2),
    H.continuous.comp ((hφ_cont.comp (continuous_fst.prodMk (continuous_fst.comp continuous_snd))).prodMk
      (continuous_snd.comp continuous_snd))⟩, ?_, ?_, ?_, ?_⟩
  · intro t a
    change H (φ (0, t), a) = _
    dsimp only [φ]
    by_cases ht : (t : ℝ) ≤ 1 / 2
    · rw [if_pos ht]
      congr 1
      have habs : abs (2 * (t : ℝ) - 1) = 1 - 2 * (t : ℝ) := by
        rw [abs_of_nonpos (by linarith)]; ring
      have h0 : ((0 : I) : ℝ) = 0 := rfl
      rw [h0, habs]; congr 1; ring
    · rw [if_neg ht]
      congr 1
      have habs : abs (2 * (t : ℝ) - 1) = 2 * (t : ℝ) - 1 :=
        abs_of_nonneg (by linarith)
      have h0 : ((0 : I) : ℝ) = 0 := rfl
      rw [h0, habs]; congr 1; ring
  · intro t a
    change H (φ (1, t), a) = H (1, a)
    dsimp only [φ]
    have h1 : ((1 : I) : ℝ) = 1 := rfl
    rw [h1, sub_self, zero_mul, sub_zero, clampI_one]
  · intro u a
    change H (φ (u, 0), a) = H (1, a)
    dsimp only [φ]
    have h0 : ((0 : I) : ℝ) = 0 := rfl
    rw [h0]
    norm_num [clampI_one]
  · intro u a
    change H (φ (u, 1), a) = H (1, a)
    dsimp only [φ]
    have h1 : ((1 : I) : ℝ) = 1 := rfl
    rw [h1]
    norm_num [clampI_one]

/-- Pushing out along homotopic attaching maps gives homotopy equivalent pushouts,
together with the extending homotopy on `B`. -/
lemma pushout_homotopy_attaching {A B C D₀ D₁ : TopCat.{u}}
    {i : A ⟶ B} {g₀ g₁ : A ⟶ C} {j₀ : B ⟶ D₀} {k₀ : C ⟶ D₀} {j₁ : B ⟶ D₁} {k₁ : C ⟶ D₁}
    (hi : HasHEP i) (hpo₀ : IsPushout i g₀ j₀ k₀) (hpo₁ : IsPushout i g₁ j₁ k₁)
    (G : ContinuousMap.Homotopy g₀.hom g₁.hom) :
    ∃ (α : D₀ ⟶ D₁) (Φ : C(I × B, D₁)),
      IsHtpyEquiv α ∧ k₀ ≫ α = k₁ ∧
      (∀ b, Φ (0, b) = j₁ b) ∧ (∀ b, Φ (1, b) = α (j₀ b)) ∧
      (∀ t a, Φ (t, i a) = k₁ (G (σ t, a))) := by
  -- Build α : D₀ ⟶ D₁ with k₀ ≫ α = k₁
  let GA : C(I × A, D₁) := k₁.hom.comp G.symm.toContinuousMap
  have hGA0 : ∀ a, GA (0, a) = j₁ (i a) := fun a => by
    simp only [GA, ContinuousMap.comp_apply, ContinuousMap.Homotopy.coe_toContinuousMap,
      ContinuousMap.Homotopy.apply_zero]
    exact (ConcreteCategory.congr_hom hpo₁.w a).symm
  obtain ⟨Φ, hΦ0, hΦA⟩ := hi.extend j₁ GA hGA0
  let φ : B ⟶ D₁ := TopCat.ofHom ⟨fun b => Φ (1, b),
    Φ.continuous.comp (continuous_const.prodMk continuous_id)⟩
  have hφi : i ≫ φ = g₀ ≫ k₁ := by
    ext a
    change Φ (1, i a) = k₁ (g₀ a)
    rw [hΦA 1 a]
    simp only [GA, ContinuousMap.comp_apply, ContinuousMap.Homotopy.coe_toContinuousMap,
      ContinuousMap.Homotopy.apply_one]
  let α : D₀ ⟶ D₁ := hpo₀.desc φ k₁ hφi
  -- Symmetrically build β : D₁ ⟶ D₀ with k₁ ≫ β = k₀
  let GB : C(I × A, D₀) := k₀.hom.comp G.toContinuousMap
  have hGB0 : ∀ a, GB (0, a) = j₀ (i a) := fun a => by
    simp only [GB, ContinuousMap.comp_apply, ContinuousMap.Homotopy.coe_toContinuousMap,
      ContinuousMap.Homotopy.apply_zero]
    exact (ConcreteCategory.congr_hom hpo₀.w a).symm
  obtain ⟨Ψ, hΨ0, hΨA⟩ := hi.extend j₀ GB hGB0
  let ψ : B ⟶ D₀ := TopCat.ofHom ⟨fun b => Ψ (1, b),
    Ψ.continuous.comp (continuous_const.prodMk continuous_id)⟩
  have hψi : i ≫ ψ = g₁ ≫ k₀ := by
    ext a
    change Ψ (1, i a) = k₀ (g₁ a)
    rw [hΨA 1 a]
    simp only [GB, ContinuousMap.comp_apply, ContinuousMap.Homotopy.coe_toContinuousMap,
      ContinuousMap.Homotopy.apply_one]
  let β : D₁ ⟶ D₀ := hpo₁.desc ψ k₀ hψi
  -- Show α ≫ β ≃ id_{D₀} and β ≫ α ≃ id_{D₁}
  have hleft : Nonempty (ContinuousMap.Homotopy (α ≫ β).hom (ContinuousMap.id D₀)) := by
    let R1 : ContinuousMap.Homotopy (j₀ ≫ α ≫ β).hom (j₁ ≫ β).hom :=
      ⟨⟨fun p => β (Φ (σ p.1, p.2)),
        β.hom.continuous.comp (Φ.continuous.comp ((unitInterval.continuous_symm.comp continuous_fst).prodMk continuous_snd))⟩,
       fun b => by
         have h1 : α (j₀ b) = φ b := ConcreteCategory.congr_hom (hpo₀.inl_desc φ k₁ hφi) b
         dsimp only; rw [unitInterval.symm_zero]
         change β (Φ (1, b)) = β (α (j₀ b))
         rw [h1]; rfl,
       fun b => by dsimp only; simp [hΦ0 b]⟩
    let R2 : ContinuousMap.Homotopy (j₁ ≫ β).hom j₀.hom :=
      ⟨⟨fun p => Ψ (σ p.1, p.2),
        Ψ.continuous.comp ((unitInterval.continuous_symm.comp continuous_fst).prodMk continuous_snd)⟩,
       fun b => by
         have h1 : β (j₁ b) = ψ b := ConcreteCategory.congr_hom (hpo₁.inl_desc ψ k₀ hψi) b
         dsimp only; rw [unitInterval.symm_zero]
         change Ψ (1, b) = β (j₁ b)
         rw [h1]; rfl,
       fun b => by dsimp only; simp [hΨ0 b]⟩
    let R := R1.trans R2
    have hR_on_A : ∀ t a, R (t, i a) =
        if (t : ℝ) ≤ 1 / 2 then (k₀.hom.comp G.symm.toContinuousMap) (clampI (1 - 2 * (t : ℝ)), a)
        else (k₀.hom.comp G.symm.toContinuousMap) (clampI (2 * (t : ℝ) - 1), a) := by
      intro t a
      dsimp only [R]
      rw [ContinuousMap.Homotopy.trans_apply]
      dsimp only
      by_cases ht : (t : ℝ) ≤ 1 / 2
      · rw [dif_pos ht, if_pos ht]
        change β (Φ (σ ⟨2 * (t : ℝ), _⟩, i a)) = k₀ (G.symm (clampI (1 - 2 * (t : ℝ)), a))
        rw [hΦA]
        change β (k₁ (G.symm (σ ⟨2 * (t : ℝ), _⟩, a))) = _
        have h2t : 2 * (t : ℝ) ∈ I := ⟨by have := t.2.1; linarith, by linarith⟩
        have hβk : β (k₁ (G.symm (σ ⟨2 * (t : ℝ), h2t⟩, a))) = k₀ (G.symm (σ ⟨2 * (t : ℝ), h2t⟩, a)) :=
          ConcreteCategory.congr_hom (hpo₁.inr_desc ψ k₀ hψi) _
        rw [hβk]
        have h0 : 0 ≤ 1 - 2 * (t : ℝ) := by linarith
        have h1 : 1 - 2 * (t : ℝ) ≤ 1 := by have := t.2.1; linarith
        congr 2
        exact Prod.ext (Subtype.ext (by simp [unitInterval.coe_symm_eq, clampI_of_mem h0 h1])) rfl
      · rw [dif_neg ht, if_neg ht]
        change Ψ (σ ⟨2 * (t : ℝ) - 1, _⟩, i a) = k₀ (G.symm (clampI (2 * (t : ℝ) - 1), a))
        rw [hΨA]
        change k₀ (G (σ ⟨2 * (t : ℝ) - 1, _⟩, a)) = k₀ (G (σ (clampI (2 * (t : ℝ) - 1)), a))
        have h0 : 0 ≤ 2 * (t : ℝ) - 1 := by linarith
        have h1 : 2 * (t : ℝ) - 1 ≤ 1 := by have := t.2.2; linarith
        congr 2
        exact Prod.ext (congrArg σ (Subtype.ext (clampI_of_mem h0 h1).symm)) rfl
    obtain ⟨P, hP0, hP1, hPt0, hPt1⟩ := symm_trans_nullhomotopy (k₀.hom.comp G.symm.toContinuousMap)
    have hP0' : ∀ t a, P (0, t, a) = R (t, i a) := fun t a => (hP0 t a).trans (hR_on_A t a).symm
    have hconst : ∀ a, (k₀.hom.comp G.symm.toContinuousMap) (1, a) = (g₀ ≫ k₀) a := fun a => by
      simp only [ContinuousMap.comp_apply, ContinuousMap.Homotopy.coe_toContinuousMap,
        ContinuousMap.Homotopy.apply_one]
      rfl
    obtain ⟨HB, hHB⟩ := homotopy_rel_of_nullhomotopic_on_subspace hi (g₀ ≫ k₀) R P hP0'
      (fun t a => (hP1 t a).trans (hconst a))
      (fun u a => (hPt0 u a).trans (hconst a))
      (fun u a => (hPt1 u a).trans (hconst a))
    have hk_eq : k₀ ≫ α ≫ β = k₀ ≫ 𝟙 D₀ := by
      rw [← Category.assoc, hpo₀.inr_desc, hpo₁.inr_desc, Category.comp_id]
    let HC : ContinuousMap.Homotopy (k₀ ≫ α ≫ β).hom (k₀ ≫ 𝟙 D₀).hom :=
      ⟨⟨fun p => (k₀ ≫ 𝟙 D₀) p.2, (k₀ ≫ 𝟙 D₀).hom.continuous.comp continuous_snd⟩,
       fun c => (ConcreteCategory.congr_hom hk_eq c).symm,
       fun _ => rfl⟩
    exact ⟨pushoutHomotopy hpo₀ HB HC (fun t a => by rw [hHB t a]; rfl)⟩
  have hright : Nonempty (ContinuousMap.Homotopy (β ≫ α).hom (ContinuousMap.id D₁)) := by
    let R1 : ContinuousMap.Homotopy (j₁ ≫ β ≫ α).hom (j₀ ≫ α).hom :=
      ⟨⟨fun p => α (Ψ (σ p.1, p.2)),
        α.hom.continuous.comp (Ψ.continuous.comp ((unitInterval.continuous_symm.comp continuous_fst).prodMk continuous_snd))⟩,
       fun b => by
         have h1 : β (j₁ b) = ψ b := ConcreteCategory.congr_hom (hpo₁.inl_desc ψ k₀ hψi) b
         dsimp only; rw [unitInterval.symm_zero]
         change α (Ψ (1, b)) = α (β (j₁ b))
         rw [h1]; rfl,
       fun b => by dsimp only; simp [hΨ0 b]⟩
    let R2 : ContinuousMap.Homotopy (j₀ ≫ α).hom j₁.hom :=
      ⟨⟨fun p => Φ (σ p.1, p.2),
        Φ.continuous.comp ((unitInterval.continuous_symm.comp continuous_fst).prodMk continuous_snd)⟩,
       fun b => by
         have h1 : α (j₀ b) = φ b := ConcreteCategory.congr_hom (hpo₀.inl_desc φ k₁ hφi) b
         dsimp only; rw [unitInterval.symm_zero]
         change Φ (1, b) = α (j₀ b)
         rw [h1]; rfl,
       fun b => by dsimp only; simp [hΦ0 b]⟩
    let R := R1.trans R2
    have hR_on_A : ∀ t a, R (t, i a) =
        if (t : ℝ) ≤ 1 / 2 then (k₁.hom.comp G.toContinuousMap) (clampI (1 - 2 * (t : ℝ)), a)
        else (k₁.hom.comp G.toContinuousMap) (clampI (2 * (t : ℝ) - 1), a) := by
      intro t a
      dsimp only [R]
      rw [ContinuousMap.Homotopy.trans_apply]
      dsimp only
      by_cases ht : (t : ℝ) ≤ 1 / 2
      · rw [dif_pos ht, if_pos ht]
        change α (Ψ (σ ⟨2 * (t : ℝ), _⟩, i a)) = k₁ (G (clampI (1 - 2 * (t : ℝ)), a))
        rw [hΨA]
        change α (k₀ (G (σ ⟨2 * (t : ℝ), _⟩, a))) = _
        have h2t : 2 * (t : ℝ) ∈ I := ⟨by have := t.2.1; linarith, by linarith⟩
        have hαk : α (k₀ (G (σ ⟨2 * (t : ℝ), h2t⟩, a))) = k₁ (G (σ ⟨2 * (t : ℝ), h2t⟩, a)) :=
          ConcreteCategory.congr_hom (hpo₀.inr_desc φ k₁ hφi) _
        rw [hαk]
        have h0 : 0 ≤ 1 - 2 * (t : ℝ) := by linarith
        have h1 : 1 - 2 * (t : ℝ) ≤ 1 := by have := t.2.1; linarith
        congr 2
        exact Prod.ext (Subtype.ext (by simp [unitInterval.coe_symm_eq, clampI_of_mem h0 h1])) rfl
      · rw [dif_neg ht, if_neg ht]
        change Φ (σ ⟨2 * (t : ℝ) - 1, _⟩, i a) = k₁ (G (clampI (2 * (t : ℝ) - 1), a))
        rw [hΦA]
        change k₁ (G.symm (σ ⟨2 * (t : ℝ) - 1, _⟩, a)) = _
        simp only [ContinuousMap.Homotopy.symm_apply, unitInterval.symm_symm]
        have h0 : 0 ≤ 2 * (t : ℝ) - 1 := by linarith
        have h1 : 2 * (t : ℝ) - 1 ≤ 1 := by have := t.2.2; linarith
        congr 2
        exact Prod.ext (Subtype.ext (clampI_of_mem h0 h1).symm) rfl
    obtain ⟨P, hP0, hP1, hPt0, hPt1⟩ := symm_trans_nullhomotopy (k₁.hom.comp G.toContinuousMap)
    have hP0' : ∀ t a, P (0, t, a) = R (t, i a) := fun t a => (hP0 t a).trans (hR_on_A t a).symm
    have hconst : ∀ a, (k₁.hom.comp G.toContinuousMap) (1, a) = (g₁ ≫ k₁) a := fun a => by
      simp only [ContinuousMap.comp_apply, ContinuousMap.Homotopy.coe_toContinuousMap,
        ContinuousMap.Homotopy.apply_one]
      rfl
    obtain ⟨HB, hHB⟩ := homotopy_rel_of_nullhomotopic_on_subspace hi (g₁ ≫ k₁) R P hP0'
      (fun t a => (hP1 t a).trans (hconst a))
      (fun u a => (hPt0 u a).trans (hconst a))
      (fun u a => (hPt1 u a).trans (hconst a))
    have hk_eq : k₁ ≫ β ≫ α = k₁ ≫ 𝟙 D₁ := by
      rw [← Category.assoc, hpo₁.inr_desc, hpo₀.inr_desc, Category.comp_id]
    let HC : ContinuousMap.Homotopy (k₁ ≫ β ≫ α).hom (k₁ ≫ 𝟙 D₁).hom :=
      ⟨⟨fun p => (k₁ ≫ 𝟙 D₁) p.2, (k₁ ≫ 𝟙 D₁).hom.continuous.comp continuous_snd⟩,
       fun c => (ConcreteCategory.congr_hom hk_eq c).symm,
       fun _ => rfl⟩
    exact ⟨pushoutHomotopy hpo₁ HB HC (fun t a => by rw [hHB t a]; rfl)⟩
  exact ⟨α, Φ, ⟨β, hleft, hright⟩, hpo₀.inr_desc φ k₁ hφi, hΦ0,
    fun b => (ConcreteCategory.congr_hom (hpo₀.inl_desc φ k₁ hφi) b).symm,
    fun t a => hΦA t a⟩

/-- Special case 1 of Brown's Gluing Theorem: `fA = id`, `fB = id`, `fC` is a homotopy equivalence. -/
lemma gluing_special_case1 {A B C' C D' D : TopCat.{u}}
    {i : A ⟶ B} {g' : A ⟶ C'} {j' : B ⟶ D'} {k' : C' ⟶ D'}
    {g : A ⟶ C} {j : B ⟶ D} {k : C ⟶ D}
    {fC : C' ⟶ C} {fD : D' ⟶ D}
    (hi : HasHEP i) (hpo' : IsPushout i g' j' k') (hpo : IsPushout i g j k)
    (hg : g' ≫ fC = g) (hj : j' ≫ fD = j) (hk : k' ≫ fD = fC ≫ k)
    (hfC : IsHtpyEquiv fC) :
    IsHtpyEquiv fD := by
  have hleft_inv : ∀ {C₁ C₂ D₁ D₂ : TopCat.{u}} {g₁ : A ⟶ C₁} {g₂ : A ⟶ C₂}
      {j₁ : B ⟶ D₁} {k₁ : C₁ ⟶ D₁} {j₂ : B ⟶ D₂} {k₂ : C₂ ⟶ D₂}
      {u : C₁ ⟶ C₂} {v : D₁ ⟶ D₂},
      IsPushout i g₁ j₁ k₁ → IsPushout i g₂ j₂ k₂ →
      g₁ ≫ u = g₂ → j₁ ≫ v = j₂ → k₁ ≫ v = u ≫ k₂ →
      IsHtpyEquiv u →
      ∃ l : D₂ ⟶ D₁, Nonempty (ContinuousMap.Homotopy (v ≫ l).hom (ContinuousMap.id D₁)) := by
    intro C₁ C₂ D₁ D₂ g₁ g₂ j₁ k₁ j₂ k₂ u v hp₁ hp₂ hgu hjv hkv hu
    obtain ⟨u', ⟨Hu⟩, _⟩ := hu
    let HA : C(I × A, D₁) :=
      ⟨fun p => k₁ (Hu (σ p.1, g₁ p.2)),
        k₁.hom.continuous.comp (Hu.continuous.comp
          ((unitInterval.continuous_symm.comp continuous_fst).prodMk (g₁.hom.continuous.comp continuous_snd)))⟩
    have hHA0 : ∀ a, HA (0, a) = j₁ (i a) := fun a => by
      change k₁ (Hu (σ 0, g₁ a)) = j₁ (i a)
      rw [unitInterval.symm_zero, Hu.apply_one]
      exact (ConcreteCategory.congr_hom hp₁.w a).symm
    obtain ⟨Φ, hΦ0, hΦA⟩ := hi.extend j₁ HA hHA0
    let φ : B ⟶ D₁ := TopCat.ofHom ⟨fun b => Φ (1, b),
      Φ.continuous.comp (continuous_const.prodMk continuous_id)⟩
    have hφi : i ≫ φ = g₂ ≫ u' ≫ k₁ := by
      ext a
      change Φ (1, i a) = k₁ (u' (g₂ a))
      rw [hΦA 1 a]
      change k₁ (Hu (σ 1, g₁ a)) = k₁ (u' (g₂ a))
      rw [unitInterval.symm_one, Hu.apply_zero]
      change k₁ (u' ((g₁ ≫ u) a)) = k₁ (u' (g₂ a))
      rw [hgu]
    let l : D₂ ⟶ D₁ := hp₂.desc φ (u' ≫ k₁) hφi
    refine ⟨l, ⟨?_⟩⟩
    let HB : ContinuousMap.Homotopy (j₁ ≫ v ≫ l).hom (j₁ ≫ 𝟙 D₁).hom :=
      ⟨⟨fun p => Φ (σ p.1, p.2),
        Φ.continuous.comp ((unitInterval.continuous_symm.comp continuous_fst).prodMk continuous_snd)⟩,
       fun b => by
         have h1 : (v ≫ l) (j₁ b) = φ b := by
           rw [← ConcreteCategory.comp_apply, ← Category.assoc, hjv, hp₂.inl_desc]
         change Φ (σ 0, b) = (v ≫ l) (j₁ b)
         rw [unitInterval.symm_zero, h1]; rfl,
       fun b => by change Φ (σ 1, b) = _; rw [unitInterval.symm_one, hΦ0 b]; rfl⟩
    let HC : ContinuousMap.Homotopy (k₁ ≫ v ≫ l).hom (k₁ ≫ 𝟙 D₁).hom :=
      ⟨⟨fun p => k₁ (Hu (p.1, p.2)), k₁.hom.continuous.comp Hu.continuous⟩,
       fun c => by
         have h1 : (v ≫ l) (k₁ c) = k₁ (u' (u c)) := by
           rw [← ConcreteCategory.comp_apply, ← Category.assoc, hkv, Category.assoc, hp₂.inr_desc]
           rfl
         change k₁ (Hu (0, c)) = (v ≫ l) (k₁ c)
         rw [h1, Hu.apply_zero]; rfl,
       fun c => by change k₁ (Hu (1, c)) = _; rw [Hu.apply_one]; rfl⟩
    exact pushoutHomotopy hp₁ HB HC (fun t a => by
      change Φ (σ t, i a) = k₁ (Hu (t, g₁ a))
      rw [hΦA (σ t) a]
      change k₁ (Hu (σ (σ t), g₁ a)) = k₁ (Hu (t, g₁ a))
      simp)
  obtain ⟨hC, ⟨Hh⟩, ⟨Kh⟩⟩ := hfC
  let D₂ : TopCat.{u} := pushout i (g ≫ hC)
  let hpo₂ : IsPushout i (g ≫ hC) (pushout.inl i (g ≫ hC)) (pushout.inr i (g ≫ hC)) :=
    IsPushout.of_hasPushout i (g ≫ hC)
  let fD₂ : D ⟶ D₂ := hpo.desc (pushout.inl i (g ≫ hC)) (hC ≫ pushout.inr i (g ≫ hC)) (by
    rw [← Category.assoc, pushout.condition])
  have hfD₂_j : j ≫ fD₂ = pushout.inl i (g ≫ hC) := hpo.inl_desc _ _ _
  have hfD₂_k : k ≫ fD₂ = hC ≫ pushout.inr i (g ≫ hC) := hpo.inr_desc _ _ _
  obtain ⟨l₂, ⟨Hl₂⟩⟩ := hleft_inv hpo hpo₂ rfl hfD₂_j hfD₂_k ⟨fC, ⟨Kh⟩, ⟨Hh⟩⟩
  let G : ContinuousMap.Homotopy (g ≫ hC).hom g'.hom :=
    ⟨⟨fun p => Hh (p.1, g' p.2),
      Hh.continuous.comp (continuous_fst.prodMk (g'.hom.continuous.comp continuous_snd))⟩,
     fun a => by
       change Hh (0, g' a) = hC (g a)
       rw [Hh.apply_zero]
       change hC ((g' ≫ fC) a) = hC (g a)
       rw [hg],
     fun a => Hh.apply_one (g' a)⟩
  obtain ⟨α, Φ, hα, hαk, hΦ0, hΦ1, hΦA⟩ := pushout_homotopy_attaching hi hpo₂ hpo' G
  have hcomp1 : ContinuousMap.Homotopy ((fD ≫ fD₂) ≫ α).hom (ContinuousMap.id D') := by
    let HB : ContinuousMap.Homotopy (j' ≫ (fD ≫ fD₂) ≫ α).hom (j' ≫ 𝟙 D').hom :=
      ⟨⟨fun p => Φ (σ p.1, p.2),
        Φ.continuous.comp ((unitInterval.continuous_symm.comp continuous_fst).prodMk continuous_snd)⟩,
       fun b => by
         have h1 : ((fD ≫ fD₂) ≫ α) (j' b) = α ((pushout.inl i (g ≫ hC)) b) := by
           rw [← ConcreteCategory.comp_apply, ← Category.assoc, ← Category.assoc, hj, hfD₂_j]
           rfl
         change Φ (σ 0, b) = ((fD ≫ fD₂) ≫ α) (j' b)
         rw [unitInterval.symm_zero, h1, ← hΦ1 b],
       fun b => by change Φ (σ 1, b) = _; rw [unitInterval.symm_one, hΦ0 b]; rfl⟩
    let HC : ContinuousMap.Homotopy (k' ≫ (fD ≫ fD₂) ≫ α).hom (k' ≫ 𝟙 D').hom :=
      ⟨⟨fun p => k' (Hh (p.1, p.2)), k'.hom.continuous.comp Hh.continuous⟩,
       fun c => by
         have h1 : ((fD ≫ fD₂) ≫ α) (k' c) = k' (hC (fC c)) := by
           rw [← ConcreteCategory.comp_apply, ← Category.assoc, ← Category.assoc, hk,
             Category.assoc, Category.assoc, ← Category.assoc k fD₂ α, hfD₂_k,
             Category.assoc, hαk]
           rfl
         change k' (Hh (0, c)) = ((fD ≫ fD₂) ≫ α) (k' c)
         rw [h1, Hh.apply_zero]; rfl,
       fun c => by change k' (Hh (1, c)) = _; rw [Hh.apply_one]; rfl⟩
    exact pushoutHomotopy hpo' HB HC (fun t a => by
      change Φ (σ t, i a) = k' (Hh (t, g' a))
      rw [hΦA (σ t) a]
      change k' (Hh (σ (σ t), g' a)) = k' (Hh (t, g' a))
      simp)
  have hfD_fD₂_eq : IsHtpyEquiv (fD ≫ fD₂) :=
    isHtpyEquiv_of_comp_left hα (isHtpyEquiv_of_homotopy hcomp1.symm
      (isHtpyEquiv_of_iso (Iso.refl D')))
  have hfD₂_he : IsHtpyEquiv fD₂ := by
    obtain ⟨g12, ⟨H12⟩, ⟨K12⟩⟩ := hfD_fD₂_eq
    exact isHtpyEquiv_of_left_and_right_inv fD₂ l₂ (g12 ≫ fD) ⟨Hl₂⟩ ⟨by
      have heq : (g12 ≫ fD) ≫ fD₂ = g12 ≫ (fD ≫ fD₂) := Category.assoc _ _ _
      rw [heq]; exact K12⟩
  exact isHtpyEquiv_of_comp_left hfD₂_he hfD_fD₂_eq

/-- Half of Lemma 1: if `i' : A ⟶ B'` and `i : A ⟶ B` have HEP and `f : B' ⟶ B`
with `i' ≫ f = i` is a homotopy equivalence, then `f` has a left homotopy inverse rel `A`
(in categorical order, `g : B ⟶ B'` with `i ≫ g = i'` and `g ≫ f ≃ id_B` rel `A`). -/
lemma right_htpy_inv_rel_of_hasHEP {A B' B : TopCat.{u}} {i' : A ⟶ B'} {i : A ⟶ B} {f : B' ⟶ B}
    (hi : HasHEP i) (hcomm : i' ≫ f = i) (hf : IsHtpyEquiv f) :
    ∃ (g : B ⟶ B') (H : ContinuousMap.Homotopy (g ≫ f).hom (ContinuousMap.id B)),
      i ≫ g = i' ∧ ∀ t a, H (t, i a) = i a := by
  obtain ⟨g₀, ⟨Hg₀⟩, ⟨Kg₀⟩⟩ := hf
  -- Step 1: deform g₀ to g₁ with i ≫ g₁ = i'
  let HA : C(I × A, B') :=
    ⟨fun p => Hg₀ (p.1, i' p.2),
      Hg₀.continuous.comp (continuous_fst.prodMk (i'.hom.continuous.comp continuous_snd))⟩
  have hHA0 : ∀ a, HA (0, a) = g₀ (i a) := fun a => by
    change Hg₀ (0, i' a) = g₀ (i a)
    rw [Hg₀.apply_zero]
    change g₀ ((i' ≫ f) a) = g₀ (i a)
    rw [hcomm]
  obtain ⟨G, hG0, hGA⟩ := hi.extend g₀ HA hHA0
  let g₁ : B ⟶ B' := TopCat.ofHom ⟨fun b => G (1, b),
    G.continuous.comp (continuous_const.prodMk continuous_id)⟩
  have hg₁_i : i ≫ g₁ = i' := by
    ext a
    change G (1, i a) = i' a
    rw [hGA 1 a]
    exact Hg₀.apply_one (i' a)
  -- Step 2: homotopy L : g₁ ≫ f ≃ id_B
  let L : ContinuousMap.Homotopy (g₁ ≫ f).hom (ContinuousMap.id B) :=
    ContinuousMap.Homotopy.trans
      ⟨⟨fun p => f (G (σ p.1, p.2)),
        f.hom.continuous.comp (G.continuous.comp
          ((unitInterval.continuous_symm.comp continuous_fst).prodMk continuous_snd))⟩,
       fun b => by change f (G (σ 0, b)) = _; rw [unitInterval.symm_zero]; rfl,
       fun b => by change f (G (σ 1, b)) = _; rw [unitInterval.symm_one, hG0 b]; rfl⟩
      Kg₀
  -- Step 3: deform g₁ to g₂ using L on A so that g₂ ≫ f ≃ id_B has nullhomotopic restriction on A
  let MA : C(I × A, B') :=
    ⟨fun p => g₁ (L (p.1, i p.2)),
      g₁.hom.continuous.comp (L.continuous.comp
        (continuous_fst.prodMk (i.hom.continuous.comp continuous_snd)))⟩
  have hMA0 : ∀ a, MA (0, a) = g₁ (i a) := fun a => by
    change g₁ (L (0, i a)) = g₁ (i a)
    rw [L.apply_zero]
    change g₁ (f ((i ≫ g₁) a)) = g₁ (i a)
    rw [hg₁_i]
    change g₁ ((i' ≫ f) a) = g₁ (i a)
    rw [hcomm]
  obtain ⟨M, hM0, hMA⟩ := hi.extend g₁ MA hMA0
  let g₂ : B ⟶ B' := TopCat.ofHom ⟨fun b => M (1, b),
    M.continuous.comp (continuous_const.prodMk continuous_id)⟩
  have hg₂_i : i ≫ g₂ = i' := by
    ext a
    change M (1, i a) = i' a
    rw [hMA 1 a]
    change g₁ (L (1, i a)) = i' a
    rw [L.apply_one]
    exact ConcreteCategory.congr_hom hg₁_i a
  let R1 : ContinuousMap.Homotopy (g₂ ≫ f).hom (g₁ ≫ f).hom :=
    ⟨⟨fun p => f (M (σ p.1, p.2)),
      f.hom.continuous.comp (M.continuous.comp
        ((unitInterval.continuous_symm.comp continuous_fst).prodMk continuous_snd))⟩,
     fun b => by change f (M (σ 0, b)) = _; rw [unitInterval.symm_zero]; rfl,
     fun b => by change f (M (σ 1, b)) = _; rw [unitInterval.symm_one, hM0 b]; rfl⟩
  let R : ContinuousMap.Homotopy (g₂ ≫ f).hom (ContinuousMap.id B) := R1.trans L
  -- Construct nullhomotopy P : I × I × A → B from R|_A to constant i
  -- Using the square Q(s, t, a) = L(s, L(t, i a)):
  -- First deform along the square to L(2t) followed by L(2 - 2t), then contract!
  let Q : C(I × I × A, B) :=
    ⟨fun p => L (p.1, L (p.2.1, i p.2.2)),
      L.continuous.comp (continuous_fst.prodMk
        (L.continuous.comp ((continuous_fst.comp continuous_snd).prodMk
          (i.hom.continuous.comp (continuous_snd.comp continuous_snd)))))⟩
  -- Define P₁ (u, t, a) = Q(s(u, t), r(u, t), a) deforming R|_A (at u = 0) to (L followed by L.symm) (at u = 1):
  -- At u = 0: t ∈ [0, 1/2] goes (s=0, r=1-2t); t ∈ [1/2, 1] goes (s=2t-1, r=0).
  -- At u = 1: t ∈ [0, 1/2] goes (s=2t, r=1); t ∈ [1/2, 1] goes (s=1, r=2-2t).
  -- Linear interpolation in (s, r) inside I × I!
  let sFun : I × I → I := fun ut =>
    clampI ((1 - (ut.1 : ℝ)) * max 0 (2 * (ut.2 : ℝ) - 1) +
            (ut.1 : ℝ) * min 1 (2 * (ut.2 : ℝ)))
  let rFun : I × I → I := fun ut =>
    clampI ((1 - (ut.1 : ℝ)) * max 0 (1 - 2 * (ut.2 : ℝ)) +
            (ut.1 : ℝ) * min 1 (2 - 2 * (ut.2 : ℝ)))
  have hsFun_cont : Continuous sFun :=
    continuous_clampI.comp (Continuous.add
      ((continuous_const.sub (continuous_subtype_val.comp continuous_fst)).mul
        (continuous_const.max ((continuous_const.mul (continuous_subtype_val.comp continuous_snd)).sub continuous_const)))
      ((continuous_subtype_val.comp continuous_fst).mul
        (continuous_const.min (continuous_const.mul (continuous_subtype_val.comp continuous_snd)))))
  have hrFun_cont : Continuous rFun :=
    continuous_clampI.comp (Continuous.add
      ((continuous_const.sub (continuous_subtype_val.comp continuous_fst)).mul
        (continuous_const.max (continuous_const.sub (continuous_const.mul (continuous_subtype_val.comp continuous_snd)))))
      ((continuous_subtype_val.comp continuous_fst).mul
        (continuous_const.min (continuous_const.sub (continuous_const.mul (continuous_subtype_val.comp continuous_snd))))))
  let P₁ : C(I × I × A, B) :=
    ⟨fun p => Q (sFun (p.1, p.2.1), rFun (p.1, p.2.1), p.2.2),
      Q.continuous.comp
        ((hsFun_cont.comp (continuous_fst.prodMk (continuous_fst.comp continuous_snd))).prodMk
          ((hrFun_cont.comp (continuous_fst.prodMk (continuous_fst.comp continuous_snd))).prodMk
            (continuous_snd.comp continuous_snd)))⟩
  -- At u = 1: P₁ (1, t, a) = if t ≤ 1/2 then L(2t, i a) else L(2 - 2t, i a)
  -- Contract that via P₂ (u, t, a) = L(clampI (1 - (1 - u) * (1 - |2t - 1|))? No, min(2t, 2-2t) goes 0→1→0,
  -- so scale (1 - u) * min(2t, 2 - 2t) from 1 to 0! Wait: at t=0 and t=1, L(0, i a) = i a!
  -- Wait: L(0, i a) = f(g₁(i a)) = i a AND L(1, i a) = i a!
  -- At u = 1 in P₁: for t ≤ 1/2, s = 2t, r = 1, Q(2t, 1, a) = L(2t, L(1, i a)) = L(2t, i a).
  -- For t ≥ 1/2, s = 1, r = 2 - 2t, Q(1, 2 - 2t, a) = L(1, L(2 - 2t, i a)) = L(2 - 2t, i a)!
  -- So at u = 1 in P₁, it is L(min(2t, 2 - 2t), i a), which is 0 at t=0,1 and 1 at t=1/2!
  -- So P₂ (u, t, a) = L(clampI ((1 - u) * min(2t, 2 - 2t)), i a) goes from P₁(1, t, a) to L(0, i a) = i a!
  let P₂ : C(I × I × A, B) :=
    ⟨fun p => L (clampI ((1 - (p.1 : ℝ)) * min (2 * (p.2.1 : ℝ)) (2 - 2 * (p.2.1 : ℝ))), i p.2.2),
      L.continuous.comp ((continuous_clampI.comp
        ((continuous_const.sub (continuous_subtype_val.comp continuous_fst)).mul
          ((continuous_const.mul (continuous_subtype_val.comp (continuous_fst.comp continuous_snd))).min
            (continuous_const.sub (continuous_const.mul (continuous_subtype_val.comp (continuous_fst.comp continuous_snd))))))).prodMk
        (i.hom.continuous.comp (continuous_snd.comp continuous_snd)))⟩
  have hL0_i : ∀ a, L (0, i a) = i a := fun a => by
    rw [L.apply_zero]
    change f ((i ≫ g₁) a) = i a
    rw [hg₁_i]
    exact ConcreteCategory.congr_hom hcomm a
  have hP1_eq_P2 : ∀ t a, P₁ (1, t, a) = P₂ (0, t, a) := by
    intro t a
    change L (sFun (1, t), L (rFun (1, t), i a)) =
      L (clampI ((1 - ((0 : I) : ℝ)) * min (2 * (t : ℝ)) (2 - 2 * (t : ℝ))), i a)
    dsimp only [sFun, rFun]
    have h0 : ((0 : I) : ℝ) = 0 := rfl
    have h1 : ((1 : I) : ℝ) = 1 := rfl
    simp only [h1, h0, sub_self, zero_mul, zero_add, one_mul, sub_zero]
    by_cases ht : (t : ℝ) ≤ 1 / 2
    · have hmin1 : min (1 : ℝ) (2 * (t : ℝ)) = 2 * (t : ℝ) := min_eq_right (by linarith)
      have hmin2 : min (1 : ℝ) (2 - 2 * (t : ℝ)) = 1 := min_eq_left (by linarith)
      have hmin3 : min (2 * (t : ℝ)) (2 - 2 * (t : ℝ)) = 2 * (t : ℝ) := min_eq_left (by linarith)
      rw [hmin1, hmin2, hmin3, clampI_one, L.apply_one]; rfl
    · have hmin1 : min (1 : ℝ) (2 * (t : ℝ)) = 1 := min_eq_left (by linarith)
      have hmin2 : min (1 : ℝ) (2 - 2 * (t : ℝ)) = 2 - 2 * (t : ℝ) := min_eq_right (by linarith)
      have hmin3 : min (2 * (t : ℝ)) (2 - 2 * (t : ℝ)) = 2 - 2 * (t : ℝ) := min_eq_right (by linarith)
      rw [hmin1, hmin2, hmin3, clampI_one, L.apply_one]; rfl
  let P : C(I × I × A, B) :=
    ⟨fun p => if (p.1 : ℝ) ≤ 1 / 2 then P₁ (clampI (2 * (p.1 : ℝ)), p.2.1, p.2.2)
              else P₂ (clampI (2 * (p.1 : ℝ) - 1), p.2.1, p.2.2), by
      refine Continuous.if_le ?_ ?_ (continuous_subtype_val.comp continuous_fst) continuous_const ?_
      · exact P₁.continuous.comp
          ((continuous_clampI.comp (continuous_const.mul (continuous_subtype_val.comp continuous_fst))).prodMk
            continuous_snd)
      · exact P₂.continuous.comp
          ((continuous_clampI.comp ((continuous_const.mul (continuous_subtype_val.comp continuous_fst)).sub continuous_const)).prodMk
            continuous_snd)
      · intro p hp
        have h1 : clampI (2 * (p.1 : ℝ)) = 1 := by rw [hp]; norm_num; exact clampI_one
        have h0 : clampI (2 * (p.1 : ℝ) - 1) = 0 := by rw [hp]; norm_num; exact clampI_zero
        rw [h1, h0, hP1_eq_P2]⟩
  have hP0 : ∀ t a, P (0, t, a) = R (t, i a) := by
    intro t a
    have hle : ((0 : I) : ℝ) ≤ 1 / 2 := by norm_num
    change (if ((0 : I) : ℝ) ≤ 1 / 2 then P₁ (clampI (2 * ((0 : I) : ℝ)), t, a) else _) = _
    rw [if_pos hle]
    have hc0 : clampI (2 * ((0 : I) : ℝ)) = 0 := by norm_num; exact clampI_zero
    rw [hc0]
    dsimp only [R]
    rw [ContinuousMap.Homotopy.trans_apply]
    change L (sFun (0, t), L (rFun (0, t), i a)) = _
    dsimp only [sFun, rFun]
    have h0' : ((0 : I) : ℝ) = 0 := rfl
    simp only [h0', sub_zero, one_mul, zero_mul, add_zero]
    by_cases ht : (t : ℝ) ≤ 1 / 2
    · rw [dif_pos ht]
      have hm1 : max (0 : ℝ) (2 * (t : ℝ) - 1) = 0 := max_eq_left (by linarith)
      have hm2 : max (0 : ℝ) (1 - 2 * (t : ℝ)) = 1 - 2 * (t : ℝ) := max_eq_right (by linarith)
      rw [hm1, hm2, clampI_zero, L.apply_zero]
      change f (g₁ (L (clampI (1 - 2 * (t : ℝ)), i a))) = f (M (σ ⟨2 * (t : ℝ), _⟩, i a))
      rw [hMA]
      change f (g₁ (L (clampI (1 - 2 * (t : ℝ)), i a))) = f (g₁ (L (σ ⟨2 * (t : ℝ), _⟩, i a)))
      have h0 : 0 ≤ 1 - 2 * (t : ℝ) := by linarith
      have h1 : 1 - 2 * (t : ℝ) ≤ 1 := by have := t.2.1; linarith
      congr 3
      exact Prod.ext (Subtype.ext (by simp [unitInterval.coe_symm_eq, clampI_of_mem h0 h1])) rfl
    · rw [dif_neg ht]
      have hm1 : max (0 : ℝ) (2 * (t : ℝ) - 1) = 2 * (t : ℝ) - 1 := max_eq_right (by linarith)
      have hm2 : max (0 : ℝ) (1 - 2 * (t : ℝ)) = 0 := max_eq_left (by linarith)
      rw [hm1, hm2, clampI_zero, hL0_i]
      congr 1; ext
      · have h0 : 0 ≤ 2 * (t : ℝ) - 1 := by linarith
        have h1 : 2 * (t : ℝ) - 1 ≤ 1 := by have := t.2.2; linarith
        exact clampI_of_mem h0 h1
      · rfl
  have hP1 : ∀ t a, P (1, t, a) = i a := by
    intro t a
    have hnot : ¬ (((1 : I) : ℝ) ≤ 1 / 2) := by norm_num
    change (if ((1 : I) : ℝ) ≤ 1 / 2 then _ else P₂ (clampI (2 * ((1 : I) : ℝ) - 1), t, a)) = _
    rw [if_neg hnot]
    have hc1 : clampI (2 * ((1 : I) : ℝ) - 1) = 1 := by norm_num; exact clampI_one
    rw [hc1]
    change L (clampI ((1 - ((1 : I) : ℝ)) * _), i a) = i a
    have h1' : ((1 : I) : ℝ) = 1 := rfl
    rw [h1', sub_self, zero_mul, clampI_zero, hL0_i]
  have hPt0 : ∀ u a, P (u, 0, a) = i a := by
    intro u a
    change (if (u : ℝ) ≤ 1 / 2 then P₁ (clampI (2 * (u : ℝ)), 0, a)
            else P₂ (clampI (2 * (u : ℝ) - 1), 0, a)) = i a
    split_ifs
    · change L (sFun (_, 0), L (rFun (_, 0), i a)) = i a
      dsimp only [sFun, rFun]
      have hm1 : max (0 : ℝ) (2 * ((0 : I) : ℝ) - 1) = 0 := by norm_num
      have hm2 : min (1 : ℝ) (2 * ((0 : I) : ℝ)) = 0 := by norm_num
      have hm3 : max (0 : ℝ) (1 - 2 * ((0 : I) : ℝ)) = 1 := by norm_num
      have hm4 : min (1 : ℝ) (2 - 2 * ((0 : I) : ℝ)) = 1 := by norm_num
      simp only [hm1, hm2, hm3, hm4, mul_zero, add_zero, mul_one, sub_add_cancel,
        clampI_zero, clampI_one, L.apply_one, ContinuousMap.id_apply, hL0_i]
    · change L (clampI (_ * min (2 * ((0 : I) : ℝ)) (2 - 2 * ((0 : I) : ℝ))), i a) = i a
      have hm : min (2 * ((0 : I) : ℝ)) (2 - 2 * ((0 : I) : ℝ)) = 0 := by norm_num
      rw [hm, mul_zero, clampI_zero, hL0_i]
  have hPt1 : ∀ u a, P (u, 1, a) = i a := by
    intro u a
    change (if (u : ℝ) ≤ 1 / 2 then P₁ (clampI (2 * (u : ℝ)), 1, a)
            else P₂ (clampI (2 * (u : ℝ) - 1), 1, a)) = i a
    split_ifs
    · change L (sFun (_, 1), L (rFun (_, 1), i a)) = i a
      dsimp only [sFun, rFun]
      have hm1 : max (0 : ℝ) (2 * ((1 : I) : ℝ) - 1) = 1 := by norm_num
      have hm2 : min (1 : ℝ) (2 * ((1 : I) : ℝ)) = 1 := by norm_num
      have hm3 : max (0 : ℝ) (1 - 2 * ((1 : I) : ℝ)) = 0 := by norm_num
      have hm4 : min (1 : ℝ) (2 - 2 * ((1 : I) : ℝ)) = 0 := by norm_num
      simp only [hm1, hm2, hm3, hm4, mul_one, sub_add_cancel, mul_zero, add_zero,
        clampI_one, clampI_zero, hL0_i, L.apply_one, ContinuousMap.id_apply]
    · change L (clampI (_ * min (2 * ((1 : I) : ℝ)) (2 - 2 * ((1 : I) : ℝ))), i a) = i a
      have hm : min (2 * ((1 : I) : ℝ)) (2 - 2 * ((1 : I) : ℝ)) = 0 := by norm_num
      rw [hm, mul_zero, clampI_zero, hL0_i]
  obtain ⟨H, hH⟩ := homotopy_rel_of_nullhomotopic_on_subspace hi i R P hP0 hP1 hPt0 hPt1
  exact ⟨g₂, H, hg₂_i, hH⟩

/-- Lemma 1: A homotopy equivalence `f : B' ⟶ B` under `A` between cofibrations `i', i`
is a homotopy equivalence rel `A`. -/
lemma homotopyEquiv_rel_of_hasHEP {A B' B : TopCat.{u}} {i' : A ⟶ B'} {i : A ⟶ B} {f : B' ⟶ B}
    (hi' : HasHEP i') (hi : HasHEP i) (hcomm : i' ≫ f = i) (hf : IsHtpyEquiv f) :
    ∃ (g : B ⟶ B')
      (H : ContinuousMap.Homotopy (f ≫ g).hom (ContinuousMap.id B'))
      (K : ContinuousMap.Homotopy (g ≫ f).hom (ContinuousMap.id B)),
      i ≫ g = i' ∧ (∀ t a, H (t, i' a) = i' a) ∧ (∀ t a, K (t, i a) = i a) := by
  obtain ⟨g, K, hg_i, hKA⟩ := right_htpy_inv_rel_of_hasHEP hi hcomm hf
  have hg_he : IsHtpyEquiv g :=
    isHtpyEquiv_of_comp_left hf (isHtpyEquiv_of_homotopy K.symm (isHtpyEquiv_of_iso (Iso.refl B)))
  obtain ⟨h, H', hh_i, hH'A⟩ := right_htpy_inv_rel_of_hasHEP hi' hg_i hg_he
  -- Now h ≫ g ≃ id_{B'} rel A and g ≫ f ≃ id_B rel A, so f ≫ g ≃ h ≫ g ≃ id_{B'} rel A!
  let H1 : ContinuousMap.Homotopy (f ≫ g).hom (h ≫ g).hom :=
    ContinuousMap.Homotopy.trans (f₁ := (h ≫ g ≫ f ≫ g).hom)
      ⟨⟨fun p => g (f (H'.symm (p.1, p.2))),
        g.hom.continuous.comp (f.hom.continuous.comp H'.symm.continuous)⟩,
       fun b' => by change g (f (H'.symm (0, b'))) = _; rw [H'.symm.apply_zero]; rfl,
       fun b' => by change g (f (H'.symm (1, b'))) = _; rw [H'.symm.apply_one]; rfl⟩
      ⟨⟨fun p => g (K (p.1, h p.2)),
        g.hom.continuous.comp (K.continuous.comp (continuous_fst.prodMk (h.hom.continuous.comp continuous_snd)))⟩,
       fun b' => by change g (K (0, h b')) = _; rw [K.apply_zero]; rfl,
       fun b' => by change g (K (1, h b')) = _; rw [K.apply_one]; rfl⟩
  let H := H1.trans H'
  refine ⟨g, H, K, hg_i, ?_, hKA⟩
  intro t a
  have hH1 : ∀ s, H1 (s, i' a) = i' a := by
    intro s
    dsimp only [H1]
    rw [ContinuousMap.Homotopy.trans_apply]
    split_ifs
    · change g (f (H'.symm (_, i' a))) = i' a
      rw [ContinuousMap.Homotopy.symm_apply, hH'A]
      change g ((i' ≫ f) a) = i' a
      rw [hcomm]; exact ConcreteCategory.congr_hom hg_i a
    · change g (K (_, (i' ≫ h) a)) = i' a
      rw [hh_i, hKA]
      exact ConcreteCategory.congr_hom hg_i a
  dsimp only [H]
  rw [ContinuousMap.Homotopy.trans_apply]
  split_ifs
  · exact hH1 _
  · exact hH'A _ a

/-- Brown's Gluing Theorem for Homotopy Equivalences. -/
lemma gluing_theorem {A' B' C' D' A B C D : TopCat.{u}}
    {i' : A' ⟶ B'} {g' : A' ⟶ C'} {j' : B' ⟶ D'} {k' : C' ⟶ D'}
    {i : A ⟶ B} {g : A ⟶ C} {j : B ⟶ D} {k : C ⟶ D}
    {fA : A' ⟶ A} {fB : B' ⟶ B} {fC : C' ⟶ C} {fD : D' ⟶ D}
    (hi' : HasHEP i') (hi : HasHEP i)
    (hpo' : IsPushout i' g' j' k') (hpo : IsPushout i g j k)
    (hAB : i' ≫ fB = fA ≫ i) (hAC : g' ≫ fC = fA ≫ g)
    (hBD : j' ≫ fD = fB ≫ j) (hCD : k' ≫ fD = fC ≫ k)
    (hfA : IsHtpyEquiv fA) (hfB : IsHtpyEquiv fB) (hfC : IsHtpyEquiv fC) :
    IsHtpyEquiv fD := by
  -- Step 1: Factor D' ⟶ D through D₁ = B' ∪_{A'} C (via Special Case 1)
  let D₁ : TopCat.{u} := pushout i' (g' ≫ fC)
  let hpo₁ : IsPushout i' (g' ≫ fC) (pushout.inl i' (g' ≫ fC)) (pushout.inr i' (g' ≫ fC)) :=
    IsPushout.of_hasPushout i' (g' ≫ fC)
  let u₁ : D' ⟶ D₁ := hpo'.desc (pushout.inl i' (g' ≫ fC)) (fC ≫ pushout.inr i' (g' ≫ fC)) (by
    rw [← Category.assoc, pushout.condition])
  have hu₁_he : IsHtpyEquiv u₁ :=
    gluing_special_case1 hi' hpo' hpo₁ rfl (hpo'.inl_desc _ _ _) (hpo'.inr_desc _ _ _) hfC
  -- Step 2: Form intermediate pushout P = B' ∪_{A'} A
  let P : TopCat.{u} := pushout i' fA
  let hpoP : IsPushout i' fA (pushout.inl i' fA) (pushout.inr i' fA) :=
    IsPushout.of_hasPushout i' fA
  have hi₁_hep : HasHEP (pushout.inr i' fA) := HasHEP.of_isPushout hpoP hi'
  -- Step 3: Show j₁ = pushout.inl i' fA : B' ⟶ P is a homotopy equivalence (Special Case 1!)
  have hj₁_he : IsHtpyEquiv (pushout.inl i' fA) := by
    have hpo_triv : IsPushout i' (𝟙 A') (𝟙 B') i' := IsPushout.of_id_snd
    exact gluing_special_case1 hi' hpo_triv hpoP (Category.id_comp fA)
      (Category.id_comp _) pushout.condition hfA
  -- Step 4: Induced map p : P ⟶ B under A is a homotopy equivalence, hence rel A (Lemma 1!)
  let p : P ⟶ B := hpoP.desc fB i hAB
  have hp_he : IsHtpyEquiv p :=
    isHtpyEquiv_of_comp_right hj₁_he (by rw [hpoP.inl_desc]; exact hfB)
  obtain ⟨q, Hp, Kp, hq_i, hHpA, hKpA⟩ :=
    homotopyEquiv_rel_of_hasHEP hi₁_hep hi (hpoP.inr_desc fB i hAB) hp_he
  -- Step 5: D₁ is ALSO the pushout of P ← A → C (by pushout pasting!)
  let jP : P ⟶ D₁ := hpoP.desc (pushout.inl i' (g' ≫ fC)) (g ≫ pushout.inr i' (g' ≫ fC)) (by
    rw [← Category.assoc, ← hAC, pushout.condition])
  have hpo_paste : IsPushout (pushout.inr i' fA) g jP (pushout.inr i' (g' ≫ fC)) := by
    have hpo₁' : IsPushout (fA ≫ g) i' (pushout.inr i' (g' ≫ fC))
        (pushout.inl i' fA ≫ jP) := by
      have h1 : pushout.inl i' fA ≫ jP = pushout.inl i' (g' ≫ fC) := hpoP.inl_desc _ _ _
      rw [h1, ← hAC]
      exact hpo₁.flip
    exact (IsPushout.of_left hpo₁' (hpoP.inr_desc _ _ _).symm hpoP.flip).flip
  -- Step 6: The map u₂ : D₁ ⟶ D induced by (p : P ⟶ B, id_C : C ⟶ C) is a homotopy equivalence!
  let u₂ : D₁ ⟶ D := hpo_paste.desc (p ≫ j) k (by
    rw [← Category.assoc, hpoP.inr_desc, hpo.w])
  let v₂ : D ⟶ D₁ := hpo.desc (q ≫ jP) (pushout.inr i' (g' ≫ fC)) (by
    rw [← Category.assoc, hq_i, hpo_paste.w])
  have hu₂_he : IsHtpyEquiv u₂ := by
    refine ⟨v₂, ⟨?_⟩, ⟨?_⟩⟩
    · -- u₂ ≫ v₂ ≃ id_{D₁}
      let HB : ContinuousMap.Homotopy (jP ≫ u₂ ≫ v₂).hom (jP ≫ 𝟙 D₁).hom :=
        ⟨⟨fun s => jP (Hp (s.1, s.2)), jP.hom.continuous.comp Hp.continuous⟩,
         fun x => by
           have h1 : (u₂ ≫ v₂) (jP x) = jP (q (p x)) := by
             rw [← ConcreteCategory.comp_apply, ← Category.assoc, hpo_paste.inl_desc,
               Category.assoc, hpo.inl_desc]
             rfl
           change jP (Hp (0, x)) = (u₂ ≫ v₂) (jP x)
           rw [h1, Hp.apply_zero]; rfl,
         fun x => by change jP (Hp (1, x)) = _; rw [Hp.apply_one]; rfl⟩
      let HC : ContinuousMap.Homotopy (pushout.inr i' (g' ≫ fC) ≫ u₂ ≫ v₂).hom
          (pushout.inr i' (g' ≫ fC) ≫ 𝟙 D₁).hom :=
        ⟨⟨fun s => (pushout.inr i' (g' ≫ fC)) s.2,
          (pushout.inr i' (g' ≫ fC)).hom.continuous.comp continuous_snd⟩,
         fun c => by
           have h1 : (u₂ ≫ v₂) ((pushout.inr i' (g' ≫ fC)) c) = (pushout.inr i' (g' ≫ fC)) c := by
             rw [← ConcreteCategory.comp_apply, ← Category.assoc, hpo_paste.inr_desc, hpo.inr_desc]
           exact h1.symm,
         fun _ => rfl⟩
      exact pushoutHomotopy hpo_paste HB HC (fun t a => by
        change jP (Hp (t, (pushout.inr i' fA) a)) = (pushout.inr i' (g' ≫ fC)) (g a)
        rw [hHpA t a]
        exact ConcreteCategory.congr_hom hpo_paste.w a)
    · -- v₂ ≫ u₂ ≃ id_D
      let HB : ContinuousMap.Homotopy (j ≫ v₂ ≫ u₂).hom (j ≫ 𝟙 D).hom :=
        ⟨⟨fun s => j (Kp (s.1, s.2)), j.hom.continuous.comp Kp.continuous⟩,
         fun b => by
           have h1 : (v₂ ≫ u₂) (j b) = j (p (q b)) := by
             rw [← ConcreteCategory.comp_apply, ← Category.assoc, hpo.inl_desc,
               Category.assoc, hpo_paste.inl_desc]
             rfl
           change j (Kp (0, b)) = (v₂ ≫ u₂) (j b)
           rw [h1, Kp.apply_zero]; rfl,
         fun b => by change j (Kp (1, b)) = _; rw [Kp.apply_one]; rfl⟩
      let HC : ContinuousMap.Homotopy (k ≫ v₂ ≫ u₂).hom (k ≫ 𝟙 D).hom :=
        ⟨⟨fun s => k s.2, k.hom.continuous.comp continuous_snd⟩,
         fun c => by
           have h1 : (v₂ ≫ u₂) (k c) = k c := by
             rw [← ConcreteCategory.comp_apply, ← Category.assoc, hpo.inr_desc, hpo_paste.inr_desc]
           exact h1.symm,
         fun _ => rfl⟩
      exact pushoutHomotopy hpo HB HC (fun t a => by
        change j (Kp (t, i a)) = k (g a)
        rw [hKpA t a]
        exact ConcreteCategory.congr_hom hpo.w a)
  -- Step 7: u₁ ≫ u₂ = fD, so fD is a homotopy equivalence!
  have hfac : u₁ ≫ u₂ = fD := by
    refine hpo'.hom_ext ?_ ?_
    · rw [← Category.assoc, hpo'.inl_desc, hBD]
      have h1 : pushout.inl i' (g' ≫ fC) = pushout.inl i' fA ≫ jP := (hpoP.inl_desc _ _ _).symm
      rw [h1, Category.assoc, hpo_paste.inl_desc, ← Category.assoc, hpoP.inl_desc]
    · rw [← Category.assoc, hpo'.inr_desc, Category.assoc, hpo_paste.inr_desc, hCD]
  rw [← hfac]
  exact isHtpyEquiv_comp hu₁_he hu₂_he

end GluingTheorem

/-!
### Section 4: Contractibility of `|nerve C|` when `C` has an initial object, and base case `Δ[k]`
-/

section ContractibleNerve

def extendSimplexHom {m m' : SimplexCategory} (f : m ⟶ m') :
    ⦋m.len + 1⦌ ⟶ ⦋m'.len + 1⦌ :=
  SimplexCategory.Hom.mk
    { toFun := Fin.cases 0 (fun j => (f.toOrderHom j).succ)
      monotone' := by
        intro a b hab
        cases a using Fin.cases with
        | zero => exact Fin.zero_le _
        | succ a' =>
          cases b using Fin.cases with
          | zero => exact absurd hab (by simp)
          | succ b' =>
            simp only [Fin.cases_succ, Fin.succ_le_succ_iff]
            exact f.toOrderHom.monotone (Fin.succ_le_succ_iff.mp hab) }

noncomputable def coneSimplex {m : ℕ} (x : stdSimplex ℝ (Fin (m + 1))) (t : I) :
    stdSimplex ℝ (Fin (m + 2)) :=
  ⟨Fin.cases (1 - (t : ℝ)) (fun j => (t : ℝ) * x.1 j),
   fun j => by
     cases j using Fin.cases with
     | zero =>
       simp only [Fin.cases_zero]
       have := t.2.2; linarith
     | succ j' =>
       simp only [Fin.cases_succ]
       exact mul_nonneg t.2.1 (x.2.1 j'),
   by
     rw [Fin.sum_univ_succ]
     simp only [Fin.cases_zero, Fin.cases_succ, ← Finset.mul_sum, x.2.2, mul_one]
     ring⟩

lemma continuous_coneSimplex {m : ℕ} :
    Continuous (fun p : stdSimplex ℝ (Fin (m + 1)) × I => coneSimplex p.1 p.2) := by
  refine Continuous.subtype_mk (continuous_pi (fun j => ?_)) _
  cases j using Fin.cases with
  | zero =>
    simp only [Fin.cases_zero]
    exact continuous_const.sub (continuous_subtype_val.comp continuous_snd)
  | succ j' =>
    simp only [Fin.cases_succ]
    exact (continuous_subtype_val.comp continuous_snd).mul
      ((continuous_apply j').comp (continuous_subtype_val.comp continuous_fst))

lemma stdSimplex_map_extendSimplexHom {m m' : SimplexCategory} (f : m ⟶ m')
    (x : stdSimplex ℝ (Fin (m.len + 1))) (t : I) :
    stdSimplex.map (extendSimplexHom f) (coneSimplex x t) =
      coneSimplex (stdSimplex.map f x) t := by
  have h0 : (extendSimplexHom f) 0 = 0 := rfl
  have hs : ∀ l : Fin (m.len + 1),
      (extendSimplexHom f) l.succ = (f l).succ := fun _ => rfl
  ext j
  simp only [stdSimplex.map_coe, FunOnFinite.linearMap_apply_apply]
  cases j using Fin.cases with
  | zero =>
    rw [Finset.sum_filter, Fin.sum_univ_succ]
    simp only [h0, hs, ↓reduceIte, Fin.succ_ne_zero, Finset.sum_const_zero, add_zero]
    rfl
  | succ j' =>
    have hcone : ∀ (k : ℕ) (y : stdSimplex ℝ (Fin (k + 1))) (l : Fin (k + 1)),
        (coneSimplex y t) l.succ = (t : ℝ) * y.1 l := fun _ _ _ => rfl
    rw [Finset.sum_filter, Fin.sum_univ_succ]
    simp only [h0, hs, (Fin.succ_ne_zero j').symm, ↓reduceIte, zero_add, Fin.succ_inj, hcone]
    change (∑ x_1, if (ConcreteCategory.hom f) x_1 = j' then (t : ℝ) * x.1 x_1 else 0) =
      (t : ℝ) * (FunOnFinite.linearMap ℝ ℝ (⇑(ConcreteCategory.hom f)) x.1) j'
    rw [FunOnFinite.linearMap_apply_apply, Finset.sum_filter, Finset.mul_sum]
    exact Finset.sum_congr rfl (fun l _ => by split_ifs <;> ring)

/-- Prepend the unique arrow from an initial object `x₀` to a composable chain in `C`. -/
def prependInitial {C : Type u} [Category.{0} C] (x₀ : C) (hx₀ : IsInitial x₀)
    {m : ℕ} (c : ComposableArrows C m) : ComposableArrows C (m + 1) :=
  ComposableArrows.precomp c (hx₀.to (c.obj 0))

lemma prependInitial_whisker {C : Type u} [Category.{0} C] (x₀ : C) (hx₀ : IsInitial x₀)
    {m m' : SimplexCategory} (f : m ⟶ m') (c : ComposableArrows C m'.len) :
    (nerve C).map (extendSimplexHom f).op (prependInitial x₀ hx₀ c) =
      prependInitial x₀ hx₀ ((nerve C).map f.op c) := by
  have hobj : ∀ i : Fin (m.len + 2),
      ((nerve C).map (extendSimplexHom f).op (prependInitial x₀ hx₀ c)).obj i =
      (prependInitial x₀ hx₀ ((nerve C).map f.op c)).obj i := by
    intro i
    cases i using Fin.cases with
    | zero => rfl
    | succ i' => rfl
  refine CategoryTheory.Functor.ext hobj (fun i j hij => ?_)
  cases i using Fin.cases with
  | zero => exact hx₀.hom_ext _ _
  | succ i' =>
    cases j using Fin.cases with
    | zero => exact absurd (leOfHom hij) (by simp)
    | succ j' =>
      have h1 : ((nerve C).map (extendSimplexHom f).op (prependInitial x₀ hx₀ c)).map hij =
          c.map (homOfLE (f.toOrderHom.monotone (Fin.succ_le_succ_iff.mp (leOfHom hij)))) := rfl
      have h2 : (prependInitial x₀ hx₀ ((nerve C).map f.op c)).map hij =
          c.map (homOfLE (f.toOrderHom.monotone (Fin.succ_le_succ_iff.mp (leOfHom hij)))) := rfl
      have he1 : eqToHom (hobj i'.succ) = 𝟙 (c.obj (f.toOrderHom i')) := rfl
      have he2 : eqToHom (hobj j'.succ).symm = 𝟙 (c.obj (f.toOrderHom j')) := rfl
      rw [h1, h2, he1, he2]
      exact (Category.id_comp _).symm.trans (congrArg (𝟙 _ ≫ ·) (Category.comp_id _).symm)

lemma contractible_nerve_of_isInitial {C : Type u} [Category.{0} C]
    (x₀ : C) (hx₀ : IsInitial x₀) :
    ∃ (pt : |(nerve C)|),
      Nonempty (ContinuousMap.Homotopy
        (ContinuousMap.const |(nerve C)| pt) (ContinuousMap.id |(nerve C)|)) := by
  let pt : |(nerve C)| :=
    SSet.toTop.map ((@SSet.yonedaEquiv (nerve C) _).symm (ComposableArrows.mk₀ x₀))
      (⦋0⦌.toTopHomeo.symm default)
  -- Build φ : |nerve C| ⟶ TopCat.of C(I, |nerve C|) via sSetTopAdj
  let α : nerve C ⟶ TopCat.toSSet.obj (TopCat.of C(I, |(nerve C)|)) :=
    { app := fun m => ↾fun c =>
        ((TopCat.of C(I, |(nerve C)|)).toSSetObjEquiv m).symm
          (ContinuousMap.curry
            ⟨fun p : stdSimplex ℝ (Fin (m.unop.len + 1)) × I =>
              SSet.toTop.map ((@SSet.yonedaEquiv (nerve C) _).symm (prependInitial x₀ hx₀ c))
                (⦋m.unop.len + 1⦌.toTopHomeo.symm (coneSimplex p.1 p.2)),
              (SSet.toTop.map ((@SSet.yonedaEquiv (nerve C) _).symm (prependInitial x₀ hx₀ c))).hom.continuous.comp
                (⦋m.unop.len + 1⦌.toTopHomeo.symm.continuous.comp continuous_coneSimplex)⟩)
      naturality := fun {m₁ m₂} f => by
        apply ConcreteCategory.hom_ext
        intro c
        apply ((TopCat.of C(I, |(nerve C)|)).toSSetObjEquiv m₂).injective
        ext x t
        change SSet.toTop.map ((@SSet.yonedaEquiv (nerve C) _).symm (prependInitial x₀ hx₀ ((nerve C).map f c)))
            (⦋m₂.unop.len + 1⦌.toTopHomeo.symm (coneSimplex x t)) =
          SSet.toTop.map ((@SSet.yonedaEquiv (nerve C) _).symm (prependInitial x₀ hx₀ c))
            (⦋m₁.unop.len + 1⦌.toTopHomeo.symm (coneSimplex (stdSimplex.map f.unop x) t))
        rw [← stdSimplex_map_extendSimplexHom,
          SimplexCategory.toTopHomeo_symm_naturality_apply,
          ← ConcreteCategory.comp_apply, ← Functor.map_comp]
        congr 3
        apply SSet.yonedaEquiv.injective
        simp only [SSet.yonedaEquiv_comp, Equiv.apply_symm_apply]
        exact (prependInitial_whisker x₀ hx₀ f.unop c).symm }
  let φ : |(nerve C)| ⟶ TopCat.of C(I, |(nerve C)|) := (sSetTopAdj.homEquiv _ _).symm α
  let H : C(I × |(nerve C)|, |(nerve C)|) :=
    (ContinuousMap.uncurry φ.hom).comp ContinuousMap.prodSwap
  have hH0 : φ ≫ ev0 |(nerve C)| = TopCat.ofHom (ContinuousMap.const |(nerve C)| pt) := by
    apply (sSetTopAdj.homEquiv _ _).injective
    ext m c
    apply (|(nerve C)|.toSSetObjEquiv m).injective
    ext x
    simp only [φ, Adjunction.homEquiv_naturality_right, Equiv.apply_symm_apply]
    change SSet.toTop.map ((@SSet.yonedaEquiv (nerve C) _).symm (prependInitial x₀ hx₀ c))
        (⦋m.unop.len + 1⦌.toTopHomeo.symm (coneSimplex x 0)) = pt
    let v0 : ⦋0⦌ ⟶ ⦋m.unop.len + 1⦌ :=
      SimplexCategory.Hom.mk { toFun := fun _ => (0 : Fin (m.unop.len + 2)),
                               monotone' := fun _ _ _ => le_rfl }
    have hv0 : ∀ l : Fin 1, v0 l = 0 := fun _ => rfl
    have hdef : (default : stdSimplex ℝ (Fin 1)).1 0 = 1 := by
      simpa using (default : stdSimplex ℝ (Fin 1)).2.2
    have hcone0 : coneSimplex x 0 = stdSimplex.map v0 (default : stdSimplex ℝ (Fin 1)) := by
      ext j
      simp only [stdSimplex.map_coe, FunOnFinite.linearMap_apply_apply]
      cases j using Fin.cases with
      | zero =>
        change 1 - ((0 : I) : ℝ) =
          ∑ l ∈ Finset.univ.filter (fun l : Fin 1 => v0 l = 0),
            (default : stdSimplex ℝ (Fin 1)).1 l
        simp [hv0, hdef]
      | succ j' =>
        change ((0 : I) : ℝ) * x.1 j' =
          ∑ l ∈ Finset.univ.filter (fun l : Fin 1 => v0 l = j'.succ),
            (default : stdSimplex ℝ (Fin 1)).1 l
        simp [hv0, (Fin.succ_ne_zero j').symm]
    rw [hcone0, SimplexCategory.toTopHomeo_symm_naturality_apply,
      ← ConcreteCategory.comp_apply, ← Functor.map_comp]
    apply congrArg (fun g : (Δ[0] : SSet.{u}) ⟶ nerve C =>
      SSet.toTop.map g (⦋0⦌.toTopHomeo.symm default))
    apply SSet.yonedaEquiv.injective
    simp only [SSet.yonedaEquiv_comp]
    exact CategoryTheory.Functor.ext (fun i => by fin_cases i; rfl) (fun i j _ => by
      fin_cases i; fin_cases j; exact hx₀.hom_ext _ _)
  have hH1 : φ ≫ TopCat.ofHom ⟨fun ψ => ψ 1, continuous_eval_const 1⟩ = 𝟙 |(nerve C)| := by
    apply (sSetTopAdj.homEquiv _ _).injective
    ext m c
    apply (|(nerve C)|.toSSetObjEquiv m).injective
    ext x
    simp only [φ, Adjunction.homEquiv_naturality_right, Equiv.apply_symm_apply]
    have hunit : (|(nerve C)|.toSSetObjEquiv m ((sSetTopAdj.unit.app (nerve C)).app m c)) x =
        SSet.toTop.map (SSet.yonedaEquiv.symm c) (m.unop.toTopHomeo.symm x) := by
      have h1 := sSetTopAdj_unit_app_app_down (nerve C) m c
      change ConcreteCategory.hom (((sSetTopAdj.unit.app (nerve C)).app m c).down :
          SimplexCategory.toTop.obj m.unop ⟶ |(nerve C)|) (ULift.up x) = _
      rw [h1]
      rfl
    change SSet.toTop.map ((@SSet.yonedaEquiv (nerve C) _).symm (prependInitial x₀ hx₀ c))
        (⦋m.unop.len + 1⦌.toTopHomeo.symm (coneSimplex x 1)) =
      (|(nerve C)|.toSSetObjEquiv m ((sSetTopAdj.unit.app (nerve C)).app m c)) x
    rw [hunit]
    have hd0 : ∀ l : Fin (m.unop.len + 1),
        (SimplexCategory.δ (0 : Fin (m.unop.len + 2))) l = l.succ := fun _ => rfl
    have hcone1 : coneSimplex x 1 = stdSimplex.map (SimplexCategory.δ (0 : Fin (m.unop.len + 2))) x := by
      ext j
      simp only [stdSimplex.map_coe, FunOnFinite.linearMap_apply_apply]
      cases j using Fin.cases with
      | zero =>
        change 1 - ((1 : I) : ℝ) =
          ∑ l ∈ Finset.univ.filter (fun l : Fin (m.unop.len + 1) =>
            (SimplexCategory.δ (0 : Fin (m.unop.len + 2))) l = 0), x.1 l
        simp [hd0, Fin.succ_ne_zero]
      | succ j' =>
        change ((1 : I) : ℝ) * x.1 j' =
          ∑ l ∈ Finset.univ.filter (fun l : Fin (m.unop.len + 1) =>
            (SimplexCategory.δ (0 : Fin (m.unop.len + 2))) l = j'.succ), x.1 l
        simp [hd0, Fin.succ_inj, Finset.sum_filter]
    rw [hcone1, SimplexCategory.toTopHomeo_symm_naturality_apply,
      ← ConcreteCategory.comp_apply, ← Functor.map_comp]
    apply congrArg (fun g : (Δ[m.unop.len] : SSet.{u}) ⟶ nerve C =>
      SSet.toTop.map g (m.unop.toTopHomeo.symm x))
    apply SSet.yonedaEquiv.injective
    simp only [SSet.yonedaEquiv_comp, Equiv.apply_symm_apply]
    refine CategoryTheory.Functor.ext (fun i => rfl) (fun i j hij => ?_)
    change c.map hij = eqToHom rfl ≫ c.map hij ≫ eqToHom rfl
    simp
  exact ⟨pt, ⟨⟨H, fun a => ConcreteCategory.congr_hom hH0 a,
    fun a => ConcreteCategory.congr_hom hH1 a⟩⟩⟩

lemma isHtpyEquiv_of_contractible {X Y : TopCat.{u}} (f : X ⟶ Y)
    (x₀ : X) (Hx : ContinuousMap.Homotopy (ContinuousMap.const X x₀) (ContinuousMap.id X))
    (y₀ : Y) (Hy : ContinuousMap.Homotopy (ContinuousMap.const Y y₀) (ContinuousMap.id Y)) :
    IsHtpyEquiv f := by
  let g : Y ⟶ X := TopCat.ofHom (ContinuousMap.const Y x₀)
  refine ⟨g, ⟨Hx⟩, ⟨?_⟩⟩
  have hconst : ContinuousMap.Homotopy (ContinuousMap.const Y (f x₀)) (ContinuousMap.const Y y₀) :=
    ⟨⟨fun p => Hy (σ p.1, f x₀),
      Hy.continuous.comp ((unitInterval.continuous_symm.comp continuous_fst).prodMk continuous_const)⟩,
     fun _ => by change Hy (σ 0, f x₀) = _; rw [unitInterval.symm_zero, Hy.apply_one]; rfl,
     fun _ => by change Hy (σ 1, f x₀) = _; rw [unitInterval.symm_one, Hy.apply_zero]; rfl⟩
  exact hconst.trans Hy

lemma isHtpyEquiv_comparison_stdSimplex (n k : ℕ) (hk : k ≤ n) :
    IsHtpyEquiv (SSet.toTop.map (comparison (Δ[k] : SSet.{u}) n)) := by
  let kObj : SimplexCategory.Truncated n := ⟨⦋k⦌, hk⟩
  let x₀ : (restricted (Δ[k] : SSet.{u}) n).Elements :=
    ⟨op kObj, SSet.stdSimplex.objEquiv.symm (𝟙 ⦋k⦌)⟩
  have hx₀ : IsInitial x₀ :=
    IsInitial.ofUniqueHom
      (fun y => ⟨(ObjectProperty.homMk (SSet.stdSimplex.objEquiv y.2)).op, by
        change (Δ[k] : SSet.{u}).map (SSet.stdSimplex.objEquiv y.2).op
            (SSet.stdSimplex.objEquiv.symm (𝟙 ⦋k⦌)) = y.2
        apply SSet.stdSimplex.objEquiv.injective
        change SSet.stdSimplex.objEquiv y.2 ≫ 𝟙 ⦋k⦌ = SSet.stdSimplex.objEquiv y.2
        exact Category.comp_id _⟩)
      (fun y f => by
        ext
        apply Quiver.Hom.unop_inj
        apply ObjectProperty.hom_ext
        have hf := f.property
        change (Δ[k] : SSet.{u}).map f.val.unop.hom.op
            (SSet.stdSimplex.objEquiv.symm (𝟙 ⦋k⦌)) = y.2 at hf
        have hf' := congrArg SSet.stdSimplex.objEquiv hf
        change f.val.unop.hom ≫ 𝟙 ⦋k⦌ = SSet.stdSimplex.objEquiv y.2 at hf'
        rw [Category.comp_id] at hf'
        exact hf')
  obtain ⟨pt₁, ⟨Hx⟩⟩ := contractible_nerve_of_isInitial x₀ hx₀
  let pt₂ : |(Δ[k] : SSet.{u})| := ⦋k⦌.toTopHomeo.symm (stdSimplex.vertex 0)
  let Hy_simplex : ContinuousMap.Homotopy
      (ContinuousMap.const (stdSimplex ℝ (Fin (k + 1))) (stdSimplex.vertex 0))
      (ContinuousMap.id (stdSimplex ℝ (Fin (k + 1)))) :=
    ⟨⟨fun p => ⟨fun i => (1 - (p.1 : ℝ)) * (stdSimplex.vertex (S := ℝ) (0 : Fin (k + 1))).1 i +
          (p.1 : ℝ) * p.2.1 i,
        fun i => add_nonneg
          (mul_nonneg (by have := p.1.2.2; linarith) ((stdSimplex.vertex 0).2.1 i))
          (mul_nonneg p.1.2.1 (p.2.2.1 i)),
        by
          simp only [Finset.sum_add_distrib, ← Finset.mul_sum,
            (stdSimplex.vertex (S := ℝ) (0 : Fin (k + 1))).2.2, p.2.2.2, mul_one]
          ring⟩,
      Continuous.subtype_mk (continuous_pi (fun i =>
        ((continuous_const.sub (continuous_subtype_val.comp continuous_fst)).mul continuous_const).add
          ((continuous_subtype_val.comp continuous_fst).mul
            ((continuous_apply i).comp (continuous_subtype_val.comp continuous_snd))))) _⟩,
     fun x => by ext i; simp,
     fun x => by ext i; simp⟩
  let Hy : ContinuousMap.Homotopy
      (ContinuousMap.const |(Δ[k] : SSet.{u})| pt₂) (ContinuousMap.id |(Δ[k] : SSet.{u})|) :=
    ⟨⟨fun p => ⦋k⦌.toTopHomeo.symm (Hy_simplex (p.1, ⦋k⦌.toTopHomeo p.2)),
      ⦋k⦌.toTopHomeo.symm.continuous.comp (Hy_simplex.continuous.comp
        (continuous_fst.prodMk (⦋k⦌.toTopHomeo.continuous.comp continuous_snd)))⟩,
     fun x => by change ⦋k⦌.toTopHomeo.symm (Hy_simplex (0, ⦋k⦌.toTopHomeo x)) = pt₂
                 rw [Hy_simplex.apply_zero]; rfl,
     fun x => by change ⦋k⦌.toTopHomeo.symm (Hy_simplex (1, ⦋k⦌.toTopHomeo x)) = x
                 rw [Hy_simplex.apply_one]; simp⟩
  exact isHtpyEquiv_of_contractible _ pt₁ Hx pt₂ Hy

end ContractibleNerve

/-!
### Section 5: Functoriality and colimit/mono preservation of `homotopyColimit · n`
-/

section HomotopyColimitFunctor

def homotopyColimitFunctor (n : ℕ) : SSet.{u} ⥤ SSet.{u} where
  obj K := homotopyColimit K n
  map f := nerveMap (CategoryOfElements.map (Functor.whiskerLeft (SimplexCategory.Truncated.inclusion n).op f))
  map_id K := by
    have hF : CategoryOfElements.map (Functor.whiskerLeft (SimplexCategory.Truncated.inclusion n).op (𝟙 K)) =
        𝟭 (restricted K n).Elements :=
      CategoryTheory.Functor.ext (fun _ => rfl) (fun _ _ f => by
        ext; change f.val = (𝟙 _ ≫ f ≫ 𝟙 _).val; simp)
    rw [hF]
    rfl
  map_comp f g := by
    have hF : CategoryOfElements.map (Functor.whiskerLeft (SimplexCategory.Truncated.inclusion n).op (f ≫ g)) =
        CategoryOfElements.map (Functor.whiskerLeft (SimplexCategory.Truncated.inclusion n).op f) ⋙
        CategoryOfElements.map (Functor.whiskerLeft (SimplexCategory.Truncated.inclusion n).op g) :=
      CategoryTheory.Functor.ext (fun _ => rfl) (fun _ _ h => by
        ext; change h.val = (𝟙 _ ≫ h ≫ 𝟙 _).val; simp)
    rw [hF]
    rfl

lemma comparison_naturality (n : ℕ) {K L : SSet.{u}} (f : K ⟶ L) :
    (homotopyColimitFunctor n).map f ≫ comparison L n = comparison K n ≫ f := by
  ext m c
  change L.map (firstVertexMap _).op (f.app _ (c.obj 0).2) =
    f.app m (K.map (firstVertexMap c).op (c.obj 0).2)
  have hnat := ConcreteCategory.congr_hom (f.naturality (firstVertexMap c).op) (c.obj 0).2
  exact hnat.symm

def homotopyColimitTo (K : SSet.{u}) (n m : ℕ)
    (s : ComposableArrows (restricted K n).Elements m) :
    Σ (c : ComposableArrows (SimplexCategory.Truncated n)ᵒᵖ m),
      K.obj (op (c.obj 0).unop.obj) :=
  ⟨s ⋙ CategoryOfElements.π (restricted K n), (s.obj 0).2⟩

def homotopyColimitInv (K : SSet.{u}) (n m : ℕ)
    (p : Σ (c : ComposableArrows (SimplexCategory.Truncated n)ᵒᵖ m),
      K.obj (op (c.obj 0).unop.obj)) :
    ComposableArrows (restricted K n).Elements m where
  obj i := ⟨p.1.obj i, (restricted K n).map (p.1.map (homOfLE (Fin.zero_le i))) p.2⟩
  map {i j} h :=
    ⟨p.1.map h, by
      change (restricted K n).map (p.1.map h)
          ((restricted K n).map (p.1.map (homOfLE (Fin.zero_le i))) p.2) =
        (restricted K n).map (p.1.map (homOfLE (Fin.zero_le j))) p.2
      rw [← Functor.map_comp_apply, ← p.1.map_comp]
      congr 2⟩
  map_id i := Subtype.ext (p.1.map_id i)
  map_comp f g := Subtype.ext (p.1.map_comp f g)

def homotopyColimitEquiv (K : SSet.{u}) (n : ℕ) (m : SimplexCategoryᵒᵖ) :
    (homotopyColimit K n).obj m ≃
      Σ (c : ComposableArrows (SimplexCategory.Truncated n)ᵒᵖ m.unop.len),
        K.obj (op (c.obj 0).unop.obj) where
  toFun := homotopyColimitTo K n m.unop.len
  invFun := homotopyColimitInv K n m.unop.len
  left_inv s := by
    have heqToHom : ∀ {x y : (restricted K n).Elements} (h : x = y),
        (eqToHom h).val = eqToHom (congrArg (fun z : (restricted K n).Elements => z.1) h) := by
      rintro x _ rfl; simp
    refine CategoryTheory.Functor.ext (fun i =>
      Sigma.ext rfl (heq_of_eq (s.map (homOfLE (Fin.zero_le i))).property)) (fun i j hij => ?_)
    apply Subtype.ext
    rw [CategoryOfElements.comp_val, CategoryOfElements.comp_val]
    erw [heqToHom, heqToHom]
    change (s.map hij).val = 𝟙 _ ≫ (s.map hij).val ≫ 𝟙 _
    simp
  right_inv p := by
    refine Sigma.ext rfl (heq_of_eq ?_)
    have h0 : p.1.map (homOfLE (Fin.zero_le (0 : Fin (m.unop.len + 1)))) = 𝟙 _ := p.1.map_id 0
    change (restricted K n).map (p.1.map (homOfLE (Fin.zero_le (0 : Fin (m.unop.len + 1))))) p.2 = p.2
    rw [h0]
    simp

lemma homotopyColimitEquiv_naturality (n : ℕ) {K L : SSet.{u}} (f : K ⟶ L) (m : SimplexCategoryᵒᵖ)
    (s : ((homotopyColimitFunctor n).obj K).obj m) :
    homotopyColimitEquiv L n m (((homotopyColimitFunctor n).map f).app m s) =
      ⟨(homotopyColimitEquiv K n m s).1, f.app _ (homotopyColimitEquiv K n m s).2⟩ := by
  refine Sigma.ext ?_ (heq_of_eq rfl)
  exact CategoryTheory.Functor.ext (fun i => rfl) (fun i j hij => by
    change (s.map hij).val = eqToHom rfl ≫ (s.map hij).val ≫ eqToHom rfl
    simp)

lemma homotopyColimitFunctor_preserves_mono (n : ℕ) {K L : SSet.{u}} (f : K ⟶ L) [Mono f] :
    Mono ((homotopyColimitFunctor n).map f) := by
  rw [NatTrans.mono_iff_mono_app]
  intro m
  rw [mono_iff_injective]
  intro s₁ s₂ h
  apply (homotopyColimitEquiv K n m).injective
  have h' := congrArg (homotopyColimitEquiv L n m) h
  rw [homotopyColimitEquiv_naturality, homotopyColimitEquiv_naturality] at h'
  cases hs₁ : homotopyColimitEquiv K n m s₁ with
  | mk c₁ x₁ =>
    cases hs₂ : homotopyColimitEquiv K n m s₂ with
    | mk c₂ x₂ =>
      rw [hs₁, hs₂] at h'
      have hc : c₁ = c₂ := (Sigma.ext_iff.mp h').1
      subst hc
      have hx : f.app (op (c₁.obj 0).unop.obj) x₁ = f.app (op (c₁.obj 0).unop.obj) x₂ :=
        eq_of_heq (Sigma.ext_iff.mp h').2
      have hinj : Function.Injective (f.app (op (c₁.obj 0).unop.obj)) :=
        (mono_iff_injective _).mp inferInstance
      exact Sigma.ext rfl (heq_of_eq (hinj hx))

lemma homotopyColimitFunctor_preservesColimitsOfShape (n : ℕ)
    (J : Type v) [Category.{w} J] :
    PreservesColimitsOfShape J (homotopyColimitFunctor.{u} n) := by
  constructor
  intro F
  constructor
  intro c hc
  refine ⟨evaluationJointlyReflectsColimits _ (fun m => ?_)⟩
  have hceval : ∀ k : SimplexCategoryᵒᵖ,
      IsColimit (((evaluation _ _).obj k).mapCocone c) := fun k =>
    isColimitOfPreserves ((evaluation _ _).obj k) hc
  let mkCocone : ∀ (s : Cocone (F ⋙ homotopyColimitFunctor n ⋙ (evaluation _ _).obj m))
      (c0 : ComposableArrows (SimplexCategory.Truncated n)ᵒᵖ m.unop.len),
      Cocone (F ⋙ (evaluation _ _).obj (op (c0.obj 0).unop.obj)) := fun s c0 =>
    { pt := s.pt
      ι :=
        { app := fun j => ↾fun x =>
            (s.ι.app j) ((homotopyColimitEquiv (F.obj j) n m).symm ⟨c0, x⟩)
          naturality := fun {j₁ j₂} u => by
            apply ConcreteCategory.hom_ext
            intro x
            have hnat := ConcreteCategory.congr_hom (s.ι.naturality u)
              ((homotopyColimitEquiv (F.obj j₁) n m).symm ⟨c0, x⟩)
            have hmap : ((homotopyColimitFunctor n).map (F.map u)).app m
                ((homotopyColimitEquiv (F.obj j₁) n m).symm ⟨c0, x⟩) =
                (homotopyColimitEquiv (F.obj j₂) n m).symm
                  ⟨c0, (F.map u).app (op (c0.obj 0).unop.obj) x⟩ := by
              apply (homotopyColimitEquiv (F.obj j₂) n m).injective
              refine (homotopyColimitEquiv_naturality n (F.map u) m _).trans ?_
              rw [Equiv.apply_symm_apply, Equiv.apply_symm_apply]
            change (s.ι.app j₂) ((homotopyColimitEquiv (F.obj j₂) n m).symm
                ⟨c0, (F.map u).app (op (c0.obj 0).unop.obj) x⟩) =
              (s.ι.app j₁) ((homotopyColimitEquiv (F.obj j₁) n m).symm ⟨c0, x⟩)
            rw [← hmap]
            exact hnat } }
  exact
    { desc := fun s => ↾fun a =>
        let p := homotopyColimitEquiv c.pt n m a
        (hceval (op (p.1.obj 0).unop.obj)).desc (mkCocone s p.1) p.2
      fac := fun s j => by
        apply ConcreteCategory.hom_ext
        intro a
        let p := homotopyColimitEquiv (F.obj j) n m a
        have heq : homotopyColimitEquiv c.pt n m (((homotopyColimitFunctor n).map (c.ι.app j)).app m a) =
            ⟨p.1, (c.ι.app j).app (op (p.1.obj 0).unop.obj) p.2⟩ :=
          homotopyColimitEquiv_naturality n (c.ι.app j) m a
        have hfac := ConcreteCategory.congr_hom ((hceval (op (p.1.obj 0).unop.obj)).fac (mkCocone s p.1) j) p.2
        have hsymm : (homotopyColimitEquiv (F.obj j) n m).symm ⟨p.1, p.2⟩ = a :=
          (homotopyColimitEquiv (F.obj j) n m).symm_apply_apply a
        have hdesc : (hceval (op ((homotopyColimitEquiv c.pt n m
              (((homotopyColimitFunctor n).map (c.ι.app j)).app m a)).1.obj 0).unop.obj)).desc
            (mkCocone s (homotopyColimitEquiv c.pt n m
              (((homotopyColimitFunctor n).map (c.ι.app j)).app m a)).1)
            (homotopyColimitEquiv c.pt n m
              (((homotopyColimitFunctor n).map (c.ι.app j)).app m a)).2 =
            (hceval (op (p.1.obj 0).unop.obj)).desc (mkCocone s p.1)
              ((c.ι.app j).app (op (p.1.obj 0).unop.obj) p.2) := by
          rw [heq]
        exact hdesc.trans (by simpa [mkCocone, hsymm] using hfac)
      uniq := fun s f hf => by
        apply ConcreteCategory.hom_ext
        intro a
        cases hpa : homotopyColimitEquiv c.pt n m a with
        | mk c0 x0 =>
          have ha : a = (homotopyColimitEquiv c.pt n m).symm ⟨c0, x0⟩ := by
            rw [← hpa]
            exact ((homotopyColimitEquiv c.pt n m).symm_apply_apply a).symm
          let g : c.pt.obj (op (c0.obj 0).unop.obj) ⟶ s.pt :=
            ↾fun x => f ((homotopyColimitEquiv c.pt n m).symm ⟨c0, x⟩)
          have huniq : g = (hceval (op (c0.obj 0).unop.obj)).desc (mkCocone s c0) := by
            refine (hceval (op (c0.obj 0).unop.obj)).uniq (mkCocone s c0) g (fun j => ?_)
            apply ConcreteCategory.hom_ext
            intro x
            have hfj := ConcreteCategory.congr_hom (hf j)
              ((homotopyColimitEquiv (F.obj j) n m).symm ⟨c0, x⟩)
            have hmap : ((homotopyColimitFunctor n).map (c.ι.app j)).app m
                ((homotopyColimitEquiv (F.obj j) n m).symm ⟨c0, x⟩) =
                (homotopyColimitEquiv c.pt n m).symm
                  ⟨c0, (c.ι.app j).app (op (c0.obj 0).unop.obj) x⟩ := by
              apply (homotopyColimitEquiv c.pt n m).injective
              refine (homotopyColimitEquiv_naturality n (c.ι.app j) m _).trans ?_
              rw [Equiv.apply_symm_apply, Equiv.apply_symm_apply]
            change f ((homotopyColimitEquiv c.pt n m).symm
                ⟨c0, (c.ι.app j).app (op (c0.obj 0).unop.obj) x⟩) =
              (s.ι.app j) ((homotopyColimitEquiv (F.obj j) n m).symm ⟨c0, x⟩)
            rw [← hmap]
            exact hfj
          have hfx : f ((homotopyColimitEquiv c.pt n m).symm ⟨c0, x0⟩) =
              (hceval (op (c0.obj 0).unop.obj)).desc (mkCocone s c0) x0 :=
            ConcreteCategory.congr_hom huniq x0
          conv_lhs => rw [ha]
          rw [hfx]
          change _ = (hceval (op ((homotopyColimitEquiv c.pt n m a).1.obj 0).unop.obj)).desc
            (mkCocone s (homotopyColimitEquiv c.pt n m a).1) (homotopyColimitEquiv c.pt n m a).2
          rw [hpa] }

end HomotopyColimitFunctor

/-!
### Section 6: Induction on dimension `d ≤ n + 1` and proof of `main`
-/

section MainProof

lemma isEmpty_toTop_of_hasDimensionLT_zero (K : SSet.{u}) [K.HasDimensionLT 0] :
    IsEmpty |K| := by
  refine ⟨fun x => ?_⟩
  let f : |K| ⟶ TopCat.of PEmpty.{u + 1} :=
    (sSetTopAdj.homEquiv _ _).symm
      { app := fun m => ↾fun s => by
          exfalso
          obtain ⟨d, _, _, y, _⟩ := K.exists_nonDegenerate s
          exact absurd (K.dim_lt_of_nonDegenerate y 0) (Nat.not_lt_zero d)
        naturality := fun {m₁ m₂} _ => by
          apply ConcreteCategory.hom_ext
          intro s
          obtain ⟨d, _, _, y, _⟩ := K.exists_nonDegenerate s
          exact False.elim (Nat.not_lt_zero d (K.dim_lt_of_nonDegenerate y 0)) }
  exact (f x).elim

lemma isEmpty_toTop_homotopyColimit_of_hasDimensionLT_zero (K : SSet.{u}) (n : ℕ)
    [K.HasDimensionLT 0] :
    IsEmpty |homotopyColimit K n| := by
  refine ⟨fun x => ?_⟩
  let f : |homotopyColimit K n| ⟶ TopCat.of PEmpty.{u + 1} :=
    (sSetTopAdj.homEquiv _ _).symm
      { app := fun m => ↾fun s => by
          exfalso
          obtain ⟨d, _, _, y, _⟩ := K.exists_nonDegenerate (s.obj 0).2
          exact absurd (K.dim_lt_of_nonDegenerate y 0) (Nat.not_lt_zero d)
        naturality := fun {m₁ m₂} _ => by
          apply ConcreteCategory.hom_ext
          intro s
          obtain ⟨d, _, _, y, _⟩ := K.exists_nonDegenerate (s.obj 0).2
          exact False.elim (Nat.not_lt_zero d (K.dim_lt_of_nonDegenerate y 0)) }
  exact (f x).elim

lemma isHtpyEquiv_of_cofan {J : Type u} {A : SSet.{u}}
    (cof : Cofan (fun _ : J => A)) (hcof : IsColimit cof) (n : ℕ)
    [PreservesColimitsOfShape (Discrete J) (homotopyColimitFunctor.{u} n)]
    (hA : IsHtpyEquiv (SSet.toTop.map (comparison A n))) :
    IsHtpyEquiv (SSet.toTop.map (comparison cof.pt n)) := by
  let hcolL : IsColimit ((homotopyColimitFunctor n ⋙ SSet.toTop).mapCocone cof) :=
    isColimitOfPreserves (homotopyColimitFunctor n ⋙ SSet.toTop) hcof
  let hcolR : IsColimit (SSet.toTop.mapCocone cof) :=
    isColimitOfPreserves SSet.toTop hcof
  let F_L : J → TopCat.{u} := fun _ => (homotopyColimitFunctor n ⋙ SSet.toTop).obj A
  let F_R : J → TopCat.{u} := fun _ => SSet.toTop.obj A
  let cocL : Cocone (Discrete.functor (fun _ : J => A) ⋙ homotopyColimitFunctor n ⋙ SSet.toTop) :=
    { pt := ∐ F_L
      ι := Discrete.natTrans (fun x => Sigma.ι F_L x.as) }
  let cocR : Cocone (Discrete.functor (fun _ : J => A) ⋙ SSet.toTop) :=
    { pt := ∐ F_R
      ι := Discrete.natTrans (fun x => Sigma.ι F_R x.as) }
  let eL : (∐ F_L) ≅ (homotopyColimitFunctor n ⋙ SSet.toTop).obj cof.pt :=
    { hom := Sigma.desc (f := F_L) (fun j => (homotopyColimitFunctor n ⋙ SSet.toTop).map (cof.inj j))
      inv := hcolL.desc cocL
      hom_inv_id := by
        apply Sigma.hom_ext
        intro j
        rw [Category.comp_id, ← Category.assoc, Sigma.ι_desc]
        exact hcolL.fac cocL ⟨j⟩
      inv_hom_id := by
        refine hcolL.hom_ext (fun ⟨j⟩ => ?_)
        rw [← Category.assoc, hcolL.fac cocL ⟨j⟩]
        exact (Sigma.ι_desc _ j).trans (Category.comp_id _).symm }
  let eR : (∐ F_R) ≅ SSet.toTop.obj cof.pt :=
    { hom := Sigma.desc (f := F_R) (fun j => SSet.toTop.map (cof.inj j))
      inv := hcolR.desc cocR
      hom_inv_id := by
        apply Sigma.hom_ext
        intro j
        rw [Category.comp_id, ← Category.assoc, Sigma.ι_desc]
        exact hcolR.fac cocR ⟨j⟩
      inv_hom_id := by
        refine hcolR.hom_ext (fun ⟨j⟩ => ?_)
        rw [← Category.assoc, hcolR.fac cocR ⟨j⟩]
        exact (Sigma.ι_desc _ j).trans (Category.comp_id _).symm }
  let fA : ∀ j : J, F_L j ⟶ F_R j := fun _ => SSet.toTop.map (comparison A n)
  have hcomm : eL.hom ≫ SSet.toTop.map (comparison cof.pt n) =
      Limits.Sigma.map fA ≫ eR.hom := by
    apply Sigma.hom_ext
    intro j
    dsimp only [eL, eR]
    rw [← Category.assoc, Sigma.ι_desc, ← Category.assoc, Sigma.ι_map, Category.assoc, Sigma.ι_desc]
    exact (SSet.toTop.map_comp ((homotopyColimitFunctor n).map (cof.inj j))
        (comparison cof.pt n)).symm.trans
      ((congrArg SSet.toTop.map (comparison_naturality n (cof.inj j))).trans
        (SSet.toTop.map_comp (comparison A n) (cof.inj j)))
  have hsig : IsHtpyEquiv (Limits.Sigma.map fA) :=
    isHtpyEquiv_coproduct fA (fun _ => hA)
  exact isHtpyEquiv_of_comp_right (isHtpyEquiv_of_iso eL)
    (hcomm.symm ▸ isHtpyEquiv_comp hsig (isHtpyEquiv_of_iso eR))

lemma isHtpyEquiv_comparison_of_hasDimensionLT (n : ℕ) :
    ∀ (d : ℕ), d ≤ n + 1 → ∀ (K : SSet.{u}), K.HasDimensionLT d →
      IsHtpyEquiv (SSet.toTop.map (comparison K n)) := by
  intro d
  induction d with
  | zero =>
    intro _ K hK
    have := hK
    have : IsEmpty |K| := isEmpty_toTop_of_hasDimensionLT_zero K
    have : IsEmpty |homotopyColimit K n| :=
      isEmpty_toTop_homotopyColimit_of_hasDimensionLT_zero K n
    exact isHtpyEquiv_of_isEmpty _
  | succ d ih =>
    intro hd K hK
    have := hK
    have hd_le : d ≤ n := Nat.le_of_succ_le_succ hd
    let c := SSet.relativeCellComplex K
    let ac := c.attachCells d (by simp)
    -- Step 1: K.skeleton d has dimension < d, so IH applies to c.F.obj d
    have hFd_dim : (c.F.obj d).HasDimensionLT d := by
      have hsub : SSet.Subcomplex.range (SSet.Subcomplex.ι (⊥ : K.Subcomplex)) ⊔ K.skeleton d =
          K.skeleton d := by simp
      change ((SSet.Subcomplex.range (SSet.Subcomplex.ι (⊥ : K.Subcomplex)) ⊔ K.skeleton d :
          K.Subcomplex) : SSet.{u}).HasDimensionLT d
      rw [hsub]
      constructor
      intro m hm
      ext x
      simp only [Set.top_eq_univ, Set.mem_univ, iff_true]
      by_contra hnd
      have hx_nd : x.1 ∈ K.nonDegenerate m :=
        fun h => hnd (((K.skeleton d).mem_degenerate_iff x).mpr h)
      have hmem := (K.mem_skeleton_obj_iff_of_nonDegenerate ⟨x.1, hx_nd⟩ d).mp x.2
      exact absurd hmem (not_lt.mpr hm)
    have hFd_he : IsHtpyEquiv (SSet.toTop.map (comparison (c.F.obj d) n)) :=
      ih (Nat.le_succ_of_le hd_le) (c.F.obj d) hFd_dim
    -- Step 2: Coproducts of ∂Δ[d] and Δ[d] have IsHtpyEquiv comparison
    have hbdry_he : IsHtpyEquiv (SSet.toTop.map (comparison (∂Δ[d] : SSet.{u}) n)) :=
      ih (Nat.le_succ_of_le hd_le) (∂Δ[d] : SSet.{u}) inferInstance
    have hstd_he : IsHtpyEquiv (SSet.toTop.map (comparison (Δ[d] : SSet.{u}) n)) :=
      isHtpyEquiv_comparison_stdSimplex n d hd_le
    have : PreservesColimitsOfShape (Discrete ac.ι) (homotopyColimitFunctor.{u} n) :=
      homotopyColimitFunctor_preservesColimitsOfShape n (Discrete ac.ι)
    have : PreservesColimitsOfShape WalkingSpan (homotopyColimitFunctor.{u} n) :=
      homotopyColimitFunctor_preservesColimitsOfShape n WalkingSpan
    have hcof1_he : IsHtpyEquiv (SSet.toTop.map (comparison ac.cofan₁.pt n)) :=
      isHtpyEquiv_of_cofan ac.cofan₁ ac.isColimit₁ n hbdry_he
    have hcof2_he : IsHtpyEquiv (SSet.toTop.map (comparison ac.cofan₂.pt n)) :=
      isHtpyEquiv_of_cofan ac.cofan₂ ac.isColimit₂ n hstd_he
    -- Step 3: Apply Brown's Gluing Theorem to the pushout square `ac.isPushout`
    have : Mono ac.m := by
      -- ac.m is a coproduct of monomorphisms ∂Δ[d].ι
      have h1 : ac.m = (IsColimit.coconePointUniqueUpToIso ac.isColimit₁ (coproductIsCoproduct _)).hom ≫
          Limits.Sigma.map (fun _ : ac.ι => (∂Δ[d] : (Δ[d] : SSet.{u}).Subcomplex).ι) ≫
          (IsColimit.coconePointUniqueUpToIso (coproductIsCoproduct _) ac.isColimit₂).hom := by
        refine ac.isColimit₁.hom_ext (fun ⟨j⟩ => ?_)
        simp only [IsColimit.comp_coconePointUniqueUpToIso_hom_assoc, Sigma.ι_map_assoc,
          Cofan.mk_ι_app]
        have h2 : Sigma.ι (fun _ : ac.ι => (Δ[d] : SSet.{u})) j ≫
            (IsColimit.coconePointUniqueUpToIso (coproductIsCoproduct _) ac.isColimit₂).hom =
            ac.cofan₂.inj j :=
          IsColimit.comp_coconePointUniqueUpToIso_hom (coproductIsCoproduct _) ac.isColimit₂ ⟨j⟩
        rw [h2]
        exact ac.hm j
      rw [h1]
      infer_instance
    have : Mono ((homotopyColimitFunctor n).map ac.m) :=
      homotopyColimitFunctor_preserves_mono n ac.m
    have hpo_top : IsPushout (SSet.toTop.map ac.m) (SSet.toTop.map ac.g₁)
        (SSet.toTop.map ac.g₂) (SSet.toTop.map (c.F.map (homOfLE (Nat.le_succ d)))) :=
      ac.isPushout.flip.map SSet.toTop
    have hpo_hc : IsPushout
        (SSet.toTop.map ((homotopyColimitFunctor n).map ac.m))
        (SSet.toTop.map ((homotopyColimitFunctor n).map ac.g₁))
        (SSet.toTop.map ((homotopyColimitFunctor n).map ac.g₂))
        (SSet.toTop.map ((homotopyColimitFunctor n).map (c.F.map (homOfLE (Nat.le_succ d))))) :=
      ac.isPushout.flip.map (homotopyColimitFunctor n ⋙ SSet.toTop)
    have hnat : ∀ {X Y : SSet.{u}} (f : X ⟶ Y),
        SSet.toTop.map ((homotopyColimitFunctor n).map f) ≫ SSet.toTop.map (comparison Y n) =
        SSet.toTop.map (comparison X n) ≫ SSet.toTop.map f := fun f =>
      (SSet.toTop.map_comp ((homotopyColimitFunctor n).map f) (comparison _ n)).symm.trans
        ((congrArg SSet.toTop.map (comparison_naturality n f)).trans
          (SSet.toTop.map_comp (comparison _ n) f))
    have hFsucc_he : IsHtpyEquiv (SSet.toTop.map (comparison (c.F.obj (d + 1)) n)) :=
      gluing_theorem
        (hasHEP_toTop_map_of_mono ((homotopyColimitFunctor n).map ac.m))
        (hasHEP_toTop_map_of_mono ac.m)
        hpo_hc hpo_top
        (hnat ac.m) (hnat ac.g₁) (hnat ac.g₂) (hnat (c.F.map (homOfLE (Nat.le_succ d))))
        hcof1_he hcof2_he hFd_he
    -- Step 4: Since K.HasDimensionLT (d + 1), K.skeleton (d + 1) = ⊤, so c.F.obj (d + 1) ≅ K
    have htop : K.skeleton (d + 1) = ⊤ := by
      rw [SSet.Subcomplex.eq_top_iff_of_hasDimensionLT _ (d + 1)]
      intro i hi x _
      exact K.mem_skeleton x hi
    let eK : c.F.obj (d + 1) ≅ K :=
      SSet.Subcomplex.eqToIso (by change (SSet.Subcomplex.range (SSet.Subcomplex.ι ⊥) ⊔ K.skeleton (d + 1)) = ⊤
                                  simp [htop]) ≪≫ SSet.Subcomplex.topIso K
    have hcommK : SSet.toTop.map ((homotopyColimitFunctor n).map eK.hom) ≫
        SSet.toTop.map (comparison K n) =
        SSet.toTop.map (comparison (c.F.obj (d + 1)) n) ≫ SSet.toTop.map eK.hom :=
      hnat eK.hom
    exact isHtpyEquiv_of_comp_right
      (isHtpyEquiv_of_iso ((homotopyColimitFunctor n ⋙ SSet.toTop).mapIso eK))
      (hcommK.symm ▸ isHtpyEquiv_comp hFsucc_he (isHtpyEquiv_of_iso (SSet.toTop.mapIso eK)))

end MainProof

end OMA.P_mo_176517

theorem OMA.solution : type_of% @OMA.S_mo_176517.main := by
  intro K n hK
  exact OMA.P_mo_176517.weakHomotopyEquivalence_of_isHtpyEquiv
    (OMA.P_mo_176517.isHtpyEquiv_comparison_of_hasDimensionLT n (n + 1) le_rfl K hK)
