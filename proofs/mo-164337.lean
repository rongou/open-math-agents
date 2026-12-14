import OMAStatements.S_mo_164337
import Mathlib

namespace OMA.Aux164337
open Finset OMA.S_mo_164337

variable {n p : ℕ}

def phi (D : Matrix (Fin n) (Fin p) ℝ) (j : Fin p) : Vec n →ₗ[ℝ] ℝ :=
  (LinearMap.proj j).comp (D.transpose.mulVecLin)

theorem phi_apply (D : Matrix (Fin n) (Fin p) ℝ) (j : Fin p) (x : Vec n) :
    phi D j x = (D.transpose.mulVec x) j := rfl

def sg (T : Finset (Fin p)) (j : Fin p) : ℝ := if j ∈ T then 1 else -1

def LS (D : Matrix (Fin n) (Fin p) ℝ) (T : Finset (Fin p)) : Vec n →ₗ[ℝ] ℝ :=
  ∑ j, sg T j • phi D j

theorem LS_apply (D : Matrix (Fin n) (Fin p) ℝ) (T : Finset (Fin p)) (x : Vec n) :
    LS D T x = ∑ j, sg T j * phi D j x := by
  simp [LS, LinearMap.sum_apply]

theorem sg_mul_le (T : Finset (Fin p)) (j : Fin p) (a : ℝ) : sg T j * a ≤ |a| := by
  unfold sg; split_ifs
  · simp [le_abs_self]
  · simp [neg_le_abs]

theorem LS_le (D : Matrix (Fin n) (Fin p) ℝ) (T : Finset (Fin p)) (x : Vec n) :
    LS D T x ≤ l1Value D x := by
  rw [LS_apply, l1Value]
  exact Finset.sum_le_sum fun j _ => sg_mul_le T j _

theorem l1_eq_LS (D : Matrix (Fin n) (Fin p) ℝ) (x : Vec n) :
    l1Value D x = LS D (univ.filter fun j => 0 ≤ phi D j x) x := by
  rw [LS_apply, l1Value]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [← phi_apply]
  unfold sg
  by_cases h : 0 ≤ phi D j x
  · simp [h, abs_of_nonneg h]
  · simp [h, abs_of_neg (not_le.mp h)]

theorem mem_unit_iff (D : Matrix (Fin n) (Fin p) ℝ) (x : Vec n) :
    x ∈ unitPolytope D ↔ ∀ T : Finset (Fin p), LS D T x ≤ 1 := by
  constructor
  · intro h T; exact (LS_le D T x).trans h
  · intro h; show l1Value D x ≤ 1
    rw [l1_eq_LS]; exact h _

section General
variable {ι : Type*} [Fintype ι]

theorem push (w : ι → Vec n →ₗ[ℝ] ℝ) (x u : Vec n) (hx : ∀ k, w k x < 1) :
    ∃ t : ℝ, 0 < t ∧ ∀ k, w k (x + t • u) < 1 := by
  have h1 : ∀ᶠ t in nhds (0:ℝ), ∀ k, w k (x + t • u) < 1 := by
    rw [Filter.eventually_all]
    intro k
    have hc : Continuous fun t : ℝ => w k x + t * w k u := by fun_prop
    have := (hc.tendsto 0).eventually_lt_const (by simpa using hx k)
    filter_upwards [this] with t ht
    simpa [map_add, map_smul] using ht
  have h2 : ∀ᶠ t in nhdsWithin (0:ℝ) (Set.Ioi 0), (∀ k, w k (x + t • u) < 1) ∧ t ∈ Set.Ioi 0 :=
    (h1.filter_mono nhdsWithin_le_nhds).and self_mem_nhdsWithin
  obtain ⟨t, ht, ht0⟩ := h2.exists
  exact ⟨t, ht0, ht⟩

theorem vectorSpan_le_ker (w : Vec n →ₗ[ℝ] ℝ) (F : Set (Vec n)) (c : ℝ) (hF : ∀ x ∈ F, w x = c) :
    vectorSpan ℝ F ≤ LinearMap.ker w := by
  rw [vectorSpan_def, Submodule.span_le]
  rintro _ ⟨a, ha, b, hb, rfl⟩
  simp [hF a ha, hF b hb]

theorem facet_in_hyp (w : ι → Vec n →ₗ[ℝ] ℝ) (A F : Set (Vec n))
    (hA : ∀ x, x ∈ A ↔ ∀ k, w k x ≤ 1) (hF : F.Nonempty) (hexp : IsExposed ℝ A F)
    (hdim : Module.finrank ℝ (affineSpan ℝ F).direction + 1 = n) :
    ∃ k, ∀ x ∈ F, w k x = 1 := by
  obtain ⟨l, hl⟩ := hexp hF
  have hFA : ∀ x ∈ F, x ∈ A := fun x hx => by rw [hl] at hx; exact hx.1
  by_contra hcon
  push Not at hcon
  have hpt : ∀ k, ∃ x ∈ F, w k x < 1 := by
    intro k
    obtain ⟨x, hx, hne⟩ := hcon k
    exact ⟨x, hx, lt_of_le_of_ne ((hA x).1 (hFA x hx) k) hne⟩
  choose xs hxsF hxs using hpt
  obtain ⟨x0, hx0⟩ := hF
  -- average
  set N : ℝ := (Fintype.card ι : ℝ) + 1
  have hN : 0 < N := by positivity
  set xb : Vec n := N⁻¹ • (x0 + ∑ k, xs k) with hxb
  have hlx : ∀ x ∈ F, l x = l x0 := by
    intro x hx
    rw [hl] at hx hx0
    exact le_antisymm (hx0.2 x hx.1) (hx.2 x0 hx0.1)
  have hxbA : ∀ k, w k xb < 1 := by
    intro k
    have h1 : ∀ k', w k (xs k') ≤ 1 := fun k' => (hA _).1 (hFA _ (hxsF k')) k
    have h2 : w k x0 ≤ 1 := (hA _).1 (hFA _ hx0) k
    have hs : ∑ k', w k (xs k') < Fintype.card ι := by
      calc ∑ k', w k (xs k') < ∑ _k' : ι, (1:ℝ) :=
            Finset.sum_lt_sum (fun k' _ => h1 k') ⟨k, Finset.mem_univ _, hxs k⟩
        _ = Fintype.card ι := by simp
    rw [hxb, map_smul, map_add, map_sum, smul_eq_mul, inv_mul_lt_iff₀ hN]
    simp only [N]; linarith
  have hxbF : xb ∈ F := by
    rw [hl]
    refine ⟨(hA _).2 fun k => (hxbA k).le, fun y hy => ?_⟩
    have : l xb = l x0 := by
      rw [hxb, map_smul, map_add, map_sum]
      simp only [hlx _ (hxsF _), Finset.sum_const, Finset.card_univ, nsmul_eq_mul, smul_eq_mul]
      field_simp
      simp only [N]; ring
    rw [this]; rw [hl] at hx0; exact hx0.2 y hy
  by_cases hl0 : l = 0
  · -- F = A, full dimensional
    have hspan : vectorSpan ℝ F = ⊤ := by
      rw [eq_top_iff]
      intro v _
      obtain ⟨t, ht, htk⟩ := push w xb v hxbA
      have hv : xb + t • v ∈ F := by
        rw [hl]; refine ⟨(hA _).2 fun k => (htk k).le, fun y _ => by simp [hl0]⟩
      have : (xb + t • v) -ᵥ xb ∈ vectorSpan ℝ F := vsub_mem_vectorSpan ℝ hv hxbF
      simp only [vadd_vsub_assoc, vsub_eq_sub, add_sub_cancel_left] at this
      have := (vectorSpan ℝ F).smul_mem t⁻¹ this
      rwa [smul_smul, inv_mul_cancel₀ ht.ne', one_smul] at this
    rw [direction_affineSpan, hspan, finrank_top, Module.finrank_fin_fun] at hdim
    omega
  · obtain ⟨u, hu⟩ : ∃ u, l u ≠ 0 := by
      by_contra h; push Not at h; exact hl0 (ContinuousLinearMap.ext h)
    have : ∃ u', 0 < l u' := by
      rcases lt_or_gt_of_ne hu with h | h
      · exact ⟨-u, by simpa using h⟩
      · exact ⟨u, h⟩
    obtain ⟨u', hu'⟩ := this
    obtain ⟨t, ht, htk⟩ := push w xb u' hxbA
    rw [hl] at hxbF
    have := hxbF.2 (xb + t • u') ((hA _).2 fun k => (htk k).le)
    simp only [map_add, map_smul, smul_eq_mul] at this
    nlinarith

theorem vectorSpan_eq_ker (w : Vec n →ₗ[ℝ] ℝ) (hw : w ≠ 0) (F : Set (Vec n))
    (hdim : Module.finrank ℝ (affineSpan ℝ F).direction + 1 = n) (hF : ∀ x ∈ F, w x = 1) :
    vectorSpan ℝ F = LinearMap.ker w := by
  have hle := vectorSpan_le_ker w F 1 hF
  refine Submodule.eq_of_le_of_finrank_eq hle ?_
  have hr : Module.finrank ℝ (LinearMap.range w) = 1 := by
    have : LinearMap.range w = ⊤ := by
      obtain ⟨v, hv⟩ : ∃ v, w v ≠ 0 := by
        by_contra h; push Not at h; exact hw (LinearMap.ext h)
      rw [eq_top_iff]; intro a _
      exact ⟨(a / w v) • v, by simp [map_smul, div_mul_cancel₀ _ hv]⟩
    rw [this, finrank_top, Module.finrank_self]
  have := LinearMap.finrank_range_add_finrank_ker w
  rw [hr, Module.finrank_fin_fun] at this
  rw [direction_affineSpan] at hdim
  have h5 : Module.finrank ℝ ↥(vectorSpan ℝ F) + 1 = Module.finrank ℝ ↥(LinearMap.ker w) + 1 := by
    rw [hdim]; exact this.symm.trans (add_comm 1 _)
  exact Nat.add_right_cancel h5

theorem facet_eq (w : Vec n →ₗ[ℝ] ℝ) (A F : Set (Vec n)) (hF : F.Nonempty)
    (hexp : IsExposed ℝ A F)
    (hdim : Module.finrank ℝ (affineSpan ℝ F).direction + 1 = n) (hFw : ∀ x ∈ F, w x = 1) :
    F = A ∩ {x | w x = 1} := by
  have hw : w ≠ 0 := by
    rintro rfl; obtain ⟨x, hx⟩ := hF; simpa using hFw x hx
  have hker := vectorSpan_eq_ker w hw F hdim hFw
  obtain ⟨l, hl⟩ := hexp hF
  obtain ⟨x0, hx0⟩ := hF
  have hlx : ∀ x ∈ F, l x = l x0 := by
    intro x hx
    rw [hl] at hx hx0
    exact le_antisymm (hx0.2 x hx.1) (hx.2 x0 hx0.1)
  have hlv := vectorSpan_le_ker (l : Vec n →ₗ[ℝ] ℝ) F (l x0) (fun x hx => hlx x hx)
  apply Set.Subset.antisymm
  · intro x hx; refine ⟨?_, hFw x hx⟩; rw [hl] at hx; exact hx.1
  · rintro z ⟨hzA, hz⟩
    have hmem : z - x0 ∈ LinearMap.ker w := by
      simp only [LinearMap.mem_ker, map_sub]; rw [hFw x0 hx0, hz]; simp
    rw [← hker] at hmem
    have := hlv hmem
    simp only [LinearMap.mem_ker, map_sub, ContinuousLinearMap.coe_coe] at this
    have hlz : l z = l x0 := by linarith
    have hx0' := hx0
    rw [hl] at hx0' ⊢
    exact ⟨hzA, fun y hy => hlz ▸ hx0'.2 y hy⟩

end General

noncomputable def J (D : Matrix (Fin n) (Fin p) ℝ) : Finset (Fin p) := by
  classical exact univ.filter fun j => phi D j ≠ 0

def Rlz (D : Matrix (Fin n) (Fin p) ℝ) (T : Finset (Fin p)) (y : Vec n) : Prop :=
  ∀ j ∈ J D, (j ∈ T → 0 < phi D j y) ∧ (j ∉ T → phi D j y < 0)

noncomputable def RR (D : Matrix (Fin n) (Fin p) ℝ) : Finset (Finset (Fin p)) := by
  classical exact (J D).powerset.filter fun T => ∃ y, Rlz D T y

def face (D : Matrix (Fin n) (Fin p) ℝ) (T : Finset (Fin p)) : Set (Vec n) :=
  unitPolytope D ∩ {x | LS D T x = 1}

theorem mem_J (D : Matrix (Fin n) (Fin p) ℝ) (j : Fin p) : j ∈ J D ↔ phi D j ≠ 0 := by
  unfold J; simp

theorem not_mem_J (D : Matrix (Fin n) (Fin p) ℝ) (j : Fin p) (hj : j ∉ J D) (x : Vec n) :
    phi D j x = 0 := by
  rw [mem_J, not_not] at hj; simp [hj]

theorem mem_RR (D : Matrix (Fin n) (Fin p) ℝ) (T : Finset (Fin p)) :
    T ∈ RR D ↔ T ⊆ J D ∧ ∃ y, Rlz D T y := by
  unfold RR; simp

theorem Rlz_term (D : Matrix (Fin n) (Fin p) ℝ) (T : Finset (Fin p)) (y : Vec n)
    (h : Rlz D T y) (j : Fin p) : sg T j * phi D j y = |phi D j y| ∧ (j ∈ J D → 0 < |phi D j y|) := by
  by_cases hj : j ∈ J D
  · obtain ⟨h1, h2⟩ := h j hj
    unfold sg
    by_cases hT : j ∈ T
    · have := h1 hT; exact ⟨by simp [hT, abs_of_pos this], fun _ => abs_pos.mpr this.ne'⟩
    · have := h2 hT; exact ⟨by simp [hT, abs_of_neg this], fun _ => abs_pos.mpr this.ne⟩
  · simp [not_mem_J D j hj, hj]

theorem Rlz_smul (D : Matrix (Fin n) (Fin p) ℝ) (T : Finset (Fin p)) (y : Vec n)
    (h : Rlz D T y) (c : ℝ) (hc : 0 < c) : Rlz D T (c • y) := by
  intro j hj
  obtain ⟨h1, h2⟩ := h j hj
  simp only [map_smul, smul_eq_mul]
  exact ⟨fun hT => mul_pos hc (h1 hT), fun hT => mul_neg_of_pos_of_neg hc (h2 hT)⟩

theorem Rlz_LS (D : Matrix (Fin n) (Fin p) ℝ) (T : Finset (Fin p)) (y : Vec n)
    (h : Rlz D T y) : LS D T y = l1Value D y := by
  rw [LS_apply, l1Value]
  exact Finset.sum_congr rfl fun j _ => (Rlz_term D T y h j).1

theorem Rlz_pos (D : Matrix (Fin n) (Fin p) ℝ) (hJ : (J D).Nonempty) (T : Finset (Fin p))
    (y : Vec n) (h : Rlz D T y) : 0 < LS D T y := by
  rw [LS_apply]
  obtain ⟨j0, hj0⟩ := hJ
  calc (0:ℝ) < sg T j0 * phi D j0 y := by rw [(Rlz_term D T y h j0).1]; exact (Rlz_term D T y h j0).2 hj0
    _ ≤ ∑ j, sg T j * phi D j y :=
      Finset.single_le_sum (f := fun j => sg T j * phi D j y)
        (fun j _ => by rw [(Rlz_term D T y h j).1]; exact abs_nonneg _) (Finset.mem_univ j0)

theorem face_point (D : Matrix (Fin n) (Fin p) ℝ) (hJ : (J D).Nonempty) (T : Finset (Fin p))
    (y : Vec n) (h : Rlz D T y) : ∃ a ∈ face D T, Rlz D T a := by
  have hp := Rlz_pos D hJ T y h
  refine ⟨(LS D T y)⁻¹ • y, ⟨?_, ?_⟩, Rlz_smul D T y h _ (inv_pos.mpr hp)⟩
  · show l1Value D _ ≤ 1
    rw [← Rlz_LS D T _ (Rlz_smul D T y h _ (inv_pos.mpr hp))]
    simp [map_smul, inv_mul_cancel₀ hp.ne']
  · show LS D T _ = 1
    simp [map_smul, inv_mul_cancel₀ hp.ne']

theorem face_term (D : Matrix (Fin n) (Fin p) ℝ) (T : Finset (Fin p)) (x : Vec n)
    (hx : x ∈ face D T) (j : Fin p) : sg T j * phi D j x = |phi D j x| := by
  obtain ⟨h1, h2⟩ := hx
  change l1Value D x ≤ 1 at h1
  change LS D T x = 1 at h2
  rw [LS_apply] at h2
  rw [l1Value] at h1
  have hs : ∑ j, (|phi D j x| - sg T j * phi D j x) = 0 := by
    apply le_antisymm
    · rw [Finset.sum_sub_distrib]; simp only [phi_apply]; simp only [phi_apply] at h2; linarith
    · exact Finset.sum_nonneg fun j _ => sub_nonneg.mpr (sg_mul_le T j _)
  have := (Finset.sum_eq_zero_iff_of_nonneg (fun j _ => sub_nonneg.mpr (sg_mul_le T j _))).1 hs j
    (Finset.mem_univ j)
  linarith

theorem phi_cont (D : Matrix (Fin n) (Fin p) ℝ) (j : Fin p) : Continuous (phi D j) :=
  LinearMap.continuous_of_finiteDimensional _

theorem isOpen_Rlz (D : Matrix (Fin n) (Fin p) ℝ) (T : Finset (Fin p)) :
    IsOpen {y | Rlz D T y} := by
  have : {y | Rlz D T y} = ⋂ j ∈ J D, {y | (j ∈ T → 0 < phi D j y) ∧ (j ∉ T → phi D j y < 0)} := by
    ext y; simp [Rlz]
  rw [this]
  refine isOpen_biInter_finset fun j _ => ?_
  by_cases hT : j ∈ T
  · simp only [hT, true_implies, not_true_eq_false, false_implies, and_true]
    exact isOpen_lt continuous_const (phi_cont D j)
  · simp only [hT, false_implies, not_false_eq_true, true_implies, true_and]
    exact isOpen_lt (phi_cont D j) continuous_const

theorem face_facet (D : Matrix (Fin n) (Fin p) ℝ) (hJ : (J D).Nonempty) (T : Finset (Fin p))
    (hT : T ∈ RR D) : face D T ∈ facets D := by
  obtain ⟨_, y, hy⟩ := (mem_RR D T).1 hT
  obtain ⟨a, ha, hRa⟩ := face_point D hJ T y hy
  refine ⟨⟨a, ha⟩, fun _ => ⟨LinearMap.toContinuousLinearMap (LS D T), ?_⟩, ?_⟩
  · ext x
    simp only [LinearMap.coe_toContinuousLinearMap', Set.mem_ofPred_eq]
    constructor
    · intro hx; exact ⟨hx.1, fun z hz => hx.2 ▸ (LS_le D T z).trans hz⟩
    · rintro ⟨hx, hmax⟩
      refine ⟨hx, le_antisymm ((LS_le D T x).trans hx) ?_⟩
      have := hmax a ha.1; rwa [ha.2] at this
  · rw [direction_affineSpan]
    have hle := vectorSpan_le_ker (LS D T) (face D T) 1 (fun x hx => hx.2)
    have hne : LinearMap.ker (LS D T) ≠ ⊤ := by
      intro h
      have : a ∈ LinearMap.ker (LS D T) := h ▸ Submodule.mem_top
      rw [LinearMap.mem_ker, ha.2] at this; exact one_ne_zero this
    have hlt := Submodule.finrank_lt hne
    rw [Module.finrank_fin_fun] at hlt
    have hle' := Submodule.finrank_mono hle
    -- lower bound
    set W := vectorSpan ℝ (face D T) ⊔ (ℝ ∙ a) with hW
    have hWtop : W = ⊤ := by
      apply Submodule.eq_top_of_nonempty_interior'
      refine ⟨a, mem_interior.mpr ⟨{u | Rlz D T u}, ?_, isOpen_Rlz D T, hRa⟩⟩
      intro u hu
      have hp := Rlz_pos D hJ T u hu
      obtain ⟨b, hb⟩ : ∃ b ∈ face D T, b = (LS D T u)⁻¹ • u := by
        refine ⟨_, ⟨?_, ?_⟩, rfl⟩
        · show l1Value D _ ≤ 1
          rw [← Rlz_LS D T _ (Rlz_smul D T u hu _ (inv_pos.mpr hp))]
          simp [map_smul, inv_mul_cancel₀ hp.ne']
        · show LS D T _ = 1
          simp [map_smul, inv_mul_cancel₀ hp.ne']
      have h1 : b - a ∈ W := Submodule.mem_sup_left (vsub_mem_vectorSpan ℝ hb.1 ha)
      have h2 : a ∈ W := Submodule.mem_sup_right (Submodule.mem_span_singleton_self a)
      have h3 : b ∈ W := by simpa using W.add_mem h1 h2
      have h4 : u = LS D T u • b := by
        rw [hb.2, smul_smul, mul_inv_cancel₀ hp.ne', one_smul]
      show u ∈ W
      rw [h4]; exact W.smul_mem _ h3
    have hW1 := Submodule.finrank_add_le_finrank_add_finrank (vectorSpan ℝ (face D T)) (ℝ ∙ a)
    rw [← hW, hWtop, finrank_top, Module.finrank_fin_fun] at hW1
    have hS : Module.finrank ℝ (ℝ ∙ a) ≤ 1 := by
      have := finrank_span_le_card (R := ℝ) ({a} : Set (Vec n))
      simpa using this
    have A1 : Module.finrank ℝ (vectorSpan ℝ (face D T)) ≤ Module.finrank ℝ (LinearMap.ker (LS D T)) := hle'
    have A2 : Module.finrank ℝ (LinearMap.ker (LS D T)) < n := hlt
    have A3 : n ≤ Module.finrank ℝ (vectorSpan ℝ (face D T)) + Module.finrank ℝ (ℝ ∙ a) := hW1
    have A4 : Module.finrank ℝ (ℝ ∙ a) ≤ 1 := hS
    clear_value W
    clear hW1 hle' hlt hS
    omega

theorem face_inj (D : Matrix (Fin n) (Fin p) ℝ) (hJ : (J D).Nonempty) :
    Set.InjOn (face D) (RR D : Set (Finset (Fin p))) := by
  have key : ∀ T T' : Finset (Fin p), T ∈ RR D → face D T = face D T' → T ⊆ T' := by
    intro T T' hT he j hj
    obtain ⟨hTJ, y, hy⟩ := (mem_RR D T).1 hT
    obtain ⟨a, ha, hRa⟩ := face_point D hJ T y hy
    have hpos := (hRa j (hTJ hj)).1 hj
    by_contra hj'
    have := face_term D T' a (he ▸ ha) j
    unfold sg at this; simp only [hj', if_false] at this
    rw [abs_of_pos hpos] at this; linarith
  intro T hT T' hT' he
  exact Finset.Subset.antisymm (key T T' hT he) (key T' T hT' he.symm)

theorem LS_inter (D : Matrix (Fin n) (Fin p) ℝ) (S : Finset (Fin p)) :
    LS D (S ∩ J D) = LS D S := by
  apply LinearMap.ext; intro x
  rw [LS_apply, LS_apply]
  refine Finset.sum_congr rfl fun j _ => ?_
  by_cases hj : j ∈ J D
  · unfold sg; simp [hj]
  · simp [not_mem_J D j hj]

theorem facet_face (D : Matrix (Fin n) (Fin p) ℝ) (F : Set (Vec n)) (hF : F ∈ facets D) :
    ∃ T ∈ RR D, F = face D T := by
  obtain ⟨hne, hexp, hdim⟩ := hF
  obtain ⟨S, hS⟩ := facet_in_hyp (LS D) (unitPolytope D) F (mem_unit_iff D) hne hexp hdim
  have hFS : F = face D S := facet_eq (LS D S) (unitPolytope D) F hne hexp hdim hS
  have hw : LS D S ≠ 0 := by
    rintro h; obtain ⟨x, hx⟩ := hne; have := hS x hx; rw [h] at this; simp at this
  have hker := vectorSpan_eq_ker (LS D S) hw F hdim hS
  obtain ⟨x0, hx0⟩ := hne
  have hys : ∀ j, ∃ y ∈ F, (j ∈ J D → phi D j y ≠ 0) := by
    intro j
    by_cases hj : j ∈ J D
    · by_contra hcon
      push Not at hcon
      have hz : ∀ y ∈ F, phi D j y = 0 := fun y hy => (hcon y hy).2
      have hv := vectorSpan_le_ker (phi D j) F 0 hz
      rw [hker] at hv
      apply (mem_J D j).1 hj
      apply LinearMap.ext; intro v
      have hm : v - (LS D S v) • x0 ∈ LinearMap.ker (LS D S) := by
        simp [map_sub, map_smul, hS x0 hx0]
      have := hv hm
      simp only [LinearMap.mem_ker, map_sub, map_smul, hz x0 hx0, smul_zero, sub_zero] at this
      simpa using this
    · exact ⟨x0, hx0, fun h => absurd h hj⟩
  choose ys hysF hysne using hys
  set N : ℝ := (p : ℝ) + 1
  have hN : 0 < N := by positivity
  set yb : Vec n := N⁻¹ • (x0 + ∑ j, ys j)
  have hF' : ∀ x ∈ F, ∀ j, sg S j * phi D j x = |phi D j x| := by
    intro x hx j; rw [hFS] at hx; exact face_term D S x hx j
  have hsg : ∀ j ∈ J D, 0 < sg S j * phi D j yb := by
    intro j hj
    have e : sg S j * phi D j yb =
        N⁻¹ * (sg S j * phi D j x0 + ∑ i, sg S j * phi D j (ys i)) := by
      simp only [yb, map_smul, map_add, map_sum, smul_eq_mul, ← Finset.mul_sum]; ring
    rw [e]
    apply mul_pos (inv_pos.mpr hN)
    have h0 : 0 ≤ sg S j * phi D j x0 := by rw [hF' x0 hx0]; exact abs_nonneg _
    have h1 : 0 < ∑ i, sg S j * phi D j (ys i) := by
      calc (0:ℝ) < sg S j * phi D j (ys j) := by
            rw [hF' _ (hysF j)]; exact abs_pos.mpr (hysne j hj)
        _ ≤ ∑ i, sg S j * phi D j (ys i) :=
          Finset.single_le_sum (f := fun i => sg S j * phi D j (ys i))
            (fun i _ => by rw [hF' _ (hysF i)]; exact abs_nonneg _) (Finset.mem_univ j)
    linarith
  refine ⟨S ∩ J D, (mem_RR D _).2 ⟨Finset.inter_subset_right, yb, ?_⟩, ?_⟩
  · intro j hj
    have := hsg j hj
    unfold sg at this
    constructor
    · intro hT; have : j ∈ S := (Finset.mem_inter.1 hT).1; simp_all
    · intro hT
      have hjS : j ∉ S := fun h => hT (Finset.mem_inter.2 ⟨h, hj⟩)
      simp only [hjS, if_false] at this; linarith
  · rw [hFS]; unfold face; rw [LS_inter]

theorem facets_eq (D : Matrix (Fin n) (Fin p) ℝ) (hJ : (J D).Nonempty) :
    facets D = face D '' (RR D : Set (Finset (Fin p))) := by
  ext F
  constructor
  · intro hF; obtain ⟨T, hT, rfl⟩ := facet_face D F hF; exact ⟨T, hT, rfl⟩
  · rintro ⟨T, hT, rfl⟩; exact face_facet D hJ T hT

theorem ncard_eq (D : Matrix (Fin n) (Fin p) ℝ) (hJ : (J D).Nonempty) :
    (facets D).ncard = (RR D).card := by
  rw [facets_eq D hJ, (face_inj D hJ).ncard_image, Set.ncard_coe_finset]


theorem card_small (U : Finset (Fin p)) (m : ℕ) :
    (U.powerset.filter fun S => S.card < m).card = ∑ k ∈ range m, U.card.choose k := by
  induction m with
  | zero => simp
  | succ m ih =>
    have h : (U.powerset.filter fun S => S.card < m + 1) =
        (U.powerset.filter fun S => S.card < m) ∪ U.powersetCard m := by
      ext S; simp only [mem_union, mem_filter, mem_powerset, mem_powersetCard]
      by_cases hS : S ⊆ U <;> simp [hS]; omega
    rw [h, card_union_of_disjoint, ih, card_powersetCard, sum_range_succ]
    rw [disjoint_left]
    intro S h1 h2
    simp only [mem_filter, mem_powersetCard] at h1 h2
    omega

theorem phi_ne (D : Matrix (Fin n) (Fin p) ℝ) (T : Finset (Fin p)) (y : Vec n) (h : Rlz D T y)
    (j : Fin p) (hj : j ∈ J D) : phi D j y ≠ 0 := by
  by_cases hT : j ∈ T
  · exact ((h j hj).1 hT).ne'
  · exact ((h j hj).2 hT).ne

theorem shat_key (D : Matrix (Fin n) (Fin p) ℝ) (j0 : Fin p) (hj0 : j0 ∈ J D)
    (S : Finset (Fin p)) (hS : ((RR D).filter fun T => j0 ∉ T).Shatters S)
    (hSJ : S ⊆ J D) (g : Fin p → ℝ)
    (hg : ∀ y, ∑ j ∈ insert j0 S, g j * phi D j y = 0) (hg0 : g j0 ≤ 0) :
    ∀ j ∈ insert j0 S, g j = 0 := by
  classical
  obtain ⟨u, hu, hSu⟩ := hS (filter_subset (fun i => 0 < g i) S)
  rw [mem_filter, mem_RR] at hu
  obtain ⟨⟨_, y, hy⟩, hj0u⟩ := hu
  have hJ' : ∀ j ∈ insert j0 S, j ∈ J D := by
    intro j hj
    rcases mem_insert.1 hj with rfl | hj
    · exact hj0
    · exact hSJ hj
  have hnn : ∀ j ∈ insert j0 S, 0 ≤ g j * phi D j y := by
    intro j hj
    rcases mem_insert.1 hj with rfl | hjS
    · exact mul_nonneg_of_nonpos_of_nonpos hg0 ((hy j hj0).2 hj0u).le
    · by_cases hgj : 0 < g j
      · have : j ∈ u := by
          have : j ∈ S ∩ u := by rw [hSu]; exact mem_filter.2 ⟨hjS, hgj⟩
          exact (mem_inter.1 this).2
        exact (mul_pos hgj ((hy j (hSJ hjS)).1 this)).le
      · have : j ∉ u := by
          intro hju
          have : j ∈ S ∩ u := mem_inter.2 ⟨hjS, hju⟩
          rw [hSu, mem_filter] at this
          exact hgj this.2
        exact mul_nonneg_of_nonpos_of_nonpos (not_lt.1 hgj) ((hy j (hSJ hjS)).2 this).le
  have h0 := (sum_eq_zero_iff_of_nonneg hnn).1 (hg y)
  intro j hj
  rcases mul_eq_zero.1 (h0 j hj) with h | h
  · exact h
  · exact absurd h (phi_ne D u y hy j (hJ' j hj))

theorem shat_card (D : Matrix (Fin n) (Fin p) ℝ) (j0 : Fin p) (hj0 : j0 ∈ J D)
    (S : Finset (Fin p)) (hS : ((RR D).filter fun T => j0 ∉ T).Shatters S) :
    j0 ∉ S ∧ S.card < n := by
  classical
  obtain ⟨u, hu, hSu⟩ := hS (Subset.refl S)
  rw [mem_filter, mem_RR] at hu
  have hSsub : S ⊆ u := by rw [← hSu]; exact inter_subset_right
  have hSJ : S ⊆ J D := hSsub.trans hu.1.1
  have hj0S : j0 ∉ S := fun h => hu.2 (hSsub h)
  refine ⟨hj0S, ?_⟩
  have key : ∀ g : Fin p → ℝ, (∀ y, ∑ j ∈ insert j0 S, g j * phi D j y = 0) →
      ∀ j ∈ insert j0 S, g j = 0 := by
    intro g hg
    by_cases h0 : g j0 ≤ 0
    · exact shat_key D j0 hj0 S hS hSJ g hg h0
    · have := shat_key D j0 hj0 S hS hSJ (fun j => - g j)
        (fun y => by simp only [neg_mul, sum_neg_distrib, hg y, neg_zero]) (by linarith)
      intro j hj
      have := this j hj
      linarith
  let c : ↥(insert j0 S) → Vec n := fun j => fun i => D i j
  have hli : LinearIndependent ℝ c := by
    rw [Fintype.linearIndependent_iff]
    intro g' hg' i
    let g : Fin p → ℝ := fun j => if h : j ∈ insert j0 S then g' ⟨j, h⟩ else 0
    have hk : ∀ k : Fin n, ∑ i, g' i * D k i = 0 := by
      intro k
      have := congrFun hg' k
      simpa [c, Finset.sum_apply] using this
    have hg : ∀ y, ∑ j ∈ insert j0 S, g j * phi D j y = 0 := by
      intro y
      rw [← Finset.sum_coe_sort]
      have e : ∀ i : ↥(insert j0 S), g i * phi D i y =
          ∑ k, (g' i * D k i) * y k := by
        intro i
        simp only [g, dif_pos i.2, phi_apply, Matrix.mulVec, dotProduct, Matrix.transpose_apply,
          mul_sum, mul_assoc]
      rw [sum_congr rfl (fun i _ => e i), sum_comm]
      apply sum_eq_zero
      intro k _
      rw [← sum_mul, hk k, zero_mul]
    have := key g hg i.1 i.2
    simp only [g, dif_pos i.2, Subtype.coe_eta] at this
    exact this
  have := hli.fintype_card_le_finrank
  rw [Fintype.card_coe, Module.finrank_fin_fun, card_insert_of_notMem hj0S] at this
  omega

theorem RR_card_le (D : Matrix (Fin n) (Fin p) ℝ) (hJ : (J D).Nonempty) :
    (RR D).card ≤ facetBound n p := by
  classical
  obtain ⟨j0, hj0⟩ := hJ
  set RRm := (RR D).filter fun T => j0 ∉ T with hRRm
  have hsplit : RRm.card + ((RR D).filter fun T => ¬ (j0 ∉ T)).card = (RR D).card :=
    card_filter_add_card_filter_not _
  have hp : ((RR D).filter fun T => ¬ (j0 ∉ T)).card ≤ RRm.card := by
    have hsub : ((RR D).filter fun T => ¬ (j0 ∉ T)) ⊆ RRm.image (fun T => J D \ T) := by
      intro T hT
      rw [mem_filter, mem_RR] at hT
      obtain ⟨⟨hTJ, y, hy⟩, hj0T⟩ := hT
      rw [mem_image]
      refine ⟨J D \ T, ?_, Finset.sdiff_sdiff_eq_self hTJ⟩
      rw [mem_filter, mem_RR]
      refine ⟨⟨sdiff_subset, -y, ?_⟩, fun h => (mem_sdiff.1 h).2 (not_not.1 hj0T)⟩
      intro j hj
      have h1 := hy j hj
      simp only [map_neg, mem_sdiff, not_and, not_not] at h1 ⊢
      constructor
      · intro h; linarith [h1.2 h.2]
      · intro h; linarith [h1.1 (h hj)]
    exact (card_le_card hsub).trans card_image_le
  have hm : RRm.card ≤ ∑ k ∈ range n, (p - 1).choose k := by
    refine (card_le_card_shatterer RRm).trans ?_
    have hsub : RRm.shatterer ⊆ (univ.erase j0).powerset.filter fun S => S.card < n := by
      intro S hS
      rw [mem_shatterer] at hS
      obtain ⟨h1, h2⟩ := shat_card D j0 hj0 S hS
      rw [mem_filter, mem_powerset]
      exact ⟨fun x hx => mem_erase.2 ⟨fun h => h1 (h ▸ hx), mem_univ _⟩, h2⟩
    refine (card_le_card hsub).trans (le_of_eq ?_)
    rw [card_small, card_erase_of_mem (mem_univ _), card_univ, Fintype.card_fin]
  unfold facetBound
  omega

theorem phi_zero_of_not_J (D : Matrix (Fin n) (Fin p) ℝ) (j : Fin p) (hj : j ∉ J D) (x : Vec n) :
    phi D j x = 0 := by
  rw [mem_J, not_not] at hj; rw [hj]; rfl

theorem l1_eq_sum (D : Matrix (Fin n) (Fin p) ℝ) (x : Vec n) :
    l1Value D x = ∑ j, |phi D j x| := rfl

theorem exists_generic (D : Matrix (Fin n) (Fin p) ℝ) :
    ∃ z : Vec n, ∀ j ∈ J D, phi D j z ≠ 0 := by
  classical
  have h := Subspace.biUnion_ne_univ_of_top_notMem
    (s := (J D).image (fun j => LinearMap.ker (phi D j))) (by
      simp only [Finset.mem_image, not_exists, not_and]
      intro j hj hk
      rw [mem_J] at hj
      exact hj (LinearMap.ker_eq_top.mp hk))
  obtain ⟨z, hz⟩ := (Set.ne_univ_iff_exists_notMem _).mp h
  refine ⟨z, fun j hj hzj => hz ?_⟩
  simp only [Set.mem_iUnion]
  exact ⟨_, Finset.mem_image_of_mem _ hj, LinearMap.mem_ker.mpr hzj⟩

theorem exists_max (D : Matrix (Fin n) (Fin p) ℝ) (x : Vec n) :
    ∃ T ∈ RR D, LS D T x = l1Value D x := by
  classical
  obtain ⟨z, hz⟩ := exists_generic D
  have hev : ∀ᶠ t in nhds (0:ℝ), ∀ j : Fin p, phi D j x ≠ 0 → |t * phi D j z| < |phi D j x| := by
    rw [Filter.eventually_all]
    intro j
    by_cases hx : phi D j x = 0
    · exact Filter.Eventually.of_forall fun _ h => absurd hx h
    · have hc : Continuous fun t : ℝ => |t * phi D j z| := by fun_prop
      have := hc.tendsto 0
      simp only [zero_mul, abs_zero] at this
      exact (this.eventually (gt_mem_nhds (abs_pos.mpr hx))).mono fun _ h _ => h
  obtain ⟨t, ht, htpos⟩ := ((hev.filter_mono nhdsWithin_le_nhds).and
    (self_mem_nhdsWithin : Set.Ioi (0:ℝ) ∈ nhdsWithin 0 (Set.Ioi 0))).exists
  set y := x + t • z with hy
  have hphiy : ∀ j, phi D j y = phi D j x + t * phi D j z := by
    intro j; rw [hy, map_add, map_smul, smul_eq_mul]
  have key : ∀ j ∈ J D, phi D j y ≠ 0 ∧ (0 < phi D j y → 0 ≤ phi D j x) ∧
      (phi D j y < 0 → phi D j x ≤ 0) := by
    intro j hj
    rw [hphiy]
    have htz : t * phi D j z ≠ 0 := mul_ne_zero (ne_of_gt htpos) (hz j hj)
    by_cases hx : phi D j x = 0
    · rw [hx]; refine ⟨by simpa using htz, fun _ => le_rfl, fun _ => le_rfl⟩
    · have h1 := ht j hx
      rw [abs_lt] at h1
      rcases lt_or_gt_of_ne hx with h2 | h2
      · rw [abs_of_neg h2] at h1
        refine ⟨by linarith, fun h => by linarith, fun _ => h2.le⟩
      · rw [abs_of_pos h2] at h1
        refine ⟨by linarith, fun _ => h2.le, fun h => by linarith⟩
  refine ⟨(J D).filter (fun j => 0 < phi D j y), ?_, ?_⟩
  · rw [mem_RR]
    refine ⟨Finset.filter_subset _ _, y, fun j hj => ⟨fun h => (Finset.mem_filter.mp h).2, fun h => ?_⟩⟩
    have hn : ¬ 0 < phi D j y := fun h' => h (Finset.mem_filter.mpr ⟨hj, h'⟩)
    exact lt_of_le_of_ne (not_lt.mp hn) (key j hj).1
  · rw [LS_apply, l1_eq_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    by_cases hj : j ∈ J D
    · obtain ⟨h0, hp, hm⟩ := key j hj
      unfold sg
      by_cases hT : j ∈ (J D).filter (fun j => 0 < phi D j y)
      · rw [if_pos hT, one_mul, abs_of_nonneg (hp (Finset.mem_filter.mp hT).2)]
      · rw [if_neg hT]
        have hn : ¬ 0 < phi D j y := fun h' => hT (Finset.mem_filter.mpr ⟨hj, h'⟩)
        have := hm (lt_of_le_of_ne (not_lt.mp hn) h0)
        rw [abs_of_nonpos this]; ring
    · rw [phi_zero_of_not_J D j hj]; simp

theorem RR_sub (D : Matrix (Fin n) (Fin p) ℝ) {T : Finset (Fin p)} (hT : T ∈ RR D) : T ⊆ J D :=
  ((mem_RR D T).mp hT).1

theorem RR_comp (D : Matrix (Fin n) (Fin p) ℝ) {T : Finset (Fin p)} (hT : T ∈ RR D) :
    J D \ T ∈ RR D := by
  obtain ⟨_, y, hy⟩ := (mem_RR D T).mp hT
  rw [mem_RR]
  refine ⟨Finset.sdiff_subset, -y, fun j hj => ⟨fun h => ?_, fun h => ?_⟩⟩
  · have : j ∉ T := (Finset.mem_sdiff.mp h).2
    rw [map_neg]; linarith [(hy j hj).2 this]
  · have : j ∈ T := by
      by_contra hc; exact h (Finset.mem_sdiff.mpr ⟨hj, hc⟩)
    rw [map_neg]; linarith [(hy j hj).1 this]

theorem LS_comp (D : Matrix (Fin n) (Fin p) ℝ) (T : Finset (Fin p)) (x : Vec n) :
    LS D (J D \ T) x = - LS D T x := by
  rw [LS_apply, LS_apply, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  by_cases hj : j ∈ J D
  · unfold sg
    by_cases hT : j ∈ T
    · rw [if_pos hT, if_neg (fun h => (Finset.mem_sdiff.mp h).2 hT)]; ring
    · rw [if_neg hT, if_pos (Finset.mem_sdiff.mpr ⟨hj, hT⟩)]; ring
  · rw [phi_zero_of_not_J D j hj]; simp

theorem abs_LS_le (D : Matrix (Fin n) (Fin p) ℝ) (T : Finset (Fin p)) (x : Vec n) :
    |LS D T x| ≤ l1Value D x := by
  rw [abs_le]
  refine ⟨?_, LS_le D T x⟩
  have := LS_le D (J D \ T) x
  rw [LS_comp] at this; linarith

theorem exists_surj {α : Type*} (s : Finset α) (r : ℕ) (hs : s.Nonempty) (h : s.card ≤ r) :
    ∃ f : Fin r → α, (∀ k, f k ∈ s) ∧ ∀ a ∈ s, ∃ k, f k = a := by
  classical
  obtain ⟨a0, ha0⟩ := hs
  set L := s.toList with hL
  have hlen : L.length ≤ r := by rw [hL, Finset.length_toList]; exact h
  refine ⟨fun k => if hk : k.val < L.length then L.get ⟨k.val, hk⟩ else a0, fun k => ?_, fun a ha => ?_⟩
  · dsimp only
    split_ifs
    · exact Finset.mem_toList.mp (List.get_mem _ _)
    · exact ha0
  · obtain ⟨i, hi⟩ := List.get_of_mem (Finset.mem_toList.mpr ha : a ∈ L)
    refine ⟨⟨i.val, lt_of_lt_of_le i.2 hlen⟩, ?_⟩
    show (if h : (i:ℕ) < L.length then _ else _) = a
    rw [dif_pos i.2]
    exact hi

theorem repr_of (D : Matrix (Fin n) (Fin p) ℝ) (hJ : (J D).Nonempty) (r : ℕ)
    (h : (RR D).card ≤ 2 * r) :
    ∃ B : Matrix (Fin n) (Fin r) ℝ, ∀ x : Vec n, l1Value D x = ‖B.transpose.mulVec x‖ := by
  classical
  obtain ⟨j0, hj0⟩ := hJ
  set RRm := (RR D).filter (fun T => j0 ∉ T) with hRRm
  have hcard : (RR D).card = 2 * RRm.card := by
    have h1 := Finset.card_filter_add_card_filter_not (s := RR D) (fun T => j0 ∈ T)
    have h2 : ((RR D).filter (fun T => j0 ∈ T)).card = RRm.card := by
      refine Finset.card_bij' (fun T _ => J D \ T) (fun T _ => J D \ T) ?_ ?_ ?_ ?_
      · intro T hT
        obtain ⟨hT1, hT2⟩ := Finset.mem_filter.mp hT
        exact Finset.mem_filter.mpr ⟨RR_comp D hT1, fun h => (Finset.mem_sdiff.mp h).2 hT2⟩
      · intro T hT
        obtain ⟨hT1, hT2⟩ := Finset.mem_filter.mp hT
        exact Finset.mem_filter.mpr ⟨RR_comp D hT1, Finset.mem_sdiff.mpr ⟨hj0, hT2⟩⟩
      · intro T hT
        exact Finset.sdiff_sdiff_eq_self (RR_sub D (Finset.mem_filter.mp hT).1)
      · intro T hT
        exact Finset.sdiff_sdiff_eq_self (RR_sub D (Finset.mem_filter.mp hT).1)
    rw [← h1, h2]; ring
  have hle : RRm.card ≤ r := by omega
  have hgood : ∀ (x : Vec n), ∀ T ∈ RR D, ∃ T' ∈ RRm, |LS D T' x| = |LS D T x| := by
    intro x T hT
    by_cases h0 : j0 ∈ T
    · refine ⟨J D \ T, Finset.mem_filter.mpr ⟨RR_comp D hT, fun h => (Finset.mem_sdiff.mp h).2 h0⟩, ?_⟩
      rw [LS_comp, abs_neg]
    · exact ⟨T, Finset.mem_filter.mpr ⟨hT, h0⟩, rfl⟩
  have hne : RRm.Nonempty := by
    obtain ⟨T, hT, _⟩ := exists_max D 0
    obtain ⟨T', hT', _⟩ := hgood 0 T hT
    exact ⟨T', hT'⟩
  obtain ⟨f, hf1, hf2⟩ := exists_surj RRm r hne hle
  refine ⟨Matrix.of fun i k => (D.mulVec (sg (f k))) i, fun x => ?_⟩
  have hB : ∀ k, (Matrix.of (fun i k => (D.mulVec (sg (f k))) i)).transpose.mulVec x k
      = LS D (f k) x := by
    intro k
    rw [LS_apply]
    simp only [phi_apply, Matrix.mulVec, dotProduct, Matrix.transpose_apply, Matrix.of_apply,
      Finset.mul_sum, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    ring
  have hnn : 0 ≤ l1Value D x := Finset.sum_nonneg fun _ _ => abs_nonneg _
  apply le_antisymm
  · obtain ⟨T, hT, hTx⟩ := exists_max D x
    obtain ⟨T', hT', hT'x⟩ := hgood x T hT
    obtain ⟨k, hk⟩ := hf2 T' hT'
    calc l1Value D x = |LS D T x| := by rw [hTx, abs_of_nonneg hnn]
      _ = |LS D (f k) x| := by rw [hk, hT'x]
      _ = ‖(Matrix.of (fun i k => (D.mulVec (sg (f k))) i)).transpose.mulVec x k‖ := by
          rw [hB, Real.norm_eq_abs]
      _ ≤ _ := norm_le_pi_norm _ k
  · rw [pi_norm_le_iff_of_nonneg hnn]
    intro k
    rw [hB, Real.norm_eq_abs]
    exact abs_LS_le D (f k) x

theorem card_of_repr (D : Matrix (Fin n) (Fin p) ℝ) (r : ℕ) (B : Matrix (Fin n) (Fin r) ℝ)
    (hB : ∀ x : Vec n, l1Value D x = ‖B.transpose.mulVec x‖) :
    (facets D).ncard ≤ 2 * r := by
  classical
  let w : Fin r × Bool → Vec n →ₗ[ℝ] ℝ := fun k =>
    (if k.2 then (1:ℝ) else -1) • ((LinearMap.proj k.1).comp B.transpose.mulVecLin)
  have hw : ∀ k x, w k x = (if k.2 then (1:ℝ) else -1) * (B.transpose.mulVec x) k.1 := by
    intro k x; rfl
  have hA : ∀ x, x ∈ unitPolytope D ↔ ∀ k, w k x ≤ 1 := by
    intro x
    change l1Value D x ≤ 1 ↔ _
    rw [hB, pi_norm_le_iff_of_nonneg zero_le_one]
    simp only [Real.norm_eq_abs, abs_le]
    constructor
    · rintro h ⟨i, b⟩
      rw [hw]; cases b <;> simp <;> linarith [(h i).1, (h i).2]
    · intro h i
      have h1 := h (i, true); have h2 := h (i, false)
      rw [hw] at h1 h2; simp at h1 h2
      exact ⟨by linarith, h1⟩
  let G : Fin r × Bool → Set (Vec n) := fun k => unitPolytope D ∩ {x | w k x = 1}
  have hsub : facets D ⊆ Set.range G := by
    intro F hF
    obtain ⟨hne, hexp, hdim⟩ := hF
    obtain ⟨k, hk⟩ := facet_in_hyp w (unitPolytope D) F hA hne hexp hdim
    exact ⟨k, (facet_eq (w k) (unitPolytope D) F hne hexp hdim hk).symm⟩
  calc (facets D).ncard ≤ (Set.range G).ncard := Set.ncard_le_ncard hsub (Set.finite_range G)
    _ = (G '' Set.univ).ncard := by rw [Set.image_univ]
    _ ≤ (Set.univ : Set (Fin r × Bool)).ncard := Set.ncard_image_le Set.finite_univ
    _ = 2 * r := by rw [Set.ncard_univ, Nat.card_eq_fintype_card]; simp [mul_comm]


theorem J_nonempty (D : Matrix (Fin n) (Fin p) ℝ) (hn : 0 < n) (hD : D.rank = n) :
    (J D).Nonempty := by
  classical
  by_contra h
  rw [Finset.not_nonempty_iff_eq_empty] at h
  have hphi : ∀ j, phi D j = 0 := by
    intro j
    by_contra hj
    have : j ∈ J D := by
      unfold J; simp only [Finset.mem_filter, Finset.mem_univ, true_and]; convert hj
    rw [h] at this; simp at this
  have hD0 : D = 0 := by
    ext i j
    have := LinearMap.congr_fun (hphi j) (Pi.single i 1)
    simpa [phi_apply, Matrix.mulVec, dotProduct, Pi.single_apply] using this
  rw [hD0, Matrix.rank_zero] at hD
  omega

def V (n p : ℕ) : Matrix (Fin n) (Fin p) ℝ := Matrix.of fun i j => ((j : ℕ) : ℝ) ^ (i : ℕ)

theorem V_rank (h : n ≤ p) : (V n p).rank = n := by
  rw [← Matrix.rank_transpose]
  unfold Matrix.rank
  have hinj : Function.Injective (V n p).transpose.mulVecLin := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro x hx
    have hdet : (Matrix.vandermonde (fun k : Fin n => ((k : ℕ) : ℝ))).det ≠ 0 := by
      rw [Matrix.det_vandermonde_ne_zero_iff]
      intro a b hab
      simp only at hab
      exact Fin.ext (by exact_mod_cast hab)
    apply Matrix.eq_zero_of_mulVec_eq_zero hdet
    funext k
    have := congrFun hx (Fin.castLE h k)
    simp only [Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, Matrix.transpose_apply, V,
      Matrix.of_apply, Pi.zero_apply, Fin.val_castLE] at this
    simpa [Matrix.mulVec, dotProduct, Matrix.vandermonde, mul_comm] using this
  rw [LinearMap.finrank_range_of_inj hinj]
  simp

theorem card_smallN (U : Finset ℕ) (m : ℕ) :
    (U.powerset.filter fun S => S.card < m).card = ∑ k ∈ range m, U.card.choose k := by
  have : (U.powerset.filter fun S => S.card < m) = (range m).biUnion (fun k => U.powersetCard k) := by
    ext S
    simp only [mem_filter, mem_powerset, mem_biUnion, mem_range, mem_powersetCard]
    constructor
    · rintro ⟨h1, h2⟩; exact ⟨S.card, h2, h1, rfl⟩
    · rintro ⟨k, hk, h1, rfl⟩; exact ⟨h1, hk⟩
  rw [this, card_biUnion]
  · simp [card_powersetCard]
  · exact (U.pairwise_disjoint_powersetCard).set_pairwise _

/-- sign of the product -/
theorem prod_sign (C : Finset ℕ) (j : ℕ) :
    0 < (-1 : ℝ) ^ (C.filter (· < j)).card * ∏ c ∈ C, ((c : ℝ) + 1 / 2 - j) := by
  classical
  induction C using Finset.induction_on with
  | empty => simp
  | insert a C ha ih =>
    rw [Finset.prod_insert ha, Finset.filter_insert]
    by_cases haj : a < j
    · have h1 : ((a : ℝ) + 1 / 2 - j) < 0 := by
        have : (a : ℝ) + 1 ≤ j := by exact_mod_cast haj
        linarith
      rw [if_pos haj, Finset.card_insert_of_notMem (by simp [ha]), pow_succ]
      have : (-1 : ℝ) ^ (C.filter (· < j)).card * (-1) * (((a : ℝ) + 1 / 2 - j) *
          ∏ c ∈ C, ((c : ℝ) + 1 / 2 - j)) = ((-1 : ℝ) ^ (C.filter (· < j)).card *
          ∏ c ∈ C, ((c : ℝ) + 1 / 2 - j)) * (-((a : ℝ) + 1 / 2 - j)) := by ring
      rw [this]; exact mul_pos ih (by linarith)
    · have h1 : 0 < ((a : ℝ) + 1 / 2 - j) := by
        have : (j : ℝ) ≤ a := by exact_mod_cast (not_lt.1 haj)
        linarith
      rw [if_neg haj]
      have : (-1 : ℝ) ^ (C.filter (· < j)).card * (((a : ℝ) + 1 / 2 - j) *
          ∏ c ∈ C, ((c : ℝ) + 1 / 2 - j)) = ((-1 : ℝ) ^ (C.filter (· < j)).card *
          ∏ c ∈ C, ((c : ℝ) + 1 / 2 - j)) * ((a : ℝ) + 1 / 2 - j) := by ring
      rw [this]; exact mul_pos ih h1

theorem prod_sign' (C : Finset ℕ) (j : ℕ) :
    (Even (C.filter (· < j)).card → 0 < ∏ c ∈ C, ((c : ℝ) + 1 / 2 - j)) ∧
    (¬ Even (C.filter (· < j)).card → ∏ c ∈ C, ((c : ℝ) + 1 / 2 - j) < 0) := by
  have h := prod_sign C j
  constructor
  · intro he; rwa [he.neg_one_pow, one_mul] at h
  · intro he
    rw [Nat.not_even_iff_odd] at he
    rw [he.neg_one_pow] at h; linarith

noncomputable def qpol (C : Finset ℕ) (b : Bool) : Polynomial ℝ :=
  Polynomial.C (if b then 1 else -1) * ∏ c ∈ C, (Polynomial.C ((c : ℝ) + 1 / 2) - Polynomial.X)

theorem qpol_deg (C : Finset ℕ) (b : Bool) : (qpol C b).natDegree ≤ C.card := by
  unfold qpol
  refine (Polynomial.natDegree_C_mul_le _ _).trans ?_
  refine (Polynomial.natDegree_prod_le _ _).trans ?_
  calc ∑ i ∈ C, (Polynomial.C ((i : ℝ) + 1 / 2) - Polynomial.X).natDegree
      ≤ ∑ i ∈ C, 1 := by
        apply Finset.sum_le_sum; intro i _
        exact (Polynomial.natDegree_sub_le _ _).trans (by simp)
    _ = C.card := by simp

theorem qpol_eval (C : Finset ℕ) (b : Bool) (t : ℝ) :
    (qpol C b).eval t = (if b then 1 else -1) * ∏ c ∈ C, ((c : ℝ) + 1 / 2 - t) := by
  simp [qpol, Polynomial.eval_prod]

theorem phiV (y : Vec n) (j : Fin p) :
    phi (V n p) j y = ∑ i : Fin n, ((j : ℕ) : ℝ) ^ (i : ℕ) * y i := by
  simp [phi_apply, Matrix.mulVec, dotProduct, V]

noncomputable def Pat (p : ℕ) (C : Finset ℕ) (b : Bool) : Finset (Fin p) := by
  classical exact univ.filter fun j : Fin p => ((b = true) ↔ Even (C.filter (· < (j : ℕ))).card)

theorem mem_Pat (C : Finset ℕ) (b : Bool) (j : Fin p) :
    j ∈ Pat p C b ↔ ((b = true) ↔ Even (C.filter (· < (j : ℕ))).card) := by
  unfold Pat; simp

theorem J_V (hn : 0 < n) : J (V n p) = univ := by
  classical
  ext j
  simp only [mem_univ, iff_true]
  unfold J; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  intro h
  have := LinearMap.congr_fun h (Pi.single ⟨0, hn⟩ 1)
  rw [phiV] at this
  simp [Pi.single_apply] at this

theorem Pat_mem (hn : 0 < n) (C : Finset ℕ) (hC : C.card < n) (b : Bool) :
    Pat p C b ∈ RR (V n p) := by
  classical
  unfold RR
  simp only [Finset.mem_filter, Finset.mem_powerset]
  refine ⟨by rw [J_V hn]; exact subset_univ _, fun i => (qpol C b).coeff i, ?_⟩
  intro j _
  have hev : phi (V n p) j (fun i : Fin n => (qpol C b).coeff i) = (qpol C b).eval ((j : ℕ) : ℝ) := by
    rw [phiV, Polynomial.eval_eq_sum_range' (lt_of_le_of_lt (qpol_deg C b) hC)]
    rw [← Fin.sum_univ_eq_sum_range (fun i => (qpol C b).coeff i * ((j : ℕ) : ℝ) ^ i)]
    apply Finset.sum_congr rfl; intro i _; ring
  rw [hev, qpol_eval, mem_Pat]
  have hs := prod_sign' C j
  constructor
  · intro hj
    cases b <;> by_cases he : Even (C.filter (· < (j : ℕ))).card <;> simp_all
  · intro hj
    cases b <;> by_cases he : Even (C.filter (· < (j : ℕ))).card <;> simp_all

theorem cnt_succ (C : Finset ℕ) (c : ℕ) :
    (Even (C.filter (· < c + 1)).card) ↔ (Even (C.filter (· < c)).card ↔ c ∉ C) := by
  classical
  by_cases hc : c ∈ C
  · have : C.filter (· < c + 1) = insert c (C.filter (· < c)) := by
      ext x; simp only [mem_filter, mem_insert]; constructor
      · rintro ⟨h1, h2⟩; by_cases hx : x = c
        · left; exact hx
        · right; exact ⟨h1, by omega⟩
      · rintro (rfl | ⟨h1, h2⟩)
        · exact ⟨hc, by omega⟩
        · exact ⟨h1, by omega⟩
    rw [this, card_insert_of_notMem (by simp), Nat.even_add_one]
    simp [hc]
  · have : C.filter (· < c + 1) = C.filter (· < c) := by
      ext x; simp only [mem_filter]; constructor
      · rintro ⟨h1, h2⟩
        refine ⟨h1, ?_⟩
        rcases Nat.lt_succ_iff_lt_or_eq.1 h2 with h | h
        · exact h
        · exact absurd (h ▸ h1) hc
      · rintro ⟨h1, h2⟩; exact ⟨h1, by omega⟩
    rw [this]; simp [hc]

theorem V_card (hn : 0 < n) (h : n ≤ p) : facetBound n p ≤ (RR (V n p)).card := by
  classical
  set Dom := ((range (p - 1)).powerset.filter fun S => S.card < n) ×ˢ (univ : Finset Bool)
  have hDom : Dom.card = facetBound n p := by
    simp only [Dom, card_product, card_smallN, card_range, card_univ, Fintype.card_bool,
      facetBound]
    ring
  rw [← hDom]
  refine Finset.card_le_card_of_injOn (fun x => Pat p x.1 x.2) ?_ ?_
  · intro x hx
    simp only [Dom, coe_product, Set.mem_prod, mem_coe, mem_filter] at hx
    exact Pat_mem hn x.1 hx.1.2 x.2
  · rintro ⟨C, b⟩ hx ⟨C', b'⟩ hx' heq
    simp only [Dom, coe_product, Set.mem_prod, mem_coe, mem_filter, mem_powerset] at hx hx'
    simp only at heq
    have hmem : ∀ j : Fin p, (((b = true) ↔ Even (C.filter (· < (j : ℕ))).card) ↔
        ((b' = true) ↔ Even (C'.filter (· < (j : ℕ))).card)) := by
      intro j; rw [← mem_Pat, ← mem_Pat, heq]
    have hp : 0 < p := by omega
    have hb : b = b' := by
      have := hmem ⟨0, hp⟩
      simp at this
      cases b <;> cases b' <;> simp_all
    subst hb
    have hev : ∀ j : ℕ, j < p → (Even (C.filter (· < j)).card ↔ Even (C'.filter (· < j)).card) := by
      intro j hj
      have := hmem ⟨j, hj⟩
      simp only at this
      cases b <;> tauto
    have hCC : C = C' := by
      ext c
      by_cases hc : c < p - 1
      · have h1 := hev c (by omega)
        have h2 := hev (c + 1) (by omega)
        rw [cnt_succ, cnt_succ] at h2
        tauto
      · have hA : c ∉ C := fun hm => hc (by simpa using hx.1.1 hm)
        have hB : c ∉ C' := fun hm => hc (by simpa using hx'.1.1 hm)
        simp [hA, hB]
    rw [hCC]

theorem facets_zero (D : Matrix (Fin 0) (Fin p) ℝ) : facets D = ∅ := by
  ext F
  simp only [facets, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
  intro h
  exact Nat.succ_ne_zero _ h.2.2

end OMA.Aux164337

open OMA.Aux164337 in
theorem OMA.solution : type_of% @OMA.S_mo_164337.main := by
  intro n p hnp
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · refine ⟨fun D _ => ?_, ?_⟩
    · rw [facets_zero]
      refine ⟨Set.finite_empty, by simp, fun r => ⟨fun _ => by simp, fun _ => ?_⟩⟩
      refine ⟨0, fun x => ?_⟩
      have hx : x = 0 := Subsingleton.elim _ _
      subst hx
      simp [OMA.S_mo_164337.l1Value]
    · refine ⟨0, by simp, ?_⟩
      rw [facets_zero]; simp [OMA.S_mo_164337.facetBound]
  · refine ⟨fun D hD => ?_, ?_⟩
    · have hJ := J_nonempty D hn hD
      refine ⟨?_, ?_, fun r => ⟨fun ⟨B, hB⟩ => card_of_repr D r B hB, fun h => ?_⟩⟩
      · rw [facets_eq D hJ]; exact (RR D).finite_toSet.image _
      · rw [ncard_eq D hJ]; exact RR_card_le D hJ
      · rw [ncard_eq D hJ] at h; exact repr_of D hJ r h
    · have hJ := J_nonempty (V n p) hn (V_rank hnp)
      refine ⟨V n p, V_rank hnp, ?_⟩
      rw [ncard_eq _ hJ]
      exact le_antisymm (RR_card_le _ hJ) (V_card hn hnp)
