import OMAStatements.S_mo_233317
import Mathlib

namespace OMA.D233317

/-- The base segment of the comb. -/
def B : Set (ℝ × ℝ) := Set.Icc 0 1 ×ˢ {0}

/-- The `n`-th tooth, at `x = 1/(n+1)`. -/
def T (n : ℕ) : Set (ℝ × ℝ) := {1 / ((n : ℝ) + 1)} ×ˢ Set.Icc 0 1

/-- The deleted comb: base, teeth, and the single limit point `(0,1)`. -/
def S : Set (ℝ × ℝ) := (⋃ n : ℕ, B ∪ T n) ∪ {((0 : ℝ), (1 : ℝ))}

lemma inv_pos' (n : ℕ) : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity

lemma inv_le_one' (n : ℕ) : 1 / ((n : ℝ) + 1) ≤ 1 := by
  rw [div_le_one (by positivity)]
  have : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  linarith

lemma tooth_mem (n : ℕ) (t : ℝ) (h0 : 0 ≤ t) (h1 : t ≤ 1) : (1 / ((n : ℝ) + 1), t) ∈ S :=
  Or.inl (Set.mem_iUnion.2 ⟨n, Or.inr ⟨rfl, h0, h1⟩⟩)

lemma p_mem : ((0 : ℝ), (1 : ℝ)) ∈ S := Or.inr rfl

lemma S_conn : IsConnected S := by
  refine ⟨⟨_, p_mem⟩, ?_⟩
  have hC : IsPreconnected (⋃ n : ℕ, B ∪ T n) := by
    apply isPreconnected_iUnion
    · refine ⟨((0 : ℝ), (0 : ℝ)), Set.mem_iInter.2 fun n => Or.inl ?_⟩
      exact ⟨⟨le_refl _, zero_le_one⟩, rfl⟩
    · intro n
      apply IsPreconnected.union (1 / ((n : ℝ) + 1), 0)
      · exact ⟨⟨(inv_pos' n).le, inv_le_one' n⟩, rfl⟩
      · exact ⟨rfl, le_refl _, zero_le_one⟩
      · exact isPreconnected_Icc.prod isPreconnected_singleton
      · exact isPreconnected_singleton.prod isPreconnected_Icc
  apply hC.subset_closure Set.subset_union_left
  apply Set.union_subset subset_closure
  rw [Set.singleton_subset_iff]
  apply mem_closure_of_tendsto (f := fun n : ℕ => (1 / ((n : ℝ) + 1), (1 : ℝ)))
    (b := Filter.atTop)
  · exact (tendsto_one_div_add_atTop_nhds_zero_nat).prodMk_nhds tendsto_const_nhds
  · exact Filter.Eventually.of_forall fun n =>
      Set.mem_iUnion.2 ⟨n, Or.inr ⟨rfl, zero_le_one, le_refl _⟩⟩

lemma teeth (w : ℝ × ℝ) (hw : w ∈ S) (h2 : 1 / 2 < w.2) :
    w = ((0 : ℝ), (1 : ℝ)) ∨ ∃ m : ℕ, w.1 = 1 / ((m : ℝ) + 1) := by
  rcases hw with hw | hw
  · obtain ⟨m, hm⟩ := Set.mem_iUnion.1 hw
    rcases hm with hm | hm
    · have : w.2 = 0 := hm.2
      linarith
    · exact Or.inr ⟨m, hm.1⟩
  · exact Or.inl hw

/-- A cut value strictly between the teeth `m+1` and `m`. -/
noncomputable def c (m : ℕ) : ℝ := 2 / (2 * (m : ℝ) + 3)

lemma c_pos (m : ℕ) : 0 < c m := by unfold c; positivity

lemma c_lt (m : ℕ) : c m < 1 / ((m : ℝ) + 1) := by
  unfold c
  rw [div_lt_div_iff₀ (by positivity) (by positivity)]
  linarith

lemma c_ne (m k : ℕ) : 1 / ((k : ℝ) + 1) ≠ c m := by
  unfold c
  intro h
  rw [div_eq_div_iff (by positivity) (by positivity)] at h
  have h' : ((2 * m + 3 : ℕ) : ℝ) = ((2 * (k + 1) : ℕ) : ℝ) := by push_cast; linarith
  have := Nat.cast_injective h'
  omega

lemma sep (W : Set S) (hW : IsPreconnected W) (hV : ∀ w ∈ W, (1 : ℝ) / 2 < w.1.2)
    (hp : (⟨_, p_mem⟩ : S) ∈ W) (y : S) (hy : y ∈ W) : y = ⟨_, p_mem⟩ := by
  by_contra hne
  have hne' : y.1 ≠ ((0 : ℝ), (1 : ℝ)) := fun h => hne (Subtype.ext h)
  obtain ⟨m, hm⟩ := (teeth y.1 y.2 (hV y hy)).resolve_left hne'
  have hcont : Continuous (fun w : S => w.1.1) := continuous_fst.comp continuous_subtype_val
  obtain ⟨z, _, hz1, hz2⟩ := hW {w : S | w.1.1 < c m} {w : S | c m < w.1.1}
    (isOpen_lt hcont continuous_const) (isOpen_lt continuous_const hcont)
    (by
      intro w hw
      rcases teeth w.1 w.2 (hV w hw) with h | ⟨k, hk⟩
      · left
        show w.1.1 < c m
        rw [h]
        exact c_pos m
      · rcases lt_or_gt_of_ne (show w.1.1 ≠ c m by rw [hk]; exact c_ne m k) with h | h
        · exact Or.inl h
        · exact Or.inr h)
    ⟨_, hp, show (0 : ℝ) < c m from c_pos m⟩
    ⟨y, hy, show c m < y.1.1 by rw [hm]; exact c_lt m⟩
  exact lt_asymm (show z.1.1 < c m from hz1) (show c m < z.1.1 from hz2)

end OMA.D233317

open OMA.D233317 in
theorem OMA.solution : type_of% @OMA.S_mo_233317.main := by
  have : ConnectedSpace S := Subtype.connectedSpace S_conn
  let pY : S := ⟨_, p_mem⟩
  let V : Set S := {w | (1 : ℝ) / 2 < w.1.2}
  have hVo : IsOpen V := isOpen_lt continuous_const (continuous_snd.comp continuous_subtype_val)
  have hpV : pY ∈ V := show (1 : ℝ) / 2 < 1 by norm_num
  refine ⟨S, inferInstance, ?_, {w | w ≠ pY}, V, isOpen_ne, hVo, ?_, fun _ => false,
    fun c => @decide (c = ConnectedComponents.mk ⟨pY, hpV⟩) (Classical.dec _), ?_, ?_⟩
  · intro hlc
    rw [locallyConnectedSpace_iff_subsets_isOpen_isConnected] at hlc
    obtain ⟨W, hWV, hWo, hpW, hWc⟩ := hlc pY V (hVo.mem_nhds hpV)
    have hsep := sep W hWc.isPreconnected (fun w hw => hWV hw) hpW
    let f : ℕ → S := fun n => ⟨_, tooth_mem n 1 zero_le_one (le_refl _)⟩
    have hf : Filter.Tendsto f Filter.atTop (nhds pY) := by
      apply tendsto_subtype_rng.2
      exact (tendsto_one_div_add_atTop_nhds_zero_nat).prodMk_nhds tendsto_const_nhds
    obtain ⟨n, hn⟩ := (hf.eventually (hWo.mem_nhds hpW)).exists
    have := congrArg (fun w : S => w.1.1) (hsep _ hn)
    simp only [f, pY] at this
    exact absurd this (inv_pos' n).ne'
  · ext w
    simp only [Set.mem_union, Set.mem_setOf_eq, Set.mem_univ, iff_true]
    by_cases h : w = pY
    · right
      rw [h]
      exact hpV
    · exact Or.inl h
  · intro y hu hv
    symm
    rw [decide_eq_false_iff_not, ConnectedComponents.coe_eq_coe']
    intro hmem
    have hpre := (isPreconnected_connectedComponent (x := (⟨pY, hpV⟩ : V))).image
      Subtype.val continuous_subtype_val.continuousOn
    have := sep _ hpre (by
        rintro _ ⟨w, _, rfl⟩
        exact w.2)
      ⟨⟨pY, hpV⟩, mem_connectedComponent, rfl⟩ y ⟨⟨y, hv⟩, hmem, rfl⟩
    exact hu this
  · rintro ⟨h, hU, hV⟩
    have e1 := hV ⟨pY, hpV⟩
    let u0 : S := ⟨((0 : ℝ), (0 : ℝ)), Or.inl (Set.mem_iUnion.2 ⟨0, Or.inl
      ⟨⟨le_refl _, zero_le_one⟩, rfl⟩⟩)⟩
    have hu0 : u0 ≠ pY := by
      intro h
      have := congrArg (fun w : S => w.1.2) h
      simp [u0, pY] at this
    have e2 := hU ⟨u0, hu0⟩
    have e3 : (ConnectedComponents.mk u0 : ConnectedComponents S) = ConnectedComponents.mk pY := by
      rw [ConnectedComponents.coe_eq_coe', PreconnectedSpace.connectedComponent_eq_univ]
      trivial
    simp only at e2 e1
    rw [e3, e1] at e2
    simp at e2
