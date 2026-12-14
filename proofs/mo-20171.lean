import OMAStatements.S_mo_20171

open OMA.S_mo_20171

namespace OMA.P_mo_20171

open MeasureTheory Set

lemma cell_meas {m n : ℕ} (a : Grid m n) : MeasurableSet (cell a) :=
  MeasurableSet.univ_pi (fun _ => measurableSet_Ico)

lemma cell_vol {m n : ℕ} (a : Grid m n) : volume (cell a) = 1 := by
  unfold cell
  rw [Real.volume_pi_Ico]
  simp

lemma mem_cell_iff {m n : ℕ} (a : Grid m n) (x : Fin m → ℝ) :
    x ∈ cell a ↔ ∀ i, anchor a i ≤ x i ∧ x i < anchor a i + 1 := by
  simp [cell, Set.mem_pi]

lemma anchor_nonneg {m n : ℕ} (a : Grid m n) (i : Fin m) : (0 : ℝ) ≤ anchor a i := by
  simp [anchor]

lemma floor_eq_of_mem {m n : ℕ} (a : Grid m n) (x : Fin m → ℝ) (hx : x ∈ cell a)
    (i : Fin m) : ⌊x i⌋₊ = (a.val i : ℕ) := by
  rw [mem_cell_iff] at hx
  obtain ⟨h1, h2⟩ := hx i
  have h0 : (0 : ℝ) ≤ x i := le_trans (anchor_nonneg a i) h1
  rw [Nat.floor_eq_iff h0]
  exact ⟨h1, h2⟩

lemma cells_disj {m n : ℕ} : Pairwise (Function.onFun Disjoint (fun a : Grid m n => cell a)) := by
  intro a b hab
  rw [Function.onFun, Set.disjoint_left]
  intro x hxa hxb
  apply hab
  apply Subtype.ext
  funext i
  apply Fin.ext
  rw [← floor_eq_of_mem a x hxa i, ← floor_eq_of_mem b x hxb i]

lemma simplex_sub {m n : ℕ} : simplex m (n : ℝ) ⊆ ⋃ a : Grid m n, cell a := by
  intro x hx
  obtain ⟨h0, hs⟩ := hx
  have hle : ∀ i, x i ≤ n := fun i =>
    le_trans (Finset.single_le_sum (fun j _ => h0 j) (Finset.mem_univ i)) hs
  have hfl : ∀ i, ⌊x i⌋₊ < n + 1 := by
    intro i
    have h3 : (⌊x i⌋₊ : ℝ) ≤ n := le_trans (Nat.floor_le (h0 i)) (hle i)
    have h4 : ⌊x i⌋₊ ≤ n := by exact_mod_cast h3
    omega
  have hsum : ∑ i, ⌊x i⌋₊ ≤ n := by
    have h4 : ((∑ i, ⌊x i⌋₊ : ℕ) : ℝ) ≤ n := by
      push_cast
      exact le_trans (Finset.sum_le_sum (fun i _ => Nat.floor_le (h0 i))) hs
    exact_mod_cast h4
  let a : Grid m n := ⟨fun i => ⟨⌊x i⌋₊, hfl i⟩, hsum⟩
  refine Set.mem_iUnion.2 ⟨a, ?_⟩
  rw [mem_cell_iff]
  intro i
  exact ⟨Nat.floor_le (h0 i), Nat.lt_floor_add_one (x i)⟩

lemma cell_sub {m n : ℕ} (a : Grid m n) : cell a ⊆ simplex m ((n : ℝ) + m) := by
  intro x hx
  rw [mem_cell_iff] at hx
  refine ⟨fun i => le_trans (anchor_nonneg a i) (hx i).1, ?_⟩
  have h1 : ∑ i, x i ≤ ∑ i, (anchor a i + 1) :=
    Finset.sum_le_sum (fun i _ => (hx i).2.le)
  have h2 : ∑ i, anchor a i ≤ n := by
    have := a.property
    unfold anchor
    rw [← Nat.cast_sum]
    exact_mod_cast this
  rw [Finset.sum_add_distrib] at h1
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
    mul_one] at h1
  linarith

lemma key (u v L : ℝ) (h : u - v ≤ L) :
    ENNReal.ofReal (Real.exp u) ≤ ENNReal.ofReal (Real.exp L) * ENNReal.ofReal (Real.exp v) := by
  rw [← ENNReal.ofReal_mul (Real.exp_pos L).le, ← Real.exp_add]
  exact ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 (by linarith))

end OMA.P_mo_20171

open MeasureTheory Set OMA.P_mo_20171 in
theorem OMA.solution : type_of% @OMA.S_mo_20171.main := by
  intro m n g L hg hL
  dsimp only
  have hF : Measurable (fun x => ENNReal.ofReal (Real.exp (g x))) :=
    (Measurable.exp hg).ennreal_ofReal
  have hU : ∀ F : (Fin m → ℝ) → ENNReal,
      ∫⁻ x in ⋃ a : Grid m n, cell a, F x = ∑ a : Grid m n, ∫⁻ x in cell a, F x := by
    intro F
    rw [lintegral_iUnion cell_meas cells_disj F, tsum_fintype]
  constructor
  · calc ∫⁻ x in simplex m (n : ℝ), ENNReal.ofReal (Real.exp (g x))
        ≤ ∫⁻ x in ⋃ a : Grid m n, cell a, ENNReal.ofReal (Real.exp (g x)) :=
          lintegral_mono_set simplex_sub
      _ = ∑ a : Grid m n, ∫⁻ x in cell a, ENNReal.ofReal (Real.exp (g x)) := hU _
      _ ≤ ∑ a : Grid m n, ENNReal.ofReal (Real.exp L) *
            ENNReal.ofReal (Real.exp (g (anchor a))) := by
          apply Finset.sum_le_sum
          intro a _
          calc ∫⁻ x in cell a, ENNReal.ofReal (Real.exp (g x))
              ≤ ∫⁻ x in cell a, ENNReal.ofReal (Real.exp L) *
                  ENNReal.ofReal (Real.exp (g (anchor a))) :=
                setLIntegral_mono measurable_const (fun x hx =>
                  key _ _ _ (abs_le.1 (hL a x hx)).2)
            _ = _ := by rw [setLIntegral_const, cell_vol, mul_one]
      _ = _ := Finset.mul_sum _ _ _ |>.symm
  · calc ∑ a : Grid m n, ENNReal.ofReal (Real.exp (g (anchor a)))
        ≤ ∑ a : Grid m n, ENNReal.ofReal (Real.exp L) *
            ∫⁻ x in cell a, ENNReal.ofReal (Real.exp (g x)) := by
          apply Finset.sum_le_sum
          intro a _
          calc ENNReal.ofReal (Real.exp (g (anchor a)))
              = ∫⁻ x in cell a, ENNReal.ofReal (Real.exp (g (anchor a))) := by
                rw [setLIntegral_const, cell_vol, mul_one]
            _ ≤ ∫⁻ x in cell a, ENNReal.ofReal (Real.exp L) *
                  ENNReal.ofReal (Real.exp (g x)) :=
                setLIntegral_mono (measurable_const.mul hF) (fun x hx => by
                  have := abs_le.1 (hL a x hx)
                  exact key _ _ _ (by linarith))
            _ = _ := lintegral_const_mul _ hF
      _ = ENNReal.ofReal (Real.exp L) *
            ∫⁻ x in ⋃ a : Grid m n, cell a, ENNReal.ofReal (Real.exp (g x)) := by
          rw [← Finset.mul_sum, hU]
      _ ≤ _ := by gcongr; exact iUnion_subset cell_sub
