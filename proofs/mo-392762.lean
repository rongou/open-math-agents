import OMAStatements.S_mo_392762
import Mathlib
open OMA.S_mo_392762

theorem OMA.solution : type_of% @OMA.S_mo_392762.main := by
  classical
  intro N hN
  have hNr : (0 : ℝ) < N := by exact_mod_cast hN
  let f : Box (N + 1) → ℝ := fun x => (∑ i : Fin N, (x i.succ : ℝ)) - (x 0 : ℝ)
  refine ⟨f, ?_, ?_⟩
  · intro x y
    rw [Real.dist_eq]
    dsimp [f, oneDist]
    rw [Fin.sum_univ_succ]
    have he : ((∑ i : Fin N, (x i.succ : ℝ)) - (x 0 : ℝ)) - ((∑ i : Fin N, (y i.succ : ℝ)) - (y 0 : ℝ)) = ((y 0 : ℝ) - (x 0 : ℝ)) + ∑ i : Fin N, ((x i.succ : ℝ) - (y i.succ : ℝ)) := by rw [Finset.sum_sub_distrib]; ring
    rw [he, abs_sub_comm (x 0 : ℝ) (y 0 : ℝ)]
    have hsumabs : |∑ i : Fin N, ((x i.succ : ℝ) - (y i.succ : ℝ))| ≤ ∑ i : Fin N, |(x i.succ : ℝ) - (y i.succ : ℝ)| := by
      simpa using (Finset.abs_sum_le_sum_abs (fun i : Fin N => (x i.succ : ℝ) - (y i.succ : ℝ)) Finset.univ)
    exact (abs_add_le _ _).trans (add_le_add_right hsumabs _)
  have hr : Set.range f = Set.Ioo (-(2 * Real.pi)) (2 * Real.pi * N) := by
    ext z
    constructor
    · rintro ⟨x, rfl⟩
      have hsum : 0 ≤ ∑ i : Fin N, (x i.succ : ℝ) := Finset.sum_nonneg fun i _ => (x i.succ).2.1
      have hlt : (∑ i : Fin N, (x i.succ : ℝ)) < ∑ _i : Fin N, (2 * Real.pi) := by
        have : NeZero N := ⟨hN.ne'⟩
        exact Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty fun i _ => (x i.succ).2.2
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hlt
      constructor <;> dsimp [f] <;> linarith [(x 0).2.1, (x 0).2.2]
    · intro hz
      have hz' := hz.1
      have hz'' := hz.2
      let zero : Set.Ico (0 : ℝ) (2 * Real.pi) := ⟨0, le_rfl, by positivity⟩
      by_cases h : 0 ≤ z
      · let t : Set.Ico (0 : ℝ) (2 * Real.pi) := ⟨z / N, div_nonneg h hNr.le, (div_lt_iff₀ hNr).mpr hz''⟩
        refine ⟨Fin.cons zero (fun _ : Fin N => t), ?_⟩
        simp [f, zero, t]
        field_simp [hNr.ne']
      · let t : Set.Ico (0 : ℝ) (2 * Real.pi) := ⟨-z, by linarith, by linarith⟩
        exact ⟨Fin.cons t (fun _ : Fin N => zero), by simp [f, t, zero]⟩
  refine ⟨hr, ?_⟩
  intro S hcover
  have hpoint (i : Fin (N + 1)) : 3 * (i : ℝ) ∈ Set.range f := by
    rw [hr]
    have hi : (i : ℝ) ≤ N := by exact_mod_cast Nat.le_of_lt_succ i.isLt
    have hi' : (0 : ℝ) ≤ i := by positivity
    constructor <;> nlinarith [Real.pi_gt_three, mul_pos (sub_pos.mpr Real.pi_gt_three) hNr]
  choose g hg hdist using fun i => hcover _ (hpoint i)
  have hinj : Function.Injective g := by
    intro i j hij
    have hb : dist (3 * (i : ℝ)) (3 * (j : ℝ)) ≤ 2 := calc
      _ ≤ dist (3 * (i : ℝ)) (g i) + dist (g i) (3 * (j : ℝ)) := dist_triangle _ _ _
      _ ≤ 2 := by rw [hij, dist_comm (g j)]; linarith [hdist i, hdist j, show dist (3 * (i : ℝ)) (g j) ≤ 1 from hij ▸ hdist i]
    rw [Real.dist_eq, abs_le] at hb
    apply Fin.ext
    rcases lt_trichotomy i.val j.val with h|h|h
    · have hh : (i : ℝ) + 1 ≤ (j : ℝ) := by exact_mod_cast h
      linarith
    · exact h
    · have hh : (j : ℝ) + 1 ≤ (i : ℝ) := by exact_mod_cast h
      linarith
  have hc := Finset.card_le_card_of_injOn (s := Finset.univ) (t := S) g (fun i _ => hg i) hinj.injOn
  simpa using hc
