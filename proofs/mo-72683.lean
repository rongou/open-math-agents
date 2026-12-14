import OMAStatements.S_mo_72683
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

open OMA.S_mo_72683

private theorem filter_le_eq_insert_lt {n : ℕ} {t : Fin n → ℝ} (ht : StrictMono t) (k : Fin n) :
    Finset.univ.filter (fun i : Fin n => t i ≤ t k) =
      insert k (Finset.univ.filter (fun i : Fin n => t i < t k)) := by
  ext i
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
  constructor
  · intro hle
    rcases lt_or_eq_of_le hle with hlt | heq
    · right; exact hlt
    · left; exact ht.injective heq
  · rintro (rfl | hlt)
    · exact le_rfl
    · exact hlt.le

private theorem telescope_initial {n : ℕ} (X₀ : ℝ) (t Δ : Fin n → ℝ) (ht : StrictMono t)
    (f : ℝ → ℝ) :
    ∀ m : ℕ, m ≤ n →
      f (X₀ + ∑ i ∈ Finset.univ.filter (fun i : Fin n => i.1 < m), Δ i) - f X₀ =
        ∑ i ∈ Finset.univ.filter (fun i : Fin n => i.1 < m),
          (f (jumpPathLeft X₀ t Δ (t i) + Δ i) - f (jumpPathLeft X₀ t Δ (t i))) := by
  intro m
  induction m with
  | zero =>
    intro _
    simp
  | succ m ih =>
    intro hm
    let k : Fin n := ⟨m, hm⟩
    have hset : Finset.univ.filter (fun i : Fin n => i.1 < m + 1) =
        insert k (Finset.univ.filter (fun i : Fin n => i.1 < m)) := by
      ext i
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
        Fin.ext_iff, k]
      omega
    have hk_not : k ∉ Finset.univ.filter (fun i : Fin n => i.1 < m) := by
      simp [k]
    have hlt_eq : Finset.univ.filter (fun i : Fin n => t i < t k) =
        Finset.univ.filter (fun i : Fin n => i.1 < m) := by
      ext i
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · intro h
        have : i < k := ht.lt_iff_lt.mp h
        exact this
      · intro h
        exact ht (show i < k from h)
    have hleft : jumpPathLeft X₀ t Δ (t k) =
        X₀ + ∑ i ∈ Finset.univ.filter (fun i : Fin n => i.1 < m), Δ i := by
      unfold jumpPathLeft
      rw [hlt_eq]
    rw [hset, Finset.sum_insert hk_not, Finset.sum_insert hk_not]
    have hih := ih (Nat.le_of_succ_le hm)
    have hadd : X₀ + (Δ k + ∑ i ∈ Finset.univ.filter (fun i : Fin n => i.1 < m), Δ i) =
        jumpPathLeft X₀ t Δ (t k) + Δ k := by
      rw [hleft]; ring
    rw [hadd]
    rw [← hleft] at hih
    linarith

private theorem filter_le_T_eq_initial {n : ℕ} {t : Fin n → ℝ} (ht : StrictMono t) (T : ℝ) :
    ∃ m : ℕ, m ≤ n ∧
      Finset.univ.filter (fun i : Fin n => t i ≤ T) =
        Finset.univ.filter (fun i : Fin n => i.1 < m) := by
  let S := Finset.univ.filter (fun i : Fin n => t i ≤ T)
  by_cases hne : S.Nonempty
  · let k := S.max' hne
    have hkS : k ∈ S := Finset.max'_mem S hne
    have htk : t k ≤ T := (Finset.mem_filter.mp hkS).2
    refine ⟨k.1 + 1, k.2, ?_⟩
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · intro hi
      have hle : i ≤ k := Finset.le_max' S i (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩)
      exact Nat.lt_succ_of_le hle
    · intro hi
      have hle : i ≤ k := Nat.le_of_lt_succ hi
      exact le_trans (ht.monotone hle) htk
  · refine ⟨0, Nat.zero_le n, ?_⟩
    change S = _
    rw [Finset.not_nonempty_iff_eq_empty.mp hne]
    ext i
    simp

theorem OMA.solution : type_of% @OMA.S_mo_72683.main := by
  intro n X₀ t Δ ht
  have hstep : ∀ k : Fin n, jumpPath X₀ t Δ (t k) = jumpPathLeft X₀ t Δ (t k) + Δ k := by
    intro k
    unfold jumpPath jumpPathLeft
    rw [filter_le_eq_insert_lt ht k]
    have hk : k ∉ Finset.univ.filter (fun i : Fin n => t i < t k) := by simp
    rw [Finset.sum_insert hk]
    ring
  have htel : ∀ (f : ℝ → ℝ) (T : ℝ),
      f (jumpPath X₀ t Δ T) - f X₀ =
        ∑ i ∈ Finset.univ.filter (fun i : Fin n => t i ≤ T),
          (f (jumpPathLeft X₀ t Δ (t i) + Δ i) - f (jumpPathLeft X₀ t Δ (t i))) := by
    intro f T
    rcases filter_le_T_eq_initial ht T with ⟨m, hm, hset⟩
    unfold jumpPath
    rw [hset]
    exact telescope_initial X₀ t Δ ht f m hm
  refine ⟨hstep, ?_, ?_⟩
  · intro f f' T
    rw [htel f T]
    unfold jumpMeasureInt
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl (fun i _ => ?_)
    ring
  · intro T
    have hexp : Real.exp (jumpPath X₀ t Δ T) - Real.exp X₀ =
        jumpMeasureInt t Δ T
          (fun s x => Real.exp (jumpPathLeft X₀ t Δ s) * (Real.exp x - 1)) := by
      rw [htel Real.exp T]
      unfold jumpMeasureInt
      refine Finset.sum_congr rfl (fun i _ => ?_)
      rw [Real.exp_add]
      ring
    refine ⟨hexp, ?_⟩
    rw [hexp]
    unfold jumpMeasureInt
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl (fun i _ => ?_)
    ring
