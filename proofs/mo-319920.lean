import OMAStatements.S_mo_319920
import Mathlib

open OMA.S_mo_319920 in
theorem OMA.solution : type_of% @OMA.S_mo_319920.main := by
  intro h
  letI : TopologicalSpace (ℕ → ℝ) := OMA.S_mo_319920.boxTopology
  have hc : ConnectedSpace (ℕ → ℝ) := inferInstance
  let B : Set (ℕ → ℝ) := {f | ∃ M : ℝ, ∀ i, |f i| ≤ M}
  have hgen : ∀ f : ℕ → ℝ, IsOpen (Set.pi Set.univ (fun i => Set.Ioo (f i - 1) (f i + 1))) := by
    intro f
    apply TopologicalSpace.isOpen_generateFrom_of_mem
    exact ⟨_, fun i => isOpen_Ioo, rfl⟩
  have hmem : ∀ f : ℕ → ℝ, f ∈ Set.pi Set.univ (fun i => Set.Ioo (f i - 1) (f i + 1)) := by
    intro f i _; constructor <;> linarith
  have hBo : IsOpen B := by
    rw [isOpen_iff_forall_mem_open]
    intro f ⟨M, hM⟩
    refine ⟨_, ?_, hgen f, hmem f⟩
    intro g hg
    refine ⟨M + 1, fun i => ?_⟩
    have := hg i (Set.mem_univ i)
    have h1 := hM i
    rw [abs_le] at h1 ⊢
    constructor <;> linarith [this.1, this.2, h1.1, h1.2]
  have hBc : IsOpen Bᶜ := by
    rw [isOpen_iff_forall_mem_open]
    intro f hf
    refine ⟨_, ?_, hgen f, hmem f⟩
    intro g hg ⟨M, hM⟩
    apply hf
    refine ⟨M + 1, fun i => ?_⟩
    have := hg i (Set.mem_univ i)
    have h1 := hM i
    rw [abs_le] at h1 ⊢
    constructor <;> linarith [this.1, this.2, h1.1, h1.2]
  have hclopen : IsClopen B := ⟨isOpen_compl_iff.mp hBc, hBo⟩
  have h0 : (0 : ℕ → ℝ) ∈ B := ⟨0, fun i => by simp⟩
  have hu : (fun n : ℕ => (n : ℝ)) ∉ B := by
    rintro ⟨M, hM⟩
    obtain ⟨n, hn⟩ := exists_nat_gt M
    have := hM n
    rw [abs_of_nonneg (Nat.cast_nonneg n)] at this
    linarith
  rcases isClopen_iff.mp hclopen with h | h
  · rw [h] at h0; exact h0
  · rw [h] at hu; exact hu trivial
