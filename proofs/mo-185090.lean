import OMAStatements.S_mo_185090
import Mathlib.GroupTheory.Perm.Closure

open OMA.S_mo_185090

private def sigma : Equiv.Perm (Fin 6 × Fin 6) :=
  moveL * moveT * moveB * moveL * moveB * moveR * moveR

private def wordW : Equiv.Perm (Fin 6 × Fin 6) :=
  moveL * moveL * moveT * moveT * moveL * moveT * moveL * moveT * moveT

private lemma sigma_support : sigma.support = Finset.univ := by
  rw [Finset.eq_univ_iff_forall]
  intro p
  rw [Equiv.Perm.mem_support]
  revert p
  decide

private lemma sigma_reach : ∀ y : Fin 6 × Fin 6, ∃ k : Fin 36, (sigma ^ (k : ℕ)) (0, 0) = y := by
  decide

private lemma sigma_isCycle : sigma.IsCycle := by
  refine ⟨(0, 0), by decide, fun y _ => ?_⟩
  obtain ⟨k, hk⟩ := sigma_reach y
  exact ⟨(k : ℤ), by simpa [zpow_natCast] using hk⟩

private lemma sigma_pow_17 : (sigma ^ 17) (1, 4) = (5, 1) := by
  decide +kernel

private lemma wordW_pow_15 : wordW ^ 15 = Equiv.swap ((1 : Fin 6), (4 : Fin 6)) (5, 1) := by
  refine Equiv.ext fun p => ?_
  revert p
  decide +kernel

theorem OMA.solution : type_of% @OMA.S_mo_185090.main := by
  set G := Subgroup.closure ({moveT, moveB, moveL, moveR} : Set (Equiv.Perm (Fin 6 × Fin 6)))
  have hT : moveT ∈ G := Subgroup.subset_closure (by simp)
  have hB : moveB ∈ G := Subgroup.subset_closure (by simp)
  have hL : moveL ∈ G := Subgroup.subset_closure (by simp)
  have hR : moveR ∈ G := Subgroup.subset_closure (by simp)
  have hσ : sigma ∈ G := by
    unfold sigma
    exact G.mul_mem (G.mul_mem (G.mul_mem (G.mul_mem (G.mul_mem (G.mul_mem hL hT) hB) hL) hB) hR) hR
  have hw : wordW ∈ G := by
    unfold wordW
    exact G.mul_mem (G.mul_mem (G.mul_mem (G.mul_mem (G.mul_mem (G.mul_mem (G.mul_mem (G.mul_mem hL hL) hT) hT) hL) hT) hL) hT) hT
  have hswap : Equiv.swap ((1 : Fin 6), (4 : Fin 6)) ((sigma ^ 17) (1, 4)) ∈ G := by
    rw [sigma_pow_17, ← wordW_pow_15]
    exact G.pow_mem hw 15
  have htop : Subgroup.closure ({sigma, Equiv.swap ((1 : Fin 6), (4 : Fin 6)) ((sigma ^ 17) (1, 4))} :
      Set (Equiv.Perm (Fin 6 × Fin 6))) = ⊤ :=
    Equiv.Perm.closure_cycle_coprime_swap (by decide) sigma_isCycle sigma_support (1, 4)
  rw [eq_top_iff, ← htop, Subgroup.closure_le]
  intro x hx
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
  rcases hx with rfl | rfl
  · exact hσ
  · exact hswap
