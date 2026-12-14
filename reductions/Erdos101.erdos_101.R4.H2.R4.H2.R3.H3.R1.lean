import OMAReductions.R_Erdos101_erdos_101_R4_H2_R4_H2_R3

namespace OMA.R_Erdos101_erdos_101_R4_H2_R4_H2_R3_H3_R1

open EuclideanGeometry
open scoped Classical

/-- Extract four ordered velocity classes and quadratically many distinct events.
Partition first coordinates into bounded-size slabs. Events with two witnesses
in the same slab are charged to a pair there. Pigeonhole the surviving events
by their four slab indices and the position of their marked witness. -/
def H1 : Prop :=
  ∀ k : ℝ, 0 < k → ∃ c : ℝ, 0 < c ∧ ∃ N : ℕ, ∀ T P : Finset ℝ²,
    N ≤ T.card → P ⊆ T → NonCollinearFor 5 (T : Set ℝ²) →
    k * (T.card : ℝ) ≤ P.card →
    (∀ w ∈ P, ∃ M : Finset ℝ, k * (T.card : ℝ) ≤ M.card ∧
      ∀ m ∈ M, 4 ≤ (T.filter (fun q => q 1 - w 1 = m * (q 0 - w 0))).card) →
    ∃ (A : Fin 4 → Finset ℝ²) (i : Fin 4) (E : Finset (ℝ × ℝ)),
      (∀ j, A j ⊆ T) ∧ A i ⊆ P ∧
      (∀ j l : Fin 4, j < l → ∀ u ∈ A j, ∀ v ∈ A l, u 0 < v 0) ∧
      c * (T.card : ℝ)^2 ≤ E.card ∧
      ∀ e ∈ E, ∀ j, ∃ q ∈ A j, q 1 - e.1 * q 0 = e.2

/-- Sweep the trajectories t ↦ q₁ - t q₀. Bound the common events of four
separated velocity classes when one class has distinct velocities, initial
heights and zero times, with the prescribed multiplicities in the ambient family. -/
def H2 : Prop :=
  ∀ c : ℝ, 0 < c → ∃ N : ℕ, ∀ (T : Finset ℝ²) (A : Fin 4 → Finset ℝ²)
    (i : Fin 4) (E : Finset (ℝ × ℝ)), N ≤ T.card → (0 : ℝ²) ∈ T →
    NonCollinearFor 5 (T : Set ℝ²) → (∀ j, A j ⊆ T) →
    (∀ j l : Fin 4, j < l → ∀ u ∈ A j, ∀ v ∈ A l, u 0 < v 0) →
    Set.InjOn (fun w : ℝ² => w 0) (A i) →
    Set.InjOn (fun w : ℝ² => w 1) (A i) →
    Set.InjOn (fun w : ℝ² => w 1 / w 0) (A i) →
    (∀ w ∈ A i, w 0 ≠ 0 ∧ w 1 ≠ 0 ∧
      (T.filter (fun q => q 0 = w 0)).card = 3 ∧
      (T.filter (fun q => q 1 = w 1)).card = 3 ∧
      (T.filter (fun q => q 1 * w 0 = q 0 * w 1)).card = 4) →
    (∀ e ∈ E, ∀ j, ∃ q ∈ A j, q 1 - e.1 * q 0 = e.2) →
    (E.card : ℝ) < c * (T.card : ℝ)^2

theorem main : H1 → H2 → OMA.R_Erdos101_erdos_101_R4_H2_R4_H2_R3.H3 := by
  intro extract bound k hk
  obtain ⟨c, hc, n, he⟩ := extract k hk
  obtain ⟨n', hb⟩ := bound c hc
  refine ⟨max n n', ?_⟩
  intro T P hN hPT hz h5 hsize hx hy hs hf
  by_contra h
  push_neg at h
  obtain ⟨A, i, E, hAT, hi, hord, hlarge, hevent⟩ :=
    he T P (by omega) hPT h5 hsize (by
      intro w hw
      obtain ⟨M, hm, hcard⟩ := h w hw
      exact ⟨M, hcard, hm⟩)
  exact (hb T A i E (by omega) hz h5 hAT hord (hx.mono hi) (hy.mono hi)
    (hs.mono hi) (fun w hw => hf w (hi hw)) hevent).not_ge hlarge

end OMA.R_Erdos101_erdos_101_R4_H2_R4_H2_R3_H3_R1
