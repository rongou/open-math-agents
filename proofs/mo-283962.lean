import OMAStatements.S_mo_283962
import Mathlib

-- Problem: mo-283962
-- Upstream: https://mathoverflow.net/questions/283962
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



namespace OMA.Aux_mo_283962

open OMA.S_mo_283962

theorem finSum_eq_sum {K : Type} [Field K] {m : Nat} (f : Fin m → K) :
    finSum f = ∑ i, f i := by
  induction m with
  | zero => simp [finSum]
  | succ m ih =>
    rw [finSum, Fin.sum_univ_succ, ih]

theorem curve_sum {K : Type} [Field K] (n : Nat) (a : Fin (n + 1) → K) (t : K) :
    finSum (starrCurve n a t) = finSum a := by
  rw [finSum_eq_sum, finSum_eq_sum]
  rw [Fin.sum_univ_castSucc, Fin.sum_univ_castSucc, Fin.sum_univ_castSucc]
  have hp : (∑ i : Fin n, starrCurve n a t i.castSucc.castSucc) =
      ∑ i : Fin n, a i.castSucc := by
    apply Finset.sum_congr rfl
    intro i _
    simp [starrCurve, i.isLt]
    rfl
  have hn : starrCurve n a t (Fin.last n).castSucc = a (Fin.last n) * t := by
    simp [starrCurve]
    exact Or.inl rfl
  have hl : starrCurve n a t (Fin.last (n + 1)) = a (Fin.last n) * (1 - t) := by
    simp [starrCurve]
    exact Or.inl rfl
  rw [hp, hn, hl]
  ring

end OMA.Aux_mo_283962

open OMA.S_mo_283962 OMA.Aux_mo_283962 in
theorem OMA.solution : type_of% @OMA.S_mo_283962.main := by
  refine ⟨?_, ?_, ?_⟩
  · intro K _ n a ha
    obtain ⟨hs, hne⟩ := ha
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro t
      rw [curve_sum, hs]
    · intro t1 t2 h
      simpa [starrCurve, hne] using h
    · intro t j hj
      simpa [starrCurve, hj] using hne (⟨j.val, by omega⟩ : Fin (n + 1))
    · intro t
      simp [starrCurve, hne]
    · intro t
      simp [starrCurve, hne, sub_eq_zero]
      exact eq_comm
    · funext j
      by_cases hj : j.val < n
      · simp [starrCurve, faceEmbedN, hj]
      · simp [starrCurve, faceEmbedN, hj]
    · funext j
      by_cases hj : j.val < n
      · have hj' : j.val < n + 1 := by omega
        simp [starrCurve, faceEmbedLast, hj, hj']
      · by_cases hj' : j.val = n
        · simp [starrCurve, faceEmbedLast, hj']
        · have hk : ¬ j.val < n + 1 := by omega
          simp [starrCurve, faceEmbedLast, hj, hj', hk]
    · unfold altSign
      by_cases h : n % 2 = 0
      · have h' : (n + 1) % 2 ≠ 0 := by omega
        simp [h, h']
      · have h' : (n + 1) % 2 = 0 := by omega
        simp [h, h']
  · intro K _ X A x0 hc
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro c
      induction c with
      | nil => rfl
      | cons p c ih =>
        obtain ⟨m, u, a⟩ := p
        cases u
        simp only [iPush, piPush, ih]
    · intro c
      induction c with
      | nil => exact HigherChowEquiv.refl []
      | cons p c ih =>
        obtain ⟨m, x, a⟩ := p
        obtain ⟨u, hu0, hu1⟩ := hc x x0
        exact HigherChowEquiv.trans
          (HigherChowEquiv.starrBoundary m x x0 a c u hu0 hu1)
          (HigherChowEquiv.cons_congr (m, x0, a) ih)
    · intro c1 c2 h
      induction h with
      | refl => rfl
      | symm _ ih => exact ih.symm
      | trans _ _ ih1 ih2 => exact ih1.trans ih2
      | starrBoundary => rfl
      | cons_congr p _ ih =>
        obtain ⟨m, x, a⟩ := p
        simp only [piPush, ih]
    · intro c h
      cases c with
      | nil => exact HigherChowEquiv.refl []
      | cons p c =>
        obtain ⟨m, x, a⟩ := p
        simp [piPush] at h
  · intro n degs
    unfold ciAntiKDeg
    omega
