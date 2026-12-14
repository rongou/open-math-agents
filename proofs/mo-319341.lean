import OMAStatements.S_mo_319341
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
Proof of the simultaneous aligned orthonormal bases for spectral Sobolev spaces `H^{s₁}` and
`H^{s₂}`:
1. For every `k`, `1 + lam k > 0`. In `sobolevInner lam s (spectralBasis lam s j) (spectralBasis lam s k)`,
   the `tsum` collapses via `tsum_eq_single` to `1` when `j = k` (using `rpow_add`) and `0` when
   `j ≠ k`.
2. Similarly `sobolevInner lam s u (spectralBasis lam s k)` collapses via `tsum_eq_single k` to
   `(1 + lam k)^(s / 2) * u k`, whose square equals `(1 + lam k)^s * (u k * u k)`, giving the
   Parseval identity term-by-term and zero orthogonal complement since `(1 + lam k)^(s/2) > 0`.
3. `spectralBasis lam s₂ k j = (1 + lam k)^((s₁ - s₂)/2) * spectralBasis lam s₁ k j` follows
   directly from `Real.rpow_add` and `(s₁ - s₂)/2 + (-s₁/2) = -s₂/2`.
-/

open OMA.S_mo_319341

theorem OMA.solution : type_of% @OMA.S_mo_319341.main := by
  intro lam hlam
  have hpos : ∀ k : ℕ, 0 < 1 + lam k := fun k => by linarith [hlam k]
  refine ⟨?_, ?_, ?_⟩
  · intro s j k
    unfold sobolevInner spectralBasis
    by_cases hjk : j = k
    · subst hjk
      rw [if_pos rfl, tsum_eq_single j]
      · simp only [↓reduceIte]
        rw [← Real.rpow_add (hpos j), ← Real.rpow_add (hpos j)]
        have hexp : s + (-s / 2 + -s / 2) = 0 := by ring
        rw [hexp, Real.rpow_zero]
      · intro i hi
        simp [hi]
    · rw [if_neg hjk]
      have hzero : ∀ i : ℕ,
          (1 + lam i) ^ s * ((if i = j then (1 + lam j) ^ (-s / 2) else 0) *
            (if i = k then (1 + lam k) ^ (-s / 2) else 0)) = 0 := by
        intro i
        by_cases hij : i = j
        · subst hij
          simp [hjk]
        · simp [hij]
      simp only [hzero, tsum_zero]
  · intro s u
    have hcoeff : ∀ k : ℕ,
        sobolevInner lam s u (spectralBasis lam s k) = (1 + lam k) ^ (s / 2) * u k := by
      intro k
      unfold sobolevInner spectralBasis
      rw [tsum_eq_single k]
      · simp only [↓reduceIte]
        calc (1 + lam k) ^ s * (u k * (1 + lam k) ^ (-s / 2))
            = ((1 + lam k) ^ s * (1 + lam k) ^ (-s / 2)) * u k := by ring
          _ = (1 + lam k) ^ (s + -s / 2) * u k := by rw [← Real.rpow_add (hpos k)]
          _ = (1 + lam k) ^ (s / 2) * u k := by congr 2; ring
      · intro i hi
        simp [hi]
    refine ⟨hcoeff, ?_, ?_⟩
    · conv_rhs => unfold sobolevInner
      congr 1
      ext k
      rw [hcoeff k]
      calc ((1 + lam k) ^ (s / 2) * u k) ^ 2
          = ((1 + lam k) ^ (s / 2) * (1 + lam k) ^ (s / 2)) * (u k * u k) := by ring
        _ = (1 + lam k) ^ (s / 2 + s / 2) * (u k * u k) := by rw [← Real.rpow_add (hpos k)]
        _ = (1 + lam k) ^ s * (u k * u k) := by congr 2; ring
    · intro horth
      ext k
      have hk := horth k
      rw [hcoeff k] at hk
      exact (mul_eq_zero.mp hk).resolve_left (ne_of_gt (Real.rpow_pos_of_pos (hpos k) _))
  · intro s₁ s₂ k j
    unfold spectralBasis
    by_cases hjk : j = k
    · simp only [hjk, ↓reduceIte]
      rw [← Real.rpow_add (hpos k)]
      congr 1
      ring
    · simp [hjk]
