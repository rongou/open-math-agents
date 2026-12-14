import OMAStatements.S_mo_295336
import Mathlib
namespace OMA.S_mo_295336

theorem pell_inv : ∀ n : Nat, (pellSeq n).1 * (pellSeq n).1 - 2 * ((pellSeq n).2 * (pellSeq n).2) = 1 ∧
    1 ≤ (pellSeq n).1 ∧ 0 ≤ (pellSeq n).2
  | 0 => by simp [pellSeq]
  | n + 1 => by
    obtain ⟨h1, h2, h3⟩ := pell_inv n
    simp only [pellSeq]
    refine ⟨by linear_combination h1, by linarith, by linarith⟩

theorem split_root {k : Type} [Field k] (s : k) (hs : s * s = 2) (u v : k)
    (h : u * u - 2 * (v * v) = 0) : projEq1 (u, v) (s, 1) ∨ projEq1 (u, v) (-s, 1) := by
  have : (u - s * v) * (u + s * v) = 0 := by linear_combination h - (v * v) * hs
  rcases mul_eq_zero.1 this with h | h
  · left; simp only [projEq1]; linear_combination h
  · right; simp only [projEq1]; linear_combination h

theorem not_opp {k : Type} [Field k] (s : k) (h2 : (2 : k) ≠ 0) (hs : s * s = 2) :
    ¬ projEq1 (s, (1 : k)) (-s, 1) := by
  intro h
  simp only [projEq1, mul_one] at h
  have hs0 : s = 0 := by
    have : (2 : k) * s = 0 := by linear_combination h
    exact (mul_eq_zero.1 this).resolve_left h2
  rw [hs0] at hs
  exact h2 (by simpa using hs.symm)

end OMA.S_mo_295336

open OMA.S_mo_295336 in
/-- The parametrizations satisfy the equations by ring identities; points at infinity split as u = ±s v using s^2 = 2; the Pell recursion preserves x^2 - 2y^2 = 1 and increases. -/
theorem OMA.solution : type_of% @OMA.S_mo_295336.main := by
  refine ⟨⟨?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_, ?_⟩⟩
  · intro R _ u v; simp only [pellParam, pellHom]; ring
  · intro k _ s h2 hs
    refine ⟨?_, ?_, not_opp s h2 hs, ?_⟩
    · rintro ⟨h, _, _⟩
      exact not_opp s h2 hs h
    · intro X Y _ h
      simp only [pellHom] at h
      rcases split_root s hs X Y (by linear_combination h) with h' | h'
      · left; simp only [projEq1] at h'; refine ⟨by linear_combination h', by ring, by ring⟩
      · right; simp only [projEq1] at h'; refine ⟨by linear_combination h', by ring, by ring⟩
    · intro u v _ h
      simp only [pellParam] at h
      exact split_root s hs u v h
  · intro n
    obtain ⟨h1, h2, h3⟩ := pell_inv n
    refine ⟨h1, ?_⟩
    show (pellSeq n).1 < 3 * (pellSeq n).1 + 4 * (pellSeq n).2
    linarith
  · intro R _ u v; simp only [tacParam, tacHom]; ring
  · intro k _ u v h2 hu hv hA
    dsimp only
    simp only [tacParam]
    have hA2 : u ^ 2 - v ^ 2 * 2 ≠ 0 := by intro h; apply hA; linear_combination h
    have hA3 : u ^ 2 - 2 * v ^ 2 ≠ 0 := by intro h; apply hA; linear_combination h
    field_simp
    ring_nf
  · intro k _ h2
    refine ⟨by simp [tacHom], ?_⟩
    intro X Y _ h
    simp only [tacHom] at h
    have hX : X = 0 := by
      have : (2 : k) * (X * X * X * X) = 0 := by linear_combination h
      have := (mul_eq_zero.1 this).resolve_left h2
      simpa using this
    subst hX
    refine ⟨by ring, by ring, by ring⟩
  · intro k _ s h2 hs
    refine ⟨?_, ?_, not_opp s h2 hs, ?_⟩
    · simp only [tacParam]; rw [mul_one, hs]; ring
    · simp only [tacParam]; rw [mul_one, neg_mul_neg, hs]; ring
    · intro u v _ h
      simp only [tacParam] at h
      exact split_root s hs u v (mul_self_eq_zero.mp h)
  · intro n
    obtain ⟨h1, h2, h3⟩ := pell_inv n
    simp only [tacIntSeq]
    refine ⟨by linear_combination ((pellSeq n).2 * (pellSeq n).2) * h1, ?_⟩
    show (pellSeq n).2 < 2 * (pellSeq n).1 + 3 * (pellSeq n).2
    linarith
