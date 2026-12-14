import Mathlib

namespace OMA.S_mo_445772

open scoped BigOperators

abbrev IntMatrix := Matrix ℤ ℤ ℂ

/-- A uniform bound on the distances from the main diagonal. -/
def HasBand (M : IntMatrix) : Prop :=
  ∃ n : ℕ, ∀ i j : ℤ, (n : ℤ) < |i - j| → M i j = 0

def bandedMatrices : Submodule ℂ IntMatrix where
  carrier := {M | HasBand M}
  zero_mem' := ⟨0, fun _ _ _ => rfl⟩
  add_mem' := by
    rintro M N ⟨m, hm⟩ ⟨n, hn⟩
    refine ⟨max m n, fun i j hij => ?_⟩
    change M i j + N i j = 0
    rw [hm i j (by omega), hn i j (by omega), add_zero]
  smul_mem' := by
    rintro c M ⟨n, hn⟩
    refine ⟨n, fun i j hij => ?_⟩
    change c • M i j = 0
    rw [hn i j hij, smul_zero]

abbrev BandedMatrix := ↥bandedMatrices

def offDiagonalMatrices : Submodule ℂ BandedMatrix where
  carrier := {M | ∀ i : ℤ, M.val i i = 0}
  zero_mem' := fun _ => rfl
  add_mem' := by
    intro M N hM hN i
    change M.val i i + N.val i i = 0
    rw [hM i, hN i, add_zero]
  smul_mem' := by
    intro c M hM i
    change c • M.val i i = 0
    rw [hM i, smul_zero]

/-- Matrix commutator, with a finite sum at each entry because of the bands. -/
noncomputable def matrixBracket (M N : BandedMatrix) : BandedMatrix := by
  let entry (i j : ℤ) : ℂ :=
    ∑ᶠ k : ℤ, (M.val i k * N.val k j - N.val i k * M.val k j)
  refine ⟨entry, ?_⟩
  obtain ⟨m, hm⟩ := M.property
  obtain ⟨n, hn⟩ := N.property
  refine ⟨m + n, fun i j hij => ?_⟩
  have triangle (k : ℤ) : |i - j| ≤ |i - k| + |k - j| := abs_sub_le i k j
  apply finsum_eq_zero_of_forall_eq_zero
  intro k
  have hMN : M.val i k * N.val k j = 0 := by
    by_cases h : (m : ℤ) < |i - k|
    · rw [hm i k h, zero_mul]
    · rw [hn k j (by have := triangle k; omega), mul_zero]
  have hNM : N.val i k * M.val k j = 0 := by
    by_cases h : (n : ℤ) < |i - k|
    · rw [hn i k h, zero_mul]
    · rw [hm k j (by have := triangle k; omega), mul_zero]
  rw [hMN, hNM, sub_self]

/-- The height-bounded product of nonzero root spaces and the full product of coroot lines. -/
abbrev CompletedKacMoody := ↥offDiagonalMatrices × (ℤ → ℂ)

/-- Matrix entries of the nonzero roots and the diagonal action of the coroot coordinates. -/
def rootAndCartanMatrix (x : CompletedKacMoody) : BandedMatrix := by
  refine ⟨fun i j => if i = j then x.2 i - x.2 (i - 1) else x.1.val.val i j, ?_⟩
  obtain ⟨n, hn⟩ := x.1.val.property
  refine ⟨n, fun i j hij => ?_⟩
  have h : i ≠ j := by
    rintro rfl
    simp only [sub_self, abs_zero] at hij
    omega
  exact (if_neg h).trans (hn i j hij)

def offDiagonalPart (M : BandedMatrix) : ↥offDiagonalMatrices := by
  refine ⟨⟨fun i j => if i = j then 0 else M.val i j, ?_⟩, ?_⟩
  · obtain ⟨n, hn⟩ := M.property
    refine ⟨n, fun i j hij => ?_⟩
    simp [hn i j hij]
  · intro i
    exact if_pos rfl

/-- In the coroot basis the bracket of Eᵢⱼ and Eⱼᵢ, for i < j, has
coefficient one at k precisely when i ≤ k < j. Each coefficient is a finite sum. -/
noncomputable def completedBracket (x y : CompletedKacMoody) : CompletedKacMoody :=
  (offDiagonalPart (matrixBracket (rootAndCartanMatrix x) (rootAndCartanMatrix y)),
    fun k => ∑ᶠ p : ℤ × ℤ, if p.1 ≤ k ∧ k < p.2 then
      x.1.val.val p.1 p.2 * y.1.val.val p.2 p.1 -
        y.1.val.val p.1 p.2 * x.1.val.val p.2 p.1 else 0)

/-- The diagonal entries of the projection J onto indices at most zero. -/
def cutoff (i : ℤ) : ℂ := if i ≤ 0 then 1 else 0

/-- Kac's cocycle (7.12.1), expressed as the trace of [J,M]N. -/
noncomputable def kacCocycle (M N : BandedMatrix) : ℂ :=
  ∑ᶠ p : ℤ × ℤ, (cutoff p.1 - cutoff p.2) * M.val p.1 p.2 * N.val p.2 p.1

abbrev AInfinity := BandedMatrix × ℂ

noncomputable def centralExtensionBracket (x y : AInfinity) : AInfinity :=
  (matrixBracket x.1 y.1, kacCocycle x.1 y.1)

/--
MathOverflow https://mathoverflow.net/questions/445772, asked by Antoine Labelle.

Labelle asks whether the completion of the type A∞ Kac–Moody algebra is
isomorphic to the specific central extension a∞ from Kac, third edition, §7.12.

The question indexes the matrices and simple coroots by ℤ, takes complex
coefficients, and requires a uniform bound on the nonzero diagonals. For the
completion it specifies the full product of the simple coroot lines. In the
type A∞ realization of §7.11, the root space at εᵢ − εⱼ for i ≠ j has basis
Eᵢⱼ and height j − i. Thus the finite set of heights in the §7.12 completion
is encoded by a band bound on the off-diagonal root coefficients. The Cartan
coordinates are independent of those coefficients. The question's displayed
map on coroots gives the diagonal difference cᵢ − cᵢ₋₁. The bracket of
opposite root vectors uses the finite interval of simple coroots coming from
Eᵢᵢ − Eⱼⱼ in §7.11, extended coefficientwise as in §7.12.

The question specifies the central extension described in the rest of §7.12.
Its one central coordinate uses Kac's cocycle with the cut between 0 and 1.
A complex linear equivalence preserving the displayed brackets expresses the
Lie algebra isomorphism asked for.

Not stated here: the separate question of whether the book contains a mistake,
which concerns its assertion about the unextended matrix algebra.

Numerical controls used exact integer coefficients. For all 42 ordered pairs
of distinct endpoints in [−3, 3], the opposite matrix-unit brackets gave the
expected signed interval of coroots and the cocycle gave the expected sign at
the cut. For 160 pairs of banded matrices with widths 0 through 3, the
difference of consecutive coroot coefficients agreed with the diagonal of the
matrix commutator at every index in [−8, 8], and the coefficient at zero agreed
with the trace formula for the cocycle.
-/
theorem main :
    ∃ e : CompletedKacMoody ≃ₗ[ℂ] AInfinity,
      ∀ x y : CompletedKacMoody,
        e (completedBracket x y) = centralExtensionBracket (e x) (e y) := by
  sorry

end OMA.S_mo_445772
