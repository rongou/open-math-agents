import OMAStatements.S_mo_104179
import Mathlib

private lemma decomp {K : Type*} [Field K] {n : ℕ} (A : Matrix (Fin n) (Fin n) K)
    (h : A.rank = 1) : ∃ u r : Fin n → K, A ≠ 0 ∧ ∀ i j, A i j = r j * u i := by
  rw [Matrix.rank, finrank_eq_one_iff'] at h
  obtain ⟨⟨u, hu⟩, hu0, hall⟩ := h
  have hcol : ∀ j, ∃ c : K, c • u = A.mulVec (Pi.single j 1) := by
    intro j
    obtain ⟨c, hc⟩ := hall ⟨A.mulVec (Pi.single j 1), ⟨Pi.single j 1, rfl⟩⟩
    exact ⟨c, congrArg Subtype.val hc⟩
  choose r hr using hcol
  refine ⟨u, r, ?_, fun i j => ?_⟩
  · rintro rfl
    obtain ⟨x, hx⟩ := hu
    apply hu0
    ext1
    simp [← hx]
  · have := congrFun (hr j) i
    simp [Matrix.mulVec, dotProduct, Pi.single_apply] at this
    rw [← this]

theorem OMA.solution : type_of% @OMA.S_mo_104179.main := by
  intro K _ n A h
  obtain ⟨u, r, hA0, hA⟩ := decomp A h
  have hsq : A * A = A.trace • A := by
    ext i j
    simp only [Matrix.mul_apply, hA, Matrix.smul_apply, Matrix.trace, Matrix.diag, smul_eq_mul,
      Finset.sum_mul]
    refine Finset.sum_congr rfl fun k _ => by ring
  constructor
  · intro hi
    rw [hsq] at hi
    have : (A.trace - 1) • A = 0 := by rw [sub_smul, hi, one_smul, sub_self]
    rcases smul_eq_zero.1 this with h1 | h1
    · exact sub_eq_zero.1 h1
    · exact absurd h1 hA0
  · intro ht
    rw [hsq, ht, one_smul]
