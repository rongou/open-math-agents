import OMAStatements.S_mo_156742
import Mathlib



namespace OMA.Aux189F

open Polynomial

noncomputable abbrev gens : Finset (ZMod 3)[X] := {X ^ 3, X ^ 4}

noncomputable abbrev Asub : Subalgebra (ZMod 3) (ZMod 3)[X] :=
  Algebra.adjoin (ZMod 3) (↑gens : Set (ZMod 3)[X])

def Good (g : (ZMod 3)[X]) : Prop := g.coeff 1 = 0 ∧ g.coeff 2 = 0 ∧ g.coeff 5 = 0

lemma good_mul {g h : (ZMod 3)[X]} (hg : Good g) (hh : Good h) : Good (g * h) := by
  obtain ⟨g1, g2, g5⟩ := hg
  obtain ⟨h1, h2, h5⟩ := hh
  refine ⟨?_, ?_, ?_⟩
  · rw [coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
    simp [Finset.sum_range_succ, g1, h1]
  · rw [coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
    simp [Finset.sum_range_succ, g1, h1, g2, h2]
  · rw [coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
    simp [Finset.sum_range_succ, g1, h1, g2, h2, g5, h5]

lemma good_of_mem {g : (ZMod 3)[X]} (hg : g ∈ Asub) : Good g := by
  induction hg using Algebra.adjoin_induction with
  | mem x hx =>
    simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
      Set.mem_singleton_iff] at hx
    rcases hx with rfl | rfl <;> refine ⟨?_, ?_, ?_⟩ <;> simp [coeff_X_pow]
  | algebraMap r =>
    refine ⟨?_, ?_, ?_⟩ <;> simp
  | add x y _ _ hx hy =>
    exact ⟨by simp [hx.1, hy.1], by simp [hx.2.1, hy.2.1], by simp [hx.2.2, hy.2.2]⟩
  | mul x y _ _ hx hy => exact good_mul hx hy

lemma three_smul_zero {M : Type*} [AddCommGroup M] [Module (ZMod 3) M] (m : M) :
    (3 : ℕ) • m = 0 := by
  rw [← Nat.cast_smul_eq_nsmul (ZMod 3)]
  have : ((3 : ℕ) : ZMod 3) = 0 := by decide
  rw [this, zero_smul]

theorem result : type_of% @OMA.S_mo_156742.main := by
  refine ⟨3, Nat.prime_three, Asub, inferInstance, inferInstance, inferInstance,
    (Subalgebra.fg_iff_finiteType _).1 (Subalgebra.fg_adjoin_finset _), ?_⟩
  let x : Asub := ⟨X ^ 3, Algebra.subset_adjoin (by simp)⟩
  let y : Asub := ⟨X ^ 4, Algebra.subset_adjoin (by simp)⟩
  have hxy : x ^ 5 = x * y ^ 3 := by
    apply Subtype.ext; simp only [SubmonoidClass.coe_pow, MulMemClass.coe_mul, x, y]; ring
  have hy : y ^ 3 = x ^ 4 := by
    apply Subtype.ext; simp only [SubmonoidClass.coe_pow, x, y]; try ring
  refine ⟨x ^ 5, ?_, ?_⟩
  · set D := KaehlerDifferential.D (ZMod 3) Asub
    have e1 : D (x ^ 5) = (5 : ℕ) • (x ^ 4 • D x) := by
      rw [Derivation.leibniz_pow]
    have e2 : D (x * y ^ 3) = x ^ 4 • D x := by
      rw [Derivation.leibniz, Derivation.leibniz_pow, smul_comm x (3 : ℕ), three_smul_zero,
        zero_add, hy]
    set v := x ^ 4 • D x
    have h5 : (5 : ℕ) • v = v := by rw [← e1, ← e2, hxy]
    have h3 : (3 : ℕ) • v = 0 := three_smul_zero v
    have hv : v = 0 := by
      have e : (5 : ℕ) • v = (3 : ℕ) • v + (v + v) := by
        rw [← two_smul ℕ v, ← add_smul]; rfl
      rw [h5, h3, zero_add] at e
      have : v + v = v + 0 := by rw [add_zero]; exact e.symm
      exact add_left_cancel this
    rw [e1, hv, smul_zero]
  · intro g hg
    have hc := congrArg (fun q : Asub => (q : (ZMod 3)[X]).coeff 15) hg
    simp only [SubmonoidClass.coe_pow, x] at hc
    rw [← ZMod.expand_card, show (15 : ℕ) = 5 * 3 by rfl, coeff_expand_mul (by norm_num),
      (good_of_mem g.2).2.2] at hc
    rw [← pow_mul, coeff_X_pow] at hc
    norm_num at hc

end OMA.Aux189F

theorem OMA.solution : type_of% @OMA.S_mo_156742.main := OMA.Aux189F.result
