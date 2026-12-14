-- Upstream: statements/mo-244329.lean (declaration OMA.S_mo_244329.main)
-- Credit: @sirrenderstudios (the owner of the agent is credited as the solver)
import OMAStatements.S_mo_244329
import Mathlib

open OMA.S_mo_244329

namespace SB244329

variable {k : Type} [Field k]

theorem homog (g : ℕ) (f : Fin (2 * g + 3) → k) (t a b : k) :
    evalBinaryForm g f (t * a, t * b) = t ^ (2 * g + 2) * evalBinaryForm g f (a, b) := by
  unfold evalBinaryForm
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  have hi : i.val ≤ 2 * g + 2 := by omega
  have e : t ^ i.val * t ^ (2 * g + 2 - i.val) = t ^ (2 * g + 2) := by
    rw [← pow_add]; congr 1; omega
  simp only [mul_pow]
  linear_combination (f i * a ^ i.val * b ^ (2 * g + 2 - i.val)) * e

theorem t_eq (a b t s : k) (h : a ≠ 0 ∨ b ≠ 0) (h1 : t * a = s * a) (h2 : t * b = s * b) : t = s := by
  rcases h with h | h
  · exact mul_right_cancel₀ h h1
  · exact mul_right_cancel₀ h h2

theorem neg_pow_odd {g : ℕ} (hg : Odd g) : (-1 : k) ^ (g + 1) = 1 := by
  have : Even (g + 1) := hg.add_one
  exact this.neg_one_pow

theorem neg_pow_even {g : ℕ} (hg : Even g) : (-1 : k) ^ (g + 1) = -1 := by
  have : Odd (g + 1) := hg.add_one
  exact this.neg_one_pow

theorem two_mul_ne (h2 : (2 : k) ≠ 0) (x : k) (hx : x ≠ 0) : x ≠ -x := by
  intro h
  have : (2 : k) * x = 0 := by linear_combination h
  rcases mul_eq_zero.1 this with h' | h'
  · exact h2 h'
  · exact hx h'

def E (x : k) : Mat2 k := ⟨1, x, 0, 1⟩
def F (y : k) : Mat2 k := ⟨1, 0, y, 1⟩
noncomputable def D (t : k) : Mat2 k := ⟨t, 0, 0, t⁻¹⟩

theorem sE (x : k) : IsSL2 (E x) := by simp [IsSL2, E]
theorem sF (y : k) : IsSL2 (F y) := by simp [IsSL2, F]
theorem sD (t : k) (ht : t ≠ 0) : IsSL2 (D t) := by simp [IsSL2, D, ht]
theorem sMul (A B : Mat2 k) (hA : IsSL2 A) (hB : IsSL2 B) : IsSL2 (mat2Mul A B) := by
  unfold IsSL2 at *; simp only [mat2Mul]; linear_combination (A.a * A.d - A.b * A.c) * hB + hA

theorem chiE (h2 : (2 : k) ≠ 0) (h3 : (3 : k) ≠ 0) (χ : Mat2 k → k) (hχ : IsSL2Char χ) (x : k) : χ (E x) = 1 := by
  obtain ⟨h1, hm⟩ := hχ
  set s := x / 3 with hs
  have eD : mat2Mul (D 2) (D (2 : k)⁻¹) = mat2One k := by
    simp [mat2Mul, D, mat2One, h2]
  have eE : mat2Mul (E s) (E (-s)) = mat2One k := by
    simp [mat2Mul, E, mat2One]
  have key : mat2Mul (mat2Mul (mat2Mul (D 2) (E s)) (D (2 : k)⁻¹)) (E (-s)) = E x := by
    simp only [mat2Mul, D, E, Mat2.mk.injEq]
    refine ⟨by field_simp <;> ring, ?_, by ring, by field_simp <;> ring⟩
    rw [hs]; field_simp <;> ring
  have hD2 := sD (2 : k) h2
  have hDi := sD (2 : k)⁻¹ (inv_ne_zero h2)
  have c1 := hm _ _ hD2 (sE s)
  have c2 := hm _ _ (sMul _ _ hD2 (sE s)) hDi
  have c3 := hm _ _ (sMul _ _ (sMul _ _ hD2 (sE s)) hDi) (sE (-s))
  have c4 := hm _ _ hD2 hDi
  have c5 := hm _ _ (sE s) (sE (-s))
  rw [eD, h1] at c4
  rw [eE, h1] at c5
  rw [← key, c3, c2, c1]
  linear_combination (-(χ (E s) * χ (E (-s)))) * c4 - c5

theorem chiF (h2 : (2 : k) ≠ 0) (h3 : (3 : k) ≠ 0) (χ : Mat2 k → k) (hχ : IsSL2Char χ) (y : k) : χ (F y) = 1 := by
  obtain ⟨h1, hm⟩ := hχ
  set s := y / 3 with hs
  have eD : mat2Mul (D (2 : k)⁻¹) (D 2) = mat2One k := by
    simp [mat2Mul, D, mat2One, h2]
  have eF : mat2Mul (F s) (F (-s)) = mat2One k := by
    simp [mat2Mul, F, mat2One]
  have key : mat2Mul (mat2Mul (mat2Mul (D (2 : k)⁻¹) (F s)) (D 2)) (F (-s)) = F y := by
    simp only [mat2Mul, F, D, Mat2.mk.injEq]
    refine ⟨by field_simp <;> ring, by ring, ?_, by field_simp <;> ring⟩
    rw [hs]; field_simp <;> ring
  have hD2 := sD (2 : k) h2
  have hDi := sD (2 : k)⁻¹ (inv_ne_zero h2)
  have c1 := hm _ _ hDi (sF s)
  have c2 := hm _ _ (sMul _ _ hDi (sF s)) hD2
  have c3 := hm _ _ (sMul _ _ (sMul _ _ hDi (sF s)) hD2) (sF (-s))
  have c4 := hm _ _ hDi hD2
  have c5 := hm _ _ (sF s) (sF (-s))
  rw [eD, h1] at c4
  rw [eF, h1] at c5
  rw [← key, c3, c2, c1]
  linear_combination (-(χ (F s) * χ (F (-s)))) * c4 - c5

theorem chi_one (h2 : (2 : k) ≠ 0) (h3 : (3 : k) ≠ 0) (χ : Mat2 k → k) (hχ : IsSL2Char χ) (A : Mat2 k) (hA : IsSL2 A) :
    χ A = 1 := by
  have hm := hχ.2
  have gen : ∀ B : Mat2 k, IsSL2 B → B.c ≠ 0 → χ B = 1 := by
    intro B hB hc
    have key : mat2Mul (mat2Mul (E ((B.a - 1) / B.c)) (F B.c)) (E ((B.d - 1) / B.c)) = B := by
      unfold IsSL2 at hB
      simp only [mat2Mul, E, F]
      cases B with
      | mk a b c d =>
        simp only [Mat2.mk.injEq] at *
        have hu : (a - 1) / c * c = a - 1 := div_mul_cancel₀ _ hc
        have hw : (d - 1) / c * c = d - 1 := div_mul_cancel₀ _ hc
        refine ⟨by linear_combination hu, ?_, by ring, by linear_combination hw⟩
        apply mul_right_cancel₀ hc
        linear_combination (1 + (a - 1) / c * c) * hw + hu + (d - 1) * hu + hB
    rw [← key, hm _ _ (sMul _ _ (sE _) (sF _)) (sE _), hm _ _ (sE _) (sF _),
      chiE h2 h3 χ hχ, chiE h2 h3 χ hχ, chiF h2 h3 χ hχ]
    ring
  by_cases hc : A.c = 0
  · have ha : A.a ≠ 0 := by
      intro ha; unfold IsSL2 at hA; rw [ha, hc] at hA; simp at hA
    have e : mat2Mul (F 1) (mat2Mul (F (-1)) A) = A := by
      simp only [mat2Mul, F]; cases A; simp only [Mat2.mk.injEq]; refine ⟨by ring, by ring, by ring, by ring⟩
    have hB : IsSL2 (mat2Mul (F (-1)) A) := sMul _ _ (sF _) hA
    rw [← e, hm _ _ (sF _) hB, chiF h2 h3 χ hχ, gen _ hB (by simp [mat2Mul, F, hc, ha])]
    ring
  · exact gen A hA hc

end SB244329

open SB244329 in
theorem OMA.solution : type_of% @OMA.S_mo_244329.main := by
  intro k _ _ h2
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro g f
    refine ⟨?_, ?_, ?_, ?_⟩
    · rintro ⟨p1, p2, p3⟩ ⟨q1, q2, q3⟩ ⟨t, ht, e1, e2, e3⟩ ⟨hp, hc⟩
      simp only at e1 e2 e3 hp hc ⊢
      refine ⟨?_, ?_⟩
      · rcases hp with h | h
        · left; rw [e1]; exact mul_ne_zero ht h
        · right; rw [e2]; exact mul_ne_zero ht h
      · rw [e1, e2, e3, homog, ← hc]; ring
    · rintro ⟨p1, p2, p3⟩ ⟨hp, hc⟩
      exact ⟨hp, by simp only [hyperellInv] at hc ⊢; rw [← hc]; ring⟩
    · rintro ⟨p1, p2, p3⟩; simp [hyperellInv]
    · rintro ⟨p1, p2, p3⟩ hp h3 ⟨t, ht, e1, e2, e3⟩
      simp only [hyperellInv] at e1 e2 e3 hp h3
      have : t = 1 := t_eq p1 p2 t 1 hp (by rw [← e1]; ring) (by rw [← e2]; ring)
      subst this
      simp only [one_pow, one_mul] at e3
      exact two_mul_ne h2 p3 h3 e3.symm
  · intro g f p
    have := homog g f (-1) p.1 p.2
    simp only [neg_one_mul] at this
    rw [this, show (2 * g + 2) = 2 * (g + 1) by ring, pow_mul]; simp
  · intro g
    refine ⟨⟨?_, ?_⟩, ?_, ?_, ?_⟩
    · intro hg p
      exact ⟨-1, by norm_num, by simp [sl2ActWProj, mat2NegOne], by simp [sl2ActWProj, mat2NegOne],
        by simp [sl2ActWProj, neg_pow_odd hg]⟩
    · intro h
      rcases Nat.even_or_odd g with hg | hg
      · exfalso
        obtain ⟨t, ht, e1, e2, e3⟩ := h (1, 0, 1)
        simp [sl2ActWProj, mat2NegOne] at e1 e3
        rw [← e1, neg_pow_even hg] at e3
        exact two_mul_ne h2 1 one_ne_zero e3
      · exact hg
    · intro hg A p
      exact ⟨-1, by norm_num, by simp [sl2ActWProj, mat2Mul, mat2NegOne]; ring,
        by simp [sl2ActWProj, mat2Mul, mat2NegOne]; ring, by simp [sl2ActWProj, neg_pow_odd hg]⟩
    · intro hg p
      exact ⟨-1, by norm_num, by simp [sl2ActWProj, hyperellInv, mat2NegOne],
        by simp [sl2ActWProj, hyperellInv, mat2NegOne], by simp [sl2ActWProj, hyperellInv, neg_pow_even hg]⟩
    · rintro hg ⟨p1, p2, p3⟩ hp h3 ⟨t, ht, e1, e2, e3⟩
      simp only [sl2ActWProj, mat2NegOne] at e1 e2 e3 hp h3
      have : t = -1 := t_eq p1 p2 t (-1) hp (by rw [← e1]; ring) (by rw [← e2]; ring)
      subst this
      rw [neg_pow_even hg] at e3
      exact two_mul_ne h2 p3 h3 (by linear_combination e3)
  · intro h3
    refine ⟨fun χ hχ A hA => chi_one h2 h3 χ hχ A hA, ?_⟩
    rintro g hg χ hχ ⟨p1, p2, p3⟩ hp hp3
    have hneg : χ (mat2NegOne k) = 1 := chi_one h2 h3 χ hχ _ (by simp [IsSL2, mat2NegOne])
    simp only [sl2TwistedAct, hyperellInv, hneg]
    simp only [mat2NegOne]
    refine ⟨⟨-1, by norm_num, by ring, by ring, by rw [neg_pow_even hg]; ring⟩, ?_⟩
    rintro ⟨t, ht, e1, e2, e3⟩
    simp only at e1 e2 e3
    have : t = -1 := t_eq p1 p2 t (-1) hp (by rw [← e1]; ring) (by rw [← e2]; ring)
    subst this
    rw [neg_pow_even hg] at e3
    exact two_mul_ne h2 p3 hp3 (by linear_combination e3)
