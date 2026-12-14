import OMAStatements.S_mo_316933

/-!
Proof for mo-316933. Both subalgebras are kernels of `ℝ`-linear maps `φ : ℝ[X] → ℂ`:
`φ f = f'(z)` and `φ f = f(z) - f(w)`. Each `φ` is onto `ℂ` (explicit preimages built from the
fact that `α + β ζ` covers `ℂ` for real `α, β` when `ζ` is not real), so the quotient has real
dimension `2`. Maximality (`q1`): for `e` in the subalgebra, `φ (e * g) = e(z) * φ g`,
and the values `e(z)` of elements of the subalgebra cover `ℂ`. So if `g` is in a larger subalgebra
`B` with `φ g ≠ 0`, every `f` is `(f - e * g) + e * g` with `e(z) = φ f / φ g`, hence in `B`.
For `f'(z) = 0` the elements `α + β ((X - Re z)^3 + 3 (Im z)^2 (X - Re z))` have values
`α + 2 β (Im z)^3 i`. For `f(z) = f(w)` the elements `a * q_w + b * q_z`, with `q_z` the real
quadratic vanishing at `z` and `conj z` and `a, b` real linear polynomials, take any common value.
-/

namespace OMA.Helpers

open Polynomial

theorem q0 {z : ℂ} (hz : z.im ≠ 0) (c : ℂ) : ∃ α β : ℝ, (α : ℂ) + β * z = c := by
  refine ⟨c.re - c.im / z.im * z.re, c.im / z.im, ?_⟩
  apply Complex.ext <;> simp <;> field_simp

theorem q1 (A : Subalgebra ℝ ℝ[X]) (φ : ℝ[X] →ₗ[ℝ] ℂ) (hA : ∀ f, f ∈ A ↔ φ f = 0)
    (ε : ℝ[X] → ℂ) (hmul : ∀ e ∈ A, ∀ g, φ (e * g) = ε e * φ g)
    (hsurj : ∀ c : ℂ, ∃ e ∈ A, ε e = c) (hne : ∃ f, φ f ≠ 0) : IsCoatom A := by
  refine ⟨?_, fun B hB => ?_⟩
  · intro htop
    obtain ⟨f, hf⟩ := hne
    exact hf ((hA f).1 (htop ▸ Algebra.mem_top))
  · obtain ⟨g, hgB, hgA⟩ := SetLike.exists_of_lt hB
    have hg : φ g ≠ 0 := fun h => hgA ((hA g).2 h)
    rw [eq_top_iff]
    intro f _
    obtain ⟨e, heA, hec⟩ := hsurj (φ f / φ g)
    have h1 : f - e * g ∈ A := by
      rw [hA, map_sub, hmul e heA, hec, div_mul_cancel₀ _ hg, sub_self]
    have h2 : e * g ∈ B := B.mul_mem (hB.le heA) hgB
    have := B.add_mem (hB.le h1) h2
    simpa using this

theorem q2 (A : Subalgebra ℝ ℝ[X]) (φ : ℝ[X] →ₗ[ℝ] ℂ) (hA : ∀ f, f ∈ A ↔ φ f = 0)
    (hs : Function.Surjective φ) : Module.finrank ℝ (ℝ[X] ⧸ Subalgebra.toSubmodule A) = 2 := by
  have hk : Subalgebra.toSubmodule A = LinearMap.ker φ := by
    ext f; simp [hA]
  rw [hk, (φ.quotKerEquivRange).finrank_eq, LinearMap.range_eq_top.2 hs, finrank_top,
    Complex.finrank_real_complex]

/-- `{f : f'(z) = 0}` as a subalgebra. -/
noncomputable def q3 (z : ℂ) : Subalgebra ℝ ℝ[X] where
  carrier := {f | aeval z (derivative f) = 0}
  mul_mem' := by
    intro a b ha hb
    simp only [Set.mem_ofPred_eq, derivative_mul, map_add, map_mul] at *
    rw [ha, hb]; ring
  add_mem' := by
    intro a b ha hb
    simp only [Set.mem_ofPred_eq, derivative_add, map_add] at *
    rw [ha, hb]; ring
  algebraMap_mem' := by intro r; simp [Polynomial.algebraMap_eq]

noncomputable def q4 (z : ℂ) : ℝ[X] →ₗ[ℝ] ℂ :=
  (aeval z).toLinearMap ∘ₗ (derivative : ℝ[X] →ₗ[ℝ] ℝ[X])

theorem q5 (z : ℂ) (f : ℝ[X]) : q4 z f = aeval z (derivative f) := rfl

theorem q6 (z : ℂ) (f : ℝ[X]) : f ∈ q3 z ↔ q4 z f = 0 := Iff.rfl

theorem q7 {z : ℂ} : z - (z.re : ℂ) = (z.im : ℂ) * Complex.I := by
  apply Complex.ext <;> simp

theorem q8 (z : ℂ) :
    (X - C z.re) ^ 3 + C (3 * z.im ^ 2) * (X - C z.re) ∈ q3 z ∧
      aeval z ((X - C z.re) ^ 3 + C (3 * z.im ^ 2) * (X - C z.re) : ℝ[X]) =
        (2 * z.im ^ 3 : ℝ) * Complex.I := by
  obtain ⟨s, t, rfl⟩ : ∃ s t : ℝ, z = s + t * Complex.I :=
    ⟨z.re, z.im, (Complex.re_add_im z).symm⟩
  constructor
  · show aeval _ (derivative _) = 0
    simp only [derivative_add, derivative_pow, derivative_sub, derivative_X, derivative_C,
      derivative_mul, map_add, map_mul, map_pow, map_sub, aeval_X, aeval_C, map_natCast]
    apply Complex.ext <;> simp [pow_succ] <;> ring
  · simp only [map_add, map_mul, map_pow, map_sub, aeval_X, aeval_C]
    apply Complex.ext <;> simp [pow_succ] <;> ring

theorem q9 (z : ℂ) (hz : z.im ≠ 0) : ∃ A : Subalgebra ℝ ℝ[X],
    (A : Set ℝ[X]) = {f | aeval z (derivative f) = 0} ∧ IsCoatom A ∧
      Module.finrank ℝ (ℝ[X] ⧸ Subalgebra.toSubmodule A) = 2 := by
  refine ⟨q3 z, rfl, ?_, ?_⟩
  · apply q1 (q3 z) (q4 z) (q6 z) (fun f => aeval z f)
    · intro e he g
      have he' : aeval z (derivative e) = 0 := he
      rw [q5, q5, derivative_mul, map_add, map_mul, map_mul, he']; ring
    · intro c
      obtain ⟨wa, wv⟩ := q8 z
      have him : ((2 * z.im ^ 3 : ℝ) * Complex.I : ℂ).im ≠ 0 := by
        rw [Complex.mul_I_im, Complex.ofReal_re]
        exact mul_ne_zero two_ne_zero (pow_ne_zero 3 hz)
      obtain ⟨α, β, hαβ⟩ := q0 him c
      refine ⟨C α + C β * ((X - C z.re) ^ 3 + C (3 * z.im ^ 2) * (X - C z.re)), ?_, ?_⟩
      · refine (q3 z).add_mem ?_ ((q3 z).mul_mem ?_ wa)
        · rw [← Polynomial.algebraMap_eq]; exact (q3 z).algebraMap_mem α
        · rw [← Polynomial.algebraMap_eq]; exact (q3 z).algebraMap_mem β
      · show aeval z (C α + C β * _) = c
        rw [map_add, map_mul, aeval_C, aeval_C, wv, ← hαβ]; simp
    · exact ⟨X, by simp [q5]⟩
  · apply q2 (q3 z) (q4 z) (q6 z)
    intro c
    obtain ⟨α, β, h⟩ := q0 hz c
    refine ⟨C α * X + C (β / 2) * X ^ 2, ?_⟩
    rw [q5, ← h]
    simp only [derivative_add, derivative_mul, derivative_C, derivative_X, derivative_X_pow,
      map_add, map_mul, aeval_C, aeval_X, map_pow, zero_mul, zero_add, mul_one, map_natCast]
    simp
    ring

noncomputable def q10 (z : ℂ) : ℝ[X] := X ^ 2 - C (2 * z.re) * X + C (Complex.normSq z)

theorem q11 (z w : ℂ) : aeval w (q10 z) = (w - z) * (w - (starRingEnd ℂ) z) := by
  obtain ⟨s, t, rfl⟩ : ∃ s t : ℝ, z = s + t * Complex.I :=
    ⟨z.re, z.im, (Complex.re_add_im z).symm⟩
  obtain ⟨u, v, rfl⟩ : ∃ u v : ℝ, w = u + v * Complex.I :=
    ⟨w.re, w.im, (Complex.re_add_im w).symm⟩
  simp only [q10, map_add, map_sub, map_mul, map_pow, aeval_X, aeval_C]
  apply Complex.ext <;> simp [pow_succ, Complex.normSq_apply] <;> ring

noncomputable def q12 (z w : ℂ) : Subalgebra ℝ ℝ[X] where
  carrier := {f | aeval z f = aeval w f}
  mul_mem' := by
    intro a b ha hb
    simp only [Set.mem_ofPred_eq, map_mul] at *
    rw [ha, hb]
  add_mem' := by
    intro a b ha hb
    simp only [Set.mem_ofPred_eq, map_add] at *
    rw [ha, hb]
  algebraMap_mem' := by intro r; simp [Polynomial.algebraMap_eq]

noncomputable def q13 (z w : ℂ) : ℝ[X] →ₗ[ℝ] ℂ :=
  (aeval z).toLinearMap - (aeval w).toLinearMap

theorem q14 (z w : ℂ) (f : ℝ[X]) : q13 z w f = aeval z f - aeval w f := rfl

theorem q15 (z w : ℂ) (f : ℝ[X]) : f ∈ q12 z w ↔ q13 z w f = 0 := by
  rw [q14, sub_eq_zero]; rfl

theorem q16 (z w : ℂ) (hz : z.im ≠ 0) (hw : w.im ≠ 0) (hwz : w ≠ z)
    (hwc : w ≠ (starRingEnd ℂ) z) : ∃ A : Subalgebra ℝ ℝ[X],
    (A : Set ℝ[X]) = {f | aeval z f = aeval w f} ∧ IsCoatom A ∧
      Module.finrank ℝ (ℝ[X] ⧸ Subalgebra.toSubmodule A) = 2 := by
  have hzz : aeval z (q10 z) = 0 := by rw [q11]; simp
  have hww : aeval w (q10 w) = 0 := by rw [q11]; simp
  have hzw : aeval w (q10 z) ≠ 0 := by
    rw [q11]; exact mul_ne_zero (sub_ne_zero.2 hwz) (sub_ne_zero.2 hwc)
  have hwz' : aeval z (q10 w) ≠ 0 := by
    rw [q11]
    refine mul_ne_zero (sub_ne_zero.2 (Ne.symm hwz)) (sub_ne_zero.2 ?_)
    intro h; apply hwc; rw [h]; simp
  refine ⟨q12 z w, rfl, ?_, ?_⟩
  · apply q1 (q12 z w) (q13 z w) (q15 z w) (fun f => aeval z f)
    · intro e he g
      have he' : aeval z e = aeval w e := he
      rw [q14, q14, map_mul, map_mul, he']; ring
    · intro c
      obtain ⟨α1, β1, h1⟩ := q0 hz (c / aeval z (q10 w))
      obtain ⟨α2, β2, h2⟩ := q0 hw (c / aeval w (q10 z))
      have ez : aeval z ((C α1 + C β1 * X) * q10 w + (C α2 + C β2 * X) * q10 z) = c := by
        rw [map_add, map_mul, map_mul, hzz, mul_zero, add_zero]
        simp only [map_add, map_mul, aeval_C, aeval_X]
        rw [show (algebraMap ℝ ℂ α1 + algebraMap ℝ ℂ β1 * z) = c / aeval z (q10 w) by
          rw [← h1]; simp]
        exact div_mul_cancel₀ c hwz'
      have ew : aeval w ((C α1 + C β1 * X) * q10 w + (C α2 + C β2 * X) * q10 z) = c := by
        rw [map_add, map_mul, map_mul, hww, mul_zero, zero_add]
        simp only [map_add, map_mul, aeval_C, aeval_X]
        rw [show (algebraMap ℝ ℂ α2 + algebraMap ℝ ℂ β2 * w) = c / aeval w (q10 z) by
          rw [← h2]; simp]
        exact div_mul_cancel₀ c hzw
      exact ⟨_, show _ = _ from ez.trans ew.symm, ez⟩
    · exact ⟨q10 z, by rw [q14, hzz, zero_sub, neg_ne_zero]; exact hzw⟩
  · apply q2 (q12 z w) (q13 z w) (q15 z w)
    intro c
    obtain ⟨α, β, h⟩ := q0 hw (-c / aeval w (q10 z))
    refine ⟨(C α + C β * X) * q10 z, ?_⟩
    rw [q14, map_mul, map_mul, hzz, mul_zero, zero_sub]
    simp only [map_add, map_mul, aeval_C, aeval_X]
    rw [show (algebraMap ℝ ℂ α + algebraMap ℝ ℂ β * w) = -c / aeval w (q10 z) by
      rw [← h]; simp]
    rw [div_mul_cancel₀ _ hzw, neg_neg]

end OMA.Helpers

theorem OMA.solution : type_of% @OMA.S_mo_316933.main :=
  ⟨fun z hz => OMA.Helpers.q9 z hz,
   fun z w hz hw hwz hwc => OMA.Helpers.q16 z w hz hw hwz hwc⟩
