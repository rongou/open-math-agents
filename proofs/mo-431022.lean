import OMAStatements.S_mo_431022

namespace OMA.PeriodicMatrix

open Matrix
open scoped ComplexOrder

private theorem gram_idempotent {n m : ℕ} (a : Matrix (Fin n) (Fin n) ℂ)
    (hm : 1 ≤ m) (h : (a * a.conjTranspose) ^ (2 * m) = (a * a.conjTranspose) ^ m) :
    (a * a.conjTranspose) * (a * a.conjTranspose) = a * a.conjTranspose := by
  let p := a * a.conjTranspose
  change p ^ (2 * m) = p ^ m at h
  change p * p = p
  have hp : p.PosSemidef := Matrix.posSemidef_self_mul_conjTranspose a
  let e := Unitary.conjStarAlgAut ℂ _ (star hp.1.eigenvectorUnitary)
  have he : e p = diagonal (fun i => (hp.1.eigenvalues i : ℂ)) := by
    simpa only [RCLike.ofReal_eq_complex_ofReal, Function.comp_def] using
      hp.1.conjStarAlgAut_star_eigenvectorUnitary
  have hd := congrArg e h
  simp only [map_pow, he, Matrix.diagonal_pow] at hd
  apply (show Function.Injective e from e.injective)
  rw [map_mul, he, Matrix.diagonal_mul_diagonal]
  congr 1
  funext i
  have hi := congrArg (fun M : Matrix (Fin n) (Fin n) ℂ => M i i) hd
  simp only [Matrix.diagonal_apply_eq, Pi.pow_apply, ← Complex.ofReal_pow] at hi
  have hr := Complex.ofReal_injective hi
  rcases eq_or_ne (hp.1.eigenvalues i) 0 with hz | hz
  · simp [hz]
  · have hone := (mul_eq_right₀ (pow_ne_zero m hz)).mp (by
      rw [← pow_add, ← two_mul]
      exact hr)
    have hval := (pow_eq_one_iff_of_nonneg (hp.eigenvalues_nonneg i) (by omega)).mp hone
    simp [hval]

private theorem regular_of_gram {n : ℕ} (a : Matrix (Fin n) (Fin n) ℂ)
    (h : (a * a.conjTranspose) * (a * a.conjTranspose) = a * a.conjTranspose) :
    a * a.conjTranspose * a = a := by
  have hz : (a * a.conjTranspose - 1) * (a * a.conjTranspose) = 0 := by
    rw [sub_mul, one_mul, h, sub_self]
  have hz' := (Matrix.mul_self_mul_conjTranspose_eq_zero a _).mp hz
  rwa [sub_mul, one_mul, sub_eq_zero] at hz'

private theorem commute_projections {n : ℕ} (p q : Matrix (Fin n) (Fin n) ℂ)
    (hp : p.conjTranspose = p) (hq : q.conjTranspose = q)
    (hp₂ : p * p = p) (hq₂ : q * q = q) (h : (q * p) * (q * p) = q * p) :
    p * q = q * p := by
  let a := (1 - p) * q
  have h₁ : (1 - p) * (1 - p) = 1 - p := by
    rw [mul_sub, mul_one, sub_mul, one_mul, hp₂, sub_self, sub_zero]
  have h₂ : a.conjTranspose * a = q * (1 - p) * q := by
    calc
      _ = q * ((1 - p) * (1 - p)) * q := by
        simp only [a, Matrix.conjTranspose_mul, Matrix.conjTranspose_sub,
          Matrix.conjTranspose_one, hp, hq, mul_assoc]
      _ = _ := by rw [h₁]
  have hz : a.conjTranspose * a * p = 0 := by
    rw [h₂, mul_sub, mul_one, sub_mul, sub_mul, hq₂, mul_assoc (q * p) q p, h, sub_self]
  have hqp : q * p = p * (q * p) := by
    have hz' := (Matrix.conjTranspose_mul_self_mul_eq_zero a p).mp hz
    change (1 - p) * q * p = 0 at hz'
    rwa [sub_mul, one_mul, sub_mul, mul_assoc p, sub_eq_zero] at hz'
  have hpq := congrArg Matrix.conjTranspose hqp
  simp only [Matrix.conjTranspose_mul, hp, hq] at hpq
  exact hpq.trans ((mul_assoc p q p).trans hqp.symm)

end OMA.PeriodicMatrix

open OMA.PeriodicMatrix in
theorem OMA.solution : type_of% @OMA.S_mo_431022.main := by
  intro n S hmul hstar hperiod x hx y hy
  have gram {a : Matrix (Fin n) (Fin n) ℂ} (ha : a ∈ S) :
      (a * a.conjTranspose) * (a * a.conjTranspose) = a * a.conjTranspose := by
    obtain ⟨m, hm, h⟩ := hperiod _ (hmul a ha _ (hstar a ha))
    exact gram_idempotent a hm h
  refine ⟨regular_of_gram x (gram hx), ?_⟩
  let p := x * x.conjTranspose
  let q := y * y.conjTranspose
  have hp : p.conjTranspose = p := by simp [p, Matrix.conjTranspose_mul]
  have hq : q.conjTranspose = q := by simp [q, Matrix.conjTranspose_mul]
  have hp₂ : p * p = p := gram hx
  have hq₂ : q * q = q := gram hy
  have hpS : p ∈ S := hmul x hx _ (hstar x hx)
  have hqS : q ∈ S := hmul y hy _ (hstar y hy)
  have hqp := regular_of_gram (q * p) (gram (hmul q hqS p hpS))
  apply commute_projections p q hp hq hp₂ hq₂
  calc
    (q * p) * (q * p) = (q * (p * p)) * ((q * q) * p) := by rw [hp₂, hq₂]
    _ = (q * p) * (q * p).conjTranspose * (q * p) := by
      simp only [Matrix.conjTranspose_mul, hp, hq, mul_assoc]
    _ = q * p := hqp
