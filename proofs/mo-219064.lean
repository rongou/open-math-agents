import OMAStatements.S_mo_219064

open OMA.S_mo_219064
open MvPolynomial
open scoped BigOperators

namespace OMA.P_mo_219064

lemma scale_eval {k : Type} [Field k] {m d : ℕ}
    (f : MvPolynomial (Fin m) k) (hf : f.IsHomogeneous d)
    (z : k) (v : Fin m → MvPolynomial (Fin m) k) :
    aeval (fun i => C z * v i) f = z ^ d • aeval v f := by
  classical
  calc
    _ = aeval (fun i => C z * v i)
        (∑ a ∈ f.support, monomial a (coeff a f)) :=
      congrArg _ f.as_sum
    _ = z ^ d • aeval v (∑ a ∈ f.support, monomial a (coeff a f)) := by
      rw [map_sum, map_sum, Finset.smul_sum]
      apply Finset.sum_congr rfl
      intro a ha
      have hd := hf.degree_eq_sum_deg_support ha
      simp only [aeval_monomial, algebraMap_eq, Finsupp.prod, mul_pow,
        Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, ← hd,
        smul_eq_C_mul, map_pow]
      ring
    _ = _ := by rw [← f.as_sum]

lemma scale_act {k : Type} [Field k] {m d : ℕ}
    (f : MvPolynomial (Fin m) k) (hf : f.IsHomogeneous d)
    (z : k) (A : Matrix (Fin m) (Fin m) k) :
    act (z • A) f = z ^ d • act A f := by
  unfold act
  have h : (fun i => ∑ j, C ((z • A) i j) * X j) =
      (fun i => C z * (∑ j, C (A i j) * X j)) := by
    funext i
    simp only [Matrix.smul_apply, smul_eq_mul, map_mul, mul_assoc, Finset.mul_sum]
  rw [h]
  exact scale_eval f hf z _

lemma act_one {k : Type} [Field k] {m : ℕ}
    (f : MvPolynomial (Fin m) k) :
    act (1 : Matrix (Fin m) (Fin m) k) f = f := by
  classical
  have h : (fun i : Fin m => ∑ j, C ((1 : Matrix (Fin m) (Fin m) k) i j) * X j) =
      (X : Fin m → MvPolynomial (Fin m) k) := by
    funext i
    simp [Matrix.one_apply, apply_ite, ite_mul]
  unfold act
  rw [h, aeval_X_left_apply]

end OMA.P_mo_219064

open OMA.P_mo_219064

theorem OMA.solution : type_of% @OMA.S_mo_219064.main := by
  intro k _ _ _ n d
  constructor
  · intro f g hf hg
    constructor
    · rintro ⟨A, hA, c, hc, hfg⟩
      obtain ⟨z, hz⟩ := IsAlgClosed.exists_pow_nat_eq A.det⁻¹ (Nat.succ_pos n)
      have hAz : A.det ≠ 0 := hA.ne_zero
      have hzne : z ≠ 0 := by
        intro h
        simp [h, hAz] at hz
        exact hAz hz.symm
      refine ⟨z • A, ?_, z ^ d * c, mul_ne_zero (pow_ne_zero _ hzne) hc, ?_⟩
      · rw [Matrix.det_smul, Fintype.card_fin, hz, inv_mul_cancel₀ hAz]
      · rw [scale_act f hf, hfg, smul_smul]
    · rintro ⟨A, hA, c, hc, hfg⟩
      exact ⟨A, hA ▸ isUnit_one, c, hc, hfg⟩
  · constructor
    · rintro ⟨l, rfl⟩ A hA ⟨z, rfl⟩ f hf
      have hz : z ^ (n + 1) = 1 := by
        simpa [Matrix.det_smul] using hA
      rw [scale_act f hf, act_one, pow_mul, hz, one_pow, one_smul]
    · intro h
      haveI : NeZero (n + 1) := ⟨Nat.succ_ne_zero n⟩
      obtain ⟨z, hz⟩ := HasEnoughRootsOfUnity.exists_primitiveRoot k (n + 1)
      have hdet : (z • (1 : Matrix (Fin (n + 1)) (Fin (n + 1)) k)).det = 1 := by
        simpa [Matrix.det_smul] using hz.pow_eq_one
      let f : MvPolynomial (Fin (n + 1)) k := X 0 ^ d
      have hf : f.IsHomogeneous d := isHomogeneous_X_pow _ _
      have he := h _ hdet ⟨z, rfl⟩ f hf
      rw [scale_act f hf, act_one] at he
      apply (hz.pow_eq_one_iff_dvd d).mp
      have he' := congrArg (eval (fun _ : Fin (n + 1) => (1 : k))) he
      simpa [f, smul_eq_C_mul] using he'
