import OMAStatements.S_mo_198088

open OMA.S_mo_198088

namespace OMA.P_mo_198088

theorem invert_spec {A : Type*} [CommRing A] [Algebra ℚ A] (g : ℕ → A) (i : ℕ) :
    (∑ j ∈ (Finset.range (i+1)).filter (fun j => (j+1) ∣ (i+1)),
      (↑(j+1) : A) * invert g j ^ ((i+1)/(j+1))) = g i := by
  rw [Finset.range_add_one, Finset.filter_insert, if_pos dvd_rfl,
    Finset.sum_insert (by simp), Nat.div_self (Nat.succ_pos i), pow_one]
  rw [invert.eq_1 g i, ← mul_assoc]
  have h1 : (↑(i+1) : A) * algebraMap ℚ A ((↑(i+1) : ℚ)⁻¹) = 1 := by
    rw [← map_natCast (algebraMap ℚ A), ← map_mul, mul_inv_cancel₀ (by positivity), map_one]
  rw [h1, one_mul, Finset.sum_filter,
    Finset.sum_attach (Finset.range i) (fun j => if (j+1) ∣ (i+1) then
        (↑(j+1) : A) * invert g j ^ ((i+1)/(j+1)) else 0)]
  exact sub_add_cancel _ _

theorem invert_map {A B : Type*} [CommRing A] [Algebra ℚ A] [CommRing B] [Algebra ℚ B]
    (φ : A →ₐ[ℚ] B) (g : ℕ → A) (i : ℕ) :
    φ (invert g i) = invert (fun i => φ (g i)) i := by
  induction i using Nat.strong_induction_on with
  | _ i ih =>
  rw [invert.eq_1 g i, invert.eq_1 (fun i => φ (g i)) i, map_mul, AlgHom.commutes, map_sub,
    map_sum]
  congr 2
  refine Finset.sum_congr rfl fun j _ => ?_
  split_ifs
  · simp [ih j.1 (Finset.mem_range.mp j.2)]
  · simp

theorem image_eq (m i : ℕ) :
    image m i = MvPolynomial.aeval (fun k : Fin m => MvPolynomial.X k ^ (k.val+1)) (w m i) := by
  unfold image w
  rw [invert_map]
  congr 1
  funext j
  simp [← pow_mul]

theorem keyA (m k : ℕ) :
    MvPolynomial.aeval (fun k : Fin m => w m k.val) (image m k) =
      MvPolynomial.aeval (fun k : Fin m => w m k.val ^ (k.val+1)) (w m k) := by
  rw [image_eq, MvPolynomial.comp_aeval_apply]
  simp

end OMA.P_mo_198088

open OMA.P_mo_198088 in
theorem OMA.solution : type_of% @OMA.S_mo_198088.main := by
  refine ⟨fun m i => invert_spec _ i, fun m n r => ?_⟩
  induction r with
  | zero =>
    rw [zero_add, Function.iterate_one]
    simp only [formula, map_pow, keyA]
  | succ r ih =>
    rw [formula, Function.iterate_succ_apply', ← ih, MvPolynomial.comp_aeval_apply,
      MvPolynomial.comp_aeval_apply]
    exact congrArg (fun f => MvPolynomial.aeval f (formula m n r)) (funext fun k => keyA m k.val)
