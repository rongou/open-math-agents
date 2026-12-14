import OMAStatements.S_arxiv_1803_09804

open OMA.S_arxiv_1803_09804

namespace OMA.P_arxiv_1803_09804

noncomputable def eps (n : ℕ) : FreeAlgebra K (Fin n) →ₐ[K] K :=
  FreeAlgebra.lift K fun _ => (0 : K)

lemma eps_twist {n : ℕ} (meet : Fin n → Fin n → Bool) (t : Letter n) :
    (eps n).comp (twist meet t) = eps n := by
  apply FreeAlgebra.hom_ext
  funext j
  rcases t with ⟨i, b⟩
  cases b <;> by_cases h : meet i j <;> simp [twist, eps, h, bracket]

lemma eps_act {n : ℕ} (meet : Fin n → Fin n → Bool) (w : List (Letter n))
    (x : FreeAlgebra K (Fin n)) : eps n (act meet w x) = eps n x := by
  induction w with
  | nil => rfl
  | cons t w ih =>
    show eps n (twist meet t (act meet w x)) = eps n x
    rw [← AlgHom.comp_apply, eps_twist, ih]

noncomputable def phi {n : ℕ} (meet : Fin n → Fin n → Bool) (words : List (List (Letter n))) :
    Presented meet words →ₐ[K] K :=
  RingCon.liftₐ _ (eps n) (by
    rw [RingCon.ringConGen_le]
    intro x y h
    rw [RingCon.ker_apply]
    cases h with
    | relator w hw i => exact eps_act meet w _
    | inverse j i => exact eps_act meet _ _
    | disjoint i j hij => simp [eps])

lemma map_bracket {S : Type} [Ring S] [Algebra K S] (f : S →ₐ[K] K) (x y : S) :
    f (bracket x y) = bracket (f x) (f y) := by
  simp [bracket, map_sub, map_smul, map_mul]

lemma A_ne : (A : K) ≠ 0 := RatFunc.X_ne_zero

lemma sub_ne : (A - A⁻¹ : K) ≠ 0 := by
  intro h
  have h1 : (A : K) ^ 2 = 1 := by
    have : A = A⁻¹ := sub_eq_zero.mp h
    rw [sq]
    nth_rewrite 2 [this]
    exact mul_inv_cancel₀ A_ne
  have h2 : algebraMap (Polynomial ℚ) K (Polynomial.X ^ 2) = algebraMap (Polynomial ℚ) K 1 := by
    simp only [map_pow, RatFunc.algebraMap_X, map_one]
    exact h1
  have h3 := congrArg (Polynomial.eval 2) (RatFunc.algebraMap_injective ℚ h2)
  norm_num at h3

lemma add_ne : (A + A⁻¹ : K) ≠ 0 := by
  intro h
  have h1 : (A : K) ^ 2 = -1 := by
    have : A = -A⁻¹ := eq_neg_of_add_eq_zero_left h
    rw [sq]
    nth_rewrite 2 [this]
    rw [mul_neg, mul_inv_cancel₀ A_ne]
  have h2 : algebraMap (Polynomial ℚ) K (Polynomial.X ^ 2) = algebraMap (Polynomial ℚ) K (-1) := by
    simp only [map_pow, RatFunc.algebraMap_X, map_neg, map_one]
    exact h1
  have h3 := congrArg (Polynomial.eval 0) (RatFunc.algebraMap_injective ℚ h2)
  norm_num at h3

lemma curve (x y : K)
    (h1 : bracket (bracket y x) y = (A ^ 2 - (A⁻¹) ^ 2) ^ 2 • x)
    (h2 : bracket (bracket x y) x = (A ^ 2 - (A⁻¹) ^ 2) ^ 2 • y) :
    ∃ q : ℚ, x = RatFunc.C q * (A + A⁻¹) := by
  simp only [bracket, smul_eq_mul] at h1 h2
  have hs := sub_ne
  have hc := add_ne
  have e1 : (A - A⁻¹) ^ 2 * (x * (y ^ 2 - (A + A⁻¹) ^ 2)) = 0 := by linear_combination h1
  have e2 : (A - A⁻¹) ^ 2 * (y * (x ^ 2 - (A + A⁻¹) ^ 2)) = 0 := by linear_combination h2
  rcases mul_eq_zero.mp e1 with e | e
  · exact absurd (pow_eq_zero_iff (n := 2) (by norm_num) |>.mp e) hs
  rcases mul_eq_zero.mp e with hx | hy
  · exact ⟨0, by simp [hx]⟩
  have hy0 : y ≠ 0 := by
    intro h0
    rw [h0] at hy
    have : (A + A⁻¹) ^ 2 = 0 := by linear_combination -hy
    exact hc (pow_eq_zero_iff (n := 2) (by norm_num) |>.mp this)
  rcases mul_eq_zero.mp e2 with e | e
  · exact absurd (pow_eq_zero_iff (n := 2) (by norm_num) |>.mp e) hs
  rcases mul_eq_zero.mp e with h | h
  · exact absurd h hy0
  have : (x - (A + A⁻¹)) * (x + (A + A⁻¹)) = 0 := by linear_combination h
  rcases mul_eq_zero.mp this with h | h
  · exact ⟨1, by simp; linear_combination h⟩
  · exact ⟨-1, by simp; linear_combination h⟩

lemma final (a b g : ℚ)
    (h : (A + A⁻¹) ^ 2 * (RatFunc.C a + RatFunc.C b * A ^ 2 + RatFunc.C g * (A⁻¹) ^ 2) =
      -2 * (A ^ 2 + (A⁻¹) ^ 2)) : False := by
  have hA := A_ne
  have h2 : ((A : K) ^ 4 + 2 * A ^ 2 + 1) * (RatFunc.C a * A ^ 2 + RatFunc.C b * A ^ 4 + RatFunc.C g)
      + 2 * A ^ 6 + 2 * A ^ 2 = 0 := by
    field_simp at h
    linear_combination h
  have h3 : algebraMap (Polynomial ℚ) K ((Polynomial.X ^ 4 + 2 * Polynomial.X ^ 2 + 1) *
      (Polynomial.C a * Polynomial.X ^ 2 + Polynomial.C b * Polynomial.X ^ 4 + Polynomial.C g)
      + 2 * Polynomial.X ^ 6 + 2 * Polynomial.X ^ 2) = algebraMap (Polynomial ℚ) K 0 := by
    simp only [map_add, map_mul, map_pow, map_ofNat, RatFunc.algebraMap_X, RatFunc.algebraMap_C,
      map_one, map_zero]
    exact h2
  have h4 := congrArg (Polynomial.aeval Complex.I) (RatFunc.algebraMap_injective ℚ h3)
  simp only [map_add, map_mul, map_pow, map_ofNat, Polynomial.aeval_X, Polynomial.aeval_C,
    map_one, map_zero] at h4
  have i4 : Complex.I ^ 4 = 1 := Complex.I_pow_four
  have i6 : Complex.I ^ 6 = -1 := by
    rw [show (6 : ℕ) = 4 + 2 from rfl, pow_add, i4, Complex.I_sq]; ring
  rw [i4, i6, Complex.I_sq] at h4
  norm_num at h4

end OMA.P_arxiv_1803_09804

open OMA.P_arxiv_1803_09804 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_arxiv_1803_09804.main) := by
  rintro ⟨⟨n, meet, words, S, ring, alg, laws, iso⟩⟩
  let _ := ring
  let _ := alg
  let ψ : S →ₐ[K] K := (phi meet words).comp iso.symm.toAlgHom
  have hq : ∀ j i, ∃ q : ℚ, ψ (laws.nonsep j i) = RatFunc.C q * (A + A⁻¹) := by
    intro j i
    obtain ⟨l1, l2⟩ := laws.intersects j i
    apply curve _ (ψ (laws.partner j i))
    · have := congrArg ψ l1
      rw [map_bracket, map_bracket, map_smul] at this
      exact this
    · have := congrArg ψ l2
      rw [map_bracket, map_bracket, map_smul] at this
      exact this
  choose q hq using hq
  have hH : ∀ j : Fin 3, ψ (laws.nonsep j 0) * ψ (laws.nonsep j 1) =
      A ^ 2 * (ψ (laws.nonsep j 2) * ψ (laws.nonsep j 3)) +
      (A⁻¹) ^ 2 * (ψ (laws.nonsep j 4) * ψ (laws.nonsep j 5)) +
      ψ (laws.boundary j.succ) + ψ (laws.boundary j.castSucc) := by
    intro j
    have := congrArg ψ (laws.handle j)
    simp only [map_add, map_mul, map_smul, smul_eq_mul] at this
    exact this
  have H0 : ψ (laws.nonsep 0 0) * ψ (laws.nonsep 0 1) =
      A ^ 2 * (ψ (laws.nonsep 0 2) * ψ (laws.nonsep 0 3)) +
      (A⁻¹) ^ 2 * (ψ (laws.nonsep 0 4) * ψ (laws.nonsep 0 5)) +
      ψ (laws.boundary 1) + ψ (laws.boundary 0) := hH 0
  have H1 : ψ (laws.nonsep 1 0) * ψ (laws.nonsep 1 1) =
      A ^ 2 * (ψ (laws.nonsep 1 2) * ψ (laws.nonsep 1 3)) +
      (A⁻¹) ^ 2 * (ψ (laws.nonsep 1 4) * ψ (laws.nonsep 1 5)) +
      ψ (laws.boundary 2) + ψ (laws.boundary 1) := hH 1
  have H2 : ψ (laws.nonsep 2 0) * ψ (laws.nonsep 2 1) =
      A ^ 2 * (ψ (laws.nonsep 2 2) * ψ (laws.nonsep 2 3)) +
      (A⁻¹) ^ 2 * (ψ (laws.nonsep 2 4) * ψ (laws.nonsep 2 5)) +
      ψ (laws.boundary 3) + ψ (laws.boundary 2) := hH 2
  have hb0 : ψ (laws.boundary 0) = -(A ^ 2 + (A⁻¹) ^ 2) := by
    rw [laws.left, AlgHom.commutes]; rfl
  have hb3 : ψ (laws.boundary 3) = -(A ^ 2 + (A⁻¹) ^ 2) := by
    rw [laws.right, AlgHom.commutes]; rfl
  rw [hq, hq, hq, hq, hq, hq] at H0 H1 H2
  apply final (q 0 0 * q 0 1 - q 1 0 * q 1 1 + q 2 0 * q 2 1)
    (-(q 0 2 * q 0 3) + q 1 2 * q 1 3 - q 2 2 * q 2 3)
    (-(q 0 4 * q 0 5) + q 1 4 * q 1 5 - q 2 4 * q 2 5)
  simp only [map_mul, map_sub, map_add, map_neg]
  linear_combination H0 - H1 + H2 + hb0 + hb3
