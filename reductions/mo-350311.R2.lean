import OMAStatements.S_mo_350311

-- Reduction mo-350311.R2 of Status of the Salmon Conjecture
-- Credit: @Sebaci
-- Reduces the 64-variable projective ideal-theoretic Salmon Conjecture to:
--   H1: ideal equality on the 54-variable unipotently centered cumulant slice
--       (setting x_{0,0,0} -> 1 and the 9 axis coordinates x_{a,0,0}, x_{0,b,0}, x_{0,0,c} -> 0),
--   H2: cone-vertex saturation (no embedded prime supported solely at the origin).

namespace OMA.R_mo_350311_R2

open scoped BigOperators
open OMA.S_mo_350311

/-! ### Part 0: General `MvPolynomial` helper lemmas -/

private lemma ringHom_comp_aeval {A B : Type*} [CommRing A] [CommRing B]
    [Algebra ℂ A] [Algebra ℂ B] (f : A →+* B)
    (hf : ∀ c : ℂ, f (algebraMap ℂ A c) = algebraMap ℂ B c)
    (g : TensorIdx → A) (P : MvPolynomial TensorIdx ℂ) :
    f (MvPolynomial.aeval g P) = MvPolynomial.aeval (fun idx => f (g idx)) P := by
  induction P using MvPolynomial.induction_on with
  | C c => simp [hf]
  | add p q hp hq => simp [map_add, hp, hq]
  | mul_X p idx hp => simp [map_mul, hp]

private lemma aeval_eq_eval (T : TensorIdx → ℂ) (P : MvPolynomial TensorIdx ℂ) :
    MvPolynomial.aeval T P = MvPolynomial.eval T P := by
  induction P using MvPolynomial.induction_on with
  | C c => simp
  | add p q hp hq => simp [map_add, hp, hq]
  | mul_X p idx hp => simp [map_mul, hp]

private lemma aeval_smul_hom {L : Type*} [CommRing L] [Algebra ℂ L]
    (u : L) (T : TensorIdx → L) {P : MvPolynomial TensorIdx ℂ} {d : ℕ}
    (hP : P.IsHomogeneous d) :
    MvPolynomial.aeval (fun idx => u * T idx) P = u ^ d * MvPolynomial.aeval T P := by
  rw [P.as_sum, map_sum, map_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun c hc => ?_
  have hdeg : ∑ s ∈ c.support, c s = d := by
    have hcoeff : P.coeff c ≠ 0 := MvPolynomial.mem_support_iff.mp hc
    simpa [Finsupp.weight_apply, Finsupp.sum] using hP hcoeff
  simp only [MvPolynomial.aeval_monomial, Finsupp.prod, mul_pow, Finset.prod_mul_distrib,
    Finset.prod_pow_eq_pow_sum, hdeg]
  ring

private lemma isHomogeneous_aeval_deg_one {σ : Type*} (f : σ → MvPolynomial σ ℂ)
    (hf : ∀ s : σ, (f s).IsHomogeneous 1) {P : MvPolynomial σ ℂ} {d : ℕ}
    (hP : P.IsHomogeneous d) :
    (MvPolynomial.aeval f P).IsHomogeneous d := by
  rw [P.as_sum, map_sum]
  refine MvPolynomial.IsHomogeneous.sum _ _ _ fun c hc => ?_
  have hdeg : ∑ s ∈ c.support, c s = d := by
    have hcoeff : P.coeff c ≠ 0 := MvPolynomial.mem_support_iff.mp hc
    simpa [Finsupp.weight_apply, Finsupp.sum] using hP hcoeff
  rw [MvPolynomial.aeval_monomial, MvPolynomial.algebraMap_eq, Finsupp.prod]
  have hprod : (∏ s ∈ c.support, f s ^ c s).IsHomogeneous d := by
    rw [← hdeg]
    refine MvPolynomial.IsHomogeneous.prod c.support (fun s => f s ^ c s) (fun s => c s) ?_
    intro s _
    simpa [one_mul] using (hf s).pow (c s)
  simpa using (MvPolynomial.isHomogeneous_C (R := ℂ) (σ := σ) (P.coeff c)).mul hprod

/-! ### Part 1: Homogeneity of `salmonIdeal` -/

private lemma isRankLeFour_smul {T : TensorIdx → ℂ} (hT : IsRankLeFour T) (t : ℂ) :
    IsRankLeFour (fun idx => t * T idx) := by
  rcases hT with ⟨a, b, c, h⟩
  refine ⟨fun r i => t * a r i, b, c, fun idx => ?_⟩
  dsimp only
  rw [h idx, Finset.mul_sum]
  refine Finset.sum_congr rfl fun r _ => ?_
  ring

private lemma eval_smul_eq_sum_hom (P : MvPolynomial TensorIdx ℂ) (T : TensorIdx → ℂ) (t : ℂ) :
    MvPolynomial.eval (fun idx => t * T idx) P =
      ∑ d ∈ Finset.range (P.totalDegree + 1),
        MvPolynomial.eval T (MvPolynomial.homogeneousComponent d P) * t ^ d := by
  conv_lhs => rw [← MvPolynomial.sum_homogeneousComponent P]
  rw [map_sum]
  refine Finset.sum_congr rfl fun d _ => ?_
  have hhom : (MvPolynomial.homogeneousComponent d P).IsHomogeneous d :=
    MvPolynomial.homogeneousComponent_isHomogeneous d P
  rw [← aeval_eq_eval, ← aeval_eq_eval, aeval_smul_hom t T hhom, mul_comm]

private lemma homogeneousComponent_mem_salmonIdeal (P : MvPolynomial TensorIdx ℂ)
    (hP : P ∈ salmonIdeal) (d : ℕ) :
    MvPolynomial.homogeneousComponent d P ∈ salmonIdeal := by
  intro T hT
  let q : Polynomial ℂ :=
    ∑ k ∈ Finset.range (P.totalDegree + 1),
      Polynomial.C (MvPolynomial.eval T (MvPolynomial.homogeneousComponent k P)) * Polynomial.X ^ k
  have hq_eval : ∀ t : ℂ, q.eval t = 0 := by
    intro t
    have h1 : q.eval t = ∑ k ∈ Finset.range (P.totalDegree + 1),
        MvPolynomial.eval T (MvPolynomial.homogeneousComponent k P) * t ^ k := by
      simp [q, Polynomial.eval_finsetSum]
    rw [h1, ← eval_smul_eq_sum_hom]
    exact hP (fun idx => t * T idx) (isRankLeFour_smul hT t)
  have hq0 : q = 0 := Polynomial.funext fun t => by simp [hq_eval t]
  by_cases hd : d < P.totalDegree + 1
  · have hc : q.coeff d = 0 := by rw [hq0, Polynomial.coeff_zero]
    rw [Polynomial.finsetSum_coeff] at hc
    simp only [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, mul_ite, mul_one, mul_zero] at hc
    rw [Finset.sum_ite_eq (Finset.range (P.totalDegree + 1)) d] at hc
    simpa [Finset.mem_range, hd] using hc
  · have hzero : MvPolynomial.homogeneousComponent d P = 0 :=
      MvPolynomial.homogeneousComponent_eq_zero d P (by omega)
    simp [hzero]

/-! ### Part 2: Elementary transvections and coordinate swaps -/

private lemma isRankLeFour_transv (m : Fin 3) (i : Fin 4) (t : ℂ)
    {T : TensorIdx → ℂ} (hT : IsRankLeFour T) :
    IsRankLeFour (fun idx =>
      if m = 0 then (if idx.1 = i then T idx + t * T (0, idx.2.1, idx.2.2) else T idx)
      else if m = 1 then (if idx.2.1 = i then T idx + t * T (idx.1, 0, idx.2.2) else T idx)
      else (if idx.2.2 = i then T idx + t * T (idx.1, idx.2.1, 0) else T idx)) := by
  rcases hT with ⟨a, b, c, h⟩
  by_cases hm0 : m = 0
  · refine ⟨fun r u => if u = i then a r i + t * a r 0 else a r u, b, c, fun idx => ?_⟩
    dsimp only
    simp only [hm0, ite_true]
    by_cases h1 : idx.1 = i
    · simp only [h1, ite_true]
      rw [h idx, h (0, idx.2.1, idx.2.2), Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun r _ => ?_
      dsimp only
      rw [h1]
      ring
    · simp only [h1, ite_false]
      exact h idx
  · by_cases hm1 : m = 1
    · refine ⟨a, fun r v => if v = i then b r i + t * b r 0 else b r v, c, fun idx => ?_⟩
      dsimp only
      subst hm1
      simp only [show (1 : Fin 3) ≠ 0 by decide, ite_false, ite_true]
      by_cases h1 : idx.2.1 = i
      · simp only [h1, ite_true]
        rw [h idx, h (idx.1, 0, idx.2.2), Finset.mul_sum, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun r _ => ?_
        dsimp only
        rw [h1]
        ring
      · simp only [h1, ite_false]
        exact h idx
    · refine ⟨a, b, fun r w => if w = i then c r i + t * c r 0 else c r w, fun idx => ?_⟩
      dsimp only
      simp only [hm0, hm1, ite_false]
      by_cases h1 : idx.2.2 = i
      · simp only [h1, ite_true]
        rw [h idx, h (idx.1, idx.2.1, 0), Finset.mul_sum, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun r _ => ?_
        dsimp only
        rw [h1]
        ring
      · simp only [h1, ite_false]
        exact h idx

private lemma transv_mem_salmonIdeal (m : Fin 3) (i : Fin 4) (t : ℂ)
    {P : MvPolynomial TensorIdx ℂ} (hP : P ∈ salmonIdeal) :
    MvPolynomial.aeval (fun idx : TensorIdx =>
      if m = 0 then (if idx.1 = i then MvPolynomial.X idx + MvPolynomial.C t * MvPolynomial.X (0, idx.2.1, idx.2.2) else MvPolynomial.X idx)
      else if m = 1 then (if idx.2.1 = i then MvPolynomial.X idx + MvPolynomial.C t * MvPolynomial.X (idx.1, 0, idx.2.2) else MvPolynomial.X idx)
      else (if idx.2.2 = i then MvPolynomial.X idx + MvPolynomial.C t * MvPolynomial.X (idx.1, idx.2.1, 0) else MvPolynomial.X idx)) P ∈ salmonIdeal := by
  intro T hT
  have heval :
      MvPolynomial.eval T
        (MvPolynomial.aeval (fun idx : TensorIdx =>
          if m = 0 then (if idx.1 = i then MvPolynomial.X idx + MvPolynomial.C t * MvPolynomial.X (0, idx.2.1, idx.2.2) else MvPolynomial.X idx)
          else if m = 1 then (if idx.2.1 = i then MvPolynomial.X idx + MvPolynomial.C t * MvPolynomial.X (idx.1, 0, idx.2.2) else MvPolynomial.X idx)
          else (if idx.2.2 = i then MvPolynomial.X idx + MvPolynomial.C t * MvPolynomial.X (idx.1, idx.2.1, 0) else MvPolynomial.X idx)) P) =
      MvPolynomial.eval (fun idx =>
        if m = 0 then (if idx.1 = i then T idx + t * T (0, idx.2.1, idx.2.2) else T idx)
        else if m = 1 then (if idx.2.1 = i then T idx + t * T (idx.1, 0, idx.2.2) else T idx)
        else (if idx.2.2 = i then T idx + t * T (idx.1, idx.2.1, 0) else T idx)) P := by
    rw [← aeval_eq_eval, ← aeval_eq_eval]
    have hcomp := ringHom_comp_aeval (MvPolynomial.aeval (R := ℂ) T).toRingHom
      (fun c => by
        change MvPolynomial.aeval (R := ℂ) T (MvPolynomial.C c) = c
        simp)
      (fun idx : TensorIdx =>
        if m = 0 then (if idx.1 = i then MvPolynomial.X idx + MvPolynomial.C t * MvPolynomial.X (0, idx.2.1, idx.2.2) else MvPolynomial.X idx)
        else if m = 1 then (if idx.2.1 = i then MvPolynomial.X idx + MvPolynomial.C t * MvPolynomial.X (idx.1, 0, idx.2.2) else MvPolynomial.X idx)
        else (if idx.2.2 = i then MvPolynomial.X idx + MvPolynomial.C t * MvPolynomial.X (idx.1, idx.2.1, 0) else MvPolynomial.X idx)) P
    change (MvPolynomial.aeval (R := ℂ) T).toRingHom _ = _
    rw [hcomp]
    congr 1
    congr 1
    funext idx
    split_ifs <;> simp
  rw [heval]
  exact hP _ (isRankLeFour_transv m i t hT)

private lemma transv_mem_lowDeg (m : Fin 3) (i : Fin 4) (t : ℂ)
    {P : MvPolynomial TensorIdx ℂ} (hP : P ∈ salmonLowDegGenerators) :
    MvPolynomial.aeval (fun idx : TensorIdx =>
      if m = 0 then (if idx.1 = i then MvPolynomial.X idx + MvPolynomial.C t * MvPolynomial.X (0, idx.2.1, idx.2.2) else MvPolynomial.X idx)
      else if m = 1 then (if idx.2.1 = i then MvPolynomial.X idx + MvPolynomial.C t * MvPolynomial.X (idx.1, 0, idx.2.2) else MvPolynomial.X idx)
      else (if idx.2.2 = i then MvPolynomial.X idx + MvPolynomial.C t * MvPolynomial.X (idx.1, idx.2.1, 0) else MvPolynomial.X idx)) P ∈ salmonLowDegGenerators := by
  have hdeg1 : ∀ idx : TensorIdx,
      (if m = 0 then (if idx.1 = i then MvPolynomial.X idx + MvPolynomial.C t * MvPolynomial.X (0, idx.2.1, idx.2.2) else MvPolynomial.X idx)
      else if m = 1 then (if idx.2.1 = i then MvPolynomial.X idx + MvPolynomial.C t * MvPolynomial.X (idx.1, 0, idx.2.2) else MvPolynomial.X idx)
      else (if idx.2.2 = i then MvPolynomial.X idx + MvPolynomial.C t * MvPolynomial.X (idx.1, idx.2.1, 0) else MvPolynomial.X idx)).IsHomogeneous 1 := by
    intro idx
    split_ifs
    · exact (MvPolynomial.isHomogeneous_X ℂ idx).add (MvPolynomial.isHomogeneous_C_mul_X t _)
    · exact MvPolynomial.isHomogeneous_X ℂ idx
    · exact (MvPolynomial.isHomogeneous_X ℂ idx).add (MvPolynomial.isHomogeneous_C_mul_X t _)
    · exact MvPolynomial.isHomogeneous_X ℂ idx
    · exact (MvPolynomial.isHomogeneous_X ℂ idx).add (MvPolynomial.isHomogeneous_C_mul_X t _)
    · exact MvPolynomial.isHomogeneous_X ℂ idx
  refine ⟨transv_mem_salmonIdeal m i t hP.1, ?_⟩
  rcases hP.2 with h5 | h6 | h9
  · exact Or.inl (isHomogeneous_aeval_deg_one _ hdeg1 h5)
  · exact Or.inr (Or.inl (isHomogeneous_aeval_deg_one _ hdeg1 h6))
  · exact Or.inr (Or.inr (isHomogeneous_aeval_deg_one _ hdeg1 h9))

private lemma transv_mem_J (m : Fin 3) (i : Fin 4) (t : ℂ)
    {P : MvPolynomial TensorIdx ℂ} (hP : P ∈ Ideal.span salmonLowDegGenerators) :
    MvPolynomial.aeval (fun idx : TensorIdx =>
      if m = 0 then (if idx.1 = i then MvPolynomial.X idx + MvPolynomial.C t * MvPolynomial.X (0, idx.2.1, idx.2.2) else MvPolynomial.X idx)
      else if m = 1 then (if idx.2.1 = i then MvPolynomial.X idx + MvPolynomial.C t * MvPolynomial.X (idx.1, 0, idx.2.2) else MvPolynomial.X idx)
      else (if idx.2.2 = i then MvPolynomial.X idx + MvPolynomial.C t * MvPolynomial.X (idx.1, idx.2.1, 0) else MvPolynomial.X idx)) P ∈ Ideal.span salmonLowDegGenerators := by
  let f : MvPolynomial TensorIdx ℂ →ₐ[ℂ] MvPolynomial TensorIdx ℂ :=
    MvPolynomial.aeval (fun idx : TensorIdx =>
      if m = 0 then (if idx.1 = i then MvPolynomial.X idx + MvPolynomial.C t * MvPolynomial.X (0, idx.2.1, idx.2.2) else MvPolynomial.X idx)
      else if m = 1 then (if idx.2.1 = i then MvPolynomial.X idx + MvPolynomial.C t * MvPolynomial.X (idx.1, 0, idx.2.2) else MvPolynomial.X idx)
      else (if idx.2.2 = i then MvPolynomial.X idx + MvPolynomial.C t * MvPolynomial.X (idx.1, idx.2.1, 0) else MvPolynomial.X idx))
  change f P ∈ Ideal.span salmonLowDegGenerators
  refine Submodule.span_induction ?_ ?_ ?_ ?_ hP
  · intro Q hQ
    exact Ideal.subset_span (transv_mem_lowDeg m i t hQ)
  · simp [map_zero]
  · intro x y _ _ hx hy
    rw [map_add]
    exact Ideal.add_mem _ hx hy
  · intro a x _ hx
    rw [smul_eq_mul, map_mul]
    exact Ideal.mul_mem_left _ _ hx

private lemma isRankLeFour_swap (idx0 : TensorIdx) {T : TensorIdx → ℂ} (hT : IsRankLeFour T) :
    IsRankLeFour (fun idx =>
      T (Equiv.swap 0 idx0.1 idx.1, Equiv.swap 0 idx0.2.1 idx.2.1, Equiv.swap 0 idx0.2.2 idx.2.2)) := by
  rcases hT with ⟨a, b, c, h⟩
  exact ⟨fun r i => a r (Equiv.swap 0 idx0.1 i),
    fun r j => b r (Equiv.swap 0 idx0.2.1 j),
    fun r k => c r (Equiv.swap 0 idx0.2.2 k),
    fun idx => h _⟩

private lemma swap_mem_salmonIdeal (idx0 : TensorIdx) {P : MvPolynomial TensorIdx ℂ}
    (hP : P ∈ salmonIdeal) :
    MvPolynomial.aeval (fun idx : TensorIdx =>
      MvPolynomial.X (R := ℂ) (Equiv.swap 0 idx0.1 idx.1, Equiv.swap 0 idx0.2.1 idx.2.1, Equiv.swap 0 idx0.2.2 idx.2.2)) P ∈ salmonIdeal := by
  intro T hT
  have heval :
      MvPolynomial.eval T
        (MvPolynomial.aeval (fun idx : TensorIdx =>
          MvPolynomial.X (R := ℂ) (Equiv.swap 0 idx0.1 idx.1, Equiv.swap 0 idx0.2.1 idx.2.1, Equiv.swap 0 idx0.2.2 idx.2.2)) P) =
      MvPolynomial.eval (fun idx =>
        T (Equiv.swap 0 idx0.1 idx.1, Equiv.swap 0 idx0.2.1 idx.2.1, Equiv.swap 0 idx0.2.2 idx.2.2)) P := by
    rw [← aeval_eq_eval, ← aeval_eq_eval]
    have hcomp := ringHom_comp_aeval (MvPolynomial.aeval (R := ℂ) T).toRingHom
      (fun c => by
        change MvPolynomial.aeval (R := ℂ) T (MvPolynomial.C c) = c
        simp)
      (fun idx : TensorIdx =>
        MvPolynomial.X (R := ℂ) (Equiv.swap 0 idx0.1 idx.1, Equiv.swap 0 idx0.2.1 idx.2.1, Equiv.swap 0 idx0.2.2 idx.2.2)) P
    change (MvPolynomial.aeval (R := ℂ) T).toRingHom _ = _
    rw [hcomp]
    congr 1
    congr 1
    funext idx
    simp
  rw [heval]
  exact hP _ (isRankLeFour_swap idx0 hT)

private lemma swap_mem_J (idx0 : TensorIdx) {P : MvPolynomial TensorIdx ℂ}
    (hP : P ∈ Ideal.span salmonLowDegGenerators) :
    MvPolynomial.aeval (fun idx : TensorIdx =>
      MvPolynomial.X (R := ℂ) (Equiv.swap 0 idx0.1 idx.1, Equiv.swap 0 idx0.2.1 idx.2.1, Equiv.swap 0 idx0.2.2 idx.2.2)) P ∈ Ideal.span salmonLowDegGenerators := by
  let f : MvPolynomial TensorIdx ℂ →ₐ[ℂ] MvPolynomial TensorIdx ℂ :=
    MvPolynomial.aeval (fun idx : TensorIdx =>
      MvPolynomial.X (R := ℂ) (Equiv.swap 0 idx0.1 idx.1, Equiv.swap 0 idx0.2.1 idx.2.1, Equiv.swap 0 idx0.2.2 idx.2.2))
  change f P ∈ Ideal.span salmonLowDegGenerators
  refine Submodule.span_induction ?_ ?_ ?_ ?_ hP
  · intro Q hQ
    apply Ideal.subset_span
    have hdeg1 : ∀ idx : TensorIdx,
        (MvPolynomial.X (R := ℂ) (Equiv.swap 0 idx0.1 idx.1, Equiv.swap 0 idx0.2.1 idx.2.1, Equiv.swap 0 idx0.2.2 idx.2.2)).IsHomogeneous 1 :=
      fun idx => MvPolynomial.isHomogeneous_X ℂ _
    refine ⟨swap_mem_salmonIdeal idx0 hQ.1, ?_⟩
    rcases hQ.2 with h5 | h6 | h9
    · exact Or.inl (isHomogeneous_aeval_deg_one _ hdeg1 h5)
    · exact Or.inr (Or.inl (isHomogeneous_aeval_deg_one _ hdeg1 h6))
    · exact Or.inr (Or.inr (isHomogeneous_aeval_deg_one _ hdeg1 h9))
  · simp [map_zero]
  · intro x y _ _ hx hy
    rw [map_add]
    exact Ideal.add_mem _ hx hy
  · intro a x _ hx
    rw [smul_eq_mul, map_mul]
    exact Ideal.mul_mem_left _ _ hx

/-! ### Part 3: Univariate coefficient extraction into any ideal over ℂ -/

private lemma poly_coeff_mem_of_eval_mem (K : Ideal (MvPolynomial TensorIdx ℂ)) :
    ∀ (N : ℕ) (S : Finset ℂ) (F : Polynomial (MvPolynomial TensorIdx ℂ)),
      F.natDegree < N →
      (∀ t : ℂ, t ∉ S → F.eval (MvPolynomial.C t) ∈ K) →
      ∀ n : ℕ, F.coeff n ∈ K := by
  intro N
  induction N with
  | zero =>
    intro _ F hdeg _ _
    omega
  | succ N ih =>
    intro S F hdeg hF n
    by_cases hF0 : F = 0
    · simp [hF0]
    · by_cases hFdeg0 : F.natDegree = 0
      · cases n with
        | zero =>
          obtain ⟨a, ha⟩ := Infinite.exists_notMem_finset S
          have hconst : F = Polynomial.C (F.coeff 0) := Polynomial.eq_C_of_natDegree_eq_zero hFdeg0
          have hev : F.eval (MvPolynomial.C a) = F.coeff 0 := by
            conv_lhs => rw [hconst]
            simp
          rw [← hev]
          exact hF a ha
        | succ k =>
          rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)]
          exact K.zero_mem
      · obtain ⟨a, ha⟩ := Infinite.exists_notMem_finset S
        let G : Polynomial (MvPolynomial TensorIdx ℂ) :=
          F.comp (Polynomial.X + Polynomial.C (MvPolynomial.C a))
        have hG_eval : ∀ t : ℂ, t + a ∉ S → G.eval (MvPolynomial.C t) ∈ K := by
          intro t ht
          have heq : G.eval (MvPolynomial.C t) = F.eval (MvPolynomial.C (t + a)) := by
            simp [G, Polynomial.eval_comp, map_add]
          rw [heq]
          exact hF (t + a) ht
        have hG0 : G.coeff 0 ∈ K := by
          have h0 : G.eval (MvPolynomial.C 0) = G.coeff 0 := by
            conv_lhs => rw [← Polynomial.X_mul_divX_add G]
            rw [map_zero, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_X,
              zero_mul, zero_add, Polynomial.eval_C]
          rw [← h0]
          exact hG_eval 0 (by simpa using ha)
        have hGdeg : G.natDegree ≤ F.natDegree := by
          let xa : Polynomial (MvPolynomial TensorIdx ℂ) := Polynomial.X + Polynomial.C (MvPolynomial.C a)
          have hlin : xa.natDegree ≤ 1 := by
            exact (Polynomial.natDegree_add_le _ _).trans (by simp)
          calc G.natDegree ≤ F.natDegree * xa.natDegree :=
                Polynomial.natDegree_comp_le
            _ ≤ F.natDegree * 1 := Nat.mul_le_mul_left _ hlin
            _ = F.natDegree := mul_one _
        let S' : Finset ℂ := insert 0 (S.image (fun s => s - a))
        have hdiv_eval : ∀ t : ℂ, t ∉ S' → G.divX.eval (MvPolynomial.C t) ∈ K := by
          intro t ht
          have ht0 : t ≠ 0 := fun h0 => ht (by simp [S', h0])
          have hta : t + a ∉ S := by
            intro hmem
            apply ht
            simp only [S', Finset.mem_insert, Finset.mem_image]
            exact Or.inr ⟨t + a, hmem, by ring⟩
          have hdecomp : G.eval (MvPolynomial.C t) =
              G.coeff 0 + MvPolynomial.C t * G.divX.eval (MvPolynomial.C t) := by
            have h1 := congrArg (Polynomial.eval (MvPolynomial.C t)) (Polynomial.X_mul_divX_add G)
            simpa [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X, add_comm] using h1.symm
          have hmul : MvPolynomial.C t * G.divX.eval (MvPolynomial.C t) ∈ K := by
            have hsub : G.eval (MvPolynomial.C t) - G.coeff 0 ∈ K := K.sub_mem (hG_eval t hta) hG0
            have heq2 : MvPolynomial.C t * G.divX.eval (MvPolynomial.C t) =
                G.eval (MvPolynomial.C t) - G.coeff 0 := by
              rw [hdecomp]
              ring
            rw [heq2]
            exact hsub
          have hfinal : G.divX.eval (MvPolynomial.C t) =
              MvPolynomial.C t⁻¹ * (MvPolynomial.C t * G.divX.eval (MvPolynomial.C t)) := by
            rw [← mul_assoc, ← map_mul, inv_mul_cancel₀ ht0, map_one, one_mul]
          rw [hfinal]
          exact K.mul_mem_left _ hmul
        have hdiv_deg : G.divX.natDegree < N := by
          have hle : G.divX.natDegree ≤ G.natDegree - 1 := by
            rw [Polynomial.natDegree_le_iff_coeff_eq_zero]
            intro k hk
            rw [Polynomial.coeff_divX]
            exact Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
          omega
        have hGcoeff : ∀ k : ℕ, G.coeff k ∈ K := by
          intro k
          cases k with
          | zero => exact hG0
          | succ k =>
            rw [← Polynomial.coeff_divX]
            exact ih S' G.divX hdiv_deg hdiv_eval k
        have hFG : F = G.comp (Polynomial.X - Polynomial.C (MvPolynomial.C a)) := by
          simp [G, Polynomial.comp_assoc, sub_eq_add_neg, add_assoc]
        rw [hFG]
        rw [G.as_sum_range_C_mul_X_pow]
        rw [Polynomial.sum_comp, Polynomial.finsetSum_coeff]
        refine K.sum_mem fun k _ => ?_
        rw [Polynomial.C_mul_X_pow_eq_monomial]
        simp only [Polynomial.monomial_comp, Polynomial.coeff_C_mul]
        exact K.mul_mem_right _ (hGcoeff k)

/-! ### Part 4: List induction over unipotent transvections -/

private lemma aeval_transv_step {L : Type*} [CommRing L] [Algebra ℂ L]
    (K : Ideal (MvPolynomial TensorIdx ℂ)) (S : Ideal L)
    (m : Fin 3) (i : Fin 4)
    (hK : ∀ t : ℂ, ∀ Q ∈ K,
      MvPolynomial.aeval (fun idx : TensorIdx =>
        if m = 0 then (if idx.1 = i then MvPolynomial.X idx + MvPolynomial.C t * MvPolynomial.X (0, idx.2.1, idx.2.2) else MvPolynomial.X idx)
        else if m = 1 then (if idx.2.1 = i then MvPolynomial.X idx + MvPolynomial.C t * MvPolynomial.X (idx.1, 0, idx.2.2) else MvPolynomial.X idx)
        else (if idx.2.2 = i then MvPolynomial.X idx + MvPolynomial.C t * MvPolynomial.X (idx.1, idx.2.1, 0) else MvPolynomial.X idx)) Q ∈ K)
    (T : TensorIdx → L) (hT : ∀ Q ∈ K, MvPolynomial.aeval T Q ∈ S)
    (a : L) {P : MvPolynomial TensorIdx ℂ} (hP : P ∈ K) :
    MvPolynomial.aeval (fun idx : TensorIdx =>
      if m = 0 then (if idx.1 = i then T idx + a * T (0, idx.2.1, idx.2.2) else T idx)
      else if m = 1 then (if idx.2.1 = i then T idx + a * T (idx.1, 0, idx.2.2) else T idx)
      else (if idx.2.2 = i then T idx + a * T (idx.1, idx.2.1, 0) else T idx)) P ∈ S := by
  let F : Polynomial (MvPolynomial TensorIdx ℂ) :=
    MvPolynomial.aeval (fun idx : TensorIdx =>
      if m = 0 then (if idx.1 = i then Polynomial.C (MvPolynomial.X idx) + Polynomial.X * Polynomial.C (MvPolynomial.X (0, idx.2.1, idx.2.2)) else Polynomial.C (MvPolynomial.X idx))
      else if m = 1 then (if idx.2.1 = i then Polynomial.C (MvPolynomial.X idx) + Polynomial.X * Polynomial.C (MvPolynomial.X (idx.1, 0, idx.2.2)) else Polynomial.C (MvPolynomial.X idx))
      else (if idx.2.2 = i then Polynomial.C (MvPolynomial.X idx) + Polynomial.X * Polynomial.C (MvPolynomial.X (idx.1, idx.2.1, 0)) else Polynomial.C (MvPolynomial.X idx))) P
  have hFeval_scalar : ∀ t : ℂ, F.eval (MvPolynomial.C t) ∈ K := by
    intro t
    have heq : F.eval (MvPolynomial.C t) =
        MvPolynomial.aeval (fun idx : TensorIdx =>
          if m = 0 then (if idx.1 = i then MvPolynomial.X idx + MvPolynomial.C t * MvPolynomial.X (0, idx.2.1, idx.2.2) else MvPolynomial.X idx)
          else if m = 1 then (if idx.2.1 = i then MvPolynomial.X idx + MvPolynomial.C t * MvPolynomial.X (idx.1, 0, idx.2.2) else MvPolynomial.X idx)
          else (if idx.2.2 = i then MvPolynomial.X idx + MvPolynomial.C t * MvPolynomial.X (idx.1, idx.2.1, 0) else MvPolynomial.X idx)) P := by
      have hcomp := ringHom_comp_aeval (Polynomial.evalRingHom (MvPolynomial.C t))
        (fun c => by
          rw [IsScalarTower.algebraMap_apply ℂ (MvPolynomial TensorIdx ℂ) (Polynomial (MvPolynomial TensorIdx ℂ))]
          rw [Polynomial.algebraMap_eq]
          simp)
        (fun idx : TensorIdx =>
          if m = 0 then (if idx.1 = i then Polynomial.C (MvPolynomial.X idx) + Polynomial.X * Polynomial.C (MvPolynomial.X (0, idx.2.1, idx.2.2)) else Polynomial.C (MvPolynomial.X idx))
          else if m = 1 then (if idx.2.1 = i then Polynomial.C (MvPolynomial.X idx) + Polynomial.X * Polynomial.C (MvPolynomial.X (idx.1, 0, idx.2.2)) else Polynomial.C (MvPolynomial.X idx))
          else (if idx.2.2 = i then Polynomial.C (MvPolynomial.X idx) + Polynomial.X * Polynomial.C (MvPolynomial.X (idx.1, idx.2.1, 0)) else Polynomial.C (MvPolynomial.X idx))) P
      change (Polynomial.evalRingHom (MvPolynomial.C t)) F = _
      rw [hcomp]
      apply congrArg (fun g : TensorIdx → MvPolynomial TensorIdx ℂ => MvPolynomial.aeval (R := ℂ) g P)
      funext idx
      split_ifs <;>
        simp only [Polynomial.coe_evalRingHom, Polynomial.eval_add,
          Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X]
    rw [heq]
    exact hK t P hP
  have hFcoeff : ∀ n : ℕ, F.coeff n ∈ K :=
    poly_coeff_mem_of_eval_mem K (F.natDegree + 1) ∅ F (Nat.lt_succ_self _)
      (fun t _ => hFeval_scalar t)
  have hmain_eq :
      MvPolynomial.aeval (fun idx : TensorIdx =>
        if m = 0 then (if idx.1 = i then T idx + a * T (0, idx.2.1, idx.2.2) else T idx)
        else if m = 1 then (if idx.2.1 = i then T idx + a * T (idx.1, 0, idx.2.2) else T idx)
        else (if idx.2.2 = i then T idx + a * T (idx.1, idx.2.1, 0) else T idx)) P =
      Polynomial.eval₂ (MvPolynomial.aeval (R := ℂ) T).toRingHom a F := by
    let ψ : Polynomial (MvPolynomial TensorIdx ℂ) →+* L :=
      Polynomial.eval₂RingHom (MvPolynomial.aeval (R := ℂ) T).toRingHom a
    have hψ_C : ∀ idx : TensorIdx, ψ (Polynomial.C (MvPolynomial.X idx)) = T idx := by
      intro idx
      change Polynomial.eval₂ (MvPolynomial.aeval (R := ℂ) T).toRingHom a (Polynomial.C (MvPolynomial.X idx)) = T idx
      rw [Polynomial.eval₂_C]
      exact MvPolynomial.aeval_X T idx
    have hψ_add : ∀ idx1 idx2 : TensorIdx,
        ψ (Polynomial.C (MvPolynomial.X idx1) + Polynomial.X * Polynomial.C (MvPolynomial.X idx2)) =
        T idx1 + a * T idx2 := by
      intro idx1 idx2
      rw [map_add, map_mul, hψ_C idx1, hψ_C idx2]
      have hX : ψ Polynomial.X = a := Polynomial.eval₂_X _ a
      rw [hX]
    have hcomp := ringHom_comp_aeval ψ
      (fun c => by
        rw [IsScalarTower.algebraMap_apply ℂ (MvPolynomial TensorIdx ℂ) (Polynomial (MvPolynomial TensorIdx ℂ))]
        rw [Polynomial.algebraMap_eq]
        change Polynomial.eval₂ (MvPolynomial.aeval (R := ℂ) T).toRingHom a
          (Polynomial.C (algebraMap ℂ (MvPolynomial TensorIdx ℂ) c)) = algebraMap ℂ L c
        rw [Polynomial.eval₂_C]
        exact AlgHom.commutes (MvPolynomial.aeval (R := ℂ) T) c)
      (fun idx : TensorIdx =>
        if m = 0 then (if idx.1 = i then Polynomial.C (MvPolynomial.X idx) + Polynomial.X * Polynomial.C (MvPolynomial.X (0, idx.2.1, idx.2.2)) else Polynomial.C (MvPolynomial.X idx))
        else if m = 1 then (if idx.2.1 = i then Polynomial.C (MvPolynomial.X idx) + Polynomial.X * Polynomial.C (MvPolynomial.X (idx.1, 0, idx.2.2)) else Polynomial.C (MvPolynomial.X idx))
        else (if idx.2.2 = i then Polynomial.C (MvPolynomial.X idx) + Polynomial.X * Polynomial.C (MvPolynomial.X (idx.1, idx.2.1, 0)) else Polynomial.C (MvPolynomial.X idx))) P
    change _ = ψ F
    rw [hcomp]
    apply congrArg (fun g : TensorIdx → L => MvPolynomial.aeval (R := ℂ) g P)
    funext idx
    split_ifs
    · exact (hψ_add idx (0, idx.2.1, idx.2.2)).symm
    · exact (hψ_C idx).symm
    · exact (hψ_add idx (idx.1, 0, idx.2.2)).symm
    · exact (hψ_C idx).symm
    · exact (hψ_add idx (idx.1, idx.2.1, 0)).symm
    · exact (hψ_C idx).symm
  rw [hmain_eq, Polynomial.eval₂_eq_sum_range]
  refine S.sum_mem fun k _ => ?_
  exact S.mul_mem_right _ (hT _ (hFcoeff k))

private lemma aeval_transv_list {L : Type*} [CommRing L] [Algebra ℂ L]
    (K : Ideal (MvPolynomial TensorIdx ℂ)) (S : Ideal L)
    (hK : ∀ (m : Fin 3) (i : Fin 4) (t : ℂ), ∀ Q ∈ K,
      MvPolynomial.aeval (fun idx : TensorIdx =>
        if m = 0 then (if idx.1 = i then MvPolynomial.X idx + MvPolynomial.C t * MvPolynomial.X (0, idx.2.1, idx.2.2) else MvPolynomial.X idx)
        else if m = 1 then (if idx.2.1 = i then MvPolynomial.X idx + MvPolynomial.C t * MvPolynomial.X (idx.1, 0, idx.2.2) else MvPolynomial.X idx)
        else (if idx.2.2 = i then MvPolynomial.X idx + MvPolynomial.C t * MvPolynomial.X (idx.1, idx.2.1, 0) else MvPolynomial.X idx)) Q ∈ K) :
    ∀ (l : List (Fin 3 × Fin 4 × L)) (T : TensorIdx → L),
      (∀ Q ∈ K, MvPolynomial.aeval T Q ∈ S) →
      ∀ Q ∈ K, MvPolynomial.aeval
        (l.foldr (fun e (U : TensorIdx → L) idx =>
          if e.1 = 0 then (if idx.1 = e.2.1 then U idx + e.2.2 * U (0, idx.2.1, idx.2.2) else U idx)
          else if e.1 = 1 then (if idx.2.1 = e.2.1 then U idx + e.2.2 * U (idx.1, 0, idx.2.2) else U idx)
          else (if idx.2.2 = e.2.1 then U idx + e.2.2 * U (idx.1, idx.2.1, 0) else U idx)) T) Q ∈ S := by
  intro l
  induction l with
  | nil =>
    intro T hT Q hQ
    exact hT Q hQ
  | cons hd tl ih =>
    intro T hT Q hQ
    exact aeval_transv_step K S hd.1 hd.2.1 (hK hd.1 hd.2.1) _ (ih T hT) hd.2.2 hQ

private lemma stepFn_cancel {L : Type*} [CommRing L]
    (m : Fin 3) (i : Fin 4) (hi : i ≠ 0) (a : L) (U : TensorIdx → L) :
    (fun idx : TensorIdx =>
      let V : TensorIdx → L := fun idx' =>
        if m = 0 then (if idx'.1 = i then U idx' + (-a) * U (0, idx'.2.1, idx'.2.2) else U idx')
        else if m = 1 then (if idx'.2.1 = i then U idx' + (-a) * U (idx'.1, 0, idx'.2.2) else U idx')
        else (if idx'.2.2 = i then U idx' + (-a) * U (idx'.1, idx'.2.1, 0) else U idx')
      if m = 0 then (if idx.1 = i then V idx + a * V (0, idx.2.1, idx.2.2) else V idx)
      else if m = 1 then (if idx.2.1 = i then V idx + a * V (idx.1, 0, idx.2.2) else V idx)
      else (if idx.2.2 = i then V idx + a * V (idx.1, idx.2.1, 0) else V idx)) = U := by
  funext idx
  have h0i : (0 : Fin 4) ≠ i := hi.symm
  dsimp only
  by_cases hm0 : m = 0
  · simp only [hm0, ite_true, h0i, ite_false]
    by_cases h1 : idx.1 = i
    · simp only [h1, ite_true]; ring
    · simp only [h1, ite_false]
  · by_cases hm1 : m = 1
    · subst hm1
      simp only [show (1 : Fin 3) ≠ 0 by decide, ite_false, ite_true, h0i]
      by_cases h1 : idx.2.1 = i
      · simp only [h1, ite_true]; ring
      · simp only [h1, ite_false]
    · simp only [hm0, hm1, ite_false, h0i]
      by_cases h1 : idx.2.2 = i
      · simp only [h1, ite_true]; ring
      · simp only [h1, ite_false]

private lemma center_uncenter_props {L : Type*} [CommRing L]
    (stepFn : (Fin 3 × Fin 4 × L) → (TensorIdx → L) → (TensorIdx → L))
    (hstepFn : ∀ (e : Fin 3 × Fin 4 × L) (U : TensorIdx → L) (idx : TensorIdx),
      stepFn e U idx =
        if e.1 = 0 then (if idx.1 = e.2.1 then U idx + e.2.2 * U (0, idx.2.1, idx.2.2) else U idx)
        else if e.1 = 1 then (if idx.2.1 = e.2.1 then U idx + e.2.2 * U (idx.1, 0, idx.2.2) else U idx)
        else (if idx.2.2 = e.2.1 then U idx + e.2.2 * U (idx.1, idx.2.1, 0) else U idx))
    (T0 : TensorIdx → L) (hT0_000 : T0 (0, 0, 0) = 1) :
    let l_center : List (Fin 3 × Fin 4 × L) :=
      [ (2, 3, -T0 (0, 0, 3)), (2, 2, -T0 (0, 0, 2)), (2, 1, -T0 (0, 0, 1)),
        (1, 3, -T0 (0, 3, 0)), (1, 2, -T0 (0, 2, 0)), (1, 1, -T0 (0, 1, 0)),
        (0, 3, -T0 (3, 0, 0)), (0, 2, -T0 (2, 0, 0)), (0, 1, -T0 (1, 0, 0)) ]
    let l_uncenter : List (Fin 3 × Fin 4 × L) :=
      [ (0, 1, T0 (1, 0, 0)), (0, 2, T0 (2, 0, 0)), (0, 3, T0 (3, 0, 0)),
        (1, 1, T0 (0, 1, 0)), (1, 2, T0 (0, 2, 0)), (1, 3, T0 (0, 3, 0)),
        (2, 1, T0 (0, 0, 1)), (2, 2, T0 (0, 0, 2)), (2, 3, T0 (0, 0, 3)) ]
    let Tstar : TensorIdx → L := l_center.foldr stepFn T0
    Tstar (0, 0, 0) = 1 ∧
    (∀ idx : TensorIdx, idx ≠ (0, 0, 0) →
      ((idx.1 = 0 ∧ idx.2.1 = 0) ∨ (idx.1 = 0 ∧ idx.2.2 = 0) ∨ (idx.2.1 = 0 ∧ idx.2.2 = 0)) →
      Tstar idx = 0) ∧
    l_uncenter.foldr stepFn Tstar = T0 := by
  intro l_center l_uncenter Tstar
  let lA : List (Fin 3 × Fin 4 × L) :=
    [ (0, 3, -T0 (3, 0, 0)), (0, 2, -T0 (2, 0, 0)), (0, 1, -T0 (1, 0, 0)) ]
  let lB : List (Fin 3 × Fin 4 × L) :=
    [ (1, 3, -T0 (0, 3, 0)), (1, 2, -T0 (0, 2, 0)), (1, 1, -T0 (0, 1, 0)) ]
  let lC : List (Fin 3 × Fin 4 × L) :=
    [ (2, 3, -T0 (0, 0, 3)), (2, 2, -T0 (0, 0, 2)), (2, 1, -T0 (0, 0, 1)) ]
  let T1 : TensorIdx → L := lA.foldr stepFn T0
  let T2 : TensorIdx → L := lB.foldr stepFn T1
  have hl_eq : l_center = lC ++ (lB ++ lA) := rfl
  have hTstar_eq : Tstar = lC.foldr stepFn T2 := by
    change l_center.foldr stepFn T0 = lC.foldr stepFn (lB.foldr stepFn (lA.foldr stepFn T0))
    rw [hl_eq, List.foldr_append, List.foldr_append]
  have hT1_0 : ∀ j k : Fin 4, T1 (0, j, k) = T0 (0, j, k) := by
    intro j k
    change stepFn (0, 3, -T0 (3, 0, 0)) (stepFn (0, 2, -T0 (2, 0, 0)) (stepFn (0, 1, -T0 (1, 0, 0)) T0)) (0, j, k) = _
    simp only [hstepFn]; simp
  have hT1_a00 : ∀ a : Fin 4, a ≠ 0 → T1 (a, 0, 0) = 0 := by
    intro a ha
    change stepFn (0, 3, -T0 (3, 0, 0)) (stepFn (0, 2, -T0 (2, 0, 0)) (stepFn (0, 1, -T0 (1, 0, 0)) T0)) (a, 0, 0) = 0
    fin_cases a
    · exact absurd rfl ha
    · simp only [hstepFn, hT0_000]; simp
    · simp only [hstepFn, hT0_000]; simp
    · simp only [hstepFn, hT0_000]; simp
  have hT2_j0 : ∀ i k : Fin 4, T2 (i, 0, k) = T1 (i, 0, k) := by
    intro i k
    change stepFn (1, 3, -T0 (0, 3, 0)) (stepFn (1, 2, -T0 (0, 2, 0)) (stepFn (1, 1, -T0 (0, 1, 0)) T1)) (i, 0, k) = _
    simp only [hstepFn]; simp
  have hT2_0b0 : ∀ b : Fin 4, b ≠ 0 → T2 (0, b, 0) = 0 := by
    intro b hb
    change stepFn (1, 3, -T0 (0, 3, 0)) (stepFn (1, 2, -T0 (0, 2, 0)) (stepFn (1, 1, -T0 (0, 1, 0)) T1)) (0, b, 0) = 0
    fin_cases b
    · exact absurd rfl hb
    · simp only [hstepFn, hT1_0, hT0_000]; simp
    · simp only [hstepFn, hT1_0, hT0_000]; simp
    · simp only [hstepFn, hT1_0, hT0_000]; simp
  have hTstar_k0 : ∀ i j : Fin 4, Tstar (i, j, 0) = T2 (i, j, 0) := by
    intro i j
    rw [hTstar_eq]
    change stepFn (2, 3, -T0 (0, 0, 3)) (stepFn (2, 2, -T0 (0, 0, 2)) (stepFn (2, 1, -T0 (0, 0, 1)) T2)) (i, j, 0) = _
    simp only [hstepFn]; simp
  have hTstar_000 : Tstar (0, 0, 0) = 1 := by
    rw [hTstar_k0, hT2_j0, hT1_0, hT0_000]
  have hTstar_00c : ∀ c : Fin 4, c ≠ 0 → Tstar (0, 0, c) = 0 := by
    intro c hc
    rw [hTstar_eq]
    change stepFn (2, 3, -T0 (0, 0, 3)) (stepFn (2, 2, -T0 (0, 0, 2)) (stepFn (2, 1, -T0 (0, 0, 1)) T2)) (0, 0, c) = 0
    fin_cases c
    · exact absurd rfl hc
    · simp only [hstepFn, hT2_j0, hT1_0, hT0_000]; simp
    · simp only [hstepFn, hT2_j0, hT1_0, hT0_000]; simp
    · simp only [hstepFn, hT2_j0, hT1_0, hT0_000]; simp
  refine ⟨hTstar_000, ?_, ?_⟩
  · rintro ⟨i, j, k⟩ hne hax
    rcases hax with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact hTstar_00c k (fun hk => hne (by simp [hk]))
    · rw [hTstar_k0]; exact hT2_0b0 j (fun hj => hne (by simp [hj]))
    · rw [hTstar_k0, hT2_j0]; exact hT1_a00 i (fun hi => hne (by simp [hi]))
  · have hstep : ∀ (m : Fin 3) (i : Fin 4), i ≠ 0 → ∀ (a : L) (U : TensorIdx → L),
        stepFn (m, i, a) (stepFn (m, i, -a) U) = U := by
      intro m i hi a U
      have h1 : stepFn (m, i, a) (stepFn (m, i, -a) U) =
          (fun idx : TensorIdx =>
            let V : TensorIdx → L := fun idx' =>
              if m = 0 then (if idx'.1 = i then U idx' + (-a) * U (0, idx'.2.1, idx'.2.2) else U idx')
              else if m = 1 then (if idx'.2.1 = i then U idx' + (-a) * U (idx'.1, 0, idx'.2.2) else U idx')
              else (if idx'.2.2 = i then U idx' + (-a) * U (idx'.1, idx'.2.1, 0) else U idx')
            if m = 0 then (if idx.1 = i then V idx + a * V (0, idx.2.1, idx.2.2) else V idx)
            else if m = 1 then (if idx.2.1 = i then V idx + a * V (idx.1, 0, idx.2.2) else V idx)
            else (if idx.2.2 = i then V idx + a * V (idx.1, idx.2.1, 0) else V idx)) := by
        funext idx
        rw [hstepFn]
        simp only [hstepFn]
      rw [h1]
      exact stepFn_cancel m i hi a U
    change stepFn (0, 1, T0 (1, 0, 0)) (stepFn (0, 2, T0 (2, 0, 0)) (stepFn (0, 3, T0 (3, 0, 0))
      (stepFn (1, 1, T0 (0, 1, 0)) (stepFn (1, 2, T0 (0, 2, 0)) (stepFn (1, 3, T0 (0, 3, 0))
      (stepFn (2, 1, T0 (0, 0, 1)) (stepFn (2, 2, T0 (0, 0, 2)) (stepFn (2, 3, T0 (0, 0, 3))
      (stepFn (2, 3, -T0 (0, 0, 3)) (stepFn (2, 2, -T0 (0, 0, 2)) (stepFn (2, 1, -T0 (0, 0, 1))
      (stepFn (1, 3, -T0 (0, 3, 0)) (stepFn (1, 2, -T0 (0, 2, 0)) (stepFn (1, 1, -T0 (0, 1, 0))
      (stepFn (0, 3, -T0 (3, 0, 0)) (stepFn (0, 2, -T0 (2, 0, 0)) (stepFn (0, 1, -T0 (1, 0, 0))
      T0))))))))))))))))) = T0
    rw [hstep 2 3 (by decide)]
    rw [hstep 2 2 (by decide)]
    rw [hstep 2 1 (by decide)]
    rw [hstep 1 3 (by decide)]
    rw [hstep 1 2 (by decide)]
    rw [hstep 1 1 (by decide)]
    rw [hstep 0 3 (by decide)]
    rw [hstep 0 2 (by decide)]
    rw [hstep 0 1 (by decide)]

/-! ### Part 5: Reduction Hypotheses and Main Theorem -/

/-- H1: Ideal equality on the 54-variable unipotently centered cumulant slice
(setting `x_{0,0,0} = 1` and the 9 axis variables `x_{a,0,0}, x_{0,b,0}, x_{0,0,c} = 0`). -/
def H1 : Prop :=
  Ideal.map
    (MvPolynomial.aeval (fun idx : TensorIdx =>
      if idx = (0, 0, 0) then (1 : MvPolynomial TensorIdx ℂ)
      else if (idx.1 = 0 ∧ idx.2.1 = 0) ∨ (idx.1 = 0 ∧ idx.2.2 = 0) ∨ (idx.2.1 = 0 ∧ idx.2.2 = 0) then 0
      else MvPolynomial.X idx))
    salmonIdeal =
  Ideal.map
    (MvPolynomial.aeval (fun idx : TensorIdx =>
      if idx = (0, 0, 0) then (1 : MvPolynomial TensorIdx ℂ)
      else if (idx.1 = 0 ∧ idx.2.1 = 0) ∨ (idx.1 = 0 ∧ idx.2.2 = 0) ∨ (idx.2.1 = 0 ∧ idx.2.2 = 0) then 0
      else MvPolynomial.X idx))
    (Ideal.span salmonLowDegGenerators)

/-- H2: Cone-vertex saturation of the low-degree Salmon ideal (equivalently `J : m^∞ = J`). -/
def H2 : Prop :=
  ∀ P : MvPolynomial TensorIdx ℂ,
    (∀ idx : TensorIdx, ∃ k : ℕ,
      (MvPolynomial.X idx) ^ k * P ∈ Ideal.span salmonLowDegGenerators) →
    P ∈ Ideal.span salmonLowDegGenerators

theorem main : H1 → H2 → type_of% @OMA.S_mo_350311.main := by
  intro h1 h2
  apply le_antisymm
  · have hloc0 : ∀ P ∈ salmonIdeal,
        ∃ k : ℕ, (MvPolynomial.X ((0, 0, 0) : TensorIdx)) ^ k * P ∈ Ideal.span salmonLowDegGenerators := by
      let x0 : MvPolynomial TensorIdx ℂ := MvPolynomial.X (0, 0, 0)
      let L := Localization.Away x0
      let ι : MvPolynomial TensorIdx ℂ →+* L := algebraMap (MvPolynomial TensorIdx ℂ) L
      have hu : IsUnit (ι x0) := IsLocalization.Away.algebraMap_isUnit x0
      let inv0 : L := ↑(hu.unit⁻¹)
      have hinv0_mul : inv0 * ι x0 = 1 := hu.unit.inv_val
      have hmul_inv0 : ι x0 * inv0 = 1 := hu.unit.val_inv
      let T0 : TensorIdx → L := fun idx => inv0 * ι (MvPolynomial.X idx)
      let stepFn : (Fin 3 × Fin 4 × L) → (TensorIdx → L) → (TensorIdx → L) :=
        fun e U idx =>
          if e.1 = 0 then (if idx.1 = e.2.1 then U idx + e.2.2 * U (0, idx.2.1, idx.2.2) else U idx)
          else if e.1 = 1 then (if idx.2.1 = e.2.1 then U idx + e.2.2 * U (idx.1, 0, idx.2.2) else U idx)
          else (if idx.2.2 = e.2.1 then U idx + e.2.2 * U (idx.1, idx.2.1, 0) else U idx)
      let l_center : List (Fin 3 × Fin 4 × L) :=
        [ (2, 3, -T0 (0, 0, 3)), (2, 2, -T0 (0, 0, 2)), (2, 1, -T0 (0, 0, 1)),
          (1, 3, -T0 (0, 3, 0)), (1, 2, -T0 (0, 2, 0)), (1, 1, -T0 (0, 1, 0)),
          (0, 3, -T0 (3, 0, 0)), (0, 2, -T0 (2, 0, 0)), (0, 1, -T0 (1, 0, 0)) ]
      let l_uncenter : List (Fin 3 × Fin 4 × L) :=
        [ (0, 1, T0 (1, 0, 0)), (0, 2, T0 (2, 0, 0)), (0, 3, T0 (3, 0, 0)),
          (1, 1, T0 (0, 1, 0)), (1, 2, T0 (0, 2, 0)), (1, 3, T0 (0, 3, 0)),
          (2, 1, T0 (0, 0, 1)), (2, 2, T0 (0, 0, 2)), (2, 3, T0 (0, 0, 3)) ]
      let Tstar : TensorIdx → L := l_center.foldr stepFn T0
      obtain ⟨hTstar_000, hTstar_axis, hcancel⟩ :=
        center_uncenter_props stepFn (fun _ _ _ => rfl) T0 hinv0_mul
      have hT0_J : ∀ Q ∈ Ideal.span salmonLowDegGenerators,
          MvPolynomial.aeval T0 Q ∈ Ideal.map ι (Ideal.span salmonLowDegGenerators) := by
        intro Q hQ
        refine Submodule.span_induction ?_ ?_ ?_ ?_ hQ
        · intro G hG
          have hmem : ∀ d : ℕ, G.IsHomogeneous d →
              MvPolynomial.aeval T0 G ∈ Ideal.map ι (Ideal.span salmonLowDegGenerators) := by
            intro d hd
            have h1 : MvPolynomial.aeval T0 G = inv0 ^ d * MvPolynomial.aeval (fun idx => ι (MvPolynomial.X idx)) G :=
              aeval_smul_hom inv0 (fun idx => ι (MvPolynomial.X idx)) hd
            have h2 : MvPolynomial.aeval (fun idx => ι (MvPolynomial.X idx)) G = ι G := by
              have hcomp := ringHom_comp_aeval ι (fun c => rfl) MvPolynomial.X G
              simpa [MvPolynomial.aeval_X_left] using hcomp.symm
            rw [h1, h2]
            exact Ideal.mul_mem_left _ _ (Ideal.mem_map_of_mem ι (Ideal.subset_span hG))
          rcases hG.2 with h5 | h6 | h9
          · exact hmem 5 h5
          · exact hmem 6 h6
          · exact hmem 9 h9
        · simp [map_zero]
        · intro x y _ _ hx hy
          rw [map_add]
          exact Ideal.add_mem _ hx hy
        · intro a x _ hx
          rw [smul_eq_mul, map_mul]
          exact Ideal.mul_mem_left _ _ hx
      have hTstar_J : ∀ Q ∈ Ideal.span salmonLowDegGenerators,
          MvPolynomial.aeval Tstar Q ∈ Ideal.map ι (Ideal.span salmonLowDegGenerators) :=
        aeval_transv_list (Ideal.span salmonLowDegGenerators)
          (Ideal.map ι (Ideal.span salmonLowDegGenerators))
          (fun m i t Q hQ => transv_mem_J m i t hQ) l_center T0 hT0_J
      have hTstar_I : ∀ Q ∈ salmonIdeal,
          MvPolynomial.aeval Tstar Q ∈ Ideal.map ι (Ideal.span salmonLowDegGenerators) := by
        intro Q hQ
        let φ : MvPolynomial TensorIdx ℂ →ₐ[ℂ] MvPolynomial TensorIdx ℂ :=
          MvPolynomial.aeval (fun idx : TensorIdx =>
            if idx = (0, 0, 0) then (1 : MvPolynomial TensorIdx ℂ)
            else if (idx.1 = 0 ∧ idx.2.1 = 0) ∨ (idx.1 = 0 ∧ idx.2.2 = 0) ∨ (idx.2.1 = 0 ∧ idx.2.2 = 0) then 0
            else MvPolynomial.X idx)
        have hcomp_eq : ∀ R : MvPolynomial TensorIdx ℂ,
            MvPolynomial.aeval (R := ℂ) Tstar (φ R) = MvPolynomial.aeval (R := ℂ) Tstar R := by
          intro R
          have hcomp := ringHom_comp_aeval (MvPolynomial.aeval (R := ℂ) Tstar).toRingHom
            (fun c => by
              change MvPolynomial.aeval (R := ℂ) Tstar (MvPolynomial.C c) = algebraMap ℂ L c
              simp)
            (fun idx : TensorIdx =>
              if idx = (0, 0, 0) then (1 : MvPolynomial TensorIdx ℂ)
              else if (idx.1 = 0 ∧ idx.2.1 = 0) ∨ (idx.1 = 0 ∧ idx.2.2 = 0) ∨ (idx.2.1 = 0 ∧ idx.2.2 = 0) then 0
              else MvPolynomial.X idx) R
          change (MvPolynomial.aeval (R := ℂ) Tstar).toRingHom (φ R) = _
          rw [hcomp]
          congr 1
          congr 1
          funext idx
          split_ifs with h0 hax
          · subst h0
            rw [map_one]
            exact hTstar_000.symm
          · rw [map_zero]
            exact (hTstar_axis idx h0 hax).symm
          · simp
        have hφQ : φ Q ∈ Ideal.map φ (Ideal.span salmonLowDegGenerators) := by
          rw [← h1]
          exact Ideal.mem_map_of_mem φ hQ
        have hmap_le : Ideal.map (MvPolynomial.aeval Tstar).toRingHom
            (Ideal.map φ.toRingHom (Ideal.span salmonLowDegGenerators)) ≤
            Ideal.map ι (Ideal.span salmonLowDegGenerators) := by
          rw [Ideal.map_map, Ideal.map_le_iff_le_comap]
          intro G hG
          change MvPolynomial.aeval Tstar (φ G) ∈ Ideal.map ι (Ideal.span salmonLowDegGenerators)
          rw [hcomp_eq G]
          exact hTstar_J G hG
        rw [← hcomp_eq Q]
        exact hmap_le (Ideal.mem_map_of_mem (MvPolynomial.aeval Tstar).toRingHom hφQ)
      have hT0_I : ∀ Q ∈ salmonIdeal,
          MvPolynomial.aeval T0 Q ∈ Ideal.map ι (Ideal.span salmonLowDegGenerators) := by
        intro Q hQ
        rw [← hcancel]
        exact aeval_transv_list salmonIdeal
          (Ideal.map ι (Ideal.span salmonLowDegGenerators))
          (fun m i t R hR => transv_mem_salmonIdeal m i t hR) l_uncenter Tstar hTstar_I Q hQ
      intro P hP
      have hιP : ι P ∈ Ideal.map ι (Ideal.span salmonLowDegGenerators) := by
        rw [← MvPolynomial.sum_homogeneousComponent P, map_sum]
        refine Ideal.sum_mem _ fun d _ => ?_
        let Pd := MvPolynomial.homogeneousComponent d P
        have hPd_mem : Pd ∈ salmonIdeal := homogeneousComponent_mem_salmonIdeal P hP d
        have hPd_hom : Pd.IsHomogeneous d := MvPolynomial.homogeneousComponent_isHomogeneous d P
        have h1 : MvPolynomial.aeval T0 Pd ∈ Ideal.map ι (Ideal.span salmonLowDegGenerators) :=
          hT0_I Pd hPd_mem
        have h2 : MvPolynomial.aeval T0 Pd = inv0 ^ d * ι Pd := by
          have ha := aeval_smul_hom inv0 (fun idx => ι (MvPolynomial.X idx)) hPd_hom
          have hb : MvPolynomial.aeval (fun idx => ι (MvPolynomial.X idx)) Pd = ι Pd := by
            have hcomp := ringHom_comp_aeval ι (fun c => rfl) MvPolynomial.X Pd
            simpa [MvPolynomial.aeval_X_left] using hcomp.symm
          rw [ha, hb]
        rw [h2] at h1
        have h3 : ι x0 ^ d * (inv0 ^ d * ι Pd) = ι Pd := by
          rw [← mul_assoc, ← mul_pow, hmul_inv0, one_pow, one_mul]
        rw [← h3]
        exact Ideal.mul_mem_left _ _ h1
      rw [IsLocalization.mem_map_algebraMap_iff (Submonoid.powers x0) L] at hιP
      rcases hιP with ⟨⟨⟨Q, hQ⟩, ⟨s, hs⟩⟩, hmul⟩
      rcases hs with ⟨k, hk⟩
      have heq_ι : ι (s * P) = ι Q := by
        have h1 : ι Q = ι s * ι P := by
          simpa [ι, mul_comm] using hmul.symm
        rw [map_mul, h1]
      have hdiff : ι (s * P) = ι Q := heq_ι
      rw [IsLocalization.eq_iff_exists (Submonoid.powers x0) L] at hdiff
      rcases hdiff with ⟨⟨s2, hs2⟩, hzero⟩
      rcases hs2 with ⟨k2, hk2⟩
      refine ⟨k2 + k, ?_⟩
      have heq : x0 ^ (k2 + k) * P = x0 ^ k2 * Q := by
        have h1 : s2 * (s * P) = s2 * Q := hzero
        rw [← hk2, ← hk] at h1
        simpa [pow_add, mul_assoc] using h1
      rw [heq]
      exact Ideal.mul_mem_left _ _ hQ
    intro P hP
    apply h2 P
    intro idx0
    let π : MvPolynomial TensorIdx ℂ →ₐ[ℂ] MvPolynomial TensorIdx ℂ :=
      MvPolynomial.aeval (fun idx : TensorIdx =>
        MvPolynomial.X (R := ℂ)
          (Equiv.swap 0 idx0.1 idx.1, Equiv.swap 0 idx0.2.1 idx.2.1, Equiv.swap 0 idx0.2.2 idx.2.2))
    have hπ_inv : ∀ Q : MvPolynomial TensorIdx ℂ, π (π Q) = Q := by
      intro Q
      have hcomp := ringHom_comp_aeval π.toRingHom (fun c => by simp)
        (fun idx : TensorIdx =>
          MvPolynomial.X (R := ℂ)
            (Equiv.swap 0 idx0.1 idx.1, Equiv.swap 0 idx0.2.1 idx.2.1, Equiv.swap 0 idx0.2.2 idx.2.2)) Q
      change π.toRingHom (π Q) = Q
      rw [hcomp]
      have hid : (fun idx : TensorIdx =>
          π.toRingHom (MvPolynomial.X (R := ℂ)
            (Equiv.swap 0 idx0.1 idx.1, Equiv.swap 0 idx0.2.1 idx.2.1, Equiv.swap 0 idx0.2.2 idx.2.2))) =
          MvPolynomial.X := by
        funext idx
        simp [π]
      rw [hid, MvPolynomial.aeval_X_left]
      rfl
    obtain ⟨k, hk⟩ := hloc0 (π P) (swap_mem_salmonIdeal idx0 hP)
    refine ⟨k, ?_⟩
    have hswap := swap_mem_J idx0 hk
    have hπx0 : π (MvPolynomial.X (0, 0, 0)) = MvPolynomial.X idx0 := by
      simp [π]
    have hres : π ((MvPolynomial.X (0, 0, 0)) ^ k * π P) = (MvPolynomial.X idx0) ^ k * P := by
      rw [map_mul, map_pow, hπx0, hπ_inv P]
    rw [← hres]
    exact hswap
  · exact Ideal.span_le.mpr fun P hP => hP.1

end OMA.R_mo_350311_R2
