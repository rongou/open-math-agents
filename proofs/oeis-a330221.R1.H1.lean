import OMAReductions.R_oeis_a330221_R1

-- Step oeis-a330221.R1.H1: hypothesis H1 of reduction oeis-a330221.R1
-- Credit: @op200

open scoped Matrix NumberField nonZeroDivisors
open Module Polynomial UniqueFactorizationMonoid



private theorem trace_sq {R : Type*} [CommRing R] (A : Matrix (Fin 2) (Fin 2) R) :
    (A ^ 2).trace = A.trace ^ 2 - 2 * A.det := by
  simp [pow_two, Matrix.trace, Matrix.diag, Matrix.mul_apply, Fin.sum_univ_two,
    Matrix.det_fin_two]
  ring

private theorem discr_one_element {R S : Type*} [CommRing R] [CommRing S] [Algebra R S]
    (b : Basis (Fin 2) R S) (x : S) :
    Algebra.discr R (![1, x] : Fin 2 → S) =
      (Algebra.trace R S x) ^ 2 - 4 * Algebra.norm R x := by
  have hone : Algebra.trace R S 1 = 2 := by
    simpa [two_nsmul] using Algebra.trace_algebraMap_of_basis b (1 : R)
  have htrace : Algebra.trace R S (x * x) =
      (Algebra.trace R S x) ^ 2 - 2 * Algebra.norm R x := by
    simp only [Algebra.trace_eq_matrix_trace b, Algebra.norm_eq_matrix_det b, map_mul]
    simpa only [pow_two] using trace_sq (Algebra.leftMulMatrix b x)
  rw [Algebra.discr_def, Matrix.det_fin_two]
  simp [Algebra.traceMatrix_apply, Algebra.traceForm_apply, hone, htrace]
  ring

private theorem quadratic_relation {S : Type*} [CommRing S] (b : Basis (Fin 2) ℤ S) (x : S) :
    x ^ 2 - (Algebra.trace ℤ S x : S) * x + (Algebra.norm ℤ x : S) = 0 := by
  let _ : Module.Free ℤ S := Module.Free.of_basis b
  let _ : Module.Finite ℤ S := Module.Finite.of_basis b
  have h := Algebra.aeval_self_charpoly_lmul (R := ℤ) x
  rw [← LinearMap.charpoly_toMatrix (Algebra.lmul ℤ S x) b, ← Algebra.leftMulMatrix_apply b,
    Matrix.charpoly_fin_two, ← Algebra.trace_eq_matrix_trace b,
    ← Algebra.norm_eq_matrix_det b] at h
  simpa only [map_add, map_sub, map_mul, map_pow, Polynomial.aeval_X, Polynomial.aeval_C,
    eq_intCast (algebraMap ℤ S)] using h

/-- The ring of integers of a quadratic number field has a `ℤ`-basis whose first
element is `1`. -/
private theorem exists_basis_one (K : Type) [Field K] [NumberField K]
    (hdeg : Module.finrank ℚ K = 2) :
    ∃ b : Basis (Fin 2) ℤ (𝓞 K), b 0 = 1 := by
  classical
  let b₀ := NumberField.RingOfIntegers.basis K
  have hcard : Fintype.card (Module.Free.ChooseBasisIndex ℤ (𝓞 K)) = 2 := by
    rw [← Module.finrank_eq_card_basis b₀, NumberField.RingOfIntegers.rank, hdeg]
  let b : Basis (Fin 2) ℤ (𝓞 K) := b₀.reindex (Fintype.equivFinOfCardEq hcard)
  set a : ℤ := b.repr 1 0 with ha
  set c : ℤ := b.repr 1 1 with hc
  have hrepr : a • b 0 + c • b 1 = 1 := by
    have h := b.sum_repr (1 : 𝓞 K)
    rw [Fin.sum_univ_two] at h
    simpa [ha, hc] using h
  have hrepr' : (a : 𝓞 K) * b 0 + (c : 𝓞 K) * b 1 = 1 := by
    rw [← hrepr]
    simp only [zsmul_eq_mul]
  set g : ℕ := Int.gcd a c with hg_def
  have hgdvd_a : (g : ℤ) ∣ a := by
    have h := Int.gcd_dvd_left a c
    rwa [← hg_def] at h
  have hgdvd_c : (g : ℤ) ∣ c := by
    have h := Int.gcd_dvd_right a c
    rwa [← hg_def] at h
  obtain ⟨a', ha'⟩ := hgdvd_a
  obtain ⟨c', hc'⟩ := hgdvd_c
  have hdvd : (g : 𝓞 K) ∣ 1 := by
    refine ⟨(a' : 𝓞 K) * b 0 + (c' : 𝓞 K) * b 1, ?_⟩
    rw [← hrepr', ha', hc']
    push_cast
    ring
  obtain ⟨y, hy⟩ := hdvd
  have hnormy : (g : ℤ) ^ 2 * Algebra.norm ℤ y = 1 := by
    have h := congrArg (Algebra.norm ℤ) hy
    rw [map_one, map_mul, Algebra.norm_natCast, NumberField.RingOfIntegers.rank, hdeg] at h
    simpa using h.symm
  have hg2 : (g : ℤ) ^ 2 = 1 := by
    rcases Int.mul_eq_one_iff_eq_one_or_neg_one.mp hnormy with ⟨h, -⟩ | ⟨h, -⟩
    · exact h
    · nlinarith only [h, sq_nonneg ((g : ℤ))]
  have hg : (g : ℤ) = 1 := by
    have hnn : (0 : ℤ) ≤ (g : ℤ) := by positivity
    nlinarith only [hg2, hnn]
  have hgcd : Int.gcd a c = 1 := by
    rw [← hg_def]
    exact_mod_cast hg
  have hbez : a * Int.gcdA a c + c * Int.gcdB a c = 1 := by
    have h := Int.gcd_eq_gcd_ab a c
    rw [hgcd] at h
    simpa using h.symm
  let A : Matrix (Fin 2) (Fin 2) ℤ := !![a, -(Int.gcdB a c); c, Int.gcdA a c]
  have hAdet : A.det = 1 := by
    rw [Matrix.det_fin_two]
    have h00 : A 0 0 = a := rfl
    have h01 : A 0 1 = -(Int.gcdB a c) := rfl
    have h10 : A 1 0 = c := rfl
    have h11 : A 1 1 = Int.gcdA a c := rfl
    rw [h00, h01, h10, h11]
    linarith only [hbez]
  refine ⟨b.map (Matrix.toLinearEquiv b A (by rw [hAdet]; exact isUnit_one)), ?_⟩
  rw [Basis.map_apply, Matrix.toLinearEquiv_apply, Matrix.toLin_self, Fin.sum_univ_two]
  simpa [A] using hrepr

set_option maxRecDepth 10000 in
theorem OMA.solution : OMA.R_oeis_a330221_R1.H1 := by
  intro K _ _ hdeg hD p hp hsplit
  classical
  haveI : Fact p.Prime := ⟨hp⟩
  obtain ⟨b, hb0⟩ := exists_basis_one K hdeg
  set ω : 𝓞 K := b 1 with hω
  have hb1 : b 1 = ω := hω.symm
  set t : ℤ := Algebra.trace ℤ (𝓞 K) ω with ht
  set n : ℤ := Algebra.norm ℤ ω with hn
  have hrel : ω ^ 2 - (t : 𝓞 K) * ω + (n : 𝓞 K) = 0 := by
    simpa only [ht, hn] using quadratic_relation b ω
  have hdiscr : NumberField.discr K = t ^ 2 - 4 * n := by
    rw [← NumberField.discr_eq_discr K b]
    have hfun : (⇑b : Fin 2 → 𝓞 K) = ![1, ω] := by
      funext i
      fin_cases i
      · simpa using hb0
      · simp [hb1]
    rw [hfun, discr_one_element b ω]
  have hminpoly : minpoly ℤ ω = X ^ 2 - C t * X + C n := by
    have hmonic : (X ^ 2 - C t * X + C n : ℤ[X]).Monic := by
      have h : (X ^ 2 - C t * X + C n : ℤ[X]) = X ^ 2 - (C t * X - C n) := by ring
      rw [h]
      exact Polynomial.monic_X_pow_sub (by compute_degree!)
    have haeval : aeval ω (X ^ 2 - C t * X + C n) = 0 := by
      have h : aeval ω (X ^ 2 - C t * X + C n : ℤ[X]) =
          ω ^ 2 - (t : 𝓞 K) * ω + (n : 𝓞 K) := by
        simp
      rw [h, hrel]
    have hdeg2 : (X ^ 2 - C t * X + C n : ℤ[X]).degree = (2 : ℕ) := by
      compute_degree!
    have hind : LinearIndependent ℤ (fun i : Fin 2 => ω ^ (i : ℕ)) := by
      have hfun : (fun i : Fin 2 => ω ^ (i : ℕ)) = (fun i : Fin 2 => b i) := by
        funext i
        fin_cases i
        · simpa using hb0.symm
        · simp [hb1]
      rw [hfun]
      exact b.linearIndependent
    exact minpoly.eq_of_linearIndependent ℤ ω hmonic haeval 2 hdeg2 hind
  have htop : Algebra.adjoin ℤ ({ω} : Set (𝓞 K)) = ⊤ := by
    rw [eq_top_iff]
    intro x _
    have hx : x = (b.repr x 0) • (b 0) + (b.repr x 1) • (b 1) := by
      have h := b.sum_repr x
      rw [Fin.sum_univ_two] at h
      exact h.symm
    rw [hx, hb0, hb1]
    refine add_mem ?_ ?_
    · rw [← Algebra.algebraMap_eq_smul_one]
      exact Subalgebra.algebraMap_mem _ _
    · rw [zsmul_eq_mul]
      exact mul_mem (Subalgebra.algebraMap_mem _ _)
        (Algebra.subset_adjoin (Set.mem_singleton ω))
  have hexp : RingOfIntegers.exponent ω = 1 := RingOfIntegers.exponent_eq_one_iff.mpr htop
  have hnotdvd : ¬ p ∣ RingOfIntegers.exponent ω := by
    rw [hexp]
    exact fun h => hp.ne_one (Nat.dvd_one.mp h)
  have hroot : ∃ a b : ZMod p, a ≠ b ∧ a + b = (t : ZMod p) ∧ a * b = (n : ZMod p) := by
    by_cases hp2 : p = 2
    · subst hp2
      have hD8 : NumberField.discr K % 8 = 1 := by
        simpa [OMA.S_oeis_a330221.Splits] using hsplit
      obtain ⟨q, hq⟩ : ∃ q : ℤ, NumberField.discr K = 8 * q + 1 := by
        refine ⟨NumberField.discr K / 8, ?_⟩
        omega
      have ht2 : t ^ 2 = NumberField.discr K + 4 * n := by
        rw [hdiscr]; ring
      have htodd : Odd t := by
        rcases Int.even_or_odd t with hev | hod
        · obtain ⟨k, hk⟩ := hev
          rw [hk, hq] at ht2
          have h4 : (k + k) ^ 2 = 4 * (k * k) := by ring
          rw [h4] at ht2
          omega
        · exact hod
      obtain ⟨k, hk⟩ := htodd
      have hn_even : Even n := by
        rw [hk, hq] at ht2
        have h4 : (2 * k + 1) ^ 2 = 4 * (k ^ 2 + k) + 1 := by ring
        rw [h4] at ht2
        have hk2 : Even (k ^ 2 + k) := by
          rcases Int.even_or_odd k with ⟨j, hj⟩ | ⟨j, hj⟩
          · subst hj
            exact ⟨2 * j ^ 2 + j, by ring⟩
          · subst hj
            exact ⟨2 * j ^ 2 + 3 * j + 1, by ring⟩
        obtain ⟨s, hs⟩ := hk2
        exact ⟨s - q, by omega⟩
      have ht1 : (t : ZMod 2) = 1 := by
        rw [hk]
        push_cast
        rw [show (2 : ZMod 2) = 0 from CharP.cast_eq_zero (ZMod 2) 2, zero_mul, zero_add]
      have hn0 : (n : ZMod 2) = 0 := by
        obtain ⟨c, hc⟩ := hn_even
        rw [hc]
        push_cast
        rw [← two_mul, show (2 : ZMod 2) = 0 from CharP.cast_eq_zero (ZMod 2) 2, zero_mul]
      refine ⟨0, 1, by norm_num, ?_, ?_⟩
      · rw [zero_add]
        exact ht1.symm
      · rw [zero_mul]
        exact hn0.symm
    · have hsplit' : ∃ x : ZMod p, x ≠ 0 ∧ x ^ 2 = (NumberField.discr K : ZMod p) := by
        simpa [OMA.S_oeis_a330221.Splits, hp2] using hsplit
      obtain ⟨x, hx0, hx2⟩ := hsplit'
      have h2ne : (2 : ZMod p) ≠ 0 := by
        intro h
        have hdvd : p ∣ 2 := (CharP.cast_eq_zero_iff (ZMod p) p 2).mp h
        have hle : p ≤ 2 := Nat.le_of_dvd (by norm_num) hdvd
        have h2 := hp.two_le
        omega
      have hDt : (NumberField.discr K : ZMod p) = (t : ZMod p) ^ 2 - 4 * (n : ZMod p) := by
        rw [hdiscr]
        push_cast
        ring
      refine ⟨((t : ZMod p) + x) / 2, ((t : ZMod p) - x) / 2, ?_, ?_, ?_⟩
      · intro h
        apply hx0
        have hsub : ((t : ZMod p) + x) / 2 - ((t : ZMod p) - x) / 2 = x := by
          field_simp
          ring
        rw [← hsub, h, sub_self]
      · have hsum : ((t : ZMod p) + x) / 2 + ((t : ZMod p) - x) / 2 = (t : ZMod p) := by
          field_simp
          ring
        exact hsum
      · have hxy : ((t : ZMod p) + x) * ((t : ZMod p) - x) = 4 * (n : ZMod p) := by
          linear_combination -hx2 - hDt
        have hmul : ((t : ZMod p) + x) / 2 * (((t : ZMod p) - x) / 2) = (n : ZMod p) := by
          field_simp
          linear_combination hxy
        exact hmul
  obtain ⟨α, β, hαβ, hsum, hmul⟩ := hroot
  have hfbar : (minpoly ℤ ω).map (Int.castRingHom (ZMod p)) = (X - C α) * (X - C β) := by
    have hexpand : (X - C α) * (X - C β) = X ^ 2 - C (α + β) * X + C (α * β) := by
      rw [Polynomial.C_add, Polynomial.C_mul]
      ring
    rw [hexpand, hsum, hmul, hminpoly]
    simp
  have hmemα : (X - C α) ∈ RingOfIntegers.monicFactorsMod ω p := by
    have hαm : (X - C α : (ZMod p)[X]).Monic := monic_X_sub_C α
    have hβm : (X - C β : (ZMod p)[X]).Monic := monic_X_sub_C β
    have hαi : Irreducible (X - C α : (ZMod p)[X]) :=
      Polynomial.Monic.irreducible_of_degree_eq_one (degree_X_sub_C α) hαm
    have hβi : Irreducible (X - C β : (ZMod p)[X]) :=
      Polynomial.Monic.irreducible_of_degree_eq_one (degree_X_sub_C β) hβm
    show (X - C α) ∈
      (normalizedFactors ((minpoly ℤ ω).map (Int.castRingHom (ZMod p)))).toFinset
    rw [hfbar, normalizedFactors_mul hαm.ne_zero hβm.ne_zero,
      normalizedFactors_irreducible hαi, normalizedFactors_irreducible hβi,
      hαm.normalize_eq_self, hβm.normalize_eq_self]
    simp
  have hmemβ : (X - C β) ∈ RingOfIntegers.monicFactorsMod ω p := by
    have hαm : (X - C α : (ZMod p)[X]).Monic := monic_X_sub_C α
    have hβm : (X - C β : (ZMod p)[X]).Monic := monic_X_sub_C β
    have hαi : Irreducible (X - C α : (ZMod p)[X]) :=
      Polynomial.Monic.irreducible_of_degree_eq_one (degree_X_sub_C α) hαm
    have hβi : Irreducible (X - C β : (ZMod p)[X]) :=
      Polynomial.Monic.irreducible_of_degree_eq_one (degree_X_sub_C β) hβm
    show (X - C β) ∈
      (normalizedFactors ((minpoly ℤ ω).map (Int.castRingHom (ZMod p)))).toFinset
    rw [hfbar, normalizedFactors_mul hαm.ne_zero hβm.ne_zero,
      normalizedFactors_irreducible hαi, normalizedFactors_irreducible hβi,
      hαm.normalize_eq_self, hβm.normalize_eq_self]
    simp
  let e := NumberField.Ideal.primesOverSpanEquivMonicFactorsMod (K := K) (θ := ω) (p := p) hnotdvd
  let Pα : ↑((Ideal.span ({(p : ℤ)} : Set ℤ)).primesOver (𝓞 K)) := e.symm ⟨X - C α, hmemα⟩
  let Pβ : ↑((Ideal.span ({(p : ℤ)} : Set ℤ)).primesOver (𝓞 K)) := e.symm ⟨X - C β, hmemβ⟩
  haveI hmax : (Ideal.span ({(p : ℤ)} : Set ℤ)).IsMaximal := Int.ideal_span_isMaximal_of_prime p
  have hPαprime : Pα.1.IsPrime := Ideal.primesOver.isPrime _ Pα
  have hPβprime : Pβ.1.IsPrime := Ideal.primesOver.isPrime _ Pβ
  have hPαmax : Pα.1.IsMaximal := Ideal.primesOver.isMaximal Pα
  have hPβmax : Pβ.1.IsMaximal := Ideal.primesOver.isMaximal Pβ
  have hPβlies : Pβ.1.LiesOver (Ideal.span ({(p : ℤ)} : Set ℤ)) :=
    Ideal.primesOver.liesOver _ Pβ
  have hPαnorm : Pα.1.absNorm = p := by
    have hdeg : Pα.1.inertiaDeg ℤ = 1 := by
      have h := NumberField.Ideal.inertiaDeg_primesOverSpanEquivMonicFactorsMod_symm_apply'
        (K := K) (θ := ω) (p := p) hnotdvd (Q := X - C α) hmemα
      rw [h, natDegree_X_sub_C]
    rw [← Ideal.pow_inertiaDeg p Pα.1, hdeg, pow_one]
  have hnotle : ¬ Pα.1 ^ 2 ≤ Ideal.span ({(p : 𝓞 K)} : Set (𝓞 K)) := by
    intro hle
    have hp_in : (p : 𝓞 K) ∈ Pβ.1 := by
      have h1 : (p : ℤ) ∈ Ideal.span ({(p : ℤ)} : Set ℤ) := Ideal.subset_span (Set.mem_singleton _)
      rw [hPβlies.over] at h1
      rw [Ideal.mem_under] at h1
      simpa using h1
    have hspan : Ideal.span ({(p : 𝓞 K)} : Set (𝓞 K)) ≤ Pβ.1 := by
      rw [Ideal.span_le]
      intro x hx
      rw [Set.mem_singleton_iff] at hx
      subst hx
      exact hp_in
    have hleβ : Pα.1 ^ 2 ≤ Pβ.1 := le_trans hle hspan
    have hle' : Pα.1 ≤ Pβ.1 := by
      intro y hy
      exact hPβprime.mem_of_pow_mem 2 (hleβ (Ideal.pow_mem_pow hy 2))
    have hEq : Pα.1 = Pβ.1 := hPαmax.eq_of_le hPβmax.ne_top hle'
    have hne : Pα ≠ Pβ := by
      intro h
      have h3 : (⟨X - C α, hmemα⟩ : ↥(RingOfIntegers.monicFactorsMod ω p)) =
          ⟨X - C β, hmemβ⟩ := e.symm.injective h
      apply hαβ
      have hval : (X - C α : (ZMod p)[X]) = X - C β := congrArg Subtype.val h3
      have h4 : -α = -β := by
        simpa using congrArg (Polynomial.eval (0 : ZMod p)) hval
      exact neg_inj.mp h4
    exact hne (Subtype.ext hEq)
  exact ⟨Pα.1, hPαprime, hPαnorm, hnotle⟩


