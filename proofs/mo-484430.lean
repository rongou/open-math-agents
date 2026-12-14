import OMAStatements.S_mo_484430

open Polynomial

namespace OMA.P484430

open OMA.S_mo_484430

def comp (g : ℤ[X]) (d : ℕ) : Matrix (Fin d) (Fin d) ℤ :=
  fun i j => if j.val + 1 = d then -g.coeff i.val else if i.val = j.val + 1 then 1 else 0

noncomputable def toVec (g : ℤ[X]) (d : ℕ) : ℤ[X] →ₗ[ℤ] (Fin d → ℤ) :=
  LinearMap.pi (fun i : Fin d => (Polynomial.lcoeff ℤ (i : ℕ)) ∘ₗ Polynomial.modByMonicHom g)

theorem toVec_apply (g p : ℤ[X]) (d : ℕ) (i : Fin d) : toVec g d p i = (p %ₘ g).coeff i := rfl

theorem toVec_surj (g : ℤ[X]) (d : ℕ) (hg : g.Monic) (hd : g.natDegree = d) :
    Function.Surjective (toVec g d) := by
  intro v
  refine ⟨∑ i : Fin d, C (v i) * X ^ (i : ℕ), ?_⟩
  have hdeg : degree (∑ i : Fin d, C (v i) * X ^ (i : ℕ)) < degree g := by
    rw [degree_eq_natDegree hg.ne_zero, hd]
    exact degree_sum_fin_lt v
  funext k
  rw [toVec_apply, (modByMonic_eq_self_iff hg).mpr hdeg, finsetSum_coeff]
  simp [Fin.val_inj]

theorem toVec_eq_zero (g p : ℤ[X]) (d : ℕ) (hg : g.Monic) (hd : g.natDegree = d)
    (h : toVec g d p = 0) : g ∣ p := by
  rw [← modByMonic_eq_zero_iff_dvd hg]
  ext k
  rw [coeff_zero]
  by_cases hk : k < d
  · have := congrFun h ⟨k, hk⟩
    simpa [toVec_apply] using this
  · apply coeff_eq_zero_of_degree_lt
    have hlt : degree (p %ₘ g) < degree g := degree_modByMonic_lt p hg
    rw [degree_eq_natDegree hg.ne_zero, hd] at hlt
    exact lt_of_lt_of_le hlt (by exact_mod_cast (not_lt.mp hk))

theorem toVec_dvd (g p : ℤ[X]) (d : ℕ) (hg : g.Monic) (h : g ∣ p) : toVec g d p = 0 := by
  funext i
  rw [toVec_apply, (modByMonic_eq_zero_iff_dvd hg).mpr h]
  simp

theorem toVec_X_mul (g p : ℤ[X]) (d : ℕ) (hg : g.Monic) (hd : g.natDegree = d) (hd0 : 0 < d) :
    toVec g d (X * p) = (comp g d).mulVec (toVec g d p) := by
  classical
  let q := p %ₘ g
  have hgd : g.degree = (d : WithBot ℕ) := by
    rw [degree_eq_natDegree hg.ne_zero, hd]
  have hq : ∀ n : ℕ, d ≤ n → q.coeff n = 0 := by
    apply (degree_lt_iff_coeff_zero q d).mp
    exact hgd ▸ degree_modByMonic_lt p hg
  have hrem : (X * p) %ₘ g = (X * q) %ₘ g := by
    apply modByMonic_eq_of_dvd_sub hg
    refine ⟨X * (p /ₘ g), ?_⟩
    have hp := modByMonic_add_div p g
    change q + g * (p /ₘ g) = p at hp
    calc
      X * p - X * q = X * (q + g * (p /ₘ g)) - X * q := by rw [hp]
      _ = g * (X * (p /ₘ g)) := by ring
  have hdeg : (X * q - C (q.coeff (d - 1)) * g).degree < g.degree := by
    rw [hgd, degree_lt_iff_coeff_zero]
    intro n hn
    have hn0 : 0 < n := by omega
    obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
    rw [coeff_sub, coeff_X_mul, coeff_C_mul]
    by_cases hmd : m.succ = d
    · have hm : m = d - 1 := by omega
      rw [hmd, ← hd, hg.coeff_natDegree]
      simp [hd, hm]
    · have hqm : q.coeff m = 0 := hq m (by omega)
      have hgm : g.coeff (m + 1) = 0 := coeff_eq_zero_of_natDegree_lt (by omega)
      simp [hqm, hgm]
  have hrem' : (X * q) %ₘ g = X * q - C (q.coeff (d - 1)) * g :=
    (div_modByMonic_unique (C (q.coeff (d - 1))) _ hg ⟨by ring, hdeg⟩).2
  funext i
  rw [toVec_apply, hrem, hrem', coeff_sub, coeff_C_mul]
  have hxc : (X * q).coeff i.val = if i.val = 0 then 0 else q.coeff (i.val - 1) := by
    cases hi : i.val with
    | zero => simp
    | succ k => simp [coeff_X_mul]
  rw [hxc]
  let last : Fin d := ⟨d - 1, by omega⟩
  have hentry : ∀ j : Fin d,
      comp g d i j * q.coeff j.val =
        (if j = last then -g.coeff i.val * q.coeff (d - 1) else 0) +
        (if i.val = j.val + 1 then q.coeff j.val else 0) := by
    intro j
    have hj : j.val + 1 = d ↔ j = last := by
      constructor
      · intro h
        apply Fin.ext
        dsimp [last]
        omega
      · intro h
        subst j
        dsimp [last]
        omega
    by_cases h : j = last
    · subst j
      have hi : ¬ i.val = (d - 1) + 1 := by omega
      simp [comp, last, show i.val ≠ d by omega, show d - 1 + 1 = d by omega]
    · simp [comp, hj, h]
  change (if i.val = 0 then 0 else q.coeff (i.val - 1)) -
      q.coeff (d - 1) * g.coeff i.val =
      ∑ j : Fin d, comp g d i j * q.coeff j.val
  simp_rw [hentry]
  rw [Finset.sum_add_distrib]
  simp only [Finset.sum_ite_eq', Finset.mem_univ, if_true]
  have hshift : (∑ j : Fin d, if i.val = j.val + 1 then q.coeff j.val else 0) =
      if i.val = 0 then 0 else q.coeff (i.val - 1) := by
    by_cases hi : i.val = 0
    · simp [hi]
    · rw [if_neg hi]
      let prev : Fin d := ⟨i.val - 1, by omega⟩
      rw [Finset.sum_eq_single prev]
      · have hp : i.val = prev.val + 1 := by dsimp [prev]; omega
        rw [if_pos hp]
      · intro j hj hne
        have hne' : ¬ i.val = j.val + 1 := by
          intro h
          apply hne
          apply Fin.ext
          dsimp [prev]
          omega
        simp [hne']
      · simp
  rw [hshift]
  ring

theorem toVec_mul (g q p : ℤ[X]) (d : ℕ) (hg : g.Monic) (hd : g.natDegree = d) (hd0 : 0 < d) :
    toVec g d (q * p) = (aeval (comp g d) q).mulVec (toVec g d p) := by
  refine Polynomial.induction_on q ?_ ?_ ?_
  · intro a
    rw [aeval_C, Algebra.algebraMap_eq_smul_one, Matrix.smul_mulVec, Matrix.one_mulVec, C_mul',
      map_smul]
  · intro p1 p2 h1 h2
    rw [add_mul, map_add, h1, h2, map_add, Matrix.add_mulVec]
  · intro k a ih
    have e : C a * X ^ (k + 1) * p = X * (C a * X ^ k * p) := by ring
    rw [e, toVec_X_mul g _ d hg hd hd0, ih, Matrix.mulVec_mulVec]
    congr 1
    rw [show (C a * X ^ (k + 1) : ℤ[X]) = X * (C a * X ^ k) by ring,
      map_mul (aeval (comp g d)) X (C a * X ^ k), aeval_X]

theorem coker_equiv (g q : ℤ[X]) (d : ℕ) (hg : g.Monic) (hd : g.natDegree = d) (hd0 : 0 < d) :
    Nonempty (Cokernel (aeval (comp g d) q) ≃ₗ[ℤ]
      ℤ[X] ⧸ (Ideal.span ({g, q} : Set ℤ[X])).restrictScalars ℤ) := by
  let π : ℤ[X] →ₗ[ℤ] Cokernel (aeval (comp g d) q) :=
    (LinearMap.range (aeval (comp g d) q).mulVecLin).mkQ ∘ₗ toVec g d
  have hsurj : Function.Surjective π :=
    (Submodule.mkQ_surjective _).comp (toVec_surj g d hg hd)
  have hker : LinearMap.ker π = (Ideal.span ({g, q} : Set ℤ[X])).restrictScalars ℤ := by
    ext p
    simp only [π, LinearMap.mem_ker, LinearMap.coe_comp, Function.comp_apply, Submodule.mkQ_apply,
      Submodule.Quotient.mk_eq_zero, LinearMap.mem_range, Matrix.mulVecLin_apply,
      Submodule.restrictScalars_mem, Ideal.mem_span_pair]
    constructor
    · rintro ⟨v, hv⟩
      obtain ⟨s, rfl⟩ := toVec_surj g d hg hd v
      rw [← toVec_mul g q s d hg hd hd0] at hv
      have h0 : toVec g d (p - q * s) = 0 := by rw [map_sub, hv, sub_self]
      obtain ⟨t, ht⟩ := toVec_eq_zero g _ d hg hd h0
      exact ⟨t, s, by linear_combination (-1 : ℤ[X]) * ht⟩
    · rintro ⟨a, b, rfl⟩
      refine ⟨toVec g d b, ?_⟩
      rw [← toVec_mul g q b d hg hd hd0, map_add, toVec_dvd g (a * g) d hg (dvd_mul_left g a),
        zero_add, mul_comm]
  exact ⟨(π.quotKerEquivOfSurjective hsurj).symm.trans (Submodule.quotEquivOfEq _ _ hker)⟩

theorem shift_eq (n : ℕ) (hn : 0 < n) : shift n = comp (X ^ n - 1) n := by
  ext i j
  simp only [shift, comp]
  have hi := i.isLt
  have hj := j.isLt
  by_cases h : j.val + 1 = n
  · rw [if_pos h]
    have h' : (j.val + 1) % n = 0 := by rw [h, Nat.mod_self]
    rw [h']
    by_cases h0 : i.val = 0
    · simp [h0, coeff_one, coeff_X_pow, show (0 : ℕ) ≠ n by omega]
    · simp [h0, coeff_one, coeff_X_pow, show i.val ≠ n by omega]
  · rw [if_neg h]
    have h' : (j.val + 1) % n = j.val + 1 := Nat.mod_eq_of_lt (by omega)
    rw [h']

noncomputable def ftil (n : ℕ) (S : Finset ℕ) : ℤ[X] :=
  C (2 * (S.card : ℤ)) - ∑ j ∈ S, (X ^ j + X ^ (n - j))

theorem lap_eq (n : ℕ) (S : Finset ℕ) : laplacian n S = aeval (shift n) (ftil n S) := by
  unfold laplacian ftil
  rw [map_sub, aeval_C, Algebra.algebraMap_eq_smul_one, map_sum]
  simp only [map_add, aeval_X_pow]

theorem jump_monic (r : ℕ) (S : Finset ℕ) (hr : 0 < r) (hrS : r ∈ S)
    (hS : ∀ j ∈ S, 0 < j ∧ j ≤ r) :
    (jumpPolynomial r S).Monic ∧ (jumpPolynomial r S).natDegree = 2 * r := by
  classical
  have hdeg : (jumpPolynomial r S).natDegree ≤ 2 * r := by
    apply natDegree_le_iff_coeff_eq_zero.mpr
    intro n hn
    have hnr : n ≠ r := by omega
    simp only [jumpPolynomial, coeff_sub, finsetSum_coeff, coeff_add, coeff_C_mul,
      coeff_X_pow, if_neg hnr, mul_zero, sub_zero]
    apply Finset.sum_eq_zero
    intro j hj
    have hjr := (hS j hj).2
    have hplus : n ≠ r + j := by omega
    have hminus : n ≠ r - j := by omega
    simp [hplus, hminus]
  have hcoeff : (jumpPolynomial r S).coeff (2 * r) = 1 := by
    have hrr : 2 * r ≠ r := by omega
    simp only [jumpPolynomial, coeff_sub, finsetSum_coeff, coeff_add, coeff_C_mul,
      coeff_X_pow, if_neg hrr, mul_zero, sub_zero]
    rw [Finset.sum_eq_single r]
    · have hplus : 2 * r = r + r := by omega
      have hminus : 2 * r ≠ r - r := by omega
      simp only [if_pos hplus, if_neg hminus, add_zero]
    · intro j hj hjne
      have hjr := (hS j hj).2
      have hplus : 2 * r ≠ r + j := by omega
      have hminus : 2 * r ≠ r - j := by omega
      simp [hplus, hminus]
    · intro hnot
      exact (hnot hrS).elim
  exact ⟨monic_of_natDegree_le_of_coeff_eq_one (2 * r) hdeg hcoeff,
    natDegree_eq_of_le_of_coeff_ne_zero hdeg (by rw [hcoeff]; exact one_ne_zero)⟩

theorem span_eq (n r : ℕ) (S : Finset ℕ) (hrn : r ≤ n) (hS : ∀ j ∈ S, 0 < j ∧ j ≤ r) :
    Ideal.span ({X ^ n - 1, ftil n S} : Set ℤ[X]) =
      Ideal.span ({jumpPolynomial r S, X ^ n - 1} : Set ℤ[X]) := by
  have hfirst :
      (X : ℤ[X]) ^ r * (∑ j ∈ S, (X ^ j + X ^ (n - j))) =
        (∑ j ∈ S, (X ^ (r + j) + X ^ (r - j))) +
          (∑ j ∈ S, X ^ (r - j)) * (X ^ n - 1) := by
    have ht : ∀ j ∈ S,
        (X : ℤ[X]) ^ r * (X ^ j + X ^ (n - j)) =
          (X ^ (r + j) + X ^ (r - j)) + X ^ (r - j) * (X ^ n - 1) := by
      intro j hj
      have hjr := (hS j hj).2
      have hp : (X : ℤ[X]) ^ r * X ^ (n - j) = X ^ (r - j) * X ^ n := by
        rw [← pow_add, ← pow_add]
        congr 1
        omega
      rw [mul_add, hp, ← pow_add]
      ring
    simpa only [Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_mul, mul_add] using
      (Finset.sum_congr rfl ht)
  have hsecond :
      (X : ℤ[X]) ^ (n - r) * (∑ j ∈ S, (X ^ (r + j) + X ^ (r - j))) =
        (∑ j ∈ S, (X ^ j + X ^ (n - j))) +
          (∑ j ∈ S, X ^ j) * (X ^ n - 1) := by
    have ht : ∀ j ∈ S,
        (X : ℤ[X]) ^ (n - r) * (X ^ (r + j) + X ^ (r - j)) =
          (X ^ j + X ^ (n - j)) + X ^ j * (X ^ n - 1) := by
      intro j hj
      have hjr := (hS j hj).2
      have hp : (X : ℤ[X]) ^ (n - r) * X ^ (r + j) = X ^ j * X ^ n := by
        rw [← pow_add, ← pow_add]
        congr 1
        omega
      have hq : (X : ℤ[X]) ^ (n - r) * X ^ (r - j) = X ^ (n - j) := by
        rw [← pow_add]
        congr 1
        omega
      rw [mul_add, hp, hq]
      ring
    simpa only [Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_mul, mul_add] using
      (Finset.sum_congr rfl ht)
  have hp : (X : ℤ[X]) ^ (n - r) * X ^ r = X ^ n := by
    rw [← pow_add, Nat.sub_add_cancel hrn]
  have hJ : jumpPolynomial r S =
      (-(∑ j ∈ S, (X : ℤ[X]) ^ (r - j))) * (X ^ n - 1) +
        (-X ^ r) * ftil n S := by
    unfold jumpPolynomial ftil
    linear_combination -hfirst
  have hF : ftil n S =
      (-(X : ℤ[X]) ^ (n - r)) * jumpPolynomial r S +
        ((∑ j ∈ S, X ^ j) - C (2 * (S.card : ℤ))) * (X ^ n - 1) := by
    unfold jumpPolynomial ftil
    linear_combination hsecond - C (2 * (S.card : ℤ)) * hp
  apply le_antisymm
  · apply Ideal.span_le.mpr
    intro p hp
    rcases hp with hp | hp
    · subst p
      exact Ideal.subset_span (Set.mem_insert_of_mem _ (Set.mem_singleton _))
    · have he : p = ftil n S := Set.mem_singleton_iff.mp hp
      subst p
      apply Ideal.mem_span_pair.mpr
      exact ⟨-X ^ (n - r), (∑ j ∈ S, X ^ j) - C (2 * (S.card : ℤ)), hF.symm⟩
  · apply Ideal.span_le.mpr
    intro p hp
    rcases hp with hp | hp
    · subst p
      apply Ideal.mem_span_pair.mpr
      exact ⟨-(∑ j ∈ S, X ^ (r - j)), -X ^ r, hJ.symm⟩
    · have he : p = X ^ n - 1 := Set.mem_singleton_iff.mp hp
      subst p
      exact Ideal.subset_span (Set.mem_insert _ _)

theorem part1 (n r : ℕ) (S : Finset ℕ) (hr : 0 < r) (hn : 2 * r < n) (hrS : r ∈ S)
    (hS : ∀ j ∈ S, 0 < j ∧ j ≤ r) :
    Nonempty (Cokernel (laplacian n S) ≃ₗ[ℤ] Cokernel ((recurrenceMatrix r S) ^ n - 1)) := by
  have hn0 : 0 < n := by omega
  have hmon : (X ^ n - 1 : ℤ[X]).Monic := by
    simpa using monic_X_pow_sub_C (1 : ℤ) (n := n) (by omega)
  have hdeg : (X ^ n - 1 : ℤ[X]).natDegree = n := by
    simpa using natDegree_X_pow_sub_C (n := n) (r := (1 : ℤ))
  obtain ⟨hJ, hJd⟩ := jump_monic r S hr hrS hS
  obtain ⟨e1⟩ := coker_equiv (X ^ n - 1) (ftil n S) n hmon hdeg hn0
  obtain ⟨e2⟩ := coker_equiv (jumpPolynomial r S) (X ^ n - 1) (2 * r) hJ hJd (by omega)
  have h1 : laplacian n S = aeval (comp (X ^ n - 1) n) (ftil n S) := by
    rw [lap_eq, shift_eq n hn0]
  have h2 : (recurrenceMatrix r S) ^ n - 1 =
      aeval (comp (jumpPolynomial r S) (2 * r)) (X ^ n - 1 : ℤ[X]) := by
    have : recurrenceMatrix r S = comp (jumpPolynomial r S) (2 * r) := rfl
    rw [this]
    simp
  rw [h1, h2]
  exact ⟨e1.trans ((Submodule.quotEquivOfEq _ _ (by rw [span_eq n r S (by omega) hS])).trans e2.symm)⟩

theorem rec11_pow (n : ℕ) :
    (recurrenceMatrix 1 {1}) ^ n - 1 = !![-(n : ℤ), -(n : ℤ); (n : ℤ), (n : ℤ)] := by
  have hM : recurrenceMatrix 1 {1} = !![(0 : ℤ), -1; 1, 2] := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [recurrenceMatrix, jumpPolynomial, coeff_X_pow, coeff_C_mul, coeff_one]
  have hp : ∀ k : ℕ, (recurrenceMatrix 1 {1}) ^ k =
      !![1 - (k : ℤ), -(k : ℤ); (k : ℤ), 1 + (k : ℤ)] := by
    intro k
    induction k with
    | zero =>
      ext i j
      fin_cases i <;> fin_cases j <;> simp
    | succ k ih =>
      rw [pow_succ, ih, hM]
      ext i j
      fin_cases i <;> fin_cases j <;>
        simp [Matrix.mul_apply, Fin.sum_univ_two, Nat.cast_add, Nat.cast_one] <;> ring
  rw [hp]
  ext i j
  fin_cases i <;> fin_cases j <;> simp <;> ring

theorem coker_part2 (n : ℕ) (hn : 0 < n) :
    Nonempty (Cokernel (!![-(n : ℤ), -(n : ℤ); (n : ℤ), (n : ℤ)]) ≃ₗ[ℤ] (ℤ × ZMod n)) := by
  have : NeZero n := ⟨by omega⟩
  let φ : (Fin 2 → ℤ) →ₗ[ℤ] ℤ × ZMod n :=
    LinearMap.prod ((LinearMap.proj 0 : (Fin 2 → ℤ) →ₗ[ℤ] ℤ) + LinearMap.proj 1)
      ((Int.castAddHom (ZMod n)).toIntLinearMap ∘ₗ (LinearMap.proj 0 : (Fin 2 → ℤ) →ₗ[ℤ] ℤ))
  have hφ : ∀ v : Fin 2 → ℤ, φ v = (v 0 + v 1, ((v 0 : ℤ) : ZMod n)) := fun v => rfl
  have hsurj : Function.Surjective φ := by
    rintro ⟨a, k⟩
    refine ⟨![((k.val : ℕ) : ℤ), a - ((k.val : ℕ) : ℤ)], ?_⟩
    rw [hφ]
    simp
  have hker : LinearMap.range (Matrix.mulVecLin !![-(n : ℤ), -(n : ℤ); (n : ℤ), (n : ℤ)]) =
      LinearMap.ker φ := by
    ext v
    rw [LinearMap.mem_ker, hφ, LinearMap.mem_range]
    simp only [Matrix.mulVecLin_apply, Prod.mk_eq_zero, ZMod.intCast_zmod_eq_zero_iff_dvd]
    constructor
    · rintro ⟨w, rfl⟩
      simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]
      constructor
      · ring
      · exact ⟨-(w 0 + w 1), by ring⟩
    · rintro ⟨h1, ⟨t, ht⟩⟩
      refine ⟨![-t, 0], ?_⟩
      funext i
      fin_cases i
      · simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two, ht]
      · simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]
        linear_combination ht - h1
  exact ⟨(Submodule.quotEquivOfEq _ _ hker).trans (φ.quotKerEquivOfSurjective hsurj)⟩

theorem part2 (n : ℕ) (hn : 3 ≤ n) :
    Nonempty (Cokernel (laplacian n {1}) ≃ₗ[ℤ] (ℤ × ZMod n)) := by
  obtain ⟨e⟩ := part1 n 1 {1} one_pos (by omega) (Finset.mem_singleton_self 1)
    (by intro j hj; simp at hj; omega)
  rw [rec11_pow] at e
  obtain ⟨e'⟩ := coker_part2 n (by omega)
  exact ⟨e.trans e'⟩

end OMA.P484430

theorem OMA.solution : type_of% @OMA.S_mo_484430.main := by
  exact ⟨fun n r S hr hn hrS hS => OMA.P484430.part1 n r S hr hn hrS hS,
    fun n hn => OMA.P484430.part2 n hn⟩
