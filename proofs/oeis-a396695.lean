import OMAStatements.S_oeis_a396695

open OMA.S_oeis_a396695

open Matrix in
private lemma spec_eig {n : Type} [Fintype n] [DecidableEq n] (A : Matrix n n ℝ) (μ : ℝ)
    (h : μ ∈ spectrum ℝ A) : ∃ v : n → ℝ, v ≠ 0 ∧ A *ᵥ v = μ • v := by
  rw [← Matrix.spectrum_toEuclideanLin, ← Module.End.hasEigenvalue_iff_mem_spectrum] at h
  obtain ⟨x, hx⟩ := h.exists_hasEigenvector
  refine ⟨x.ofLp, ?_, ?_⟩
  · intro h0
    apply hx.2
    rw [← WithLp.toLp_ofLp 2 x, h0]
    rfl
  · have := hx.apply_eq_smul
    have h2 := congrArg WithLp.ofLp this
    simpa [Matrix.toEuclideanLin_apply] using h2

open Matrix in
private lemma dot_pos {n : Type} [Fintype n] (v : n → ℝ) (hv : v ≠ 0) : 0 < v ⬝ᵥ v := by
  have h1 : 0 ≤ v ⬝ᵥ v := by
    simp only [dotProduct]; exact Finset.sum_nonneg (fun i _ => mul_self_nonneg _)
  rcases h1.lt_or_eq with h | h
  · exact h
  · exfalso; exact hv ((dotProduct_self_eq_zero (v := v)).1 h.symm)

open Matrix in
private lemma spec_le {n : Type} [Fintype n] [DecidableEq n] (A : Matrix n n ℝ) (B : ℝ)
    (hB : ∀ v : n → ℝ, v ⬝ᵥ (A *ᵥ v) ≤ B * (v ⬝ᵥ v)) : ∀ μ ∈ spectrum ℝ A, μ ≤ B := by
  intro μ hμ
  obtain ⟨v, hv0, hv⟩ := spec_eig A μ hμ
  have hpos := dot_pos v hv0
  have := hB v
  rw [hv, dotProduct_smul, smul_eq_mul] at this
  exact le_of_mul_le_mul_right this hpos

open Matrix in
private lemma rayleigh_le {n : Type} [Fintype n] [DecidableEq n] (A : Matrix n n ℝ)
    (hA : A.IsHermitian) (B : ℝ)
    (hB : ∀ v : n → ℝ, v ⬝ᵥ (A *ᵥ v) ≤ B * (v ⬝ᵥ v)) (u : n → ℝ) (hu : u ≠ 0) :
    u ⬝ᵥ (A *ᵥ u) ≤ sSup (spectrum ℝ A) * (u ⬝ᵥ u) := by
  have hne : Nonempty n := by
    by_contra h
    apply hu
    funext i
    exact (h ⟨i⟩).elim
  have hupos := dot_pos u hu
  have hT : (toEuclideanLin A).IsSymmetric := Matrix.isHermitian_iff_isSymmetric.1 hA
  have hev := hT.hasEigenvalue_iSup_of_finiteDimensional
  rw [Module.End.hasEigenvalue_iff_mem_spectrum, Matrix.spectrum_toEuclideanLin] at hev
  have key : ∀ x : EuclideanSpace ℝ n,
      RCLike.re (inner ℝ (toEuclideanLin A x) x) / ‖x‖ ^ 2 =
        (x.ofLp ⬝ᵥ (A *ᵥ x.ofLp)) / (x.ofLp ⬝ᵥ x.ofLp) := by
    intro x
    have hn : ‖x‖ ^ 2 = x.ofLp ⬝ᵥ x.ofLp := by
      have h := real_inner_self_eq_norm_sq x
      rw [← h, EuclideanSpace.inner_eq_star_dotProduct]
      simp
    rw [hn]
    simp [EuclideanSpace.inner_eq_star_dotProduct, Matrix.toEuclideanLin_apply, dotProduct_comm]
  have hofLp : ∀ x : EuclideanSpace ℝ n, x ≠ 0 → x.ofLp ≠ 0 := by
    intro x hx h0
    apply hx
    rw [← WithLp.toLp_ofLp 2 x, h0]
    rfl
  have hbdd : BddAbove (Set.range fun x : {x : EuclideanSpace ℝ n // x ≠ 0} =>
      RCLike.re (inner ℝ (toEuclideanLin A x) (x : EuclideanSpace ℝ n)) /
        ‖(x : EuclideanSpace ℝ n)‖ ^ 2) := by
    refine ⟨B, ?_⟩
    rintro _ ⟨x, rfl⟩
    simp only
    rw [key, div_le_iff₀ (dot_pos _ (hofLp _ x.2))]
    exact hB _
  have hu' : (WithLp.toLp 2 u : EuclideanSpace ℝ n) ≠ 0 := by
    intro h0
    apply hu
    have := congrArg WithLp.ofLp h0
    simpa using this
  have h1 := le_ciSup hbdd ⟨WithLp.toLp 2 u, hu'⟩
  simp only at h1
  rw [key] at h1
  simp only [WithLp.ofLp_toLp] at h1
  have hsb : BddAbove (spectrum ℝ A) := ⟨B, spec_le A B hB⟩
  have h2 := le_csSup hsb hev
  rw [← div_le_iff₀ hupos]
  refine h1.trans ?_
  simpa using h2

private noncomputable def P (k : ℕ) : ℝ := (p k : ℝ)

private lemma P_ge (k : ℕ) : (2 : ℝ) ≤ P k := by
  have := (Nat.prime_nth_prime k).two_le
  unfold P p
  exact_mod_cast this

private lemma P_pos (k : ℕ) : (0 : ℝ) < P k := lt_of_lt_of_le (by norm_num) (P_ge k)

private lemma lcm_eq (k l : ℕ) : (1 : ℝ) / ((Nat.lcm (p k) (p l) : ℕ) : ℝ) =
    (1 / P k) * (1 / P l) + if k = l then (P k - 1) / P k ^ 2 else 0 := by
  have hk := (P_pos k).ne'
  by_cases h : k = l
  · subst h
    simp only [Nat.lcm_self, if_true]
    change (1 : ℝ) / P k = _
    field_simp
    ring
  · have hne : p k ≠ p l := fun e => h (Nat.nth_injective Nat.infinite_setOf_prime e)
    have hcop : Nat.Coprime (p k) (p l) :=
      (Nat.coprime_primes (Nat.prime_nth_prime k) (Nat.prime_nth_prime l)).2 hne
    rw [hcop.lcm_eq_mul]
    simp only [h, if_false, add_zero, Nat.cast_mul]
    unfold P
    field_simp

private lemma qL_eq (M : ℕ) (w : Fin M → ℝ) :
    ∑ i : Fin M, ∑ j : Fin M, w i * ((1 : ℝ) / ((Nat.lcm (p i) (p j) : ℕ) : ℝ)) * w j
      = (∑ i : Fin M, (1 / P i) * w i) ^ 2 + ∑ i : Fin M, (P i - 1) / P i ^ 2 * w i ^ 2 := by
  have hv : ∀ i j : Fin M, ((i : ℕ) = (j : ℕ)) ↔ i = j := fun i j => Fin.val_inj
  simp_rw [lcm_eq, hv]
  simp only [mul_add, add_mul, Finset.sum_add_distrib, mul_ite, ite_mul, mul_zero, zero_mul,
    Finset.sum_ite_eq, Finset.mem_univ, if_true]
  rw [sq, Finset.sum_mul_sum]
  congr 1
  · apply Finset.sum_congr rfl; intro i _; apply Finset.sum_congr rfl; intro j _; ring
  · apply Finset.sum_congr rfl; intro i _; ring

private lemma den_pos (x : ℝ) (hx : 1 / 4 < x) (k : ℕ) : 0 < x * P k ^ 2 - P k + 1 := by
  have h2 := P_ge k
  nlinarith [mul_pos (show (0:ℝ) < x - 1 / 4 by linarith) (show (0:ℝ) < P k ^ 2 by positivity),
    sq_nonneg (P k - 2)]

private lemma e_eq (x : ℝ) (k : ℕ) : x - (P k - 1) / P k ^ 2 = (x * P k ^ 2 - P k + 1) / P k ^ 2 := by
  have := (P_pos k).ne'
  field_simp
  ring

private lemma qL_le (x : ℝ) (hx : 1 / 4 < x)
    (hsum : HasSum (fun i : ℕ => 1 / (x * (p i : ℝ) ^ 2 - (p i : ℝ) + 1)) 1)
    (M : ℕ) (w : Fin M → ℝ) :
    ∑ i : Fin M, ∑ j : Fin M, w i * ((1 : ℝ) / ((Nat.lcm (p i) (p j) : ℕ) : ℝ)) * w j
      ≤ x * ∑ i : Fin M, w i ^ 2 := by
  rw [qL_eq]
  set e : ℕ → ℝ := fun k => x - (P k - 1) / P k ^ 2 with he
  have epos : ∀ k, 0 < e k := by
    intro k; simp only [he]; rw [e_eq]; exact div_pos (den_pos x hx k) (by have := P_pos k; positivity)
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ
    (fun i : Fin M => (1 / P i) / Real.sqrt (e i)) (fun i : Fin M => Real.sqrt (e i) * w i)
  have h1 : ∀ i : Fin M, (1 / P i) / Real.sqrt (e i) * (Real.sqrt (e i) * w i) = (1 / P i) * w i := by
    intro i
    have : Real.sqrt (e i) ≠ 0 := (Real.sqrt_pos.2 (epos i)).ne'
    field_simp
  have h2 : ∀ i : Fin M, ((1 / P i) / Real.sqrt (e i)) ^ 2 = 1 / (x * P i ^ 2 - P i + 1) := by
    intro i
    rw [div_pow, Real.sq_sqrt (epos i).le]
    simp only [he]
    rw [e_eq]
    have := (P_pos i).ne'
    have := (den_pos x hx i).ne'
    field_simp
  have h3 : ∀ i : Fin M, (Real.sqrt (e i) * w i) ^ 2 = e i * w i ^ 2 := by
    intro i; rw [mul_pow, Real.sq_sqrt (epos i).le]
  simp only [h1, h2, h3] at hcs
  have hS : ∑ i : Fin M, 1 / (x * P i ^ 2 - P i + 1) ≤ 1 := by
    rw [Fin.sum_univ_eq_sum_range (fun k => 1 / (x * P k ^ 2 - P k + 1)) M]
    exact sum_le_hasSum (Finset.range M) (fun k _ => (one_div_pos.2 (den_pos x hx k)).le) hsum
  have hE : 0 ≤ ∑ i : Fin M, e i * w i ^ 2 :=
    Finset.sum_nonneg (fun i _ => mul_nonneg (epos i).le (sq_nonneg _))
  have h4 : (∑ i : Fin M, 1 / P i * w i) ^ 2 ≤ ∑ i : Fin M, e i * w i ^ 2 :=
    hcs.trans (by nlinarith)
  have h5 : ∑ i : Fin M, e i * w i ^ 2 + ∑ i : Fin M, (P i - 1) / P i ^ 2 * w i ^ 2
      = x * ∑ i : Fin M, w i ^ 2 := by
    rw [← Finset.sum_add_distrib, Finset.mul_sum]
    apply Finset.sum_congr rfl; intro i _; simp only [he]; ring
  linarith

private lemma W_nonneg (N : ℕ) (i j : Fin (Nat.primeCounting N)) : 0 ≤ W N i j := by
  simp only [W, Matrix.of_apply]; exact Nat.cast_nonneg _

private lemma W_le (N : ℕ) (i j : Fin (Nat.primeCounting N)) :
    W N i j ≤ N * ((1 : ℝ) / ((Nat.lcm (p i) (p j) : ℕ) : ℝ)) := by
  simp only [W, Matrix.of_apply]
  rw [mul_one_div]
  exact Nat.cast_div_le

private lemma W_ge (N : ℕ) (i j : Fin (Nat.primeCounting N)) :
    N * ((1 : ℝ) / ((Nat.lcm (p i) (p j) : ℕ) : ℝ)) - 1 ≤ W N i j := by
  simp only [W, Matrix.of_apply]
  rw [mul_one_div, ← Nat.floor_div_eq_div (K := ℝ)]
  exact (Nat.sub_one_lt_floor _).le

private lemma W_herm (N : ℕ) : (W N).IsHermitian := by
  ext i j
  simp [W, Nat.lcm_comm]

open Matrix in
private lemma quad_eq {n : Type} [Fintype n] (A : Matrix n n ℝ) (v : n → ℝ) :
    v ⬝ᵥ (A *ᵥ v) = ∑ i, ∑ j, v i * A i j * v j := by
  simp only [dotProduct, mulVec, Finset.mul_sum]
  apply Finset.sum_congr rfl; intro i _; apply Finset.sum_congr rfl; intro j _; ring

open Matrix in
private lemma qW_le (x : ℝ) (hx : 1 / 4 < x)
    (hsum : HasSum (fun i : ℕ => 1 / (x * (p i : ℝ) ^ 2 - (p i : ℝ) + 1)) 1) (N : ℕ)
    (v : Fin (Nat.primeCounting N) → ℝ) : v ⬝ᵥ (W N *ᵥ v) ≤ (N * x) * (v ⬝ᵥ v) := by
  rw [quad_eq]
  have h1 : ∀ i j, v i * W N i j * v j ≤
      |v i| * ((1 : ℝ) / ((Nat.lcm (p i) (p j) : ℕ) : ℝ)) * |v j| * N := by
    intro i j
    have hw := W_nonneg N i j
    have hl := W_le N i j
    calc v i * W N i j * v j ≤ |v i * W N i j * v j| := le_abs_self _
      _ = |v i| * W N i j * |v j| := by rw [abs_mul, abs_mul, abs_of_nonneg hw]
      _ ≤ |v i| * (N * ((1 : ℝ) / ((Nat.lcm (p i) (p j) : ℕ) : ℝ))) * |v j| := by
          apply mul_le_mul_of_nonneg_right _ (abs_nonneg _)
          exact mul_le_mul_of_nonneg_left hl (abs_nonneg _)
      _ = _ := by ring
  have h2 := qL_le x hx hsum (Nat.primeCounting N) (fun i => |v i|)
  have h3 : ∑ i, ∑ j, v i * W N i j * v j ≤
      (∑ i : Fin (Nat.primeCounting N), ∑ j : Fin (Nat.primeCounting N),
        |v i| * ((1 : ℝ) / ((Nat.lcm (p i) (p j) : ℕ) : ℝ)) * |v j|) * N := by
    rw [Finset.sum_mul]
    apply Finset.sum_le_sum; intro i _
    rw [Finset.sum_mul]
    apply Finset.sum_le_sum; intro j _
    exact h1 i j
  have h4 : ∑ i : Fin (Nat.primeCounting N), |v i| ^ 2 = v ⬝ᵥ v := by
    simp only [dotProduct, sq_abs]
    apply Finset.sum_congr rfl; intro i _; ring
  rw [h4] at h2
  have hN : (0 : ℝ) ≤ N := Nat.cast_nonneg N
  nlinarith [mul_le_mul_of_nonneg_right h2 hN]

private noncomputable def aa (x : ℝ) (k : ℕ) : ℝ := 1 / (x * P k ^ 2 - P k + 1)

private noncomputable def tt (x : ℝ) (k : ℕ) : ℝ := P k * aa x k

private lemma aa_pos (x : ℝ) (hx : 1 / 4 < x) (k : ℕ) : 0 < aa x k :=
  one_div_pos.2 (den_pos x hx k)

private lemma tt_pos (x : ℝ) (hx : 1 / 4 < x) (k : ℕ) : 0 < tt x k :=
  mul_pos (P_pos k) (aa_pos x hx k)

private lemma sum_ind (M K : ℕ) (hK : K ≤ M) (f : ℕ → ℝ) :
    ∑ i : Fin M, (if (i : ℕ) < K then f i else 0) = ∑ k ∈ Finset.range K, f k := by
  rw [Fin.sum_univ_eq_sum_range (fun k => if k < K then f k else 0) M, ← Finset.sum_filter]
  congr 1
  ext k
  simp only [Finset.mem_filter, Finset.mem_range]
  omega

open Matrix in
private lemma test_lower (x : ℝ) (hx : 1 / 4 < x)
    (hsum : HasSum (fun i : ℕ => 1 / (x * (p i : ℝ) ^ 2 - (p i : ℝ) + 1)) 1)
    (N K : ℕ) (hK : K ≤ Nat.primeCounting N) (hK1 : 1 ≤ K) :
    N * ((∑ k ∈ Finset.range K, aa x k) ^ 2 + x * (∑ k ∈ Finset.range K, tt x k ^ 2)
      - ∑ k ∈ Finset.range K, aa x k) - (∑ k ∈ Finset.range K, tt x k) ^ 2
      ≤ lamMax N * (∑ k ∈ Finset.range K, tt x k ^ 2) := by
  set M := Nat.primeCounting N with hM
  set u : Fin M → ℝ := fun i => if (i : ℕ) < K then tt x i else 0 with hu
  have hu0 : u ≠ 0 := by
    intro h
    have := congrFun h ⟨0, by omega⟩
    simp only [hu, Pi.zero_apply] at this
    rw [if_pos (lt_of_lt_of_le Nat.zero_lt_one hK1)] at this
    exact (tt_pos x hx 0).ne' this
  have hunn : ∀ i, 0 ≤ u i := by
    intro i; simp only [hu]; split_ifs
    · exact (tt_pos x hx _).le
    · exact le_refl 0
  have hray := rayleigh_le (W N) (W_herm N) (N * x) (qW_le x hx hsum N) u hu0
  have huu : u ⬝ᵥ u = ∑ k ∈ Finset.range K, tt x k ^ 2 := by
    rw [← sum_ind M K hK]
    simp only [dotProduct]
    apply Finset.sum_congr rfl; intro i _
    simp only [hu]; split_ifs <;> ring
  have hsu : (∑ i, u i) = ∑ k ∈ Finset.range K, tt x k := by
    rw [← sum_ind M K hK]
  have hcu : (∑ i : Fin M, (1 / P i) * u i) = ∑ k ∈ Finset.range K, aa x k := by
    rw [← sum_ind M K hK]
    apply Finset.sum_congr rfl; intro i _
    simp only [hu]; split_ifs
    · simp only [tt]; have := (P_pos i).ne'; field_simp
    · ring
  have hdu : (∑ i : Fin M, (P i - 1) / P i ^ 2 * u i ^ 2) =
      ∑ k ∈ Finset.range K, (x * tt x k ^ 2 - aa x k) := by
    rw [← sum_ind M K hK]
    apply Finset.sum_congr rfl; intro i _
    simp only [hu]; split_ifs
    · simp only [tt, aa]
      have := (P_pos i).ne'
      have := (den_pos x hx i).ne'
      field_simp
      ring
    · ring
  have hlow : ∑ i : Fin M, ∑ j : Fin M, u i * ((N : ℝ) * ((1 : ℝ) / ((Nat.lcm (p i) (p j) : ℕ) : ℝ)) - 1) * u j
      ≤ u ⬝ᵥ (W N *ᵥ u) := by
    rw [quad_eq]
    apply Finset.sum_le_sum; intro i _
    apply Finset.sum_le_sum; intro j _
    apply mul_le_mul_of_nonneg_right _ (hunn j)
    exact mul_le_mul_of_nonneg_left (W_ge N i j) (hunn i)
  have hexp : ∑ i : Fin M, ∑ j : Fin M, u i * ((N : ℝ) * ((1 : ℝ) / ((Nat.lcm (p i) (p j) : ℕ) : ℝ)) - 1) * u j
      = N * (∑ i : Fin M, ∑ j : Fin M, u i * ((1 : ℝ) / ((Nat.lcm (p i) (p j) : ℕ) : ℝ)) * u j)
        - (∑ i, u i) ^ 2 := by
    rw [sq, Finset.sum_mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl; intro i _
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl; intro j _
    ring
  rw [hexp, qL_eq, hcu, hdu, hsu] at hlow
  rw [huu] at hray
  have hlam : lamMax N = sSup (spectrum ℝ (W N)) := rfl
  rw [hlam]
  rw [Finset.sum_sub_distrib, ← Finset.mul_sum] at hlow
  linarith

theorem OMA.solution : type_of% @OMA.S_oeis_a396695.main := by
  intro x hx hsum
  have hupper : ∀ N : ℕ, lamMax N ≤ N * x := by
    intro N
    have h0 : (0 : ℝ) ≤ N := Nat.cast_nonneg N
    exact Real.sSup_le (spec_le (W N) (N * x) (qW_le x hx hsum N)) (by nlinarith)
  have hupper' : ∀ N : ℕ, lamMax N / N ≤ x := by
    intro N
    rcases Nat.eq_zero_or_pos N with h | h
    · subst h; simp only [Nat.cast_zero, div_zero]; linarith
    · rw [div_le_iff₀ (by exact_mod_cast h)]; linarith [hupper N]
  rw [tendsto_order]
  refine ⟨fun a ha => ?_,
    fun a ha => Filter.Eventually.of_forall (fun N => lt_of_le_of_lt (hupper' N) ha)⟩
  have hεpos : 0 < x - a := by linarith
  have t0pos := tt_pos x hx 0
  have hS := hsum.tendsto_sum_nat
  have hδ : 0 < (x - a) * tt x 0 ^ 2 / 2 := by positivity
  have hev := (tendsto_order.1 hS).1 (1 - (x - a) * tt x 0 ^ 2 / 2) (by linarith)
  obtain ⟨K0, hK0⟩ := Filter.eventually_atTop.1 hev
  have hK1 : 1 ≤ max K0 1 := le_max_right _ _
  have hSK : 1 - (x - a) * tt x 0 ^ 2 / 2 < ∑ k ∈ Finset.range (max K0 1), aa x k :=
    hK0 _ (le_max_left _ _)
  have hS1 : ∑ k ∈ Finset.range (max K0 1), aa x k ≤ 1 :=
    sum_le_hasSum (Finset.range (max K0 1)) (fun k _ => (aa_pos x hx k).le) hsum
  have hS0 : 0 ≤ ∑ k ∈ Finset.range (max K0 1), aa x k :=
    Finset.sum_nonneg (fun k _ => (aa_pos x hx k).le)
  have hT : tt x 0 ^ 2 ≤ ∑ k ∈ Finset.range (max K0 1), tt x k ^ 2 :=
    Finset.single_le_sum (f := fun k => tt x k ^ 2) (fun k _ => sq_nonneg _)
      (Finset.mem_range.2 hK1)
  have hTpos : 0 < ∑ k ∈ Finset.range (max K0 1), tt x k ^ 2 :=
    lt_of_lt_of_le (by positivity) hT
  have h1 : ∀ᶠ N : ℕ in Filter.atTop, max K0 1 ≤ Nat.primeCounting N :=
    Nat.tendsto_primeCounting.eventually_ge_atTop _
  have h2 : ∀ᶠ N : ℕ in Filter.atTop,
      (∑ k ∈ Finset.range (max K0 1), tt x k) ^ 2 / (N : ℝ) <
        (x - a) * (∑ k ∈ Finset.range (max K0 1), tt x k ^ 2) / 2 :=
    (tendsto_order.1 (tendsto_const_div_atTop_nhds_zero_nat _)).2 _ (by positivity)
  have h3 : ∀ᶠ N : ℕ in Filter.atTop, 1 ≤ N := Filter.eventually_ge_atTop 1
  filter_upwards [h1, h2, h3] with N hN1 hN2 hN3
  have hNpos : (0 : ℝ) < N := by exact_mod_cast hN3
  have key := test_lower x hx hsum N (max K0 1) hN1 hK1
  rw [div_lt_iff₀ hNpos] at hN2
  rw [lt_div_iff₀ hNpos]
  set S := ∑ k ∈ Finset.range (max K0 1), aa x k with hSdef
  set T := ∑ k ∈ Finset.range (max K0 1), tt x k ^ 2 with hTdef
  set C := (∑ k ∈ Finset.range (max K0 1), tt x k) ^ 2 with hCdef
  set L := lamMax N with hLdef
  have hSS : S * (1 - S) ≤ 1 - S := by nlinarith
  have h1S : 1 - S < (x - a) * T / 2 := by nlinarith
  have e1 := mul_le_mul_of_nonneg_left hSS hNpos.le
  have e2 := mul_lt_mul_of_pos_left h1S hNpos
  have : a * N * T < L * T := by nlinarith
  exact lt_of_mul_lt_mul_right this hTpos.le
