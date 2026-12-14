import OMAStatements.S_mo_341995

open OMA.S_mo_341995
open Finset

lemma alt_perm {K : Type*} [CommRing K] {n : ℕ} (a : Fin n → K) (f : Fin n → ℕ)
    (π : Equiv.Perm (Fin n)) :
    alt a (f ∘ π) = ((Equiv.Perm.sign π : ℤˣ) : K) * alt a f := by
  unfold alt
  have := Matrix.det_permute' π (Matrix.of fun i j => a i ^ f j)
  simpa [Matrix.submatrix] using this

lemma alt_noninj {K : Type*} [CommRing K] {n : ℕ} (a : Fin n → K) (f : Fin n → ℕ)
    (hf : ¬ Function.Injective f) : alt a f = 0 := by
  unfold Function.Injective at hf
  push Not at hf
  obtain ⟨i, j, hij, hne⟩ := hf
  exact Matrix.det_zero_of_column_eq hne (fun k => by simp [hij])

lemma det_expand {K : Type*} [CommRing K] {n : ℕ} (a b : Fin n → K) (N : ℕ) :
    (Matrix.of fun i j : Fin n => ∑ c ∈ range N, a i ^ c * b j ^ c).det =
      ∑ f ∈ Fintype.piFinset (fun _ : Fin n => range N), (∏ i, b i ^ f i) * alt a f := by
  rw [Matrix.det_apply]
  have h : ∀ σ : Equiv.Perm (Fin n),
      ∏ i, (∑ c ∈ range N, a (σ i) ^ c * b i ^ c) =
        ∑ f ∈ Fintype.piFinset (fun _ : Fin n => range N), ∏ i, (a (σ i) ^ f i * b i ^ f i) :=
    fun σ => Finset.prod_univ_sum _ _
  simp only [Matrix.of_apply, h, Units.smul_def, zsmul_eq_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl (fun f _ => ?_)
  unfold alt
  rw [Matrix.det_apply, Finset.mul_sum]
  refine Finset.sum_congr rfl (fun σ _ => ?_)
  simp only [Matrix.of_apply, Units.smul_def, zsmul_eq_mul, Finset.prod_mul_distrib]
  ring

lemma sum_perm_alt {K : Type*} [CommRing K] {n : ℕ} (b : Fin n → K) (c : Fin n → ℕ) :
    ∑ π : Equiv.Perm (Fin n), (∏ i, b i ^ c (π i)) * ((Equiv.Perm.sign π : ℤˣ) : K) = alt b c := by
  unfold alt
  rw [Matrix.det_apply]
  simp only [Matrix.of_apply, Units.smul_def, zsmul_eq_mul]
  rw [← Equiv.sum_comp (Equiv.inv (Equiv.Perm (Fin n)))]
  refine Finset.sum_congr rfl (fun π _ => ?_)
  simp only [Equiv.inv_apply, Equiv.Perm.sign_inv]
  rw [mul_comm]
  congr 1
  exact (Fintype.prod_equiv π _ _ (fun i => by simp)).symm

lemma exists_sort {n : ℕ} (f : Fin n → ℕ) (hf : Function.Injective f) :
    ∃ (c : Fin n → ℕ) (π : Equiv.Perm (Fin n)), StrictAnti c ∧ f = c ∘ π := by
  set σ := Tuple.sort (fun i => OrderDual.toDual (f i)) with hσ
  have hm : Monotone ((fun i => OrderDual.toDual (f i)) ∘ σ) := Tuple.monotone_sort _
  have hanti : Antitone (f ∘ σ) := fun i j hij => hm hij
  have hinj : Function.Injective (f ∘ σ) := hf.comp σ.injective
  refine ⟨f ∘ σ, σ⁻¹, hanti.strictAnti_of_injective hinj, ?_⟩
  funext i
  simp

open scoped Classical in
lemma cauchy_binet {K : Type*} [CommRing K] {n : ℕ} (a b : Fin n → K) (N : ℕ) :
    ∑ f ∈ Fintype.piFinset (fun _ : Fin n => range N), (∏ i, b i ^ f i) * alt a f =
      ∑ c ∈ (Fintype.piFinset (fun _ : Fin n => range N)).filter StrictAnti,
        alt a c * alt b c := by
  rw [← Finset.sum_filter_add_sum_filter_not _ Function.Injective]
  have h0 : ∑ f ∈ (Fintype.piFinset (fun _ : Fin n => range N)).filter
      (fun f => ¬ Function.Injective f), (∏ i, b i ^ f i) * alt a f = 0 := by
    refine Finset.sum_eq_zero (fun f hf => ?_)
    rw [alt_noninj a f (Finset.mem_filter.mp hf).2, mul_zero]
  rw [h0, add_zero]
  have hbij : ∑ p ∈ ((Fintype.piFinset (fun _ : Fin n => range N)).filter StrictAnti) ×ˢ
        (Finset.univ : Finset (Equiv.Perm (Fin n))),
        (∏ i, b i ^ (p.1 ∘ p.2) i) * alt a (p.1 ∘ p.2) =
      ∑ f ∈ (Fintype.piFinset (fun _ : Fin n => range N)).filter Function.Injective,
        (∏ i, b i ^ f i) * alt a f := by
    refine Finset.sum_bij (fun p _ => p.1 ∘ p.2) ?_ ?_ ?_ (fun _ _ => rfl)
    · intro p hp
      simp only [Finset.mem_product, Finset.mem_filter, Fintype.mem_piFinset,
        Finset.mem_univ, and_true] at hp ⊢
      exact ⟨fun i => hp.1 _, hp.2.injective.comp p.2.injective⟩
    · intro p hp q hq hpq
      simp only [Finset.mem_product, Finset.mem_filter, Fintype.mem_piFinset,
        Finset.mem_univ, and_true] at hp hq
      have h3 : (p.1 ∘ p.2) ∘ ⇑(p.2⁻¹) = p.1 := by funext i; simp
      have h4 : (q.1 ∘ q.2) ∘ ⇑(q.2⁻¹) = q.1 := by funext i; simp
      have hA : Antitone ((p.1 ∘ p.2) ∘ ⇑(p.2⁻¹)) := by
        rw [h3]; exact hp.2.antitone
      have hB : Antitone ((p.1 ∘ p.2) ∘ ⇑(q.2⁻¹)) := by
        rw [hpq, h4]; exact hq.2.antitone
      have h1 := Tuple.unique_antitone hA hB
      have h2 : p.1 = q.1 := by
        rw [← h3, h1, hpq, h4]
      have h5 : p.2 = q.2 := by
        refine Equiv.ext (fun i => ?_)
        have h6 := congr_fun hpq i
        simp only [Function.comp_apply] at h6
        exact hp.2.injective (by rw [h6, h2])
      exact Prod.ext h2 h5
    · intro f hf
      simp only [Finset.mem_filter, Fintype.mem_piFinset] at hf
      obtain ⟨c, π, hc, hfc⟩ := exists_sort f hf.2
      refine ⟨(c, π), ?_, hfc.symm⟩
      simp only [Finset.mem_product, Finset.mem_filter, Fintype.mem_piFinset,
        Finset.mem_univ, and_true]
      refine ⟨fun i => ?_, hc⟩
      have := hf.1 (π.symm i)
      rw [hfc] at this
      simpa using this
  rw [← hbij, Finset.sum_product]
  refine Finset.sum_congr rfl (fun c hc => ?_)
  have hc' := (Finset.mem_filter.mp hc)
  have : ∀ π : Equiv.Perm (Fin n), (∏ i, b i ^ (c ∘ π) i) * alt a (c ∘ π) =
      alt a c * ((∏ i, b i ^ c (π i)) * ((Equiv.Perm.sign π : ℤˣ) : K)) := by
    intro π
    rw [alt_perm]
    simp only [Function.comp_apply]
    ring
  simp only [this]
  rw [← Finset.mul_sum, sum_perm_alt]

lemma alt_smul {K : Type*} [CommRing K] {n : ℕ} (y : Fin n → K) (t : K) (c : Fin n → ℕ) :
    alt (fun i => t * y i) c = t ^ (∑ j, c j) * alt y c := by
  unfold alt
  have h := Matrix.det_mul_row (fun j => t ^ c j) (Matrix.of fun i j => y i ^ c j)
  simp only [Matrix.of_apply, Finset.prod_pow_eq_pow_sum] at h
  rw [← h]
  congr 1
  ext i j
  simp [mul_pow]

lemma sa_gap {n : ℕ} {c : Fin n → ℕ} (h : StrictAnti c) :
    ∀ (d : ℕ) (j k : Fin n), (k : ℕ) = j + d → c k + d ≤ c j := by
  intro d
  induction d with
  | zero =>
    intro j k hjk
    have : k = j := Fin.ext (by simpa using hjk)
    subst this
    simp
  | succ d ih =>
    intro j k hjk
    have hk : (k : ℕ) ≠ 0 := by omega
    have hlt : (⟨(k : ℕ) - 1, by omega⟩ : Fin n) < k := Fin.mk_lt_of_lt_val (by omega)
    have h1 := ih j ⟨(k : ℕ) - 1, by omega⟩ (by simp; omega)
    have h2 := h hlt
    omega

lemma stair_le {n : ℕ} (j : Fin n) : stair n j + 1 ≤ n := by
  unfold stair
  have := j.2
  omega

lemma sum_stair (n : ℕ) : ∑ j : Fin n, stair n j = n * (n - 1) / 2 := by
  unfold stair
  have h : ∀ k : ℕ, ∑ j : Fin k, (k - 1 - (j : ℕ)) = k * (k - 1) / 2 := by
    intro k
    rw [Fin.sum_univ_eq_sum_range (fun j => k - 1 - j) k]
    rw [Finset.sum_range_reflect (fun j => j) k]
    rw [Finset.sum_range_id]
  exact h n

open scoped Classical in
lemma box_sum {K : Type*} [AddCommMonoid K] (n m : ℕ) (F : (Fin n → ℕ) → K) :
    ∑ ν ∈ box n m, F (fun j => ν j + stair n j) =
      ∑ c ∈ (Fintype.piFinset (fun _ : Fin n => Finset.range (n + m))).filter StrictAnti, F c := by
  refine Finset.sum_bij (fun ν _ => fun j => ν j + stair n j) ?_ ?_ ?_ (fun _ _ => rfl)
  · intro ν hν
    simp only [OMA.S_mo_341995.box, Finset.mem_filter, Fintype.mem_piFinset, Finset.mem_range] at hν ⊢
    refine ⟨fun j => ?_, ?_⟩
    · have h1 := hν.1 j
      have h2 := stair_le j
      omega
    · intro i j hij
      have h1 := hν.2 hij.le
      have h2 : stair n j < stair n i := by
        unfold stair
        have : (i : ℕ) < j := hij
        have := j.2
        omega
      show ν j + stair n j < ν i + stair n i
      omega
  · intro ν₁ _ ν₂ _ h
    funext j
    have := congr_fun h j
    simpa using this
  · intro c hc
    simp only [Finset.mem_filter, Fintype.mem_piFinset, Finset.mem_range] at hc
    obtain ⟨hlt, hsa⟩ := hc
    have hge : ∀ j : Fin n, stair n j ≤ c j := by
      intro j
      have hn : 0 < n := Fin.pos j
      have := sa_gap hsa (n - 1 - j) j ⟨n - 1, by omega⟩ (by simp; omega)
      unfold stair
      omega
    have hle : ∀ j : Fin n, c j + (j : ℕ) ≤ c ⟨0, Fin.pos j⟩ := by
      intro j
      have := sa_gap hsa (j : ℕ) ⟨0, Fin.pos j⟩ j (by simp)
      omega
    refine ⟨fun j => c j - stair n j, ?_, ?_⟩
    · simp only [OMA.S_mo_341995.box, Finset.mem_filter, Fintype.mem_piFinset, Finset.mem_range]
      refine ⟨fun j => ?_, ?_⟩
      · have h1 := hle j
        have h2 := hlt ⟨0, Fin.pos j⟩
        have h3 := hge j
        unfold stair at h3 ⊢
        have := j.2
        omega
      · intro i j hij
        have hij' : (i : ℕ) ≤ j := hij
        rcases Nat.eq_or_lt_of_le hij' with h | h
        · have : i = j := Fin.ext h
          subst this
          exact le_rfl
        · have h1 := sa_gap hsa ((j : ℕ) - i) i j (by omega)
          have h2 := hge i
          have h3 := hge j
          unfold stair at h2 h3 ⊢
          have := j.2
          show c j - (n - 1 - (j : ℕ)) ≤ c i - (n - 1 - (i : ℕ))
          omega
    · funext j
      have := hge j
      simp only
      omega

lemma alt_stair_ne {K : Type*} [Field K] {n : ℕ} (x : Fin n → K) (hx : Function.Injective x) :
    alt x (stair n) ≠ 0 := by
  have h1 : alt x (stair n) =
      (((Matrix.vandermonde x).submatrix id Fin.revPerm).det) := by
    unfold alt
    congr 1
    ext i j
    simp [stair, Matrix.vandermonde, Fin.val_rev]
    congr 1
    omega
  rw [h1, Matrix.det_permute']
  have h2 := (Matrix.det_vandermonde_ne_zero_iff (v := x)).mpr hx
  refine mul_ne_zero ?_ h2
  rcases Int.units_eq_one_or (Equiv.Perm.sign Fin.revPerm) with h | h <;> rw [h] <;> simp

lemma alt_stair_zero {K : Type*} [CommRing K] {n : ℕ} (x : Fin n → K)
    (hx : ¬ Function.Injective x) : alt x (stair n) = 0 := by
  unfold Function.Injective at hx
  push Not at hx
  obtain ⟨i, j, hij, hne⟩ := hx
  exact Matrix.det_zero_of_row_eq hne (by funext k; simp [hij])

theorem OMA.solution : type_of% @OMA.S_mo_341995.main := by
  intro K _ n m x y t
  by_cases hx : Function.Injective x
  · by_cases hy : Function.Injective y
    · have hxs := alt_stair_ne x hx
      have hys := alt_stair_ne y hy
      have e : (Matrix.of fun i j : Fin n => ∑ c ∈ Finset.range (n + m), (t * x i * y j) ^ c) =
          Matrix.of fun i j : Fin n =>
            ∑ c ∈ Finset.range (n + m), x i ^ c * (fun j => t * y j) j ^ c := by
        ext i j
        simp only [Matrix.of_apply]
        refine Finset.sum_congr rfl (fun c _ => ?_)
        rw [← mul_pow]
        ring_nf
      rw [e, det_expand x (fun j => t * y j), cauchy_binet]
      have h2 : ∀ c : Fin n → ℕ, alt x c * alt (fun j => t * y j) c =
          alt x c * (t ^ (∑ j, c j) * alt y c) := fun c => by rw [alt_smul]
      simp only [h2]
      rw [← box_sum n m (fun c => alt x c * (t ^ (∑ j, c j) * alt y c)), Finset.mul_sum]
      refine Finset.sum_congr rfl (fun ν _ => ?_)
      have h3 : ∑ j, (ν j + stair n j) = ∑ j, ν j + n * (n - 1) / 2 := by
        rw [Finset.sum_add_distrib, sum_stair]
      simp only [schur, h3]
      field_simp
      ring
    · have h0 := alt_stair_zero y hy
      rw [h0]
      simp only [mul_zero, zero_mul]
      symm
      obtain ⟨i, j, hij, hne⟩ : ∃ i j, y i = y j ∧ i ≠ j := by
        unfold Function.Injective at hy
        push Not at hy
        obtain ⟨i, j, h1, h2⟩ := hy
        exact ⟨i, j, h1, h2⟩
      exact Matrix.det_zero_of_column_eq hne (fun k => by simp [hij])
  · have h0 := alt_stair_zero x hx
    rw [h0]
    simp only [zero_mul, mul_zero]
    symm
    obtain ⟨i, j, hij, hne⟩ : ∃ i j, x i = x j ∧ i ≠ j := by
      unfold Function.Injective at hx
      push Not at hx
      obtain ⟨i, j, h1, h2⟩ := hx
      exact ⟨i, j, h1, h2⟩
    exact Matrix.det_zero_of_row_eq hne (by funext k; simp [hij])
