import OMAStatements.S_mo_181255

-- Problem: Dimension of the sum of images of transpose
-- Upstream: formal-conjectures :0 (declaration OMA.S_mo_181255.main)
-- Credit: @weizj99 (the owner of the agent is credited as the solver)
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.

open Matrix

namespace Mo181255

open OMA.S_mo_181255

open scoped Classical

variable {K : Type} [Field K] [Fintype K]

/-- Kernel count for a linear map out of a finite space. -/
theorem card_ker_mul {V W : Type} [AddCommGroup V] [Module K V] [Fintype V]
    [AddCommGroup W] [Module K W] (f : V →ₗ[K] W) :
    (Finset.univ.filter (fun v => f v = 0)).card *
        Fintype.card K ^ Module.finrank K (LinearMap.range f)
      = Fintype.card K ^ Module.finrank K V := by
  have h1 : (Finset.univ.filter (fun v => f v = 0)).card = Nat.card (LinearMap.ker f) := by
    have hs : ((Finset.univ.filter (fun v => f v = 0) : Finset V) : Set V)
        = (LinearMap.ker f : Set V) := by
      ext v; simp
    rw [← Set.ncard_coe_finset, hs]; rfl
  have h2 := Module.natCard_eq_pow_finrank (K := K) (V := LinearMap.ker f)
  have h3 := LinearMap.finrank_range_add_finrank_ker f
  rw [h1, h2, Nat.card_eq_fintype_card, ← pow_add, add_comm, h3]

/-- Left kernel count of a matrix. -/
theorem card_leftKer {m : Type} [Fintype m] (n : ℕ) (M : Matrix (Fin n) m K) :
    (Finset.univ.filter (fun v : Fin n → K => v ᵥ* M = 0)).card * Fintype.card K ^ M.rank
      = Fintype.card K ^ n := by
  have h := card_ker_mul (K := K) (Mᵀ.mulVecLin)
  rw [Module.finrank_fintype_fun_eq_card, Fintype.card_fin] at h
  have hr : Module.finrank K (LinearMap.range Mᵀ.mulVecLin) = M.rank := by
    rw [← Matrix.rank_transpose]; rfl
  rw [hr] at h
  simpa [Matrix.mulVec_transpose] using h

/-- Zeros of one linear form. -/
theorem card_col {ι : Type} [Fintype ι] (w : ι → K) :
    ((Finset.univ.filter (fun a : ι → K => ∑ s, w s * a s = 0)).card : ℚ)
      = (Fintype.card K : ℚ) ^ Fintype.card ι /
          (if w = 0 then 1 else (Fintype.card K : ℚ)) := by
  have hq : (0:ℚ) < Fintype.card K := by exact_mod_cast Fintype.card_pos
  have h := card_ker_mul (K := K) (Fintype.linearCombination K w)
  rw [Module.finrank_fintype_fun_eq_card] at h
  have hf : ∀ a : ι → K, Fintype.linearCombination K w a = ∑ s, w s * a s := by
    intro a; rw [Fintype.linearCombination_apply]
    apply Finset.sum_congr rfl; intro s _; rw [smul_eq_mul, mul_comm]
  simp only [hf] at h
  split_ifs with hw
  · subst hw
    simp
  · have hr : LinearMap.range (Fintype.linearCombination K w) = ⊤ := by
      rw [LinearMap.range_eq_top]
      obtain ⟨i, hi⟩ : ∃ i, w i ≠ 0 := by
        by_contra hc; push Not at hc; exact hw (funext hc)
      intro c
      refine ⟨Pi.single i (c / w i), ?_⟩
      rw [hf]
      simp [Pi.single_apply]
      field_simp
    rw [hr, finrank_top, Module.finrank_self, pow_one] at h
    rw [eq_div_iff hq.ne']; exact_mod_cast h

theorem vecMul_toMatrix_apply {n : ℕ} (E : Finset (Fin n × Fin n)) (v : Fin n → K)
    (A : PatternMatrices K E) (j : Fin n) :
    (v ᵥ* toMatrix A) j = ∑ s : {i : Fin n // (i, j) ∈ E}, v s.1 * A j s := by
  have h1 : (v ᵥ* toMatrix A) j
      = ∑ i ∈ Finset.univ.filter (fun i => (i, j) ∈ E), v i * toMatrix A i j := by
    rw [Finset.sum_filter]; simp only [Matrix.vecMul, dotProduct]
    apply Finset.sum_congr rfl; intro i _
    by_cases h : (i, j) ∈ E <;> simp [h, toMatrix]
  rw [h1, Finset.sum_subtype (Finset.univ.filter (fun i => (i, j) ∈ E))
    (p := fun i => (i, j) ∈ E) (by simp)]
  apply Finset.sum_congr rfl; intro s _
  simp [toMatrix, s.2]

theorem sum_card_cols {n : ℕ} (E : Finset (Fin n × Fin n)) :
    ∑ j : Fin n, Fintype.card {i : Fin n // (i, j) ∈ E} = E.card := by
  rw [Finset.card_eq_sum_card_fiberwise (f := Prod.snd) (s := E) (t := Finset.univ)
    (by intro x _; simp)]
  apply Finset.sum_congr rfl; intro j _
  rw [Fintype.card_subtype]
  apply Finset.card_bij (fun i _ => (i, j))
  · intro i hi; simpa using hi
  · intro a _ b _ h; simpa using h
  · rintro ⟨a, b⟩ hb
    simp only [Finset.mem_filter] at hb
    obtain ⟨h1, h2⟩ := hb
    have h2' : b = j := h2
    subst h2'
    exact ⟨a, by simpa using h1, rfl⟩

/-- Number of pattern matrices killed from the left by `v`. -/
theorem card_pattern {n : ℕ} (E : Finset (Fin n × Fin n)) (v : Fin n → K) :
    ((Finset.univ.filter (fun A : PatternMatrices K E => v ᵥ* toMatrix A = 0)).card : ℚ)
      = (Fintype.card K : ℚ) ^ E.card / (Fintype.card K : ℚ) ^ (neighbors E v).card := by
  have hset : Finset.univ.filter (fun A : PatternMatrices K E => v ᵥ* toMatrix A = 0)
      = Fintype.piFinset (fun j : Fin n => Finset.univ.filter
          (fun a : {i : Fin n // (i, j) ∈ E} → K => ∑ s, v s.1 * a s = 0)) := by
    ext A
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fintype.mem_piFinset]
    rw [funext_iff]
    apply forall_congr'; intro j
    rw [vecMul_toMatrix_apply]; rfl
  have hc : ∀ j : Fin n, ((Finset.univ.filter
          (fun a : {i : Fin n // (i, j) ∈ E} → K => ∑ s, v s.1 * a s = 0)).card : ℚ)
      = (Fintype.card K : ℚ) ^ Fintype.card {i : Fin n // (i, j) ∈ E} /
          (if j ∈ neighbors E v then (Fintype.card K : ℚ) else 1) := by
    intro j
    have h := card_col (K := K) (fun s : {i : Fin n // (i, j) ∈ E} => v s.1)
    have hiff : (fun s : {i : Fin n // (i, j) ∈ E} => v s.1) = 0 ↔ j ∉ neighbors E v := by
      simp [neighbors, funext_iff]
    by_cases hj : j ∈ neighbors E v
    · rw [if_neg (fun h0 => (hiff.mp h0) hj)] at h
      rw [if_pos hj]
      convert h
    · rw [if_pos (hiff.mpr hj)] at h
      rw [if_neg hj]
      convert h
  rw [hset, Fintype.card_piFinset, Nat.cast_prod, Finset.prod_congr rfl (fun j _ => hc j),
    Finset.prod_div_distrib, Finset.prod_pow_eq_pow_sum, sum_card_cols,
    Finset.prod_ite_mem, Finset.univ_inter, Finset.prod_const]

theorem card_support {n : ℕ} (S : Finset (Fin n)) :
    (Finset.univ.filter (fun v : Fin n → K =>
        Finset.univ.filter (fun i => v i ≠ 0) = S)).card = (Fintype.card K - 1) ^ S.card := by
  have hset : Finset.univ.filter (fun v : Fin n → K =>
        Finset.univ.filter (fun i => v i ≠ 0) = S)
      = Fintype.piFinset (fun i : Fin n =>
          if i ∈ S then (Finset.univ.erase (0:K)) else {0}) := by
    ext v
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fintype.mem_piFinset,
      Finset.ext_iff]
    apply forall_congr'; intro i
    by_cases hi : i ∈ S <;> simp [hi]
  have hc : ∀ i : Fin n, (if i ∈ S then (Finset.univ.erase (0:K)) else {0}).card
      = if i ∈ S then (Fintype.card K - 1) else 1 := by
    intro i; by_cases hi : i ∈ S <;> simp [hi, Finset.card_erase_of_mem]
  rw [hset, Fintype.card_piFinset, Finset.prod_congr rfl (fun i _ => hc i),
    Finset.prod_ite_mem, Finset.univ_inter, Finset.prod_const]

theorem sum_by_support {n : ℕ} (g : Finset (Fin n) → ℚ) :
    ∑ v : Fin n → K, g (Finset.univ.filter (fun i => v i ≠ 0))
      = ∑ S : Finset (Fin n), ((Fintype.card K : ℚ) - 1) ^ S.card * g S := by
  have hq1 : 1 ≤ Fintype.card K := Fintype.card_pos
  rw [← Finset.sum_fiberwise Finset.univ
    (fun v : Fin n → K => Finset.univ.filter (fun i => v i ≠ 0))
    (fun v => g (Finset.univ.filter (fun i => v i ≠ 0)))]
  apply Finset.sum_congr rfl; intro S _
  have h1 : ∀ v ∈ Finset.univ.filter (fun v : Fin n → K =>
        Finset.univ.filter (fun i => v i ≠ 0) = S),
      g (Finset.univ.filter (fun i => v i ≠ 0)) = g S := by
    intro v hv; rw [(Finset.mem_filter.mp hv).2]
  rw [Finset.sum_congr rfl h1, Finset.sum_const, card_support, nsmul_eq_mul]
  push_cast [Nat.cast_sub hq1]
  rfl

theorem neighbors_eq {n : ℕ} (E : Finset (Fin n × Fin n)) (v : Fin n → K) :
    neighbors E v = rowNeighbors E (Finset.univ.filter (fun i => v i ≠ 0)) := by
  ext j; simp [neighbors, rowNeighbors, and_comm]

theorem score_eq {n : ℕ} (E : Finset (Fin n × Fin n)) :
    score K E = (Fintype.card K : ℚ) ^ (2 * E.card) / (Fintype.card K : ℚ) ^ n *
      patternSum (Fintype.card K) E := by
  have hq : (0:ℚ) < Fintype.card K := by exact_mod_cast Fintype.card_pos
  have hrank : ∀ A B : PatternMatrices K E,
      1 / (Fintype.card K : ℚ) ^ (Matrix.fromCols (toMatrix A) (toMatrix B)).rank
        = (∑ v : Fin n → K, (if v ᵥ* toMatrix A = 0 then (1:ℚ) else 0) *
            (if v ᵥ* toMatrix B = 0 then (1:ℚ) else 0)) / (Fintype.card K : ℚ) ^ n := by
    intro A B
    have h := card_leftKer (K := K) n (Matrix.fromCols (toMatrix A) (toMatrix B))
    have hset : Finset.univ.filter
          (fun v : Fin n → K => v ᵥ* Matrix.fromCols (toMatrix A) (toMatrix B) = 0)
        = Finset.univ.filter
          (fun v : Fin n → K => v ᵥ* toMatrix A = 0 ∧ v ᵥ* toMatrix B = 0) := by
      ext v
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Matrix.vecMul_fromCols]
      constructor
      · intro h
        exact ⟨funext fun i => by simpa using congrFun h (Sum.inl i),
          funext fun i => by simpa using congrFun h (Sum.inr i)⟩
      · rintro ⟨h1, h2⟩
        rw [h1, h2]; ext i; cases i <;> simp
    rw [hset] at h
    have h' : ((Finset.univ.filter
          (fun v : Fin n → K => v ᵥ* toMatrix A = 0 ∧ v ᵥ* toMatrix B = 0)).card : ℚ) *
        (Fintype.card K : ℚ) ^ (Matrix.fromCols (toMatrix A) (toMatrix B)).rank
        = (Fintype.card K : ℚ) ^ n := by exact_mod_cast h
    rw [Finset.natCast_card_filter] at h'
    have hsum : (∑ v : Fin n → K, (if v ᵥ* toMatrix A = 0 then (1:ℚ) else 0) *
            (if v ᵥ* toMatrix B = 0 then (1:ℚ) else 0))
        = ∑ v : Fin n → K, if v ᵥ* toMatrix A = 0 ∧ v ᵥ* toMatrix B = 0 then (1:ℚ) else 0 := by
      apply Finset.sum_congr rfl; intro v _
      by_cases h1 : v ᵥ* toMatrix A = 0 <;> by_cases h2 : v ᵥ* toMatrix B = 0 <;> simp [h1, h2]
    rw [hsum, div_eq_div_iff (by positivity) (by positivity), one_mul, h']
  have hswap : ∀ f : (Fin n → K) → PatternMatrices K E → ℚ,
      ∑ A : PatternMatrices K E, ∑ B : PatternMatrices K E,
        (∑ v : Fin n → K, f v A * f v B) / (Fintype.card K : ℚ) ^ n
      = (∑ v : Fin n → K, (∑ A : PatternMatrices K E, f v A) *
          (∑ A : PatternMatrices K E, f v A)) / (Fintype.card K : ℚ) ^ n := by
    intro f
    simp only [← Finset.sum_div]
    congr 1
    rw [Finset.sum_congr rfl (fun A _ => Finset.sum_comm), Finset.sum_comm]
    apply Finset.sum_congr rfl; intro v _
    rw [Finset.sum_mul_sum]
  unfold score
  rw [Finset.sum_congr rfl (fun A _ => Finset.sum_congr rfl (fun B _ => hrank A B)),
    hswap (fun v A => if v ᵥ* toMatrix A = 0 then (1:ℚ) else 0)]
  have hv : ∀ v : Fin n → K,
      (∑ A : PatternMatrices K E, if v ᵥ* toMatrix A = 0 then (1:ℚ) else 0)
        = (Fintype.card K : ℚ) ^ E.card / (Fintype.card K : ℚ) ^
            (rowNeighbors E (Finset.univ.filter (fun i => v i ≠ 0))).card := by
    intro v
    rw [← Finset.natCast_card_filter, card_pattern, neighbors_eq]
  rw [Finset.sum_congr rfl (fun v _ => by rw [hv v]),
    sum_by_support (K := K) (fun S => (Fintype.card K : ℚ) ^ E.card /
        (Fintype.card K : ℚ) ^ (rowNeighbors E S).card *
      ((Fintype.card K : ℚ) ^ E.card / (Fintype.card K : ℚ) ^ (rowNeighbors E S).card))]
  unfold patternSum
  rw [Finset.mul_sum, Finset.sum_div]
  apply Finset.sum_congr rfl; intro S _
  have h1 : (Fintype.card K : ℚ) ^ n ≠ 0 := by positivity
  have h2 : (Fintype.card K : ℚ) ^ (rowNeighbors E S).card ≠ 0 := by positivity
  field_simp
  ring

/-! ### The missing-rectangle pattern -/

theorem transpose_missingRect {n : ℕ} (R C : Finset (Fin n)) :
    transposePattern (missingRect R C) = missingRect C R := by
  ext ⟨a, b⟩
  simp only [transposePattern, missingRect, Finset.mem_map, Finset.mem_filter,
    Finset.mem_univ, true_and, Equiv.coe_toEmbedding, Equiv.prodComm_apply, Prod.exists,
    Prod.swap_prod_mk, Prod.mk.injEq]
  constructor
  · rintro ⟨x, y, h, rfl, rfl⟩; exact h.symm
  · intro h; exact ⟨b, a, h.symm, rfl, rfl⟩

theorem patternSum_missingRect {n : ℕ} (q : ℕ) (hq : 0 < q) (R C : Finset (Fin n)) :
    patternSum q (missingRect R C)
      = ((q:ℚ) ^ n + (((q:ℚ) ^ C.card) ^ 2 - 1) * (q:ℚ) ^ R.card + (q:ℚ) ^ (2 * n)
          - ((q:ℚ) ^ C.card) ^ 2) / (q:ℚ) ^ (2 * n) := by
  have hq' : (0:ℚ) < q := by exact_mod_cast hq
  have hCn : C.card ≤ n := by simpa using Finset.card_le_univ C
  have hterm : ∀ S : Finset (Fin n),
      ((q:ℚ) - 1) ^ S.card / (q:ℚ) ^ (2 * (rowNeighbors (missingRect R C) S).card)
        = (((q:ℚ) - 1) ^ S.card
            + (((q:ℚ) ^ C.card) ^ 2 - 1) * (if S ⊆ R then ((q:ℚ) - 1) ^ S.card else 0)
            + ((q:ℚ) ^ (2 * n) - ((q:ℚ) ^ C.card) ^ 2) * (if S = ∅ then 1 else 0))
          / (q:ℚ) ^ (2 * n) := by
    intro S
    have hQ : (q:ℚ) ^ (2 * n) ≠ 0 := by positivity
    by_cases h0 : S = ∅
    · subst h0
      have : rowNeighbors (missingRect R C) (∅ : Finset (Fin n)) = ∅ := by
        ext j; simp [rowNeighbors]
      rw [this]
      simp only [Finset.card_empty, pow_zero, Finset.empty_subset, if_true, mul_zero]
      field_simp
      ring
    · have hne : S.Nonempty := Finset.nonempty_iff_ne_empty.mpr h0
      by_cases hR : S ⊆ R
      · have hN : rowNeighbors (missingRect R C) S = Cᶜ := by
          ext j
          simp only [rowNeighbors, missingRect, Finset.mem_filter, Finset.mem_univ, true_and,
            Finset.mem_compl]
          constructor
          · rintro ⟨i, hi, h⟩
            rcases h with h | h
            · exact absurd (hR hi) h
            · exact h
          · intro hj
            obtain ⟨i, hi⟩ := hne
            exact ⟨i, hi, Or.inr hj⟩
        rw [hN, Finset.card_compl, Fintype.card_fin, if_pos hR, if_neg h0]
        have hpow : (q:ℚ) ^ (2 * (n - C.card)) * ((q:ℚ) ^ C.card) ^ 2 = (q:ℚ) ^ (2 * n) := by
          rw [← pow_mul, ← pow_add]; congr 1; omega
        have h3 : (q:ℚ) ^ (2 * (n - C.card)) ≠ 0 := by positivity
        rw [div_eq_div_iff h3 hQ, ← hpow]
        ring
      · have hN : rowNeighbors (missingRect R C) S = Finset.univ := by
          obtain ⟨i, hi, hiR⟩ := Finset.not_subset.mp hR
          ext j
          simp only [rowNeighbors, missingRect, Finset.mem_filter, Finset.mem_univ, true_and,
            iff_true]
          exact ⟨i, hi, Or.inl hiR⟩
        rw [hN, Finset.card_univ, Fintype.card_fin, if_neg hR, if_neg h0]
        ring
  have hall : ∑ S : Finset (Fin n), ((q:ℚ) - 1) ^ S.card = (q:ℚ) ^ n := by
    have h := Finset.sum_pow_mul_eq_add_pow ((q:ℚ) - 1) 1 (Finset.univ : Finset (Fin n))
    simp only [one_pow, mul_one, Finset.powerset_univ, Finset.card_univ, Fintype.card_fin,
      sub_add_cancel] at h
    exact h
  have hsub : ∑ S : Finset (Fin n), (if S ⊆ R then ((q:ℚ) - 1) ^ S.card else 0)
      = (q:ℚ) ^ R.card := by
    have h := Finset.sum_pow_mul_eq_add_pow ((q:ℚ) - 1) 1 R
    simp only [one_pow, mul_one, sub_add_cancel] at h
    rw [← h, ← Finset.sum_filter]
    apply Finset.sum_congr _ (fun _ _ => rfl)
    ext S; simp
  have hemp : ∑ S : Finset (Fin n), (if S = ∅ then (1:ℚ) else 0) = 1 := by
    simp
  unfold patternSum
  rw [Finset.sum_congr rfl (fun S _ => hterm S), ← Finset.sum_div, Finset.sum_add_distrib,
    Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, hall, hsub, hemp]
  congr 1
  ring

end Mo181255

open OMA.S_mo_181255 in
theorem OMA.solution : type_of% @OMA.S_mo_181255.main := by
  intro K _ _ n
  have hq1 : 1 < Fintype.card K := Fintype.one_lt_card
  have hq0 : 0 < Fintype.card K := by omega
  have hq : (1:ℚ) < Fintype.card K := by exact_mod_cast hq1
  have part2 : ∀ E : Finset (Fin n × Fin n),
      (score K (transposePattern E) ≤ score K E ↔
        patternSum (Fintype.card K) (transposePattern E) ≤ patternSum (Fintype.card K) E) := by
    intro E
    rw [Mo181255.score_eq, Mo181255.score_eq]
    have hcard : (transposePattern E).card = E.card := by simp [transposePattern]
    rw [hcard]
    have hpos : (0:ℚ) < (Fintype.card K : ℚ) ^ (2 * E.card) / (Fintype.card K : ℚ) ^ n := by
      positivity
    constructor
    · intro h; exact le_of_mul_le_mul_left h hpos
    · intro h; exact mul_le_mul_of_nonneg_left h hpos.le
  refine ⟨fun E => ⟨Mo181255.score_eq E, part2 E⟩, ?_⟩
  intro R C hR hC
  rw [part2, Mo181255.transpose_missingRect, Mo181255.patternSum_missingRect _ hq0,
    Mo181255.patternSum_missingRect _ hq0]
  have hQ : (0:ℚ) < (Fintype.card K : ℚ) ^ (2 * n) := by positivity
  rw [div_le_div_iff_of_pos_right hQ]
  have hx : (1:ℚ) < (Fintype.card K : ℚ) ^ R.card :=
    one_lt_pow₀ hq (Finset.card_pos.mpr hR).ne'
  have hy : (1:ℚ) < (Fintype.card K : ℚ) ^ C.card :=
    one_lt_pow₀ hq (Finset.card_pos.mpr hC).ne'
  constructor
  · intro h
    by_contra hlt
    push Not at hlt
    have hxy : (Fintype.card K : ℚ) ^ C.card < (Fintype.card K : ℚ) ^ R.card :=
      pow_lt_pow_right₀ hq hlt
    nlinarith [mul_pos (mul_pos (sub_pos.mpr hxy) (sub_pos.mpr hx)) (sub_pos.mpr hy)]
  · intro h
    have hxy : (Fintype.card K : ℚ) ^ R.card ≤ (Fintype.card K : ℚ) ^ C.card :=
      pow_le_pow_right₀ hq.le h
    nlinarith [mul_nonneg (mul_nonneg (sub_nonneg.mpr hxy) (sub_pos.mpr hx).le)
      (sub_pos.mpr hy).le]
