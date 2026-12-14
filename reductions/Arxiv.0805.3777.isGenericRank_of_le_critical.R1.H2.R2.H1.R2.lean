import OMAReductions.R_Arxiv_0805_3777_isGenericRank_of_le_critical_R1_H2_R2

/-! Reduction of admissible strict-interior square-ended formats other than five and six slices.

For three slices with even square ends of size two p and p at least two, splitting each large axis
into p two-dimensional blocks with three simple tensors per block yields a complex tangent spanning
configuration of rank three p. Passing through the bounded integer witness lemma resolves all
admissible three-slice formats and leaves the four-slice formats and the formats with at least
seven slices.
-/

namespace ThreeEvenWitness

open MvPolynomial

/-- A single surjective specialization gives a polynomial whose nonvanishing guarantees
surjectivity via a fixed right inverse at that point. -/
lemma surjectivity_polynomial {I J V : Type} [Fintype I] [DecidableEq I] [Fintype J]
    (M : Matrix I J (MvPolynomial V ℂ)) (x₀ : V → ℂ)
    (h₀ : Function.Surjective (M.map (eval x₀)).mulVec) :
    ∃ Q : MvPolynomial V ℂ, Q ≠ 0 ∧ ∀ x : V → ℂ,
      eval x Q ≠ 0 → Function.Surjective (M.map (eval x)).mulVec := by
  obtain ⟨B, hB⟩ := Matrix.mulVec_surjective_iff_exists_right_inverse.mp h₀
  let D := M * B.map (C : ℂ →+* MvPolynomial V ℂ)
  have specialize (x : V → ℂ) : eval x D.det = (M.map (eval x) * B).det := by
    have hconst : (B.map (C : ℂ →+* MvPolynomial V ℂ)).map (eval x) = B := by
      ext i j
      simp [Matrix.map_apply]
    rw [RingHom.map_det, RingHom.mapMatrix_apply, show D = _ from rfl, Matrix.map_mul, hconst]
  have hvalue : eval x₀ D.det = 1 := by rw [specialize, hB, Matrix.det_one]
  refine ⟨D.det, ?_, ?_⟩
  · intro he
    rw [he, map_zero] at hvalue
    exact zero_ne_one hvalue
  · intro x hx
    rw [specialize] at hx
    have hprod : Function.Surjective (M.map (eval x) * B).mulVec :=
      Matrix.mulVec_surjective_iff_isUnit.mpr
        ((Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr hx))
    intro y
    obtain ⟨z, hz⟩ := hprod y
    refine ⟨B.mulVec z, ?_⟩
    rw [Matrix.mulVec_mulVec]
    exact hz

lemma avoid_two {V : Type} {P Q : MvPolynomial V ℂ} (hP : P ≠ 0) (hQ : Q ≠ 0) :
    ∃ x : V → ℂ, eval x P ≠ 0 ∧ eval x Q ≠ 0 := by
  by_contra! h
  apply (mul_ne_zero hP hQ)
  apply MvPolynomial.funext
  intro x
  rw [map_mul, map_zero]
  by_cases hx : eval x P = 0
  · exact mul_eq_zero.mpr (Or.inl hx)
  · exact mul_eq_zero.mpr (Or.inr (h x hx))

/-- Separate specializations verify finitely many blocks sharing parameters, since the product
of their determinant polynomials is nonzero over the complex numbers. -/
lemma simultaneous_surjectivity {K V : Type} [Fintype K] {I J : K → Type}
    [∀ k, Fintype (I k)] [∀ k, DecidableEq (I k)] [∀ k, Fintype (J k)]
    (M : ∀ k, Matrix (I k) (J k) (MvPolynomial V ℂ))
    (h : ∀ k, ∃ x : V → ℂ, Function.Surjective ((M k).map (eval x)).mulVec)
    (P : MvPolynomial V ℂ) (hP : P ≠ 0) :
    ∃ x : V → ℂ, eval x P ≠ 0 ∧ ∀ k, Function.Surjective ((M k).map (eval x)).mulVec := by
  classical
  choose z hz using h
  choose Q hQ hgood using fun k => surjectivity_polynomial (M k) (z k) (hz k)
  have hprod : (∏ k, Q k) ≠ 0 := Finset.prod_ne_zero_iff.mpr fun k _ => hQ k
  obtain ⟨x, hx, hrest⟩ := avoid_two hP hprod
  have hvals : (∏ k, eval x (Q k)) ≠ 0 := by simpa only [map_prod] using hrest
  exact ⟨x, hx, fun k => hgood k x (Finset.prod_ne_zero_iff.mp hvals k (Finset.mem_univ k))⟩

/-- Diagonal two-by-two block certificate with three points. -/
lemma diagonal_cell :
    ∃ a : Fin 3 → Fin 3 → ℂ, ∃ b c : Fin 3 → Fin 2 → ℂ,
      ∀ T : Fin 3 → Fin 2 → Fin 2 → ℂ, ∃ u : Fin 3 → Fin 3 → ℂ, ∃ v w : Fin 3 → Fin 2 → ℂ,
        ∀ i j k,
          T i j k = ∑ t, (u t i * (b t j * c t k) + a t i * (v t j * c t k) +
            a t i * (b t j * w t k)) := by
  let delta : Fin 3 → Fin 3 → ℂ := fun t i => if t = i then 1 else 0
  let direction : Fin 3 → Fin 2 → ℤ := ![![1, 0], ![0, 1], ![1, 1]]
  have vec_two : ∀ {α : Type} (x : α) (f : Fin 2 → α),
      Matrix.vecCons x f (2 : Fin 3) = f 1 := fun _ _ => rfl
  refine ⟨delta, fun t j => (direction t j : ℂ), fun t k => (direction t k : ℂ), ?_⟩
  intro T
  let u : Fin 3 → Fin 3 → ℂ :=
    ![![T 0 0 0, T 1 0 0, T 2 0 0 - T 2 0 1], ![T 0 1 1, T 1 1 1, T 2 1 1 - T 2 1 0], ![0, 0, 0]]
  let v : Fin 3 → Fin 2 → ℂ := ![![0, T 0 1 0], ![T 1 0 1, 0], ![T 2 0 1, T 2 1 0]]
  let w : Fin 3 → Fin 2 → ℂ := ![![0, T 0 0 1], ![T 1 1 0, 0], ![0, 0]]
  refine ⟨u, v, w, ?_⟩
  intro i j k
  fin_cases i <;> fin_cases j <;> fin_cases k <;>
    simp (disch := decide) [Fin.sum_univ_three, u, v, w, delta, direction, vec_two]

/-- Off-diagonal two-by-two block certificate verified by an explicit integer right inverse. -/
lemma off_diagonal_cell :
    ∃ a₁ a₂ : Fin 3 → Fin 3 → ℂ, ∃ b c : Fin 3 → Fin 2 → ℂ,
      ∀ T : Fin 3 → Fin 2 → Fin 2 → ℂ, ∃ u : Fin 3 → Fin 3 → ℂ, ∃ v w : Fin 3 → Fin 2 → ℂ,
        ∀ i j k,
          T i j k = ∑ t, (u t i * 0 + a₂ t i * (v t j * c t k) + a₁ t i * (b t j * w t k)) := by
  classical
  let delta : Fin 3 → Fin 3 → ℂ := fun t i => if t = i then 1 else 0
  let direction : Fin 3 → Fin 2 → ℤ := ![![1, 0], ![0, 1], ![1, 1]]
  let A : Fin 3 → Fin 3 → ℤ := ![![1, 0, 1], ![1, 1, 0], ![1, 1, 1]]
  let B : Fin 3 → Fin 2 → ℤ := ![![0, 1], ![1, 0], ![1, 1]]
  let M : Matrix (Fin 3 × Fin 2 × Fin 2) (Fin 2 × Fin 3 × Fin 2) ℤ := fun ⟨i, j, k⟩ ⟨q, t, h⟩ =>
    if q = 0 then (if h = j then (if t = i then direction t k else 0) else 0)
    else (if h = k then A t i * B t j else 0)
  let entries : Array ℤ := #[
    1, 0, 0, 0, -1, 0, 0, 0, 0, 0, 0, 0,
    0, 0, 1, -1, 0, 0, 0, 0, 0, 0, -1, 1,
    0, -1, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 0, -1, 1, 1, -1, 0, 0,
    0, 0, 0, 0, 0, 0, -1, 0, 1, 0, 0, 0,
    0, 0, 0, -1, 0, 0, 0, 0, 0, 0, 0, 1,
    0, 0, 0, 1, 0, 0, -1, 0, 0, 0, 1, -1,
    0, 0, 0, 1, 0, 0, -1, 0, 1, -1, 0, 0,
    0, 0, 0, 0, 1, 0, -1, 0, 0, 0, 0, 0,
    0, 1, 0, 0, 0, 0, -1, 0, 1, -1, 0, 0,
    0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 0, 1, 0, -1, 1, 0, 0]
  let N : Matrix (Fin 2 × Fin 3 × Fin 2) (Fin 3 × Fin 2 × Fin 2) ℤ := fun ⟨q, t, h⟩ ⟨i, j, k⟩ =>
    entries[((q.val * 3 + t.val) * 2 + h.val) * 12 + (i.val * 2 + j.val) * 2 + k.val]?.getD 0
  have exact_inverse : M * N = 1 := by
    have h : ∀ (i : Fin 3) (j k : Fin 2) (a : Fin 3) (b c : Fin 2),
        (M * N) (i, j, k) (a, b, c) =
          (1 : Matrix (Fin 3 × Fin 2 × Fin 2) (Fin 3 × Fin 2 × Fin 2) ℤ) (i, j, k) (a, b, c) := by
      decide +kernel
    exact Matrix.ext fun ⟨i, j, k⟩ ⟨a, b, c⟩ => h i j k a b c
  have hs : Function.Surjective (M.map (Int.castRingHom ℂ)).mulVec := by
    apply Matrix.mulVec_surjective_iff_exists_right_inverse.mpr
    refine ⟨N.map (Int.castRingHom ℂ), ?_⟩
    rw [← Matrix.map_mul, exact_inverse, ← RingHom.mapMatrix_apply, map_one]
  refine ⟨fun t i => (A t i : ℂ), delta, fun t j => (B t j : ℂ),
    fun t k => (direction t k : ℂ), ?_⟩
  intro T
  obtain ⟨y, hy⟩ := hs fun z => T z.1 z.2.1 z.2.2
  refine ⟨0, fun t j => y (0, t, j), fun t k => y (1, t, k), ?_⟩
  intro i j k
  refine (congrFun hy (i, j, k)).symm.trans ?_
  change (∑ z : Fin 2 × Fin 3 × Fin 2, ((M (i, j, k) z : ℤ) : ℂ) * y z) = _
  rw [Fintype.sum_prod_type, Fin.sum_univ_two, Fintype.sum_prod_type, Fintype.sum_prod_type,
    ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro t _
  simp only [M, delta, Fin.isValue, ↓reduceIte, one_ne_zero, Int.cast_ite, Int.cast_zero,
    Int.cast_mul, ite_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ]
  split_ifs <;> ring

/-- Complex tangent spanning witness of rank three p for format three by two p by two p. -/
lemma spans_three_even (p : ℕ) :
    ∃ a : Fin (3 * p) → Fin 3 → ℂ, ∃ b c : Fin (3 * p) → Fin (2 * p) → ℂ,
      ∀ T : Fin 3 → Fin (2 * p) → Fin (2 * p) → ℂ, ∃ u : Fin (3 * p) → Fin 3 → ℂ,
        ∃ v w : Fin (3 * p) → Fin (2 * p) → ℂ, ∀ i j k,
          T i j k = ∑ t, (u t i * (b t j * c t k) + a t i * (v t j * c t k) +
            a t i * (b t j * w t k)) := by
  classical
  let Param := (Fin p × Fin 3) × (Fin 3 ⊕ (Fin 2 ⊕ Fin 2))
  let Row := Fin 3 × Fin 2 × Fin 2
  let Col := Fin 3 × (Fin 3 ⊕ (Fin 2 ⊕ Fin 2))
  let af (z : Param → ℂ) (g : Fin p) (t i : Fin 3) : ℂ := z ((g, t), Sum.inl i)
  let bf (z : Param → ℂ) (g : Fin p) (t : Fin 3) (j : Fin 2) : ℂ :=
    z ((g, t), Sum.inr (Sum.inl j))
  let cf (z : Param → ℂ) (g : Fin p) (t : Fin 3) (k : Fin 2) : ℂ :=
    z ((g, t), Sum.inr (Sum.inr k))
  let matC (z : Param → ℂ) (g h : Fin p) : Matrix Row Col ℂ
    | (i, j, k), (t, Sum.inl u) =>
        if u = i then (if g = h then bf z g t j * cf z h t k else 0) else 0
    | (i, j, k), (t, Sum.inr (Sum.inl u)) => if u = j then af z h t i * cf z h t k else 0
    | (i, j, k), (t, Sum.inr (Sum.inr u)) => if u = k then af z g t i * bf z g t j else 0
  let matP (g h : Fin p) : Matrix Row Col (MvPolynomial Param ℂ)
    | (i, j, k), (t, Sum.inl u) =>
        if u = i then (if g = h then
          X ((g, t), Sum.inr (Sum.inl j)) * X ((h, t), Sum.inr (Sum.inr k)) else 0) else 0
    | (i, j, k), (t, Sum.inr (Sum.inl u)) =>
        if u = j then X ((h, t), Sum.inl i) * X ((h, t), Sum.inr (Sum.inr k)) else 0
    | (i, j, k), (t, Sum.inr (Sum.inr u)) =>
        if u = k then X ((g, t), Sum.inl i) * X ((g, t), Sum.inr (Sum.inl j)) else 0
  have action (z : Param → ℂ) (g h : Fin p) (y : Col → ℂ) (i : Fin 3) (j k : Fin 2) :
      (matC z g h).mulVec y (i, j, k) =
        ∑ t, (y (t, Sum.inl i) * (if g = h then bf z g t j * cf z h t k else 0) +
          af z h t i * (y (t, Sum.inr (Sum.inl j)) * cf z h t k) +
          af z g t i * (bf z g t j * y (t, Sum.inr (Sum.inr k)))) := by
    change (∑ q : Col, matC z g h (i, j, k) q * y q) = _
    rw [Fintype.sum_prod_type]
    apply Finset.sum_congr rfl
    intro t _
    rw [Fintype.sum_sum_type, Fintype.sum_sum_type]
    by_cases he : g = h <;>
      simp only [matC, he, ↓reduceIte, ite_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ] <;>
      ring
  have cell_iff (z : Param → ℂ) (g h : Fin p) :
      (∀ T : Fin 3 → Fin 2 → Fin 2 → ℂ, ∃ u : Fin 3 → Fin 3 → ℂ, ∃ v w : Fin 3 → Fin 2 → ℂ,
        ∀ i j k,
          T i j k = ∑ t, (u t i * (if g = h then bf z g t j * cf z h t k else 0) +
            af z h t i * (v t j * cf z h t k) + af z g t i * (bf z g t j * w t k))) ↔
        Function.Surjective (matC z g h).mulVec := by
    constructor
    · intro hs T
      obtain ⟨u, v, w, ht⟩ := hs fun i j k => T (i, j, k)
      let y : Col → ℂ := fun q => q.2.elim (u q.1) (Sum.elim (v q.1) (w q.1))
      refine ⟨y, ?_⟩
      funext r
      obtain ⟨i, j, k⟩ := r
      exact (action z g h y i j k).trans (ht i j k).symm
    · intro hs T
      obtain ⟨y, hy⟩ := hs fun r => T r.1 r.2.1 r.2.2
      refine ⟨fun t i => y (t, Sum.inl i), fun t j => y (t, Sum.inr (Sum.inl j)),
        fun t k => y (t, Sum.inr (Sum.inr k)), ?_⟩
      intro i j k
      exact (congrFun hy (i, j, k)).symm.trans (action z g h y i j k)
  have eval_matrix (z : Param → ℂ) (g h : Fin p) :
      (matP g h).map (eval z) = matC z g h := by
    ext ⟨i, j, k⟩ ⟨t, u⟩
    rw [Matrix.map_apply]
    rcases u with u | u | u
    · by_cases hu : u = i <;> by_cases he : g = h <;> simp [matP, matC, bf, cf, hu, he]
    · by_cases hu : u = j <;> simp [matP, matC, af, cf, hu]
    · by_cases hu : u = k <;> simp [matP, matC, af, bf, hu]
  have separate (r : Fin p × Fin p) : ∃ z : Param → ℂ, Function.Surjective
      ((matP r.1 r.2).map (eval z)).mulVec := by
    obtain ⟨g, h⟩ := r
    by_cases he : g = h
    · subst h
      obtain ⟨aa, bb, cc, hh⟩ := diagonal_cell
      let z : Param → ℂ := fun t => t.2.elim (aa t.1.2) (Sum.elim (bb t.1.2) (cc t.1.2))
      refine ⟨z, ?_⟩
      rw [eval_matrix z g g]
      apply (cell_iff z g g).mp
      simpa only [↓reduceIte, af, bf, cf, z, Sum.elim_inl, Sum.elim_inr] using hh
    · obtain ⟨a₁, a₂, bb, cc, hh⟩ := off_diagonal_cell
      let z : Param → ℂ := fun t =>
        t.2.elim (fun i => if t.1.1 = g then a₁ t.1.2 i else a₂ t.1.2 i)
          (Sum.elim (bb t.1.2) (cc t.1.2))
      refine ⟨z, ?_⟩
      rw [eval_matrix z g h]
      apply (cell_iff z g h).mp
      simpa only [he, Ne.symm he, ↓reduceIte, af, bf, cf, z, Sum.elim_inl, Sum.elim_inr] using hh
  obtain ⟨z, _, hz⟩ := simultaneous_surjectivity
    (fun r : Fin p × Fin p => matP r.1 r.2) separate 1 one_ne_zero
  have hc : ∀ g h : Fin p,
      ∀ T : Fin 3 → Fin 2 → Fin 2 → ℂ, ∃ u : Fin 3 → Fin 3 → ℂ, ∃ v w : Fin 3 → Fin 2 → ℂ,
        ∀ i j k,
          T i j k = ∑ t, (u t i * (if g = h then bf z g t j * cf z h t k else 0) +
            af z h t i * (v t j * cf z h t k) + af z g t i * (bf z g t j * w t k)) :=
    fun g h => (cell_iff z g h).mpr (by rw [← eval_matrix z g h]; exact hz (g, h))
  let pad (g : Fin p) (f : Fin 2 → ℂ) (i : Fin p × Fin 2) := if g = i.1 then f i.2 else 0
  let er : Fin (3 * p) ≃ Fin p × Fin 3 := Fintype.equivOfCardEq (by simp [Nat.mul_comm])
  let ei : Fin (2 * p) ≃ Fin p × Fin 2 := Fintype.equivOfCardEq (by simp [Nat.mul_comm])
  refine ⟨fun t => af z (er t).1 (er t).2,
    fun t j => pad (er t).1 (bf z (er t).1 (er t).2) (ei j),
    fun t k => pad (er t).1 (cf z (er t).1 (er t).2) (ei k), ?_⟩
  intro T
  choose U V W hh using fun g h => hc g h (fun i j k => T i (ei.symm (g, j)) (ei.symm (h, k)))
  refine ⟨fun t => U (er t).1 (er t).1 (er t).2,
    fun t j => V (ei j).1 (er t).1 (er t).2 (ei j).2,
    fun t k => W (er t).1 (ei k).1 (er t).2 (ei k).2, ?_⟩
  intro i j k
  have hblk : T i j k = ∑ t : Fin p × Fin 3,
      (U t.1 t.1 t.2 i * (pad t.1 (bf z t.1 t.2) (ei j) * pad t.1 (cf z t.1 t.2) (ei k)) +
        af z t.1 t.2 i * (V (ei j).1 t.1 t.2 (ei j).2 * pad t.1 (cf z t.1 t.2) (ei k)) +
        af z t.1 t.2 i * (pad t.1 (bf z t.1 t.2) (ei j) * W t.1 (ei k).1 t.2 (ei k).2)) := by
    have h0 := hh (ei j).1 (ei k).1 i (ei j).2 (ei k).2
    simp only [Prod.mk.eta, Equiv.symm_apply_apply] at h0
    rw [h0, Fintype.sum_prod_type, Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro t _
    simp only [pad, Finset.sum_add_distrib, ite_mul, mul_ite, mul_zero, zero_mul]
    by_cases he : (ei j).1 = (ei k).1
    · rw [he]
      simp
    · simp [he, Ne.symm he]
  exact hblk.trans ((er.sum_comp fun t =>
    U t.1 t.1 t.2 i * (pad t.1 (bf z t.1 t.2) (ei j) * pad t.1 (cf z t.1 t.2) (ei k)) +
      af z t.1 t.2 i * (V (ei j).1 t.1 t.2 (ei j).2 * pad t.1 (cf z t.1 t.2) (ei k)) +
      af z t.1 t.2 i * (pad t.1 (bf z t.1 t.2) (ei j) * W t.1 (ei k).1 t.2 (ei k).2)).symm)

/-- Ceiling rank formula for three-by-even-by-even formats. -/
lemma ceil_three_even (p : ℕ) (hp : 2 ≤ p) :
    3 * (2 * p) * (2 * p) ⌈/⌉ (3 + 2 * p + 2 * p - 2) = 3 * p := by
  have hd : 0 < 3 + 2 * p + 2 * p - 2 := by omega
  apply Nat.le_antisymm
  · apply (ceilDiv_le_iff_le_mul hd).mpr
    have hden : 3 + 2 * p + 2 * p - 2 = 4 * p + 1 := by omega
    rw [hden]
    nlinarith
  · by_contra! h
    have hsmall : 3 * (2 * p) * (2 * p) ⌈/⌉ (3 + 2 * p + 2 * p - 2) ≤ 3 * p - 1 := by omega
    have hh := (ceilDiv_le_iff_le_mul hd).mp hsmall
    have hden : 3 + 2 * p + 2 * p - 2 = 4 * p + 1 := by omega
    have hprev : 3 * p - 1 + 1 = 3 * p := by omega
    rw [hden] at hh
    nlinarith

end ThreeEvenWitness

namespace OMA.R_Arxiv_0805_3777_isGenericRank_of_le_critical_R1_H2_R2_H1_R2

/-- The four-slice square-ended formats. -/
def H1 : Prop :=
  ∀ m : ℕ, 4 ≤ m →
    let r := 4 * m * m ⌈/⌉ (4 + m + m - 2)
    let D := 2 * (4 * m * m) + 1
    ∃ x : Fin r → Fin 4 → Fin D, ∃ y : Fin r → Fin m → Fin D, ∃ z : Fin r → Fin m → Fin D,
      ∀ T : Fin 4 → Fin m → Fin m → ℂ, ∃ u : Fin r → Fin 4 → ℂ, ∃ v : Fin r → Fin m → ℂ,
        ∃ w : Fin r → Fin m → ℂ, ∀ i j k,
          T i j k = ∑ t, (u t i * (((y t j).val : ℂ) * ((z t k).val : ℂ)) +
            ((x t i).val : ℂ) * (v t j * ((z t k).val : ℂ)) +
            ((x t i).val : ℂ) * (((y t j).val : ℂ) * w t k))

/-- The strict-interior square-ended formats with first dimension at least seven. -/
def H2 : Prop :=
  ∀ a m : ℕ, 7 ≤ a → a ≤ m → m < (a - 1) * (m - 1) →
    let r := a * m * m ⌈/⌉ (a + m + m - 2)
    let D := 2 * (a * m * m) + 1
    ∃ x : Fin r → Fin a → Fin D, ∃ y : Fin r → Fin m → Fin D, ∃ z : Fin r → Fin m → Fin D,
      ∀ T : Fin a → Fin m → Fin m → ℂ, ∃ u : Fin r → Fin a → ℂ, ∃ v : Fin r → Fin m → ℂ,
        ∃ w : Fin r → Fin m → ℂ, ∀ i j k,
          T i j k = ∑ t, (u t i * (((y t j).val : ℂ) * ((z t k).val : ℂ)) +
            ((x t i).val : ℂ) * (v t j * ((z t k).val : ℂ)) +
            ((x t i).val : ℂ) * (((y t j).val : ℂ) * w t k))

theorem main : H1 → H2 → OMA.R_Arxiv_0805_3777_isGenericRank_of_le_critical_R1_H2_R2.H1 := by
  intro h4 h7 a m ha ham hm hexc h5 h6
  by_cases ha3 : a = 3
  · subst a
    have heven : m % 2 = 0 := by
      by_contra hodd
      have hm_odd : m = 2 * (m / 2) + 1 := by omega
      exact hexc (m / 2) (Prod.ext rfl (Prod.ext hm_odd hm_odd))
    obtain ⟨p, rfl⟩ : ∃ p, m = 2 * p := ⟨m / 2, by omega⟩
    have hp : 2 ≤ p := by omega
    dsimp only
    rw [ThreeEvenWitness.ceil_three_even p hp]
    exact CriticalReduction.bounded_of_witness (ThreeEvenWitness.spans_three_even p)
  · by_cases ha4 : a = 4
    · subst a
      exact h4 m ham
    · exact h7 a m (by omega) ham hm

end OMA.R_Arxiv_0805_3777_isGenericRank_of_le_critical_R1_H2_R2_H1_R2
