import OMAStatements.S_arxiv_2405_03626

/-!
# Determinants involving Legendre symbols (arXiv 2405.03626), Theorems 1.1 (i) and 1.2 (i)

Source: Zhi-Wei Sun, *Problems and results on determinants involving Legendre symbols*,
arXiv:2405.03626, Theorem 1.1 (i) and Theorem 1.2 (i), equation (1.11).

Theorem 1.1 (i): among `(m/p), ..., ((m+3)/p)` two agree, so two rows coincide, as in the source.
Theorem 1.2 (i): with `u_j = (j/p)` we have `u_0 = 0`, the row `j = 0` of the matrix `M` is
`β u` with `β = ∑_i c_i (b_i/p)`, and `(jk/p) = u_j u_k`. If `β = 0` both matrices have a zero
row. Otherwise the unipotent matrix `E = 1 - (x/β) u e_0^T` (determinant `1 - (x/β) u_0 = 1`)
satisfies `E (M + x u u^T) = M`.
-/


open OMA.S_arxiv_2405_03626 Matrix

theorem q1 (p : ℕ) [Fact p.Prime] (a b : ℤ) : L p (a * b) = L p a * L p b := by
  simp [L, legendreSym.mul]

theorem q2 (p : ℕ) [Fact p.Prime] : L p 0 = 0 := by
  simp [L, legendreSym.at_zero]

theorem q3 (p : ℕ) [Fact p.Prime] (a : ℤ) :
    legendreSym p a ∈ ({-1, 0, 1} : Finset ℤ) := by
  by_cases ha : (a : ZMod p) = 0
  · simp [(legendreSym.eq_zero_iff p a).mpr ha]
  · rcases legendreSym.eq_one_or_neg_one p ha with h | h <;> simp [h]

theorem q4 (p : ℕ) [Fact p.Prime] (m : ℤ) (N : ℕ) (hN : 4 ≤ N) (a b c d : ℂ) :
    (Matrix.of fun j k : Fin N =>
      a + b * L p (m + j) + c * L p (m + k) + d * L p ((m + j) * (m + k))).det = 0 := by
  classical
  have z2 : Set.MapsTo (fun i : Fin 4 => legendreSym p (m + (i : ℕ)))
      (Finset.univ : Finset (Fin 4)) ({-1, 0, 1} : Finset ℤ) :=
    fun i _ => q3 p _
  obtain ⟨i, _, i', _, hne, heq⟩ :=
    Finset.exists_ne_map_eq_of_card_lt_of_maps_to (by decide) z2
  let e : Fin 4 → Fin N := fun t => ⟨t, lt_of_lt_of_le t.isLt hN⟩
  apply Matrix.det_zero_of_row_eq (i := e i) (j := e i')
  · intro h
    apply hne
    ext
    have := congrArg Fin.val h
    simpa [e] using this
  · funext k
    simp only [Matrix.of_apply, e, q1]
    have h2 : L p (m + ((i : ℕ) : ℤ)) = L p (m + ((i' : ℕ) : ℤ)) := by
      simp only [L]; exact_mod_cast heq
    first | rw [h2] | simp [h2]

theorem q5 (p : ℕ) [Fact p.Prime] (m : ℕ) (a b : Fin m → ℤ) (c : Fin m → ℂ)
    (n : ℕ) (x : ℂ) :
    (Matrix.of fun j k : Fin (n + 1) =>
      (∑ i, c i * L p (a i * j + b i * k)) + L p ((j : ℤ) * k) * x).det =
    (Matrix.of fun j k : Fin (n + 1) => ∑ i, c i * L p (a i * j + b i * k)).det := by
  classical
  set M : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ :=
    Matrix.of fun j k => ∑ i, c i * L p (a i * j + b i * k) with hM
  set M' : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ :=
    Matrix.of fun j k => (∑ i, c i * L p (a i * j + b i * k)) + L p ((j : ℤ) * k) * x with hM'
  set u : Fin (n + 1) → ℂ := fun j => L p (j : ℤ) with hu
  set β : ℂ := ∑ i, c i * L p (b i) with hβ
  have z5 : u 0 = 0 := by simp [hu, q2]
  have z3 : ∀ k, M 0 k = β * u k := by
    intro k
    simp only [hM, Matrix.of_apply, Fin.val_zero, Nat.cast_zero, mul_zero, zero_add, q1, hβ,
      hu, Finset.sum_mul, mul_assoc]
  have z0 : ∀ k, M' 0 k = β * u k := by
    intro k
    simp only [hM', Matrix.of_apply, Fin.val_zero, Nat.cast_zero, mul_zero, zero_mul, zero_add,
      q2, add_zero, q1, hβ, hu, Finset.sum_mul, mul_assoc]
  by_cases hb : β = 0
  · have h1 : M.det = 0 := Matrix.det_eq_zero_of_row_eq_zero 0 (fun k => by rw [z3, hb, zero_mul])
    have h2 : M'.det = 0 :=
      Matrix.det_eq_zero_of_row_eq_zero 0 (fun k => by rw [z0, hb, zero_mul])
    rw [h1, h2]
  · set w : Fin (n + 1) → ℂ := fun j => -(x / β) * u j with hw
    set e0 : Fin (n + 1) → ℂ := Pi.single 0 1 with he0
    set E : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ :=
      1 + Matrix.replicateCol Unit w * Matrix.replicateRow Unit e0 with hE
    have z1 : E.det = 1 := by
      rw [hE, Matrix.det_one_add_replicateCol_mul_replicateRow]
      have : e0 ⬝ᵥ w = 0 := by
        simp only [dotProduct, he0, hw]
        rw [Finset.sum_eq_single (0 : Fin (n + 1))]
        · simp [z5]
        · intro j _ hj; simp [Pi.single_apply, hj]
        · simp
      rw [this, add_zero]
    have z4 : E * M' = M := by
      ext j k
      rw [hE, Matrix.add_mul, Matrix.one_mul, Matrix.add_apply, Matrix.mul_assoc]
      have : (Matrix.replicateCol Unit w * (Matrix.replicateRow Unit e0 * M')) j k =
          w j * M' 0 k := by
        simp [Matrix.mul_apply, Matrix.replicateCol, Matrix.replicateRow, he0, Pi.single_apply]
      rw [this, z0]
      simp only [hM', hM, Matrix.of_apply, hw, hu, q1]
      field_simp
      ring
    rw [← z4, Matrix.det_mul, z1, one_mul]


open OMA.S_arxiv_2405_03626 Matrix in
theorem OMA.solution : type_of% @OMA.S_arxiv_2405_03626.main :=
  ⟨fun p _ _ m N hN a b c d => q4 p m N hN a b c d,
    fun p _ _ m a b c n _ _ x => q5 p m a b c n x⟩
