import OMAStatements.S_arxiv_2108_01888
namespace OMA.R_arxiv_2108_01888_R1
open OMA.S_arxiv_2108_01888 Matrix Polynomial Filter
open scoped Classical Topology

/-- The generalized-spectrum density theorem, compare arXiv:2610.11047. -/
def H1 : Prop :=
  Tendsto (fun n : ℕ =>
    (Set.ncard {G : SimpleGraph (Fin n) |
      ∀ H : SimpleGraph (Fin n), specPoly H = specPoly G →
        specPoly Hᶜ = specPoly Gᶜ → Nonempty (G ≃g H)} : ℝ) /
          (2 : ℝ) ^ n.choose 2) atTop (𝓝 1)

/-- Vanishing density of graphs with a cospectral mate changing the total
number of walks at some length from 2 through n-1. -/
def H2 : Prop :=
  Tendsto (fun n : ℕ =>
    (Set.ncard {G : SimpleGraph (Fin n) |
      ∃ H : SimpleGraph (Fin n), specPoly H = specPoly G ∧
        ∃ k : ℕ, 2 ≤ k ∧ k < n ∧
          (∑ j, ∑ i, (H.adjMatrix ℚ ^ k) i j) ≠
          (∑ j, ∑ i, (G.adjMatrix ℚ ^ k) i j)} : ℝ) /
            (2 : ℝ) ^ n.choose 2) atTop (𝓝 0)

section
variable {n : ℕ}

/-- The total-entry functional on all matrix polynomials follows from
the first n moments, even if the walk matrix is singular. -/
theorem sum_poly (A B : Matrix (Fin n) (Fin n) ℚ)
    (h : A.charpoly = B.charpoly)
    (hw : ∀ k : ℕ, 0 < k → k < n →
      (∑ j, ∑ i, (A ^ k) i j) = (∑ j, ∑ i, (B ^ k) i j))
    (p : ℚ[X]) :
    (∑ j, ∑ i, (aeval A p) i j) = (∑ j, ∑ i, (aeval B p) i j) := by
  by_cases hn : n = 0
  · subst n; simp
  have hb : B.charpoly ≠ 1 := by
    intro he
    have e := B.charpoly_natDegree_eq_dim
    simp [he] at e
    omega
  have hd := natDegree_modByMonic_lt p B.charpoly_monic hb
  rw [charpoly_natDegree_eq_dim,Fintype.card_fin] at hd
  let L : Matrix (Fin n) (Fin n) ℚ →ₗ[ℚ] ℚ :=
    { toFun := fun M => ∑ j, ∑ i, M i j
      map_add' := by intros; simp [Finset.sum_add_distrib]
      map_smul' := by intros; simp [Finset.mul_sum] }
  change L (aeval A p) = L (aeval B p)
  rw [A.aeval_eq_aeval_mod_charpoly,B.aeval_eq_aeval_mod_charpoly,h,
      aeval_eq_sum_range' hd,aeval_eq_sum_range' hd,map_sum,map_sum]
  apply Finset.sum_congr rfl
  intro k hk
  rw [map_smul,map_smul]
  by_cases h0 : k = 0
  · simp [h0]
  · exact congrArg ((p %ₘ B.charpoly).coeff k • ·)
      (hw k (Nat.pos_of_ne_zero h0) (Finset.mem_range.mp hk))

theorem resolvent (A : Matrix (Fin n) (Fin n) ℚ) (x : ℚ) (q : ℚ[X])
    (hq : A.charpoly - C (A.charpoly.eval x) = (X - C x) * q)
    (hu : IsUnit (Matrix.scalar (Fin n) x - A).det) :
    aeval A q = A.charpoly.eval x • (Matrix.scalar (Fin n) x - A)⁻¹ := by
  have eq := congrArg (aeval A) hq
  rw [map_sub,map_mul,map_sub,aeval_X,aeval_C,aeval_C,aeval_self_charpoly,
    zero_sub] at eq
  have hs (t : ℚ) : algebraMap ℚ (Matrix (Fin n) (Fin n) ℚ) t = Matrix.scalar _ t := by
    rfl
  rw [hs x, Algebra.algebraMap_eq_smul_one, ← neg_sub (Matrix.scalar (Fin n) x) A,
    neg_mul,neg_inj] at eq
  let M := Matrix.scalar (Fin n) x - A
  calc
    aeval A q = M⁻¹ * (M * aeval A q) := by rw [← Matrix.mul_assoc,Matrix.nonsing_inv_mul _ hu,Matrix.one_mul]
    _ = _ := by rw [show M * aeval A q = _ from eq.symm, Matrix.mul_smul,Matrix.mul_one]

theorem rank_one (A : Matrix (Fin n) (Fin n) ℚ) (x : ℚ) (q : ℚ[X])
    (hq : A.charpoly - C (A.charpoly.eval x) = (X - C x) * q)
    (hx : A.charpoly.eval x ≠ 0) :
    (Matrix.scalar (Fin n) x - A + of (fun _ _ => (1 : ℚ))).det =
      A.charpoly.eval x + ∑ j, ∑ i, (aeval A q) i j := by
  have hu : IsUnit (Matrix.scalar (Fin n) x - A).det :=
    isUnit_iff_ne_zero.mpr (by rwa [← Matrix.eval_charpoly])
  let u := fun _ : Fin n => (1 : ℚ)
  have he : of (fun _ _ : Fin n => (1 : ℚ)) =
      replicateCol Unit u * replicateRow Unit u := by
    ext i j
    simp [Matrix.mul_apply,u]
  rw [he,det_add_replicateCol_mul_replicateRow hu,det_unique (n := Unit),← Matrix.eval_charpoly,
    resolvent A x q hq hu]
  simp [Matrix.mul_apply, u, Finset.mul_sum,mul_add]

theorem over_rat (G : SimpleGraph (Fin n)) :
    (G.adjMatrix ℚ).charpoly = Polynomial.map (Int.castRingHom ℚ) (specPoly G) := by
  rw [specPoly,← Matrix.charpoly_map]
  congr 1
  ext i j
  simp [SimpleGraph.adjMatrix_apply]

theorem complement (G J : SimpleGraph (Fin n)) (hj : J = Gᶜ) (x : ℚ) :
    (J.adjMatrix ℚ).charpoly.eval (-x-1) =
      (-1 : ℚ)^n * (Matrix.scalar (Fin n) x - G.adjMatrix ℚ +
        of (fun _ _ => (1 : ℚ))).det := by
  have he : Matrix.scalar (Fin n) (-x-1) - J.adjMatrix ℚ =
      -(Matrix.scalar (Fin n) x - G.adjMatrix ℚ + of (fun _ _ => (1 : ℚ))) := by
    ext i j
    by_cases h : i = j
    · subst j
      simp [Matrix.scalar_apply,hj,SimpleGraph.adjMatrix_apply]
      ring
    · by_cases ha : G.Adj i j <;>
        simp [Matrix.scalar_apply,hj,SimpleGraph.adjMatrix_apply,
          SimpleGraph.compl_adj,h,ha]
  rw [Matrix.eval_charpoly,he,det_neg,Fintype.card_fin]

theorem square_eval (A : Matrix (Fin n) (Fin n) ℚ) (x : ℚ) :
    (A^2).charpoly.eval (x^2) = A.charpoly.eval x * ((-1 : ℚ)^n * A.charpoly.eval (-x)) := by
  let diagX := Matrix.scalar (Fin n) x
  have hc : diagX * A = A * diagX := by
    change algebraMap ℚ (Matrix (Fin n) (Fin n) ℚ) x * A =
      A * algebraMap ℚ (Matrix (Fin n) (Fin n) ℚ) x
    exact Algebra.commutes x A
  have hm : Matrix.scalar (Fin n) (x^2) - A^2 =
      (diagX-A) * (-(Matrix.scalar (Fin n) (-x) - A)) := by
    rw [map_pow,map_neg,neg_sub,sub_neg_eq_add]
    change diagX^2 - A^2 = (diagX-A) * (A+diagX)
    rw [Matrix.sub_mul,Matrix.mul_add,Matrix.mul_add,hc,pow_two,pow_two]
    abel
  rw [Matrix.eval_charpoly,hm,det_mul,det_neg,Fintype.card_fin,
    Matrix.eval_charpoly,Matrix.eval_charpoly]

theorem square_poly (A B : Matrix (Fin n) (Fin n) ℚ) (hp : A.charpoly = B.charpoly) :
    (A^2).charpoly = (B^2).charpoly := by
  apply Polynomial.eq_of_infinite_eval_eq
  have inj : Function.Injective (fun i : ℕ => (i : ℚ)^2) := by
    intro i j h
    change (i : ℚ)^2 = (j : ℚ)^2 at h
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp h with h | h
    · exact_mod_cast h
    · have h' : (i : ℚ) = j := by linarith [Nat.cast_nonneg (α := ℚ) i, Nat.cast_nonneg (α := ℚ) j]
      exact_mod_cast h'
  apply (Set.infinite_range_of_injective inj).mono
  rintro _ ⟨i,rfl⟩
  simp only [Set.mem_ofPred_eq,square_eval,hp]

theorem length_one (G : SimpleGraph (Fin n)) :
    (∑ j, ∑ i, (G.adjMatrix ℚ ^ 1) i j) =
      Matrix.trace (G.adjMatrix ℚ ^ 2) := by
  rw [pow_one,pow_two,Matrix.trace]
  apply Finset.sum_congr rfl
  intro j _
  simp only [Matrix.diag_apply, Matrix.mul_apply]
  apply Finset.sum_congr rfl
  intro i _
  by_cases h : G.Adj i j
  · simp [SimpleGraph.adjMatrix_apply,h,h.symm]
  · have hh : ¬ G.Adj j i := fun t => h t.symm
    simp [SimpleGraph.adjMatrix_apply,h,hh]

/-- Short walks recover the complement on every cospectral fiber. -/
theorem recover (G H : SimpleGraph (Fin n)) (h : specPoly H = specPoly G)
    (hw : ∀ k : ℕ, 2 ≤ k → k < n →
      (∑ j, ∑ i, (H.adjMatrix ℚ ^ k) i j) = (∑ j, ∑ i, (G.adjMatrix ℚ ^ k) i j)) :
    specPoly Hᶜ = specPoly Gᶜ := by
  have hp : (H.adjMatrix ℚ).charpoly = (G.adjMatrix ℚ).charpoly := by
    rw [over_rat,over_rat,h]
  have hw' : ∀ k : ℕ, 0 < k → k < n →
      (∑ j, ∑ i, (H.adjMatrix ℚ ^ k) i j) = (∑ j, ∑ i, (G.adjMatrix ℚ ^ k) i j) := by
    intro k hk hn
    by_cases h1 : k = 1
    · subst k
      rw [length_one,length_one,Matrix.trace_eq_neg_charpoly_nextCoeff,
        Matrix.trace_eq_neg_charpoly_nextCoeff,square_poly _ _ hp]
    · exact hw _ (by omega) hn
  apply Polynomial.map_injective (Int.castRingHom ℚ) (Int.cast_injective (α := ℚ))
  rw [← over_rat,← over_rat]
  apply Polynomial.eq_of_infinite_eval_eq
  have hi := (Polynomial.finite_setOfPred_isRoot (G.adjMatrix ℚ).charpoly_monic.ne_zero).infinite_compl
  have hinj : Function.Injective (fun x : ℚ => -x-1) := by
    intro x y he
    change -x-1 = -y-1 at he
    exact neg_injective (sub_left_inj.mp he)
  apply (hi.image hinj.injOn).mono
  rintro _ ⟨x,hx,rfl⟩
  change (G.adjMatrix ℚ).charpoly.eval x ≠ 0 at hx
  obtain ⟨q,hq⟩ := Polynomial.X_sub_C_dvd_sub_C_eval (p := (G.adjMatrix ℚ).charpoly) (a := x)
  simp only [Set.mem_ofPred_eq]
  rw [complement H _ rfl,complement G _ rfl,rank_one (H.adjMatrix ℚ) x q (by rw [hp]; exact hq) (by rwa [hp]),
    rank_one _ x q hq hx,hp,sum_poly _ _ hp hw' q]

end

theorem main : H1 → H2 → type_of% @OMA.S_arxiv_2108_01888.main := by
  intro gen bad
  let D := fun n => {G : SimpleGraph (Fin n) | IsDS G}
  let S := fun n => {G : SimpleGraph (Fin n) |
      ∀ H : SimpleGraph (Fin n), specPoly H = specPoly G →
        specPoly Hᶜ = specPoly Gᶜ → Nonempty (G ≃g H)}
  let B := fun n => {G : SimpleGraph (Fin n) |
      ∃ H : SimpleGraph (Fin n), specPoly H = specPoly G ∧
        ∃ k : ℕ, 2 ≤ k ∧ k < n ∧
          (∑ j, ∑ i, (H.adjMatrix ℚ ^ k) i j) ≠
          (∑ j, ∑ i, (G.adjMatrix ℚ ^ k) i j)}
  have low (n) : S n ⊆ D n ∪ B n := by
    intro G hg
    by_cases h : G ∈ B n
    · exact Or.inr h
    · left
      intro H hh
      apply hg H hh
      apply recover G H hh
      intro k hk hn
      exact Classical.byContradiction fun e => h ⟨H,hh,k,hk,hn,e⟩
  have high (n) : D n ⊆ S n := by
    intro G hg H he _
    exact hg H he
  let T := fun n : ℕ => (2 : ℝ) ^ n.choose 2
  change Tendsto (fun n => ((S n).ncard : ℝ) / T n) atTop (𝓝 1) at gen
  change Tendsto (fun n => ((B n).ncard : ℝ) / T n) atTop (𝓝 0) at bad
  have lower := gen.sub bad
  rw [sub_zero] at lower
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le lower gen
  · intro n
    change ((S n).ncard : ℝ) / T n - ((B n).ncard : ℝ) / T n ≤ ((D n).ncard : ℝ) / T n
    rw [← sub_div]
    apply div_le_div_of_nonneg_right _ (pow_nonneg (by norm_num) _)
    rw [sub_le_iff_le_add]
    exact_mod_cast (Set.ncard_le_ncard (low n)).trans (Set.ncard_union_le (D n) (B n))
  · intro n
    exact div_le_div_of_nonneg_right (Nat.cast_le.mpr (Set.ncard_le_ncard (high n)))
      (pow_nonneg (by norm_num) _)

end OMA.R_arxiv_2108_01888_R1
