import OMAReductions.R_Green26_green_26_variants_open_R1

/-!
# Projective multiplicities in the permanent problem for additive bases

Source: https://www.cs.tau.ac.il/~nogaa/PDFS/Publications2/Additive%20bases%20of%20vector%20spaces%20over%20prime%20fields.pdf
Credit: @William7743

A finite-field moment computes the permanent of a stacked array and makes its
invariance under row operations explicit. If a projective line occurs p-1 times,
move it to the first coordinate and delete that row. Each invertible basis has
an invertible minor on the remaining rows; its deleted column is forced when
that basis contains one of the selected line columns. A witness in the quotient
therefore lifts without repeating columns. The number of bases is unchanged.
-/

namespace OMA.R_Green26_green_26_variants_open_R1_H2_R1

open Matrix

section
open Equiv Finset Matrix

variable {α β R : Type*} [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β]
  [CommSemiring R]

/-- Relabelling rows and columns by the same equivalence preserves the permanent. -/
theorem permanent_submatrix_equiv (M : Matrix α α R) (e : β ≃ α) :
    (M.submatrix e e).permanent = M.permanent := by
  unfold Matrix.permanent
  refine Fintype.sum_equiv (e.permCongr) _ _ fun σ => ?_
  refine Fintype.prod_equiv e _ _ fun i => ?_
  simp [Matrix.submatrix, Equiv.permCongr_apply]

/-- The permanent of an upper block-triangular matrix factors over its diagonal blocks. -/
theorem permanent_fromBlocks_zero₂₁ (A : Matrix α α R) (B : Matrix α β R)
    (D : Matrix β β R) :
    (Matrix.fromBlocks A B 0 D).permanent = A.permanent * D.permanent := by
  classical
  simp_rw [Matrix.permanent]
  rw [sum_mul_sum, ← sum_product', univ_product_univ]
  symm
  let blockPerms := ((Perm.sumCongrHom α β).range : Set (Perm (α ⊕ β))).toFinset
  have hvanish (σ : Perm (α ⊕ β)) (hσ : σ ∉ blockPerms) :
      ∏ i, Matrix.fromBlocks A B 0 D (σ i) i = 0 := by
    have hcross : ¬ ∀ x, ∃ y, Sum.inl y = σ (Sum.inl x) := by
      intro h
      apply hσ
      apply Set.mem_toFinset.mpr
      apply Perm.mem_sumCongrHom_range_of_perm_mapsTo_inl
      rintro _ ⟨x, rfl⟩
      exact h x
    obtain ⟨a, ha⟩ := not_forall.mp hcross
    rcases hx : σ (Sum.inl a) with a' | b
    · exact (ha ⟨a', hx.symm⟩).elim
    · refine prod_eq_zero (mem_univ (Sum.inl a)) ?_
      rw [hx, Matrix.fromBlocks_apply₂₁, Matrix.zero_apply]
  rw [← sum_subset (subset_univ blockPerms) (fun σ _ hσ => hvanish σ hσ)]
  refine sum_nbij (fun σ : Perm α × Perm β => σ.1.sumCongr σ.2) ?_ ?_ ?_ ?_
  · intro σ _
    exact Set.mem_toFinset.mpr ⟨σ, rfl⟩
  · intro σ _ τ _ h
    have h' := DFunLike.congr_fun h
    apply Prod.ext
    · exact Equiv.ext fun i => Sum.inl.inj (h' (Sum.inl i))
    · exact Equiv.ext fun i => Sum.inr.inj (h' (Sum.inr i))
  · intro σ hσ
    obtain ⟨τ, rfl⟩ := Set.mem_toFinset.mp hσ
    exact ⟨τ, mem_univ _, rfl⟩
  · rintro ⟨σ, τ⟩ _
    rw [Fintype.prod_sum_type]
    simp only [Equiv.sumCongr_apply, Sum.map_inl, Sum.map_inr, Matrix.fromBlocks_apply₁₁,
      Matrix.fromBlocks_apply₂₂]
end

section
variable {p n : ℕ} [Fact p.Prime]

/-- Deleting row zero and a suitable column of an invertible matrix leaves an invertible minor. -/
theorem exists_isUnit_det_submatrix_succ_succAbove
    (B : Matrix (Fin (n + 1)) (Fin (n + 1)) (ZMod p)) (hB : IsUnit B.det) :
    ∃ j : Fin (n + 1), IsUnit (B.submatrix Fin.succ j.succAbove).det := by
  classical
  by_contra! h
  apply hB.ne_zero
  rw [Matrix.det_succ_row_zero]
  apply Finset.sum_eq_zero
  intro j _
  have hz : (B.submatrix Fin.succ j.succAbove).det = 0 := by
    by_contra hne
    exact h j (isUnit_iff_ne_zero.mpr hne)
  rw [hz, mul_zero]

/-- A column supported on row zero must be deleted to obtain an invertible minor. -/
theorem eq_of_isUnit_det_submatrix_succ_succAbove_of_zero_column
    (B : Matrix (Fin (n + 1)) (Fin (n + 1)) (ZMod p)) {c j : Fin (n + 1)}
    (hc : ∀ i : Fin n, B i.succ c = 0)
    (hj : IsUnit (B.submatrix Fin.succ j.succAbove).det) :
    j = c := by
  by_contra h
  have hmem : c ∈ Set.range j.succAbove := by
    rw [Fin.range_succAbove]
    simpa using Ne.symm h
  obtain ⟨k, rfl⟩ := hmem
  exact hj.ne_zero (Matrix.det_eq_zero_of_column_eq_zero k hc)
end

section
private theorem exists_normalizer_of_pivot {K ι : Type*} [Field K] [Fintype ι]
    [DecidableEq ι] (v : ι → K) (j : ι) (hj : v j ≠ 0) :
    ∃ U : Matrix ι ι K, IsUnit U.det ∧ U.mulVec v = Pi.single j 1 := by
  let f : (ι → K) →ₗ[K] ι → K :=
    { toFun := fun x i => if i = j then (v j)⁻¹ * x j else x i - ((v j)⁻¹ * x j) * v i
      map_add' := by
        intro x y
        funext i
        by_cases hi : i = j <;> simp [hi] <;> ring
      map_smul' := by
        intro c x
        funext i
        by_cases hi : i = j <;> simp [hi] <;> ring }
  let g : (ι → K) →ₗ[K] ι → K :=
    { toFun := fun x i => if i = j then v j * x j else x i + x j * v i
      map_add' := by
        intro x y
        funext i
        by_cases hi : i = j <;> simp [hi] <;> ring
      map_smul' := by
        intro c x
        funext i
        by_cases hi : i = j <;> simp [hi] <;> ring }
  refine ⟨LinearMap.toMatrix' f, ?_, ?_⟩
  · apply Matrix.isUnit_det_of_left_inverse (B := LinearMap.toMatrix' g)
    apply Matrix.toLin'.injective
    simp only [Matrix.toLin'_mul, Matrix.toLin'_toMatrix', Matrix.toLin'_one]
    ext x i
    by_cases hi : i = j
    · simp [f, g, hi, hj]
    · simp [f, g, hi]
  · rw [LinearMap.toMatrix'_mulVec]
    funext i
    by_cases hi : i = j <;> simp [f, hi, hj]

theorem exists_normalizer {K ι : Type*} [Field K] [Fintype ι] [DecidableEq ι]
    (v : ι → K) (hv : v ≠ 0) (j : ι) :
    ∃ U : Matrix ι ι K, IsUnit U.det ∧ U.mulVec v = Pi.single j 1 := by
  obtain ⟨k, hk⟩ : ∃ k, v k ≠ 0 := by
    by_contra! h
    exact hv (funext h)
  let S := Matrix.swap K j k
  have hS : S.mulVec v j ≠ 0 := by simpa [S] using hk
  obtain ⟨A, hA, hAv⟩ := exists_normalizer_of_pivot (S.mulVec v) j hS
  refine ⟨A * S, ?_, ?_⟩
  · rw [Matrix.det_mul]
    refine hA.mul (Matrix.isUnit_det_of_left_inverse (B := S) ?_)
    exact Matrix.swap_mul_self j k
  · simpa only [Matrix.mulVec_mulVec] using hAv


end

private theorem lift_line {p n C : ℕ} (hp : p.Prime)
    (B : Fin C → Matrix (Fin (n+1)) (Fin (n+1)) (ZMod p))
    (del : Fin C → Fin (n+1))
    (heavy : Fin (p-1) ↪ Fin C × Fin (n+1))
    (top : ∀ j, B (heavy j).1 0 (heavy j).2 ≠ 0)
    (bot : ∀ j (i : Fin n), B (heavy j).1 i.succ (heavy j).2 = 0)
    (skip : ∀ j, del (heavy j).1 = (heavy j).2)
    (small : Fin (p-1) × Fin n ↪ Fin C × Fin n)
    (good : (Matrix.of fun r c : Fin (p-1) × Fin n =>
      B (small c).1 r.2.succ ((del (small c).1).succAbove (small c).2)).permanent ≠ 0) :
    ∃ σ : Fin (p-1) × Fin (n+1) ↪ Fin C × Fin (n+1),
      (Matrix.of fun r c : Fin (p-1) × Fin (n+1) => B (σ c).1 r.2 (σ c).2).permanent ≠ 0 := by
  classical
  let : Fact p.Prime := ⟨hp⟩
  let e : Fin (p-1) ⊕ (Fin (p-1) × Fin n) ≃ Fin (p-1) × Fin (n+1) := {
    toFun := Sum.elim (fun i => (i,0)) (fun j => (j.1,j.2.succ))
    invFun := fun j => Fin.cases (.inl j.1) (fun i => .inr (j.1,i)) j.2
    left_inv := by rintro (i | ⟨j,l⟩) <;> simp
    right_inv := by rintro ⟨j,i⟩; refine Fin.cases ?_ (fun l => ?_) i <;> simp }
  let embed : Fin C × Fin n ↪ Fin C × Fin (n+1) := {
    toFun := fun x => (x.1, (del x.1).succAbove x.2)
    inj' := by
      rintro ⟨a,b⟩ ⟨c,d⟩ h
      obtain ⟨rfl,hb⟩ := Prod.mk.inj h
      exact Prod.ext rfl (Fin.succAbove_right_injective hb) }
  let f := small.trans embed
  have sep (i : Fin (p-1)) (j : Fin (p-1) × Fin n) : heavy i ≠ f j := by
    intro eqn
    have h1 : (heavy i).1 = (small j).1 := congrArg Prod.fst eqn
    have h2 : (heavy i).2 = (del (small j).1).succAbove (small j).2 := congrArg Prod.snd eqn
    rw [← skip i, h1] at h2
    exact Fin.ne_succAbove _ _ h2
  let join : Fin (p-1) ⊕ (Fin (p-1) × Fin n) ↪ Fin C × Fin (n+1) := {
    toFun := Sum.elim heavy f
    inj' := by
      rintro (i | j) (l | m) h
      · exact congrArg Sum.inl (heavy.injective h)
      · exact (sep i m h).elim
      · exact (sep l j h.symm).elim
      · exact congrArg Sum.inr (f.injective h) }
  let σ := e.symm.toEmbedding.trans join
  refine ⟨σ,?_⟩
  let M := Matrix.of fun r c : Fin (p-1) × Fin (n+1) => B (σ c).1 r.2 (σ c).2
  let A := Matrix.of fun (_ j : Fin (p-1)) => B (heavy j).1 0 (heavy j).2
  let U := Matrix.of fun (_ : Fin (p-1)) (j : Fin (p-1) × Fin n) => B (f j).1 0 (f j).2
  let D := Matrix.of fun r c : Fin (p-1) × Fin n => B (f c).1 r.2.succ (f c).2
  have eqn : M.submatrix e e = Matrix.fromBlocks A U 0 D := by
    ext r c
    have cancel (x) : σ (e x) = join x := by simp [σ]
    cases r <;> cases c <;> simp only [Matrix.submatrix_apply,M,Matrix.of_apply,cancel]
    · rfl
    · rfl
    · apply bot
    · rfl
  have factor : A.permanent = ((p-1).factorial : ZMod p) * ∏ j, B (heavy j).1 0 (heavy j).2 := by
    simp [Matrix.permanent,A,Fintype.card_perm]
  have nz : ((p-1).factorial : ZMod p) ≠ 0 := by
    rw [ne_eq,ZMod.natCast_eq_zero_iff,hp.dvd_factorial]
    have := hp.pos
    omega
  change M.permanent ≠ 0
  rw [← permanent_submatrix_equiv M e, eqn,permanent_fromBlocks_zero₂₁,factor]
  exact mul_ne_zero (mul_ne_zero nz (Finset.prod_ne_zero_iff.mpr fun j _ => top j)) good

open Finset
open scoped BigOperators

private theorem card_filter_permRows {k n : ℕ} (f : (Fin k × Fin n) → Fin n) :
    (univ.filter fun π : Equiv.Perm (Fin k × Fin n) => (fun j => (π j).2) = f).card =
      if ∀ i, (univ.filter fun j => f j = i).card = k then k.factorial ^ n else 0 := by
  classical
  -- A lifting permutation restricts to a bijection from each fiber to the copies of its row.
  let restrictFiber (π : Equiv.Perm (Fin k × Fin n)) (hπ : (fun j => (π j).2) = f)
      (i : Fin n) : {j : Fin k × Fin n // f j = i} ≃ Fin k :=
    { toFun := fun j => (π j.val).1
      invFun := fun r => ⟨π.symm (r, i), by
        rw [← hπ]
        exact congrArg Prod.snd (π.apply_symm_apply (r, i))⟩
      left_inv := by
        intro j
        apply Subtype.ext
        apply π.injective
        rw [Equiv.apply_symm_apply]
        exact Prod.ext rfl ((congrFun hπ j.val).trans j.property).symm
      right_inv := fun r => congrArg Prod.fst (π.apply_symm_apply (r, i)) }
  by_cases hf : ∀ i, (univ.filter fun j => f j = i).card = k
  · rw [if_pos hf, ← Fintype.card_subtype]
    -- Conversely, put together independent bijections on the fibers.
    let assemble (e : ∀ i : Fin n, {j : Fin k × Fin n // f j = i} ≃ Fin k) :
        Equiv.Perm (Fin k × Fin n) :=
      { toFun := fun j => (e (f j) ⟨j, rfl⟩, f j)
        invFun := fun r => ((e r.2).symm r.1).val
        left_inv := fun j => congrArg Subtype.val ((e (f j)).symm_apply_apply ⟨j, rfl⟩)
        right_inv := by
          rintro ⟨a, i⟩
          change (e (f ((e i).symm a).val) ⟨_, rfl⟩, f ((e i).symm a).val) = (a, i)
          have h := (e i).apply_symm_apply a
          generalize (e i).symm a = j at h ⊢
          rcases j with ⟨j, hj⟩
          subst i
          exact Prod.ext h rfl }
    let lifts :
        {π : Equiv.Perm (Fin k × Fin n) // (fun j => (π j).2) = f} ≃
          (∀ i : Fin n, {j : Fin k × Fin n // f j = i} ≃ Fin k) :=
      { toFun := fun π => restrictFiber π.val π.property
        invFun := fun e => ⟨assemble e, rfl⟩
        left_inv := by
          intro π
          apply Subtype.ext
          apply Equiv.ext
          intro j
          change ((π.val j).1, f j) = π.val j
          exact Prod.ext rfl (congrFun π.property j).symm
        right_inv := by
          intro e
          funext i
          refine Equiv.ext fun ⟨j, hj⟩ => ?_
          change e (f j) ⟨j, rfl⟩ = e i ⟨j, hj⟩
          cases hj
          rfl }
    let e (i : Fin n) : {j : Fin k × Fin n // f j = i} ≃ Fin k :=
      Fintype.equivFinOfCardEq ((Fintype.card_subtype _).trans (hf i))
    have h := Fintype.card_congr (lifts.trans
      (Equiv.piCongrRight fun i => Equiv.equivCongr (e i) (Equiv.refl (Fin k))))
    rw [Fintype.card_pi_const, Fintype.card_perm, Fintype.card_fin] at h
    exact h
  · rw [if_neg hf, Finset.card_eq_zero]
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro π hπ
    exact hf fun i => by
      rw [← Fintype.card_subtype,
        Fintype.card_congr (restrictFiber π (Finset.mem_filter.mp hπ).2 i), Fintype.card_fin]

/-- Group the permanent of a stack of `k` identical row blocks by the original row
chosen at each column. A balanced choice occurs `(k!)^n` times. -/
theorem permanent_stacked {k n : ℕ} {R : Type*} [CommSemiring R]
    (A : Matrix (Fin n) (Fin k × Fin n) R) :
    (Matrix.of fun r c : Fin k × Fin n => A r.2 c).permanent =
      ∑ f : (Fin k × Fin n) → Fin n,
        (if ∀ i, (univ.filter fun j => f j = i).card = k then (k.factorial : R) ^ n else 0) *
          ∏ j, A (f j) j := by
  classical
  let permRows (π : Equiv.Perm (Fin k × Fin n)) : (Fin k × Fin n) → Fin n :=
    fun j => (π j).2
  change (∑ π : Equiv.Perm (Fin k × Fin n), ∏ j, A (permRows π j) j) = _
  rw [← sum_fiberwise univ permRows (fun π => ∏ j, A (permRows π j) j)]
  refine sum_congr rfl fun f _ => ?_
  calc
    _ = ∑ _π ∈ univ.filter (fun π => permRows π = f), ∏ j, A (f j) j :=
      sum_congr rfl fun π hπ => by rw [(mem_filter.mp hπ).2]
    _ = _ := by
      rw [sum_const, nsmul_eq_mul, card_filter_permRows]
      split <;> simp_all

open scoped BigOperators

private theorem sum_pow_sub_one (p : ℕ) [Fact p.Prime] :
    ∑ a : ZMod p, a ^ (p - 1) = -1 := by
  have hpos : p - 1 ≠ 0 := by
    have hp := (Fact.out : p.Prime).two_le
    omega
  calc
    ∑ a : ZMod p, a ^ (p - 1) =
        ∑ a : ZMod p, (1 - if a = 0 then 1 else 0 : ZMod p) := by
      refine Finset.sum_congr rfl fun a _ => ?_
      by_cases ha : a = 0
      · simp [ha, hpos]
      · simp [ha, ZMod.pow_card_sub_one_eq_one ha]
    _ = -1 := by simp [Finset.sum_sub_distrib, ZMod.card]

private theorem fiber_moment (p n : ℕ) [Fact p.Prime] (f : (Fin (p - 1) × Fin n) → Fin n) :
    (∑ x : Fin n → ZMod p, ∏ j, x (f j)) =
      if ∀ i, (Finset.univ.filter fun j => f j = i).card = p - 1 then
        (-1 : ZMod p) ^ n else 0 := by
  classical
  let d (i : Fin n) : ℕ := (Finset.univ.filter fun j => f j = i).card
  change _ = if ∀ i, d i = p - 1 then (-1 : ZMod p) ^ n else 0
  have htotal : ∑ i, d i = n * (p - 1) := by
    have hcard : (Finset.univ : Finset (Fin (p - 1) × Fin n)).card = ∑ i, d i :=
      Finset.card_eq_sum_card_fiberwise (t := Finset.univ) (fun _ _ => Finset.mem_univ _)
    simpa [Nat.mul_comm] using hcard.symm
  have hfactor (x : Fin n → ZMod p) : ∏ j, x (f j) = ∏ i, x i ^ d i := by
    rw [← Finset.prod_fiberwise' Finset.univ f x]
    simp only [Finset.prod_const, d]
  simp_rw [hfactor]
  rw [← Fintype.prod_sum (fun (i : Fin n) (a : ZMod p) => a ^ d i)]
  by_cases hbalanced : ∀ i, d i = p - 1
  · simp [hbalanced, sum_pow_sub_one]
  · rw [if_neg hbalanced]
    have hsmall : ∃ i, d i < p - 1 := by
      by_contra! hlarge
      apply hbalanced
      intro i
      apply le_antisymm _ (hlarge i)
      by_contra! hi
      have hlt : (∑ _ : Fin n, (p - 1)) < ∑ j, d j :=
        Finset.sum_lt_sum (fun j _ => hlarge j) ⟨i, Finset.mem_univ i, hi⟩
      simp [htotal] at hlt
    obtain ⟨i, hi⟩ := hsmall
    apply Finset.prod_eq_zero (Finset.mem_univ i)
    exact FiniteField.sum_pow_lt_card_sub_one (ZMod p) (d i) (by simpa [ZMod.card] using hi)

theorem field_moment (p n : ℕ) [Fact p.Prime]
    (A : Matrix (Fin n) (Fin (p - 1) × Fin n) (ZMod p)) :
    (∑ x : Fin n → ZMod p, ∏ j, ∑ i, x i * A i j) =
      ∑ f : (Fin (p - 1) × Fin n) → Fin n,
        (if ∀ i, (Finset.univ.filter fun j => f j = i).card = p - 1 then
          (-1 : ZMod p) ^ n else 0) * ∏ j, A (f j) j := by
  classical
  simp_rw [Fintype.prod_sum (fun j i => _), Finset.prod_mul_distrib]
  rw [Finset.sum_comm]
  simp_rw [← Finset.sum_mul, fiber_moment]

/-- A full-degree sum over the finite vector space computes the stacked permanent. -/
def H1 : Prop :=
  ∀ p : ℕ, ∀ [Fact p.Prime], ∀ n : ℕ, ∀ A : Matrix (Fin n) (Fin (p-1) × Fin n) (ZMod p),
    (Matrix.of fun r c : Fin (p-1) × Fin n => A r.2 c).permanent =
      ∑ x : Fin n → ZMod p, ∏ c, ∑ i, x i * A i c

/-- Find the submatrix for a pool in which each projective direction occurs
at most p-2 times, counting columns across all the bases. -/
def H2 : Prop :=
  ∀ p : ℕ, p.Prime → 5 ≤ p → ∃ C : ℕ, ∀ n : ℕ,
    ∀ B : Fin C → Matrix (Fin n) (Fin n) (ZMod p), (∀ i, IsUnit (B i).det) →
      (¬ ∃ (v : Fin n → ZMod p) (τ : Fin (p-1) ↪ Fin C × Fin n), v ≠ 0 ∧
        ∀ j, ∃ z : ZMod p, z ≠ 0 ∧ ∀ i, B (τ j).1 i (τ j).2 = z * v i) →
      ∃ σ : Fin (p-1) × Fin n ↪ Fin C × Fin n,
        (Matrix.of fun r c : Fin (p-1) × Fin n => B (σ c).1 r.2 (σ c).2).permanent ≠ 0

theorem moment_formula : H1 := by
  intro p hp n A
  rw [permanent_stacked,field_moment, ZMod.wilsons_lemma]

private theorem row_invariance (moment : H1) {p n : ℕ} (hp : p.Prime)
    (U : Matrix (Fin n) (Fin n) (ZMod p)) (hu : IsUnit U.det)
    (A : Matrix (Fin n) (Fin (p-1) × Fin n) (ZMod p)) :
    (Matrix.of fun r c : Fin (p-1) × Fin n => (U*A) r.2 c).permanent =
      (Matrix.of fun r c : Fin (p-1) × Fin n => A r.2 c).permanent := by
  classical
  let : Fact p.Prime := ⟨hp⟩
  rw [moment p n (U*A), moment p n A]
  let e : (Fin n → ZMod p) ≃ (Fin n → ZMod p) := {
    toFun := fun x => vecMul x U
    invFun := fun x => vecMul x U⁻¹
    left_inv := fun x => by simp [vecMul_vecMul, U.mul_nonsing_inv hu]
    right_inv := fun x => by simp [vecMul_vecMul, U.nonsing_inv_mul hu] }
  change (∑ x, ∏ c, vecMul x (U*A) c) = ∑ x, ∏ c, vecMul x A c
  simp_rw [← vecMul_vecMul]
  exact e.sum_comp (fun x => ∏ c, vecMul x A c)

theorem main : H1 → H2 → OMA.R_Green26_green_26_variants_open_R1.H2 := by
  classical
  intro moment light p hp p5
  let : Fact p.Prime := ⟨hp⟩
  obtain ⟨C,solve⟩ := light p hp p5
  refine ⟨C,?_⟩
  intro n
  induction n with
  | zero =>
    intro B _
    refine ⟨Function.Embedding.ofIsEmpty,?_⟩
    simp [Matrix.permanent]
  | succ n ih =>
    intro B inv
    by_cases rep : ∃ (v : Fin (n+1) → ZMod p) (τ : Fin (p-1) ↪ Fin C × Fin (n+1)), v ≠ 0 ∧
        ∀ j, ∃ z : ZMod p, z ≠ 0 ∧ ∀ i, B (τ j).1 i (τ j).2 = z * v i
    · obtain ⟨v,τ,vne,columns⟩ := rep
      choose z nz hz using columns
      obtain ⟨U,unitU,hv⟩ := exists_normalizer v vne 0
      let N (i : Fin C) := U * B i
      have nunit (i : Fin C) : IsUnit (N i).det := by
        rw [show N i = U * B i from rfl, Matrix.det_mul]
        exact unitU.mul (inv i)
      have hcol (j : Fin (p-1)) (i : Fin (n+1)) :
          N (τ j).1 i (τ j).2 = z j * (Pi.single (0 : Fin (n+1)) (1 : ZMod p) : Fin (n+1) → ZMod p) i := by
        rw [← hv]
        change (∑ l, U i l * B (τ j).1 l (τ j).2) = z j * ∑ l, U i l * v l
        simp_rw [hz j]
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun l _ => by ring
      have top (j) : N (τ j).1 0 (τ j).2 ≠ 0 := by simpa [hcol] using nz j
      have below (j) (i : Fin n) : N (τ j).1 i.succ (τ j).2 = 0 := by simp [hcol]
      choose del unitD using fun i => exists_isUnit_det_submatrix_succ_succAbove (N i) (nunit i)
      have skip (j) : del (τ j).1 = (τ j).2 :=
        eq_of_isUnit_det_submatrix_succ_succAbove_of_zero_column _ (below j) (unitD _)
      obtain ⟨small,good⟩ := ih (fun i => (N i).submatrix Fin.succ (del i).succAbove) unitD
      obtain ⟨σ,cert⟩ := lift_line hp N del τ top below skip small good
      refine ⟨σ,?_⟩
      let A := Matrix.of fun i (c : Fin (p-1) × Fin (n+1)) => B (σ c).1 i (σ c).2
      exact (row_invariance moment hp U unitU A) ▸ cert
    · exact solve (n+1) B inv rep

theorem light_pool_iff : OMA.R_Green26_green_26_variants_open_R1.H2 ↔ H2 := by
  constructor
  · intro full p hp p5
    obtain ⟨C,hC⟩ := full p hp p5
    exact ⟨C,fun n B hB _ => hC n B hB⟩
  · exact main moment_formula

/-- Repeating one arbitrary invertible basis p-1 times gives an exact value
independent of the basis. -/
theorem repeated_basis {p n : ℕ} (hp : p.Prime) (B : Matrix (Fin n) (Fin n) (ZMod p))
    (hB : IsUnit B.det) :
    (Matrix.of fun r c : Fin (p-1) × Fin n => B r.2 c.2).permanent = (-1 : ZMod p)^n := by
  classical
  let : Fact p.Prime := ⟨hp⟩
  let A := Matrix.of fun (i : Fin n) (c : Fin (p-1) × Fin n) =>
    if i=c.2 then (1 : ZMod p) else 0
  have flat (r : Fin n) (c : Fin (p-1) × Fin n) : (B*A) r c = B r c.2 := by
    simp [Matrix.mul_apply,A]
  have invariant := row_invariance moment_formula hp B hB A
  simp_rw [flat] at invariant
  rw [invariant, moment_formula p n A]
  have pick (x : Fin n → ZMod p) (j : Fin (p-1) × Fin n) : ∑ i, x i * A i j = x j.2 := by
    simp [A]
  simp_rw [pick]
  have balance (i : Fin n) :
      (Finset.univ.filter fun j : Fin (p-1) × Fin n => j.2 = i).card = p-1 := by
    rw [show (Finset.univ.filter fun j : Fin (p-1) × Fin n => j.2 = i) =
      Finset.univ ×ˢ {i} by ext ⟨j,l⟩; simp [eq_comm]]
    simp
  simpa only [if_pos balance] using fiber_moment p n (fun j => j.2)

end OMA.R_Green26_green_26_variants_open_R1_H2_R1
