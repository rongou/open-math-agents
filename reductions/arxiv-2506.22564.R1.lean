import OMAStatements.S_arxiv_2506_22564

/-!
# Reduction R1 of arXiv:2506.22564, Conjecture 1

Part (1) follows by induction on `n` at fixed `c` from one base case per `c` (H1);
part (2) is kept as H2.

Induction step (`step`): from a very-efficient configuration for `(n, c)` that also satisfies a
quartic-generation condition (the last conjunct of H1, a "slice" system with only the zero solution),
build one for `(n + 1, c)`: the old points padded with `0`, plus copies of `c + 1` chosen points with
new coordinate `1`. The rows of the system are rewritten without determinants (`linearPart_eq_zero_iff`,
via a Schur complement): `y (η + θ) = ∑ c_θ(b) y (η + b)`, `c_θ` the interpolation coefficients of `θ`.
-/

namespace OMA.R_arxiv_2506_22564_R1

open OMA.S_arxiv_2506_22564 Matrix

open scoped BigOperators


lemma list_sum_range (c : ℕ) (g : ℕ → ℕ) : ((List.range c).map g).sum = ∑ j ∈ Finset.range c, g j := by
  induction c with
  | zero => simp
  | succ c ih => simp [List.range_succ, Finset.sum_range_succ, ih]

lemma blockRank_eq (n c : ℕ) (hcn : c ≤ n) :
    blockRank n c = (n + 1) + (((List.finRange n).take c).map (fun i : Fin n => n - (i : ℕ))).sum := by
  rw [List.map_take, show (fun i : Fin n => n - (i : ℕ)) = (fun j => n - j) ∘ Fin.val from rfl, ← List.map_map,
    List.map_coe_finRange_eq_range, ← List.map_take, List.take_range, min_eq_left hcn, list_sum_range]
  unfold blockRank
  rw [Finset.sum_range_succ', Nat.add_comm]
  congr 1
  refine Finset.sum_congr rfl fun j _ => ?_
  omega

lemma length_block (n : ℕ) (i : Fin n) :
    ((List.finRange n).filter fun j => decide (i ≤ j)).length = n - i := by
  have h := List.toFinset_card_of_nodup ((List.nodup_finRange n).filter (fun j => decide (i ≤ j)))
  rw [← h, List.toFinset_filter, List.toFinset_finRange]
  simp only [decide_eq_true_eq]
  rw [show (Finset.univ.filter fun x : Fin n => i ≤ x) = Finset.Ici i by ext; simp]
  simp

lemma basis_eq (n c : ℕ) (hcn : c ≤ n) :
    monomialBasis n (blockRank n c) =
      (0 :: ((List.finRange n).map variableExponent ++
        ((List.finRange n).take c).flatMap fun i =>
          ((List.finRange n).filter fun j => i ≤ j).map fun j =>
            variableExponent i + variableExponent j)) := by
  unfold monomialBasis
  rw [blockRank_eq n c hcn]
  set blk : Fin n → List (Exponents n) := fun i =>
    ((List.finRange n).filter fun j => i ≤ j).map fun j => variableExponent i + variableExponent j
  have hsplit : (List.finRange n).flatMap blk =
      ((List.finRange n).take c).flatMap blk ++ ((List.finRange n).drop c).flatMap blk := by
    rw [← List.flatMap_append, List.take_append_drop]
  rw [hsplit, ← List.append_assoc, ← List.cons_append, List.take_left']
  simp only [List.length_cons, List.length_append, List.length_map, List.length_finRange,
    List.length_flatMap, blk, length_block]
  rw [List.map_take]
  omega

lemma degree_add {n : ℕ} (a b : Exponents n) : degree (a + b) = degree a + degree b := by
  simp [degree, Finset.sum_add_distrib]

lemma ve_apply {n : ℕ} (i j : Fin n) : variableExponent i j = if j = i then 1 else 0 := rfl

lemma degree_ve {n : ℕ} (i : Fin n) : degree (variableExponent i) = 1 := by
  simp [degree, variableExponent]

lemma degree_zero' (n : ℕ) : degree (0 : Exponents n) = 0 := by simp [degree]

lemma degree_eq_zero_iff {n : ℕ} (α : Exponents n) : degree α = 0 ↔ α = 0 := by
  constructor
  · intro h; funext i
    have := (Finset.sum_eq_zero_iff.mp h) i (Finset.mem_univ i)
    simpa using this
  · rintro rfl; exact degree_zero' n

lemma le_degree {n : ℕ} (α : Exponents n) (i : Fin n) : α i ≤ degree α :=
  Finset.single_le_sum (fun j _ => Nat.zero_le (α j)) (Finset.mem_univ i)

lemma exists_ne_zero_of_degree_pos {n : ℕ} {α : Exponents n} (h : 0 < degree α) : ∃ i, α i ≠ 0 := by
  by_contra hc
  push Not at hc
  have : α = 0 := funext hc
  rw [this, degree_zero'] at h
  omega

/-- Subtract one from coordinate `a`. -/
lemma degree_sub_ve {n : ℕ} (α : Exponents n) (a : Fin n) (ha : α a ≠ 0) :
    degree (α - variableExponent a) + 1 = degree α ∧ α - variableExponent a + variableExponent a = α := by
  have hfun : α - variableExponent a + variableExponent a = α := by
    funext j
    simp only [Pi.add_apply, Pi.sub_apply, ve_apply]
    split_ifs with h
    · subst h; omega
    · omega
  refine ⟨?_, hfun⟩
  conv_rhs => rw [← hfun]
  rw [degree_add, degree_ve]

lemma eq_ve_of_degree_one {n : ℕ} {α : Exponents n} (h : degree α = 1) : ∃ b, α = variableExponent b := by
  obtain ⟨b, hb⟩ := exists_ne_zero_of_degree_pos (by omega : 0 < degree α)
  obtain ⟨h1, h2⟩ := degree_sub_ve α b hb
  rw [h] at h1
  have : α - variableExponent b = 0 := (degree_eq_zero_iff _).mp (by omega)
  exact ⟨b, by rw [← h2, this, zero_add]⟩

lemma eq_ve_add_ve_of_degree_two {n : ℕ} {α : Exponents n} (h : degree α = 2) :
    ∃ a b, a ≤ b ∧ α = variableExponent a + variableExponent b := by
  obtain ⟨a, ha⟩ := exists_ne_zero_of_degree_pos (by omega : 0 < degree α)
  obtain ⟨h1, h2⟩ := degree_sub_ve α a ha
  obtain ⟨b, hb⟩ := eq_ve_of_degree_one (by omega : degree (α - variableExponent a) = 1)
  rw [hb] at h2
  rcases le_total a b with hab | hab
  · exact ⟨a, b, hab, by rw [← h2, add_comm]⟩
  · exact ⟨b, a, hab, h2.symm⟩

lemma mem_take_finRange {n c : ℕ} (i : Fin n) : i ∈ (List.finRange n).take c ↔ (i : ℕ) < c := by
  rw [List.mem_take_iff_getElem]
  constructor
  · rintro ⟨k, hk, rfl⟩
    simp only [List.getElem_finRange, Fin.cast_mk]
    omega
  · intro hi
    refine ⟨i, by simp; omega, ?_⟩
    simp

lemma ve_add_ve_apply_left {n : ℕ} (a b : Fin n) : (variableExponent a + variableExponent b) a ≠ 0 := by
  simp [ve_apply]

lemma mem_basis_iff (n c : ℕ) (hcn : c ≤ n) (α : Exponents n) :
    α ∈ monomialBasis n (blockRank n c) ↔
      degree α ≤ 1 ∨ (degree α = 2 ∧ ∃ i : Fin n, (i : ℕ) < c ∧ α i ≠ 0) := by
  rw [basis_eq n c hcn]
  simp only [List.mem_cons, List.mem_append, List.mem_map, List.mem_finRange, true_and, List.mem_flatMap,
    List.mem_filter, decide_eq_true_eq, mem_take_finRange]
  constructor
  · rintro (rfl | ⟨i, rfl⟩ | ⟨i, hi, j, hij, rfl⟩)
    · left; simp [degree_zero']
    · left; simp [degree_ve]
    · right
      refine ⟨by rw [degree_add, degree_ve, degree_ve], i, hi, ve_add_ve_apply_left i j⟩
  · rintro (h | ⟨h2, i0, hi0, hα⟩)
    · rcases Nat.le_one_iff_eq_zero_or_eq_one.mp h with h0 | h1
      · left; exact (degree_eq_zero_iff α).mp h0
      · right; left
        obtain ⟨b, rfl⟩ := eq_ve_of_degree_one h1
        exact ⟨b, rfl⟩
    · right; right
      obtain ⟨a, b, hab, rfl⟩ := eq_ve_add_ve_of_degree_two h2
      have hai : a ≤ i0 := by
        simp only [Pi.add_apply, ve_apply] at hα
        split_ifs at hα with h1 h2 <;> first | omega | (subst h1; exact le_refl _) | (subst h2; exact hab)
      exact ⟨a, by have : (a : ℕ) ≤ i0 := hai; omega, b, hab, rfl⟩

lemma length_basis (n c : ℕ) (hcn : c ≤ n) :
    (monomialBasis n (blockRank n c)).length = blockRank n c := by
  rw [basis_eq n c hcn]
  conv_rhs => rw [blockRank_eq n c hcn]
  simp only [List.length_cons, List.length_append, List.length_map, List.length_finRange,
    List.length_flatMap, length_block]
  rw [List.map_take]
  omega

lemma ve_injective {n : ℕ} : Function.Injective (variableExponent (n := n)) := by
  intro a b h
  by_contra hab
  have := congrFun h a
  rw [ve_apply, ve_apply, if_pos rfl, if_neg hab] at this
  exact one_ne_zero this

lemma ve_add_ve_eq {n : ℕ} {a b a' b' : Fin n} (hab : a ≤ b) (hab' : a' ≤ b')
    (h : variableExponent a + variableExponent b = variableExponent a' + variableExponent b') :
    a = a' ∧ b = b' := by
  have ha := congrFun h a
  have ha' := congrFun h a'
  simp only [Pi.add_apply, ve_apply] at ha ha'
  have h1 : a = a' ∨ a = b' := by
    by_contra hc
    push Not at hc
    rw [if_pos trivial, if_neg hc.1, if_neg hc.2] at ha
    omega
  have h2 : a' = a ∨ a' = b := by
    by_contra hc
    push Not at hc
    rw [if_pos trivial, if_neg hc.1, if_neg hc.2] at ha'
    omega
  have e1 : a = a' := by
    rcases h1 with h1 | h1
    · exact h1
    · rcases h2 with h2 | h2
      · exact h2.symm
      · apply le_antisymm
        · calc a ≤ b := hab
            _ = a' := h2.symm
        · calc a' ≤ b' := hab'
            _ = a := h1.symm
  subst e1
  exact ⟨rfl, ve_injective (add_left_cancel h)⟩

lemma nodup_basis (n c : ℕ) (hcn : c ≤ n) : (monomialBasis n (blockRank n c)).Nodup := by
  rw [basis_eq n c hcn]
  have hd : ∀ x ∈ ((List.finRange n).take c).flatMap (fun i =>
      ((List.finRange n).filter fun j => i ≤ j).map fun j => variableExponent i + variableExponent j),
      degree x = 2 := by
    intro x hx
    simp only [List.mem_flatMap, List.mem_map] at hx
    obtain ⟨i, -, j, -, rfl⟩ := hx
    rw [degree_add, degree_ve, degree_ve]
  refine List.nodup_cons.mpr ⟨?_, List.nodup_append.mpr ⟨?_, ?_, ?_⟩⟩
  · intro h
    rcases List.mem_append.mp h with h | h
    · obtain ⟨i, -, hi⟩ := List.mem_map.mp h
      have := congrArg degree hi
      rw [degree_ve, degree_zero'] at this
      omega
    · have := hd 0 h
      rw [degree_zero'] at this
      omega
  · exact (List.nodup_finRange n).map ve_injective
  · refine List.nodup_flatMap.mpr ⟨?_, ?_⟩
    · intro i _
      refine ((List.nodup_finRange n).filter _).map_on ?_
      intro j hj j' hj' h
      simp only [List.mem_filter, decide_eq_true_eq] at hj hj'
      exact (ve_add_ve_eq hj.2 hj'.2 (by rw [h])).2 |> fun h' => by
        have := add_left_cancel h
        exact ve_injective this
    · refine ((List.nodup_finRange n).sublist (List.take_sublist c _)).imp ?_
      intro i i' hii' x hx hx'
      simp only [List.mem_map, List.mem_filter, decide_eq_true_eq] at hx hx'
      obtain ⟨j, ⟨-, hij⟩, rfl⟩ := hx
      obtain ⟨j', ⟨-, hij'⟩, h⟩ := hx'
      exact hii' (ve_add_ve_eq hij' hij h).1.symm
  · intro x hx y hy hxy
    subst hxy
    obtain ⟨i, -, rfl⟩ := List.mem_map.mp hx
    have := hd _ hy
    rw [degree_ve] at this
    omega

/-- Schur complement for an `Option`-bordered matrix. -/
lemma det_option_border {ι : Type*} [Fintype ι] [DecidableEq ι]
    (N : Matrix (Option ι) (Option ι) ℂ) (cc : ι → ℂ)
    (hcc : ∀ i, ∑ j, N (some i) (some j) * cc j = N (some i) none)
    (hA : IsUnit (Matrix.of fun i j : ι => N (some i) (some j)).det) :
    N.det = (Matrix.of fun i j : ι => N (some i) (some j)).det *
      (N none none - ∑ j, N none (some j) * cc j) := by
  set A := Matrix.of fun i j : ι => N (some i) (some j)
  let _ := Matrix.invertibleOfIsUnitDet A hA
  let e : Option ι ≃ ι ⊕ Unit := Equiv.optionEquivSumPUnit.{0} ι
  have hN : N = (Matrix.reindex e e).symm (Matrix.fromBlocks A (Matrix.of fun i (_ : Unit) => N (some i) none)
      (Matrix.of fun (_ : Unit) j => N none (some j)) (Matrix.of fun _ _ => N none none)) := by
    ext a b
    cases a <;> cases b <;> rfl
  have hv : A.mulVec cc = fun i => N (some i) none := by
    funext i; simp [A, Matrix.mulVec, dotProduct, hcc]
  have hinv : (⅟A).mulVec (fun i => N (some i) none) = cc := by
    rw [← hv, Matrix.mulVec_mulVec, invOf_mul_self, one_mulVec]
  have hdet : N.det = (Matrix.fromBlocks A (Matrix.of fun i (_ : Unit) => N (some i) none)
      (Matrix.of fun (_ : Unit) j => N none (some j)) (Matrix.of fun _ _ => N none none)).det := by
    conv_lhs => rw [hN]
    rw [Matrix.reindex_symm, Matrix.det_reindex_self]
  rw [hdet, Matrix.det_fromBlocks₁₁]
  congr 1
  have hB : (⅟A * Matrix.of fun i (_ : Unit) => N (some i) none) = Matrix.of fun j (_ : Unit) => cc j := by
    ext j u
    rw [← hinv]
    simp [Matrix.mul_apply, Matrix.mulVec, dotProduct]
  rw [Matrix.det_unique, Matrix.mul_assoc, hB]
  simp [Matrix.mul_apply]

/-- The row identity: the homogeneous part of an augmented determinant is `det H` times
`y (η + θ) - ∑ cc j * y (η + b_j)` (only the degree-two `b_j` contribute). -/
lemma linearPart_eq {n r : ℕ} (m y : Exponents n → ℂ) (η θ : Exponents n)
    (hb : ∀ j : BasisIndex n r, degree ((monomialBasis n r).get j) ≤ 2)
    (hη : degree η = 3) (hθ : degree θ = 2) (cc : BasisIndex n r → ℂ)
    (hcc : ∀ i : BasisIndex n r, ∑ j, m ((monomialBasis n r).get i + (monomialBasis n r).get j) * cc j =
      m ((monomialBasis n r).get i + θ))
    (hH : IsUnit (basisMatrix (r := r) m).det) :
    linearPart r m y η θ = (basisMatrix (r := r) m).det *
      (y (η + θ) - ∑ j, (if degree (η + (monomialBasis n r).get j) ≤ 4 then 0
        else y (η + (monomialBasis n r).get j)) * cc j) := by
  classical
  let M : (Exponents n → ℂ) → Matrix (Option (BasisIndex n r)) (Option (BasisIndex n r)) ℂ :=
    fun y i j => let α := i.elim η (monomialBasis n r).get + j.elim θ (monomialBasis n r).get
      if degree α ≤ 4 then m α else y α
  let d : Option (BasisIndex n r) → ℂ := fun j =>
    let α := η + j.elim θ (monomialBasis n r).get
    if degree α ≤ 4 then 0 else y α
  have hsome : ∀ (i : BasisIndex n r) (j : Option (BasisIndex n r)),
      degree ((monomialBasis n r).get i + j.elim θ (monomialBasis n r).get) ≤ 4 := by
    intro i j
    rw [degree_add]
    have := hb i
    cases j with
    | none => simp only [Option.elim]; omega
    | some j => have := hb j; simp only [Option.elim]; omega
  have hM : ∀ (y' : Exponents n → ℂ) i j, M y' i j =
      if degree (i.elim η (monomialBasis n r).get + j.elim θ (monomialBasis n r).get) ≤ 4
      then m (i.elim η (monomialBasis n r).get + j.elim θ (monomialBasis n r).get)
      else y' (i.elim η (monomialBasis n r).get + j.elim θ (monomialBasis n r).get) := fun _ _ _ => rfl
  have hd : ∀ j, d j = if degree (η + j.elim θ (monomialBasis n r).get) ≤ 4 then 0
      else y (η + j.elim θ (monomialBasis n r).get) := fun _ => rfl
  have hMy : M y = Matrix.updateRow (M 0) none (M 0 none + d) := by
    ext i j
    cases i with
    | none =>
      rw [Matrix.updateRow_self, Pi.add_apply, hM, hM, hd, Option.elim_none]
      by_cases h : degree (η + j.elim θ (monomialBasis n r).get) ≤ 4
      · rw [if_pos h, if_pos h, if_pos h, add_zero]
      · rw [if_neg h, if_neg h, if_neg h, Pi.zero_apply, zero_add]
    | some i =>
      rw [Matrix.updateRow_ne (Option.some_ne_none i), hM, hM, Option.elim_some,
        if_pos (hsome i j), if_pos (hsome i j)]
  have hlin : linearPart r m y η θ = (Matrix.updateRow (M 0) none d).det := by
    have h1 : linearPart r m y η θ = (M y).det - (M 0).det := rfl
    rw [h1, hMy, Matrix.det_updateRow_add, Matrix.updateRow_eq_self]
    ring
  set N := Matrix.updateRow (M 0) none d with hNdef
  have hss : ∀ i j : BasisIndex n r, N (some i) (some j) =
      m ((monomialBasis n r).get i + (monomialBasis n r).get j) := by
    intro i j
    have := hsome i (some j)
    rw [Option.elim_some] at this
    rw [hNdef, Matrix.updateRow_ne (Option.some_ne_none i), hM, Option.elim_some, Option.elim_some, if_pos this]
  have hsn : ∀ i : BasisIndex n r, N (some i) none = m ((monomialBasis n r).get i + θ) := by
    intro i
    have := hsome i none
    rw [Option.elim_none] at this
    rw [hNdef, Matrix.updateRow_ne (Option.some_ne_none i), hM, Option.elim_some, Option.elim_none, if_pos this]
  have hnn : N none none = y (η + θ) := by
    have : ¬ degree (η + θ) ≤ 4 := by rw [degree_add, hη, hθ]; omega
    rw [hNdef, Matrix.updateRow_self, hd, Option.elim_none, if_neg this]
  have hns : ∀ j : BasisIndex n r, N none (some j) =
      if degree (η + (monomialBasis n r).get j) ≤ 4 then 0 else y (η + (monomialBasis n r).get j) := by
    intro j
    rw [hNdef, Matrix.updateRow_self, hd, Option.elim_some]
  have hA : (Matrix.of fun i j : BasisIndex n r => N (some i) (some j)) = basisMatrix (r := r) m := by
    ext i j
    rw [Matrix.of_apply, hss]
    rfl
  rw [hlin, det_option_border N cc, hA, hnn]
  · simp_rw [hns]
  · intro i
    simp_rw [hss, hsn]
    exact hcc i
  · rw [hA]; exact hH

lemma sum_get_eq {n r : ℕ} (hnd : (monomialBasis n r).Nodup) (f : Exponents n → ℂ) :
    ∑ j : BasisIndex n r, f ((monomialBasis n r).get j) = ∑ b ∈ (monomialBasis n r).toFinset, f b := by
  rw [List.sum_toFinset f hnd]
  exact Fin.sum_univ_fun_getElem _ f

lemma mono_add {n : ℕ} (x : Fin n → ℂ) (a b : Exponents n) :
    ∏ i, x i ^ (a + b) i = (∏ i, x i ^ a i) * ∏ i, x i ^ b i := by
  rw [← Finset.prod_mul_distrib]
  exact Finset.prod_congr rfl fun i _ => pow_add _ _ _

lemma moment_add {n r : ℕ} (z : Fin r → Fin n → ℂ) (w : Fin r → ℂ) (a b : Exponents n) :
    moment z w (a + b) = ∑ k, w k * ((∏ i, z k i ^ a i) * ∏ i, z k i ^ b i) := by
  unfold moment
  exact Finset.sum_congr rfl fun k _ => by rw [mono_add]

/-- The determinant of the Hankel matrix is nonzero iff evaluation at the points is injective on
coefficient vectors over the basis. -/
lemma det_ne_zero_iff_inj {n r : ℕ} (z : Fin r → Fin n → ℂ) (w : Fin r → ℂ)
    (hlen : (monomialBasis n r).length = r) (hnd : (monomialBasis n r).Nodup) (hw : ∀ k, w k ≠ 0) :
    (basisMatrix (r := r) (moment z w)).det ≠ 0 ↔
      ∀ v : Exponents n → ℂ, (∀ k, ∑ b ∈ (monomialBasis n r).toFinset, v b * ∏ i, z k i ^ b i = 0) →
        ∀ b ∈ (monomialBasis n r).toFinset, v b = 0 := by
  classical
  set B := monomialBasis n r with hB
  let e : BasisIndex n r ≃ Fin r := finCongr hlen
  let Z : Matrix (BasisIndex n r) (BasisIndex n r) ℂ := Matrix.of fun a j => ∏ i, z (e a) i ^ (B.get j) i
  have hfac : basisMatrix (r := r) (moment z w) = Zᵀ * Matrix.diagonal (fun a => w (e a)) * Z := by
    ext i j
    simp only [basisMatrix, Matrix.mul_apply, Matrix.transpose_apply, Matrix.diagonal_apply, Z,
      Matrix.of_apply, mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, if_true]
    rw [moment_add]
    rw [← e.sum_comp]
    exact Finset.sum_congr rfl fun a _ => by ring
  have hdet : (basisMatrix (r := r) (moment z w)).det ≠ 0 ↔ Z.det ≠ 0 := by
    rw [hfac, Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose, Matrix.det_diagonal]
    have : ∏ a, w (e a) ≠ 0 := Finset.prod_ne_zero_iff.mpr fun a _ => hw _
    constructor
    · intro h hZ; apply h; rw [hZ]; ring
    · intro hZ h
      rcases mul_eq_zero.mp h with h | h
      · rcases mul_eq_zero.mp h with h | h
        · exact hZ h
        · exact this h
      · exact hZ h
  have hget : ∀ j j', B.get j = B.get j' → j = j' := fun j j' h =>
    (List.Nodup.get_inj_iff hnd).mp h
  rw [hdet]
  constructor
  · intro hZ v hv b hb
    have hinj : ∀ vb : BasisIndex n r → ℂ, Z.mulVec vb = 0 → vb = 0 := by
      intro vb hvb
      by_contra hne
      exact hZ (Matrix.exists_mulVec_eq_zero_iff.mp ⟨vb, hne, hvb⟩)
    have h0 := hinj (fun j => v (B.get j)) (by
      funext a
      simp only [Matrix.mulVec, dotProduct, Z, Matrix.of_apply, Pi.zero_apply]
      rw [← hv (e a), ← sum_get_eq hnd]
      exact Finset.sum_congr rfl fun j _ => by ring)
    obtain ⟨j, rfl⟩ := List.mem_iff_get.mp (List.mem_toFinset.mp hb)
    exact congrFun h0 j
  · intro hv hZ
    obtain ⟨vb, hne, hvb⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hZ
    apply hne
    let v : Exponents n → ℂ := fun b => ∑ j, if B.get j = b then vb j else 0
    have hvget : ∀ j, v (B.get j) = vb j := by
      intro j
      simp only [v]
      rw [Finset.sum_eq_single j]
      · simp
      · intro j' _ hj'; rw [if_neg]; exact fun h => hj' (hget _ _ h)
      · simp
    funext j
    rw [← hvget j]
    refine hv v ?_ _ (List.mem_toFinset.mpr (List.get_mem _ _))
    intro k
    rw [← sum_get_eq hnd]
    have := congrFun hvb (e.symm k)
    simp only [Matrix.mulVec, dotProduct, Z, Matrix.of_apply, Pi.zero_apply, Equiv.apply_symm_apply] at this
    rw [← this]
    exact Finset.sum_congr rfl fun j _ => by rw [hvget]; ring

lemma exists_fun_of_vec {n r : ℕ} (hnd : (monomialBasis n r).Nodup) (vb : BasisIndex n r → ℂ) :
    ∃ v : Exponents n → ℂ, ∀ j, v ((monomialBasis n r).get j) = vb j := by
  classical
  refine ⟨fun b => ∑ j, if (monomialBasis n r).get j = b then vb j else 0, fun j => ?_⟩
  simp only
  rw [Finset.sum_eq_single j]
  · simp
  · intro j' _ hj'; rw [if_neg]; exact fun h => hj' ((List.Nodup.get_inj_iff hnd).mp h)
  · simp

/-- Interpolation coefficients exist for any values at the points. -/
lemma interp_exists {n r : ℕ} (z : Fin r → Fin n → ℂ) (w : Fin r → ℂ)
    (hlen : (monomialBasis n r).length = r) (hnd : (monomialBasis n r).Nodup) (hw : ∀ k, w k ≠ 0)
    (hdet : (basisMatrix (r := r) (moment z w)).det ≠ 0) (f : Fin r → ℂ) :
    ∃ v : Exponents n → ℂ, ∀ k, ∑ b ∈ (monomialBasis n r).toFinset, v b * ∏ i, z k i ^ b i = f k := by
  classical
  have hinjv := (det_ne_zero_iff_inj z w hlen hnd hw).mp hdet
  let M : Matrix (Fin r) (BasisIndex n r) ℂ := Matrix.of fun k j => ∏ i, z k i ^ ((monomialBasis n r).get j) i
  have hinj : Function.Injective M.mulVecLin := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro vb hvb
    obtain ⟨v, hv⟩ := exists_fun_of_vec hnd vb
    have h0 := hinjv v (fun k => by
      rw [← sum_get_eq hnd]
      have := congrFun hvb k
      simp only [Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, M, Matrix.of_apply, Pi.zero_apply] at this
      rw [← this]
      exact Finset.sum_congr rfl fun j _ => by rw [hv]; ring)
    funext j
    rw [← hv j]
    exact h0 _ (List.mem_toFinset.mpr (List.get_mem _ _))
  have hsurj := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (by simp [hlen])).mp hinj
  obtain ⟨vb, hvb⟩ := hsurj f
  obtain ⟨v, hv⟩ := exists_fun_of_vec hnd vb
  refine ⟨v, fun k => ?_⟩
  rw [← sum_get_eq hnd, ← congrFun hvb k]
  simp only [Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, M, Matrix.of_apply]
  exact Finset.sum_congr rfl fun j _ => by rw [hv]; ring

/-- The row identity in interpolation form. -/
lemma linearPart_eq_zero_iff {n r : ℕ} (z : Fin r → Fin n → ℂ) (w : Fin r → ℂ)
    (hnd : (monomialBasis n r).Nodup)
    (hdet : (basisMatrix (r := r) (moment z w)).det ≠ 0)
    (hb : ∀ b ∈ monomialBasis n r, degree b ≤ 2)
    (y : Exponents n → ℂ) (η θ : Exponents n) (hη : degree η = 3) (hθ : degree θ = 2)
    (cc : Exponents n → ℂ)
    (hint : ∀ k, ∑ b ∈ (monomialBasis n r).toFinset, cc b * ∏ i, z k i ^ b i = ∏ i, z k i ^ θ i) :
    linearPart r (moment z w) y η θ = 0 ↔
      y (η + θ) = ∑ b ∈ (monomialBasis n r).toFinset, if degree b = 2 then cc b * y (η + b) else 0 := by
  have hb' : ∀ j : BasisIndex n r, degree ((monomialBasis n r).get j) ≤ 2 :=
    fun j => hb _ (List.get_mem _ _)
  rw [linearPart_eq (moment z w) y η θ hb' hη hθ (fun j => cc ((monomialBasis n r).get j)) ?_
    (isUnit_iff_ne_zero.mpr hdet)]
  · rw [mul_eq_zero, or_iff_right hdet, sub_eq_zero, ← sum_get_eq hnd]
    have : ∀ j : BasisIndex n r,
        (if degree (η + (monomialBasis n r).get j) ≤ 4 then 0 else y (η + (monomialBasis n r).get j)) *
          cc ((monomialBasis n r).get j) =
        if degree ((monomialBasis n r).get j) = 2 then cc ((monomialBasis n r).get j) *
          y (η + (monomialBasis n r).get j) else 0 := by
      intro j
      have := hb' j
      rw [degree_add, hη]
      by_cases h2 : degree ((monomialBasis n r).get j) = 2
      · rw [if_neg (by omega), if_pos h2]; ring
      · rw [if_pos (by omega), if_neg h2, zero_mul]
    simp_rw [this]
  · intro i
    rw [moment_add]
    simp_rw [moment_add, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [← hint k, Finset.mul_sum, Finset.mul_sum, ← sum_get_eq hnd]
    exact Finset.sum_congr rfl fun j _ => by ring

/-! ### Embedding `Exponents n → Exponents (n+1)` (new last coordinate `0`) -/

lemma snoc_add {n : ℕ} (a b : Exponents n) (s t : ℕ) :
    (Fin.snoc a s : Exponents (n + 1)) + Fin.snoc b t = Fin.snoc (a + b) (s + t) := by
  funext i
  refine Fin.lastCases ?_ (fun i => ?_) i <;> simp

lemma snoc_ve {n : ℕ} (i : Fin n) :
    (Fin.snoc (variableExponent i) 0 : Exponents (n + 1)) = variableExponent i.castSucc := by
  funext x
  refine Fin.lastCases ?_ (fun x => ?_) x
  · simp [ve_apply, Fin.castSucc_ne_last, Ne.symm (Fin.castSucc_ne_last i)]
  · simp [ve_apply]

lemma snoc_zero_ve_last (n : ℕ) :
    (Fin.snoc (0 : Exponents n) 1 : Exponents (n + 1)) = variableExponent (Fin.last n) := by
  funext x
  refine Fin.lastCases ?_ (fun x => ?_) x
  · simp [ve_apply]
  · simp [ve_apply, Fin.castSucc_ne_last]

lemma degree_snoc {n : ℕ} (a : Exponents n) (t : ℕ) :
    degree (Fin.snoc a t : Exponents (n + 1)) = degree a + t := by
  simp [degree, Fin.sum_univ_castSucc]

lemma mono_snoc {n : ℕ} (x : Fin n → ℂ) (s : ℂ) (a : Exponents n) (t : ℕ) :
    ∏ i, (Fin.snoc x s : Fin (n + 1) → ℂ) i ^ (Fin.snoc a t : Exponents (n + 1)) i =
      (∏ i, x i ^ a i) * s ^ t := by
  simp [Fin.prod_univ_castSucc]

lemma eq_snoc_init {n : ℕ} (β : Exponents (n + 1)) :
    β = Fin.snoc (Fin.init β) (β (Fin.last n)) := (Fin.snoc_init_self β).symm

/-- C-membership in the (n+1)-basis of an embedded exponent. -/
lemma C_snoc {n c : ℕ} (hcn : c ≤ n) (a : Exponents n) (t : ℕ) :
    (∃ i : Fin (n + 1), (i : ℕ) < c ∧ (Fin.snoc a t : Exponents (n + 1)) i ≠ 0) ↔
      ∃ i : Fin n, (i : ℕ) < c ∧ a i ≠ 0 := by
  constructor
  · rintro ⟨i, hi, hne⟩
    induction i using Fin.lastCases with
    | last => simp at hi; omega
    | cast i => exact ⟨i, by simpa using hi, by simpa using hne⟩
  · rintro ⟨i, hi, hne⟩
    exact ⟨i.castSucc, by simpa using hi, by simpa using hne⟩

lemma blockRank_succ (n c : ℕ) (hcn : c ≤ n) : blockRank (n + 1) c = blockRank n c + (c + 1) := by
  unfold blockRank
  have : ∑ j ∈ Finset.range (c + 1), (n + 1 + 1 - j) = ∑ j ∈ Finset.range (c + 1), ((n + 1 - j) + 1) :=
    Finset.sum_congr rfl fun j hj => by simp at hj; omega
  rw [this, Finset.sum_add_distrib]
  simp

lemma snoc_injective {n : ℕ} (t : ℕ) :
    Function.Injective (fun a : Exponents n => (Fin.snoc a t : Exponents (n + 1))) := by
  intro a b h
  have := congrArg Fin.init h
  simpa using this

lemma snoc_ve_one {n : ℕ} (a : Fin n) :
    (Fin.snoc (variableExponent a) 1 : Exponents (n + 1)) =
      variableExponent a.castSucc + variableExponent (Fin.last n) := by
  rw [← snoc_ve, ← snoc_zero_ve_last, snoc_add]
  simp

lemma mem_basis_snoc (n c : ℕ) (hcn : c ≤ n) (a : Exponents n) :
    (Fin.snoc a 0 : Exponents (n + 1)) ∈ monomialBasis (n + 1) (blockRank (n + 1) c) ↔
      a ∈ monomialBasis n (blockRank n c) := by
  rw [mem_basis_iff (n + 1) c (by omega), mem_basis_iff n c hcn, degree_snoc, C_snoc hcn, add_zero]

lemma mem_basis_succ_iff (n c : ℕ) (hcn : c ≤ n) (b : Exponents (n + 1)) :
    b ∈ monomialBasis (n + 1) (blockRank (n + 1) c) ↔
      (∃ a ∈ monomialBasis n (blockRank n c), (Fin.snoc a 0 : Exponents (n + 1)) = b) ∨
        b = variableExponent (Fin.last n) ∨
        ∃ i : Fin c, variableExponent (Fin.castLE hcn i).castSucc + variableExponent (Fin.last n) = b := by
  have hgsnoc : ∀ i : Fin c, variableExponent (Fin.castLE hcn i).castSucc + variableExponent (Fin.last n) =
      (Fin.snoc (variableExponent (Fin.castLE hcn i)) 1 : Exponents (n + 1)) := fun i => (snoc_ve_one _).symm
  constructor
  · intro hb
    rw [eq_snoc_init b] at hb ⊢
    set t := b (Fin.last n)
    set a := Fin.init b
    rw [mem_basis_iff (n + 1) c (by omega), degree_snoc, C_snoc hcn] at hb
    rcases Nat.eq_zero_or_pos t with ht | ht
    · left
      refine ⟨a, (mem_basis_iff n c hcn a).mpr ?_, by rw [ht]⟩
      rwa [ht, add_zero] at hb
    · right
      rcases hb with hb | ⟨h2, i, hi, hne⟩
      · left
        have ha : degree a = 0 := by omega
        rw [(degree_eq_zero_iff a).mp ha, (show t = 1 by omega), snoc_zero_ve_last]
      · right
        have hda : 1 ≤ degree a := le_trans (Nat.one_le_iff_ne_zero.mpr hne) (le_degree a i)
        obtain ⟨x, hx⟩ := eq_ve_of_degree_one (by omega : degree a = 1)
        have hxi : x = i := by
          by_contra hxi
          rw [hx, ve_apply, if_neg (Ne.symm hxi)] at hne
          exact hne rfl
        subst hxi
        refine ⟨⟨x, hi⟩, ?_⟩
        rw [hgsnoc, hx, (show t = 1 by omega)]
        rfl
  · rintro (⟨a, ha, rfl⟩ | rfl | ⟨i, rfl⟩)
    · exact (mem_basis_snoc n c hcn a).mpr ha
    · rw [mem_basis_iff (n + 1) c (by omega), degree_ve]; left; exact le_refl _
    · rw [mem_basis_iff (n + 1) c (by omega), hgsnoc, degree_snoc, degree_ve, C_snoc hcn]
      right
      refine ⟨rfl, Fin.castLE hcn i, by simp, by simp [ve_apply]⟩

/-- The (n+1)-basis is the embedded n-basis, `x_{n+1}`, and the `x_i x_{n+1}` with `i < c`. -/
lemma split_sum {M : Type*} [AddCommMonoid M] (n c : ℕ) (hcn : c ≤ n) (f : Exponents (n + 1) → M) :
    ∑ b ∈ (monomialBasis (n + 1) (blockRank (n + 1) c)).toFinset, f b =
      ∑ b ∈ (monomialBasis n (blockRank n c)).toFinset, f (Fin.snoc b 0) +
        (f (variableExponent (Fin.last n)) +
          ∑ i : Fin c, f (variableExponent (Fin.castLE hcn i).castSucc + variableExponent (Fin.last n))) := by
  classical
  set g : Fin c → Exponents (n + 1) :=
    fun i => variableExponent (Fin.castLE hcn i).castSucc + variableExponent (Fin.last n)
  have hg : Function.Injective g := by
    intro i i' h
    simp only [g] at h
    have := ve_injective (add_right_cancel h)
    exact Fin.castLE_injective hcn (Fin.castSucc_injective _ this)
  have hgsnoc : ∀ i, g i = Fin.snoc (variableExponent (Fin.castLE hcn i)) 1 := fun i => (snoc_ve_one _).symm
  let T1 := (monomialBasis n (blockRank n c)).toFinset.image (fun a => (Fin.snoc a 0 : Exponents (n + 1)))
  let T2 := insert (variableExponent (Fin.last n)) (Finset.univ.image g)
  have hlast_g : ∀ i, g i (Fin.last n) = 1 := fun i => by rw [hgsnoc]; simp
  have hS : (monomialBasis (n + 1) (blockRank (n + 1) c)).toFinset = T1 ∪ T2 := by
    ext b
    simp only [List.mem_toFinset, Finset.mem_union, T1, T2, Finset.mem_image, Finset.mem_insert,
      Finset.mem_univ, true_and]
    rw [mem_basis_succ_iff n c hcn]
  have hdisj : Disjoint T1 T2 := by
    rw [Finset.disjoint_left]
    intro b hb1 hb2
    simp only [T1, T2, Finset.mem_image, Finset.mem_insert, Finset.mem_univ, true_and] at hb1 hb2
    obtain ⟨a, -, rfl⟩ := hb1
    rcases hb2 with h | ⟨i, h⟩
    · have := congrFun h (Fin.last n); simp [ve_apply] at this
    · have := congrFun h (Fin.last n); rw [hlast_g] at this; simp at this
  have hnot : variableExponent (Fin.last n) ∉ Finset.univ.image g := by
    simp only [Finset.mem_image, Finset.mem_univ, true_and, not_exists]
    intro i h
    have := congrArg degree h
    rw [hgsnoc, degree_snoc, degree_ve, degree_ve] at this
    omega
  rw [hS, Finset.sum_union hdisj, Finset.sum_image (fun a _ b _ h => snoc_injective 0 h),
    Finset.sum_insert hnot, Finset.sum_image (fun a _ b _ h => hg h)]

/-! ### C-degree `∑ i, if i < c then δ i else 0` -/

lemma cdeg_add {N c : ℕ} (a b : Exponents N) :
    (∑ i : Fin N, if (i : ℕ) < c then (a + b) i else 0) =
      (∑ i : Fin N, if (i : ℕ) < c then a i else 0) + ∑ i : Fin N, if (i : ℕ) < c then b i else 0 := by
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  split_ifs <;> simp

lemma cdeg_ve {N c : ℕ} (j : Fin N) :
    (∑ i : Fin N, if (i : ℕ) < c then variableExponent j i else 0) = if (j : ℕ) < c then 1 else 0 := by
  rw [Finset.sum_eq_single j]
  · simp [ve_apply]
  · intro b _ hb; simp [ve_apply, hb]
  · simp

lemma cdeg_le {N c : ℕ} (a : Exponents N) : (∑ i : Fin N, if (i : ℕ) < c then a i else 0) ≤ degree a :=
  Finset.sum_le_sum fun i _ => by split_ifs <;> simp

lemma cdeg_pos_iff {N c : ℕ} (a : Exponents N) :
    1 ≤ (∑ i : Fin N, if (i : ℕ) < c then a i else 0) ↔ ∃ i : Fin N, (i : ℕ) < c ∧ a i ≠ 0 := by
  constructor
  · intro h
    by_contra hc
    push Not at hc
    have : (∑ i : Fin N, if (i : ℕ) < c then a i else 0) = 0 :=
      Finset.sum_eq_zero fun i _ => by
        split_ifs with h'
        · exact hc i h'
        · rfl
    omega
  · rintro ⟨i, hi, hne⟩
    calc 1 ≤ (if (i : ℕ) < c then a i else 0) := by rw [if_pos hi]; omega
      _ ≤ _ := Finset.single_le_sum (f := fun i : Fin N => if (i : ℕ) < c then a i else 0)
          (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)

lemma cdeg_snoc {n c : ℕ} (hcn : c ≤ n) (a : Exponents n) (t : ℕ) :
    (∑ i : Fin (n + 1), if (i : ℕ) < c then (Fin.snoc a t : Exponents (n + 1)) i else 0) =
      ∑ i : Fin n, if (i : ℕ) < c then a i else 0 := by
  rw [Fin.sum_univ_castSucc]
  simp only [Fin.snoc_castSucc, Fin.coe_castSucc, Fin.val_last, Fin.snoc_last]
  rw [if_neg (by omega), add_zero]

lemma inQuad_iff {N c : ℕ} (hcN : c ≤ N) (β : Exponents N) :
    InQuadraticBasis (r := blockRank N c) β ↔
      degree β = 2 ∧ 1 ≤ (∑ i : Fin N, if (i : ℕ) < c then β i else 0) := by
  unfold InQuadraticBasis
  rw [mem_basis_iff N c hcN, cdeg_pos_iff]
  constructor
  · rintro ⟨h | h, h2⟩
    · omega
    · exact ⟨h2, h.2⟩
  · rintro ⟨h2, h⟩
    exact ⟨Or.inr ⟨h2, h⟩, h2⟩

lemma isMoment_props {N c : ℕ} (hcN : c ≤ N) (γ : Exponents N)
    (h : IsMomentVariable (blockRank N c) γ) :
    degree γ = 5 ∧ 2 ≤ (∑ i : Fin N, if (i : ℕ) < c then γ i else 0) := by
  obtain ⟨α, β, i, hα, hβ, rfl⟩ := h
  rw [inQuad_iff hcN] at hα hβ
  rw [degree_add, degree_add, degree_ve, cdeg_add, cdeg_add]
  omega

lemma ve_mem_basis {N c : ℕ} (hcN : c ≤ N) (k : Fin N) :
    variableExponent k ∈ monomialBasis N (blockRank N c) := by
  rw [mem_basis_iff N c hcN, degree_ve]; left; exact le_refl _

lemma basis_degree_le {N c : ℕ} (hcN : c ≤ N) : ∀ b ∈ monomialBasis N (blockRank N c), degree b ≤ 2 := by
  intro b hb
  rw [mem_basis_iff N c hcN] at hb
  omega

/-- A C-variable occurring in an exponent of C-degree at least one. -/
lemma exists_C_of_cdeg {N c : ℕ} (a : Exponents N) (h : 1 ≤ (∑ i : Fin N, if (i : ℕ) < c then a i else 0)) :
    ∃ i : Fin N, (i : ℕ) < c ∧ a i ≠ 0 := (cdeg_pos_iff a).mp h

lemma mono_ve {N : ℕ} (x : Fin N → ℂ) (j : Fin N) : ∏ i, x i ^ (variableExponent j) i = x j := by
  rw [Finset.prod_eq_single j]
  · simp [ve_apply]
  · intro b _ hb; simp [ve_apply, hb]
  · simp

lemma mono_zero {N : ℕ} (x : Fin N → ℂ) : ∏ i, x i ^ (0 : Exponents N) i = 1 := by simp

lemma snoc_eq_snoc_iff {n : ℕ} (a b : Exponents n) (s t : ℕ) :
    (Fin.snoc a s : Exponents (n + 1)) = Fin.snoc b t ↔ a = b ∧ s = t := by
  constructor
  · intro h
    exact ⟨by simpa using congrArg Fin.init h, by simpa using congrFun h (Fin.last n)⟩
  · rintro ⟨rfl, rfl⟩; rfl

lemma ve_ne_zero {n : ℕ} (i : Fin n) : variableExponent i ≠ 0 := by
  intro h; have := congrArg degree h; rw [degree_ve, degree_zero'] at this; omega

lemma inQuad_snoc {n c : ℕ} (hcn : c ≤ n) (a : Exponents n) (t : ℕ) :
    InQuadraticBasis (r := blockRank (n + 1) c) (Fin.snoc a t : Exponents (n + 1)) ↔
      degree a + t = 2 ∧ 1 ≤ (∑ i : Fin n, if (i : ℕ) < c then a i else 0) := by
  rw [inQuad_iff (hcn.trans (Nat.le_succ n)), degree_snoc, cdeg_snoc hcn]

lemma inQuad_old_iff {n c : ℕ} (hcn : c ≤ n) (a : Exponents n) :
    InQuadraticBasis (r := blockRank (n + 1) c) (Fin.snoc a 0 : Exponents (n + 1)) ↔
      InQuadraticBasis (r := blockRank n c) a := by
  rw [inQuad_snoc hcn, inQuad_iff hcn, add_zero]

/-- A moment variable with last exponent `0` comes from a moment variable one level down. -/
lemma isMoment_of_snoc_zero {n c : ℕ} (hcn : c ≤ n) (γ : Exponents n)
    (h : IsMomentVariable (blockRank (n + 1) c) (Fin.snoc γ 0 : Exponents (n + 1))) :
    IsMomentVariable (blockRank n c) γ := by
  obtain ⟨α, β, i, hα, hβ, hγ⟩ := h
  have hl := congrFun hγ (Fin.last n)
  simp only [Fin.snoc_last, Pi.add_apply] at hl
  have hαl : α (Fin.last n) = 0 := by omega
  have hβl : β (Fin.last n) = 0 := by omega
  have hil : variableExponent i (Fin.last n) = 0 := by omega
  have hi : i ≠ Fin.last n := by intro h; subst h; simp [ve_apply] at hil
  obtain ⟨i0, rfl⟩ := Fin.exists_castSucc_eq.mpr hi
  rw [eq_snoc_init α, hαl] at hα hγ
  rw [eq_snoc_init β, hβl] at hβ hγ
  rw [inQuad_old_iff hcn] at hα hβ
  refine ⟨Fin.init α, Fin.init β, i0, hα, hβ, ?_⟩
  rw [← snoc_ve, snoc_add, snoc_add] at hγ
  exact ((snoc_eq_snoc_iff _ _ _ _).mp hγ).1

lemma cdeg_sub_ve {N c : ℕ} (a : Exponents N) (i : Fin N) (hi : (i : ℕ) < c) (hne : a i ≠ 0) :
    (∑ x : Fin N, if (x : ℕ) < c then (a - variableExponent i) x else 0) + 1 =
      ∑ x : Fin N, if (x : ℕ) < c then a x else 0 := by
  obtain ⟨-, h2⟩ := degree_sub_ve a i hne
  conv_rhs => rw [← h2]
  rw [cdeg_add, cdeg_ve, if_pos hi]


lemma step (n c : ℕ) (hc : 1 ≤ c) (hcn : c ≤ n)
    (hB : ∃ (z : Fin (blockRank n c) → Fin n → ℂ) (w : Fin (blockRank n c) → ℂ) (p : Fin (c + 1) → Fin (blockRank n c)),
      (∀ k, w k ≠ 0) ∧ (basisMatrix (r := blockRank n c) (moment z w)).det ≠ 0 ∧
      (∀ y : Exponents n → ℂ, (∀ γ, ¬ IsMomentVariable (blockRank n c) γ → y γ = 0) →
        SatisfiesE1 (blockRank n c) (moment z w) y → y = 0) ∧
      (Matrix.of fun k i : Fin (c + 1) => (Fin.cons (1 : ℂ) (fun i' : Fin c => z (p k) (Fin.castLE hcn i')) : Fin (c + 1) → ℂ) i).det ≠ 0 ∧
      ∀ cc : Exponents n → Exponents n → ℂ,
        (∀ θ k, ∑ b ∈ (monomialBasis n (blockRank n c)).toFinset, cc θ b * ∏ i, z k i ^ b i = ∏ i, z k i ^ θ i) →
      ∀ a : Fin n → Fin (c + 1) → ℂ, (∀ j k, z (p k) j = ∑ i, a j i * (Fin.cons (1 : ℂ) (fun i' : Fin c => z (p k) (Fin.castLE hcn i')) : Fin (c + 1) → ℂ) i) →
      ∀ u : Exponents n → ℂ,
        (∀ δ, (degree δ = 4 → (∑ i : Fin n, if (i : ℕ) < c then δ i else 0) < 2) → u δ = 0) →
        (∀ η (j : Fin n), degree η = 3 → 2 ≤ (∑ i : Fin n, if (i : ℕ) < c then η i else 0) → c ≤ (j : ℕ) →
          u (η + variableExponent j) = ∑ i : Fin c, a j i.succ * u (η + variableExponent (Fin.castLE hcn i))) →
        (∀ q θ, degree q = 2 → (∑ i : Fin n, if (i : ℕ) < c then q i else 0) = 2 → degree θ = 2 → (∑ i : Fin n, if (i : ℕ) < c then θ i else 0) = 0 →
          u (q + θ) = ∑ b ∈ (monomialBasis n (blockRank n c)).toFinset, if degree b = 2 then cc θ b * u (q + b) else 0) →
        u = 0) :
    ∃ (z : Fin (blockRank (n + 1) c) → Fin (n + 1) → ℂ) (w : Fin (blockRank (n + 1) c) → ℂ) (p : Fin (c + 1) → Fin (blockRank (n + 1) c)),
      (∀ k, w k ≠ 0) ∧ (basisMatrix (r := blockRank (n + 1) c) (moment z w)).det ≠ 0 ∧
      (∀ y : Exponents (n + 1) → ℂ, (∀ γ, ¬ IsMomentVariable (blockRank (n + 1) c) γ → y γ = 0) →
        SatisfiesE1 (blockRank (n + 1) c) (moment z w) y → y = 0) ∧
      (Matrix.of fun k i : Fin (c + 1) => (Fin.cons (1 : ℂ) (fun i' : Fin c => z (p k) (Fin.castLE (hcn.trans (Nat.le_succ n)) i')) : Fin (c + 1) → ℂ) i).det ≠ 0 ∧
      ∀ cc : Exponents (n + 1) → Exponents (n + 1) → ℂ,
        (∀ θ k, ∑ b ∈ (monomialBasis (n + 1) (blockRank (n + 1) c)).toFinset, cc θ b * ∏ i, z k i ^ b i = ∏ i, z k i ^ θ i) →
      ∀ a : Fin (n + 1) → Fin (c + 1) → ℂ, (∀ j k, z (p k) j = ∑ i, a j i * (Fin.cons (1 : ℂ) (fun i' : Fin c => z (p k) (Fin.castLE (hcn.trans (Nat.le_succ n)) i')) : Fin (c + 1) → ℂ) i) →
      ∀ u : Exponents (n + 1) → ℂ,
        (∀ δ, (degree δ = 4 → (∑ i : Fin (n + 1), if (i : ℕ) < c then δ i else 0) < 2) → u δ = 0) →
        (∀ η (j : Fin (n + 1)), degree η = 3 → 2 ≤ (∑ i : Fin (n + 1), if (i : ℕ) < c then η i else 0) → c ≤ (j : ℕ) →
          u (η + variableExponent j) = ∑ i : Fin c, a j i.succ * u (η + variableExponent (Fin.castLE (hcn.trans (Nat.le_succ n)) i))) →
        (∀ q θ, degree q = 2 → (∑ i : Fin (n + 1), if (i : ℕ) < c then q i else 0) = 2 → degree θ = 2 → (∑ i : Fin (n + 1), if (i : ℕ) < c then θ i else 0) = 0 →
          u (q + θ) = ∑ b ∈ (monomialBasis (n + 1) (blockRank (n + 1) c)).toFinset, if degree b = 2 then cc θ b * u (q + b) else 0) →
        u = 0 := by
  obtain ⟨z, w, p, hw, hdet, hVE, hσ, hG⟩ := hB
  classical
  have hcn1 : c ≤ n + 1 := hcn.trans (Nat.le_succ n)
  have hlen := length_basis n c hcn
  have hnd := nodup_basis n c hcn
  have hlen' := length_basis (n + 1) c hcn1
  have hnd' := nodup_basis (n + 1) c hcn1
  have hinj := (det_ne_zero_iff_inj z w hlen hnd hw).mp hdet
  -- old interpolation coefficients
  have hcc_ex : ∀ θ : Exponents n, ∃ v : Exponents n → ℂ, ∀ k,
      ∑ b ∈ (monomialBasis n (blockRank n c)).toFinset, v b * ∏ i, z k i ^ b i = ∏ i, z k i ^ θ i :=
    fun θ => interp_exists z w hlen hnd hw hdet _
  choose cc hcc using hcc_ex
  -- the affine coefficients on the chosen points
  set Mσ : Matrix (Fin (c + 1)) (Fin (c + 1)) ℂ := Matrix.of fun k i : Fin (c + 1) =>
    (Fin.cons (1 : ℂ) (fun i' : Fin c => z (p k) (Fin.castLE hcn i')) : Fin (c + 1) → ℂ) i with hMσ
  have hσinj : ∀ v : Fin (c + 1) → ℂ, Mσ.mulVec v = 0 → v = 0 := by
    intro v hv
    by_contra hne
    exact hσ (Matrix.exists_mulVec_eq_zero_iff.mp ⟨v, hne, hv⟩)
  have ha_ex : ∀ j : Fin n, ∃ v : Fin (c + 1) → ℂ, ∀ k,
      z (p k) j = ∑ i, v i * (Fin.cons (1 : ℂ) (fun i' : Fin c => z (p k) (Fin.castLE hcn i')) :
        Fin (c + 1) → ℂ) i := by
    intro j
    have hU : IsUnit Mσ.det := isUnit_iff_ne_zero.mpr hσ
    refine ⟨Mσ⁻¹.mulVec (fun k => z (p k) j), fun k => ?_⟩
    have := congrFun (show Mσ.mulVec (Mσ⁻¹.mulVec (fun k => z (p k) j)) = fun k => z (p k) j by
      rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hU, Matrix.one_mulVec]) k
    rw [← this]
    simp only [Matrix.mulVec, dotProduct, hMσ, Matrix.of_apply]
    exact Finset.sum_congr rfl fun i _ => by ring
  choose a ha using ha_ex
  -- the new configuration
  have hr : blockRank (n + 1) c = blockRank n c + (c + 1) := blockRank_succ n c hcn
  set z' : Fin (blockRank (n + 1) c) → Fin (n + 1) → ℂ := fun k =>
    Fin.addCases (fun k : Fin (blockRank n c) => (Fin.snoc (z k) 0 : Fin (n + 1) → ℂ))
      (fun k : Fin (c + 1) => (Fin.snoc (z (p k)) 1 : Fin (n + 1) → ℂ)) (Fin.cast hr k) with hz'
  set w' : Fin (blockRank (n + 1) c) → ℂ := fun k =>
    Fin.addCases (fun k : Fin (blockRank n c) => w k) (fun _ : Fin (c + 1) => (1 : ℂ)) (Fin.cast hr k) with hw'
  set p' : Fin (c + 1) → Fin (blockRank (n + 1) c) := fun k => Fin.cast hr.symm (Fin.castAdd (c + 1) (p k))
    with hp'
  have hz'old : ∀ k : Fin (blockRank n c), z' (Fin.cast hr.symm (Fin.castAdd (c + 1) k)) = Fin.snoc (z k) 0 := by
    intro k; simp [hz']
  have hz'new : ∀ k : Fin (c + 1), z' (Fin.cast hr.symm (Fin.natAdd (blockRank n c) k)) = Fin.snoc (z (p k)) 1 := by
    intro k; simp [hz']
  have hall : ∀ P : Fin (blockRank (n + 1) c) → Prop,
      (∀ k : Fin (blockRank n c), P (Fin.cast hr.symm (Fin.castAdd (c + 1) k))) →
      (∀ k : Fin (c + 1), P (Fin.cast hr.symm (Fin.natAdd (blockRank n c) k))) → ∀ k, P k := by
    intro P h1 h2 k
    have := Fin.addCases (motive := fun k'' => P (Fin.cast hr.symm k'')) h1 h2 (Fin.cast hr k)
    simpa using this
  have heL : (variableExponent (Fin.last n) : Exponents (n + 1)) = Fin.snoc 0 1 := (snoc_zero_ve_last n).symm
  have hg : ∀ i : Fin c, variableExponent (Fin.castLE hcn i).castSucc + variableExponent (Fin.last n) =
      (Fin.snoc (variableExponent (Fin.castLE hcn i)) 1 : Exponents (n + 1)) := fun i => (snoc_ve_one _).symm
  have hmold : ∀ (k : Fin (blockRank n c)) (b : Exponents n) (t : ℕ),
      ∏ i, z' (Fin.cast hr.symm (Fin.castAdd (c + 1) k)) i ^ (Fin.snoc b t : Exponents (n + 1)) i =
        (∏ i, z k i ^ b i) * (0 : ℂ) ^ t := by
    intro k b t; rw [hz'old, mono_snoc]
  have hmnew : ∀ (k : Fin (c + 1)) (b : Exponents n) (t : ℕ),
      ∏ i, z' (Fin.cast hr.symm (Fin.natAdd (blockRank n c) k)) i ^ (Fin.snoc b t : Exponents (n + 1)) i =
        ∏ i, z (p k) i ^ b i := by
    intro k b t; rw [hz'new, mono_snoc, one_pow, mul_one]
  have hσrow : ∀ (k : Fin (c + 1)) (v : Fin (c + 1) → ℂ),
      (Mσ.mulVec v) k = v 0 + ∑ i : Fin c, v i.succ * z (p k) (Fin.castLE hcn i) := by
    intro k v
    simp only [Matrix.mulVec, dotProduct, hMσ, Matrix.of_apply, Fin.sum_univ_succ, Fin.cons_zero,
      Fin.cons_succ, one_mul]
    congr 1
    exact Finset.sum_congr rfl fun i _ => mul_comm _ _
  -- injectivity at the new points
  have hinj' : ∀ v : Exponents (n + 1) → ℂ,
      (∀ k, ∑ b ∈ (monomialBasis (n + 1) (blockRank (n + 1) c)).toFinset, v b * ∏ i, z' k i ^ b i = 0) →
      ∀ b ∈ (monomialBasis (n + 1) (blockRank (n + 1) c)).toFinset, v b = 0 := by
    intro v hv
    have hsp : ∀ k, ∑ b ∈ (monomialBasis (n + 1) (blockRank (n + 1) c)).toFinset, v b * ∏ i, z' k i ^ b i =
        ∑ b ∈ (monomialBasis n (blockRank n c)).toFinset, v (Fin.snoc b 0) * ∏ i, z' k i ^ (Fin.snoc b 0 : Exponents (n + 1)) i +
          (v (Fin.snoc 0 1) * ∏ i, z' k i ^ (Fin.snoc (0 : Exponents n) 1 : Exponents (n + 1)) i +
            ∑ i : Fin c, v (Fin.snoc (variableExponent (Fin.castLE hcn i)) 1) *
              ∏ x, z' k x ^ (Fin.snoc (variableExponent (Fin.castLE hcn i)) 1 : Exponents (n + 1)) x) := by
      intro k
      rw [split_sum n c hcn]
      simp_rw [hg]
      rw [heL]
    have h1 : ∀ b ∈ (monomialBasis n (blockRank n c)).toFinset, v (Fin.snoc b 0) = 0 := by
      refine hinj (fun b => v (Fin.snoc b 0)) fun k => ?_
      have := hv (Fin.cast hr.symm (Fin.castAdd (c + 1) k))
      rw [hsp] at this
      simp only [hmold, pow_zero, mul_one, zero_pow one_ne_zero, mul_zero, Finset.sum_const_zero,
        add_zero] at this
      exact this
    have h2 : ∀ k : Fin (c + 1), v (Fin.snoc 0 1) +
        ∑ i : Fin c, v (Fin.snoc (variableExponent (Fin.castLE hcn i)) 1) * z (p k) (Fin.castLE hcn i) = 0 := by
      intro k
      have := hv (Fin.cast hr.symm (Fin.natAdd (blockRank n c) k))
      rw [hsp] at this
      simp only [hmnew, mono_zero, mono_ve, mul_one] at this
      rw [Finset.sum_eq_zero (fun b hb => by rw [h1 b hb, zero_mul]), zero_add] at this
      exact this
    have h3 := hσinj (Fin.cons (v (Fin.snoc 0 1)) fun i => v (Fin.snoc (variableExponent (Fin.castLE hcn i)) 1))
      (funext fun k => by rw [hσrow]; simpa using h2 k)
    intro b hb
    rcases (mem_basis_succ_iff n c hcn b).mp (List.mem_toFinset.mp hb) with ⟨a, ha, rfl⟩ | rfl | ⟨i, rfl⟩
    · exact h1 a (List.mem_toFinset.mpr ha)
    · rw [heL]; simpa using congrFun h3 0
    · rw [hg]; simpa using congrFun h3 i.succ
  have hw'ne : ∀ k, w' k ≠ 0 := hall _ (fun k => by simp [hw', hw k]) (fun k => by simp [hw'])
  have hdet' : (basisMatrix (r := blockRank (n + 1) c) (moment z' w')).det ≠ 0 :=
    (det_ne_zero_iff_inj z' w' hlen' hnd' hw'ne).mpr hinj'
  -- sums over the new basis, in `snoc` form
  have hsplit' : ∀ f : Exponents (n + 1) → ℂ,
      ∑ b ∈ (monomialBasis (n + 1) (blockRank (n + 1) c)).toFinset, f b =
        ∑ b ∈ (monomialBasis n (blockRank n c)).toFinset, f (Fin.snoc b 0) +
          (f (Fin.snoc 0 1) + ∑ i : Fin c, f (Fin.snoc (variableExponent (Fin.castLE hcn i)) 1)) := by
    intro f
    rw [split_sum n c hcn]
    simp_rw [hg]
    rw [heL]
  -- (I1) old monomials: the old coefficients, extended by zero
  have hI1 : ∀ (θ : Exponents n) k,
      ∑ b ∈ (monomialBasis (n + 1) (blockRank (n + 1) c)).toFinset,
        (fun b' : Exponents (n + 1) => if b' (Fin.last n) = 0 then cc θ (Fin.init b') else 0) b *
          ∏ i, z' k i ^ b i = ∏ i, z' k i ^ (Fin.snoc θ 0 : Exponents (n + 1)) i := by
    intro θ
    refine hall _ (fun k => ?_) (fun k => ?_)
    · rw [hsplit']
      simp only [Fin.snoc_last, Fin.init_snoc, if_true, one_ne_zero, if_false, zero_mul,
        Finset.sum_const_zero, add_zero, hmold, pow_zero, mul_one]
      exact hcc θ k
    · rw [hsplit']
      simp only [Fin.snoc_last, Fin.init_snoc, if_true, one_ne_zero, if_false, zero_mul,
        Finset.sum_const_zero, add_zero, hmnew]
      exact hcc θ (p k)
  -- (I2) `x_{n+1} x_j`, `j` old: the affine coefficients `a j`
  have hI2 : ∀ (j : Fin n) k,
      ∑ b ∈ (monomialBasis (n + 1) (blockRank (n + 1) c)).toFinset,
        (fun b' : Exponents (n + 1) => if b' = Fin.snoc 0 1 then a j 0 else
          ∑ i : Fin c, if b' = Fin.snoc (variableExponent (Fin.castLE hcn i)) 1 then a j i.succ else 0) b *
          ∏ i, z' k i ^ b i = ∏ i, z' k i ^ (Fin.snoc (variableExponent j) 1 : Exponents (n + 1)) i := by
    intro j
    have hv0 : ∀ b : Exponents n, (if (Fin.snoc b 0 : Exponents (n + 1)) = Fin.snoc 0 1 then a j 0 else
        ∑ i : Fin c, if (Fin.snoc b 0 : Exponents (n + 1)) = Fin.snoc (variableExponent (Fin.castLE hcn i)) 1
          then a j i.succ else 0) = 0 := by
      intro b
      simp [snoc_eq_snoc_iff]
    have hvi : ∀ i : Fin c, (if (Fin.snoc (variableExponent (Fin.castLE hcn i)) 1 : Exponents (n + 1)) =
        Fin.snoc 0 1 then a j 0 else
        ∑ i' : Fin c, if (Fin.snoc (variableExponent (Fin.castLE hcn i)) 1 : Exponents (n + 1)) =
          Fin.snoc (variableExponent (Fin.castLE hcn i')) 1 then a j i'.succ else 0) = a j i.succ := by
      intro i
      rw [if_neg (by rw [snoc_eq_snoc_iff]; exact fun h => ve_ne_zero _ h.1)]
      rw [Finset.sum_eq_single i]
      · simp
      · intro i' _ hi'
        rw [if_neg]
        rw [snoc_eq_snoc_iff]
        exact fun h => hi' (Fin.castLE_injective hcn (ve_injective h.1)).symm
      · simp
    refine hall _ (fun k => ?_) (fun k => ?_)
    · rw [hsplit']
      simp only [hv0, hvi, if_true, zero_mul, Finset.sum_const_zero, zero_add, hmold, zero_pow one_ne_zero,
        mul_zero, add_zero]
    · rw [hsplit']
      simp only [hv0, hvi, if_true, zero_mul, Finset.sum_const_zero, zero_add, hmnew, mono_zero, mono_ve,
        mul_one]
      rw [ha j k, Fin.sum_univ_succ]
      simp only [Fin.cons_zero, Fin.cons_succ, mul_one]
  -- (I3) `x_{n+1}^2`: the coefficient `1` on `x_{n+1}`
  have hI3 : ∀ k,
      ∑ b ∈ (monomialBasis (n + 1) (blockRank (n + 1) c)).toFinset,
        (fun b' : Exponents (n + 1) => if b' = Fin.snoc 0 1 then (1 : ℂ) else 0) b * ∏ i, z' k i ^ b i =
          ∏ i, z' k i ^ (Fin.snoc (0 : Exponents n) 2 : Exponents (n + 1)) i := by
    have hv0 : ∀ b : Exponents n, (if (Fin.snoc b 0 : Exponents (n + 1)) = Fin.snoc 0 1 then (1 : ℂ) else 0) = 0 := by
      intro b; simp [snoc_eq_snoc_iff]
    have hvi : ∀ i : Fin c, (if (Fin.snoc (variableExponent (Fin.castLE hcn i)) 1 : Exponents (n + 1)) =
        Fin.snoc 0 1 then (1 : ℂ) else 0) = 0 := by
      intro i; rw [if_neg]; rw [snoc_eq_snoc_iff]; exact fun h => ve_ne_zero _ h.1
    refine hall _ (fun k => ?_) (fun k => ?_)
    · rw [hsplit']
      simp only [hv0, hvi, if_true, zero_mul, Finset.sum_const_zero, zero_add, add_zero, hmold]
      simp
    · rw [hsplit']
      simp only [hv0, hvi, if_true, zero_mul, Finset.sum_const_zero, zero_add, add_zero, hmnew, one_mul]
  -- rows of the new system from `SatisfiesE1`
  have hrow : ∀ (y : Exponents (n + 1) → ℂ), SatisfiesE1 (blockRank (n + 1) c) (moment z' w') y →
      ∀ (α : Exponents (n + 1)) (k i j : Fin (n + 1)), InQuadraticBasis (r := blockRank (n + 1) c) α → i ≠ j →
      InQuadraticBasis (r := blockRank (n + 1) c) (variableExponent k + variableExponent i) →
      ¬ InQuadraticBasis (r := blockRank (n + 1) c) (variableExponent k + variableExponent j) →
      ∀ v : Exponents (n + 1) → ℂ, (∀ kk, ∑ b ∈ (monomialBasis (n + 1) (blockRank (n + 1) c)).toFinset,
        v b * ∏ x, z' kk x ^ b x = ∏ x, z' kk x ^ (variableExponent k + variableExponent j) x) →
      y (α + variableExponent i + (variableExponent k + variableExponent j)) =
        ∑ b ∈ (monomialBasis (n + 1) (blockRank (n + 1) c)).toFinset,
          if degree b = 2 then v b * y (α + variableExponent i + b) else 0 := by
    intro y hE α k i j hα hij hki hkj v hv
    have hdα := ((inQuad_iff hcn1 α).mp hα).1
    refine (linearPart_eq_zero_iff z' w' hnd' hdet' (basis_degree_le hcn1) y _ _
      (by rw [degree_add, degree_ve, hdα]) (by rw [degree_add, degree_ve, degree_ve]) v hv).mp ?_
    exact hE α hα k (ve_mem_basis hcn1 k) i j hij hki hkj
  have hcs : ∀ i : Fin n, (variableExponent i.castSucc : Exponents (n + 1)) = Fin.snoc (variableExponent i) 0 :=
    fun i => (snoc_ve i).symm
  have hcdve : ∀ i : Fin n, (∑ x : Fin n, if (x : ℕ) < c then variableExponent i x else 0) =
      if (i : ℕ) < c then 1 else 0 := fun i => cdeg_ve i
  -- the interpolants in the shape used by `SatisfiesE1`
  have hI1' : ∀ (k j : Fin n) kk,
      ∑ b ∈ (monomialBasis (n + 1) (blockRank (n + 1) c)).toFinset,
        (fun b' : Exponents (n + 1) => if b' (Fin.last n) = 0 then
          cc (variableExponent k + variableExponent j) (Fin.init b') else 0) b * ∏ i, z' kk i ^ b i =
        ∏ i, z' kk i ^ (variableExponent k.castSucc + variableExponent j.castSucc) i := by
    intro k j kk; rw [hcs, hcs, snoc_add]; exact hI1 _ kk
  have hI2' : ∀ (j : Fin n) kk,
      ∑ b ∈ (monomialBasis (n + 1) (blockRank (n + 1) c)).toFinset,
        (fun b' : Exponents (n + 1) => if b' = Fin.snoc 0 1 then a j 0 else
          ∑ i : Fin c, if b' = Fin.snoc (variableExponent (Fin.castLE hcn i)) 1 then a j i.succ else 0) b *
          ∏ i, z' kk i ^ b i = ∏ i, z' kk i ^ (variableExponent (Fin.last n) + variableExponent j.castSucc) i := by
    intro j kk; rw [heL, hcs, snoc_add, zero_add]; exact hI2 j kk
  have hI3' : ∀ kk,
      ∑ b ∈ (monomialBasis (n + 1) (blockRank (n + 1) c)).toFinset,
        (fun b' : Exponents (n + 1) => if b' = Fin.snoc 0 1 then (1 : ℂ) else 0) b * ∏ i, z' kk i ^ b i =
          ∏ i, z' kk i ^ (variableExponent (Fin.last n) + variableExponent (Fin.last n)) i := by
    intro kk; rw [heL, snoc_add]; exact hI3 kk
  have hsum_ci : ∀ (f : Fin c → ℂ) (i : Fin c), (∑ i' : Fin c,
      if (Fin.snoc (variableExponent (Fin.castLE hcn i)) 1 : Exponents (n + 1)) =
        Fin.snoc (variableExponent (Fin.castLE hcn i')) 1 then f i' else 0) = f i := by
    intro f i
    rw [Finset.sum_eq_single i]
    · simp
    · intro i' _ hi'
      rw [if_neg]
      rw [snoc_eq_snoc_iff]
      exact fun h => hi' (Fin.castLE_injective hcn (ve_injective h.1)).symm
    · simp
  have hVE' : ∀ y : Exponents (n + 1) → ℂ,
      (∀ γ, ¬ IsMomentVariable (blockRank (n + 1) c) γ → y γ = 0) →
      SatisfiesE1 (blockRank (n + 1) c) (moment z' w') y → y = 0 := by
    intro y hsupp hE
    -- (a) exponents without the new variable: the old system
    have hold : (fun γ : Exponents n => y (Fin.snoc γ 0)) = 0 := by
      refine hVE _ (fun γ hγ => hsupp _ (fun h => hγ (isMoment_of_snoc_zero hcn γ h))) ?_
      intro α hα k _ i j hij hki hkj
      have hdα := ((inQuad_iff hcn α).mp hα).1
      rw [linearPart_eq_zero_iff z w hnd hdet (basis_degree_le hcn) _ _ _
        (by rw [degree_add, degree_ve, hdα]) (by rw [degree_add, degree_ve, degree_ve])
        (cc (variableExponent k + variableExponent j)) (hcc _)]
      have h := hrow y hE (Fin.snoc α 0) k.castSucc i.castSucc j.castSucc ((inQuad_old_iff hcn α).mpr hα)
        (fun h => hij (Fin.castSucc_injective _ h))
        (by rw [hcs, hcs, snoc_add, inQuad_old_iff hcn]; exact hki)
        (by rw [hcs, hcs, snoc_add, inQuad_old_iff hcn]; exact hkj) _ (hI1' k j)
      rw [hsplit'] at h
      simp only [hcs, snoc_add, degree_snoc, Fin.snoc_last, Fin.init_snoc, if_true, one_ne_zero, if_false,
        zero_mul, ite_self, Finset.sum_const_zero, add_zero, Nat.add_zero, mul_zero] at h
      simpa using h
    -- (b) exponents of degree one in the new variable: condition (G)
    have hone : (fun δ : Exponents n => y (Fin.snoc δ 1)) = 0 := by
      refine hG cc hcc a ha _ ?_ ?_ ?_
      · intro δ hδ
        apply hsupp
        intro hm
        obtain ⟨h5, h2⟩ := isMoment_props hcn1 _ hm
        rw [degree_snoc] at h5
        rw [cdeg_snoc hcn] at h2
        have := hδ (by omega)
        omega
      · intro η j hη hcη hj
        obtain ⟨i0, hi0, hne⟩ := exists_C_of_cdeg (c := c) η (by omega)
        obtain ⟨hdeg, hsum⟩ := degree_sub_ve η i0 hne
        have hcd := cdeg_sub_ve η i0 hi0 hne
        have hα : InQuadraticBasis (r := blockRank (n + 1) c) (Fin.snoc (η - variableExponent i0) 0 : Exponents (n + 1)) :=
          (inQuad_old_iff hcn _).mpr ((inQuad_iff hcn _).mpr ⟨by omega, by omega⟩)
        have h := hrow y hE _ (Fin.last n) i0.castSucc j.castSucc hα
          (fun h => by have := congrArg Fin.val h; simp at this; omega)
          (by rw [heL, hcs, snoc_add, inQuad_snoc hcn]; simp [degree_ve, cdeg_ve, hi0])
          (by rw [heL, hcs, snoc_add, inQuad_snoc hcn]; simp [degree_ve, cdeg_ve]; omega) _ (hI2' j)
        rw [hsplit'] at h
        simp only [hcs, heL, snoc_add, Nat.add_zero, Nat.zero_add, add_zero, zero_add] at h
        rw [hsum] at h
        simp only [degree_snoc, degree_zero', degree_ve, snoc_eq_snoc_iff, and_false, false_and, if_false,
          zero_mul, ite_self, Finset.sum_const_zero, zero_add, if_true, true_and, ve_ne_zero, hsum_ci,
          Nat.zero_add, Nat.add_zero, add_zero, snoc_add, one_ne_zero, zero_ne_one] at h
        simpa [ve_injective.eq_iff, (Fin.castLE_injective hcn).eq_iff] using h
      · intro q θ hq hcq hθ hcθ
        obtain ⟨i0, hi0, hne⟩ := exists_C_of_cdeg (c := c) q (by omega)
        obtain ⟨hdeg, hsum⟩ := degree_sub_ve q i0 hne
        have hcd := cdeg_sub_ve q i0 hi0 hne
        obtain ⟨kk, jj, hkj, rfl⟩ := eq_ve_add_ve_of_degree_two hθ
        rw [cdeg_add, hcdve, hcdve] at hcθ
        have hkk : c ≤ (kk : ℕ) := by by_contra h; rw [if_pos (by omega)] at hcθ; omega
        have hjj : c ≤ (jj : ℕ) := by by_contra h; rw [if_pos (by omega)] at hcθ; omega
        have hα : InQuadraticBasis (r := blockRank (n + 1) c) (Fin.snoc (q - variableExponent i0) 1 : Exponents (n + 1)) :=
          (inQuad_snoc hcn _ _).mpr ⟨by omega, by omega⟩
        have h := hrow y hE _ kk.castSucc i0.castSucc jj.castSucc hα
          (fun h => by have := congrArg Fin.val h; simp at this; omega)
          (by rw [hcs, hcs, snoc_add, inQuad_old_iff hcn, inQuad_iff hcn, degree_add, degree_ve, degree_ve,
                cdeg_add, hcdve, hcdve, if_neg (by omega), if_pos hi0]; omega)
          (by rw [hcs, hcs, snoc_add, inQuad_old_iff hcn, inQuad_iff hcn, cdeg_add, hcdve, hcdve,
                if_neg (by omega), if_neg (by omega)]; omega) _ (hI1' kk jj)
        rw [hsplit'] at h
        simp only [hcs, snoc_add, Nat.add_zero, Nat.zero_add, add_zero, zero_add] at h
        rw [show q - variableExponent i0 + variableExponent i0 = q from hsum] at h
        simp only [degree_snoc, snoc_add, Fin.snoc_last, Fin.init_snoc, if_true, one_ne_zero, if_false,
          zero_mul, ite_self, Finset.sum_const_zero, add_zero, Nat.add_zero, Nat.zero_add, mul_zero] at h
        exact h
    -- (c) exponents of degree at least two in the new variable: the row of `x_{n+1}^2`
    have htwo : ∀ γ, IsMomentVariable (blockRank (n + 1) c) γ → 2 ≤ γ (Fin.last n) → y γ = 0 := by
      intro γ hm ht
      obtain ⟨h5, h2⟩ := isMoment_props hcn1 γ hm
      rw [eq_snoc_init γ] at h5 h2 ⊢
      set η0 := Fin.init γ
      set t := γ (Fin.last n)
      rw [degree_snoc] at h5
      rw [cdeg_snoc hcn] at h2
      obtain ⟨i0, hi0, hne⟩ := exists_C_of_cdeg (c := c) η0 (by omega)
      obtain ⟨hdeg, hsum⟩ := degree_sub_ve η0 i0 hne
      have hcd := cdeg_sub_ve η0 i0 hi0 hne
      have hα : InQuadraticBasis (r := blockRank (n + 1) c) (Fin.snoc (η0 - variableExponent i0) (t - 2) : Exponents (n + 1)) :=
        (inQuad_snoc hcn _ _).mpr ⟨by omega, by omega⟩
      have h := hrow y hE _ (Fin.last n) i0.castSucc (Fin.last n) hα
        (fun h => by have := congrArg Fin.val h; simp at this; omega)
        (by rw [heL, hcs, snoc_add, inQuad_snoc hcn]; simp [degree_ve, cdeg_ve, hi0])
        (by rw [heL, snoc_add, inQuad_snoc hcn]; simp [degree_zero']) _ hI3'
      rw [hsplit'] at h
      simp only [hcs, heL, snoc_add, Nat.add_zero, Nat.zero_add, add_zero, zero_add] at h
      rw [hsum, show t - 2 + (1 + 1) = t by omega] at h
      simp only [degree_snoc, degree_zero', degree_ve, snoc_eq_snoc_iff, ve_ne_zero, and_false, false_and,
        if_false, zero_mul, ite_self, mul_zero, Finset.sum_const_zero, zero_add, add_zero, Nat.add_zero,
        one_ne_zero, zero_ne_one] at h
      exact h
    funext γ
    by_cases hm : IsMomentVariable (blockRank (n + 1) c) γ
    · rcases Nat.lt_or_ge (γ (Fin.last n)) 2 with hlt | hge
      · rw [eq_snoc_init γ]
        rcases Nat.lt_succ_iff.mp hlt |>.lt_or_eq with h0 | h1
        · rw [Nat.lt_one_iff.mp h0]; exact congrFun hold (Fin.init γ)
        · rw [h1]; exact congrFun hone (Fin.init γ)
      · exact htwo γ hm hge
    · exact hsupp γ hm
  have hcastLE : ∀ i' : Fin c, (Fin.castLE hcn1 i' : Fin (n + 1)) = (Fin.castLE hcn i').castSucc :=
    fun i' => Fin.ext rfl
  have hz'p : ∀ k, z' (p' k) = Fin.snoc (z (p k)) 0 := fun k => hz'old (p k)
  have hcons : ∀ k, (Fin.cons (1 : ℂ) (fun i' : Fin c => z' (p' k) (Fin.castLE hcn1 i')) : Fin (c + 1) → ℂ) =
      (Fin.cons (1 : ℂ) (fun i' : Fin c => z (p k) (Fin.castLE hcn i')) : Fin (c + 1) → ℂ) := by
    intro k
    congr 1
    funext i'
    rw [hz'p, hcastLE, Fin.snoc_castSucc]
  have hσ' : (Matrix.of fun k i : Fin (c + 1) =>
      (Fin.cons (1 : ℂ) (fun i' : Fin c => z' (p' k) (Fin.castLE hcn1 i')) : Fin (c + 1) → ℂ) i).det ≠ 0 := by
    simp_rw [hcons]
    exact hσ
  have hG' : ∀ cc' : Exponents (n + 1) → Exponents (n + 1) → ℂ,
      (∀ θ k, ∑ b ∈ (monomialBasis (n + 1) (blockRank (n + 1) c)).toFinset, cc' θ b * ∏ i, z' k i ^ b i =
        ∏ i, z' k i ^ θ i) →
      ∀ a' : Fin (n + 1) → Fin (c + 1) → ℂ, (∀ j k, z' (p' k) j = ∑ i, a' j i *
        (Fin.cons (1 : ℂ) (fun i' : Fin c => z' (p' k) (Fin.castLE hcn1 i')) : Fin (c + 1) → ℂ) i) →
      ∀ u : Exponents (n + 1) → ℂ,
        (∀ δ, (degree δ = 4 → (∑ i : Fin (n + 1), if (i : ℕ) < c then δ i else 0) < 2) → u δ = 0) →
        (∀ η (j : Fin (n + 1)), degree η = 3 → 2 ≤ (∑ i : Fin (n + 1), if (i : ℕ) < c then η i else 0) →
          c ≤ (j : ℕ) → u (η + variableExponent j) =
            ∑ i : Fin c, a' j i.succ * u (η + variableExponent (Fin.castLE hcn1 i))) →
        (∀ q θ, degree q = 2 → (∑ i : Fin (n + 1), if (i : ℕ) < c then q i else 0) = 2 → degree θ = 2 →
          (∑ i : Fin (n + 1), if (i : ℕ) < c then θ i else 0) = 0 →
          u (q + θ) = ∑ b ∈ (monomialBasis (n + 1) (blockRank (n + 1) c)).toFinset,
            if degree b = 2 then cc' θ b * u (q + b) else 0) →
        u = 0 := by
    intro cc' hcc' a' ha' u hsupp hA hB
    -- the coefficients of old monomials are the old ones, extended by zero
    have huniq : ∀ (θ : Exponents n) b, b ∈ (monomialBasis (n + 1) (blockRank (n + 1) c)).toFinset →
        cc' (Fin.snoc θ 0) b = if b (Fin.last n) = 0 then cc θ (Fin.init b) else 0 := by
      intro θ b hb
      have := hinj' (fun b => cc' (Fin.snoc θ 0) b - if b (Fin.last n) = 0 then cc θ (Fin.init b) else 0)
        (fun k => by
          simp_rw [sub_mul]
          rw [Finset.sum_sub_distrib, hcc', hI1 θ k, sub_self]) b hb
      exact sub_eq_zero.mp this
    -- the new coordinate vanishes on the chosen points
    have ha'last : a' (Fin.last n) = 0 := by
      refine hσinj _ (funext fun k => ?_)
      have := ha' (Fin.last n) k
      rw [hcons, hz'p, Fin.snoc_last] at this
      rw [Pi.zero_apply, this]
      simp only [Matrix.mulVec, dotProduct, hMσ, Matrix.of_apply]
      exact Finset.sum_congr rfl fun i _ => mul_comm _ _
    have ha'' : ∀ (j : Fin n) k, z (p k) j = ∑ i, a' j.castSucc i *
        (Fin.cons (1 : ℂ) (fun i' : Fin c => z (p k) (Fin.castLE hcn i')) : Fin (c + 1) → ℂ) i := by
      intro j k
      have := ha' j.castSucc k
      rwa [hcons, hz'p, Fin.snoc_castSucc] at this
    -- (G) one level down gives the exponents without the new variable
    have hold : (fun δ : Exponents n => u (Fin.snoc δ 0)) = 0 := by
      refine hG cc hcc (fun j => a' j.castSucc) ha'' _ ?_ ?_ ?_
      · intro δ hδ
        exact hsupp _ (by rw [degree_snoc, cdeg_snoc hcn, add_zero]; exact hδ)
      · intro η j hη hcη hj
        have := hA (Fin.snoc η 0) j.castSucc (by rw [degree_snoc, hη]) (by rw [cdeg_snoc hcn]; exact hcη)
          (by simpa using hj)
        simp only [hcs, hcastLE, snoc_add, add_zero] at this
        exact this
      · intro q θ hq hcq hθ hcθ
        have := hB (Fin.snoc q 0) (Fin.snoc θ 0) (by rw [degree_snoc, hq]) (by rw [cdeg_snoc hcn, hcq])
          (by rw [degree_snoc, hθ]) (by rw [cdeg_snoc hcn, hcθ])
        rw [Finset.sum_congr rfl (fun b hb => by rw [huniq θ b hb]), hsplit'] at this
        simp only [snoc_add, add_zero, degree_snoc, Fin.snoc_last, Fin.init_snoc, if_true, one_ne_zero,
          if_false, zero_mul, ite_self, Finset.sum_const_zero, Nat.add_zero] at this
        exact this
    funext δ
    by_cases hδ : degree δ = 4 ∧ 2 ≤ (∑ i : Fin (n + 1), if (i : ℕ) < c then δ i else 0)
    · rw [eq_snoc_init δ] at hδ ⊢
      rcases Nat.eq_zero_or_pos (δ (Fin.last n)) with h0 | hpos
      · rw [h0]; exact congrFun hold (Fin.init δ)
      · rw [degree_snoc] at hδ
        rw [cdeg_snoc hcn] at hδ
        have := hA (Fin.snoc (Fin.init δ) (δ (Fin.last n) - 1)) (Fin.last n)
          (by rw [degree_snoc]; omega) (by rw [cdeg_snoc hcn]; exact hδ.2) (by simp; omega)
        rw [ha'last] at this
        simp only [Pi.zero_apply, zero_mul, Finset.sum_const_zero] at this
        rw [heL, snoc_add, add_zero, Nat.sub_add_cancel hpos] at this
        exact this
    · exact hsupp δ (fun h4 => by
        by_contra hlt
        exact hδ ⟨h4, by omega⟩)
  exact ⟨z', w', p', hw'ne, hdet', hVE', hσ', hG'⟩

def H1 : Prop :=
  ∀ n c : ℕ, 1 ≤ c → ∀ hcn : c ≤ n, momentCount n c ≤ rowCount n c →
    (∀ m : ℕ, c ≤ m → m < n → rowCount m c < momentCount m c) →
    ∃ (z : Fin (blockRank n c) → Fin n → ℂ) (w : Fin (blockRank n c) → ℂ) (p : Fin (c + 1) → Fin (blockRank n c)),
    (∀ k, w k ≠ 0) ∧ (basisMatrix (r := blockRank n c) (moment z w)).det ≠ 0 ∧
    (∀ y : Exponents n → ℂ, (∀ γ, ¬ IsMomentVariable (blockRank n c) γ → y γ = 0) →
      SatisfiesE1 (blockRank n c) (moment z w) y → y = 0) ∧
    (Matrix.of fun k i : Fin (c + 1) => (Fin.cons (1 : ℂ) (fun i' : Fin c => z (p k) (Fin.castLE hcn i')) : Fin (c + 1) → ℂ) i).det ≠ 0 ∧
    ∀ cc : Exponents n → Exponents n → ℂ,
      (∀ θ k, ∑ b ∈ (monomialBasis n (blockRank n c)).toFinset, cc θ b * ∏ i, z k i ^ b i = ∏ i, z k i ^ θ i) →
    ∀ a : Fin n → Fin (c + 1) → ℂ, (∀ j k, z (p k) j = ∑ i, a j i * (Fin.cons (1 : ℂ) (fun i' : Fin c => z (p k) (Fin.castLE hcn i')) : Fin (c + 1) → ℂ) i) →
    ∀ u : Exponents n → ℂ,
      (∀ δ, (degree δ = 4 → (∑ i : Fin n, if (i : ℕ) < c then δ i else 0) < 2) → u δ = 0) →
      (∀ η (j : Fin n), degree η = 3 → 2 ≤ (∑ i : Fin n, if (i : ℕ) < c then η i else 0) → c ≤ (j : ℕ) →
        u (η + variableExponent j) = ∑ i : Fin c, a j i.succ * u (η + variableExponent (Fin.castLE hcn i))) →
      (∀ q θ, degree q = 2 → (∑ i : Fin n, if (i : ℕ) < c then q i else 0) = 2 → degree θ = 2 → (∑ i : Fin n, if (i : ℕ) < c then θ i else 0) = 0 →
        u (q + θ) = ∑ b ∈ (monomialBasis n (blockRank n c)).toFinset, if degree b = 2 then cc θ b * u (q + b) else 0) →
      u = 0

def H2 : Prop :=
  ∀ n r : ℕ,
    (∃ c : ℕ, 1 ≤ c ∧ c ≤ n ∧ r ≤ blockRank n c ∧ Efficient n (blockRank n c) false) →
      Efficient n r true

theorem main : H1 → H2 → type_of% @OMA.S_arxiv_2506_22564.main := by
  intro h1 h2
  refine ⟨?_, h2⟩
  intro n c hc hcn hcount
  classical
  have hex : ∃ m, c ≤ m ∧ momentCount m c ≤ rowCount m c := ⟨n, hcn, hcount⟩
  set n0 := Nat.find hex with hn0
  have hP : c ≤ n0 ∧ momentCount n0 c ≤ rowCount n0 c := Nat.find_spec hex
  have hle : n0 ≤ n := Nat.find_min' hex ⟨hcn, hcount⟩
  have hbase := h1 n0 c hc hP.1 hP.2 (fun m hcm hmn => by
    have := Nat.find_min hex hmn
    push Not at this
    exact this hcm)
  have hind : ∀ m, n0 ≤ m → ∀ h : c ≤ m, ∃ (z : Fin (blockRank m c) → Fin m → ℂ) (w : Fin (blockRank m c) → ℂ) (p : Fin (c + 1) → Fin (blockRank m c)),
      (∀ k, w k ≠ 0) ∧ (basisMatrix (r := blockRank m c) (moment z w)).det ≠ 0 ∧
      (∀ y : Exponents m → ℂ, (∀ γ, ¬ IsMomentVariable (blockRank m c) γ → y γ = 0) →
        SatisfiesE1 (blockRank m c) (moment z w) y → y = 0) ∧
      (Matrix.of fun k i : Fin (c + 1) => (Fin.cons (1 : ℂ) (fun i' : Fin c => z (p k) (Fin.castLE h i')) : Fin (c + 1) → ℂ) i).det ≠ 0 ∧
      ∀ cc : Exponents m → Exponents m → ℂ,
        (∀ θ k, ∑ b ∈ (monomialBasis m (blockRank m c)).toFinset, cc θ b * ∏ i, z k i ^ b i = ∏ i, z k i ^ θ i) →
      ∀ a : Fin m → Fin (c + 1) → ℂ, (∀ j k, z (p k) j = ∑ i, a j i * (Fin.cons (1 : ℂ) (fun i' : Fin c => z (p k) (Fin.castLE h i')) : Fin (c + 1) → ℂ) i) →
      ∀ u : Exponents m → ℂ,
        (∀ δ, (degree δ = 4 → (∑ i : Fin m, if (i : ℕ) < c then δ i else 0) < 2) → u δ = 0) →
        (∀ η (j : Fin m), degree η = 3 → 2 ≤ (∑ i : Fin m, if (i : ℕ) < c then η i else 0) → c ≤ (j : ℕ) →
          u (η + variableExponent j) = ∑ i : Fin c, a j i.succ * u (η + variableExponent (Fin.castLE h i))) →
        (∀ q θ, degree q = 2 → (∑ i : Fin m, if (i : ℕ) < c then q i else 0) = 2 → degree θ = 2 → (∑ i : Fin m, if (i : ℕ) < c then θ i else 0) = 0 →
          u (q + θ) = ∑ b ∈ (monomialBasis m (blockRank m c)).toFinset, if degree b = 2 then cc θ b * u (q + b) else 0) →
        u = 0 := by
    intro m hm
    induction m, hm using Nat.le_induction with
    | base => intro h; exact hbase
    | succ m hm ih => intro h; exact step m c hc (by omega) (ih (by omega))
  obtain ⟨z, w, p, hw, hdet, hVE, -⟩ := hind n hle hcn
  exact ⟨z, w, hw, hdet, fun y hy hE _ => hVE y hy hE⟩

end OMA.R_arxiv_2506_22564_R1
