import OMAStatements.S_mo_111568

/-!
# Optimality of the explicit Gibbs code

A tangent to each binary entropy bounds the objective by a linear function
of the bit marginals. Sorting the two lists in opposite probability and
linear-score orders minimizes that linear cost. Every strict comparison
of two binary word scores can be preserved by an integer score from the
stated list. Scale the strict inequalities to have margin one and take a
feasible point with a maximal set of tight inequalities. A null direction
would yield an additional tight inequality, so independent tight rows span
the space. Cramer's rule produces the required integer weights.

For rational edge factors, all marginals have a common natural denominator
D. Multiplying total entropy by D gives a constant minus the logarithm of
the product of s^s (D-s)^(D-s) over the bit numerators s.
-/

open scoped BigOperators Classical Matrix
noncomputable section
open OMA.S_mo_111568
namespace EntropyCode

def feasible {n : ℕ} {I : Type*} (A : Matrix I (Fin n) ℝ) (b : I → ℝ) (x : Fin n → ℝ) :=
  ∀ i, b i ≤ A i ⬝ᵥ x

def tight {n : ℕ} {I : Type*} [Fintype I] (A : Matrix I (Fin n) ℝ) (b : I → ℝ) (x : Fin n → ℝ) :=
  Finset.univ.filter fun i => A i ⬝ᵥ x = b i

theorem move_to_face {n : ℕ} {I : Type*} [Fintype I] {A : Matrix I (Fin n) ℝ} {b : I → ℝ}
    {x d : Fin n → ℝ} (hx : feasible A b x) (hd : ∀ i ∈ tight A b x, A i ⬝ᵥ d = 0)
    (somePos : ∃ i, 0 < A i ⬝ᵥ d) :
    ∃ y, feasible A b y ∧ (tight A b x).card < (tight A b y).card := by
  let P := Finset.univ.filter fun i => 0 < A i ⬝ᵥ d
  have hp : P.Nonempty := by obtain ⟨i,hi⟩ := somePos; exact ⟨i,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hi⟩⟩
  let ratio (i : I) := (A i ⬝ᵥ x - b i) / (A i ⬝ᵥ d)
  obtain ⟨j,hj,least⟩ := Finset.exists_min_image P ratio hp
  have dj := (Finset.mem_filter.mp hj).2
  have nj : j ∉ tight A b x := fun h => (ne_of_gt dj) (hd j h)
  have ej : A j ⬝ᵥ x ≠ b j := by simpa [tight] using nj
  let t := ratio j
  have ht : 0 < t := div_pos (sub_pos.mpr (lt_of_le_of_ne (hx j) ej.symm)) dj
  let y := x - t • d
  have ey (i : I) : A i ⬝ᵥ y = A i ⬝ᵥ x - t * (A i ⬝ᵥ d) := by simp [y,dotProduct_sub,dotProduct_smul]
  refine ⟨y,?_,?_⟩
  · intro i
    rw [ey]
    by_cases h : 0 < A i ⬝ᵥ d
    · have hr : t ≤ ratio i := least i (Finset.mem_filter.mpr ⟨Finset.mem_univ _,h⟩)
      have he := (le_div_iff₀ h).mp hr
      linarith
    · have he := mul_nonpos_of_nonneg_of_nonpos ht.le (le_of_not_gt h)
      linarith [hx i]
  · have sub : tight A b x ⊆ tight A b y := by
      intro i hi
      have eq := (Finset.mem_filter.mp hi).2
      simp [tight,ey,hd i hi,eq]
    have hit : j ∈ tight A b y := by
      have hmul : t * (A j ⬝ᵥ d) = A j ⬝ᵥ x - b j := div_mul_cancel₀ _ dj.ne'
      simp [tight,ey,hmul]
    exact Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨sub,fun eq => nj (eq ▸ hit)⟩)

theorem active_kernel {n : ℕ} {I : Type*} [Fintype I] (A : Matrix I (Fin n) ℝ) (b : I → ℝ)
    (available : ∃ x, feasible A b x) (separates : ∀ d, (∀ i, A i ⬝ᵥ d = 0) → d = 0) :
    ∃ x, feasible A b x ∧ ∀ d, (∀ i ∈ tight A b x, A i ⬝ᵥ d = 0) → d = 0 := by
  let S := (Finset.range (Fintype.card I+1)).filter fun m =>
    ∃ x, feasible A b x ∧ (tight A b x).card = m
  have mem (x) (hx : feasible A b x) : (tight A b x).card ∈ S :=
    Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.card_le_univ _)),x,hx,rfl⟩
  obtain ⟨x0,h0⟩ := available
  have hs : S.Nonempty := ⟨_,mem x0 h0⟩
  obtain ⟨x,hx,ho⟩ := (Finset.mem_filter.mp (S.max'_mem hs)).2
  refine ⟨x,hx,?_⟩
  intro d hd
  by_contra h
  obtain ⟨i,hi⟩ : ∃ i, A i ⬝ᵥ d ≠ 0 := by
    by_contra! z
    exact h (separates d z)
  have advance : ∃ y, feasible A b y ∧ (tight A b x).card < (tight A b y).card := by
    rcases lt_or_gt_of_ne hi with neg|pos
    · apply move_to_face (d := -d) hx
      · intro j hj; simp [dotProduct_neg,hd j hj]
      · exact ⟨i,by simpa [dotProduct_neg] using neg⟩
    · exact move_to_face hx hd ⟨i,pos⟩
  obtain ⟨y,hy,more⟩ := advance
  exact (not_lt_of_ge (S.le_max' _ (mem y hy))) (ho ▸ more)

theorem row_basis {n : ℕ} {I : Type*} [Fintype I] (A : Matrix I (Fin n) ℝ)
    (sep : ∀ d, (∀ i, A i ⬝ᵥ d = 0) → d = 0) :
    ∃ g : Fin n → I, IsUnit (Matrix.of fun i j => A (g i) j).det := by
  have inj : Function.Injective A.mulVecLin := by
    apply LinearMap.ker_eq_bot.mp
    apply eq_bot_iff.mpr
    intro d hd
    exact sep d (fun i => congrFun (LinearMap.mem_ker.mp hd) i)
  have dim := LinearMap.finrank_range_of_inj inj
  change A.rank = _ at dim
  rw [A.rank_eq_finrank_span_row] at dim
  have top := Submodule.eq_top_of_finrank_eq dim
  obtain ⟨s,hs,hsp,hli⟩ := exists_linearIndependent ℝ (Set.range A.row)
  have fs := (Set.finite_range A.row).subset hs
  letI := fs.fintype
  have span : ⊤ ≤ Submodule.span ℝ (Set.range (Subtype.val : s → (Fin n → ℝ))) := by
    rw [Subtype.range_coe,hsp,top]
  let basis := Module.Basis.mk hli span
  have hsCard : Fintype.card s = n := by
    rw [← Module.finrank_eq_card_basis basis,Module.finrank_pi,Fintype.card_fin]
  let e := (Fintype.equivFinOfCardEq hsCard).symm
  have h (i : Fin n) : ∃ j : I, A.row j = (e i).val := hs (e i).property
  choose g hg using h
  refine ⟨g,(Matrix.isUnit_iff_isUnit_det _).mp (Matrix.linearIndependent_rows_iff_isUnit.mp ?_)⟩
  change LinearIndependent ℝ (fun i => A.row (g i))
  simp_rw [hg]
  exact (linearIndependent_equiv e).mpr hli

theorem vertex_system {n : ℕ} {I : Type*} [Fintype I] (A : Matrix I (Fin n) ℝ) (b : I → ℝ)
    (available : ∃ x, feasible A b x) (sep : ∀ d, (∀ i, A i ⬝ᵥ d = 0) → d = 0) :
    ∃ g : Fin n → I, let M := Matrix.of fun i j => A (g i) j
      IsUnit M.det ∧ feasible A b (M⁻¹ *ᵥ (b ∘ g)) := by
  obtain ⟨x,hx,hker⟩ := active_kernel A b available sep
  let J := ↥(tight A b x)
  let B : Matrix J (Fin n) ℝ := Matrix.of fun i j => A i.val j
  have hb : ∀ d, (∀ i, B i ⬝ᵥ d = 0) → d = 0 := by
    intro d hd
    exact hker d (fun i hi => hd ⟨i,hi⟩)
  obtain ⟨g,hg⟩ := row_basis B hb
  let M := Matrix.of fun i j => B (g i) j
  let f (i : Fin n) : I := (g i).val
  have eq : M *ᵥ x = b ∘ f := by
    funext i
    exact (Finset.mem_filter.mp (g i).property).2
  refine ⟨f,hg,?_⟩
  change feasible A b (M⁻¹ *ᵥ (b ∘ f))
  rw [← eq,Matrix.mulVec_mulVec,Matrix.nonsing_inv_mul M hg,Matrix.one_mulVec]
  exact hx

def score {n : ℕ} (c : Fin n → ℝ) (w : Word n) : ℝ :=
  ∑ i, (w i).val * c i

def difference {n : ℕ} (x y : Word n) (i : Fin n) : Fin 3 :=
  ⟨1+(y i).val-(x i).val,by have := (x i).isLt; have := (y i).isLt; omega⟩

theorem diff_cast {n : ℕ} (x y : Word n) (i : Fin n) :
    ((difference x y i).val : ℝ) - 1 = (y i).val - (x i).val := by
  have h : (x i).val ≤ 1+(y i).val := by have := (x i).isLt; omega
  simp [difference,Nat.cast_sub h]
  ring

theorem dot_diff {n : ℕ} (x y : Word n) (c : Fin n → ℝ) :
    (fun i => ((difference x y i).val : ℝ) - 1) ⬝ᵥ c = score c y - score c x := by
  simp only [dotProduct,score,← Finset.sum_sub_distrib,diff_cast,sub_mul]

theorem score_single {n : ℕ} (c : Fin n → ℝ) (i : Fin n) :
    score c (Pi.single i 1) = c i := by
  classical
  unfold score
  rw [Finset.sum_eq_single i]
  · simp
  · intro j _ h; simp [Pi.single_eq_of_ne h]
  · simp

theorem score_zero {n : ℕ} (c : Fin n → ℝ) : score c (0 : Word n) = 0 := by simp [score]

theorem scale_feasible {I : Type*} [Fintype I] {n : ℕ} (A : Matrix I (Fin n) ℝ) (c : Fin n → ℝ)
    (hn : ∀ i, 0 ≤ A i ⬝ᵥ c) :
    ∃ z, feasible A (fun i => if 0 < A i ⬝ᵥ c then 1 else 0) z := by
  let S := insert (1:ℝ) ((Finset.univ.filter fun i => 0 < A i ⬝ᵥ c).image (fun i => A i ⬝ᵥ c))
  have hs : S.Nonempty := ⟨1,Finset.mem_insert_self _ _⟩
  let t := S.min' hs
  have ht : 0 < t := by
    have hh := S.min'_mem hs
    rcases Finset.mem_insert.mp hh with one|other
    · change 0 < S.min' hs; rw [one]; norm_num
    · obtain ⟨i,hi,e⟩ := Finset.mem_image.mp other
      change 0 < S.min' hs
      rw [← e]; exact (Finset.mem_filter.mp hi).2
  refine ⟨t⁻¹ • c,fun i => ?_⟩
  rw [dotProduct_smul,smul_eq_mul]
  change (if 0 < A i ⬝ᵥ c then (1:ℝ) else 0) ≤ t⁻¹ * (A i ⬝ᵥ c)
  by_cases pos : 0 < A i ⬝ᵥ c
  · rw [if_pos pos,← div_eq_inv_mul]
    apply (one_le_div ht).mpr
    exact S.min'_le _ (Finset.mem_insert_of_mem (Finset.mem_image.mpr
      ⟨i,Finset.mem_filter.mpr ⟨Finset.mem_univ _,pos⟩,rfl⟩))
  · rw [if_neg pos]
    exact mul_nonneg (inv_nonneg.mpr ht.le) (hn i)

theorem cramer_cast {n : ℕ} (p : Pattern n) (v : Fin n → ℝ)
    (hv : (intMatrix p).map (Int.castRingHom ℝ) *ᵥ v = fun i => (rhs p i : ℝ)) (i : Fin n) :
    (weights p i : ℝ) = ((intMatrix p).map (Int.castRingHom ℝ)).det^2 * v i := by
  let M := (intMatrix p).map (Int.castRingHom ℝ)
  have e : M.cramer (M *ᵥ v) i = M.det * v i := by
    rw [Matrix.cramer_eq_adjugate_mulVec,Matrix.mulVec_mulVec,Matrix.adjugate_mul,
      Matrix.smul_mulVec,Matrix.one_mulVec]
    rfl
  have castdet (Z : Matrix (Fin n) (Fin n) ℤ) :
      (Z.det : ℝ) = (Z.map (Int.castRingHom ℝ)).det := (Int.castRingHom ℝ).map_det Z
  have mapeq : ((intMatrix p).updateCol i (rhs p)).map (Int.castRingHom ℝ) =
      M.updateCol i (fun j => (rhs p j : ℝ)) := by rw [Matrix.map_updateCol]; rfl
  change M *ᵥ v = _ at hv
  rw [Matrix.cramer_apply,hv] at e
  simp only [weights,Int.cast_mul,castdet,mapeq,e]
  change M.det * (M.det * v i) = M.det^2 * v i
  ring

theorem pattern_order {n : ℕ} (c : Fin n → ℝ) :
    ∃ p : Pattern n, ∀ x y, score c x < score c y → intScore p x < intScore p y := by
  let I := {xy : Word n × Word n // score c xy.1 ≤ score c xy.2}
  let D (i : I) := difference i.val.1 i.val.2
  let A : Matrix I (Fin n) ℝ := Matrix.of fun i j => ((D i j).val : ℝ) - 1
  let b (i : I) : ℝ := if 0 < A i ⬝ᵥ c then 1 else 0
  have diff (i : I) (d : Fin n → ℝ) : A i ⬝ᵥ d = score d i.val.2 - score d i.val.1 :=
    dot_diff _ _ _
  have hn (i : I) : 0 ≤ A i ⬝ᵥ c := by rw [diff]; exact sub_nonneg.mpr i.property
  have sep (d : Fin n → ℝ) (h : ∀ i, A i ⬝ᵥ d = 0) : d = 0 := by
    funext j
    let z : Word n := Pi.single j 1
    rcases le_total (score c 0) (score c z) with hp|hp
    · let i : I := ⟨(0,z),hp⟩
      have he := (diff i d).symm.trans (h i)
      simpa [i,z,score_single,score_zero] using he
    · let i : I := ⟨(z,0),hp⟩
      have he := (diff i d).symm.trans (h i)
      simpa [i,z,score_single,score_zero] using he
  obtain ⟨g,hunit,hv⟩ := vertex_system A b (scale_feasible A c hn) sep
  let M : Matrix (Fin n) (Fin n) ℝ := Matrix.of fun i j => A (g i) j
  let v := M⁻¹ *ᵥ (b ∘ g)
  have hM : IsUnit M.det := hunit
  have he : M *ᵥ v = b ∘ g := by dsimp [v]; rw [Matrix.mulVec_mulVec,Matrix.mul_nonsing_inv M hM,Matrix.one_mulVec]
  let p : Pattern n := (fun i => D (g i),fun i => if 0 < A (g i) ⬝ᵥ c then 1 else 0)
  have hz : (intMatrix p).map (Int.castRingHom ℝ) = M := by
    ext i j
    simp [intMatrix,p,M,A]
  have hr : (fun i => (rhs p i : ℝ)) = b ∘ g := by
    funext i
    by_cases hh : 0 < A (g i) ⬝ᵥ c <;> simp [rhs,p,b,Function.comp_def,hh]
  have system : (intMatrix p).map (Int.castRingHom ℝ) *ᵥ v = fun i => (rhs p i : ℝ) := by rw [hz,hr,he]
  have weight (i : Fin n) : (weights p i : ℝ) = M.det^2 * v i := hz ▸ cramer_cast p v system i
  have scored (x : Word n) : (intScore p x : ℝ) = M.det^2 * score v x := by
    unfold intScore score
    push_cast
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    rw [weight]; ring
  refine ⟨p,?_⟩
  intro x y hxy
  let i : I := ⟨(x,y),hxy.le⟩
  have hb : b i = 1 := if_pos (by rw [diff]; exact sub_pos.mpr hxy)
  have ha : b i ≤ A i ⬝ᵥ v := hv i
  rw [hb,diff] at ha
  have hy : score v x < score v y := by change 1 ≤ score v y - score v x at ha; linarith
  have positive : 0 < M.det^2 := sq_pos_of_ne_zero hM.ne_zero
  exact_mod_cast (show (intScore p x : ℝ) < (intScore p y : ℝ) by
    rw [scored,scored]; exact mul_lt_mul_of_pos_left hy positive)

theorem marginal_interior {n : ℕ} (P : Word n → ℝ) (hp : ∀ x, 0 < P x) (hn : ∑ x, P x = 1)
    (f : Equiv.Perm (Word n)) (i : Fin n) : 0 < marginal P f i ∧ marginal P f i < 1 := by
  constructor
  · apply Finset.sum_pos' (fun x _ => mul_nonneg (hp x).le (Nat.cast_nonneg _))
    refine ⟨f.symm (fun _ => 1),Finset.mem_univ _,?_⟩
    simp [hp]
  · rw [← hn]
    apply Finset.sum_lt_sum
    · intro x _
      have a : (f x i).val ≤ 1 := by have := (f x i).isLt; omega
      exact (mul_le_mul_of_nonneg_left (by exact_mod_cast a : ((f x i).val:ℝ) ≤ 1) (hp x).le).trans_eq (mul_one _)
    · refine ⟨f.symm (fun _ => 0),Finset.mem_univ _,?_⟩
      simp [hp]

def gradient {n : ℕ} (P : Word n → ℝ) (f : Equiv.Perm (Word n)) (i : Fin n) : ℝ :=
  Real.log (1-marginal P f i) - Real.log (marginal P f i)

theorem entropy_tangent {x y : ℝ} (hx : 0 < x ∧ x < 1) (hy : 0 ≤ y ∧ y ≤ 1) :
    Real.binEntropy y - Real.binEntropy x ≤ (Real.log (1-x)-Real.log x)*(y-x) := by
  have h := Real.strictConcave_binEntropy.concaveOn
  have hfd := Real.hasDerivAt_binEntropy hx.1.ne' hx.2.ne
  have hm : x ∈ Set.Icc (0:ℝ) 1 := ⟨hx.1.le,hx.2.le⟩
  rcases lt_trichotomy x y with hxy|rfl|hyx
  · have hs := h.slope_le_of_hasDerivAt hm hy hxy hfd
    rw [slope_def_field] at hs
    exact (div_le_iff₀ (sub_pos.mpr hxy)).mp hs
  · simp
  · have hs := h.le_slope_of_hasDerivAt hy hm hyx hfd
    rw [slope_def_field] at hs
    have hh := (le_div_iff₀ (sub_pos.mpr hyx)).mp hs
    linarith

theorem dot_marginals {n : ℕ} (P : Word n → ℝ) (f : Equiv.Perm (Word n)) (c : Fin n → ℝ) :
    (∑ i, c i * marginal P f i) = ∑ x, P x * score c (f x) := by
  simp only [marginal,score,Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro x _
  apply Finset.sum_congr rfl
  intro i _
  ring

theorem entropy_compare {n : ℕ} (P : Word n → ℝ) (hp : ∀ x, 0 < P x) (hn : ∑ x, P x = 1)
    (f g : Equiv.Perm (Word n))
    (hcost : (∑ x, P x * score (gradient P f) (g x)) ≤
             (∑ x, P x * score (gradient P f) (f x))) : totalEntropy P g ≤ totalEntropy P f := by
  have h (i : Fin n) := entropy_tangent (marginal_interior P hp hn f i)
    (show 0 ≤ marginal P g i ∧ marginal P g i ≤ 1 from
      ⟨(marginal_interior P hp hn g i).1.le,(marginal_interior P hp hn g i).2.le⟩)
  change ∀ i, Real.binEntropy (marginal P g i) - Real.binEntropy (marginal P f i) ≤
    gradient P f i * (marginal P g i - marginal P f i) at h
  have hh := Finset.sum_le_sum (s:=Finset.univ) (fun i _ => h i)
  simp only [mul_sub,Finset.sum_sub_distrib,dot_marginals] at hh
  unfold totalEntropy
  linarith

theorem sorted_mono {n : ℕ} {α : Type*} [LinearOrder α] (key : Word n → α) :
    Monotone (key ∘ sortedWords key) := by
  intro i j hij
  exact Tuple.monotone_sort (key ∘ (finFunctionFinEquiv.symm : Fin (2^n) ≃ Word n)) hij

theorem gibbs_pos (n : ℕ) (T : ℝ) : 0 < partition n T :=
  Finset.sum_pos (fun w _ => Real.exp_pos _) Finset.univ_nonempty

theorem gibbs_total (n : ℕ) (T : ℝ) : ∑ w, gibbs n T w = 1 := by
  simp only [gibbs,← Finset.sum_div]
  exact div_self (gibbs_pos n T).ne'

theorem mass_decreases {n : ℕ} {T : ℝ} (hT : 0 < T) {x y : Word n} (h : energy x ≤ energy y) :
    gibbs n T y ≤ gibbs n T x := by
  apply div_le_div_of_nonneg_right _ (gibbs_pos n T).le
  apply Real.exp_le_exp.mpr
  apply div_le_div_of_nonneg_right _ hT.le
  exact_mod_cast (by omega : -(2*(energy y : ℤ)) ≤ -(2*(energy x : ℤ)))

theorem code_dominates {n : ℕ} {T : ℝ} (hT : 0 < T) (f : Equiv.Perm (Word n)) :
    ∃ p : Pattern n, totalEntropy (gibbs n T) (assignment p) ≤ totalEntropy (gibbs n T) f := by
  let P := gibbs n T
  let c := gradient P f
  obtain ⟨p,hp⟩ := pattern_order c
  let g := assignment p
  let order := sortedWords (@energy n)
  have av : Antivary P (fun x => score c (g x)) := by
    intro x y h
    have hxy := hp _ _ h
    have hindex : order.symm x < order.symm y := by
      by_contra! hn
      exact (not_le_of_gt hxy) (sorted_mono (intScore p) hn)
    apply mass_decreases hT
    simpa [order, Function.comp_apply] using sorted_mono (@energy n) hindex.le
  have hcost := av.sum_mul_le_sum_mul_comp_perm (σ := f.trans g.symm)
  refine ⟨p,entropy_compare P (fun x => div_pos (Real.exp_pos _) (gibbs_pos n T)) (gibbs_total n T) f g ?_⟩
  simpa [Equiv.trans_apply] using hcost

theorem mem_patterns {n : ℕ} (p : Pattern n) : p ∈ patterns n := by
  rcases p with ⟨a,b⟩
  unfold patterns
  apply List.mem_flatMap.mpr
  refine ⟨a,List.mem_ofFn.mpr ⟨finFunctionFinEquiv (fun i => finFunctionFinEquiv (a i)),?_⟩,?_⟩
  · simp
  · exact List.mem_ofFn.mpr ⟨finFunctionFinEquiv b,by simp⟩

theorem length_patterns (n : ℕ) : (patterns n).length = 2^n * 3^(n*n) := by
  simp [patterns,List.length_flatMap,Function.comp_def,List.ofFn_const,List.sum_replicate, ← pow_mul, Nat.mul_comm]

theorem scan_le_start {α β : Type*} [LinearOrder β] (cost : α → β) (a : α) (l : List α) :
    cost (scan cost a l) ≤ cost a := by
  induction l generalizing a with
  | nil => exact le_rfl
  | cons b l ih =>
    exact (ih (pick cost a b)).trans (by unfold pick; split <;> order)

theorem scan_le_mem {α β : Type*} [LinearOrder β] (cost : α → β) (a b : α) (l : List α) (hb : b ∈ l) :
    cost (scan cost a l) ≤ cost b := by
  induction l generalizing a with
  | nil => simp at hb
  | cons x l ih =>
    rcases List.mem_cons.mp hb with hh|hh
    · subst b
      exact (scan_le_start cost (pick cost a x) l).trans (by unfold pick; split <;> order)
    · exact ih (pick cost a x) hh

theorem solve_real :
    (∀ n : ℕ, (patterns n).length = 2^n * 3^(n*n)) ∧
    ∀ (n : ℕ) (T : ℝ), 0 < T → ∀ f : Equiv.Perm (Word n),
      totalEntropy (gibbs n T) (optimalCode n T) ≤ totalEntropy (gibbs n T) f := by
  refine ⟨length_patterns,?_⟩
  intro n T hT f
  obtain ⟨p,h⟩ := code_dominates hT f
  exact (scan_le_mem (fun q => totalEntropy (gibbs n T) (assignment q)) _ p _ (mem_patterns p)).trans h

theorem factor_pos (D s : ℕ) (hs : 0 < s ∧ s < D) : 0 < countFactor D s :=
  Nat.mul_pos (pow_pos hs.1 _) (pow_pos (Nat.sub_pos_of_lt hs.2) _)

theorem log_factor {D s : ℕ} (hs : 0 < s ∧ s < D) :
    (D:ℝ) * Real.binEntropy ((s:ℝ)/D) =
      D * Real.log D - Real.log (countFactor D s) := by
  have hd : 0 < (D:ℝ) := by exact_mod_cast hs.1.trans hs.2
  have hx : 0 < (s:ℝ) := by exact_mod_cast hs.1
  have hy : 0 < ((D-s:ℕ):ℝ) := by exact_mod_cast Nat.sub_pos_of_lt hs.2
  have hcomp : 1-(s:ℝ)/D = ((D-s:ℕ):ℝ)/D := by
    rw [Nat.cast_sub hs.2.le]; field_simp
  rw [Real.binEntropy,hcomp,Real.log_inv,Real.log_inv,
    Real.log_div hx.ne' hd.ne',Real.log_div hy.ne' hd.ne']
  simp only [countFactor,Nat.cast_mul,Nat.cast_pow]
  rw [Real.log_mul (pow_pos hx _).ne' (pow_pos hy _).ne',Real.log_pow,Real.log_pow,Nat.cast_sub hs.2.le]
  field_simp
  ring

theorem count_identity {n : ℕ} {D : ℕ} (s : Fin n → ℕ) (hs : ∀ i, 0 < s i ∧ s i < D) :
    (D:ℝ) * (∑ i, Real.binEntropy ((s i:ℝ)/D)) =
      n * (D * Real.log D) - Real.log (countProduct D s) := by
  rw [Finset.mul_sum]
  simp_rw [log_factor (hs _)]
  simp only [Finset.sum_sub_distrib,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
  unfold countProduct
  push_cast
  rw [Real.log_prod (fun i _ => by exact_mod_cast (factor_pos D (s i) (hs i)).ne')]

theorem compare_counts {n D : ℕ} (hD : 0 < D) (s t : Fin n → ℕ)
    (hs : ∀ i, 0 < s i ∧ s i < D) (ht : ∀ i, 0 < t i ∧ t i < D) :
    (∑ i, Real.binEntropy ((s i:ℝ)/D)) ≤ (∑ i, Real.binEntropy ((t i:ℝ)/D)) ↔
      countProduct D t ≤ countProduct D s := by
  have hd : (0:ℝ) < D := by exact_mod_cast hD
  have pos (u : Fin n → ℕ) (hu : ∀ i, 0 < u i ∧ u i < D) : 0 < (countProduct D u : ℝ) := by
    exact_mod_cast Finset.prod_pos (s:=Finset.univ) (fun i _ => factor_pos D (u i) (hu i))
  rw [← mul_le_mul_iff_right₀ hd, count_identity s hs, count_identity t ht, sub_le_sub_iff_left,
    Real.log_le_log_iff (pos t ht) (pos s hs)]
  exact_mod_cast Iff.rfl

theorem neighbor_energy {n : ℕ} (w : Word n) :
    (∑ i, ((w i).val*(w (finRotate n i)).val + (w i).val*(w ((finRotate n).symm i)).val)) = 2*energy w := by
  have h := Equiv.sum_comp (finRotate n) (fun i => (w i).val*(w ((finRotate n).symm i)).val)
  simp only [Equiv.symm_apply_apply] at h
  rw [Finset.sum_add_distrib,← h]
  simp [energy,two_mul,Nat.mul_comm]

theorem energy_bound {n : ℕ} (w : Word n) : energy w ≤ n := by
  have h : ∀ i : Fin n, (w i).val * (w (finRotate n i)).val ≤ 1 := by
    intro i
    have b (j : Fin n) : (w j).val ≤ 1 := by have := (w j).isLt; omega
    exact (Nat.mul_le_mul (b _) (b _)).trans (by decide)
  simpa [energy] using Finset.sum_le_sum (s:=Finset.univ) (fun i _ => h i)

theorem mass_identity {n a b : ℕ} {T : ℝ} (hb : 0 < b) (hq : Real.exp (-2 / T) = (a:ℝ)/b) (w : Word n) :
    rawMass T w * (b:ℝ)^n = massTicks a b w := by
  have hbr : (b:ℝ) ≠ 0 := by exact_mod_cast hb.ne'
  have he : -(2 * (energy w : ℝ)) / T = (energy w : ℝ)*(-2/T) := by ring
  unfold rawMass massTicks
  rw [he,Real.exp_nat_mul,hq,div_pow]
  have heq : (b:ℝ)^n = (b:ℝ)^(energy w) * (b:ℝ)^(n-energy w) := by
    rw [← pow_add, Nat.add_sub_of_le (energy_bound w)]
  rw [heq]
  push_cast
  field_simp

theorem denom_pos {n a b : ℕ} (ha : 0 < a) (hb : 0 < b) : 0 < denominator n a b :=
  Finset.sum_pos (fun w _ => Nat.mul_pos (pow_pos ha _) (pow_pos hb _)) Finset.univ_nonempty

theorem marginal_ratio {n a b : ℕ} {T : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hq : Real.exp (-2 / T) = (a:ℝ)/b) (f : Equiv.Perm (Word n)) (i : Fin n) :
    marginal (gibbs n T) f i = (numerator a b f i : ℝ)/denominator n a b := by
  have hD : (0:ℝ) < denominator n a b := by exact_mod_cast denom_pos ha hb
  have hsum : partition n T * (b:ℝ)^n = denominator n a b := by
    simp only [partition,denominator,Finset.sum_mul,Nat.cast_sum]
    exact Finset.sum_congr rfl (fun w _ => mass_identity hb hq w)
  have hmass (w : Word n) : gibbs n T w = (massTicks a b w : ℝ)/denominator n a b := by
    apply (div_eq_div_iff (gibbs_pos n T).ne' hD.ne').mpr
    rw [← hsum,← mass_identity hb hq w]
    ring
  unfold marginal numerator
  simp only [hmass,Nat.cast_sum,Nat.cast_mul,Finset.sum_div]
  apply Finset.sum_congr rfl
  intro w _
  ring

theorem entropy_count_order {n a b : ℕ} {T : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hq : Real.exp (-2/T) = (a:ℝ)/b) (f g : Equiv.Perm (Word n)) :
    totalEntropy (gibbs n T) f ≤ totalEntropy (gibbs n T) g ↔
    countProduct (denominator n a b) (numerator a b g) ≤ countProduct (denominator n a b) (numerator a b f) := by
  have hD := denom_pos (n:=n) ha hb
  have hd : (0:ℝ) < denominator n a b := by exact_mod_cast hD
  have hi (k : Equiv.Perm (Word n)) (i : Fin n) : 0 < numerator a b k i ∧ numerator a b k i < denominator n a b := by
    have hv := marginal_interior (gibbs n T) (fun x => div_pos (Real.exp_pos _) (gibbs_pos n T))
      (gibbs_total n T) k i
    rw [marginal_ratio ha hb hq,div_pos_iff_of_pos_right hd,div_lt_one hd] at hv
    exact_mod_cast hv
  simp only [totalEntropy,marginal_ratio ha hb hq]
  exact compare_counts hD _ _ (hi f) (hi g)

theorem solve_integer {n a b : ℕ} {T : ℝ} (hT : 0 < T) (ha : 0 < a) (hb : 0 < b)
    (hq : Real.exp (-2/T) = (a:ℝ)/b) (f : Equiv.Perm (Word n)) :
    totalEntropy (gibbs n T) (integerCode n a b) ≤ totalEntropy (gibbs n T) f := by
  obtain ⟨p,hp⟩ := code_dominates hT f
  apply le_trans _ hp
  apply (entropy_count_order ha hb hq _ _).mpr
  let cost (q : Pattern n) := -(countProduct (denominator n a b) (numerator a b (assignment q)) : ℤ)
  have h := scan_le_mem cost ((fun _ _ => 0),fun _ => 0) p (patterns n) (mem_patterns p)
  dsimp only [cost] at h
  rw [neg_le_neg_iff] at h
  exact_mod_cast h

end EntropyCode

open EntropyCode

theorem OMA.solution : type_of% @OMA.S_mo_111568.main := by
  exact ⟨fun w => neighbor_energy w, solve_real.1, solve_real.2, fun _ _ _ _ ht ha hb hq f => solve_integer ht ha hb hq f⟩
