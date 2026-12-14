import OMAStatements.S_mo_209070

noncomputable section
open Set Filter
open scoped Topology BigOperators ZeroAtInfty Matrix
namespace OMA.S_mo_209070

def atom (i : ℕ) : Seq where
  toFun j := if i=j then 1 else 0
  continuous_toFun := continuous_of_discreteTopology
  zero_at_infty' := by
    rw [cocompact_eq_atTop]
    apply tendsto_const_nhds.congr'
    filter_upwards [eventually_ge_atTop (i+1)] with j hj
    simp [show i≠j by omega]

theorem seq_bound (x : Seq) (j : ℕ) : |x j| ≤ ‖x‖ := x.toBCF.norm_coe_le_norm j
theorem seq_norm_le (x : Seq) {c : ℝ} (hc : 0 ≤ c) (h : ∀ i, |x i| ≤ c) : ‖x‖ ≤ c :=
  (BoundedContinuousFunction.norm_le hc).mpr h

def block (n : ℕ) (a : ℕ → ℝ) : Seq := ∑ i ∈ Finset.range n, a i • atom i

theorem block_apply (n : ℕ) (a : ℕ → ℝ) (j : ℕ) :
    block n a j = if j < n then a j else 0 := by
  induction n with
  | zero => simp [block]
  | succ n ih =>
    rw [block,Finset.sum_range_succ]
    change block n a j + a n * (if n = j then 1 else 0) = _
    rw [ih]
    by_cases h : n = j
    · subst j; simp
    · by_cases hj : j < n <;> simp [h,hj,show (j < n+1) ↔ (j < n) by omega]

theorem block_tendsto (x : Seq) : Tendsto (fun n => block n x) atTop (𝓝 x) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  have ht : Tendsto (fun i => x i) atTop (𝓝 0) := by
    rw [← cocompact_eq_atTop (α:=ℕ)]
    exact zero_at_infty x
  obtain ⟨N,hN⟩ := (Metric.tendsto_atTop.mp ht) (ε/2) (by positivity)
  refine ⟨N,fun n hn => lt_of_le_of_lt ?_ (half_lt_self hε)⟩
  rw [dist_eq_norm]
  apply seq_norm_le _ (by positivity)
  intro j
  rw [ZeroAtInftyContinuousMap.sub_apply,block_apply]
  by_cases h : j<n
  · simp only [if_pos h,sub_self,abs_zero]; positivity
  · simpa [h,Real.dist_eq] using (hN j (by omega)).le

def mass (φ : Dual Seq) (n : ℕ) : ℝ := ∑ i ∈ Finset.range n, |φ (atom i)|

theorem mass_le (φ : Dual Seq) (n : ℕ) : mass φ n ≤ ‖φ‖ := by
  let a := fun i => if 0 ≤ φ (atom i) then (1:ℝ) else -1
  have h : ‖block n a‖ ≤ 1 := seq_norm_le _ zero_le_one fun j => by
    rw [block_apply]; split <;> simp [a,apply_ite abs]
  have e : φ (block n a) = mass φ n := by
    simp only [block,map_sum,map_smul,smul_eq_mul,mass]
    apply Finset.sum_congr rfl
    intro i _
    by_cases hi : 0 ≤ φ (atom i)
    · simp [a,hi,abs_of_nonneg hi]
    · simp [a,hi,abs_of_neg (lt_of_not_ge hi)]
  calc
    mass φ n = φ (block n a) := e.symm
    _ ≤ ‖φ (block n a)‖ := le_abs_self _
    _ ≤ ‖φ‖ * ‖block n a‖ := φ.le_opNorm _
    _ ≤ ‖φ‖ := by simpa using mul_le_mul_of_nonneg_left h (norm_nonneg φ)

theorem mass_tendsto (φ : Dual Seq) : Tendsto (mass φ) atTop (𝓝 ‖φ‖) := by
  have hu : BddAbove (range (mass φ)) := ⟨‖φ‖,by rintro _ ⟨n,rfl⟩; exact mass_le φ n⟩
  have hm : Monotone (mass φ) := monotone_nat_of_le_succ fun n => by
    simp [mass,Finset.sum_range_succ]
  let c := ⨆ n, mass φ n
  have hc (n : ℕ) : mass φ n ≤ c := le_ciSup hu n
  have hcn : 0 ≤ c := by simpa [mass] using hc 0
  have he : ‖φ‖ = c := by
    refine le_antisymm (φ.opNorm_le_bound hcn fun x => ?_) (ciSup_le (mass_le φ))
    apply le_of_tendsto ((φ.continuous.tendsto x).comp (block_tendsto x) |>.norm)
    apply Eventually.of_forall
    intro n
    change |φ (block n x)| ≤ _
    simp only [block,map_sum,map_smul,smul_eq_mul]
    calc
      _ ≤ ∑ i ∈ Finset.range n, |x i * φ (atom i)| := Finset.abs_sum_le_sum_abs ..
      _ ≤ ∑ i ∈ Finset.range n, |φ (atom i)| * ‖x‖ := by
        apply Finset.sum_le_sum; intro i _
        rw [abs_mul,mul_comm]
        exact mul_le_mul_of_nonneg_left (seq_bound x i) (abs_nonneg _)
      _ = mass φ n * ‖x‖ := by rw [mass,Finset.sum_mul]
      _ ≤ c * ‖x‖ := mul_le_mul_of_nonneg_right (hc n) (norm_nonneg _)
  rw [he]
  exact tendsto_atTop_ciSup hm hu

theorem scalar_inequality (a b c : ℝ) :
    |a+b| + |b+c| + |c+a| ≤ |a|+|b|+|c|+|a+b+c| := by
  simp only [abs_eq_max_neg, max_def]
  split_ifs <;> linarith

theorem dual_hlawka : Hlawka (Dual Seq) := by
  intro a b c
  apply le_of_tendsto_of_tendsto' (((mass_tendsto (a+b)).add (mass_tendsto (b+c))).add (mass_tendsto (c+a)))
    ((((mass_tendsto a).add (mass_tendsto b)).add (mass_tendsto c)).add (mass_tendsto (a+b+c)))
  intro n
  simp only [mass,← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun i _ => scalar_inequality (a (atom i)) (b (atom i)) (c (atom i))

section
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (S : Submodule ℝ E) [IsClosed (S : Set E)]

theorem quotient_dual_norm (φ : Dual (E ⧸ S)) : ‖φ.comp S.mkQL‖ = ‖φ‖ := by
  refine le_antisymm ((φ.comp S.mkQL).opNorm_le_bound (norm_nonneg _) fun x => ?_)
    (φ.opNorm_le_bound (norm_nonneg _) fun y => ?_)
  · exact (φ.le_opNorm _).trans (mul_le_mul_of_nonneg_left (Submodule.Quotient.norm_mk_le S x) (norm_nonneg _))
  · let D := ‖φ.comp S.mkQL‖
    have hd : 0 ≤ D := norm_nonneg _
    apply le_of_forall_pos_le_add
    intro ε hε
    have hd' : 0 < D+1 := by linarith
    obtain ⟨x,hx,hb⟩ := Submodule.Quotient.norm_mk_lt y (div_pos hε hd')
    have h : ‖φ y‖ ≤ D*‖x‖ := hx ▸ (φ.comp S.mkQL).le_opNorm x
    have z := (lt_div_iff₀ hd').mp (show ‖x‖-‖y‖ < ε/(D+1) by linarith)
    by_cases hs : ‖x‖ ≤ ‖y‖
    · linarith [mul_le_mul_of_nonneg_left hs hd]
    · change ‖φ y‖ ≤ D * ‖y‖ + ε
      nlinarith
end

theorem quotient_hlawka {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (h : Hlawka (Dual E)) (S : Submodule ℝ E) [IsClosed (S : Set E)] : Hlawka (Dual (E ⧸ S)) := by
  intro a b c
  have e (x y : Dual (E ⧸ S)) : (x+y).comp S.mkQL = x.comp S.mkQL + y.comp S.mkQL := rfl
  simpa only [← e,quotient_dual_norm] using h (a.comp S.mkQL) (b.comp S.mkQL) (c.comp S.mkQL)

def pairing {d : ℕ} (v : Fin d → ℝ) : Dual (Oct d) :=
  ∑ i, v i • PiLp.proj 1 (fun _ : Fin d => ℝ) i

theorem pairing_apply {d : ℕ} (v : Fin d → ℝ) (x : Oct d) :
    pairing v x = ∑ i, v i * x i := by simp [pairing,ContinuousLinearMap.sum_apply]

theorem pairing_norm {d : ℕ} (v : Fin d → ℝ) : ‖pairing v‖ = ‖v‖ := by
  refine le_antisymm ((pairing v).opNorm_le_bound (norm_nonneg v) fun x => ?_)
    ((pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr fun i => ?_)
  · rw [pairing_apply,Real.norm_eq_abs,PiLp.norm_eq_of_L1,Finset.mul_sum]
    exact (Finset.abs_sum_le_sum_abs ..).trans (Finset.sum_le_sum fun i _ => by
      rw [abs_mul]; exact mul_le_mul_of_nonneg_right (norm_le_pi_norm v i) (abs_nonneg _))
  · have he := (pairing v).le_opNorm (PiLp.single 1 i (1:ℝ))
    simpa [pairing_apply,PiLp.single_apply,PiLp.norm_single,mul_ite] using he

theorem pairing_add {d : ℕ} (u v : Fin d → ℝ) : pairing (u+v) = pairing u + pairing v := by
  ext x
  simp only [ContinuousLinearMap.add_apply,pairing_apply,Pi.add_apply,add_mul,Finset.sum_add_distrib]

def pad {n : ℕ} (x : Fin n → ℝ) : Seq := block n (fun j => if h : j<n then x ⟨j,h⟩ else 0)
theorem pad_apply {n : ℕ} (x : Fin n → ℝ) (j : ℕ) :
    pad x j = if h : j<n then x ⟨j,h⟩ else 0 := by
  rw [pad,block_apply]; split_ifs <;> rfl

def padIso (n : ℕ) : (Fin n → ℝ) →ₗᵢ[ℝ] Seq where
  toFun := pad
  map_add' x y := by ext i; rw [ZeroAtInftyContinuousMap.add_apply,pad_apply,pad_apply,pad_apply]; split_ifs <;> simp
  map_smul' r x := by ext i; rw [ZeroAtInftyContinuousMap.smul_apply,pad_apply,pad_apply]; split_ifs <;> simp
  norm_map' x := by
    change ‖pad x‖ = ‖x‖
    refine le_antisymm (seq_norm_le _ (norm_nonneg _) fun j => ?_)
      ((pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr fun i => ?_)
    · rw [pad_apply]; split_ifs with h
      · exact norm_le_pi_norm x ⟨j,h⟩
      · simp
    · simpa [pad_apply,i.isLt] using seq_bound (pad x) i.val

theorem finite_norming {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {I : Type*} [Fintype I] (f : I → Dual E) (hn : ∀ x, ‖fun i => f i x‖ = ‖x‖) :
    Nonempty (E →ₗᵢ[ℝ] Seq) := by
  classical
  let e := (Fintype.equivFin I).symm
  let P : E →ₗᵢ[ℝ] (Fin (Fintype.card I) → ℝ) :=
    { toFun := fun x i => f (e i) x
      map_add' := fun x y => by ext; simp
      map_smul' := fun r x => by ext; simp
      norm_map' := fun x => by
        rw [← hn x]
        apply le_antisymm
        · exact (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr fun i => norm_le_pi_norm (fun j => f j x) (e i)
        · apply (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr
          intro j
          simpa using norm_le_pi_norm (fun i => f (e i) x) (e.symm j) }
  exact ⟨(padIso _).comp P⟩

def signs {d : ℕ} (s : Fin d → Bool) : Fin d → ℝ := fun i => if s i then 1 else -1

theorem oct_embeds (d : ℕ) : Nonempty (Oct d →ₗᵢ[ℝ] Seq) := by
  apply finite_norming (fun s : Fin d → Bool => pairing (signs s))
  intro x
  refine le_antisymm ((pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr fun s => ?_) ?_
  · have hn : ‖signs s‖ ≤ 1 := (pi_norm_le_iff_of_nonneg zero_le_one).mpr fun i => by
      simp [signs,apply_ite norm]
    exact ((pairing (signs s)).le_opNorm x).trans (by
      rw [pairing_norm]; simpa using mul_le_mul_of_nonneg_right hn (norm_nonneg x))
  · classical
    let s := fun i => decide (0 ≤ x i)
    have he : pairing (signs s) x = ‖x‖ := by
      rw [pairing_apply,PiLp.norm_eq_of_L1]
      apply Finset.sum_congr rfl
      intro i _
      by_cases hi : 0 ≤ x i
      · simp [s,signs,hi,Real.norm_eq_abs,abs_of_nonneg hi]
      · simp [s,signs,hi,Real.norm_eq_abs,abs_of_neg (lt_of_not_ge hi)]
    simpa only [he,norm_norm] using norm_le_pi_norm (fun b => pairing (signs b) x) s

theorem gap_of_hlawka {V : Type*} [NormedAddCommGroup V] (h : Hlawka V)
    (T : (Fin 3 → ℝ) → V) (ha : ∀ x y, T (x+y) = T x + T y)
    (A B : ℝ) (hA : 0 ≤ A) (hB : 0 ≤ B)
    (hu : ∀ v, ‖T v‖ ≤ A * ‖v‖) (hl : ∀ v, ‖v‖ ≤ B * ‖T v‖) :
    (3 : ℝ)/2 ≤ A*B := by
  let x : Fin 3 → ℝ := ![1,1,-1]
  let y : Fin 3 → ℝ := ![1,-1,1]
  let z : Fin 3 → ℝ := ![-1,1,1]
  have one (v : Fin 3 → ℝ) (hm : ∀ i, ‖v i‖ ≤ 1) : ‖T v‖ ≤ A := by
    have hv : ‖v‖ ≤ 1 := (pi_norm_le_iff_of_nonneg zero_le_one).mpr hm
    exact (hu v).trans (by simpa using mul_le_mul_of_nonneg_left hv hA)
  have pair (u v : Fin 3 → ℝ) (i : Fin 3) (hm : u i + v i = 2) :
      2 ≤ B * ‖T u + T v‖ := by
    have hi := norm_le_pi_norm (u+v) i
    change ‖u i+v i‖ ≤ _ at hi
    simpa only [hm,Real.norm_eq_abs,abs_of_nonneg (by norm_num : (0:ℝ) ≤ 2),ha] using hi.trans (hl _)
  have hx : ‖T x‖ ≤ A := one _ (by intro i; fin_cases i <;> norm_num [x])
  have hy : ‖T y‖ ≤ A := one _ (by intro i; fin_cases i <;> norm_num [y])
  have hz : ‖T z‖ ≤ A := one _ (by intro i; fin_cases i <;> norm_num [z])
  have hs := one (x+y+z) (by intro i; fin_cases i <;> norm_num [x,y,z])
  rw [ha,ha] at hs
  have e := h (T x) (T y) (T z)
  have ub : ‖T x+T y‖+‖T y+T z‖+‖T z+T x‖ ≤ 4*A := by linarith
  nlinarith [mul_le_mul_of_nonneg_left ub hB,
    pair x y 0 (by change (1:ℝ)+1=2; norm_num),pair y z 2 (by change (1:ℝ)+1=2; norm_num),pair z x 1 (by change (1:ℝ)+1=2; norm_num)]

theorem gap_for_dual {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] (hq : Hlawka (Dual F)) (e : F ≃L[ℝ] Oct 3) :
    (3:ℝ)/2 ≤ ‖e.toContinuousLinearMap‖ * ‖e.symm.toContinuousLinearMap‖ := by
  let T := fun v : Fin 3 → ℝ => (pairing v).comp e.toContinuousLinearMap
  refine gap_of_hlawka hq T ?_ _ _ (norm_nonneg _) (norm_nonneg _) ?_ ?_
  · intro x y
    dsimp only [T]
    rw [pairing_add]
    rfl
  · intro v
    simpa only [T,pairing_norm,mul_comm] using
      (pairing v).opNorm_comp_le e.toContinuousLinearMap
  · intro v
    have he : (T v).comp e.symm.toContinuousLinearMap = pairing v := by ext x; simp [T]
    have hl := (T v).opNorm_comp_le e.symm.toContinuousLinearMap
    rw [he,pairing_norm,mul_comm] at hl
    exact hl

def tet (j : Fin 4) : Fin 3 → ℝ :=
  ![![1,1,1],![1,-1,-1],![-1,1,-1],![-1,-1,1]] j

def encode : Oct 3 →L[ℝ] Seq :=
  (padIso 4).toContinuousLinearMap.comp (ContinuousLinearMap.pi (fun j => pairing (tet j)))

theorem encode_contract (y : Oct 3) : ‖encode y‖ ≤ ‖y‖ := by
  change ‖padIso 4 (fun j => pairing (tet j) y)‖ ≤ _
  rw [LinearIsometry.norm_map]
  apply (pi_norm_le_iff_of_nonneg (norm_nonneg _)).2
  intro j
  have hn : ‖tet j‖ ≤ 1 := (pi_norm_le_iff_of_nonneg zero_le_one).2 (by
    intro i; fin_cases j <;> fin_cases i <;> norm_num [tet])
  calc
    ‖pairing (tet j) y‖ ≤ ‖pairing (tet j)‖ * ‖y‖ := (pairing _).le_opNorm y
    _ ≤ ‖y‖ := by rw [pairing_norm]; simpa using mul_le_mul_of_nonneg_right hn (norm_nonneg y)

def decodeL : Seq →ₗ[ℝ] Oct 3 where
  toFun x := WithLp.toLp 1 ![(x 0+x 1-x 2-x 3)/4,
    (x 0-x 1+x 2-x 3)/4,(x 0-x 1-x 2+x 3)/4]
  map_add' x y := by
    ext i; fin_cases i <;> simp [PiLp.add_apply,ZeroAtInftyContinuousMap.add_apply] <;> ring
  map_smul' r x := by
    ext i; fin_cases i <;> simp [PiLp.smul_apply,ZeroAtInftyContinuousMap.smul_apply] <;> ring

theorem decode_bound (x : Seq) : ‖decodeL x‖ ≤ (3/2 : ℝ) * ‖x‖ := by
  have bounds (i : ℕ) := abs_le.mp (seq_bound x i)
  have b0 := bounds 0; have b1 := bounds 1; have b2 := bounds 2; have b3 := bounds 3
  rw [PiLp.norm_eq_of_L1]
  change (∑ i : Fin 3, ‖(![(x 0+x 1-x 2-x 3)/4,(x 0-x 1+x 2-x 3)/4,(x 0-x 1-x 2+x 3)/4] : Fin 3 → ℝ) i‖) ≤ _
  simp only [Fin.sum_univ_succ,Matrix.cons_val_zero,Matrix.cons_val_succ,Finset.univ_eq_empty,Finset.sum_empty,add_zero,Real.norm_eq_abs]
  simp only [abs_eq_max_neg,max_def]
  split_ifs <;> linarith

def decode : Seq →L[ℝ] Oct 3 := decodeL.mkContinuous (3/2) decode_bound

theorem encode_apply (y : Oct 3) (j : Fin 4) : encode y (j : ℕ) = ∑ i, tet j i * y i := by
  change pad (fun k => pairing (tet k) y) (j : ℕ) = _
  simp [pad_apply,j.isLt,pairing_apply]

theorem retraction (y : Oct 3) : decode (encode y) = y := by
  have b (j : Fin 4) := encode_apply y j
  have h0 := b 0; have h1 := b 1; have h2 := b 2; have h3 := b 3
  norm_num [tet,Fin.sum_univ_succ] at h0 h1 h2 h3
  ext i
  change (![((encode y) 0+(encode y) 1-(encode y) 2-(encode y) 3)/4,
    ((encode y) 0-(encode y) 1+(encode y) 2-(encode y) 3)/4,
    ((encode y) 0-(encode y) 1-(encode y) 2+(encode y) 3)/4] : Fin 3 → ℝ) i = y i
  fin_cases i <;> simp [h0,h1,h2,h3] <;> ring

theorem lower_dist {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (hq : Hlawka (Dual F)) (e : F ≃ₗ[ℝ] Oct 3) (A B : ℝ) (hA : 0 ≤ A) (hB : 0 ≤ B)
    (hf : ∀ x, ‖e x‖ ≤ A * ‖x‖) (hi : ∀ y, ‖e.symm y‖ ≤ B * ‖y‖) : 3/2 ≤ A*B := by
  let T := e.toContinuousLinearEquivOfBounds A B hf hi
  have hT : ‖T.toContinuousLinearMap‖ ≤ A := T.toContinuousLinearMap.opNorm_le_bound hA hf
  have hI : ‖T.symm.toContinuousLinearMap‖ ≤ B := T.symm.toContinuousLinearMap.opNorm_le_bound hB hi
  exact (gap_for_dual hq T).trans (mul_le_mul hT hI (norm_nonneg _) hA)

theorem all_lower {r : ℝ} (hr : r ∈ quotientDistortions) : (3:ℝ)/2 ≤ r := by
  obtain ⟨S,hS,e,A,B,hA,hB,hf,hi,rfl⟩ := hr
  letI : IsClosed (S : Set Seq) := hS
  exact lower_dist (quotient_hlawka dual_hlawka S) e A B hA hB hf hi

theorem attainable : (3:ℝ)/2 ∈ quotientDistortions := by
  let S := decode.ker
  have hsur : Function.Surjective decode.toLinearMap := fun y => ⟨encode y,retraction y⟩
  let e := decode.toLinearMap.quotKerEquivOfSurjective hsur
  have he (x : Seq) : e (Submodule.Quotient.mk x) = decode x :=
    LinearMap.quotKerEquivOfSurjective_apply_mk .. 
  refine ⟨S,decode.isClosed_ker,e,3/2,1,by norm_num,by norm_num,?_,?_,by ring⟩
  · intro q
    apply le_of_forall_pos_le_add
    intro ε hε
    obtain ⟨x,hx,hb⟩ := Submodule.Quotient.norm_mk_lt q (half_pos hε)
    have h := decode_bound x
    change ‖decode x‖ ≤ 3/2 * ‖x‖ at h
    rw [← he,hx] at h
    linarith
  · intro y
    have inv : e.symm y = Submodule.Quotient.mk (encode y) := by
      apply e.injective
      rw [e.apply_symm_apply,he,retraction]
    rw [inv,one_mul]
    exact (Submodule.Quotient.norm_mk_le S _).trans (encode_contract y)

theorem full :
    (∀ (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
       (n : ℕ) (f : Fin n → Dual E), (∀ x, ‖fun i => f i x‖ = ‖x‖) →
       ∃ e : E →ₗᵢ[ℝ] Seq, IsClosed (Set.range e)) ∧
    (∀ d : ℕ, ∃ e : Oct d →ₗᵢ[ℝ] Seq, IsClosed (Set.range e)) ∧
    (∀ (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E], Hlawka (Dual E) →
      ∀ (S : Submodule ℝ E) [IsClosed (S : Set E)], Hlawka (Dual (E ⧸ S))) ∧
    Hlawka (Dual Seq) ∧ ¬ Hlawka (Dual (Oct 3)) ∧ IsLeast quotientDistortions (3/2) := by
  refine ⟨?_,?_,fun E _ _ h S _ => quotient_hlawka h S,dual_hlawka,?_,⟨attainable,fun _ => all_lower⟩⟩
  · intro E _ _ _ n f h
    obtain ⟨e⟩ := finite_norming f h
    exact ⟨e,e.isometry.isClosedEmbedding.isClosed_range⟩
  · intro d
    obtain ⟨e⟩ := oct_embeds d
    exact ⟨e,e.isometry.isClosedEmbedding.isClosed_range⟩
  · intro h
    have bad := lower_dist h (LinearEquiv.refl ℝ _) 1 1 zero_le_one zero_le_one
      (fun x => by simp) (fun y => by simp)
    norm_num at bad

end OMA.S_mo_209070

theorem OMA.solution : type_of% @OMA.S_mo_209070.main := by
  exact OMA.S_mo_209070.full
