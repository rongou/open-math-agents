import OMAStatements.S_mo_87113

/-!
Gottfried Helms's alternating log-factorial power sums, MO 87113.
Represent the normalized sequence by moments of a finite positive measure
on the unit interval. Independent products give all powers. Summing the
associated rational functions gives the Abel limit, and expanding them
around the midpoint gives the explicit series and its geometric error bound.
-/
section
open scoped BigOperators unitInterval
open Set MeasureTheory Filter Finset

namespace LogFactorial
open OMA.S_mo_87113

lemma weighted_power (n : ℕ) (y : ℝ) :
    ((n:ℝ)+1)*((n:ℝ)+2)*(∫ u in (0:ℝ)..1, u*(1+u*(y-1))^n) =
      ∑ i ∈ range (n+1), ((i:ℝ)+1)*y^i := by
  induction n with
  | zero => norm_num [integral_id]
  | succ n ih =>
    let z := fun u:ℝ => 1+u*(y-1)
    have dz (u:ℝ) : HasDerivAt z (y-1) u := by
      simpa [z] using ((hasDerivAt_id u).mul_const (y-1)).const_add 1
    have hcont (j : ℕ) : Continuous (fun u:ℝ => u*(z u)^j) := by unfold z; fun_prop
    let f := fun u:ℝ => ((n:ℝ)+3)*(u*(z u)^(n+1))-((n:ℝ)+1)*(u*(z u)^n)
    have dF (u:ℝ) : HasDerivAt (fun v:ℝ => v^2*(z v)^(n+1)) (f u) u := by
      apply (((hasDerivAt_pow 2 u).mul ((dz u).pow (n+1)))).congr_deriv
      dsimp [f,z]
      push_cast
      simp only [pow_one]
      rw [pow_succ (1+u*(y-1)) n]
      ring
    have eqn := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (a:=0) (b:=1) (fun u _ => dF u) (by dsimp [f,z]; apply Continuous.intervalIntegrable; fun_prop)
    unfold f at eqn
    rw [intervalIntegral.integral_sub ((hcont _).const_mul _ |>.intervalIntegrable ..)
      ((hcont _).const_mul _ |>.intervalIntegrable ..),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul] at eqn
    simp [z] at eqn
    rw [sum_range_succ]
    push_cast
    linear_combination ((n:ℝ)+2)*eqn + ih

lemma unit_integral (f : ℝ → ℝ) :
    (∫ u:I, f u) = ∫ u in (0:ℝ)..1, f u := by
  rw [intervalIntegral.integral_of_le zero_le_one, ← integral_Icc_eq_integral_Ioc]
  exact unitInterval.measurePreserving_coe.integral_comp
    unitInterval.measurableEmbedding_coe _

lemma raw_moment (i : ℕ) :
    (∫ v:I, ∫ x:I, ((x:ℝ) ^ (v:ℝ))^(i+1)) =
      Real.log ((i:ℝ)+2)/((i:ℝ)+1) := by
  have inner (v:I) :
      (∫ x:I, ((x:ℝ) ^ (v:ℝ))^(i+1)) = (1+((i:ℝ)+1)*(v:ℝ))⁻¹ := by
    have rep (x:I) : ((x:ℝ)^(v:ℝ))^(i+1) = (x:ℝ)^((v:ℝ)*((i:ℝ)+1)) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul x.property.1]
      norm_cast
    simp_rw [rep]
    have hn : 0 ≤ (v:ℝ)*((i:ℝ)+1) := mul_nonneg v.property.1 (by positivity)
    rw [unit_integral (fun x : ℝ => x^((v:ℝ)*((i:ℝ)+1))), integral_rpow (Or.inl (by linarith))]
    rw [Real.one_rpow, Real.zero_rpow (by linarith : (v:ℝ)*((i:ℝ)+1)+1 ≠ 0)]
    ring
  simp_rw [inner]
  rw [unit_integral (fun v : ℝ => (1+((i:ℝ)+1)*v)⁻¹)]
  have h : (i:ℝ)+1 ≠ 0 := by positivity
  have eqn := intervalIntegral.integral_comp_add_mul (a:=0) (b:=1) (fun t:ℝ => t⁻¹) h 1
  simp only [mul_zero, add_zero, mul_one, smul_eq_mul] at eqn
  rw [eqn, integral_inv_of_pos (by norm_num) (by positivity)]
  simp only [div_one]; ring_nf

lemma sum_log_factorial (n : ℕ) :
    (∑ i ∈ range (n+1), Real.log ((i:ℝ)+2)) = Real.log ((n+2).factorial:ℝ) := by
  induction n with
  | zero => norm_num [Nat.factorial]
  | succ n ih =>
    rw [sum_range_succ, ih, Nat.factorial_succ (n+2)]
    push_cast
    rw [Real.log_mul (by positivity) (by positivity)]
    rw [add_comm (Real.log _)]
    congr 2 <;> ring

end LogFactorial
end

section
open MeasureTheory Filter Finset
namespace LogFactorial
open OMA.S_mo_87113

noncomputable def kernel : ℕ → ℕ → ℝ → ℝ
  | 0, j, t => 1/(1-t)^(j+1)
  | p+1, j, t => combine j (kernel p (j+2) t) (kernel p (j+1) t) (kernel p j t)

lemma choose_step (n j : ℕ) :
    ((n:ℝ)+j+1)*((n+j).choose j:ℝ) = ((j:ℝ)+1)*((n+(j+1)).choose (j+1):ℝ) := by
  simpa [Nat.cast_add, add_assoc, mul_comm] using
    congrArg (fun x:ℕ => (x:ℝ)) (Nat.add_one_mul_choose_eq (n+j) j)

lemma combine_choose (n j : ℕ) :
    combine j ((n+(j+2)).choose (j+2)) ((n+(j+1)).choose (j+1)) ((n+j).choose j) =
    (((n:ℝ)+1)*((n:ℝ)+2))*((n+j).choose j) := by
  have h₁ := choose_step n j
  have h₂ := choose_step n (j+1)
  push_cast at h₂
  unfold combine
  linear_combination (-(n:ℝ)+(j:ℝ)-2)*h₁ - ((j:ℝ)+1)*h₂

lemma kernel_series (p j : ℕ) {t:ℝ} (ht : ‖t‖ < 1) :
    HasSum (fun n:ℕ => (((n:ℝ)+1)*((n:ℝ)+2))^p * ((n+j).choose j) * t^n) (kernel p j t) := by
  induction p generalizing j with
  | zero => simpa [kernel] using hasSum_choose_mul_geometric_of_norm_lt_one j ht
  | succ p ih =>
    unfold kernel combine
    apply (((ih (j+2)).mul_left (((j:ℝ)+1)*((j:ℝ)+2))).sub
      ((ih (j+1)).mul_left (2*j*((j:ℝ)+1))) |>.add ((ih j).mul_left (j*((j:ℝ)-1)))).congr_fun
    intro n
    have e := combine_choose n j
    unfold combine at e
    rw [pow_succ]
    linear_combination (((n:ℝ)+1)*((n:ℝ)+2))^p*t^n*e.symm

lemma kernel_continuous (p j : ℕ) {t:ℝ} (ht : t ≠ 1) : ContinuousAt (kernel p j) t := by
  induction p generalizing j with
  | zero =>
    exact continuousAt_const.div (continuousAt_const.sub continuousAt_id |>.pow _)
      (pow_ne_zero _ (sub_ne_zero.mpr (Ne.symm ht)))
  | succ p ih =>
    exact (((ih (j+2)).const_mul _).sub ((ih (j+1)).const_mul _)).add ((ih j).const_mul _)

end LogFactorial
end

section
open scoped BigOperators unitInterval
open MeasureTheory Filter Set Finset

namespace LogFactorial
open OMA.S_mo_87113
abbrev Cube := I × I × I
noncomputable def y (s:Cube) : ℝ := (s.2.1:ℝ)^(s.1:ℝ)
noncomputable def weight (s:Cube) : ℝ := (s.2.2:ℝ)*y s
noncomputable def node (s:Cube) : ℝ := 1+(s.2.2:ℝ)*(y s-1)

lemma y_range (s:Cube) : y s ∈ Set.Icc 0 1 :=
  ⟨Real.rpow_nonneg s.2.1.property.1 _, Real.rpow_le_one s.2.1.property.1 s.2.1.property.2 s.1.property.1⟩
lemma weight_range (s:Cube) : weight s ∈ Set.Icc 0 1 :=
  ⟨mul_nonneg s.2.2.property.1 (y_range s).1, mul_le_one₀ s.2.2.property.2 (y_range s).1 (y_range s).2⟩
lemma node_range (s:Cube) : node s ∈ Set.Icc 0 1 := by
  obtain ⟨hu,hu'⟩ := s.2.2.property
  obtain ⟨hy,hy'⟩ := y_range s
  constructor <;> unfold node
  · nlinarith [mul_nonneg hu hy]
  · nlinarith [mul_nonpos_of_nonneg_of_nonpos hu (sub_nonpos.mpr hy')]
lemma meas_y : Measurable y := by unfold y; fun_prop
lemma meas_weight : Measurable weight := by unfold weight y; fun_prop
lemma meas_node : Measurable node := by unfold node y; fun_prop

lemma int_unit_bound {α : Type*} [MeasurableSpace α] {μ : Measure α} [IsFiniteMeasure μ]
    {f:α → ℝ} (hm : Measurable f) (hb : ∀ s, f s ∈ Set.Icc 0 1) : Integrable f μ := by
  apply Integrable.mono' (integrable_const (1:ℝ)) hm.aestronglyMeasurable
  exact ae_of_all _ fun s => by simpa [Real.norm_eq_abs, abs_of_nonneg (hb s).1] using (hb s).2

lemma cube_moment (n:ℕ) :
    (((n:ℝ)+1)*((n:ℝ)+2)) * (∫ s:Cube, weight s * node s^n) =
      Real.log ((n+2).factorial:ℝ) := by
  let C := ((n:ℝ)+1)*((n:ℝ)+2)
  let F (s:Cube) := weight s * node s^n
  have hF (s:Cube) : F s ∈ Set.Icc 0 1 := by
    exact ⟨mul_nonneg (weight_range s).1 (pow_nonneg (node_range s).1 _),
      mul_le_one₀ (weight_range s).2 (pow_nonneg (node_range s).1 _)
        (pow_le_one₀ (node_range s).1 (node_range s).2)⟩
  have hi : Integrable F := int_unit_bound (by unfold F weight node y; fun_prop) hF
  change C * (∫ s:Cube, F s) = _
  rw [show (∫ s:Cube, F s) = _ from integral_prod F hi]
  have hinner (v x:I) :
      C * (∫ u:I, F (v,x,u)) = ∑ i ∈ range (n+1), ((i:ℝ)+1)*((x:ℝ)^(v:ℝ))^(i+1) := by
    let b := (x:ℝ)^(v:ℝ)
    change C * (∫ u:I, ((u:ℝ)*b)*(1+(u:ℝ)*(b-1))^n) = _
    simp_rw [show ∀ u:I, ((u:ℝ)*b)*(1+(u:ℝ)*(b-1))^n =
      b*((u:ℝ)*(1+(u:ℝ)*(b-1))^n) by intro;ring]
    rw [integral_const_mul,unit_integral (fun u:ℝ => u*(1+u*(b-1))^n),
      mul_left_comm C b, weighted_power, mul_sum]
    apply sum_congr rfl
    intro i _
    dsimp [b]
    rw [pow_succ];ring
  have intS (i:ℕ) (v:I) : Integrable (fun x:I => ((x:ℝ)^(v:ℝ))^(i+1)) := by
    apply int_unit_bound (by fun_prop); intro x
    exact ⟨pow_nonneg (y_range (v,x,0)).1 _,
      pow_le_one₀ (y_range (v,x,0)).1 (y_range (v,x,0)).2⟩
  have intT (i:ℕ) : Integrable (fun v:I => ∫ x:I, ((x:ℝ)^(v:ℝ))^(i+1)) := by
    apply Integrable.integral_prod_left (f:=fun s:I×I => ((s.2:ℝ)^(s.1:ℝ))^(i+1))
    apply int_unit_bound (by fun_prop);intro x
    exact ⟨pow_nonneg (y_range (x.1,x.2,0)).1 _,
      pow_le_one₀ (y_range (x.1,x.2,0)).1 (y_range (x.1,x.2,0)).2⟩
  have inner_pair (v:I) : Integrable (fun s:I×I => F (v,s)) :=
    int_unit_bound (by unfold F weight node y;fun_prop) (fun s => hF (v,s))
  have point (v:I) : C * (∫ s:I×I, F (v,s)) =
      ∑ i ∈ range (n+1), ((i:ℝ)+1) * ∫ x:I, ((x:ℝ)^(v:ℝ))^(i+1) := by
    rw [show (∫ s:I×I, F (v,s)) = _ from integral_prod _ (inner_pair v), ← integral_const_mul]
    simp_rw [hinner]
    rw [integral_finsetSum _ (fun i _ => (intS i v).const_mul _)]
    simp_rw [integral_const_mul]
  rw [← integral_const_mul]
  simp_rw [point]
  rw [integral_finsetSum _ (fun i _ => (intT i).const_mul _)]
  simp_rw [integral_const_mul, raw_moment]
  convert sum_log_factorial n using 1
  apply sum_congr rfl
  intro i _
  field_simp

noncomputable def productWeight {p:ℕ} (s:Fin p → Cube) : ℝ := ∏ i, weight (s i)
noncomputable def productNode {p:ℕ} (s:Fin p → Cube) : ℝ := ∏ i, node (s i)
lemma productWeight_range {p:ℕ} (s:Fin p → Cube) : productWeight s ∈ Set.Icc 0 1 := by
  exact ⟨prod_nonneg (fun i _ => (weight_range (s i)).1), prod_le_one (fun i _ => (weight_range (s i)).1) (fun i _ => (weight_range (s i)).2)⟩
lemma productNode_range {p:ℕ} (s:Fin p → Cube) : productNode s ∈ Set.Icc 0 1 := by
  exact ⟨prod_nonneg (fun i _ => (node_range (s i)).1), prod_le_one (fun i _ => (node_range (s i)).1) (fun i _ => (node_range (s i)).2)⟩
lemma meas_productWeight (p:ℕ) : Measurable (@productWeight p) := by unfold productWeight weight y;fun_prop
lemma meas_productNode (p:ℕ) : Measurable (@productNode p) := by unfold productNode node y;fun_prop

lemma power_moment (p n:ℕ) :
    (((n:ℝ)+1)*((n:ℝ)+2))^p * (∫ s:Fin p → Cube, productWeight s * productNode s^n) =
      Real.log ((n+2).factorial:ℝ)^p := by
  simp_rw [productWeight, productNode, ← Finset.prod_pow, ← prod_mul_distrib]
  rw [integral_fintype_prod_volume_eq_pow (fun s : Cube => weight s * node s^n), Fintype.card_fin, ← mul_pow, cube_moment]

end LogFactorial
end

section
open scoped BigOperators Topology
open MeasureTheory Filter Set Finset
namespace LogFactorial
open OMA.S_mo_87113

lemma integrate_moments {α : Type*} [MeasureSpace α] [IsFiniteMeasure (volume : Measure α)]
    {W Z V : α → ℝ} (hW : Measurable W) (hZ : Measurable Z)
    (bW : ∀ s, W s ∈ Set.Icc 0 1) (bZ : ∀ s, Z s ∈ Set.Icc 0 1)
    {c : ℕ → ℝ} (hc : Summable (fun n => |c n|))
    (hv : ∀ s, HasSum (fun n => c n * Z s^n) (V s)) :
    HasSum (fun n => c n * (∫ s, W s * Z s^n)) (∫ s, W s * V s) := by
  let F (n:ℕ) (s:α) := c n * (W s * Z s^n)
  have law := hasSum_integral_of_dominated_convergence (F:=F) (f:=fun s => W s * V s)
    (μ:=volume) (fun n _ => |c n|) (fun n => (by unfold F;fun_prop : Measurable (F n)).aestronglyMeasurable)
    (fun n => ae_of_all _ (fun s => by
      have a : 0 ≤ W s * Z s^n := mul_nonneg (bW s).1 (pow_nonneg (bZ s).1 _)
      have b : W s * Z s^n ≤ 1 := mul_le_one₀ (bW s).2 (pow_nonneg (bZ s).1 _)
        (pow_le_one₀ (bZ s).1 (bZ s).2)
      simpa only [F,Real.norm_eq_abs,abs_mul, abs_of_nonneg (bW s).1, abs_pow, abs_of_nonneg (bZ s).1,
        mul_one] using mul_le_mul_of_nonneg_left b (abs_nonneg (c n))))
    (ae_of_all _ (fun _ => hc)) (integrable_const _) (ae_of_all _ (fun s =>
      ((hv s).mul_left (W s)).congr_fun (fun n => by dsimp [F];ring)))
  simpa only [F, integral_const_mul] using law



lemma interior (p : ℕ) {t:ℝ} (ht:‖t‖<1) :
    Summable (fun n:ℕ => Real.log (n.factorial:ℝ)^p*t^n) ∧
    gen p t = t^2*(∫ s:Fin p → Cube, productWeight s * kernel p 0 (t*productNode s)) +
      (0:ℝ)^p*(1+t) := by
  let c (n:ℕ) := (((n:ℝ)+1)*((n:ℝ)+2))^p*t^n
  have normc : Summable fun n:ℕ => |c n| := by
    have ht' : ‖|t|‖ < 1 := by simpa using ht
    apply (kernel_series p 0 ht').summable.congr
    intro n
    simp only [c,abs_mul, abs_pow, Nat.add_zero, Nat.choose_zero_right,Nat.cast_one,mul_one]
    rw [abs_of_nonneg (by positivity : (0:ℝ) ≤ (n:ℝ)+1),
      abs_of_nonneg (by positivity : (0:ℝ) ≤ (n:ℝ)+2)]
  have inside (s:Fin p → Cube) :
      HasSum (fun n => c n * productNode s^n) (kernel p 0 (t*productNode s)) := by
    have q := productNode_range s
    have small : ‖t*productNode s‖<1 := by
      rw [norm_mul,Real.norm_eq_abs (productNode s),abs_of_nonneg q.1]
      exact lt_of_le_of_lt (mul_le_of_le_one_right (norm_nonneg _) q.2) ht
    exact (kernel_series p 0 small).congr_fun fun n => by simp [c,mul_pow];ring
  have law := integrate_moments (meas_productWeight p) (meas_productNode p)
    productWeight_range productNode_range normc inside
  have tail : HasSum (fun n:ℕ => Real.log ((n+2).factorial:ℝ)^p * t^(n+2))
      (t^2*(∫ s:Fin p → Cube, productWeight s * kernel p 0 (t*productNode s))) := by
    apply (law.mul_left (t^2)).congr_fun
    intro n
    dsimp [c]
    rw [←power_moment p n,pow_add];ring
  have full := (hasSum_nat_add_iff (f:=fun n:ℕ => Real.log (n.factorial:ℝ)^p*t^n) 2).mp tail
  refine ⟨full.summable, ?_⟩
  rw [show gen p t = _ from full.tsum_eq]
  simp [Finset.sum_range_succ,mul_add]

lemma kernel_meas (p j:ℕ) : Measurable (kernel p j) := by
  induction p generalizing j with
  | zero => change Measurable (fun t:ℝ => 1/(1-t)^(j+1));fun_prop
  | succ p ih => exact (((ih (j+2)).const_mul _).sub ((ih (j+1)).const_mul _)).add ((ih j).const_mul _)

lemma abel_integral (p : ℕ) :
    Tendsto (gen p) (𝓝[>] (-1:ℝ))
      (𝓝 (∫ s:Fin p → Cube, productWeight s * kernel p 0 (-productNode s))) := by
  let G (t:ℝ) (s:Fin p → Cube) := productWeight s * kernel p 0 (t*productNode s)
  have near : ∀ᶠ t:ℝ in 𝓝[>] (-1), t ∈ Set.Ioo (-1:ℝ) 0 :=
    Ioo_mem_nhdsGT (by norm_num)
  have cK : ContinuousOn (fun t:ℝ => |kernel p 0 t|) (Set.Icc (-1:ℝ) 0) := by
    intro t ht;exact (kernel_continuous p 0 (by linarith [ht.2])).abs.continuousWithinAt
  obtain ⟨C,hC⟩ := isCompact_Icc.bddAbove_image cK
  have lim : Tendsto (fun t => ∫ s, G t s) (𝓝[>] (-1:ℝ))
      (𝓝 (∫ s:Fin p → Cube, productWeight s * kernel p 0 (-productNode s))) := by
    apply tendsto_integral_filter_of_dominated_convergence (fun _ => C)
    · exact Eventually.of_forall fun t => ((meas_productWeight p).mul ((kernel_meas p 0).comp
        (measurable_const.mul (meas_productNode p)))).aestronglyMeasurable
    · filter_upwards [near] with t ht
      exact ae_of_all _ fun s => by
        have q := productNode_range s
        have w := productWeight_range s
        have harg : t*productNode s ∈ Set.Icc (-1:ℝ) 0 :=
          ⟨by nlinarith [ht.1, mul_nonpos_of_nonpos_of_nonneg ht.2.le (sub_nonneg.mpr q.2)],
            mul_nonpos_of_nonpos_of_nonneg ht.2.le q.1⟩
        calc ‖G t s‖ = productWeight s * |kernel p 0 (t*productNode s)| := by
               simp [G,Real.norm_eq_abs,abs_mul,abs_of_nonneg w.1]
             _ ≤ |kernel p 0 (t*productNode s)| := mul_le_of_le_one_left (abs_nonneg _) w.2
             _ ≤ C := hC (Set.mem_image_of_mem _ harg)
    · exact integrable_const _
    · exact ae_of_all _ fun s => by
        have arg : Tendsto (fun t:ℝ => t*productNode s) (𝓝[>] (-1:ℝ)) (𝓝 (-productNode s)) := by
          simpa using ((continuousAt_id (x:=(-1:ℝ))).tendsto.mono_left nhdsWithin_le_nhds).mul_const (productNode s)
        exact ((kernel_continuous p 0 (by linarith [(productNode_range s).1])).tendsto.comp arg).const_mul _
  have idlim : Tendsto id (𝓝[>] (-1:ℝ)) (𝓝 (-1)) := nhdsWithin_le_nhds
  have res := ((idlim.pow 2).mul lim).add (((tendsto_const_nhds (x:=1)).add idlim).const_mul ((0:ℝ)^p))
  have simpL : ((-1:ℝ)^2) * (∫ s:Fin p → Cube, productWeight s * kernel p 0 (-productNode s)) +
      (0:ℝ)^p*(1+(-1)) = (∫ s:Fin p → Cube, productWeight s * kernel p 0 (-productNode s)) := by ring
  rw [← simpL]
  apply res.congr'
  filter_upwards [near] with t ht
  exact ((interior p (t:=t) (by rw [Real.norm_eq_abs, abs_lt];constructor <;> linarith [ht.1,ht.2])).2).symm

end LogFactorial
end

section
open scoped BigOperators Topology
open MeasureTheory Filter Finset
namespace LogFactorial
open OMA.S_mo_87113

lemma coeff_series (p j : ℕ) {z:ℝ} (hz : ‖z/2‖ < 1) :
    HasSum (fun h:ℕ => coeff p j h * z^h) (kernel p j (z-1)) := by
  induction p generalizing j with
  | zero =>
    have orig := (hasSum_choose_mul_geometric_of_norm_lt_one j hz).mul_left ((1:ℝ)/2^(j+1))
    have v : kernel 0 j (z-1) = 1/(2:ℝ)^(j+1)*(1/(1-z/2)^(j+1)) := by
      change 1/(1-(z-1))^(j+1) = _
      rw [show (1:ℝ)-(z-1)=2*(1-z/2) by ring,mul_pow,one_div, mul_inv_rev]; simp [one_div,mul_comm]
    rw [v]
    apply orig.congr_fun;intro h
    rw [coeff,div_pow, show h+j+1=h+(j+1) by omega,pow_add]
    ring
  | succ p ih =>
    unfold kernel combine
    apply (((ih (j+2)).mul_left (((j:ℝ)+1)*((j:ℝ)+2))).sub
      ((ih (j+1)).mul_left (2*j*((j:ℝ)+1))) |>.add ((ih j).mul_left (j*((j:ℝ)-1)))).congr_fun
    intro h; rw [coeff]; unfold combine;ring

lemma exp_coeff (p j : ℕ) :
    Summable (fun h:ℕ => |coeff p j h| * (3/2:ℝ)^h) := by
  simpa [abs_mul, abs_of_nonneg (by positivity : (0:ℝ) ≤ 3/2)] using
    (coeff_series p j (z:=3/2) (by norm_num)).summable.abs

end LogFactorial
end

section
open scoped BigOperators Topology
open MeasureTheory Filter Set Finset
namespace LogFactorial
open OMA.S_mo_87113

lemma delta_integral (p h:ℕ) :
    (∫ s:Fin p → Cube, productWeight s*(1-productNode s)^h) = delta p h := by
  let f (i:ℕ) (s:Fin p → Cube) := productWeight s * productNode s^i
  have int (i:ℕ) : Integrable (f i) := by
    apply int_unit_bound (by unfold f productWeight productNode weight node y;fun_prop)
    intro s
    exact ⟨mul_nonneg (productWeight_range s).1 (pow_nonneg (productNode_range s).1 _),
      mul_le_one₀ (productWeight_range s).2 (pow_nonneg (productNode_range s).1 _)
        (pow_le_one₀ (productNode_range s).1 (productNode_range s).2)⟩
  have piece (s:Fin p → Cube) : productWeight s * (1-productNode s)^h =
      ∑ i ∈ range (h+1), ((-1:ℝ)^i*(h.choose i))*(f i s) := by
    rw [show 1-productNode s=(-1)*productNode s+1 by ring,add_pow, mul_sum]
    apply sum_congr rfl;intro i _
    simp only [mul_pow,one_pow,mul_one,f];ring
  simp_rw [piece]
  rw [integral_finsetSum _ (fun i _ => (int i).const_mul _)]
  unfold delta
  apply sum_congr rfl;intro i _
  rw [integral_const_mul]
  congr 1
  rw [div_pow]
  apply (eq_div_iff (by positivity)).mpr
  exact (mul_comm _ _).trans (power_moment p i)

lemma delta_range (p h:ℕ) : delta p h ∈ Set.Icc 0 1 := by
  rw [←delta_integral]
  have hb (s:Fin p → Cube) : productWeight s*(1-productNode s)^h ∈ Set.Icc 0 1 := by
    have q := productNode_range s
    have x : 0 ≤ 1-productNode s := by linarith [q.2]
    have y : 1-productNode s ≤ 1 := by linarith [q.1]
    exact ⟨mul_nonneg (productWeight_range s).1 (pow_nonneg x _),
      mul_le_one₀ (productWeight_range s).2 (pow_nonneg x _) (pow_le_one₀ x y)⟩
  constructor
  · exact integral_nonneg (fun s => (hb s).1)
  · have e := norm_integral_le_of_norm_le_const (μ:=volume) (C:=1) (f:=fun s:Fin p → Cube => productWeight s*(1-productNode s)^h)
        (ae_of_all _ (fun s:Fin p → Cube => by
          simpa only [Real.norm_eq_abs,abs_of_nonneg (hb s).1] using (hb s).2))
    apply (le_abs_self _).trans
    simpa only [Real.norm_eq_abs,Measure.real,measure_univ,ENNReal.toReal_one,mul_one,one_mul] using e

lemma explicit_sum (p : ℕ) :
    HasSum (fun h => coeff p 0 h * delta p h)
      (∫ s:Fin p → Cube, productWeight s*kernel p 0 (-productNode s)) := by
  have H (s:Fin p → Cube) : HasSum (fun h => coeff p 0 h*(1-productNode s)^h)
      (kernel p 0 (-productNode s)) := by
    have hz : ‖(1-productNode s)/2‖<1 := by
      rw [Real.norm_eq_abs,abs_lt];constructor <;> linarith [(productNode_range s).1,(productNode_range s).2]
    simpa using coeff_series p 0 hz
  have sum : Summable (fun h:ℕ => |coeff p 0 h|) := by
    simpa using (coeff_series p 0 (z:=1) (by norm_num)).summable.abs
  have hZ (s:Fin p → Cube) : 1-productNode s ∈ Set.Icc 0 1 := by
    constructor <;> linarith [(productNode_range s).1,(productNode_range s).2]
  simpa only [Pi.sub_apply,delta_integral] using integrate_moments (meas_productWeight p)
    (measurable_const.sub (meas_productNode p)) productWeight_range hZ sum H

lemma solution (p : ℕ) :
    Summable (fun h => |coeff p 0 h * delta p h| * (3/2:ℝ)^h) ∧
    Tendsto (gen p) (𝓝[>] (-1:ℝ)) (𝓝 (∑' h, coeff p 0 h * delta p h)) := by
  constructor
  · apply Summable.of_nonneg_of_le (fun h => by positivity) _ (exp_coeff p 0)
    intro h
    rw [abs_mul,abs_of_nonneg (delta_range p h).1]
    gcongr
    exact mul_le_of_le_one_right (abs_nonneg _) (delta_range p h).2
  · rw [(explicit_sum p).tsum_eq];exact abel_integral p

end LogFactorial
end

section
open scoped BigOperators Topology
open Filter Finset
namespace LogFactorial
open OMA.S_mo_87113



lemma coeff_bound (p j h:ℕ) : |coeff p j h| * (3/2:ℝ)^h ≤ bound p j := by
  induction p generalizing j with
  | zero =>
    have pos (i:ℕ) : 0 ≤ coeff 0 j i := by rw [coeff];positivity
    have hs := coeff_series 0 j (z:=3/2) (by norm_num)
    have step := hs.summable.le_tsum h (fun i _ => mul_nonneg (pos i) (by positivity))
    rwa [hs.tsum_eq,← abs_of_nonneg (pos h), kernel, show (1:ℝ)-(3/2-1)=2⁻¹ by norm_num,
      inv_pow,one_div,inv_inv] at step
  | succ p ih =>
    rw [bound,coeff,combine]
    let A := ((j:ℝ)+1)*((j:ℝ)+2)
    let B := 2*(j:ℝ)*((j:ℝ)+1)
    let C := (j:ℝ)*((j:ℝ)-1)
    let w := (3/2:ℝ)^h
    let a := coeff p (j+2) h
    let b := coeff p (j+1) h
    let c := coeff p j h
    have tri : |A*a-B*b+C*c| ≤ A*|a|+B*|b|+|C| * |c| := by
      apply (abs_add_le ..).trans
      rw [abs_mul C]
      gcongr
      simpa only [sub_eq_add_neg,abs_neg,abs_mul,abs_of_nonneg (by dsimp [A];positivity : 0 ≤ A),
        abs_of_nonneg (by dsimp [B];positivity : 0 ≤ B)] using abs_add_le (A*a) (-(B*b))
    change |A*a-B*b+C*c| * w ≤ A*_ + B*_ + |C| * _
    calc
      _ ≤ (A*|a|+B*|b|+|C| * |c|)*w := mul_le_mul_of_nonneg_right tri (by dsimp [w];positivity)
      _ = A*(|a| * w)+B*(|b| * w)+|C| * (|c| * w) := by ring
      _ ≤ _ := by
        have hA : 0 ≤ A := by dsimp [A];positivity
        have hB : 0 ≤ B := by dsimp [B];positivity
        exact add_le_add (add_le_add (mul_le_mul_of_nonneg_left (ih (j+2)) hA)
          (mul_le_mul_of_nonneg_left (ih (j+1)) hB)) (mul_le_mul_of_nonneg_left (ih j) (abs_nonneg C))

set_option maxHeartbeats 600000 in
lemma truncation (p M:ℕ) :
    |(∑' h, coeff p 0 h * delta p h) - ∑ h ∈ range M, coeff p 0 h * delta p h| ≤
      3*bound p 0*(2/3:ℝ)^M := by
  let f := fun h => coeff p 0 h * delta p h
  let r := (2/3:ℝ)
  have each (h:ℕ) : |f h| ≤ bound p 0*r^h := by
    have a := coeff_bound p 0 h
    have v := mul_le_mul_of_nonneg_right a (by dsimp [r];positivity : 0 ≤ r^h)
    rw [mul_assoc, ← mul_pow, show (3/2:ℝ)*r=1 by dsimp [r];norm_num,one_pow,mul_one] at v
    apply le_trans _ v
    rw [show |f h|=|coeff p 0 h| * delta p h by simp [f,abs_mul,abs_of_nonneg (delta_range p h).1]]
    exact mul_le_of_le_one_right (abs_nonneg _) (delta_range p h).2
  have hs : Summable f := (explicit_sum p).summable
  have ht := (summable_nat_add_iff (f:=f) M).2 hs
  have geom := hasSum_geometric_of_lt_one (by norm_num : 0 ≤ r) (by norm_num : r < 1)
  have geo := geom.mul_left (bound p 0*r^M)
  have one (i:ℕ) : |f (i+M)| ≤ (bound p 0*r^M)*r^i := by
    calc _ ≤ bound p 0*r^(i+M) := each _
         _ = _ := by rw [pow_add];ring
  have two : (∑' i, |f (i+M)|) ≤ ∑' i:ℕ, (bound p 0*r^M)*r^i :=
    ht.abs.tsum_le_tsum one geo.summable
  have three : |∑' i:ℕ, f (i+M)| ≤ ∑' i:ℕ, |f (i+M)| :=
    norm_tsum_le_tsum_norm (f:=fun i:ℕ => f (i+M)) ht.abs
  have four := three.trans two
  rw [geo.tsum_eq] at four
  change |(∑' h, f h) - ∑ h ∈ range M, f h| ≤ _
  rw [← hs.sum_add_tsum_nat_add M,add_sub_cancel_left]
  calc
    _ ≤ (bound p 0*r^M) * (1-r)⁻¹ := four
    _ = _ := by dsimp only [r];rw [show (1-(2/3:ℝ))⁻¹=3 by norm_num];ring

end LogFactorial
end

theorem OMA.solution : type_of% @OMA.S_mo_87113.main := by
  intro p
  exact ⟨fun _ ht => (LogFactorial.interior p ht).1, (LogFactorial.solution p).1, (LogFactorial.solution p).2, LogFactorial.truncation p⟩
