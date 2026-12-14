import OMAStatements.S_mo_343660

/-!
# A normal dilation and a quantitative estimate

With r=q², put positive masses on the circles with squared radii r^k.
Their normalized nth moments are the products of 1-r^j for j from 1 to n.
A bilateral shift with these radii gives a normal contraction extending
the original weighted shift on its invariant subspace. Compressing the
functional calculus bounds each polynomial in the reverse ordering.
The shift commutator has diagonal entries (1-r)r^n, so exchanging the
orders costs at most i*j*(1-r) per monomial. For the lower bound,
adjoint eigenvectors evaluate the polynomial everywhere in the open
disk and continuity gives its boundary values. Truncation to finitely
supported inputs independently yields the fixed-parameter norm formula.
-/

noncomputable section
namespace OMA.S_mo_343660

section
open Filter
open scoped Topology
/-- Unnormalised masses on the circles with squared radii r^k. -/
def mass (r : ℝ) : ℕ → ℝ
  | 0 => 1
  | k+1 => mass r k * r / (1-r^(k+1))

def gamma (r : ℝ) : ℕ → ℝ
  | 0 => 1
  | n+1 => gamma r n * (1-r^(n+1))

theorem mass_pos {r : ℝ} (hr : 0 < r) (hr' : r < 1) (k : ℕ) : 0 < mass r k := by
  induction k with
  | zero => simp [mass]
  | succ k ih =>
    exact div_pos (mul_pos ih hr) (sub_pos.mpr (pow_lt_one₀ hr.le hr' (by omega)))

theorem mass_summable {r : ℝ} (hr : 0 < r) (hr' : r < 1) : Summable (mass r) := by
  have hp : Tendsto (fun k : ℕ => r^(k+1)) atTop (𝓝 0) := by
    simpa [pow_succ] using (tendsto_pow_atTop_nhds_zero_of_lt_one hr.le hr').mul_const r
  apply summable_of_ratio_test_tendsto_lt_one hr' (Eventually.of_forall fun k => (mass_pos hr hr' k).ne')
  have heq (k : ℕ) : ‖mass r (k+1)‖ / ‖mass r k‖ = r / (1-r^(k+1)) := by
    rw [Real.norm_eq_abs,Real.norm_eq_abs,abs_of_pos (mass_pos hr hr' _),abs_of_pos (mass_pos hr hr' _),mass]
    field_simp [(mass_pos hr hr' k).ne']
  simp_rw [heq]
  simpa [Pi.div_def,Pi.sub_def] using (tendsto_const_nhds (x:=r)).div ((tendsto_const_nhds (x:=(1:ℝ))).sub hp) (by norm_num)

def raw (r : ℝ) (n k : ℕ) : ℝ := mass r k * (r^k)^n

theorem raw_summable {r : ℝ} (hr : 0 < r) (hr' : r < 1) (n : ℕ) : Summable (raw r n) := by
  apply Summable.of_nonneg_of_le _ _ (mass_summable hr hr')
  · intro k
    exact mul_nonneg (mass_pos hr hr' k).le (by positivity)
  · intro k
    apply mul_le_of_le_one_right (mass_pos hr hr' k).le
    exact pow_le_one₀ (by positivity) (pow_le_one₀ hr.le hr'.le)

theorem raw_diff {r : ℝ} (hr : 0 < r) (hr' : r < 1) (n k : ℕ) :
    raw r n (k+1)-raw r (n+1) (k+1) = r^(n+1) * raw r n k := by
  have den : 1-r^(k+1) ≠ 0 := (sub_pos.mpr (pow_lt_one₀ hr.le hr' (by omega))).ne'
  unfold raw
  rw [mass]
  field_simp [den]
  simp only [pow_succ, mul_pow]
  ring

theorem raw_moment {r : ℝ} (hr : 0 < r) (hr' : r < 1) (n : ℕ) :
    (∑' k, raw r n k) = (∑' k, mass r k) * gamma r n := by
  induction n with
  | zero => simp [raw,gamma]
  | succ n ih =>
    have hd := ((raw_summable hr hr' n).sub (raw_summable hr hr' (n+1))).tsum_eq_zero_add
    change (∑' k, (raw r n k-raw r (n+1) k)) = _ at hd
    rw [(raw_summable hr hr' n).tsum_sub (raw_summable hr hr' (n+1))] at hd
    change _ = raw r n 0 - raw r (n+1) 0 + ∑' k, (raw r n (k+1)-raw r (n+1) (k+1)) at hd
    simp only [raw_diff hr hr' n,tsum_mul_left] at hd
    have hz (j : ℕ) : raw r j 0 = 1 := by simp [raw,mass]
    rw [hz,hz,sub_self,zero_add,ih] at hd
    rw [gamma]
    linarith only [hd]
end

section
open Filter Complex
open scoped Topology InnerProductSpace ENNReal
abbrev Radial := lp (fun _ : ℕ => ℂ) 2
abbrev Modes := lp (fun _ : ℤ => Radial) 2
theorem gamma_pos {r : ℝ} (hr : 0 < r) (hr' : r < 1) (n : ℕ) : 0 < gamma r n := by
  induction n with
  | zero => simp [gamma]
  | succ n ih => exact mul_pos ih (sub_pos.mpr (pow_lt_one₀ hr.le hr' (by omega)))

def total (r : ℝ) := ∑' k, mass r k

theorem total_pos {r : ℝ} (hr : 0 < r) (hr' : r < 1) : 0 < total r := by
  exact (mass_summable hr hr').tsum_pos (fun k => (mass_pos hr hr' k).le) 0 (mass_pos hr hr' 0)

def amplitude (r : ℝ) (n k : ℕ) := Real.sqrt (raw r n k / (total r * gamma r n))

theorem amplitude_sq {r : ℝ} (hr : 0 < r) (hr' : r < 1) (n k : ℕ) :
    (amplitude r n k)^2 = raw r n k / (total r * gamma r n) := by
  unfold amplitude
  apply Real.sq_sqrt
  unfold raw
  exact div_nonneg (mul_nonneg (mass_pos hr hr' _).le (by positivity))
    (mul_pos (total_pos hr hr') (gamma_pos hr hr' _)).le

def column {r : ℝ} (hr : 0 < r) (hr' : r < 1) (n : ℕ) : Radial :=
  ⟨fun k => ((amplitude r n k : ℝ) : ℂ), by
    apply memℓp_gen
    have ha (k : ℕ) : ‖((amplitude r n k : ℝ) : ℂ)‖ = amplitude r n k := by
      rw [Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (show 0 ≤ amplitude r n k from Real.sqrt_nonneg _)]
    simpa only [ha,ENNReal.toReal_ofNat,Real.rpow_two,amplitude_sq hr hr']
      using! ((raw_summable hr hr' n).div_const (total r * gamma r n))⟩

theorem column_norm {r : ℝ} (hr : 0 < r) (hr' : r < 1) (n : ℕ) :
    ‖column hr hr' n‖ = 1 := by
  have h := lp.norm_rpow_eq_tsum (p:=2) (by norm_num) (column hr hr' n)
  have ha (k : ℕ) : ‖column hr hr' n k‖ = amplitude r n k := by
    change ‖((amplitude r n k : ℝ) : ℂ)‖ = _
    rw [Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (show 0 ≤ amplitude r n k from Real.sqrt_nonneg _)]
  simp only [ENNReal.toReal_ofNat,Real.rpow_two,ha,amplitude_sq hr hr',tsum_div_const,
    raw_moment hr hr'] at h
  change ‖column hr hr' n‖^2 = (total r * gamma r n)/(total r * gamma r n) at h
  rw [div_self (mul_pos (total_pos hr hr') (gamma_pos hr hr' _)).ne'] at h
  nlinarith [norm_nonneg (column hr hr' n)]

theorem amplitude_step {r : ℝ} (hr : 0 < r) (hr' : r < 1) (n k : ℕ) :
    Real.sqrt (r^k) * amplitude r n k =
      Real.sqrt (1-r^(n+1)) * amplitude r (n+1) k := by
  have hd : 0 < 1-r^(n+1) := sub_pos.mpr (pow_lt_one₀ hr.le hr' (by omega))
  have he : (Real.sqrt (r^k) * amplitude r n k)^2 =
      (Real.sqrt (1-r^(n+1)) * amplitude r (n+1) k)^2 := by
    simp only [mul_pow,Real.sq_sqrt (pow_nonneg hr.le k),Real.sq_sqrt hd.le,amplitude_sq hr hr']
    unfold raw
    rw [gamma,pow_succ (r^k)]
    field_simp [hd.ne', (total_pos hr hr').ne', (gamma_pos hr hr' n).ne']

  exact (sq_eq_sq₀ (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))
    (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))).mp he

def mode {r : ℝ} (hr : 0 < r) (hr' : r < 1) (n : ℕ) : Modes :=
  lp.single 2 (n : ℤ) (column hr hr' n)

theorem orthonormal_modes {r : ℝ} (hr : 0 < r) (hr' : r < 1) :
    Orthonormal ℂ (mode hr hr') := by
  constructor
  · intro n
    simpa [mode, lp.norm_single (by norm_num : (0:ℝ≥0∞)<2)] using column_norm hr hr' n
  · intro i j h
    have hij : (i:ℤ) ≠ j := by exact_mod_cast h
    simp [mode,lp.inner_single_left,Pi.single_eq_of_ne hij]

def embed {r : ℝ} (hr : 0 < r) (hr' : r < 1) : Hardy →ₗᵢ[ℂ] Modes :=
  (orthonormal_modes hr hr').orthogonalFamily.linearIsometry

theorem embed_single {r : ℝ} (hr : 0 < r) (hr' : r < 1) (n : ℕ) (c : ℂ) :
    embed hr hr' (lp.single 2 n c) = c • mode hr hr' n := by
  rw [embed,OrthogonalFamily.linearIsometry_apply_single]
  rfl
end

section
open scoped InnerProductSpace ENNReal
variable {ι : Type*} {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
abbrev Seq (ι E : Type*) [NormedAddCommGroup E] := lp (fun _ : ι => E) 2

def fiber {F : ι → E →L[ℂ] E} (hb : ∀ i, ‖F i‖ ≤ 1) : Seq ι E →L[ℂ] Seq ι E :=
  let m : Seq ι E →ₗ[ℂ] Seq ι E := {
    toFun := fun x => ⟨fun i => F i (x i), (lp.memℓp x).mono' (fun i =>
      (F i).le_of_opNorm_le_of_le (hb i) le_rfl |>.trans_eq (one_mul _))⟩
    map_add' := by intro x y; ext i; exact map_add (F i) _ _
    map_smul' := by intro c x; ext i; exact map_smul (F i) _ _ }
  m.mkContinuous 1 (fun x => by
    rw [one_mul]
    apply lp.norm_mono (by norm_num : (2:ℝ≥0∞) ≠ 0)
    intro i
    exact ((F i).le_opNorm _).trans (by simpa using mul_le_mul_of_nonneg_right (hb i) (norm_nonneg (x i))))

theorem fiber_apply {F : ι → E →L[ℂ] E} (hb : ∀ i, ‖F i‖ ≤ 1) (x : Seq ι E) (i : ι) :
    fiber hb x i = F i (x i) := rfl

theorem fiber_norm {F : ι → E →L[ℂ] E} (hb : ∀ i, ‖F i‖ ≤ 1) : ‖fiber hb‖ ≤ 1 := by
  apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
  intro x
  rw [one_mul]
  apply lp.norm_mono (by norm_num : (2:ℝ≥0∞) ≠ 0)
  intro i
  exact ((F i).le_opNorm _).trans (by simpa using mul_le_mul_of_nonneg_right (hb i) (norm_nonneg (x i)))

def permute (e : ι ≃ ι) : Seq ι E →ₗᵢ[ℂ] Seq ι E where
  toFun x := ⟨fun i => x (e i), memℓp_gen (e.summable_iff.mpr ((lp.memℓp x).summable (by norm_num)))⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  norm_map' x := by
    rw [lp.norm_eq_tsum_rpow (by norm_num : (0:ℝ)<(2:ℝ≥0∞).toReal),lp.norm_eq_tsum_rpow (by norm_num : (0:ℝ)<(2:ℝ≥0∞).toReal) x]
    congr 1
    exact e.tsum_eq (fun i => ‖x i‖ ^ (2:ℝ≥0∞).toReal)

theorem permute_adjoint [CompleteSpace E] (e : ι ≃ ι) :
    (permute (E:=E) e).toContinuousLinearMap.adjoint = (permute e.symm).toContinuousLinearMap := by
  ext x : 1
  apply ext_inner_left ℂ
  intro y
  rw [ContinuousLinearMap.adjoint_inner_right,lp.inner_eq_tsum,lp.inner_eq_tsum]
  change (∑' i, inner ℂ (y (e i)) (x i)) = ∑' i, inner ℂ (y i) (x (e.symm i))
  simpa only [Equiv.symm_apply_apply] using e.tsum_eq (fun i => inner ℂ (y i) (x (e.symm i)))

theorem fiber_adjoint [CompleteSpace E] {F : ι → E →L[ℂ] E} (hb : ∀ i, ‖F i‖ ≤ 1)
    (hs : ∀ i, (F i).adjoint = F i) : (fiber hb).adjoint = fiber hb := by
  ext x : 1
  apply ext_inner_left ℂ
  intro y
  rw [ContinuousLinearMap.adjoint_inner_right,lp.inner_eq_tsum,lp.inner_eq_tsum]
  apply tsum_congr
  intro i
  simpa only [fiber_apply,hs i] using ((F i).adjoint_inner_right (y i) (x i)).symm
end

section
open scoped InnerProductSpace ENNReal
open ContinuousLinearMap
instance {ι E : Type*} [Nonempty ι] [NormedAddCommGroup E] [Nontrivial E] : Nontrivial (Seq ι E) := by
  classical
  let i := Classical.arbitrary ι
  apply Function.Injective.nontrivial (f:=fun x : E => lp.single (E:=fun _ : ι => E) 2 i x)
  intro x y h
  simpa only [lp.single_apply_self] using congrArg (fun v : Seq ι E => v i) h

def multiplier {ι : Type*} (a : ι → ℝ) (i : ι) : ℂ →L[ℂ] ℂ :=
  (a i : ℂ) • ContinuousLinearMap.id ℂ ℂ

theorem multiplier_norm {ι : Type*} {a : ι → ℝ} (ha : ∀ i, |a i| ≤ 1) (i : ι) :
    ‖multiplier a i‖ ≤ 1 := by simpa [multiplier,norm_smul,Real.norm_eq_abs] using ha i

def diagonal {ι : Type*} {a : ι → ℝ} (ha : ∀ i, |a i| ≤ 1) := fiber (multiplier_norm ha)

theorem diagonal_apply {ι : Type*} {a : ι → ℝ} (ha : ∀ i, |a i| ≤ 1) (x : Seq ι ℂ) (i : ι) :
    diagonal ha x i = (a i : ℂ) * x i := rfl

theorem diagonal_self {ι : Type*} {a : ι → ℝ} (ha : ∀ i, |a i| ≤ 1) :
    (diagonal ha).adjoint = diagonal ha := by
  apply fiber_adjoint
  intro i
  change star ((a i : ℂ) • (1 : ℂ →L[ℂ] ℂ)) = _
  rw [star_smul,star_one,Complex.star_def,Complex.conj_ofReal]
  rfl

def radius (r : ℝ) (k : ℕ) := Real.sqrt (r^k)
theorem radius_le {r : ℝ} (hr : 0 < r) (hr' : r < 1) (k : ℕ) : |radius r k| ≤ 1 := by
  rw [radius,abs_of_nonneg (Real.sqrt_nonneg _),Real.sqrt_le_iff]
  exact ⟨zero_le_one, by simpa using pow_le_one₀ hr.le hr'.le (n:=k)⟩

def D {r : ℝ} (hr : 0 < r) (hr' : r < 1) : Radial →L[ℂ] Radial := diagonal (radius_le hr hr')
theorem norm_D {r : ℝ} (hr : 0 < r) (hr' : r < 1) : ‖D hr hr'‖ ≤ 1 := fiber_norm (multiplier_norm (radius_le hr hr'))

def down : ℤ ≃ ℤ where
  toFun t := t-1
  invFun t := t+1
  left_inv t := by dsimp; omega
  right_inv t := by dsimp; omega

def fiberD {r : ℝ} (hr : 0 < r) (hr' : r < 1) : Modes →L[ℂ] Modes :=
  fiber (F:=fun _ : ℤ => D hr hr') (fun _ => norm_D hr hr')

def normalShift {r : ℝ} (hr : 0 < r) (hr' : r < 1) : Modes →L[ℂ] Modes :=
  (fiberD hr hr').comp (permute down).toContinuousLinearMap

theorem normalShift_norm {r : ℝ} (hr : 0 < r) (hr' : r < 1) : ‖normalShift hr hr'‖ ≤ 1 := by
  apply ((fiberD hr hr').opNorm_comp_le _).trans
  simpa [fiberD] using mul_le_mul (fiber_norm (F:=fun _ : ℤ => D hr hr') (fun _ => norm_D hr hr'))
    (le_of_eq (permute (E:=Radial) down).norm_toContinuousLinearMap) (norm_nonneg _) zero_le_one

theorem normalShift_normal {r : ℝ} (hr : 0 < r) (hr' : r < 1) : IsStarNormal (normalShift hr hr') := by
  have hd : (fiberD hr hr').adjoint = fiberD hr hr' :=
    fiber_adjoint (F:=fun _ : ℤ => D hr hr') (fun _ => norm_D hr hr') (fun _ => diagonal_self _)
  constructor
  change (normalShift hr hr').adjoint * normalShift hr hr' = normalShift hr hr' * (normalShift hr hr').adjoint
  rw [normalShift,ContinuousLinearMap.adjoint_comp,permute_adjoint,hd]
  ext x i k
  change (D hr hr' (D hr hr' (x ((i+1)-1)))) k = (D hr hr' (D hr hr' (x ((i-1)+1)))) k
  simp

theorem radial_column_step {r : ℝ} (hr : 0 < r) (hr' : r < 1) (n : ℕ) :
    D hr hr' (column hr hr' n) = (weight r n : ℂ) • column hr hr' (n+1) := by
  ext k
  change ((radius r k : ℝ) : ℂ) * (amplitude r n k : ℂ) =
    ((weight r n : ℝ) : ℂ) * (amplitude r (n+1) k : ℂ)
  exact_mod_cast amplitude_step hr hr' n k

theorem normalShift_mode {r : ℝ} (hr : 0 < r) (hr' : r < 1) (n : ℕ) :
    normalShift hr hr' (mode hr hr' n) = (weight r n : ℂ) • mode hr hr' (n+1) := by
  apply lp.ext
  funext i
  change D hr hr' ((lp.single (E:=fun _ : ℤ => Radial) 2 (n:ℤ) (column hr hr' n)) (i-1)) =
    (weight r n : ℂ) • (lp.single (E:=fun _ : ℤ => Radial) 2 ((n+1:ℕ):ℤ) (column hr hr' (n+1))) i
  by_cases h : i = (n:ℤ)+1
  · subst i
    simp only [add_sub_cancel_right,Nat.cast_succ,lp.single_apply_self]
    exact radial_column_step hr hr' n
  · rw [lp.single_apply_ne _ _ _ (by omega), lp.single_apply_ne _ _ _ (by omega),map_zero,smul_zero]
end

section
open scoped InnerProductSpace ENNReal
open ContinuousLinearMap
theorem maps_ext {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {A B : Hardy →L[ℂ] E} (h : ∀ n, A (e n) = B (e n)) : A = B := by
  apply lp.ext_continuousLinearMap (by norm_num : (2:ℝ≥0∞) ≠ ⊤)
  intro i
  apply ContinuousLinearMap.ext
  intro c
  change A (lp.single 2 i c) = B (lp.single 2 i c)
  have h' : lp.single (E:=fun _ : ℕ => ℂ) 2 i c = c • e i := by
    change lp.single 2 i c = c • lp.single (E:= fun _ : ℕ => ℂ) 2 i (1:ℂ)
    rw [← lp.single_smul]; simp
  rw [h', map_smul,map_smul,h]

abbrev V {r : ℝ} (hr : 0 < r) (hr' : r < 1) := (embed hr hr').toContinuousLinearMap

def shift {r : ℝ} (hr : 0 < r) (hr' : r < 1) : Hardy →L[ℂ] Hardy :=
  (V hr hr').adjoint.comp ((normalShift hr hr').comp (V hr hr'))

theorem V_e {r : ℝ} (hr : 0 < r) (hr' : r < 1) (n : ℕ) : V hr hr' (e n) = mode hr hr' n := by
  simpa using embed_single hr hr' n 1

theorem adj_mode {r : ℝ} (hr : 0 < r) (hr' : r < 1) (n : ℕ) :
    (V hr hr').adjoint (mode hr hr' n) = e n := by
  rw [← V_e hr hr' n]
  exact DFunLike.congr_fun (embed hr hr').adjoint_comp_self (e n)

theorem shift_e {r : ℝ} (hr : 0 < r) (hr' : r < 1) (n : ℕ) :
    shift hr hr' (e n) = (weight r n : ℂ) • e (n+1) := by
  simp only [shift,comp_apply,V_e,normalShift_mode,map_smul,adj_mode]

theorem intertwine {r : ℝ} (hr : 0 < r) (hr' : r < 1) :
    (normalShift hr hr').comp (V hr hr') = (V hr hr').comp (shift hr hr') := by
  apply maps_ext
  intro n
  simp only [comp_apply,V_e,normalShift_mode,shift_e,map_smul]

theorem shift_norm {r : ℝ} (hr : 0 < r) (hr' : r < 1) : ‖shift hr hr'‖ ≤ 1 := by
  rw [← (embed hr hr').norm_toContinuousLinearMap_comp,← intertwine]
  apply ((normalShift hr hr').opNorm_comp_le _).trans
  simpa using (normalShift_norm hr hr')

theorem adj_coord {r : ℝ} (hr : 0 < r) (hr' : r < 1) (x : Hardy) (n : ℕ) :
    (shift hr hr').adjoint x n = (weight r n : ℂ) * x (n+1) := by
  have h := (shift hr hr').adjoint_inner_right (e n) x
  rw [shift_e,inner_smul_left] at h
  simpa [e,lp.inner_single_left,RCLike.inner_apply,Complex.conj_ofReal] using h

theorem adj_e_zero {r : ℝ} (hr : 0 < r) (hr' : r < 1) : (shift hr hr').adjoint (e 0) = 0 := by
  apply lp.ext
  funext n
  rw [adj_coord]
  simp [e]

theorem adj_e_succ {r : ℝ} (hr : 0 < r) (hr' : r < 1) (j : ℕ) :
    (shift hr hr').adjoint (e (j+1)) = (weight r j : ℂ) • e j := by
  apply lp.ext
  funext n
  rw [adj_coord]
  change (weight r n : ℂ) * e (j+1) (n+1) = (weight r j : ℂ) * e j n
  by_cases h : n=j
  · subst n
    simp [e]
  · have hh : n+1 ≠ j+1 := by omega
    simp [e,Pi.single_eq_of_ne h,Pi.single_eq_of_ne hh]

theorem weight_sq {r : ℝ} (hr : 0 < r) (hr' : r < 1) (n : ℕ) :
    (weight r n)^2 = 1-r^(n+1) := Real.sq_sqrt (sub_nonneg.mpr (pow_le_one₀ hr.le hr'.le))

def diff (r : ℝ) (n : ℕ) := (1-r)*r^n
theorem diff_le {r : ℝ} (hr : 0 < r) (hr' : r < 1) (n : ℕ) : |r^n| ≤ 1 := by
  rw [abs_of_nonneg (pow_nonneg hr.le n)]
  exact pow_le_one₀ hr.le hr'.le

theorem comm_eq {r : ℝ} (hr : 0 < r) (hr' : r < 1) :
    (shift hr hr').adjoint * shift hr hr' - shift hr hr' * (shift hr hr').adjoint =
      ((1-r : ℝ) : ℂ) • diagonal (diff_le hr hr') := by
  have hdiag (n : ℕ) : diagonal (diff_le hr hr') (e n) = ((r^n : ℝ) : ℂ) • e n := by
    apply lp.ext
    funext k
    rw [diagonal_apply]
    by_cases h : k=n
    · subst k; rfl
    · simp [e,lp.coeFn_smul,Pi.single_eq_of_ne h]
  apply maps_ext
  intro n
  simp only [sub_apply,mul_apply_eq_comp,smul_apply,hdiag,shift_e,map_smul,adj_e_succ,smul_smul]
  cases n with
  | zero =>
    rw [adj_e_zero,map_zero,sub_zero]
    congr 1
    push_cast
    exact_mod_cast (by simpa [pow_two] using weight_sq hr hr' 0 : weight r 0 * weight r 0 = (1-r)*r^0)
  | succ n =>
    rw [adj_e_succ,map_smul,shift_e,smul_smul,← sub_smul]
    congr 1
    exact_mod_cast (by nlinarith [weight_sq hr hr' n,weight_sq hr hr' (n+1),pow_succ r (n+1)] :
      weight r (n+1)*weight r (n+1)-weight r n*weight r n = (1-r)*r^(n+1))

theorem comm_norm {r : ℝ} (hr : 0 < r) (hr' : r < 1) :
    ‖shift hr hr' * star (shift hr hr')-star (shift hr hr') * shift hr hr'‖ ≤ 1-r := by
  rw [norm_sub_rev,star_eq_adjoint,comm_eq,norm_smul,Complex.norm_real,Real.norm_eq_abs,
    abs_of_nonneg (sub_nonneg.mpr hr'.le)]
  exact mul_le_of_le_one_right (sub_nonneg.mpr hr'.le) (fiber_norm (multiplier_norm (diff_le hr hr')))
end

section

variable {A : Type*} [NormedRing A] [NormOneClass A]

theorem contract_pow {a : A} (ha : ‖a‖ ≤ 1) (n : ℕ) : ‖a^n‖ ≤ 1 :=
  (norm_pow_le a n).trans (pow_le_one₀ (norm_nonneg _) ha)

theorem commute_one_bound {a b : A} (hb : ‖b‖ ≤ 1) (n : ℕ) :
    ‖a*b^n - b^n*a‖ ≤ n * ‖a*b-b*a‖ := by
  induction n with
  | zero => simp
  | succ n ih =>
    have h : a*b^(n+1)-b^(n+1)*a =
        (a*b^n-b^n*a)*b + b^n*(a*b-b*a) := by rw [pow_succ]; noncomm_ring
    rw [h]
    calc
      _ ≤ ‖(a*b^n-b^n*a)*b‖ + ‖b^n*(a*b-b*a)‖ := norm_add_le _ _
      _ ≤ ‖a*b^n-b^n*a‖ * 1 + 1 * ‖a*b-b*a‖ := by
        gcongr
        · exact (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_left hb (norm_nonneg _))
        · exact (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right (contract_pow hb n) (norm_nonneg _))
      _ ≤ (n+1 : ℕ) * ‖a*b-b*a‖ := by push_cast; linarith

theorem reorder_bound {a b : A} (ha : ‖a‖ ≤ 1) (hb : ‖b‖ ≤ 1) (i j : ℕ) :
    ‖a^i*b^j-b^j*a^i‖ ≤ (i:ℝ)*j*‖a*b-b*a‖ := by
  calc
    _ = ‖b^j*a^i-a^i*b^j‖ := norm_sub_rev _ _
    _ ≤ i * ‖b^j*a-a*b^j‖ := commute_one_bound ha i
    _ = i * ‖a*b^j-b^j*a‖ := by rw [norm_sub_rev]
    _ ≤ i * (j * ‖a*b-b*a‖) := mul_le_mul_of_nonneg_left (commute_one_bound hb j) (by positivity)
    _ = _ := by ring
end

section
open scoped InnerProductSpace
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E] [Nontrivial E]
def reversed (s : Support) (c : Coeff) (T : E →L[ℂ] E) :=
  ∑ p ∈ s, c p • ((star T)^p.2 * T^p.1)

theorem cfc_symbol (s : Support) (c : Coeff) (N : E →L[ℂ] E) (hn : IsStarNormal N) :
    cfc (symbol s c) N = reversed s c N := by
  let f : ℕ × ℕ → ℂ → ℂ := fun p z => c p * (star z^p.2 * z^p.1)
  have hs : symbol s c = ∑ p ∈ s, f p := by ext z; simp [symbol,f]
  rw [hs,cfc_sum f N s (by intro i _; dsimp [f]; fun_prop)]
  unfold reversed
  apply Finset.sum_congr rfl
  intro p hp
  change cfc (fun z : ℂ => c p * (star z^p.2 * z^p.1)) N = _
  rw [cfc_const_mul (c p) (fun z : ℂ => star z^p.2 * z^p.1) N (by fun_prop),
    cfc_mul (fun z : ℂ => star z^p.2) (fun z : ℂ => z^p.1) N (by fun_prop) (by fun_prop),
    cfc_pow (fun z : ℂ => star z) p.2 N (by fun_prop) hn, cfc_pow_id N p.1 hn,
    cfc_star_id (R:=ℂ) (a:=N) (ha:=hn)]

theorem normal_bound (s : Support) (c : Coeff) (N : E →L[ℂ] E) (hn : IsStarNormal N) (hN : ‖N‖ ≤ 1)
    {M : ℝ} (hM : 0 ≤ M) (hd : ∀ z : ℂ, ‖z‖ ≤ 1 → ‖symbol s c z‖ ≤ M) :
    ‖reversed s c N‖ ≤ M := by
  rw [← cfc_symbol s c N hn]
  apply norm_cfc_le hM
  intro z hz
  exact hd z ((spectrum.norm_le_norm_of_mem hz).trans hN)
end

section
open scoped InnerProductSpace
open ContinuousLinearMap
theorem pow_embed {r : ℝ} (hr : 0 < r) (hr' : r < 1) (n : ℕ) (x : Hardy) :
    (normalShift hr hr'^n) (V hr hr' x) = V hr hr' ((shift hr hr'^n) x) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ',pow_succ',mul_apply_eq_comp,mul_apply_eq_comp,ih]
    exact DFunLike.congr_fun (intertwine hr hr') _

theorem compress_monomial {r : ℝ} (hr : 0 < r) (hr' : r < 1) (i j : ℕ) (x : Hardy) :
    (V hr hr').adjoint (((star (normalShift hr hr'))^j * (normalShift hr hr')^i) (V hr hr' x)) =
      (((star (shift hr hr'))^j * (shift hr hr')^i) x) := by
  apply ext_inner_left ℂ
  intro y
  rw [← star_pow (normalShift hr hr') j, ← star_pow (shift hr hr') j]
  simp only [star_eq_adjoint,mul_apply_eq_comp,adjoint_inner_right,pow_embed]
  exact (embed hr hr').inner_map_map _ _

theorem compress {r : ℝ} (hr : 0 < r) (hr' : r < 1) (s : Support) (c : Coeff) :
    (V hr hr').adjoint.comp ((reversed s c (normalShift hr hr')).comp (V hr hr')) =
      reversed s c (shift hr hr') := by
  ext x : 1
  simp only [comp_apply,reversed,sum_apply,smul_apply,map_sum,map_smul,compress_monomial]

theorem upper_bound {r : ℝ} (hr : 0 < r) (hr' : r < 1) (s : Support) (c : Coeff) {M : ℝ}
    (hM : 0 ≤ M) (hd : ∀ z : ℂ, ‖z‖ ≤ 1 → ‖symbol s c z‖ ≤ M) :
    ‖ordered s c (shift hr hr')‖ ≤ M + (1-r)*cost s c := by
  let T := shift hr hr'
  have hb : ‖reversed s c T‖ ≤ M := by
    rw [show T=shift hr hr' from rfl,← compress hr hr' s c]
    have hN := normal_bound s c (normalShift hr hr') (normalShift_normal hr hr')
      (normalShift_norm hr hr') hM hd
    calc
      _ ≤ ‖(V hr hr').adjoint‖ * ‖(reversed s c (normalShift hr hr')).comp (V hr hr')‖ := opNorm_comp_le _ _
      _ ≤ ‖(V hr hr').adjoint‖ * (‖reversed s c (normalShift hr hr')‖ * ‖V hr hr'‖) := by
        exact mul_le_mul_of_nonneg_left (opNorm_comp_le _ _) (norm_nonneg _)
      _ ≤ M := by simpa [V] using hN
  have hdif : ‖ordered s c T - reversed s c T‖ ≤ (1-r)*cost s c := by
    unfold ordered reversed cost
    rw [← Finset.sum_sub_distrib, Finset.mul_sum]
    apply (norm_sum_le _ _).trans
    apply Finset.sum_le_sum
    intro p hp
    rw [← smul_sub,norm_smul]
    have h1 : ‖T‖ ≤ 1 := shift_norm hr hr'
    have h2 : ‖star T‖ ≤ 1 := by rw [star_eq_adjoint,ContinuousLinearMap.adjoint.norm_map]; exact h1
    have h3 := reorder_bound h1 h2 p.1 p.2
    have h4 := (mul_le_mul_of_nonneg_left (comm_norm hr hr') (show (0:ℝ) ≤ p.1*p.2 by positivity))
    calc
      _ ≤ ‖c p‖ * ((p.1:ℝ)*p.2*(1-r)) := mul_le_mul_of_nonneg_left (h3.trans h4) (norm_nonneg _)
      _ = _ := by ring
  have hh := norm_add_le (ordered s c T-reversed s c T) (reversed s c T)
  rw [sub_add_cancel] at hh
  linarith
end

section
open scoped InnerProductSpace ENNReal
open ContinuousLinearMap
theorem gamma_lower {r : ℝ} (hr : 0 < r) (hr' : r < 1) (n : ℕ) :
    1 ≤ total r * gamma r n := by
  have h := (raw_summable hr hr' n).le_tsum 0 (fun i _ => mul_nonneg (mass_pos hr hr' i).le (by positivity))
  rw [raw_moment hr hr'] at h
  simpa [raw,mass,total] using h

def coeff (r : ℝ) (z : ℂ) (n : ℕ) : ℂ := z^n / (Real.sqrt (gamma r n) : ℂ)

theorem coeff_norm_sq {r : ℝ} (hr : 0 < r) (hr' : r < 1) (z : ℂ) (n : ℕ) :
    ‖coeff r z n‖^2 = (‖z‖^2)^n / gamma r n := by
  rw [coeff,norm_div,norm_pow,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (Real.sqrt_nonneg _),
    div_pow,Real.sq_sqrt (gamma_pos hr hr' _).le,← pow_mul,← pow_mul,Nat.mul_comm]

def vector {r : ℝ} (hr : 0 < r) (hr' : r < 1) {z : ℂ} (hz : ‖z‖ < 1) : Hardy :=
  ⟨coeff r z, by
    apply memℓp_gen
    simp only [ENNReal.toReal_ofNat,Real.rpow_two,coeff_norm_sq hr hr']
    have hg : Summable (fun n : ℕ => (‖z‖^2)^n) :=
      summable_geometric_of_lt_one (sq_nonneg _) (pow_lt_one₀ (norm_nonneg _) hz (by norm_num))
    apply Summable.of_nonneg_of_le _ _ (hg.mul_right (total r))
    · intro n; exact div_nonneg (by positivity) (gamma_pos hr hr' _).le
    · intro n
      rw [div_le_iff₀ (gamma_pos hr hr' n),mul_assoc]
      exact le_mul_of_one_le_right (by positivity) (gamma_lower hr hr' n)⟩

theorem vector_ne {r : ℝ} (hr : 0 < r) (hr' : r < 1) {z : ℂ} (hz : ‖z‖ < 1) : vector hr hr' hz ≠ 0 := by
  intro h
  have h0 := congrArg (fun x : Hardy => x 0) h
  change coeff r z 0 = 0 at h0
  simpa [coeff,gamma] using h0

theorem vector_eigen {r : ℝ} (hr : 0 < r) (hr' : r < 1) {z : ℂ} (hz : ‖z‖ < 1) :
    star (shift hr hr') (vector hr hr' hz) = z • vector hr hr' hz := by
  apply lp.ext
  funext n
  change (shift hr hr').adjoint (vector hr hr' hz) n = z * coeff r z n
  rw [adj_coord]
  change (weight r n : ℂ) * coeff r z (n+1) = _
  rw [coeff,coeff,gamma,Real.sqrt_mul (gamma_pos hr hr' n).le,Complex.ofReal_mul,pow_succ]
  change (weight r n : ℂ) * (z^n * z / (_ * (weight r n:ℂ))) = _
  have hw : (weight r n : ℂ) ≠ 0 := by
    exact_mod_cast (Real.sqrt_pos.mpr (sub_pos.mpr (pow_lt_one₀ hr.le hr' (by omega)))).ne'
  field_simp [hw]


theorem eigen_pow {A : Hardy →L[ℂ] Hardy} {v : Hardy} {z : ℂ} (h : A v = z • v) (n : ℕ) :
    (A^n) v = z^n • v := by
  induction n with
  | zero => simp
  | succ n ih => rw [pow_succ',mul_apply_eq_comp,ih,map_smul,h,smul_smul,pow_succ]

theorem expectation {r : ℝ} (hr : 0 < r) (hr' : r < 1) {z : ℂ} (hz : ‖z‖ < 1) (s : Support) (c : Coeff) :
    let v := vector hr hr' hz
    inner ℂ v (ordered s c (shift hr hr') v) = symbol s c (star z) * inner ℂ v v := by
  dsimp only
  simp only [ordered,symbol,sum_apply,inner_sum,smul_apply,inner_smul_right,Finset.sum_mul,
    star_star,mul_apply_eq_comp]
  apply Finset.sum_congr rfl
  intro p hp
  let T := shift hr hr'
  let v := vector hr hr' hz
  have h : (star T) v = z • v := vector_eigen hr hr' hz
  have hl : inner ℂ v ((T^p.1) ((star T^p.2) v)) =
      inner ℂ (((star T)^p.1) v) (((star T)^p.2) v) := by
    change _ = inner ℂ (((star T)^p.1) v) _
    have he : (star T)^p.1 = (T^p.1).adjoint := (star_pow T p.1).symm
    rw [he,adjoint_inner_left]
  change c p * inner ℂ v ((T^p.1) (((star T)^p.2) v)) = _
  rw [hl,eigen_pow h,eigen_pow h,inner_smul_left,inner_smul_right]
  simp only [map_pow,Complex.star_def]
  ring

theorem lower_open {r : ℝ} (hr : 0 < r) (hr' : r < 1) (s : Support) (c : Coeff) (z : ℂ) (hz : ‖z‖ < 1) :
    ‖symbol s c z‖ ≤ ‖ordered s c (shift hr hr')‖ := by
  have hz' : ‖star z‖ < 1 := by simpa
  let v := vector hr hr' hz'
  let A := ordered s c (shift hr hr')
  have he : inner ℂ v (A v) = symbol s c z * inner ℂ v v := by
    simpa [v,A] using expectation hr hr' hz' s c
  have hv : 0 < ‖v‖ := norm_pos_iff.mpr (vector_ne hr hr' hz')
  have h := (norm_inner_le_norm (𝕜:=ℂ) v (A v)).trans (mul_le_mul_of_nonneg_left (A.le_opNorm v) hv.le)
  rw [he,norm_mul,inner_self_eq_norm_sq_to_K] at h
  simp only [norm_pow, Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (norm_nonneg v)] at h
  change ‖symbol s c z‖ * ‖((‖v‖:ℝ):ℂ)‖^2 ≤ ‖v‖ * (‖A‖ * ‖v‖) at h
  rw [Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (norm_nonneg v)] at h
  change ‖symbol s c z‖ ≤ ‖A‖
  apply (mul_le_mul_iff_left₀ (sq_pos_of_pos hv)).mp
  nlinarith only [h]
end

section
open Filter Set
open scoped Topology
theorem source_action {q : ℝ} (hq : 0 < q) (hq' : q < 1) :
    acts q (shift (sq_pos_of_pos hq) (pow_lt_one₀ hq.le hq' (by norm_num : 2 ≠ 0))) := by
  intro n
  simpa [weight,pow_mul] using shift_e (sq_pos_of_pos hq)
    (pow_lt_one₀ hq.le hq' (by norm_num : 2 ≠ 0)) n

theorem continuous_symbol (s : Support) (c : Coeff) : Continuous (symbol s c) := by
  unfold symbol; fun_prop

theorem lower_closed {r : ℝ} (hr : 0 < r) (hr' : r < 1) (s : Support) (c : Coeff) (z : ℂ) (hz : ‖z‖ ≤ 1) :
    ‖symbol s c z‖ ≤ ‖ordered s c (shift hr hr')‖ := by
  have h : Metric.ball (0:ℂ) 1 ⊆ {z | ‖symbol s c z‖ ≤ ‖ordered s c (shift hr hr')‖} := by
    intro w hw
    exact lower_open hr hr' s c w (by simpa using hw)
  have hc := closure_minimal h (isClosed_le (continuous_symbol s c).norm continuous_const)
  rw [closure_ball (0:ℂ) one_ne_zero] at hc
  exact hc (by simpa using hz)

theorem answer :
    (∀ q : ℝ, 0 < q → q < 1 → ∃! T : Hardy →L[ℂ] Hardy, acts q T) ∧
    (∀ (s : Support) (c : Coeff), ∃ M : ℝ,
      IsGreatest {v | ∃ z : ℂ, ‖z‖ ≤ 1 ∧ v = ‖symbol s c z‖} M ∧
      ∀ T : ℝ → Hardy →L[ℂ] Hardy, (∀ q : ℝ, 0 < q → q < 1 → acts q (T q)) →
        (∀ q : ℝ, 0 < q → q < 1 → M ≤ ‖ordered s c (T q)‖ ∧
          ‖ordered s c (T q)‖ ≤ M+(1-q^2)*cost s c) ∧
        Tendsto (fun q => ‖ordered s c (T q)‖) (𝓝[<] 1) (𝓝 M)) := by
  constructor
  · intro q hq hq'
    exact ⟨_,source_action hq hq',fun A hA => maps_ext fun n => (hA n).trans ((source_action hq hq') n).symm⟩
  · intro s c
    obtain ⟨z,hz,hm⟩ := (isCompact_closedBall (0:ℂ) 1).exists_isMaxOn
      (Metric.nonempty_closedBall.mpr zero_le_one) (continuous_symbol s c).norm.continuousOn
    have hz' : ‖z‖ ≤ 1 := by simpa using hz
    have hmax (w : ℂ) (hw : ‖w‖ ≤ 1) : ‖symbol s c w‖ ≤ ‖symbol s c z‖ := hm (by simpa using hw)
    refine ⟨‖symbol s c z‖, ⟨⟨z,hz',rfl⟩,?_⟩,?_⟩
    · rintro v ⟨w,hw,rfl⟩; exact hmax w hw
    · intro T hT
      have hb (q : ℝ) (hq : 0 < q) (hq' : q < 1) :
          ‖symbol s c z‖ ≤ ‖ordered s c (T q)‖ ∧
          ‖ordered s c (T q)‖ ≤ ‖symbol s c z‖+(1-q^2)*cost s c := by
        have eq := maps_ext (fun n => (hT q hq hq' n).trans ((source_action hq hq') n).symm)
        rw [eq]
        exact ⟨lower_closed _ _ s c z hz', upper_bound _ _ s c (norm_nonneg _) hmax⟩
      refine ⟨hb,?_⟩
      have hlim : Tendsto (fun q : ℝ => ‖symbol s c z‖+(1-q^2)*cost s c) (𝓝[<] 1) (𝓝 ‖symbol s c z‖) := by
        have hc : Continuous (fun q : ℝ => ‖symbol s c z‖+(1-q^2)*cost s c) := by fun_prop
        simpa [ContinuousWithinAt] using hc.continuousAt.continuousWithinAt (x:=1) (s:=Set.Iio 1)
      apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim
      · filter_upwards [Ioo_mem_nhdsLT (zero_lt_one : (0:ℝ)<1)] with q hq using (hb q hq.1 hq.2).1
      · filter_upwards [Ioo_mem_nhdsLT (zero_lt_one : (0:ℝ)<1)] with q hq using (hb q hq.1 hq.2).2
end

section
open ContinuousLinearMap Filter
open scoped Topology InnerProductSpace ENNReal
theorem coe_up {r : ℝ} (hr : 0 < r) (hr' : r < 1) (x : Hardy) :
    ⇑(shift hr hr' x) = up r x := by
  funext n
  have h := (shift hr hr').adjoint_inner_left x (e n)
  cases n with
  | zero => simpa [adj_e_zero,e,lp.inner_single_left,RCLike.inner_apply,up] using h.symm
  | succ n =>
    rw [adj_e_succ,inner_smul_left] at h
    simpa [e,lp.inner_single_left,RCLike.inner_apply,up,Complex.conj_ofReal] using h.symm

theorem coe_pows (A : Hardy →L[ℂ] Hardy) (F : (ℕ → ℂ) → ℕ → ℂ)
    (h : ∀ x : Hardy, ⇑(A x) = F x) (i : ℕ) (x : Hardy) :
    ⇑((A^i) x) = (F^[i]) x := by
  induction i with
  | zero => rfl
  | succ i ih => rw [pow_succ',mul_apply_eq_comp,h,Function.iterate_succ_apply',ih]

theorem coe_ordered {r : ℝ} (hr : 0 < r) (hr' : r < 1) (s : Support) (c : Coeff) (x : Hardy) :
    ⇑(ordered s c (shift hr hr') x) = action r s c x := by
  have hd (v : Hardy) : ⇑(star (shift hr hr') v) = back r v := funext (adj_coord hr hr' v)
  funext n
  rw [ordered,sum_apply]
  simp only [lp.coeFn_sum,Finset.sum_apply,smul_apply,lp.coeFn_smul,Pi.smul_apply,
    smul_eq_mul,action,mul_apply_eq_comp,coe_pows _ _ (coe_up hr hr'),coe_pows _ _ hd]

theorem back_vanish {r : ℝ} {a : ℕ → ℂ} {d : ℕ} (h : ∀ n ≥ d, a n = 0) (j : ℕ) :
    ∀ n ≥ d, ((back r)^[j]) a n = 0 := by
  induction j with
  | zero => exact h
  | succ j ih =>
    intro n hn; rw [Function.iterate_succ_apply']; simp [back,ih _ (by omega : d ≤ n+1)]

theorem up_vanish {r : ℝ} {a : ℕ → ℂ} {d : ℕ} (h : ∀ n ≥ d, a n = 0) (i : ℕ) :
    ∀ n ≥ d+i, ((up r)^[i]) a n = 0 := by
  induction i with
  | zero => simpa using h
  | succ i ih =>
    intro n hn
    cases n with
    | zero => omega
    | succ n => rw [Function.iterate_succ_apply']; simp [up,ih _ (by omega : d+i ≤ n)]

theorem action_vanish {r : ℝ} (s : Support) (c : Coeff) {a : ℕ → ℂ} {d : ℕ}
    (h : ∀ n ≥ d, a n=0) (n : ℕ) (hn : d+s.sup Prod.fst ≤ n) : action r s c a n = 0 := by
  apply Finset.sum_eq_zero
  intro p hp
  have hi : p.1 ≤ s.sup Prod.fst := Finset.le_sup hp
  rw [up_vanish (back_vanish h p.2) p.1 n (by omega),mul_zero]

def input (d : ℕ) (a : ℕ → ℂ) : Hardy := ∑ n ∈ Finset.range d, lp.single 2 n (a n)

theorem coe_input (d : ℕ) (a : ℕ → ℂ) : ⇑(input d a) = clip d a := by
  induction d with
  | zero => funext n; simp [input,clip]
  | succ d ih =>
    funext n
    have hs : input (d+1) a = input d a + lp.single 2 d (a d) := Finset.sum_range_succ _ _
    rw [hs]
    change input d a n + (lp.single (E:=fun _ : ℕ => ℂ) 2 d (a d)) n = _
    rw [ih]
    by_cases he : n=d
    · subst d; simp [clip,lp.single_apply_self]
    · rw [lp.single_apply_ne _ _ _ he,add_zero]
      have hh : n < d+1 ↔ n < d := by omega
      simp only [clip,hh]

theorem finite_energy {x : Hardy} {d : ℕ} (h : ∀ n ≥ d, x n = 0) : ‖x‖^2 = energy d x := by
  have he := lp.norm_rpow_eq_tsum (p:=2) (by norm_num) x
  simp only [ENNReal.toReal_ofNat,Real.rpow_two] at he
  refine he.trans (tsum_eq_sum ?_)
  intro n hn
  simp [h n (by simpa using hn)]

theorem input_energy (d : ℕ) (a : ℕ → ℂ) : ‖input d a‖^2 = energy d a := by
  rw [finite_energy (d:=d) (by intro n hn; rw [coe_input]; simp [clip,not_lt.mpr hn]),coe_input]
  apply Finset.sum_congr rfl
  intro i hi
  simp [clip,Finset.mem_range.mp hi]

theorem output_energy {r : ℝ} (hr : 0 < r) (hr' : r < 1) (s : Support) (c : Coeff) (d : ℕ) (a : ℕ → ℂ) :
    ‖ordered s c (shift hr hr') (input d a)‖^2 =
      energy (d+s.sup Prod.fst) (action r s c (clip d a)) := by
  rw [finite_energy (d:=d+s.sup Prod.fst) (by
    intro n hn; rw [coe_ordered,coe_input]; exact action_vanish s c
      (fun k hk => by simp [clip,not_lt.mpr hk]) _ hn), coe_ordered,coe_input]

/-- The least singular-value bound for every finite rectangular section
is exactly the infinite-dimensional operator norm. -/
theorem finite_norm {r : ℝ} (hr : 0 < r) (hr' : r < 1) (s : Support) (c : Coeff) :
    IsLeast {B : ℝ | 0 ≤ B ∧ ∀ (d : ℕ) (a : ℕ → ℂ),
      energy (d+s.sup Prod.fst) (action r s c (clip d a)) ≤ B^2 * energy d a}
      ‖ordered s c (shift hr hr')‖ := by
  let A := ordered s c (shift hr hr')
  refine ⟨⟨norm_nonneg _,?_⟩,?_⟩
  · intro d a
    rw [← output_energy hr hr' s c d a,← input_energy d a,← mul_pow]
    exact pow_le_pow_left₀ (norm_nonneg _) (A.le_opNorm _) 2
  · rintro B ⟨hb,h⟩
    apply ContinuousLinearMap.opNorm_le_bound _ hb
    intro x
    have hh (d : ℕ) : ‖A (input d x)‖ ≤ B * ‖input d x‖ := by
      have h' := h d x
      rw [← output_energy hr hr', ← input_energy, ← mul_pow] at h'
      exact (sq_le_sq₀ (norm_nonneg _) (mul_nonneg hb (norm_nonneg _))).mp h'
    have hx : Tendsto (fun d => input d x) atTop (𝓝 x) :=
      (lp.hasSum_single (by norm_num : (2:ℝ≥0∞) ≠ ⊤) x).comp tendsto_finset_range
    exact le_of_tendsto_of_tendsto' (A.continuous.continuousAt.tendsto.comp hx |>.norm)
      (hx.norm.const_mul B) hh
end

section
open Set Filter
open scoped Topology
theorem full :
    ((∀ q : ℝ, 0 < q → q < 1 → ∃! T : Hardy →L[ℂ] Hardy, acts q T) ∧
    (∀ (s : Support) (c : Coeff), ∃ M : ℝ,
      IsGreatest {v | ∃ z : ℂ, ‖z‖ ≤ 1 ∧ v = ‖symbol s c z‖} M ∧
      ∀ T : ℝ → Hardy →L[ℂ] Hardy, (∀ q : ℝ, 0 < q → q < 1 → acts q (T q)) →
        (∀ q : ℝ, 0 < q → q < 1 → M ≤ ‖ordered s c (T q)‖ ∧
          ‖ordered s c (T q)‖ ≤ M+(1-q^2)*cost s c) ∧
        Tendsto (fun q => ‖ordered s c (T q)‖) (𝓝[<] 1) (𝓝 M))) ∧
    (∀ (q : ℝ) (T : Hardy →L[ℂ] Hardy), 0 < q → q < 1 → acts q T →
      ∀ (s : Support) (c : Coeff),
      IsLeast {B : ℝ | 0 ≤ B ∧ ∀ (d : ℕ) (a : ℕ → ℂ),
        energy (d+s.sup Prod.fst) (action (q^2) s c (clip d a)) ≤ B^2 * energy d a} ‖ordered s c T‖) := by
  refine ⟨answer,?_⟩
  intro q T hq hq' hT s c
  have eq := maps_ext (fun n => (hT n).trans ((source_action hq hq') n).symm)
  rw [eq]
  exact finite_norm _ _ s c
end

end OMA.S_mo_343660

theorem OMA.solution : type_of% @OMA.S_mo_343660.main := OMA.S_mo_343660.full
