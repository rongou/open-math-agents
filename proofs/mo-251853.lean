import OMAStatements.S_mo_251853

/- Crux. For every g : ℍ → ℂ satisfying IsQuinaryTheta g,
   as n : ℕ tends to infinity, with yₙ = 1 / 25ⁿ, we have
   (g(1/5 + i yₙ) - g(-1/5 + i yₙ)) / 3125ⁿ → 0.
   Split the lattice modulo 5 and pair r with 2r. The Gaussian masses
   of the two classes agree to leading order by the parallelogram identity. -/

open OMA.S_mo_251853 UpperHalfPlane Filter Topology
open scoped Manifold MatrixGroups ModularForm Real
noncomputable section
namespace CuspPair

abbrev L := Fin 5 → ℤ
abbrev R := Fin 5 → ZMod 5
abbrev Form := QuadraticForm ℝ (Fin 5 → ℝ)

def liftR (r : R) : L := fun i => ((r i).val : ℤ)
def red (x : L) : R := fun i => (x i : ZMod 5)
def vec (x : L) : Fin 5 → ℝ := fun i => (x i : ℝ)

lemma decomp (x : L) : ∃ u : L, x = 5 • u + liftR (red x) := by
  have h : ∀ i, (5 : ℤ) ∣ x i - liftR (red x) i := by
    intro i
    apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ 5).mp
    simp [red, liftR]
  choose u hu using h
  refine ⟨u, ?_⟩
  funext i
  change x i = 5 • (u i) + liftR (red x) i
  simp only [nsmul_eq_mul, Nat.cast_ofNat]
  linarith [hu i]

@[simp] lemma red_add_five (x r : L) : red (5 • x + r) = red r := by
  funext i
  simp [red, nsmul_eq_mul, show (5 : ZMod 5) = 0 by decide]

@[simp] lemma red_liftR (r : R) : red (liftR r) = r := by
  funext i
  simp [red, liftR]

def splitL : L × R ≃ L :=
  Equiv.ofBijective (fun p => 5 • p.1 + liftR p.2) (by
    constructor
    · rintro ⟨x,r⟩ ⟨y,s⟩ h
      change 5 • x + liftR r = 5 • y + liftR s at h
      have h' := congrArg red h
      simp only [red_add_five, red_liftR] at h'
      subst s
      have he := add_right_cancel h
      have : x = y := by
        funext i
        have hh := congrFun he i
        simp only [Pi.smul_apply, nsmul_eq_mul, Nat.cast_ofNat] at hh
        omega
      rw [this]
    · intro x
      obtain ⟨u,hu⟩ := decomp x
      exact ⟨(u,red x), hu.symm⟩)

def twice : R ≃ R :=
  { toFun := fun r i => 2 * r i
    invFun := fun r i => 3 * r i
    left_inv := by
      intro r
      funext i
      exact (show ∀ a : ZMod 5, 3 * (2 * a) = a by decide) (r i)
    right_inv := by
      intro r
      funext i
      exact (show ∀ a : ZMod 5, 2 * (3 * a) = a by decide) (r i) }

lemma red_twice (r : R) : red (2 • liftR r) = twice r := by
  funext i
  change ((2 • liftR r i : ℤ) : ZMod 5) = 2 * r i
  simp [liftR, nsmul_eq_mul]

@[simp] lemma vec_add (x y : L) : vec (x+y) = vec x + vec y := by
  funext i
  simp [vec]

@[simp] lemma vec_sub (x y : L) : vec (x-y) = vec x - vec y := by
  funext i
  simp [vec]

@[simp] lemma vec_neg (x : L) : vec (-x) = -vec x := by
  funext i
  simp [vec]

@[simp] lemma vec_smul (n : ℕ) (x : L) : vec (n • x) = (n : ℝ) • vec x := by
  funext i
  simp [vec, nsmul_eq_mul]

def W (Q : Form) (y : ℝ) (x : L) : ℝ :=
  Real.exp (-2 * π * y * Q (vec x))

def mass (Q : Form) (y : ℝ) (r : L) : ℝ :=
  ∑' x : L, W Q y (5 • x + r)

def total (Q : Form) (y : ℝ) : ℝ := ∑' x : L, W Q y x

lemma W_pos (Q : Form) (y : ℝ) (x : L) : 0 < W Q y x := Real.exp_pos _

lemma mass_nn (Q : Form) (y : ℝ) (r : L) : 0 ≤ mass Q y r :=
  tsum_nonneg fun _ => (W_pos ..).le

lemma mass_period (Q : Form) (y : ℝ) (r : L) :
    mass Q y r = mass Q y (liftR (red r)) := by
  obtain ⟨u,hu⟩ := decomp r
  unfold mass
  rw [← (Equiv.addRight u).tsum_eq (fun x : L => W Q y (5 • x + liftR (red r)))]
  apply tsum_congr
  intro x
  simp only [Equiv.coe_addRight, smul_add, add_assoc, ← hu]

lemma parallelogram (Q : Form) (x r : L) :
    Q (vec (x+r)) + Q (vec (x-r)) = 2 * Q (vec x) + 2 * Q (vec r) := by
  have h := map_neg (Q.polarBilin (vec x)) (vec r)
  change Q (vec x + -vec r) - Q (vec x) - Q (-vec r) =
    -(Q (vec x + vec r) - Q (vec x) - Q (vec r)) at h
  rw [Q.map_neg] at h
  rw [vec_add, vec_sub, sub_eq_add_neg]
  linarith

lemma weight_pair (Q : Form) (y : ℝ) (x r : L) :
    2 * W Q y r * W Q y x ≤ W Q y (x+r) + W Q y (x-r) := by
  have h : W Q y (x+r) * W Q y (x-r) = (W Q y r * W Q y x)^2 := by
    unfold W
    rw [← Real.exp_add, ← Real.exp_add, sq, ← Real.exp_add]
    congr 1
    linear_combination -2 * π * y * parallelogram Q x r
  have hp := mul_pos (W_pos Q y r) (W_pos Q y x)
  have ha := W_pos Q y (x+r)
  have hb := W_pos Q y (x-r)
  apply le_of_sq_le_sq _ (add_nonneg ha.le hb.le)
  nlinarith only [h, sq_nonneg (W Q y (x+r) - W Q y (x-r))]

lemma mass_summable {Q : Form} {y : ℝ} (h : Summable (W Q y)) (r : L) :
    Summable fun x : L => W Q y (5 • x + r) := by
  apply h.comp_injective (i := fun x : L => 5 • x + r)
  intro a b he
  change 5 • a + r = 5 • b + r at he
  have hh := add_right_cancel he
  funext i
  have hi := congrFun hh i
  simp only [Pi.smul_apply, nsmul_eq_mul, Nat.cast_ofNat] at hi
  omega

lemma mass_pair {Q : Form} {y : ℝ} (h : Summable (W Q y)) (x r : L) :
    2 * W Q y r * mass Q y x ≤ mass Q y (x+r) + mass Q y (x-r) := by
  unfold mass
  rw [← tsum_mul_left, ← (mass_summable h (x+r)).tsum_add (mass_summable h (x-r))]
  refine Summable.tsum_le_tsum ?_ ((mass_summable h x).mul_left _)
    ((mass_summable h (x+r)).add (mass_summable h (x-r)))
  intro u
  change 2 * W Q y r * W Q y (5 • u + x) ≤
    W Q y (5 • u + (x + r)) + W Q y (5 • u + (x - r))
  rw [← add_assoc, ← add_sub_assoc]
  exact weight_pair Q y (5 • u + x) r

lemma mass_zero (Q : Form) (y : ℝ) : mass Q y 0 = total Q (25*y) := by
  unfold mass total
  apply tsum_congr
  intro x
  simp only [W, add_zero, vec_smul, QuadraticMap.map_smul, smul_eq_mul]
  push_cast
  ring_nf

lemma split_series {E : Type} [NormedAddCommGroup E] [CompleteSpace E]
    {f : L → E} (h : Summable f) :
    ∑' x, f x = ∑ r : R, ∑' u : L, f (5 • u + liftR r) := by
  let e := (Equiv.prodComm R L).trans splitL
  rw [← e.tsum_eq f]
  have hh : Summable (fun p : R × L => f (e p)) := e.summable_iff.mpr h
  rw [hh.tsum_prod, tsum_fintype]
  rfl

lemma card_R : Fintype.card R = 3125 := by
  simp [R, Fintype.card_fun, ZMod.card]

lemma total_split {Q : Form} {y : ℝ} (h : Summable (W Q y)) :
    total Q y = ∑ r : R, mass Q y (liftR r) := split_series h

def cost (Q : Form) (r : R) : ℝ := 2 * π * Q (vec (liftR r))

lemma uniform_cost (Q : Form) (hQ : Q.PosDef) :
    ∃ C : ℝ, 0 < C ∧ ∀ (y : ℝ), 0 < y → ∀ r : R, 1 - C * y ≤ W Q y (liftR r) := by
  obtain ⟨r, _, hr⟩ := Finset.exists_max_image Finset.univ (cost Q) Finset.univ_nonempty
  have hn : 0 ≤ cost Q r :=
    mul_nonneg (by positivity) (hQ.nonneg _)
  refine ⟨cost Q r + 1, by linarith, ?_⟩
  intro y hy s
  have hs := mul_le_mul_of_nonneg_right (hr s (Finset.mem_univ _)) hy.le
  unfold W
  apply le_trans _ (Real.add_one_le_exp _)
  unfold cost at *
  linarith

lemma mass_est {Q : Form} {y C : ℝ} (hy : 0 < y) (hC : 0 < C)
    (h : Summable (W Q y)) (hs : C*y ≤ 1/4)
    (hw : ∀ r : R, 1-C*y ≤ W Q y (liftR r)) :
    total Q y ≤ 6250 * total Q (25*y) ∧
    ∀ r : R, |mass Q y (liftR r) - total Q (25*y)| ≤ 4*C*y*total Q (25*y) := by
  obtain ⟨s, _, hmax⟩ := Finset.exists_max_image Finset.univ
    (fun r : R => mass Q y (liftR r)) Finset.univ_nonempty
  let M := mass Q y (liftR s)
  have hm (r : L) : mass Q y r ≤ M := by
    rw [mass_period Q y r]
    exact hmax _ (Finset.mem_univ _)
  have hM : 0 ≤ M := mass_nn ..
  have low (r : L) : (1-2*C*y)*M ≤ mass Q y r := by
    let t := red (r - liftR s)
    have ht : mass Q y (liftR s + liftR t) = mass Q y r := by
      rw [mass_period Q y (liftR s + liftR t), mass_period Q y r]
      have hr : red (liftR s + liftR t) = red r := by
        obtain ⟨u,hu⟩ := decomp (r - liftR s)
        have hh : r = 5 • u + (liftR s + liftR t) := by
          change r - liftR s = 5 • u + liftR t at hu
          rw [sub_eq_iff_eq_add.mp hu]
          abel
        exact (red_add_five u _).symm.trans (congrArg red hh.symm)
      rw [hr]
    have hh := mass_pair h (liftR s) (liftR t)
    rw [ht] at hh
    have hh' := mul_le_mul_of_nonneg_right (hw t) hM
    change 2 * W Q y (liftR t) * M ≤ _ at hh
    linarith [hm (liftR s - liftR t)]
  have h0 := low 0
  have h1 := hm 0
  rw [mass_zero] at h0 h1
  have h2 : M ≤ 2 * total Q (25*y) := by
    linarith [mul_le_mul_of_nonneg_right hs hM]
  constructor
  · rw [total_split h]
    calc
      _ ≤ ∑ _r : R, M := Finset.sum_le_sum fun i _ => hm (liftR i)
      _ = 3125 * M := by simp [card_R]
      _ ≤ _ := by linarith
  · intro r
    have he := mul_le_mul_of_nonneg_left h2 (show 0 ≤ C*y by positivity)
    exact abs_le.mpr ⟨by linarith [low (liftR r)], by linarith [hm (liftR r)]⟩

def height (n : ℕ) : ℝ := (1/25 : ℝ)^n
lemma height_pos (n : ℕ) : 0 < height n := by unfold height; positivity
lemma height_lim : Tendsto height atTop (𝓝 0) :=
  tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)

lemma small_cost (C : ℝ) : ∀ᶠ n in atTop, C * height n ≤ 1/4 := by
  have h : Tendsto (fun n => C * height n) atTop (𝓝 0) := by
    simpa using height_lim.const_mul C
  exact h.eventually (ge_mem_nhds (by norm_num))

lemma geometric_limit (u : ℕ → ℝ) (hu : ∀ n, 0 ≤ u n)
    (h : ∀ᶠ n in atTop, u (n+1) ≤ u n * (1/2)) : Tendsto u atTop (𝓝 0) := by
  obtain ⟨N,hN⟩ := eventually_atTop.1 h
  rw [← tendsto_add_atTop_iff_nat N]
  have hb (n : ℕ) : u (n+N) ≤ u N * (1/2)^n := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [pow_succ, ← mul_assoc, Nat.succ_add]
      exact (hN (n+N) (by omega)).trans (mul_le_mul_of_nonneg_right ih (by norm_num))
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    (h := fun n => u N * (1/2)^n) ?_ (fun n => hu _) hb
  simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one
    (show (0 : ℝ) ≤ 1/2 by norm_num) (by norm_num)).const_mul (u N)

lemma total_nn (Q : Form) (y : ℝ) : 0 ≤ total Q y := tsum_nonneg fun _ => (W_pos ..).le

lemma mass_limit (Q : Form) (hQ : Q.PosDef) (hs : ∀ n, Summable (W Q (height n))) (r : R) :
    Tendsto (fun n : ℕ =>
      (mass Q (height n) (liftR r) - total Q (25 * height n)) / 3125^n)
      atTop (𝓝 0) := by
  obtain ⟨C,hC,hw⟩ := uniform_cost Q hQ
  let u (n : ℕ) := height n * total Q (25 * height n) / 3125^n
  have hu : Tendsto u atTop (𝓝 0) := by
    apply geometric_limit
    · intro n
      exact div_nonneg (mul_nonneg (height_pos n).le (total_nn ..)) (by positivity)
    filter_upwards [small_cost C] with n hn
    have hb := (mass_est (height_pos n) hC (hs n) hn (hw _ (height_pos n))).1
    have he : height (n+1) = height n / 25 := by unfold height; rw [pow_succ]; ring
    have hy : 25 * height (n+1) = height n := by rw [he]; ring
    unfold u
    rw [hy, he, pow_succ]
    have h' := mul_le_mul_of_nonneg_left hb (height_pos n).le
    have h'' := mul_nonneg (height_pos n).le (total_nn Q (25 * height n))
    field_simp
    rw [mul_comm (height n) 25]
    linarith only [h',h'']
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  have hlim : Tendsto (fun n => 4*C*u n) atTop (𝓝 0) := by simpa using hu.const_mul (4*C)
  refine squeeze_zero' (.of_forall fun _ => norm_nonneg _) ?_ hlim
  filter_upwards [small_cost C] with n hn
  have he := (mass_est (height_pos n) hC (hs n) hn (hw _ (height_pos n))).2 r
  rw [Real.norm_eq_abs, abs_div, abs_of_pos (by positivity : (0 : ℝ) < 3125^n)]
  apply le_trans (div_le_div_of_nonneg_right he (by positivity : (0 : ℝ) ≤ 3125^n))
  unfold u
  exact le_of_eq (by ring)

def phase (Q : Form) (a : ℤ) (x : L) : ℂ :=
  Complex.exp (2 * (π : ℂ) * Complex.I * (Q (vec x) : ℂ) * (a / 5 : ℂ))

def IntegralQ (Q : Form) : Prop := ∀ x : L, ∃ m : ℤ, Q (vec x) = m

lemma phase_period (Q : Form) (hi : IntegralQ Q) (a : ℤ) (x r : L) :
    phase Q a (5 • x + r) = phase Q a r := by
  obtain ⟨m,hm⟩ := hi x
  obtain ⟨k,hk⟩ := hi r
  obtain ⟨j,hj⟩ := hi (x + r)
  rw [vec_add] at hj
  have he : Q (vec (5 • x + r)) =
      (k : ℝ) + 5 * (5 * m + (j : ℝ) - m - k) := by
    rw [vec_add, vec_smul, QuadraticMap.map_add Q _ _, Q.polar_smul_left,
      Q.map_smul, QuadraticMap.polar, smul_eq_mul, smul_eq_mul, hj, hm, hk]
    push_cast
    ring
  apply Complex.exp_eq_exp_iff_exists_int.mpr
  refine ⟨(5 * m + j - m - k) * a, ?_⟩
  rw [he,hk]
  push_cast
  ring

lemma phase_reduce (Q : Form) (hi : IntegralQ Q) (a : ℤ) (x : L) :
    phase Q a x = phase Q a (liftR (red x)) := by
  obtain ⟨u,hu⟩ := decomp x
  exact (congrArg (phase Q a) hu).trans (phase_period Q hi a u _)

lemma phase_twice (Q : Form) (hi : IntegralQ Q) (a : ℤ) (r : R) :
    phase Q a (liftR (twice r)) = phase Q (-a) (liftR r) := by
  rw [← red_twice, ← phase_reduce Q hi]
  obtain ⟨m,hm⟩ := hi (liftR r)
  apply Complex.exp_eq_exp_iff_exists_int.mpr
  refine ⟨m * a, ?_⟩
  rw [vec_smul, Q.map_smul, smul_eq_mul, hm]
  push_cast
  ring

def point (a : ℤ) (n : ℕ) : ℍ :=
  ⟨(a : ℂ) / 5 + (height n : ℂ) * Complex.I, by
    simpa [Complex.div_im] using height_pos n⟩

def term (Q : Form) (z : ℍ) (x : L) :=
  Complex.exp (2 * (π : ℂ) * Complex.I * (Q (vec x) : ℂ) * (z : ℂ))

lemma term_point (Q : Form) (a : ℤ) (n : ℕ) (x : L) :
    term Q (point a n) x = phase Q a x * (W Q (height n) x : ℂ) := by
  unfold term phase W point
  rw [Complex.ofReal_exp, ← Complex.exp_add]
  congr 1
  change _ * ((a : ℂ) / 5 + (height n : ℂ) * Complex.I) = _
  push_cast
  linear_combination 2 * (π : ℂ) * (Q (vec x) : ℂ) * (height n : ℂ) * Complex.I_sq

lemma w_summable (Q : Form) (g : ℍ → ℂ) (hg : ∀ z, HasSum (term Q z) (g z)) (n : ℕ) :
    Summable (W Q (height n)) := by
  have h := (hg (point 0 n)).summable.norm
  apply h.congr
  intro x
  rw [term_point, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (W_pos ..)]
  simp [phase]

lemma value_formula (Q : Form) (hi : IntegralQ Q) (g : ℍ → ℂ)
    (hg : ∀ z, HasSum (term Q z) (g z)) (a : ℤ) (n : ℕ) :
    g (point a n) = ∑ r : R, phase Q a (liftR r) * (mass Q (height n) (liftR r) : ℂ) := by
  rw [← (hg (point a n)).tsum_eq, split_series (hg (point a n)).summable]
  apply Finset.sum_congr rfl
  intro r _
  unfold mass
  rw [Complex.ofReal_tsum, ← tsum_mul_left]
  apply tsum_congr
  intro x
  rw [term_point, phase_period Q hi]

def agrees (g : ℍ → ℂ) : Prop :=
  Tendsto (fun n : ℕ => (g (point 1 n) - g (point (-1) n)) / 3125^n) atTop (𝓝 0)

lemma quinary_agrees {g : ℍ → ℂ} (hg : IsQuinaryTheta g) : agrees g := by
  obtain ⟨Q,hQ,hi,hg⟩ := hg
  change IntegralQ Q at hi
  change ∀ z, HasSum (term Q z) (g z) at hg
  let M (r : R) (n : ℕ) :=
    (mass Q (height n) (liftR r) - total Q (25 * height n)) / 3125^n
  have hm (r : R) : Tendsto (M r) atTop (𝓝 0) :=
    mass_limit Q hQ (w_summable Q g hg) r
  let F (r : R) (n : ℕ) :=
    phase Q 1 (liftR (twice r)) * ((M (twice r) n : ℂ) - (M r n : ℂ))
  have hf (r : R) : Tendsto (F r) atTop (𝓝 0) := by
    have h := ((Complex.continuous_ofReal.continuousAt.tendsto.comp (hm (twice r))).sub
      (Complex.continuous_ofReal.continuousAt.tendsto.comp (hm r))).const_mul
        (phase Q 1 (liftR (twice r)))
    simpa [F, Function.comp_def] using h
  have ht : Tendsto (fun n => ∑ r : R, F r n) atTop (𝓝 0) := by
    simpa using (tendsto_finsetSum (f := F) (a := fun _ => (0 : ℂ)) Finset.univ
      (fun r _ => hf r))
  apply ht.congr'
  filter_upwards with n
  rw [value_formula Q hi g hg 1, value_formula Q hi g hg (-1),
    ← twice.sum_comp (fun r => phase Q 1 (liftR r) * (mass Q (height n) (liftR r) : ℂ)),
    ← Finset.sum_sub_distrib, Finset.sum_div]
  apply Finset.sum_congr rfl
  intro r _
  unfold F M
  rw [phase_twice Q hi]
  push_cast
  ring

lemma span_agrees {g : ℍ → ℂ}
    (h : g ∈ Submodule.span ℂ {f : ℍ → ℂ | IsQuinaryTheta f}) : agrees g := by
  induction h using Submodule.span_induction with
  | mem x hx => exact quinary_agrees hx
  | zero => simp [agrees, tendsto_const_nhds]
  | add x y _ _ hx hy =>
    unfold agrees at *
    have h := hx.add hy
    rw [add_zero] at h
    apply h.congr'
    filter_upwards with n
    simp only [Pi.add_apply]
    ring
  | smul c x _ hx =>
    unfold agrees at *
    have h := hx.const_mul c
    rw [mul_zero] at h
    apply h.congr'
    filter_upwards with n
    simp only [Pi.smul_apply, smul_eq_mul]
    ring

open EisensteinSeries ModularForm

def shift (z : ℍ) : ℍ := (1/5 : ℝ) +ᵥ z
def theta (z : ℍ) : ℂ := jacobiTheta (2 * (z : ℂ))
def diffE (z : ℍ) : ℂ := E2 (shift z) - E2 z
def witness (z : ℍ) : ℂ := theta z * diffE z

lemma coe_shift (z : ℍ) : (shift z : ℂ) = 1/5 + (z : ℂ) := by
  simp [shift, coe_vadd]

lemma shift_diff : MDiff (E2 ∘ shift) := by
  rw [UpperHalfPlane.mdifferentiable_iff]
  let t : ℂ → ℂ := fun z => 1/5 + z
  have hd : Differentiable ℂ t := by unfold t; fun_prop
  have ht : Set.MapsTo t {z : ℂ | 0 < z.im} {z : ℂ | 0 < z.im} := by
    intro z hz
    simpa [t, Complex.div_im] using hz
  refine ((UpperHalfPlane.mdifferentiable_iff.mp E2_mdifferentiable).comp
    hd.differentiableOn ht).congr ?_
  intro z hz
  simp only [Function.comp_apply]
  congr 1
  apply UpperHalfPlane.ext
  rw [coe_shift, ofComplex_apply_of_im_pos hz, ofComplex_apply_of_im_pos (ht hz)]

lemma theta_diff : MDiff theta := by
  intro z
  have h : 0 < (2 * (z : ℂ)).im := by
    simpa using mul_pos (by norm_num : (0 : ℝ) < 2) z.im_pos
  have hd : MDiff (fun w : ℍ => 2 * (w : ℂ)) :=
    (mdifferentiable_const (c := (2 : ℂ))).mul mdifferentiable_coe
  exact (differentiableAt_jacobiTheta h).mdifferentiableAt.comp z (hd z)

lemma witness_diff : MDiff witness :=
  theta_diff.mul (shift_diff.sub E2_mdifferentiable)

lemma den (γ : SL(2, ℤ)) (z : ℍ) :
    denom γ z = γ 1 0 * (z : ℂ) + γ 1 1 := by simp [denom]

lemma numer (γ : SL(2, ℤ)) (z : ℍ) :
    num γ z = γ 0 0 * (z : ℂ) + γ 0 1 := by simp [num]

lemma det_rel (γ : SL(2, ℤ)) : γ 0 0 * γ 1 1 - γ 0 1 * γ 1 0 = 1 := by
  simpa only [Matrix.det_fin_two] using γ.property

lemma div100 {m : ℤ} (hm : (m : ZMod 100) = 0) : ∃ k : ℤ, m = 100*k := by
  exact (ZMod.intCast_zmod_eq_zero_iff_dvd m 100).mp hm

lemma shift_matrix (γ : SL(2, ℤ)) (hγ : γ ∈ CongruenceSubgroup.Gamma1 100) :
    ∃ δ : SL(2, ℤ), δ 1 0 = γ 1 0 ∧ ∀ z : ℍ,
      denom δ (shift z) = denom γ z ∧
      num δ (shift z) = num γ z + denom γ z / 5 := by
  obtain ⟨ha,hd,hc⟩ := (CongruenceSubgroup.Gamma1_mem _ _).mp hγ
  obtain ⟨k,hk⟩ := div100 hc
  obtain ⟨l,hl⟩ := div100 (m := γ 1 1 - γ 0 0) (by rw [Int.cast_sub,hd,ha,sub_self])
  let δ : SL(2, ℤ) := ⟨!![γ 0 0 + 20*k, γ 0 1 + 20*l - 4*k; γ 1 0, γ 1 1 - 20*k], by
    rw [Matrix.det_fin_two]
    change (γ 0 0 + 20*k)*(γ 1 1 - 20*k) - (γ 0 1 + 20*l - 4*k)*γ 1 0 = 1
    have hh := det_rel γ
    rw [hk] at hh ⊢
    linear_combination hh + 20*k*hl⟩
  refine ⟨δ, rfl, fun z => ?_⟩
  have hk' : (γ 1 0 : ℂ) = 100 * k := by exact_mod_cast hk
  have hl' : (γ 1 1 : ℂ) - γ 0 0 = 100 * l := by exact_mod_cast hl
  simp only [den, numer, coe_shift]
  change (γ 1 0 : ℂ) * _ + ((γ 1 1 - 20*k : ℤ) : ℂ) = _ ∧
    ((γ 0 0 + 20*k : ℤ) : ℂ) * _ + ((γ 0 1 + 20*l - 4*k : ℤ) : ℂ) = _
  push_cast
  rw [hk']
  constructor
  · ring
  · linear_combination -hl' / 5

lemma E2_trans (γ : SL(2, ℤ)) (z : ℍ) :
    E2 (γ • z) = (E2 z - 1 / (2 * riemannZeta 2) * (2 * π * Complex.I * γ 1 0 / denom γ z))
      * denom γ z ^ 2 := by
  have h := congrFun (E2_slash_action γ) z
  rw [SL_slash_apply, zpow_neg, zpow_ofNat, Pi.sub_apply, Pi.smul_apply, smul_eq_mul] at h
  rw [← div_eq_mul_inv] at h
  exact (div_eq_iff (pow_ne_zero 2 (denom_ne_zero γ z))).mp h


lemma moeb (γ : SL(2, ℤ)) (z : ℍ) : ((γ • z : ℍ) : ℂ) = num γ z / denom γ z := by
  rw [specialLinearGroup_apply]
  rfl

lemma diffE_trans (γ : SL(2, ℤ)) (hγ : γ ∈ CongruenceSubgroup.Gamma1 100) (z : ℍ) :
    diffE (γ • z) = diffE z * denom γ z ^ 2 := by
  obtain ⟨δ,hc,ht⟩ := shift_matrix γ hγ
  have he : shift (γ • z) = δ • shift z := by
    apply UpperHalfPlane.ext
    rw [coe_shift, moeb, moeb, (ht z).1, (ht z).2]
    have hn := denom_ne_zero γ z
    field_simp
    ring
  unfold diffE
  rw [he, E2_trans δ, E2_trans γ, hc, (ht z).1]
  ring

lemma witness_trans : ∃ N : ℕ, 0 < N ∧
    ∀ γ ∈ CongruenceSubgroup.Gamma1 (4 * N), ∀ z : ℍ,
      witness (γ • z) * theta z = witness z * theta (γ • z) * denom γ z ^ 2 := by
  refine ⟨25, by norm_num, ?_⟩
  intro γ hγ z
  unfold witness
  rw [diffE_trans γ hγ]
  ring

lemma height_ne (n : ℕ) : (height n : ℂ) ≠ 0 :=
  Complex.ofReal_ne_zero.mpr (height_pos n).ne'

lemma height_c : Tendsto (fun n => (height n : ℂ)) atTop (𝓝 0) := by
  simpa [Function.comp_def] using (Complex.continuous_ofReal.tendsto 0).comp height_lim

lemma height_inv : Tendsto (fun n => (height n)⁻¹) atTop atTop := by
  have ht := tendsto_pow_atTop_atTop_of_one_lt (show (1 : ℝ) < 25 by norm_num)
  simpa [height, one_div, inv_pow] using ht

lemma theta_inf {u : ℕ → ℂ} (h : Tendsto (fun n => (u n).im) atTop atTop) :
    Tendsto (fun n => jacobiTheta (u n)) atTop (𝓝 1) := by
  have ht : Tendsto (fun n => Real.exp (-π * (u n).im)) atTop (𝓝 0) := by
    simpa only [Function.comp_def, neg_mul] using
      Real.tendsto_exp_neg_atTop_nhds_zero.comp (h.const_mul_atTop Real.pi_pos)
  have hb : Tendsto (fun n => 2 / (1 - Real.exp (-π * (u n).im)) *
      Real.exp (-π * (u n).im)) atTop (𝓝 0) := by
    simpa using ((tendsto_const_nhds (x := (2 : ℝ))).div
      ((tendsto_const_nhds (x := (1 : ℝ))).sub ht) (by norm_num)).mul ht
  rw [← tendsto_sub_nhds_zero_iff, tendsto_zero_iff_norm_tendsto_zero]
  apply squeeze_zero' (.of_forall fun _ => norm_nonneg _) _ hb
  filter_upwards [h.eventually (eventually_gt_atTop 0)] with n hn
  exact norm_jacobiTheta_sub_one_le hn

lemma theta_S_sq (z : ℂ) (hz : 0 < z.im) :
    jacobiTheta (-1/z)^2 = (-Complex.I*z) * jacobiTheta z ^ 2 := by
  have h := jacobiTheta_S_smul (⟨z,hz⟩ : ℍ)
  rw [modular_S_smul] at h
  change jacobiTheta ((-z)⁻¹) = (-Complex.I*z) ^ (1/2 : ℂ) * jacobiTheta z at h
  rw [neg_div, one_div, ← inv_neg, h, mul_pow, ← Complex.cpow_mul_nat]
  norm_num

lemma neginv_im {z : ℂ} (hz : 0 < z.im) : 0 < (-1/z).im := by
  have hn : z ≠ 0 := by rintro rfl; simp at hz
  rw [Complex.div_im]
  simpa [neg_div] using div_pos hz (Complex.normSq_pos.mpr hn)

lemma real_shift_period (a : ℤ) (ha : a = 1 ∨ a = -1) (z : ℂ) :
    jacobiTheta (z + 2 * a) = jacobiTheta z := by
  rcases ha with rfl|rfl
  · simpa [add_comm] using jacobiTheta_two_add z
  · have h := jacobiTheta_two_add (z + 2 * ((-1 : ℤ) : ℂ))
    rw [show 2 + (z + 2 * ((-1 : ℤ) : ℂ)) = z by push_cast; ring] at h
    exact h.symm

lemma theta_at_point (a : ℤ) (ha : a = 1 ∨ a = -1) (n : ℕ) :
    (height n : ℂ) * theta (point a n)^2 =
      jacobiTheta ((2 * a * (2 * (point a n : ℂ)) - 1) / (10 * Complex.I * height n)) ^ 2 / 10 := by
  let u := 2 * (point a n : ℂ)
  let v := -1 / u + 2*a
  let w := -1 / v + 2*(-a : ℤ)
  have hu : 0 < u.im := by
    simpa [u] using mul_pos (by norm_num : (0 : ℝ) < 2) (point a n).im_pos
  have hv : 0 < v.im := by simpa [v] using neginv_im hu
  have hw : 0 < w.im := by simpa [w] using neginv_im hv
  have hu' : u ≠ 0 := fun h => by simp [h] at hu
  have hv' : v ≠ 0 := fun h => by simp [h] at hv
  have h1 : u*v = 2*a*u - 1 := by
    unfold v
    field_simp
    ring
  have h2 : u*v*w = -(10 * Complex.I * height n) := by
    calc
      u*v*w = -u - 2*a*(u*v) := by
        unfold w
        push_cast
        field_simp
        ring
      _ = _ := by
        rw [h1]
        change -(2 * ((a : ℂ)/5 + height n * Complex.I)) -
          2*a*(2*a*(2 * ((a : ℂ)/5 + height n * Complex.I)) - 1) = _
        rcases ha with rfl|rfl <;> push_cast <;> ring
  have harg : (2*a*u - 1) / (10 * Complex.I * height n) = -1/w := by
    rw [← h1, ← neg_eq_iff_eq_neg.mpr h2]
    have hw' : w ≠ 0 := fun h => by simp [h] at hw
    field_simp
  have h3 : jacobiTheta w = jacobiTheta (-1/v) :=
    real_shift_period (-a) (by omega) _
  have h4 : jacobiTheta v = jacobiTheta (-1/u) := real_shift_period a ha _
  change (height n : ℂ) * jacobiTheta u ^ 2 = jacobiTheta ((2*a*u-1)/(10*Complex.I*height n))^2/10
  rw [harg, theta_S_sq w hw, h3, theta_S_sq v hv, h4, theta_S_sq u hu]
  calc
    _ = Complex.I * (u*v*w) * jacobiTheta u ^ 2 / 10 := by
      rw [h2]
      linear_combination (height n : ℂ) * jacobiTheta u ^ 2 * Complex.I_sq
    _ = _ := by
      linear_combination Complex.I*u*v*w*jacobiTheta u^2/10 * Complex.I_sq

lemma theta_point_limit (a : ℤ) (ha : a = 1 ∨ a = -1) :
    Tendsto (fun n => (height n : ℂ) * theta (point a n)^2) atTop (𝓝 (1/10)) := by
  let u (n : ℕ) := (2 * a * (2 * (point a n : ℂ)) - 1) / (10 * Complex.I * height n)
  have hu : Tendsto (fun n => (u n).im) atTop atTop := by
    apply (height_inv.const_mul_atTop (show (0 : ℝ) < 1/50 by norm_num)).congr'
    filter_upwards with n
    have h : u n = ((4 * (a : ℝ) / 10 : ℝ) : ℂ) +
        (((1/50 : ℝ) * (height n)⁻¹ : ℝ) : ℂ) * Complex.I := by
      have hn := height_ne n
      unfold u
      change (2*a*(2*((a : ℂ)/5 + height n * Complex.I))-1)/(10 * Complex.I * height n) = _
      push_cast
      field_simp
      rcases ha with rfl|rfl <;> norm_num <;> ring_nf <;> norm_num <;> ring
    rw [h]
    simp
  have ht := ((theta_inf hu).pow 2).div_const 10
  rw [one_pow] at ht
  exact ht.congr' (.of_forall fun n => (theta_at_point a ha n).symm)

def qv (z : ℍ) := Complex.exp (2 * (π : ℂ) * Complex.I * (z : ℂ))

lemma qv_norm (z : ℍ) : ‖qv z‖ = Real.exp (-(2*π*z.im)) := by
  unfold qv
  rw [Complex.norm_exp]
  congr 1
  simp
  <;> ring

lemma E2_inf {u : ℕ → ℍ} (h : Tendsto (fun n => (u n).im) atTop atTop) :
    Tendsto (fun n => E2 (u n)) atTop (𝓝 1) := by
  let c (m : ℕ) : ℂ :=
    if m = 0 then 1 else -24 * (ArithmeticFunction.sigma 1 m : ℂ)
  let f (z : ℍ) (m : ℕ) := c m * qv z ^ m
  have hf (z : ℍ) : HasSum (f z) (E2 z) := hasSum_qExpansion_E2 z
  have ht : Tendsto (fun n => qv (u n)) atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    simp only [qv_norm]
    exact Real.tendsto_exp_neg_atTop_nhds_zero.comp
      (h.const_mul_atTop (show 0 < 2*π by positivity))
  have hb : ∀ᶠ n in atTop, ∀ m, ‖f (u n) m‖ ≤ ‖f (u 0) m‖ := by
    filter_upwards [h.eventually (eventually_ge_atTop (u 0).im)] with n hn m
    simp only [f, norm_mul, norm_pow]
    apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
    apply pow_le_pow_left₀ (norm_nonneg _)
    rw [qv_norm, qv_norm, Real.exp_le_exp, neg_le_neg_iff]
    exact mul_le_mul_of_nonneg_left hn (by positivity)
  have hs := tendsto_tsum_of_dominated_convergence (f := fun n => f (u n))
    (g := fun m => c m * (0 : ℂ)^m) (hf (u 0)).summable.norm
    (fun m => (ht.pow m).const_mul (c m)) hb
  have he : ∑' m, c m * (0 : ℂ)^m = 1 := by
    rw [tsum_eq_single 0]
    · simp [c]
    · intro m hm
      simp [zero_pow hm]
  rw [he] at hs
  exact hs.congr' (.of_forall fun n => (hf (u n)).tsum_eq)

lemma im_moeb (γ : SL(2, ℤ)) (z : ℍ) :
    (γ • z).im = z.im / Complex.normSq (denom γ z) := by
  change ((γ : GL (Fin 2) ℝ) • z).im = _
  rw [im_smul_eq_div_normSq]
  simp

lemma den_recip (γ : SL(2, ℤ)) (z : ℍ) :
    (γ 0 0 - γ 1 0 * ((γ • z : ℍ) : ℂ)) * denom γ z = 1 := by
  have hn := denom_ne_zero γ z
  rw [moeb, sub_mul, mul_assoc, div_mul_cancel₀ _ hn, den, numer]
  have hd : (γ 0 0 : ℂ) * γ 1 1 - γ 0 1 * γ 1 0 = 1 := by exact_mod_cast det_rel γ
  linear_combination hd

lemma E2_point_limit (a : ℤ) (γ : SL(2, ℤ))
    (ha : γ 1 0 * a = 5 * γ 0 0) (hc : γ 1 0 ≠ 0) :
    Tendsto (fun n => (height n : ℂ)^2 * E2 (point a n)) atTop
      (𝓝 (-1 / (γ 1 0 : ℂ)^2)) := by
  let u (n : ℕ) := γ⁻¹ • point a n
  have hu (n) : γ • u n = point a n := smul_inv_smul γ _
  have hc' : (γ 1 0 : ℂ) ≠ 0 := by exact_mod_cast hc
  have hd (n) : (denom γ (u n))⁻¹ = -(γ 1 0 : ℂ) * Complex.I * height n := by
    have h := den_recip γ (u n)
    rw [hu] at h
    have h' : (γ 1 0 : ℂ) * a = 5 * γ 0 0 := by exact_mod_cast ha
    rw [inv_eq_of_mul_eq_one_left h]
    change (γ 0 0 : ℂ) - γ 1 0 * (a / 5 + height n * Complex.I : ℂ) = _
    linear_combination -h' / 5
  have hi : Tendsto (fun n => (u n).im) atTop atTop := by
    have hr : (γ 1 0 : ℝ) ≠ 0 := by exact_mod_cast hc
    apply (height_inv.const_mul_atTop (show (0 : ℝ) < 1 / (γ 1 0 : ℝ)^2 by positivity)).congr'
    filter_upwards with n
    have h := im_moeb γ (u n)
    rw [hu, div_eq_mul_inv, ← Complex.normSq_inv, hd] at h
    have hp : (point a n).im = height n := by simp [point, Complex.div_im]
    rw [hp, Complex.normSq_mul, Complex.normSq_mul, Complex.normSq_neg,
      Complex.normSq_I, Complex.normSq_ofReal, ← Complex.ofReal_intCast, Complex.normSq_ofReal] at h
    have hn := height_pos n
    field_simp
    apply mul_left_cancel₀ hn.ne'
    linear_combination h
  have ht := E2_inf hi
  have h1 : Tendsto (fun n => (denom γ (u n))⁻¹) atTop (𝓝 0) := by
    simp_rw [hd]
    simpa using height_c.const_mul (-(γ 1 0 : ℂ) * Complex.I)
  let A : ℂ := 1 / (2 * riemannZeta 2)
  let B : ℂ := 2 * π * Complex.I * γ 1 0
  have h2 := (ht.sub ((h1.const_mul B).const_mul A)).mul_const (-1 / (γ 1 0 : ℂ)^2)
  simp only [mul_zero, sub_zero, one_mul] at h2
  apply h2.congr'
  filter_upwards with n
  have hn := height_ne n
  have hd' := congrArg Inv.inv (hd n)
  rw [inv_inv] at hd'
  have hs : (height n : ℂ)^2 * (denom γ (u n))^2 = -1 / (γ 1 0 : ℂ)^2 := by
    rw [hd', inv_pow, mul_pow, mul_pow, Complex.I_sq]
    field_simp
    <;> ring
  rw [← hu n, E2_trans γ (u n), ← hs]
  unfold A B
  simp only [div_eq_mul_inv]
  ring

lemma shift_point (a : ℤ) (n : ℕ) : shift (point a n) = point (a+1) n := by
  apply UpperHalfPlane.ext
  rw [coe_shift]
  change (1/5 : ℂ) + (a/5 + height n * Complex.I) =
    ((a+1 : ℤ) : ℂ) / 5 + height n * Complex.I
  push_cast
  ring

lemma limit_one (a : ℤ) (ha : a = 1 ∨ a = -1) :
    Tendsto (fun n => (height n : ℂ)^2 * E2 (point a n)) atTop (𝓝 (-1 / 25)) := by
  let γ : SL(2, ℤ) := ⟨!![a, 0; 5, a], by
    rcases ha with rfl | rfl <;> norm_num [Matrix.det_fin_two]⟩
  have h := E2_point_limit a γ (by rfl) (by change (5 : ℤ) ≠ 0; decide)
  change Tendsto _ _ (𝓝 (-1 / ((5 : ℤ) : ℂ)^2)) at h
  norm_num at h ⊢
  exact h

lemma limit_two :
    Tendsto (fun n => (height n : ℂ)^2 * E2 (point 2 n)) atTop (𝓝 (-1 / 25)) := by
  let γ : SL(2, ℤ) := ⟨!![2, 1; 5, 3], by norm_num [Matrix.det_fin_two]⟩
  have h := E2_point_limit 2 γ (by norm_num [γ]) (by norm_num [γ])
  change Tendsto _ _ (𝓝 (-1 / ((5 : ℤ) : ℂ)^2)) at h
  norm_num at h ⊢
  exact h

lemma limit_zero :
    Tendsto (fun n => (height n : ℂ)^2 * E2 (point 0 n)) atTop (𝓝 (-1)) := by
  let γ : SL(2, ℤ) := ⟨!![0, -1; 1, 0], by norm_num [Matrix.det_fin_two]⟩
  have h := E2_point_limit 0 γ (by norm_num [γ]) (by norm_num [γ])
  change Tendsto _ _ (𝓝 (-1 / ((1 : ℤ) : ℂ)^2)) at h
  norm_num at h ⊢
  exact h

lemma witness_limit (a : ℤ) (ha : a = 1 ∨ a = -1) (b : ℂ)
    (hb : Tendsto (fun n => (height n : ℂ)^2 * E2 (point (a+1) n)) atTop (𝓝 b)) :
    Tendsto (fun n => (witness (point a n) / (3125 : ℂ)^n)^2) atTop
      (𝓝 (1/10 * (b - -1/25)^2)) := by
  apply ((theta_point_limit a ha).mul ((hb.sub (limit_one a ha)).pow 2)).congr'
  filter_upwards with n
  have hy : (height n : ℂ)^5 = 1 / ((3125 : ℂ)^n)^2 := by
    unfold height
    push_cast
    calc
      ((1/25 : ℂ)^n)^5 = ((1/25 : ℂ)^5)^n := by rw [← pow_mul, mul_comm, pow_mul]
      _ = (1/(3125 : ℂ)^2)^n := by norm_num
      _ = _ := by rw [div_pow, one_pow, ← pow_mul, mul_comm, pow_mul]
  unfold witness diffE
  rw [shift_point]
  calc
    _ = (height n : ℂ)^5 *
        (theta (point a n) * (E2 (point (a+1) n) - E2 (point a n)))^2 := by ring
    _ = _ := by rw [hy, div_pow]; ring

lemma witness_separates : ¬ agrees witness := by
  intro he
  have h1 := witness_limit 1 (.inl rfl) (-1/25) (by simpa using limit_two)
  have h2 := witness_limit (-1) (.inr rfl) (-1) (by simpa using limit_zero)
  rw [sub_self, zero_pow (by decide : 2 ≠ 0), mul_zero] at h1
  have ht : Tendsto (fun n => witness (point 1 n) / (3125 : ℂ)^n) atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    have h := (Real.continuous_sqrt.tendsto _).comp h1.norm
    simpa only [Function.comp_def, norm_pow, Real.sqrt_sq (norm_nonneg _), norm_zero, Real.sqrt_zero] using h
  unfold agrees at he
  have ht' : Tendsto (fun n => witness (point (-1) n) / (3125 : ℂ)^n) atTop (𝓝 0) := by
    have h := ht.sub he
    rw [sub_zero] at h
    apply h.congr'
    filter_upwards with n
    ring
  have hh := tendsto_nhds_unique h2 (ht'.pow 2)
  norm_num at hh

lemma primitive_column (a b : ℤ) (h : ¬ (a = 0 ∧ b = 0)) :
    ∃ (δ : SL(2, ℤ)) (d : ℤ), d ≠ 0 ∧ d * δ 0 0 = a ∧ d * δ 1 0 = b := by
  let d : ℤ := Int.gcd a b
  have hd : d ≠ 0 := by simpa [d, Int.gcd_eq_zero_iff] using h
  obtain ⟨p,hp⟩ : ∃ p, a = d * p := Int.gcd_dvd_left a b
  obtain ⟨q,hq⟩ : ∃ q, b = d * q := Int.gcd_dvd_right a b
  have hg : d = a * Int.gcdA a b + b * Int.gcdB a b := Int.gcd_eq_gcd_ab a b
  let δ : SL(2, ℤ) := ⟨!![p, -Int.gcdB a b; q, Int.gcdA a b], by
    rw [Matrix.det_fin_two]
    change p * Int.gcdA a b - -Int.gcdB a b * q = 1
    apply mul_left_cancel₀ hd
    linear_combination -hg - Int.gcdA a b * hp - Int.gcdB a b * hq⟩
  exact ⟨δ,d,hd,hp.symm,hq.symm⟩

lemma cusp_matrix (γ : SL(2, ℤ)) :
    ∃ (δ : SL(2, ℤ)) (k : ℝ), k ≠ 0 ∧
    (k : ℂ) * δ 1 0 = γ 1 0 ∧
    (k : ℂ) * δ 0 0 = γ 0 0 + (γ 1 0 : ℂ)/5 := by
  have h : ¬ (5 * γ 0 0 + γ 1 0 = 0 ∧ 5 * γ 1 0 = 0) := by
    rintro ⟨h1,h2⟩
    have hc : γ 1 0 = 0 := by omega
    have ha : γ 0 0 = 0 := by omega
    have hd := det_rel γ
    simp [hc,ha] at hd
  obtain ⟨δ,d,hd,hp,hq⟩ := primitive_column _ _ h
  refine ⟨δ,(d:ℝ)/5, by simp [hd], ?_, ?_⟩
  · push_cast
    have hq' : (d:ℂ)*δ 1 0 = 5 * γ 1 0 := by exact_mod_cast hq
    linear_combination hq'/5
  · push_cast
    have hp' : (d:ℂ)*δ 0 0 = 5 * γ 0 0 + γ 1 0 := by exact_mod_cast hp
    linear_combination hp'/5

lemma change_cusp (γ : SL(2, ℤ)) :
    ∃ (k : ℝ) (u : ℍ → ℍ), k ≠ 0 ∧ ∀ z : ℍ,
      (u z).im = k^2 * z.im ∧
      diffE (γ • z) = ((k : ℂ)^2 * E2 (u z) - E2 z) * denom γ z ^ 2 := by
  obtain ⟨δ,k,hk,hc,ha⟩ := cusp_matrix γ
  let u (z : ℍ) := δ⁻¹ • shift (γ • z)
  refine ⟨k,u,hk,fun z => ?_⟩
  have hu : δ • u z = shift (γ • z) := smul_inv_smul δ _
  have hd : denom δ (u z) = (k : ℂ) * denom γ z := by
    have h := den_recip δ (u z)
    rw [hu, coe_shift] at h
    have h' : ((δ 0 0 : ℂ) - δ 1 0 * (1 / 5 + ((γ • z : ℍ) : ℂ))) * (k : ℂ) =
        γ 0 0 - γ 1 0 * ((γ • z : ℍ) : ℂ) := by
      linear_combination ha - (1/5 + ((γ • z : ℍ) : ℂ))*hc
    rw [← inv_eq_of_mul_eq_one_right h]
    symm
    apply (inv_eq_of_mul_eq_one_right _).symm
    rw [← mul_assoc,h']
    exact den_recip γ z
  constructor
  · have hi := im_moeb δ (u z)
    have hz : (shift (γ • z)).im = (γ • z).im := by simp [shift]
    rw [hu, hz, im_moeb γ, hd, Complex.normSq_mul, Complex.normSq_ofReal] at hi
    have hn := Complex.normSq_pos.mpr (denom_ne_zero γ z)
    field_simp at hi
    linarith
  · unfold diffE
    rw [← hu, E2_trans δ (u z), E2_trans γ z, hd, ← hc]
    have hn := denom_ne_zero γ z
    have hk' : (k : ℂ) ≠ 0 := by exact_mod_cast hk
    have hs : (2 * (π : ℂ) * Complex.I * δ 1 0 / (k * denom γ z)) *
        ((k : ℂ) * denom γ z)^2 =
        (2 * (π : ℂ) * Complex.I * ((k : ℂ) * δ 1 0) / denom γ z) * denom γ z ^ 2 := by
      field_simp
      <;> ring
    linear_combination -(1/(2 * riemannZeta 2))*hs

lemma diffE_growth (γ : SL(2, ℤ)) : ∃ M A : ℝ, ∀ z : ℍ, A ≤ z.im →
    ‖diffE (γ • z)‖ ≤ M * ‖denom γ z‖^2 := by
  obtain ⟨k,u,hk,hu⟩ := change_cusp γ
  obtain ⟨M,A,h⟩ := isBoundedAtImInfty_iff.mp isBoundedAtImInfty_E2
  refine ⟨‖(k : ℂ)^2‖ * M + M, max A (A / k^2), fun z hz => ?_⟩
  have hi : A ≤ (u z).im := by
    rw [(hu z).1, mul_comm]
    exact (div_le_iff₀ (by positivity : 0 < k^2)).mp (le_of_max_le_right hz)
  rw [(hu z).2, norm_mul, norm_pow]
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  apply (norm_sub_le ..).trans
  rw [norm_mul]
  exact add_le_add (mul_le_mul_of_nonneg_left (h _ hi) (norm_nonneg _))
    (h z (le_of_max_le_left hz))

open ModularGroup

def half (z : ℍ) := jacobiTheta ((z : ℂ) / 2)
def jt (z : ℂ) (n : ℤ) := Complex.exp (π * Complex.I * (n : ℂ)^2 * z)

lemma jt_sum (z : ℍ) : HasSum (jt ((z : ℂ)/2)) (half z) := by
  have h : 0 < ((z : ℂ) / 2).im := by simpa using z.im_pos
  unfold jt
  simpa [half, jacobiTheta₂_term, ← jacobiTheta_eq_jacobiTheta₂]
    using hasSum_jacobiTheta₂_term 0 h

lemma half_T (z : ℍ) :
    half (T • z) = Complex.I * half z + (1 - Complex.I) * theta z := by
  let f := fun n : ℤ => jt ((↑(T • z) : ℂ)/2) n - Complex.I * jt ((z : ℂ)/2) n
  let g := fun n : ℤ => (1 - Complex.I) * jt (2 * (z : ℂ)) n
  have ht : ((T • z : ℍ) : ℂ) = 1 + (z : ℂ) := by rw [modular_T_smul, coe_vadd, Complex.ofReal_one]
  have he (n : ℤ) : f (2*n) = g n := by
    have hp : jt ((↑(T • z) : ℂ)/2) (2*n) = jt (2 * (z : ℂ)) n := by
      unfold jt
      rw [ht]
      apply Complex.exp_eq_exp_iff_exists_int.mpr
      exact ⟨n^2, by push_cast; ring⟩
    have hq : jt ((z : ℂ)/2) (2*n) = jt (2 * (z : ℂ)) n := by
      unfold jt
      congr 1
      push_cast
      ring
    unfold f g
    rw [hp,hq]
    ring
  have ho (n : ℤ) : f (2*n+1) = 0 := by
    unfold f jt
    rw [ht, sub_eq_zero]
    nth_rw 2 [← Complex.exp_pi_div_two_mul_I]
    rw [← Complex.exp_add]
    apply Complex.exp_eq_exp_iff_exists_int.mpr
    exact ⟨n^2+n, by push_cast; ring⟩
  have hs : ∑' n, f n = ∑' n, g n := by
    apply tsum_eq_tsum_of_ne_zero_bij (fun n => 2 * n.val)
    · intro m n h
      exact Subtype.ext (mul_left_cancel₀ (by norm_num : (2:ℤ) ≠ 0) h)
    · intro n hn
      change f n ≠ 0 at hn
      rcases Int.even_or_odd n with ⟨k,rfl⟩|⟨k,rfl⟩
      · rw [← two_mul] at hn ⊢
        exact ⟨⟨k, by change g k ≠ 0; rwa [← he]⟩, rfl⟩
      · exact (hn (ho k)).elim
    · intro n
      exact he _
  have h := ((jt_sum (T • z)).sub ((jt_sum z).mul_left Complex.I)).tsum_eq
  change ∑' n, f n = half (T • z) - Complex.I * half z at h
  rw [hs, show (∑' n, g n) = (1 - Complex.I) * theta z by unfold g; rw [tsum_mul_left]; rfl] at h
  linear_combination -h

def energy (z : ℍ) := ‖theta z‖^2 + ‖half z‖^2

lemma energy_T (z : ℍ) :
    energy (T • z) ≤ 10 * energy z ∧ energy z ≤ 10 * energy (T • z) := by
  have he : theta (T • z) = theta z := by
    unfold theta
    rw [modular_T_smul, coe_vadd, Complex.ofReal_one, mul_add, mul_one, jacobiTheta_two_add]
  have hn : ‖1 - Complex.I‖ ≤ 2 := by
    simpa [one_add_one_eq_two] using (norm_sub_le (1:ℂ) Complex.I)
  have hh : ‖half (T • z)‖ ≤ ‖half z‖ + 2 * ‖theta z‖ := by
    rw [half_T]
    apply (norm_add_le ..).trans
    rw [norm_mul, norm_mul, Complex.norm_I, one_mul]
    gcongr
  have hh' : ‖half z‖ ≤ ‖half (T • z)‖ + 2 * ‖theta z‖ := by
    have h := norm_sub_le (half (T • z)) ((1 - Complex.I) * theta z)
    rw [show half (T • z) - (1 - Complex.I) * theta z = Complex.I * half z by rw [half_T]; ring,
      norm_mul, norm_mul, Complex.norm_I, one_mul] at h
    exact h.trans (by gcongr)
  unfold energy
  rw [he]
  constructor
  · nlinarith [pow_le_pow_left₀ (norm_nonneg _) hh 2, sq_nonneg (‖half z‖ - 2 * ‖theta z‖)]
  · nlinarith [pow_le_pow_left₀ (norm_nonneg _) hh' 2,
      sq_nonneg (‖half (T • z)‖ - 2 * ‖theta z‖)]

lemma energy_S (z : ℍ) : energy (S • z) ≤ 10 * ‖(z:ℂ)‖ * energy z := by
  have hn : (z : ℂ) ≠ 0 := by
    intro h
    have := z.im_pos
    change 0 < (z : ℂ).im at this
    simp [h] at this
  have ha := congrArg norm (theta_S_sq ((z : ℂ)/2) (by simpa using z.im_pos))
  have hb := congrArg norm (theta_S_sq (2*(z : ℂ))
    (by simpa using mul_pos (by norm_num : (0:ℝ)<2) z.im_pos))
  have hs : ((S • z : ℍ) : ℂ) = (-(z:ℂ))⁻¹ := by rw [modular_S_smul]
  change ‖jacobiTheta (2 * (↑(S • z) : ℂ))‖^2 + ‖jacobiTheta ((↑(S • z) : ℂ)/2)‖^2 ≤ _
  rw [hs, show 2 * (-(z:ℂ))⁻¹ = -1/((z:ℂ)/2) by field_simp,
    show (-(z:ℂ))⁻¹ / 2 = -1/(2*(z:ℂ)) by field_simp]
  simp only [norm_pow, norm_mul, norm_neg, Complex.norm_I, one_mul, norm_div,
    Complex.norm_ofNat] at ha hb
  rw [ha,hb]
  unfold energy theta half
  have h := norm_nonneg (z:ℂ)
  nlinarith [mul_nonneg h (sq_nonneg ‖jacobiTheta (2 * (z:ℂ))‖),
    mul_nonneg h (sq_nonneg ‖jacobiTheta ((z:ℂ)/2)‖)]

lemma den_mul (g γ : SL(2, ℤ)) (z : ℍ) :
    denom (g * γ : SL(2, ℤ)) z = denom g (γ • z : ℍ) * denom γ z := by
  rw [den g, moeb, add_mul, mul_assoc, div_mul_cancel₀ _ (denom_ne_zero γ z)]
  rw [den (g * γ), den γ, numer γ]
  simp [Matrix.mul_apply, Fin.sum_univ_two]
  <;> ring

lemma energy_step (g : SL(2, ℤ)) (hg : g ∈ ({S,T} : Set SL(2, ℤ)) ∨
    g⁻¹ ∈ ({S,T} : Set SL(2, ℤ))) (z : ℍ) :
    energy (g • z) ≤ 10 * ‖denom g z‖ * energy z := by
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff, inv_eq_iff_eq_inv] at hg
  rcases hg with (rfl|rfl)|(rfl|rfl)
  · rw [den]
    change energy (S • z) ≤ 10 * ‖((1 : ℤ):ℂ)*z + ((0 : ℤ):ℂ)‖ * _
    simpa using energy_S z
  · rw [den]
    change energy (T • z) ≤ 10 * ‖((0 : ℤ):ℂ)*z + ((1 : ℤ):ℂ)‖ * _
    simpa using (energy_T z).1
  · have he : S⁻¹ • z = S • z := by
      apply UpperHalfPlane.ext
      rw [moeb,moeb,den,den,numer,numer]
      change (((0:ℤ):ℂ)*z + ((1:ℤ):ℂ)) / (((-1:ℤ):ℂ)*z + ((0:ℤ):ℂ)) =
        (((0:ℤ):ℂ)*z + ((-1:ℤ):ℂ)) / (((1:ℤ):ℂ)*z + ((0:ℤ):ℂ))
      simp [neg_div]
    rw [he,den]
    change energy (S • z) ≤ 10 * ‖((-1 : ℤ):ℂ)*z + ((0 : ℤ):ℂ)‖ * _
    simpa using energy_S z
  · rw [den]
    change energy (T⁻¹ • z) ≤ 10 * ‖((0 : ℤ):ℂ)*z + ((1 : ℤ):ℂ)‖ * _
    simpa using (energy_T (T⁻¹ • z)).2

lemma energy_prod (g γ : SL(2, ℤ)) (hg : g ∈ ({S,T} : Set SL(2, ℤ)) ∨
    g⁻¹ ∈ ({S,T} : Set SL(2, ℤ)))
    (hh : ∃ M : ℝ, ∀ z : ℍ, energy (γ • z) ≤ M * ‖denom γ z‖ * energy z) :
    ∃ M : ℝ, ∀ z : ℍ, energy ((g*γ) • z) ≤ M * ‖denom (g*γ : SL(2, ℤ)) z‖ * energy z := by
  obtain ⟨M,hM⟩ := hh
  refine ⟨10*M, fun z => ?_⟩
  rw [mul_smul, den_mul, norm_mul]
  apply (energy_step g hg _).trans
  apply (mul_le_mul_of_nonneg_left (hM z) (by positivity :
    0 ≤ 10 * ‖denom g (γ • z : ℍ)‖)).trans
  exact le_of_eq (by ring)

lemma energy_growth (γ : SL(2, ℤ)) :
    ∃ M : ℝ, ∀ z : ℍ, energy (γ • z) ≤ M * ‖denom γ z‖ * energy z := by
  have hm : γ ∈ Subgroup.closure {S,T} := by simp [SpecialLinearGroup.SL2Z_generators]
  induction hm using Subgroup.closure_induction_left with
  | one =>
    refine ⟨1,fun z => ?_⟩
    simp [denom]
  | mul_left g hg γ _ ih => exact energy_prod g γ (.inl hg) ih
  | inv_mul_cancel g hg γ _ ih => exact energy_prod g⁻¹ γ (.inr (by simpa using hg)) ih

lemma energy_inf : ∃ A : ℝ, ∀ z : ℍ, A ≤ z.im → energy z ≤ 3 := by
  by_contra! h
  choose z hz he using fun n : ℕ => h (n : ℝ)
  have ht : Tendsto (fun n => (z n).im) atTop atTop :=
    tendsto_atTop_mono hz tendsto_natCast_atTop_atTop
  have ha : Tendsto (fun n => theta (z n)) atTop (𝓝 1) := by
    apply theta_inf (u := fun n => 2 * (z n : ℂ))
    simpa using ht.const_mul_atTop (show (0:ℝ) < 2 by norm_num)
  have hb : Tendsto (fun n => half (z n)) atTop (𝓝 1) := by
    apply theta_inf (u := fun n => (z n : ℂ) / 2)
    simpa [div_eq_mul_inv,mul_comm] using ht.const_mul_atTop
      (show (0:ℝ) < (2:ℝ)⁻¹ by norm_num)
  have hl : Tendsto (fun n => energy (z n)) atTop (𝓝 2) := by
    simpa [energy, one_add_one_eq_two] using (ha.norm.pow 2).add (hb.norm.pow 2)
  obtain ⟨n,hn⟩ := (hl.eventually (gt_mem_nhds (by norm_num : (2:ℝ) < 3))).exists
  exact (he n).not_ge (le_of_lt hn)

lemma witness_bounded (γ : SL(2, ℤ)) :
    IsBoundedAtImInfty ((fun z : ℍ => witness z ^ 2) ∣[(5 : ℤ)] γ) := by
  obtain ⟨A,hA⟩ := energy_inf
  obtain ⟨M,hM⟩ := energy_growth γ
  obtain ⟨B,C,hB⟩ := diffE_growth γ
  apply isBoundedAtImInfty_iff.mpr
  refine ⟨|M| * 3 * B^2, max A C, fun z hz => ?_⟩
  have hθ : ‖theta (γ • z)‖^2 ≤ |M| * ‖denom γ z‖ * 3 := by
    have he : 0 ≤ energy z := by unfold energy; positivity
    apply (le_add_of_nonneg_right (sq_nonneg ‖half (γ • z)‖)).trans
    apply (hM z).trans
    exact mul_le_mul (mul_le_mul_of_nonneg_right (le_abs_self M) (norm_nonneg _))
      (hA z (le_of_max_le_left hz)) he (by positivity)
  have hd := pow_le_pow_left₀ (norm_nonneg _) (hB z (le_of_max_le_right hz)) 2
  rw [SL_slash_apply,zpow_neg,zpow_ofNat,norm_mul,norm_inv,norm_pow,norm_pow]
  have hn := norm_pos_iff.mpr (denom_ne_zero γ z)
  rw [← div_eq_mul_inv, div_le_iff₀ (by positivity : 0 < ‖denom γ z‖ ^ 5)]
  unfold witness
  rw [norm_mul,mul_pow]
  apply (mul_le_mul hθ hd (sq_nonneg _) (by positivity)).trans
  exact le_of_eq (by ring)

end CuspPair

open CuspPair in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_251853.main) := by
  intro h
  exact witness_separates (span_agrees (h witness ⟨witness_diff, witness_trans, witness_bounded⟩))
