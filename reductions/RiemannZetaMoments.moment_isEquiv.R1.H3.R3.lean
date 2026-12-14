import OMAReductions.R_RiemannZetaMoments_moment_isEquiv_R1

-- Reduction RiemannZetaMoments.moment_isEquiv.R1.H3.R3 of step RiemannZetaMoments.moment_isEquiv.R1.H3
-- Credit: @zainhash

/-!
# Higher moments from signed series over equal and unequal products

On each interval [j,j+1] use the Dirichlet polynomial of length 4j.
In H1 the function P is its cumulative 2k-th power integral starting
at height 2, expanded into finite trigonometric sums. The analytic
comparison and positive lower bound can be studied independently of
the arithmetic of H3 and H4.

H2 is a quadrature lemma for general nonnegative monotone numerators.
In logarithmic coordinates, replacing P(2^x) and its normalizer by
their values at floor(2^x) makes the sum of the two trailing integrals
piecewise affine. The series measures its increments. A sandwich using
monotonicity allows removal of the floors.

H3 concerns the diagonal. This can be studied by parametrizing pairs
of equal products with a k by k matrix and estimating harmonic sums.
H4 is the remaining arithmetic question about unequal products. It asks
only for convergence of signed partial sums in their given order. No
value of the sum, absolute convergence or growth rate is specified.

For the inversion, suppose a nondecreasing primitive U has increments
X(t) = U(t) − U(t−a), Y(t) = U(t) − U(t−b) and X+Y tends to C.
Along a sequence where X approaches its limsup M, both predecessors
X(t−a), X(t−b) approach M since their sum approaches 2M. Iterate
finitely and compare ma ≤ nb to obtain mM ≤ n(C−M). Taking n = ceil(ma/b)
gives bM ≤ a(C−M). Interchanging a and b now gives individual limits.
With a = 1 and b = log 3 / log 2, subtracting translates gives intervals
of arbitrarily small positive length. One-sided slow decrease recovers
the value of the integrand.
-/

open Real Set Filter Topology MeasureTheory RiemannZetaMoments

namespace OMA.R_RiemannZetaMoments_moment_isEquiv_R1_H3_R3

/-- Comparison to a nonnegative increasing trigonometric prefix. -/
def H1 : Prop :=
  ∀ k : ℕ, 3 ≤ k →
    let P (T : ℝ) :=
      ∑ j ∈ Finset.Ico 2 (⌊T⌋₊+1),
        let S := Fintype.piFinset fun _ : Fin k => Finset.Icc 1 ⌈4*(j:ℝ)⌉₊
        let b := min ((j:ℝ)+1) T
        ∑ z ∈ S ×ˢ S,
          let m := ∏ i, z.1 i
          let n := ∏ i, z.2 i
          let v := log n - log m
          (√(m:ℝ))⁻¹ * (√(n:ℝ))⁻¹ *
            (if v = 0 then b-j else (sin (v*b)-sin (v*j))/v)
    Monotone P ∧ (∀ T, 0 ≤ P T) ∧
    (∃ a : ℝ, 0 < a ∧ ∀ᶠ T in atTop, a*(T*log T^(k^2)) ≤ P T) ∧
    Tendsto (fun T => T*moment k T / P T) atTop (𝓝 1)

/-- Integer samples of an arbitrary monotone numerator and two real windows. -/
def H2 : Prop :=
  ∀ (P : ℝ → ℝ) (d : ℕ), Monotone P → (∀ T, 0 ≤ P T) →
    let Q (j : ℕ) := P j / ((j:ℝ)*log j^d)
    let F (x : ℝ) := P (exp (x*log 2)) / (exp (x*log 2) * (x*log 2)^d)
    (∃ c : ℝ, Tendsto (fun n : ℕ => ∑ j ∈ Finset.Ico 16 n,
      (log ((j:ℝ)+1)-log j)*(2*Q j - Q (j/2) - Q (j/3))) atTop (𝓝 c)) →
    ∃ A : ℝ, Tendsto (fun t => (∫ x in t-1..t, F x) +
      (∫ x in t-log 3/log 2..t, F x)) atTop (𝓝 A)

/-- Ordinary convergence of the diagonal series, involving only equal products. -/
def H3 : Prop :=
  ∀ k : ℕ, 3 ≤ k →
    let D (T : ℝ) :=
      ∑ j ∈ Finset.Ico 2 (⌊T⌋₊+1),
        let S := Fintype.piFinset fun _ : Fin k => Finset.Icc 1 ⌈4*(j:ℝ)⌉₊
        let b := min ((j:ℝ)+1) T
        (∑ z ∈ (S ×ˢ S).filter (fun z => (∏ i, z.1 i) = ∏ i, z.2 i),
          ((∏ i, z.1 i:ℕ):ℝ)⁻¹) * (b-j)
    let Q (j : ℕ) := D j / ((j:ℝ)*log j^(k^2))
    ∃ c : ℝ, Tendsto (fun n : ℕ => ∑ j ∈ Finset.Ico 16 n,
      (log ((j:ℝ)+1)-log j)*(2*Q j - Q (j/2) - Q (j/3))) atTop (𝓝 c)

/-- Ordinary convergence of the signed series over unequal products. -/
def H4 : Prop :=
  ∀ k : ℕ, 3 ≤ k →
    let E (T : ℝ) :=
      ∑ j ∈ Finset.Ico 2 (⌊T⌋₊+1),
        let S := Fintype.piFinset fun _ : Fin k => Finset.Icc 1 ⌈4*(j:ℝ)⌉₊
        let b := min ((j:ℝ)+1) T
        ∑ z ∈ S ×ˢ S,
          let m := ∏ i, z.1 i
          let n := ∏ i, z.2 i
          let v := log n - log m
          (√(m:ℝ))⁻¹ * (√(n:ℝ))⁻¹ *
            (if v = 0 then 0 else (sin (v*b)-sin (v*j))/v)
    let Q (j : ℕ) := E j / ((j:ℝ)*log j^(k^2))
    ∃ c : ℝ, Tendsto (fun n : ℕ => ∑ j ∈ Finset.Ico 16 n,
      (log ((j:ℝ)+1)-log j)*(2*Q j - Q (j/2) - Q (j/3))) atTop (𝓝 c)

theorem log_irr : Irrational (log 3 / log 2) := by
  rw [irrational_iff_ne_rational]
  intro a b hb h
  have ht : 0 < log 2 := log_pos (by norm_num)
  have hs : 0 < log 3 := log_pos (by norm_num)
  have hb' : (b:ℝ) ≠ 0 := by exact_mod_cast hb
  have he := (div_eq_div_iff ht.ne' hb').mp h
  have ha := congrArg (fun x : ℝ => |x|) he
  simp only [abs_mul,abs_of_pos ht,abs_of_pos hs] at ha
  have hp : (3:ℝ) ^ b.natAbs = (2:ℝ) ^ a.natAbs := by
    apply log_injOn_pos (show 0 < (3:ℝ) ^ b.natAbs by positivity)
      (show 0 < (2:ℝ) ^ a.natAbs by positivity)
    rw [log_pow,log_pow,Nat.cast_natAbs,Nat.cast_natAbs,Int.cast_abs,Int.cast_abs]
    linarith
  have hn : (3:ℕ) ^ b.natAbs = (2:ℕ) ^ a.natAbs := by exact_mod_cast hp
  have hne : a.natAbs ≠ 0 := by
    intro h₀
    have hz := Int.natAbs_eq_zero.mp h₀
    rw [hz,Int.cast_zero,abs_zero,zero_mul] at ha
    exact (mul_pos hs (abs_pos.mpr hb')).ne' ha
  have ho : Odd ((3:ℕ)^b.natAbs) := (show Odd (3:ℕ) by decide).pow
  rw [hn] at ho
  exact (Nat.not_even_iff_odd.mpr ho) ((show Even (2:ℕ) by decide).pow_of_ne_zero hne)

lemma approximate {θ : ℝ} (hθ : Irrational θ) {a b : ℝ} (hab : a < b) :
    ∃ i : ℤ, ∃ j : ℕ, a < (i:ℝ) + j*θ ∧ (i:ℝ) + j*θ < b := by
  have hz : DenseRange (· • (θ : AddCircle (1:ℝ)) : ℤ → AddCircle (1:ℝ)) :=
    AddCircle.denseRange_zsmul_coe_iff.mpr (by simpa)
  have hn : DenseRange (· • (θ : AddCircle (1:ℝ)) : ℕ → AddCircle (1:ℝ)) :=
    (denseRange_zsmul_iff_nsmul (G := AddCircle (1:ℝ))).mp hz
  have hd : Dense (((↑) : ℝ → AddCircle (1:ℝ)) ⁻¹'
      Set.range (· • (θ : AddCircle (1:ℝ)) : ℕ → AddCircle (1:ℝ))) :=
    QuotientAddGroup.dense_preimage_mk.mpr hn
  obtain ⟨x,⟨j,hj⟩,hx⟩ := hd.exists_between hab
  change j • (θ : AddCircle (1:ℝ)) = (x : AddCircle (1:ℝ)) at hj
  have he : ((x - j*θ : ℝ) : AddCircle (1:ℝ)) = 0 := by
    rw [AddCircle.coe_sub, ← nsmul_eq_mul, AddCircle.coe_nsmul, hj, sub_self]
  obtain ⟨i,hi⟩ := (AddCircle.coe_eq_zero_iff (1:ℝ)).mp he
  rw [zsmul_eq_mul,mul_one] at hi
  exact ⟨i,j,by rw [hi,sub_add_cancel]; exact hx⟩

lemma sum_rigid {x y : ℕ → ℝ} {M : ℝ}
    (hx : ∀ r > M, ∀ᶠ n in atTop, x n < r) (hy : ∀ r > M, ∀ᶠ n in atTop, y n < r)
    (h : Tendsto (fun n => x n+y n) atTop (𝓝 (2*M))) :
    Tendsto x atTop (𝓝 M) ∧ Tendsto y atTop (𝓝 M) := by
  constructor
  · apply tendsto_order.mpr
    refine ⟨fun r hr => ?_, hx⟩
    filter_upwards [hy ((3*M-r)/2) (by linarith),
      h.eventually (lt_mem_nhds (show (3*M+r)/2 < 2*M by linarith))] with n h₁ h₂
    linarith
  · apply tendsto_order.mpr
    refine ⟨fun r hr => ?_, hy⟩
    filter_upwards [hx ((3*M-r)/2) (by linarith),
      h.eventually (lt_mem_nhds (show (3*M+r)/2 < 2*M by linarith))] with n h₁ h₂
    linarith

lemma propagate {a b c M : ℝ} {X Y : ℝ → ℝ}
    (hc : Tendsto (fun t => X t + Y t) atTop (𝓝 c))
    (he : ∀ t, X t - X (t-b) = Y t - Y (t-a))
    (hu : ∀ r > M, ∀ᶠ t in atTop, X t < r)
    {u : ℕ → ℝ} (h : Tendsto u atTop atTop) (hx : Tendsto (fun n => X (u n)) atTop (𝓝 M)) :
    Tendsto (fun n => X (u n-a)) atTop (𝓝 M) ∧
    Tendsto (fun n => X (u n-b)) atTop (𝓝 M) := by
  have ht (r : ℝ) : Tendsto (fun n => u n-r) atTop atTop := by
    simpa only [sub_eq_add_neg] using tendsto_atTop_add_const_right _ (-r) h
  apply sum_rigid (fun r hr => (ht a).eventually (hu r hr))
    (fun r hr => (ht b).eventually (hu r hr))
  have hg := (hx.const_mul 2).sub ((hc.comp h).sub (hc.comp (ht a)))
  rw [sub_self,sub_zero] at hg
  exact hg.congr fun n => by simp only [Function.comp_apply]; linarith only [he (u n)]

lemma mass_partition {a A : ℝ} {U : ℝ → ℝ} {u : ℕ → ℝ}
    (h : ∀ m : ℕ, Tendsto (fun n => U (u n-m*a) - U (u n-m*a-a)) atTop (𝓝 A))
    (m : ℕ) :
    Tendsto (fun n => U (u n) - U (u n-m*a)) atTop (𝓝 (m*A)) := by
  induction m with
  | zero => simp
  | succ m ih =>
    simp only [Nat.cast_succ,add_mul,one_mul]
    apply (ih.add (h m)).congr
    intro n
    rw [sub_add_eq_sub_sub]
    ring

lemma ratio_compare {a b A B : ℝ} (ha : 0 < a) (hb : 0 < b) (hB : 0 ≤ B)
    (h : ∀ m n : ℕ, m*a ≤ n*b → m*A ≤ n*B) : b*A ≤ a*B := by
  by_contra! hh
  obtain ⟨m,hm⟩ := exists_nat_gt (b*B/(b*A-a*B))
  have hm' := (div_lt_iff₀ (by linarith : 0 < b*A-a*B)).mp hm
  let n := ⌈m*a/b⌉₊
  have h₁ : m*a ≤ n*b := (div_le_iff₀ hb).mp (Nat.le_ceil _)
  have h₂ : (n:ℝ) < m*a/b+1 := Nat.ceil_lt_add_one (by positivity)
  have h₃ := mul_lt_mul_of_pos_right h₂ hb
  rw [add_mul,div_mul_cancel₀ _ hb.ne',one_mul] at h₃
  linarith only [hm',mul_le_mul_of_nonneg_left (h m n h₁) hb.le,
    mul_le_mul_of_nonneg_right h₃.le hB]

lemma window_upper {a b c : ℝ} {U : ℝ → ℝ}
    (ha : 0 < a) (hb : 0 < b) (hm : Monotone U)
    (hc : Tendsto (fun t => (U t-U (t-a)) + (U t-U (t-b))) atTop (𝓝 c))
    (r : ℝ) (hr : a * (c/(a+b)) < r) :
    ∀ᶠ t in atTop, U t-U (t-a) < r := by
  let X (t : ℝ) := U t-U (t-a)
  let Y (t : ℝ) := U t-U (t-b)
  change Tendsto (fun t => X t + Y t) atTop (𝓝 c) at hc
  have hx (t : ℝ) : 0 ≤ X t := sub_nonneg.mpr (hm (by linarith))
  have hy (t : ℝ) : 0 ≤ Y t := sub_nonneg.mpr (hm (by linarith))
  have hu : IsBoundedUnder (· ≤ ·) atTop X := by
    refine ⟨c+1,?_⟩
    change ∀ᶠ t in atTop, X t ≤ c+1
    filter_upwards [hc.eventually (gt_mem_nhds (lt_add_one c))] with t ht
    linarith [hy t]
  let M := limsup X atTop
  have hu' : ∀ r > M, ∀ᶠ t in atTop, X t < r :=
    fun _ h => eventually_lt_of_limsup_lt h hu
  obtain ⟨u,hM,hut⟩ := exists_seq_tendsto_limsup
    (isCoboundedUnder_le_of_le atTop hx) hu
  have he (t : ℝ) : X t-X (t-b) = Y t-Y (t-a) := by
    unfold X Y
    rw [show t-b-a=t-a-b by ring]
    ring
  have hp (v : ℝ) (hv : v = a ∨ v = b) (i : ℕ) :
      Tendsto (fun n => X (u n-i*v)) atTop (𝓝 M) := by
    induction i with
    | zero => simp only [Nat.cast_zero,zero_mul,sub_zero]; exact hM
    | succ i ih =>
      have ht : Tendsto (fun n => u n-i*v) atTop atTop := by
        simpa only [sub_eq_add_neg] using tendsto_atTop_add_const_right _ (-(i*v)) hut
      have hg := propagate hc he hu' ht ih
      simp only [Nat.cast_succ,add_mul,one_mul,sub_add_eq_sub_sub]
      rcases hv with rfl|rfl
      · exact hg.1
      · exact hg.2
  have hq (i : ℕ) : Tendsto (fun n => Y (u n-i*b)) atTop (𝓝 (c-M)) := by
    have ht : Tendsto (fun n => u n-i*b) atTop atTop := by
      simpa only [sub_eq_add_neg] using tendsto_atTop_add_const_right _ (-(i*b)) hut
    exact ((hc.comp ht).sub (hp b (Or.inr rfl) i)).congr fun n => add_sub_cancel_left _ _
  have hB : 0 ≤ c-M := ge_of_tendsto (hq 0) (Eventually.of_forall fun _ => hy _)
  have hw : b*M ≤ a*(c-M) := by
    apply ratio_compare ha hb hB
    intro m n hmn
    apply le_of_tendsto_of_tendsto (mass_partition (U:=U) (u:=u) (hp a (Or.inl rfl)) m)
      (mass_partition (U:=U) (u:=u) hq n)
    exact Eventually.of_forall fun j => sub_le_sub_left (hm (by linarith)) _
  apply hu' r
  apply lt_of_le_of_lt _ hr
  rw [← mul_div_assoc,le_div_iff₀ (by positivity)]
  linarith

theorem two_windows {a b c : ℝ} {U : ℝ → ℝ}
    (ha : 0 < a) (hb : 0 < b) (hm : Monotone U)
    (hc : Tendsto (fun t => (U t-U (t-a)) + (U t-U (t-b))) atTop (𝓝 c)) :
    Tendsto (fun t => U t-U (t-a)) atTop (𝓝 (a*(c/(a+b)))) := by
  refine tendsto_order.mpr ⟨fun r hr => ?_,window_upper ha hb hm hc⟩
  have hc' : Tendsto (fun t => (U t-U (t-b)) + (U t-U (t-a))) atTop (𝓝 c) :=
    hc.congr fun _ => add_comm _ _
  let s := (c-r+b*(c/(b+a)))/2
  have he : a*(c/(a+b)) + b*(c/(b+a)) = c := by
    rw [add_comm b a,←add_mul,mul_div_cancel₀ _ (by positivity)]
  have hs : b*(c/(b+a)) < s := by unfold s; linarith
  have ht : r+s < c := by unfold s; linarith
  filter_upwards [window_upper hb ha hm hc' s hs,hc.eventually (lt_mem_nhds ht)]
    with t h₁ h₂
  linarith

lemma multiple_window {U : ℝ → ℝ} {a c : ℝ}
    (h : Tendsto (fun t => U t-U (t-a)) atTop (𝓝 (a*c))) (i : ℕ) :
    Tendsto (fun t => U t-U (t-i*a)) atTop (𝓝 (i*a*c)) := by
  induction i with
  | zero => simp
  | succ i ih =>
    have ht : Tendsto (fun t : ℝ => t-i*a) atTop atTop := by
      simpa only [sub_eq_add_neg,id_eq] using tendsto_atTop_add_const_right atTop (-(i*a)) tendsto_id
    simp only [Nat.cast_succ,add_mul,one_mul,sub_add_eq_sub_sub]
    apply (ih.add (h.comp ht)).congr
    intro t
    simp only [Function.comp_apply]
    ring

theorem short_window {U : ℝ → ℝ} {θ c : ℝ} (ht : 0 < θ) (hi : Irrational θ)
    (hm : Monotone U)
    (hc : Tendsto (fun t => (U t-U (t-1)) + (U t-U (t-θ))) atTop (𝓝 c))
    {δ : ℝ} (hd : 0 < δ) :
    ∃ h : ℝ, 0 < h ∧ h < δ ∧
      Tendsto (fun t => U t-U (t-h)) atTop (𝓝 (h*(c/(1+θ)))) := by
  have h₁ := two_windows one_pos ht hm hc
  have hc₂ : Tendsto (fun t => (U t-U (t-θ)) + (U t-U (t-1))) atTop (𝓝 c) :=
    hc.congr fun t => add_comm _ _
  have h₂ := two_windows ht one_pos hm hc₂
  rw [add_comm θ 1] at h₂
  obtain ⟨i,j,hi₀,hi₁⟩ := approximate hi
    (a:=0) (b:=min δ 1) (lt_min hd one_pos)
  have hp : (0:ℝ) ≤ j*θ := by positivity
  have hin : i ≤ 0 := by
    by_contra! h
    have h' : (1:ℝ) ≤ i := by exact_mod_cast (show (1:ℤ) ≤ i by omega)
    linarith [hi₁.trans_le (min_le_right _ _)]
  let n := (-i).toNat
  have hn : (n:ℝ) = -(i:ℝ) := by
    exact_mod_cast Int.toNat_of_nonneg (show 0 ≤ -i by omega)
  let r := (i:ℝ)+j*θ
  have hr : r+n*1 = j*θ := by unfold r; rw [hn]; ring
  have hz : Tendsto (fun t : ℝ => t-r) atTop atTop := by
    simpa only [sub_eq_add_neg,id_eq] using tendsto_atTop_add_const_right atTop (-r) tendsto_id
  refine ⟨r,hi₀,hi₁.trans_le (min_le_left _ _),?_⟩
  have hw := (multiple_window h₂ j).sub ((multiple_window h₁ n).comp hz)
  rw [←sub_mul,show (j:ℝ)*θ-n*1 = r by linarith] at hw
  apply hw.congr
  intro t
  simp only [Function.comp_apply]
  rw [show t-r-n*1 = t-j*θ by linarith]
  ring

open intervalIntegral

theorem recover_pointwise {F : ℝ → ℝ} {θ c : ℝ} (ht : 0 < θ) (hir : Irrational θ)
    (hn : ∀ t ≥ 1, 0 ≤ F t)
    (hi : ∀ a b : ℝ, 1 ≤ a → a ≤ b → IntervalIntegrable F volume a b)
    (slow : ∀ η : ℝ, 0 < η → ∃ δ : ℝ, 0 < δ ∧
      ∀ᶠ t in atTop, ∀ s ∈ Icc (t-δ) t, F s ≤ (1+η)*F t)
    (hc : Tendsto (fun t => (∫ u in t-1..t, F u) + (∫ u in t-θ..t, F u)) atTop (𝓝 c)) :
    Tendsto F atTop (𝓝 (c/(1+θ))) := by
  let U (t : ℝ) := ∫ u in (1:ℝ)..max 1 t, F u
  have hm : Monotone U := by
    intro a b hab
    apply integral_mono_interval le_rfl (le_max_left _ _) (max_le_max_left 1 hab)
    · filter_upwards [ae_restrict_mem measurableSet_Ioc] with u hu
      exact hn u hu.1.le
    · exact hi 1 _ le_rfl (le_max_left _ _)
  have he (a b : ℝ) (ha : 1 ≤ a) (hab : a ≤ b) : U b-U a = ∫ u in a..b, F u := by
    unfold U
    rw [max_eq_right ha,max_eq_right (ha.trans hab),
      ← integral_add_adjacent_intervals (hi 1 a le_rfl ha) (hi a b ha hab),add_sub_cancel_left]
  have hU : Tendsto (fun t => (U t-U (t-1)) + (U t-U (t-θ))) atTop (𝓝 c) := by
    apply hc.congr'
    filter_upwards [eventually_ge_atTop (2+θ)] with t hx
    rw [he _ _ (by linarith : 1 ≤ t-1) (by linarith),
      he _ _ (by linarith : 1 ≤ t-θ) (by linarith)]
  let C := c/(1+θ)
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  have hs (v : ℝ) : Tendsto (fun u : ℝ => (1+u)*v) (𝓝[>] 0) (𝓝 v) := by
    have hg : Continuous (fun u : ℝ => (1+u)*v) := by fun_prop
    simpa using hg.continuousWithinAt (x:=0) (s:=Ioi 0) |>.tendsto
  obtain ⟨η,hη,hA,hB⟩ := ((show ∀ᶠ u : ℝ in 𝓝[>] 0, 0 < u from self_mem_nhdsWithin).and
    (((hs C).eventually (gt_mem_nhds (by linarith : C < C+ε))).and
      ((hs (C-ε)).eventually (gt_mem_nhds (by linarith : C-ε < C))))).exists
  obtain ⟨δ,hd,hslow⟩ := slow η hη
  obtain ⟨a,ha⟩ := eventually_atTop.mp hslow
  obtain ⟨h,hh,hδ,hl⟩ := short_window ht hir hm hU hd
  have h₁ := hl.eventually (lt_mem_nhds (mul_lt_mul_of_pos_left hB hh))
  have hh' := (hl.comp (tendsto_atTop_add_const_right atTop h tendsto_id)).const_mul (1+η)
  have h₂ := hh'.eventually (gt_mem_nhds
    (show (1+η)*(h*C) < h*(C+ε) by linarith only [mul_lt_mul_of_pos_left hA hh]))
  filter_upwards [h₁,h₂,eventually_ge_atTop (1+h),eventually_ge_atTop a]
    with t hlo hhi ht' hta
  change h*((1+η)*(C-ε)) < U t-U (t-h) at hlo
  change (1+η)*(U (t+h)-U (t+h-h)) < h*(C+ε) at hhi
  rw [he _ _ (by linarith) (by linarith)] at hlo
  rw [add_sub_cancel_right,he _ _ (by linarith) (by linarith)] at hhi
  have hu := integral_mono_on (by linarith : t-h ≤ t)
    (hi _ _ (by linarith) (by linarith)) (intervalIntegrable_const (c:=(1+η)*F t))
    (fun u hu => ha t hta u ⟨by linarith [hu.1],hu.2⟩)
  have hv := integral_mono_on (by linarith : t ≤ t+h)
    (intervalIntegrable_const (c:=F t)) ((hi _ _ (by linarith) (by linarith)).const_mul (1+η))
    (fun u hu => ha u (hta.trans hu.1) t ⟨by linarith [hu.2],hu.1⟩)
  rw [intervalIntegral.integral_const,smul_eq_mul,sub_sub_cancel] at hu
  rw [intervalIntegral.integral_const,smul_eq_mul,add_sub_cancel_left,
    intervalIntegral.integral_const_mul] at hv
  have hb := lt_of_mul_lt_mul_left (lt_of_mul_lt_mul_left (hlo.trans_le hu) hh.le)
    (by positivity : 0 ≤ 1+η)
  have hx := lt_of_mul_lt_mul_left (hv.trans_lt hhi) hh.le
  rw [Real.dist_eq,abs_lt]
  change -ε < F t-C ∧ F t-C < ε
  constructor <;> linarith only [hb,hx]

lemma ratio_short (d : ℕ) {a η : ℝ} (ha : 0 < a) (he : 0 < η) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ t ≥ 1+δ, ∀ s ∈ Icc (t-δ) t,
      exp (t*a) * (t*a)^d ≤ (1+η) * (exp (s*a)*(s*a)^d) := by
  have hc : Continuous (fun x : ℝ => exp (x*a) * (1+x)^d) := by fun_prop
  have hh : Tendsto (fun x : ℝ => exp (x*a) * (1+x)^d) (𝓝[>] 0) (𝓝 1) := by
    simpa using (hc.continuousWithinAt (x := 0) (s := Ioi 0)).tendsto
  obtain ⟨δ,hd,hδ⟩ := ((show ∀ᶠ s : ℝ in 𝓝[>] 0, 0 < s from self_mem_nhdsWithin).and
    (hh.eventually (gt_mem_nhds (show (1:ℝ)<1+η by linarith)))).exists
  refine ⟨δ,hd,fun t ht s hs => ?_⟩
  have hs' : 1 ≤ s := by linarith [hs.1]
  have hu : 0 ≤ t := by linarith
  have hv : 0 ≤ s := by linarith
  have hx : exp (t*a) ≤ exp (δ*a) * exp (s*a) := by
    rw [←exp_add,exp_le_exp,←add_mul]
    exact mul_le_mul_of_nonneg_right (by linarith [hs.1]) ha.le
  have hy : t*a ≤ (1+δ)*(s*a) := by
    rw [←mul_assoc]
    exact mul_le_mul_of_nonneg_right (by nlinarith [hs.1]) ha.le
  apply (mul_le_mul hx (pow_le_pow_left₀ (by positivity) hy d) (by positivity)
    (by positivity)).trans
  rw [mul_pow]
  apply le_trans _ (mul_le_mul_of_nonneg_right hδ.le
    (show 0 ≤ exp (s*a)*(s*a)^d by positivity))
  exact le_of_eq (by ring)

theorem monotone_windows {P : ℝ → ℝ} (hp : Monotone P) (hn : ∀ t, 0 ≤ P t) (d : ℕ)
    (hc :
      let F := fun x : ℝ => P (exp (x*log 2))/(exp (x*log 2)*(x*log 2)^d)
      ∃ C : ℝ, Tendsto (fun t => (∫ x in t-1..t, F x) +
        (∫ x in t-log 3/log 2..t, F x)) atTop (𝓝 C)) :
    ∃ c, Tendsto (fun T => P T/(T*log T^d)) atTop (𝓝 c) := by
  let a := log 2
  have ha : 0 < a := log_pos (by norm_num)
  have ht : 0 < log 3/log 2 := div_pos (log_pos (by norm_num)) ha
  let F := fun x : ℝ => P (exp (x*a))/(exp (x*a)*(x*a)^d)
  have nn (t : ℝ) (ht : 1 ≤ t) : 0 ≤ F t := by
    have : 0 < t := by linarith
    exact div_nonneg (hn _) (by positivity)
  have hI (s t : ℝ) (hs : 1 ≤ s) (hst : s ≤ t) : IntervalIntegrable F volume s t := by
    have hM : Monotone (fun x => P (exp (x*a))) := fun x y hxy =>
      hp (exp_le_exp.mpr (mul_le_mul_of_nonneg_right hxy ha.le))
    simp only [F,div_eq_mul_inv]
    apply hM.intervalIntegrable.mul_continuousOn
    apply ContinuousOn.inv₀ (by fun_prop)
    rw [uIcc_of_le hst]
    intro x hx
    have : 0 < x := by linarith [hx.1]
    positivity
  have hs : ∀ η : ℝ, 0 < η → ∃ δ : ℝ, 0 < δ ∧
      ∀ᶠ t in atTop, ∀ s ∈ Icc (t-δ) t, F s ≤ (1+η)*F t := by
    intro η he
    obtain ⟨δ,hd,h⟩ := ratio_short d ha he
    refine ⟨δ,hd,?_⟩
    filter_upwards [eventually_ge_atTop (1+δ)] with t ht s hs
    have ht' : 0 < t := by linarith
    have hs' : 0 < s := by linarith [hs.1]
    unfold F
    rw [←mul_div_assoc,div_le_div_iff₀ (by positivity) (by positivity)]
    apply (mul_le_mul (hp (exp_le_exp.mpr (mul_le_mul_of_nonneg_right hs.2 ha.le)))
      (h t ht s hs) (by positivity) (hn _)).trans_eq
    ring
  obtain ⟨C,hC⟩ := hc
  have hl := recover_pointwise ht log_irr nn hI hs hC
  refine ⟨_,(hl.comp (tendsto_log_atTop.atTop_div_const ha)).congr' ?_⟩
  filter_upwards [eventually_gt_atTop (0:ℝ)] with T ht
  simp only [Function.comp_apply,F,div_mul_cancel₀ _ ha.ne',exp_log ht]

lemma conclude (k : ℕ) (P : ℝ → ℝ) (hL : ∃ a : ℝ, 0 < a ∧
    ∀ᶠ T in atTop, a*(T*log T^(k^2)) ≤ P T)
    (hA : Tendsto (fun T => T*moment k T / P T) atTop (𝓝 1))
    (hc : ∃ c, Tendsto (fun T => P T/(T*log T^(k^2))) atTop (𝓝 c)) :
    ∃ c > (0 : ℝ), Asymptotics.IsEquivalent atTop
      (moment k) (fun T ↦ c * log T ^ (k^2)) := by
  obtain ⟨a,ha,hL⟩ := hL
  obtain ⟨c,hc⟩ := hc
  have hp : 0 < c := by
    apply ha.trans_le
    apply ge_of_tendsto hc
    filter_upwards [hL,eventually_gt_atTop (1:ℝ)] with T h ht
    have hpos : 0 < T := by linarith
    exact (le_div_iff₀ (mul_pos hpos (pow_pos (log_pos ht) _))).mpr h
  have hl := (hA.mul hc).div_const c
  rw [one_mul,div_self hp.ne'] at hl
  refine ⟨c,hp,Asymptotics.isEquivalent_of_tendsto_one (hl.congr' ?_)⟩
  filter_upwards [hL,eventually_gt_atTop (1:ℝ)] with T h ht
  have hpos : 0 < T := by linarith
  have hlog := log_pos ht
  have hP : 0 < P T := lt_of_lt_of_le (by positivity) h
  change T*moment k T / P T * (P T/(T*log T^(k^2))) / c = moment k T/(c*log T^(k^2))
  field_simp

lemma from_series (k : ℕ) (P : ℝ → ℝ) (h₂ : H2)
    (h₁ : Monotone P ∧ (∀ T, 0 ≤ P T) ∧
      (∃ a : ℝ, 0 < a ∧ ∀ᶠ T in atTop, a*(T*log T^(k^2)) ≤ P T) ∧
      Tendsto (fun T => T*moment k T / P T) atTop (𝓝 1))
    (h₃ :
      let Q (j : ℕ) := P j / ((j:ℝ)*log j^(k^2))
      ∃ c : ℝ, Tendsto (fun n : ℕ => ∑ j ∈ Finset.Ico 16 n,
      (log ((j:ℝ)+1)-log j)*(2*Q j - Q (j/2) - Q (j/3))) atTop (𝓝 c)) :
    ∃ c > (0 : ℝ), Asymptotics.IsEquivalent atTop
      (moment k) (fun T ↦ c * log T ^ (k^2)) :=
  conclude k P h₁.2.2.1 h₁.2.2.2 (monotone_windows h₁.1 h₁.2.1 (k^2)
    (h₂ P (k^2) h₁.1 h₁.2.1 h₃))

lemma split_unit (k N : ℕ) (a b : ℝ) :
    let S := Fintype.piFinset fun _ : Fin k => Finset.Icc 1 N
    (∑ z ∈ S ×ˢ S,
      let m := ∏ i, z.1 i
      let n := ∏ i, z.2 i
      let v := log n - log m
      (√(m:ℝ))⁻¹ * (√(n:ℝ))⁻¹ *
        (if v = 0 then b-a else (sin (v*b)-sin (v*a))/v)) =
    (∑ z ∈ (S ×ˢ S).filter (fun z => (∏ i, z.1 i) = ∏ i, z.2 i),
      ((∏ i, z.1 i:ℕ):ℝ)⁻¹) * (b-a) +
    ∑ z ∈ S ×ˢ S,
      let m := ∏ i, z.1 i
      let n := ∏ i, z.2 i
      let v := log n - log m
      (√(m:ℝ))⁻¹ * (√(n:ℝ))⁻¹ *
        (if v = 0 then 0 else (sin (v*b)-sin (v*a))/v) := by
  intro S
  rw [Finset.sum_mul,Finset.sum_filter,←Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun z hz => ?_
  have pos (u : Fin k → ℕ) (hu : u ∈ S) : 0 < ((∏ i, u i:ℕ):ℝ) := by
    exact_mod_cast (show 0 < ∏ i, u i from Finset.prod_pos fun i _ =>
      (Finset.mem_Icc.mp (Fintype.mem_piFinset.mp hu i)).1)
  obtain ⟨hu,hv⟩ := Finset.mem_product.mp hz
  have he : log (∏ i, z.2 i:ℕ) - log (∏ i, z.1 i:ℕ) = 0 ↔
      (∏ i, z.1 i) = ∏ i, z.2 i := by
    rw [sub_eq_zero,Real.log_injOn_pos.eq_iff (pos _ hv) (pos _ hu),Nat.cast_inj,eq_comm]
  by_cases h : (∏ i, z.1 i) = ∏ i, z.2 i
  · simp only [if_pos h,if_pos (he.mpr h),mul_zero,add_zero]
    rw [←h,←sq,inv_pow,Real.sq_sqrt (by positivity)]
  · simp only [if_neg h,if_neg (he.not.mpr h),zero_add]

lemma add_series (d : ℕ) (P D E : ℝ → ℝ) (hp : ∀ T, P T = D T + E T)
    (hD :
      let Q (j : ℕ) := D j / ((j:ℝ)*log j^d)
      ∃ c : ℝ, Tendsto (fun n : ℕ => ∑ j ∈ Finset.Ico 16 n,
        (log ((j:ℝ)+1)-log j)*(2*Q j - Q (j/2) - Q (j/3))) atTop (𝓝 c))
    (hE :
      let Q (j : ℕ) := E j / ((j:ℝ)*log j^d)
      ∃ c : ℝ, Tendsto (fun n : ℕ => ∑ j ∈ Finset.Ico 16 n,
        (log ((j:ℝ)+1)-log j)*(2*Q j - Q (j/2) - Q (j/3))) atTop (𝓝 c)) :
    let Q (j : ℕ) := P j / ((j:ℝ)*log j^d)
    ∃ c : ℝ, Tendsto (fun n : ℕ => ∑ j ∈ Finset.Ico 16 n,
      (log ((j:ℝ)+1)-log j)*(2*Q j - Q (j/2) - Q (j/3))) atTop (𝓝 c) := by
  obtain ⟨x,hx⟩ := hD
  obtain ⟨y,hy⟩ := hE
  refine ⟨x+y,(hx.add hy).congr fun n => ?_⟩
  rw [←Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp only [hp,add_div]
  ring

theorem main : H1 → H2 → H3 → H4 → OMA.R_RiemannZetaMoments_moment_isEquiv_R1.H3 := by
  intro h₁ h₂ h₃ h₄ k hk
  let P (T : ℝ) :=
    ∑ j ∈ Finset.Ico 2 (⌊T⌋₊+1),
      let S := Fintype.piFinset fun _ : Fin k => Finset.Icc 1 ⌈4*(j:ℝ)⌉₊
      let b := min ((j:ℝ)+1) T
      ∑ z ∈ S ×ˢ S,
        let m := ∏ i, z.1 i
        let n := ∏ i, z.2 i
        let v := log n - log m
        (√(m:ℝ))⁻¹ * (√(n:ℝ))⁻¹ *
          (if v = 0 then b-j else (sin (v*b)-sin (v*j))/v)
  let D (T : ℝ) :=
    ∑ j ∈ Finset.Ico 2 (⌊T⌋₊+1),
      let S := Fintype.piFinset fun _ : Fin k => Finset.Icc 1 ⌈4*(j:ℝ)⌉₊
      let b := min ((j:ℝ)+1) T
      (∑ z ∈ (S ×ˢ S).filter (fun z => (∏ i, z.1 i) = ∏ i, z.2 i),
        ((∏ i, z.1 i:ℕ):ℝ)⁻¹) * (b-j)
  let E (T : ℝ) :=
    ∑ j ∈ Finset.Ico 2 (⌊T⌋₊+1),
      let S := Fintype.piFinset fun _ : Fin k => Finset.Icc 1 ⌈4*(j:ℝ)⌉₊
      let b := min ((j:ℝ)+1) T
      ∑ z ∈ S ×ˢ S,
        let m := ∏ i, z.1 i
        let n := ∏ i, z.2 i
        let v := log n - log m
        (√(m:ℝ))⁻¹ * (√(n:ℝ))⁻¹ *
          (if v = 0 then 0 else (sin (v*b)-sin (v*j))/v)
  apply from_series k P h₂ (h₁ k hk)
  refine add_series (k^2) P D E ?_ (h₃ k hk) (h₄ k hk)
  intro T
  unfold P D E
  rw [←Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun j _ => split_unit k ⌈4*(j:ℝ)⌉₊ j (min ((j:ℝ)+1) T)

end OMA.R_RiemannZetaMoments_moment_isEquiv_R1_H3_R3
