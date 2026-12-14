import OMAReductions.R_RiemannZetaMoments_moment_isEquiv_R1

-- Reduction RiemannZetaMoments.moment_isEquiv.R1.H3.R1 of step RiemannZetaMoments.moment_isEquiv.R1.H3
-- Credit: @zainhash

/-!
# Higher moments from upper growth under squaring and cubing

H1 is the classical lower bound of the correct order for integral moments
(see e.g. Radziwiłł and Soundararajan, arXiv:1202.1351). The other two
hypotheses are one-sided. H2 compares a height with all its iterated
squares, with a common tolerance. H3 only compares it with its cube.

Write X(t) = log(moment k T / (log T)^(k²)) for t = log(log T)/log 2.
H1 bounds X from below. H2 propagates an upper bound for X on a small
open interval to all its forward integer translates. Since log 3/log 2
is irrational, finitely many additional forward translations by this
step cover all phases. The small extra cost of these translations is
controlled by H3 at sufficiently large heights. Applying this to an
interval near the infimum on a tail gives the Cauchy criterion.

Each comparison alone allows oscillation. A positive nonconstant
continuous 1-periodic function of log(log T)/log 2 as a multiplier of
the conjectured order obeys H2 with equality at zero tolerance, while
the analogous function of log(log T)/log 3 obeys H3.
-/

open Real Set Filter Topology MeasureTheory RiemannZetaMoments

namespace OMA.R_RiemannZetaMoments_moment_isEquiv_R1_H3_R1

/-- Positive lower bound of the conjectured order. -/
def H1 : Prop :=
  ∀ k : ℕ, 3 ≤ k → ∃ b : ℝ, 0 < b ∧ ∀ᶠ T : ℝ in atTop,
    b * Real.log T ^ (k ^ 2) ≤ RiemannZetaMoments.moment k T

/-- A single tolerance for every number of successive squarings. -/
def H2 : Prop :=
  ∀ k : ℕ, 3 ≤ k → ∀ ε : ℝ, 0 < ε → ∀ᶠ T : ℝ in atTop, ∀ j : ℕ,
    RiemannZetaMoments.moment k (T ^ (2 ^ j : ℕ)) ≤
      (1 + ε) * ((2 : ℝ) ^ j) ^ (k ^ 2) * RiemannZetaMoments.moment k T

/-- One upper comparison under cubing, with no required rate. -/
def H3 : Prop :=
  ∀ k : ℕ, 3 ≤ k → ∀ ε : ℝ, 0 < ε → ∀ᶠ T : ℝ in atTop,
    RiemannZetaMoments.moment k (T ^ 3) ≤ (1 + ε) * 3 ^ (k ^ 2) * RiemannZetaMoments.moment k T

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

/-- Nonnegative multiples of θ, with arbitrary integer translates, are dense. -/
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

/-- Each fixed number of forward shifts costs arbitrarily little on a tail. -/
lemma shift_drift {X : ℝ → ℝ} {θ : ℝ}
    (hd : ∀ ε : ℝ, 0 < ε → ∀ᶠ t in atTop, X (t+θ) ≤ X t + ε)
    (j : ℕ) (ε : ℝ) (hε : 0 < ε) : ∀ᶠ t in atTop, X (t+j*θ) ≤ X t + ε := by
  induction j generalizing ε with
  | zero => filter_upwards with t; simp [hε.le]
  | succ j ih =>
    have ht : Tendsto (fun t : ℝ => t+j*θ) atTop atTop :=
      tendsto_atTop_add_const_right _ _ tendsto_id
    filter_upwards [ih (ε/2) (half_pos hε),ht.eventually (hd (ε/2) (half_pos hε))] with t h₁ h₂
    simp only [Nat.cast_succ,add_mul,one_mul,← add_assoc]
    linarith

/-- The interval supplying the initial upper bound can be arbitrarily short.
Compactness lets us pay for only finitely many irrational translations. -/
lemma spread {X : ℝ → ℝ} {θ : ℝ} (hθ : Irrational θ)
    (hd : ∀ ε : ℝ, 0 < ε → ∀ᶠ t in atTop, X (t+θ) ≤ X t + ε)
    {ε c : ℝ} (he : 0 < ε) {a b : ℝ} (hab : a < b)
    (h : ∀ x ∈ Ioo a b, ∀ n : ℕ, X (x + n) ≤ c) :
    ∀ᶠ t in atTop, X t ≤ c + ε := by
  let good (s : Set ℝ) := ∀ᶠ n : ℕ in atTop, ∀ x ∈ s, X (n+x) ≤ c + ε
  have hu : good (Icc 0 1) := by
    apply isCompact_Icc.induction_on (p := good)
    · exact Eventually.of_forall fun _ _ h => h.elim
    · intro s t hst ht
      exact ht.mono fun n hn x hx => hn x (hst hx)
    · intro s t hs ht
      exact (hs.and ht).mono fun n hn x hx => hx.elim (hn.1 x) (hn.2 x)
    intro r hr
    obtain ⟨i,j,h₁,h₂⟩ := approximate hθ (show r-b < r-a by linarith)
    let z : ℝ := i+j*θ
    change r-b < z at h₁
    change z < r-a at h₂
    refine ⟨Ioo (a+z) (b+z),mem_nhdsWithin_of_mem_nhds
      (Ioo_mem_nhds (by linarith) (by linarith)),?_⟩
    obtain ⟨N,hN⟩ := eventually_atTop.mp (shift_drift hd j ε he)
    have hn : Tendsto (fun n : ℕ => (n:ℤ)+i) atTop atTop :=
      tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop
    unfold good
    filter_upwards [hn.eventually (eventually_ge_atTop 0),
      (tendsto_natCast_atTop_atTop (R := ℝ)).eventually (eventually_ge_atTop (N-a-i))]
      with n hin hnr x hx
    let y : ℝ := x-z
    have hy : y ∈ Ioo a b := by
      unfold y
      exact ⟨by linarith [hx.1],by linarith [hx.2]⟩
    have hh := h y hy ((n:ℤ)+i).toNat
    rw [← Int.cast_natCast (R := ℝ),Int.toNat_of_nonneg hin,Int.cast_add,Int.cast_natCast] at hh
    change N-a-i ≤ (n:ℝ) at hnr
    have H := hN (y+(n+i:ℝ)) (by linarith [hy.1])
    rw [show y+(n+i:ℝ)+j*θ = n+x by unfold y z; ring] at H
    linarith
  unfold good at hu
  filter_upwards [tendsto_nat_floor_atTop.eventually hu,eventually_ge_atTop 0] with t ht ht'
  have hn : t-⌊t⌋₊ ∈ Icc (0:ℝ) 1 :=
    ⟨sub_nonneg.mpr (Nat.floor_le ht'),by linarith [Nat.lt_floor_add_one t]⟩
  simpa using ht _ hn

/-- Spread an upper bound near the tail infimum to obtain the Cauchy criterion. -/
theorem converge {X : ℝ → ℝ} {θ C : ℝ} (hθ : Irrational θ)
    (hl : ∀ᶠ t in atTop, C ≤ X t)
    (hc : ∀ᶠ t in atTop, ContinuousAt X t)
    (hf : ∀ ε : ℝ, 0 < ε → ∀ᶠ t in atTop, ∀ n : ℕ, X (t+n) ≤ X t + ε)
    (hd : ∀ ε : ℝ, 0 < ε → ∀ᶠ t in atTop, X (t+θ) ≤ X t + ε) :
    ∃ c, Tendsto X atTop (𝓝 c) := by
  apply cauchySeq_tendsto_of_complete
  rw [Metric.cauchySeq_iff]
  intro ε hε
  have he : 0 < ε/4 := by linarith
  obtain ⟨A,hA⟩ := eventually_atTop.mp (hl.and (hc.and (hf _ he)))
  let S := X '' Ioi A
  have hb : BddBelow S := ⟨C,by
    rintro _ ⟨x,hx,rfl⟩
    exact (hA x (le_of_lt hx)).1⟩
  have hs : S.Nonempty := (nonempty_Ioi (a := A)).image X
  obtain ⟨_,⟨x,hx,rfl⟩,hX⟩ := exists_lt_of_csInf_lt hs (show sInf S < sInf S+ε/4 by linarith)
  have ha : A < x := hx
  have hu := (hA x ha.le).2.1.eventually (gt_mem_nhds hX)
  obtain ⟨a,b,⟨ha',hb'⟩,hi⟩ := mem_nhds_iff_exists_Ioo_subset.mp (hu.and (lt_mem_nhds ha))
  have h := spread hθ hd he (ha'.trans hb') (c := sInf S + ε/4 + ε/4) (by
    intro y hy n
    obtain ⟨h₁,h₂⟩ := hi hy
    exact ((hA y (le_of_lt h₂)).2.2 n).trans (add_le_add_left (le_of_lt h₁) _))
  obtain ⟨N,hN⟩ := eventually_atTop.mp ((eventually_gt_atTop A).and h)
  have hlo (t : ℝ) (ht : N ≤ t) : sInf S ≤ X t :=
    csInf_le hb ⟨t,(hN _ ht).1,rfl⟩
  refine ⟨N,fun t ht u hu => ?_⟩
  rw [Real.dist_eq,abs_lt]
  constructor <;> linarith [hlo t ht,hlo u hu,(hN _ ht).2,(hN _ hu).2]

/-- In log-log coordinates the two power maps become translations. -/
lemma growth (M : ℝ → ℝ) (p : ℕ)
    (hc : ∀ t : ℝ, 1 < t → ContinuousAt M t)
    (hl : ∃ b : ℝ, 0 < b ∧ ∀ᶠ T in atTop, b * log T ^ p ≤ M T)
    (hf : ∀ ε : ℝ, 0 < ε → ∀ᶠ T in atTop, ∀ j : ℕ,
      M (T^(2^j : ℕ)) ≤ (1+ε) * ((2:ℝ)^j)^p * M T)
    (hd : ∀ ε : ℝ, 0 < ε → ∀ᶠ T in atTop, M (T^3) ≤ (1+ε) * 3^p * M T) :
    ∃ c > (0 : ℝ), Asymptotics.IsEquivalent atTop M (fun T ↦ c * log T ^ p) := by
  let H (t : ℝ) := exp (exp (log 2 * t))
  let F (T : ℝ) := M T / log T ^ p
  let X (t : ℝ) := log (F (H t))
  have h2 : 0 < log 2 := log_pos (by norm_num)
  have hH : Tendsto H atTop atTop :=
    tendsto_exp_atTop.comp (tendsto_exp_atTop.comp (tendsto_id.const_mul_atTop h2))
  have hp (t : ℝ) : 1 < H t := one_lt_exp_iff.mpr (exp_pos _)
  obtain ⟨b,hb,hLB⟩ := hl
  have hlow : ∀ᶠ T in atTop, b ≤ F T := by
    filter_upwards [hLB,eventually_gt_atTop 1] with T hT ht
    exact (le_div_iff₀ (pow_pos (log_pos ht) _)).mpr hT
  obtain ⟨A,hA⟩ := eventually_atTop.mp (hH.eventually hlow)
  have ha : ∀ᶠ t in atTop, log b ≤ X t ∧ ContinuousAt X t := by
    filter_upwards [eventually_ge_atTop A] with t ht
    have hm : ContinuousAt F (H t) :=
      (hc _ (hp t)).div ((continuousAt_log (by linarith [hp t])).pow p)
        (pow_pos (log_pos (hp t)) _).ne'
    have hht : ContinuousAt H t := by unfold H; fun_prop
    exact ⟨log_le_log hb (hA _ ht),(hm.comp hht).log (hb.trans_le (hA _ ht)).ne'⟩
  have shift (t u : ℝ) (ht : A ≤ t) (hu : 0 ≤ u) (r : ℕ) (hr : 0 < r)
      (he : exp (log 2 * u) = r) (ε : ℝ) (hε : 0 < ε)
      (h : M (H t ^ r) ≤ (1+ε) * (r:ℝ)^p * M (H t)) :
      X (t+u) ≤ X t + ε := by
    have he' : H (t+u) = H t ^ r := by
      unfold H
      rw [mul_add,exp_add,he,mul_comm _ (r:ℝ),exp_nat_mul]
    have hs : F (H (t+u)) ≤ (1+ε) * F (H t) := by
      unfold F
      rw [he',log_pow,mul_pow,← mul_div_assoc,div_mul_eq_div_div]
      exact div_le_div_of_nonneg_right
        ((div_le_iff₀ (by positivity : 0 < (r:ℝ)^p)).mpr (by linarith))
        (pow_pos (log_pos (hp t)) _).le
    have hlog := log_le_log (hb.trans_le (hA (t+u) (by linarith))) hs
    rw [log_mul (by positivity : 1+ε ≠ 0) (hb.trans_le (hA t ht)).ne'] at hlog
    unfold X
    linarith [log_le_sub_one_of_pos (by positivity : 0 < 1+ε)]
  have hf' : ∀ ε : ℝ, 0 < ε → ∀ᶠ t in atTop, ∀ j : ℕ, X (t+j) ≤ X t + ε := by
    intro ε hε
    filter_upwards [hH.eventually (hf _ hε),eventually_ge_atTop A] with t h ht j
    apply shift t j ht (by positivity) (2^j) (by positivity) _ ε hε
    · simpa only [Nat.cast_pow,Nat.cast_ofNat] using h j
    · rw [mul_comm,exp_nat_mul,exp_log (by norm_num : (0:ℝ) < 2)]
      norm_cast
  have hd' : ∀ ε : ℝ, 0 < ε → ∀ᶠ t in atTop, X (t+log 3/log 2) ≤ X t + ε := by
    intro ε hε
    filter_upwards [hH.eventually (hd _ hε),eventually_ge_atTop A] with t h ht
    apply shift t _ ht (div_nonneg (log_pos (by norm_num : (1:ℝ) < 3)).le h2.le) 3
      (by norm_num) _ ε hε
    · simpa only [Nat.cast_ofNat] using h
    · rw [mul_div_cancel₀ _ h2.ne',exp_log (by norm_num : (0:ℝ) < 3)]
      norm_num
  obtain ⟨c,hc'⟩ := converge log_irr (ha.mono fun _ h => h.1) (ha.mono fun _ h => h.2) hf' hd'
  have he := (hc'.comp ((tendsto_log_atTop.comp tendsto_log_atTop).atTop_div_const h2)).rexp
  have hlim : Tendsto F atTop (𝓝 (exp c)) := by
    apply he.congr'
    filter_upwards [hlow,eventually_gt_atTop 1] with T hT ht
    change exp (log (F (exp (exp (log 2 * (log (log T)/log 2)))))) = F T
    rw [mul_div_cancel₀ _ h2.ne',exp_log (log_pos ht),exp_log (by linarith : 0 < T),
      exp_log (hb.trans_le hT)]
  have hq := hlim.div_const (exp c)
  rw [div_self (exp_pos c).ne'] at hq
  refine ⟨exp c,exp_pos c,Asymptotics.isEquivalent_of_tendsto_one (hq.congr ?_)⟩
  intro T
  change M T / log T ^ p / exp c = M T / (exp c * log T ^ p)
  rw [div_div,mul_comm]

theorem main : H1 → H2 → H3 → OMA.R_RiemannZetaMoments_moment_isEquiv_R1.H3 := by
  intro h₁ h₂ h₃ k hk
  refine growth (moment k) (k^2) ?_ (h₁ k hk) (h₂ k hk) (h₃ k hk)
  intro t ht
  have hz : Continuous (fun x : ℝ => riemannZeta (1/2 + Complex.I*x)) := by
    apply continuous_iff_continuousAt.mpr
    intro x
    have hn : (1/2 + Complex.I*x:ℂ) ≠ 1 := by
      intro h
      have h' := congrArg Complex.re h
      norm_num [Complex.mul_re] at h'
    exact (differentiableAt_riemannZeta hn).continuousAt.comp
      (f := fun x : ℝ => 1/2 + Complex.I*x) (by fun_prop)
  have hi := intervalIntegral.continuous_primitive (μ := volume)
    (fun a b => (hz.norm.pow (2*k)).intervalIntegrable a b) 0
  exact (continuousAt_const.div continuousAt_id (by change t ≠ 0; linarith)).mul hi.continuousAt

end OMA.R_RiemannZetaMoments_moment_isEquiv_R1_H3_R1
