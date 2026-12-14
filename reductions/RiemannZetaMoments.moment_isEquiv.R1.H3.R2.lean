import OMAReductions.R_RiemannZetaMoments_moment_isEquiv_R1

-- Reduction RiemannZetaMoments.moment_isEquiv.R1.H3.R2 of step RiemannZetaMoments.moment_isEquiv.R1.H3
-- Credit: @zainhash

/-!
# Critical moments from a signed central sum

For a word a of length k put V(a) = ∏ aᵢ.  Both words use positive letters at
most ceil(4T).  Write L = log T, J = ceil(L log L), m = V(a), n = V(b).
The cutoff W uses the primitive of sin^(2J+1). It goes from 2 to 0 near
log(mn) = k L.  The kernel is the difference of two smoothed endpoints.
At each height U average over r(U) independent increments, each uniform on
[0,U/(r(U) log U)].  The factor with exponent r(U) is the Fourier transform
of the sum of these increments.

The pair A(T) consists of a positive weighted diagonal D and a signed
off-diagonal sum S.  S has only near pairs. The larger product exceeds
T L/(1+4 log L)^2.  The weight threshold also discards both products
above T^(k/2+δ) for every fixed δ>0, once T is large enough.

H1 compares the smoothed primitive G to T D + S on a dyadic interval.
G can be obtained by applying the endpoint averaging to the primitive
of the zeta density. The reflected filter comes from pairing shifts
t ± mπ/(2kL) for odd m. The comparison allows an error relative to G(4T)
and only requires polynomial growth. H2 is a grid-counting limit. H3 is
the remaining cancellation problem. Its lower endpoint excludes exact
cancellation of the leading diagonal.

Below, first sum a fixed multiplicative window. Then absorb the error at
4T by iterating an upper bound with a contracting polynomial term. Finally
undo the endpoint smoothing. The limiting constant is a(1+b), where a
comes from H2 and b from H3.
-/

open Set Filter Topology Real RiemannZetaMoments

namespace OMA.R_RiemannZetaMoments_moment_isEquiv_R1_H3_R2

/-- Smoothed comparison, allowing an error relative to the primitive at 4T. -/
def H1 : Prop :=
  ∀ k : ℕ, 3 ≤ k →
    let A (T : ℝ) : ℝ × ℝ :=
      let L := log T
      let S := Fintype.piFinset fun _ : Fin k => Finset.Icc 1 ⌈4*T⌉₊
      let V (a : Fin k → ℕ) := ∏ i, a i
      let P (a : Fin k → ℕ) := log (V a)
      let J := ⌈L * log L⌉₊
      let B (x : ℝ) := ∫ u in x..π/2, sin u ^ (2*J+1)
      let W (z : (Fin k → ℕ) × (Fin k → ℕ)) :=
        1 + B ((P z.1 + P z.2) * (π/(2*(k:ℝ)*L))) / B 0
      let D := ∑ z ∈ (S ×ˢ S).filter (fun z => V z.1 = V z.2), (V z.1:ℝ)⁻¹ * W z
      let r (U : ℝ) := ⌈(2*(k:ℝ)+1)*log (8*U)⌉₊
      let R := 1 + 2*exp 1*r (2*T)*log (2*T)
      let X := ⌊T*L/(1 + 4*log L)^2⌋₊
      let w (v t : ℝ) := Complex.exp (v * Complex.I * t)
      let E (U v : ℝ) :=
        (1 / (v*Complex.I) * w v U *
          (∫ u in (0:ℝ)..1, w (v*(U/(r U*log U))) u) ^ r U).re
      let C := (((S ×ˢ S).filter (fun z => V z.1 ≠ V z.2)).filter
        (fun z => T*|P z.2 - P z.1| ≤ R)).filter (fun z => ¬(V z.1 ≤ X ∧ V z.2 ≤ X))
      (D, ∑ z ∈ C.filter (fun z => ((8*T)^(2*k:ℕ))⁻¹ ≤ W z),
        let v := P z.2 - P z.1
        (√(V z.1:ℝ))⁻¹ * (√(V z.2:ℝ))⁻¹ * (E (2*T) v - E T v) * W z)
    ∃ G b : ℝ → ℝ,
      (∀ R : ℝ, ∃ C : ℝ, ∀ t ∈ Icc (0:ℝ) R, |G t| ≤ C) ∧
      (∀ᶠ T in atTop, 0 ≤ G T) ∧ (∃ p : ℕ, ∀ᶠ T in atTop, G T ≤ T^p) ∧
      Tendsto b atTop atTop ∧
      Tendsto (fun T => (b T * log (b T)^(k^2))/(T * log T^(k^2))) atTop (𝓝 1) ∧
      (∀ᶠ T in atTop, G (b T) ≤ T * moment k T ∧ T * moment k T ≤ G T) ∧
      ∀ ε : ℝ, 0 < ε → ∀ᶠ T in atTop,
        |G (2*T)-G T-(T*(A T).1+(A T).2)| ≤ ε * (G (4*T)+T*log T^(k^2))

/-- Weighted diagonal, entirely independent of zeta. -/
def H2 : Prop :=
  ∀ k : ℕ, 3 ≤ k →
    let diag (T : ℝ) : ℝ :=
      let L := log T
      let S := Fintype.piFinset fun _ : Fin k => Finset.Icc 1 ⌈4*T⌉₊
      let V (a : Fin k → ℕ) := ∏ i, a i
      let P (a : Fin k → ℕ) := log (V a)
      let J := ⌈L * log L⌉₊
      let B (x : ℝ) := ∫ u in x..π/2, sin u ^ (2*J+1)
      let W (z : (Fin k → ℕ) × (Fin k → ℕ)) :=
        1 + B ((P z.1 + P z.2) * (π/(2*(k:ℝ)*L))) / B 0
      ∑ z ∈ (S ×ˢ S).filter (fun z => V z.1 = V z.2), (V z.1:ℝ)⁻¹ * W z
    ∃ a : ℝ, 0 < a ∧ Tendsto (fun T => diag T / log T^(k^2)) atTop (𝓝 a)

/-- Signed central sum relative to the weighted diagonal. -/
def H3 : Prop :=
  ∀ k : ℕ, 3 ≤ k →
    let A (T : ℝ) : ℝ × ℝ :=
      let L := log T
      let S := Fintype.piFinset fun _ : Fin k => Finset.Icc 1 ⌈4*T⌉₊
      let V (a : Fin k → ℕ) := ∏ i, a i
      let P (a : Fin k → ℕ) := log (V a)
      let J := ⌈L * log L⌉₊
      let B (x : ℝ) := ∫ u in x..π/2, sin u ^ (2*J+1)
      let W (z : (Fin k → ℕ) × (Fin k → ℕ)) :=
        1 + B ((P z.1 + P z.2) * (π/(2*(k:ℝ)*L))) / B 0
      let D := ∑ z ∈ (S ×ˢ S).filter (fun z => V z.1 = V z.2), (V z.1:ℝ)⁻¹ * W z
      let r (U : ℝ) := ⌈(2*(k:ℝ)+1)*log (8*U)⌉₊
      let R := 1 + 2*exp 1*r (2*T)*log (2*T)
      let X := ⌊T*L/(1 + 4*log L)^2⌋₊
      let w (v t : ℝ) := Complex.exp (v * Complex.I * t)
      let E (U v : ℝ) :=
        (1 / (v*Complex.I) * w v U *
          (∫ u in (0:ℝ)..1, w (v*(U/(r U*log U))) u) ^ r U).re
      let C := (((S ×ˢ S).filter (fun z => V z.1 ≠ V z.2)).filter
        (fun z => T*|P z.2 - P z.1| ≤ R)).filter (fun z => ¬(V z.1 ≤ X ∧ V z.2 ≤ X))
      (D, ∑ z ∈ C.filter (fun z => ((8*T)^(2*k:ℕ))⁻¹ ≤ W z),
        let v := P z.2 - P z.1
        (√(V z.1:ℝ))⁻¹ * (√(V z.2:ℝ))⁻¹ * (E (2*T) v - E T v) * W z)
    ∃ b : ℝ, -1 < b ∧
      Tendsto (fun T => (A T).2 / (T*(A T).1)) atTop (𝓝 b)

lemma windowMass_pos (m : ℕ) {T : ℝ} (hT : 1 < T) : 0 < (T * log T^m) :=
  mul_pos (zero_lt_one.trans hT) (pow_pos (Real.log_pos hT) _)

lemma windowMass_top (m : ℕ) : Tendsto (fun T : ℝ => T * log T^m) atTop atTop := by
  apply tendsto_atTop_mono' atTop _ tendsto_id
  filter_upwards [eventually_ge_atTop (0 : ℝ), Real.tendsto_log_atTop.eventually_ge_atTop 1]
    with T hT hl
  exact le_mul_of_one_le_right hT (one_le_pow₀ hl)

lemma windowMass_mono (m : ℕ) {T U : ℝ} (hT : 1 ≤ T) (hTU : T ≤ U) :
    (T * log T^m) ≤ (U * log U^m) := by
  have hl := Real.log_le_log (zero_lt_one.trans_le hT) hTU
  exact mul_le_mul hTU (pow_le_pow_left₀ (Real.log_nonneg hT) hl _)
    (pow_nonneg (Real.log_nonneg hT) _) (zero_le_one.trans (hT.trans hTU))

lemma windowMass_lower (m : ℕ) {T r : ℝ} (hT : 1 < T) (hr : 1 < r) :
    r * (T * log T^m) ≤ ((r*T) * log (r*T)^m) := by
  have ht := zero_lt_one.trans hT
  have hr' := zero_lt_one.trans hr
  have hl := Real.log_le_log ht (le_mul_of_one_le_left ht.le hr.le)
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (Real.log_nonneg hT.le) hl _)
    (mul_pos hr' ht).le

lemma windowMass_ratio (m : ℕ) {r : ℝ} (hr : 0 < r) :
    Tendsto (fun T => ((r*T) * log (r*T)^m) / (T * log T^m)) atTop (𝓝 r) := by
  have hq : Tendsto (fun T => Real.log r / Real.log T) atTop (𝓝 0) :=
    Real.tendsto_log_atTop.const_div_atTop _
  have hp : Tendsto (fun T => r * (Real.log r / Real.log T + 1) ^ m) atTop (𝓝 r) := by
    simpa only [zero_add, one_pow, mul_one] using
      ((hq.add (tendsto_const_nhds (x := (1 : ℝ)))).pow m).const_mul r
  apply hp.congr'
  filter_upwards [eventually_gt_atTop (1 : ℝ)] with T hT
  have ht := zero_lt_one.trans hT
  have hl := (Real.log_pos hT).ne'
  rw [Real.log_mul hr.ne' ht.ne',
    show Real.log r / Real.log T + 1 = (Real.log r + Real.log T) / Real.log T by
      rw [add_div, div_self hl], div_pow]
  field_simp

/-- No eventual bound on I(T)/(T log(T)^m) is assumed. -/
theorem prefix_of_fixed_window {I : ℝ → ℝ} {r c : ℝ} (m : ℕ) (hr : 1 < r)
    (hb : ∀ R : ℝ, ∃ C : ℝ, ∀ T ∈ Icc (0 : ℝ) R, |I T| ≤ C)
    (h : Tendsto (fun T => (I (r*T) - I T) / (T * Real.log T ^ m)) atTop (𝓝 ((r-1)*c))) :
    Tendsto (fun T => I T / (T * Real.log T ^ m)) atTop (𝓝 c) := by
  let E (T : ℝ) := I T - c * (T * log T^m)
  have hr' := zero_lt_one.trans hr
  have hd : Tendsto (fun T => (E (r*T) - E T) / (T * log T^m)) atTop (𝓝 0) := by
    have hl := (h.sub ((windowMass_ratio m hr').const_mul c)).add
      (tendsto_const_nhds (x := c))
    rw [show (r-1)*c - c*r + c = 0 by ring] at hl
    apply hl.congr'
    filter_upwards [eventually_gt_atTop (1 : ℝ)] with T hT
    unfold E
    field_simp [(Real.log_pos hT).ne', (zero_lt_one.trans hT).ne']
    ring
  rw [Metric.tendsto_nhds]
  intro ε hε
  have hp : 0 < ε / 2 * (r - 1) := mul_pos (by positivity) (sub_pos.mpr hr)
  obtain ⟨Z,hZ⟩ := eventually_atTop.mp ((Metric.tendsto_nhds.mp hd) _ hp)
  let A := max 2 Z
  have hA : 1 < A := lt_of_lt_of_le (by norm_num : (1 : ℝ) < 2) (le_max_left _ _)
  have ha := zero_lt_one.trans hA
  have hZA : Z ≤ A := le_max_right _ _
  have hAr : A ≤ r*A := le_mul_of_one_le_left ha.le hr.le
  have herr (T : ℝ) (hT : A ≤ T) :
      |E (r*T) - E T| ≤ (ε/2) * (((r*T) * log (r*T)^m) - (T * log T^m)) := by
    have ht := hA.trans_le hT
    have hh := hZ T (hZA.trans hT)
    rw [Real.dist_eq, sub_zero, abs_div, abs_of_pos (windowMass_pos m ht)] at hh
    refine ((div_lt_iff₀ (windowMass_pos m ht)).mp hh).le.trans ?_
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left (by
      rw [sub_mul, one_mul]
      exact sub_le_sub (windowMass_lower m ht hr) le_rfl) (by positivity)
  obtain ⟨C,hC⟩ := hb (r*A)
  let B := C + |c| * ((r*A) * log (r*A)^m)
  have hbase (T : ℝ) (hT : A ≤ T) (hU : T ≤ r*A) :
      |E T| ≤ ε/2 * (T * log T^m) + B := by
    have ht := hA.trans_le hT
    have hm := windowMass_pos m ht
    refine le_add_of_nonneg_of_le (by positivity) ?_
    calc
      _ ≤ |I T| + |c * (T * log T^m)| := abs_sub _ _
      _ = |I T| + |c| * (T * log T^m) := by rw [abs_mul, abs_of_pos hm]
      _ ≤ B := add_le_add (hC T ⟨ha.le.trans hT, hU⟩)
        (mul_le_mul_of_nonneg_left (windowMass_mono m ht.le hU) (abs_nonneg _))
  have hstep (N : ℕ) : ∀ T : ℝ, A ≤ T → T ≤ r ^ N * A →
      |E T| ≤ (ε/2) * (T * log T^m) + B := by
    induction N with
    | zero =>
      intro T hT hU
      rw [pow_zero, one_mul] at hU
      exact hbase T hT (hU.trans hAr)
    | succ N ih =>
      intro T hT hU
      by_cases hsmall : T ≤ r*A
      · exact hbase T hT hsmall
      have hta : A ≤ T/r := (le_div_iff₀ hr').mpr (by rw [mul_comm]; exact (lt_of_not_ge hsmall).le)
      have htb : T/r ≤ r^N * A := (div_le_iff₀ hr').mpr (by
        rw [pow_succ, mul_right_comm] at hU
        exact hU)
      have he := herr (T/r) hta
      rw [mul_div_cancel₀ _ hr'.ne'] at he
      calc
        _ = |(E T - E (T/r)) + E (T/r)| := by rw [sub_add_cancel]
        _ ≤ |E T - E (T/r)| + |E (T/r)| := abs_add_le _ _
        _ ≤ (ε/2) * ((T * log T^m) - ((T/r) * log (T/r)^m)) +
            ((ε/2) * ((T/r) * log (T/r)^m) + B) := add_le_add he (ih _ hta htb)
        _ = _ := by ring
  have hAll (T : ℝ) (hT : A ≤ T) : |E T| ≤ (ε/2) * (T * log T^m) + B := by
    obtain ⟨N,hN⟩ := ((tendsto_pow_atTop_atTop_of_one_lt hr).eventually_gt_atTop (T/A)).exists
    exact hstep N T hT ((div_lt_iff₀ ha).mp hN).le
  have hsmall : Tendsto (fun T => B / (T * log T^m)) atTop (𝓝 0) :=
    (windowMass_top m).const_div_atTop _
  filter_upwards [eventually_ge_atTop A, hsmall.eventually
    (Iio_mem_nhds (by positivity : 0 < ε/2))] with T hT ht
  have hm := windowMass_pos m (hA.trans_le hT)
  have hident : I T / (T * log T^m) - c = E T / (T * log T^m) := by
    unfold E
    rw [sub_div, mul_div_cancel_right₀ _ hm.ne']
  change dist (I T / (T * log T^m)) c < ε
  rw [Real.dist_eq, hident, abs_div, abs_of_pos hm, div_lt_iff₀ hm]
  exact (hAll T hT).trans_lt (by
    have hB := (div_lt_iff₀ hm).mp ht
    linarith only [hB])

/-- Comparison at the two scales used in the error estimate. -/
lemma boot_mass (k : ℕ) {t : ℝ} (ht : 4 ≤ t) :
    2 * (t * log t^(k^2)) ≤ ((2*t) * log (2*t)^(k^2)) ∧
    ((4*t) * log (4*t)^(k^2)) ≤ (4 * 2^(k^2) : ℝ) * (t * log t^(k^2)) := by
  have ht' : 0 < t := by linarith
  have hl := Real.log_pos (show 1 < t by linarith)
  have hlo : Real.log t ≤ Real.log (2*t) :=
    Real.log_le_log ht' (by linarith)
  have hhi : Real.log (4*t) ≤ 2 * Real.log t := by
    rw [Real.log_mul (by norm_num : (4:ℝ) ≠ 0) ht'.ne']
    linarith only [Real.log_le_log (by norm_num : (0:ℝ) < 4) ht]
  constructor
  · rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hl.le hlo _) (by positivity)
  · have ha := pow_le_pow_left₀ (Real.log_pos (show 1 < 4*t by linarith)).le hhi (k^2)
    rw [mul_pow] at ha
    exact (mul_le_mul_of_nonneg_left ha (show 0 ≤ 4*t by positivity)).trans_eq
      (by ring)

/-- Repeatedly shrink the polynomial part while keeping the same main coefficient. -/
lemma boot_bound {g : ℝ → ℝ} (k : ℕ) {c : ℝ}
    (hg : ∀ R : ℝ, ∃ C : ℝ, ∀ t ∈ Icc (0:ℝ) R, |g t| ≤ C)
    (hp : ∃ p : ℕ, ∀ᶠ T in atTop, g T ≤ T^p)
    (he : ∀ ε : ℝ, 0 < ε → ∀ᶠ T in atTop,
      |g (2*T) - g T - c * (T * log T^(k^2))| ≤ ε * (g (4*T) + (T * log T^(k^2)))) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ᶠ T in atTop, g T ≤ B * (T * log T^(k^2)) := by
  obtain ⟨p,hp⟩ := hp
  let D : ℝ := 4 * 2^(k^2)
  let E : ℝ := 4^(p+1)
  have hD : 0 < D := by unfold D; positivity
  have hE : 0 < E := by unfold E; positivity
  let ε := 1 / (2 * (1+D+E))
  have he₀ : 0 < ε := by unfold ε; positivity
  have hsmall : ε * (1+D+E) = 1/2 := by
    unfold ε
    field_simp
  have hε₁ : ε ≤ 1 := by
    linarith only [hsmall,mul_pos he₀ hD,mul_pos he₀ hE]
  have hεD : ε * D ≤ 1/2 := by
    linarith only [hsmall,he₀,mul_pos he₀ hE]
  have hεE : ε * E ≤ 1/2 := by
    linarith only [hsmall,he₀,mul_pos he₀ hD]
  obtain ⟨R,hR⟩ := eventually_atTop.mp
    ((eventually_ge_atTop (4:ℝ)).and
      (((windowMass_top (k^2)).eventually_ge_atTop 1).and (hp.and (he ε he₀))))
  obtain ⟨C,hC⟩ := hg (2*R)
  let B := max C (2*(|c|+1))
  have hB : 2*(|c|+1) ≤ B := le_max_right _ _
  have hB₀ : 0 ≤ B := by linarith only [hB,abs_nonneg c]
  have hb : B+c+ε*(B*D+1) ≤ 2*B := by
    linarith only [hB,le_abs_self c,hε₁,mul_le_mul_of_nonneg_right hεD hB₀]
  have hpow : 1 + ε*E ≤ 3/4 * (2:ℝ)^(p+1) := by
    have hw : (1:ℝ) ≤ 2^p := one_le_pow₀ (by norm_num)
    rw [pow_succ]
    linarith only [hεE,hw]
  have improve (n : ℕ) (t : ℝ) (ht : R ≤ t) :
      g t ≤ B * (t * log t^(k^2)) + (3/4:ℝ)^n * t^(p+1) := by
    induction n generalizing t with
    | zero =>
      obtain ⟨ht₀,htm,htp,_⟩ := hR t ht
      rw [pow_zero,one_mul]
      apply htp.trans
      exact (pow_le_pow_right₀ (by linarith : 1 ≤ t) (Nat.le_succ p)).trans
        (le_add_of_nonneg_left (mul_nonneg hB₀ (by linarith)))
    | succ n ih =>
      obtain ⟨ht₀,htm,_,_⟩ := hR t ht
      have ht' : 0 < t := by linarith
      by_cases hx : t ≤ 2*R
      · exact (le_abs_self _).trans ((hC t ⟨ht'.le,hx⟩).trans
          ((le_max_left C (2*(|c|+1))).trans
            ((le_mul_of_one_le_right hB₀ htm).trans
              (le_add_of_nonneg_right (by positivity)))))
      · let x := t/2
        have hxR : R ≤ x := by unfold x; linarith
        obtain ⟨hx₀,hxm,_,hxe⟩ := hR x hxR
        have hx' : 0 < x := by linarith
        have hm₀ : 0 ≤ (x * log x^(k^2)) := by linarith
        obtain ⟨hm₂,hm₄⟩ := boot_mass k hx₀
        have ha := (abs_le.mp hxe).2
        have ha' := mul_le_mul_of_nonneg_left
          (ih (4*x) (by linarith : R ≤ 4*x)) he₀.le
        have hb' := mul_le_mul_of_nonneg_right hb hm₀
        have hw := mul_le_mul_of_nonneg_left hm₄ (mul_nonneg he₀.le hB₀)
        have hm := mul_le_mul_of_nonneg_left hm₂ hB₀
        have hu := mul_le_mul_of_nonneg_right hpow
          (show 0 ≤ (3/4:ℝ)^n * x^(p+1) by positivity)
        rw [show t = 2*x by unfold x; ring, pow_succ (3/4:ℝ) n, mul_pow (2:ℝ) x]
        rw [mul_pow] at ha'
        unfold E at hu
        unfold D at hb'
        linarith only [ha,ha',hb',hw,hm,hu,ih x hxR]
  refine ⟨B,hB₀,eventually_atTop.mpr ⟨R,fun t ht => ?_⟩⟩
  have hn := tendsto_pow_atTop_nhds_zero_of_lt_one
    (by norm_num : (0:ℝ) ≤ 3/4) (by norm_num : (3/4:ℝ) < 1)
  have hz := (hn.mul_const (t^(p+1))).const_add (B * (t * log t^(k^2)))
  rw [zero_mul,add_zero] at hz
  exact ge_of_tendsto hz (Eventually.of_forall fun n => improve n t ht)

theorem boot {g : ℝ → ℝ} (k : ℕ) {c : ℝ}
    (hg : ∀ R : ℝ, ∃ C : ℝ, ∀ t ∈ Icc (0:ℝ) R, |g t| ≤ C)
    (hn : ∀ᶠ T in atTop, 0 ≤ g T)
    (hp : ∃ p : ℕ, ∀ᶠ T in atTop, g T ≤ T^p)
    (he : ∀ ε : ℝ, 0 < ε → ∀ᶠ T in atTop,
      |g (2*T) - g T - c * (T * log T^(k^2))| ≤ ε * (g (4*T) + (T * log T^(k^2)))) :
    Tendsto (fun T => (g (2*T)-g T)/(T * log T^(k^2))) atTop (𝓝 c) := by
  obtain ⟨B,hB,hgB⟩ := boot_bound k hg hp he
  let D : ℝ := 4 * 2^(k^2)
  have hD : 0 < D := by unfold D; positivity
  have hf := tendsto_id.const_mul_atTop (by norm_num : (0:ℝ) < 4)
  rw [Metric.tendsto_nhds]
  intro δ hδ
  let ε := δ / (2 * (B*D+1))
  have he₀ : 0 < ε := by unfold ε; positivity
  have heδ : ε * (B*D+1) = δ/2 := by
    unfold ε
    field_simp
  filter_upwards [eventually_ge_atTop (4:ℝ),he ε he₀,
    hf.eventually (hgB.and hn)] with t ht ha hb
  have hm := windowMass_pos (k^2) (show 1 < t by linarith)
  have hu : g (4*t) ≤ B * (D * (t * log t^(k^2))) :=
    hb.1.trans (mul_le_mul_of_nonneg_left (boot_mass k ht).2 hB)
  rw [Real.dist_eq,div_sub' hm.ne',mul_comm ((t * log t^(k^2))) c,abs_div,abs_of_pos hm,div_lt_iff₀ hm]
  apply ha.trans_lt
  calc
    _ ≤ ε * (B * (D * (t * log t^(k^2))) + (t * log t^(k^2))) :=
      mul_le_mul_of_nonneg_left (add_le_add hu le_rfl) he₀.le
    _ = ε * (B*D+1) * (t * log t^(k^2)) := by ring
    _ < _ := by rw [heδ]; nlinarith [mul_pos hδ hm]


lemma ratio (k : ℕ) (A : ℝ → ℝ × ℝ) {a b : ℝ} (ha : 0 < a)
    (hd : Tendsto (fun T => (A T).1 / log T^(k^2)) atTop (𝓝 a))
    (hs : Tendsto (fun T => (A T).2 / (T*(A T).1)) atTop (𝓝 b)) :
    Tendsto (fun T => (T*(A T).1+(A T).2) / (T*log T^(k^2))) atTop (𝓝 (a*(1+b))) := by
  apply (hd.mul (hs.const_add 1)).congr'
  filter_upwards [hd.eventually (lt_mem_nhds ha),eventually_gt_atTop (1:ℝ)] with T hh ht
  have hp := Real.log_pos ht
  have ht' : 0 < T := by linarith
  have hd' : 0 < (A T).1 := (div_pos_iff_of_pos_right (pow_pos hp _)).mp hh
  field_simp

lemma recover (k : ℕ) (A : ℝ → ℝ × ℝ) (c : ℝ) (hc : 0 < c)
    (hA : Tendsto (fun T => (T*(A T).1+(A T).2) / (T*log T^(k^2))) atTop (𝓝 c))
    (hG :
    ∃ G b : ℝ → ℝ,
      (∀ R : ℝ, ∃ C : ℝ, ∀ t ∈ Icc (0:ℝ) R, |G t| ≤ C) ∧
      (∀ᶠ T in atTop, 0 ≤ G T) ∧ (∃ p : ℕ, ∀ᶠ T in atTop, G T ≤ T^p) ∧
      Tendsto b atTop atTop ∧
      Tendsto (fun T => (b T * log (b T)^(k^2))/(T * log T^(k^2))) atTop (𝓝 1) ∧
      (∀ᶠ T in atTop, G (b T) ≤ T * moment k T ∧ T * moment k T ≤ G T) ∧
      ∀ ε : ℝ, 0 < ε → ∀ᶠ T in atTop,
        |G (2*T)-G T-(T*(A T).1+(A T).2)| ≤ ε * (G (4*T)+T*log T^(k^2))
    ) : ∃ d : ℝ, 0 < d ∧
      Asymptotics.IsEquivalent atTop (moment k) (fun T => d*log T^(k^2)) := by
  obtain ⟨G,b,hB,hn,hp,hbt,hbr,hf,he⟩ := hG
  have hg : Tendsto (fun T => G T / (T*log T^(k^2))) atTop (𝓝 c) := by
    apply prefix_of_fixed_window (k^2) (by norm_num : (1:ℝ)<2) hB
    rw [show ((2:ℝ)-1)*c = c by ring]
    apply boot k hB hn hp
    intro ε hε
    have hδ : 0 < ε/2 := by linarith
    filter_upwards [he _ hδ,Metric.tendsto_nhds.mp hA _ hδ,
      eventually_gt_atTop (1:ℝ), (tendsto_id.const_mul_atTop (by norm_num : (0:ℝ)<4)).eventually hn]
      with T h₁ h₂ ht h₃
    have hm := windowMass_pos (k^2) ht
    rw [Real.dist_eq,div_sub' hm.ne',mul_comm (T*log T^(k^2)) c,abs_div,abs_of_pos hm] at h₂
    have hu := ((div_lt_iff₀ hm).mp h₂).le.trans
      (mul_le_mul_of_nonneg_left (le_add_of_nonneg_left (show 0 ≤ G (4*T) from h₃)) hδ.le)
    rw [abs_le] at hu h₁ ⊢
    constructor <;> linarith only [hu,h₁]
  have hm : Tendsto (fun T => moment k T / log T^(k^2)) atTop (𝓝 c) := by
    have hl := (hg.comp hbt).mul hbr
    rw [mul_one] at hl
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le' hl hg
    · filter_upwards [eventually_gt_atTop (1:ℝ),hf,hbt.eventually (eventually_gt_atTop 1)]
        with T ht hh hb
      have ht' : 0 < T := by linarith
      simp only [Function.comp_apply]
      rw [← mul_div_assoc,div_mul_cancel₀ _ (windowMass_pos (k^2) hb).ne']
      exact (div_le_div_of_nonneg_right hh.1 (windowMass_pos (k^2) ht).le).trans_eq
        (mul_div_mul_left _ _ ht'.ne')
    · filter_upwards [eventually_gt_atTop (1:ℝ),hf] with T ht hh
      have ht' : 0 < T := by linarith
      exact (mul_div_mul_left _ _ ht'.ne').symm.le.trans
        (div_le_div_of_nonneg_right hh.2 (windowMass_pos (k^2) ht).le)
  have ht := hm.div_const c
  rw [div_self hc.ne'] at ht
  refine ⟨c,hc,Asymptotics.isEquivalent_of_tendsto_one (ht.congr ?_)⟩
  intro T
  change moment k T / log T^(k^2) / c = moment k T / (c*log T^(k^2))
  rw [div_div,mul_comm]

theorem main : H1 → H2 → H3 → OMA.R_RiemannZetaMoments_moment_isEquiv_R1.H3 := by
  intro h1 h2 h3 k hk
  have h := h1 k hk
  extract_lets -descend A at h
  obtain ⟨a,ha,hd⟩ := h2 k hk
  obtain ⟨b,hb,hs⟩ := h3 k hk
  exact recover k A (a*(1+b)) (mul_pos ha (by linarith)) (ratio k A ha hd hs) h

end OMA.R_RiemannZetaMoments_moment_isEquiv_R1_H3_R2
