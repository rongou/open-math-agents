import OMAReductions.R_oeis_a393880_R1



/-! Proof of Kotěšovec’s growth conjecture for LocalHanna’s reverted theta series A393880. Jacobi’s imaginary transformation and two overlapping inverse charts give the logarithmic singularity. The pole-exponent-one logarithmic transfer of Flajolet–Odlyzko is proved here by Cauchy estimates and dominated convergence on circles inside the unit disk. -/

/-!
# A holomorphic inverse for the far region in OEIS A393880

For every |x|<0.367 with |1-2(x+x²)|>0.78, this file constructs a holomorphic
q with |q|<0.51 satisfying LocalHanna's reverted Jacobi theta equation. It proves
uniqueness in the closed q-disk, including the closed x-region boundaries.
The estimates use a rational dyadic cover evaluated by the kernel, uniform
bounds for the lacunary tail and the Banach contraction principle.
-/

namespace HannaCover

private abbrev Pt := ℚ × ℚ
private def add (a b : Pt) : Pt := (a.1+b.1,a.2+b.2)
private def mul (a b : Pt) : Pt := (a.1*b.1-a.2*b.2,a.1*b.2+a.2*b.1)
private def nrm (a : Pt) := a.1^2+a.2^2
private def val (a : Pt) : ℂ := ⟨a.1,a.2⟩
private theorem val_add (a b : Pt) : val (add a b) = val a + val b := by
  apply Complex.ext <;> simp [val,add]
private theorem val_mul (a b : Pt) : val (mul a b) = val a * val b := by
  apply Complex.ext <;> simp [val,mul]
private theorem norm_val (a : Pt) : ‖val a‖^2 = (nrm a : ℝ) := by
  rw [Complex.sq_norm,Complex.normSq_apply]
  simp [val,nrm,pow_two]
private def subpoly (a : Pt) := add a (mul a a)
private def invseed (a : Pt) := add a (mul (mul a a) (mul a a))
private def pointW (a : Pt) : Pt := (1-2*a.1,-2*a.2)
private theorem v_z (a : Pt) : val (subpoly a) = val a + (val a)^2 := by
  rw [subpoly,val_add,val_mul,pow_two]
private theorem v_c (a : Pt) : val (invseed a) = val a + (val a)^4 := by
  rw [invseed,val_add,val_mul,val_mul]; ring
private theorem v_w (a : Pt) : val (pointW a) = 1-2*val a := by
  apply Complex.ext <;> simp [pointW,val]

private abbrev r0 : ℚ := 367/1000
private abbrev w0 : ℚ := 78/100
private abbrev z0 : ℚ := 49/100
private abbrev c0 : ℚ := 45/100
private def d (h : ℚ) := 3*h/2
private def e (h : ℚ) := d h*(1+2*r0+d h)
private def f (h : ℚ) := e h*(1+4*z0^3)

private def passes (a : Pt) (h : ℚ) : Prop :=
  (r0+d h)^2 < nrm a ∨
  (2*e h < w0 ∧ nrm (pointW (subpoly a)) < (w0-2*e h)^2) ∨
  ((e h < z0 ∧ nrm (subpoly a) < (z0-e h)^2) ∧
    (f h < c0 ∧ nrm (invseed (subpoly a)) < (c0-f h)^2))
private instance (a : Pt) (h : ℚ) : Decidable (passes a h) := by unfold passes; infer_instance

private def cert : ℕ → Pt → ℚ → Bool
  | 0,a,h => decide (passes a h)
  | n+1,a,h => decide (passes a h) ||
      (cert n (a.1-h/2,a.2-h/2) (h/2) && cert n (a.1-h/2,a.2+h/2) (h/2) &&
       cert n (a.1+h/2,a.2-h/2) (h/2) && cert n (a.1+h/2,a.2+h/2) (h/2))

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem certified : cert 8 (0,0) (3/8) = true := by decide +kernel

private def goal (x : ℂ) : Prop :=
  ‖x‖ ≤ (r0 : ℝ) → (w0 : ℝ) ≤ ‖1-2*(x+x^2)‖ →
  ‖x+x^2‖ < (z0 : ℝ) ∧ ‖(x+x^2)+(x+x^2)^4‖ < (c0 : ℝ)

private def inside (x : ℂ) (a : Pt) (h : ℚ) : Prop :=
  |x.re-(a.1 : ℝ)| ≤ (h : ℝ) ∧ |x.im-(a.2 : ℝ)| ≤ (h : ℝ)

private theorem diff_z (x y : ℂ) : ‖(x+x^2)-(y+y^2)‖ ≤ ‖x-y‖*(1+‖x‖+‖y‖) := by
  rw [show (x+x^2)-(y+y^2)=(x-y)*(1+x+y) by ring,norm_mul]
  gcongr
  calc ‖1+x+y‖ ≤ ‖1+x‖+‖y‖ := norm_add_le ..
       _ ≤ 1+‖x‖+‖y‖ := by gcongr; simpa using norm_add_le (1:ℂ) x

private theorem diff_c (x y : ℂ) (s : ℝ) (hx : ‖x‖ ≤ s) (hy : ‖y‖ ≤ s) :
    ‖(x+x^4)-(y+y^4)‖ ≤ ‖x-y‖*(1+4*s^3) := by
  have h0 := (norm_nonneg x).trans hx
  rw [show (x+x^4)-(y+y^4)=(x-y)*(1+(x+y)*(x^2+y^2)) by ring,norm_mul]
  gcongr
  calc ‖1+(x+y)*(x^2+y^2)‖ ≤ 1+‖x+y‖*‖x^2+y^2‖ := by
         exact (norm_add_le (1:ℂ) ((x+y)*(x^2+y^2))).trans_eq (by rw [norm_mul,norm_one])
       _ ≤ 1+(s+s)*(s^2+s^2) := by
         gcongr
         · exact (norm_add_le ..).trans (add_le_add hx hy)
         · exact (norm_add_le ..).trans (by simp only [norm_pow]; gcongr)
       _ = _ := by ring

private theorem near (x : ℂ) (a : Pt) (h : ℚ) (hh : 0 ≤ h) (hin : inside x a h) :
    ‖x-val a‖ ≤ (d h : ℝ) := by
  have h0 : 0 ≤ (h : ℝ) := by exact_mod_cast hh
  apply (Complex.norm_le_sqrt_two_mul_max (x-val a)).trans
  have hmax : max |(x-val a).re| |(x-val a).im| ≤ (h : ℝ) := max_le hin.1 hin.2
  have sq : Real.sqrt 2 ≤ (3/2:ℝ) := by rw [Real.sqrt_le_iff]; norm_num
  calc _ ≤ (3/2:ℝ) * (h:ℝ) := mul_le_mul sq hmax (le_max_of_le_left (abs_nonneg _)) (by norm_num)
       _ = _ := by simp [d]; ring

private theorem upper {a : Pt} {s : ℚ} (hs : 0 < s) (ha : nrm a < s^2) :
    ‖val a‖ < (s : ℝ) := by
  have h : ‖val a‖^2 < (s:ℝ)^2 := by rw [norm_val]; exact_mod_cast ha
  have : 0 < (s:ℝ) := by exact_mod_cast hs
  nlinarith

private theorem passed (a : Pt) (h : ℚ) (hh : 0 ≤ h) (ok : passes a h) (x : ℂ)
    (hin : inside x a h) : goal x := by
  intro hx hw
  have hd := near x a h hh hin
  have hd0 := (norm_nonneg _).trans hd
  have hn : ‖val a‖ ≤ (r0:ℝ)+(d h:ℝ) := by linarith [norm_sub_norm_le x (val a), norm_sub_norm_le (val a) x, norm_sub_rev (val a) x]
  have he : ‖(x+x^2)-val (subpoly a)‖ ≤ (e h:ℝ) := by
    rw [v_z]
    apply (diff_z ..).trans
    calc _ ≤ (d h:ℝ)*(1+(r0:ℝ)+((r0:ℝ)+(d h:ℝ))) := by gcongr
         _ = _ := by simp only [e,Rat.cast_mul,Rat.cast_add,Rat.cast_ofNat,Rat.cast_one]; ring
  rcases ok with bad | bad | good
  · have H : (r0+d h:ℚ)^2 < nrm a := bad
    have H' : ((r0:ℝ)+(d h:ℝ))^2 < ‖val a‖^2 := by rw [norm_val]; exact_mod_cast H
    nlinarith [norm_nonneg (val a)]
  · have hc := upper (sub_pos.mpr bad.1) bad.2
    rw [v_w,v_z] at hc
    have hwSub : ‖(1-2*(x+x^2))-(1-2*val (subpoly a))‖ ≤ 2*(e h:ℝ) := by
      rw [show (1-2*(x+x^2))-(1-2*val (subpoly a))=(-2)*((x+x^2)-val (subpoly a)) by ring,norm_mul]
      simpa using (mul_le_mul_of_nonneg_left he (by norm_num : (0:ℝ) ≤ 2))
    rw [v_z] at hwSub
    simp only [Rat.cast_sub,Rat.cast_mul,Rat.cast_ofNat] at hc
    linarith [norm_sub_norm_le (1-2*(x+x^2)) (1-2*(val a + (val a)^2))]
  · have hz := upper (sub_pos.mpr good.1.1) good.1.2
    have hc := upper (sub_pos.mpr good.2.1) good.2.2
    simp only [Rat.cast_sub] at hz hc
    have hxZ : ‖x+x^2‖ < (z0:ℝ) := by linarith [norm_sub_norm_le (x+x^2) (val (subpoly a))]
    have hnn : (0:ℝ) ≤ (e h:ℝ) := (norm_nonneg _).trans he
    have hD := diff_c (x+x^2) (val (subpoly a)) (z0:ℝ) hxZ.le (by linarith)
    have hF : ‖((x+x^2)+(x+x^2)^4) - val (invseed (subpoly a))‖ ≤ (f h:ℝ) := by
      rw [v_c]
      apply hD.trans
      unfold f
      push_cast
      gcongr
    refine ⟨hxZ,?_⟩
    linarith [norm_sub_norm_le ((x+x^2)+(x+x^2)^4) (val (invseed (subpoly a)))]

private theorem halves (x : ℝ) (a h : ℚ) (hh : 0 ≤ h) (hx : |x-(a:ℝ)| ≤ (h:ℝ)) :
    |x-((a-h/2:ℚ):ℝ)| ≤ ((h/2:ℚ):ℝ) ∨ |x-((a+h/2:ℚ):ℝ)| ≤ ((h/2:ℚ):ℝ) := by
  push_cast
  have h0 : 0 ≤ (h:ℝ) := by exact_mod_cast hh
  rcases abs_le.mp hx with ⟨H1,H2⟩
  rcases le_total x (a:ℝ) with H|H
  · left; rw [abs_le]; constructor <;> linarith
  · right; rw [abs_le]; constructor <;> linarith

private theorem valid (n : ℕ) (a : Pt) (h : ℚ) (hh : 0 ≤ h) (ok : cert n a h = true)
    (x : ℂ) (hin : inside x a h) : goal x := by
  induction n generalizing a h with
  | zero => exact passed a h hh (by simpa [cert] using ok) x hin
  | succ n ih =>
    simp only [cert,Bool.or_eq_true,decide_eq_true_eq,Bool.and_eq_true] at ok
    rcases ok with accept | ⟨⟨⟨sw,nw⟩,se⟩,ne⟩
    · exact passed a h hh accept x hin
    · have h2 : 0 ≤ h/2 := by positivity
      rcases halves x.re a.1 h hh hin.1 with w|e <;> rcases halves x.im a.2 h hh hin.2 with s|n
      · exact ih _ _ h2 sw ⟨w,s⟩
      · exact ih _ _ h2 nw ⟨w,n⟩
      · exact ih _ _ h2 se ⟨e,s⟩
      · exact ih _ _ h2 ne ⟨e,n⟩

/-- The two exact polynomial inequalities used to continue the inverse away from the cusp. -/
theorem far_bounds (x : ℂ) (hx : ‖x‖ ≤ 367/1000) (hw : 78/100 ≤ ‖1-2*(x+x^2)‖) :
    ‖x+x^2‖ < 49/100 ∧ ‖(x+x^2)+(x+x^2)^4‖ < 45/100 := by
  have hin : inside x (0,0) (3/8) := by
    constructor
    · norm_num; linarith [Complex.abs_re_le_norm x]
    · norm_num; linarith [Complex.abs_im_le_norm x]
  have h := valid 8 (0,0) (3/8) (by norm_num) certified x hin
  norm_num [goal,r0,w0,z0,c0] at h
  norm_num at hw ⊢
  exact h hx hw

end HannaCover

namespace HannaCover
open Filter Topology
private noncomputable abbrev R : ℝ := 51/100
private noncomputable abbrev J : ℝ := 55/100
noncomputable def tail (q : ℂ) := ∑' j : ℕ, (-1 : ℂ)^j*q^((j+4)^2)
noncomputable def correction (q : ℂ) := q^4-q^9+tail q

private theorem exp_lower (j : ℕ) : j+16 ≤ (j+4)^2 := by nlinarith [Nat.zero_le (j^2)]
private theorem summ (q : ℂ) (t : ℝ) (ht : 0 ≤ t) (ht' : t < 1) (hq : ‖q‖ ≤ t) :
    Summable (fun j : ℕ => (-1 : ℂ)^j*q^((j+4)^2)) := by
  apply Summable.of_norm_bounded (g:=fun j:ℕ=>t^16*t^j)
    ((summable_geometric_of_lt_one ht ht').mul_left _)
  intro j
  simp only [norm_mul,norm_pow,norm_neg,norm_one,one_pow,one_mul,← pow_add]
  exact (pow_le_pow_left₀ (norm_nonneg _) hq _).trans
    (pow_le_pow_of_le_one ht ht'.le (by simpa [Nat.add_comm] using exp_lower j))

private theorem norm_tail (q : ℂ) (t : ℝ) (ht : 0 ≤ t) (ht' : t < 1) (hq : ‖q‖ ≤ t) :
    ‖tail q‖ ≤ t^16/(1-t) := by
  have g := (hasSum_geometric_of_lt_one ht ht').mul_left (t^16)
  apply (norm_tsum_le_tsum_norm ((summ q t ht ht' hq).norm)).trans
  rw [← div_eq_mul_inv] at g
  rw [← g.tsum_eq]
  apply Summable.tsum_le_tsum _ ((summ q t ht ht' hq).norm) g.summable
  intro j
  simp only [norm_mul,norm_pow,norm_neg,norm_one,one_pow,one_mul,← pow_add]
  exact (pow_le_pow_left₀ (norm_nonneg _) hq _).trans
    (pow_le_pow_of_le_one ht ht'.le (by simpa [Nat.add_comm] using exp_lower j))

private theorem power_diff (x y : ℂ) (s : ℝ) (hx : ‖x‖ ≤ s) (hy : ‖y‖ ≤ s) (m : ℕ) :
    ‖x^(m+1)-y^(m+1)‖ ≤ (m+1:ℝ)*s^m*‖x-y‖ := by
  have hs := (norm_nonneg x).trans hx
  induction m with
  | zero => simp
  | succ m ih =>
    rw [show x^(m+1+1)-y^(m+1+1)=(x^(m+1)-y^(m+1))*x+y^(m+1)*(x-y) by ring]
    calc _ ≤ ‖(x^(m+1)-y^(m+1))*x‖+‖y^(m+1)*(x-y)‖ := norm_add_le ..
         _ ≤ ((m+1:ℝ)*s^m*‖x-y‖)*s + s^(m+1)*‖x-y‖ := by
           simp only [norm_mul,norm_pow]; gcongr
         _ = _ := by push_cast; ring

private theorem slope (k : ℕ) :
    (k+16:ℝ)*R^(k+15) ≤ 16*R^15*J^k := by
  induction k with
  | zero => norm_num
  | succ k ih =>
    have ratio : ((k:ℝ)+1+16)*R ≤ ((k:ℝ)+16)*J := by
      unfold R J; linarith [Nat.cast_nonneg (α:=ℝ) k]
    push_cast
    calc _ = (((k:ℝ)+1+16)*R)*R^(k+15) := by ring
         _ ≤ (((k:ℝ)+16)*J)*R^(k+15) := by gcongr
         _ = (((k:ℝ)+16)*R^(k+15))*J := by ring
         _ ≤ (16*R^15*J^k)*J := by gcongr
         _ = _ := by ring

private theorem lip_tail (x y : ℂ) (hx : ‖x‖ ≤ R) (hy : ‖y‖ ≤ R) :
    ‖tail x-tail y‖ ≤ (16*R^15/(1-J))*‖x-y‖ := by
  have sx := summ x R (by norm_num [R]) (by norm_num [R]) hx
  have sy := summ y R (by norm_num [R]) (by norm_num [R]) hy
  have g := ((hasSum_geometric_of_lt_one (show 0 ≤ J by norm_num [J]) (by norm_num [J])).mul_left
    (16*R^15*‖x-y‖))
  rw [tail,tail,← sx.tsum_sub sy]
  apply (norm_tsum_le_tsum_norm ((sx.sub sy).norm)).trans
  apply le_trans _ (g.tsum_eq.le.trans_eq (by ring))
  apply Summable.tsum_le_tsum _ ((sx.sub sy).norm) g.summable
  intro j
  rw [← mul_sub,norm_mul,norm_pow,norm_neg,norm_one,one_pow,one_mul]
  let k := (j+4)^2-16
  have hk : k+16=(j+4)^2 := by dsimp [k]; have := exp_lower j; omega
  rw [← hk]
  have pd := power_diff x y R hx hy (k+15)
  calc _ ≤ (((k:ℝ)+16)*R^(k+15))*‖x-y‖ := by convert pd using 1; push_cast; ring
       _ ≤ (16*R^15*J^k)*‖x-y‖ := mul_le_mul_of_nonneg_right (slope k) (norm_nonneg _)
       _ ≤ (16*R^15*J^j)*‖x-y‖ := by
         apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
         apply mul_le_mul_of_nonneg_left _ (by norm_num [R])
         apply pow_le_pow_of_le_one (by norm_num [J]) (by norm_num [J])
         dsimp [k]; have := exp_lower j; omega
       _ = _ := by ring

theorem correction_lipschitz (x y : ℂ) (hx : ‖x‖ ≤ 51/100) (hy : ‖y‖ ≤ 51/100) :
    ‖correction x-correction y‖ ≤ (574/1000:ℝ)*‖x-y‖ := by
  have p4 := power_diff x y R hx hy 3
  have p9 := power_diff x y R hx hy 8
  have pT := lip_tail x y hx hy
  rw [correction,correction,show x^4-x^9+tail x-(y^4-y^9+tail y)=
    ((x^4-y^4)-(x^9-y^9))+(tail x-tail y) by ring]
  have a := norm_add_le ((x^4-y^4)-(x^9-y^9)) (tail x-tail y)
  have b := norm_sub_le (x^4-y^4) (x^9-y^9)
  norm_num [R,J] at p4 p9 pT
  linarith [norm_nonneg (x-y)]


theorem defect {z c : ℂ} (h : c=z+z^4) (hz : ‖z‖ ≤ 49/100) (hc : ‖c‖ ≤ 45/100) :
    ‖z+correction c-c‖ ≤ 25/1000 := by
  have hd : ‖c-z‖ ≤ (49/100:ℝ)^4 := by rw [h,add_sub_cancel_left,norm_pow]; gcongr
  have hp4 : ‖c^4-z^4‖ ≤ (49/100:ℝ)^4*(45/100+49/100)*((45/100)^2+(49/100)^2) := by
    rw [show c^4-z^4=(c-z)*(c+z)*(c^2+z^2) by ring,norm_mul,norm_mul]
    apply mul_le_mul _ ((norm_add_le ..).trans (by simp only [norm_pow]; gcongr)) (norm_nonneg _) (by norm_num)
    exact mul_le_mul hd ((norm_add_le ..).trans (add_le_add hc hz)) (norm_nonneg _) (by norm_num)
  have h9 : ‖c^9‖ ≤ (45/100:ℝ)^9 := by rw [norm_pow]; gcongr
  have ht := norm_tail c (45/100) (by norm_num) (by norm_num) hc
  rw [show z+correction c-c = ((c^4-z^4)-c^9)+tail c by unfold correction; rw [h]; ring]
  have a:= norm_add_le ((c^4-z^4)-c^9) (tail c)
  have b:= norm_sub_le (c^4-z^4) (c^9)
  rw [norm_pow] at b
  norm_num at hp4 h9 ht
  linarith

/-- The unique inverse in a fixed disk throughout the far region. The inverse
equation is q=z+q⁴−q⁹+q¹⁶−q²⁵+⋯ where z=x+x². -/
theorem far_root (x : ℂ) (hx : ‖x‖ ≤ 367/1000) (hw : 78/100 ≤ ‖1-2*(x+x^2)‖) :
    ∃! q : ℂ, ‖q‖ ≤ 51/100 ∧ q=(x+x^2)+correction q := by
  let z := x+x^2
  let c := z+z^4
  let F := fun y => z+correction y
  let S := Metric.closedBall c (6/100)
  obtain ⟨hz,hc⟩ := far_bounds x hx hw
  have hc' : ‖c‖ ≤ 45/100 := hc.le
  have hcc : c ∈ S := Metric.mem_closedBall_self (by norm_num)
  have yz {y : ℂ} (h : y∈S) : ‖y‖ ≤ 51/100 := by
    change dist y c ≤ _ at h
    rw [dist_eq_norm] at h
    linarith [norm_sub_norm_le y c]
  have lip {y v : ℂ} (hy : ‖y‖ ≤ 51/100) (hv : ‖v‖ ≤ 51/100) :
      dist (F y) (F v) ≤ (574/1000:ℝ)*dist y v := by
    simpa only [F,dist_eq_norm,add_sub_add_left_eq_sub] using correction_lipschitz y v hy hv
  have maps : Set.MapsTo F S S := by
    intro y hy
    change dist (F y) c ≤ _
    have e : dist (F c) c ≤ 25/1000 := by rw [dist_eq_norm]; exact defect rfl hz.le hc'
    have L := lip (yz hy) (yz hcc)
    change dist y c ≤ _ at hy
    linarith [dist_triangle (F y) (F c) c]
  let K : NNReal := ⟨574/1000,by norm_num⟩
  have contr : ContractingWith K (maps.restrict F S S) := by
    refine ⟨by exact_mod_cast (show (574/1000:ℝ)<1 by norm_num), LipschitzWith.of_dist_le_mul ?_⟩
    intro y v
    exact lip (yz y.property) (yz v.property)
  obtain ⟨q,hq,hfix,_,_⟩ := contr.exists_fixedPoint' Metric.isClosed_closedBall.isComplete maps hcc (edist_ne_top c (F c))
  have hqeq : F q=q := hfix
  refine ⟨q,⟨yz hq,hqeq.symm⟩,?_⟩
  rintro y ⟨hy,ey⟩
  change y=F y at ey
  have L := lip hy (yz hq)
  rw [← ey,hqeq] at L
  exact dist_le_zero.mp (by linarith [dist_nonneg (x:=y) (y:=q)])

theorem root_strict (x q : ℂ) (hx : ‖x‖ ≤ 367/1000) (hw : 78/100 ≤ ‖1-2*(x+x^2)‖)
    (hq : ‖q‖ ≤ 51/100) (he : q=x+x^2+correction q) : ‖q‖ < 51/100 := by
  let z:=x+x^2
  let c:=z+z^4
  obtain ⟨hz,hc⟩ := far_bounds x hx hw
  have hcn : ‖c‖ < 45/100 := hc
  have hD := defect (c:=c) (z:=z) rfl hz.le hcn.le
  have hL := correction_lipschitz q c hq (by linarith)
  have e : q-c=(correction q-correction c)+(z+correction c-c) := by
    change q=z+correction q at he
    linear_combination he
  have B:=norm_add_le (correction q-correction c) (z+correction c-c)
  rw [← e] at B
  linarith [norm_sub_norm_le q c]

end HannaCover

namespace HannaCover

theorem source_tail (q : ℂ) (hq : ‖q‖ ≤ 51/100) :
    (∑' j : ℕ, (-1 : ℂ)^j*q^((j+2)^2)) = correction q := by
  have hs : Summable (fun j : ℕ => (-1 : ℂ)^j*q^((j+2)^2)) := by
    apply Summable.of_norm_bounded (g:=fun j:ℕ=>(51/100:ℝ)^j)
      (summable_geometric_of_lt_one (by norm_num) (by norm_num))
    intro j
    simp only [norm_mul,norm_pow,norm_neg,norm_one,one_pow,one_mul]
    apply (pow_le_pow_left₀ (norm_nonneg _) hq _).trans
    apply pow_le_pow_of_le_one (by norm_num) (by norm_num)
    exact (by omega : j ≤ j+2).trans (Nat.le_self_pow (by decide) _)
  rw [← hs.sum_add_tsum_nat_add 2]
  unfold correction tail
  simp only [Finset.sum_range_succ,Finset.sum_range_zero,zero_add,pow_zero,one_mul,pow_one,
    neg_one_mul,← sub_eq_add_neg]
  congr 1
  apply tsum_congr
  intro j
  rw [pow_add]
  simp

theorem far_theta_root (x : ℂ) (hx : ‖x‖ ≤ 367/1000) (hw : 78/100 ≤ ‖1-2*(x+x^2)‖) :
    ∃! q : ℂ, ‖q‖ ≤ 51/100 ∧
      q=x+x^2+∑' j : ℕ, (-1 : ℂ)^j*q^((j+2)^2) := by
  obtain ⟨q,⟨hq,eq⟩,uq⟩ := far_root x hx hw
  refine ⟨q,⟨hq,by rwa [source_tail q hq]⟩,?_⟩
  rintro y ⟨hy,ey⟩
  exact uq y ⟨hy,by rwa [←source_tail y hy]⟩
end HannaCover

namespace HannaCover
open Filter Topology
open scoped Topology

def farDomain : Set ℂ := {x | ‖x‖<367/1000 ∧ 78/100 < ‖1-2*(x+x^2)‖}

private theorem open_far : IsOpen farDomain :=
  (isOpen_lt continuous_norm continuous_const).inter (isOpen_lt continuous_const (show Continuous (fun x:ℂ => ‖1-2*(x+x^2)‖) by fun_prop))

noncomputable def farBranch (x : ℂ) : ℂ := by
  classical
  exact if h : x ∈ farDomain then Classical.choose (far_root x h.1.le h.2.le) else 0

private theorem chosen {x : ℂ} (h : x∈farDomain) :
    ‖farBranch x‖ ≤ 51/100 ∧ farBranch x=x+x^2+correction (farBranch x) := by
  rw [farBranch,dif_pos h]
  exact (Classical.choose_spec (far_root x h.1.le h.2.le)).1

private theorem branch_lip : LipschitzOnWith 5 farBranch farDomain := by
  apply LipschitzOnWith.of_dist_le_mul
  intro x hx y hy
  obtain ⟨qx,ex⟩ := chosen hx
  obtain ⟨qy,ey⟩ := chosen hy
  have L := correction_lipschitz _ _ qx qy
  have e : farBranch x-farBranch y=((x+x^2)-(y+y^2))+(correction (farBranch x)-correction (farBranch y)) := by
    linear_combination ex-ey
  have H:=norm_add_le ((x+x^2)-(y+y^2)) (correction (farBranch x)-correction (farBranch y))
  rw [←e] at H
  have zz : ‖(x+x^2)-(y+y^2)‖ ≤ 2*‖x-y‖ := by
    rw [show (x+x^2)-(y+y^2)=(1+x+y)*(x-y) by ring,norm_mul]
    apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
    have X : ‖x‖<367/1000 := hx.1
    have Y : ‖y‖<367/1000 := hy.1
    have b := norm_add_le (1:ℂ) x
    rw [norm_one] at b
    linarith [norm_add_le (1+x) y]
  simp only [dist_eq_norm,NNReal.coe_ofNat]
  linarith [norm_nonneg (x-y)]

private theorem corr_diff : DifferentiableOn ℂ correction {q:ℂ | ‖q‖ < 51/100} := by
  have taildiff : DifferentiableOn ℂ tail {q:ℂ | ‖q‖ < 51/100} := by
    apply Complex.differentiableOn_tsum_of_summable_norm (u:=fun j:ℕ=>(51/100:ℝ)^j)
      (summable_geometric_of_lt_one (by norm_num) (by norm_num))
    · intro j; fun_prop
    · exact isOpen_lt continuous_norm continuous_const
    · intro j q hq
      have h : ‖q‖ < 51/100 := hq
      simp only [norm_mul,norm_pow,norm_neg,norm_one,one_pow,one_mul]
      apply (pow_le_pow_left₀ (norm_nonneg _) h.le _).trans
      apply pow_le_pow_of_le_one (by norm_num) (by norm_num)
      exact (by omega : j ≤ j+4).trans (Nat.le_self_pow (by decide) _)
  exact ((differentiableOn_id.pow 4).sub (differentiableOn_id.pow 9)).add taildiff

/-- The unique far-region inverse is holomorphic. -/
theorem farBranch_holomorphic : DifferentiableOn ℂ farBranch farDomain := by
  intro x hx
  obtain ⟨hh,E⟩ := chosen hx
  have hlt := root_strict x _ hx.1.le hx.2.le hh E
  have nb : {q:ℂ | ‖q‖ < 51/100} ∈ 𝓝 (farBranch x) :=
    (isOpen_lt continuous_norm continuous_const).mem_nhds hlt
  have D := (corr_diff (x:=farBranch x) hlt).differentiableAt nb
  have L : ‖deriv correction (farBranch x)‖ ≤ 574/1000 := by
    apply norm_deriv_le_of_lip' (by norm_num)
    filter_upwards [nb] with q hq
    exact correction_lipschitz q _ (le_of_lt hq) hh
  have nonzero : 1-deriv correction (farBranch x)≠0 := by
    intro h
    rw [← sub_eq_zero.mp h,norm_one] at L
    norm_num at L
  have I := (hasDerivAt_id (farBranch x)).sub D.hasDerivAt
  have Z := (hasDerivAt_id x).add ((hasDerivAt_id x).pow 2)
  have EV : ((fun q => q-correction q) ∘ farBranch) =ᶠ[𝓝 x] (fun y=>y+y^2) := by
    filter_upwards [open_far.mem_nhds hx] with y hy
    change farBranch y-correction (farBranch y)=y+y^2
    linear_combination (chosen hy).2
  exact (HasDerivAt.of_comp_left (branch_lip.continuousOn.continuousAt (open_far.mem_nhds hx))
    I Z nonzero EV).differentiableAt.differentiableWithinAt

theorem farBranch_equation {x : ℂ} (hx : x∈farDomain) : ‖farBranch x‖ < 51/100 ∧
    farBranch x = x+x^2+∑' j:ℕ, (-1:ℂ)^j*(farBranch x)^((j+2)^2) := by
  obtain ⟨hn,he⟩ := chosen hx
  exact ⟨root_strict x _ hx.1.le hx.2.le hn he, by rwa [source_tail _ hn]⟩
end HannaCover


namespace LocalHanna
open PowerSeries

noncomputable def truncStep {R : Type*} [CommRing R] (m : ℕ) (F : PowerSeries R) :=
  X + X^2 + ∑ j ∈ Finset.range (m+1), (-1 : PowerSeries R)^j * F^((j+2)^2)

def IsThetaSeries {R : Type*} [CommRing R] (F : PowerSeries R) : Prop :=
  constantCoeff F = 0 ∧ ∀ n, coeff n F = coeff n (truncStep n F)

private theorem raise_pow {R : Type*} [CommRing R] {F G : PowerSeries R} {k e : ℕ}
    (hF : X ∣ F) (hG : X ∣ G) (hd : X^k ∣ F-G) (he : 2 ≤ e) :
    X^(k+1) ∣ F^e-G^e := by
  obtain ⟨j, rfl⟩ : ∃ j, e=j+2 := ⟨e-2,by omega⟩
  rw [show F^(j+2)-G^(j+2)= (F^(j+1)-G^(j+1))*F + (F-G)*G^(j+1) by ring,pow_succ]
  apply dvd_add
  · exact mul_dvd_mul (hd.trans (sub_dvd_pow_sub_pow ..)) hF
  · exact mul_dvd_mul hd (hG.trans (dvd_pow_self _ (by omega)))

private theorem raise_step {R : Type*} [CommRing R] {F G : PowerSeries R} {k : ℕ} (m : ℕ)
    (hF : X ∣ F) (hG : X ∣ G) (hd : X^k ∣ F-G) :
    X^(k+1) ∣ truncStep m F - truncStep m G := by
  simp only [truncStep,add_sub_add_left_eq_sub,← Finset.sum_sub_distrib,← mul_sub]
  apply Finset.dvd_sum
  intro i hi
  exact dvd_mul_of_dvd_right (raise_pow hF hG hd ((show 2 ≤ i+2 by omega).trans (Nat.le_self_pow (by decide) _))) _

private theorem trunc_zero {R : Type*} [CommRing R] {F : PowerSeries R} (m : ℕ)
    (hF : constantCoeff F=0) : constantCoeff (truncStep m F)=0 := by
  simp [truncStep,hF]

private theorem trunc_precision {R : Type*} [CommRing R] {F : PowerSeries R}
    (hF : IsThetaSeries F) {m i : ℕ} (hi : i ≤ m) : coeff i (truncStep m F) = coeff i F := by
  rw [hF.2 i]
  -- Terms beyond the degree in question vanish.
  simp only [truncStep,map_add,map_sum]
  congr 1
  symm
  apply Finset.sum_subset_zero_on_sdiff (Finset.range_mono (by omega : i+1 ≤ m+1)) _ _
  · intro j hj
    have hj' : i<j := by simpa using (Finset.mem_sdiff.mp hj).2
    have hd : X^(i+1) ∣ F^((j+2)^2) :=
      (pow_dvd_pow X ((show i+1 ≤ j+2 by omega).trans (Nat.le_self_pow (by decide) _))).trans (pow_dvd_pow_of_dvd (X_dvd_iff.mpr hF.1) _)
    exact X_pow_dvd_iff.mp (dvd_mul_of_dvd_right hd _) i (by omega)
  · intro j hj; rfl

private theorem agrees {R : Type*} [CommRing R] {F : PowerSeries R} (hF : IsThetaSeries F)
    (m : ℕ) (k : ℕ) (hk : k ≤ m+1) : X^k ∣ F-(truncStep m)^[k] 0 := by
  induction k with
  | zero => simp
  | succ k ih =>
    have orig : X^(k+1) ∣ F-truncStep m F := by
      apply X_pow_dvd_iff.mpr
      intro j hj
      simp [trunc_precision hF (by omega : j ≤ m)]
    have iter0 (j : ℕ) : constantCoeff ((truncStep m)^[j] (0:PowerSeries R))=0 := by
      induction j with
      | zero => simp
      | succ j hj => rw [Function.iterate_succ_apply']; exact trunc_zero _ hj
    have hd := raise_step m (X_dvd_iff.mpr hF.1) (X_dvd_iff.mpr (iter0 k)) (ih (by omega))
    rw [Function.iterate_succ_apply']
    convert dvd_add orig hd using 1; ring

private theorem map_iter (n j : ℕ) :
    PowerSeries.map (Int.castRingHom ℝ) ((OMA.S_oeis_a393880.step n)^[j] 0)
    = (truncStep n)^[j] 0 := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [Function.iterate_succ_apply',Function.iterate_succ_apply']
    simp [truncStep,OMA.S_oeis_a393880.step,ih]

theorem source_coeff (F : PowerSeries ℝ) (hF : IsThetaSeries F) (n : ℕ) :
    (OMA.S_oeis_a393880.a n : ℝ) = coeff n F := by
  have hc := X_pow_dvd_iff.mp (agrees hF n (n+1) le_rfl) n (by omega)
  rw [map_sub,sub_eq_zero] at hc
  rw [hc,←map_iter,coeff_map]
  rfl

end LocalHanna

namespace LocalHanna
open PowerSeries

theorem source_coeff_complex (F : PowerSeries ℂ) (hF : IsThetaSeries F) (n : ℕ) :
    (OMA.S_oeis_a393880.a n : ℂ) = coeff n F := by
  have M (j : ℕ) : PowerSeries.map (Int.castRingHom ℂ) ((OMA.S_oeis_a393880.step n)^[j] 0)
      = (truncStep n)^[j] 0 := by
    induction j with
    | zero => simp
    | succ j ih =>
      rw [Function.iterate_succ_apply',Function.iterate_succ_apply']
      simp [truncStep,OMA.S_oeis_a393880.step,ih]
  have hc := X_pow_dvd_iff.mp (agrees hF n (n+1) le_rfl) n (by omega)
  rw [map_sub,sub_eq_zero] at hc
  rw [hc,←M,coeff_map]
  rfl

end LocalHanna


/-! Normalized derivative at the Jacobi theta cusp for LocalHanna A393880. -/

namespace HannaModular
open Complex Filter Topology
noncomputable section

def alternate (q : ℂ) : ℂ := 2*(∑' j : ℕ,(-1:ℂ)^j*q^(j^2))-1
def cuspError (v : ℂ) : ℂ := ∑' j : ℕ, Complex.exp (-4*v*(j+1)*(j+2))
def nome (v : ℂ) : ℂ := Complex.exp (-(Real.pi:ℂ)^2/(4*v))

private theorem pair_int {g : ℤ→ℂ} {A B : ℕ→ℂ}
    (hA : ∀ j : ℕ, g j = A j) (hB : ∀ j : ℕ, g (-(j+1)) = B j)
    (sA : Summable A) (sB : Summable B) :
    ∑' j, g j = (∑' j, A j)+(∑' j,B j) := by
  have a : Summable (fun n : ℕ=>g n) := by simpa only [hA] using sA
  have b : Summable (fun n : ℕ=>g (-(n+1))) := by simpa only [hB] using sB
  rw [←tsum_nat_add_neg_add_one (Summable.of_nat_of_neg_add_one a b)]
  simp only [hA,hB,sA.tsum_add sB]

private theorem norm_nome_lt (v : ℂ) (h : 0<v.re) : ‖nome v‖<1 := by
  have hv : v≠0 := by rintro rfl; simp at h
  rw [nome,Complex.norm_exp,Real.exp_lt_one_iff]
  have e : -(Real.pi:ℂ)^2/(4*v)= -((Real.pi^2/4:ℝ):ℂ)*v⁻¹ := by push_cast; ring
  rw [e,neg_mul,neg_re,Complex.re_ofReal_mul,Complex.inv_re]
  exact neg_lt_zero.mpr (mul_pos (by positivity) (div_pos h (Complex.normSq_pos.mpr hv)))

private theorem alt_sum {v : ℂ} (h : 0<v.re) :
    Summable (fun j:ℕ=>(-1:ℂ)^j*(nome v)^(j^2)) := by
  apply Summable.of_norm_bounded (g:=fun j:ℕ=>‖nome v‖^j)
    (summable_geometric_of_lt_one (norm_nonneg _) (norm_nome_lt v h))
  intro j
  simp only [norm_mul,norm_pow,norm_neg,norm_one,one_mul,one_pow]
  exact pow_le_pow_of_le_one (norm_nonneg _) (norm_nome_lt v h).le (Nat.le_self_pow (by decide) _)

private theorem cusp_sum {v : ℂ} (h : 0<v.re) :
    Summable (fun j:ℕ=>Complex.exp (-v*(2*j+1)^2)) := by
  have r : Real.exp (-v.re)<1 := Real.exp_lt_one_iff.mpr (by linarith)
  apply Summable.of_norm_bounded (g:=fun j:ℕ=>Real.exp (-v.re)^j)
    (summable_geometric_of_lt_one (Real.exp_nonneg _) r)
  intro j
  rw [Complex.norm_exp,← Real.exp_nat_mul]
  apply Real.exp_le_exp.mpr
  have e : (-(v:ℂ)*(2*(j:ℂ)+1)^2).re= -v.re*(2*(j:ℝ)+1)^2 := by
    convert Complex.re_mul_ofReal (-v) ((2*(j:ℝ)+1)^2) using 1 <;> push_cast <;> simp
  rw [e]
  have J : (j:ℝ) ≤ (2*j+1)^2 := by nlinarith [sq_nonneg (j:ℝ),Nat.cast_nonneg (α:=ℝ) j]
  nlinarith [mul_nonneg (sub_nonneg.mpr J) h.le]

/-- With |q|<1 the modular theta value equals the quadratic input precisely
when q solves the registered theta reversion equation. -/
theorem alternate_eq_iff (q x : ℂ) (hq : ‖q‖ < 1) :
    alternate q = 1-2*x-2*x^2 ↔
      q=x+x^2+∑' j : ℕ,(-1:ℂ)^j*q^((j+2)^2) := by
  let g := fun j : ℕ => (-1:ℂ)^j*q^(j^2)
  have sg : Summable g := by
    apply Summable.of_norm_bounded (g:=fun j:ℕ=>‖q‖^j)
      (summable_geometric_of_lt_one (norm_nonneg _) hq)
    intro j
    simp only [g,norm_mul,norm_pow,norm_neg,norm_one,one_pow,one_mul]
    exact pow_le_pow_of_le_one (norm_nonneg _) hq.le (Nat.le_self_pow (by decide) _)
  have e (j : ℕ) : g (j+2)=(-1:ℂ)^j*q^((j+2)^2) := by simp [g,pow_add]
  have h := (sg.sum_add_tsum_nat_add 2)
  rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero, zero_add] at h
  simp only [e] at h
  change 2*(∑' j,g j)-1=_ ↔ _
  have g0 : g 0=1 := by simp [g]
  have g1 : g 1= -q := by simp [g]
  rw [g0,g1] at h
  constructor
  · intro h0; linear_combination -(h0+2*h)/2
  · intro h0; linear_combination -2*(h0+h)

/-- Jacobi inversion of the exact alternating unilateral series, with its complete dual tail. -/
theorem modular (v : ℂ) (hv : 0<v.re) :
    alternate (nome v) = (2/(((Real.pi:ℂ)/(4*v))^(1/2:ℂ)))*Complex.exp (-v)*(1+cuspError v) := by
  have v0 : v≠0 := by rintro rfl; simp at hv
  have pp : (Real.pi:ℂ)≠0 := by exact_mod_cast Real.pi_ne_zero
  let a : ℂ := (Real.pi:ℂ)/(4*v)
  have ha : 0<a.re := by
    rw [show a=((Real.pi/4:ℝ):ℂ)*v⁻¹ by dsimp [a]; push_cast; ring, Complex.re_ofReal_mul,Complex.inv_re]
    exact mul_pos (by positivity) (div_pos hv (Complex.normSq_pos.mpr v0))
  let g := fun j : ℕ => (-1:ℂ)^j*(nome v)^(j^2)
  have sg : Summable g := alt_sum hv
  have G (j : ℕ) : Complex.exp (-Real.pi*a*(j:ℂ)^2 + 2*Real.pi*(-Complex.I/2)*j)=g j := by
    rw [show -Real.pi*a*(j:ℂ)^2+2*Real.pi*(-Complex.I/2)*j=
      (j:ℂ)*(-(Real.pi:ℂ)*Complex.I)+((j^2:ℕ):ℂ)*(-(Real.pi:ℂ)^2/(4*v)) by dsimp [a]; push_cast; ring,
      Complex.exp_add,Complex.exp_nat_mul,Complex.exp_nat_mul]
    simp [g,nome,Complex.exp_neg,Complex.exp_pi_mul_I]
  have GN (j : ℕ) : Complex.exp (-Real.pi*a* (-(j+1):ℂ)^2 + 2*Real.pi*(-Complex.I/2)*(-(j+1):ℂ))=g (j+1) := by
    rw [show -Real.pi*a* (-(j+1):ℂ)^2+2*Real.pi*(-Complex.I/2)*(-(j+1):ℂ)=
      ((j+1:ℕ):ℂ)*((Real.pi:ℂ)*Complex.I)+(((j+1)^2:ℕ):ℂ)*(-(Real.pi:ℂ)^2/(4*v)) by dsimp [a]; push_cast; ring,
      Complex.exp_add,Complex.exp_nat_mul,Complex.exp_nat_mul]
    simp [g,nome,Complex.exp_pi_mul_I]
  let b := fun j:ℕ => Complex.exp (-v*(2*j+1)^2)
  have sb : Summable b := cusp_sum hv
  have eqdual (j:ℤ) : -Real.pi/a*((j:ℂ)+I*(-I/2))^2 = -v*(2*j+1)^2 := by
    dsimp [a]; field_simp; ring_nf; simp [I_sq,I_pow_four]; ring
  have sd := Complex.tsum_exp_neg_quadratic ha (-I/2)
  simp_rw [eqdual] at sd
  have lhs := pair_int (g:=fun j:ℤ=>Complex.exp (-Real.pi*a*j^2+2*Real.pi*(-I/2)*j))
    G (fun j=>by simpa using GN j) sg ((summable_nat_add_iff 1).mpr sg)
  have rhs := pair_int (g:=fun j:ℤ=>Complex.exp (-v*(2*j+1)^2)) (A:=b) (B:=b)
    (fun j=>by simp [b]) (fun j=>by simp [b]; ring_nf) sb sb
  rw [lhs,rhs] at sd
  have base : (∑' j, g j)=1+∑' j, g (j+1) := by convert sg.tsum_eq_zero_add using 2; simp [g]
  have B : (∑' j,b j)=Complex.exp (-v)*(1+cuspError v) := by
    rw [sb.tsum_eq_zero_add]
    simp only [b,Nat.cast_zero,mul_zero,zero_add,one_pow,mul_one,cuspError,mul_add,mul_one,←tsum_mul_left]
    congr 1
    apply tsum_congr
    intro j
    rw [←Complex.exp_add]
    congr 1
    push_cast;ring
  rw [B] at sd
  change 2*(∑' j,g j)-1 = _
  linear_combination sd+base
theorem normalized (v : ℂ) (hv : 0<v.re) :
    alternate (nome v) = ((4 / Real.sqrt Real.pi : ℝ):ℂ)*v^(1/2:ℂ)*
      Complex.exp (-v)*(1+cuspError v) := by
  rw [modular v hv]
  congr 2
  have hP : 0 < Real.pi/4 := by positivity
  have hV : v≠0 := by rintro rfl; simp at hv
  have e : ((Real.pi:ℂ)/(4*v)) = ((Real.pi/4:ℝ):ℂ)*v⁻¹ := by push_cast; ring
  have arg : v.arg≠Real.pi := fun w => (not_lt_of_ge hv.le) (Complex.arg_eq_pi_iff.mp w).1
  have CP : ∀ (r:ℝ) (u:ℂ), 0<r → u≠0 → ((r:ℂ)*u)^(1/2:ℂ)=(r:ℂ)^(1/2:ℂ)*u^(1/2:ℂ) := by
    intro r u hr hu
    rw [Complex.cpow_def_of_ne_zero (mul_ne_zero (Complex.ofReal_ne_zero.mpr hr.ne') hu),
      Complex.log_ofReal_mul hr hu, add_mul,Complex.exp_add,
      Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr hr.ne'),Complex.cpow_def_of_ne_zero hu,
      Complex.ofReal_log hr.le]
  have SR : ((Real.pi/4:ℝ):ℂ)^(1/2:ℂ)=((Real.sqrt Real.pi / 2 : ℝ):ℂ) := by
    have half : (1/2:ℂ) = ((1/2:ℝ):ℂ) := by norm_num
    rw [half,← Complex.ofReal_cpow hP.le,← Real.sqrt_eq_rpow,Real.sqrt_div Real.pi_pos.le]
    norm_num
  rw [e,CP _ _ hP (inv_ne_zero hV),Complex.inv_cpow _ _ arg,SR]
  push_cast
  field_simp [Complex.cpow_ne_zero_iff.mpr (Or.inl hV)]
  norm_num

/-- Any fixed point of the logarithmic cusp equation yields a root of the
literal defining series. The analytic existence of this fixed point is separate. -/
theorem inverse_of_log_fixed {v x : ℂ} (hv : 0 < v.re) (hw : 1-2*x-2*x^2 ≠ 0)
    (hE : 1+cuspError v ≠ 0)
    (hfix : v = Complex.log (((4/Real.sqrt Real.pi:ℝ):ℂ)/(1-2*x-2*x^2))+
      Complex.log v/2 + Complex.log (1+cuspError v)) :
    nome v = x+x^2 + ∑' j : ℕ,(-1:ℂ)^j*(nome v)^((j+2)^2) := by
  apply (alternate_eq_iff _ _ (norm_nome_lt v hv)).mp
  rw [normalized v hv]
  let C : ℂ := ((4/Real.sqrt Real.pi:ℝ):ℂ)
  have hp : C≠0 := Complex.ofReal_ne_zero.mpr (div_ne_zero (by norm_num) (Real.sqrt_pos.mpr Real.pi_pos).ne')
  have hV : v≠0 := by rintro rfl; simp at hv
  have e := congrArg Complex.exp hfix
  rw [Complex.exp_add,Complex.exp_add,Complex.exp_log (div_ne_zero hp hw),Complex.exp_log hE,
    show Complex.log v/2 = Complex.log v*(1/2:ℂ) by ring,
    ← Complex.cpow_def_of_ne_zero hV] at e
  rw [Complex.exp_neg]
  change C*v^(1/2:ℂ)*(Complex.exp v)⁻¹*(1+cuspError v)=_
  field_simp [Complex.exp_ne_zero v]
  field_simp [hw] at e
  linear_combination -e

end
end HannaModular

namespace HannaModular
open Complex Filter Topology
noncomputable section

private abbrev P (j : ℕ) : ℝ := 4*(j+1)*(j+2)
private def term (j : ℕ) (v : ℂ) : ℂ := Complex.exp (-(P j:ℂ)*v)
private theorem err : cuspError = fun v => ∑' j,term j v := by
  funext v; unfold cuspError; apply tsum_congr; intro j; unfold term P
  push_cast; congr 1; ring

private theorem term_norm (j : ℕ) (v : ℂ) : ‖term j v‖ = Real.exp (-P j*v.re) := by
  rw [term,Complex.norm_exp,neg_mul,Complex.neg_re,Complex.re_ofReal_mul,neg_mul]
private theorem term_bound (r : ℝ) (hr : 0 ≤ r) (v : ℂ) (hv : r ≤ v.re) (j : ℕ) :
    ‖term j v‖ ≤ Real.exp (-8*r)^(j+1) := by
  rw [term_norm,← Real.exp_nat_mul]
  apply Real.exp_le_exp.mpr
  push_cast
  have p : 8*((j:ℝ)+1) ≤ P j := by unfold P; nlinarith [sq_nonneg (j:ℝ),Nat.cast_nonneg (α:=ℝ) j]
  have p0 : 0 ≤ P j := by unfold P; positivity
  nlinarith [mul_nonneg (sub_nonneg.mpr hv) p0, mul_nonneg (sub_nonneg.mpr p) hr]
private theorem exp6 : Real.exp (-6) ≤ (1/400:ℝ) := by
  rw [Real.exp_neg,inv_le_comm₀ (Real.exp_pos _) (by norm_num)]
  have h : (2718/1000:ℝ)^6 ≤ (Real.exp 1)^6 := by
    gcongr; linarith [Real.exp_one_gt_d9]
  rw [←Real.exp_nat_mul] at h
  norm_num at h ⊢; linarith
private theorem tight (j : ℕ) (v : ℂ) (hv : 3/4 ≤ v.re) :
    ‖term j v‖ ≤ (1/400:ℝ)^(j+1) :=
  (term_bound (3/4) (by norm_num) v hv j).trans (by
    apply pow_le_pow_left₀ (Real.exp_nonneg _) _; norm_num; exact exp6)

theorem cuspError_small {v : ℂ} (hv : 3/4 ≤ v.re) : ‖cuspError v‖ ≤ 1/399 := by
  have g := (hasSum_geometric_of_lt_one (show 0 ≤ (1/400:ℝ) by norm_num) (by norm_num)).mul_right (1/400:ℝ)
  have H (j : ℕ) : ‖term j v‖ ≤ ((1/400:ℝ)^j)*(1/400) := by simpa [pow_succ] using tight j v hv
  have S := Summable.of_norm_bounded g.summable H
  rw [err]
  apply (norm_tsum_le_tsum_norm S.norm).trans
  apply (Summable.tsum_le_tsum H S.norm g.summable).trans
  rw [g.tsum_eq];norm_num

private theorem dTerm (j : ℕ) (v : ℂ) : HasDerivAt (term j) (term j v*(-(P j:ℂ))) v := by
  unfold term
  simpa using ((hasDerivAt_id v).const_mul (-(P j:ℂ))).cexp

private theorem baseSeries :
    Summable (fun j:ℕ => Real.exp (-4)^j) := summable_geometric_of_lt_one
      (Real.exp_nonneg _) (by rw [Real.exp_lt_one_iff];norm_num)

private theorem baseBound (j : ℕ) (v : ℂ) (hv : 1/2 < v.re) :
    ‖term j v‖ ≤ Real.exp (-4)^j := by
  have h:=term_bound (1/2) (by norm_num) v hv.le j
  norm_num at h
  exact h.trans (pow_le_pow_of_le_one (Real.exp_nonneg _) (by rw [Real.exp_le_one_iff];norm_num) (by omega))

theorem error_diff {v : ℂ} (hv : 1/2 < v.re) : DifferentiableAt ℂ cuspError v := by
  rw [err]
  have hO : IsOpen {v:ℂ | 1/2 < v.re} := isOpen_lt continuous_const Complex.continuous_re
  apply (Complex.differentiableOn_tsum_of_summable_norm baseSeries (F:=term) _ hO _ v hv).differentiableAt (hO.mem_nhds hv)
  · intro j v hv;exact (dTerm j v).differentiableAt.differentiableWithinAt
  · exact fun j v hv=>baseBound j v hv

private theorem indices (j : ℕ) : (j:ℝ)+1 ≤ (2:ℝ)^j := by
  induction j with
  | zero => norm_num
  | succ j ih => have := one_le_pow₀ (show 1 ≤ (2:ℝ) by norm_num) (n:=j); push_cast; rw [pow_succ];linarith

private theorem dSum {v : ℂ} (hv : 3/4 ≤ v.re) :
    HasSum (fun j : ℕ=>deriv (term j) v) (deriv cuspError v) := by
  have hO : IsOpen {v:ℂ | 1/2 < v.re} := isOpen_lt continuous_const Complex.continuous_re
  have hD := Complex.hasSum_deriv_of_summable_norm baseSeries (F:=term)
    (fun j y _ =>(dTerm j y).differentiableAt.differentiableWithinAt) hO
    (fun j y hy=>baseBound j y hy) (show v∈{v:ℂ | 1/2<v.re} by change 1/2<v.re;linarith)
  rw [err]
  exact hD

private theorem domDeriv {v : ℂ} (hv : 3/4 ≤ v.re) (j : ℕ) :
    ‖deriv (term j) v‖ ≤ (8/400:ℝ)*(1/100)^j := by
    rw [(dTerm j v).deriv,norm_mul,norm_neg,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (show 0 ≤ P j by unfold P; positivity)]
    have p : P j ≤ 8*(4:ℝ)^j := by
      have hi:=indices j
      have hi2 : (j:ℝ)+2 ≤ 2*2^j := by have := one_le_pow₀ (show 1 ≤ (2:ℝ) by norm_num) (n:=j);linarith
      calc P j ≤ 4*(2:ℝ)^j*(2*2^j) := by unfold P; gcongr
           _ = _ := by rw [show (4:ℝ)=2*2 by norm_num,mul_pow];ring
    apply (mul_le_mul (tight j v hv) p (by unfold P; positivity) (by positivity)).trans_eq
    rw [pow_succ,show (1/100:ℝ)=1/400*4 by norm_num,mul_pow];ring

theorem cuspError_deriv_small {v : ℂ} (hv : 3/4 ≤ v.re) : ‖deriv cuspError v‖ ≤ 21/1000 := by
  have hD := dSum hv
  have g := (hasSum_geometric_of_lt_one (show 0 ≤ (1/100:ℝ) by norm_num) (by norm_num)).mul_left (8/400:ℝ)
  rw [←hD.tsum_eq]
  have D := domDeriv hv
  apply (norm_tsum_le_tsum_norm hD.summable.norm).trans
  apply (Summable.tsum_le_tsum D hD.summable.norm g.summable).trans
  rw [g.tsum_eq];norm_num

theorem error_limits {α : Type*} {l : Filter α} {v : α → ℂ}
    (h : Tendsto (fun a => (v a).re) l atTop) :
    Tendsto (fun a => cuspError (v a)) l (𝓝 0) ∧
    Tendsto (fun a => deriv cuspError (v a)) l (𝓝 0) := by
  have ht (j : ℕ) : Tendsto (fun a => term j (v a)) l (𝓝 0) := by
    apply tendsto_zero_iff_norm_tendsto_zero.mpr
    simp only [term_norm]
    have p : 0 < P j := by unfold P; positivity
    exact Real.tendsto_exp_atBot.comp (h.const_mul_atTop_of_neg (neg_lt_zero.mpr p))
  have hb := h.eventually_ge_atTop (3/4)
  constructor
  · have H := tendsto_tsum_of_dominated_convergence baseSeries (f:=fun a j=>term j (v a))
      (g:=fun _=>0) ht (hb.mono (fun a hv j=>baseBound j _ (by linarith)))
    simpa [err] using H
  · have g := (summable_geometric_of_lt_one (show 0 ≤ (1/100:ℝ) by norm_num) (by norm_num)).mul_left (8/400:ℝ)
    have D (j : ℕ) : Tendsto (fun a=>deriv (term j) (v a)) l (𝓝 0) := by
      simp only [(dTerm j _).deriv]
      simpa using (ht j).mul_const (-(P j:ℂ))
    have H := tendsto_tsum_of_dominated_convergence g D (hb.mono (fun a hv j => domDeriv hv j))
    simp only [tsum_zero] at H
    apply H.congr'
    filter_upwards [hb] with a ha
    exact (dSum ha).tsum_eq
end
end HannaModular

namespace HannaModular
open Complex Filter Topology
noncomputable section

def adjust (v : ℂ) := Complex.log v / 2 + Complex.log (1+cuspError v)
def slope (v : ℂ) := v⁻¹/2+(1+cuspError v)⁻¹*deriv cuspError v

private theorem val_log {v : ℂ} (h : 3/4 ≤ v.re) : 0 < (1+cuspError v).re := by
  have he := cuspError_small h
  have p := Complex.abs_re_le_norm (cuspError v)
  rw [Complex.add_re,Complex.one_re]; linarith [(abs_le.mp (p.trans he)).1]

theorem adjust_hasDeriv {v : ℂ} (h : 3/4 ≤ v.re) : HasDerivAt adjust (slope v) v := by
  have D := (error_diff (by linarith : 1/2 < v.re)).hasDerivAt
  have B := (Complex.hasDerivAt_log (Complex.mem_slitPlane_iff.mpr (Or.inl (val_log h)))).comp v
    ((hasDerivAt_const v (1:ℂ)).add D)
  have A := Complex.hasDerivAt_log (Complex.mem_slitPlane_iff.mpr (Or.inl (by linarith : 0 < v.re)))
  change HasDerivAt (fun w => Complex.log w / 2 + Complex.log (1+cuspError w)) _ _
  simpa [slope,Function.comp_def] using (A.div_const 2).fun_add B

theorem slope_small {v : ℂ} (h : 3/4 ≤ v.re) : ‖slope v‖ ≤ 7/10 := by
  have a : 3/4 ≤ ‖v‖ := h.trans (Complex.re_le_norm _)
  have he:=cuspError_small h
  have b : 398/399 ≤ ‖1+cuspError v‖ := by
    have H:=norm_sub_le (1+cuspError v) (cuspError v)
    rw [add_sub_cancel_right,norm_one] at H;linarith
  have ia : ‖v‖⁻¹ ≤ 4/3 := by rw [inv_le_comm₀ (by linarith) (by norm_num)];norm_num;exact a
  have ib : ‖1+cuspError v‖⁻¹ ≤ 399/398 := by
    rw [inv_le_comm₀ (by linarith) (by norm_num)];norm_num;exact b
  apply (norm_add_le ..).trans
  rw [norm_div,norm_inv,norm_mul,norm_inv]
  have e := mul_le_mul ib (cuspError_deriv_small h) (norm_nonneg _) (by norm_num)
  norm_num
  linarith

def half : Set ℂ := {v|3/4 ≤ v.re}
private theorem adjust_lip {a b : ℂ} (ha : a∈half) (hb : b∈half) :
    ‖adjust a-adjust b‖ ≤ (7/10:ℝ)*‖a-b‖ :=
  (convex_halfSpace_re_ge (3/4)).norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun _ hv => (adjust_hasDeriv hv).hasDerivWithinAt) (fun _ hv=>slope_small hv) hb ha

private theorem maps_half {L : ℂ} (h : 94/100 ≤ L.re) {v : ℂ} (hv : v∈half) :
    3/4 < (L+adjust v).re := by
  have ha : 3/4 ≤ ‖v‖ := hv.trans (Complex.re_le_norm _)
  have hLog := (Real.log_le_log (by norm_num : 0 < (3/4:ℝ)) ha)
  have A := Real.one_sub_inv_le_log_of_pos (by norm_num : 0 < (3/4:ℝ))
  have he := cuspError_small hv
  have B := (Complex.abs_re_le_norm (Complex.log (1+cuspError v))).trans
    (Complex.norm_log_one_add_half_le_self (by linarith : ‖cuspError v‖ ≤ 1/2))
  simp only [adjust,Complex.add_re,Complex.div_ofNat_re,Complex.log_re v]
  norm_num at A
  linarith [(abs_le.mp B).1]

theorem parameter (w : ℂ) (hw : w≠0) (hh : ‖w‖ ≤ 84/100) :
    (94/100:ℝ) < (Complex.log (((4/Real.sqrt Real.pi:ℝ):ℂ)/w)).re := by
  rw [Complex.log_re,norm_div,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (by positivity)]
  have hp : Real.sqrt Real.pi < 25/14 := by
    rw [Real.sqrt_lt' (by norm_num)]; linarith [Real.pi_lt_d4]
  have hC : (56/25:ℝ)<4/Real.sqrt Real.pi := by
    rw [lt_div_iff₀ (Real.sqrt_pos.mpr Real.pi_pos)];linarith
  have hh' : (2*(4/3):ℝ) ≤ (4/Real.sqrt Real.pi)/‖w‖ := by
    rw [le_div_iff₀ (norm_pos_iff.mpr hw)];linarith
  have hL:=Real.log_le_log (by norm_num : 0 < (2*(4/3):ℝ)) hh'
  rw [Real.log_mul (by norm_num) (by norm_num)] at hL
  have B := Real.one_sub_inv_le_log_of_pos (by norm_num : 0 < (4/3:ℝ))
  norm_num at B
  linarith [Real.log_two_gt_d9]

theorem cusp_fixed {L : ℂ} (hL : 94/100 ≤ L.re) :
    ∃! v : ℂ, v ∈ half ∧ v = L+adjust v := by
  let F := fun v=>L+adjust v
  have maps : Set.MapsTo F half half := fun v hv => (maps_half hL hv).le
  let K : NNReal := ⟨7/10,by norm_num⟩
  have con : ContractingWith K (maps.restrict F half half) := by
    refine ⟨by exact_mod_cast (show (7/10:ℝ)<1 by norm_num),LipschitzWith.of_dist_le_mul ?_⟩
    intro a b
    change dist (F a.val) (F b.val) ≤ (7/10:ℝ)*dist a.val b.val
    simp only [dist_eq_norm,F]
    change ‖(L+adjust a.val)-(L+adjust b.val)‖ ≤ (7/10:ℝ)*‖a.val-b.val‖
    simpa only [add_sub_add_left_eq_sub] using adjust_lip a.property b.property
  have cls : IsClosed half := isClosed_le continuous_const Complex.continuous_re
  have one : (1:ℂ)∈half := by change (3/4:ℝ) ≤ (1:ℂ).re;norm_num
  obtain ⟨v,hv,hf,_,_⟩ := con.exists_fixedPoint' cls.isComplete maps one (edist_ne_top (1:ℂ) _)
  have E : F v=v := hf
  refine ⟨v,⟨hv,E.symm⟩,?_⟩
  rintro y ⟨hy,ey⟩
  have e : y-v=adjust y-adjust v := by change L+adjust v=v at E; linear_combination ey+E
  have h := adjust_lip hy hv
  rw [← e] at h
  exact sub_eq_zero.mp (norm_eq_zero.mp (by linarith [norm_nonneg (y-v)]))

theorem near_root (x : ℂ) (hw : 1-2*x-2*x^2 ≠ 0) (h : ‖1-2*x-2*x^2‖ ≤ 84/100) :
    ∃ v : ℂ, 3/4 < v.re ∧ nome v = x+x^2+∑' j : ℕ,(-1:ℂ)^j*(nome v)^((j+2)^2) := by
  have hp := parameter _ hw h
  obtain ⟨v,⟨hv,e⟩,_⟩:=cusp_fixed hp.le
  have hv' := maps_half hp.le hv
  rw [←e] at hv'
  refine ⟨v,hv',inverse_of_log_fixed (by linarith) hw ?_ ?_⟩
  · exact fun hn=> by have := val_log hv;rw [hn] at this;simp at this
  · convert e using 1; unfold adjust;ring
def solve (L : ℂ) : ℂ := by
  classical
  exact if h : 94/100 ≤ L.re then Classical.choose (cusp_fixed h) else 1

theorem solve_spec {L : ℂ} (h : 94/100 ≤ L.re) :
    solve L ∈ half ∧ solve L=L+adjust (solve L) := by
  rw [solve,dif_pos h]
  exact (Classical.choose_spec (cusp_fixed h)).1

private theorem solve_lip : LipschitzOnWith 4 solve {L:ℂ | 94/100 ≤ L.re} := by
  apply LipschitzOnWith.of_dist_le_mul
  intro x hx y hy
  obtain ⟨ax,ex⟩:=solve_spec hx
  obtain ⟨ay,ey⟩:=solve_spec hy
  have H:=adjust_lip ax ay
  have e : solve x-solve y=(x-y)+(adjust (solve x)-adjust (solve y)) := by linear_combination ex-ey
  have B:=norm_add_le (x-y) (adjust (solve x)-adjust (solve y))
  rw [←e] at B
  simp only [dist_eq_norm,NNReal.coe_ofNat]
  linarith [norm_nonneg (x-y)]

theorem solve_hasDeriv {L : ℂ} (h : 94/100 < L.re) :
    HasDerivAt solve (1/(1-slope (solve L))) L := by
  have nb : {L:ℂ|94/100 ≤ L.re} ∈ 𝓝 L :=
    Filter.mem_of_superset ((isOpen_lt continuous_const continuous_re).mem_nhds h) (fun (y:ℂ) (hh : (94/100:ℝ)<y.re) => hh.le)
  have A := solve_spec h.le
  have nz : 1-slope (solve L)≠0 := by
    intro e
    have b:=slope_small A.1
    rw [←sub_eq_zero.mp e,norm_one] at b;norm_num at b
  have EV : ((fun v => v-adjust v) ∘ solve) =ᶠ[𝓝 L] id := by
    filter_upwards [nb] with y hy
    change solve y-adjust (solve y)=y
    linear_combination (solve_spec hy).2
  exact HasDerivAt.of_comp_left (solve_lip.continuousOn.continuousAt nb)
    ((hasDerivAt_id _).sub (adjust_hasDeriv A.1)) (hasDerivAt_id L) nz EV

abbrev C0 : ℝ := 4/Real.sqrt Real.pi
def W (x : ℂ) := 1-2*x-2*x^2
def nearDomain : Set ℂ := {x | ‖W x‖ < 84/100 ∧ (C0:ℂ)/W x ∈ Complex.slitPlane}
def nearBranch (x : ℂ) := nome (solve (Complex.log ((C0:ℂ)/W x)))

theorem wn {x : ℂ} (h : x∈nearDomain) : W x≠0 := by
  intro wz
  have H := h.2
  rw [wz,div_zero] at H
  simp at H

theorem nearBranch_holomorphic : DifferentiableOn ℂ nearBranch nearDomain := by
  intro x hx
  have hD : DifferentiableAt ℂ (fun x:ℂ=>(C0:ℂ)/W x) x := by
    unfold W
    fun_prop (disch := exact wn hx)
  have X := ((Complex.hasDerivAt_log hx.2).differentiableAt.comp x hD)
  have hP:=parameter _ (wn hx) hx.1.le
  have Y := (solve_hasDeriv hP).differentiableAt.comp x X
  have hV := (solve_spec hP.le).1
  have H : solve (Complex.log ((C0:ℂ)/W x)) ≠ 0 := by
    intro e
    change 3/4 ≤ (solve _).re at hV
    rw [e] at hV;norm_num at hV
  have N : DifferentiableAt ℂ nome (solve (Complex.log ((C0:ℂ)/W x))) := by
    unfold nome; fun_prop (disch := exact mul_ne_zero (by norm_num) H)
  exact (N.comp x Y).differentiableWithinAt

theorem nearBranch_equation {x : ℂ} (h : x∈nearDomain) :
    nearBranch x=x+x^2+∑' j:ℕ, (-1:ℂ)^j*(nearBranch x)^((j+2)^2) := by
  have hp:=parameter _ (wn h) h.1.le
  have H:=solve_spec hp.le
  have a : 3/4 ≤ (solve (Complex.log ((C0:ℂ)/W x))).re := H.1
  apply inverse_of_log_fixed (by linarith : 0 < (solve (Complex.log ((C0:ℂ)/W x))).re) (wn h)
  · intro e;have p := val_log H.1;rw [e] at p;simp at p
  · convert H.2 using 1;unfold adjust W; ring

end
end HannaModular

namespace HannaModular
open Complex Filter Topology
noncomputable section

theorem adjust_lower {v : ℂ} (hv : v∈half) : -1 ≤ (adjust v).re := by
  have ha : 3/4 ≤ ‖v‖ := hv.trans (Complex.re_le_norm _)
  have hLog := Real.log_le_log (by norm_num : 0 < (3/4:ℝ)) ha
  have A := Real.one_sub_inv_le_log_of_pos (by norm_num : 0 < (3/4:ℝ))
  have he := cuspError_small hv
  have B := (Complex.abs_re_le_norm (Complex.log (1+cuspError v))).trans
    (Complex.norm_log_one_add_half_le_self (by linarith : ‖cuspError v‖ ≤ 1/2))
  simp only [adjust,Complex.add_re,Complex.div_ofNat_re,Complex.log_re v]
  norm_num at A;linarith [(abs_le.mp B).1]

theorem solve_grows {α : Type*} {l : Filter α} {L : α → ℂ}
    (hL : Tendsto (fun a => (L a).re) l atTop) :
    Tendsto (fun a => (solve (L a)).re) l atTop := by
  apply tendsto_atTop.2
  intro b
  filter_upwards [hL.eventually_ge_atTop (94/100), hL.eventually_ge_atTop (b+1)] with a ha hb
  obtain ⟨hh,e⟩:=solve_spec ha
  have A := adjust_lower hh
  have R:=congrArg Complex.re e
  rw [Complex.add_re] at R
  linarith

theorem norm_grows {α : Type*} {l : Filter α} {v : α → ℂ}
    (h : Tendsto (fun a=>(v a).re) l atTop) : Tendsto (fun a=>‖v a‖) l atTop :=
  tendsto_atTop_mono (fun a=>Complex.re_le_norm (v a)) h

theorem inv_limit {α : Type*} {l : Filter α} {v : α→ℂ} (h : Tendsto (fun a=>‖v a‖) l atTop) :
    Tendsto (fun a=>(v a)⁻¹) l (𝓝 0) := by
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  simpa only [norm_inv,Function.comp_def] using tendsto_inv_atTop_zero.comp h

theorem slope_limit {α : Type*} {l : Filter α} {v : α → ℂ}
    (h : Tendsto (fun a => (v a).re) l atTop) :
    Tendsto (fun a=>slope (v a)) l (𝓝 0) := by
  have I:= inv_limit (norm_grows h)
  obtain ⟨E,D⟩:=error_limits h
  have T := (tendsto_const_nhds (x:=(1:ℂ))).add E
  rw [add_zero] at T
  simpa [slope] using ((I.div_const 2).add ((T.inv₀ one_ne_zero).mul D))

theorem complex_log_sublinear {α : Type*} {l : Filter α} {v : α→ℂ}
    (h : Tendsto (fun a=>‖v a‖) l atTop) : Tendsto (fun a=>Complex.log (v a)/(v a)) l (𝓝 0) := by
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  have L := Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp h
  have P := (tendsto_const_nhds (x:=Real.pi)).div_atTop h
  apply squeeze_zero' (Eventually.of_forall (fun _=>norm_nonneg _)) _ (by simpa using L.add P)
  filter_upwards [h.eventually_ge_atTop 1] with a ha
  rw [norm_div,← add_div]
  apply div_le_div_of_nonneg_right _ (norm_nonneg _)
  apply (Complex.norm_le_abs_re_add_abs_im _).trans
  simp only [Complex.log_re,abs_of_nonneg (Real.log_nonneg ha),Complex.log_im]
  exact add_le_add le_rfl (Complex.abs_arg_le_pi _)

theorem solve_equiv {α : Type*} {l : Filter α} {L : α → ℂ}
    (hL : Tendsto (fun a => (L a).re) l atTop) :
    Tendsto (fun a=>solve (L a)/L a) l (𝓝 1) := by
  let v := fun a=>solve (L a)
  have h := solve_grows hL
  have hv := norm_grows h
  have invv := inv_limit hv
  have L1 := complex_log_sublinear hv
  obtain ⟨EE,_⟩ := error_limits h
  have E2 : Tendsto (fun a=>Complex.log (1+cuspError (v a))) l (𝓝 0) := by
    have Z: Tendsto (fun a=>1+cuspError (v a)) l (𝓝 (1:ℂ)) := by simpa using (tendsto_const_nhds (x:=(1:ℂ))).add EE
    simpa [Function.comp_def] using (Complex.hasDerivAt_log (by simp : (1:ℂ)∈Complex.slitPlane)).continuousAt.tendsto.comp Z
  have adj : Tendsto (fun a => adjust (v a)/v a) l (𝓝 0) := by
    convert (L1.div_const 2).add (E2.mul invv) using 1
    · ext a;dsimp [adjust,v];ring
    · simp
  have rev : Tendsto (fun a=>L a/v a) l (𝓝 1) := by
    have H := (tendsto_const_nhds (x:=(1:ℂ))).sub adj
    rw [sub_zero] at H
    apply H.congr'
    filter_upwards [hL.eventually_ge_atTop (94/100), hv.eventually_gt_atTop 0] with a ha hnn
    have eq := (solve_spec ha).2
    change v a=L a+adjust (v a) at eq
    have vn : v a≠0 := norm_pos_iff.mp hnn
    field_simp [vn];linear_combination eq
  simpa [v] using rev.inv₀ one_ne_zero

end
end HannaModular

namespace HannaModular
open Complex Filter Topology
noncomputable section

private theorem bounded_compare {α : Type*} {l : Filter α} {f : α → ℂ} {t : α → ℝ}
    (ht : Tendsto t l atTop) {C : ℝ} (h : ∀ᶠ a in l, ‖f a - (t a:ℂ)‖ ≤ C) :
    Tendsto (fun a=> f a / (t a:ℂ)) l (𝓝 1) := by
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  apply squeeze_zero' (Eventually.of_forall (fun _=>norm_nonneg _)) _ ((tendsto_const_nhds (x:=C)).div_atTop ht)
  filter_upwards [ht.eventually_gt_atTop 0,h] with a ha hb
  rw [show f a/(t a:ℂ)-1=(f a-(t a:ℂ))/(t a:ℂ) by field_simp [Complex.ofReal_ne_zero.mpr ha.ne'],norm_div,
    Complex.norm_real,Real.norm_eq_abs,abs_of_pos ha]
  exact div_le_div_of_nonneg_right hb ha.le

def fac (r : ℝ) (u : ℂ) : ℂ := 1+2*(r:ℂ)^2*u
def par (r : ℝ) (u : ℂ) : ℂ := Complex.log ((C0:ℂ)/W ((r:ℂ)*u))
def logFactor (u : ℂ) : ℂ := 1-Complex.log (1-u)
def parSlope (r : ℝ) (u : ℂ) := 1/(1-u)-2*(r:ℂ)^2/fac r u

theorem normFactor {r : ℝ} (eq : 2*r+2*r^2=1) (u : ℂ) :
    W ((r:ℂ)*u) = (1-u)*fac r u := by
  unfold W fac
  have e : 2*(r:ℂ)+2*(r:ℂ)^2=1 := by exact_mod_cast eq
  linear_combination -u*e

private theorem nice_values {r : ℝ} {l : Filter ℂ} (eq : 2*r+2*r^2=1)
    (hu : Tendsto id l (𝓝 1)) (hne : ∀ᶠ u in l, u≠1) :
    Tendsto (fun u=>(par r u).re) l atTop ∧
      Tendsto (fun u=>logFactor u/par r u) l (𝓝 1) := by
  let t := fun u:ℂ=> -Real.log ‖1-u‖
  have hs : Tendsto (fun u:ℂ=>1-u) l (𝓝[≠] 0) := by
    apply tendsto_nhdsWithin_iff.mpr
    refine ⟨by simpa using (tendsto_const_nhds (x:=(1:ℂ))).sub hu,?_⟩
    filter_upwards [hne] with u h
    exact sub_ne_zero.mpr h.symm
  have hT : Tendsto t l atTop := tendsto_neg_atBot_atTop.comp (Real.tendsto_log_nhdsGT_zero.comp
    (tendsto_norm_nhdsNE_zero.comp hs))
  have B0 : fac r 1≠0 := by
    unfold fac
    norm_cast
    nlinarith [sq_nonneg r]
  have B : Tendsto (fac r) l (𝓝 (fac r 1)) := (show Continuous (fac r) by unfold fac;fun_prop).continuousAt.tendsto.comp hu
  have nz := B.eventually_ne B0
  have hr : Tendsto (fun u=> (par r u).re - t u) l (𝓝 (Real.log C0 - Real.log ‖fac r 1‖)) := by
    apply ((tendsto_const_nhds (x:=Real.log C0)).sub ((Real.continuousAt_log (norm_ne_zero_iff.mpr B0)).tendsto.comp B.norm)).congr'
    filter_upwards [hne,nz] with u hn hf
    have hn' := sub_ne_zero.mpr hn.symm
    have hc : 0<C0 := by unfold C0; positivity
    change Real.log C0 - Real.log ‖fac r u‖ = (Complex.log ((C0:ℂ)/W ((r:ℂ)*u))).re - -Real.log ‖1-u‖
    rw [Complex.log_re,norm_div,show ‖(C0:ℂ)‖=C0 by exact (Complex.norm_of_nonneg hc.le),normFactor eq,norm_mul,
      Real.log_div hc.ne' (mul_ne_zero (norm_ne_zero_iff.mpr hn') (norm_ne_zero_iff.mpr hf)),
      Real.log_mul (norm_ne_zero_iff.mpr hn') (norm_ne_zero_iff.mpr hf)]
    ring
  let D := |Real.log C0 - Real.log ‖fac r 1‖|+1
  have hb : ∀ᶠ u in l, |(par r u).re - t u| < D := hr.abs.eventually_lt_const (lt_add_one _)
  constructor
  · apply tendsto_atTop.2;intro n
    filter_upwards [hT.eventually_ge_atTop (n+D),hb] with u ht hd
    linarith [(abs_lt.mp hd).1]
  · have PL : Tendsto (fun u=>par r u/(t u:ℂ)) l (𝓝 1) := by
      apply bounded_compare hT (C:=D+Real.pi)
      filter_upwards [hb] with u h
      apply (Complex.norm_le_abs_re_add_abs_im _).trans
      simp only [Complex.sub_re,Complex.ofReal_re,Complex.sub_im,Complex.ofReal_im,sub_zero]
      exact add_le_add h.le (show |(par r u).im| ≤ Real.pi by rw [par,Complex.log_im]; exact Complex.abs_arg_le_pi _)
    have ML : Tendsto (fun u=>logFactor u/(t u:ℂ)) l (𝓝 1) := by
      apply bounded_compare hT (C:=1+Real.pi) (Eventually.of_forall ?_)
      intro u
      apply (Complex.norm_le_abs_re_add_abs_im _).trans
      simp [logFactor,t,Complex.log_re,Complex.log_im,Complex.abs_arg_le_pi]
    have H:=ML.div PL one_ne_zero
    rw [div_one] at H
    apply H.congr'
    filter_upwards [hT.eventually_gt_atTop 0] with u ht
    change (logFactor u / (t u:ℂ))/(par r u / (t u:ℂ)) = _
    field_simp [Complex.ofReal_ne_zero.mpr ht.ne']

theorem par_hasDeriv {r : ℝ} {u : ℂ} (eq : 2*r+2*r^2=1) (hd : (r:ℂ)*u ∈ nearDomain) :
    HasDerivAt (par r) (parSlope r u) u := by
  have hw := wn hd
  rw [normFactor eq] at hw
  obtain ⟨h1,hf⟩ := mul_ne_zero_iff.mp hw
  have A : HasDerivAt (fac r) (2*(r:ℂ)^2) u := by
    unfold fac
    simpa only [mul_one,id_eq] using (((hasDerivAt_id u).const_mul (2*(r:ℂ)^2)).const_add 1)
  have B : HasDerivAt (fun y:ℂ=>1-y) (-1) u := by simpa using (hasDerivAt_id u).const_sub 1
  have D := ((hasDerivAt_const u (C0:ℂ)).div (B.mul A) hw)
  have hs := hd.2
  rw [normFactor eq] at hs
  have H := (Complex.hasDerivAt_log hs).comp u D
  unfold par
  simp_rw [normFactor eq]
  apply H.congr_deriv
  have hC : (C0:ℂ)≠0 := Complex.ofReal_ne_zero.mpr (show 0<C0 by unfold C0;positivity).ne'
  dsimp [parSlope];field_simp;ring

theorem nome_hasDeriv {v : ℂ} (hn : v≠0) :
    HasDerivAt nome (nome v * ((Real.pi:ℂ)^2/4)/v^2) v := by
  have D := ((hasDerivAt_const v (-(Real.pi:ℂ)^2)).div ((hasDerivAt_id v).const_mul 4) (mul_ne_zero (by norm_num) hn)).cexp
  apply D.congr_deriv
  dsimp [nome];field_simp;ring

theorem derivative_param {r : ℝ} {u : ℂ} (eq : 2*r+2*r^2=1) (hd : (r:ℂ)*u∈nearDomain) :
    deriv (fun y=>nearBranch ((r:ℂ)*y)) u =
      nome (solve (par r u)) * ((Real.pi:ℂ)^2/4)/(solve (par r u))^2 *
        ((1/(1-slope (solve (par r u)))) * parSlope r u) := by
  have hp : 94/100 < (par r u).re := parameter _ (wn hd) hd.1.le
  have hh := (solve_spec hp.le).1
  have vn : solve (par r u) ≠ 0 := by intro he;rw [he] at hh;norm_num [half] at hh
  exact ((nome_hasDeriv vn).comp u ((solve_hasDeriv hp).comp u (par_hasDeriv eq hd))).deriv

theorem normalized_derivative {r : ℝ} {l : Filter ℂ} (eq : 2*r+2*r^2=1)
    (hu : Tendsto id l (𝓝 1)) (hne : ∀ᶠ u in l, u≠1) (hd : ∀ᶠ u in l, (r:ℂ)*u∈nearDomain) :
    Tendsto (fun u=>deriv (fun y=>nearBranch ((r:ℂ)*y)) u * (1-u) * (logFactor u)^2)
      l (𝓝 ((Real.pi:ℂ)^2/4)) := by
  obtain ⟨hp,hl⟩:=nice_values eq hu hne
  have hg:=solve_grows hp
  have he:=solve_equiv hp
  have I:=inv_limit (norm_grows hg)
  have N : Tendsto (fun u=>nome (solve (par r u))) l (𝓝 1) := by
    have H := ((tendsto_const_nhds (x:=(-(Real.pi:ℂ)^2/4))).mul I).cexp
    simpa [nome,div_eq_mul_inv,mul_assoc,mul_left_comm,mul_comm] using H
  have S : Tendsto (fun u=>1/(1-slope (solve (par r u)))) l (𝓝 1) := by
    simpa using (((tendsto_const_nhds (x:=(1:ℂ))).sub (slope_limit hg)).inv₀ (by simp))
  have Q : Tendsto (fun u=>logFactor u/solve (par r u)) l (𝓝 1) := by
    have Q' := hl.div he one_ne_zero
    rw [div_one] at Q'
    apply Q'.congr'
    filter_upwards [hp.eventually_gt_atTop 0] with u h
    have nz : par r u≠0 := by intro e;rw [e] at h;exact lt_irrefl _ h
    change (logFactor u / par r u) / (solve (par r u) / par r u) = _
    field_simp [nz]
  have B0 : fac r 1≠0 := by unfold fac;norm_cast;nlinarith [sq_nonneg r]
  have B := (show Continuous (fac r) by unfold fac;fun_prop).continuousAt.tendsto.comp hu
  have P : Tendsto (fun u=>parSlope r u*(1-u)) l (𝓝 1) := by
    have K := (tendsto_const_nhds (x:=(1:ℂ))).sub (((tendsto_const_nhds (x:=(1:ℂ))).sub hu).mul ((tendsto_const_nhds (x:=2*(r:ℂ)^2)).div B B0))
    simp only [sub_self,zero_mul,sub_zero] at K
    apply K.congr'
    filter_upwards [hne] with u hn
    change 1-(1-u)*(2*(r:ℂ)^2/fac r u) = parSlope r u*(1-u)
    unfold parSlope;field_simp [sub_ne_zero.mpr hn.symm]
  have T := ((((N.mul_const ((Real.pi:ℂ)^2/4)).mul S).mul P).mul (Q.pow 2))
  simp only [one_mul,mul_one,one_pow] at T
  apply T.congr'
  filter_upwards [hd] with u h
  rw [derivative_param eq h]
  ring

end
end HannaModular


namespace HannaTaylor
open Filter Topology PowerSeries
noncomputable section

def jet (f : ℂ → ℂ) : PowerSeries ℂ := PowerSeries.mk (fun n => iteratedDeriv n f 0 / n.factorial)

theorem coeff_jet (f : ℂ → ℂ) (n : ℕ) : coeff n (jet f) = iteratedDeriv n f 0 / n.factorial := by
  simp [jet]

theorem jet_congr {f g : ℂ→ℂ} (h : f =ᶠ[𝓝 0] g) : jet f = jet g := by
  ext n; rw [coeff_jet,coeff_jet,h.iteratedDeriv_eq n]

theorem jet_const (c : ℂ) : jet (fun _=>c)=C c := by
  ext n
  rw [coeff_jet,coeff_C,iteratedDeriv_const]
  split <;> simp_all

theorem jet_id : jet id = X := by
  ext n
  rw [coeff_jet,coeff_X,iteratedDeriv_id]
  split <;> split <;> simp_all

theorem jet_add {f g : ℂ→ℂ} (hf : AnalyticAt ℂ f 0) (hg : AnalyticAt ℂ g 0) :
    jet (fun x=>f x+g x)=jet f+jet g := by
  ext n
  rw [map_add,coeff_jet,coeff_jet,coeff_jet,iteratedDeriv_fun_add hf.contDiffAt hg.contDiffAt,add_div]

theorem jet_mul {f g : ℂ→ℂ} (hf : AnalyticAt ℂ f 0) (hg : AnalyticAt ℂ g 0) :
    jet (fun x=>f x*g x)=jet f*jet g := by
  ext n
  rw [coeff_jet,iteratedDeriv_fun_mul hf.contDiffAt hg.contDiffAt,coeff_mul,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,Finset.sum_div]
  apply Finset.sum_congr rfl
  intro i hi
  simp only [coeff_jet]
  have h : (n.choose i:ℂ)*(i.factorial:ℂ)*((n-i).factorial:ℂ)=n.factorial := by
    exact_mod_cast Nat.choose_mul_factorial_mul_factorial (Nat.le_of_lt_succ (Finset.mem_range.mp hi))
  field_simp [Nat.factorial_ne_zero n,Nat.factorial_ne_zero i,Nat.factorial_ne_zero (n-i)]
  linear_combination iteratedDeriv i f 0 * iteratedDeriv (n-i) g 0 * h

theorem jet_pow {f : ℂ→ℂ} (hf : AnalyticAt ℂ f 0) (e : ℕ) :
    jet (fun x=>f x^e)=(jet f)^e := by
  induction e with
  | zero => simp [jet_const]
  | succ e ih =>
    simp only [pow_succ]
    rw [jet_mul (f:=fun x=>f x^e) (hf.pow e) hf,ih]

theorem jet_sum {ι : Type*} (s : Finset ι) (f : ι→ℂ→ℂ) (h : ∀ i∈s, AnalyticAt ℂ (f i) 0) :
    jet (fun x=>∑ i∈s,f i x)=∑ i∈s,jet (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [jet_const]
  | insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    rw [jet_add (h i (by simp)) (Finset.analyticAt_fun_sum s (fun j hj=>h j (by simp [hj]))),ih (fun j hj=>h j (by simp [hj]))]

end
end HannaTaylor


namespace HannaTaylor
open Filter Topology PowerSeries HannaCover
noncomputable section

private def expn (n j : ℕ) := (j+(n+1)+2)^2-(n+1)
private def rem (n : ℕ) (q : ℂ) := ∑' j:ℕ, (-1:ℂ)^(j+(n+1))*q^(expn n j)

private theorem growing (n j : ℕ) : j+n+1≤(j+(n+1)+2)^2 :=
  (by omega : j+n+1 ≤ j+(n+1)+2).trans (Nat.le_self_pow (by decide) _)

private theorem rem_analytic (n : ℕ) {q : ℂ} (hq : ‖q‖ < 51/100) : AnalyticAt ℂ (rem n) q := by
  have op : IsOpen {q:ℂ|‖q‖<51/100} := isOpen_lt continuous_norm continuous_const
  apply DifferentiableOn.analyticAt (s:={q:ℂ | ‖q‖<51/100}) _ (op.mem_nhds hq)
  apply Complex.differentiableOn_tsum_of_summable_norm (u:=fun j:ℕ=>(51/100:ℝ)^j)
    (summable_geometric_of_lt_one (by norm_num) (by norm_num))
  · intro j;fun_prop
  · exact op
  · intro j z hz
    simp only [norm_mul,norm_pow,norm_neg,norm_one,one_pow,one_mul]
    apply (pow_le_pow_left₀ (norm_nonneg _) (le_of_lt hz) _).trans
    apply pow_le_pow_of_le_one (by norm_num) (by norm_num)
    unfold expn;have :=growing n j;omega

theorem local_split (n : ℕ) {q : ℂ} (hq : ‖q‖ < 51/100) :
    (∑' j:ℕ, (-1:ℂ)^j*q^((j+2)^2)) =
    (∑ j∈Finset.range (n+1), (-1:ℂ)^j*q^((j+2)^2)) + q^(n+1)*rem n q := by
  have hs : Summable (fun j:ℕ=>(-1:ℂ)^j*q^((j+2)^2)) := by
    apply Summable.of_norm_bounded (g:=fun j:ℕ=>(51/100:ℝ)^j)
      (summable_geometric_of_lt_one (by norm_num) (by norm_num))
    intro j
    simp only [norm_mul,norm_pow,norm_neg,norm_one,one_pow,one_mul]
    apply (pow_le_pow_left₀ (norm_nonneg _) hq.le _).trans
    apply pow_le_pow_of_le_one (by norm_num) (by norm_num)
    exact (by omega : j≤j+2).trans (Nat.le_self_pow (by decide) _)
  rw [←hs.sum_add_tsum_nat_add (n+1)]
  congr 1
  rw [rem,←tsum_mul_left]
  apply tsum_congr
  intro j
  have he : n+1 + expn n j = (j+(n+1)+2)^2 := by unfold expn;have :=growing n j;omega
  rw [mul_left_comm,←pow_add,he]

private theorem fd_open : IsOpen farDomain :=
  (isOpen_lt continuous_norm continuous_const).inter (isOpen_lt continuous_const (show Continuous (fun x:ℂ => ‖1-2*(x+x^2)‖) by fun_prop))
private theorem fd_zero : (0:ℂ)∈farDomain := by norm_num [farDomain]
theorem far_analytic : AnalyticAt ℂ farBranch 0 :=
  farBranch_holomorphic.analyticAt (fd_open.mem_nhds fd_zero)

theorem far_zero : farBranch 0=0 := by
  have h := farBranch_equation fd_zero
  have u := far_theta_root 0 (by norm_num) (by norm_num)
  apply (u.unique ⟨h.1.le,h.2⟩ ?_)
  norm_num

private def head (n : ℕ) (z : ℂ) :=
  z+z^2+∑ j∈Finset.range (n+1), (-1:ℂ)^j*(farBranch z)^((j+2)^2)

private theorem head_analytic (n : ℕ) : AnalyticAt ℂ (head n) 0 := by
  unfold head
  have := far_analytic
  fun_prop

private theorem split_jet (n : ℕ) :
    jet farBranch = jet (head n)+(jet farBranch)^(n+1)*jet (fun z=>rem n (farBranch z)) := by
  have ha : AnalyticAt ℂ (fun z=>rem n (farBranch z)) 0 := (rem_analytic n (farBranch_equation fd_zero).1).comp far_analytic
  have e : farBranch =ᶠ[𝓝 0] (fun z=>head n z+(farBranch z)^(n+1)*rem n (farBranch z)) := by
    filter_upwards [fd_open.mem_nhds fd_zero] with z hz
    obtain ⟨b,h⟩:=farBranch_equation hz
    rw [local_split n b] at h
    unfold head
    linear_combination h
  refine (jet_congr e).trans ?_
  rw [jet_add (head_analytic n) (by exact (far_analytic.pow (n+1)).mul ha),
    jet_mul (f:=fun z=>(farBranch z)^(n+1)) (far_analytic.pow _) ha,jet_pow far_analytic]

private theorem head_jet (n : ℕ) : jet (head n) = LocalHanna.truncStep n (jet farBranch) := by
  have aa : AnalyticAt ℂ id (0:ℂ) := analyticAt_id
  let f := fun (j:ℕ) (z:ℂ) => (-1:ℂ)^j * (farBranch z)^((j+2)^2)
  have hf (j:ℕ) : AnalyticAt ℂ (f j) 0 := analyticAt_const.mul (far_analytic.pow _)
  have J (j:ℕ) : jet (f j)=(-1:PowerSeries ℂ)^j*(jet farBranch)^((j+2)^2) := by
    rw [show f j = (fun z=>(-1:ℂ)^j*(farBranch z)^((j+2)^2)) by rfl,
       jet_mul (f:=fun _=>(-1:ℂ)^j) (g:=fun z=>(farBranch z)^((j+2)^2)) analyticAt_const (far_analytic.pow _),jet_const,jet_pow far_analytic]
    simp
  change jet (fun z=>(id z + (id z)^2)+∑ j∈Finset.range (n+1), f j z) = _
  rw [jet_add (aa.fun_add (aa.fun_pow 2)) ((Finset.range (n+1)).analyticAt_fun_sum (fun j _=>hf j)),
    jet_add aa (g:=fun z=>(id z)^2) (aa.pow 2),jet_pow aa,jet_id,jet_sum _ f (fun j _=>hf j)]
  simp only [LocalHanna.truncStep,J]

theorem far_formal : LocalHanna.IsThetaSeries (jet farBranch) := by
  have h0 : constantCoeff (jet farBranch)=0 := by rw [←coeff_zero_eq_constantCoeff_apply,coeff_jet];simp [far_zero]
  refine ⟨h0,fun n=>?_⟩
  have d := dvd_mul_of_dvd_left (pow_dvd_pow_of_dvd (X_dvd_iff.mpr h0) (n+1)) (jet (fun z=>rem n (farBranch z)))
  have h := congrArg (coeff n) (split_jet n)
  rwa [map_add,X_pow_dvd_iff.mp d n (by omega),add_zero,head_jet] at h

end
end HannaTaylor


namespace HannaTaylor
open Filter Topology PowerSeries HannaCover
noncomputable section

def sourceSeries : PowerSeries ℝ := PowerSeries.mk (fun n=>(OMA.S_oeis_a393880.a n:ℝ))

theorem source_to_far : PowerSeries.map Complex.ofRealHom sourceSeries = jet farBranch := by
  ext n
  simpa [sourceSeries,coeff_map] using LocalHanna.source_coeff_complex _ far_formal n

theorem source_isTheta : LocalHanna.IsThetaSeries sourceSeries := by
  have E:=far_formal
  rw [←source_to_far] at E
  refine ⟨?_,fun n=>?_⟩
  · apply Complex.ofReal_injective
    have h := E.1
    rw [←coeff_zero_eq_constantCoeff_apply,coeff_map] at h
    rw [coeff_zero_eq_constantCoeff_apply] at h
    simpa using h
  · apply Complex.ofReal_injective
    have he:=E.2 n
    have C (n:ℕ) : LocalHanna.truncStep n (PowerSeries.map Complex.ofRealHom sourceSeries) =
      PowerSeries.map Complex.ofRealHom (LocalHanna.truncStep n sourceSeries) := by simp [LocalHanna.truncStep]
    rw [C,coeff_map,coeff_map] at he
    exact he

private theorem iter_analytic {f : ℂ→ℂ} {z : ℂ} (hf : AnalyticAt ℂ f z) (n : ℕ) :
    AnalyticAt ℂ (iteratedDeriv n f) z := by
  induction n with
  | zero => simpa using hf
  | succ n ih => rw [iteratedDeriv_succ];exact ih.deriv

private theorem scale_iter {f : ℂ→ℂ} (r z : ℂ) (hf : AnalyticAt ℂ f (r*z)) (n : ℕ) :
    iteratedDeriv n (fun w=>f (r*w)) z = r^n*iteratedDeriv n f (r*z) := by
  induction n generalizing z with
  | zero => simp
  | succ n ih =>
    have H : (fun w=>iteratedDeriv n (fun q=>f (r*q)) w) =ᶠ[𝓝 z] (fun w=>r^n*iteratedDeriv n f (r*w)) := by
      have T : Tendsto (fun w:ℂ=>r*w) (𝓝 z) (𝓝 (r*z)) := (continuous_const.mul continuous_id).continuousAt
      filter_upwards [T.eventually hf.eventually_analyticAt] with w hw using ih w hw
    rw [iteratedDeriv_succ,H.deriv_eq]
    have D := ((iter_analytic hf n).differentiableAt.hasDerivAt.comp z ((hasDerivAt_id z).const_mul r)).const_mul (r^n)
    rw [iteratedDeriv_succ,pow_succ]
    exact D.deriv.trans (by ring)

theorem source_taylor {Q : ℂ→ℂ} {r : ℝ} (hQ : DifferentiableOn ℂ Q (Metric.ball 0 1))
    (h0 : Q =ᶠ[𝓝 0] fun u=>farBranch ((r:ℂ)*u)) {u : ℂ} (hu : ‖u‖<1) :
    HasSum (fun n : ℕ=> ((coeff (n+1) sourceSeries:ℝ):ℂ)*(n+1)*(r:ℂ)^(n+1)*u^n) (deriv Q u) := by
  have D : DifferentiableOn ℂ (deriv Q) (Metric.ball 0 1) := hQ.deriv Metric.isOpen_ball
  have h:=Complex.hasSum_taylorSeries_on_ball D (show u∈Metric.ball 0 1 by simpa [Metric.mem_ball] using hu)
  apply h.congr_fun
  intro n
  have he := LocalHanna.source_coeff_complex _ far_formal (n+1)
  rw [coeff_jet] at he
  have hd := h0.iteratedDeriv_eq (n+1)
  rw [scale_iter (r:ℂ) 0 (by simpa using far_analytic),mul_zero] at hd
  have fac : (↑(n+1).factorial:ℂ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero _
  rw [eq_div_iff fac] at he
  simp only [smul_eq_mul,sub_zero,←iteratedDeriv_succ',hd,←he,Nat.factorial_succ, Nat.cast_mul,Nat.cast_add,Nat.cast_one]
  simp only [sourceSeries,coeff_mk,Complex.ofReal_intCast]
  field_simp [Nat.factorial_ne_zero n]

end
end HannaTaylor

open Filter Topology

namespace LocalHanna
open Filter Topology PowerSeries

/-- The fixed slit disk at the dominant point, in the variable normalized to radius one. -/
def slit : Set ℂ := {u | ‖u‖ < 1001/1000 ∧ 1-u ∈ Complex.slitPlane}

/-- Logarithmic singularity of an ordinary generating function at its unique dominant point. -/
def LogDerivativeModel (c : ℕ → ℝ) (g : ℂ → ℂ) (K : ℝ) : Prop :=
  DifferentiableOn ℂ g slit ∧
  (∀ u : ℂ, ‖u‖ < 1 → HasSum (fun n : ℕ => (c n : ℂ) * u^n) (g u)) ∧
  Tendsto (fun u : ℂ => g u * (1-u) * (1-Complex.log (1-u))^2) (𝓝[slit] 1) (𝓝 (K : ℂ))

end LocalHanna


namespace HannaGlue
open Complex Filter Topology HannaModular
open scoped ComplexConjugate
noncomputable section

def Q (z : ℂ) : ℂ := nome (solve (Complex.log ((C0:ℂ)/(1-2*z))))
def goodZ (z : ℂ) : Prop := ‖1-2*z‖ < 84/100 ∧ 0 < (1-2*z).re

theorem left_slit {w : ℂ} (h : 0<w.re) : (C0:ℂ)/w∈Complex.slitPlane := by
  apply Complex.mem_slitPlane_iff.mpr <| Or.inl ?_
  have hn : w≠0 := by rintro rfl; norm_num at h
  simp only [Complex.div_re, Complex.ofReal_re,Complex.ofReal_im,zero_mul,zero_div,add_zero]
  exact div_pos (mul_pos (by dsimp [C0]; positivity) h) (Complex.normSq_pos.mpr hn)

theorem Q_cont {z:ℂ} (hz : goodZ z) : ContinuousAt Q z := by
  let w := 1-2*z
  have hw : w ≠ 0 := by intro e;have a : 0<w.re := hz.2;rw [e] at a;norm_num at a
  have hsl := left_slit hz.2
  have hp := parameter _ hw hz.1.le
  have hv := (solve_spec hp.le).1
  have hv0 : solve (Complex.log ((C0:ℂ)/w)) ≠ 0 := by
    intro e;change 3/4≤(solve _).re at hv;rw [e] at hv;norm_num at hv
  have C : ContinuousAt (fun z:ℂ=>(C0:ℂ)/(1-2*z)) z := by fun_prop (disch := exact hw)
  have N : ContinuousAt nome (solve (Complex.log ((C0:ℂ)/w))) := by
    unfold nome;fun_prop (disch := exact mul_ne_zero (by norm_num) hv0)
  have D : ContinuousAt (fun a:ℂ=>Complex.log ((C0:ℂ)/(1-2*a))) z :=
    ContinuousAt.comp (f:=fun a:ℂ=>(C0:ℂ)/(1-2*a)) (g:=Complex.log) (x:=z) (Complex.hasDerivAt_log hsl).continuousAt C
  exact ContinuousAt.comp (f:=fun a:ℂ=>solve (Complex.log ((C0:ℂ)/(1-2*a)))) N (ContinuousAt.comp (f:=fun a:ℂ=>Complex.log ((C0:ℂ)/(1-2*a))) (solve_hasDeriv hp).continuousAt D)

theorem Q_equation {z : ℂ} (hz : goodZ z) :
    Q z=z+∑' j:ℕ,(-1:ℂ)^j*(Q z)^((j+2)^2) := by
  obtain ⟨y,hy⟩ := IsAlgClosed.exists_pow_nat_eq (1+4*z) (n:=2) (by decide)
  let x := (y-1)/2
  have h : x+x^2=z := by dsimp [x];linear_combination hy/4
  have hw : W x=1-2*z := by unfold W;linear_combination -2*h
  have hh : x∈nearDomain := ⟨hw ▸ hz.1, hw ▸ left_slit hz.2⟩
  have hq : nearBranch x=Q z := by unfold nearBranch Q;rw [hw]
  simpa only [hq,h] using nearBranch_equation hh

private theorem err_conj (v : ℂ) : cuspError (conj v)=conj (cuspError v) := by
  simp only [cuspError,Complex.conj_tsum]
  apply tsum_congr; intro j
  rw [←Complex.exp_conj];congr 1; simp [map_ofNat]
private theorem no_pi {v:ℂ} (h : 0<v.re) : v.arg ≠ Real.pi := by
  exact fun he => (not_lt_of_ge h.le) (arg_eq_pi_iff.mp he).1

private theorem real_solve {L : ℝ} (hL : 94/100 ≤ L) : ((solve (L:ℂ)).re:ℂ)=solve (L:ℂ) := by
  let v := solve (L:ℂ)
  obtain ⟨hv,he⟩ := solve_spec (L:=(L:ℂ)) hL
  have A : 3/4≤v.re := hv
  have E := cuspError_small A
  have pos : 0<(1+cuspError v).re := by
    rw [Complex.add_re,Complex.one_re]
    linarith [abs_le.mp ((Complex.abs_re_le_norm _).trans E)]
  have ac : adjust (conj v)=conj (adjust v) := by
    unfold adjust;rw [err_conj,Complex.log_conj _ (no_pi (by linarith : 0<v.re))]
    rw [show (1:ℂ)+conj (cuspError v)=conj (1+cuspError v) by simp,Complex.log_conj _ (no_pi pos)]
    simp [map_ofNat]
  have vc : conj v ∈ half := A
  have ec : conj v = (L:ℂ)+adjust (conj v) := by
    rw [ac]; simpa using congrArg conj he
  exact Complex.conj_eq_iff_re.mp ((cusp_fixed (L:=(L:ℂ)) hL).unique ⟨vc,ec⟩ ⟨hv,he⟩)

theorem real_start {r : ℝ} (hr : goodZ (r : ℂ)) (hr' : r ≤ 34/100) :
    ‖Q (r:ℂ)‖ < 51/100 := by
  let w : ℝ := 1-2*r
  have hw : (32/100:ℝ) ≤ w := by dsimp [w];linarith
  have hwpos : 0<w := by linarith
  have hid : 1-2*(r:ℂ)=(w:ℂ) := by dsimp [w];push_cast;ring
  let L : ℝ := Real.log (C0/w)
  have hlog : Complex.log ((C0:ℂ)/(1-2*(r:ℂ)))=(L:ℂ) := by
    rw [hid,←Complex.ofReal_div,←Complex.ofReal_log (by dsimp [C0];positivity)]
  have hp := parameter (1-2*(r:ℂ)) (by rw [hid]; exact Complex.ofReal_ne_zero.mpr hwpos.ne') hr.1.le
  rw [hlog,Complex.ofReal_re] at hp
  have Cb : C0 < 23/10 := by
    dsimp [C0];rw [div_lt_iff₀ (Real.sqrt_pos.mpr Real.pi_pos)]
    have h : (40/23:ℝ) < Real.sqrt Real.pi := by rw [Real.lt_sqrt (by norm_num)];linarith [Real.pi_gt_d2]
    linarith
  have h2 : C0/w < Real.exp 2 := by
    rw [div_lt_iff₀ hwpos]
    have he : (27/10:ℝ)^2 < (Real.exp 1)^2 := by gcongr;linarith [Real.exp_one_gt_d9]
    rw [←Real.exp_nat_mul] at he
    norm_num at he
    nlinarith [mul_le_mul_of_nonneg_left hw (Real.exp_nonneg 2)]
  have LL : L<2 := (Real.log_lt_iff_lt_exp (by dsimp [C0];positivity)).mpr h2
  let v := (solve (L:ℂ)).re
  have vr : (v:ℂ)=solve (L:ℂ) := real_solve hp.le
  obtain ⟨hv,he⟩ := solve_spec (L:=(L:ℂ)) hp.le
  have vp : 0<v := by change 3/4≤v at hv;linarith
  rw [←vr] at he
  have small := cuspError_small (v:=(v:ℂ)) (by change 3/4 ≤ v;exact hv)
  have corr := Complex.norm_log_one_add_half_le_self (by linarith : ‖cuspError (v:ℂ)‖ ≤ 1/2)
  have logbound := (Complex.re_le_norm (Complex.log (1+cuspError (v:ℂ)))).trans corr
  have R := congrArg Complex.re he
  simp only [adjust,Complex.add_re,Complex.ofReal_re,Complex.div_ofNat_re,Complex.log_re (v:ℂ),
    Complex.norm_real,Real.norm_eq_abs,abs_of_pos vp] at R
  have vb : v < 31/10 := by linarith [Real.log_le_sub_one_of_pos vp]
  unfold Q nome
  rw [hlog,←vr,show -(Real.pi:ℂ)^2/(4*(v:ℂ))= ((-(Real.pi)^2/(4*v):ℝ):ℂ) by push_cast;ring,
    ←Complex.ofReal_exp,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (Real.exp_pos _)]
  have ed : -(Real.pi)^2/(4*v) < -Real.log 2 := by
    rw [div_lt_iff₀ (by positivity)];have p := Real.pi_gt_d2
    nlinarith [Real.log_two_lt_d9,mul_lt_mul_of_pos_right Real.log_two_lt_d9 vp, sq_nonneg (Real.pi-3.14)]
  have e := Real.exp_lt_exp.mpr ed
  rw [Real.exp_neg,Real.exp_log (by norm_num)] at e
  linarith
end
end HannaGlue


namespace HannaGlue
open Complex Filter Topology HannaModular HannaCover
noncomputable section

private def vertical (z : ℂ) (t : ℝ) : ℂ := ⟨z.re,t*z.im⟩
private theorem sqnorm (z:ℂ) : ‖z‖^2=z.re^2+z.im^2 := by
  rw [Complex.sq_norm,Complex.normSq_apply];ring
private theorem scalar_id (z:ℂ) : ‖z+z^4‖^2 =
    ‖z‖^2+8*z.re^3*‖z‖^2-6*z.re*(‖z‖^2)^2+(‖z‖^2)^4 := by
  rw [sqnorm (z+z^4),sqnorm z]
  simp only [Complex.add_re,Complex.add_im,pow_succ,Complex.mul_re,Complex.mul_im,
    pow_zero,Complex.one_re,Complex.one_im]
  ring
private theorem wnorm (z:ℂ) : ‖1-2*z‖^2 = 1-4*z.re+4*‖z‖^2 := by
  simp only [sqnorm,Complex.sub_re,Complex.sub_im,Complex.one_re,Complex.one_im,
    Complex.mul_re,Complex.mul_im,(show (2:ℂ).re=(2:ℝ) by norm_num),(show (2:ℂ).im=0 by norm_num)]
  ring

private theorem ord {r a b : ℝ} (hr : 0≤r) (hr' : r≤34/100)
    (ha : 0≤a) (hab : a≤b) (hb : b≤(49/100)^2) :
    a+8*r^3*a-6*r*a^2+a^4 ≤ b+8*r^3*b-6*r*b^2+b^4 := by
  have h : 0≤1-6*r*(a+b) := by
    have H:=mul_le_mul hr' (show a+b≤2*(49/100)^2 by linarith) (by linarith) (by norm_num)
    linarith
  have e : 0≤ 1-6*r*(a+b)+8*r^3 := by positivity
  nlinarith [mul_nonneg (sub_nonneg.mpr hab) e, pow_le_pow_left₀ ha hab 4]

private theorem boundary {z q : ℂ} (hz : ‖z‖≤49/100) (hc : ‖z+z^4‖≤45/100)
    (he : q=z+∑' j:ℕ,(-1:ℂ)^j*q^((j+2)^2)) : ‖q‖ ≠ 51/100 := by
  intro hq
  rw [source_tail q hq.le] at he
  let c := z+z^4
  have D := defect (c:=c) rfl hz hc
  have L := correction_lipschitz q c hq.le (by change ‖z+z^4‖≤_;linarith)
  have E : q-c=(correction q-correction c)+(z+correction c-c) := by linear_combination he
  have B := norm_add_le (correction q-correction c) (z+correction c-c)
  rw [←E] at B
  change ‖c‖≤_ at hc
  linarith [norm_sub_norm_le q c]

/-- The two chart values agree throughout their common domain. -/
theorem agree {x : ℂ} (hf : x∈farDomain) (hn : x∈nearDomain) :
    farBranch x=nearBranch x := by
  let z:=x+x^2
  have W0 : W x=1-2*z := by dsimp [W,z];ring
  have hLo : 78/100 < ‖1-2*z‖ := hf.2
  have hHi : ‖1-2*z‖ < 84/100 := W0 ▸ hn.1
  obtain ⟨Z,C⟩ := far_bounds x hf.1.le hLo.le
  change ‖z‖<49/100 at Z
  change ‖z+z^4‖<45/100 at C
  have Y : ‖z‖^2 ≤ (49/100:ℝ)^2 := pow_le_pow_left₀ (norm_nonneg _) Z.le 2
  have low := pow_le_pow_left₀ (show (0:ℝ)≤78/100 by norm_num) hLo.le 2
  rw [wnorm] at low
  have R : z.re ≤ 34/100 := by linarith
  have nz : 0 ≤ z.re := by
    have e := Complex.re_le_norm (1-2*z)
    simp only [Complex.sub_re,Complex.one_re,Complex.mul_re,(show (2:ℂ).re=(2:ℝ) by norm_num),(show (2:ℂ).im=0 by norm_num),zero_mul,sub_zero] at e
    linarith
  have P (t : ℝ) (ht : t∈Set.Icc 0 1) :
      goodZ (vertical z t) ∧ ‖vertical z t‖≤49/100 ∧ ‖vertical z t+(vertical z t)^4‖≤45/100 := by
    let u:=vertical z t
    have uR : u.re=z.re := rfl
    have ht0 := ht.1
    have ts := pow_le_pow_left₀ ht0 ht.2 2
    have us : ‖u‖^2≤‖z‖^2 := by
      rw [sqnorm,sqnorm];change z.re^2+(t*z.im)^2≤_
      nlinarith [mul_le_mul_of_nonneg_right ts (sq_nonneg z.im)]
    have wg : ‖1-2*u‖^2≤‖1-2*z‖^2 := by rw [wnorm,wnorm,uR];linarith
    have cc : ‖u+u^4‖^2≤‖z+z^4‖^2 := by
      rw [scalar_id,scalar_id,uR];exact ord nz R (sq_nonneg _) us Y
    refine ⟨⟨?_,?_⟩,?_,?_⟩
    · change ‖1-2*u‖<_;nlinarith [norm_nonneg (1-2*u),norm_nonneg (1-2*z)]
    · change 0<(1-2*u).re
      rw [Complex.sub_re,Complex.one_re,Complex.mul_re,(show (2:ℂ).re=(2:ℝ) by norm_num),(show (2:ℂ).im=0 by norm_num),zero_mul,sub_zero,uR];linarith
    · change ‖u‖≤_;nlinarith [norm_nonneg u,norm_nonneg z]
    · change ‖u+u^4‖≤_;nlinarith [norm_nonneg (u+u^4),norm_nonneg (z+z^4)]
  let f := fun t : ℝ => ‖Q (vertical z t)‖
  have cf : ContinuousOn f (Set.Icc 0 1) := by
    intro t ht
    have V : Continuous (vertical z) := by
      have eq : vertical z = fun t : ℝ => (z.re:ℂ) + ((t*z.im:ℝ):ℂ)*Complex.I := by
        funext t;apply Complex.ext <;> simp [vertical]
      rw [eq];fun_prop
    exact ((Q_cont (P t ht).1).comp V.continuousAt).norm.continuousWithinAt
  have v0 : vertical z 0=(z.re:ℂ) := by apply Complex.ext <;> simp [vertical]
  have v1 : vertical z 1=z := by apply Complex.ext <;> simp [vertical]
  have f0 : f 0<51/100 := by
    have G := (P 0 (by constructor <;> norm_num)).1
    simpa only [f,v0] using (real_start (v0 ▸ G) R)
  have f1 : f 1<51/100 := by
    by_contra! h
    obtain ⟨t,ht,e⟩ := intermediate_value_Icc (by norm_num : (0:ℝ)≤1) cf ⟨f0.le,h⟩
    obtain ⟨g,b,c⟩:=P t ht
    exact boundary b c (Q_equation g) e
  have nQ : nearBranch x=Q z := by unfold nearBranch Q;rw [W0]
  have U:=far_theta_root x hf.1.le hLo.le
  have F:=farBranch_equation hf
  exact U.unique ⟨F.1.le,F.2⟩ ⟨by simpa only [nQ,f,v1] using f1.le,nearBranch_equation hn⟩

end
end HannaGlue

namespace HannaGlue
open Complex Filter Topology HannaModular HannaCover
noncomputable section

def radius : ℝ := 1/(1+Real.sqrt 3)
private theorem radius_bounds : 0<radius ∧ radius < 3661/10000 := by
  constructor
  · unfold radius; positivity
  · unfold radius;rw [div_lt_iff₀ (by positivity)]
    have a : 1732/1000 < Real.sqrt 3 := by rw [Real.lt_sqrt (by norm_num)];norm_num
    linarith
private theorem radius_eq : 2*radius+2*radius^2=1 := by
  unfold radius;field_simp;nlinarith [Real.sq_sqrt (by norm_num : (0:ℝ)≤3)]

private def scale (u : ℂ) := (radius:ℂ)*u
private def glued (x : ℂ) : ℂ := by classical exact if x∈farDomain then farBranch x else nearBranch x
def global (u : ℂ) := glued (scale u)
private theorem glueFar {x:ℂ} (h:x∈farDomain) : glued x=farBranch x := by simp [glued,h]
private theorem glueNear {x:ℂ} (h:x∈nearDomain) : glued x=nearBranch x := by
  by_cases hf : x∈farDomain
  · rw [glueFar hf];exact agree hf h
  · simp [glued,hf]
private theorem openFar : IsOpen farDomain :=
  (isOpen_lt continuous_norm continuous_const).inter (isOpen_lt continuous_const (show Continuous (fun x:ℂ=>‖1-2*(x+x^2)‖) by fun_prop))
private theorem openNear : IsOpen nearDomain := by
  have Wc : Continuous W := by unfold W;fun_prop
  have hp : (C0:ℂ) ≠0 := Complex.ofReal_ne_zero.mpr (by dsimp [C0]; positivity)
  apply isOpen_iff_mem_nhds.mpr
  intro x hx
  have hn : W x ≠0 := by intro e; have a:=hx.2; rw [e,div_zero] at a;simp at a
  have hc : ContinuousAt (fun y:ℂ=>(C0:ℂ)/W y) x := continuousAt_const.div Wc.continuousAt hn
  exact inter_mem ((isOpen_lt Wc.norm continuous_const).mem_nhds hx.1)
    (hc (Complex.isOpen_slitPlane.mem_nhds hx.2))

private theorem scale_small {u:ℂ} (h:u∈LocalHanna.slit) : ‖scale u‖<367/1000 := by
  rw [scale,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos radius_bounds.1]
  have H:=mul_lt_mul_of_pos_left h.1 radius_bounds.1
  linarith [radius_bounds.2]
private theorem wform (u:ℂ) : W (scale u) = (1-u)*(1+2*(radius:ℂ)^2*u) := by
  have A : 2*(radius:ℂ)+2*(radius:ℂ)^2=1 := by exact_mod_cast radius_eq
  unfold W scale
  linear_combination -u*A
private theorem slit_w {u:ℂ} (h:u∈LocalHanna.slit) : (C0:ℂ)/W (scale u)∈slitPlane := by
  have r := radius_bounds
  have B := abs_le.mp (Complex.abs_re_le_norm u)
  have hn : ‖u‖<1001/1000 := h.1
  have wim : (W (scale u)).im = -2*radius*(1+2*radius*u.re)*u.im := by
    simp [W,scale,pow_two,Complex.mul_re,Complex.mul_im];ring
  have zz : 0<1+2*radius*u.re := by
    have V:=mul_le_mul_of_nonneg_left B.1 r.1.le
    have A:=mul_le_mul_of_nonneg_left hn.le r.1.le
    linarith [r.2]
  by_cases ui : u.im=0
  · apply left_slit
    have U := Complex.mem_slitPlane_iff.mp h.2
    have R : 0<1-u.re := by simpa [ui] using U
    rw [wform,Complex.mul_re]
    have L : 0 < 1+2*radius^2*u.re := by
      have ru : radius*u.re > -(1/2) := by linarith
      have K:=mul_lt_mul_of_pos_left ru r.1
      nlinarith [r.2]
    simpa [Complex.mul_re,Complex.mul_im,pow_two,ui] using mul_pos R L
  · have ni : (W (scale u)).im ≠0 := by rw [wim];exact mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) r.1.ne') zz.ne') ui
    rw [Complex.mem_slitPlane_iff]
    right
    have nw : W (scale u)≠0 := by intro e;rw [e] at ni;exact ni rfl
    have cp : C0 ≠0 := by dsimp [C0];positivity
    rw [Complex.div_im]
    simp [cp,ni,Complex.normSq_pos.mpr nw |>.ne']

private theorem cw : Continuous (fun u=>W (scale u)) := by unfold W scale;fun_prop
private theorem cs : Continuous scale := by unfold scale;fun_prop
private theorem ID (x:ℂ) : 1-2*(x+x^2)=W x := by unfold W;ring

/-- One analytic function on the normalized slit disk with both local germs. -/
theorem global_chart :
    DifferentiableOn ℂ global LocalHanna.slit ∧
    (global =ᶠ[𝓝 0] fun u=>farBranch ((radius:ℂ)*u)) ∧
    (global =ᶠ[𝓝[LocalHanna.slit] 1] fun u=>nearBranch ((radius:ℂ)*u)) ∧
    (∀ᶠ u in 𝓝[LocalHanna.slit] (1:ℂ), (radius:ℂ)*u∈nearDomain) := by
  have sd : Differentiable ℂ scale := by unfold scale;fun_prop
  have Z : scale (0:ℂ)∈farDomain := by norm_num [scale,farDomain]
  have V : W (scale 1)=0 := by rw [wform];simp
  have N : ∀ᶠ u in 𝓝[LocalHanna.slit] (1:ℂ), scale u∈nearDomain := by
    have E : ∀ᶠ u in 𝓝 (1:ℂ),‖W (scale u)‖ <84/100 :=
      (isOpen_lt cw.norm continuous_const).mem_nhds (by change ‖W (scale 1)‖<_;rw [V,norm_zero];norm_num)
    filter_upwards [E.filter_mono nhdsWithin_le_nhds,self_mem_nhdsWithin] with u hu hs
    exact ⟨hu,slit_w hs⟩
  refine ⟨?_,?_,?_,N⟩
  · intro u hu
    by_cases hf : scale u∈farDomain
    · have E : global =ᶠ[𝓝 u] (fun t=>farBranch (scale t)) := by
        filter_upwards [(openFar.preimage cs).mem_nhds hf] with t ht;exact glueFar ht
      exact (((farBranch_holomorphic _ hf).differentiableAt (openFar.mem_nhds hf)).comp u (sd u)).congr_of_eventuallyEq E |>.differentiableWithinAt
    · have wl : ‖W (scale u)‖ ≤ 78/100 := by
        by_contra! e
        exact hf ⟨scale_small hu, by rw [ID];exact e⟩
      have hd : scale u∈nearDomain := ⟨by linarith,slit_w hu⟩
      have E : global =ᶠ[𝓝 u] (fun t=>nearBranch (scale t)) := by
        filter_upwards [(openNear.preimage cs).mem_nhds hd] with t ht;exact glueNear ht
      exact (((nearBranch_holomorphic _ hd).differentiableAt (openNear.mem_nhds hd)).comp u (sd u)).congr_of_eventuallyEq E |>.differentiableWithinAt
  · filter_upwards [(openFar.preimage cs).mem_nhds Z] with t ht;exact glueFar ht
  · filter_upwards [N] with t ht;exact glueNear ht
end
end HannaGlue


namespace HannaTaylor
open Filter Topology LocalHanna HannaModular
noncomputable section

theorem slit_isOpen : IsOpen slit := (isOpen_lt continuous_norm continuous_const).inter
  (Complex.isOpen_slitPlane.preimage (continuous_const.sub continuous_id))

theorem disk_subset : Metric.ball (0:ℂ) 1 ⊆ slit := by
  intro u hu
  have h : ‖u‖<1 := by simpa [Metric.mem_ball] using hu
  exact ⟨h.trans (by norm_num),Complex.mem_slitPlane_iff.mpr (Or.inl (by simp;exact (Complex.re_le_norm _).trans_lt h))⟩

theorem h1_of_glued (Q : ℂ→ℂ) (r : ℝ) (hr : r=1/(1+Real.sqrt 3))
    (hQ : DifferentiableOn ℂ Q slit)
    (h0 : Q =ᶠ[𝓝 0] fun u=>HannaCover.farBranch ((r:ℂ)*u))
    (h1 : Q =ᶠ[𝓝[slit] 1] fun u=>nearBranch ((r:ℂ)*u))
    (hd : ∀ᶠ u in 𝓝[slit] 1,(r:ℂ)*u∈nearDomain) :
    OMA.R_oeis_a393880_R1.H1 := by
  refine ⟨sourceSeries,deriv Q,source_isTheta,hQ.deriv slit_isOpen,?_,?_⟩
  · intro u hu
    apply (source_taylor (hQ.mono disk_subset) h0 hu).congr_fun
    intro n
    rw [hr]
    push_cast
    simp only [div_eq_mul_inv,one_mul,inv_pow]
  · have eq : 2*r+2*r^2=1 := by rw [hr];field_simp; nlinarith [Real.sq_sqrt (by norm_num : (0:ℝ)≤3)]
    have ne : ∀ᶠ u in 𝓝[slit] (1:ℂ),u≠1 := by
      filter_upwards [self_mem_nhdsWithin (a:=(1:ℂ)) (s:=slit)] with u h
      intro e;subst u;have := h.2;simp at this
    have T := normalized_derivative eq (tendsto_id.mono_left nhdsWithin_le_nhds) ne hd
    push_cast
    apply T.congr'
    filter_upwards [h1.derivWithin,self_mem_nhdsWithin (a:=(1:ℂ)) (s:=slit)] with u hu hs
    rw [derivWithin_of_isOpen slit_isOpen hs,derivWithin_of_isOpen slit_isOpen hs] at hu
    simp only [logFactor,hu]

end
end HannaTaylor

namespace HannaTaylor
theorem full_h1 : OMA.R_oeis_a393880_R1.H1 :=
  h1_of_glued HannaGlue.global HannaGlue.radius rfl HannaGlue.global_chart.1
    HannaGlue.global_chart.2.1 HannaGlue.global_chart.2.2.1 HannaGlue.global_chart.2.2.2

end HannaTaylor

theorem OMA.solution : OMA.R_oeis_a393880_R1.H1 := HannaTaylor.full_h1
