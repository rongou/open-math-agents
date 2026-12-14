import OMAStatements.S_mo_351829

open MeasureTheory Filter Topology Set Matrix OMA.S_mo_351829
open scoped Matrix
namespace Small
abbrev V := Fin 2 → ℝ
abbrev K := ℕ → ℕ → ℝ
noncomputable def w1 (n : ℕ) (x : ℝ) := x^n * Real.exp (-x^4)
noncomputable def Z := ∫ x : ℝ, w1 0 x
noncomputable def u (n : ℕ) := (∫ x : ℝ, w1 n x)/Z
lemma gammaInt (n : ℕ) : (∫ x : ℝ, w1 n |x|) = Real.Gamma (((n:ℝ)+1)/4)/2 := by
  rw [integral_comp_abs]
  have h := integral_rpow_mul_exp_neg_rpow (p := 4) (q := (n:ℝ)) (by norm_num) (by linarith [Nat.cast_nonneg (α := ℝ) n])
  simp only [Real.rpow_ofNat, Real.rpow_natCast] at h
  unfold w1; rw [h]; ring
lemma intW (n : ℕ) : Integrable (w1 n) := by
  have h := gammaInt n
  have hg : 0 < Real.Gamma (((n:ℝ)+1)/4) := Real.Gamma_pos_of_pos (by positivity)
  have hi : Integrable (fun x : ℝ => w1 n |x|) := by by_contra hh; rw [integral_undef hh] at h; linarith
  apply hi.mono' (by unfold w1; fun_prop)
  filter_upwards with x
  simp [w1,Real.norm_eq_abs,(show Even 4 by decide).pow_abs]
lemma evenInt (n : ℕ) (hn : Even n) : (∫ x : ℝ, w1 n x) = Real.Gamma (((n:ℝ)+1)/4)/2 := by
  simpa [w1,hn.pow_abs,(show Even 4 by decide).pow_abs] using gammaInt n
lemma Zpos : 0 < Z := by
  unfold Z; rw [evenInt 0 Even.zero]
  exact div_pos (Real.Gamma_pos_of_pos (by norm_num)) (by norm_num)
lemma u0 : u 0 = 1 := div_self Zpos.ne'
lemma uodd (n : ℕ) (hn : Odd n) : u n = 0 := by
  have h := MeasureTheory.integral_neg_eq_self (w1 n) volume
  simp only [w1, hn.neg_pow, (show Even 4 by decide).neg_pow,neg_mul,integral_neg] at h
  unfold u w1
  rw [show (∫ x : ℝ, x^n * Real.exp (-x^4)) = 0 by linarith,zero_div]
lemma recur (n : ℕ) (hn : Even n) : u (n+4) = (((n:ℝ)+1)/4) * u n := by
  unfold u; rw [evenInt n hn, evenInt (n+4) (hn.add (by decide))]; push_cast
  rw [show ((n:ℝ)+4+1)/4 = ((n:ℝ)+1)/4+1 by ring,Real.Gamma_add_one (by positivity)]; ring
lemma cumulantNe : u 4 ≠ 3*(u 2)^2 := by
  intro h
  have h4 := recur 0 Even.zero
  have h6 := recur 2 even_two
  norm_num [u0] at h4 h6
  let s := u 2
  let f := fun x : ℝ => (x^3 - 3*s*x)^2 * Real.exp (-x^4)
  have he : f = fun x => w1 6 x - (6*s)*w1 4 x + (9*s^2)*w1 2 x := by funext x; dsimp [f,w1]; ring
  have hA := (intW 4).const_mul (6*s)
  have hB := (intW 2).const_mul (9*s^2)
  have hAB : Integrable (fun x => w1 6 x - (6*s)*w1 4 x) := (intW 6).sub hA
  have hi : Integrable f := he ▸ (hAB.add hB)
  have hp : ∃ x, f x ≠ 0 := by
    by_contra! hh
    have h1 := hh 1; have h2 := hh 2
    simp [f,Real.exp_ne_zero] at h1 h2
    linarith
  obtain ⟨x,hx⟩ := hp
  have hg := integral_pos_of_integrable_nonneg_nonzero (f := f) (by dsimp [f]; fun_prop) hi (fun x => by dsimp [f]; positivity) hx
  rw [he,integral_add hAB hB,integral_sub (intW 6) hA,integral_const_mul,integral_const_mul] at hg
  have hx (n : ℕ) : ∫ x : ℝ, w1 n x = u n * Z := (div_mul_cancel₀ _ Zpos.ne').symm
  simp only [hx] at hg; dsimp [s] at hg
  rw [h6,h4,show u 2 ^2 = 1/12 by linarith] at hg; linarith

noncomputable def G (x : V) := w1 0 (x 0)*w1 0 (x 1)/Z^2
def mon (i j : ℕ) (x : V) := (x 0)^i*(x 1)^j
def W (g : V → ℝ) := ∀ i j, Integrable (fun x => mon i j x * g x)
noncomputable def I (g : V → ℝ) (i j : ℕ) := ∫ x, mon i j x * g x
lemma baseFun (i j : ℕ) : (fun x => mon i j x * G x) = fun x => ((∏ k : Fin 2, w1 (![i,j] k) (x k)) / Z^2) := by
  funext x; simp [mon,G,Fin.prod_univ_two,w1]; ring
lemma baseW : W G := by
  intro i j; rw [baseFun]; exact (Integrable.fintype_prod (fun k : Fin 2 => intW (![i,j] k))).div_const _
lemma baseI : I G = fun i j => u i*u j := by
  funext i j; unfold I; rw [baseFun,integral_div,integral_fintype_prod_volume_eq_prod]; simp [Fin.prod_univ_two,u]; ring

inductive E where
  | atom (i j : ℕ)
  | sm (k : ℝ) (p : E)
  | plus (p q : E)
  | times (p q : E)
def ev : E → V → ℝ
  | .atom i j => mon i j
  | .sm k p => fun x => k*ev p x
  | .plus p q => fun x => ev p x + ev q x
  | .times p q => fun x => ev p x * ev q x
def act : E → K → K
  | .atom a b,f => fun i j => f (i+a) (j+b)
  | .sm k p, f => fun i j => k * act p f i j
  | .plus p q,f => fun i j => act p f i j + act q f i j
  | .times p q,f => act p (act q f)
lemma mass (p : E) (g : V → ℝ) (hg : W g) : W (fun x => ev p x * g x) ∧ I (fun x => ev p x * g x) = act p (I g) := by
  induction p generalizing g with
  | atom a b =>
    have he (i j : ℕ) : (fun x => mon i j x * (mon a b x * g x)) = fun x => mon (i+a) (j+b) x * g x := by funext x; simp [mon,pow_add]; ring
    constructor
    · intro i j; simpa only [ev, he] using hg (i+a) (j+b)
    · funext i j; simp only [I,ev,act,he]
  | sm k p ih =>
    obtain ⟨h1,h2⟩ := ih g hg
    have he (i j : ℕ) : (fun x => mon i j x * (k * ev p x * g x)) = fun x => k * (mon i j x * (ev p x * g x)) := by funext x; ring
    constructor
    · intro i j; rw [ev, he]; exact (h1 i j).const_mul _
    · funext i j; simp only [ev,I,act,he,integral_const_mul]; rw [← h2]; rfl
  | plus p q ih jh =>
    obtain ⟨h1,h2⟩ := ih g hg; obtain ⟨h3,h4⟩ := jh g hg
    have he (i j : ℕ) : (fun x => mon i j x * ((ev p x + ev q x) * g x)) = fun x => (mon i j x * (ev p x * g x)) + (mon i j x * (ev q x * g x)) := by funext x; ring
    constructor
    · intro i j; rw [ev,he]; exact (h1 i j).add (h3 i j)
    · funext i j; simp only [ev,I,act,he,integral_add (h1 _ _) (h3 _ _)]; rw [← h2,← h4]; rfl
  | times p q ih jh =>
    obtain ⟨h3,h4⟩ := jh g hg
    simpa only [ev,mul_assoc,act,← h4] using ih _ h3
abbrev con (r : ℝ) := E.sm r (.atom 0 0)
abbrev al := E.plus (.atom 2 0) (.plus (.sm 2 (.atom 0 2)) (.plus (.sm (-2) (.atom 1 1)) (.plus (.sm (-2) (.atom 0 1)) (con 1))))
abbrev be (s : ℝ) := E.sm (2*s) (.plus (.atom 2 0) (.plus (.sm (-2) (.atom 1 0)) (con 1)))
lemma evAl (x : V) : ev al x = (x 0-x 1)^2+(x 1-1)^2 := by simp [ev,mon]; ring
lemma evBe (s : ℝ) (x : V) : ev (be s) x = 2*s*(x 0-1)^2 := by simp only [ev,mon,pow_zero,mul_one,pow_one]; ring

structure J where
  a : ℝ
  b : ℝ
  c : ℝ
  d : ℝ
instance : Add J := ⟨fun x y => ⟨x.a+y.a,x.b+y.b,x.c+y.c,x.d+y.d⟩⟩
instance : Sub J := ⟨fun x y => ⟨x.a-y.a,x.b-y.b,x.c-y.c,x.d-y.d⟩⟩
lemma ja (x y : J) : x+y = ⟨x.a+y.a,x.b+y.b,x.c+y.c,x.d+y.d⟩ := rfl
lemma jb (x y : J) : x-y = ⟨x.a-y.a,x.b-y.b,x.c-y.c,x.d-y.d⟩ := rfl
def jm (x y : J) : J := ⟨x.a*y.a, x.b*y.a+x.a*y.b, x.c*y.a+x.b*y.b+x.a*y.c,x.d*y.a+x.c*y.b+x.b*y.c+x.a*y.d⟩
def shift (s : ℝ) (u : J) : J := ⟨0,2*s*u.a,2*s*u.b,2*s*u.c⟩
def val (j : J) (t r : ℝ) : ℝ := j.a+t*(j.b+t*(j.c+t*r))
def Good (f : ℝ → ℝ) (j : J) : Prop := ∃ r : ℝ → ℝ, Tendsto r (𝓝[>] 0) (𝓝 j.d) ∧ ∀ᶠ t in 𝓝[>] (0:ℝ), f t = val j t (r t)
lemma plus {a b : ℝ → ℝ} {x y : J} (ha : Good a x) (hb : Good b y) : Good (fun t => a t + b t) (x+y) := by
  obtain ⟨r,hr,he⟩ := ha; obtain ⟨u,hu,hf⟩ := hb
  refine ⟨fun t => r t + u t, hr.add hu, ?_⟩
  filter_upwards [he,hf] with t ht h't; rw [ht,h't]
  change _ = (x.a+y.a)+t*((x.b+y.b)+t*((x.c+y.c)+t*(r t+u t)))
  dsimp [val]; ring
lemma minus {a b : ℝ → ℝ} {x y : J} (ha : Good a x) (hb : Good b y) : Good (fun t => a t - b t) (x-y) := by
  obtain ⟨r,hr,he⟩ := ha; obtain ⟨u,hu,hf⟩ := hb
  refine ⟨fun t => r t - u t, hr.sub hu, ?_⟩
  filter_upwards [he,hf] with t ht h't; rw [ht,h't]
  change _ = (x.a-y.a)+t*((x.b-y.b)+t*((x.c-y.c)+t*(r t-u t)))
  dsimp [val]; ring
lemma prod {a b : ℝ → ℝ} {x y : J} (ha : Good a x) (hb : Good b y) : Good (fun t => a t * b t) (jm x y) := by
  obtain ⟨r,hr,he⟩ := ha; obtain ⟨u,hu,hf⟩ := hb
  let g := fun t => r t * val y t (u t) + x.c*(y.b+t*(y.c+t*u t)) + x.b*(y.c+t*u t) + x.a*u t
  refine ⟨g, ?_, ?_⟩
  · dsimp [g,val,jm]
    have hid : Tendsto (fun t : ℝ => t) (𝓝[>] 0) (𝓝 0) := tendsto_id.mono_left nhdsWithin_le_nhds
    convert ((((hr.mul (tendsto_const_nhds.add (hid.mul (tendsto_const_nhds.add (hid.mul (tendsto_const_nhds.add (hid.mul hu)))))))).add (tendsto_const_nhds.mul (tendsto_const_nhds.add (hid.mul (tendsto_const_nhds.add (hid.mul hu)))))).add (tendsto_const_nhds.mul (tendsto_const_nhds.add (hid.mul hu)))).add (tendsto_const_nhds.mul hu) using 1 <;> simp
  · filter_upwards [he,hf] with t ht h't; rw [ht,h't]; dsimp [g,val,jm]; ring
lemma times {a : ℝ → ℝ} {x : J} (s : ℝ) (ha : Good a x) : Good (fun t => 2*s*t*a t) (shift s x) := by
  obtain ⟨r,hr,he⟩ := ha
  refine ⟨fun t => 2*s*(x.c+t*r t), ?_, ?_⟩
  · have hid : Tendsto (fun t : ℝ => t) (𝓝[>] 0) (𝓝 0) := tendsto_id.mono_left nhdsWithin_le_nhds
    simpa [shift] using (tendsto_const_nhds (x := 2*s)).mul ((tendsto_const_nhds (x := x.c)).add (hid.mul hr))
  · filter_upwards [he] with t ht; rw [ht]; dsimp [val,shift]; ring
lemma eventuallyPos {f : ℝ → ℝ} {d : ℝ} (hf : Good f ⟨0,0,0,d⟩) (hd : 0 < d) : ∀ᶠ t in 𝓝[>] (0:ℝ), 0 < f t := by
  obtain ⟨r,hr,he⟩ := hf
  filter_upwards [he, hr.eventually (lt_mem_nhds hd), self_mem_nhdsWithin] with t ht hr ht0
  rw [ht]; simp only [val,zero_add]; exact mul_pos ht0 (mul_pos ht0 (mul_pos ht0 hr))
lemma goodOfBound {f : ℝ → ℝ} {j : J} (C : ℝ) (hb : ∀ᶠ t in 𝓝[>] (0:ℝ), |f t-val j t j.d| ≤ t^4*C) : Good f j := by
  let e := fun t => (f t-val j t j.d)/t^3
  have he : ∀ᶠ t in 𝓝[>] (0:ℝ), ‖e t‖ ≤ t*C := by
    filter_upwards [hb,self_mem_nhdsWithin] with t ht hpos
    have h : 0 < t := hpos
    simp only [e,Real.norm_eq_abs,abs_div,abs_of_pos (pow_pos h 3),div_le_iff₀ (pow_pos h 3)]
    linarith only [ht,show t^4*C = t*C*t^3 by ring]
  have hid : Tendsto (fun t : ℝ => t) (𝓝[>] 0) (𝓝 0) := tendsto_id.mono_left nhdsWithin_le_nhds
  have hlim : Tendsto e (𝓝[>] 0) (𝓝 0) := squeeze_zero_norm' he (by simpa using hid.mul_const C)
  refine ⟨fun t => j.d+e t, by simpa using (tendsto_const_nhds (x := j.d)).add hlim, ?_⟩
  filter_upwards [self_mem_nhdsWithin] with t ht
  have h : t ≠ 0 := ne_of_gt ht
  dsimp [val,e]; field_simp; ring

noncomputable def P3 (x : ℝ) := 1-x+x^2/2-x^3/6
noncomputable def P4 (x : ℝ) := P3 x + x^4/24
lemma scalar (x : ℝ) (hx : 0 ≤ x) : |Real.exp (-x)-P3 x| ≤ x^4/24 := by
  have hd3 (z : ℝ) : HasDerivAt P3 (-1+z-z^2/2) z := by
    have h := (((hasDerivAt_const z (1:ℝ)).sub (hasDerivAt_id' z)).add (((hasDerivAt_id' z).pow 2).div_const 2)).sub (((hasDerivAt_id' z).pow 3).div_const 6)
    apply h.congr_deriv; dsimp; ring
  have hd4 (z : ℝ) : HasDerivAt P4 (-1+z-z^2/2+z^3/6) z := by
    apply ((hd3 z).add (((hasDerivAt_id' z).pow 4).div_const 24)).congr_deriv; dsimp; ring
  have bound {f f' : ℝ → ℝ} (hf : ∀ z, HasDerivAt f (f' z) z) (h0 : f 0 = 0) (hpos : ∀ z, 0 ≤ z → 0 ≤ f' z) : 0 ≤ f x := by
    have hm : MonotoneOn f (Ici 0) := monotoneOn_of_deriv_nonneg (convex_Ici _) (fun z _ => (hf z).continuousAt.continuousWithinAt) (fun z _ => (hf z).differentiableAt.differentiableWithinAt) (fun z hz => by rw [(hf z).deriv]; exact hpos z (interior_subset hz))
    simpa [h0] using hm (mem_Ici.mpr (le_refl 0)) (mem_Ici.mpr hx) hx
  have lo : 0 ≤ 1 - Real.exp x * P3 x := by
    refine bound (f := fun z => 1 - Real.exp z * P3 z) (f' := fun z => Real.exp z*z^3/6) ?_ ?_ ?_
    · intro z; apply ((hasDerivAt_const z (1:ℝ)).sub ((Real.hasDerivAt_exp z).mul (hd3 z))).congr_deriv; dsimp [P3]; ring
    · norm_num [P3]
    · intro z hz; positivity
  have hi : 0 ≤ Real.exp x * P4 x - 1 := by
    refine bound (f := fun z => Real.exp z * P4 z - 1) (f' := fun z => Real.exp z*z^4/24) ?_ ?_ ?_
    · intro z; apply (((Real.hasDerivAt_exp z).mul (hd4 z)).sub_const 1).congr_deriv; dsimp [P4,P3]; ring
    · norm_num [P3,P4]
    · intro z hz; positivity
  have h1 : P3 x ≤ 1/Real.exp x := (le_div_iff₀ (Real.exp_pos x)).mpr (by linarith)
  have h2 : 1/Real.exp x ≤ P4 x := (div_le_iff₀ (Real.exp_pos x)).mpr (by linarith)
  rw [Real.exp_neg, ← one_div,abs_of_nonneg (sub_nonneg.mpr h1)]; unfold P4 at h2; linarith
noncomputable def kernel (t a b : ℝ) := 1+t*(-a+t*(b+a^2/2+t*(-a*b-a^3/6)))
noncomputable def err (a b : ℝ) := a^4/24 + b^2/2 + a^2*b/2 + b^3/6
lemma remaind (t a b : ℝ) (ht : 0 ≤ t) (ht' : t ≤ 1) (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : t*b ≤ a) : |Real.exp (-(t*(a-t*b)))-kernel t a b| ≤ t^4*err a b := by
  let q := t*(a-t*b)
  have hq : 0 ≤ q := mul_nonneg ht (sub_nonneg.mpr hab)
  have h1 : q^4 ≤ (t*a)^4 := pow_le_pow_left₀ hq (by dsimp [q]; gcongr; linarith [mul_nonneg ht hb]) _
  have h2 : P3 q-kernel t a b = t^4*(b^2/2+(a-t*b)*a*b/2+t^2*b^3/6) := by dsimp [q,P3,kernel]; ring
  have h3 : 0 ≤ P3 q-kernel t a b := by rw [h2]; positivity [sub_nonneg.mpr hab]
  have h4 : P3 q-kernel t a b ≤ t^4*(b^2/2+a*a*b/2+b^3/6) := by
    rw [h2]; have h : a-t*b ≤ a := by linarith [mul_nonneg ht hb]
    gcongr
    calc t^2*b^3 ≤ 1^2*b^3 := by gcongr
         _ = _ := by ring
  have hs' := abs_le.mp (scalar q hq)
  change |Real.exp (-q)-kernel t a b| ≤ _
  rw [abs_le]; unfold err; rw [mul_pow] at h1
  constructor <;> nlinarith [mul_nonneg (pow_nonneg ht 4) (show 0 ≤ a^4/24+b^2/2+a^2*b/2+b^3/6 by positivity)]

noncomputable def coeffC (s : ℝ) := E.plus (be s) (.sm (1/2) (.times al al))
noncomputable def coeffD (s : ℝ) := E.plus (.sm (-1) (.times al (be s))) (.sm (-1/6) (.times al (.times al al)))
noncomputable def kernE (s t : ℝ) := E.plus (con 1) (.sm t (.plus (.sm (-1) al) (.sm t (.plus (coeffC s) (.sm t (coeffD s))))))
noncomputable def errE (s : ℝ) := E.plus (.sm (1/24) (.times al (.times al (.times al al)))) (.plus (.sm (1/2) (.times (be s) (be s))) (.plus (.sm (1/2) (.times al (.times al (be s)))) (.sm (1/6) (.times (be s) (.times (be s) (be s))))))
noncomputable def M (s : ℝ) (f : K) (i j : ℕ) : J := ⟨f i j, -act al f i j, act (coeffC s) f i j, act (coeffD s) f i j⟩
lemma kernEv (t s : ℝ) (x : V) : ev (kernE s t) x = kernel t (ev al x) (ev (be s) x) := by
  unfold kernE coeffC coeffD kernel; simp only [ev,mon,pow_zero,mul_one]; ring
lemma errEv (s : ℝ) (x : V) : ev (errE s) x = err (ev al x) (ev (be s) x) := by unfold errE err; simp only [ev]; ring
lemma kernAct (t s : ℝ) (f : K) (i j : ℕ) : act (kernE s t) f i j = val (M s f i j) t (M s f i j).d := by
  unfold kernE val M; simp only [act,Nat.add_zero,one_mul,neg_one_mul]
noncomputable def tilt (G : V → ℝ) (s t : ℝ) (x : V) := Real.exp (-(t*(ev al x - t*ev (be s) x))) * G x
lemma nearS (s : ℝ) : ∀ᶠ t in 𝓝[>] (0:ℝ), 0<t ∧ t≤1 ∧ 4*s*t<1 := by
  have h : Tendsto (fun t : ℝ => 4*s*t) (𝓝[>] 0) (𝓝 0) := by simpa using (tendsto_id.mono_left nhdsWithin_le_nhds : Tendsto (fun t : ℝ => t) (𝓝[>] 0) (𝓝 0)).const_mul (4*s)
  filter_upwards [self_mem_nhdsWithin,h.eventually (gt_mem_nhds zero_lt_one),mem_nhdsWithin_of_mem_nhds (gt_mem_nhds (zero_lt_one : (0:ℝ)<1))] with t h1 h2 h3 using ⟨h1,le_of_lt h3,h2⟩
lemma rel {s t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t) (hb : 4*s*t ≤ 1) (x : V) : t*ev (be s) x ≤ ev al x := by
  rw [evAl,evBe]
  have h : (x 0-1)^2 ≤ 2*((x 0-x 1)^2 + (x 1-1)^2) := by nlinarith [sq_nonneg (x 0-2*x 1+1)]
  nlinarith [mul_nonneg (mul_nonneg hs ht) (sub_nonneg.mpr h),mul_nonneg (sub_nonneg.mpr hb) (add_nonneg (sq_nonneg (x 0-x 1)) (sq_nonneg (x 1-1)))]
lemma tiltW {G : V → ℝ} (w : W G) (cg : Continuous G) {t s : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t) (hb : 4*s*t ≤ 1) : W (tilt G s t) := by
  intro i j
  have hc : Continuous (fun x => mon i j x*tilt G s t x) := by simp only [tilt,evAl,evBe,mon]; fun_prop
  apply (w i j).mono hc.aestronglyMeasurable
  filter_upwards with x
  simp only [tilt,Real.norm_eq_abs,abs_mul,abs_of_pos (Real.exp_pos _)]
  grw [show Real.exp (-(t*(ev al x - t*ev (be s) x))) ≤ 1 by rw [Real.exp_le_one_iff]; exact neg_nonpos.mpr (mul_nonneg ht (sub_nonneg.mpr (rel hs ht hb x)))]
  simp
lemma bb (t m g e k r : ℝ) (hr : 0 ≤ r) (he : |e-k| ≤ t^4*r) : |m*(e*g)-m*(k*g)| ≤ t^4*|m*(r*g)| := by
  calc _ = |m*g| * |e-k| := by rw [← abs_mul]; congr 1; ring
       _ ≤ _ := mul_le_mul_of_nonneg_left he (abs_nonneg _)
       _ = _ := by rw [abs_mul,abs_mul,abs_mul,abs_of_nonneg hr]; ring
lemma momentsJet (s : ℝ) (hs : 0 ≤ s) (i j : ℕ) : Good (fun t => I (tilt G s t) i j) (M s (I G) i j) := by
  let U := fun x => mon i j x*(ev (errE s) x*G x)
  have hu : Integrable U := (mass (errE s) G baseW).1 i j
  apply goodOfBound (∫ x, |U x|)
  filter_upwards [nearS s] with t ht
  have cg : Continuous G := by unfold G w1; fun_prop
  have hi := tiltW baseW cg hs ht.1.le ht.2.2.le i j
  have hk := (mass (kernE s t) G baseW).1 i j
  rw [← kernAct, ← (mass (kernE s t) G baseW).2]; unfold I
  rw [← integral_sub hi hk,← integral_const_mul]
  apply abs_integral_le_integral_abs.trans
  apply integral_mono ((hi.sub hk).abs) (hu.abs.const_mul _)
  intro x
  have he := remaind t (ev al x) (ev (be s) x) ht.1.le ht.2.1 (by rw [evAl]; positivity) (by rw [evBe]; positivity) (rel hs ht.1.le ht.2.2.le x)
  change |mon i j x * (Real.exp _ * G x) - mon i j x * (ev (kernE s t) x * G x)| ≤ t^4 * |mon i j x*(ev (errE s) x*G x)|
  rw [kernEv,errEv]; apply bb _ _ _ _ _ _ _ he
  unfold err; rw [evAl,evBe]; positivity

def num {T : Type} [Add T] [Sub T] (mul : T → T → T) (c : T → T) (h : ℕ → ℕ → T) : T :=
  let z := h 0 0
  let p := h 1 0 - c (h 0 1)
  let d := h 0 1 - c (h 1 0)
  let pp := h 2 0 - c (h 1 1 + h 1 1) + c (c (h 0 2))
  let pd := h 1 1 - c (h 2 0 + h 0 2) + c (c (h 1 1))
  let ppd := h 2 1 - c (h 3 0 + h 1 2 + h 1 2) + c (c (h 0 3 + h 2 1 + h 2 1)) - c (c (c (h 1 2)))
  mul (mul ppd z) z - mul (mul pp d) z - mul (mul (p+p) pd) z + mul (mul (p+p) p) d
lemma numGood (H : ℝ → K) (j : ℕ → ℕ → J) (s : ℝ) (hj : ∀ i k, Good (fun t => H t i k) (j i k)) : Good (fun t => num (·*·) ((2*s*t)*·) (H t)) (num jm (shift s) j) := by
  unfold num; repeat' first | apply hj | apply plus | apply minus | apply prod | apply times
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
lemma symbolic (u : ℕ → ℝ) (h0 : u 0 = 1) (h1 : u 1 = 0) (h3 : u 3 = 0) (h5 : u 5 = 0) (h7 : u 7 = 0) :
  num jm (shift (u 2)) (M (u 2) (fun i j => u i*u j)) = ⟨0,0,0,4*(u 4-3*(u 2)^2)^2⟩ := by
  simp only [num, jm, shift, M, ja, jb, J.mk.injEq]
  norm_num [act,coeffC,coeffD,h0,h1,h3,h5,h7] <;> (repeat' constructor) <;> ring

def Q (s t : ℝ) : Mat := !![t-2*s*t^2,-t;-t,2*t]
lemma qpos {s t : ℝ} (ht : 0 < t) (hs : 4*s*t < 1) : (Q s t).PosDef := by
  apply PosDef.of_dotProduct_mulVec_pos
  · ext i j; fin_cases i <;> fin_cases j <;> rfl
  · intro x hx; simp [dotProduct,mulVec,Fin.sum_univ_two,Q]
    by_cases h0 : x 0 = 0
    · have h1 : x 1 ≠ 0 := fun e => hx (by ext i; fin_cases i <;> assumption)
      rw [h0]; nlinarith [mul_pos ht (sq_pos_of_ne_zero h1)]
    · nlinarith [mul_pos (mul_pos ht (sub_pos.mpr hs)) (sq_pos_of_ne_zero h0),mul_nonneg ht.le (sq_nonneg (2*x 1-x 0))]
lemma dirQ (s t : ℝ) : (Q s t) *ᵥ v = ![-(2*s*t)*t,t] := by
  ext i; fin_cases i <;> simp [Q,v,mulVec,dotProduct,Fin.sum_univ_two] <;> ring
abbrev coord (i : Fin 2) : E := if i=0 then .atom 1 0 else .atom 0 1
abbrev cent (m : V) (i : Fin 2) := (coord i).plus (con (-m i))
abbrev en (m : V) (h : ℝ) (i j : Fin 2) := (cent m i).times (((cent m 1).plus (.sm (-h) (cent m 0))).times (cent m j))
lemma eco (i : Fin 2) (x : V) : ev (coord i) x = x i := by fin_cases i <;> simp [coord,ev,mon]
lemma I00 (g : V → ℝ) : I g 0 0 = ∫ x, g x := by simp [I,mon]
lemma densityEq (s t : ℝ) {c : Mat} (hc : c⁻¹ = Q s t) : density c = fun x => Z^2 * tilt G s t x := by
  funext x
  simp only [density,hc, Matrix.mulVec,dotProduct,Fin.sum_univ_two,Q,v,Pi.sub_apply,tilt,evAl,evBe,G,w1,pow_zero,one_mul,(show Even 4 by decide).pow_abs]
  field_simp [Zpos.ne']; rw [← Real.exp_add,← Real.exp_add]; congr 1; simp; ring
set_option maxHeartbeats 2000000 in
lemma formula (g : V → ℝ) (hW : W g) (hg : Continuous g) (hp : ∀ x, 0 < g x)
    (cov : Mat) (C : ℝ) (hC : C ≠ 0) (hden : density cov = fun x => C * g x)
    (t h : ℝ) (dir : cov⁻¹ *ᵥ v = ![-h*t,t]) :
    (dotProduct ![1,-h] ((thirdMomentMatrix cov).mulVec ![1,-h]))*(I g 0 0)^3 = -t*num (·*·) (h*·) (I g) := by
  let z := I g 0 0
  have hz : 0 < z := by rw [show z = _ from I00 g]; exact integral_pos_of_integrable_nonneg_nonzero hg (by simpa [mon] using hW 0 0) (fun x => (hp x).le) (hp 0).ne'
  have normeq : normalization cov = C * z := by rw [normalization, hden, integral_const_mul, ← I00]
  have ep (p : E) : (∫ x, ev p x * g x) = act p (I g) 0 0 := by rw [← (mass p g hW).2, I00]
  let m : V := ![I g 1 0/z, I g 0 1/z]
  have me : mean cov = m := by
    ext i
    have he : (∫ x : V, x i * density cov x) = C * (∫ x : V, x i * g x) := by
      rw [hden, ← integral_const_mul]; congr 1; funext x; ring
    rw [mean,normeq,he]
    have hm : m i = (∫ x : V, x i*g x)/z := by fin_cases i <;> simp [m,I,mon]
    rw [hm]; field_simp [hC,hz.ne']
  have entry (i j : Fin 2) : thirdMomentMatrix cov i j = -(t*(act (en m h i j) (I g) 0 0/z)) := by
    have he : (fun x : V => centered cov x i * (centered cov x ⬝ᵥ (cov⁻¹ *ᵥ v)) * centered cov x j * density cov x) = fun x => (C*t)*(ev (en m h i j) x*g x) := by
      funext x
      simp only [centered,me,dir,hden,dotProduct,Fin.sum_univ_two,Matrix.cons_val_zero,Matrix.cons_val_one,Pi.sub_apply,ev,eco,mon,pow_zero,mul_one]
      ring
    rw [thirdMomentMatrix,normeq,he,integral_const_mul,ep]
    field_simp [hC,hz.ne']
  simp only [dotProduct,Fin.sum_univ_two,mulVec,entry,Matrix.cons_val_zero,Matrix.cons_val_one]
  norm_num [act,coord,cent,en,con,m,num]
  change _ * z^3 = _
  field_simp [hz.ne']
  <;> ring
end Small
open Small

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_351829.main) := by
  intro h
  have hs : 0 ≤ u 2 := div_nonneg (integral_nonneg fun x => by unfold w1; positivity) Zpos.le
  have ej := numGood (fun t => I (tilt G (u 2) t)) _ (u 2) (momentsJet _ hs)
  rw [baseI,symbolic u u0 (uodd 1 (by decide)) (uodd 3 (by decide)) (uodd 5 (by decide)) (uodd 7 (by decide))] at ej
  have ep := eventuallyPos ej (mul_pos (by norm_num) (sq_pos_of_ne_zero (sub_ne_zero.mpr cumulantNe)))
  obtain ⟨t,ht,hp⟩ := ((nearS (u 2)).and ep).exists
  let g := tilt G (u 2) t
  have hg : Continuous g := by change Continuous (fun x => tilt G (u 2) t x); simp only [tilt,evAl,evBe,G,w1]; fun_prop
  have hgp (x : V) : 0 < g x := by dsimp [g,tilt,G,w1]; positivity [Zpos]
  have hw : W g := tiltW baseW (by unfold G w1; fun_prop) hs ht.1.le ht.2.2.le
  have hq := qpos ht.1 ht.2.2
  have hinv : (Q (u 2) t)⁻¹⁻¹ = Q (u 2) t := Matrix.nonsing_inv_nonsing_inv _ (isUnit_iff_ne_zero.mpr hq.det_pos.ne')
  have hf := formula g hw hg hgp _ (Z^2) (pow_ne_zero 2 Zpos.ne') (densityEq _ _ hinv) t (2*u 2*t) (by rw [hinv]; exact dirQ _ _)
  have hpd := (h _ hq.inv).dotProduct_mulVec_nonneg (![1,-(2*u 2*t)] : V)
  have hz : 0 ≤ I g 0 0 := by rw [I00]; exact integral_nonneg fun x => (hgp x).le
  have hn : 0 ≤ -t * num (·*·) ((2*u 2*t)*·) (I g) := by rw [← hf]; exact mul_nonneg (by simpa only [star_trivial] using hpd) (pow_nonneg hz 3)
  exact (not_lt_of_ge hn) (mul_neg_of_neg_of_pos (neg_neg_of_pos ht.1) hp)
