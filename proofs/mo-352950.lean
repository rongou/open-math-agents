import OMAStatements.S_mo_352950
import Mathlib

open unitInterval OMA.S_mo_352950

namespace OMA.Aux352950

def intConst (g : I → ℝ) (hg : Continuous g) (hint : ∀ t, ∃ n : ℤ, g t = n) : g 0 = g 1 := by
  obtain ⟨m, hm⟩ := hint 0
  obtain ⟨k, hk⟩ := hint 1
  by_contra hne
  rw [hm, hk] at hne
  have hmk : m ≠ k := fun h => hne (by rw [h])
  rcases lt_or_gt_of_ne hmk with h | h
  · have hk' : (m:ℝ) + 1 ≤ k := by exact_mod_cast h
    have hmem : ((m:ℝ) + 1/2) ∈ Set.Icc (g 0) (g 1) := by
      rw [hm, hk]; constructor <;> linarith
    obtain ⟨t, ht⟩ := intermediate_value_univ 0 1 hg hmem
    obtain ⟨n, hn⟩ := hint t
    rw [hn] at ht
    have h1' : m < n := by
      have : (m:ℝ) < n := by linarith
      exact_mod_cast this
    have h2' : n < m + 1 := by
      have : (n:ℝ) < ((m + 1 : ℤ) : ℝ) := by push_cast; linarith
      exact_mod_cast this
    omega
  · have hk' : (k:ℝ) + 1 ≤ m := by exact_mod_cast h
    have hmem : ((k:ℝ) + 1/2) ∈ Set.Icc (g 1) (g 0) := by
      rw [hm, hk]; constructor <;> linarith
    obtain ⟨t, ht⟩ := intermediate_value_univ 1 0 hg hmem
    obtain ⟨n, hn⟩ := hint t
    rw [hn] at ht
    have h1' : k < n := by
      have : (k:ℝ) < n := by linarith
      exact_mod_cast this
    have h2' : n < k + 1 := by
      have : (n:ℝ) < ((k + 1 : ℤ) : ℝ) := by push_cast; linarith
      exact_mod_cast this
    omega

def expOne (z : ℂ) (hz : Complex.exp z = 1) : ∃ n : ℤ, z.im / (2 * Real.pi) = n := by
  obtain ⟨n, hn⟩ := Complex.exp_eq_one_iff.mp hz
  refine ⟨n, ?_⟩
  rw [hn]
  simp

def noLoop (G : C(I × I, {z : ℂ // z ≠ 0})) (f0 : C(I, ℂ))
    (h0 : ∀ s, G (0, s) = ⟨Complex.exp (f0 s), Complex.exp_ne_zero _⟩)
    (hf0 : f0 1 - f0 0 = 2 * Real.pi * Complex.I)
    (hper : ∀ τ, G (τ, 0) = G (τ, 1))
    (hend : ∀ s, G (1, s) = G (1, 0)) : False := by
  have cov := Complex.isCoveringMap_exp
  set L := cov.liftHomotopy G f0 h0 with hLdef
  have hL : ∀ x, Complex.exp (L x) = (G x : ℂ) := fun x => by
    have := congr_fun (cov.liftHomotopy_lifts G f0 h0) x
    exact congrArg Subtype.val this
  have hL0 : ∀ s, L (0, s) = f0 s := cov.liftHomotopy_zero G f0 h0
  have hLc : Continuous L := L.continuous
  let d : I → ℝ := fun τ => (L (τ, 1) - L (τ, 0)).im / (2 * Real.pi)
  have dcont : Continuous d := by fun_prop
  have dint : ∀ τ, ∃ n : ℤ, d τ = n := fun τ => by
    apply expOne
    rw [Complex.exp_sub, hL, hL, hper τ]
    exact div_self (G (τ, 1)).2
  have d0 : d 0 = 1 := by
    simp only [d, hL0, hf0]
    simp
  let e : I → ℝ := fun s => (L (1, s) - L (1, 0)).im / (2 * Real.pi)
  have econt : Continuous e := by fun_prop
  have eint : ∀ s, ∃ n : ℤ, e s = n := fun s => by
    apply expOne
    rw [Complex.exp_sub, hL, hL, hend s]
    exact div_self (G (1, 0)).2
  have e0 : e 0 = 0 := by simp [e]
  have e1 := intConst e econt eint
  have d1 : d 1 = 0 := by
    have : d 1 = e 1 := rfl
    rw [this, ← e1, e0]
  have := intConst d dcont dint
  rw [d0, d1] at this
  norm_num at this



def pt (a b c : ℝ) : E3 := WithLp.toLp 2 ![a, b, c]

def pt0 (a b c : ℝ) : pt a b c 0 = a := by simp [pt]
def pt1 (a b c : ℝ) : pt a b c 1 = b := by simp [pt]
def pt2 (a b c : ℝ) : pt a b c 2 = c := by simp [pt]

def pt_eta (x : E3) : x = pt (x 0) (x 1) (x 2) := by
  ext i; fin_cases i <;> simp [pt]

def dist_eq3 (x y : E3) :
    dist x y = Real.sqrt ((x 0 - y 0)^2 + (x 1 - y 1)^2 + (x 2 - y 2)^2) := by
  rw [EuclideanSpace.dist_eq]; simp [Fin.sum_univ_three, Real.dist_eq, sq_abs]

noncomputable def Af (p : E3) : ℝ := Real.sqrt (p 0 ^ 2 + p 1 ^ 2) - 1
noncomputable def Nf (p : E3) : ℝ := Real.sqrt (Af p ^ 2 + p 2 ^ 2)
noncomputable def cf (p : E3) : ℝ := Af p / Nf p
noncomputable def sf (p : E3) : ℝ := p 2 / Nf p
def rot (c s : ℝ) (p : E3) : E3 := pt (p 0 * c - p 1 * s) (p 0 * s + p 1 * c) (p 2)

def Nf_pos (p : E3) (hp : p ∉ circle) : 0 < Nf p := by
  unfold Nf
  apply Real.sqrt_pos.mpr
  by_contra hle
  replace hle := not_lt.mp hle
  have h1 : Af p = 0 := by nlinarith [sq_nonneg (Af p), sq_nonneg (p 2)]
  have h2 : p 2 = 0 := by nlinarith [sq_nonneg (Af p), sq_nonneg (p 2)]
  apply hp
  refine ⟨?_, h2⟩
  unfold Af at h1
  have h3 : Real.sqrt (p 0 ^ 2 + p 1 ^ 2) = 1 := by linarith
  have h4 := Real.sq_sqrt (show (0:ℝ) ≤ p 0 ^ 2 + p 1 ^ 2 by positivity)
  rw [h3] at h4
  linarith

def cs_one (p : E3) (hp : p ∉ circle) : cf p ^ 2 + sf p ^ 2 = 1 := by
  have hN := Nf_pos p hp
  have hsq : Nf p ^ 2 = Af p ^ 2 + p 2 ^ 2 := by
    unfold Nf; exact Real.sq_sqrt (by positivity)
  unfold cf sf
  field_simp
  linarith

def rot_q (c s : ℝ) (hcs : c ^ 2 + s ^ 2 = 1) (p : E3) :
    rot c s p 0 ^ 2 + rot c s p 1 ^ 2 = p 0 ^ 2 + p 1 ^ 2 := by
  simp only [rot, pt0, pt1]
  linear_combination (p 0 ^ 2 + p 1 ^ 2) * hcs

def rot_2 (c s : ℝ) (p : E3) : rot c s p 2 = p 2 := by simp [rot, pt2]

def Af_rot (c s : ℝ) (hcs : c ^ 2 + s ^ 2 = 1) (p : E3) : Af (rot c s p) = Af p := by
  unfold Af; rw [rot_q c s hcs]

def Nf_rot (c s : ℝ) (hcs : c ^ 2 + s ^ 2 = 1) (p : E3) : Nf (rot c s p) = Nf p := by
  unfold Nf; rw [Af_rot c s hcs, rot_2]

def cf_rot (c s : ℝ) (hcs : c ^ 2 + s ^ 2 = 1) (p : E3) : cf (rot c s p) = cf p := by
  unfold cf; rw [Af_rot c s hcs, Nf_rot c s hcs]

def sf_rot (c s : ℝ) (hcs : c ^ 2 + s ^ 2 = 1) (p : E3) : sf (rot c s p) = sf p := by
  unfold sf; rw [Nf_rot c s hcs, rot_2]

def rot_inv (c s : ℝ) (hcs : c ^ 2 + s ^ 2 = 1) (p : E3) : rot c (-s) (rot c s p) = p := by
  conv_rhs => rw [pt_eta p]
  simp only [rot, pt0, pt1, pt2]
  congr 1
  · linear_combination p 0 * hcs
  · linear_combination p 1 * hcs

def rot_notin (c s : ℝ) (hcs : c ^ 2 + s ^ 2 = 1) (p : E3) (hp : p ∉ circle) :
    rot c s p ∉ circle := by
  intro h
  apply hp
  obtain ⟨h1, h2⟩ := h
  rw [rot_q c s hcs] at h1
  rw [rot_2] at h2
  exact ⟨h1, h2⟩

def cs_neg (p : E3) (hp : p ∉ circle) : cf p ^ 2 + (-sf p) ^ 2 = 1 := by
  rw [neg_sq]; exact cs_one p hp

def coord_cont (i : Fin 3) : Continuous (fun p : E3 => p i) := by fun_prop

def Af_cont : Continuous Af := by
  unfold Af
  have := coord_cont 0; have := coord_cont 1
  fun_prop

def Nf_cont : Continuous Nf := by
  unfold Nf
  have := Af_cont; have := coord_cont 2
  fun_prop

def cf_cont : Continuous (fun q : {x : E3 // x ∉ circle} => cf q) := by
  unfold cf
  exact (Af_cont.comp continuous_subtype_val).div (Nf_cont.comp continuous_subtype_val)
    (fun q => (Nf_pos q q.2).ne')

def sf_cont : Continuous (fun q : {x : E3 // x ∉ circle} => sf q) := by
  unfold sf
  exact ((coord_cont 2).comp continuous_subtype_val).div (Nf_cont.comp continuous_subtype_val)
    (fun q => (Nf_pos q q.2).ne')

def pt_cont : Continuous (fun v : ℝ × ℝ × ℝ => pt v.1 v.2.1 v.2.2) := by unfold pt; fun_prop

def rot_cont {X : Type*} [TopologicalSpace X] (c s : X → ℝ) (p : X → E3)
    (hc : Continuous c) (hs : Continuous s) (hp : Continuous p) :
    Continuous (fun x => rot (c x) (s x) (p x)) := by
  unfold rot
  have h0 := (coord_cont 0).comp hp
  have h1 := (coord_cont 1).comp hp
  have h2 := (coord_cont 2).comp hp
  have : Continuous (fun x => ((p x 0 * c x - p x 1 * s x), (p x 0 * s x + p x 1 * c x), p x 2)) := by
    simp only [Function.comp_def] at h0 h1 h2
    fun_prop
  exact pt_cont.comp this

noncomputable def hmap : {x : E3 // x ∉ circle} ≃ₜ {x : E3 // x ∉ circle} where
  toFun x := ⟨rot (cf x) (sf x) x, rot_notin _ _ (cs_one x x.2) x x.2⟩
  invFun x := ⟨rot (cf x) (-sf x) x, rot_notin _ _ (cs_neg x x.2) x x.2⟩
  left_inv x := by
    apply Subtype.ext
    simp only
    rw [cf_rot _ _ (cs_one x x.2), sf_rot _ _ (cs_one x x.2), rot_inv _ _ (cs_one x x.2)]
  right_inv x := by
    apply Subtype.ext
    simp only
    rw [cf_rot _ _ (cs_neg x x.2), sf_rot _ _ (cs_neg x x.2)]
    have := rot_inv (cf x) (-sf x) (cs_neg x x.2) (x : E3)
    rw [neg_neg] at this
    exact this
  continuous_toFun := by
    apply Continuous.subtype_mk
    exact rot_cont _ _ _ cf_cont sf_cont continuous_subtype_val
  continuous_invFun := by
    apply Continuous.subtype_mk
    exact rot_cont _ _ _ cf_cont sf_cont.neg continuous_subtype_val

def circ_ne : circle.Nonempty := ⟨pt 1 0 0, by simp [circle, pt0, pt1, pt2]⟩

def far (x : E3) (hx : ∀ y ∈ circle, (9/16 : ℝ) ≤ (x 0 - y 0)^2 + (x 1 - y 1)^2 + (x 2 - y 2)^2) :
    (1/2 : ℝ) < Metric.infDist x circle ∧ x ∉ circle := by
  have h34 : (3/4 : ℝ) ≤ Metric.infDist x circle := by
    rw [Metric.le_infDist circ_ne]
    intro y hy
    rw [dist_eq3]
    apply Real.le_sqrt_of_sq_le
    have := hx y hy
    linarith
  refine ⟨by linarith, fun hm => ?_⟩
  rw [Metric.infDist_zero_of_mem hm] at h34
  linarith

def far_axis (t : ℝ) : (1/2 : ℝ) < Metric.infDist (pt 0 0 t) circle ∧ pt 0 0 t ∉ circle := by
  apply far
  intro y hy
  obtain ⟨h1, h2⟩ := hy
  simp only [pt0, pt1, pt2]
  rw [h2]
  nlinarith [sq_nonneg t]

def far_mer (a b : ℝ) (hab : a ^ 2 + b ^ 2 = 1) :
    (1/2 : ℝ) < Metric.infDist (pt (1 + 3/4 * a) 0 (3/4 * b)) circle ∧
      pt (1 + 3/4 * a) 0 (3/4 * b) ∉ circle := by
  apply far
  intro y hy
  obtain ⟨h1, h2⟩ := hy
  simp only [pt0, pt1, pt2]
  rw [h2]
  have ha : a ≥ -1 := by nlinarith [sq_nonneg b, sq_nonneg (a + 1)]
  have hy0 : y 0 ≤ 1 := by nlinarith [sq_nonneg (y 1), sq_nonneg (y 0 - 1)]
  nlinarith [mul_le_mul_of_nonneg_left hy0 (show (0:ℝ) ≤ 1 + 3/4 * a by linarith)]

def rot_axis (c s t : ℝ) : rot c s (pt 0 0 t) = pt 0 0 t := by
  simp [rot, pt0, pt1, pt2]

noncomputable def Hc (τ s : ℝ) : E3 :=
  pt (1 + (1 - τ) * (3/4) * Real.cos (2 * Real.pi * s)) 0 ((1 - τ) * (3/4) * Real.sin (2 * Real.pi * s))

def Hc_cont : Continuous (fun x : I × I => Hc x.1 x.2) := by
  unfold Hc
  have : Continuous (fun x : I × I => ((1 + (1 - (x.1:ℝ)) * (3/4) * Real.cos (2 * Real.pi * x.2)),
      (0:ℝ), ((1 - (x.1:ℝ)) * (3/4) * Real.sin (2 * Real.pi * x.2)))) := by fun_prop
  exact pt_cont.comp this

def Hc_pos (τ s : I) : 0 < Hc τ s 0 := by
  unfold Hc; rw [pt0]
  have h1 := τ.2.1; have h2 := τ.2.2
  have := Real.neg_one_le_cos (2 * Real.pi * s)
  nlinarith

def mer_cs (a b : ℝ) (hab : a ^ 2 + b ^ 2 = 1) :
    cf (pt (1 + 3/4 * a) 0 (3/4 * b)) = a ∧ sf (pt (1 + 3/4 * a) 0 (3/4 * b)) = b := by
  have ha : a ≥ -1 := by nlinarith [sq_nonneg b, sq_nonneg (a + 1)]
  have hA : Af (pt (1 + 3/4 * a) 0 (3/4 * b)) = 3/4 * a := by
    unfold Af; rw [pt0, pt1]
    rw [show (1 + 3/4 * a) ^ 2 + (0:ℝ) ^ 2 = (1 + 3/4 * a) ^ 2 by ring]
    rw [Real.sqrt_sq (by linarith)]; ring
  have hN : Nf (pt (1 + 3/4 * a) 0 (3/4 * b)) = 3/4 := by
    unfold Nf; rw [hA, pt2]
    rw [show (3/4 * a) ^ 2 + (3/4 * b) ^ 2 = (3/4 : ℝ) ^ 2 by linear_combination (9/16) * hab]
    rw [Real.sqrt_sq (by norm_num)]
  unfold cf sf
  rw [hA, hN, pt2]
  constructor <;> field_simp

def zc (q : E3) : ℂ := (q 0 : ℂ) + (q 1 : ℂ) * Complex.I

def zc_cont : Continuous zc := by
  unfold zc
  have h0 := coord_cont 0
  have h1 := coord_cont 1
  fun_prop

noncomputable def Gmap (hh : E3 ≃ₜ E3) (off : ∀ q : E3, 0 < q 0 → zc (hh q) ≠ 0) :
    C(I × I, {z : ℂ // z ≠ 0}) :=
  ⟨fun x => ⟨zc (hh (Hc x.1 x.2)), off _ (Hc_pos x.1 x.2)⟩,
    Continuous.subtype_mk (zc_cont.comp (hh.continuous.comp Hc_cont)) _⟩

noncomputable def f0 : C(I, ℂ) := ⟨fun s => ((Real.log (1 + 3/4 * Real.cos (2 * Real.pi * s)) : ℝ) : ℂ)
      + ((2 * Real.pi * s : ℝ) : ℂ) * Complex.I, by
    have hl : Continuous (fun s : I => Real.log (1 + 3/4 * Real.cos (2 * Real.pi * s))) := by
      apply Continuous.log (by fun_prop)
      intro s
      have := Real.neg_one_le_cos (2 * Real.pi * s)
      linarith
    fun_prop⟩

def f0_diff : f0 1 - f0 0 = 2 * Real.pi * Complex.I := by simp [f0]

def Hc_per (τ : ℝ) : Hc τ ((0 : I) : ℝ) = Hc τ ((1 : I) : ℝ) := by simp [Hc]

def Hc_end (s : ℝ) : Hc ((1 : I) : ℝ) s = Hc ((1 : I) : ℝ) 0 := by simp [Hc]

def Hc_zero (s : ℝ) : Hc ((0 : I) : ℝ) s = pt (1 + 3/4 * Real.cos (2 * Real.pi * s)) 0
    (3/4 * Real.sin (2 * Real.pi * s)) := by
  unfold Hc; congr 1 <;> simp

def exp_f0 (s : I) (a b : ℝ) (ha : a = Real.cos (2 * Real.pi * s))
    (hb : b = Real.sin (2 * Real.pi * s)) :
    zc (rot a b (pt (1 + 3/4 * a) 0 (3/4 * b))) = Complex.exp (f0 s) := by
  have hpos : 0 < 1 + 3/4 * a := by
    have := Real.neg_one_le_cos (2 * Real.pi * s); rw [ha]; linarith
  subst ha hb
  simp only [zc, rot, pt0, pt1, f0, ContinuousMap.coe_mk]
  rw [Complex.exp_add, ← Complex.ofReal_exp, Real.exp_log hpos, Complex.exp_mul_I,
    ← Complex.ofReal_cos, ← Complex.ofReal_sin]
  push_cast
  ring

end OMA.Aux352950

open OMA.Aux352950 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_352950.main) := by
  intro H
  obtain ⟨hh, hhh⟩ := H hmap (1/2) (by norm_num)
  have axis : ∀ t : ℝ, hh (pt 0 0 t) = pt 0 0 t := fun t => by
    have := hhh ⟨pt 0 0 t, (far_axis t).2⟩ (far_axis t).1
    rw [this]
    exact rot_axis _ _ t
  have off : ∀ q : E3, 0 < q 0 → zc (hh q) ≠ 0 := by
    intro q hq hz
    have e0 : hh q 0 = 0 := by
      have := congrArg Complex.re hz; simpa [zc] using this
    have e1 : hh q 1 = 0 := by
      have := congrArg Complex.im hz; simpa [zc] using this
    have : hh q = hh (pt 0 0 (hh q 2)) := by
      rw [axis]; conv_lhs => rw [pt_eta (hh q)]
      rw [e0, e1]
    have := congrArg (fun p : E3 => p 0) (hh.injective this)
    simp only [pt0] at this
    linarith
  refine noLoop (Gmap hh off) f0 ?_ f0_diff ?_ ?_
  · intro s
    apply Subtype.ext
    have hab : Real.cos (2 * Real.pi * s) ^ 2 + Real.sin (2 * Real.pi * s) ^ 2 = 1 :=
      Real.cos_sq_add_sin_sq _
    have hx := hhh ⟨_, (far_mer _ _ hab).2⟩ (far_mer _ _ hab).1
    obtain ⟨hc, hs⟩ := mer_cs _ _ hab
    show zc (hh (Hc ((0 : I) : ℝ) s)) = _
    rw [Hc_zero, hx]
    show zc (rot (cf _) (sf _) _) = _
    rw [hc, hs]
    exact exp_f0 s _ _ rfl rfl
  · intro τ
    apply Subtype.ext
    show zc (hh (Hc τ ((0 : I) : ℝ))) = zc (hh (Hc τ ((1 : I) : ℝ)))
    rw [Hc_per]
  · intro s
    apply Subtype.ext
    show zc (hh (Hc ((1 : I) : ℝ) s)) = zc (hh (Hc ((1 : I) : ℝ) ((0 : I) : ℝ)))
    rw [Hc_end s, Hc_end ((0 : I) : ℝ)]
