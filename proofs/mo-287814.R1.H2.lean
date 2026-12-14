import OMAReductions.R_mo_287814_R1



/- References:
H. Davenport, A note on binary cubic forms, 1961, https://doi.org/10.1112/S0025579300002138
D. Kaliada, F. Götze and O. Kukso, The asymptotic number of integral cubic polynomials with bounded heights and discriminants, 2013, https://arxiv.org/abs/1307.3983
-/

-- Problem: mo-287814 (statement written in this run, statements/mo-287814.lean)
-- Credit: @julianibarz

namespace OMA.Mo287814

open S_mo_287814

abbrev Form (R : Type) := R × R × R × R
abbrev Point (R : Type) := R × R

def evalForm {R : Type} [CommRing R] (f : Form R) (v : Point R) : R :=
  f.1 * v.1^3 + f.2.1 * v.1^2*v.2 + f.2.2.1 * v.1*v.2^2 + f.2.2.2 * v.2^3

def formCast (f : Form ℤ) : Form ℝ :=
  (f.1, f.2.1, f.2.2.1, f.2.2.2)

def pointCast (v : Point ℤ) : Point ℝ := (v.1, v.2)

def det {R : Type} [CommRing R] (v w : Point R) : R := v.1*w.2 - v.2*w.1

def lin {R : Type} [CommRing R] (v w : Point R) (x : Point R) : Point R :=
  (v.1*x.1+w.1*x.2, v.2*x.1+w.2*x.2)

def mixed {R : Type} [CommRing R] (f : Form R) (v w : Point R) : R :=
  3*f.1*v.1^2*w.1 + f.2.1*(v.1^2*w.2+2*v.1*v.2*w.1) +
    f.2.2.1*(v.2^2*w.1+2*v.1*v.2*w.2) + 3*f.2.2.2*v.2^2*w.2

def substForm {R : Type} [CommRing R] (f : Form R) (v w : Point R) : Form R :=
  (evalForm f v, mixed f v w, mixed f w v, evalForm f w)

def scaleForm (k : ℝ) (f : Form ℝ) : Form ℝ :=
  (k*f.1, k*f.2.1, k*f.2.2.1, k*f.2.2.2)

def model (s : ℝ) : Form ℝ := (s, 0, 1, 0)

def psize (v : Point ℝ) : ℝ := max |v.1| |v.2|

lemma eval_subst {R : Type} [CommRing R] (f : Form R) (v w x : Point R) :
    evalForm (substForm f v w) x = evalForm f (lin v w x) := by
  simp only [evalForm, substForm, mixed, lin]
  ring

lemma eval_scale (k : ℝ) (f : Form ℝ) (x : Point ℝ) :
    evalForm (scaleForm k f) x = k * evalForm f x := by
  simp only [evalForm, scaleForm]
  ring

lemma eval_model (s : ℝ) (x : Point ℝ) :
    evalForm (model s) x = x.1 * (s*x.1^2 + x.2^2) := by
  simp only [evalForm, model]
  ring

lemma mixed_model (s : ℝ) (v w : Point ℝ) :
    mixed (model s) v w = (3*s*v.1^2+v.2^2)*w.1 + 2*v.1*v.2*w.2 := by
  simp only [mixed, model]
  ring

lemma form_ext_eval {f g : Form ℝ} (h : ∀ x, evalForm f x = evalForm g x) : f = g := by
  have h1 := h (1,0)
  have h2 := h (0,1)
  have h3 := h (1,1)
  have h4 := h (1,-1)
  norm_num [evalForm] at h1 h2 h3 h4
  exact Prod.ext h1 (Prod.ext (by linarith) (Prod.ext (by linarith) h2))

lemma lin_comp {R : Type} [CommRing R] (v w : Point R) (x y z : Point R) :
    lin v w (lin x y z) = lin (lin v w x) (lin v w y) z := by
  apply Prod.ext <;> simp only [lin] <;> ring

lemma det_lin {R : Type} [CommRing R] (v w : Point R) (x y : Point R) :
    det (lin v w x) (lin v w y) = det v w * det x y := by
  simp only [det, lin]
  ring

lemma subst_cast (f : Form ℤ) (v w : Point ℤ) :
    formCast (substForm f v w) = substForm (formCast f) (pointCast v) (pointCast w) := by
  simp [formCast, pointCast, substForm, evalForm, mixed]

lemma formCast_injective : Function.Injective formCast := by
  intro f g h
  obtain ⟨a,b,c,d⟩ := f
  obtain ⟨e,f,g,i⟩ := g
  simp [formCast, Prod.mk.injEq] at h ⊢
  exact h

lemma real_cubic_root (a b c d : ℝ) (ha : a ≠ 0) :
    ∃ r : ℝ, a*r^3 + b*r^2 + c*r + d = 0 := by
  let t := 2 + (|b|+|c|+|d|)/|a|
  have ha' : 0 < |a| := abs_pos.mpr ha
  have ht : 1 ≤ t := by
    dsimp [t]
    have h : 0 ≤ (|b|+|c|+|d|)/|a| := by positivity
    linarith
  have hS : |b| + |c| + |d| < |a| * t := by
    dsimp [t]
    have hc : |a| * ((|b|+|c|+|d|)/|a|) = |b|+|c|+|d| := by
      field_simp
    rw [mul_add, hc]
    linarith
  have hsmall (x : ℝ) (hx : |x| = t) : |b*x^2+c*x+d| < |a| *t^3 := by
    calc
      _ ≤ |b*x^2+c*x|+|d| := abs_add_le _ _
      _ ≤ |b*x^2|+|c*x|+|d| := add_le_add (abs_add_le _ _) le_rfl
      _ = |b| *t^2+|c| *t+|d| := by rw [abs_mul, abs_mul, abs_pow, hx]
      _ ≤ (|b|+|c|+|d|)*t^2 := by
        have ht2 : t ≤ t^2 := by nlinarith
        have ht2' : 1 ≤ t^2 := le_trans ht ht2
        rw [add_mul, add_mul]
        exact add_le_add (add_le_add le_rfl (mul_le_mul_of_nonneg_left ht2 (abs_nonneg c)))
          (by simpa using mul_le_mul_of_nonneg_left ht2' (abs_nonneg d))
      _ < (|a| * t)*t^2 := mul_lt_mul_of_pos_right hS (by positivity)
      _ = _ := by ring
  let p : ℝ → ℝ := fun x => a*x^3 + b*x^2 + c*x + d
  have hp : Continuous p := by fun_prop
  have he : -t ≤ t := by linarith
  have hleft := abs_lt.mp (hsmall (-t) (by rw [abs_neg, abs_of_pos (by linarith)]))
  have hright := abs_lt.mp (hsmall t (abs_of_pos (by linarith)))
  rcases lt_or_gt_of_ne ha with hn | hp'
  · have hL : 0 ≤ p (-t) := by
      rw [abs_of_neg hn] at hleft
      dsimp [p]
      linarith only [hleft.1]
    have hR : p t ≤ 0 := by
      rw [abs_of_neg hn] at hright
      dsimp [p]
      linarith only [hright.2]
    obtain ⟨r, _, hr⟩ := intermediate_value_Icc' he hp.continuousOn ⟨hR,hL⟩
    exact ⟨r, hr⟩
  · have hL : p (-t) ≤ 0 := by
      rw [abs_of_pos hp'] at hleft
      dsimp [p]
      linarith only [hleft.2]
    have hR : 0 ≤ p t := by
      rw [abs_of_pos hp'] at hright
      dsimp [p]
      linarith only [hright.1]
    obtain ⟨r, _, hr⟩ := intermediate_value_Icc he hp.continuousOn ⟨hL,hR⟩
    exact ⟨r, hr⟩

lemma normalize (f : Form ℤ) (ha : f.1 ≠ 0)
    (hD : disc f.1 f.2.1 f.2.2.1 f.2.2.2 ≠ 0) :
    ∃ k s : ℝ, ∃ v w : Point ℝ, (s = 1 ∨ s = -1) ∧ det v w = 1 ∧
      formCast f = scaleForm k (substForm (model s) v w) ∧
      |(disc f.1 f.2.1 f.2.2.1 f.2.2.2 : ℝ)| = 4 * |k| ^ 4 ∧ k ≠ 0 := by
  obtain ⟨a₀,b₀,c₀,d₀⟩ := f
  let a : ℝ := a₀
  let b : ℝ := b₀
  let c : ℝ := c₀
  let d : ℝ := d₀
  have ha' : a ≠ 0 := by
    change (a₀ : ℝ) ≠ 0
    exact_mod_cast (show a₀ ≠ 0 from ha)
  obtain ⟨r,hr⟩ := real_cubic_root a b c d ha'
  let B := b + 3*a*r
  let C := c + 2*b*r + 3*a*r^2
  let β := B / (2*C)
  let E := a - C*β^2
  let D : ℝ := (disc a₀ b₀ c₀ d₀ : ℝ)
  have hD' : D ≠ 0 := by
    change (disc a₀ b₀ c₀ d₀ : ℝ) ≠ 0
    exact_mod_cast (show disc a₀ b₀ c₀ d₀ ≠ 0 from hD)
  have hd : d = -r*(c+b*r+a*r^2) := by linear_combination hr
  have hD0 : D = (B^2-4*a*C)*C^2 := by
    dsimp only [D, disc]
    push_cast
    change b^2*c^2-4*a*c^3-4*b^3*d-27*a^2*d^2+18*a*b*c*d = _
    rw [hd]
    dsimp only [B, C]
    ring
  have hC : C ≠ 0 := by
    intro he
    apply hD'
    simp [hD0, he]
  have hBE : B^2 - 4*a*C = -4*C*E := by
    dsimp only [E, β]
    field_simp
    ring
  have hD1 : D = -4*C^3*E := by rw [hD0,hBE]; ring
  have hE : E ≠ 0 := by
    intro he
    exact hD' (by simp [hD1, he])
  let u := Real.sqrt (Real.sqrt |E/C|)
  have hEC : E / C ≠ 0 := div_ne_zero hE hC
  have hu : 0 < u := Real.sqrt_pos_of_pos (Real.sqrt_pos_of_pos (abs_pos.mpr hEC))
  have hu4 : u^4 = |E/C| := by
    calc
      _ = (u^2)^2 := by ring
      _ = _ := by
        rw [show u^2 = Real.sqrt |E/C| from Real.sq_sqrt (Real.sqrt_nonneg _),
          Real.sq_sqrt (abs_nonneg _)]
  let s : ℝ := if 0 ≤ E/C then 1 else -1
  have hs : s = 1 ∨ s = -1 := by dsimp only [s]; split <;> simp
  have hsE : s * u^4 = E/C := by
    rw [hu4]
    dsimp only [s]
    split
    · simp [abs_of_nonneg (by assumption)]
    · have hn : E/C < 0 := lt_of_not_ge (by assumption)
      simp [abs_of_neg hn]
  have hsEC : C * s * u^4 = E := by
    rw [mul_assoc, hsE]
    field_simp
  let v : Point ℝ := (u, β/u)
  let w : Point ℝ := (-u*r, (1-β*r)/u)
  let k := C*u
  refine ⟨k,s,v,w,hs,?_,?_,?_,mul_ne_zero hC hu.ne'⟩
  · dsimp only [det, v, w]
    field_simp
    ring
  · apply form_ext_eval
    intro x
    obtain ⟨X,Y⟩ := x
    let L := X-r*Y
    have hhead : (lin v w (X,Y)).1 = u*L := by dsimp only [lin, v, w, L]; ring
    have htail : (lin v w (X,Y)).2 = (Y+β*L)/u := by
      dsimp only [lin, v, w, L]
      ring
    rw [eval_scale, eval_subst, eval_model, hhead, htail]
    change a*X^3+b*X^2*Y+c*X*Y^2+d*Y^3 =
      (C*u) * (u*L*(s*(u*L)^2+((Y+β*L)/u)^2))
    have hBβ : B = 2*C*β := by dsimp only [β]; field_simp
    calc
      _ = L * (a*L^2+B*L*Y+C*Y^2) := by dsimp only [L, B, C]; rw [hd]; ring
      _ = L * ((E+C*β^2)*L^2+(2*C*β)*L*Y+C*Y^2) := by
        rw [← hBβ, show E+C*β^2 = a by dsimp only [E]; ring]
      _ = C*L*(s*u^4*L^2+(Y+β*L)^2) := by rw [← hsEC]; ring
      _ = _ := by field_simp
  · change |D| = 4 * |C*u|^4
    have habs : |E| = |C| * u^4 := by
      rw [hu4, abs_div]
      have := abs_ne_zero.mpr hC
      field_simp
    rw [hD1]
    simp only [abs_mul, abs_pow, abs_neg, Nat.abs_ofNat, habs, abs_of_pos hu]
    ring

/-! ### Lattice basis reduction -/

def latticePoint (p q : Point ℝ) (x : Point ℤ) : Point ℝ :=
  lin p q (pointCast x)

def qsize (v : Point ℝ) : ℝ := v.1^2+v.2^2

def dot (v w : Point ℝ) : ℝ := v.1*w.1+v.2*w.2

lemma psize_nonneg (v : Point ℝ) : 0 ≤ psize v :=
  (abs_nonneg _).trans (le_max_left _ _)

lemma psize_sq_le_qsize (v : Point ℝ) : psize v ^ 2 ≤ qsize v := by
  unfold psize qsize
  rcases le_total |v.1| |v.2| with h | h
  · rw [max_eq_right h, sq_abs]
    linarith only [sq_nonneg v.1]
  · rw [max_eq_left h, sq_abs]
    linarith only [sq_nonneg v.2]

lemma qsize_le_psize_sq (v : Point ℝ) : qsize v ≤ 2 * psize v ^ 2 := by
  have h1 := pow_le_pow_left₀ (abs_nonneg v.1) (le_max_left |v.1| |v.2|) 2
  have h2 := pow_le_pow_left₀ (abs_nonneg v.2) (le_max_right |v.1| |v.2|) 2
  rw [sq_abs] at h1 h2
  unfold qsize psize
  linarith only [h1, h2]

lemma qsize_pos {v : Point ℝ} (hv : v ≠ (0,0)) : 0 < qsize v := by
  rcases v with ⟨x,y⟩
  have hn : x ≠ 0 ∨ y ≠ 0 := by
    by_contra! h
    exact hv (Prod.ext h.1 h.2)
  rcases hn with hx | hy
  · exact add_pos_of_pos_of_nonneg (sq_pos_of_ne_zero hx) (sq_nonneg _)
  · exact add_pos_of_nonneg_of_pos (sq_nonneg _) (sq_pos_of_ne_zero hy)

lemma det_abs_le (v w : Point ℝ) : |det v w| ≤ 2 * psize v * psize w := by
  unfold det
  calc
    _ ≤ |v.1*w.2| + |v.2*w.1| := by
      simpa only [sub_eq_add_neg, abs_neg] using abs_add_le (v.1*w.2) (-(v.2*w.1))
    _ = |v.1| *|w.2| + |v.2| *|w.1| := by simp only [abs_mul]
    _ ≤ psize v * psize w + psize v * psize w := by
      unfold psize
      gcongr
      · exact le_max_left _ _
      · exact le_max_right _ _
      · exact le_max_right _ _
      · exact le_max_left _ _
    _ = _ := by ring

lemma lattice_det (p q : Point ℝ) (hd : det p q = 1) (x y : Point ℤ) :
    det (latticePoint p q x) (latticePoint p q y) = (↑(det x y : ℤ) : ℝ) := by
  rw [latticePoint, latticePoint, det_lin, hd, one_mul]
  simp [det, pointCast]

lemma lattice_coords (p q : Point ℝ) (hd : det p q = 1) (x : Point ℤ) :
    det (latticePoint p q x) q = (x.1 : ℝ) ∧
      det p (latticePoint p q x) = (x.2 : ℝ) := by
  constructor
  · simp only [latticePoint, lin, pointCast, det] at *
    linear_combination (x.1 : ℝ) * hd
  · simp only [latticePoint, lin, pointCast, det] at *
    linear_combination (x.2 : ℝ) * hd

lemma latticePoint_injective (p q : Point ℝ) (hd : det p q = 1) :
    Function.Injective (latticePoint p q) := by
  intro x y h
  have hx := lattice_coords p q hd x
  have hy := lattice_coords p q hd y
  rw [h] at hx
  apply Prod.ext
  · exact_mod_cast hx.1.symm.trans hy.1
  · exact_mod_cast hx.2.symm.trans hy.2

lemma latticePoint_zero (p q : Point ℝ) : latticePoint p q (0,0) = (0,0) := by
  simp [latticePoint, lin, pointCast]

lemma psize_eq_zero {v : Point ℝ} (h : psize v = 0) : v = (0,0) := by
  have h1 := le_max_left |v.1| |v.2|
  have h2 := le_max_right |v.1| |v.2|
  change |v.1| ≤ psize v at h1
  change |v.2| ≤ psize v at h2
  rw [h] at h1 h2
  exact Prod.ext (abs_nonpos_iff.mp h1) (abs_nonpos_iff.mp h2)

lemma shortest_point (p q : Point ℝ) (hd : det p q = 1) :
    ∃ x : Point ℤ, x ≠ (0,0) ∧ ∀ y : Point ℤ, y ≠ (0,0) →
      qsize (latticePoint p q x) ≤ qsize (latticePoint p q y) := by
  classical
  let B := 4 * psize p * (psize p + psize q) + 1
  let I := Finset.Icc (-⌊B⌋) ⌊B⌋
  let s := (I ×ˢ I).filter (fun x : Point ℤ => x ≠ (0,0))
  have hB : 1 ≤ B := by
    dsimp [B]
    nlinarith [mul_nonneg (psize_nonneg p) (add_nonneg (psize_nonneg p) (psize_nonneg q))]
  have hb : (1 : ℤ) ≤ ⌊B⌋ := Int.le_floor.mpr (by exact_mod_cast hB)
  have he : (1,0) ∈ s := by
    simp only [s, I, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc]
    refine ⟨⟨⟨by omega,hb⟩,⟨by omega,by omega⟩⟩, by decide⟩
  obtain ⟨x, hx, hmin⟩ := s.exists_min_image (fun x => qsize (latticePoint p q x)) ⟨_,he⟩
  have hunit : latticePoint p q (1,0) = p := by
    simp [latticePoint, lin, pointCast]
  refine ⟨x, (Finset.mem_filter.mp hx).2, ?_⟩
  intro y hy
  have hxle : qsize (latticePoint p q x) ≤ qsize p := by simpa [hunit] using hmin _ he
  by_cases hl : qsize (latticePoint p q y) ≤ qsize p
  · let v := latticePoint p q y
    have hp0 := psize_nonneg p
    have hq0 := psize_nonneg q
    have hv0 := psize_nonneg v
    have hsize : psize v ≤ 2 * psize p := by
      have h1 := psize_sq_le_qsize v
      have h2 := qsize_le_psize_sq p
      by_contra! hn
      have hpow := pow_lt_pow_left₀ hn (show 0 ≤ 2*psize p from mul_nonneg (by norm_num) (psize_nonneg _)) (n := 2) (by decide)
      change qsize v ≤ qsize p at hl
      nlinarith only [hpow, h1, h2, hl, sq_nonneg (psize p)]
    have hy1 : |(y.1 : ℝ)| ≤ B := by
      rw [← (lattice_coords p q hd y).1]
      have hmid : 2 * psize v * psize q ≤ 4 * psize p * (psize p + psize q) := by
        calc
          _ ≤ 2 * (2 * psize p) * (psize p + psize q) := by
            gcongr
            linarith [psize_nonneg p]
          _ = _ := by ring
      exact (det_abs_le v q).trans (hmid.trans (by dsimp [B]; linarith))
    have hy2 : |(y.2 : ℝ)| ≤ B := by
      rw [← (lattice_coords p q hd y).2]
      have hmid : 2 * psize p * psize v ≤ 4 * psize p * (psize p + psize q) := by
        calc
          _ ≤ 2 * (psize p + psize q) * (2 * psize p) := by
            gcongr
            linarith [psize_nonneg q]
          _ = _ := by ring
      exact (det_abs_le p v).trans (hmid.trans (by dsimp [B]; linarith))
    have memI (z : ℤ) (hz : |(z : ℝ)| ≤ B) : z ∈ I := by
      have hz' : |z| ≤ ⌊B⌋ := Int.le_floor.mpr (by exact_mod_cast hz)
      exact Finset.mem_Icc.mpr (abs_le.mp hz')
    exact hmin _ (Finset.mem_filter.mpr
      ⟨Finset.mem_product.mpr ⟨memI _ hy1, memI _ hy2⟩, hy⟩)
  · exact hxle.trans (le_of_not_ge hl)

lemma lattice_nonzero (p q : Point ℝ) (hd : det p q = 1) {x : Point ℤ}
    (hx : x ≠ (0,0)) : latticePoint p q x ≠ (0,0) := by
  intro h
  apply hx
  apply latticePoint_injective p q hd
  simpa [latticePoint_zero] using h

lemma shortest_primitive (p q : Point ℝ) (hd : det p q = 1) (x : Point ℤ)
    (hx : x ≠ (0,0)) (hm : ∀ y : Point ℤ, y ≠ (0,0) →
      qsize (latticePoint p q x) ≤ qsize (latticePoint p q y)) :
    ∃ y : Point ℤ, det x y = 1 := by
  obtain ⟨i, hi⟩ := Int.gcd_dvd_left x.1 x.2
  obtain ⟨j, hj⟩ := Int.gcd_dvd_right x.1 x.2
  let g : ℕ := x.1.gcd x.2
  change x.1 = (g : ℤ)*i at hi
  change x.2 = (g : ℤ)*j at hj
  have hg0 : g ≠ 0 := by
    intro hg
    apply hx
    exact Prod.ext (by simpa [hg] using hi) (by simpa [hg] using hj)
  have hg : g = 1 := by
    by_contra h
    have hg2 : (2 : ℝ) ≤ (g : ℝ) := by exact_mod_cast (show 2 ≤ g by omega)
    have hn : (i,j) ≠ ((0,0) : Point ℤ) := by
      intro hz
      apply hx
      have h1 := congrArg Prod.fst hz
      have h2 := congrArg Prod.snd hz
      change i = 0 at h1
      change j = 0 at h2
      exact Prod.ext (by simpa [h1] using hi) (by simpa [h2] using hj)
    have hpos := qsize_pos (lattice_nonzero p q hd hn)
    have hmul : qsize (latticePoint p q x) = (g : ℝ)^2 * qsize (latticePoint p q (i,j)) := by
      have h1 : (x.1 : ℝ) = (g : ℝ) * (i : ℝ) := by exact_mod_cast hi
      have h2 : (x.2 : ℝ) = (g : ℝ) * (j : ℝ) := by exact_mod_cast hj
      simp only [qsize, latticePoint, lin, pointCast, h1, h2]
      ring
    have ht : (1 : ℝ) < (g : ℝ)^2 := by nlinarith only [hg2, sq_nonneg ((g : ℝ)-2)]
    have hh := mul_lt_mul_of_pos_right ht hpos
    rw [one_mul, ← hmul] at hh
    exact (not_lt_of_ge (hm (i,j) hn)) hh
  refine ⟨(-Int.gcdB x.1 x.2, Int.gcdA x.1 x.2), ?_⟩
  have hBez := Int.gcd_eq_gcd_ab x.1 x.2
  change (g : ℤ) = _ at hBez
  rw [hg, Nat.cast_one] at hBez
  dsimp [det]
  linear_combination -hBez

lemma reduce_basis (p q : Point ℝ) (hd : det p q = 1) :
    ∃ x y : Point ℤ, ∃ ell : ℝ, 0 < ell ∧ ell ≤ 2 ∧ det x y = 1 ∧
      psize (latticePoint p q x) ≤ ell ∧ psize (latticePoint p q y) ≤ 3 / ell ∧
      ∀ i j : Point ℤ, det i j = 1 →
        1 ≤ 2 * ell * max (psize (latticePoint p q i)) (psize (latticePoint p q j)) := by
  obtain ⟨x,hx,hm⟩ := shortest_point p q hd
  obtain ⟨y₀,hy₀⟩ := shortest_primitive p q hd x hx hm
  let v := latticePoint p q x
  let Q := qsize v
  have hQ : 0 < Q := qsize_pos (lattice_nonzero p q hd hx)
  let ell := Real.sqrt Q
  have hell : 0 < ell := Real.sqrt_pos_of_pos hQ
  have hell2 : ell^2 = Q := Real.sq_sqrt hQ.le
  let z := latticePoint p q y₀
  let b := dot v z / Q
  let n : ℤ := -⌊b+1/2⌋
  let y : Point ℤ := (y₀.1+n*x.1, y₀.2+n*x.2)
  have hy : det x y = 1 := by
    dsimp only [y, det] at *
    linear_combination hy₀
  have hny : y ≠ (0,0) := by
    intro hn
    simp [hn, det] at hy
  let w := latticePoint p q y
  have hdw : det v w = 1 := by rw [lattice_det p q hd, hy]; norm_num
  have hdw' : dot v w = dot v z + (n : ℝ)*Q := by
    simp only [dot, latticePoint, lin, pointCast, v, w, z, Q, qsize, y]
    push_cast
    ring
  have hb : |dot v w| ≤ Q / 2 := by
    have h1 := Int.floor_le (b+1/2)
    have h2 := Int.lt_floor_add_one (b+1/2)
    have hdiv : dot v z = b*Q := (div_mul_cancel₀ _ hQ.ne').symm
    have hbl : -(1/2 : ℝ) ≤ b + (n : ℝ) := by simp only [n, Int.cast_neg]; linarith
    have hbu : b + (n : ℝ) ≤ 1/2 := by simp only [n, Int.cast_neg]; linarith
    rw [hdw', hdiv, ← add_mul, abs_mul, abs_of_pos hQ]
    have hh := abs_le.mpr ⟨hbl,hbu⟩
    nlinarith only [mul_le_mul_of_nonneg_right hh hQ.le]
  have hql : qsize w * Q = (dot v w)^2 + 1 := by
    have heq : qsize w * Q = (dot v w)^2 + (det v w)^2 := by
      dsimp only [Q, qsize, dot, det]
      ring
    rw [heq, hdw]
    norm_num
  have hb2 : (dot v w)^2 ≤ (Q/2)^2 := by
    simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) hb 2
  have hQle : Q ≤ qsize w := hm y hny
  have hQ2 : Q^2 ≤ (Q/2)^2 + 1 := by
    have hmul := mul_le_mul_of_nonneg_right hQle hQ.le
    nlinarith only [hql, hb2, hmul]
  have hQ' : Q ≤ 4 := by
    by_contra! h
    nlinarith only [h, hQ2, sq_nonneg (Q-4)]
  have hell' : ell ≤ 2 := by
    by_contra! h
    nlinarith only [h, hQ', hell2, sq_nonneg (ell-2)]
  have hvp : psize v ≤ ell := by
    have hh := psize_sq_le_qsize v
    by_contra! h
    have := pow_lt_pow_left₀ h hell.le (n := 2) (by decide)
    linarith only [hh, hell2, this]
  have hwp : psize w ≤ 3 / ell := by
    have hmax : qsize w * Q ≤ 5 := by
      have hQsq := pow_le_pow_left₀ hQ.le hQ' 2
      nlinarith only [hql, hb2, hQsq]
    have hh := mul_le_mul_of_nonneg_right (psize_sq_le_qsize w) hQ.le
    apply (le_div_iff₀ hell).mpr
    by_contra! hn
    have hs := pow_lt_pow_left₀ hn (show (0 : ℝ) ≤ 3 by norm_num) (n := 2) (by decide)
    rw [mul_pow, hell2] at hs
    linarith only [hs, hh, hmax]
  refine ⟨x,y,ell,hell,hell',hy,hvp,hwp,?_⟩
  intro i j hij
  have hnd : det x i ≠ 0 ∨ det x j ≠ 0 := by
    by_contra! h
    have hiden (k : Point ℤ) (hk : det x k = 0) :
        k.1*x.2 = k.2*x.1 := by dsimp [det] at hk; linarith only [hk]
    have hid1 := hiden i h.1
    have hid2 := hiden j h.2
    apply hx
    have he (u : ℤ) (h1 : u * i.1 = x.1 * i.2) (h2 : u * j.1 = x.1 * j.2) :
        u = 0 := by
      dsimp [det] at hij
      linear_combination -u*hij + j.2*h1 - i.2*h2
    have h2 : x.2 = 0 := he x.2 (by linarith only [hid1]) (by linarith only [hid2])
    have h1 : x.1 = 0 := by
      dsimp [det] at hij h
      linear_combination -x.1*hij - j.1*h.1 + i.1*h.2
    exact Prod.ext h1 h2
  have ht (i : Point ℤ) (hi : det x i ≠ 0) :
      1 ≤ 2 * ell * psize (latticePoint p q i) := by
    have hi' : (1 : ℝ) ≤ |(↑(det x i : ℤ) : ℝ)| := by
      rw [← Int.cast_abs, ← Int.cast_one]
      exact_mod_cast (show (1 : ℤ) ≤ |det x i| by have := abs_pos.mpr hi; omega)
    rw [← lattice_det p q hd] at hi'
    have ht := hi'.trans (det_abs_le v (latticePoint p q i))
    exact ht.trans (mul_le_mul_of_nonneg_right (by gcongr) (psize_nonneg _))
  rcases hnd with hi | hj
  · exact (ht i hi).trans (by gcongr; exact le_max_left _ _)
  · exact (ht j hj).trans (by gcongr; exact le_max_right _ _)

/-! ### Slope charts for the real cubic models -/

def chart (axis : Bool) {R : Type} (v : Point R) : Point R :=
  if axis then (v.2,v.1) else v

noncomputable def dominant (v : Point ℝ) : Bool := decide (|v.1| < |v.2|)

lemma dominant_abs (v : Point ℝ) : |(chart (dominant v) v).1| = psize v := by
  simp only [chart, dominant, decide_eq_true_eq, psize]
  split_ifs with h
  · exact (max_eq_right h.le).symm
  · exact (max_eq_left (le_of_not_gt h)).symm

lemma chart_first_le (axis : Bool) (v : Point ℝ) : |(chart axis v).1| ≤ psize v := by
  cases axis <;> simp [chart, psize]

lemma chart_second_le (axis : Bool) (v : Point ℝ) : |(chart axis v).2| ≤ psize v := by
  cases axis <;> simp [chart, psize]

lemma chart_det_abs (axis : Bool) (v w : Point ℝ) :
    |det (chart axis v) (chart axis w)| = |det v w| := by
  cases axis
  · rfl
  · have he : det (chart true v) (chart true w) = - det v w := by simp [chart, det]
    rw [he, abs_neg]

def slopePoly (s : ℝ) (axis : Bool) (t : ℝ) : ℝ :=
  if axis then t*(s*t^2+1) else s+t^2

def slopeDeriv (s : ℝ) (axis : Bool) (t : ℝ) : ℝ :=
  if axis then 1+3*s*t^2 else 2*t

lemma chart_eval (s : ℝ) (axis : Bool) (v : Point ℝ)
    (hx : (chart axis v).1 ≠ 0) :
    evalForm (model s) v =
      (chart axis v).1^3 * slopePoly s axis ((chart axis v).2 / (chart axis v).1) := by
  cases axis <;> (simp [eval_model, chart, slopePoly] at hx ⊢; field_simp)

lemma chart_mixed (s : ℝ) (axis : Bool) (v w : Point ℝ) (hx : (chart axis v).1 ≠ 0) :
    mixed (model s) v w =
      3*evalForm (model s) v*((chart axis w).1/(chart axis v).1) +
        (chart axis v).1 * slopeDeriv s axis ((chart axis v).2 / (chart axis v).1) *
          det (chart axis v) (chart axis w) := by
  cases axis <;>
    (simp [eval_model, mixed_model, chart, slopeDeriv, det] at hx ⊢; field_simp; ring)

lemma near_signed_one (t : ℝ) (ht : |t| ≤ 1) :
    ∃ z : ℤ, z ∈ Finset.Icc (-1) 1 ∧ |t-(z : ℝ)| = 1-|t| := by
  rcases le_total 0 t with h | h
  · refine ⟨1, by decide, ?_⟩
    rw [Int.cast_one, abs_of_nonneg h] at *
    rw [abs_of_nonpos (by linarith)]
    ring
  · refine ⟨-1, by decide, ?_⟩
    rw [abs_of_nonpos h] at *
    rw [Int.cast_neg, Int.cast_one, abs_of_nonneg (by linarith)]
    ring

lemma slope_near_root (s : ℝ) (hs : s = 1 ∨ s = -1) (axis : Bool) (t : ℝ)
    (ht : |t| ≤ 1) :
    ∃ z : ℤ, z ∈ Finset.Icc (-1) 1 ∧ |t-(z : ℝ)| ≤ 2 * |slopePoly s axis t| := by
  have ht0 := abs_nonneg t
  have hsq : t^2 ≤ 1 := by
    simpa only [sq_abs, one_pow] using pow_le_pow_left₀ ht0 ht 2
  have hgap : 1-|t| ≤ 1-t^2 := by
    nlinarith only [mul_le_mul_of_nonneg_left ht ht0, sq_abs t]
  cases axis
  · rcases hs with rfl | rfl
    · refine ⟨0, by decide, ?_⟩
      simp only [Int.cast_zero, sub_zero, slopePoly, Bool.false_eq_true, if_false]
      rw [abs_of_nonneg (by positivity : (0 : ℝ) ≤ 1+t^2)]
      linarith only [ht, sq_nonneg t]
    · obtain ⟨z,hz,h⟩ := near_signed_one t ht
      refine ⟨z,hz,?_⟩
      rw [h]
      simp only [slopePoly, Bool.false_eq_true, if_false]
      rw [abs_of_nonpos (show -1 + t^2 ≤ 0 by linarith)]
      linarith only [hgap, hsq]
  · rcases hs with rfl | rfl
    · refine ⟨0, by decide, ?_⟩
      simp only [Int.cast_zero, sub_zero, slopePoly, if_true, one_mul, abs_mul]
      rw [abs_of_nonneg (by positivity : (0 : ℝ) ≤ t^2+1)]
      nlinarith only [mul_nonneg ht0 (sq_nonneg t), ht0]
    · have hh : |slopePoly (-1) true t| = |t| *(1-t^2) := by
        simp only [slopePoly, if_true, neg_mul, one_mul, abs_mul]
        rw [abs_of_nonneg (by linarith : 0 ≤ -(t^2)+1)]
        ring
      by_cases h : |t| ≤ 1/2
      · refine ⟨0, by decide, ?_⟩
        rw [Int.cast_zero, sub_zero, hh]
        have hsq' : t^2 ≤ (1/2 : ℝ)^2 := by
          simpa only [sq_abs] using pow_le_pow_left₀ ht0 h 2
        nlinarith only [mul_nonneg ht0 (show 0 ≤ 1/2-t^2 by linarith)]
      · obtain ⟨z,hz,he⟩ := near_signed_one t ht
        refine ⟨z,hz,?_⟩
        rw [he, hh]
        have hmul := mul_nonneg (show 0 ≤ 2*|t|-1 by linarith [le_of_not_ge h])
          (show 0 ≤ 1-t^2 by linarith)
        nlinarith only [hmul, hgap]

lemma slope_or_deriv (s : ℝ) (hs : s = 1 ∨ s = -1) (axis : Bool) (t : ℝ)
    (ht : |t| ≤ 1) :
    1/8 ≤ |slopePoly s axis t| ∨ 1/8 ≤ |slopeDeriv s axis t| := by
  have ht0 := abs_nonneg t
  have hsq : t^2 ≤ 1 := by
    simpa only [sq_abs, one_pow] using pow_le_pow_left₀ ht0 ht 2
  have hhalf (h : |t| ≤ 1/2) : t^2 ≤ (1/2 : ℝ)^2 := by
    simpa only [sq_abs] using pow_le_pow_left₀ ht0 h 2
  cases axis
  · rcases hs with rfl | rfl
    · left
      simp only [slopePoly, Bool.false_eq_true, if_false]
      rw [abs_of_nonneg (by positivity : (0 : ℝ) ≤ 1+t^2)]
      linarith only [sq_nonneg t]
    · by_cases h : |t| ≤ 1/2
      · left
        simp only [slopePoly, Bool.false_eq_true, if_false]
        rw [abs_of_nonpos (show -1 + t^2 ≤ 0 by linarith)]
        linarith only [hhalf h]
      · right
        simp only [slopeDeriv, Bool.false_eq_true, if_false, abs_mul, Nat.abs_ofNat]
        linarith [le_of_not_ge h]
  · rcases hs with rfl | rfl
    · right
      simp only [slopeDeriv, if_true, mul_one]
      rw [abs_of_nonneg (by positivity : (0 : ℝ) ≤ 1+3*t^2)]
      linarith only [sq_nonneg t]
    · have hderiv : slopeDeriv (-1) true t = 1-3*t^2 := by simp [slopeDeriv]; ring
      by_cases h : |t| ≤ 1/2
      · right
        rw [hderiv]
        linarith only [hhalf h, le_abs_self (1-3*t^2)]
      · by_cases h' : 3/4 ≤ |t|
        · right
          have hh : (3/4 : ℝ)^2 ≤ t^2 := by
            simpa only [sq_abs] using pow_le_pow_left₀ (by norm_num) h' 2
          rw [hderiv]
          linarith only [hh, neg_le_abs (1-3*t^2)]
        · left
          have hh : t^2 ≤ (3/4 : ℝ)^2 := by
            simpa only [sq_abs] using pow_le_pow_left₀ ht0 (le_of_not_ge h') 2
          have he : slopePoly (-1) true t = t*(1-t^2) := by
            simp only [slopePoly, if_true, neg_mul, one_mul]
            ring
          rw [he, abs_mul, abs_of_nonneg (show 0 ≤ 1-t^2 by linarith)]
          have hmul := mul_le_mul (show (1/2 : ℝ) ≤ |t| by linarith [le_of_not_ge h])
            (show (7/16 : ℝ) ≤ 1-t^2 by linarith) (by norm_num) ht0
          linarith only [hmul]

lemma frame_radius (s : ℝ) (hs : s = 1 ∨ s = -1) (v w : Point ℝ)
    (hdet : |det v w| = 1) (hvw : psize w ≤ psize v) (R : ℝ) (hR : 1 ≤ R)
    (hF : |evalForm (model s) v| ≤ R) (hB : |mixed (model s) v w| ≤ R) :
    psize v ≤ 32 * R := by
  let axis := dominant v
  let x := (chart axis v).1
  let y := (chart axis v).2
  let u := (chart axis w).1
  let r := psize v
  have hxabs : |x| = r := dominant_abs v
  have hx : x ≠ 0 := by
    intro h
    have hv := psize_eq_zero (show r = 0 by rw [← hxabs,h,abs_zero])
    simp [hv,det] at hdet
  have hr : 0 < r := hxabs ▸ abs_pos.mpr hx
  let t := y/x
  have ht : |t| ≤ 1 := by
    dsimp [t]
    rw [abs_div, hxabs]
    exact (div_le_iff₀ hr).mpr (by simpa using chart_second_le axis v)
  have hu : |u/x| ≤ 1 := by
    rw [abs_div, hxabs]
    exact (div_le_iff₀ hr).mpr (by simpa using (chart_first_le axis w).trans hvw)
  have he := chart_eval s axis v hx
  change evalForm (model s) v = x^3 * slopePoly s axis t at he
  have hb := chart_mixed s axis v w hx
  change mixed (model s) v w = 3*evalForm (model s) v*(u/x) +
      x*slopeDeriv s axis t*det (chart axis v) (chart axis w) at hb
  have hFB : r^3 * |slopePoly s axis t| ≤ R := by simpa [he, abs_mul, abs_pow, hxabs] using hF
  have hDB : r * |slopeDeriv s axis t| ≤ 4*R := by
    have h1 := abs_add_le (mixed (model s) v w) (-(3*evalForm (model s) v*(u/x)))
    have h2 : |3*evalForm (model s) v*(u/x)| ≤ 3*R := by
      rw [abs_mul, abs_mul, Nat.abs_ofNat]
      calc
        _ ≤ 3 * R * 1 := by gcongr
        _ = _ := by ring
    have h3 : mixed (model s) v w + -(3*evalForm (model s) v*(u/x)) =
        x*slopeDeriv s axis t*det (chart axis v) (chart axis w) := by
      linarith only [hb]
    rw [h3, abs_mul, abs_mul, hxabs, chart_det_abs, hdet, mul_one, abs_neg] at h1
    linarith only [h1,hB,h2]
  rcases slope_or_deriv s hs axis t ht with h | h
  · by_cases hc : r ≤ 1
    · linarith
    · have hr1 := le_of_not_ge hc
      have hh : r ≤ r^3 := by nlinarith only [mul_nonneg (sub_nonneg.mpr hr1) (sq_nonneg r), sq_nonneg (r-1)]
      have hlow := mul_le_mul_of_nonneg_left h (show 0 ≤ r^3 by positivity)
      linarith only [hR,hFB,hlow,hh]
  · have hlow := mul_le_mul_of_nonneg_left h hr.le
    linarith only [hDB,hlow]

/-! ### Counting frames of comparable radii -/

lemma dyadic_floor (B : ℝ) (hB : 1 ≤ B) :
    ∃ n : ℕ, (2 : ℝ)^n ≤ B ∧ B < 2^(n+1) := by
  have hex : ∃ n : ℕ, B < (2 : ℝ)^n := by
    obtain ⟨n, hn⟩ := exists_nat_gt B
    exact ⟨n, hn.trans (by exact_mod_cast Nat.lt_two_pow_self (n := n))⟩
  let n := Nat.find hex
  have hn : B < (2 : ℝ)^n := Nat.find_spec hex
  have hnp : n ≠ 0 := by
    intro hz
    rw [hz, pow_zero] at hn
    exact (not_lt_of_ge hB) hn
  obtain ⟨j, hj⟩ := Nat.exists_eq_succ_of_ne_zero hnp
  refine ⟨j, le_of_not_gt (Nat.find_min hex (show j < Nat.find hex by change j < n; omega)), ?_⟩
  simpa [hj] using hn

noncomputable def intInterval (B : ℝ) : Finset ℤ := Finset.Icc (-⌊B⌋) ⌊B⌋

lemma mem_intInterval {B : ℝ} {z : ℤ} (hz : |(z : ℝ)| ≤ B) : z ∈ intInterval B := by
  apply Finset.mem_Icc.mpr
  exact abs_le.mp (Int.le_floor.mpr (by exact_mod_cast hz) : |z| ≤ ⌊B⌋)

lemma intInterval_card (B : ℝ) (hB : 0 ≤ B) :
    ((intInterval B).card : ℝ) ≤ 2*B + 1 := by
  have hz : (0 : ℤ) ≤ ⌊B⌋ := Int.le_floor.mpr (by simpa using hB)
  have he : (intInterval B).card = (2 * ⌊B⌋ + 1).toNat := by
    unfold intInterval
    rw [Int.card_Icc]
    congr 1
    ring
  have hcast : (((2 * ⌊B⌋ + 1).toNat : ℕ) : ℝ) = (2 : ℝ) * (⌊B⌋ : ℝ) + 1 := by
    exact_mod_cast Int.toNat_of_nonneg (show 0 ≤ 2 * ⌊B⌋ + 1 by omega)
  rw [he, hcast]
  linarith only [Int.floor_le B]

lemma abs_floor_le (x : ℝ) : |(⌊x⌋ : ℝ)| ≤ |x| + 1 := by
  apply abs_le.mpr
  constructor
  · linarith only [Int.lt_floor_add_one x, neg_le_abs x]
  · linarith only [Int.floor_le x, le_abs_self x]

lemma abs_sub_lt_one_of_floor {x y : ℝ} (h : ⌊x⌋ = ⌊y⌋) : |x-y| < 1 := by
  have h1 := Int.floor_le x
  have h2 := Int.lt_floor_add_one x
  rw [h] at h1 h2
  exact abs_lt.mpr ⟨by linarith only [h1, Int.lt_floor_add_one y],
    by linarith only [h2, Int.floor_le y]⟩

lemma int_abs_ge_one {z : ℤ} (h : z ≠ 0) : (1 : ℝ) ≤ |(z : ℝ)| := by
  rw [← Int.cast_abs, ← Int.cast_one]
  exact_mod_cast (show (1 : ℤ) ≤ |z| by have := abs_pos.mpr h; omega)

lemma det_span (v w x : Point ℤ) (h : (det v w)^2 = 1) (hx : det v x = 0) :
    ∃ n : ℤ, x = (n*v.1,n*v.2) := by
  let n := det v w * det x w
  have h₁ : det x w * v.1 + det v x * w.1 = det v w * x.1 := by
    simp only [det]
    ring
  have h₂ : det x w * v.2 + det v x * w.2 = det v w * x.2 := by
    simp only [det]
    ring
  rw [hx, zero_mul, add_zero] at h₁ h₂
  refine ⟨n,Prod.ext ?_ ?_⟩
  · change x.1 = n*v.1
    dsimp only [n]
    linear_combination -det v w*h₁ - x.1*h
  · change x.2 = n*v.2
    dsimp only [n]
    linear_combination -det v w*h₂ - x.2*h

lemma square_of_unit_det (D : ℤ) (hD : |D| = 1) : D^2 = 1 := by
  rw [← sq_abs, hD]
  norm_num

lemma det_unit_scale (v w v' w' : Point ℤ) (D : ℤ) (hD : |D| = 1)
    (h1 : det v w = D) (h2 : det v' w' = D) (h : det v v' = 0) :
    v' = v ∨ v' = (-v.1,-v.2) := by
  have hsq : det v w ^ 2 = 1 := by rw [h1]; exact square_of_unit_det D hD
  obtain ⟨n,hn⟩ := det_span v w v' hsq h
  have hmul : n * det v w' = D := by
    rw [← h2, hn]
    simp only [det]
    ring
  have hDa : D.natAbs = 1 := by
    have ht : (D.natAbs : ℤ) = 1 := by exact (Int.natCast_natAbs D).trans hD
    exact_mod_cast ht
  have hna : n.natAbs = 1 := by
    have hh := congrArg Int.natAbs hmul
    rw [Int.natAbs_mul, hDa] at hh
    exact Nat.eq_one_of_dvd_one ⟨_,hh.symm⟩
  have hn' : n = 1 ∨ n = -1 := by omega
  rcases hn' with hpos | hneg
  · left
    simpa [hpos] using hn
  · right
    simpa [hneg] using hn

lemma lattice_scaling (p q : Point ℝ) (v : Point ℤ) (n : ℤ) :
    latticePoint p q (n*v.1,n*v.2) =
      ((n : ℝ)*(latticePoint p q v).1,(n : ℝ)*(latticePoint p q v).2) := by
  apply Prod.ext <;> (simp only [latticePoint,lin,pointCast]; push_cast; ring)

lemma lattice_diff (p q : Point ℝ) (v w : Point ℤ) :
    latticePoint p q (w.1-v.1,w.2-v.2) =
      ((latticePoint p q w).1-(latticePoint p q v).1,
        (latticePoint p q w).2-(latticePoint p q v).2) := by
  apply Prod.ext <;> (simp only [latticePoint,lin,pointCast]; push_cast; ring)

abbrev Frame := Point ℤ × Point ℤ

lemma shell_frame_card (p q : Point ℝ) (hpq : det p q = 1) (s : ℝ)
    (hs : s = 1 ∨ s = -1) (D : ℤ) (hD : |D| = 1)
    (S : Finset Frame) (R r : ℝ) (hR : 1 ≤ R) (hr : 0 < r) (hrr : r ≤ 32*R)
    (hS : ∀ f ∈ S, det f.1 f.2 = D ∧
      r ≤ psize (latticePoint p q f.1) ∧ psize (latticePoint p q f.1) < 2*r ∧
      psize (latticePoint p q f.2) ≤ psize (latticePoint p q f.1) ∧
      |evalForm (model s) (latticePoint p q f.1)| ≤ R) :
    (S.card : ℝ) ≤ 5000 * (R/r) := by
  classical
  let V (f : ↥S) := latticePoint p q f.val.1
  let W (f : ↥S) := latticePoint p q f.val.2
  let axis (f : ↥S) := dominant (V f)
  let x (f : ↥S) := (chart (axis f) (V f)).1
  let t (f : ↥S) := (chart (axis f) (V f)).2 / x f
  let z (f : ↥S) := (chart (axis f) (W f)).1 / x f
  let sg (f : ↥S) : Bool := decide (0 ≤ x f)
  have hxabs (f : ↥S) : |x f| = psize (V f) := dominant_abs _
  have hx0 (f : ↥S) : x f ≠ 0 := abs_pos.mp (by rw [hxabs]; exact hr.trans_le (hS _ f.property).2.1)
  have hxpos (f : ↥S) : 0 < |x f| := abs_pos.mpr (hx0 f)
  have ht (f : ↥S) : |t f| ≤ 1 := by
    dsimp only [t]
    rw [abs_div]
    apply (div_le_iff₀ (hxpos f)).mpr
    rw [one_mul, hxabs]
    exact chart_second_le _ _
  have hz (f : ↥S) : |z f| ≤ 1 := by
    dsimp only [z]
    rw [abs_div]
    apply (div_le_iff₀ (hxpos f)).mpr
    rw [one_mul, hxabs]
    exact (chart_first_le _ _).trans (hS _ f.property).2.2.2.1
  have hnear (f : ↥S) : ∃ n : ℤ, n ∈ Finset.Icc (-1) 1 ∧
      |t f - (n : ℝ)| ≤ 2*(R/r^3) := by
    obtain ⟨n,hn,hnt⟩ := slope_near_root s hs (axis f) (t f) (ht f)
    refine ⟨n,hn,hnt.trans ?_⟩
    have he := chart_eval s (axis f) (V f) (hx0 f)
    change evalForm (model s) (V f) = (x f)^3*slopePoly s (axis f) (t f) at he
    have hF := (hS _ f.property).2.2.2.2
    change |evalForm (model s) (V f)| ≤ R at hF
    rw [he, abs_mul, abs_pow, hxabs] at hF
    have hpow := pow_le_pow_left₀ hr.le (hS _ f.property).2.1 3
    have hmul := mul_le_mul_of_nonneg_right hpow (abs_nonneg (slopePoly s (axis f) (t f)))
    have hquot : |slopePoly s (axis f) (t f)| ≤ R/r^3 :=
      (le_div_iff₀ (by positivity)).mpr (by linarith only [hF,hmul])
    linarith only [hquot]
  choose root hrootMem hroot using hnear
  let a (f : ↥S) : ℝ := 4*r^2*(t f-(root f : ℝ))
  let code (f : ↥S) : Bool × Bool × ℤ × ℤ × ℤ :=
    (axis f, sg f, root f, ⌊a f⌋, ⌊z f⌋)
  let T := (Finset.univ : Finset Bool) ×ˢ (Finset.univ : Finset Bool) ×ˢ
    Finset.Icc (-1 : ℤ) 1 ×ˢ intInterval (8*(R/r)+1) ×ˢ Finset.Icc (-1 : ℤ) 1
  have h1 (f : ↥S) : ⌊a f⌋ ∈ intInterval (8*(R/r)+1) := by
    apply mem_intInterval
    apply (abs_floor_le _).trans
    refine add_le_add ?_ (le_refl _)
    dsimp only [a]
    rw [abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ 4*r^2)]
    calc
      _ ≤ 4*r^2*(2*(R/r^3)) := mul_le_mul_of_nonneg_left (hroot f) (by positivity)
      _ = _ := by field_simp; ring
  have h2 (f : ↥S) : ⌊z f⌋ ∈ Finset.Icc (-1 : ℤ) 1 := by
    apply Finset.mem_Icc.mpr
    have hb := abs_le.mp (hz f)
    constructor
    · apply Int.le_floor.mpr
      simpa using hb.1
    · have hmid : (⌊z f⌋ : ℝ) ≤ 1 := (Int.floor_le _).trans hb.2
      exact_mod_cast hmid
  have hmaps : Set.MapsTo code ↑S.attach ↑T := by
    intro f _
    change code f ∈ T
    simp only [T, code, Finset.mem_product, Finset.mem_univ, true_and]
    exact ⟨hrootMem f,h1 f,h2 f⟩
  have hinj : Set.InjOn code ↑S.attach := by
    intro f _ g _ hh
    simp only [code, Prod.mk.injEq] at hh
    obtain ⟨hax,hsg,hrootEq,haf,hzf⟩ := hh
    have hfa := abs_sub_lt_one_of_floor haf
    have hzt := abs_sub_lt_one_of_floor hzf
    have hfa' : |4*r^2*(t f-t g)| < 1 := by
      have he : a f-a g = 4*r^2*(t f-t g) := by dsimp only [a]; rw [hrootEq]; ring
      rwa [he] at hfa
    have hfdet := (hS _ f.property).1
    have hgdet := (hS _ g.property).1
    have hdet : det f.val.1 g.val.1 = 0 := by
      by_contra hne
      have hlow := int_abs_ge_one hne
      rw [← lattice_det p q hpq, ← chart_det_abs (axis f)] at hlow
      change 1 ≤ |det (chart (axis f) (V f)) (chart (axis f) (V g))| at hlow
      have he : det (chart (axis f) (V f)) (chart (axis f) (V g)) =
          x f*x g*(t g-t f) := by
        have hc : (chart (axis f) (V g)).1 = x g := by rw [hax]
        have htf : (chart (axis f) (V f)).2 = t f*x f :=
          (div_mul_cancel₀ _ (hx0 f)).symm
        have htg : (chart (axis f) (V g)).2 = t g*x g := by
          rw [hax]
          exact (div_mul_cancel₀ _ (hx0 g)).symm
        rw [det, hc, htf, htg]
        change x f * (t g * x g) - t f * x f * x g = _
        ring
      rw [he, abs_mul, abs_mul] at hlow
      have hx1 : |x f| ≤ 2*r := by rw [hxabs]; exact (hS _ f.property).2.2.1.le
      have hx2 : |x g| ≤ 2*r := by rw [hxabs]; exact (hS _ g.property).2.2.1.le
      have hmul : |x f| * |x g| * |t g-t f| ≤ (2*r)*(2*r)*|t g-t f| := by gcongr
      rw [abs_mul, abs_of_nonneg (show 0 ≤ 4*r^2 by positivity)] at hfa'
      rw [abs_sub_comm (t f) (t g)] at hfa'
      linarith only [hlow, hfa', hmul, show (2*r)*(2*r)*|t g-t f| = 4*r^2*|t g-t f| by ring]
    have hf1 : g.val.1 = f.val.1 := by
      rcases det_unit_scale f.val.1 f.val.2 g.val.1 g.val.2 D hD hfdet hgdet hdet with h | h
      · exact h
      · exfalso
        have hng : g.val.1 = ((-1 : ℤ)*f.val.1.1,(-1 : ℤ)*f.val.1.2) := by simpa using h
        have hsc : V g = (-(V f).1,-(V f).2) := by
          change latticePoint p q g.val.1 = _
          rw [hng, lattice_scaling]
          simp [V]
        have hneg : x g = -x f := by
          dsimp only [x]
          rw [← hax,hsc]
          cases axis f <;> rfl
        have hsg' : (0 ≤ x f) = (0 ≤ x g) := by
          simpa only [sg, Bool.decide_iff] using congrArg (fun b : Bool => b = true) hsg
        rw [hneg] at hsg'
        rcases lt_or_gt_of_ne (hx0 f) with hlt | hgt
        · have := Eq.mpr hsg' (show 0 ≤ -x f by linarith)
          linarith
        · have := Eq.mp hsg' hgt.le
          linarith
    have hfd : det f.val.1 (g.val.2.1 - f.val.2.1,g.val.2.2-f.val.2.2) = 0 := by
      rw [hf1] at hgdet
      simp only [det] at hfdet hgdet ⊢
      linear_combination hgdet - hfdet
    obtain ⟨n,hn⟩ := det_span f.val.1 f.val.2
      (g.val.2.1 - f.val.2.1,g.val.2.2-f.val.2.2)
      (by rw [hfdet]; exact square_of_unit_det D hD) hfd
    have hnd : ((W g).1-(W f).1,(W g).2-(W f).2) =
        ((n : ℝ)*(V f).1,(n : ℝ)*(V f).2) := by
      rw [← lattice_diff p q f.val.2 g.val.2, hn, lattice_scaling]
    have hVs : V g = V f := congrArg (latticePoint p q) hf1
    have hxs : x g = x f := by
      dsimp only [x]
      rw [← hax,hVs]
    have hzt' : z g-z f = (n : ℝ) := by
      dsimp only [z]
      rw [← hax,hxs,← sub_div]
      apply (div_eq_iff (hx0 f)).mpr
      cases he : axis f
      · simpa only [x, he, chart, Bool.false_eq_true, if_false] using congrArg Prod.fst hnd
      · simpa only [x, he, chart, if_true] using congrArg Prod.snd hnd
    rw [abs_sub_comm, hzt'] at hzt
    have hn0 : n = 0 := by
      by_contra hn0
      exact (not_lt_of_ge (int_abs_ge_one hn0)) hzt
    rw [hn0] at hn
    apply Subtype.ext
    apply Prod.ext hf1.symm
    apply Prod.ext
    · have hcoord := congrArg Prod.fst hn
      dsimp at hcoord
      omega
    · have hcoord := congrArg Prod.snd hn
      dsimp at hcoord
      omega
  have hcard := Finset.card_le_card_of_injOn code hmaps hinj
  rw [Finset.card_attach] at hcard
  have hcard' : (S.card : ℝ) ≤ T.card := by exact_mod_cast hcard
  have hT : (T.card : ℝ) = 36 * ((intInterval (8*(R/r)+1)).card : ℝ) := by
    simp only [T, Finset.card_product, Finset.card_univ, Fintype.card_bool, Int.card_Icc]
    norm_num
    push_cast
    ring
  rw [hT] at hcard'
  have hden : (1 : ℝ) ≤ 32*(R/r) := by
    rw [← mul_div_assoc, le_div_iff₀ hr, one_mul]
    exact hrr
  have hi := intInterval_card (8*(R/r)+1) (by positivity)
  linarith only [hcard', hi, hden]

/-! ### Summing the frame counts -/

lemma card_le_sum_caps {α β : Type} [DecidableEq β] (S : Finset α) (T : Finset β)
    (g : α → β) (cap : β → ℝ) (hm : ∀ x ∈ S, g x ∈ T)
    (hc : ∀ y ∈ T, ((S.filter (fun x => g x = y)).card : ℝ) ≤ cap y) :
    (S.card : ℝ) ≤ ∑ y ∈ T, cap y := by
  have he := Finset.sum_fiberwise_of_maps_to hm (fun _ => (1 : ℝ))
  simp only [Finset.sum_const, nsmul_eq_mul, mul_one] at he
  rw [← he]
  exact Finset.sum_le_sum hc

lemma inv_powers_sum (N : ℕ) :
    (∑ n ∈ Finset.range N, ((2 : ℝ)^n)⁻¹) = 2 - 2*((2 : ℝ)^N)⁻¹ := by
  induction N with
  | zero => norm_num
  | succ N ih =>
    rw [Finset.sum_range_succ, ih]
    have he : ((2 : ℝ)^(N+1))⁻¹ = ((2 : ℝ)^N)⁻¹ / 2 := by
      rw [pow_succ]
      field_simp
    rw [he]
    ring

lemma inv_powers_sum_le (N : ℕ) :
    (∑ n ∈ Finset.range N, ((2 : ℝ)^n)⁻¹) ≤ 2 := by
  rw [inv_powers_sum]
  have : 0 ≤ 2*((2 : ℝ)^N)⁻¹ := by positivity
  linarith

def coeffBound (f : Form ℝ) (B : ℝ) : Prop :=
  |f.1| ≤ B ∧ |f.2.1| ≤ B ∧ |f.2.2.1| ≤ B ∧ |f.2.2.2| ≤ B

lemma ordered_frame_card (p q : Point ℝ) (hpq : det p q = 1) (s : ℝ)
    (hs : s = 1 ∨ s = -1) (D : ℤ) (hD : |D| = 1)
    (S : Finset Frame) (R r₀ : ℝ) (hR : 1 ≤ R) (hr₀ : 0 < r₀)
    (hS : ∀ f ∈ S, det f.1 f.2 = D ∧
      r₀ ≤ psize (latticePoint p q f.1) ∧
      psize (latticePoint p q f.2) ≤ psize (latticePoint p q f.1) ∧
      |evalForm (model s) (latticePoint p q f.1)| ≤ R ∧
      |mixed (model s) (latticePoint p q f.1) (latticePoint p q f.2)| ≤ R) :
    (S.card : ℝ) ≤ 10000 * (R/r₀) := by
  classical
  let rad (f : Frame) := psize (latticePoint p q f.1)
  have hup (f : Frame) (hf : f ∈ S) : rad f ≤ 32*R := by
    obtain ⟨hdet,_,hvw,hf,hb⟩ := hS f hf
    have h1 : |det (latticePoint p q f.1) (latticePoint p q f.2)| = 1 := by
      rw [lattice_det _ _ hpq, hdet]
      exact_mod_cast hD
    exact frame_radius s hs _ _ h1 hvw R hR hf hb
  have hp (f : ↥S) : ∃ j : ℕ, r₀ * (2 : ℝ)^j ≤ rad f.val ∧
      rad f.val < 2*(r₀ * (2 : ℝ)^j) := by
    have hf := (hS f.val f.property).2.1
    obtain ⟨j,hj,hj'⟩ := dyadic_floor (rad f.val/r₀)
      ((le_div_iff₀ hr₀).mpr (by simpa using hf))
    rw [pow_succ] at hj'
    refine ⟨j,?_,?_⟩
    · simpa only [mul_comm] using (le_div_iff₀ hr₀).mp hj
    · have h := (div_lt_iff₀ hr₀).mp hj'
      linarith only [h, show (2 : ℝ)^j*2*r₀ = 2*(r₀*2^j) by ring]
  choose index hlo hhi using hp
  obtain ⟨N,_,hN⟩ := dyadic_floor (max 1 (32*R/r₀)) (le_max_left _ _)
  let T := Finset.range (N+1)
  have hm (f : ↥S) (_ : f ∈ S.attach) : index f ∈ T := by
    apply Finset.mem_range.mpr
    have hi : (2 : ℝ)^(index f) ≤ 32*R/r₀ :=
      (le_div_iff₀ hr₀).mpr (by rw [mul_comm]; exact (hlo f).trans (hup f.val f.property))
    have hj := hi.trans_lt ((le_max_right _ _).trans_lt hN)
    by_contra! hn
    exact (not_lt_of_ge (pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) hn)) hj
  let cap (j : ℕ) : ℝ := 5000*(R/(r₀*(2 : ℝ)^j))
  have hc (j : ℕ) (_ : j ∈ T) :
      ((S.attach.filter (fun f => index f = j)).card : ℝ) ≤ cap j := by
    let U := S.attach.filter (fun f => index f = j)
    let r := r₀*(2 : ℝ)^j
    have hr : 0 < r := by positivity
    by_cases hu : U.Nonempty
    · obtain ⟨f,hf⟩ := hu
      have he := (Finset.mem_filter.mp hf).2
      have hrr : r ≤ 32*R := by
        have h := (hlo f).trans (hup f.val f.property)
        simpa only [r, he] using h
      let emb : (↥S) ↪ Frame := ⟨Subtype.val,fun _ _ e => Subtype.ext e⟩
      let W := U.map emb
      have h := shell_frame_card p q hpq s hs D hD W R r hR hr hrr (by
        intro a ha
        obtain ⟨b,hb,rfl⟩ := Finset.mem_map.mp ha
        have hej := (Finset.mem_filter.mp hb).2
        have ⟨hdet,_,hvw,hF,_⟩ := hS b.val b.property
        refine ⟨hdet,?_,?_,hvw,hF⟩
        · change r ≤ rad b.val
          simpa only [r, hej] using hlo b
        · change rad b.val < 2*r
          simpa only [r, hej] using hhi b)
      simpa only [W, Finset.card_map] using h
    · have he : U = ∅ := Finset.not_nonempty_iff_eq_empty.mp hu
      change (U.card : ℝ) ≤ cap j
      rw [he, Finset.card_empty, Nat.cast_zero]
      dsimp [cap]
      positivity
  have h := card_le_sum_caps S.attach T index cap hm hc
  rw [Finset.card_attach] at h
  calc
    _ ≤ ∑ j ∈ T, cap j := h
    _ = 5000*(R/r₀) * ∑ j ∈ T, ((2 : ℝ)^j)⁻¹ := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro j _
      dsimp only [cap]
      field_simp
    _ ≤ 10000*(R/r₀) := by
      have hsum := inv_powers_sum_le (N+1)
      have hmul := mul_le_mul_of_nonneg_left hsum (show 0 ≤ 5000*(R/r₀) by positivity)
      linarith only [hmul]

lemma det_comm {R : Type} [CommRing R] (v w : Point R) : det w v = -det v w := by
  simp only [det]
  ring

lemma frame_card (p q : Point ℝ) (hpq : det p q = 1) (s : ℝ)
    (hs : s = 1 ∨ s = -1) (S : Finset Frame) (R t : ℝ) (hR : 1 ≤ R) (ht : 0 < t)
    (hS : ∀ f ∈ S, det f.1 f.2 = 1 ∧
      t/4 ≤ max (psize (latticePoint p q f.1)) (psize (latticePoint p q f.2)) ∧
      coeffBound (substForm (model s) (latticePoint p q f.1) (latticePoint p q f.2)) R) :
    (S.card : ℝ) ≤ 80000 * (R/t) := by
  classical
  let ord (f : Frame) := psize (latticePoint p q f.2) ≤ psize (latticePoint p q f.1)
  let U := S.filter ord
  let V := S.filter (fun f => ¬ ord f)
  have hU := ordered_frame_card p q hpq s hs 1 (by norm_num) U R (t/4) hR (by positivity) (by
    intro f hf
    obtain ⟨hf,hord⟩ := Finset.mem_filter.mp hf
    obtain ⟨hd,hl,hb⟩ := hS f hf
    rw [max_eq_left hord] at hl
    exact ⟨hd,hl,hord,hb.1,hb.2.1⟩)
  let swap : Frame ↪ Frame := (Equiv.prodComm _ _).toEmbedding
  have hV := ordered_frame_card p q hpq s hs (-1) (by norm_num) (V.map swap) R (t/4) hR
    (by positivity) (by
      intro f hf
      obtain ⟨g,hg,rfl⟩ := Finset.mem_map.mp hf
      obtain ⟨hg,hord⟩ := Finset.mem_filter.mp hg
      have hord' : psize (latticePoint p q g.1) ≤ psize (latticePoint p q g.2) :=
        le_of_lt (lt_of_not_ge hord)
      obtain ⟨hd,hl,hb⟩ := hS g hg
      rw [max_eq_right hord'] at hl
      refine ⟨?_,hl,hord',hb.2.2.2,hb.2.2.1⟩
      change det g.2 g.1 = -1
      rw [det_comm,hd])
  rw [Finset.card_map] at hV
  have hcard : U.card + V.card = S.card := Finset.card_filter_add_card_filter_not (s := S) ord
  have hcard' : (U.card : ℝ) + (V.card : ℝ) = S.card := by exact_mod_cast hcard
  have he : R/(t/4) = 4*(R/t) := by field_simp
  rw [he] at hU hV
  linarith only [hU,hV,hcard']

/-! ### Bounds for the original coefficient box -/

def discriminant (v : Form ℤ) : ℤ :=
  disc v.1 v.2.1 v.2.2.1 v.2.2.2

noncomputable def weight (v : Form ℤ) : ℝ :=
  (|(discriminant v : ℝ)|) ^ (-(1 : ℝ) / 2)

lemma disc_abs_le (H : ℕ) (v : Form ℤ) (hv : v ∈ cubics H) :
    |(discriminant v : ℝ)| ≤ 54 * (H : ℝ) ^ 4 := by
  obtain ⟨a, b, c, d⟩ := v
  simp only [cubics, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc] at hv
  obtain ⟨⟨ha, hb, hc, hd⟩, _⟩ := hv
  have absBound (x : ℤ) (hx : -(H : ℤ) ≤ x ∧ x ≤ (H : ℤ)) :
      |(x : ℝ)| ≤ (H : ℝ) := by
    rw [abs_le]
    exact ⟨by exact_mod_cast hx.1, by exact_mod_cast hx.2⟩
  have ha' := absBound a ha
  have hb' := absBound b hb
  have hc' := absBound c hc
  have hd' := absBound d hd
  have absSub (x y : ℝ) : |x - y| ≤ |x| + |y| := by
    simpa only [sub_eq_add_neg, abs_neg] using abs_add_le x (-y)
  simp only [discriminant, disc, Int.cast_add, Int.cast_sub, Int.cast_mul,
    Int.cast_pow, Int.cast_ofNat]
  calc
    _ ≤ |(b : ℝ)^2 * (c : ℝ)^2 - 4 * (a : ℝ) * (c : ℝ)^3 -
          4 * (b : ℝ)^3 * (d : ℝ) - 27 * (a : ℝ)^2 * (d : ℝ)^2| +
          |18 * (a : ℝ) * (b : ℝ) * (c : ℝ) * (d : ℝ)| := abs_add_le _ _
    _ ≤ |(b : ℝ)^2 * (c : ℝ)^2 - 4 * (a : ℝ) * (c : ℝ)^3 -
          4 * (b : ℝ)^3 * (d : ℝ)| + |27 * (a : ℝ)^2 * (d : ℝ)^2| +
          |18 * (a : ℝ) * (b : ℝ) * (c : ℝ) * (d : ℝ)| := by
      gcongr
      exact absSub _ _
    _ ≤ |(b : ℝ)^2 * (c : ℝ)^2 - 4 * (a : ℝ) * (c : ℝ)^3| +
          |4 * (b : ℝ)^3 * (d : ℝ)| + |27 * (a : ℝ)^2 * (d : ℝ)^2| +
          |18 * (a : ℝ) * (b : ℝ) * (c : ℝ) * (d : ℝ)| := by
      gcongr
      exact absSub _ _
    _ ≤ |(b : ℝ)^2 * (c : ℝ)^2| + |4 * (a : ℝ) * (c : ℝ)^3| +
          |4 * (b : ℝ)^3 * (d : ℝ)| + |27 * (a : ℝ)^2 * (d : ℝ)^2| +
          |18 * (a : ℝ) * (b : ℝ) * (c : ℝ) * (d : ℝ)| := by
      gcongr
      exact absSub _ _
    _ ≤ (H : ℝ)^2 * H^2 + 4 * H * H^3 + 4 * H^3 * H +
          27 * H^2 * H^2 + 18 * H * H * H * H := by
      simp only [abs_mul, abs_pow, Nat.abs_ofNat]
      gcongr
    _ = _ := by ring

lemma disc_abs_ge_one (H : ℕ) (v : Form ℤ) (hv : v ∈ cubics H) :
    1 ≤ |(discriminant v : ℝ)| := by
  have hn : discriminant v ≠ 0 := (Finset.mem_filter.mp hv).2.2
  rw [← Int.cast_abs, ← Int.cast_one]
  exact_mod_cast (show (1 : ℤ) ≤ |discriminant v| by
    have := abs_pos.mpr hn
    omega)

/-! ### Reduction of an integral cubic -/

def dyad (n : ℕ) : ℝ := (2 : ℝ)^n

lemma dyad_pos (n : ℕ) : 0 < dyad n := by unfold dyad; positivity

lemma dyad_ge_one (n : ℕ) : 1 ≤ dyad n := by
  unfold dyad
  exact one_le_pow₀ (by norm_num)

lemma dyad_mono : Monotone dyad := by
  intro i j h
  exact pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) h

lemma dyad_floor' (B : ℝ) (hB : 1 ≤ B) : ∃ n : ℕ, dyad n ≤ B ∧ B < 2*dyad n := by
  obtain ⟨n,hn,hn'⟩ := dyadic_floor B hB
  exact ⟨n,hn,by simpa only [dyad,pow_succ,mul_comm (2 : ℝ)] using hn'⟩

lemma member_coeffBound (H : ℕ) (f : Form ℤ) (h : f ∈ cubics H) :
    coeffBound (formCast f) H := by
  simp only [cubics, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc] at h
  obtain ⟨⟨ha,hb,hc,hd⟩,_⟩ := h
  have cv (n : ℤ) (hn : -(H : ℤ) ≤ n ∧ n ≤ (H : ℤ)) : |(n : ℝ)| ≤ H := by
    rw [abs_le]
    exact ⟨by exact_mod_cast hn.1, by exact_mod_cast hn.2⟩
  exact ⟨cv _ ha,cv _ hb,cv _ hc,cv _ hd⟩

lemma unscale_bound {H A k : ℝ} {f : Form ℝ} (hA : 0 < A) (hk : A/2 ≤ |k|)
    (h : coeffBound (scaleForm k f) H) : coeffBound f (2*H/A) := by
  have aux (z : ℝ) (hz : |k*z| ≤ H) : |z| ≤ 2*H/A := by
    apply (le_div_iff₀ hA).mpr
    have h1 := mul_le_mul_of_nonneg_left (show A ≤ 2*|k| by linarith only [hk]) (abs_nonneg z)
    rw [abs_mul] at hz
    linarith only [h1, hz, show |z| *(2*|k|) = 2*(|k| *|z|) by ring]
  exact ⟨aux _ h.1,aux _ h.2.1,aux _ h.2.2.1,aux _ h.2.2.2⟩

lemma model_eval_bound (s : ℝ) (hs : s = 1 ∨ s = -1) (v : Point ℝ) :
    |evalForm (model s) v| ≤ 2*psize v^3 := by
  have hs' : |s| = 1 := by rcases hs with rfl | rfl <;> norm_num
  have hx : |v.1| ≤ psize v := le_max_left _ _
  have hy : |v.2| ≤ psize v := le_max_right _ _
  have hv0 := psize_nonneg v
  rw [eval_model, abs_mul]
  calc
    _ ≤ |v.1| * (|s*v.1^2| + |v.2^2|) :=
      mul_le_mul_of_nonneg_left (abs_add_le _ _) (abs_nonneg _)
    _ ≤ psize v * (psize v^2 + psize v^2) := by
      simp only [abs_mul, hs', one_mul, abs_pow]
      gcongr
    _ = _ := by ring

lemma model_mixed_bound (s : ℝ) (hs : s = 1 ∨ s = -1) (v w : Point ℝ) :
    |mixed (model s) v w| ≤ 6*psize v^2*psize w := by
  have hs' : |s| = 1 := by rcases hs with rfl | rfl <;> norm_num
  have hx : |v.1| ≤ psize v := le_max_left _ _
  have hy : |v.2| ≤ psize v := le_max_right _ _
  have hu : |w.1| ≤ psize w := le_max_left _ _
  have hv : |w.2| ≤ psize w := le_max_right _ _
  have hv0 := psize_nonneg v
  have hw0 := psize_nonneg w
  rw [mixed_model]
  calc
    _ ≤ |(3*s*v.1^2+v.2^2)*w.1| + |2*v.1*v.2*w.2| := abs_add_le _ _
    _ ≤ (|3*s*v.1^2| + |v.2^2|)*|w.1| + |2*v.1*v.2*w.2| := by
      rw [abs_mul]
      exact add_le_add (mul_le_mul_of_nonneg_right (abs_add_le _ _) (abs_nonneg _)) le_rfl
    _ ≤ (3*psize v^2 + psize v^2)*psize w + 2*psize v*psize v*psize w := by
      simp only [abs_mul, abs_pow, hs', mul_one, Nat.abs_ofNat]
      gcongr
    _ = _ := by ring

lemma model_simple_root (s : ℝ) (hs : s = 1 ∨ s = -1) (v w : Point ℝ)
    (hd : det v w = 1) (ha : evalForm (model s) v = 0) :
    mixed (model s) v w ≠ 0 := by
  let ax := dominant v
  let x := (chart ax v).1
  have hx : x ≠ 0 := by
    intro hx
    have hzero : psize v = 0 := by rw [← dominant_abs v]; change |x| = 0; rw [hx,abs_zero]
    have he := psize_eq_zero hzero
    simp [he,det] at hd
  let t := (chart ax v).2/x
  have ht : |t| ≤ 1 := by
    dsimp only [t]
    rw [abs_div]
    apply (div_le_iff₀ (abs_pos.mpr hx)).mpr
    rw [one_mul, show |x| = psize v from dominant_abs v]
    exact chart_second_le _ _
  have he := chart_eval s ax v hx
  change evalForm (model s) v = x^3*slopePoly s ax t at he
  have hpoly : slopePoly s ax t = 0 := by
    rw [ha] at he
    exact (mul_eq_zero.mp he.symm).resolve_left (pow_ne_zero _ hx)
  have hderiv : slopeDeriv s ax t ≠ 0 := by
    have hp := slope_or_deriv s hs ax t ht
    rw [hpoly,abs_zero] at hp
    rcases hp with h | h
    · norm_num at h
    · exact abs_pos.mp (lt_of_lt_of_le (by norm_num) h)
  have hdet : det (chart ax v) (chart ax w) ≠ 0 := by
    apply abs_pos.mp
    rw [chart_det_abs,hd,abs_one]
    norm_num
  rw [chart_mixed s ax v w hx,ha,mul_zero,zero_mul,zero_add]
  exact mul_ne_zero (mul_ne_zero hx hderiv) hdet

lemma model_max_radius (s : ℝ) (hs : s = 1 ∨ s = -1) (p q : Point ℝ)
    (hd : det p q = 1) (R : ℝ) (hR : 1 ≤ R) (hb : coeffBound (substForm (model s) p q) R) :
    max (psize p) (psize q) ≤ 32*R := by
  rcases le_total (psize p) (psize q) with h | h
  · rw [max_eq_right h]
    have hd' : |det q p| = 1 := by rw [det_comm,hd]; norm_num
    exact frame_radius s hs q p hd' h R hR hb.2.2.2 hb.2.2.1
  · rw [max_eq_left h]
    exact frame_radius s hs p q (by rw [hd,abs_one]) h R hR hb.1 hb.2.1

lemma lattice_comp (p q : Point ℝ) (x y z : Point ℤ) :
    latticePoint (latticePoint p q x) (latticePoint p q y) z =
      latticePoint p q (lin x y z) := by
  have hcast : pointCast (lin x y z) = lin (pointCast x) (pointCast y) (pointCast z) := by
    simp [pointCast, lin]
  simp only [latticePoint, hcast]
  exact (lin_comp p q _ _ _).symm

lemma subst_normalized (f : Form ℤ) (k s : ℝ) (p q : Point ℝ) (x y : Point ℤ)
    (hf : formCast f = scaleForm k (substForm (model s) p q)) :
    formCast (substForm f x y) =
      scaleForm k (substForm (model s) (latticePoint p q x) (latticePoint p q y)) := by
  apply form_ext_eval
  intro z
  rw [subst_cast, eval_subst, hf, eval_scale, eval_subst, eval_scale, eval_subst]
  rw [lin_comp]
  rfl

def inverseCols (x y : Point ℤ) : Frame := ((y.2,-x.2),(-y.1,x.1))

lemma recover_form (f : Form ℤ) (x y : Point ℤ) (hd : det x y = 1) :
    det (inverseCols x y).1 (inverseCols x y).2 = 1 ∧
    substForm (substForm f x y) (inverseCols x y).1 (inverseCols x y).2 = f := by
  constructor
  · simp only [inverseCols, det] at hd ⊢
    linear_combination hd
  · apply formCast_injective
    rw [subst_cast, subst_cast]
    apply form_ext_eval
    intro z
    rw [eval_subst, eval_subst]
    congr 1
    have hdet : det (pointCast x) (pointCast y) = 1 := by
      dsimp only [det,pointCast] at *
      exact_mod_cast hd
    have h1 : (pointCast (inverseCols x y).1) = ((y.2 : ℝ),-(x.2 : ℝ)) := by
      simp [pointCast,inverseCols]
    have h2 : (pointCast (inverseCols x y).2) = (-(y.1 : ℝ),(x.1 : ℝ)) := by
      simp [pointCast,inverseCols]
    rw [h1,h2]
    apply Prod.ext
    · simp only [pointCast,lin,det] at hdet ⊢
      linear_combination z.1*hdet
    · simp only [pointCast,lin,det] at hdet ⊢
      linear_combination z.2*hdet

def reducedBox (A t : ℝ) (f : Form ℤ) : Prop :=
  |(f.1 : ℝ)| ≤ 1024*A/t^3 ∧ |(f.2.1 : ℝ)| ≤ 1024*A/t ∧
    |(f.2.2.1 : ℝ)| ≤ 1024*A*t ∧ |(f.2.2.2 : ℝ)| ≤ 1024*A*t^3

lemma model_reducedBox (A t k s : ℝ) (hA : 0 ≤ A) (ht : 0 < t)
    (hk : |k| ≤ 2*A) (hs : s=1 ∨ s= -1) (p q : Point ℝ)
    (hp : psize p ≤ 2/t) (hq : psize q ≤ 6*t) (f : Form ℤ)
    (he : formCast f = scaleForm k (substForm (model s) p q)) :
    reducedBox A t f := by
  have hp0 := psize_nonneg p
  have hq0 := psize_nonneg q
  have hb1 : |k*evalForm (model s) p| ≤ 1024*A/t^3 := by
    rw [abs_mul]
    calc
      _ ≤ (2*A) * (2*(2/t)^3) := by
        have h := model_eval_bound s hs p
        gcongr
        exact h.trans (by gcongr)
      _ = 32*A/t^3 := by ring
      _ ≤ _ := by gcongr; norm_num
  have hb2 : |k*mixed (model s) p q| ≤ 1024*A/t := by
    rw [abs_mul]
    calc
      _ ≤ (2*A) * (6*(2/t)^2*(6*t)) := by
        have h := model_mixed_bound s hs p q
        gcongr
        exact h.trans (by gcongr)
      _ = 288*A/t := by field_simp; ring
      _ ≤ _ := by gcongr; norm_num
  have hb3 : |k*mixed (model s) q p| ≤ 1024*A*t := by
    rw [abs_mul]
    calc
      _ ≤ (2*A) * (6*(6*t)^2*(2/t)) := by
        have h := model_mixed_bound s hs q p
        gcongr
        exact h.trans (by gcongr)
      _ = 864*A*t := by field_simp; ring
      _ ≤ _ := by gcongr; norm_num
  have hb4 : |k*evalForm (model s) q| ≤ 1024*A*t^3 := by
    rw [abs_mul]
    calc
      _ ≤ (2*A) * (2*(6*t)^3) := by
        have h := model_eval_bound s hs q
        gcongr
        exact h.trans (by gcongr)
      _ = 864*A*t^3 := by ring
      _ ≤ _ := by gcongr; norm_num
  change |(formCast f).1| ≤ _ ∧ |(formCast f).2.1| ≤ _ ∧
    |(formCast f).2.2.1| ≤ _ ∧ |(formCast f).2.2.2| ≤ _
  rw [he]
  exact ⟨hb1,hb2,hb3,hb4⟩

lemma weight_formula (f : Form ℤ) (k : ℝ) (hk : k ≠ 0)
    (hd : |(discriminant f : ℝ)| = 4*|k|^4) :
    weight f = (2*|k|^2)⁻¹ := by
  have h4 : 0 ≤ 4*|k|^4 := by positivity
  rw [weight, hd, neg_div, Real.rpow_neg h4, ← Real.sqrt_eq_rpow]
  congr 1
  rw [Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 4),
    show |k|^4 = (|k|^2)^2 by ring, Real.sqrt_sq (by positivity)]
  norm_num

lemma weight_bound_of_scale (f : Form ℤ) (A k : ℝ) (hA : 0 < A) (hk : A/2 ≤ |k|)
    (hd : |(discriminant f : ℝ)| = 4*|k|^4) :
    weight f ≤ 2/A^2 := by
  have hk0 : 0 < |k| := lt_of_lt_of_le (by linarith only [hA]) hk
  rw [weight_formula f k (abs_pos.mp hk0) hd]
  have hh := pow_le_pow_left₀ (show 0 ≤ A/2 by positivity) hk 2
  have hge : A^2/2 ≤ 2*|k|^2 := by nlinarith only [hh]
  have hinv := (inv_le_inv₀ (show 0 < 2*|k|^2 by positivity)
    (show 0 < A^2/2 by positivity)).mpr hge
  simpa only [show (A^2/2)⁻¹ = 2/A^2 by field_simp] using hinv

structure ReducedData (H : ℕ) (f : Form ℤ) where
  scaleIndex : ℕ
  shapeIndex : ℕ
  form : Form ℤ
  scalar : ℝ
  sign : ℝ
  col₁ : Point ℝ
  col₂ : Point ℝ
  modelSign : sign = 1 ∨ sign = -1
  detOne : det col₁ col₂ = 1
  normalized : formCast form = scaleForm scalar (substForm (model sign) col₁ col₂)
  scaleLower : dyad scaleIndex / 2 ≤ |scalar|
  scaleUpper : dyad scaleIndex ≤ 2*H
  shapeUpper : dyad shapeIndex ≤ 1024*H/dyad scaleIndex
  zeroShapeUpper : form.1 = 0 → dyad shapeIndex ≤ 1024*dyad scaleIndex
  box : reducedBox (dyad scaleIndex) (dyad shapeIndex) form
  recover : ∃ x y : Point ℤ, det x y = 1 ∧ f = substForm form x y
  radiusLower : ∀ x y : Point ℤ, det x y = 1 →
    dyad shapeIndex/4 ≤
      max (psize (latticePoint col₁ col₂ x)) (psize (latticePoint col₁ col₂ y))
  weightBound : weight f ≤ 2/(dyad scaleIndex)^2

lemma reduced_data (H : ℕ) (hH : 1 ≤ H) (f : Form ℤ) (hf : f ∈ cubics H) :
    Nonempty (ReducedData H f) := by
  have hHr : (1 : ℝ) ≤ H := by exact_mod_cast hH
  have hHr0 : 0 < (H : ℝ) := by linarith only [hHr]
  have ⟨ha,hd⟩ := (Finset.mem_filter.mp hf).2
  obtain ⟨k,s,p,q,hs,hpq,hn,hdnorm,hk⟩ := normalize f ha hd
  change |(discriminant f : ℝ)| = 4*|k|^4 at hdnorm
  have hkhi : |k| ≤ 2*(H : ℝ) := by
    apply le_of_pow_le_pow_left₀ (n := 4) (by decide) (by positivity)
    have hD := disc_abs_le H f hf
    rw [hdnorm] at hD
    have hH4 : 0 ≤ (H : ℝ)^4 := by positivity
    nlinarith only [hD,hH4]
  have hklo : (1/2 : ℝ) ≤ |k| := by
    by_contra! hh
    have hp := pow_lt_pow_left₀ hh (abs_nonneg _) (n := 4) (by decide)
    have hD := disc_abs_ge_one H f hf
    rw [hdnorm] at hD
    norm_num at hp
    linarith only [hD,hp]
  obtain ⟨i,hi,hi'⟩ := dyad_floor' (max 1 |k|) (le_max_left _ _)
  let A := dyad i
  have hA0 : 0 < A := dyad_pos _
  have hA1 : 1 ≤ A := dyad_ge_one _
  have hklo' : A/2 ≤ |k| := by
    rcases le_max_iff.mp hi with hx | hx
    · linarith only [show A ≤ 1 from hx,hklo]
    · linarith only [show A ≤ |k| from hx,abs_nonneg k]
  have hkhi' : |k| ≤ 2*A := (le_max_right _ _).trans hi'.le
  have hai : A ≤ 2*(H : ℝ) := hi.trans (max_le (by linarith only [hHr]) hkhi)
  let R := 2*(H : ℝ)/A
  have hR : 1 ≤ R := (le_div_iff₀ hA0).mpr (by simpa using hai)
  have horig := member_coeffBound H f hf
  rw [hn] at horig
  have hC : coeffBound (substForm (model s) p q) R := unscale_bound hA0 hklo' horig
  obtain ⟨x,y,ell,hell,hell2,hxy,hshort,hlong,hall⟩ := reduce_basis p q hpq
  let v := latticePoint p q x
  let w := latticePoint p q y
  obtain ⟨j,hj,hj'⟩ := dyad_floor' (max 1 (1/ell)) (le_max_left _ _)
  let t := dyad j
  have ht : 0 < t := dyad_pos _
  have ht1 : 1 ≤ t := dyad_ge_one _
  have hell' : ell ≤ 2/t := by
    apply (le_div_iff₀ ht).mpr
    rcases le_max_iff.mp hj with h | h
    · have hm := mul_le_mul_of_nonneg_left (show t ≤ 1 from h) hell.le
      linarith only [hm,hell2]
    · have hm := (le_div_iff₀ hell).mp (show t ≤ 1/ell from h)
      linarith only [hm, mul_comm t ell]
  have hvis : psize v ≤ 2/t := hshort.trans hell'
  have hwis : psize w ≤ 6*t := by
    have hh := (le_max_right 1 (1/ell)).trans_lt hj'
    exact hlong.trans (by rw [show 3/ell = 3*(1/ell) by ring]; linarith only [hh])
  let g := substForm f x y
  have hg : formCast g = scaleForm k (substForm (model s) v w) :=
    subst_normalized f k s p q x y hn
  have hvw : det v w = 1 := by rw [lattice_det p q hpq, hxy]; norm_num
  have hgbox : reducedBox A t g := model_reducedBox A t k s hA0.le ht hkhi' hs v w hvis hwis g hg
  have radLower (n m : Point ℤ) (hnm : det n m = 1) :
      t/4 ≤ max (psize (latticePoint p q n)) (psize (latticePoint p q m)) := by
    let rr := max (psize (latticePoint p q n)) (psize (latticePoint p q m))
    have hrr : 0 ≤ rr := (psize_nonneg _).trans (le_max_left _ _)
    have h0 : 1 ≤ 2*ell*rr := hall n m hnm
    have hp : ell*t ≤ 2 := (le_div_iff₀ ht).mp hell'
    apply (div_le_iff₀ (by norm_num : (0:ℝ)<4)).mpr
    have h1 := mul_le_mul_of_nonneg_right h0 ht.le
    have h2 := mul_le_mul_of_nonneg_right hp hrr
    nlinarith only [h1,h2, show 2*ell*rr*t = 2*(ell*t*rr) by ring]
  have tCap : t ≤ 1024*(H : ℝ)/A := by
    have hlow := radLower (1,0) (0,1) (by norm_num [det])
    have hp1 : latticePoint p q (1,0) = p := by simp [latticePoint,lin,pointCast]
    have hp2 : latticePoint p q (0,1) = q := by simp [latticePoint,lin,pointCast]
    rw [hp1,hp2] at hlow
    have hu := model_max_radius s hs p q hpq R hR hC
    have hR0 : 0 ≤ R := by linarith only [hR]
    rw [show 1024*(H : ℝ)/A = 512*R by dsimp [R]; ring]
    linarith only [hlow,hu,hR0]
  have tzCap (hz : g.1 = 0) : t ≤ 1024*A := by
    have ha0 : k*evalForm (model s) v = 0 := by
      have hh := congrArg Prod.fst hg
      change (g.1 : ℝ) = k*evalForm (model s) v at hh
      rw [hz, Int.cast_zero] at hh
      exact hh.symm
    have hroot : evalForm (model s) v = 0 := (mul_eq_zero.mp ha0).resolve_left hk
    have hB := model_simple_root s hs v w hvw hroot
    have hb0 : g.2.1 ≠ 0 := by
      intro h0
      have hh := congrArg (fun z : Form ℝ => z.2.1) hg
      change (g.2.1 : ℝ) = k*mixed (model s) v w at hh
      rw [h0, Int.cast_zero] at hh
      exact mul_ne_zero hk hB hh.symm
    have hb := (int_abs_ge_one hb0).trans hgbox.2.1
    simpa only [one_mul] using (le_div_iff₀ ht).mp hb
  refine ⟨⟨i,j,g,k,s,v,w,hs,hvw,hg,hklo',hai,tCap,tzCap,hgbox,?_,?_,
    weight_bound_of_scale f A k hA0 hklo' hdnorm⟩⟩
  · have hrec := recover_form f x y hxy
    exact ⟨(inverseCols x y).1,(inverseCols x y).2,hrec.1,hrec.2.symm⟩
  · intro a b hab
    rw [lattice_comp, lattice_comp]
    apply radLower
    rw [det_lin,hxy,hab,one_mul]

/-! ### Counting reduced forms and their fibers -/

lemma small_box_card_nonzero (G : Finset (Form ℤ)) (A t : ℝ) (hA : 0 < A) (ht : 1 ≤ t)
    (hG : ∀ g ∈ G, reducedBox A t g ∧ g.1 ≠ 0) :
    (G.card : ℝ) ≤ (3072 : ℝ)^4 * A^4 := by
  have ht0 : 0 < t := by linarith only [ht]
  by_cases hne : G.Nonempty
  · obtain ⟨g,hg⟩ := hne
    have ha : 1 ≤ 1024*A/t^3 := (int_abs_ge_one (hG g hg).2).trans (hG g hg).1.1
    have hbc : 1024*A/t^3 ≤ 1024*A/t := by
      have hp := pow_le_pow_right₀ ht (show 1 ≤ (3 : ℕ) by decide)
      rw [pow_one] at hp
      exact div_le_div_of_nonneg_left (by positivity) ht0 hp
    have hcd : 1024*A/t ≤ 1024*A*t := by
      have ht2 : (1 : ℝ) ≤ t^2 := one_le_pow₀ ht
      apply (div_le_iff₀ ht0).mpr
      have hm := mul_le_mul_of_nonneg_left ht2 (show 0 ≤ 1024*A by positivity)
      nlinarith only [hm]
    have hde : 1024*A*t ≤ 1024*A*t^3 := by
      have hp := pow_le_pow_right₀ ht (show 1 ≤ (3 : ℕ) by decide)
      rw [pow_one] at hp
      exact mul_le_mul_of_nonneg_left hp (by positivity)
    let T := intInterval (1024*A/t^3) ×ˢ intInterval (1024*A/t) ×ˢ
      intInterval (1024*A*t) ×ˢ intInterval (1024*A*t^3)
    have hT : G ⊆ T := by
      intro v hv
      have h := (hG v hv).1
      simp only [T, Finset.mem_product]
      exact ⟨mem_intInterval h.1, mem_intInterval h.2.1, mem_intInterval h.2.2.1,
        mem_intInterval h.2.2.2⟩
    have hc : (G.card : ℝ) ≤ T.card := by exact_mod_cast Finset.card_le_card hT
    have hbox (b : ℝ) (hb : 1 ≤ b) : ((intInterval b).card : ℝ) ≤ 3*b := by
      have h := intInterval_card b (by linarith only [hb])
      linarith only [h,hb]
    calc
      _ ≤ (T.card : ℝ) := hc
      _ ≤ (3*(1024*A/t^3))*(3*(1024*A/t))*(3*(1024*A*t))*(3*(1024*A*t^3)) := by
        rw [mul_assoc, mul_assoc]
        simp only [T, Finset.card_product, Nat.cast_mul]
        have h1 := hbox _ ha
        have h2 := hbox _ (ha.trans hbc)
        have h3 := hbox _ (ha.trans (hbc.trans hcd))
        have h4 := hbox _ (ha.trans (hbc.trans (hcd.trans hde)))
        gcongr
      _ = _ := by field_simp; ring
  · rw [Finset.not_nonempty_iff_eq_empty.mp hne, Finset.card_empty, Nat.cast_zero]
    positivity

lemma small_box_card_zero (G : Finset (Form ℤ)) (A t : ℝ) (hA : 0 < A) (ht : 1 ≤ t)
    (htA : t ≤ 1024*A) (hG : ∀ g ∈ G, reducedBox A t g ∧ g.1 = 0) :
    (G.card : ℝ) ≤ (3072 : ℝ)^3 * A^3*t^3 := by
  have ht0 : 0 < t := by linarith only [ht]
  let T := ({0} : Finset ℤ) ×ˢ intInterval (1024*A/t) ×ˢ
    intInterval (1024*A*t) ×ˢ intInterval (1024*A*t^3)
  have hT : G ⊆ T := by
    intro v hv
    have h := hG v hv
    simp only [T, Finset.mem_product, Finset.mem_singleton]
    exact ⟨h.2,mem_intInterval h.1.2.1,mem_intInterval h.1.2.2.1,mem_intInterval h.1.2.2.2⟩
  have hb : 1 ≤ 1024*A/t := (le_div_iff₀ ht0).mpr (by simpa using htA)
  have hc : 1 ≤ 1024*A*t := by
    have hA' := ht.trans htA
    have hm := mul_le_mul_of_nonneg_left ht (show 0 ≤ 1024*A by positivity)
    linarith only [hA',hm]
  have hd : 1 ≤ 1024*A*t^3 := by
    have hm := mul_le_mul_of_nonneg_left (one_le_pow₀ ht (n := 3))
      (show 0 ≤ 1024*A by positivity)
    linarith only [ht,htA,hm]
  have hbox (b : ℝ) (hb : 1 ≤ b) : ((intInterval b).card : ℝ) ≤ 3*b := by
    have h := intInterval_card b (by linarith only [hb])
    linarith only [h,hb]
  calc
    _ ≤ (T.card : ℝ) := by exact_mod_cast Finset.card_le_card hT
    _ ≤ (3*(1024*A/t))*(3*(1024*A*t))*(3*(1024*A*t^3)) := by
      rw [mul_assoc]
      simp only [T, Finset.card_product, Nat.cast_mul, Finset.card_singleton, one_mul]
      have h1 := hbox _ hb
      have h2 := hbox _ hc
      have h3 := hbox _ hd
      gcongr
    _ = _ := by field_simp; ring

lemma reduced_fiber_card (H : ℕ) (S : Finset ↥(cubics H))
    (data : ∀ f : ↥(cubics H), ReducedData H f.val) (i j : ℕ) (g : Form ℤ)
    (hS : ∀ f ∈ S, (data f).scaleIndex = i ∧ (data f).shapeIndex = j ∧ (data f).form = g) :
    (S.card : ℝ) ≤ 160000*(H : ℝ)/(dyad i*dyad j) := by
  classical
  have hA := dyad_pos i
  have ht := dyad_pos j
  by_cases hne : S.Nonempty
  · obtain ⟨f₀,hf₀⟩ := hne
    let d := data f₀
    obtain ⟨hi,hj,hg⟩ := hS f₀ hf₀
    change d.scaleIndex = i at hi
    change d.shapeIndex = j at hj
    change d.form = g at hg
    let R := 2*(H : ℝ)/dyad i
    have hR : 1 ≤ R := (le_div_iff₀ hA).mpr (by simpa only [one_mul,hi] using d.scaleUpper)
    have hSN : formCast g = scaleForm d.scalar (substForm (model d.sign) d.col₁ d.col₂) := by
      simpa only [hg] using d.normalized
    have hframes (f : ↥S) : ∃ xy : Frame, det xy.1 xy.2 = 1 ∧
        f.val.val = substForm g xy.1 xy.2 := by
      obtain ⟨a,b,hd,h⟩ := (data f.val).recover
      rw [(hS f.val f.property).2.2] at h
      exact ⟨(a,b),hd,h⟩
    choose frame hdet hrel using hframes
    have hiFrame : Function.Injective frame := by
      intro a b hab
      apply Subtype.ext
      apply Subtype.ext
      rw [hrel a, hrel b, hab]
    let frames := S.attach.image frame
    have hcard : frames.card = S.card := by
      rw [Finset.card_image_of_injective _ hiFrame, Finset.card_attach]
    have hb := frame_card d.col₁ d.col₂ d.detOne d.sign d.modelSign frames R (dyad j) hR ht (by
      intro x hx
      obtain ⟨a,_,rfl⟩ := Finset.mem_image.mp hx
      have hr := d.radiusLower (frame a).1 (frame a).2 (hdet a)
      rw [hj] at hr
      refine ⟨hdet a,hr,?_⟩
      have h := member_coeffBound H a.val.val a.val.property
      rw [hrel a, subst_normalized g d.scalar d.sign d.col₁ d.col₂ _ _ hSN] at h
      have hlow : dyad i / 2 ≤ |d.scalar| := by simpa only [hi] using d.scaleLower
      exact unscale_bound hA hlow h)
    rw [hcard] at hb
    have he : 80000*(R/dyad j) = 160000*(H : ℝ)/(dyad i*dyad j) := by
      dsimp only [R]
      field_simp
      ring
    rwa [he] at hb
  · rw [Finset.not_nonempty_iff_eq_empty.mp hne, Finset.card_empty, Nat.cast_zero]
    positivity

noncomputable def shapeMass (H A t : ℝ) : ℝ :=
  if t ≤ 1024*A ∧ t ≤ 1024*H/A then t^2 else 0

def sumConstant : ℝ := 320000*(3072 : ℝ)^4

lemma cell_weight_bound (H : ℕ) (S : Finset ↥(cubics H))
    (data : ∀ f : ↥(cubics H), ReducedData H f.val) (i j : ℕ)
    (hS : ∀ f ∈ S, (data f).scaleIndex = i ∧ (data f).shapeIndex = j) :
    (∑ f ∈ S, weight f.val) ≤
      sumConstant * H * (dyad i/dyad j + shapeMass H (dyad i) (dyad j)) := by
  classical
  let A := dyad i
  let t := dyad j
  have hA0 : 0 < A := dyad_pos i
  have ht0 : 0 < t := dyad_pos j
  have ht1 : 1 ≤ t := dyad_ge_one j
  let form (f : ↥(cubics H)) : Form ℤ := (data f).form
  let U := S.filter (fun f => (form f).1 ≠ 0)
  let V := S.filter (fun f => (form f).1 = 0)
  have hc : U.card + V.card = S.card := by
    have he := Finset.card_filter_add_card_filter_not (s := S) (fun f => (form f).1 = 0)
    rw [add_comm] at he
    exact he
  have hcard : (U.card : ℝ) + (V.card : ℝ) = (S.card : ℝ) := by exact_mod_cast hc
  let B := 160000*(H : ℝ)/(A*t)
  have hB : 0 ≤ B := by positivity
  have hcost (W : Finset ↥(cubics H)) (hW : W ⊆ S) :
      (W.card : ℝ) ≤ ((W.image form).card : ℝ)*B := by
    have h := card_le_sum_caps W (W.image form) form (fun _ => B)
      (fun f hf => Finset.mem_image_of_mem _ hf) (by
        intro g _
        apply reduced_fiber_card H _ data i j g
        intro f hf
        obtain ⟨hf,hg⟩ := Finset.mem_filter.mp hf
        obtain ⟨hi,hj⟩ := hS f (hW hf)
        exact ⟨hi,hj,hg⟩)
    simpa only [Finset.sum_const,nsmul_eq_mul] using h
  have hbox (W : Finset ↥(cubics H)) (hW : W ⊆ S) :
      ∀ g ∈ W.image form, reducedBox A t g := by
    intro g hg
    obtain ⟨f,hf,rfl⟩ := Finset.mem_image.mp hg
    obtain ⟨hi,hj⟩ := hS f (hW hf)
    simpa only [hi,hj] using (data f).box
  have hu : (U.card : ℝ) * (2/A^2) ≤ sumConstant*(H : ℝ)*(A/t) := by
    have hcardU := small_box_card_nonzero (U.image form) A t hA0 ht1 (by
      intro g hg
      refine ⟨hbox U (Finset.filter_subset _ _) g hg,?_⟩
      obtain ⟨f,hf,rfl⟩ := Finset.mem_image.mp hg
      exact (Finset.mem_filter.mp hf).2)
    calc
      _ ≤ (((U.image form).card : ℝ)*B)*(2/A^2) :=
        mul_le_mul_of_nonneg_right (hcost U (Finset.filter_subset _ _)) (by positivity)
      _ ≤ (((3072 : ℝ)^4*A^4)*B)*(2/A^2) := by gcongr
      _ = _ := by unfold sumConstant; dsimp only [B]; field_simp; ring
  have hv : (V.card : ℝ) * (2/A^2) ≤ sumConstant*(H : ℝ)*shapeMass H A t := by
    by_cases hcond : t ≤ 1024*A ∧ t ≤ 1024*(H : ℝ)/A
    · rw [shapeMass,if_pos hcond]
      have hcardV := small_box_card_zero (V.image form) A t hA0 ht1 hcond.1 (by
        intro g hg
        refine ⟨hbox V (Finset.filter_subset _ _) g hg,?_⟩
        obtain ⟨f,hf,rfl⟩ := Finset.mem_image.mp hg
        exact (Finset.mem_filter.mp hf).2)
      calc
        _ ≤ (((V.image form).card : ℝ)*B)*(2/A^2) :=
          mul_le_mul_of_nonneg_right (hcost V (Finset.filter_subset _ _)) (by positivity)
        _ ≤ (((3072 : ℝ)^3*A^3*t^3)*B)*(2/A^2) := by gcongr
        _ = 320000*(3072 : ℝ)^3*(H : ℝ)*t^2 := by dsimp only [B]; field_simp; ring
        _ ≤ _ := by unfold sumConstant; gcongr <;> norm_num
    · have hV : V = ∅ := by
        apply Finset.eq_empty_iff_forall_notMem.mpr
        intro f hf
        obtain ⟨hf,hz⟩ := Finset.mem_filter.mp hf
        obtain ⟨hi,hj⟩ := hS f hf
        have h1 := (data f).zeroShapeUpper hz
        have h2 := (data f).shapeUpper
        rw [hi,hj] at h1 h2
        exact hcond ⟨h1,h2⟩
      simp [hV,shapeMass,hcond]
  calc
    _ ≤ ∑ _f ∈ S, 2/A^2 := by
      apply Finset.sum_le_sum
      intro f hf
      simpa only [(hS f hf).1] using (data f).weightBound
    _ = (U.card : ℝ)*(2/A^2) + (V.card : ℝ)*(2/A^2) := by
      rw [Finset.sum_const,nsmul_eq_mul,← hcard,add_mul]
    _ ≤ _ := by
      exact (add_le_add hu hv).trans (by dsimp only [A,t]; ring_nf; rfl)

/-! ### Summation over scales -/

lemma dyad_add (i j : ℕ) : dyad (i+j) = dyad i*dyad j := by
  simp only [dyad,pow_add]

lemma dyad_succ (i : ℕ) : dyad (i+1) = 2*dyad i := by
  simp only [dyad,pow_succ,mul_comm (2:ℝ)]

lemma geom_sum_le (b : ℝ) (hb : 2 ≤ b) (n : ℕ) :
    (∑ i ∈ Finset.range (n+1), b^i) ≤ 2*b^n := by
  have hb0 : 0 ≤ b := by linarith only [hb]
  induction n with
  | zero => norm_num
  | succ n ih =>
    rw [Finset.sum_range_succ]
    have hm := mul_le_mul_of_nonneg_left hb (pow_nonneg hb0 n)
    rw [pow_succ]
    linarith only [hm,ih,show 2*b^n = b^n*2 by ring]

lemma dyad_sum_le (n : ℕ) :
    (∑ i ∈ Finset.range (n+1), dyad i) ≤ 2*dyad n :=
  geom_sum_le 2 le_rfl n

lemma dyad_square (i : ℕ) : dyad i ^ 2 = (4 : ℝ)^i := by
  rw [dyad,← pow_mul,mul_comm i 2,pow_mul]
  norm_num

lemma dyad_square_sum_le (n : ℕ) :
    (∑ i ∈ Finset.range (n+1), dyad i^2) ≤ 2*dyad n^2 := by
  simpa only [dyad_square] using geom_sum_le 4 (by norm_num) n

lemma dyad_capped_square_sum_le (N : ℕ) (B : ℝ) :
    (∑ i ∈ Finset.range N, if dyad i ≤ B then dyad i ^ 2 else 0) ≤ 2*B^2 := by
  classical
  by_cases h : 1 ≤ B
  · obtain ⟨n,hn,hn'⟩ := dyad_floor' B h
    have hs : (Finset.range N).filter (fun i => dyad i ≤ B) ⊆ Finset.range (n+1) := by
      intro i hi
      have hi := (Finset.mem_filter.mp hi).2
      apply Finset.mem_range.mpr
      by_contra! hni
      have hm := dyad_mono hni
      rw [dyad_succ] at hm
      linarith only [hn',hi,hm]
    rw [← Finset.sum_filter]
    calc
      _ ≤ ∑ i ∈ Finset.range (n+1), dyad i^2 :=
        Finset.sum_le_sum_of_subset_of_nonneg hs (fun _ _ _ => sq_nonneg _)
      _ ≤ 2*dyad n^2 := dyad_square_sum_le n
      _ ≤ _ := by
        have h0 := (dyad_pos n).le
        gcongr
  · have he (i : ℕ) : ¬ dyad i ≤ B := fun hi => h ((dyad_ge_one i).trans hi)
    simp only [he, if_false, Finset.sum_const_zero]
    positivity

lemma shape_sum_le (N : ℕ) (H A : ℝ) :
    (∑ j ∈ Finset.range N, shapeMass H A (dyad j)) ≤
      2*(1024 : ℝ)^2*(min A (H/A))^2 := by
  classical
  let B := 1024 * min A (H/A)
  have h1 (j : ℕ) : shapeMass H A (dyad j) ≤ if dyad j ≤ B then dyad j^2 else 0 := by
    unfold shapeMass
    split_ifs with h h'
    · exact le_rfl
    · exfalso
      apply h'
      rcases le_total A (H/A) with ha | ha
      · simpa only [B,min_eq_left ha] using h.1
      · simpa only [B,min_eq_right ha,mul_div_assoc] using h.2
    · exact sq_nonneg _
    · exact le_rfl
  calc
    _ ≤ ∑ j ∈ Finset.range N, if dyad j ≤ B then dyad j^2 else 0 :=
      Finset.sum_le_sum (fun j _ => h1 j)
    _ ≤ 2*B^2 := dyad_capped_square_sum_le N B
    _ = _ := by dsimp only [B]; ring

lemma min_square_sum_le (N : ℕ) (H : ℝ) (hH : 1 ≤ H) :
    (∑ i ∈ Finset.range N, (min (dyad i) (H/dyad i))^2) ≤ 4*H := by
  have hH0 : 0 ≤ H := by linarith only [hH]
  have hsqrt : 1 ≤ Real.sqrt H := by
    simpa only [Real.sqrt_one] using Real.sqrt_le_sqrt hH
  obtain ⟨m,hlo,hhi₀⟩ := dyad_floor' (Real.sqrt H) hsqrt
  have hhi : Real.sqrt H < dyad (m+1) := by rwa [dyad_succ]
  have hslo : dyad m^2 ≤ H := by
    simpa only [Real.sq_sqrt hH0] using pow_le_pow_left₀ (dyad_pos m).le hlo 2
  have hshi : H ≤ dyad (m+1)^2 := by
    simpa only [Real.sq_sqrt hH0] using pow_le_pow_left₀ (Real.sqrt_nonneg H) hhi.le 2
  let Q (i : ℕ) := (min (dyad i) (H/dyad i))^2
  let n := N-(m+1)
  have hs : Finset.range N ⊆ Finset.range (m+1+n) := by
    intro i hi
    apply Finset.mem_range.mpr
    have := Finset.mem_range.mp hi
    dsimp only [n]
    omega
  have hlow : (∑ i ∈ Finset.range (m+1), Q i) ≤ 2*H := by
    calc
      _ ≤ ∑ i ∈ Finset.range (m+1), dyad i^2 := by
        apply Finset.sum_le_sum
        intro i _
        have hi := dyad_pos i
        exact pow_le_pow_left₀ (le_min hi.le (by positivity)) (min_le_left _ _) 2
      _ ≤ 2*dyad m^2 := dyad_square_sum_le m
      _ ≤ _ := by linarith only [hslo]
  let D := dyad (m+1)
  have hD : 0 < D := dyad_pos _
  have hhigh : (∑ i ∈ Finset.range n, Q (m+1+i)) ≤ 2*H := by
    have hd : (H/D)^2 ≤ H := by
      rw [div_pow]
      apply (div_le_iff₀ (by positivity : 0 < D^2)).mpr
      have h := mul_le_mul_of_nonneg_left (show H ≤ D^2 from hshi) hH0
      linarith only [h, show H*H = H^2 by ring]
    calc
      _ ≤ ∑ i ∈ Finset.range n, (H/D)^2*(dyad i)⁻¹ := by
        apply Finset.sum_le_sum
        intro i _
        have hi := dyad_pos i
        have hI : (dyad i)⁻¹ ≤ 1 := by
          simpa only [inv_one] using (inv_le_inv₀ hi (by norm_num : (0:ℝ)<1)).mpr (dyad_ge_one i)
        have hI0 : 0 ≤ (dyad i)⁻¹ := by positivity
        have hI2 : ((dyad i)⁻¹)^2 ≤ (dyad i)⁻¹ := by
          have h := mul_le_mul_of_nonneg_left hI hI0
          nlinarith only [h]
        calc
          _ ≤ (H/dyad (m+1+i))^2 := by
            have hp := dyad_pos (m+1+i)
            exact pow_le_pow_left₀ (le_min hp.le (by positivity)) (min_le_right _ _) 2
          _ = (H/D)^2*((dyad i)⁻¹)^2 := by
            rw [dyad_add]
            change (H/(D*dyad i))^2 = _
            field_simp
          _ ≤ _ := mul_le_mul_of_nonneg_left hI2 (sq_nonneg _)
      _ = (H/D)^2 * ∑ i ∈ Finset.range n, (dyad i)⁻¹ := by rw [Finset.mul_sum]
      _ ≤ (H/D)^2*2 := by
        exact mul_le_mul_of_nonneg_left (inv_powers_sum_le n) (sq_nonneg _)
      _ ≤ _ := by linarith only [hd]
  calc
    _ ≤ ∑ i ∈ Finset.range (m+1+n), Q i :=
      Finset.sum_le_sum_of_subset_of_nonneg hs (fun _ _ _ => sq_nonneg _)
    _ = (∑ i ∈ Finset.range (m+1), Q i) + (∑ i ∈ Finset.range n, Q (m+1+i)) :=
      Finset.sum_range_add Q (m+1) n
    _ ≤ _ := by linarith only [hlow,hhigh]

def summationConstant : ℝ := 4096+8*(1024 : ℝ)^2

lemma total_mass_bound (N : ℕ) (H : ℝ) (hH : 1 ≤ H) (hN : dyad N ≤ 1024*H) :
    (∑ i ∈ Finset.range (N+1), ∑ j ∈ Finset.range (N+1),
      (dyad i/dyad j + shapeMass H (dyad i) (dyad j))) ≤ summationConstant*H := by
  have hrow (i : ℕ) : (∑ j ∈ Finset.range (N+1),
      (dyad i/dyad j + shapeMass H (dyad i) (dyad j))) ≤
      2*dyad i + 2*(1024 : ℝ)^2*(min (dyad i) (H/dyad i))^2 := by
    rw [Finset.sum_add_distrib]
    apply add_le_add _ (shape_sum_le _ _ _)
    simp only [div_eq_mul_inv, ← Finset.mul_sum]
    rw [mul_comm 2 (dyad i)]
    exact mul_le_mul_of_nonneg_left (inv_powers_sum_le (N+1)) (dyad_pos i).le
  calc
    _ ≤ ∑ i ∈ Finset.range (N+1),
        (2*dyad i + 2*(1024 : ℝ)^2*(min (dyad i) (H/dyad i))^2) :=
      Finset.sum_le_sum (fun i _ => hrow i)
    _ ≤ _ := by
      rw [Finset.sum_add_distrib,← Finset.mul_sum,← Finset.mul_sum]
      have h1 := dyad_sum_le N
      have h2 := min_square_sum_le (N+1) H hH
      unfold summationConstant
      linarith only [h1,h2,hN]

lemma davSum_bound (H : ℕ) (hH : 1 ≤ H) :
    davSum H ≤ (sumConstant*summationConstant) * (H : ℝ)^2 := by
  classical
  have hHr : (1 : ℝ) ≤ H := by exact_mod_cast hH
  have hHr0 : 0 ≤ (H : ℝ) := by positivity
  let data (f : ↥(cubics H)) : ReducedData H f.val :=
    Classical.choice (reduced_data H hH f.val f.property)
  let S := (cubics H).attach
  let index (f : ↥(cubics H)) : ℕ × ℕ := ((data f).scaleIndex,(data f).shapeIndex)
  obtain ⟨N,hN,hN'⟩ := dyad_floor' (1024*(H : ℝ)) (by linarith only [hHr])
  let U := Finset.range (N+1)
  let T := U ×ˢ U
  have hLt (i : ℕ) (hi : dyad i ≤ 1024*(H : ℝ)) : i ∈ U := by
    apply Finset.mem_range.mpr
    by_contra! hc
    have hb := dyad_mono hc
    rw [dyad_succ] at hb
    linarith only [hb,hi,hN']
  have hm (f : ↥(cubics H)) (_ : f ∈ S) : index f ∈ T := by
    apply Finset.mem_product.mpr
    refine ⟨hLt _ ?_,hLt _ ?_⟩
    · have h := (data f).scaleUpper
      linarith only [h,hHr]
    · have h := (data f).shapeUpper
      have hA := dyad_pos (data f).scaleIndex
      have hA1 := dyad_ge_one (data f).scaleIndex
      refine h.trans ((div_le_iff₀ hA).mpr ?_)
      have hm := mul_le_mul_of_nonneg_left hA1 (show 0 ≤ 1024*(H : ℝ) by positivity)
      simpa only [mul_one] using hm
  let mass (p : ℕ×ℕ) :=
    dyad p.1/dyad p.2 + shapeMass H (dyad p.1) (dyad p.2)
  have hcell (p : ℕ×ℕ) :
      (∑ f ∈ S.filter (fun f => index f = p), weight f.val) ≤ sumConstant*H*mass p := by
    apply cell_weight_bound H _ data p.1 p.2
    intro f hf
    have he := (Finset.mem_filter.mp hf).2
    change ((data f).scaleIndex,(data f).shapeIndex) = (p.1,p.2) at he
    exact ⟨congrArg Prod.fst he,congrArg Prod.snd he⟩
  have hsum : (∑ p ∈ T, mass p) ≤ summationConstant*H := by
    rw [show T = U ×ˢ U from rfl, Finset.sum_product]
    exact total_mass_bound N (H : ℝ) hHr hN
  change (∑ f ∈ cubics H, weight f) ≤ _
  rw [← Finset.sum_attach]
  have h := Finset.sum_fiberwise_of_maps_to hm (fun f => weight f.val)
  change (∑ f ∈ S, weight f.val) ≤ _
  rw [← h]
  calc
    _ ≤ ∑ p ∈ T, sumConstant*H*mass p := Finset.sum_le_sum (fun p _ => hcell p)
    _ = sumConstant*H * ∑ p ∈ T, mass p := (Finset.mul_sum ..).symm
    _ ≤ sumConstant*H * (summationConstant*H) :=
      mul_le_mul_of_nonneg_left hsum (by unfold sumConstant; positivity)
    _ = _ := by ring

end OMA.Mo287814

theorem OMA.root : type_of% @OMA.S_mo_287814.main := by
  open OMA.Mo287814 in
  refine ⟨sumConstant*summationConstant+1, by
    unfold sumConstant summationConstant
    positivity, 1, ?_⟩
  intro H hH
  have hp : (0 : ℝ) < H := by exact_mod_cast (show 0 < H by omega)
  have hsq : (0 : ℝ) < (H : ℝ)^2 := sq_pos_of_pos hp
  have h := Mo287814.davSum_bound H hH
  exact h.trans_lt (by rw [add_mul,one_mul]; exact lt_add_of_pos_right _ hsq)

theorem OMA.solution : OMA.R_mo_287814_R1.H2 := by
  classical
  obtain ⟨c, hc, H₀, hroot⟩ := OMA.root
  refine ⟨c, hc, H₀, fun H hH => ?_⟩
  have hle : ∑ v ∈ (OMA.S_mo_287814.cubics H).filter (fun v => ∃ p q : ℤ, (p ≠ 0 ∨ q ≠ 0) ∧
      v.1 * p ^ 3 + v.2.1 * p ^ 2 * q + v.2.2.1 * p * q ^ 2 + v.2.2.2 * q ^ 3 = 0),
      (|(OMA.S_mo_287814.disc v.1 v.2.1 v.2.2.1 v.2.2.2 : ℤ)| : ℝ) ^ (-(1 : ℝ) / 2) ≤
      OMA.S_mo_287814.davSum H := by
    unfold OMA.S_mo_287814.davSum
    have hcongr : ∀ v ∈ OMA.S_mo_287814.cubics H,
        (|(OMA.S_mo_287814.disc v.1 v.2.1 v.2.2.1 v.2.2.2 : ℤ)| : ℝ) ^ (-(1 : ℝ) / 2) =
        (|(OMA.S_mo_287814.disc v.1 v.2.1 v.2.2.1 v.2.2.2 : ℝ)|) ^ (-(1 : ℝ) / 2) := by
      intro v _
      push_cast
      rfl
    calc _ ≤ ∑ v ∈ OMA.S_mo_287814.cubics H,
          (|(OMA.S_mo_287814.disc v.1 v.2.1 v.2.2.1 v.2.2.2 : ℤ)| : ℝ) ^ (-(1 : ℝ) / 2) :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) (fun _ _ _ => by positivity)
      _ = _ := Finset.sum_congr rfl hcongr
  exact lt_of_le_of_lt hle (hroot H hH)
