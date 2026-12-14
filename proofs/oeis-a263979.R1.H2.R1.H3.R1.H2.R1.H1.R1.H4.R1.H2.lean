import OMAReductions.R_oeis_a263979_R1_H2_R1_H3_R1_H2_R1_H1_R1_H4_R1
import Mathlib
/- GaussianFixedBall -/
section


namespace A263979Fixed

def S : ℤ := 2^220

structure Ball where
  x : ℤ
  y : ℤ
  r : ℤ
  deriving DecidableEq, Repr

def center (a : Ball) : ℂ := ⟨(a.x:ℝ),(a.y:ℝ)⟩

def L1 (z : ℂ) : ℝ := |z.re|+|z.im|

def Valid (a : Ball) (z : ℂ) : Prop := L1 ((S:ℂ)*z-center a) ≤ (a.r:ℝ)

def ceilDiv (a d : ℤ) : ℤ := -((-a)/d)

def add (a b : Ball) : Ball := ⟨a.x+b.x,a.y+b.y,a.r+b.r⟩
def neg (a : Ball) : Ball := ⟨-a.x,-a.y,a.r⟩
def scale (a : Ball) (n : ℤ) : Ball := ⟨a.x*n,a.y*n,a.r*|n|⟩
def divide (a : Ball) (n : ℤ) : Ball := ⟨a.x/n,a.y/n,ceilDiv a.r n+2⟩
def mul (a b : Ball) : Ball :=
  let e := (|a.x|+|a.y|)*b.r+(|b.x|+|b.y|)*a.r+a.r*b.r
  ⟨(a.x*b.x-a.y*b.y)/S,(a.x*b.y+a.y*b.x)/S,ceilDiv e S+2⟩

theorem S_pos : 0<S := by decide
theorem L1_nonneg (z : ℂ) : 0≤L1 z := add_nonneg (abs_nonneg _) (abs_nonneg _)
theorem L1_add (z w : ℂ) : L1 (z+w) ≤ L1 z + L1 w := by
  simp only [L1,Complex.add_re,Complex.add_im]
  linarith only [abs_add_le z.re w.re,abs_add_le z.im w.im]
@[simp] theorem L1_neg (z : ℂ) : L1 (-z)=L1 z := by simp [L1]
@[simp] theorem L1_zero : L1 0 = 0 := by simp [L1]
theorem L1_real_mul (t : ℝ) (z : ℂ) : L1 ((t:ℂ)*z) = |t| * L1 z := by
  simp [L1,Complex.mul_re,Complex.mul_im,abs_mul,mul_add]
theorem L1_mul (z w : ℂ) : L1 (z*w) ≤ L1 z*L1 w := by
  simp only [L1,Complex.mul_re,Complex.mul_im]
  have h₀ : |z.re*w.re-z.im*w.im| ≤ |z.re*w.re|+|z.im*w.im| := by
    simpa [sub_eq_add_neg] using abs_add_le (z.re*w.re) (-(z.im*w.im))
  have h := add_le_add h₀
    (abs_add_le (z.re*w.im) (z.im*w.re))
  simp only [abs_mul] at h
  nlinarith only [h]
theorem L1_center (a : Ball) : L1 (center a) = ((|a.x|+|a.y|:ℤ):ℝ) := by
  simp [L1,center]

theorem add_valid {a b : Ball} {z w : ℂ} (ha : Valid a z) (hb : Valid b w) :
    Valid (add a b) (z+w) := by
  have he : center (add a b) = center a + center b := by apply Complex.ext <;> simp [add,center]
  unfold Valid
  rw [he,show (S:ℂ)*(z+w)-(center a+center b) =
    ((S:ℂ)*z-center a)+((S:ℂ)*w-center b) by ring]
  simpa [add] using (L1_add _ _).trans (add_le_add ha hb)

theorem neg_valid {a : Ball} {z : ℂ} (ha : Valid a z) : Valid (neg a) (-z) := by
  have he : center (neg a) = -center a := by apply Complex.ext <;> simp [neg,center]
  unfold Valid
  rw [he,show (S:ℂ)*(-z)-(-center a) = -((S:ℂ)*z-center a) by ring,L1_neg]
  exact ha

theorem scale_valid {a : Ball} {z : ℂ} (ha : Valid a z) (n : ℤ) :
    Valid (scale a n) ((n:ℂ)*z) := by
  have he : center (scale a n) = ((n:ℝ):ℂ)*center a := by
    apply Complex.ext <;> simp [scale,center,Complex.mul_re,Complex.mul_im,mul_comm]
  unfold Valid
  rw [he,show (S:ℂ)*((n:ℂ)*z)-((n:ℝ):ℂ)*center a =
      ((n:ℝ):ℂ)*((S:ℂ)*z-center a) by push_cast; ring,L1_real_mul]
  simpa [scale,mul_comm] using mul_le_mul_of_nonneg_left ha (abs_nonneg (n:ℝ))

private theorem floor_bounds (a d : ℤ) (hd : 0<d) :
    0 ≤ (a:ℝ)/d-((a/d:ℤ):ℝ) ∧ (a:ℝ)/d-((a/d:ℤ):ℝ) ≤ 1 := by
  have h0 := Int.emod_nonneg a hd.ne'
  have h1 := Int.emod_lt_of_pos a hd
  have he := Int.emod_add_mul_ediv a d
  have hd' : (0:ℝ)<d := by exact_mod_cast hd
  have he' : (a%d:ℤ) + (d:ℝ)*(a/d:ℤ) = (a:ℝ) := by exact_mod_cast he
  have h0' : (0:ℝ) ≤ (a%d:ℤ) := by exact_mod_cast h0
  have h1' : ((a%d:ℤ):ℝ) < d := by exact_mod_cast h1
  constructor
  · apply sub_nonneg.mpr
    apply (le_div_iff₀ hd').mpr
    linarith only [he',h0']
  · apply sub_le_iff_le_add.mpr
    apply (div_le_iff₀ hd').mpr
    linarith only [he',h1']

theorem ceilDiv_ge (a d : ℤ) (hd : 0<d) : (a:ℝ)/d ≤ (ceilDiv a d:ℝ) := by
  have h := (floor_bounds (-a) d hd).1
  simp only [Int.cast_neg,neg_div,ceilDiv] at h ⊢
  linarith

private theorem rounded_center (a b d : ℤ) (hd : 0<d) :
    L1 ((⟨(a:ℝ),(b:ℝ)⟩:ℂ)/(d:ℂ) - (⟨((a/d:ℤ):ℝ),((b/d:ℤ):ℝ)⟩:ℂ)) ≤ 2 := by
  have ha := floor_bounds a d hd
  have hb := floor_bounds b d hd
  have he : (d:ℂ) = ((d:ℝ):ℂ) := by simp
  rw [he]
  simp only [L1,Complex.sub_re,Complex.sub_im,Complex.div_ofReal_re,Complex.div_ofReal_im,
    abs_of_nonneg ha.1,abs_of_nonneg hb.1]
  linarith only [ha.2,hb.2]

theorem L1_int_div (z : ℂ) (d : ℤ) (hd : 0<d) : L1 (z/(d:ℂ)) = L1 z / (d:ℝ) := by
  have he : (d:ℂ) = ((d:ℝ):ℂ) := by simp
  have hd' : (0:ℝ) < d := by exact_mod_cast hd
  rw [he]
  simp [L1,abs_div,abs_of_pos hd',add_div]

theorem divide_valid {a : Ball} {z : ℂ} (ha : Valid a z) (d : ℤ) (hd : 0<d) :
    Valid (divide a d) (z/(d:ℂ)) := by
  have hd' : (0:ℝ) < d := by exact_mod_cast hd
  have herr := (div_le_div_iff_of_pos_right hd').2 ha
  have hrnd := rounded_center a.x a.y d hd
  change L1 (center a/(d:ℂ)-center (divide a d)) ≤ 2 at hrnd
  unfold Valid
  rw [show (S:ℂ)*(z/(d:ℂ))-center (divide a d) =
    ((S:ℂ)*z-center a)/(d:ℂ) + (center a/(d:ℂ)-center (divide a d)) by ring]
  refine (L1_add _ _).trans ?_
  rw [L1_int_div _ d hd]
  simpa [divide] using add_le_add (herr.trans (ceilDiv_ge a.r d hd)) hrnd

theorem mul_valid {a b : Ball} {z w : ℂ} (ha : Valid a z) (hb : Valid b w) :
    Valid (mul a b) (z*w) := by
  let u : ℂ := (S:ℂ)*z-center a
  let v : ℂ := (S:ℂ)*w-center b
  let e : ℤ := (|a.x|+|a.y|)*b.r+(|b.x|+|b.y|)*a.r+a.r*b.r
  have hrnd := rounded_center (a.x*b.x-a.y*b.y) (a.x*b.y+a.y*b.x) S S_pos
  have he : center a * center b = (⟨(a.x*b.x-a.y*b.y:ℤ),(a.x*b.y+a.y*b.x:ℤ)⟩:ℂ) := by
    apply Complex.ext <;> simp [center,Complex.mul_re,Complex.mul_im]
  rw [←he] at hrnd
  change L1 (center a*center b/(S:ℂ)-center (mul a b)) ≤ 2 at hrnd
  have hub : L1 (center a*v+center b*u+u*v) ≤ (e:ℝ) := by
    have h1 := (L1_mul (center a) v).trans (mul_le_mul_of_nonneg_left hb (L1_nonneg _))
    have h2 := (L1_mul (center b) u).trans (mul_le_mul_of_nonneg_left ha (L1_nonneg _))
    have h3 := (L1_mul u v).trans (mul_le_mul ha hb (L1_nonneg v) ((L1_nonneg _).trans ha))
    have h4 := (L1_add _ _).trans (add_le_add ((L1_add _ _).trans (add_le_add h1 h2)) h3)
    simpa [e,L1_center] using h4
  have hS : (0:ℝ)<S := by exact_mod_cast S_pos
  have hS' : (S:ℂ) ≠ 0 := by exact_mod_cast S_pos.ne'
  unfold Valid
  rw [show (S:ℂ)*(z*w)-center (mul a b) = (center a*v+center b*u+u*v)/(S:ℂ)
      +(center a*center b/(S:ℂ)-center (mul a b)) by dsimp [u,v]; field_simp; ring]
  refine (L1_add _ _).trans ?_
  rw [L1_int_div _ S S_pos]
  have h := (div_le_div_iff_of_pos_right hS).2 hub
  simpa [mul,e] using add_le_add (h.trans (ceilDiv_ge e S S_pos)) hrnd

def one : Ball := ⟨S,0,0⟩

theorem one_valid : Valid one 1 := by
  have he : center one = (S:ℂ) := by apply Complex.ext <;> simp [center,one]
  unfold Valid
  rw [he,mul_one,sub_self,L1_zero]
  simp [one]

def rat (q : ℚ) : Ball :=
  let w := (S:ℚ)*q
  let a := ⌊w⌋
  ⟨a,0,if w=(a:ℚ) then 0 else 1⟩

theorem rat_valid (q : ℚ) : Valid (rat q) (q:ℂ) := by
  let w : ℚ := (S:ℚ)*q
  have hlo := Int.floor_le w
  have hhi := Int.lt_floor_add_one w
  have hl : (⌊w⌋:ℝ) ≤ (S:ℝ)*(q:ℝ) := by exact_mod_cast hlo
  have hu : (S:ℝ)*(q:ℝ) < (⌊w⌋:ℝ)+1 := by exact_mod_cast hhi
  simp only [Valid,L1,rat,center,Complex.sub_re,Complex.sub_im,Complex.mul_re,Complex.mul_im,
    Complex.intCast_re,Complex.intCast_im,Complex.ratCast_re,Complex.ratCast_im,
    mul_zero,zero_mul,sub_zero,add_zero,Int.cast_zero,abs_zero]
  change |(S:ℝ)*q - (⌊w⌋:ℝ)| ≤ ((if w=(⌊w⌋:ℚ) then 0 else 1 : ℤ):ℝ)
  rw [abs_of_nonneg (sub_nonneg.mpr hl)]
  split_ifs with he
  · have hr : (S:ℝ)*(q:ℝ) = (⌊w⌋:ℝ) := by exact_mod_cast he
    simp [hr]
  · simp only [Int.cast_one]
    linarith

def inflate (a : Ball) (r : ℤ) : Ball := ⟨a.x,a.y,a.r+r⟩

theorem inflate_valid {a : Ball} {z w : ℂ} (ha : Valid a z) (r : ℤ)
    (h : (S:ℝ)*L1 (w-z) ≤ (r:ℝ)) : Valid (inflate a r) w := by
  change L1 ((S:ℂ)*w-center a) ≤ ((a.r+r:ℤ):ℝ)
  have he : (S:ℂ)*w-center a = ((S:ℂ)*z-center a)+((S:ℝ):ℂ)*(w-z) := by push_cast; ring
  rw [he,Int.cast_add]
  refine (L1_add _ _).trans (add_le_add ha ?_)
  rw [L1_real_mul,abs_of_nonneg (by exact_mod_cast S_pos.le)]
  exact h

def withError (q e : ℚ) : Ball := inflate (rat q) ⌈(S:ℚ)*e⌉

theorem withError_valid (q e : ℚ) (z : ℂ) (hz : L1 (z-(q:ℂ)) ≤ (e:ℝ)) :
    Valid (withError q e) z := by
  apply inflate_valid (rat_valid q)
  refine (mul_le_mul_of_nonneg_left hz (by exact_mod_cast S_pos.le)).trans ?_
  exact_mod_cast Int.le_ceil ((S:ℚ)*e)

def powLoop (acc a : Ball) (n : ℕ) : Ball :=
  if hn : n=0 then acc else
    powLoop (if n%2=1 then mul acc a else acc) (mul a a) (n/2)
termination_by n
decreasing_by exact Nat.div_lt_self (by omega) (by decide)

theorem powLoop_valid (n : ℕ) {acc a : Ball} {u z : ℂ} (hu : Valid acc u) (ha : Valid a z) :
    Valid (powLoop acc a n) (u * z^n) := by
  induction n using Nat.strong_induction_on generalizing acc a u z with
  | h n ih =>
    rw [powLoop]
    split_ifs with hn hp
    · subst n
      simpa using hu
    · have h := ih (n/2) (Nat.div_lt_self (by omega) (by decide))
        (mul_valid hu ha) (mul_valid ha ha)
      have he : u*z^n = (u*z)*(z*z)^(n/2) := by
        rw [← pow_two,← pow_mul]
        calc u*z^n = u*z^(2*(n/2)+1) := by congr 2; omega
             _ = _ := by rw [pow_succ]; ring
      rw [he]
      exact h
    · have h := ih (n/2) (Nat.div_lt_self (by omega) (by decide)) hu (mul_valid ha ha)
      have he : u*z^n = u*(z*z)^(n/2) := by
        rw [← pow_two,← pow_mul,show 2*(n/2)=n by omega]
      rw [he]
      exact h

def powNat (a : Ball) (n : ℕ) : Ball := powLoop one a n

theorem powNat_valid {a : Ball} {z : ℂ} (ha : Valid a z) (n : ℕ) :
    Valid (powNat a n) (z^n) := by simpa [powNat] using powLoop_valid n one_valid ha
end A263979Fixed
end

/- GaussianIntervalArithmetic -/
section


namespace A263979IntervalArithmetic

open Finset

/-- A rational enclosure of log x on the dyadic unit interval. -/
def logSeries (n : ℕ) (x : ℚ) : ℚ :=
  2 * ∑ k ∈ range n, ((x-1)/(x+1))^(2*k+1) / (2*k+1)

def logError (n : ℕ) : ℚ := 2*(1/3)^(2*n+1)/(1-(1/3)^2)

theorem logSeries_enclosure (n : ℕ) (x : ℚ) (hx : 1 ≤ x) (hx' : x ≤ 2) :
    0 ≤ Real.log (x:ℝ) - (logSeries n x:ℝ) ∧
    Real.log (x:ℝ) - (logSeries n x:ℝ) ≤ (logError n:ℝ) := by
  have hxR : (1:ℝ) ≤ x := by exact_mod_cast hx
  have hxR' : (x:ℝ) ≤ 2 := by exact_mod_cast hx'
  let u : ℝ := ((x:ℝ)-1)/((x:ℝ)+1)
  have hu₀ : 0 ≤ u := by dsimp [u]; positivity
  have hu : u ≤ 1/3 := by
    dsimp [u]
    apply (div_le_iff₀ (by positivity)).mpr
    linarith
  have h₁ : u < 1 := by linarith
  have hs : (1+u)/(1-u) = (x:ℝ) := by
    dsimp [u]
    field_simp
    ring
  have hlow := Real.sum_range_le_log_div hu₀ h₁ n
  have hhigh := Real.log_div_le_sum_range_add hu₀ h₁ n
  rw [hs] at hlow hhigh
  have he : u^(2*n+1)/(1-u^2) ≤ (logError n:ℝ)/2 := by
    have hsq : u^2 ≤ (1/3:ℝ)^2 := pow_le_pow_left₀ hu₀ hu 2
    have hpos : 0 < 1-u^2 := by nlinarith only [hsq]
    simp only [logError]
    push_cast
    have hh : u^(2*n+1)/(1-u^2) ≤ (1/3:ℝ)^(2*n+1)/(1-(1/3:ℝ)^2) :=
      div_le_div₀ (by positivity) (pow_le_pow_left₀ hu₀ hu _) (by norm_num) (by linarith)
    exact hh.trans_eq (by ring)
  have hcast : (logSeries n x:ℝ) = 2 * ∑ k ∈ range n, u^(2*k+1)/(2*k+1) := by
    unfold logSeries u
    push_cast
    rfl
  rw [hcast]
  constructor <;> linarith only [hlow,hhigh,he]
end A263979IntervalArithmetic
end

/- GaussianQuadratureConstants -/
section


namespace A263979Quadrature

open Finset A263979Fixed A263979IntervalArithmetic

def atanSum (N : ℕ) (q : ℚ) : ℚ :=
  ∑ k ∈ range N, (-1)^k*q^(2*k+1)/(2*k+1)

def atanError (N : ℕ) (q : ℚ) : ℚ := q^(2*N+1)/(2*N+1)

/-- The next term bounds the absolute error for any truncation of arctan. -/
theorem atan_enclosure (N : ℕ) (q : ℚ) (h₀ : 0≤q) (h₁ : q<1) :
    |Real.arctan (q:ℝ) - (atanSum N q:ℝ)| ≤ (atanError N q:ℝ) := by
  have hx : 0≤(q:ℝ) := by exact_mod_cast h₀
  have hx' : (q:ℝ)<1 := by exact_mod_cast h₁
  let F (k : ℕ) : ℝ := (q:ℝ)^(2*k+1)/(2*(k:ℝ)+1)
  have anti : Antitone F := antitone_nat_of_succ_le (fun k => by
    apply div_le_div₀ (by positivity) (pow_le_pow_of_le_one hx hx'.le (by omega))
      (by positivity)
    push_cast
    linarith)
  have hg := summable_geometric_of_lt_one hx hx'
  have hs : Summable F := Summable.of_nonneg_of_le (fun _ => by dsimp [F]; positivity)
    (fun k => (div_le_self (by positivity) (by linarith only [Nat.cast_nonneg (α:=ℝ) k] : 1 ≤ 2*(k:ℝ)+1)).trans
      (pow_le_pow_of_le_one hx hx'.le (by omega))) hg
  have hsum : HasSum (fun k : ℕ => (-1:ℝ)^k*F k) (Real.arctan (q:ℝ)) := by
    simpa [F,mul_div_assoc] using Real.hasSum_arctan
      (x:=(q:ℝ)) (by rw [Real.norm_eq_abs,abs_of_nonneg hx]; exact hx')
  have H := alternating_series_error_bound F anti hs N
  rw [hsum.tsum_eq] at H
  simpa [atanSum,atanError,F,mul_div_assoc] using H

def atanBall (n : ℕ) : Ball := withError (atanSum 90 (n:ℚ)⁻¹) (atanError 90 (n:ℚ)⁻¹)

private theorem l1_real_sub (x : ℝ) (q : ℚ) : L1 ((x:ℂ)-(q:ℂ)) = |x-(q:ℝ)| := by
  simp [L1,Complex.sub_re,Complex.sub_im]

theorem atanBall_valid (n : ℕ) (hn : 1<n) : Valid (atanBall n) (Real.arctan (n:ℝ)⁻¹ : ℂ) := by
  apply withError_valid
  rw [l1_real_sub]
  have H := atan_enclosure 90 (n:ℚ)⁻¹ (by positivity)
    (by apply (inv_lt_one₀ (by positivity)).2; exact_mod_cast hn)
  simpa only [Rat.cast_inv,Rat.cast_natCast] using H

def piBall : Ball := add (scale (atanBall 5) 16) (scale (atanBall 239) (-4))

theorem piBall_valid : Valid piBall (Real.pi:ℂ) := by
  have H := add_valid (scale_valid (atanBall_valid 5 (by decide)) 16)
    (scale_valid (atanBall_valid 239 (by decide)) (-4))
  have hπ : 16*Real.arctan (5:ℝ)⁻¹ - 4*Real.arctan (239:ℝ)⁻¹ = Real.pi := by
    linarith only [Real.four_mul_arctan_inv_5_sub_arctan_inv_239]
  have he : Real.pi = 16*Real.arctan (5:ℝ)⁻¹ + -4*Real.arctan (239:ℝ)⁻¹ := by
    linarith only [hπ]
  have hc := congrArg Complex.ofReal he
  simp only [Complex.ofReal_add,Complex.ofReal_mul,Complex.ofReal_neg,Complex.ofReal_ofNat] at hc
  rw [hc]
  simpa only [piBall,Nat.cast_ofNat,Int.cast_ofNat,Int.cast_neg] using H

def logBall (q : ℚ) : Ball := withError (logSeries 90 q) (logError 90)

theorem logBall_valid (q : ℚ) (h₀ : 1≤q) (h₁ : q≤2) : Valid (logBall q) (Real.log (q:ℝ):ℂ) := by
  apply withError_valid
  rw [l1_real_sub]
  have H := logSeries_enclosure 90 q h₀ h₁
  rw [abs_of_nonneg H.1]
  exact H.2

/-- Form the logarithm of an entire dyadic panel midpoint from its mantissa. -/
def logMidBall (b : ℕ) (q : ℚ) : Ball := add (scale (logBall 2) b) (logBall q)

theorem logMidBall_valid (b : ℕ) (q : ℚ) (h₀ : 1≤q) (h₁ : q≤2) :
    Valid (logMidBall b q) (Real.log ((2:ℝ)^b * (q:ℝ)):ℂ) := by
  have h := add_valid (scale_valid (logBall_valid 2 (by norm_num) (by norm_num)) b)
    (logBall_valid q h₀ h₁)
  have hq : 0 < (q:ℝ) := by exact_mod_cast (lt_of_lt_of_le (by norm_num : (0:ℚ)<1) h₀)
  rw [Real.log_mul (by positivity) hq.ne',Real.log_pow]
  simpa [logMidBall] using h
end A263979Quadrature
end

/- GaussianQuadratureConstantTable -/
section


namespace A263979Quadrature

open A263979Fixed

def piLiteral : Ball := ⟨5293573149418317542298390512263429447970605940330896264040670228392,0,40⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 3000000 in
theorem piLiteral_eq : piLiteral = piBall := by decide +kernel

theorem piLiteral_valid : Valid piLiteral (Real.pi:ℂ) := piLiteral_eq ▸ piBall_valid

def mantissa : Fin 9 → ℚ := ![2,17/16,19/16,21/16,23/16,25/16,27/16,29/16,31/16]

def logLiteral : Fin 9 → Ball := ![
  ⟨1167950688773872517954935089893261764285717328480531383045641523573,0,2⟩,
  ⟨102152285680453781289742197265004788081675664797197437885304295920,0,2⟩,
  ⟨289567110092429215761854265849342156048675887516962258531885174765,0,2⟩,
  ⟨458207404152443623006211256187349915550123679181971576719354400195,0,2⟩,
  ⟨611494547192584160660058210699448679788589530555606464928395372420,0,2⟩,
  ⟨751992280318710884182706556639528595491493545872788882629047756414,0,2⟩,
  ⟨881671378098611266924996631881649878330863039695390508369387796213,0,2⟩,
  ⟨1002079494214140419221133441572599248672408461139063827327298576521,0,2⟩,
  ⟨1114454237941838747637655617308929838116880763897668631350931393379,0,2⟩]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 5000000 in
theorem logLiteral_eq : ∀ i : Fin 9, logLiteral i = logBall (mantissa i) := by decide +kernel
end A263979Quadrature
end

/- GaussianElementaryBalls -/
section


namespace A263979Fixed

open Complex Finset

def oneBall : Ball := ⟨S,0,0⟩

theorem oneBall_valid : Valid oneBall 1 := by
  simp [Valid, L1, oneBall, center,Complex.sub_re,Complex.sub_im]

def expPartial (a : Ball) : ℕ → Ball × Ball
  | 0 => (oneBall,oneBall)
  | n+1 =>
    let old := expPartial a n
    let term := divide (mul old.1 a) ((n:ℤ)+1)
    (term,add old.2 term)

private theorem expPartial_valid {a : Ball} {z : ℂ} (ha : Valid a z) (n : ℕ) :
    Valid (expPartial a n).1 (z^n/n.factorial) ∧
    Valid (expPartial a n).2 (∑ k ∈ range (n+1), z^k/k.factorial) := by
  induction n with
  | zero => simpa [expPartial] using And.intro oneBall_valid oneBall_valid
  | succ n ih =>
    dsimp only [expPartial]
    have ht := divide_valid (mul_valid ih.1 ha) ((n:ℤ)+1) (by positivity)
    have he : (z^n/n.factorial)*z/((n:ℂ)+1) = z^(n+1)/(n+1).factorial := by
      push_cast
      rw [Nat.factorial_succ,Nat.cast_mul,Nat.cast_succ,pow_succ]
      field_simp
    push_cast at ht
    rw [he] at ht
    exact ⟨ht, by rw [sum_range_succ]; exact add_valid ih.2 ht⟩

/-- The checked remainder fits in one final radius unit at precision 2^-220. -/
theorem exp_tail_unit {z : ℂ} (hz : L1 z ≤ 1) :
    L1 (Complex.exp z - ∑ k ∈ range 66,z^k/k.factorial) ≤ (S:ℝ)⁻¹ := by
  have hzn : ‖z‖ ≤ 1 := (Complex.norm_le_abs_re_add_abs_im z).trans hz
  have he := Complex.exp_bound hzn (n:=66) (by decide)
  let w := Complex.exp z - ∑ k ∈ range 66,z^k/k.factorial
  have hw : L1 w ≤ 2*‖w‖ := by
    have hr := Complex.abs_re_le_norm w
    have hi := Complex.abs_im_le_norm w
    unfold L1
    linarith only [hr,hi]
  have hp : ‖z‖^(66:ℕ) ≤ 1 := pow_le_one₀ (norm_nonneg _) hzn
  refine hw.trans ?_
  change ‖w‖ ≤ _ at he
  let K : ℝ := 67*((Nat.factorial 66:ℝ)*66)⁻¹
  change ‖w‖ ≤ ‖z‖^(66:ℕ)*K at he
  have hK : 0≤K := by dsimp [K]; positivity
  calc
    _ ≤ 2*(‖z‖^(66:ℕ)*K) := mul_le_mul_of_nonneg_left he (by norm_num)
    _ ≤ 2*K := mul_le_mul_of_nonneg_left
      (by simpa only [one_mul] using mul_le_mul_of_nonneg_right hp hK) (by norm_num)
    _ ≤ _ := by norm_num [K, S, Nat.factorial]

def expSmallBall (a : Ball) : Ball := inflate (expPartial a 65).2 1

private theorem L1_le_one_of_test {a : Ball} {z : ℂ} (ha : Valid a z)
    (ht : |a.x|+|a.y|+a.r≤S) : L1 z≤1 := by
  have hS : 0<(S:ℝ) := by exact_mod_cast S_pos
  have hh := (L1_add ((S:ℂ)*z-center a) (center a)).trans (add_le_add ha le_rfl)
  rw [sub_add_cancel,L1_center] at hh
  have hc : L1 ((S:ℂ)*z) = (S:ℝ)*L1 z := by
    rw [show (S:ℂ) = ((S:ℝ):ℂ) by simp,L1_real_mul,abs_of_pos hS]
  rw [hc] at hh
  have ht' : (((|a.x|+|a.y|+a.r:ℤ):ℝ)) ≤ (S:ℝ) := by exact_mod_cast ht
  push_cast at ht' hh
  exact (le_of_mul_le_mul_left (show (S:ℝ)*L1 z ≤ (S:ℝ)*1 by linarith only [hh,ht']) hS)

theorem expSmallBall_valid {a : Ball} {z : ℂ} (ha : Valid a z)
    (ht : |a.x|+|a.y|+a.r≤S) : Valid (expSmallBall a) (Complex.exp z) := by
  have hp := (expPartial_valid ha 65).2
  have htail := exp_tail_unit (L1_le_one_of_test ha ht)
  have hS : 0<(S:ℝ) := by exact_mod_cast S_pos
  have hh := (mul_le_mul_of_nonneg_left htail hS.le).trans_eq (mul_inv_cancel₀ hS.ne')
  exact inflate_valid hp 1 (by rw [Int.cast_one]; exact hh)

/-- The integer square root of the scaled downward rational quotient. -/
def invSqrtBall (q : ℚ) : Ball := ⟨(⌊(S:ℚ)^2/q⌋.toNat.sqrt:ℕ),0,1⟩

theorem invSqrtBall_valid (q : ℚ) (hq : 0<q) :
    Valid (invSqrtBall q) ((Real.sqrt (q:ℝ))⁻¹:ℝ) := by
  let v : ℚ := (S:ℚ)^2/q
  let k := (⌊v⌋:ℤ).toNat
  let m := k.sqrt
  let x : ℝ := (S:ℝ)/(Real.sqrt (q:ℝ))
  have hqR : (0:ℝ)<q := by exact_mod_cast hq
  have hS : (0:ℝ)<S := by exact_mod_cast S_pos
  have hv : 0≤v := by dsimp [v]; positivity
  have hk : (k:ℤ)=⌊v⌋ := Int.toNat_of_nonneg (Int.floor_nonneg.mpr hv)
  have hl : (k:ℝ) ≤ (S:ℝ)^2/(q:ℝ) := by
    have hh : (k:ℚ)≤v := by rw [←Int.cast_natCast,hk]; exact Int.floor_le _
    exact_mod_cast hh
  have hu : (S:ℝ)^2/(q:ℝ) < (k:ℝ)+1 := by
    have hh : v<(k:ℚ)+1 := by rw [←Int.cast_natCast,hk]; exact Int.lt_floor_add_one _
    exact_mod_cast hh
  have hm : (m:ℝ)^2≤k := by exact_mod_cast Nat.sqrt_le' k
  have hm' : (k:ℝ)+1≤((m:ℝ)+1)^2 := by
    exact_mod_cast (Nat.succ_le_of_lt (Nat.lt_succ_sqrt' k))
  have hx : 0≤x := by dsimp [x]; positivity
  have he : x^2=(S:ℝ)^2/q := by dsimp [x]; rw [div_pow,Real.sq_sqrt hqR.le]
  have h₁ : (m:ℝ)≤x := (sq_le_sq₀ (by positivity) hx).mp (he ▸ hm.trans hl)
  have h₂ : x≤(m:ℝ)+1 := (sq_le_sq₀ hx (by positivity)).mp (he ▸ hu.le.trans hm')
  change Valid ⟨(m:ℤ),0,1⟩ ((Real.sqrt (q:ℝ))⁻¹:ℝ)
  simp only [Valid,L1,center,Complex.mul_re,Complex.mul_im,Complex.intCast_re,
    Complex.intCast_im,Complex.ofReal_re,Complex.ofReal_im,mul_zero,zero_mul,sub_zero,
    add_zero,Complex.sub_re,Complex.sub_im,Int.cast_natCast,Int.cast_zero,Int.cast_one,abs_zero]
  change |x-(m:ℝ)| ≤ 1
  rw [abs_of_nonneg (sub_nonneg.mpr h₁)]
  linarith only [h₂]
end A263979Fixed
end

/- GaussianQuadratureCenter -/
section


namespace A263979Fixed

open A263979Quadrature Complex

/-- Rotate a real ball by i; projecting away its imaginary center preserves validity. -/
def imaginaryAxis (a : Ball) : Ball := ⟨0,a.x,a.r⟩

theorem imaginaryAxis_valid {a : Ball} {x : ℝ} (ha : Valid a (x:ℂ)) :
    Valid (imaginaryAxis a) (I*x) := by
  unfold Valid L1 at *
  simp only [imaginaryAxis,center,Complex.sub_re,Complex.sub_im,Complex.mul_re,
    Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im,Complex.intCast_re,Complex.intCast_im,
    Complex.I_re,Complex.I_im,zero_mul,mul_zero,one_mul,add_zero,zero_add,
    sub_zero,zero_sub,Int.cast_zero,abs_zero,abs_neg] at *
  exact (le_add_of_nonneg_right (abs_nonneg _)).trans ha

def phaseArgument (t : ℚ) (logC : Ball) : Ball := imaginaryAxis (divide (mul (rat t) logC) 128)

def squareLoop (a : Ball) : ℕ → Ball
  | 0 => a
  | k+1 => let x := squareLoop a k; mul x x

theorem squareLoop_valid {a : Ball} {z : ℂ} (ha : Valid a z) (k : ℕ) :
    Valid (squareLoop a k) (z^(2^k:ℕ)) := by
  induction k with
  | zero => simpa [squareLoop] using ha
  | succ k ih =>
    simpa only [squareLoop,pow_succ 2 k,pow_mul,pow_two] using mul_valid ih ih

def phaseBall (t : ℚ) (logC : Ball) : Ball := squareLoop (expSmallBall (phaseArgument t logC)) 7

def phaseTest (t : ℚ) (logC : Ball) : Prop :=
  let a := phaseArgument t logC
  |a.x|+|a.y|+a.r≤S

instance (t : ℚ) (logC : Ball) : Decidable (phaseTest t logC) := by
  unfold phaseTest
  infer_instance

theorem phaseBall_valid (t : ℚ) (logC : Ball) (x : ℝ) (hlog : Valid logC (x:ℂ))
    (ht : phaseTest t logC) : Valid (phaseBall t logC) (exp (I*(t:ℂ)*x)) := by
  have H := divide_valid (mul_valid (rat_valid t) hlog) 128 (by decide)
  have H' : Valid (divide (mul (rat t) logC) 128) ((((t:ℝ)*x/128:ℝ):ℂ)) := by
    simpa only [Complex.ofReal_div,Complex.ofReal_mul,Complex.ofReal_ofNat,Complex.ofReal_ratCast,
      Int.cast_ofNat] using H
  have hh := squareLoop_valid (expSmallBall_valid (imaginaryAxis_valid H') ht) 7
  change Valid (phaseBall t logC) ((exp _)^128) at hh
  rw [← Complex.exp_nat_mul] at hh
  convert! hh using 1
  push_cast
  congr 1
  ring

def decayUnit : Ball := expSmallBall (divide (neg piLiteral) 16)

theorem decayUnit_valid : Valid decayUnit (exp (-(Real.pi:ℂ)/16)) := by
  apply expSmallBall_valid
  · simpa only [Int.cast_ofNat] using divide_valid (neg_valid piLiteral_valid) 16 (by decide)
  · decide +kernel

/-- Cached decay base obtained by 65 exponential Taylor terms. -/
def decayUnitLiteral : Ball :=
  ⟨1384603815228745406453186750006690584349389574154019456037190054098,0,205⟩

set_option maxRecDepth 6000 in
theorem decayUnitLiteral_eq : decayUnitLiteral = decayUnit := by decide +kernel

theorem decayUnitLiteral_valid : Valid decayUnitLiteral (exp (-(Real.pi:ℂ)/16)) :=
  decayUnitLiteral_eq ▸ decayUnit_valid

private theorem positive_cpow (c t : ℝ) (hc : 0<c) (j : ℕ) :
    (c:ℂ)^(⟨(2*j:ℕ)-1/2,t⟩:ℂ) =
      exp (I*(t:ℂ)*Real.log c) * ((c:ℂ)^(2*j) * ((Real.sqrt c:ℂ)⁻¹)) := by
  have hn : (c:ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hc.ne'
  have he : (⟨(2*j:ℕ)-1/2,t⟩:ℂ) =
      ((((2*j:ℕ):ℝ)-1/2:ℝ):ℂ)+(t:ℂ)*I := by apply Complex.ext <;> simp
  rw [he,Complex.cpow_add _ _ hn,←Complex.ofReal_cpow hc.le,Real.rpow_sub hc,
    Real.rpow_natCast,←Real.sqrt_eq_rpow,Complex.ofReal_div,Complex.ofReal_pow,
    Complex.cpow_def_of_ne_zero hn,←Complex.ofReal_log hc.le]
  have H : (Real.log c:ℂ)*((t:ℂ)*I) = I*t*Real.log c := by ring
  rw [H]
  ring

/-- m is the integer 16 times the panel midpoint, so m*n is the exponent used for decay. -/
def v0Ball (j n : ℕ) (c t : ℚ) (m : ℕ) (logC : Ball) : Ball :=
  let center := mul (phaseBall t logC) (mul (rat (c^(2*j))) (invSqrtBall c))
  mul center (powNat decayUnitLiteral (m*n))

theorem v0Ball_valid (j n : ℕ) (c t : ℚ) (m : ℕ) (logC : Ball) (hc : 0<c)
    (hm : (m:ℚ) = 16*c) (hlog : Valid logC (Real.log (c:ℝ):ℂ))
    (ht : phaseTest t logC) :
    Valid (v0Ball j n c t m logC)
      ((c:ℂ)^(⟨(2*j:ℕ)-1/2,(t:ℝ)⟩:ℂ) * exp (-(Real.pi:ℂ)*n*c)) := by
  have phase := phaseBall_valid t logC _ hlog ht
  have size := mul_valid (rat_valid (c^(2*j))) (invSqrtBall_valid c hc)
  have full := mul_valid (mul_valid phase size) (powNat_valid decayUnitLiteral_valid (m*n))
  have hm' : (m:ℂ)=16*(c:ℂ) := by exact_mod_cast hm
  have he : (exp (-(Real.pi:ℂ)/16))^(m*n) = exp (-(Real.pi:ℂ)*n*c) := by
    rw [← Complex.exp_nat_mul]
    push_cast
    rw [hm']
    congr 1
    ring
  rw [he] at full
  have hcp := positive_cpow (c:ℝ) (t:ℝ) (by exact_mod_cast hc) j
  simp only [Complex.ofReal_ratCast] at hcp
  rw [hcp]
  simpa only [v0Ball,Rat.cast_pow,Complex.ofReal_inv] using full
end A263979Fixed
end

/- GaussianQuadraturePanels -/
section


namespace A263979Quadrature

open Finset MeasureTheory
open scoped Interval

/-- Eight equal panels on each octave [2^b, 2^(b+1)]. -/
def panelLower (k : ℕ) : ℚ := (2:ℚ)^(k/8) * (8+(k%8:ℕ))/8

def panelHalf (k : ℕ) : ℚ := (2:ℚ)^(k/8)/16

def panelCenter (k : ℕ) : ℚ := panelLower k + panelHalf k

@[simp] theorem panelLower_zero : panelLower 0 = 1 := by norm_num [panelLower]
@[simp] theorem panelLower_48 : panelLower 48 = 64 := by norm_num [panelLower]

theorem panelHalf_pos (k : ℕ) : 0 < panelHalf k := by
  unfold panelHalf; positivity

theorem panelLower_succ (k : ℕ) :
    panelLower (k+1) = panelLower k + 2*panelHalf k := by
  unfold panelLower panelHalf
  by_cases h : k%8=7
  · rw [show (k+1)/8=k/8+1 by omega,show (k+1)%8=0 by omega,h,pow_succ]
    push_cast
    ring
  · rw [show (k+1)/8=k/8 by omega,show (k+1)%8=k%8+1 by omega]
    push_cast
    ring

theorem panelLower_strictMono : StrictMono panelLower := strictMono_nat_of_lt_succ fun k => by
  rw [panelLower_succ]; linarith [panelHalf_pos k]

theorem panel_edges (k : ℕ) :
    panelCenter k - panelHalf k = panelLower k ∧
      panelCenter k + panelHalf k = panelLower (k+1) := by
  rw [panelCenter,panelLower_succ]
  constructor <;> ring

theorem panel_bounds (k : ℕ) (hk : k<48) :
    1 ≤ panelCenter k ∧ panelCenter k ≤ 64 ∧ 0 < panelHalf k ∧
      17*panelHalf k ≤ panelCenter k := by
  have hlo : 1 ≤ panelLower k := panelLower_zero ▸ panelLower_strictMono.monotone k.zero_le
  have hhi : panelLower (k+1) ≤ 64 := panelLower_48 ▸ panelLower_strictMono.monotone (by omega)
  have hh := panelHalf_pos k
  refine ⟨by dsimp [panelCenter]; linarith, by linarith [(panel_edges k).2], hh, ?_⟩
  unfold panelCenter panelLower panelHalf
  have hpow : (0:ℚ) ≤ 2^(k/8) := by positivity
  nlinarith only [mul_nonneg hpow (Nat.cast_nonneg (α:=ℚ) (k%8))]

theorem panelCenter_dyadic (k : ℕ) :
    panelCenter k = (2:ℚ)^(k/8)*(17+2*(k%8:ℕ))/16 := by
  unfold panelCenter panelLower panelHalf
  ring

/-- Exact natural argument of the exponential table in the numerical quadrature. -/
def panelPowerIndex (n k : ℕ) : ℕ := n*2^(k/8)*(17+2*(k%8))

theorem panelPowerIndex_cast (n k : ℕ) :
    (panelPowerIndex n k : ℚ) = 16*(n:ℚ)*panelCenter k := by
  rw [panelCenter_dyadic]
  unfold panelPowerIndex
  push_cast; ring

/-- The script retains a panel precisely when its lower endpoint is below 64/n. -/
def activePanels (n : ℕ) : Finset ℕ := (range 48).filter (fun k => (n:ℚ)*panelLower k < 64)

def panelStop (n : ℕ) : ℕ := (activePanels n).card

theorem panelStop_le (n : ℕ) : panelStop n ≤ 48 := by
  simpa [panelStop,activePanels] using (Finset.card_filter_le (s := range 48)
    (p := fun k => (n:ℚ)*panelLower k<64))

theorem activePanels_eq_range (n : ℕ) : activePanels n = range (panelStop n) := by
  have down {k i : ℕ} (hk : k ∈ activePanels n) (hi : i ≤ k) : i ∈ activePanels n := by
    rcases mem_filter.mp hk with ⟨hk₁,hk₂⟩
    exact mem_filter.mpr ⟨mem_range.mpr (hi.trans_lt (mem_range.mp hk₁)),
      (mul_le_mul_of_nonneg_left (panelLower_strictMono.monotone hi) (Nat.cast_nonneg n)).trans_lt hk₂⟩
  ext k
  rw [mem_range]
  constructor
  · intro hk
    have hsub : range (k+1) ⊆ activePanels n := fun i hi =>
      down hk (by simpa only [mem_range,Nat.lt_succ_iff] using hi)
    simpa [panelStop] using (Finset.card_le_card hsub)
  · intro hk
    by_contra hn
    have hsub : activePanels n ⊆ range k := fun i hi =>
      mem_range.mpr (lt_of_not_ge fun hki => hn (down hi hki))
    have hcard := Finset.card_le_card hsub
    simp only [card_range] at hcard
    exact hk.not_ge hcard

theorem panelStop_threshold (n : ℕ) (hn : 1≤n) :
    64 ≤ (n:ℚ)*panelLower (panelStop n) := by
  have hs := panelStop_le n
  rcases lt_or_eq_of_le hs with h | h
  · by_contra! hf
    have hm : panelStop n ∈ activePanels n := mem_filter.mpr ⟨mem_range.mpr h,hf⟩
    simp [activePanels_eq_range] at hm
  · rw [h,panelLower_48]
    have hn' : (1:ℚ) ≤ (n:ℚ) := by exact_mod_cast hn
    linarith only [hn']

theorem sum_active_widths (n : ℕ) :
    ∑ k ∈ activePanels n, 2*panelHalf k = panelLower (panelStop n)-1 := by
  have h (i : ℕ) : ∑ k ∈ range i, 2*panelHalf k = panelLower i-1 := by
    induction i with
    | zero => simp
    | succ i ih => rw [sum_range_succ,ih,panelLower_succ]; ring
  rw [activePanels_eq_range]
  exact h _

theorem sum_active_widths_le (n : ℕ) : ∑ k ∈ activePanels n, 2*panelHalf k ≤ 63 := by
  have h := panelLower_strictMono.monotone (panelStop_le n)
  rw [panelLower_48] at h
  rw [sum_active_widths]
  linarith

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem integral_activePanels (n : ℕ) (f : ℝ → E)
    (hf : ∀ k < 48, IntervalIntegrable f volume (panelLower k:ℝ) (panelLower (k+1):ℝ)) :
    ∑ k ∈ activePanels n, (∫ x in (panelLower k:ℝ)..(panelLower (k+1):ℝ), f x) =
      ∫ x in (1:ℝ)..(panelLower (panelStop n):ℝ), f x := by
  rw [activePanels_eq_range]
  simpa only [panelLower_zero,Rat.cast_one] using
    (intervalIntegral.sum_integral_adjacent_intervals (a := fun k => (panelLower k:ℝ))
      (fun k hk => hf k (hk.trans_le (panelStop_le n))))

theorem integral_activePanels_of_continuousOn (n : ℕ) (f : ℝ → E)
    (hf : ContinuousOn f (Set.Icc 1 64)) :
    ∑ k ∈ activePanels n, (∫ x in (panelLower k:ℝ)..(panelLower (k+1):ℝ), f x) =
      ∫ x in (1:ℝ)..(panelLower (panelStop n):ℝ), f x := by
  apply integral_activePanels
  intro k hk
  have hlo : (1:ℚ) ≤ panelLower k := panelLower_zero ▸ panelLower_strictMono.monotone k.zero_le
  have hhi : panelLower (k+1) ≤ (64:ℚ) := panelLower_48 ▸ panelLower_strictMono.monotone (by omega)
  have hab : panelLower k ≤ panelLower (k+1) := panelLower_strictMono.monotone k.le_succ
  apply ContinuousOn.intervalIntegrable_of_Icc (by exact_mod_cast hab)
  exact hf.mono (Set.Icc_subset_Icc (by exact_mod_cast hlo) (by exact_mod_cast hhi))
end A263979Quadrature
end

/- GaussianQuadratureBound -/
section


namespace A263979Quadrature

open Complex Metric Set MeasureTheory Finset
open scoped Interval

noncomputable def coeff (f : ℂ → ℂ) (k : ℕ) : ℂ :=
  iteratedDeriv k f 0 / (k.factorial:ℂ)

noncomputable def poly (f : ℂ → ℂ) (d : ℕ) (v : ℂ) : ℂ :=
  ∑ k ∈ range (d+1), coeff f k * v^k

theorem error_point (f : ℂ → ℂ) (hf : DiffContOnCl ℂ f (ball 0 8))
    (M : ℝ) (hM : 0 ≤ M) (hb : ∀ z ∈ sphere (0:ℂ) 8, ‖f z‖ ≤ M)
    (d : ℕ) (v : ℂ) (hv : ‖v‖ ≤ 1) :
    ‖f v - poly f d v‖ ≤ M/(7*8^d) := by
  let a (k : ℕ) := coeff f k * v^k
  have hsum : HasSum a (f v) := by
    have hs := Complex.hasSum_taylorSeries_on_ball hf.differentiableOn
      (show v ∈ ball (0:ℂ) 8 by simpa using (by linarith : ‖v‖ < 8))
    simpa [a,coeff,smul_eq_mul,div_eq_mul_inv,mul_comm,mul_left_comm,mul_assoc] using hs
  have hcoef (k : ℕ) : ‖coeff f k‖ ≤ M/8^k := by
    have h := Complex.norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le k
      (by norm_num : 0<(8:ℝ)) hf hb
    rw [coeff,norm_div,Complex.norm_natCast]
    apply (div_le_iff₀ (by positivity : (0:ℝ)<k.factorial)).mpr
    calc _ ≤ _ := h
         _ = _ := by ring
  have hbound (k : ℕ) : ‖a k‖ ≤ M*(1/8:ℝ)^k := by
    dsimp only [a]
    rw [norm_mul,norm_pow,one_div,inv_pow,← div_eq_mul_inv]
    simpa using mul_le_mul (hcoef k) (pow_le_pow_left₀ (norm_nonneg _) hv k)
      (by positivity) (by positivity : 0 ≤ M/8^k)
  let C := M * (1/8:ℝ)^(d+1)
  have hg := (summable_geometric_of_lt_one (by norm_num : (0:ℝ)≤1/8)
    (by norm_num : (1/8:ℝ)<1)).mul_left C
  have hdom (k : ℕ) : ‖a (k+(d+1))‖ ≤ C*(1/8:ℝ)^k := by
    simpa [C,pow_add,mul_comm,mul_left_comm,mul_assoc] using hbound (k+(d+1))
  have hs := Summable.of_nonneg_of_le (fun k => norm_nonneg _) hdom hg
  have hsplit := hsum.summable.sum_add_tsum_nat_add (d+1)
  rw [hsum.tsum_eq] at hsplit
  have he : f v - poly f d v = ∑' k : ℕ, a (k+(d+1)) := by
    change f v - ∑ k ∈ range (d+1), a k = _
    rw [← hsplit]
    abel
  rw [he]
  calc
    _ ≤ ∑' k : ℕ, ‖a (k+(d+1))‖ := norm_tsum_le_tsum_norm hs
    _ ≤ ∑' k : ℕ, C*(1/8:ℝ)^k := hs.tsum_le_tsum hdom hg
    _ = M/(7*8^d) := by
      rw [tsum_mul_left,tsum_geometric_of_lt_one (by norm_num) (by norm_num)]
      dsimp [C]
      rw [pow_succ,one_div,inv_pow]
      ring

noncomputable def panel (a : ℕ → ℂ) (d : ℕ) : ℂ :=
  ∑ k ∈ range (d+1), if Even k then 2 * a k / (k+1:ℕ) else 0

private theorem integral_power (k : ℕ) :
    (∫ x in (-1:ℝ)..1, (x:ℂ)^k) = if Even k then (2:ℂ)/(k+1:ℕ) else 0 := by
  simp_rw [← Complex.ofReal_pow]
  rw [intervalIntegral.integral_ofReal,integral_pow]
  by_cases he : Even k
  · simp [he,pow_succ,he.neg_one_pow]; ring
  · have ho := Nat.not_even_iff_odd.mp he
    simp [he,pow_succ,ho.neg_one_pow]

theorem integral_poly (f : ℂ → ℂ) (d : ℕ) :
    (∫ x in (-1:ℝ)..1, poly f d x) = panel (coeff f) d := by
  unfold poly panel
  rw [intervalIntegral.integral_finsetSum]
  · apply sum_congr rfl
    intro k _
    rw [intervalIntegral.integral_const_mul,integral_power]
    split_ifs <;> ring
  · intro k _
    apply Continuous.intervalIntegrable
    fun_prop

theorem error_panel (f : ℂ → ℂ) (hf : DiffContOnCl ℂ f (ball 0 8))
    (M : ℝ) (hM : 0 ≤ M) (hb : ∀ z ∈ sphere (0:ℂ) 8, ‖f z‖ ≤ M)
    (d : ℕ) (h : ℝ) (hh : 0 ≤ h) :
    ‖(h:ℂ)*(∫ x in (-1:ℝ)..1, f x) - (h:ℂ)*panel (coeff f) d‖ ≤
      2*h*M/(7*8^d) := by
  have hfi : IntervalIntegrable (fun x : ℝ => f x) volume (-1) 1 := by
    apply ContinuousOn.intervalIntegrable
    apply hf.continuousOn_ball.comp continuous_ofReal.continuousOn
    intro x hx
    rw [Set.uIcc_of_le (by norm_num : (-1:ℝ)≤1)] at hx
    simpa [abs_le] using (show |x| ≤ 8 from
      abs_le.mpr ⟨by linarith [hx.1],by linarith [hx.2]⟩)
  have hpi : IntervalIntegrable (fun x : ℝ => poly f d x) volume (-1) 1 := by
    apply Continuous.intervalIntegrable
    unfold poly
    fun_prop
  rw [← mul_sub, ← integral_poly, ← intervalIntegral.integral_sub hfi hpi,
    norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hh]
  have hb' := intervalIntegral.norm_integral_le_of_norm_le_const
    (f:=fun x:ℝ => f x - poly f d x) (a:= -1) (b:=1)
    (C:=M/(7*8^d)) (by
      intro x hx
      rw [Set.uIoc_of_le (by norm_num : (-1:ℝ)≤1)] at hx
      apply error_point f hf M hM hb d
      rw [Complex.norm_real,Real.norm_eq_abs,abs_le]
      exact ⟨hx.1.le,hx.2⟩)
  calc _ ≤ h*(M/(7*8^d)*|1-(-1)|) := mul_le_mul_of_nonneg_left hb' hh
       _ = _ := by norm_num; ring

noncomputable def row (c h : ℝ) (s : ℂ) (n : ℕ) (v : ℂ) : ℂ :=
  ((c:ℂ)+(h:ℂ)*v)^s * Complex.exp (-(Real.pi:ℂ)*(n:ℂ)*((c:ℂ)+(h:ℂ)*v))

private theorem rectangle (c h : ℝ) (hc : 1 ≤ c) (hh : 0 ≤ h) (hr : 17*h ≤ c)
    (z : ℂ) (hz : ‖z‖ ≤ 8) :
    let w := (c:ℂ)+(h:ℂ)*z
    0 < w.re ∧ |w.im| ≤ w.re := by
  simp only [Complex.add_re,Complex.add_im,Complex.ofReal_re,Complex.ofReal_im,
    Complex.mul_re,Complex.mul_im,zero_mul,sub_zero,add_zero,zero_add]
  have hre := (abs_le.mp ((Complex.abs_re_le_norm z).trans hz)).1
  have him := (Complex.abs_im_le_norm z).trans hz
  rw [abs_mul,abs_of_nonneg hh]
  have x := mul_le_mul_of_nonneg_left hre hh
  have y := mul_le_mul_of_nonneg_left him hh
  constructor <;> linarith

private theorem arg_quarter (w : ℂ) (hw : 0 < w.re) (hi : |w.im| ≤ w.re) :
    |w.arg| ≤ Real.pi/4 := by
  have ha := abs_lt.mp (Complex.abs_arg_lt_pi_div_two_iff.mpr (Or.inl hw))
  have he := Real.arctan_tan ha.1 ha.2
  rw [Complex.tan_arg] at he
  rw [← he, abs_le, ← Real.arctan_one, ← Real.arctan_neg]
  exact ⟨Real.arctan_le_arctan_iff.mpr ((le_div_iff₀ hw).mpr (by linarith [(abs_le.mp hi).1])),
    Real.arctan_le_arctan_iff.mpr ((div_le_iff₀ hw).mpr (by linarith [(abs_le.mp hi).2]))⟩

theorem row_holomorphic (c h : ℝ) (hc : 1 ≤ c) (hh : 0 ≤ h) (hr : 17*h ≤ c)
    (s : ℂ) (n : ℕ) : DiffContOnCl ℂ (row c h s n) (ball 0 8) := by
  apply DifferentiableOn.diffContOnCl
  intro z hz
  have hc' : z ∈ closedBall (0:ℂ) 8 := closure_ball_subset_closedBall hz
  have hp := (rectangle c h hc hh hr z (by simpa using hc')).1
  apply DifferentiableAt.differentiableWithinAt
  unfold row
  apply DifferentiableAt.mul
  · exact DifferentiableAt.cpow_const (by fun_prop) (Complex.mem_slitPlane_iff.mpr (Or.inl hp))
  · fun_prop

theorem row_bound (c h : ℝ) (hc : 1 ≤ c) (hc' : c ≤ 64) (hh : 0 ≤ h) (hr : 17*h ≤ c)
    (s : ℂ) (hs₀ : 0 ≤ s.re) (hs₆ : s.re ≤ 6) (hs₂₆ : |s.im| ≤ 26)
    (n : ℕ) (z : ℂ) (hz : ‖z‖ ≤ 8) : ‖row c h s n z‖ ≤ 96^6 * 3^21 := by
  let w : ℂ := (c:ℂ)+(h:ℂ)*z
  obtain ⟨hwr,hwi⟩ := rectangle c h hc hh hr z hz
  change 0 < w.re at hwr
  change |w.im| ≤ w.re at hwi
  have harg := arg_quarter w hwr hwi
  have hnorm : ‖w‖ ≤ 96 := by
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul,Complex.norm_real,Complex.norm_real,Real.norm_eq_abs,Real.norm_eq_abs,
      abs_of_nonneg (by linarith : 0 ≤ c),abs_of_nonneg hh]
    linarith [mul_le_mul_of_nonneg_left hz hh]
  have hpow : ‖w‖^s.re ≤ (96:ℝ)^6 := by
    calc _ ≤ (96:ℝ)^s.re := Real.rpow_le_rpow (norm_nonneg _) hnorm hs₀
         _ ≤ (96:ℝ)^(6:ℝ) := Real.rpow_le_rpow_of_exponent_le (by norm_num) hs₆
         _ = _ := by norm_num
  have hphase : Real.exp (-(w.arg*s.im)) ≤ (3:ℝ)^21 := by
    have h := mul_le_mul harg hs₂₆ (abs_nonneg _) (by positivity)
    rw [← abs_mul] at h
    calc
      _ ≤ Real.exp (21:ℝ) := Real.exp_le_exp.mpr (by linarith [Real.pi_lt_d2,(abs_le.mp h).1])
      _ = (Real.exp 1)^21 := by rw [Real.exp_one_pow]; norm_num
      _ ≤ _ := pow_le_pow_left₀ (Real.exp_pos _).le Real.exp_one_lt_three.le _
  have hcp : ‖w^s‖ ≤ (96:ℝ)^6*3^21 := by
    refine (Complex.norm_cpow_le w s).trans ?_
    rw [div_eq_mul_inv,← Real.exp_neg]
    exact mul_le_mul hpow hphase (Real.exp_pos _).le (by positivity)
  have hexp : ‖Complex.exp (-(Real.pi:ℂ)*(n:ℂ)*w)‖ ≤ 1 := by
    rw [Complex.norm_exp,Real.exp_le_one_iff]
    simp only [Complex.mul_re,Complex.mul_im,Complex.neg_re,Complex.neg_im,
      Complex.ofReal_re,Complex.ofReal_im,Complex.natCast_re,Complex.natCast_im,
      zero_mul,mul_zero,neg_zero,sub_zero,zero_add]
    exact mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg
      (neg_nonpos.mpr Real.pi_pos.le) (Nat.cast_nonneg n)) hwr.le
  change ‖w^s * Complex.exp (-(Real.pi:ℂ)*(n:ℂ)*w)‖ ≤ _
  rw [norm_mul]
  simpa using mul_le_mul hcp hexp (norm_nonneg _) (by positivity : (0:ℝ) ≤ 96^6*3^21)

theorem row_panel (c h : ℝ) (hc : 1 ≤ c) (hc' : c ≤ 64) (hh : 0 ≤ h) (hr : 17*h ≤ c)
    (s : ℂ) (hs₀ : 0 ≤ s.re) (hs₆ : s.re ≤ 6) (hs₂₆ : |s.im| ≤ 26)
    (n d : ℕ) :
    ‖(h:ℂ)*(∫ x in (-1:ℝ)..1, row c h s n x) -
      (h:ℂ)*panel (coeff (row c h s n)) d‖ ≤ 2*h*(96^6*3^21)/(7*8^d) := by
  apply error_panel _ (row_holomorphic c h hc hh hr s n) _ (by positivity) _ d h hh
  intro z hz
  apply row_bound c h hc hc' hh hr s hs₀ hs₆ hs₂₆ n
  simpa using (mem_sphere_iff_norm.mp hz).le

/-- The same error on the original integration interval in the radial variable. -/
theorem physical_panel (c h : ℝ) (hc : 1 ≤ c) (hc' : c ≤ 64) (hh : 0 ≤ h)
    (hr : 17*h ≤ c) (s : ℂ) (hs₀ : 0 ≤ s.re) (hs₆ : s.re ≤ 6) (hs₂₆ : |s.im| ≤ 26)
    (n d : ℕ) :
    ‖(∫ x in c-h..c+h, (x:ℂ)^s * Complex.exp (-(Real.pi:ℂ)*n*x)) -
      (h:ℂ)*panel (coeff (row c h s n)) d‖ ≤ 2*h*(96^6*3^21)/(7*8^d) := by
  have he := intervalIntegral.smul_integral_comp_add_mul
    (fun x : ℝ => (x:ℂ)^s * Complex.exp (-(Real.pi:ℂ)*n*x)) (a:= -1) (b:= 1) h c
  simp only [Complex.real_smul,Complex.ofReal_add,Complex.ofReal_mul,mul_one,mul_neg_one,
    ← sub_eq_add_neg] at he
  rw [← he]
  exact row_panel c h hc hc' hh hr s hs₀ hs₆ hs₂₆ n d
end A263979Quadrature
end

/- GaussianQuadratureODE -/
section


namespace A263979Quadrature

open Complex Set Filter
open scoped Topology
noncomputable section

private theorem analytic_deriv {f : ℂ → ℂ} {z : ℂ} (hf : AnalyticAt ℂ f z) (k : ℕ) :
    HasDerivAt (iteratedDeriv k f) (iteratedDeriv (k+1) f z) z := by
  rw [iteratedDeriv_succ,iteratedDeriv_eq_iterate]
  exact ((hf.iterated_deriv k).differentiableAt).hasDerivAt

private theorem deriv_recurrence {U : Set ℂ} (hU : IsOpen U) {f : ℂ → ℂ}
    (hf : AnalyticOnNhd ℂ f U) (δ a b : ℂ)
    (he : ∀ z ∈ U, (1+δ*z)*deriv f z = (a-b*z)*f z) :
    ∀ (k : ℕ) (z : ℂ), z ∈ U →
      (1+δ*z)*iteratedDeriv (k+2) f z =
        (a-b*z-(k+1:ℕ)*δ)*iteratedDeriv (k+1) f z -
          (k+1:ℕ)*b*iteratedDeriv k f z := by
  have dA (z : ℂ) : HasDerivAt (fun z : ℂ => 1+δ*z) δ z := by
    simpa using ((hasDerivAt_id z).const_mul δ).const_add 1
  have dB (z : ℂ) : HasDerivAt (fun z : ℂ => a-b*z) (-b) z := by
    simpa using ((hasDerivAt_id z).const_mul b).const_sub a
  intro k
  induction k with
  | zero =>
    intro z hz
    have eqn : (fun w => (1+δ*w)*iteratedDeriv 1 f w) =ᶠ[𝓝 z] (fun w => (a-b*w)*iteratedDeriv 0 f w) := by
      filter_upwards [hU.mem_nhds hz] with w hw
      simpa only [iteratedDeriv_one,iteratedDeriv_zero] using he w hw
    have dd := ((dA z).mul (analytic_deriv (hf z hz) 1)).unique
      (((dB z).mul (analytic_deriv (hf z hz) 0)).congr_of_eventuallyEq eqn)
    norm_num only [Nat.cast_one,Nat.reduceAdd] at dd ⊢
    linear_combination dd
  | succ k ih =>
    intro z hz
    have eqn : (fun w => (1+δ*w)*iteratedDeriv (k+2) f w) =ᶠ[𝓝 z]
        (fun w => (a-b*w-(k+1:ℕ)*δ)*iteratedDeriv (k+1) f w -
          (k+1:ℕ)*b*iteratedDeriv k f w) := by
      filter_upwards [hU.mem_nhds hz] with w hw using ih w hw
    have dC := (dB z).sub_const ((k+1:ℕ)*δ)
    have dd := ((dA z).mul (analytic_deriv (hf z hz) (k+2))).unique
      (((dC.mul (analytic_deriv (hf z hz) (k+1))).sub
        ((analytic_deriv (hf z hz) k).const_mul ((k+1:ℕ)*b))).congr_of_eventuallyEq eqn)
    push_cast at dd ⊢
    linear_combination dd

/-- For a linear differential equation with affine coefficients, the second and later
Taylor coefficients have a two-term recursion. -/
theorem coeff_ode {U : Set ℂ} (hU : IsOpen U) (h₀ : (0:ℂ) ∈ U) {f : ℂ → ℂ}
    (hf : AnalyticOnNhd ℂ f U) (δ a b : ℂ)
    (he : ∀ z ∈ U, (1+δ*z)*deriv f z = (a-b*z)*f z) :
    coeff f 1 = a * coeff f 0 ∧
      ∀ k : ℕ, (k+2:ℕ)*coeff f (k+2) =
        (a-(k+1:ℕ)*δ)*coeff f (k+1) - b*coeff f k := by
  constructor
  · simpa [coeff] using he 0 h₀
  · intro k
    have hh := deriv_recurrence hU hf δ a b he k 0 h₀
    simp only [mul_zero,add_zero,sub_zero,one_mul] at hh
    simp only [coeff,Nat.factorial_succ,Nat.cast_mul,Nat.cast_add,Nat.cast_one,Nat.cast_ofNat] at *
    have hfac : (k.factorial:ℂ) ≠ 0 := by exact_mod_cast k.factorial_ne_zero
    have hs : (k:ℂ)+1 ≠ 0 := by exact_mod_cast k.succ_ne_zero
    have ht : (k:ℂ)+2 ≠ 0 := by exact_mod_cast k.succ.succ_ne_zero
    rw [hh]
    field_simp [show (k:ℂ)+1+1=(k:ℂ)+2 by ring,hfac,hs,ht]
    ring

/-- The actual midpoint panel for a Mellin atom satisfies the recurrence used
in integer quadrature. The variable is scaled to the interval [-1,1]. -/
theorem mellin_row_coeff (c h : ℝ) (hc : 0<c) (s lam : ℂ) :
    let f := fun z : ℂ => ((c:ℂ)+(h:ℂ)*z)^s * exp (-lam*((c:ℂ)+(h:ℂ)*z))
    let δ := (h:ℂ)/(c:ℂ)
    let ξ := lam*(h:ℂ)
    coeff f 0 = (c:ℂ)^s * exp (-lam*c) ∧
    coeff f 1 = (s*δ-ξ)*coeff f 0 ∧
      ∀ k : ℕ, (k+2:ℕ)*coeff f (k+2) =
        (s*δ-ξ-(k+1:ℕ)*δ)*coeff f (k+1) - (ξ*δ)*coeff f k := by
  dsimp only
  let g := fun z : ℂ => (c:ℂ)+(h:ℂ)*z
  let U := g ⁻¹' Complex.slitPlane
  have hg (z : ℂ) : AnalyticAt ℂ g z := by dsimp [g]; fun_prop
  have gd (z : ℂ) : HasDerivAt g (h:ℂ) z := by
    simpa [g] using ((hasDerivAt_id z).const_mul (h:ℂ)).const_add (c:ℂ)
  have Uopen : IsOpen U := Complex.isOpen_slitPlane.preimage (by dsimp [g]; fun_prop)
  have Uzero : (0:ℂ) ∈ U := by simpa [U,g] using hc
  let f := fun z : ℂ => (g z)^s * exp (-lam*g z)
  have hf : AnalyticOnNhd ℂ f U := by
    intro z hz
    exact ((hg z).cpow analyticAt_const hz).mul ((analyticAt_const.mul (hg z)).cexp)
  have ode (z : ℂ) (hz : z ∈ U) :
      (1+(h:ℂ)/(c:ℂ)*z)*deriv f z =
      (s*((h:ℂ)/(c:ℂ))-lam*h - lam*h*((h:ℂ)/(c:ℂ))*z)*f z := by
    have H := ((gd z).cpow_const (c:=s) hz).mul (((gd z).const_mul (-lam)).cexp)
    have H' := H.deriv
    change deriv f z = _ at H'
    rw [H',Complex.cpow_sub _ _ (Complex.slitPlane_ne_zero hz),Complex.cpow_one]
    have G : g z ≠ 0 := Complex.slitPlane_ne_zero hz
    have C : (c:ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hc.ne'
    change _ = _ * ((g z)^s * exp (-lam*g z))
    field_simp [G,C]
    dsimp only [g]
    ring
  exact ⟨by simp [coeff], coeff_ode Uopen Uzero hf _ _ _ ode⟩

theorem row_coeff (c h : ℝ) (hc : 0<c) (s : ℂ) (n : ℕ) :
    let δ := (h:ℂ)/(c:ℂ)
    let ξ := (Real.pi:ℂ)*n*h
    coeff (row c h s n) 0 = (c:ℂ)^s * exp (-(Real.pi:ℂ)*n*c) ∧
    coeff (row c h s n) 1 = (s*δ-ξ)*coeff (row c h s n) 0 ∧
      ∀ k : ℕ, (k+2:ℕ)*coeff (row c h s n) (k+2) =
        (s*δ-ξ-(k+1:ℕ)*δ)*coeff (row c h s n) (k+1) - (ξ*δ)*coeff (row c h s n) k := by
  unfold row
  simpa only [neg_mul] using mellin_row_coeff c h hc s ((Real.pi:ℂ)*n)
end
end A263979Quadrature
end

/- GaussianFixedRow -/
section


namespace A263979Fixed

open Finset A263979Quadrature

structure RowState where
  prev : Ball
  cur : Ball
  total : Ball
  linear : Ball
  deriving DecidableEq, Repr

def rowStep (delta prevmul : Ball) (k : ℕ) (st : RowState) : RowState :=
  let nxt := divide (add (mul st.linear st.cur) (mul prevmul st.prev)) (k+1)
  let total := if (k+1)%2=0 then add st.total (divide nxt (k+2)) else st.total
  ⟨st.cur,nxt,total,add st.linear (neg delta)⟩

def rowRun (v0 linear delta prevmul : Ball) : ℕ → RowState
  | 0 => ⟨rat 0,v0,v0,linear⟩
  | k+1 => rowStep delta prevmul k (rowRun v0 linear delta prevmul k)

def previous (A : ℕ → ℂ) : ℕ → ℂ
  | 0 => 0
  | k+1 => A k

noncomputable def evenSum (A : ℕ → ℂ) (k : ℕ) : ℂ :=
  ∑ i ∈ range (k+1), if Even i then A i/(i+1:ℕ) else 0

theorem evenSum_succ (A : ℕ → ℂ) (k : ℕ) :
    evenSum A (k+1) = evenSum A k +
      if (k+1)%2=0 then A (k+1)/(k+2:ℕ) else 0 := by
  simp only [evenSum,sum_range_succ (n:=k+1),Nat.even_iff]

theorem panel_eq (A : ℕ → ℂ) (k : ℕ) : panel A k = 2*evenSum A k := by
  unfold panel evenSum
  rw [mul_sum]
  apply sum_congr rfl
  intro i _
  split_ifs <;> ring

structure RowValid (A : ℕ → ℂ) (l δ : ℂ) (st : RowState) (k : ℕ) : Prop where
  prev : Valid st.prev (previous A k)
  cur : Valid st.cur (A k)
  total : Valid st.total (evenSum A k)
  linear : Valid st.linear (l-(k:ℂ)*δ)

theorem rowRun_valid (A : ℕ → ℂ) (l δ b : ℂ) (v0 linear delta prevmul : Ball)
    (hv0 : Valid v0 (A 0)) (hl : Valid linear l) (hδ : Valid delta δ) (hb : Valid prevmul b)
    (hrec : ∀ k : ℕ, (k+1:ℕ)*A (k+1) = (l-(k:ℂ)*δ)*A k + b*previous A k)
    (k : ℕ) : RowValid A l δ (rowRun v0 linear delta prevmul k) k := by
  induction k with
  | zero =>
    refine ⟨?_,hv0,?_,?_⟩
    · simpa [rowRun,previous] using rat_valid 0
    · simpa [rowRun,evenSum] using hv0
    · simpa [rowRun] using hl
  | succ k ih =>
    let st := rowRun v0 linear delta prevmul k
    let nxt := divide (add (mul st.linear st.cur) (mul prevmul st.prev)) (k+1)
    have hn : Valid nxt (A (k+1)) := by
      have h := divide_valid (add_valid (mul_valid ih.linear ih.cur) (mul_valid hb ih.prev))
        (k+1) (by positivity)
      rw [← hrec k] at h
      simpa [nxt,st,Nat.cast_succ,show (k:ℂ)+1 ≠ 0 by exact_mod_cast k.succ_ne_zero] using h
    refine ⟨ih.cur,hn,?_,?_⟩
    · change Valid (if (k+1)%2=0 then add st.total (divide nxt (k+2)) else st.total) _
      rw [evenSum_succ]
      by_cases hk : (k+1)%2=0
      · simp only [if_pos hk]
        have h := add_valid ih.total (divide_valid hn (k+2) (by positivity))
        simpa only [Nat.cast_add,Nat.cast_ofNat,Int.cast_add,Int.cast_ofNat,Int.cast_natCast]
          using h
      · simpa [hk] using ih.total
    · have h := add_valid ih.linear (neg_valid hδ)
      change Valid (add st.linear (neg delta)) (l - ((k+1:ℕ):ℂ)*δ)
      rw [Nat.cast_add_one,show l-((k:ℂ)+1)*δ = (l-(k:ℂ)*δ) + -δ by ring]
      exact h

/-- The exact fixed-point loop for one Taylor panel, with its midpoint, two ODE
coefficients and panel-width ratio as input balls. -/
theorem rowSum_valid (c h : ℝ) (hc : 0<c) (s : ℂ) (n d : ℕ)
    (v0 linear delta prevmul : Ball)
    (hv0 : Valid v0 ((c:ℂ)^s * Complex.exp (-(Real.pi:ℂ)*n*c)))
    (hδ : Valid delta ((h:ℂ)/(c:ℂ)))
    (hl : Valid linear (s*((h:ℂ)/(c:ℂ))-(Real.pi:ℂ)*n*h))
    (hb : Valid prevmul (-(((Real.pi:ℂ)*n*h)*((h:ℂ)/(c:ℂ))))) :
    Valid (rowRun v0 linear delta prevmul d).total
      (evenSum (coeff (row c h s n)) d) := by
  let A := coeff (row c h s n)
  let δ := (h:ℂ)/(c:ℂ)
  let ξ := (Real.pi:ℂ)*n*h
  obtain ⟨hzero,hone,hrec⟩ := row_coeff c h hc s n
  have hv : Valid v0 (A 0) := by simpa [A,hzero] using hv0
  have hr (k : ℕ) : (k+1:ℕ)*A (k+1) = (s*δ-ξ-(k:ℂ)*δ)*A k + (-(ξ*δ))*previous A k := by
    cases k with
    | zero => simpa [A,δ,ξ,previous] using hone
    | succ k =>
      simpa only [A,δ,ξ,previous,Nat.succ_eq_add_one,neg_mul,sub_eq_add_neg] using hrec k
  exact (rowRun_valid A (s*δ-ξ) δ (-(ξ*δ)) v0 linear delta prevmul hv hl hδ hb hr d).total

/-- Multiplying the computed even sum by the physical panel width encloses
the actual integrated Taylor polynomial in the source normalization. -/
theorem physicalRow_valid (c h : ℝ) (hc : 0<c) (s : ℂ) (n d : ℕ)
    (v0 linear delta prevmul width : Ball)
    (hv0 : Valid v0 ((c:ℂ)^s * Complex.exp (-(Real.pi:ℂ)*n*c)))
    (hδ : Valid delta ((h:ℂ)/(c:ℂ)))
    (hl : Valid linear (s*((h:ℂ)/(c:ℂ))-(Real.pi:ℂ)*n*h))
    (hb : Valid prevmul (-(((Real.pi:ℂ)*n*h)*((h:ℂ)/(c:ℂ)))))
    (hw : Valid width (2*(h:ℂ))) :
    Valid (mul width (rowRun v0 linear delta prevmul d).total)
      ((h:ℂ)*panel (coeff (row c h s n)) d) := by
  rw [panel_eq]
  simpa only [mul_assoc,mul_left_comm] using
    mul_valid hw (rowSum_valid c h hc s n d v0 linear delta prevmul hv0 hδ hl hb)
end A263979Fixed
end

/- GaussianPanelParameters -/
section


namespace A263979Quadrature

open A263979Fixed

def iBall : Ball := ⟨0,S,0⟩

theorem iBall_valid : Valid iBall Complex.I := by
  have he : (S:ℂ)*Complex.I = center iBall := by
    apply Complex.ext <;> simp [center,iBall,Complex.mul_re,Complex.mul_im]
  unfold Valid
  rw [he,sub_self,L1_zero]
  simp [iBall]

def ratioBall (c h : ℚ) : Ball := rat (h/c)
def linearBall (c h α t : ℚ) (n : ℕ) : Ball :=
  add (add (rat (α*h/c)) (mul iBall (rat (t*h/c)))) (neg (mul piLiteral (rat (n*h))))
def previousBall (c h : ℚ) (n : ℕ) : Ball :=
  neg (mul (mul piLiteral (rat (n*h))) (ratioBall c h))

def exponent (α t : ℚ) : ℂ := (α:ℂ)+Complex.I*(t:ℂ)

def panelBall (v0 : Ball) (c h α t : ℚ) (n d : ℕ) : Ball :=
  mul (rat (2*h)) (rowRun v0 (linearBall c h α t n) (ratioBall c h) (previousBall c h n) d).total

theorem panelBall_valid (v0 : Ball) (c h α t : ℚ) (hc : 0<c) (n d : ℕ)
    (hv : Valid v0 ((c:ℂ)^(exponent α t) * Complex.exp (-(Real.pi:ℂ)*n*c))) :
    Valid (panelBall v0 c h α t n d)
      ((h:ℂ)*panel (coeff (row (c:ℝ) (h:ℝ) (exponent α t) n)) d) := by
  have hd : Valid (ratioBall c h) ((h:ℂ)/(c:ℂ)) := by
    simpa [ratioBall] using rat_valid (h/c)
  have hx : Valid (mul piLiteral (rat (n*h))) ((Real.pi:ℂ)*n*(h:ℂ)) := by
    simpa only [Rat.cast_mul,Rat.cast_natCast,mul_assoc] using
      mul_valid piLiteral_valid (rat_valid ((n:ℚ)*h))
  have hl : Valid (linearBall c h α t n)
      (exponent α t*((h:ℂ)/(c:ℂ))-(Real.pi:ℂ)*n*h) := by
    have hy := add_valid (add_valid (rat_valid (α*h/c)) (mul_valid iBall_valid (rat_valid (t*h/c))))
      (neg_valid hx)
    change Valid (linearBall c h α t n) _ at hy
    rw [show exponent α t * ((h:ℂ)/c)-(Real.pi:ℂ)*n*h =
      ((α*h/c:ℚ):ℂ)+Complex.I*((t*h/c:ℚ):ℂ) + -((Real.pi:ℂ)*n*h) by
        simp only [exponent,Rat.cast_div,Rat.cast_mul]; ring]
    exact hy
  have hb := neg_valid (mul_valid hx hd)
  have hw := rat_valid (2*h)
  have hc' : 0<(c:ℝ) := by exact_mod_cast hc
  unfold panelBall
  simpa only [Complex.ofReal_ratCast] using
    (physicalRow_valid (c:ℝ) (h:ℝ) hc' (exponent α t) n d v0 (linearBall c h α t n)
      (ratioBall c h) (previousBall c h n) (rat (2*h))
      (by simpa using hv) (by simpa using hd) (by simpa using hl)
      (by simpa [previousBall] using hb) (by simpa using hw))
end A263979Quadrature
end

/- GaussianThetaGenerator -/
section


namespace A263979Hecke

open Complex
open scoped Real
noncomputable section

/-- The one-coordinate Gaussian generating function with linear parameter b. -/
def thetaLine (t b : ℂ) : ℂ := jacobiTheta₂ (-I*b) (I*t)

/-- Coupling the two coordinates through b and ib generates harmonic powers of x+iy. -/
def thetaGenerator (t b : ℂ) : ℂ := thetaLine t b * thetaLine t (I*b)

def thetaGeneratorTerm (t b : ℂ) (v : ℤ×ℤ) : ℂ :=
  Complex.exp (-(Real.pi:ℂ)*t*((v.1:ℂ)^2+(v.2:ℂ)^2) +
    2*(Real.pi:ℂ)*b*((v.1:ℂ)+I*(v.2:ℂ)))

private def lineTerm (t b : ℂ) (n : ℤ) : ℂ := jacobiTheta₂_term n (-I*b) (I*t)

private theorem term_factors (t b : ℂ) (v : ℤ×ℤ) :
    thetaGeneratorTerm t b v = lineTerm t b v.1 * lineTerm t (I*b) v.2 := by
  unfold thetaGeneratorTerm lineTerm jacobiTheta₂_term
  rw [← Complex.exp_add]
  congr 1
  ring_nf
  simp [Complex.I_sq]
  ring

private theorem im_I_mul (t : ℂ) : (I*t).im = t.re := by simp [Complex.mul_im]

private theorem line_abs (t b : ℂ) (ht : 0 < t.re) :
    Summable fun n => ‖lineTerm t b n‖ :=
  ((summable_jacobiTheta₂_term_iff _ _).mpr (by rwa [im_I_mul])).norm

theorem thetaGenerator_tsum (t b : ℂ) (ht : 0 < t.re) :
    thetaGenerator t b = ∑' v : ℤ×ℤ, thetaGeneratorTerm t b v := by
  simpa only [thetaGenerator,thetaLine,jacobiTheta₂,lineTerm,term_factors] using
    tsum_mul_tsum_of_summable_norm (line_abs t b ht) (line_abs t (I*b) ht)

private theorem theta_uniform_on_ball (t : ℂ) (ht : 0<t.re) :
    HasSumUniformlyOn (fun v b => thetaGeneratorTerm t b v) (thetaGenerator t)
      (Metric.ball 0 1) := by
  let u (n : ℤ) := Real.exp (-Real.pi * (t.re * (n:ℝ)^2 - 2*1*|(n:ℝ)|))
  have hu : Summable u := by
    simpa [u] using summable_pow_mul_jacobiTheta₂_term_bound 1 ht 0
  have hsum := hu.mul_of_nonneg hu (fun n => (Real.exp_pos _).le) (fun n => (Real.exp_pos _).le)
  have hline (b : ℂ) (hb : ‖b‖ ≤ 1) (n : ℤ) : ‖lineTerm t b n‖ ≤ u n := by
    have hh : |(-I*b).im| ≤ 1 := (Complex.abs_im_le_norm _).trans (by simpa using hb)
    simpa only [lineTerm,u,Int.cast_abs] using norm_jacobiTheta₂_term_le ht hh
      (show t.re ≤ (I*t).im by rw [im_I_mul]) n
  apply HasSumUniformlyOn.congr_right (g := fun b => ∑' v, thetaGeneratorTerm t b v)
  · apply HasSumUniformlyOn.of_norm_le_summable hsum
    intro v b hb
    have hb' : ‖b‖ ≤ 1 := by simpa [Metric.mem_ball] using (le_of_lt hb : dist b 0 ≤ 1)
    rw [term_factors,norm_mul]
    exact mul_le_mul (hline b hb' v.1) (hline (I*b) (by simpa using hb') v.2) (norm_nonneg _)
      (Real.exp_pos _).le
  · exact fun b _ => (thetaGenerator_tsum t b ht).symm

/-- Locally uniform convergence of holomorphic sums can be differentiated any
finite number of times. This needs only a bound on the original summands. -/
private theorem locally_sum_derivatives {ι : Type*} {f : ι → ℂ → ℂ} {g : ℂ → ℂ}
    {U : Set ℂ} (hU : IsOpen U) (h : HasSumLocallyUniformlyOn f g U)
    (hf : ∀ i, Differentiable ℂ (f i)) (k : ℕ) :
    HasSumLocallyUniformlyOn (fun i => iteratedDeriv k (f i)) (iteratedDeriv k g) U := by
  induction k with
  | zero => simpa using h
  | succ k ih =>
    have hd (i : ι) : Differentiable ℂ (iteratedDeriv k (f i)) :=
      ContDiff.differentiable_iteratedDeriv k ((hf i).contDiff (n := ⊤)) (by simp)
    have hs := (hasSumLocallyUniformlyOn_iff_tendstoLocallyUniformlyOn.mp ih).deriv
      (Filter.Eventually.of_forall fun S => (Differentiable.fun_sum (fun i _ => hd i)).differentiableOn) hU
    apply hasSumLocallyUniformlyOn_iff_tendstoLocallyUniformlyOn.mpr
    simp only [iteratedDeriv_succ]
    convert! hs using 1
    funext S w
    exact (deriv_fun_sum (fun i _ => hd i w)).symm

private def frequency (v : ℤ×ℤ) : ℂ := 2*(Real.pi:ℂ)*((v.1:ℂ)+I*(v.2:ℂ))

private theorem theta_term_exp (t : ℂ) (v : ℤ×ℤ) :
    (fun b => thetaGeneratorTerm t b v) =
      fun b => thetaGeneratorTerm t 0 v * Complex.exp (frequency v*b) := by
  funext b
  unfold thetaGeneratorTerm frequency
  rw [← Complex.exp_add]
  congr 1
  ring

theorem thetaGenerator_coefficient (t : ℂ) (ht : 0<t.re) (k : ℕ) :
    HasSum (fun v : ℤ×ℤ => ((2*(Real.pi:ℂ))*((v.1:ℂ)+I*(v.2:ℂ)))^k *
      thetaGeneratorTerm t 0 v) (iteratedDeriv k (thetaGenerator t) 0) := by
  have hhol (v : ℤ×ℤ) : Differentiable ℂ (fun b => thetaGeneratorTerm t b v) := by
    rw [theta_term_exp]
    fun_prop
  have h := (locally_sum_derivatives Metric.isOpen_ball
    (theta_uniform_on_ball t ht).hasSumLocallyUniformlyOn hhol k).hasSum
    (x := (0:ℂ)) (Metric.mem_ball_self (by norm_num))
  convert! h using 1
  funext v
  rw [theta_term_exp,iteratedDeriv_const_mul_field,iteratedDeriv_cexp_const_mul]
  simp [frequency,mul_comm]

/-- The harmonic polynomial of degree k in the Gaussian theta series. -/
def harmonicTheta (k : ℕ) (t : ℂ) : ℂ :=
  ∑' v : ℤ×ℤ, ((v.1:ℂ)+I*(v.2:ℂ))^k * thetaGeneratorTerm t 0 v

theorem derivative_eq_harmonicTheta (t : ℂ) (ht : 0<t.re) (k : ℕ) :
    iteratedDeriv k (thetaGenerator t) 0 = (2*(Real.pi:ℂ))^k * harmonicTheta k t := by
  rw [←(thetaGenerator_coefficient t ht k).tsum_eq,harmonicTheta,←tsum_mul_left]
  exact tsum_congr fun v => by rw [mul_pow,mul_assoc]

theorem harmonicTheta_hasSum (t : ℂ) (ht : 0 < t.re) (k : ℕ) :
    HasSum (fun v : ℤ×ℤ => ((v.1:ℂ)+I*(v.2:ℂ))^k * thetaGeneratorTerm t 0 v)
      (harmonicTheta k t) := by
  have hp : ((2*(Real.pi:ℂ))^k) ≠ 0 := pow_ne_zero _ (mul_ne_zero (by norm_num)
    (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero))
  have h := (thetaGenerator_coefficient t ht k).mul_left ((2*(Real.pi:ℂ))^k)⁻¹
  have hprod (w : ℂ) : (2*(Real.pi:ℂ)*w)^k = (2*(Real.pi:ℂ))^k*w^k := mul_pow _ _ _
  simpa only [derivative_eq_harmonicTheta t ht,hprod,←mul_assoc,inv_mul_cancel₀ hp,one_mul]
    using h

theorem harmonicTheta_abs (t : ℂ) (ht : 0 < t.re) (k : ℕ) :
    Summable fun v : ℤ×ℤ => ‖((v.1:ℂ)+I*(v.2:ℂ))^k * thetaGeneratorTerm t 0 v‖ :=
  (harmonicTheta_hasSum t ht k).summable.norm
end
end A263979Hecke
end

/- GaussianThetaDecay -/
section


namespace A263979Hecke

open Complex MeasureTheory Filter Asymptotics
open scoped Topology

noncomputable section

private def weightedTerm (k : ℕ) (v : ℤ×ℤ) (t : ℝ) : ℂ :=
  ((v.1:ℂ) + I*(v.2:ℂ))^k * thetaGeneratorTerm (t:ℂ) 0 v

private def radiusSq (v : ℤ×ℤ) : ℝ := (v.1:ℝ)^2+(v.2:ℝ)^2

private theorem norm_weightedTerm (k : ℕ) (v : ℤ×ℤ) (t : ℝ) :
    ‖weightedTerm k v t‖ = ‖((v.1:ℂ)+I*(v.2:ℂ))^k‖*Real.exp (-Real.pi*t*radiusSq v) := by
  have e : thetaGeneratorTerm (t:ℂ) 0 v = (Real.exp (-Real.pi*t*radiusSq v):ℂ) := by
    simp [thetaGeneratorTerm, radiusSq, Complex.ofReal_exp, Complex.ofReal_mul, Complex.ofReal_add,
      Complex.ofReal_neg, Complex.ofReal_pow]
  rw [weightedTerm, norm_mul, e, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]

private theorem sum_weighted (k : ℕ) (t : ℝ) (ht : 0 < t) :
    Summable fun v => ‖weightedTerm k v t‖ := harmonicTheta_abs (t:ℂ) ht k

/-- The sum of the absolute values of the degree-k harmonic Gaussian at time one. -/
def harmonicThetaMass (k : ℕ) : ℝ := ∑' v : ℤ×ℤ, ‖weightedTerm k v 1‖

/-- Absolute exponential decay for every positive harmonic degree. The origin term
vanishes, and every remaining Gaussian lattice vector has squared norm at least one. -/
theorem harmonicTheta_decay (k : ℕ) (hk : 0 < k) (t : ℝ) (ht : 1 ≤ t) :
    ‖harmonicTheta k (t:ℂ)‖ ≤ harmonicThetaMass k*Real.exp (-Real.pi*(t-1)) := by
  have hsum := sum_weighted k t (by linarith)
  have hbase := sum_weighted k 1 (by norm_num)
  have hmajor (v : ℤ×ℤ) :
      ‖weightedTerm k v t‖ ≤ ‖weightedTerm k v 1‖ * Real.exp (-Real.pi*(t-1)) := by
    by_cases hv : v.1 = 0 ∧ v.2 = 0
    · simp [weightedTerm,hv.1,hv.2,zero_pow hk.ne']
    have hp : (0:ℤ) < v.1^2+v.2^2 := by
      by_contra! H
      have h1 := sq_nonneg v.1
      have h2 := sq_nonneg v.2
      exact hv ⟨by nlinarith,by nlinarith⟩
    have hr : 1 ≤ radiusSq v := by
      dsimp [radiusSq]
      exact_mod_cast (show (1:ℤ)≤v.1^2+v.2^2 by omega)
    rw [norm_weightedTerm,norm_weightedTerm,mul_one,mul_assoc (‖_‖:ℝ) (Real.exp _) (Real.exp _),←Real.exp_add]
    apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
    apply Real.exp_le_exp.mpr
    nlinarith only [mul_nonneg (mul_nonneg Real.pi_pos.le (sub_nonneg.mpr ht)) (sub_nonneg.mpr hr)]
  calc
    ‖harmonicTheta k (t:ℂ)‖ ≤ ∑' v, ‖weightedTerm k v t‖ := norm_tsum_le_tsum_norm hsum
    _ ≤ ∑' v, ‖weightedTerm k v 1‖ * Real.exp (-Real.pi*(t-1)) :=
      hsum.tsum_le_tsum hmajor (hbase.mul_right _)
    _ = _ := tsum_mul_right

private theorem harmonicTheta_continuousOn_Ici (k : ℕ) (a : ℝ) (ha : 0 < a) :
    ContinuousOn (fun t : ℝ => harmonicTheta k (t:ℂ)) (Set.Ici a) := by
  change ContinuousOn (fun t : ℝ => ∑' v, weightedTerm k v t) _
  apply continuousOn_tsum (u := fun v => ‖weightedTerm k v a‖)
  · intro v
    unfold weightedTerm thetaGeneratorTerm
    fun_prop
  · exact sum_weighted k a ha
  · intro v t ht
    rw [norm_weightedTerm,norm_weightedTerm]
    apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
    apply Real.exp_le_exp.mpr
    have hR : 0 ≤ radiusSq v := by unfold radiusSq; positivity
    have hta : 0 ≤ t-a := sub_nonneg.mpr ht
    nlinarith only [mul_nonneg (mul_nonneg Real.pi_pos.le hta) hR]

theorem harmonicTheta_continuousOn (k : ℕ) :
    ContinuousOn (fun t : ℝ => harmonicTheta k (t:ℂ)) (Set.Ioi 0) := by
  intro t ht
  have hp : 0<t := ht
  have hnear : t/2 < t := by linarith
  exact (((harmonicTheta_continuousOn_Ici k (t/2) (by linarith)) t hnear.le).continuousAt
    (Ici_mem_nhds hnear)).continuousWithinAt
end
end A263979Hecke
end

/- GaussianCompletedGrowth -/
section


namespace A263979Hecke

open Complex MeasureTheory Real Set Filter
open scoped Topology

noncomputable section

/-- The theta series on the upper half of the Mellin integral. -/
def thetaUpper (j : ℕ) : ℝ → ℂ :=
  (Ioi (1:ℝ)).indicator (fun t => harmonicTheta (4*j) (t:ℂ))

/-- One gamma majorant gives both convergence and a uniform bound in Im w. -/
theorem mellin_thetaUpper_bound (j : ℕ) (hj : 0<j) (w : ℂ) (B : ℝ) (hB : 0 < B)
    (hw : w.re ≤ B) : MellinConvergent (thetaUpper j) w ∧
    ‖mellin (thetaUpper j) w‖ ≤ (harmonicThetaMass (4*j)*Real.exp 1)*Real.Gamma B := by
  let C := harmonicThetaMass (4*j)*Real.exp 1
  have hM : 0 ≤ harmonicThetaMass (4*j) := by unfold harmonicThetaMass; exact tsum_nonneg fun _ => norm_nonneg _
  have hC : 0 ≤ C := mul_nonneg hM (Real.exp_pos _).le
  let F (t : ℝ) := (t:ℂ)^(w-1) • thetaUpper j t
  let G (t : ℝ) := C*(Real.exp (-t)*t^(B-1))
  have hg : IntegrableOn G (Ioi 0) := (Real.GammaIntegral_convergent hB).const_mul C
  have hm : AEStronglyMeasurable F (volume.restrict (Ioi 0)) := by
    change AEStronglyMeasurable ((fun t : ℝ => (t:ℂ)^(w-1)) • thetaUpper j) _
    apply AEStronglyMeasurable.smul
    · apply ContinuousOn.aestronglyMeasurable _ measurableSet_Ioi
      apply continuousOn_of_forall_continuousAt
      intro t ht
      exact continuousAt_ofReal_cpow_const _ _ (Or.inr (ne_of_gt ht))
    · exact ((harmonicTheta_continuousOn (4*j)).aestronglyMeasurable measurableSet_Ioi).indicator measurableSet_Ioi
  have hb : ∀ᵐ t ∂volume.restrict (Ioi 0), ‖F t‖ ≤ G t := by
    filter_upwards [self_mem_ae_restrict measurableSet_Ioi] with t (ht : 0<t)
    by_cases h1 : 1<t
    · have ha := harmonicTheta_decay (4*j) (by omega) t h1.le
      have he : Real.exp (-Real.pi*(t-1)) ≤ Real.exp 1 * Real.exp (-t) := by
        rw [←Real.exp_add]
        apply Real.exp_le_exp.mpr
        nlinarith only [mul_nonneg (show 0 ≤ Real.pi-1 by linarith [Real.pi_gt_three]) (sub_nonneg.mpr h1.le)]
      have hpow := Real.rpow_le_rpow_of_exponent_le h1.le (show w.re-1 ≤ B-1 by linarith)
      simp only [F,thetaUpper,Set.indicator_of_mem (Set.mem_Ioi.mpr h1),norm_smul,
        Complex.norm_cpow_eq_rpow_re_of_pos ht, Complex.sub_re,Complex.one_re,G]
      have bound := mul_le_mul hpow (ha.trans (mul_le_mul_of_nonneg_left he hM))
        (norm_nonneg _) (Real.rpow_nonneg ht.le _)
      dsimp only [C]
      linarith only [bound]
    · simp only [F,thetaUpper,Set.indicator_of_notMem (Set.notMem_Ioi.mpr (le_of_not_gt h1)),smul_zero,norm_zero,G]
      exact mul_nonneg hC (mul_nonneg (Real.exp_pos _).le (Real.rpow_nonneg ht.le _))
  constructor
  · exact hg.mono' hm hb
  · calc ‖mellin (thetaUpper j) w‖ ≤ ∫ t in Ioi (0:ℝ), G t := norm_integral_le_of_norm_le hg hb
         _ = _ := by rw [Real.Gamma_eq_integral hB,←integral_const_mul]
end
end A263979Hecke
end

/- GaussianKnownBrackets -/
section


namespace A263979Known

open Complex Set A263979Hecke
open scoped ComplexConjugate
noncomputable section

/-- Right endpoints in thousandths, one row for each of the three angular modes. -/
def upperMillis : Fin 3 → Fin 10 → ℕ := ![
  ![7536,9949,12103,15195,16763,18555,19806,21524,23796,25106],
  ![4118,7400,11249,12785,15075,16129,19092,20439,22219,23550],
  ![1727,6448,9100,10654,13324,15752,17514,18515,20568,21742]]

def left (m : Fin 3) (i : Fin 10) : ℝ := ((upperMillis m i:ℝ)-1)/1000
def right (m : Fin 3) (i : Fin 10) : ℝ := (upperMillis m i:ℝ)/1000

/-- These are the thirty endpoint sign tests needed from a numerical certificate. -/
def SignChecks (m : Fin 3) : Prop :=
  ∀ i : Fin 10,
    (mellin (thetaUpper (m.val+1)) ((1/2:ℂ)+(left m i:ℂ)*I+(2*(m.val+1):ℕ))).re *
    (mellin (thetaUpper (m.val+1)) ((1/2:ℂ)+(right m i:ℂ)*I+(2*(m.val+1):ℕ))).re < 0
end
end A263979Known
end

/- GaussianEndpointCenter -/
section


namespace A263979Quadrature

open A263979Fixed

def heightQ (m : Fin 3) (i : Fin 10) (upper : Bool) : ℚ :=
  ((A263979Known.upperMillis m i:ℚ) - (if upper then 0 else 1))/1000

theorem heightQ_left (m : Fin 3) (i : Fin 10) :
    (heightQ m i false:ℝ) = A263979Known.left m i := by simp [heightQ,A263979Known.left]

theorem heightQ_right (m : Fin 3) (i : Fin 10) :
    (heightQ m i true:ℝ) = A263979Known.right m i := by simp [heightQ,A263979Known.right]

def logIndex (k : ℕ) : Fin 9 := ⟨k%8+1,by omega⟩

def panelLogBall (k : ℕ) : Ball :=
  add (scale (logLiteral 0) (k/8:ℕ)) (logLiteral (logIndex k))

theorem panelLogBall_valid (k : ℕ) :
    Valid (panelLogBall k) (Real.log (panelCenter k:ℝ):ℂ) := by
  have tab : ∀ i : Fin 8, mantissa i.succ = (17+2*(i.val:ℚ))/16 := by decide +kernel
  have hr : ∀ i : Fin 9, 1 ≤ mantissa i ∧ mantissa i ≤ 2 := by decide +kernel
  have hindex : mantissa (logIndex k) = (17+2*((k%8:ℕ):ℚ))/16 := tab ⟨k%8,by omega⟩
  have hcenter : panelCenter k = (2:ℚ)^(k/8)*mantissa (logIndex k) := by
    rw [panelCenter_dyadic,hindex]
    ring
  have hb : panelLogBall k = logMidBall (k/8) (mantissa (logIndex k)) := by
    unfold panelLogBall logMidBall
    rw [logLiteral_eq,logLiteral_eq,show mantissa 0=2 by decide]
  rw [hb,hcenter,Rat.cast_mul,Rat.cast_pow,Rat.cast_ofNat]
  exact logMidBall_valid _ _ (hr _).1 (hr _).2

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 10000 in
theorem endpoint_phaseTests : ∀ (m : Fin 3) (i : Fin 10) (upper : Bool) (k : Fin 48),
    phaseTest (heightQ m i upper) (panelLogBall k) := by decide +kernel

def endpointV0 (m : Fin 3) (i : Fin 10) (upper : Bool) (n k : ℕ) : Ball :=
  v0Ball (m.val+1) n (panelCenter k) (heightQ m i upper) (panelPowerIndex 1 k) (panelLogBall k)

theorem endpointV0_valid (m : Fin 3) (i : Fin 10) (upper : Bool) (n k : ℕ) (hk : k<48) :
    Valid (endpointV0 m i upper n k)
      ((panelCenter k:ℂ)^(exponent (((2*(m.val+1):ℕ):ℚ)-1/2) (heightQ m i upper)) *
        Complex.exp (-(Real.pi:ℂ)*n*(panelCenter k:ℂ))) := by
  have hc : 0<panelCenter k := lt_of_lt_of_le (by norm_num) (panel_bounds k hk).1
  have hm : (panelPowerIndex 1 k:ℚ) = 16*panelCenter k := by simpa using panelPowerIndex_cast 1 k
  have h := v0Ball_valid (m.val+1) n (panelCenter k) (heightQ m i upper) (panelPowerIndex 1 k)
    (panelLogBall k) hc hm (panelLogBall_valid k) (endpoint_phaseTests m i upper ⟨k,hk⟩)
  have hs : exponent (((2*(m.val+1):ℕ):ℚ)-1/2) (heightQ m i upper) =
      (⟨((2*(m.val+1):ℕ):ℝ)-1/2,(heightQ m i upper:ℝ)⟩:ℂ) := by
    apply Complex.ext <;> simp [exponent,Complex.mul_re,Complex.mul_im]
  rw [hs]
  exact h
end A263979Quadrature
end

/- GaussianEndpointArithmetic -/
section


namespace A263979Quadrature

open A263979Fixed Finset

def zeroBall : Ball := ⟨0,0,0⟩

theorem zeroBall_valid : Valid zeroBall 0 := by simp [Valid,zeroBall,L1,center]

def sumBallRange (f : ℕ → Ball) : ℕ → Ball
  | 0 => zeroBall
  | k+1 => add (sumBallRange f k) (f k)

theorem sumBallRange_valid (f : ℕ → Ball) (g : ℕ → ℂ) (N : ℕ)
    (hv : ∀ k<N, Valid (f k) (g k)) :
    Valid (sumBallRange f N) (∑ k ∈ range N, g k) := by
  induction N with
  | zero => simpa [sumBallRange] using zeroBall_valid
  | succ k ih =>
    rw [sum_range_succ]
    exact add_valid (ih (fun i hi => hv i (by omega))) (hv k (by omega))

def finiteWeight (m : Fin 3) : Fin 61 → ℤ :=
  (![![0,4,-16,0,64,-56,0,0,-256,324,224,0,0,-952,0,0,1024,1288,-1296,0,-896,0,0,0,0,-1716,3808,0,0,328,0,0,-4096,0,-5152,0,5184,8648,0,0,3584,-12152,0,0,0,-4536,0,0,0,9604,6864,0,-15232,9928,0,0,0,0,-1312,0,0],
    ![0,4,64,0,1024,-4216,0,0,16384,26244,-67456,0,0,-1912,0,0,262144,-253432,419904,0,-1079296,0,0,0,0,2881164,-30592,0,0,-5631352,0,0,4194304,0,-4054912,0,6718464,3703688,0,0,-17268736,14311688,0,0,0,-27661176,0,0,0,23059204,46098624,0,-489472,-38482552,0,0,0,0,-90101632,0,0],
    ![0,4,-256,0,16384,94024,0,0,-1048576,2125764,-6017536,0,0,27645128,0,0,67108864,-189180152,-136048896,0,385122304,0,0,0,0,1233565644,-1769288192,0,0,-693759032,0,0,-4294967296,0,12107529728,0,8707129344,-8200370872,0,0,-24647827456,-9140260472,0,0,0,49968208584,0,0,0,55365148804,-78948201216,0,113234444288,-173850389432,0,0,0,0,44400578048,0,0]] : Fin 3 → Fin 61 → ℤ) m

def weightTable (m : Fin 3) (n : ℕ) : ℤ := if hn : n<61 then finiteWeight m ⟨n,hn⟩ else 0

def sampleBall (m : Fin 3) (milli n k : ℕ) : Ball :=
  let t := (milli:ℚ)/1000
  let α := ((2*(m.val+1):ℕ):ℚ)-1/2
  let v0 := v0Ball (m.val+1) n (panelCenter k) t (panelPowerIndex 1 k) (panelLogBall k)
  panelBall v0 (panelCenter k) (panelHalf k) α t n 72

def endpointSum (m : Fin 3) (milli : ℕ) : Ball :=
  sumBallRange (fun n =>
    let w := weightTable m n
    if w=0 then zeroBall else scale (sumBallRange (fun k =>
      if (n:ℚ)*panelLower k<64 then sampleBall m milli n k else zeroBall) 48) w) 61

def endpointMilli (m : Fin 3) (i : Fin 10) (upper : Bool) : ℕ :=
  A263979Known.upperMillis m i - (if upper then 0 else 1)

theorem endpointMilli_cast (m : Fin 3) (i : Fin 10) (upper : Bool) :
    ((endpointMilli m i upper:ℕ):ℚ)/1000 = heightQ m i upper := by
  have h : ∀ m : Fin 3, ∀ i : Fin 10, 1 ≤ A263979Known.upperMillis m i := by decide +kernel
  cases upper <;> simp [endpointMilli,heightQ,Nat.cast_sub (h m i)]

def guardUnits : ℤ := ceilDiv S (10^29)

def positiveEndpoint (i : Fin 10) (upper : Bool) : Bool := (i.val%2==0) != upper

def endpointGuard (m : Fin 3) (i : Fin 10) (upper : Bool) : Prop :=
  let a := endpointSum m (endpointMilli m i upper)
  if positiveEndpoint i upper then a.r+guardUnits < a.x else a.r+guardUnits < -a.x
end A263979Quadrature
end

/- GaussianThetaTail -/
section


namespace A263979Hecke

open Complex Finset MeasureTheory Set
open scoped Real

def squareNorm (v : ℤ×ℤ) : ℝ := (v.1:ℝ)^2+(v.2:ℝ)^2

noncomputable def finiteTheta (j : ℕ) (cells : Finset (ℤ×ℤ)) (x : ℝ) : ℂ :=
  ∑ v ∈ cells, ((v.1:ℂ)+Complex.I*(v.2:ℂ))^(4*j) *
    (Real.exp (-Real.pi*x*squareNorm v):ℂ)

private theorem series_term_eq (x : ℝ) (v : ℤ×ℤ) :
    thetaGeneratorTerm (x:ℂ) 0 v = (Real.exp (-Real.pi*x*squareNorm v):ℂ) := by
  simp [thetaGeneratorTerm,squareNorm,Complex.ofReal_exp,Complex.ofReal_mul,Complex.ofReal_add,
    Complex.ofReal_neg,Complex.ofReal_pow]

private theorem norm_lattice_power (j : ℕ) (v : ℤ×ℤ) :
    ‖((v.1:ℂ)+Complex.I*(v.2:ℂ))^(4*j)‖ = squareNorm v ^ (2*j) := by
  rw [norm_pow,show 4*j=2*(2*j) by ring,pow_mul,Complex.sq_norm,Complex.normSq_apply]
  simp [squareNorm,Complex.add_re,Complex.add_im,Complex.mul_re,Complex.mul_im,pow_two]

private noncomputable def geomOnInt (z : ℤ) : ℝ := (1/2)^z.natAbs

private theorem geomOnInt_summable : Summable geomOnInt := by
  rw [summable_int_iff_summable_nat_and_neg]
  constructor <;> simpa [geomOnInt] using
    (summable_geometric_of_lt_one (by norm_num : 0≤(1/2:ℝ)) (by norm_num : (1/2:ℝ)<1))

private theorem geomOnInt_sum : (∑' z : ℤ, geomOnInt z) = 3 := by
  have he : Function.Even geomOnInt := by intro z; simp [geomOnInt]
  rw [tsum_int_eq_zero_add_two_mul_tsum_pnat he geomOnInt_summable]
  simp only [nsmul_eq_mul, Nat.cast_ofNat, geomOnInt, Int.natAbs_natCast]
  rw [tsum_pnat_eq_tsum_succ]
  simp_rw [pow_succ,tsum_mul_right]
  rw [tsum_geometric_of_lt_one (by norm_num : 0≤(1/2:ℝ)) (by norm_num : (1/2:ℝ)<1)]
  norm_num [geomOnInt]

private theorem geom_dom (z : ℤ) : Real.exp (-(z:ℝ)^2) ≤ geomOnInt z := by
  have hz : (z.natAbs:ℝ) ≤ (z:ℝ)^2 := by
    have hz' : z.natAbs ≤ z.natAbs^2 := by
      cases Nat.eq_zero_or_pos z.natAbs with
      | inl hz => simp [hz]
      | inr hz =>
        simpa [pow_two] using Nat.mul_le_mul_right z.natAbs (show 1≤z.natAbs by omega)
    have he : (z.natAbs:ℝ)^2 = (z:ℝ)^2 := by rw [Nat.cast_natAbs,Int.cast_abs,sq_abs]
    exact (show (z.natAbs:ℝ) ≤ (z.natAbs:ℝ)^2 by exact_mod_cast hz').trans_eq he
  calc
    _ ≤ Real.exp (-(z.natAbs:ℝ)) := Real.exp_le_exp.mpr (by linarith)
    _ = (Real.exp (-1))^z.natAbs := by rw [←Real.exp_nat_mul]; congr 1; ring
    _ ≤ _ := by
      apply pow_le_pow_left₀ (Real.exp_pos _).le
      rw [Real.exp_neg]
      exact inv_le_iff_one_le_mul₀ (Real.exp_pos _) |>.mpr (by nlinarith [Real.exp_one_gt_d9])

private theorem exp_square_sum : Summable (fun v : ℤ×ℤ => Real.exp (-squareNorm v)) ∧
    (∑' v : ℤ×ℤ, Real.exp (-squareNorm v)) ≤ 9 := by
  have hg := geomOnInt_summable
  have hp : Summable (fun v : ℤ×ℤ => geomOnInt v.1 * geomOnInt v.2) :=
    hg.mul_of_nonneg hg (fun z => by unfold geomOnInt; positivity)
      (fun z => by unfold geomOnInt; positivity)
  have hb (v : ℤ×ℤ) : Real.exp (-squareNorm v) ≤ geomOnInt v.1 * geomOnInt v.2 := by
    rw [squareNorm,neg_add,Real.exp_add]
    exact mul_le_mul (geom_dom _) (geom_dom _) (Real.exp_pos _).le
      (by unfold geomOnInt; positivity)
  have he := Summable.of_nonneg_of_le (fun v : ℤ×ℤ => (Real.exp_pos _).le) hb hp
  refine ⟨he,(he.tsum_le_tsum hb hp).trans_eq ?_⟩
  rw [hp.tsum_prod' (fun z => hg.mul_left (geomOnInt z))]
  simp_rw [tsum_mul_left,geomOnInt_sum,tsum_mul_right,geomOnInt_sum]
  norm_num

private theorem polynomial_majorant (j : ℕ) (hj : j≤3)
    {q : ℝ} (hq : 1≤q) : q^(2*j) * Real.exp (-Real.pi*q/2) ≤
      46080*Real.exp (-q) := by
  have hq0 : 0≤q := by linarith
  have hc : q^(2*j) ≤ q^6 := pow_le_pow_right₀ hq (by omega)
  have hpow := Real.pow_div_factorial_le_exp (q/2) (by positivity) 6
  have hpow' : q^6 ≤ (46080:ℝ)*Real.exp (q/2) := by
    norm_num [div_pow] at hpow ⊢
    nlinarith only [hpow]
  calc
    _ ≤ q^6 * Real.exp (-Real.pi*q/2) := mul_le_mul_of_nonneg_right hc (Real.exp_pos _).le
    _ ≤ (46080*Real.exp (q/2))*Real.exp (-Real.pi*q/2) :=
      mul_le_mul_of_nonneg_right hpow' (Real.exp_pos _).le
    _ ≤ _ := by
      rw [mul_assoc,←Real.exp_add]
      apply mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr _) (by norm_num)
      nlinarith only [mul_nonneg (show 0≤Real.pi-3 by linarith [Real.pi_gt_three]) hq0]

/-- All omitted cells can be bounded uniformly in the upper Mellin ray.
The bound is independent of the imaginary part of the evaluation point. -/
theorem theta_finite_tail (j : ℕ) (hj : j≤3) (cells : Finset (ℤ×ℤ))
    (B : ℝ) (hB : 3≤B) (hcover : ∀ v, squareNorm v≤B → v∈cells)
    (x : ℝ) (hx : 1≤x) :
    ‖harmonicTheta (4*j) (x:ℂ)-finiteTheta j cells x‖ ≤
      414720*Real.exp (-Real.pi*B/2)*Real.exp (-9*(x-1)) := by
  let F (v : ℤ×ℤ) := ((v.1:ℂ)+Complex.I*(v.2:ℂ))^(4*j) * thetaGeneratorTerm (x:ℂ) 0 v
  let C : ℝ := 46080*Real.exp (-Real.pi*B/2)*Real.exp (-9*(x-1))
  have hs := harmonicTheta_hasSum (x:ℂ) (by simp; linarith) (4*j)
  change HasSum F (harmonicTheta (4*j) (x:ℂ)) at hs
  have hf : (∑ v ∈ cells, F v) = finiteTheta j cells x := by
    unfold finiteTheta
    apply sum_congr rfl
    intro v _
    dsimp only [F]
    rw [series_term_eq]
  have ht := hs.summable.sum_add_tsum_subtype_compl cells
  rw [hs.tsum_eq,hf] at ht
  have hsplit : harmonicTheta (4*j) (x:ℂ)-finiteTheta j cells x =
      ∑' v : {v // v∉cells}, F v.1 := by rw [←ht,add_sub_cancel_left]
  have hb (v : {v // v∉cells}) : ‖F v.1‖ ≤ C*Real.exp (-squareNorm v.1) := by
    let q := squareNorm v.1
    have hq : B < q := lt_of_not_ge (fun h => v.2 (hcover v.1 h))
    have hq3 : 3 ≤ q := hB.trans hq.le
    have hq1 : 1 ≤ q := by linarith
    have hpartition : -Real.pi*x*q ≤ -Real.pi*q/2 + (-Real.pi*B/2) + -9*(x-1) := by
      have h₁ : 0 ≤ Real.pi*(q-B) := mul_nonneg Real.pi_pos.le (by linarith)
      have h₂ : 0 ≤ Real.pi*q-9 := by
        nlinarith only [mul_nonneg (show 0≤Real.pi-3 by linarith [Real.pi_gt_three])
          (show 0≤q-3 by linarith),Real.pi_gt_three,hq3]
      nlinarith only [h₁,mul_nonneg h₂ (show 0≤x-1 by linarith)]
    have hnorm : ‖F v.1‖ = q^(2*j)*Real.exp (-Real.pi*x*q) := by
      dsimp only [F]
      rw [series_term_eq,norm_mul,norm_lattice_power,Complex.norm_real,Real.norm_eq_abs,
        abs_of_pos (Real.exp_pos _)]
    rw [hnorm]
    calc
      _ ≤ q^(2*j)*Real.exp (-Real.pi*q/2+(-Real.pi*B/2)+ -9*(x-1)) :=
        mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hpartition) (by positivity)
      _ = (q^(2*j)*Real.exp (-Real.pi*q/2)) *
          (Real.exp (-Real.pi*B/2)*Real.exp (-9*(x-1))) := by
        rw [Real.exp_add,Real.exp_add]
        ring
      _ ≤ _ := by
        have hh := mul_le_mul_of_nonneg_right (polynomial_majorant j hj hq1)
          (show 0≤Real.exp (-Real.pi*B/2)*Real.exp (-9*(x-1)) by positivity)
        apply hh.trans_eq
        dsimp only [C]
        ring
  have hst : Summable fun v : {v // v∉cells} => ‖F v.1‖ := hs.summable.norm.subtype _
  have hexp : Summable fun v : {v // v∉cells} => Real.exp (-squareNorm v.1) :=
    exp_square_sum.1.subtype _
  rw [hsplit]
  calc
    _ ≤ ∑' v : {v // v∉cells}, ‖F v.1‖ := norm_tsum_le_tsum_norm hst
    _ ≤ ∑' v : {v // v∉cells}, C*Real.exp (-squareNorm v.1) :=
      hst.tsum_le_tsum hb (hexp.mul_left C)
    _ = C * (∑' v : {v // v∉cells}, Real.exp (-squareNorm v.1)) := tsum_mul_left
    _ ≤ C*9 := mul_le_mul_of_nonneg_left
      ((exp_square_sum.1.tsum_subtype_le (fun v : ℤ×ℤ => Real.exp (-squareNorm v))
        {v | v∉cells} (fun v => (Real.exp_pos _).le)).trans exp_square_sum.2)
      (by dsimp [C]; positivity)
    _ = _ := by dsimp [C]; ring

/-- Explicit error from discarding the indicated lattice cells in the upper
Mellin integral. It applies simultaneously to all three modes and ordinates. -/
theorem upper_mellin_finite_error (j : ℕ) (hj : 0<j) (hj' : j≤3)
    (cells : Finset (ℤ×ℤ)) (B : ℝ) (hB : 3≤B)
    (hcover : ∀ v, squareNorm v≤B → v∈cells) (w : ℂ) (hw : w.re≤7) :
    let finite := (Ioi (1:ℝ)).indicator (finiteTheta j cells)
    ‖mellin (thetaUpper j) w - mellin finite w‖ ≤ 138240*Real.exp (3-Real.pi*B/2) := by
  let finite := (Ioi (1:ℝ)).indicator (finiteTheta j cells)
  let E (t : ℝ) := thetaUpper j t - finite t
  let F (t : ℝ) := (t:ℂ)^(w-1) • E t
  let D : ℝ := 414720*Real.exp (3-Real.pi*B/2)
  let G (t : ℝ) := D*Real.exp (-3*t)
  have hh : IntegrableOn G (Ioi (0:ℝ)) :=
    (integrableOn_exp_mul_Ioi (by norm_num : (-3:ℝ)<0) 0).const_mul D
  have hfinite : Continuous (finiteTheta j cells) := by
    unfold finiteTheta
    unfold squareNorm
    fun_prop
  have hE : AEStronglyMeasurable E (volume.restrict (Ioi (0:ℝ))) := by
    apply AEStronglyMeasurable.sub
    · exact ((harmonicTheta_continuousOn (4*j)).aestronglyMeasurable
        measurableSet_Ioi).indicator measurableSet_Ioi
    · exact hfinite.aestronglyMeasurable.indicator measurableSet_Ioi
  have hF : AEStronglyMeasurable F (volume.restrict (Ioi (0:ℝ))) := by
    change AEStronglyMeasurable ((fun t : ℝ => (t:ℂ)^(w-1)) • E) _
    apply AEStronglyMeasurable.smul _ hE
    apply ContinuousOn.aestronglyMeasurable _ measurableSet_Ioi
    apply continuousOn_of_forall_continuousAt
    intro t ht
    exact continuousAt_ofReal_cpow_const _ _ (Or.inr (ne_of_gt ht))
  have hb : ∀ᵐ t ∂volume.restrict (Ioi (0:ℝ)), ‖F t‖ ≤ G t := by
    filter_upwards [self_mem_ae_restrict measurableSet_Ioi] with t (ht : 0<t)
    by_cases ht' : 1<t
    · have htail := theta_finite_tail j hj' cells B hB hcover t ht'.le
      have hweight : t^(w.re-1) ≤ Real.exp (6*(t-1)) := by
        refine (Real.rpow_le_rpow_of_exponent_le ht'.le (show w.re-1 ≤ 6 by linarith)).trans ?_
        rw [Real.rpow_def_of_pos ht]
        exact Real.exp_le_exp.mpr (by linarith only [Real.log_le_sub_one_of_pos ht])
      simp only [F,E,finite,thetaUpper,Set.indicator_of_mem (Set.mem_Ioi.mpr ht'),norm_smul,
        Complex.norm_cpow_eq_rpow_re_of_pos ht,Complex.sub_re,Complex.one_re]
      calc
        _ ≤ Real.exp (6*(t-1))*(414720*Real.exp (-Real.pi*B/2)*Real.exp (-9*(t-1))) :=
          mul_le_mul hweight htail (norm_nonneg _) (Real.exp_pos _).le
        _ = G t := by
          dsimp only [G,D]
          calc
            _ = 414720*Real.exp (6*(t-1)+(-Real.pi*B/2 + -9*(t-1))) := by
              rw [Real.exp_add,Real.exp_add]
              ring
            _ = _ := by
              rw [mul_assoc,←Real.exp_add]
              congr 2
              ring
    · simp only [F,E,finite,thetaUpper,Set.indicator_of_notMem (notMem_Ioi.mpr (le_of_not_gt ht')),
        sub_self,smul_zero,norm_zero]
      dsimp [G,D]
      positivity
  have hEc : MellinConvergent E w := hh.mono' hF hb
  have hend : ‖mellin E w‖ ≤ 138240*Real.exp (3-Real.pi*B/2) := by
    calc
      _ ≤ ∫ t in Ioi (0:ℝ), G t := norm_integral_le_of_norm_le hh hb
      _ = _ := by
        simp only [G,integral_const_mul,integral_exp_mul_Ioi (by norm_num : (-3:ℝ)<0),
          mul_zero,Real.exp_zero]
        dsimp [D]
        ring
  have full := (mellin_thetaUpper_bound j hj w 7 (by norm_num) hw).1
  have hsub := hasMellin_sub full hEc
  have heq : (fun x => thetaUpper j x - E x) = finite := by funext x; simp [E]
  rw [heq] at hsub
  change ‖mellin (thetaUpper j) w - mellin finite w‖ ≤ _
  rwa [hsub.2,sub_sub_cancel]

/-- Exactly the lattice points of squared norm at most B. The bounding
rectangle is only a finite enumeration device. -/
noncomputable def thetaCells (B : ℕ) : Finset (ℤ×ℤ) :=
  let side := Finset.Icc (-(B.sqrt:ℤ)) (B.sqrt:ℤ)
  (side.product side).filter fun v => v.1^2+v.2^2 ≤ (B:ℤ)

theorem thetaCells_mem (B : ℕ) (v : ℤ×ℤ) :
    v∈thetaCells B ↔ squareNorm v≤B := by
  have hc : (v.1^2+v.2^2 ≤ (B:ℤ)) ↔ squareNorm v≤B := by
    dsimp [squareNorm]
    exact_mod_cast Iff.rfl
  constructor
  · intro h
    exact hc.mp (Finset.mem_filter.mp h).2
  · intro h
    have main : v.1^2+v.2^2 ≤ (B:ℤ) := hc.mpr h
    have coord (z : ℤ) (hz : z^2 ≤ (B:ℤ)) :
        z ∈ Finset.Icc (-(B.sqrt:ℤ)) (B.sqrt:ℤ) := by
      apply Finset.mem_Icc.mpr
      have hpow : (z.natAbs:ℤ)^2=z^2 := by rw [Int.natCast_natAbs,sq_abs]
      have hs : z.natAbs≤B.sqrt := Nat.le_sqrt'.mpr (by exact_mod_cast (hpow.symm ▸ hz))
      apply abs_le.mp
      rw [Int.abs_eq_natAbs]
      exact_mod_cast hs
    apply Finset.mem_filter.mpr
    exact ⟨Finset.mem_product.mpr
      ⟨coord v.1 (by nlinarith only [main,sq_nonneg v.2]),
       coord v.2 (by nlinarith only [main,sq_nonneg v.1])⟩,main⟩

private theorem exp_neg_one_bound : Real.exp (-1) ≤ 10/27 := by
  rw [Real.exp_neg]
  apply (inv_le_iff_one_le_mul₀ (Real.exp_pos _)).mpr
  nlinarith only [Real.exp_one_gt_d9]

private theorem exp_neg_nat_bound (n : ℕ) : Real.exp (-(n:ℝ)) ≤ (10/27:ℝ)^n := by
  rw [show -(n:ℝ) = (n:ℝ)*(-1) by ring,Real.exp_nat_mul]
  exact pow_le_pow_left₀ (Real.exp_pos _).le exp_neg_one_bound _

theorem upper_mellin_error_60 (j : ℕ) (hj : 0<j) (hj' : j≤3) (w : ℂ) (hw : w.re≤7) :
    ‖mellin (thetaUpper j) w -
      mellin ((Ioi (1:ℝ)).indicator (finiteTheta j (thetaCells 60))) w‖ ≤ 1/10^31 := by
  have h := upper_mellin_finite_error j hj hj' (thetaCells 60) 60 (by norm_num)
    (fun v hv => (thetaCells_mem 60 v).mpr hv) w hw
  refine h.trans ?_
  have hex : 3-Real.pi*60/2 ≤ -(87:ℝ) := by linarith only [Real.pi_gt_three]
  calc
    _ ≤ 138240*Real.exp (-(87:ℝ)) :=
      mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hex) (by norm_num)
    _ ≤ 138240*(10/27:ℝ)^(87:ℕ) :=
      mul_le_mul_of_nonneg_left (exp_neg_nat_bound 87) (by norm_num)
    _ ≤ _ := by norm_num

/-- A single Gaussian Mellin integrand has a uniformly negligible radial tail
once the product of its lattice norm and the lower radial endpoint reaches 64. -/
theorem atom_mellin_radial_tail (n : ℕ) (hn : 0<n) (L : ℝ) (hL : 1≤L)
    (hcut : 64≤(n:ℝ)*L) (w : ℂ) (hw : w.re≤7) :
    let atom := fun x : ℝ => (x:ℂ)^(w-1) * (Real.exp (-Real.pi*(n:ℝ)*x):ℂ)
    IntegrableOn atom (Ioi L) ∧ ‖∫ x in Ioi L, atom x‖ ≤ (64:ℝ)^6*Real.exp (-192)/2 := by
  let atom := fun x : ℝ => (x:ℂ)^(w-1) * (Real.exp (-Real.pi*(n:ℝ)*x):ℂ)
  let C : ℝ := 64^6*Real.exp (-192)
  let major := fun x : ℝ => C*Real.exp (2*L)*Real.exp (-2*x)
  have hm : IntegrableOn major (Ioi L) :=
    (integrableOn_exp_mul_Ioi (by norm_num : (-2:ℝ)<0) L).const_mul _
  have hmeas : AEStronglyMeasurable atom (volume.restrict (Ioi L)) := by
    apply ContinuousOn.aestronglyMeasurable _ measurableSet_Ioi
    apply continuousOn_of_forall_continuousAt
    intro x hx
    have hx0 : 0<x := by linarith only [show L<x from hx,hL]
    exact (continuousAt_ofReal_cpow_const _ _ (Or.inr hx0.ne')).mul (by fun_prop)
  have hnon : (1:ℝ)≤n := by exact_mod_cast hn
  have hbound : ∀ᵐ x ∂volume.restrict (Ioi L), ‖atom x‖ ≤ major x := by
    filter_upwards [self_mem_ae_restrict measurableSet_Ioi] with x (hx : L<x)
    let y : ℝ := (n:ℝ)*x
    have hx1 : 1≤x := hL.trans hx.le
    have hx0 : 0<x := zero_lt_one.trans_le hx1
    have hyx : x≤y := le_mul_of_one_le_left hx0.le hnon
    have hy64 : 64≤y := by
      exact hcut.trans (mul_le_mul_of_nonneg_left hx.le (by positivity))
    have hy0 : 0<y := by linarith
    have hxexp : x^(w.re-1)≤(y/64)^((6:ℕ):ℝ)*64^6 := by
      refine (Real.rpow_le_rpow_of_exponent_le hx1 (show w.re-1≤6 by linarith)).trans ?_
      rw [Real.rpow_natCast]
      have he : x ^ (6:ℝ) = x^(6:ℕ) := Real.rpow_natCast x 6
      rw [he]
      exact (pow_le_pow_left₀ hx0.le hyx 6).trans_eq (by ring)
    have hyexp : (y/64)^((6:ℕ):ℝ) ≤ Real.exp (6*(y/64-1)) := by
      have hp : 0<y/64 := by positivity
      have hlog := Real.log_le_sub_one_of_pos hp
      rw [Real.rpow_def_of_pos hp]
      apply Real.exp_le_exp.mpr
      norm_num only [Nat.cast_ofNat]
      linarith only [hlog]
    have hdec : 6*(y/64-1)-Real.pi*y ≤ -192 + 2*L + -2*x := by
      have hπ : 0≤(Real.pi-3)*y := mul_nonneg (by linarith [Real.pi_gt_three]) hy0.le
      have hdist : x-L≤y-64 := by
        have hd := mul_nonneg (show 0≤(n:ℝ)-1 by linarith) (sub_nonneg.mpr hx.le)
        dsimp [y]
        nlinarith only [hd,hcut]
      linarith only [hπ,hdist,hy64]
    dsimp [atom,major,C]
    rw [norm_mul,Complex.norm_cpow_eq_rpow_re_of_pos hx0,Complex.sub_re,Complex.one_re,
      Complex.norm_real,Real.norm_eq_abs,abs_of_pos (Real.exp_pos _)]
    rw [show -Real.pi*(n:ℝ)*x = -Real.pi*y by dsimp [y]; ring]
    calc
      _ ≤ ((y/64)^((6:ℕ):ℝ)*64^6)*Real.exp (-Real.pi*y) :=
        mul_le_mul_of_nonneg_right hxexp (Real.exp_pos _).le
      _ ≤ (Real.exp (6*(y/64-1))*64^6)*Real.exp (-Real.pi*y) := by
        gcongr
      _ = 64^6*Real.exp (6*(y/64-1)-Real.pi*y) := by
        rw [show 6*(y/64-1)-Real.pi*y = 6*(y/64-1)+(-Real.pi*y) by ring,Real.exp_add]
        ring
      _ ≤ 64^6*Real.exp (-192 + 2*L + -2*x) :=
        mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hdec) (by norm_num)
      _ = _ := by simp_rw [Real.exp_add]; ring
  refine ⟨hm.mono' hmeas hbound, (norm_integral_le_of_norm_le hm hbound).trans_eq ?_⟩
  change (∫ x in Ioi L, (C*Real.exp (2*L))*Real.exp (-2*x)) = _
  rw [integral_const_mul,integral_exp_mul_Ioi (by norm_num : (-2:ℝ)<0)]
  have he : Real.exp (2*L)*Real.exp (-2*L)=1 := by rw [←Real.exp_add,show 2*L + -2*L=0 by ring,Real.exp_zero]
  dsimp [C] at *
  rw [show -Real.exp (-2*L)/(-2) = Real.exp (-2*L)/2 by ring]
  calc
    _ = (64:ℝ)^6*Real.exp (-192)*(Real.exp (2*L)*Real.exp (-2*L))/2 := by ring
    _ = _ := by rw [he,mul_one]
end A263979Hecke
end

/- GaussianQuadratureShells -/
section


namespace A263979Quadrature

open A263979Hecke A263979Known Finset MeasureTheory Complex Set

private def ordinateWindow : Finset ℤ :=
  (Finset.range 15).image fun i : ℕ => (i:ℤ)-7

def shellIndex (v : ℤ×ℤ) : ℕ := v.1.natAbs^2+v.2.natAbs^2

def certificateCells : Finset (ℤ×ℤ) :=
  (ordinateWindow.product ordinateWindow).filter fun v => shellIndex v ≤ 60

private theorem shellIndex_real (v : ℤ×ℤ) : (shellIndex v:ℝ) = squareNorm v := by
  unfold shellIndex squareNorm
  push_cast
  simp only [Nat.cast_natAbs,Int.cast_abs,sq_abs]

private theorem ordinateWindow_eq : ordinateWindow = Finset.Icc (-7:ℤ) 7 := by
  ext z
  simp only [ordinateWindow,Finset.mem_image,Finset.mem_range,Finset.mem_Icc]
  constructor
  · rintro ⟨a,ha,rfl⟩
    omega
  · rintro ⟨h₁,h₂⟩
    exact ⟨(z+7).toNat,by omega,by omega⟩

theorem certificateCells_eq : certificateCells = thetaCells 60 := by
  have h₁ : 7≤Nat.sqrt 60 := Nat.le_sqrt'.2 (by decide)
  have h₂ : Nat.sqrt 60<8 := Nat.sqrt_lt'.2 (by decide)
  have hs : Nat.sqrt 60=7 := by omega
  rw [certificateCells,ordinateWindow_eq,thetaCells,hs]
  congr 1
  funext v
  apply propext
  have ht : (shellIndex v:ℤ)=v.1^2+v.2^2 := by
    unfold shellIndex
    push_cast
    simp only [sq_abs]
  rw [←ht]
  exact_mod_cast Iff.rfl

private def gaussianPoint (v : ℤ×ℤ) : GaussianInt := ⟨v.1,v.2⟩

def shell (j n : ℕ) : GaussianInt :=
  ∑ v ∈ certificateCells.filter (fun v => shellIndex v = n), (gaussianPoint v)^(4*j)

def shellWeight (j n : ℕ) : ℤ := (shell j n).re

private theorem certificateIndex_mem (v : ℤ×ℤ) (h : v∈certificateCells) :
    shellIndex v∈Finset.range 61 := Finset.mem_range.mpr (Nat.lt_succ_iff.mpr (Finset.mem_filter.mp h).2)

private theorem shellIndex_z (v : ℤ×ℤ) :
    ((shellIndex v:ℕ):ℂ) = ((squareNorm v:ℝ):ℂ) := by
  rw [← shellIndex_real]; simp

theorem finiteTheta_shells (j : ℕ) (x : ℝ) :
    finiteTheta j (thetaCells 60) x =
      ∑ n ∈ Finset.range 61, ((shell j n : GaussianInt):ℂ) * Complex.exp (-(Real.pi:ℂ)*n*x) := by
  rw [←certificateCells_eq]
  let F (v : ℤ×ℤ) : ℂ :=
    ((v.1:ℂ)+Complex.I*(v.2:ℂ))^(4*j) * (Real.exp (-Real.pi*x*squareNorm v):ℂ)
  change ∑ v ∈ certificateCells, F v = _
  rw [← Finset.sum_fiberwise_of_maps_to (g:=shellIndex) certificateIndex_mem F]
  apply Finset.sum_congr rfl
  intro n _
  rw [shell]
  change (∑ v ∈ certificateCells.filter (fun v => shellIndex v=n), F v) =
    GaussianInt.toComplex (∑ v ∈ certificateCells.filter (fun v => shellIndex v=n),
      gaussianPoint v^(4*j)) * _
  rw [map_sum,Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro v hv
  have hnv := (Finset.mem_filter.mp hv).2
  have hcast : (gaussianPoint v:ℂ) = (v.1:ℂ)+Complex.I*(v.2:ℂ) := by
    rw [gaussianPoint,GaussianInt.toComplex_def']
    ring
  rw [map_pow]
  change F v = (gaussianPoint v:ℂ)^(4*j)*_
  dsimp only [F]
  rw [hcast,Complex.ofReal_exp,←hnv,shellIndex_z]
  congr 2
  push_cast
  ring

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem imag_certificate : ∀ m : Fin 3, ∀ n : Fin 61, (shell (m.val+1) n.val).im=0 := by
  decide +kernel

set_option maxHeartbeats 0 in
private theorem zero_certificate : ∀ m : Fin 3, shell (m.val+1) 0 = 0 := by
  decide +kernel

@[simp] theorem zeroWeight (m : Fin 3) : shellWeight (m.val+1) 0 = 0 := by
  simp [shellWeight,zero_certificate m]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem weightSum_bound : ∀ m : Fin 3,
    ∑ n ∈ Finset.range 61, |shellWeight (m.val+1) n| ≤ 600000000000 := by
  decide +kernel

theorem finiteTheta_shellWeights (m : Fin 3) (x : ℝ) :
    finiteTheta (m.val+1) (thetaCells 60) x =
      ∑ n ∈ (Finset.range 61).erase 0, (shellWeight (m.val+1) n:ℂ) *
        Complex.exp (-(Real.pi:ℂ)*n*x) := by
  rw [finiteTheta_shells]
  have hz := Finset.sum_erase_add (Finset.range 61)
    (fun n => (shell (m.val+1) n:ℂ) * Complex.exp (-(Real.pi:ℂ)*n*x))
    (a:=0) (by decide)
  have h0 : ((0:GaussianInt):ℂ)=0 := GaussianInt.toComplex.map_zero
  rw [zero_certificate m,h0,zero_mul,add_zero] at hz
  rw [←hz]
  apply Finset.sum_congr rfl
  intro n hn
  have hi := imag_certificate m ⟨n,Finset.mem_range.mp (Finset.mem_erase.mp hn).2⟩
  rw [GaussianInt.toComplex_def,hi]
  simp [shellWeight]

/-- Finite extraction of the exact integer shell weights before quadrature. -/
theorem finiteMellin_shellWeights (m : Fin 3) (w : ℂ)
    (hAtom : ∀ n ∈ (Finset.range 61).erase 0,
      IntegrableOn (fun x : ℝ => (x:ℂ)^(w-1)* Complex.exp (-(Real.pi:ℂ)*n*x))
        (Ioi (1:ℝ))) :
    mellin ((Ioi (1:ℝ)).indicator (finiteTheta (m.val+1) (thetaCells 60))) w =
      ∑ n ∈ (Finset.range 61).erase 0, (shellWeight (m.val+1) n:ℂ) *
        (∫ x in Ioi (1:ℝ), (x:ℂ)^(w-1)*Complex.exp (-(Real.pi:ℂ)*n*x)) := by
  let a (n : ℕ) (x : ℝ) := (x:ℂ)^(w-1) * Complex.exp (-(Real.pi:ℂ)*n*x)
  let I := (Finset.range 61).erase 0
  let f (x : ℝ) := (x:ℂ)^(w-1) * finiteTheta (m.val+1) (thetaCells 60) x
  have hi : (fun x : ℝ => (x:ℂ)^(w-1) •
        ((Ioi (1:ℝ)).indicator (finiteTheta (m.val+1) (thetaCells 60)) x)) =
      (Ioi (1:ℝ)).indicator f := by
    funext x
    by_cases hx : x∈Ioi (1:ℝ)
    · simp [Set.indicator_of_mem hx, f, smul_eq_mul]
    · simp [Set.indicator_of_notMem hx]
  unfold mellin
  rw [hi,integral_indicator measurableSet_Ioi,Measure.restrict_restrict measurableSet_Ioi]
  rw [Set.Ioi_inter_Ioi, max_eq_left (by norm_num : (0:ℝ)≤1)]
  have hf : f = fun x => ∑ n ∈ I, (shellWeight (m.val+1) n:ℂ)*a n x := by
    funext x
    dsimp only [f, I]
    rw [finiteTheta_shellWeights,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro n _
    dsimp [a]
    ring
  rw [hf,integral_finset_sum _ (fun n hn => (hAtom n hn).const_mul _)]
  simp_rw [integral_const_mul]
end A263979Quadrature
end

/- GaussianEndpointWeights -/
section


namespace A263979Quadrature

set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem weight_table_check : ∀ (m : Fin 3) (n : Fin 61),
    finiteWeight m n = shellWeight (m.val+1) n.val := by decide +kernel

theorem weightTable_eq (m : Fin 3) (n : ℕ) (hn : n<61) :
    weightTable m n = shellWeight (m.val+1) n := by
  simpa [weightTable,hn] using weight_table_check m ⟨n,hn⟩
end A263979Quadrature
end

/- GaussianEndpointMargin -/
section


namespace A263979Quadrature

open A263979Fixed

/-- A signed integer clearance survives the full analytic quadrature budget. -/
theorem positive_of_guard {a : Ball} {z w : ℂ} (ha : Valid a z)
    (hg : a.r+guardUnits < a.x) (he : |w.re-z.re| ≤ 1/(10:ℝ)^29) : 0<w.re := by
  have hs : (0:ℝ)<S := by exact_mod_cast S_pos
  have hx : |(S:ℝ)*z.re-(a.x:ℝ)| ≤ (a.r:ℝ) := by
    have hh := (le_add_of_nonneg_right (abs_nonneg (((S:ℂ)*z-center a).im))).trans ha
    simpa [center,Complex.mul_re] using hh
  have hu : (S:ℝ)/(10:ℝ)^29 ≤ (guardUnits:ℝ) := by
    have h := ceilDiv_ge S (10^29) (by decide)
    change (S:ℝ) / ((10^29:ℤ):ℝ) ≤ (guardUnits:ℝ) at h
    norm_num only [Int.cast_pow,Int.cast_ofNat,Int.reduceNeg] at h
    exact_mod_cast h
  have hg' : (a.r:ℝ)+(guardUnits:ℝ)<(a.x:ℝ) := by exact_mod_cast hg
  have hw := mul_le_mul_of_nonneg_left (abs_le.mp he).1 hs.le
  apply pos_of_mul_pos_right (a:=(S:ℝ)) _ hs.le
  linarith only [(abs_le.mp hx).1,hu,hg',hw]

theorem negative_of_guard {a : Ball} {z w : ℂ} (ha : Valid a z)
    (hg : a.r+guardUnits < -a.x) (he : |w.re-z.re| ≤ 1/(10:ℝ)^29) : w.re<0 := by
  have h := positive_of_guard (a:=neg a) (w:= -w) (neg_valid ha) hg
  simp only [Complex.neg_re] at h
  apply neg_pos.mp (h _)
  rwa [show -w.re - -z.re = -(w.re-z.re) by ring,abs_neg]
end A263979Quadrature
end

/- GaussianQuadratureAtom -/
section


namespace A263979Quadrature

open Finset Complex MeasureTheory Set
open scoped Interval

/-- On the critical line the Mellin integrand has exponent 2j−1/2+it. -/
noncomputable def atomExponent (j : ℕ) (t : ℝ) : ℂ := ⟨2*(j:ℝ)-1/2,t⟩

noncomputable def atomFunction (j : ℕ) (t : ℝ) (n : ℕ) (x : ℝ) : ℂ :=
  (x:ℂ)^atomExponent j t * (Real.exp (-Real.pi*(n:ℝ)*x):ℂ)

noncomputable def atomIntegral (j : ℕ) (t : ℝ) (n : ℕ) : ℂ :=
  ∫ x in Ioi (1:ℝ), atomFunction j t n x

noncomputable def atomPanel (j : ℕ) (t : ℝ) (n k : ℕ) : ℂ :=
  ((panelHalf k:ℝ):ℂ) * panel (coeff (row (panelCenter k:ℝ) (panelHalf k:ℝ) (atomExponent j t) n)) 72

noncomputable def atomApprox (j : ℕ) (t : ℝ) (n : ℕ) : ℂ :=
  ∑ k ∈ activePanels n, atomPanel j t n k

private theorem atom_continuous (j : ℕ) (t : ℝ) (n : ℕ) : ContinuousOn (atomFunction j t n) (Ioi 0) := by
  apply continuousOn_of_forall_continuousAt
  intro x hx
  exact (continuousAt_ofReal_cpow_const _ _ (Or.inr hx.ne')).mul (by fun_prop)

private theorem cutoff_lower (n : ℕ) : (1:ℝ) ≤ (panelLower (panelStop n):ℝ) := by
  have h : (1:ℚ) ≤ panelLower (panelStop n) :=
    panelLower_zero ▸ panelLower_strictMono.monotone (Nat.zero_le _)
  exact_mod_cast h

private theorem atom_tail (j : ℕ) (t : ℝ) (n : ℕ) (hj : j≤3) (hn : 1≤n) :
    IntegrableOn (atomFunction j t n) (Ioi (panelLower (panelStop n):ℝ)) ∧
    ‖∫ x in Ioi (panelLower (panelStop n):ℝ), atomFunction j t n x‖ ≤
      (64:ℝ)^6*Real.exp (-192)/2 := by
  have ht := A263979Hecke.atom_mellin_radial_tail n (by omega) _ (cutoff_lower n)
    (by exact_mod_cast panelStop_threshold n hn) (atomExponent j t + 1) (by
      simp [atomExponent]
      have hj' : (j:ℝ) ≤ 3 := by exact_mod_cast hj
      linarith)
  unfold atomFunction
  simpa only [add_sub_cancel_right] using ht

theorem atom_integrable (j : ℕ) (t : ℝ) (n : ℕ) (hj : j≤3) (hn : 1≤n) :
    IntegrableOn (atomFunction j t n) (Ioi (1:ℝ)) := by
  let L : ℝ := panelLower (panelStop n)
  have hL : 1 ≤ L := cutoff_lower n
  have hc : ContinuousOn (atomFunction j t n) (Icc 1 L) :=
    (atom_continuous j t n).mono (fun x hx => lt_of_lt_of_le (by norm_num) hx.1)
  rw [← Ioc_union_Ioi_eq_Ioi hL]
  exact (hc.integrableOn_Icc.mono_set Ioc_subset_Icc_self).union (atom_tail j t n hj hn).1

theorem atom_approx_error_sharp (j : ℕ) (t : ℝ) (n : ℕ)
    (hj₁ : 1≤j) (hj₃ : j≤3) (ht : |t|≤26) (hn : 1≤n) :
    ‖atomIntegral j t n - atomApprox j t n‖ ≤
      63 * ((96:ℝ)^6*3^21)/(7*8^72) + 64^6*Real.exp (-192)/2 := by
  let f := atomFunction j t n
  let L : ℝ := panelLower (panelStop n)
  let I : ℕ → ℂ := fun k => ∫ x in (panelLower k:ℝ)..(panelLower (k+1):ℝ), f x
  let B : ℝ := (96^6*3^21)/(7*8^72)
  have he (k : ℕ) (hk : k ∈ activePanels n) : ‖I k - atomPanel j t n k‖ ≤ 2*(panelHalf k:ℝ)*B := by
    have ⟨hcl,hcu,hh,hr⟩ := panel_bounds k (mem_range.mp (mem_filter.mp hk).1)
    have hp := physical_panel (panelCenter k:ℝ) (panelHalf k:ℝ) (by exact_mod_cast hcl)
      (by exact_mod_cast hcu) (by exact_mod_cast hh.le) (by exact_mod_cast hr) (atomExponent j t)
      (by
        change (0:ℝ)≤2*j-1/2
        have h : 1≤(j:ℝ) := by exact_mod_cast hj₁
        linarith)
      (by
        change 2*(j:ℝ)-1/2≤6
        have h : (j:ℝ)≤3 := by exact_mod_cast hj₃
        linarith)
      ht n 72
    have hl : (panelCenter k:ℝ)-(panelHalf k:ℝ)=(panelLower k:ℝ) := by exact_mod_cast (panel_edges k).1
    have hu : (panelCenter k:ℝ)+(panelHalf k:ℝ)=(panelLower (k+1):ℝ) := by exact_mod_cast (panel_edges k).2
    rw [hl,hu] at hp
    dsimp only [I,f,atomFunction,atomPanel,B]
    simp only [Complex.ofReal_exp,Complex.ofReal_mul,Complex.ofReal_neg,Complex.ofReal_natCast]
    exact hp.trans_eq (by ring)
  have hc : ContinuousOn f (Icc 1 64) :=
    (atom_continuous j t n).mono (fun x hx => lt_of_lt_of_le (by norm_num) hx.1)
  have hsum : ∑ k ∈ activePanels n, I k = ∫ x in (1:ℝ)..L, f x :=
    integral_activePanels_of_continuousOn n f hc
  have htail := atom_tail j t n hj₃ hn
  have hsplit : ∑ k ∈ activePanels n, I k + (∫ x in Ioi L, f x) = atomIntegral j t n := by
    rw [hsum]
    exact intervalIntegral.integral_interval_add_Ioi (atom_integrable j t n hj₃ hn) htail.1
  have hw : (∑ k ∈ activePanels n, 2*(panelHalf k:ℝ)) ≤ 63 := by exact_mod_cast sum_active_widths_le n
  have hhead : ‖∑ k ∈ activePanels n, (I k-atomPanel j t n k)‖ ≤ 63 * B := by
    calc
      _ ≤ ∑ k ∈ activePanels n, ‖I k-atomPanel j t n k‖ := norm_sum_le _ _
      _ ≤ ∑ k ∈ activePanels n, (2*(panelHalf k:ℝ))*B := sum_le_sum he
      _ = (∑ k ∈ activePanels n, 2*(panelHalf k:ℝ))*B := (sum_mul ..).symm
      _ ≤ 63*B := mul_le_mul_of_nonneg_right hw (by dsimp [B]; positivity)
  rw [←hsplit,atomApprox]
  rw [show (∑ k ∈ activePanels n, I k) + (∫ x in Ioi L, f x) -
      (∑ k ∈ activePanels n, atomPanel j t n k) =
      (∑ k ∈ activePanels n, (I k-atomPanel j t n k)) + ∫ x in Ioi L, f x by rw [sum_sub_distrib]; abel]
  calc
    _ ≤ _ := norm_add_le _ _
    _ ≤ 63*B+64^6*Real.exp (-192)/2 := add_le_add hhead htail.2
    _ = _ := by dsimp [B]; ring
end A263979Quadrature
end

/- GaussianEndpointSemantic -/
section


namespace A263979Quadrature

open A263979Fixed A263979Hecke A263979Known Complex MeasureTheory Finset Set

private noncomputable def targetW (m : Fin 3) (i : Fin 10) (upper : Bool) : ℂ :=
  atomExponent (m.val+1) (heightQ m i upper:ℝ) + 1

noncomputable def endpointValue (m : Fin 3) (i : Fin 10) (upper : Bool) : ℂ :=
  mellin (thetaUpper (m.val+1)) (targetW m i upper)

noncomputable def endpointApprox (m : Fin 3) (i : Fin 10) (upper : Bool) : ℂ :=
  ∑ n ∈ Finset.range 61, (shellWeight (m.val+1) n:ℂ) *
    atomApprox (m.val+1) (heightQ m i upper:ℝ) n

private theorem sample_valid (m : Fin 3) (i : Fin 10) (upper : Bool) (n k : ℕ)
    (hk : k<48) :
    Valid (sampleBall m (endpointMilli m i upper) n k)
      (atomPanel (m.val+1) (heightQ m i upper:ℝ) n k) := by
  have hc : 0<panelCenter k := lt_of_lt_of_le (by norm_num) (panel_bounds k hk).1
  let a : ℚ := ((2*(m.val+1):ℕ):ℚ)-1/2
  have hp := panelBall_valid (endpointV0 m i upper n k)
    (panelCenter k) (panelHalf k) a (heightQ m i upper) hc n 72
    (endpointV0_valid m i upper n k hk)
  have he : exponent a (heightQ m i upper) = atomExponent (m.val+1) (heightQ m i upper:ℝ) := by
    apply Complex.ext <;> simp [a,exponent,atomExponent,Complex.mul_re,Complex.mul_im]
  rw [he] at hp
  simpa only [sampleBall,endpointMilli_cast,endpointV0,atomPanel,
    Complex.ofReal_ratCast] using hp

/-- Every arithmetic endpoint output encloses the exact finite panel sum. -/
theorem endpointSum_valid (m : Fin 3) (i : Fin 10) (upper : Bool) :
    Valid (endpointSum m (endpointMilli m i upper)) (endpointApprox m i upper) := by
  unfold endpointSum endpointApprox
  refine sumBallRange_valid _ _ 61 ?_
  intro n hn
  have hw := weightTable_eq m n hn
  by_cases he : weightTable m n=0
  · have hz : shellWeight (m.val+1) n=0 := hw ▸ he
    simpa only [he,if_true,hz,Int.cast_zero,zero_mul] using zeroBall_valid
  · rw [if_neg he,←hw]
    apply scale_valid
    unfold atomApprox activePanels
    rw [Finset.sum_filter]
    apply sumBallRange_valid
    intro k hk
    by_cases h : (n:ℚ)*panelLower k<64
    · simpa only [h,if_true] using sample_valid m i upper n k hk
    · simpa only [h,if_false] using zeroBall_valid

private theorem weight_norm (z : ℤ) : ‖(z:ℂ)‖ = (|z|:ℤ) := by
  rw [show (z:ℂ) = ((z:ℝ):ℂ) by simp,Complex.norm_real,Real.norm_eq_abs,Int.cast_abs]

private theorem coeff_sum_bound (m : Fin 3) :
    (∑ n ∈ (Finset.range 61).erase 0, ‖(shellWeight (m.val+1) n:ℂ)‖) ≤ 600000000000 := by
  have h := weightSum_bound m
  have hr : (∑ n ∈ Finset.range 61, ((|shellWeight (m.val+1) n|:ℤ):ℝ)) ≤
      600000000000 := by exact_mod_cast h
  simp_rw [weight_norm]
  exact (Finset.sum_le_sum_of_subset_of_nonneg (Finset.erase_subset 0 _)
    (fun n _ _ => by positivity)).trans hr

private theorem targetW_le (m : Fin 3) (i : Fin 10) (upper : Bool) :
    (targetW m i upper).re≤7 := by
  unfold targetW atomExponent
  simp only [Complex.add_re, Complex.one_re]
  have hh : m.val≤2 := by omega
  have h : (m.val:ℝ)≤2 := by exact_mod_cast hh
  push_cast
  linarith only [h]

private theorem height_abs_le (m : Fin 3) (i : Fin 10) (upper : Bool) :
    |(heightQ m i upper:ℝ)|≤26 := by
  have h : ∀ (m : Fin 3) (i : Fin 10) (b : Bool), |heightQ m i b|≤26 := by decide +kernel
  exact_mod_cast h m i upper

private theorem finite_split (m : Fin 3) (i : Fin 10) (upper : Bool) :
    mellin ((Ioi (1:ℝ)).indicator (finiteTheta (m.val+1) (thetaCells 60))) (targetW m i upper) =
      ∑ n ∈ (Finset.range 61).erase 0, (shellWeight (m.val+1) n:ℂ) *
        atomIntegral (m.val+1) (heightQ m i upper:ℝ) n := by
  have he : (targetW m i upper)-1 = atomExponent (m.val+1) (heightQ m i upper:ℝ) := by
    simp [targetW]
  have hsame (n : ℕ) (x : ℝ) :
      (x:ℂ)^(targetW m i upper-1)*Complex.exp (-(Real.pi:ℂ)*n*x) =
        atomFunction (m.val+1) (heightQ m i upper:ℝ) n x := by
    rw [he,atomFunction,Complex.ofReal_exp]
    push_cast
    ring
  rw [finiteMellin_shellWeights m _ (fun n hn => by
    simp_rw [hsame]
    exact atom_integrable _ _ _ (by omega) (by
      have := (Finset.mem_erase.mp hn).1
      omega))]
  simp_rw [hsame,atomIntegral]

private theorem approx_split (m : Fin 3) (i : Fin 10) (upper : Bool) :
    endpointApprox m i upper =
      ∑ n ∈ (Finset.range 61).erase 0, (shellWeight (m.val+1) n:ℂ) *
        atomApprox (m.val+1) (heightQ m i upper:ℝ) n := by
  unfold endpointApprox
  have h := Finset.sum_erase_add (Finset.range 61) (fun n =>
    (shellWeight (m.val+1) n:ℂ) * atomApprox (m.val+1) (heightQ m i upper:ℝ) n)
    (a:=0) (by decide)
  simpa only [zeroWeight,Int.cast_zero,zero_mul,add_zero] using h.symm

private theorem exp192_bound : Real.exp (-(192:ℝ)) ≤ (1/2:ℝ)^(192:ℕ) := by
  have hv : Real.exp (-1) ≤ 1/2 := by
    rw [Real.exp_neg]
    apply (inv_le_iff_one_le_mul₀ (Real.exp_pos _)).mpr
    linarith only [Real.exp_one_gt_two]
  rw [show -(192:ℝ) = ((192:ℕ):ℝ)*(-1) by norm_num, Real.exp_nat_mul]
  exact pow_le_pow_left₀ (Real.exp_pos _).le hv _

/-- A single rational clearance covers lattice truncation, the quadrature
errors of all retained panels, and the radial cutoffs. -/
theorem endpoint_error (m : Fin 3) (i : Fin 10) (upper : Bool) :
    |(endpointValue m i upper).re-(endpointApprox m i upper).re|≤1/(10:ℝ)^29 := by
  let M := mellin ((Ioi (1:ℝ)).indicator (finiteTheta (m.val+1) (thetaCells 60))) (targetW m i upper)
  let B : ℝ := 63*(96^6*3^21)/(7*8^72)+64^6*(1/2:ℝ)^192/2
  have h₁ : ‖endpointValue m i upper-M‖ ≤ 1/(10:ℝ)^31 := by
    exact upper_mellin_error_60 _ (by omega) (by omega) _ (targetW_le m i upper)
  have h₂ : ‖M-endpointApprox m i upper‖ ≤ 600000000000*B := by
    dsimp only [M]
    rw [finite_split,approx_split,←Finset.sum_sub_distrib]
    calc
      _ ≤ ∑ n ∈ (Finset.range 61).erase 0,
          ‖(shellWeight (m.val+1) n:ℂ)*atomIntegral (m.val+1) (heightQ m i upper:ℝ) n -
            (shellWeight (m.val+1) n:ℂ)*atomApprox (m.val+1) (heightQ m i upper:ℝ) n‖ :=
        norm_sum_le _ _
      _ ≤ ∑ n ∈ (Finset.range 61).erase 0, ‖(shellWeight (m.val+1) n:ℂ)‖*B := by
        apply Finset.sum_le_sum
        intro n hn
        rw [←mul_sub,norm_mul]
        apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
        apply (atom_approx_error_sharp _ _ _ (by omega) (by omega) (height_abs_le m i upper)
          (Nat.pos_of_ne_zero (Finset.mem_erase.mp hn).1)).trans
        dsimp [B]
        gcongr
        exact exp192_bound
      _ ≤ _ := by
        rw [←Finset.sum_mul]
        exact mul_le_mul_of_nonneg_right (coeff_sum_bound m) (by dsimp [B]; positivity)
  rw [←Complex.sub_re]
  calc
    _ ≤ ‖endpointValue m i upper-endpointApprox m i upper‖ := Complex.abs_re_le_norm _
    _ ≤ ‖endpointValue m i upper-M‖+‖M-endpointApprox m i upper‖ := by
      rw [show endpointValue m i upper-endpointApprox m i upper =
        (endpointValue m i upper-M)+(M-endpointApprox m i upper) by ring]
      exact norm_add_le _ _
    _ ≤ 1/(10:ℝ)^31+600000000000*B := add_le_add h₁ h₂
    _ ≤ _ := by norm_num [B]

private theorem targetW_describe (m : Fin 3) (i : Fin 10) (upper : Bool) :
    targetW m i upper = (1/2:ℂ)+((heightQ m i upper:ℝ):ℂ)*I+(2*(m.val+1):ℕ) := by
  apply Complex.ext <;> simp [targetW,atomExponent,Complex.mul_re,Complex.mul_im] <;> ring

/-- Opposite certified integer signs imply a genuine critical-line sign change. -/
theorem sign_at (m : Fin 3) (i : Fin 10) (h : ∀ b : Bool, endpointGuard m i b) :
    (mellin (thetaUpper (m.val+1)) ((1/2:ℂ)+((left m i:ℝ):ℂ)*I+(2*(m.val+1):ℕ))).re *
    (mellin (thetaUpper (m.val+1)) ((1/2:ℂ)+((right m i:ℝ):ℂ)*I+(2*(m.val+1):ℕ))).re < 0 := by
  have hv₀ := endpointSum_valid m i false
  have hv₁ := endpointSum_valid m i true
  have he₀ := endpoint_error m i false
  have he₁ := endpoint_error m i true
  have h₀ := h false
  have h₁ := h true
  unfold endpointGuard at h₀ h₁
  have heq : positiveEndpoint i true = !positiveEndpoint i false := by
    unfold positiveEndpoint
    cases (i.val%2==0) <;> decide
  rw [heq] at h₁
  have hs : (endpointValue m i false).re * (endpointValue m i true).re < 0 := by
    cases hp : positiveEndpoint i false
    · simp only [hp,Bool.not_false,Bool.false_eq_true,if_false,if_true] at h₀ h₁
      exact mul_neg_of_neg_of_pos (negative_of_guard hv₀ h₀ he₀) (positive_of_guard hv₁ h₁ he₁)
    · simp only [hp,Bool.not_true,Bool.false_eq_true,if_false,if_true] at h₀ h₁
      exact mul_neg_of_pos_of_neg (positive_of_guard hv₀ h₀ he₀) (negative_of_guard hv₁ h₁ he₁)
  simpa only [endpointValue,targetW_describe,heightQ_left,heightQ_right] using hs
end A263979Quadrature
end

/-! The finite endpoint evaluator. The independent analytic development verifies this
integer program via GaussianEndpointRuntimeBridge. No transcendental functions appear. -/

namespace A263979EndpointRuntime

def S : ℤ := 2^220

structure Ball where
  x : ℤ
  y : ℤ
  r : ℤ
  deriving DecidableEq, Repr

def ceilDiv (a d : ℤ) : ℤ := -((-a)/d)

def add (a b : Ball) : Ball := ⟨a.x+b.x,a.y+b.y,a.r+b.r⟩

def neg (a : Ball) : Ball := ⟨-a.x,-a.y,a.r⟩

def scale (a : Ball) (n : ℤ) : Ball := ⟨a.x*n,a.y*n,a.r*|n|⟩

def divide (a : Ball) (n : ℤ) : Ball := ⟨a.x/n,a.y/n,ceilDiv a.r n+2⟩

def mul (a b : Ball) : Ball :=
  let e := (|a.x|+|a.y|)*b.r+(|b.x|+|b.y|)*a.r+a.r*b.r
  ⟨(a.x*b.x-a.y*b.y)/S,(a.x*b.y+a.y*b.x)/S,ceilDiv e S+2⟩

def one : Ball := ⟨S,0,0⟩

def rat (q : ℚ) : Ball :=
  let w := (S:ℚ)*q
  let a := ⌊w⌋
  ⟨a,0,if w=(a:ℚ) then 0 else 1⟩

def inflate (a : Ball) (r : ℤ) : Ball := ⟨a.x,a.y,a.r+r⟩

def powLoop (acc a : Ball) (n : ℕ) : Ball :=
  if hn : n=0 then acc else
    powLoop (if n%2=1 then mul acc a else acc) (mul a a) (n/2)
termination_by n
decreasing_by exact Nat.div_lt_self (by omega) (by decide)

def powNat (a : Ball) (n : ℕ) : Ball := powLoop one a n

structure RowState where
  prev : Ball
  cur : Ball
  total : Ball
  linear : Ball
  deriving DecidableEq, Repr

def rowStep (delta prevmul : Ball) (k : ℕ) (st : RowState) : RowState :=
  let nxt := divide (add (mul st.linear st.cur) (mul prevmul st.prev)) (k+1)
  let total := if (k+1)%2=0 then add st.total (divide nxt (k+2)) else st.total
  ⟨st.cur,nxt,total,add st.linear (neg delta)⟩

def rowRun (v0 linear delta prevmul : Ball) : ℕ → RowState
  | 0 => ⟨rat 0,v0,v0,linear⟩
  | k+1 => rowStep delta prevmul k (rowRun v0 linear delta prevmul k)

def oneBall : Ball := ⟨S,0,0⟩

def expPartial (a : Ball) : ℕ → Ball × Ball
  | 0 => (oneBall,oneBall)
  | n+1 =>
    let old := expPartial a n
    let term := divide (mul old.1 a) ((n:ℤ)+1)
    (term,add old.2 term)

def expSmallBall (a : Ball) : Ball := inflate (expPartial a 65).2 1

def invSqrtBall (q : ℚ) : Ball := ⟨(⌊(S:ℚ)^2/q⌋.toNat.sqrt:ℕ),0,1⟩

def piLiteral : Ball := ⟨5293573149418317542298390512263429447970605940330896264040670228392,0,40⟩

def logLiteral : Fin 9 → Ball := ![
  ⟨1167950688773872517954935089893261764285717328480531383045641523573,0,2⟩,
  ⟨102152285680453781289742197265004788081675664797197437885304295920,0,2⟩,
  ⟨289567110092429215761854265849342156048675887516962258531885174765,0,2⟩,
  ⟨458207404152443623006211256187349915550123679181971576719354400195,0,2⟩,
  ⟨611494547192584160660058210699448679788589530555606464928395372420,0,2⟩,
  ⟨751992280318710884182706556639528595491493545872788882629047756414,0,2⟩,
  ⟨881671378098611266924996631881649878330863039695390508369387796213,0,2⟩,
  ⟨1002079494214140419221133441572599248672408461139063827327298576521,0,2⟩,
  ⟨1114454237941838747637655617308929838116880763897668631350931393379,0,2⟩]

def imaginaryAxis (a : Ball) : Ball := ⟨0,a.x,a.r⟩

def phaseArgument (t : ℚ) (logC : Ball) : Ball := imaginaryAxis (divide (mul (rat t) logC) 128)

def squareLoop (a : Ball) : ℕ → Ball
  | 0 => a
  | k+1 => let x := squareLoop a k; mul x x

def phaseBall (t : ℚ) (logC : Ball) : Ball := squareLoop (expSmallBall (phaseArgument t logC)) 7

def decayUnitLiteral : Ball :=
  ⟨1384603815228745406453186750006690584349389574154019456037190054098,0,205⟩

def v0Ball (j n : ℕ) (c t : ℚ) (m : ℕ) (logC : Ball) : Ball :=
  let center := mul (phaseBall t logC) (mul (rat (c^(2*j))) (invSqrtBall c))
  mul center (powNat decayUnitLiteral (m*n))

def panelLower (k : ℕ) : ℚ := (2:ℚ)^(k/8) * (8+(k%8:ℕ))/8

def panelHalf (k : ℕ) : ℚ := (2:ℚ)^(k/8)/16

def panelCenter (k : ℕ) : ℚ := panelLower k + panelHalf k

def panelPowerIndex (n k : ℕ) : ℕ := n*2^(k/8)*(17+2*(k%8))

def iBall : Ball := ⟨0,S,0⟩

def ratioBall (c h : ℚ) : Ball := rat (h/c)

def linearBall (c h α t : ℚ) (n : ℕ) : Ball :=
  add (add (rat (α*h/c)) (mul iBall (rat (t*h/c)))) (neg (mul piLiteral (rat (n*h))))

def previousBall (c h : ℚ) (n : ℕ) : Ball :=
  neg (mul (mul piLiteral (rat (n*h))) (ratioBall c h))

def panelBall (v0 : Ball) (c h α t : ℚ) (n d : ℕ) : Ball :=
  mul (rat (2*h)) (rowRun v0 (linearBall c h α t n) (ratioBall c h) (previousBall c h n) d).total

def logIndex (k : ℕ) : Fin 9 := ⟨k%8+1,by omega⟩

def panelLogBall (k : ℕ) : Ball :=
  add (scale (logLiteral 0) (k/8:ℕ)) (logLiteral (logIndex k))

def upperMillis : Fin 3 → Fin 10 → ℕ := ![
  ![7536,9949,12103,15195,16763,18555,19806,21524,23796,25106],
  ![4118,7400,11249,12785,15075,16129,19092,20439,22219,23550],
  ![1727,6448,9100,10654,13324,15752,17514,18515,20568,21742]]

def zeroBall : Ball := ⟨0,0,0⟩

def sumBallRange (f : ℕ → Ball) : ℕ → Ball
  | 0 => zeroBall
  | k+1 => add (sumBallRange f k) (f k)

def finiteWeight (m : Fin 3) : Fin 61 → ℤ :=
  (![![0,4,-16,0,64,-56,0,0,-256,324,224,0,0,-952,0,0,1024,1288,-1296,0,-896,0,0,0,0,-1716,3808,0,0,328,0,0,-4096,0,-5152,0,5184,8648,0,0,3584,-12152,0,0,0,-4536,0,0,0,9604,6864,0,-15232,9928,0,0,0,0,-1312,0,0],
    ![0,4,64,0,1024,-4216,0,0,16384,26244,-67456,0,0,-1912,0,0,262144,-253432,419904,0,-1079296,0,0,0,0,2881164,-30592,0,0,-5631352,0,0,4194304,0,-4054912,0,6718464,3703688,0,0,-17268736,14311688,0,0,0,-27661176,0,0,0,23059204,46098624,0,-489472,-38482552,0,0,0,0,-90101632,0,0],
    ![0,4,-256,0,16384,94024,0,0,-1048576,2125764,-6017536,0,0,27645128,0,0,67108864,-189180152,-136048896,0,385122304,0,0,0,0,1233565644,-1769288192,0,0,-693759032,0,0,-4294967296,0,12107529728,0,8707129344,-8200370872,0,0,-24647827456,-9140260472,0,0,0,49968208584,0,0,0,55365148804,-78948201216,0,113234444288,-173850389432,0,0,0,0,44400578048,0,0]] : Fin 3 → Fin 61 → ℤ) m

def weightTable (m : Fin 3) (n : ℕ) : ℤ := if hn : n<61 then finiteWeight m ⟨n,hn⟩ else 0

def sampleBall (m : Fin 3) (milli n k : ℕ) : Ball :=
  let t := (milli:ℚ)/1000
  let α := ((2*(m.val+1):ℕ):ℚ)-1/2
  let v0 := v0Ball (m.val+1) n (panelCenter k) t (panelPowerIndex 1 k) (panelLogBall k)
  panelBall v0 (panelCenter k) (panelHalf k) α t n 72

def endpointSum (m : Fin 3) (milli : ℕ) : Ball :=
  sumBallRange (fun n =>
    let w := weightTable m n
    if w=0 then zeroBall else scale (sumBallRange (fun k =>
      if (n:ℚ)*panelLower k<64 then sampleBall m milli n k else zeroBall) 48) w) 61

def endpointMilli (m : Fin 3) (i : Fin 10) (upper : Bool) : ℕ :=
  upperMillis m i - (if upper then 0 else 1)

def guardUnits : ℤ := ceilDiv S (10^29)

def positiveEndpoint (i : Fin 10) (upper : Bool) : Bool := (i.val%2==0) != upper

def endpointGuard (m : Fin 3) (i : Fin 10) (upper : Bool) : Prop :=
  let a := endpointSum m (endpointMilli m i upper)
  if positiveEndpoint i upper then a.r+guardUnits < a.x else a.r+guardUnits < -a.x

def weightedShellBall (m : Fin 3) (milli n : ℕ) : Ball :=
  let w := weightTable m n
  if w=0 then zeroBall else scale (sumBallRange (fun k =>
    if (n:ℚ)*panelLower k<64 then sampleBall m milli n k else zeroBall) 48) w

def valueAt (table : Fin 61 → Ball) (n : ℕ) : Ball :=
  if h : n<61 then table ⟨n,h⟩ else zeroBall

instance (m : Fin 3) (i : Fin 10) (b : Bool) : Decidable (endpointGuard m i b) := by
  unfold endpointGuard; infer_instance

theorem sumBallRange_congr (N : ℕ) (f g : ℕ → Ball) (he : ∀ n<N, f n=g n) :
    sumBallRange f N = sumBallRange g N := by
  induction N with
  | zero => rfl
  | succ k ih => rw [sumBallRange,sumBallRange,ih (fun n hn => he n (by omega)),he k (by omega)]

theorem endpointSum_eq_table (m : Fin 3) (milli : ℕ) (table : Fin 61 → Ball)
    (ht : ∀ n : Fin 61, weightedShellBall m milli n.val = table n) :
    endpointSum m milli = sumBallRange (valueAt table) 61 := by
  apply sumBallRange_congr
  intro n hn
  exact (ht ⟨n,hn⟩).trans (by simp [valueAt,hn])

end A263979EndpointRuntime
namespace A263979EndpointRuntime

def realBall (a : Ball) : A263979Fixed.Ball := ⟨a.x,a.y,a.r⟩
def realState (s : RowState) : A263979Fixed.RowState :=
  ⟨realBall s.prev,realBall s.cur,realBall s.total,realBall s.linear⟩

@[simp] theorem ball_add (a b : Ball) :
    realBall (add a b) = A263979Fixed.add (realBall a) (realBall b) := rfl
@[simp] theorem ball_neg (a : Ball) : realBall (neg a) = A263979Fixed.neg (realBall a) := rfl
@[simp] theorem ball_scale (a : Ball) (n : ℤ) :
    realBall (scale a n)=A263979Fixed.scale (realBall a) n := rfl
@[simp] theorem ball_mul (a b : Ball) :
    realBall (mul a b)=A263979Fixed.mul (realBall a) (realBall b) := rfl
@[simp] theorem ball_div (a : Ball) (n : ℤ) :
    realBall (divide a n)=A263979Fixed.divide (realBall a) n := rfl
@[simp] theorem ball_rat (q : ℚ) : realBall (rat q)=A263979Fixed.rat q := rfl
@[simp] theorem ball_inflate (a : Ball) (n : ℤ) :
    realBall (inflate a n)=A263979Fixed.inflate (realBall a) n := rfl
@[simp] theorem ball_pi : realBall piLiteral = A263979Quadrature.piLiteral := rfl
@[simp] theorem ball_log (i : Fin 9) : realBall (logLiteral i) = A263979Quadrature.logLiteral i := by
  fin_cases i <;> rfl

@[simp] theorem ball_powLoop (acc a : Ball) (n : ℕ) :
    realBall (powLoop acc a n) = A263979Fixed.powLoop (realBall acc) (realBall a) n := by
  induction n using Nat.strong_induction_on generalizing acc a with
  | h n ih =>
    rw [powLoop,A263979Fixed.powLoop]
    split_ifs with hn hp
    · rfl
    · simpa only [ball_mul] using ih (n/2) (Nat.div_lt_self (by omega) (by decide)) (mul acc a) (mul a a)
    · simpa only [ball_mul] using ih (n/2) (Nat.div_lt_self (by omega) (by decide)) acc (mul a a)
@[simp] theorem ball_pow (a : Ball) (n : ℕ) :
    realBall (powNat a n) = A263979Fixed.powNat (realBall a) n := ball_powLoop one a n

private theorem partial_compat (a : Ball) (k : ℕ) :
    realBall (expPartial a k).1 = (A263979Fixed.expPartial (realBall a) k).1 ∧
    realBall (expPartial a k).2 = (A263979Fixed.expPartial (realBall a) k).2 := by
  induction k with
  | zero => exact ⟨rfl,rfl⟩
  | succ k ih => simp only [expPartial,A263979Fixed.expPartial,ball_add,ball_div,ball_mul,ih.1,ih.2,and_self]

@[simp] theorem ball_expSmall (a : Ball) :
    realBall (expSmallBall a) = A263979Fixed.expSmallBall (realBall a) := by
  simp only [expSmallBall,A263979Fixed.expSmallBall,ball_inflate,(partial_compat a 65).2]

@[simp] theorem ball_squareLoop (a : Ball) (n : ℕ) :
    realBall (squareLoop a n) = A263979Fixed.squareLoop (realBall a) n := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [squareLoop,A263979Fixed.squareLoop,ball_mul,ih]

@[simp] theorem ball_phase (t : ℚ) (b : Ball) :
    realBall (phaseBall t b) = A263979Fixed.phaseBall t (realBall b) := by
  simp only [phaseBall,A263979Fixed.phaseBall,ball_squareLoop,ball_expSmall]
  rfl

@[simp] theorem ball_logPanel (k : ℕ) :
    realBall (panelLogBall k) = A263979Quadrature.panelLogBall k := by
  simp only [panelLogBall,A263979Quadrature.panelLogBall,ball_add,ball_scale,ball_log]
  rfl

@[simp] theorem ball_v0 (j n : ℕ) (c t : ℚ) (m : ℕ) (logC : Ball) :
    realBall (v0Ball j n c t m logC) = A263979Fixed.v0Ball j n c t m (realBall logC) := by
  simp only [v0Ball,A263979Fixed.v0Ball,ball_mul,ball_phase,ball_rat,ball_pow]
  rfl

private theorem step_compat (de p : Ball) (k : ℕ) (st : RowState) :
    realState (rowStep de p k st) = A263979Fixed.rowStep (realBall de) (realBall p) k (realState st) := by
  by_cases hk : (k+1)%2=0 <;> simp [realState,rowStep,A263979Fixed.rowStep,hk]

private theorem run_compat (v l de p : Ball) (k : ℕ) :
    realState (rowRun v l de p k) =
      A263979Fixed.rowRun (realBall v) (realBall l) (realBall de) (realBall p) k := by
  induction k with
  | zero => rfl
  | succ k ih => rw [rowRun,A263979Fixed.rowRun,step_compat,ih]

@[simp] theorem ball_panel (v : Ball) (c h α t : ℚ) (n d : ℕ) :
    realBall (panelBall v c h α t n d) = A263979Quadrature.panelBall (realBall v) c h α t n d := by
  simp only [panelBall,A263979Quadrature.panelBall,ball_mul,ball_rat]
  congr 1
  exact congrArg A263979Fixed.RowState.total
    (run_compat v (linearBall c h α t n) (ratioBall c h) (previousBall c h n) d)

@[simp] theorem ball_sample (m : Fin 3) (t n k : ℕ) :
    realBall (sampleBall m t n k) = A263979Quadrature.sampleBall m t n k := by
  simp only [sampleBall,A263979Quadrature.sampleBall,ball_panel,ball_v0,ball_logPanel]
  rfl

theorem ball_sum (f : ℕ → Ball) (N : ℕ) :
    realBall (sumBallRange f N) = A263979Quadrature.sumBallRange (fun i => realBall (f i)) N := by
  induction N with
  | zero => rfl
  | succ k ih => rw [sumBallRange,A263979Quadrature.sumBallRange,ball_add,ih]

theorem endpointSum_agrees (m : Fin 3) (milli : ℕ) :
    realBall (endpointSum m milli) = A263979Quadrature.endpointSum m milli := by
  unfold endpointSum A263979Quadrature.endpointSum
  rw [ball_sum]
  congr 1
  funext n
  dsimp only
  change realBall (if weightTable m n=0 then _ else _) = (if weightTable m n=0 then _ else _)
  split_ifs with hw
  · rfl
  · rw [ball_scale,ball_sum]
    congr 2
    funext k
    change realBall (if (n:ℚ)*panelLower k<64 then _ else _) = (if (n:ℚ)*panelLower k<64 then _ else _)
    split_ifs with hk
    · apply ball_sample
    · rfl

theorem endpointGuard_agrees (m : Fin 3) (i : Fin 10) (b : Bool) :
    endpointGuard m i b ↔ A263979Quadrature.endpointGuard m i b := by
  unfold endpointGuard A263979Quadrature.endpointGuard
  rw [← endpointSum_agrees]
  rfl

end A263979EndpointRuntime
namespace A263979EndpointRuntime

private theorem add_assocB (a b c : Ball) : add (add a b) c = add a (add b c) := by
  simp [add,add_assoc]

private theorem add_zeroB (a : Ball) : add a zeroBall = a := by cases a; simp [add,zeroBall]
private theorem add_zeroL (a : Ball) : add zeroBall a = a := by cases a; simp [add,zeroBall]

private theorem sum_add (f : ℕ → Ball) (a b : ℕ) :
    sumBallRange f (a+b) = add (sumBallRange f a) (sumBallRange (fun k => f (a+k)) b) := by
  induction b with
  | zero => simp [sumBallRange,add_zeroB]
  | succ k ih =>
    rw [Nat.add_succ,sumBallRange,ih,sumBallRange,add_assocB]
  
private theorem sum_blocks (f : ℕ → Ball) (N : ℕ) :
    sumBallRange f (4*N) = sumBallRange (fun b => sumBallRange (fun k => f (4*b+k)) 4) N := by
  induction N with
  | zero => rfl
  | succ n ih => rw [Nat.mul_succ,sum_add,ih]; rfl

def numericalCell (m : Fin 3) (milli n k : ℕ) : Ball :=
  if (n:ℚ)*panelLower k<64 then sampleBall m milli n k else zeroBall

def fourCells (m : Fin 3) (milli n block : ℕ) : Ball :=
  sumBallRange (fun k => numericalCell m milli n (4*block+k)) 4

def blockAt (v : Fin 12 → Ball) (k : ℕ) : Ball := if hk : k<12 then v ⟨k,hk⟩ else zeroBall

theorem shell_from_blocks (m : Fin 3) (milli n : ℕ) (v : Fin 12 → Ball) (w : Ball)
    (ht : ∀ b : Fin 12, fourCells m milli n b.val = v b)
    (hw : scale (sumBallRange (blockAt v) 12) (weightTable m n) = w)
    (hn : weightTable m n ≠ 0) :
    weightedShellBall m milli n = w := by
  unfold weightedShellBall
  simp only [hn,if_false]
  change scale (sumBallRange (numericalCell m milli n) (4*12)) _ = _
  rw [sum_blocks]
  refine Eq.trans (congrArg (fun s => scale s (weightTable m n)) ?_) hw
  apply sumBallRange_congr
  intro k hk
  exact (ht ⟨k,hk⟩).trans (by simp [blockAt,hk])

end A263979EndpointRuntime
namespace A263979EndpointRuntime

def fast36Shells : Fin 61 → Ball := ![⟨0,0,0⟩,⟨-817902593345718080919891948870780303592183358463031292044036536,13142376863768929254086777889457768575335295331942898015969009924,44655967628⟩,⟨746208782258538648426038904954418386038247677186221600506870656,9122920324394448436363977628765742629096124763432156720709409728,31760973184⟩,⟨0,0,0⟩,⟨92219149485829134710702327272440935221916885646374440067649536,242350188567874145863932032451372920494519600346431128031542272,21360261120⟩,⟨-20533578526723996356415535515951449522634020459189902245769712,-38571191898534643847577760970343624371172822601334763024983768,163513693928⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨7764916775884051569731910655971624761911422279598000930816,7905549099049617092950110867744552728388867923599968731136,13244301312⟩,⟨533072531695440675088374788645130819953902104314718443388,471958284161345562411059422340772781957175049892542990144,33984825264⟩,⟨-57856461818544801624819238245234485135188760574057843712,-45353288630709243847339556631715230284270069288170359680,109083772160⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨-118360372982330231935558132150639211446417257972576,-69231126705298648086604602859606931531808190012520,7871377048⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨1149170466080588126440845508008834236409865830400,537145810787160644820263032263981625747788005376,10615521280⟩,⟨-45966585086897305797893856626461989491019703424,-20142199811266367331384753191631671625946281176,14558654672⟩,⟨3153185872484202030501997342433089467944279040,1300490793332496387382045130855826110907742656,26870496768⟩,⟨0,0,0⟩,⟨-13928779478263809809965667553243921383622656,-5141328219039003792291806102670647319932928,78791845888⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨4634562938797850959105761353578902264,1355561027682765181696450466651035104,694066645272⟩,⟨-2053574170982762573004372659876096,-576734406337816808212793832668672,6352734720⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨-27628040464491411970953395615832,-6931675784199315585744125143600,1705201542360⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨1515636828103337827937288192,343635704645186883925573632,10032775168⟩,⟨0,0,0⟩,⟨-2584569581223934095676800,-550645092457333280408960,13551515904⟩,⟨0,0,0⟩,⟨7574600453047141976064,1521989795759379600384,25106899968⟩,⟨175787748334683102016,34345026562873633352,12766612536⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨-61371085416792064,-11072273084088320,75654332416⟩,⟨2146154699519528,377561406920104,86571400712⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨-11036809224,-1991604672,216780636312⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,293866495776⟩,⟨0,0,652618219968⟩,⟨0,0,0⟩,⟨0,0,6440962048⟩,⟨0,0,609833001544⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,1704362470912⟩,⟨0,0,0⟩,⟨0,0,0⟩]

end A263979EndpointRuntime
namespace A263979EndpointRuntime



set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast36Shell0 : weightedShellBall 1 22218 0 = fast36Shells 0 := by decide +kernel

private def fast36Blocks1 : Fin 12 → Ball := ![⟨1555947368706419691098625624244021685816151446933580268751354594,7170815720867977544681613214686798545009017344692396974330940646,2574⟩,⟨-532350743105332515231307337496732833711627213080451314149520007,-891076996225126105438195889471328066629336387250866969067961243,2197⟩,⟨-1921879438173845149707045965910095781411339445900436081949522150,-3490745629468410687697258004625892179284150222120452437018863141,2601⟩,⟨586215833335936111473657310970739210147128865054385320046479987,424257483364245532916740355740068188777701419778267361558306337,710⟩,⟨108920174854287451848391116855792511205376583493875689230674776,72263467139581046713920416963885966872862690483856182914125078,4173⟩,⟨-1321072993036968206015570401016237152894974203530307151464096,79166278463006585375790156082260744506092623845432774543006,8523⟩,⟨-7771052154456009388677751807729438043267573447622998708088,1004074135120454066239679414268082919566750915760550384733,134786⟩,⟨91295424584023182214721097792735027465171935654967822,-88632240724214064038116983606595852920230757204813549,343799⟩,⟨889919087344387200429490929202650109569033252122,-903970353650709549244378380676445900758664255126,9068728⟩,⟨-14330517428080669198778303861540187530,63983079386118880253630962495847361296,25455664⟩,⟨-555792865676711417938336564,2126399603762931217972484444,3061103832⟩,⟨0,0,8067864320⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast36Shell1Block0 : fourCells 1 22218 1 0 = fast36Blocks1 0 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast36Shell1Block1 : fourCells 1 22218 1 1 = fast36Blocks1 1 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast36Shell1Block2 : fourCells 1 22218 1 2 = fast36Blocks1 2 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast36Shell1Block3 : fourCells 1 22218 1 3 = fast36Blocks1 3 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast36Shell1Block4 : fourCells 1 22218 1 4 = fast36Blocks1 4 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast36Shell1Block5 : fourCells 1 22218 1 5 = fast36Blocks1 5 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast36Shell1Block6 : fourCells 1 22218 1 6 = fast36Blocks1 6 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast36Shell1Block7 : fourCells 1 22218 1 7 = fast36Blocks1 7 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast36Shell1Block8 : fourCells 1 22218 1 8 = fast36Blocks1 8 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast36Shell1Block9 : fourCells 1 22218 1 9 = fast36Blocks1 9 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast36Shell1Block10 : fourCells 1 22218 1 10 = fast36Blocks1 10 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast36Shell1Block11 : fourCells 1 22218 1 11 = fast36Blocks1 11 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast36Shell1 : weightedShellBall 1 22218 1 = fast36Shells 1 := by
  apply shell_from_blocks 1 22218 1 fast36Blocks1 _ _ (by decide +kernel) (by decide +kernel)
  intro b
  fin_cases b
  · exact fast36Shell1Block0
  · exact fast36Shell1Block1
  · exact fast36Shell1Block2
  · exact fast36Shell1Block3
  · exact fast36Shell1Block4
  · exact fast36Shell1Block5
  · exact fast36Shell1Block6
  · exact fast36Shell1Block7
  · exact fast36Shell1Block8
  · exact fast36Shell1Block9
  · exact fast36Shell1Block10
  · exact fast36Shell1Block11


end A263979EndpointRuntime
namespace A263979EndpointRuntime



private def fast36Blocks2 : Fin 12 → Ball := ![⟨34237069056960966696918719624512044761300427857813357480211053,172746489726406817723479083562049828405126252112101269069435727,132⟩,⟨-19013927656173338433328074280734994348678233347936581750616564,-25714035095166858426985228468119427790358522606313858000060873,95⟩,⟨-3620672322792762597744740852853947931715361075846005345298943,-4501229849730707029543686148347935585893319849489596972470045,292⟩,⟨56702400331822324657884323034031128069486680407297717527397,14343586902771719405911887424227516796918596674393196862344,555⟩,⟨340749494391245045773165492600789567470595244644329657703,61697739731030949807516404740810595666601948451469032146,6069⟩,⟨-5031363274333699838320060933558649027108549419704412,2511475634554253968837482546533918621733619280627248,12777⟩,⟨-49579559005711006515106872592590152190959414763,26166327010634390932450391890829366141893022864,424562⟩,⟨1459789628871870737594783990647938607,-2503175119691440194409572523014326182,1024352⟩,⟨51864333268828749807619776,-82125660467820448161038702,136790896⟩,⟨0,0,358005476⟩,⟨0,0,0⟩,⟨0,0,0⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast36Shell2Block0 : fourCells 1 22218 2 0 = fast36Blocks2 0 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast36Shell2Block1 : fourCells 1 22218 2 1 = fast36Blocks2 1 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast36Shell2Block2 : fourCells 1 22218 2 2 = fast36Blocks2 2 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast36Shell2Block3 : fourCells 1 22218 2 3 = fast36Blocks2 3 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast36Shell2Block4 : fourCells 1 22218 2 4 = fast36Blocks2 4 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast36Shell2Block5 : fourCells 1 22218 2 5 = fast36Blocks2 5 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast36Shell2Block6 : fourCells 1 22218 2 6 = fast36Blocks2 6 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast36Shell2Block7 : fourCells 1 22218 2 7 = fast36Blocks2 7 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast36Shell2Block8 : fourCells 1 22218 2 8 = fast36Blocks2 8 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast36Shell2Block9 : fourCells 1 22218 2 9 = fast36Blocks2 9 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast36Shell2Block10 : fourCells 1 22218 2 10 = fast36Blocks2 10 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast36Shell2Block11 : fourCells 1 22218 2 11 = fast36Blocks2 11 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast36Shell2 : weightedShellBall 1 22218 2 = fast36Shells 2 := by
  apply shell_from_blocks 1 22218 2 fast36Blocks2 _ _ (by decide +kernel) (by decide +kernel)
  intro b
  fin_cases b
  · exact fast36Shell2Block0
  · exact fast36Shell2Block1
  · exact fast36Shell2Block2
  · exact fast36Shell2Block3
  · exact fast36Shell2Block4
  · exact fast36Shell2Block5
  · exact fast36Shell2Block6
  · exact fast36Shell2Block7
  · exact fast36Shell2Block8
  · exact fast36Shell2Block9
  · exact fast36Shell2Block10
  · exact fast36Shell2Block11
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast36Shell3 : weightedShellBall 1 22218 3 = fast36Shells 3 := by decide +kernel


end A263979EndpointRuntime
namespace A263979EndpointRuntime



private def fast36Blocks4 : Fin 12 → Ball := ![⟨92267630668500778507893166593105369183694253090048138961522,238040177668851780352396416459117414270224263354685725143838,74⟩,⟨-2196341133846276348677826136529845829622469736236693114124,-1362913159834716613434284222126627544046133043183540353702,88⟩,⟨-13526610428299354149396397464228178485021103079729826050,-7158447247310100103447597879948625947145839293459244317,378⟩,⟨245526373144324330762785512007092498952828968346456,-38454719406648319421842170747378067859304858256998,779⟩,⟨2438416530061637237234950924334295526937257983,-438661964325674859157825228728943822580868988,18672⟩,⟨-94982140938047476145632437635770937,85898384355377733770479655309094763,37656⟩,⟨-3283474241227612446726286,2765071339064575052953707,6399970⟩,⟨0,0,14402013⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast36Shell4Block0 : fourCells 1 22218 4 0 = fast36Blocks4 0 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast36Shell4Block1 : fourCells 1 22218 4 1 = fast36Blocks4 1 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast36Shell4Block2 : fourCells 1 22218 4 2 = fast36Blocks4 2 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast36Shell4Block3 : fourCells 1 22218 4 3 = fast36Blocks4 3 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast36Shell4Block4 : fourCells 1 22218 4 4 = fast36Blocks4 4 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast36Shell4Block5 : fourCells 1 22218 4 5 = fast36Blocks4 5 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast36Shell4Block6 : fourCells 1 22218 4 6 = fast36Blocks4 6 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast36Shell4Block7 : fourCells 1 22218 4 7 = fast36Blocks4 7 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast36Shell4Block8 : fourCells 1 22218 4 8 = fast36Blocks4 8 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast36Shell4Block9 : fourCells 1 22218 4 9 = fast36Blocks4 9 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast36Shell4Block10 : fourCells 1 22218 4 10 = fast36Blocks4 10 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast36Shell4Block11 : fourCells 1 22218 4 11 = fast36Blocks4 11 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast36Shell4 : weightedShellBall 1 22218 4 = fast36Shells 4 := by
  apply shell_from_blocks 1 22218 4 fast36Blocks4 _ _ (by decide +kernel) (by decide +kernel)
  intro b
  fin_cases b
  · exact fast36Shell4Block0
  · exact fast36Shell4Block1
  · exact fast36Shell4Block2
  · exact fast36Shell4Block3
  · exact fast36Shell4Block4
  · exact fast36Shell4Block5
  · exact fast36Shell4Block6
  · exact fast36Shell4Block7
  · exact fast36Shell4Block8
  · exact fast36Shell4Block9
  · exact fast36Shell4Block10
  · exact fast36Shell4Block11


end A263979EndpointRuntime
namespace A263979EndpointRuntime



private def fast36Blocks5 : Fin 12 → Ball := ![⟨4889536758343563470499339949034997836330752633006195587015,9157253299331892518038372921502366316901855800258630813354,76⟩,⟨-19120266897429369842428319881340943077539783606467376016,-8479994741246477040124154886420072896440862094539266383,91⟩,⟨-23102770558715460493340161923332362179793323735057192,-8622770762267182079655616697609577271831150530231974,457⟩,⟨16074597662069677987768118716799325523805933419,-4266161088784057185303221679134698610609390129,963⟩,⟨6803640950466758712124897126773084223405,-1821844026693070910666161548838032452079,35330⟩,⟨-470656762610772859278211055,478527132718245234096874470,69993⟩,⟨-30772167185494,28344902776314,27279350⟩,⟨0,0,11397823⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast36Shell5Block0 : fourCells 1 22218 5 0 = fast36Blocks5 0 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast36Shell5Block1 : fourCells 1 22218 5 1 = fast36Blocks5 1 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast36Shell5Block2 : fourCells 1 22218 5 2 = fast36Blocks5 2 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast36Shell5Block3 : fourCells 1 22218 5 3 = fast36Blocks5 3 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast36Shell5Block4 : fourCells 1 22218 5 4 = fast36Blocks5 4 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast36Shell5Block5 : fourCells 1 22218 5 5 = fast36Blocks5 5 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast36Shell5Block6 : fourCells 1 22218 5 6 = fast36Blocks5 6 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast36Shell5Block7 : fourCells 1 22218 5 7 = fast36Blocks5 7 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast36Shell5Block8 : fourCells 1 22218 5 8 = fast36Blocks5 8 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast36Shell5Block9 : fourCells 1 22218 5 9 = fast36Blocks5 9 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast36Shell5Block10 : fourCells 1 22218 5 10 = fast36Blocks5 10 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast36Shell5Block11 : fourCells 1 22218 5 11 = fast36Blocks5 11 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast36Shell5 : weightedShellBall 1 22218 5 = fast36Shells 5 := by
  apply shell_from_blocks 1 22218 5 fast36Blocks5 _ _ (by decide +kernel) (by decide +kernel)
  intro b
  fin_cases b
  · exact fast36Shell5Block0
  · exact fast36Shell5Block1
  · exact fast36Shell5Block2
  · exact fast36Shell5Block3
  · exact fast36Shell5Block4
  · exact fast36Shell5Block5
  · exact fast36Shell5Block6
  · exact fast36Shell5Block7
  · exact fast36Shell5Block8
  · exact fast36Shell5Block9
  · exact fast36Shell5Block10
  · exact fast36Shell5Block11
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast36Shell6 : weightedShellBall 1 22218 6 = fast36Shells 6 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast36Shell7 : weightedShellBall 1 22218 7 = fast36Shells 7 := by decide +kernel


end A263979EndpointRuntime
namespace A263979EndpointRuntime



private def fast36Blocks8 : Fin 12 → Ball := ![⟨473943764843690701006125558393444773348247973119073275,482518090349790612483640813153083682426938621305461481,80⟩,⟨-10856050786329807264215191111885134928664900598944,-1665833096908859981605724947348363007172649636451,102⟩,⟨-108575051762366468595701948610434299047932856,-14153597850431424459674705270855007599554142,940⟩,⟨5150062891461873764163796054171284,-2346992700777242359757426494392562,2087⟩,⟨175299542583902270282415,-72525569740650084341172,278574⟩,⟨0,0,526585⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast36Shell8Block0 : fourCells 1 22218 8 0 = fast36Blocks8 0 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast36Shell8Block1 : fourCells 1 22218 8 1 = fast36Blocks8 1 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast36Shell8Block2 : fourCells 1 22218 8 2 = fast36Blocks8 2 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast36Shell8Block3 : fourCells 1 22218 8 3 = fast36Blocks8 3 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast36Shell8Block4 : fourCells 1 22218 8 4 = fast36Blocks8 4 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast36Shell8Block5 : fourCells 1 22218 8 5 = fast36Blocks8 5 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast36Shell8Block6 : fourCells 1 22218 8 6 = fast36Blocks8 6 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast36Shell8Block7 : fourCells 1 22218 8 7 = fast36Blocks8 7 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast36Shell8Block8 : fourCells 1 22218 8 8 = fast36Blocks8 8 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast36Shell8Block9 : fourCells 1 22218 8 9 = fast36Blocks8 9 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast36Shell8Block10 : fourCells 1 22218 8 10 = fast36Blocks8 10 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast36Shell8Block11 : fourCells 1 22218 8 11 = fast36Blocks8 11 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast36Shell8 : weightedShellBall 1 22218 8 = fast36Shells 8 := by
  apply shell_from_blocks 1 22218 8 fast36Blocks8 _ _ (by decide +kernel) (by decide +kernel)
  intro b
  fin_cases b
  · exact fast36Shell8Block0
  · exact fast36Shell8Block1
  · exact fast36Shell8Block2
  · exact fast36Shell8Block3
  · exact fast36Shell8Block4
  · exact fast36Shell8Block5
  · exact fast36Shell8Block6
  · exact fast36Shell8Block7
  · exact fast36Shell8Block8
  · exact fast36Shell8Block9
  · exact fast36Shell8Block10
  · exact fast36Shell8Block11

private def fast36Blocks9 : Fin 12 → Ball := ![⟨20312256956363344825081264305986245815818472266111836,17983482241081107750227098106842531573149954862431373,84⟩,⟨-89158000004413813481412673653639086091132363325,-8526641686502441753177606503132155799012031915,110⟩,⟨-183159223630029274563445556943170452034514,-15340985208597110408104595512309547988462,1247⟩,⟨365137733508685258748137817919,-180895311204282352652899909952,2794⟩,⟨538341086459949811,-238438786075396068,572066⟩,⟨0,0,718655⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast36Shell9Block0 : fourCells 1 22218 9 0 = fast36Blocks9 0 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast36Shell9Block1 : fourCells 1 22218 9 1 = fast36Blocks9 1 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast36Shell9Block2 : fourCells 1 22218 9 2 = fast36Blocks9 2 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast36Shell9Block3 : fourCells 1 22218 9 3 = fast36Blocks9 3 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast36Shell9Block4 : fourCells 1 22218 9 4 = fast36Blocks9 4 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast36Shell9Block5 : fourCells 1 22218 9 5 = fast36Blocks9 5 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast36Shell9Block6 : fourCells 1 22218 9 6 = fast36Blocks9 6 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast36Shell9Block7 : fourCells 1 22218 9 7 = fast36Blocks9 7 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast36Shell9Block8 : fourCells 1 22218 9 8 = fast36Blocks9 8 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast36Shell9Block9 : fourCells 1 22218 9 9 = fast36Blocks9 9 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast36Shell9Block10 : fourCells 1 22218 9 10 = fast36Blocks9 10 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast36Shell9Block11 : fourCells 1 22218 9 11 = fast36Blocks9 11 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast36Shell9 : weightedShellBall 1 22218 9 = fast36Shells 9 := by
  apply shell_from_blocks 1 22218 9 fast36Blocks9 _ _ (by decide +kernel) (by decide +kernel)
  intro b
  fin_cases b
  · exact fast36Shell9Block0
  · exact fast36Shell9Block1
  · exact fast36Shell9Block2
  · exact fast36Shell9Block3
  · exact fast36Shell9Block4
  · exact fast36Shell9Block5
  · exact fast36Shell9Block6
  · exact fast36Shell9Block7
  · exact fast36Shell9Block8
  · exact fast36Shell9Block9
  · exact fast36Shell9Block10
  · exact fast36Shell9Block11


end A263979EndpointRuntime
namespace A263979EndpointRuntime



private def fast36Blocks10 : Fin 12 → Ball := ![⟨857692589850065330063388734875602834554797136901237,672338873037736884175697095681616287019268368232881,87⟩,⟨-734143148572904025078525870505080503353895587,-35414542371946471228470125246355331532682449,112⟩,⟨-310945595985506503237449065803401220605,-14308135601021883150422196431650305223,1679⟩,⟨26227308563837770056399339,-13857230112592226095179934,3786⟩,⟨1675409984168,-782095162370,1186846⟩,⟨0,0,424600⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast36Shell10Block0 : fourCells 1 22218 10 0 = fast36Blocks10 0 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast36Shell10Block1 : fourCells 1 22218 10 1 = fast36Blocks10 1 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast36Shell10Block2 : fourCells 1 22218 10 2 = fast36Blocks10 2 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast36Shell10Block3 : fourCells 1 22218 10 3 = fast36Blocks10 3 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast36Shell10Block4 : fourCells 1 22218 10 4 = fast36Blocks10 4 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast36Shell10Block5 : fourCells 1 22218 10 5 = fast36Blocks10 5 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast36Shell10Block6 : fourCells 1 22218 10 6 = fast36Blocks10 6 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast36Shell10Block7 : fourCells 1 22218 10 7 = fast36Blocks10 7 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast36Shell10Block8 : fourCells 1 22218 10 8 = fast36Blocks10 8 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast36Shell10Block9 : fourCells 1 22218 10 9 = fast36Blocks10 9 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast36Shell10Block10 : fourCells 1 22218 10 10 = fast36Blocks10 10 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast36Shell10Block11 : fourCells 1 22218 10 11 = fast36Blocks10 11 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast36Shell10 : weightedShellBall 1 22218 10 = fast36Shells 10 := by
  apply shell_from_blocks 1 22218 10 fast36Blocks10 _ _ (by decide +kernel) (by decide +kernel)
  intro b
  fin_cases b
  · exact fast36Shell10Block0
  · exact fast36Shell10Block1
  · exact fast36Shell10Block2
  · exact fast36Shell10Block3
  · exact fast36Shell10Block4
  · exact fast36Shell10Block5
  · exact fast36Shell10Block6
  · exact fast36Shell10Block7
  · exact fast36Shell10Block8
  · exact fast36Shell10Block9
  · exact fast36Shell10Block10
  · exact fast36Shell10Block11
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast36Shell11 : weightedShellBall 1 22218 11 = fast36Shells 11 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast36Shell12 : weightedShellBall 1 22218 12 = fast36Shells 12 := by decide +kernel

private def fast36Blocks13 : Fin 12 → Ball := ![⟨61903961184342329831484417683216779894790976960,36208748254226469911547255438022767854589201601,98⟩,⟨-419525261342790290681979771444541978346,22603366900471908923321332109344900791,135⟩,⟨-1576791338219521950010536492322,53359812029663715603681025333,4418⟩,⟨10308413674656,-6189054358890,9966⟩,⟨0,0,4102212⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast36Shell13Block0 : fourCells 1 22218 13 0 = fast36Blocks13 0 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast36Shell13Block1 : fourCells 1 22218 13 1 = fast36Blocks13 1 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast36Shell13Block2 : fourCells 1 22218 13 2 = fast36Blocks13 2 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast36Shell13Block3 : fourCells 1 22218 13 3 = fast36Blocks13 3 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast36Shell13Block4 : fourCells 1 22218 13 4 = fast36Blocks13 4 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast36Shell13Block5 : fourCells 1 22218 13 5 = fast36Blocks13 5 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast36Shell13Block6 : fourCells 1 22218 13 6 = fast36Blocks13 6 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast36Shell13Block7 : fourCells 1 22218 13 7 = fast36Blocks13 7 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast36Shell13Block8 : fourCells 1 22218 13 8 = fast36Blocks13 8 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast36Shell13Block9 : fourCells 1 22218 13 9 = fast36Blocks13 9 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast36Shell13Block10 : fourCells 1 22218 13 10 = fast36Blocks13 10 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast36Shell13Block11 : fourCells 1 22218 13 11 = fast36Blocks13 11 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast36Shell13 : weightedShellBall 1 22218 13 = fast36Shells 13 := by
  apply shell_from_blocks 1 22218 13 fast36Blocks13 _ _ (by decide +kernel) (by decide +kernel)
  intro b
  fin_cases b
  · exact fast36Shell13Block0
  · exact fast36Shell13Block1
  · exact fast36Shell13Block2
  · exact fast36Shell13Block3
  · exact fast36Shell13Block4
  · exact fast36Shell13Block5
  · exact fast36Shell13Block6
  · exact fast36Shell13Block7
  · exact fast36Shell13Block8
  · exact fast36Shell13Block9
  · exact fast36Shell13Block10
  · exact fast36Shell13Block11
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast36Shell14 : weightedShellBall 1 22218 14 = fast36Shells 14 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast36Shell15 : weightedShellBall 1 22218 15 = fast36Shells 15 := by decide +kernel


end A263979EndpointRuntime
namespace A263979EndpointRuntime



private def fast36Blocks16 : Fin 12 → Ball := ![⟨4383737434942951246567442095266425982264805,2049048655621766960024193012513761473317620,117⟩,⟨-248324909733352924284232575161316,29938380628567234102571875479439,176⟩,⟨-8354048267829407126889,708962154348512118270,12458⟩,⟨0,0,27744⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast36Shell16Block0 : fourCells 1 22218 16 0 = fast36Blocks16 0 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast36Shell16Block1 : fourCells 1 22218 16 1 = fast36Blocks16 1 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast36Shell16Block2 : fourCells 1 22218 16 2 = fast36Blocks16 2 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast36Shell16Block3 : fourCells 1 22218 16 3 = fast36Blocks16 3 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast36Shell16Block4 : fourCells 1 22218 16 4 = fast36Blocks16 4 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast36Shell16Block5 : fourCells 1 22218 16 5 = fast36Blocks16 5 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast36Shell16Block6 : fourCells 1 22218 16 6 = fast36Blocks16 6 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast36Shell16Block7 : fourCells 1 22218 16 7 = fast36Blocks16 7 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast36Shell16Block8 : fourCells 1 22218 16 8 = fast36Blocks16 8 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast36Shell16Block9 : fourCells 1 22218 16 9 = fast36Blocks16 9 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast36Shell16Block10 : fourCells 1 22218 16 10 = fast36Blocks16 10 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast36Shell16Block11 : fourCells 1 22218 16 11 = fast36Blocks16 11 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast36Shell16 : weightedShellBall 1 22218 16 = fast36Shells 16 := by
  apply shell_from_blocks 1 22218 16 fast36Blocks16 _ _ (by decide +kernel) (by decide +kernel)
  intro b
  fin_cases b
  · exact fast36Shell16Block0
  · exact fast36Shell16Block1
  · exact fast36Shell16Block2
  · exact fast36Shell16Block3
  · exact fast36Shell16Block4
  · exact fast36Shell16Block5
  · exact fast36Shell16Block6
  · exact fast36Shell16Block7
  · exact fast36Shell16Block8
  · exact fast36Shell16Block9
  · exact fast36Shell16Block10
  · exact fast36Shell16Block11

private def fast36Blocks17 : Fin 12 → Ball := ![⟨181376405061039378698760372335223606186323,79477728981316388155818577679488115801613,125⟩,⟨-2099285111930074782467098482896,289594243343282804020628141655,194⟩,⟨-14675900944623288595,1438514374994597825,17767⟩,⟨0,0,39360⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast36Shell17Block0 : fourCells 1 22218 17 0 = fast36Blocks17 0 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast36Shell17Block1 : fourCells 1 22218 17 1 = fast36Blocks17 1 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast36Shell17Block2 : fourCells 1 22218 17 2 = fast36Blocks17 2 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast36Shell17Block3 : fourCells 1 22218 17 3 = fast36Blocks17 3 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast36Shell17Block4 : fourCells 1 22218 17 4 = fast36Blocks17 4 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast36Shell17Block5 : fourCells 1 22218 17 5 = fast36Blocks17 5 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast36Shell17Block6 : fourCells 1 22218 17 6 = fast36Blocks17 6 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast36Shell17Block7 : fourCells 1 22218 17 7 = fast36Blocks17 7 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast36Shell17Block8 : fourCells 1 22218 17 8 = fast36Blocks17 8 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast36Shell17Block9 : fourCells 1 22218 17 9 = fast36Blocks17 9 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast36Shell17Block10 : fourCells 1 22218 17 10 = fast36Blocks17 10 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast36Shell17Block11 : fourCells 1 22218 17 11 = fast36Blocks17 11 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast36Shell17 : weightedShellBall 1 22218 17 = fast36Shells 17 := by
  apply shell_from_blocks 1 22218 17 fast36Blocks17 _ _ (by decide +kernel) (by decide +kernel)
  intro b
  fin_cases b
  · exact fast36Shell17Block0
  · exact fast36Shell17Block1
  · exact fast36Shell17Block2
  · exact fast36Shell17Block3
  · exact fast36Shell17Block4
  · exact fast36Shell17Block5
  · exact fast36Shell17Block6
  · exact fast36Shell17Block7
  · exact fast36Shell17Block8
  · exact fast36Shell17Block9
  · exact fast36Shell17Block10
  · exact fast36Shell17Block11

private def fast36Blocks18 : Fin 12 → Ball := ![⟨7509301822539619455275491848213805365300,3097114562688968767245683816633008294430,136⟩,⟨-17800109658378880937961661452,2733115522863133887080245799,213⟩,⟨-25865383293340088,2839088550841410,25450⟩,⟨0,0,38193⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast36Shell18Block0 : fourCells 1 22218 18 0 = fast36Blocks18 0 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast36Shell18Block1 : fourCells 1 22218 18 1 = fast36Blocks18 1 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast36Shell18Block2 : fourCells 1 22218 18 2 = fast36Blocks18 2 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast36Shell18Block3 : fourCells 1 22218 18 3 = fast36Blocks18 3 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast36Shell18Block4 : fourCells 1 22218 18 4 = fast36Blocks18 4 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast36Shell18Block5 : fourCells 1 22218 18 5 = fast36Blocks18 5 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast36Shell18Block6 : fourCells 1 22218 18 6 = fast36Blocks18 6 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast36Shell18Block7 : fourCells 1 22218 18 7 = fast36Blocks18 7 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast36Shell18Block8 : fourCells 1 22218 18 8 = fast36Blocks18 8 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast36Shell18Block9 : fourCells 1 22218 18 9 = fast36Blocks18 9 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast36Shell18Block10 : fourCells 1 22218 18 10 = fast36Blocks18 10 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast36Shell18Block11 : fourCells 1 22218 18 11 = fast36Blocks18 11 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast36Shell18 : weightedShellBall 1 22218 18 = fast36Shells 18 := by
  apply shell_from_blocks 1 22218 18 fast36Blocks18 _ _ (by decide +kernel) (by decide +kernel)
  intro b
  fin_cases b
  · exact fast36Shell18Block0
  · exact fast36Shell18Block1
  · exact fast36Shell18Block2
  · exact fast36Shell18Block3
  · exact fast36Shell18Block4
  · exact fast36Shell18Block5
  · exact fast36Shell18Block6
  · exact fast36Shell18Block7
  · exact fast36Shell18Block8
  · exact fast36Shell18Block9
  · exact fast36Shell18Block10
  · exact fast36Shell18Block11
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast36Shell19 : weightedShellBall 1 22218 19 = fast36Shells 19 := by decide +kernel


end A263979EndpointRuntime
namespace A263979EndpointRuntime



private def fast36Blocks20 : Fin 12 → Ball := ![⟨12905430464177762379828413780153225668,4763594249435514115072464534747496864,162⟩,⟨-1290114605835691563302190,232697935094180669230809,268⟩,⟨-81033218567,10521890945,52644⟩,⟨0,0,19929⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast36Shell20Block0 : fourCells 1 22218 20 0 = fast36Blocks20 0 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast36Shell20Block1 : fourCells 1 22218 20 1 = fast36Blocks20 1 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast36Shell20Block2 : fourCells 1 22218 20 2 = fast36Blocks20 2 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast36Shell20Block3 : fourCells 1 22218 20 3 = fast36Blocks20 3 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast36Shell20Block4 : fourCells 1 22218 20 4 = fast36Blocks20 4 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast36Shell20Block5 : fourCells 1 22218 20 5 = fast36Blocks20 5 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast36Shell20Block6 : fourCells 1 22218 20 6 = fast36Blocks20 6 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast36Shell20Block7 : fourCells 1 22218 20 7 = fast36Blocks20 7 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast36Shell20Block8 : fourCells 1 22218 20 8 = fast36Blocks20 8 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast36Shell20Block9 : fourCells 1 22218 20 9 = fast36Blocks20 9 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast36Shell20Block10 : fourCells 1 22218 20 10 = fast36Blocks20 10 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast36Shell20Block11 : fourCells 1 22218 20 11 = fast36Blocks20 11 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast36Shell20 : weightedShellBall 1 22218 20 = fast36Shells 20 := by
  apply shell_from_blocks 1 22218 20 fast36Blocks20 _ _ (by decide +kernel) (by decide +kernel)
  intro b
  fin_cases b
  · exact fast36Shell20Block0
  · exact fast36Shell20Block1
  · exact fast36Shell20Block2
  · exact fast36Shell20Block3
  · exact fast36Shell20Block4
  · exact fast36Shell20Block5
  · exact fast36Shell20Block6
  · exact fast36Shell20Block7
  · exact fast36Shell20Block8
  · exact fast36Shell20Block9
  · exact fast36Shell20Block10
  · exact fast36Shell20Block11
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast36Shell21 : weightedShellBall 1 22218 21 = fast36Shells 21 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast36Shell22 : weightedShellBall 1 22218 22 = fast36Shells 22 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast36Shell23 : weightedShellBall 1 22218 23 = fast36Shells 23 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast36Shell24 : weightedShellBall 1 22218 24 = fast36Shells 24 := by decide +kernel

private def fast36Blocks25 : Fin 12 → Ball := ![⟨1608573111005777918860824246400,470490755709416451832109441254,287⟩,⟨-59944857868374,13768755510082,525⟩,⟨0,0,240086⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast36Shell25Block0 : fourCells 1 22218 25 0 = fast36Blocks25 0 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast36Shell25Block1 : fourCells 1 22218 25 1 = fast36Blocks25 1 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast36Shell25Block2 : fourCells 1 22218 25 2 = fast36Blocks25 2 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast36Shell25Block3 : fourCells 1 22218 25 3 = fast36Blocks25 3 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast36Shell25Block4 : fourCells 1 22218 25 4 = fast36Blocks25 4 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast36Shell25Block5 : fourCells 1 22218 25 5 = fast36Blocks25 5 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast36Shell25Block6 : fourCells 1 22218 25 6 = fast36Blocks25 6 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast36Shell25Block7 : fourCells 1 22218 25 7 = fast36Blocks25 7 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast36Shell25Block8 : fourCells 1 22218 25 8 = fast36Blocks25 8 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast36Shell25Block9 : fourCells 1 22218 25 9 = fast36Blocks25 9 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast36Shell25Block10 : fourCells 1 22218 25 10 = fast36Blocks25 10 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast36Shell25Block11 : fourCells 1 22218 25 11 = fast36Blocks25 11 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast36Shell25 : weightedShellBall 1 22218 25 = fast36Shells 25 := by
  apply shell_from_blocks 1 22218 25 fast36Blocks25 _ _ (by decide +kernel) (by decide +kernel)
  intro b
  fin_cases b
  · exact fast36Shell25Block0
  · exact fast36Shell25Block1
  · exact fast36Shell25Block2
  · exact fast36Shell25Block3
  · exact fast36Shell25Block4
  · exact fast36Shell25Block5
  · exact fast36Shell25Block6
  · exact fast36Shell25Block7
  · exact fast36Shell25Block8
  · exact fast36Shell25Block9
  · exact fast36Shell25Block10
  · exact fast36Shell25Block11

private def fast36Blocks26 : Fin 12 → Ball := ![⟨67127816781601810565526874528,18852458366168174831917087246,327⟩,⟨-517005278690,122737522870,610⟩,⟨0,0,206723⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast36Shell26Block0 : fourCells 1 22218 26 0 = fast36Blocks26 0 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast36Shell26Block1 : fourCells 1 22218 26 1 = fast36Blocks26 1 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast36Shell26Block2 : fourCells 1 22218 26 2 = fast36Blocks26 2 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast36Shell26Block3 : fourCells 1 22218 26 3 = fast36Blocks26 3 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast36Shell26Block4 : fourCells 1 22218 26 4 = fast36Blocks26 4 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast36Shell26Block5 : fourCells 1 22218 26 5 = fast36Blocks26 5 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast36Shell26Block6 : fourCells 1 22218 26 6 = fast36Blocks26 6 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast36Shell26Block7 : fourCells 1 22218 26 7 = fast36Blocks26 7 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast36Shell26Block8 : fourCells 1 22218 26 8 = fast36Blocks26 8 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast36Shell26Block9 : fourCells 1 22218 26 9 = fast36Blocks26 9 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast36Shell26Block10 : fourCells 1 22218 26 10 = fast36Blocks26 10 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast36Shell26Block11 : fourCells 1 22218 26 11 = fast36Blocks26 11 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast36Shell26 : weightedShellBall 1 22218 26 = fast36Shells 26 := by
  apply shell_from_blocks 1 22218 26 fast36Blocks26 _ _ (by decide +kernel) (by decide +kernel)
  intro b
  fin_cases b
  · exact fast36Shell26Block0
  · exact fast36Shell26Block1
  · exact fast36Shell26Block2
  · exact fast36Shell26Block3
  · exact fast36Shell26Block4
  · exact fast36Shell26Block5
  · exact fast36Shell26Block6
  · exact fast36Shell26Block7
  · exact fast36Shell26Block8
  · exact fast36Shell26Block9
  · exact fast36Shell26Block10
  · exact fast36Shell26Block11
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast36Shell27 : weightedShellBall 1 22218 27 = fast36Shells 27 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast36Shell28 : weightedShellBall 1 22218 28 = fast36Shells 28 := by decide +kernel

private def fast36Blocks29 : Fin 12 → Ball := ![⟨4906111439045439172127283,1230907921259284730426901,505⟩,⟨-334542,86149,971⟩,⟨0,0,301329⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast36Shell29Block0 : fourCells 1 22218 29 0 = fast36Blocks29 0 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast36Shell29Block1 : fourCells 1 22218 29 1 = fast36Blocks29 1 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast36Shell29Block2 : fourCells 1 22218 29 2 = fast36Blocks29 2 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast36Shell29Block3 : fourCells 1 22218 29 3 = fast36Blocks29 3 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast36Shell29Block4 : fourCells 1 22218 29 4 = fast36Blocks29 4 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast36Shell29Block5 : fourCells 1 22218 29 5 = fast36Blocks29 5 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast36Shell29Block6 : fourCells 1 22218 29 6 = fast36Blocks29 6 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast36Shell29Block7 : fourCells 1 22218 29 7 = fast36Blocks29 7 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast36Shell29Block8 : fourCells 1 22218 29 8 = fast36Blocks29 8 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast36Shell29Block9 : fourCells 1 22218 29 9 = fast36Blocks29 9 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast36Shell29Block10 : fourCells 1 22218 29 10 = fast36Blocks29 10 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast36Shell29Block11 : fourCells 1 22218 29 11 = fast36Blocks29 11 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast36Shell29 : weightedShellBall 1 22218 29 = fast36Shells 29 := by
  apply shell_from_blocks 1 22218 29 fast36Blocks29 _ _ (by decide +kernel) (by decide +kernel)
  intro b
  fin_cases b
  · exact fast36Shell29Block0
  · exact fast36Shell29Block1
  · exact fast36Shell29Block2
  · exact fast36Shell29Block3
  · exact fast36Shell29Block4
  · exact fast36Shell29Block5
  · exact fast36Shell29Block6
  · exact fast36Shell29Block7
  · exact fast36Shell29Block8
  · exact fast36Shell29Block9
  · exact fast36Shell29Block10
  · exact fast36Shell29Block11
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast36Shell30 : weightedShellBall 1 22218 30 = fast36Shells 30 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast36Shell31 : weightedShellBall 1 22218 31 = fast36Shells 31 := by decide +kernel


end A263979EndpointRuntime
namespace A263979EndpointRuntime



private def fast36Blocks32 : Fin 12 → Ball := ![⟨361355978990396935448,81929136430069657308,807⟩,⟨0,0,1585⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast36Shell32Block0 : fourCells 1 22218 32 0 = fast36Blocks32 0 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast36Shell32Block1 : fourCells 1 22218 32 1 = fast36Blocks32 1 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast36Shell32Block2 : fourCells 1 22218 32 2 = fast36Blocks32 2 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast36Shell32Block3 : fourCells 1 22218 32 3 = fast36Blocks32 3 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast36Shell32Block4 : fourCells 1 22218 32 4 = fast36Blocks32 4 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast36Shell32Block5 : fourCells 1 22218 32 5 = fast36Blocks32 5 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast36Shell32Block6 : fourCells 1 22218 32 6 = fast36Blocks32 6 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast36Shell32Block7 : fourCells 1 22218 32 7 = fast36Blocks32 7 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast36Shell32Block8 : fourCells 1 22218 32 8 = fast36Blocks32 8 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast36Shell32Block9 : fourCells 1 22218 32 9 = fast36Blocks32 9 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast36Shell32Block10 : fourCells 1 22218 32 10 = fast36Blocks32 10 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast36Shell32Block11 : fourCells 1 22218 32 11 = fast36Blocks32 11 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast36Shell32 : weightedShellBall 1 22218 32 = fast36Shells 32 := by
  apply shell_from_blocks 1 22218 32 fast36Blocks32 _ _ (by decide +kernel) (by decide +kernel)
  intro b
  fin_cases b
  · exact fast36Shell32Block0
  · exact fast36Shell32Block1
  · exact fast36Shell32Block2
  · exact fast36Shell32Block3
  · exact fast36Shell32Block4
  · exact fast36Shell32Block5
  · exact fast36Shell32Block6
  · exact fast36Shell32Block7
  · exact fast36Shell32Block8
  · exact fast36Shell32Block9
  · exact fast36Shell32Block10
  · exact fast36Shell32Block11
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast36Shell33 : weightedShellBall 1 22218 33 = fast36Shells 33 := by decide +kernel

private def fast36Blocks34 : Fin 12 → Ball := ![⟨637392274166229525,135797051195521205,1123⟩,⟨0,0,2219⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast36Shell34Block0 : fourCells 1 22218 34 0 = fast36Blocks34 0 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast36Shell34Block1 : fourCells 1 22218 34 1 = fast36Blocks34 1 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast36Shell34Block2 : fourCells 1 22218 34 2 = fast36Blocks34 2 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast36Shell34Block3 : fourCells 1 22218 34 3 = fast36Blocks34 3 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast36Shell34Block4 : fourCells 1 22218 34 4 = fast36Blocks34 4 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast36Shell34Block5 : fourCells 1 22218 34 5 = fast36Blocks34 5 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast36Shell34Block6 : fourCells 1 22218 34 6 = fast36Blocks34 6 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast36Shell34Block7 : fourCells 1 22218 34 7 = fast36Blocks34 7 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast36Shell34Block8 : fourCells 1 22218 34 8 = fast36Blocks34 8 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast36Shell34Block9 : fourCells 1 22218 34 9 = fast36Blocks34 9 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast36Shell34Block10 : fourCells 1 22218 34 10 = fast36Blocks34 10 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast36Shell34Block11 : fourCells 1 22218 34 11 = fast36Blocks34 11 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast36Shell34 : weightedShellBall 1 22218 34 = fast36Shells 34 := by
  apply shell_from_blocks 1 22218 34 fast36Blocks34 _ _ (by decide +kernel) (by decide +kernel)
  intro b
  fin_cases b
  · exact fast36Shell34Block0
  · exact fast36Shell34Block1
  · exact fast36Shell34Block2
  · exact fast36Shell34Block3
  · exact fast36Shell34Block4
  · exact fast36Shell34Block5
  · exact fast36Shell34Block6
  · exact fast36Shell34Block7
  · exact fast36Shell34Block8
  · exact fast36Shell34Block9
  · exact fast36Shell34Block10
  · exact fast36Shell34Block11
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast36Shell35 : weightedShellBall 1 22218 35 = fast36Shells 35 := by decide +kernel

private def fast36Blocks36 : Fin 12 → Ball := ![⟨1127430384839026,226538356945781,1578⟩,⟨0,0,2159⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast36Shell36Block0 : fourCells 1 22218 36 0 = fast36Blocks36 0 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast36Shell36Block1 : fourCells 1 22218 36 1 = fast36Blocks36 1 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast36Shell36Block2 : fourCells 1 22218 36 2 = fast36Blocks36 2 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast36Shell36Block3 : fourCells 1 22218 36 3 = fast36Blocks36 3 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast36Shell36Block4 : fourCells 1 22218 36 4 = fast36Blocks36 4 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast36Shell36Block5 : fourCells 1 22218 36 5 = fast36Blocks36 5 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast36Shell36Block6 : fourCells 1 22218 36 6 = fast36Blocks36 6 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast36Shell36Block7 : fourCells 1 22218 36 7 = fast36Blocks36 7 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast36Shell36Block8 : fourCells 1 22218 36 8 = fast36Blocks36 8 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast36Shell36Block9 : fourCells 1 22218 36 9 = fast36Blocks36 9 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast36Shell36Block10 : fourCells 1 22218 36 10 = fast36Blocks36 10 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast36Shell36Block11 : fourCells 1 22218 36 11 = fast36Blocks36 11 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast36Shell36 : weightedShellBall 1 22218 36 = fast36Shells 36 := by
  apply shell_from_blocks 1 22218 36 fast36Blocks36 _ _ (by decide +kernel) (by decide +kernel)
  intro b
  fin_cases b
  · exact fast36Shell36Block0
  · exact fast36Shell36Block1
  · exact fast36Shell36Block2
  · exact fast36Shell36Block3
  · exact fast36Shell36Block4
  · exact fast36Shell36Block5
  · exact fast36Shell36Block6
  · exact fast36Shell36Block7
  · exact fast36Shell36Block8
  · exact fast36Shell36Block9
  · exact fast36Shell36Block10
  · exact fast36Shell36Block11

private def fast36Blocks37 : Fin 12 → Ball := ![⟨47462893293032,9273196490329,1875⟩,⟨0,0,1572⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast36Shell37Block0 : fourCells 1 22218 37 0 = fast36Blocks37 0 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast36Shell37Block1 : fourCells 1 22218 37 1 = fast36Blocks37 1 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast36Shell37Block2 : fourCells 1 22218 37 2 = fast36Blocks37 2 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast36Shell37Block3 : fourCells 1 22218 37 3 = fast36Blocks37 3 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast36Shell37Block4 : fourCells 1 22218 37 4 = fast36Blocks37 4 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast36Shell37Block5 : fourCells 1 22218 37 5 = fast36Blocks37 5 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast36Shell37Block6 : fourCells 1 22218 37 6 = fast36Blocks37 6 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast36Shell37Block7 : fourCells 1 22218 37 7 = fast36Blocks37 7 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast36Shell37Block8 : fourCells 1 22218 37 8 = fast36Blocks37 8 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast36Shell37Block9 : fourCells 1 22218 37 9 = fast36Blocks37 9 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast36Shell37Block10 : fourCells 1 22218 37 10 = fast36Blocks37 10 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast36Shell37Block11 : fourCells 1 22218 37 11 = fast36Blocks37 11 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast36Shell37 : weightedShellBall 1 22218 37 = fast36Shells 37 := by
  apply shell_from_blocks 1 22218 37 fast36Blocks37 _ _ (by decide +kernel) (by decide +kernel)
  intro b
  fin_cases b
  · exact fast36Shell37Block0
  · exact fast36Shell37Block1
  · exact fast36Shell37Block2
  · exact fast36Shell37Block3
  · exact fast36Shell37Block4
  · exact fast36Shell37Block5
  · exact fast36Shell37Block6
  · exact fast36Shell37Block7
  · exact fast36Shell37Block8
  · exact fast36Shell37Block9
  · exact fast36Shell37Block10
  · exact fast36Shell37Block11
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast36Shell38 : weightedShellBall 1 22218 38 = fast36Shells 38 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast36Shell39 : weightedShellBall 1 22218 39 = fast36Shells 39 := by decide +kernel

private def fast36Blocks40 : Fin 12 → Ball := ![⟨3553884049,641174495,3175⟩,⟨0,0,1206⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast36Shell40Block0 : fourCells 1 22218 40 0 = fast36Blocks40 0 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast36Shell40Block1 : fourCells 1 22218 40 1 = fast36Blocks40 1 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast36Shell40Block2 : fourCells 1 22218 40 2 = fast36Blocks40 2 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast36Shell40Block3 : fourCells 1 22218 40 3 = fast36Blocks40 3 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast36Shell40Block4 : fourCells 1 22218 40 4 = fast36Blocks40 4 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast36Shell40Block5 : fourCells 1 22218 40 5 = fast36Blocks40 5 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast36Shell40Block6 : fourCells 1 22218 40 6 = fast36Blocks40 6 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast36Shell40Block7 : fourCells 1 22218 40 7 = fast36Blocks40 7 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast36Shell40Block8 : fourCells 1 22218 40 8 = fast36Blocks40 8 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast36Shell40Block9 : fourCells 1 22218 40 9 = fast36Blocks40 9 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast36Shell40Block10 : fourCells 1 22218 40 10 = fast36Blocks40 10 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast36Shell40Block11 : fourCells 1 22218 40 11 = fast36Blocks40 11 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast36Shell40 : weightedShellBall 1 22218 40 = fast36Shells 40 := by
  apply shell_from_blocks 1 22218 40 fast36Blocks40 _ _ (by decide +kernel) (by decide +kernel)
  intro b
  fin_cases b
  · exact fast36Shell40Block0
  · exact fast36Shell40Block1
  · exact fast36Shell40Block2
  · exact fast36Shell40Block3
  · exact fast36Shell40Block4
  · exact fast36Shell40Block5
  · exact fast36Shell40Block6
  · exact fast36Shell40Block7
  · exact fast36Shell40Block8
  · exact fast36Shell40Block9
  · exact fast36Shell40Block10
  · exact fast36Shell40Block11

private def fast36Blocks41 : Fin 12 → Ball := ![⟨149958181,26381333,3805⟩,⟨0,0,2244⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast36Shell41Block0 : fourCells 1 22218 41 0 = fast36Blocks41 0 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast36Shell41Block1 : fourCells 1 22218 41 1 = fast36Blocks41 1 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast36Shell41Block2 : fourCells 1 22218 41 2 = fast36Blocks41 2 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast36Shell41Block3 : fourCells 1 22218 41 3 = fast36Blocks41 3 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast36Shell41Block4 : fourCells 1 22218 41 4 = fast36Blocks41 4 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast36Shell41Block5 : fourCells 1 22218 41 5 = fast36Blocks41 5 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast36Shell41Block6 : fourCells 1 22218 41 6 = fast36Blocks41 6 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast36Shell41Block7 : fourCells 1 22218 41 7 = fast36Blocks41 7 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast36Shell41Block8 : fourCells 1 22218 41 8 = fast36Blocks41 8 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast36Shell41Block9 : fourCells 1 22218 41 9 = fast36Blocks41 9 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast36Shell41Block10 : fourCells 1 22218 41 10 = fast36Blocks41 10 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast36Shell41Block11 : fourCells 1 22218 41 11 = fast36Blocks41 11 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast36Shell41 : weightedShellBall 1 22218 41 = fast36Shells 41 := by
  apply shell_from_blocks 1 22218 41 fast36Blocks41 _ _ (by decide +kernel) (by decide +kernel)
  intro b
  fin_cases b
  · exact fast36Shell41Block0
  · exact fast36Shell41Block1
  · exact fast36Shell41Block2
  · exact fast36Shell41Block3
  · exact fast36Shell41Block4
  · exact fast36Shell41Block5
  · exact fast36Shell41Block6
  · exact fast36Shell41Block7
  · exact fast36Shell41Block8
  · exact fast36Shell41Block9
  · exact fast36Shell41Block10
  · exact fast36Shell41Block11
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast36Shell42 : weightedShellBall 1 22218 42 = fast36Shells 42 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast36Shell43 : weightedShellBall 1 22218 43 = fast36Shells 43 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast36Shell44 : weightedShellBall 1 22218 44 = fast36Shells 44 := by decide +kernel

private def fast36Blocks45 : Fin 12 → Ball := ![⟨399,72,7837⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast36Shell45Block0 : fourCells 1 22218 45 0 = fast36Blocks45 0 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast36Shell45Block1 : fourCells 1 22218 45 1 = fast36Blocks45 1 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast36Shell45Block2 : fourCells 1 22218 45 2 = fast36Blocks45 2 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast36Shell45Block3 : fourCells 1 22218 45 3 = fast36Blocks45 3 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast36Shell45Block4 : fourCells 1 22218 45 4 = fast36Blocks45 4 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast36Shell45Block5 : fourCells 1 22218 45 5 = fast36Blocks45 5 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast36Shell45Block6 : fourCells 1 22218 45 6 = fast36Blocks45 6 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast36Shell45Block7 : fourCells 1 22218 45 7 = fast36Blocks45 7 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast36Shell45Block8 : fourCells 1 22218 45 8 = fast36Blocks45 8 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast36Shell45Block9 : fourCells 1 22218 45 9 = fast36Blocks45 9 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast36Shell45Block10 : fourCells 1 22218 45 10 = fast36Blocks45 10 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast36Shell45Block11 : fourCells 1 22218 45 11 = fast36Blocks45 11 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast36Shell45 : weightedShellBall 1 22218 45 = fast36Shells 45 := by
  apply shell_from_blocks 1 22218 45 fast36Blocks45 _ _ (by decide +kernel) (by decide +kernel)
  intro b
  fin_cases b
  · exact fast36Shell45Block0
  · exact fast36Shell45Block1
  · exact fast36Shell45Block2
  · exact fast36Shell45Block3
  · exact fast36Shell45Block4
  · exact fast36Shell45Block5
  · exact fast36Shell45Block6
  · exact fast36Shell45Block7
  · exact fast36Shell45Block8
  · exact fast36Shell45Block9
  · exact fast36Shell45Block10
  · exact fast36Shell45Block11
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast36Shell46 : weightedShellBall 1 22218 46 = fast36Shells 46 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast36Shell47 : weightedShellBall 1 22218 47 = fast36Shells 47 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast36Shell48 : weightedShellBall 1 22218 48 = fast36Shells 48 := by decide +kernel

private def fast36Blocks49 : Fin 12 → Ball := ![⟨0,0,12744⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast36Shell49Block0 : fourCells 1 22218 49 0 = fast36Blocks49 0 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast36Shell49Block1 : fourCells 1 22218 49 1 = fast36Blocks49 1 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast36Shell49Block2 : fourCells 1 22218 49 2 = fast36Blocks49 2 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast36Shell49Block3 : fourCells 1 22218 49 3 = fast36Blocks49 3 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast36Shell49Block4 : fourCells 1 22218 49 4 = fast36Blocks49 4 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast36Shell49Block5 : fourCells 1 22218 49 5 = fast36Blocks49 5 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast36Shell49Block6 : fourCells 1 22218 49 6 = fast36Blocks49 6 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast36Shell49Block7 : fourCells 1 22218 49 7 = fast36Blocks49 7 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast36Shell49Block8 : fourCells 1 22218 49 8 = fast36Blocks49 8 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast36Shell49Block9 : fourCells 1 22218 49 9 = fast36Blocks49 9 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast36Shell49Block10 : fourCells 1 22218 49 10 = fast36Blocks49 10 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast36Shell49Block11 : fourCells 1 22218 49 11 = fast36Blocks49 11 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast36Shell49 : weightedShellBall 1 22218 49 = fast36Shells 49 := by
  apply shell_from_blocks 1 22218 49 fast36Blocks49 _ _ (by decide +kernel) (by decide +kernel)
  intro b
  fin_cases b
  · exact fast36Shell49Block0
  · exact fast36Shell49Block1
  · exact fast36Shell49Block2
  · exact fast36Shell49Block3
  · exact fast36Shell49Block4
  · exact fast36Shell49Block5
  · exact fast36Shell49Block6
  · exact fast36Shell49Block7
  · exact fast36Shell49Block8
  · exact fast36Shell49Block9
  · exact fast36Shell49Block10
  · exact fast36Shell49Block11


end A263979EndpointRuntime
namespace A263979EndpointRuntime



private def fast36Blocks50 : Fin 12 → Ball := ![⟨0,0,14157⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast36Shell50Block0 : fourCells 1 22218 50 0 = fast36Blocks50 0 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast36Shell50Block1 : fourCells 1 22218 50 1 = fast36Blocks50 1 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast36Shell50Block2 : fourCells 1 22218 50 2 = fast36Blocks50 2 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast36Shell50Block3 : fourCells 1 22218 50 3 = fast36Blocks50 3 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast36Shell50Block4 : fourCells 1 22218 50 4 = fast36Blocks50 4 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast36Shell50Block5 : fourCells 1 22218 50 5 = fast36Blocks50 5 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast36Shell50Block6 : fourCells 1 22218 50 6 = fast36Blocks50 6 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast36Shell50Block7 : fourCells 1 22218 50 7 = fast36Blocks50 7 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast36Shell50Block8 : fourCells 1 22218 50 8 = fast36Blocks50 8 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast36Shell50Block9 : fourCells 1 22218 50 9 = fast36Blocks50 9 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast36Shell50Block10 : fourCells 1 22218 50 10 = fast36Blocks50 10 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast36Shell50Block11 : fourCells 1 22218 50 11 = fast36Blocks50 11 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast36Shell50 : weightedShellBall 1 22218 50 = fast36Shells 50 := by
  apply shell_from_blocks 1 22218 50 fast36Blocks50 _ _ (by decide +kernel) (by decide +kernel)
  intro b
  fin_cases b
  · exact fast36Shell50Block0
  · exact fast36Shell50Block1
  · exact fast36Shell50Block2
  · exact fast36Shell50Block3
  · exact fast36Shell50Block4
  · exact fast36Shell50Block5
  · exact fast36Shell50Block6
  · exact fast36Shell50Block7
  · exact fast36Shell50Block8
  · exact fast36Shell50Block9
  · exact fast36Shell50Block10
  · exact fast36Shell50Block11
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast36Shell51 : weightedShellBall 1 22218 51 = fast36Shells 51 := by decide +kernel

private def fast36Blocks52 : Fin 12 → Ball := ![⟨0,0,13159⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast36Shell52Block0 : fourCells 1 22218 52 0 = fast36Blocks52 0 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast36Shell52Block1 : fourCells 1 22218 52 1 = fast36Blocks52 1 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast36Shell52Block2 : fourCells 1 22218 52 2 = fast36Blocks52 2 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast36Shell52Block3 : fourCells 1 22218 52 3 = fast36Blocks52 3 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast36Shell52Block4 : fourCells 1 22218 52 4 = fast36Blocks52 4 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast36Shell52Block5 : fourCells 1 22218 52 5 = fast36Blocks52 5 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast36Shell52Block6 : fourCells 1 22218 52 6 = fast36Blocks52 6 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast36Shell52Block7 : fourCells 1 22218 52 7 = fast36Blocks52 7 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast36Shell52Block8 : fourCells 1 22218 52 8 = fast36Blocks52 8 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast36Shell52Block9 : fourCells 1 22218 52 9 = fast36Blocks52 9 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast36Shell52Block10 : fourCells 1 22218 52 10 = fast36Blocks52 10 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast36Shell52Block11 : fourCells 1 22218 52 11 = fast36Blocks52 11 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast36Shell52 : weightedShellBall 1 22218 52 = fast36Shells 52 := by
  apply shell_from_blocks 1 22218 52 fast36Blocks52 _ _ (by decide +kernel) (by decide +kernel)
  intro b
  fin_cases b
  · exact fast36Shell52Block0
  · exact fast36Shell52Block1
  · exact fast36Shell52Block2
  · exact fast36Shell52Block3
  · exact fast36Shell52Block4
  · exact fast36Shell52Block5
  · exact fast36Shell52Block6
  · exact fast36Shell52Block7
  · exact fast36Shell52Block8
  · exact fast36Shell52Block9
  · exact fast36Shell52Block10
  · exact fast36Shell52Block11

private def fast36Blocks53 : Fin 12 → Ball := ![⟨0,0,15847⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast36Shell53Block0 : fourCells 1 22218 53 0 = fast36Blocks53 0 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast36Shell53Block1 : fourCells 1 22218 53 1 = fast36Blocks53 1 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast36Shell53Block2 : fourCells 1 22218 53 2 = fast36Blocks53 2 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast36Shell53Block3 : fourCells 1 22218 53 3 = fast36Blocks53 3 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast36Shell53Block4 : fourCells 1 22218 53 4 = fast36Blocks53 4 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast36Shell53Block5 : fourCells 1 22218 53 5 = fast36Blocks53 5 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast36Shell53Block6 : fourCells 1 22218 53 6 = fast36Blocks53 6 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast36Shell53Block7 : fourCells 1 22218 53 7 = fast36Blocks53 7 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast36Shell53Block8 : fourCells 1 22218 53 8 = fast36Blocks53 8 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast36Shell53Block9 : fourCells 1 22218 53 9 = fast36Blocks53 9 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast36Shell53Block10 : fourCells 1 22218 53 10 = fast36Blocks53 10 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast36Shell53Block11 : fourCells 1 22218 53 11 = fast36Blocks53 11 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast36Shell53 : weightedShellBall 1 22218 53 = fast36Shells 53 := by
  apply shell_from_blocks 1 22218 53 fast36Blocks53 _ _ (by decide +kernel) (by decide +kernel)
  intro b
  fin_cases b
  · exact fast36Shell53Block0
  · exact fast36Shell53Block1
  · exact fast36Shell53Block2
  · exact fast36Shell53Block3
  · exact fast36Shell53Block4
  · exact fast36Shell53Block5
  · exact fast36Shell53Block6
  · exact fast36Shell53Block7
  · exact fast36Shell53Block8
  · exact fast36Shell53Block9
  · exact fast36Shell53Block10
  · exact fast36Shell53Block11
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast36Shell54 : weightedShellBall 1 22218 54 = fast36Shells 54 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast36Shell55 : weightedShellBall 1 22218 55 = fast36Shells 55 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast36Shell56 : weightedShellBall 1 22218 56 = fast36Shells 56 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast36Shell57 : weightedShellBall 1 22218 57 = fast36Shells 57 := by decide +kernel

private def fast36Blocks58 : Fin 12 → Ball := ![⟨0,0,18916⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast36Shell58Block0 : fourCells 1 22218 58 0 = fast36Blocks58 0 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast36Shell58Block1 : fourCells 1 22218 58 1 = fast36Blocks58 1 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast36Shell58Block2 : fourCells 1 22218 58 2 = fast36Blocks58 2 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast36Shell58Block3 : fourCells 1 22218 58 3 = fast36Blocks58 3 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast36Shell58Block4 : fourCells 1 22218 58 4 = fast36Blocks58 4 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast36Shell58Block5 : fourCells 1 22218 58 5 = fast36Blocks58 5 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast36Shell58Block6 : fourCells 1 22218 58 6 = fast36Blocks58 6 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast36Shell58Block7 : fourCells 1 22218 58 7 = fast36Blocks58 7 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast36Shell58Block8 : fourCells 1 22218 58 8 = fast36Blocks58 8 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast36Shell58Block9 : fourCells 1 22218 58 9 = fast36Blocks58 9 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast36Shell58Block10 : fourCells 1 22218 58 10 = fast36Blocks58 10 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast36Shell58Block11 : fourCells 1 22218 58 11 = fast36Blocks58 11 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast36Shell58 : weightedShellBall 1 22218 58 = fast36Shells 58 := by
  apply shell_from_blocks 1 22218 58 fast36Blocks58 _ _ (by decide +kernel) (by decide +kernel)
  intro b
  fin_cases b
  · exact fast36Shell58Block0
  · exact fast36Shell58Block1
  · exact fast36Shell58Block2
  · exact fast36Shell58Block3
  · exact fast36Shell58Block4
  · exact fast36Shell58Block5
  · exact fast36Shell58Block6
  · exact fast36Shell58Block7
  · exact fast36Shell58Block8
  · exact fast36Shell58Block9
  · exact fast36Shell58Block10
  · exact fast36Shell58Block11
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast36Shell59 : weightedShellBall 1 22218 59 = fast36Shells 59 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast36Shell60 : weightedShellBall 1 22218 60 = fast36Shells 60 := by decide +kernel


end A263979EndpointRuntime
namespace A263979EndpointRuntime



set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast36Shells_correct : ∀ n : Fin 61, weightedShellBall 1 22218 n.val = fast36Shells n := by
  intro n
  fin_cases n
  · exact fast36Shell0
  · exact fast36Shell1
  · exact fast36Shell2
  · exact fast36Shell3
  · exact fast36Shell4
  · exact fast36Shell5
  · exact fast36Shell6
  · exact fast36Shell7
  · exact fast36Shell8
  · exact fast36Shell9
  · exact fast36Shell10
  · exact fast36Shell11
  · exact fast36Shell12
  · exact fast36Shell13
  · exact fast36Shell14
  · exact fast36Shell15
  · exact fast36Shell16
  · exact fast36Shell17
  · exact fast36Shell18
  · exact fast36Shell19
  · exact fast36Shell20
  · exact fast36Shell21
  · exact fast36Shell22
  · exact fast36Shell23
  · exact fast36Shell24
  · exact fast36Shell25
  · exact fast36Shell26
  · exact fast36Shell27
  · exact fast36Shell28
  · exact fast36Shell29
  · exact fast36Shell30
  · exact fast36Shell31
  · exact fast36Shell32
  · exact fast36Shell33
  · exact fast36Shell34
  · exact fast36Shell35
  · exact fast36Shell36
  · exact fast36Shell37
  · exact fast36Shell38
  · exact fast36Shell39
  · exact fast36Shell40
  · exact fast36Shell41
  · exact fast36Shell42
  · exact fast36Shell43
  · exact fast36Shell44
  · exact fast36Shell45
  · exact fast36Shell46
  · exact fast36Shell47
  · exact fast36Shell48
  · exact fast36Shell49
  · exact fast36Shell50
  · exact fast36Shell51
  · exact fast36Shell52
  · exact fast36Shell53
  · exact fast36Shell54
  · exact fast36Shell55
  · exact fast36Shell56
  · exact fast36Shell57
  · exact fast36Shell58
  · exact fast36Shell59
  · exact fast36Shell60

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private def endpointCert36 : endpointGuard 1 8 false := by
  have h := endpointSum_eq_table 1 22218 fast36Shells fast36Shells_correct
  unfold endpointGuard
  rw [show endpointMilli 1 8 false = 22218 by decide, h]
  decide +kernel

end A263979EndpointRuntime
namespace A263979EndpointRuntime

def fast37Shells : Fin 61 → Ball := ![⟨0,0,0⟩,⟨-817827466446074278197159393378287396478338368721016632657437816,13141782516205667539680505673114715038273283582667935105499464432,44676980164⟩,⟨746139847662619383985053060548918437095235545964674434598027648,9122504246089140005317450752934473179099094572797157374594582592,31760081856⟩,⟨0,0,0⟩,⟨92211430387884690447079916855846083263075627779912282415185920,242341802606283585713375502283825327000831035052831180977508352,21342554112⟩,⟨-20532051372143783584061056763301882126039563915655067593311880,-38570217001589827910134917628578641141718621480491234203511136,163483052040⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨7764551482670051546906535829280488411600383062951805452288,7905552965160075560419012039126248726011296973611306434560,13244530688⟩,⟨533051064094274758008133313923364917531494144469519061748,471961491738244233970983718771632767709616831482908730408,34002671184⟩,⟨-57854457076409131816857738146548280110670046160506041856,-45353834615574160555496028260096639102842925162859042048,109050448896⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨-118357658778982543060174875360305616563848780710592,-69232720465610784169424197079089651622762777845680,7876723000⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨1149152024237967271220375176820304316978326929408,537161671128678384874854872385663710943082708992,10621288448⟩,⟨-45965922997623960894370567744577337856589106184,-20142826021252065085552286610428281913547458904,14566764496⟩,⟨3153144911073854065945970461366268505916814976,1300532975183472443380751041311156703655845056,26870916672⟩,⟨0,0,0⟩,⟨-13928630355841223407993466712645614043607040,-5141506198526412798777178108466135836104704,78795083776⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨4634530342997822381529778504620610560,1355612736278962653625102494515616912,694086813420⟩,⟨-2053560771956285100946865012060928,-576756689165618012402604601657344,6353163008⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨-27627894405061717777397168493472,-6931951898119452704614392544104,1705291643992⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨1515630210525365092992679936,343649699742435085505265664,10032775168⟩,⟨0,0,0⟩,⟨-2584559556908054836257152,-550667779409115120773504,13551515904⟩,⟨0,0,0⟩,⟨7574574188861133935616,1522053112030467397632,25106899968⟩,⟨175787170751117251904,34346461432882351312,12766612536⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨-61370912418594816,-11072740876877824,75654332416⟩,⟨2146148960532640,377577536192480,86571400712⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨-11036809224,-1991604672,216808297488⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,293866495776⟩,⟨0,0,652664318592⟩,⟨0,0,0⟩,⟨0,0,6441451520⟩,⟨0,0,609833001544⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,1704362470912⟩,⟨0,0,0⟩,⟨0,0,0⟩]

end A263979EndpointRuntime
namespace A263979EndpointRuntime



set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast37Shell0 : weightedShellBall 1 22219 0 = fast37Shells 0 := by decide +kernel

private def fast37Blocks1 : Fin 12 → Ball := ![⟨1554308433732341536749836658457148599092468085605339447410250816,7171202913359320047382895265470111861630300099915065111726571683,2573⟩,⟨-532836382228635769077720870137333831139140113689482208086523174,-890895127755137247959769794909781684102392727462353273204849785,2197⟩,⟨-1919154098760132359122014300023981896160854240074339752418304218,-3492210458715354487801256917655757861481649049012763765066988970,2601⟩,⟨585739812848524796727743567177864783149822273752541948350006580,424856785377264793127433883769710675616909105083364989888574468,711⟩,⟨108814313525378747716582785926829742982742071255784027002177442,72413760171343384827679323195018276288736290447725863478552567,4175⟩,⟨-1321172851358740374712947402862069326572942820337849802067505,76768997177377025264286640603862289711013460747546898665861,8523⟩,⟨-7772969153741458978210317130143493374456047087717923955618,987705205981880150736349399949569527116657886781875059286,134799⟩,⟨91516066859239715085136248650840092903239503598363575,-88402062085470223139965953250317647153832398924317298,343364⟩,⟨892430733767424295308510111588641722692185348802,-901476800205377450301724364366567190590198972626,9078506⟩,⟨-14534538590822448458512566890984675074,63936789932607410522586760881667113778,25444068⟩,⟨-563178493195067357494981080,2124450537711572628235457144,3060695016⟩,⟨0,0,8073528508⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast37Shell1Block0 : fourCells 1 22219 1 0 = fast37Blocks1 0 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast37Shell1Block1 : fourCells 1 22219 1 1 = fast37Blocks1 1 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast37Shell1Block2 : fourCells 1 22219 1 2 = fast37Blocks1 2 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast37Shell1Block3 : fourCells 1 22219 1 3 = fast37Blocks1 3 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast37Shell1Block4 : fourCells 1 22219 1 4 = fast37Blocks1 4 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast37Shell1Block5 : fourCells 1 22219 1 5 = fast37Blocks1 5 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast37Shell1Block6 : fourCells 1 22219 1 6 = fast37Blocks1 6 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast37Shell1Block7 : fourCells 1 22219 1 7 = fast37Blocks1 7 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast37Shell1Block8 : fourCells 1 22219 1 8 = fast37Blocks1 8 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast37Shell1Block9 : fourCells 1 22219 1 9 = fast37Blocks1 9 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast37Shell1Block10 : fourCells 1 22219 1 10 = fast37Blocks1 10 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast37Shell1Block11 : fourCells 1 22219 1 11 = fast37Blocks1 11 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast37Shell1 : weightedShellBall 1 22219 1 = fast37Shells 1 := by
  apply shell_from_blocks 1 22219 1 fast37Blocks1 _ _ (by decide +kernel) (by decide +kernel)
  intro b
  fin_cases b
  · exact fast37Shell1Block0
  · exact fast37Shell1Block1
  · exact fast37Shell1Block2
  · exact fast37Shell1Block3
  · exact fast37Shell1Block4
  · exact fast37Shell1Block5
  · exact fast37Shell1Block6
  · exact fast37Shell1Block7
  · exact fast37Shell1Block8
  · exact fast37Shell1Block9
  · exact fast37Shell1Block10
  · exact fast37Shell1Block11


end A263979EndpointRuntime
namespace A263979EndpointRuntime



private def fast37Blocks2 : Fin 12 → Ball := ![⟨34222425229242202887385328583714609502000335845416359930256187,172748038699749136547239454377279715770021865670212992601095077,132⟩,⟨-19003690401713513797891845799826634179417847264475937002101311,-25719741361825488853837557262394333292887028229473210648284299,95⟩,⟨-3617324883579095383043872030074742560372217097613983133472332,-4503637280392718343936981233951577989083750962513278325428941,292⟩,⟨56684526439729801976319312702004842578266134013830168090126,14406608373690127793578943555761615296257477580252814602442,556⟩,⟨340654374997214833482644516912707546990379046706607765672,62176735847794928990293559022367341665707164195482817434,6069⟩,⟨-5035843214565096053142466996800410826094430634533057,2502319248797990792664677829974470182506613089325981,12776⟩,⟨-49633927864052844142788991368306822924790637963,26062099694603399956294521214399848620662492600,424612⟩,⟨1466031310000976787651239080545567614,-2499512079089780478759878105839546091,1023069⟩,⟨52092518890989336349659246,-81980862785492495859033850,136939336⟩,⟨0,0,357844342⟩,⟨0,0,0⟩,⟨0,0,0⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast37Shell2Block0 : fourCells 1 22219 2 0 = fast37Blocks2 0 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast37Shell2Block1 : fourCells 1 22219 2 1 = fast37Blocks2 1 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast37Shell2Block2 : fourCells 1 22219 2 2 = fast37Blocks2 2 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast37Shell2Block3 : fourCells 1 22219 2 3 = fast37Blocks2 3 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast37Shell2Block4 : fourCells 1 22219 2 4 = fast37Blocks2 4 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast37Shell2Block5 : fourCells 1 22219 2 5 = fast37Blocks2 5 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast37Shell2Block6 : fourCells 1 22219 2 6 = fast37Blocks2 6 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast37Shell2Block7 : fourCells 1 22219 2 7 = fast37Blocks2 7 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast37Shell2Block8 : fourCells 1 22219 2 8 = fast37Blocks2 8 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast37Shell2Block9 : fourCells 1 22219 2 9 = fast37Blocks2 9 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast37Shell2Block10 : fourCells 1 22219 2 10 = fast37Blocks2 10 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast37Shell2Block11 : fourCells 1 22219 2 11 = fast37Blocks2 11 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast37Shell2 : weightedShellBall 1 22219 2 = fast37Shells 2 := by
  apply shell_from_blocks 1 22219 2 fast37Blocks2 _ _ (by decide +kernel) (by decide +kernel)
  intro b
  fin_cases b
  · exact fast37Shell2Block0
  · exact fast37Shell2Block1
  · exact fast37Shell2Block2
  · exact fast37Shell2Block3
  · exact fast37Shell2Block4
  · exact fast37Shell2Block5
  · exact fast37Shell2Block6
  · exact fast37Shell2Block7
  · exact fast37Shell2Block8
  · exact fast37Shell2Block9
  · exact fast37Shell2Block10
  · exact fast37Shell2Block11
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast37Shell3 : weightedShellBall 1 22219 3 = fast37Shells 3 := by decide +kernel


end A263979EndpointRuntime
namespace A263979EndpointRuntime



private def fast37Blocks4 : Fin 12 → Ball := ![⟨92259436721484423711342777632153190512739622116453190931347,238032891432287044613781278493238450981833613832948018519826,74⟩,⟨-2195690812854378450409098800869175791034347050908884060603,-1363806807331752766031880873654300896523336215688629701834,88⟩,⟨-13521166029975812144795707027684431522753412376096693550,-7167979076712116984023375224218520373000553985630441133,378⟩,⟨245566134555236166494554657835478730536784475935194,-38179330322436078087163091693438369209640716059018,779⟩,⟨2439010701526822348589263819536627850170783668,-435235111117934688068251588432618053689421739,18673⟩,⟨-95136622383413646842743823078687374,85726539396521138955372718684431418,37653⟩,⟨-3289236653320159189912602,2758199627060482412845828,6400662⟩,⟨0,0,14384031⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast37Shell4Block0 : fourCells 1 22219 4 0 = fast37Blocks4 0 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast37Shell4Block1 : fourCells 1 22219 4 1 = fast37Blocks4 1 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast37Shell4Block2 : fourCells 1 22219 4 2 = fast37Blocks4 2 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast37Shell4Block3 : fourCells 1 22219 4 3 = fast37Blocks4 3 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast37Shell4Block4 : fourCells 1 22219 4 4 = fast37Blocks4 4 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast37Shell4Block5 : fourCells 1 22219 4 5 = fast37Blocks4 5 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast37Shell4Block6 : fourCells 1 22219 4 6 = fast37Blocks4 6 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast37Shell4Block7 : fourCells 1 22219 4 7 = fast37Blocks4 7 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast37Shell4Block8 : fourCells 1 22219 4 8 = fast37Blocks4 8 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast37Shell4Block9 : fourCells 1 22219 4 9 = fast37Blocks4 9 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast37Shell4Block10 : fourCells 1 22219 4 10 = fast37Blocks4 10 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast37Shell4Block11 : fourCells 1 22219 4 11 = fast37Blocks4 11 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast37Shell4 : weightedShellBall 1 22219 4 = fast37Shells 4 := by
  apply shell_from_blocks 1 22219 4 fast37Blocks4 _ _ (by decide +kernel) (by decide +kernel)
  intro b
  fin_cases b
  · exact fast37Shell4Block0
  · exact fast37Shell4Block1
  · exact fast37Shell4Block2
  · exact fast37Shell4Block3
  · exact fast37Shell4Block4
  · exact fast37Shell4Block5
  · exact fast37Shell4Block6
  · exact fast37Shell4Block7
  · exact fast37Shell4Block8
  · exact fast37Shell4Block9
  · exact fast37Shell4Block10
  · exact fast37Shell4Block11


end A263979EndpointRuntime
namespace A263979EndpointRuntime



private def fast37Blocks5 : Fin 12 → Ball := ![⟨4889170411504317071191114599318910291361242774949604814177,9157030068523030987477143922851773962409497457396852699197,76⟩,⟨-19116154942284105282973665304715676067320228605763299055,-8487984958842581361507940166851483881401983826584380969,91⟩,⟨-23096202451940644558267778358560473832990892940611552,-8639160075931993590423655994717544533369358347321830,457⟩,⟨16079210828999131161811867700571035628871184627,-4248167249280560705425032939154402381841293369,964⟩,⟨6806150831469493928168851450538047321789,-1812300665169653758550485681213109662242,35334⟩,⟨-471517188666679748868194964,477677023777543249336756074,69989⟩,⟨-30831221709967,28280570386135,27282413⟩,⟨0,0,11387491⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast37Shell5Block0 : fourCells 1 22219 5 0 = fast37Blocks5 0 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast37Shell5Block1 : fourCells 1 22219 5 1 = fast37Blocks5 1 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast37Shell5Block2 : fourCells 1 22219 5 2 = fast37Blocks5 2 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast37Shell5Block3 : fourCells 1 22219 5 3 = fast37Blocks5 3 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast37Shell5Block4 : fourCells 1 22219 5 4 = fast37Blocks5 4 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast37Shell5Block5 : fourCells 1 22219 5 5 = fast37Blocks5 5 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast37Shell5Block6 : fourCells 1 22219 5 6 = fast37Blocks5 6 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast37Shell5Block7 : fourCells 1 22219 5 7 = fast37Blocks5 7 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast37Shell5Block8 : fourCells 1 22219 5 8 = fast37Blocks5 8 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast37Shell5Block9 : fourCells 1 22219 5 9 = fast37Blocks5 9 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast37Shell5Block10 : fourCells 1 22219 5 10 = fast37Blocks5 10 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast37Shell5Block11 : fourCells 1 22219 5 11 = fast37Blocks5 11 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast37Shell5 : weightedShellBall 1 22219 5 = fast37Shells 5 := by
  apply shell_from_blocks 1 22219 5 fast37Blocks5 _ _ (by decide +kernel) (by decide +kernel)
  intro b
  fin_cases b
  · exact fast37Shell5Block0
  · exact fast37Shell5Block1
  · exact fast37Shell5Block2
  · exact fast37Shell5Block3
  · exact fast37Shell5Block4
  · exact fast37Shell5Block5
  · exact fast37Shell5Block6
  · exact fast37Shell5Block7
  · exact fast37Shell5Block8
  · exact fast37Shell5Block9
  · exact fast37Shell5Block10
  · exact fast37Shell5Block11
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast37Shell6 : weightedShellBall 1 22219 6 = fast37Shells 6 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast37Shell7 : weightedShellBall 1 22219 7 = fast37Shells 7 := by decide +kernel


end A263979EndpointRuntime
namespace A263979EndpointRuntime



private def fast37Blocks8 : Fin 12 → Ball := ![⟨473921468265349099094408428093998742243032684715032968,482518330926014615766852584599564100851516813638609030,80⟩,⟨-10855200849224412908375351852494930886922294900582,-1670440587958760248245241216424850529989672310157,102⟩,⟨-108564111325658082684333145888923486672769131,-14230638912282364514256037583677165327828900,940⟩,⟨5152648428369433615494421892875023,-2341259565317653327295678795370067,2090⟩,⟨175400239626995166878754,-72280621551029793581691,278603⟩,⟨0,0,526567⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast37Shell8Block0 : fourCells 1 22219 8 0 = fast37Blocks8 0 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast37Shell8Block1 : fourCells 1 22219 8 1 = fast37Blocks8 1 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast37Shell8Block2 : fourCells 1 22219 8 2 = fast37Blocks8 2 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast37Shell8Block3 : fourCells 1 22219 8 3 = fast37Blocks8 3 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast37Shell8Block4 : fourCells 1 22219 8 4 = fast37Blocks8 4 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast37Shell8Block5 : fourCells 1 22219 8 5 = fast37Blocks8 5 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast37Shell8Block6 : fourCells 1 22219 8 6 = fast37Blocks8 6 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast37Shell8Block7 : fourCells 1 22219 8 7 = fast37Blocks8 7 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast37Shell8Block8 : fourCells 1 22219 8 8 = fast37Blocks8 8 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast37Shell8Block9 : fourCells 1 22219 8 9 = fast37Blocks8 9 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast37Shell8Block10 : fourCells 1 22219 8 10 = fast37Blocks8 10 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast37Shell8Block11 : fourCells 1 22219 8 11 = fast37Blocks8 11 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast37Shell8 : weightedShellBall 1 22219 8 = fast37Shells 8 := by
  apply shell_from_blocks 1 22219 8 fast37Blocks8 _ _ (by decide +kernel) (by decide +kernel)
  intro b
  fin_cases b
  · exact fast37Shell8Block0
  · exact fast37Shell8Block1
  · exact fast37Shell8Block2
  · exact fast37Shell8Block3
  · exact fast37Shell8Block4
  · exact fast37Shell8Block5
  · exact fast37Shell8Block6
  · exact fast37Shell8Block7
  · exact fast37Shell8Block8
  · exact fast37Shell8Block9
  · exact fast37Shell8Block10
  · exact fast37Shell8Block11

private def fast37Blocks9 : Fin 12 → Ball := ![⟨20311438951442376462902028290183223496923592625460810,17983604500228297205096661233673640954959649640236758,84⟩,⟨-89153428305770420680276833912173760675733982736,-8564446775756419344329162935793549580054355700,110⟩,⟨-183147128690625333353018358484061145185110,-15470771532504546085705608449043619596878,1247⟩,⟨365337202491648740569166293633,-180489364156162186804097902320,2795⟩,⟨538672258690123320,-237687160769353178,572117⟩,⟨0,0,719283⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast37Shell9Block0 : fourCells 1 22219 9 0 = fast37Blocks9 0 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast37Shell9Block1 : fourCells 1 22219 9 1 = fast37Blocks9 1 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast37Shell9Block2 : fourCells 1 22219 9 2 = fast37Blocks9 2 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast37Shell9Block3 : fourCells 1 22219 9 3 = fast37Blocks9 3 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast37Shell9Block4 : fourCells 1 22219 9 4 = fast37Blocks9 4 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast37Shell9Block5 : fourCells 1 22219 9 5 = fast37Blocks9 5 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast37Shell9Block6 : fourCells 1 22219 9 6 = fast37Blocks9 6 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast37Shell9Block7 : fourCells 1 22219 9 7 = fast37Blocks9 7 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast37Shell9Block8 : fourCells 1 22219 9 8 = fast37Blocks9 8 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast37Shell9Block9 : fourCells 1 22219 9 9 = fast37Blocks9 9 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast37Shell9Block10 : fourCells 1 22219 9 10 = fast37Blocks9 10 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast37Shell9Block11 : fourCells 1 22219 9 11 = fast37Blocks9 11 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast37Shell9 : weightedShellBall 1 22219 9 = fast37Shells 9 := by
  apply shell_from_blocks 1 22219 9 fast37Blocks9 _ _ (by decide +kernel) (by decide +kernel)
  intro b
  fin_cases b
  · exact fast37Shell9Block0
  · exact fast37Shell9Block1
  · exact fast37Shell9Block2
  · exact fast37Shell9Block3
  · exact fast37Shell9Block4
  · exact fast37Shell9Block5
  · exact fast37Shell9Block6
  · exact fast37Shell9Block7
  · exact fast37Shell9Block8
  · exact fast37Shell9Block9
  · exact fast37Shell9Block10
  · exact fast37Shell9Block11


end A263979EndpointRuntime
namespace A263979EndpointRuntime



private def fast37Blocks10 : Fin 12 → Ball := ![⟨857662870572479802784822225226373887370093532810398,672346967289231363044214943435722098804536029821099,87⟩,⟨-734121606549642800074137568107168578013093436,-35725320953779269571140213644809392483845570,112⟩,⟨-310933750748782132333474876860126134915,-14528164731467040450675730609907975798,1679⟩,⟨26242594940147310872139295,-13828103332360603305847582,3789⟩,⟨1676496382934,-779757512991,1186936⟩,⟨0,0,424013⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast37Shell10Block0 : fourCells 1 22219 10 0 = fast37Blocks10 0 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast37Shell10Block1 : fourCells 1 22219 10 1 = fast37Blocks10 1 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast37Shell10Block2 : fourCells 1 22219 10 2 = fast37Blocks10 2 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast37Shell10Block3 : fourCells 1 22219 10 3 = fast37Blocks10 3 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast37Shell10Block4 : fourCells 1 22219 10 4 = fast37Blocks10 4 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast37Shell10Block5 : fourCells 1 22219 10 5 = fast37Blocks10 5 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast37Shell10Block6 : fourCells 1 22219 10 6 = fast37Blocks10 6 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast37Shell10Block7 : fourCells 1 22219 10 7 = fast37Blocks10 7 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast37Shell10Block8 : fourCells 1 22219 10 8 = fast37Blocks10 8 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast37Shell10Block9 : fourCells 1 22219 10 9 = fast37Blocks10 9 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast37Shell10Block10 : fourCells 1 22219 10 10 = fast37Blocks10 10 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast37Shell10Block11 : fourCells 1 22219 10 11 = fast37Blocks10 11 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast37Shell10 : weightedShellBall 1 22219 10 = fast37Shells 10 := by
  apply shell_from_blocks 1 22219 10 fast37Blocks10 _ _ (by decide +kernel) (by decide +kernel)
  intro b
  fin_cases b
  · exact fast37Shell10Block0
  · exact fast37Shell10Block1
  · exact fast37Shell10Block2
  · exact fast37Shell10Block3
  · exact fast37Shell10Block4
  · exact fast37Shell10Block5
  · exact fast37Shell10Block6
  · exact fast37Shell10Block7
  · exact fast37Shell10Block8
  · exact fast37Shell10Block9
  · exact fast37Shell10Block10
  · exact fast37Shell10Block11
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast37Shell11 : weightedShellBall 1 22219 11 = fast37Shells 11 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast37Shell12 : weightedShellBall 1 22219 12 = fast37Shells 12 := by decide +kernel

private def fast37Blocks13 : Fin 12 → Ball := ![⟨61902541621929141313383257254959349976555044860,36209581811051610557608302624180657663705743109,98⟩,⟨-419532412194627313324510552879328236372,22426832993398885329463463936588647714,135⟩,⟨-1576823477737820346866522288388,52248145246716581032758878286,4418⟩,⟨10315241494916,-6177633406219,9974⟩,⟨0,0,4105000⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast37Shell13Block0 : fourCells 1 22219 13 0 = fast37Blocks13 0 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast37Shell13Block1 : fourCells 1 22219 13 1 = fast37Blocks13 1 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast37Shell13Block2 : fourCells 1 22219 13 2 = fast37Blocks13 2 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast37Shell13Block3 : fourCells 1 22219 13 3 = fast37Blocks13 3 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast37Shell13Block4 : fourCells 1 22219 13 4 = fast37Blocks13 4 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast37Shell13Block5 : fourCells 1 22219 13 5 = fast37Blocks13 5 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast37Shell13Block6 : fourCells 1 22219 13 6 = fast37Blocks13 6 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast37Shell13Block7 : fourCells 1 22219 13 7 = fast37Blocks13 7 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast37Shell13Block8 : fourCells 1 22219 13 8 = fast37Blocks13 8 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast37Shell13Block9 : fourCells 1 22219 13 9 = fast37Blocks13 9 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast37Shell13Block10 : fourCells 1 22219 13 10 = fast37Blocks13 10 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast37Shell13Block11 : fourCells 1 22219 13 11 = fast37Blocks13 11 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast37Shell13 : weightedShellBall 1 22219 13 = fast37Shells 13 := by
  apply shell_from_blocks 1 22219 13 fast37Blocks13 _ _ (by decide +kernel) (by decide +kernel)
  intro b
  fin_cases b
  · exact fast37Shell13Block0
  · exact fast37Shell13Block1
  · exact fast37Shell13Block2
  · exact fast37Shell13Block3
  · exact fast37Shell13Block4
  · exact fast37Shell13Block5
  · exact fast37Shell13Block6
  · exact fast37Shell13Block7
  · exact fast37Shell13Block8
  · exact fast37Shell13Block9
  · exact fast37Shell13Block10
  · exact fast37Shell13Block11
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast37Shell14 : weightedShellBall 1 22219 14 = fast37Shells 14 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast37Shell15 : weightedShellBall 1 22219 15 = fast37Shells 15 := by decide +kernel


end A263979EndpointRuntime
namespace A263979EndpointRuntime



private def fast37Blocks16 : Fin 12 → Ball := ![⟨4383667084896343946902825570135605485187201,2049109158023290496568152476813932749918198,117⟩,⟨-248336473061863099877597883937340,29834445733294674053363639456237,176⟩,⟨-8354526454966841292254,703088641003289210933,12458⟩,⟨0,0,27766⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast37Shell16Block0 : fourCells 1 22219 16 0 = fast37Blocks16 0 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast37Shell16Block1 : fourCells 1 22219 16 1 = fast37Blocks16 1 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast37Shell16Block2 : fourCells 1 22219 16 2 = fast37Blocks16 2 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast37Shell16Block3 : fourCells 1 22219 16 3 = fast37Blocks16 3 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast37Shell16Block4 : fourCells 1 22219 16 4 = fast37Blocks16 4 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast37Shell16Block5 : fourCells 1 22219 16 5 = fast37Blocks16 5 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast37Shell16Block6 : fourCells 1 22219 16 6 = fast37Blocks16 6 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast37Shell16Block7 : fourCells 1 22219 16 7 = fast37Blocks16 7 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast37Shell16Block8 : fourCells 1 22219 16 8 = fast37Blocks16 8 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast37Shell16Block9 : fourCells 1 22219 16 9 = fast37Blocks16 9 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast37Shell16Block10 : fourCells 1 22219 16 10 = fast37Blocks16 10 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast37Shell16Block11 : fourCells 1 22219 16 11 = fast37Blocks16 11 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast37Shell16 : weightedShellBall 1 22219 16 = fast37Shells 16 := by
  apply shell_from_blocks 1 22219 16 fast37Blocks16 _ _ (by decide +kernel) (by decide +kernel)
  intro b
  fin_cases b
  · exact fast37Shell16Block0
  · exact fast37Shell16Block1
  · exact fast37Shell16Block2
  · exact fast37Shell16Block3
  · exact fast37Shell16Block4
  · exact fast37Shell16Block5
  · exact fast37Shell16Block6
  · exact fast37Shell16Block7
  · exact fast37Shell16Block8
  · exact fast37Shell16Block9
  · exact fast37Shell16Block10
  · exact fast37Shell16Block11

private def fast37Blocks17 : Fin 12 → Ball := ![⟨181373792568247165823586459430186496556878,79480199900481766193735564423599578288214,125⟩,⟨-2099398791900297716238719815682,288716955795373492135538760615,194⟩,⟨-14676879446459399309,1428203887826831768,17767⟩,⟨0,0,39392⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast37Shell17Block0 : fourCells 1 22219 17 0 = fast37Blocks17 0 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast37Shell17Block1 : fourCells 1 22219 17 1 = fast37Blocks17 1 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast37Shell17Block2 : fourCells 1 22219 17 2 = fast37Blocks17 2 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast37Shell17Block3 : fourCells 1 22219 17 3 = fast37Blocks17 3 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast37Shell17Block4 : fourCells 1 22219 17 4 = fast37Blocks17 4 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast37Shell17Block5 : fourCells 1 22219 17 5 = fast37Blocks17 5 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast37Shell17Block6 : fourCells 1 22219 17 6 = fast37Blocks17 6 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast37Shell17Block7 : fourCells 1 22219 17 7 = fast37Blocks17 7 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast37Shell17Block8 : fourCells 1 22219 17 8 = fast37Blocks17 8 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast37Shell17Block9 : fourCells 1 22219 17 9 = fast37Blocks17 9 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast37Shell17Block10 : fourCells 1 22219 17 10 = fast37Blocks17 10 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast37Shell17Block11 : fourCells 1 22219 17 11 = fast37Blocks17 11 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast37Shell17 : weightedShellBall 1 22219 17 = fast37Shells 17 := by
  apply shell_from_blocks 1 22219 17 fast37Blocks17 _ _ (by decide +kernel) (by decide +kernel)
  intro b
  fin_cases b
  · exact fast37Shell17Block0
  · exact fast37Shell17Block1
  · exact fast37Shell17Block2
  · exact fast37Shell17Block3
  · exact fast37Shell17Block4
  · exact fast37Shell17Block5
  · exact fast37Shell17Block6
  · exact fast37Shell17Block7
  · exact fast37Shell17Block8
  · exact fast37Shell17Block9
  · exact fast37Shell17Block10
  · exact fast37Shell17Block11

private def fast37Blocks18 : Fin 12 → Ball := ![⟨7509204273075104925170430934205809978610,3097215018628848299366935108444093045765,136⟩,⟨-17801193970010544879812551145,2725687498514748646194294857,213⟩,⟨-25867325091253871,2820929347394117,25450⟩,⟨0,0,38194⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast37Shell18Block0 : fourCells 1 22219 18 0 = fast37Blocks18 0 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast37Shell18Block1 : fourCells 1 22219 18 1 = fast37Blocks18 1 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast37Shell18Block2 : fourCells 1 22219 18 2 = fast37Blocks18 2 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast37Shell18Block3 : fourCells 1 22219 18 3 = fast37Blocks18 3 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast37Shell18Block4 : fourCells 1 22219 18 4 = fast37Blocks18 4 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast37Shell18Block5 : fourCells 1 22219 18 5 = fast37Blocks18 5 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast37Shell18Block6 : fourCells 1 22219 18 6 = fast37Blocks18 6 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast37Shell18Block7 : fourCells 1 22219 18 7 = fast37Blocks18 7 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast37Shell18Block8 : fourCells 1 22219 18 8 = fast37Blocks18 8 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast37Shell18Block9 : fourCells 1 22219 18 9 = fast37Blocks18 9 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast37Shell18Block10 : fourCells 1 22219 18 10 = fast37Blocks18 10 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast37Shell18Block11 : fourCells 1 22219 18 11 = fast37Blocks18 11 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast37Shell18 : weightedShellBall 1 22219 18 = fast37Shells 18 := by
  apply shell_from_blocks 1 22219 18 fast37Blocks18 _ _ (by decide +kernel) (by decide +kernel)
  intro b
  fin_cases b
  · exact fast37Shell18Block0
  · exact fast37Shell18Block1
  · exact fast37Shell18Block2
  · exact fast37Shell18Block3
  · exact fast37Shell18Block4
  · exact fast37Shell18Block5
  · exact fast37Shell18Block6
  · exact fast37Shell18Block7
  · exact fast37Shell18Block8
  · exact fast37Shell18Block9
  · exact fast37Shell18Block10
  · exact fast37Shell18Block11
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast37Shell19 : weightedShellBall 1 22219 19 = fast37Shells 19 := by decide +kernel


end A263979EndpointRuntime
namespace A263979EndpointRuntime



private def fast37Blocks20 : Fin 12 → Ball := ![⟨12905292297796541379215285346660841503,4763759152749720399605298108230223703,162⟩,⟨-1290208087562460527417625,232160931550075373931144,268⟩,⟨-81040461388,10465067902,52647⟩,⟨0,0,19929⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast37Shell20Block0 : fourCells 1 22219 20 0 = fast37Blocks20 0 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast37Shell20Block1 : fourCells 1 22219 20 1 = fast37Blocks20 1 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast37Shell20Block2 : fourCells 1 22219 20 2 = fast37Blocks20 2 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast37Shell20Block3 : fourCells 1 22219 20 3 = fast37Blocks20 3 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast37Shell20Block4 : fourCells 1 22219 20 4 = fast37Blocks20 4 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast37Shell20Block5 : fourCells 1 22219 20 5 = fast37Blocks20 5 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast37Shell20Block6 : fourCells 1 22219 20 6 = fast37Blocks20 6 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast37Shell20Block7 : fourCells 1 22219 20 7 = fast37Blocks20 7 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast37Shell20Block8 : fourCells 1 22219 20 8 = fast37Blocks20 8 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast37Shell20Block9 : fourCells 1 22219 20 9 = fast37Blocks20 9 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast37Shell20Block10 : fourCells 1 22219 20 10 = fast37Blocks20 10 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast37Shell20Block11 : fourCells 1 22219 20 11 = fast37Blocks20 11 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast37Shell20 : weightedShellBall 1 22219 20 = fast37Shells 20 := by
  apply shell_from_blocks 1 22219 20 fast37Blocks20 _ _ (by decide +kernel) (by decide +kernel)
  intro b
  fin_cases b
  · exact fast37Shell20Block0
  · exact fast37Shell20Block1
  · exact fast37Shell20Block2
  · exact fast37Shell20Block3
  · exact fast37Shell20Block4
  · exact fast37Shell20Block5
  · exact fast37Shell20Block6
  · exact fast37Shell20Block7
  · exact fast37Shell20Block8
  · exact fast37Shell20Block9
  · exact fast37Shell20Block10
  · exact fast37Shell20Block11
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast37Shell21 : weightedShellBall 1 22219 21 = fast37Shells 21 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast37Shell22 : weightedShellBall 1 22219 22 = fast37Shells 22 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast37Shell23 : weightedShellBall 1 22219 23 = fast37Shells 23 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast37Shell24 : weightedShellBall 1 22219 24 = fast37Shells 24 := by decide +kernel

private def fast37Blocks25 : Fin 12 → Ball := ![⟨1608561797592161554932962214034,470508702829468441930622623183,287⟩,⟨-59950455662994,13743925057725,525⟩,⟨0,0,240093⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast37Shell25Block0 : fourCells 1 22219 25 0 = fast37Blocks25 0 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast37Shell25Block1 : fourCells 1 22219 25 1 = fast37Blocks25 1 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast37Shell25Block2 : fourCells 1 22219 25 2 = fast37Blocks25 2 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast37Shell25Block3 : fourCells 1 22219 25 3 = fast37Blocks25 3 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast37Shell25Block4 : fourCells 1 22219 25 4 = fast37Blocks25 4 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast37Shell25Block5 : fourCells 1 22219 25 5 = fast37Blocks25 5 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast37Shell25Block6 : fourCells 1 22219 25 6 = fast37Blocks25 6 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast37Shell25Block7 : fourCells 1 22219 25 7 = fast37Blocks25 7 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast37Shell25Block8 : fourCells 1 22219 25 8 = fast37Blocks25 8 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast37Shell25Block9 : fourCells 1 22219 25 9 = fast37Blocks25 9 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast37Shell25Block10 : fourCells 1 22219 25 10 = fast37Blocks25 10 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast37Shell25Block11 : fourCells 1 22219 25 11 = fast37Blocks25 11 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast37Shell25 : weightedShellBall 1 22219 25 = fast37Shells 25 := by
  apply shell_from_blocks 1 22219 25 fast37Blocks25 _ _ (by decide +kernel) (by decide +kernel)
  intro b
  fin_cases b
  · exact fast37Shell25Block0
  · exact fast37Shell25Block1
  · exact fast37Shell25Block2
  · exact fast37Shell25Block3
  · exact fast37Shell25Block4
  · exact fast37Shell25Block5
  · exact fast37Shell25Block6
  · exact fast37Shell25Block7
  · exact fast37Shell25Block8
  · exact fast37Shell25Block9
  · exact fast37Shell25Block10
  · exact fast37Shell25Block11

private def fast37Blocks26 : Fin 12 → Ball := ![⟨67127378790412039643194908043,18853186753583224655281270223,327⟩,⟨-517055230609,122523535009,610⟩,⟨0,0,206737⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast37Shell26Block0 : fourCells 1 22219 26 0 = fast37Blocks26 0 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast37Shell26Block1 : fourCells 1 22219 26 1 = fast37Blocks26 1 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast37Shell26Block2 : fourCells 1 22219 26 2 = fast37Blocks26 2 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast37Shell26Block3 : fourCells 1 22219 26 3 = fast37Blocks26 3 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast37Shell26Block4 : fourCells 1 22219 26 4 = fast37Blocks26 4 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast37Shell26Block5 : fourCells 1 22219 26 5 = fast37Blocks26 5 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast37Shell26Block6 : fourCells 1 22219 26 6 = fast37Blocks26 6 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast37Shell26Block7 : fourCells 1 22219 26 7 = fast37Blocks26 7 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast37Shell26Block8 : fourCells 1 22219 26 8 = fast37Blocks26 8 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast37Shell26Block9 : fourCells 1 22219 26 9 = fast37Blocks26 9 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast37Shell26Block10 : fourCells 1 22219 26 10 = fast37Blocks26 10 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast37Shell26Block11 : fourCells 1 22219 26 11 = fast37Blocks26 11 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast37Shell26 : weightedShellBall 1 22219 26 = fast37Shells 26 := by
  apply shell_from_blocks 1 22219 26 fast37Blocks26 _ _ (by decide +kernel) (by decide +kernel)
  intro b
  fin_cases b
  · exact fast37Shell26Block0
  · exact fast37Shell26Block1
  · exact fast37Shell26Block2
  · exact fast37Shell26Block3
  · exact fast37Shell26Block4
  · exact fast37Shell26Block5
  · exact fast37Shell26Block6
  · exact fast37Shell26Block7
  · exact fast37Shell26Block8
  · exact fast37Shell26Block9
  · exact fast37Shell26Block10
  · exact fast37Shell26Block11
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast37Shell27 : weightedShellBall 1 22219 27 = fast37Shells 27 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast37Shell28 : weightedShellBall 1 22219 28 = fast37Shells 28 := by decide +kernel

private def fast37Blocks29 : Fin 12 → Ball := ![⟨4906085502213627878222016,1230956952809814180347817,505⟩,⟨-334580,86010,971⟩,⟨0,0,301345⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast37Shell29Block0 : fourCells 1 22219 29 0 = fast37Blocks29 0 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast37Shell29Block1 : fourCells 1 22219 29 1 = fast37Blocks29 1 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast37Shell29Block2 : fourCells 1 22219 29 2 = fast37Blocks29 2 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast37Shell29Block3 : fourCells 1 22219 29 3 = fast37Blocks29 3 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast37Shell29Block4 : fourCells 1 22219 29 4 = fast37Blocks29 4 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast37Shell29Block5 : fourCells 1 22219 29 5 = fast37Blocks29 5 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast37Shell29Block6 : fourCells 1 22219 29 6 = fast37Blocks29 6 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast37Shell29Block7 : fourCells 1 22219 29 7 = fast37Blocks29 7 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast37Shell29Block8 : fourCells 1 22219 29 8 = fast37Blocks29 8 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast37Shell29Block9 : fourCells 1 22219 29 9 = fast37Blocks29 9 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast37Shell29Block10 : fourCells 1 22219 29 10 = fast37Blocks29 10 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast37Shell29Block11 : fourCells 1 22219 29 11 = fast37Blocks29 11 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast37Shell29 : weightedShellBall 1 22219 29 = fast37Shells 29 := by
  apply shell_from_blocks 1 22219 29 fast37Blocks29 _ _ (by decide +kernel) (by decide +kernel)
  intro b
  fin_cases b
  · exact fast37Shell29Block0
  · exact fast37Shell29Block1
  · exact fast37Shell29Block2
  · exact fast37Shell29Block3
  · exact fast37Shell29Block4
  · exact fast37Shell29Block5
  · exact fast37Shell29Block6
  · exact fast37Shell29Block7
  · exact fast37Shell29Block8
  · exact fast37Shell29Block9
  · exact fast37Shell29Block10
  · exact fast37Shell29Block11
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast37Shell30 : weightedShellBall 1 22219 30 = fast37Shells 30 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast37Shell31 : weightedShellBall 1 22219 31 = fast37Shells 31 := by decide +kernel


end A263979EndpointRuntime
namespace A263979EndpointRuntime



private def fast37Blocks32 : Fin 12 → Ball := ![⟨361354401236859582184,81932473121269961716,807⟩,⟨0,0,1585⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast37Shell32Block0 : fourCells 1 22219 32 0 = fast37Blocks32 0 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast37Shell32Block1 : fourCells 1 22219 32 1 = fast37Blocks32 1 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast37Shell32Block2 : fourCells 1 22219 32 2 = fast37Blocks32 2 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast37Shell32Block3 : fourCells 1 22219 32 3 = fast37Blocks32 3 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast37Shell32Block4 : fourCells 1 22219 32 4 = fast37Blocks32 4 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast37Shell32Block5 : fourCells 1 22219 32 5 = fast37Blocks32 5 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast37Shell32Block6 : fourCells 1 22219 32 6 = fast37Blocks32 6 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast37Shell32Block7 : fourCells 1 22219 32 7 = fast37Blocks32 7 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast37Shell32Block8 : fourCells 1 22219 32 8 = fast37Blocks32 8 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast37Shell32Block9 : fourCells 1 22219 32 9 = fast37Blocks32 9 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast37Shell32Block10 : fourCells 1 22219 32 10 = fast37Blocks32 10 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast37Shell32Block11 : fourCells 1 22219 32 11 = fast37Blocks32 11 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast37Shell32 : weightedShellBall 1 22219 32 = fast37Shells 32 := by
  apply shell_from_blocks 1 22219 32 fast37Blocks32 _ _ (by decide +kernel) (by decide +kernel)
  intro b
  fin_cases b
  · exact fast37Shell32Block0
  · exact fast37Shell32Block1
  · exact fast37Shell32Block2
  · exact fast37Shell32Block3
  · exact fast37Shell32Block4
  · exact fast37Shell32Block5
  · exact fast37Shell32Block6
  · exact fast37Shell32Block7
  · exact fast37Shell32Block8
  · exact fast37Shell32Block9
  · exact fast37Shell32Block10
  · exact fast37Shell32Block11
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast37Shell33 : weightedShellBall 1 22219 33 = fast37Shells 33 := by decide +kernel

private def fast37Blocks34 : Fin 12 → Ball := ![⟨637389802024817021,135802646126257517,1123⟩,⟨0,0,2219⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast37Shell34Block0 : fourCells 1 22219 34 0 = fast37Blocks34 0 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast37Shell34Block1 : fourCells 1 22219 34 1 = fast37Blocks34 1 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast37Shell34Block2 : fourCells 1 22219 34 2 = fast37Blocks34 2 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast37Shell34Block3 : fourCells 1 22219 34 3 = fast37Blocks34 3 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast37Shell34Block4 : fourCells 1 22219 34 4 = fast37Blocks34 4 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast37Shell34Block5 : fourCells 1 22219 34 5 = fast37Blocks34 5 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast37Shell34Block6 : fourCells 1 22219 34 6 = fast37Blocks34 6 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast37Shell34Block7 : fourCells 1 22219 34 7 = fast37Blocks34 7 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast37Shell34Block8 : fourCells 1 22219 34 8 = fast37Blocks34 8 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast37Shell34Block9 : fourCells 1 22219 34 9 = fast37Blocks34 9 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast37Shell34Block10 : fourCells 1 22219 34 10 = fast37Blocks34 10 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast37Shell34Block11 : fourCells 1 22219 34 11 = fast37Blocks34 11 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast37Shell34 : weightedShellBall 1 22219 34 = fast37Shells 34 := by
  apply shell_from_blocks 1 22219 34 fast37Blocks34 _ _ (by decide +kernel) (by decide +kernel)
  intro b
  fin_cases b
  · exact fast37Shell34Block0
  · exact fast37Shell34Block1
  · exact fast37Shell34Block2
  · exact fast37Shell34Block3
  · exact fast37Shell34Block4
  · exact fast37Shell34Block5
  · exact fast37Shell34Block6
  · exact fast37Shell34Block7
  · exact fast37Shell34Block8
  · exact fast37Shell34Block9
  · exact fast37Shell34Block10
  · exact fast37Shell34Block11
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast37Shell35 : weightedShellBall 1 22219 35 = fast37Shells 35 := by decide +kernel

private def fast37Blocks36 : Fin 12 → Ball := ![⟨1127426475584469,226547781164038,1578⟩,⟨0,0,2159⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast37Shell36Block0 : fourCells 1 22219 36 0 = fast37Blocks36 0 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast37Shell36Block1 : fourCells 1 22219 36 1 = fast37Blocks36 1 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast37Shell36Block2 : fourCells 1 22219 36 2 = fast37Blocks36 2 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast37Shell36Block3 : fourCells 1 22219 36 3 = fast37Blocks36 3 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast37Shell36Block4 : fourCells 1 22219 36 4 = fast37Blocks36 4 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast37Shell36Block5 : fourCells 1 22219 36 5 = fast37Blocks36 5 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast37Shell36Block6 : fourCells 1 22219 36 6 = fast37Blocks36 6 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast37Shell36Block7 : fourCells 1 22219 36 7 = fast37Blocks36 7 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast37Shell36Block8 : fourCells 1 22219 36 8 = fast37Blocks36 8 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast37Shell36Block9 : fourCells 1 22219 36 9 = fast37Blocks36 9 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast37Shell36Block10 : fourCells 1 22219 36 10 = fast37Blocks36 10 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast37Shell36Block11 : fourCells 1 22219 36 11 = fast37Blocks36 11 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast37Shell36 : weightedShellBall 1 22219 36 = fast37Shells 36 := by
  apply shell_from_blocks 1 22219 36 fast37Blocks36 _ _ (by decide +kernel) (by decide +kernel)
  intro b
  fin_cases b
  · exact fast37Shell36Block0
  · exact fast37Shell36Block1
  · exact fast37Shell36Block2
  · exact fast37Shell36Block3
  · exact fast37Shell36Block4
  · exact fast37Shell36Block5
  · exact fast37Shell36Block6
  · exact fast37Shell36Block7
  · exact fast37Shell36Block8
  · exact fast37Shell36Block9
  · exact fast37Shell36Block10
  · exact fast37Shell36Block11

private def fast37Blocks37 : Fin 12 → Ball := ![⟨47462737344808,9273583906874,1875⟩,⟨0,0,1572⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast37Shell37Block0 : fourCells 1 22219 37 0 = fast37Blocks37 0 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast37Shell37Block1 : fourCells 1 22219 37 1 = fast37Blocks37 1 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast37Shell37Block2 : fourCells 1 22219 37 2 = fast37Blocks37 2 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast37Shell37Block3 : fourCells 1 22219 37 3 = fast37Blocks37 3 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast37Shell37Block4 : fourCells 1 22219 37 4 = fast37Blocks37 4 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast37Shell37Block5 : fourCells 1 22219 37 5 = fast37Blocks37 5 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast37Shell37Block6 : fourCells 1 22219 37 6 = fast37Blocks37 6 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast37Shell37Block7 : fourCells 1 22219 37 7 = fast37Blocks37 7 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast37Shell37Block8 : fourCells 1 22219 37 8 = fast37Blocks37 8 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast37Shell37Block9 : fourCells 1 22219 37 9 = fast37Blocks37 9 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast37Shell37Block10 : fourCells 1 22219 37 10 = fast37Blocks37 10 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast37Shell37Block11 : fourCells 1 22219 37 11 = fast37Blocks37 11 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast37Shell37 : weightedShellBall 1 22219 37 = fast37Shells 37 := by
  apply shell_from_blocks 1 22219 37 fast37Blocks37 _ _ (by decide +kernel) (by decide +kernel)
  intro b
  fin_cases b
  · exact fast37Shell37Block0
  · exact fast37Shell37Block1
  · exact fast37Shell37Block2
  · exact fast37Shell37Block3
  · exact fast37Shell37Block4
  · exact fast37Shell37Block5
  · exact fast37Shell37Block6
  · exact fast37Shell37Block7
  · exact fast37Shell37Block8
  · exact fast37Shell37Block9
  · exact fast37Shell37Block10
  · exact fast37Shell37Block11
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast37Shell38 : weightedShellBall 1 22219 38 = fast37Shells 38 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast37Shell39 : weightedShellBall 1 22219 39 = fast37Shells 39 := by decide +kernel

private def fast37Blocks40 : Fin 12 → Ball := ![⟨3553874031,641201584,3175⟩,⟨0,0,1206⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast37Shell40Block0 : fourCells 1 22219 40 0 = fast37Blocks40 0 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast37Shell40Block1 : fourCells 1 22219 40 1 = fast37Blocks40 1 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast37Shell40Block2 : fourCells 1 22219 40 2 = fast37Blocks40 2 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast37Shell40Block3 : fourCells 1 22219 40 3 = fast37Blocks40 3 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast37Shell40Block4 : fourCells 1 22219 40 4 = fast37Blocks40 4 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast37Shell40Block5 : fourCells 1 22219 40 5 = fast37Blocks40 5 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast37Shell40Block6 : fourCells 1 22219 40 6 = fast37Blocks40 6 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast37Shell40Block7 : fourCells 1 22219 40 7 = fast37Blocks40 7 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast37Shell40Block8 : fourCells 1 22219 40 8 = fast37Blocks40 8 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast37Shell40Block9 : fourCells 1 22219 40 9 = fast37Blocks40 9 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast37Shell40Block10 : fourCells 1 22219 40 10 = fast37Blocks40 10 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast37Shell40Block11 : fourCells 1 22219 40 11 = fast37Blocks40 11 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast37Shell40 : weightedShellBall 1 22219 40 = fast37Shells 40 := by
  apply shell_from_blocks 1 22219 40 fast37Blocks40 _ _ (by decide +kernel) (by decide +kernel)
  intro b
  fin_cases b
  · exact fast37Shell40Block0
  · exact fast37Shell40Block1
  · exact fast37Shell40Block2
  · exact fast37Shell40Block3
  · exact fast37Shell40Block4
  · exact fast37Shell40Block5
  · exact fast37Shell40Block6
  · exact fast37Shell40Block7
  · exact fast37Shell40Block8
  · exact fast37Shell40Block9
  · exact fast37Shell40Block10
  · exact fast37Shell40Block11

private def fast37Blocks41 : Fin 12 → Ball := ![⟨149957780,26382460,3805⟩,⟨0,0,2244⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast37Shell41Block0 : fourCells 1 22219 41 0 = fast37Blocks41 0 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast37Shell41Block1 : fourCells 1 22219 41 1 = fast37Blocks41 1 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast37Shell41Block2 : fourCells 1 22219 41 2 = fast37Blocks41 2 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast37Shell41Block3 : fourCells 1 22219 41 3 = fast37Blocks41 3 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast37Shell41Block4 : fourCells 1 22219 41 4 = fast37Blocks41 4 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast37Shell41Block5 : fourCells 1 22219 41 5 = fast37Blocks41 5 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast37Shell41Block6 : fourCells 1 22219 41 6 = fast37Blocks41 6 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast37Shell41Block7 : fourCells 1 22219 41 7 = fast37Blocks41 7 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast37Shell41Block8 : fourCells 1 22219 41 8 = fast37Blocks41 8 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast37Shell41Block9 : fourCells 1 22219 41 9 = fast37Blocks41 9 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast37Shell41Block10 : fourCells 1 22219 41 10 = fast37Blocks41 10 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast37Shell41Block11 : fourCells 1 22219 41 11 = fast37Blocks41 11 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast37Shell41 : weightedShellBall 1 22219 41 = fast37Shells 41 := by
  apply shell_from_blocks 1 22219 41 fast37Blocks41 _ _ (by decide +kernel) (by decide +kernel)
  intro b
  fin_cases b
  · exact fast37Shell41Block0
  · exact fast37Shell41Block1
  · exact fast37Shell41Block2
  · exact fast37Shell41Block3
  · exact fast37Shell41Block4
  · exact fast37Shell41Block5
  · exact fast37Shell41Block6
  · exact fast37Shell41Block7
  · exact fast37Shell41Block8
  · exact fast37Shell41Block9
  · exact fast37Shell41Block10
  · exact fast37Shell41Block11
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast37Shell42 : weightedShellBall 1 22219 42 = fast37Shells 42 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast37Shell43 : weightedShellBall 1 22219 43 = fast37Shells 43 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast37Shell44 : weightedShellBall 1 22219 44 = fast37Shells 44 := by decide +kernel

private def fast37Blocks45 : Fin 12 → Ball := ![⟨399,72,7838⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast37Shell45Block0 : fourCells 1 22219 45 0 = fast37Blocks45 0 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast37Shell45Block1 : fourCells 1 22219 45 1 = fast37Blocks45 1 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast37Shell45Block2 : fourCells 1 22219 45 2 = fast37Blocks45 2 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast37Shell45Block3 : fourCells 1 22219 45 3 = fast37Blocks45 3 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast37Shell45Block4 : fourCells 1 22219 45 4 = fast37Blocks45 4 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast37Shell45Block5 : fourCells 1 22219 45 5 = fast37Blocks45 5 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast37Shell45Block6 : fourCells 1 22219 45 6 = fast37Blocks45 6 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast37Shell45Block7 : fourCells 1 22219 45 7 = fast37Blocks45 7 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast37Shell45Block8 : fourCells 1 22219 45 8 = fast37Blocks45 8 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast37Shell45Block9 : fourCells 1 22219 45 9 = fast37Blocks45 9 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast37Shell45Block10 : fourCells 1 22219 45 10 = fast37Blocks45 10 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast37Shell45Block11 : fourCells 1 22219 45 11 = fast37Blocks45 11 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast37Shell45 : weightedShellBall 1 22219 45 = fast37Shells 45 := by
  apply shell_from_blocks 1 22219 45 fast37Blocks45 _ _ (by decide +kernel) (by decide +kernel)
  intro b
  fin_cases b
  · exact fast37Shell45Block0
  · exact fast37Shell45Block1
  · exact fast37Shell45Block2
  · exact fast37Shell45Block3
  · exact fast37Shell45Block4
  · exact fast37Shell45Block5
  · exact fast37Shell45Block6
  · exact fast37Shell45Block7
  · exact fast37Shell45Block8
  · exact fast37Shell45Block9
  · exact fast37Shell45Block10
  · exact fast37Shell45Block11
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast37Shell46 : weightedShellBall 1 22219 46 = fast37Shells 46 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast37Shell47 : weightedShellBall 1 22219 47 = fast37Shells 47 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast37Shell48 : weightedShellBall 1 22219 48 = fast37Shells 48 := by decide +kernel

private def fast37Blocks49 : Fin 12 → Ball := ![⟨0,0,12744⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast37Shell49Block0 : fourCells 1 22219 49 0 = fast37Blocks49 0 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast37Shell49Block1 : fourCells 1 22219 49 1 = fast37Blocks49 1 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast37Shell49Block2 : fourCells 1 22219 49 2 = fast37Blocks49 2 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast37Shell49Block3 : fourCells 1 22219 49 3 = fast37Blocks49 3 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast37Shell49Block4 : fourCells 1 22219 49 4 = fast37Blocks49 4 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast37Shell49Block5 : fourCells 1 22219 49 5 = fast37Blocks49 5 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast37Shell49Block6 : fourCells 1 22219 49 6 = fast37Blocks49 6 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast37Shell49Block7 : fourCells 1 22219 49 7 = fast37Blocks49 7 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast37Shell49Block8 : fourCells 1 22219 49 8 = fast37Blocks49 8 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast37Shell49Block9 : fourCells 1 22219 49 9 = fast37Blocks49 9 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast37Shell49Block10 : fourCells 1 22219 49 10 = fast37Blocks49 10 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast37Shell49Block11 : fourCells 1 22219 49 11 = fast37Blocks49 11 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast37Shell49 : weightedShellBall 1 22219 49 = fast37Shells 49 := by
  apply shell_from_blocks 1 22219 49 fast37Blocks49 _ _ (by decide +kernel) (by decide +kernel)
  intro b
  fin_cases b
  · exact fast37Shell49Block0
  · exact fast37Shell49Block1
  · exact fast37Shell49Block2
  · exact fast37Shell49Block3
  · exact fast37Shell49Block4
  · exact fast37Shell49Block5
  · exact fast37Shell49Block6
  · exact fast37Shell49Block7
  · exact fast37Shell49Block8
  · exact fast37Shell49Block9
  · exact fast37Shell49Block10
  · exact fast37Shell49Block11


end A263979EndpointRuntime
namespace A263979EndpointRuntime



private def fast37Blocks50 : Fin 12 → Ball := ![⟨0,0,14158⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast37Shell50Block0 : fourCells 1 22219 50 0 = fast37Blocks50 0 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast37Shell50Block1 : fourCells 1 22219 50 1 = fast37Blocks50 1 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast37Shell50Block2 : fourCells 1 22219 50 2 = fast37Blocks50 2 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast37Shell50Block3 : fourCells 1 22219 50 3 = fast37Blocks50 3 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast37Shell50Block4 : fourCells 1 22219 50 4 = fast37Blocks50 4 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast37Shell50Block5 : fourCells 1 22219 50 5 = fast37Blocks50 5 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast37Shell50Block6 : fourCells 1 22219 50 6 = fast37Blocks50 6 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast37Shell50Block7 : fourCells 1 22219 50 7 = fast37Blocks50 7 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast37Shell50Block8 : fourCells 1 22219 50 8 = fast37Blocks50 8 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast37Shell50Block9 : fourCells 1 22219 50 9 = fast37Blocks50 9 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast37Shell50Block10 : fourCells 1 22219 50 10 = fast37Blocks50 10 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast37Shell50Block11 : fourCells 1 22219 50 11 = fast37Blocks50 11 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast37Shell50 : weightedShellBall 1 22219 50 = fast37Shells 50 := by
  apply shell_from_blocks 1 22219 50 fast37Blocks50 _ _ (by decide +kernel) (by decide +kernel)
  intro b
  fin_cases b
  · exact fast37Shell50Block0
  · exact fast37Shell50Block1
  · exact fast37Shell50Block2
  · exact fast37Shell50Block3
  · exact fast37Shell50Block4
  · exact fast37Shell50Block5
  · exact fast37Shell50Block6
  · exact fast37Shell50Block7
  · exact fast37Shell50Block8
  · exact fast37Shell50Block9
  · exact fast37Shell50Block10
  · exact fast37Shell50Block11
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast37Shell51 : weightedShellBall 1 22219 51 = fast37Shells 51 := by decide +kernel

private def fast37Blocks52 : Fin 12 → Ball := ![⟨0,0,13160⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast37Shell52Block0 : fourCells 1 22219 52 0 = fast37Blocks52 0 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast37Shell52Block1 : fourCells 1 22219 52 1 = fast37Blocks52 1 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast37Shell52Block2 : fourCells 1 22219 52 2 = fast37Blocks52 2 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast37Shell52Block3 : fourCells 1 22219 52 3 = fast37Blocks52 3 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast37Shell52Block4 : fourCells 1 22219 52 4 = fast37Blocks52 4 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast37Shell52Block5 : fourCells 1 22219 52 5 = fast37Blocks52 5 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast37Shell52Block6 : fourCells 1 22219 52 6 = fast37Blocks52 6 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast37Shell52Block7 : fourCells 1 22219 52 7 = fast37Blocks52 7 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast37Shell52Block8 : fourCells 1 22219 52 8 = fast37Blocks52 8 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast37Shell52Block9 : fourCells 1 22219 52 9 = fast37Blocks52 9 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast37Shell52Block10 : fourCells 1 22219 52 10 = fast37Blocks52 10 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast37Shell52Block11 : fourCells 1 22219 52 11 = fast37Blocks52 11 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast37Shell52 : weightedShellBall 1 22219 52 = fast37Shells 52 := by
  apply shell_from_blocks 1 22219 52 fast37Blocks52 _ _ (by decide +kernel) (by decide +kernel)
  intro b
  fin_cases b
  · exact fast37Shell52Block0
  · exact fast37Shell52Block1
  · exact fast37Shell52Block2
  · exact fast37Shell52Block3
  · exact fast37Shell52Block4
  · exact fast37Shell52Block5
  · exact fast37Shell52Block6
  · exact fast37Shell52Block7
  · exact fast37Shell52Block8
  · exact fast37Shell52Block9
  · exact fast37Shell52Block10
  · exact fast37Shell52Block11

private def fast37Blocks53 : Fin 12 → Ball := ![⟨0,0,15847⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast37Shell53Block0 : fourCells 1 22219 53 0 = fast37Blocks53 0 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast37Shell53Block1 : fourCells 1 22219 53 1 = fast37Blocks53 1 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast37Shell53Block2 : fourCells 1 22219 53 2 = fast37Blocks53 2 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast37Shell53Block3 : fourCells 1 22219 53 3 = fast37Blocks53 3 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast37Shell53Block4 : fourCells 1 22219 53 4 = fast37Blocks53 4 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast37Shell53Block5 : fourCells 1 22219 53 5 = fast37Blocks53 5 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast37Shell53Block6 : fourCells 1 22219 53 6 = fast37Blocks53 6 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast37Shell53Block7 : fourCells 1 22219 53 7 = fast37Blocks53 7 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast37Shell53Block8 : fourCells 1 22219 53 8 = fast37Blocks53 8 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast37Shell53Block9 : fourCells 1 22219 53 9 = fast37Blocks53 9 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast37Shell53Block10 : fourCells 1 22219 53 10 = fast37Blocks53 10 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast37Shell53Block11 : fourCells 1 22219 53 11 = fast37Blocks53 11 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast37Shell53 : weightedShellBall 1 22219 53 = fast37Shells 53 := by
  apply shell_from_blocks 1 22219 53 fast37Blocks53 _ _ (by decide +kernel) (by decide +kernel)
  intro b
  fin_cases b
  · exact fast37Shell53Block0
  · exact fast37Shell53Block1
  · exact fast37Shell53Block2
  · exact fast37Shell53Block3
  · exact fast37Shell53Block4
  · exact fast37Shell53Block5
  · exact fast37Shell53Block6
  · exact fast37Shell53Block7
  · exact fast37Shell53Block8
  · exact fast37Shell53Block9
  · exact fast37Shell53Block10
  · exact fast37Shell53Block11
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast37Shell54 : weightedShellBall 1 22219 54 = fast37Shells 54 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast37Shell55 : weightedShellBall 1 22219 55 = fast37Shells 55 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast37Shell56 : weightedShellBall 1 22219 56 = fast37Shells 56 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast37Shell57 : weightedShellBall 1 22219 57 = fast37Shells 57 := by decide +kernel

private def fast37Blocks58 : Fin 12 → Ball := ![⟨0,0,18916⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast37Shell58Block0 : fourCells 1 22219 58 0 = fast37Blocks58 0 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast37Shell58Block1 : fourCells 1 22219 58 1 = fast37Blocks58 1 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast37Shell58Block2 : fourCells 1 22219 58 2 = fast37Blocks58 2 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast37Shell58Block3 : fourCells 1 22219 58 3 = fast37Blocks58 3 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast37Shell58Block4 : fourCells 1 22219 58 4 = fast37Blocks58 4 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast37Shell58Block5 : fourCells 1 22219 58 5 = fast37Blocks58 5 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast37Shell58Block6 : fourCells 1 22219 58 6 = fast37Blocks58 6 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast37Shell58Block7 : fourCells 1 22219 58 7 = fast37Blocks58 7 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast37Shell58Block8 : fourCells 1 22219 58 8 = fast37Blocks58 8 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast37Shell58Block9 : fourCells 1 22219 58 9 = fast37Blocks58 9 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast37Shell58Block10 : fourCells 1 22219 58 10 = fast37Blocks58 10 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast37Shell58Block11 : fourCells 1 22219 58 11 = fast37Blocks58 11 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast37Shell58 : weightedShellBall 1 22219 58 = fast37Shells 58 := by
  apply shell_from_blocks 1 22219 58 fast37Blocks58 _ _ (by decide +kernel) (by decide +kernel)
  intro b
  fin_cases b
  · exact fast37Shell58Block0
  · exact fast37Shell58Block1
  · exact fast37Shell58Block2
  · exact fast37Shell58Block3
  · exact fast37Shell58Block4
  · exact fast37Shell58Block5
  · exact fast37Shell58Block6
  · exact fast37Shell58Block7
  · exact fast37Shell58Block8
  · exact fast37Shell58Block9
  · exact fast37Shell58Block10
  · exact fast37Shell58Block11
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast37Shell59 : weightedShellBall 1 22219 59 = fast37Shells 59 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast37Shell60 : weightedShellBall 1 22219 60 = fast37Shells 60 := by decide +kernel


end A263979EndpointRuntime
namespace A263979EndpointRuntime



set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast37Shells_correct : ∀ n : Fin 61, weightedShellBall 1 22219 n.val = fast37Shells n := by
  intro n
  fin_cases n
  · exact fast37Shell0
  · exact fast37Shell1
  · exact fast37Shell2
  · exact fast37Shell3
  · exact fast37Shell4
  · exact fast37Shell5
  · exact fast37Shell6
  · exact fast37Shell7
  · exact fast37Shell8
  · exact fast37Shell9
  · exact fast37Shell10
  · exact fast37Shell11
  · exact fast37Shell12
  · exact fast37Shell13
  · exact fast37Shell14
  · exact fast37Shell15
  · exact fast37Shell16
  · exact fast37Shell17
  · exact fast37Shell18
  · exact fast37Shell19
  · exact fast37Shell20
  · exact fast37Shell21
  · exact fast37Shell22
  · exact fast37Shell23
  · exact fast37Shell24
  · exact fast37Shell25
  · exact fast37Shell26
  · exact fast37Shell27
  · exact fast37Shell28
  · exact fast37Shell29
  · exact fast37Shell30
  · exact fast37Shell31
  · exact fast37Shell32
  · exact fast37Shell33
  · exact fast37Shell34
  · exact fast37Shell35
  · exact fast37Shell36
  · exact fast37Shell37
  · exact fast37Shell38
  · exact fast37Shell39
  · exact fast37Shell40
  · exact fast37Shell41
  · exact fast37Shell42
  · exact fast37Shell43
  · exact fast37Shell44
  · exact fast37Shell45
  · exact fast37Shell46
  · exact fast37Shell47
  · exact fast37Shell48
  · exact fast37Shell49
  · exact fast37Shell50
  · exact fast37Shell51
  · exact fast37Shell52
  · exact fast37Shell53
  · exact fast37Shell54
  · exact fast37Shell55
  · exact fast37Shell56
  · exact fast37Shell57
  · exact fast37Shell58
  · exact fast37Shell59
  · exact fast37Shell60

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private def endpointCert37 : endpointGuard 1 8 true := by
  have h := endpointSum_eq_table 1 22219 fast37Shells fast37Shells_correct
  unfold endpointGuard
  rw [show endpointMilli 1 8 true = 22219 by decide, h]
  decide +kernel

end A263979EndpointRuntime
namespace A263979EndpointRuntime

def fast38Shells : Fin 61 → Ball := ![⟨0,0,0⟩,⟨-726425659742151494975298349085018060550702863588477507223823376,12396259373531351046430146650851798587442264563775278378278835068,43202290712⟩,⟨662330323222178951340987466139210792968639366517657348785391936,8600995962448049566315107338141173746683618323139162766659987904,32895138624⟩,⟨0,0,0⟩,⟨82717170130275923297067685886878249574372406752231778416158720,231562502355232109166113554114893578234372262280563883413430272,20414724096⟩,⟨-18629576405656791419960543458606441809513209392498855468436072,-37280940710967018276061288346042644799998806016818325584399928,165695347448⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨7292921604347440122934364108085644719782277798715112751104,7895701449461188210059373786432526561378633686002973196288,16543956992⟩,⟨505096846921144697206139029395295030863225532037969881020,475261630366236475754870741420065119448223303412955028616,41784200892⟩,⟨-55225573964978391681034297503065775225237404163533066496,-45986284650116722277089968812443251884912401762202365056,122772618240⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨-114746263361790396372006922156900196326267333338544,-71227823231648398053907483126770603298327598027840,9470602528⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨1124403143201531799879712339138836808900665409536,557479553042190642234925241924678914139082719232,11478237184⟩,⟨-45075574271410106225926299431680981030854471456,-20948728405519040391305320947090254264725102776,15750291936⟩,⟨3097964184526284959653361182900423699473726720,1355023184908928676174832224194732919978224640,28561450176⟩,⟨0,0,0⟩,⟨-13727163695538929355132073240986503869732864,-5372742966546793606543272570992122621544448,82359998464⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨4590287330137473011202954361289955228,1423371711776460543246703485293060556,702070518864⟩,⟨-2035362153032198051824590977480960,-605989172168783217884018873848192,6058439680⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨-27429200532614139791797447502792,-7295163870108154510282686705872,1805974586400⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨1506617208092220471388405760,362095846238428626740576256,9781116928⟩,⟨0,0,0⟩,⟨-2570898023866961013045376,-580601117896716156857600,13206848384⟩,⟨0,0,0⟩,⟨7538761203752195371008,1605665465837503349760,25140492288⟩,⟨174999410385520549320,36242002456032113512,13262906728⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨-61134891088609280,-11691111414693888,82095570944⟩,⟨2138286476937640,398735248770656,93483946016⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨-11838983328,-2627811720,238024419480⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,304589025636⟩,⟨0,0,673961882880⟩,⟨0,0,0⟩,⟨0,0,6886871040⟩,⟨0,0,655935098840⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,1822756015360⟩,⟨0,0,0⟩,⟨0,0,0⟩]

end A263979EndpointRuntime
namespace A263979EndpointRuntime



set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast38Shell0 : weightedShellBall 1 23549 0 = fast38Shells 0 := by decide +kernel

private def fast38Blocks1 : Fin 12 → Ball := ![⟨-641812756263088524314513295612682495915850527855389698988850993,7092608136669010219697050170627515854395811696157005362579259283,2661⟩,⟨-1102904636925146396650021223474882714701870128746171316265016440,-1374638809526922739665821836220488697945027048328700709078770107,2183⟩,⟨1967523293854963498905842820823253019498899784998809773414593896,-3315674970112525263016111345119700487067670210364676260273619270,2680⟩,⟨-309119645567796613134954724942778728148707115021802843703145872,619084337519998154637542040054428880149104547308582944260196911,815⟩,⟨-96193565811884630537661881820189824111059486004535685840633809,78591932799216511273396856210627167201406554072022574519898006,4262⟩,⟨894125288674488183356425112232918146763035785233156930690340,-902330723163046925315939977604220480877085151577015409816430,11242⟩,⟨6770593534700995383223249468977879539216114594368549474177,-3453311040824017954408399486361666516095095230921055015130,138309⟩,⟨-104793172828432778766886554215663910346082348989596661,68264473940950757681056815666361456250721113467114558,310928⟩,⟨-1224362823215118690742809852395669724046495984528,275683800383701505926184535325266971861204210220,9247386⟩,⟨63279901627080019918708781611296597738,-15844905229945290760414052026497613334,26280524⟩,⟨2160105892139167653285916308,368727761242752670853864060,3323574912⟩,⟨0,0,7440996776⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast38Shell1Block0 : fourCells 1 23549 1 0 = fast38Blocks1 0 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast38Shell1Block1 : fourCells 1 23549 1 1 = fast38Blocks1 1 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast38Shell1Block2 : fourCells 1 23549 1 2 = fast38Blocks1 2 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast38Shell1Block3 : fourCells 1 23549 1 3 = fast38Blocks1 3 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast38Shell1Block4 : fourCells 1 23549 1 4 = fast38Blocks1 4 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast38Shell1Block5 : fourCells 1 23549 1 5 = fast38Blocks1 5 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast38Shell1Block6 : fourCells 1 23549 1 6 = fast38Blocks1 6 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast38Shell1Block7 : fourCells 1 23549 1 7 = fast38Blocks1 7 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast38Shell1Block8 : fourCells 1 23549 1 8 = fast38Blocks1 8 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast38Shell1Block9 : fourCells 1 23549 1 9 = fast38Blocks1 9 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast38Shell1Block10 : fourCells 1 23549 1 10 = fast38Blocks1 10 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast38Shell1Block11 : fourCells 1 23549 1 11 = fast38Blocks1 11 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast38Shell1 : weightedShellBall 1 23549 1 = fast38Shells 1 := by
  apply shell_from_blocks 1 23549 1 fast38Blocks1 _ _ (by decide +kernel) (by decide +kernel)
  intro b
  fin_cases b
  · exact fast38Shell1Block0
  · exact fast38Shell1Block1
  · exact fast38Shell1Block2
  · exact fast38Shell1Block3
  · exact fast38Shell1Block4
  · exact fast38Shell1Block5
  · exact fast38Shell1Block6
  · exact fast38Shell1Block7
  · exact fast38Shell1Block8
  · exact fast38Shell1Block9
  · exact fast38Shell1Block10
  · exact fast38Shell1Block11


end A263979EndpointRuntime
namespace A263979EndpointRuntime



private def fast38Blocks2 : Fin 12 → Ball := ![⟨13515957751866773617130030283974609368880593427537570091851048,169853542662437787182663474576011837713816364566954973976297826,136⟩,⟨-4626144113889815578247111104458698768493151831747279628594465,-30229039517753647379152384399872232823202675854732738701719882,93⟩,⟨1468523340472375461322302412783076074242119195225931282475996,-5289607823502646198340828837551687606837728681474518300768924,299⟩,⟨-9269325800121948030786406392826019750639582948753556664176,55369312641897248561199168800194680536758361268066929508439,586⟩,⟨-156354344968234683742210421853975579376830106448931283921,297284563497590075883864413866256737749890942642073068980,6253⟩,⟨2042265629625707049006158735330607367293054500138469,-5136072801322059858972910874560813964879983240589786,17006⟩,⟨37167586531014197208400971235658432764216024766,-41168811734539768993474933620228531922846207531,439554⟩,⟨-1880262505088090279260417220473976694,2185395765878610029937931719977754197,933504⟩,⟨-87376118041431221425199274,41765472271571178361718992,141047660⟩,⟨0,0,371541450⟩,⟨0,0,0⟩,⟨0,0,0⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast38Shell2Block0 : fourCells 1 23549 2 0 = fast38Blocks2 0 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast38Shell2Block1 : fourCells 1 23549 2 1 = fast38Blocks2 1 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast38Shell2Block2 : fourCells 1 23549 2 2 = fast38Blocks2 2 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast38Shell2Block3 : fourCells 1 23549 2 3 = fast38Blocks2 3 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast38Shell2Block4 : fourCells 1 23549 2 4 = fast38Blocks2 4 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast38Shell2Block5 : fourCells 1 23549 2 5 = fast38Blocks2 5 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast38Shell2Block6 : fourCells 1 23549 2 6 = fast38Blocks2 6 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast38Shell2Block7 : fourCells 1 23549 2 7 = fast38Blocks2 7 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast38Shell2Block8 : fourCells 1 23549 2 8 = fast38Blocks2 8 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast38Shell2Block9 : fourCells 1 23549 2 9 = fast38Blocks2 9 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast38Shell2Block10 : fourCells 1 23549 2 10 = fast38Blocks2 10 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast38Shell2Block11 : fourCells 1 23549 2 11 = fast38Blocks2 11 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast38Shell2 : weightedShellBall 1 23549 2 = fast38Shells 2 := by
  apply shell_from_blocks 1 23549 2 fast38Blocks2 _ _ (by decide +kernel) (by decide +kernel)
  intro b
  fin_cases b
  · exact fast38Shell2Block0
  · exact fast38Shell2Block1
  · exact fast38Shell2Block2
  · exact fast38Shell2Block3
  · exact fast38Shell2Block4
  · exact fast38Shell2Block5
  · exact fast38Shell2Block6
  · exact fast38Shell2Block7
  · exact fast38Shell2Block8
  · exact fast38Shell2Block9
  · exact fast38Shell2Block10
  · exact fast38Shell2Block11
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast38Shell3 : weightedShellBall 1 23549 3 = fast38Shells 3 := by decide +kernel


end A263979EndpointRuntime
namespace A263979EndpointRuntime



private def fast38Blocks4 : Fin 12 → Ball := ![⟨81857558757356621161925109261238072571634872216554814724056,228385013831867452734792864738453357009133144215748330893216,76⟩,⟨-1077136594325160543290261603358278683095195313689582301356,-2235040059630220996254136014516328900767481271728215190952,86⟩,⟨-1935764915750418950296729855486030041158253791368070913,-14717803429632099794419853281613510197357801957029383622,390⟩,⟨57232163136942613010264192068454499474884341442818,237471323218539129012630342903017697091201106317812,831⟩,⟨-291991834514091962659379524709856552478125484,2433750249456635286741625851530701358650982384,19455⟩,⟨12152578697963355538339476932613144,-126828246735397090696682204362052182,50659⟩,⟨2089189206862093685827265,-3735442673869055314170728,6667831⟩,⟨0,0,13196926⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast38Shell4Block0 : fourCells 1 23549 4 0 = fast38Blocks4 0 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast38Shell4Block1 : fourCells 1 23549 4 1 = fast38Blocks4 1 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast38Shell4Block2 : fourCells 1 23549 4 2 = fast38Blocks4 2 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast38Shell4Block3 : fourCells 1 23549 4 3 = fast38Blocks4 3 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast38Shell4Block4 : fourCells 1 23549 4 4 = fast38Blocks4 4 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast38Shell4Block5 : fourCells 1 23549 4 5 = fast38Blocks4 5 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast38Shell4Block6 : fourCells 1 23549 4 6 = fast38Blocks4 6 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast38Shell4Block7 : fourCells 1 23549 4 7 = fast38Blocks4 7 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast38Shell4Block8 : fourCells 1 23549 4 8 = fast38Blocks4 8 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast38Shell4Block9 : fourCells 1 23549 4 9 = fast38Blocks4 9 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast38Shell4Block10 : fourCells 1 23549 4 10 = fast38Blocks4 10 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast38Shell4Block11 : fourCells 1 23549 4 11 = fast38Blocks4 11 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast38Shell4 : weightedShellBall 1 23549 4 = fast38Shells 4 := by
  apply shell_from_blocks 1 23549 4 fast38Blocks4 _ _ (by decide +kernel) (by decide +kernel)
  intro b
  fin_cases b
  · exact fast38Shell4Block0
  · exact fast38Shell4Block1
  · exact fast38Shell4Block2
  · exact fast38Shell4Block3
  · exact fast38Shell4Block4
  · exact fast38Shell4Block5
  · exact fast38Shell4Block6
  · exact fast38Shell4Block7
  · exact fast38Shell4Block8
  · exact fast38Shell4Block9
  · exact fast38Shell4Block10
  · exact fast38Shell4Block11


end A263979EndpointRuntime
namespace A263979EndpointRuntime



private def fast38Blocks5 : Fin 12 → Ball := ![⟨4429937464730941075933571213401805746378053587495340060960,8859642869550141057393477602909352008485686830791528521769,76⟩,⟨-11151250767244018542181174445383866014120040737776021279,-16891709873187493017868418206246087890222589390558012671,88⟩,⟨-6231602826015725184933723410164726374573443088632304,-23287072164368936823244325635333033762775191086423770,474⟩,⟨5540585684220851473954281066977035204947533301,15471299483953343877967601009210891081684124818,1034⟩,⟨-225059861212102187992880859627217883511,6989331006552309315934682906980925996675,36930⟩,⟨22768497360343010937890546,-668567124474255181063595875,94435⟩,⟨18651614041954,-37360328717113,28458426⟩,⟨0,0,10710090⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast38Shell5Block0 : fourCells 1 23549 5 0 = fast38Blocks5 0 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast38Shell5Block1 : fourCells 1 23549 5 1 = fast38Blocks5 1 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast38Shell5Block2 : fourCells 1 23549 5 2 = fast38Blocks5 2 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast38Shell5Block3 : fourCells 1 23549 5 3 = fast38Blocks5 3 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast38Shell5Block4 : fourCells 1 23549 5 4 = fast38Blocks5 4 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast38Shell5Block5 : fourCells 1 23549 5 5 = fast38Blocks5 5 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast38Shell5Block6 : fourCells 1 23549 5 6 = fast38Blocks5 6 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast38Shell5Block7 : fourCells 1 23549 5 7 = fast38Blocks5 7 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast38Shell5Block8 : fourCells 1 23549 5 8 = fast38Blocks5 8 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast38Shell5Block9 : fourCells 1 23549 5 9 = fast38Blocks5 9 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast38Shell5Block10 : fourCells 1 23549 5 10 = fast38Blocks5 10 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast38Shell5Block11 : fourCells 1 23549 5 11 = fast38Blocks5 11 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast38Shell5 : weightedShellBall 1 23549 5 = fast38Shells 5 := by
  apply shell_from_blocks 1 23549 5 fast38Blocks5 _ _ (by decide +kernel) (by decide +kernel)
  intro b
  fin_cases b
  · exact fast38Shell5Block0
  · exact fast38Shell5Block1
  · exact fast38Shell5Block2
  · exact fast38Shell5Block3
  · exact fast38Shell5Block4
  · exact fast38Shell5Block5
  · exact fast38Shell5Block6
  · exact fast38Shell5Block7
  · exact fast38Shell5Block8
  · exact fast38Shell5Block9
  · exact fast38Shell5Block10
  · exact fast38Shell5Block11
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast38Shell6 : weightedShellBall 1 23549 6 = fast38Shells 6 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast38Shell7 : weightedShellBall 1 23549 7 = fast38Shells 7 := by decide +kernel


end A263979EndpointRuntime
namespace A263979EndpointRuntime



private def fast38Blocks8 : Fin 12 → Ball := ![⟨445132730385741439945059666131868467598420115035244793,481922484690387063779461700741628700647313472381042472,82⟩,⟨-8120693882251654193678231416677767982992262693524,-7112923874442016337946514121327059109567663026590,98⟩,⟨-51512501102842894574175494431419635845597829,-95297521056380107023699830246020073652772811,983⟩,⟨2795028505103091639133198866386304,4888053628067737155813588623514877,2261⟩,⟨19826815748105632143212,188108258022702747946959,292799⟩,⟨0,0,713540⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast38Shell8Block0 : fourCells 1 23549 8 0 = fast38Blocks8 0 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast38Shell8Block1 : fourCells 1 23549 8 1 = fast38Blocks8 1 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast38Shell8Block2 : fourCells 1 23549 8 2 = fast38Blocks8 2 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast38Shell8Block3 : fourCells 1 23549 8 3 = fast38Blocks8 3 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast38Shell8Block4 : fourCells 1 23549 8 4 = fast38Blocks8 4 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast38Shell8Block5 : fourCells 1 23549 8 5 = fast38Blocks8 5 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast38Shell8Block6 : fourCells 1 23549 8 6 = fast38Blocks8 6 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast38Shell8Block7 : fourCells 1 23549 8 7 = fast38Blocks8 7 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast38Shell8Block8 : fourCells 1 23549 8 8 = fast38Blocks8 8 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast38Shell8Block9 : fourCells 1 23549 8 9 = fast38Blocks8 9 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast38Shell8Block10 : fourCells 1 23549 8 10 = fast38Blocks8 10 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast38Shell8Block11 : fourCells 1 23549 8 11 = fast38Blocks8 11 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast38Shell8 : weightedShellBall 1 23549 8 = fast38Shells 8 := by
  apply shell_from_blocks 1 23549 8 fast38Blocks8 _ _ (by decide +kernel) (by decide +kernel)
  intro b
  fin_cases b
  · exact fast38Shell8Block0
  · exact fast38Shell8Block1
  · exact fast38Shell8Block2
  · exact fast38Shell8Block3
  · exact fast38Shell8Block4
  · exact fast38Shell8Block5
  · exact fast38Shell8Block6
  · exact fast38Shell8Block7
  · exact fast38Shell8Block8
  · exact fast38Shell8Block9
  · exact fast38Shell8Block10
  · exact fast38Shell8Block11

private def fast38Blocks9 : Fin 12 → Ball := ![⟨19246253486262845638212451208253623045902380468021754,18109398431999809779792023888924144687616916563363653,85⟩,⟨-69713834188611132511029221477946559781255933222,-54186826462977778313045263707374341724165845960,106⟩,⟨-94230216908722710909582108616559687902429,-155953273783956199194426569258048680295760,1309⟩,⟨213312067005247696453062111395,345241986706226133811090262288,3032⟩,⟨76743851417587957,582364793684093093,601963⟩,⟨0,0,985648⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast38Shell9Block0 : fourCells 1 23549 9 0 = fast38Blocks9 0 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast38Shell9Block1 : fourCells 1 23549 9 1 = fast38Blocks9 1 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast38Shell9Block2 : fourCells 1 23549 9 2 = fast38Blocks9 2 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast38Shell9Block3 : fourCells 1 23549 9 3 = fast38Blocks9 3 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast38Shell9Block4 : fourCells 1 23549 9 4 = fast38Blocks9 4 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast38Shell9Block5 : fourCells 1 23549 9 5 = fast38Blocks9 5 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast38Shell9Block6 : fourCells 1 23549 9 6 = fast38Blocks9 6 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast38Shell9Block7 : fourCells 1 23549 9 7 = fast38Blocks9 7 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast38Shell9Block8 : fourCells 1 23549 9 8 = fast38Blocks9 8 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast38Shell9Block9 : fourCells 1 23549 9 9 = fast38Blocks9 9 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast38Shell9Block10 : fourCells 1 23549 9 10 = fast38Blocks9 10 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast38Shell9Block11 : fourCells 1 23549 9 11 = fast38Blocks9 11 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast38Shell9 : weightedShellBall 1 23549 9 = fast38Shells 9 := by
  apply shell_from_blocks 1 23549 9 fast38Blocks9 _ _ (by decide +kernel) (by decide +kernel)
  intro b
  fin_cases b
  · exact fast38Shell9Block0
  · exact fast38Shell9Block1
  · exact fast38Shell9Block2
  · exact fast38Shell9Block3
  · exact fast38Shell9Block4
  · exact fast38Shell9Block5
  · exact fast38Shell9Block6
  · exact fast38Shell9Block7
  · exact fast38Shell9Block8
  · exact fast38Shell9Block9
  · exact fast38Shell9Block10
  · exact fast38Shell9Block11


end A263979EndpointRuntime
namespace A263979EndpointRuntime



private def fast38Blocks10 : Fin 12 → Ball := ![⟨818690910601856318692696198363349496810661700748032,681723090510849941049874464238359849351245048633903,89⟩,⟨-594470009415953207118826312321457358365446032,-417210711652318550670964327555837968357869553,107⟩,⟨-170081092277617122534630016711867707517,-258036758334479568501927631743561659374,1764⟩,⟨16224399483025875393042308,24714228467799523413799400,4118⟩,⟨279287423175,1824175818975,1250212⟩,⟨0,0,563750⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast38Shell10Block0 : fourCells 1 23549 10 0 = fast38Blocks10 0 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast38Shell10Block1 : fourCells 1 23549 10 1 = fast38Blocks10 1 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast38Shell10Block2 : fourCells 1 23549 10 2 = fast38Blocks10 2 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast38Shell10Block3 : fourCells 1 23549 10 3 = fast38Blocks10 3 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast38Shell10Block4 : fourCells 1 23549 10 4 = fast38Blocks10 4 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast38Shell10Block5 : fourCells 1 23549 10 5 = fast38Blocks10 5 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast38Shell10Block6 : fourCells 1 23549 10 6 = fast38Blocks10 6 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast38Shell10Block7 : fourCells 1 23549 10 7 = fast38Blocks10 7 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast38Shell10Block8 : fourCells 1 23549 10 8 = fast38Blocks10 8 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast38Shell10Block9 : fourCells 1 23549 10 9 = fast38Blocks10 9 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast38Shell10Block10 : fourCells 1 23549 10 10 = fast38Blocks10 10 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast38Shell10Block11 : fourCells 1 23549 10 11 = fast38Blocks10 11 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast38Shell10 : weightedShellBall 1 23549 10 = fast38Shells 10 := by
  apply shell_from_blocks 1 23549 10 fast38Blocks10 _ _ (by decide +kernel) (by decide +kernel)
  intro b
  fin_cases b
  · exact fast38Shell10Block0
  · exact fast38Shell10Block1
  · exact fast38Shell10Block2
  · exact fast38Shell10Block3
  · exact fast38Shell10Block4
  · exact fast38Shell10Block5
  · exact fast38Shell10Block6
  · exact fast38Shell10Block7
  · exact fast38Shell10Block8
  · exact fast38Shell10Block9
  · exact fast38Shell10Block10
  · exact fast38Shell10Block11
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast38Shell11 : weightedShellBall 1 23549 11 = fast38Shells 11 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast38Shell12 : weightedShellBall 1 23549 12 = fast38Shells 12 := by decide +kernel

private def fast38Blocks13 : Fin 12 → Ball := ![⟨60013736432674743516099213914715397404072849487,37253045825247455828698309947925722532489608199,101⟩,⟨-364792736074320739965656482273454865436,-202000384482179191615476869330077152120,130⟩,⟨-971063556502981413743703272329,-1234642819625978882033081018888,4662⟩,⟨7151928035840,9635233206129,10872⟩,⟨0,0,4937479⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast38Shell13Block0 : fourCells 1 23549 13 0 = fast38Blocks13 0 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast38Shell13Block1 : fourCells 1 23549 13 1 = fast38Blocks13 1 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast38Shell13Block2 : fourCells 1 23549 13 2 = fast38Blocks13 2 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast38Shell13Block3 : fourCells 1 23549 13 3 = fast38Blocks13 3 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast38Shell13Block4 : fourCells 1 23549 13 4 = fast38Blocks13 4 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast38Shell13Block5 : fourCells 1 23549 13 5 = fast38Blocks13 5 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast38Shell13Block6 : fourCells 1 23549 13 6 = fast38Blocks13 6 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast38Shell13Block7 : fourCells 1 23549 13 7 = fast38Blocks13 7 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast38Shell13Block8 : fourCells 1 23549 13 8 = fast38Blocks13 8 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast38Shell13Block9 : fourCells 1 23549 13 9 = fast38Blocks13 9 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast38Shell13Block10 : fourCells 1 23549 13 10 = fast38Blocks13 10 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast38Shell13Block11 : fourCells 1 23549 13 11 = fast38Blocks13 11 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast38Shell13 : weightedShellBall 1 23549 13 = fast38Shells 13 := by
  apply shell_from_blocks 1 23549 13 fast38Blocks13 _ _ (by decide +kernel) (by decide +kernel)
  intro b
  fin_cases b
  · exact fast38Shell13Block0
  · exact fast38Shell13Block1
  · exact fast38Shell13Block2
  · exact fast38Shell13Block3
  · exact fast38Shell13Block4
  · exact fast38Shell13Block5
  · exact fast38Shell13Block6
  · exact fast38Shell13Block7
  · exact fast38Shell13Block8
  · exact fast38Shell13Block9
  · exact fast38Shell13Block10
  · exact fast38Shell13Block11
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast38Shell14 : weightedShellBall 1 23549 14 = fast38Shells 14 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast38Shell15 : weightedShellBall 1 23549 15 = fast38Shells 15 := by decide +kernel


end A263979EndpointRuntime
namespace A263979EndpointRuntime



private def fast38Blocks16 : Fin 12 → Ball := ![⟨4289257596056562123134367588725288699541458,2126615726737074926299578978300798572076897,120⟩,⟨-225523457816232373899465267073153,-105183133099762271312518741218120,165⟩,⟨-5511850801329990311836,-6284747741915564886324,13178⟩,⟨0,0,30323⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast38Shell16Block0 : fourCells 1 23549 16 0 = fast38Blocks16 0 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast38Shell16Block1 : fourCells 1 23549 16 1 = fast38Blocks16 1 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast38Shell16Block2 : fourCells 1 23549 16 2 = fast38Blocks16 2 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast38Shell16Block3 : fourCells 1 23549 16 3 = fast38Blocks16 3 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast38Shell16Block4 : fourCells 1 23549 16 4 = fast38Blocks16 4 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast38Shell16Block5 : fourCells 1 23549 16 5 = fast38Blocks16 5 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast38Shell16Block6 : fourCells 1 23549 16 6 = fast38Blocks16 6 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast38Shell16Block7 : fourCells 1 23549 16 7 = fast38Blocks16 7 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast38Shell16Block8 : fourCells 1 23549 16 8 = fast38Blocks16 8 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast38Shell16Block9 : fourCells 1 23549 16 9 = fast38Blocks16 9 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast38Shell16Block10 : fourCells 1 23549 16 10 = fast38Blocks16 10 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast38Shell16Block11 : fourCells 1 23549 16 11 = fast38Blocks16 11 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast38Shell16 : weightedShellBall 1 23549 16 = fast38Shells 16 := by
  apply shell_from_blocks 1 23549 16 fast38Blocks16 _ _ (by decide +kernel) (by decide +kernel)
  intro b
  fin_cases b
  · exact fast38Shell16Block0
  · exact fast38Shell16Block1
  · exact fast38Shell16Block2
  · exact fast38Shell16Block3
  · exact fast38Shell16Block4
  · exact fast38Shell16Block5
  · exact fast38Shell16Block6
  · exact fast38Shell16Block7
  · exact fast38Shell16Block8
  · exact fast38Shell16Block9
  · exact fast38Shell16Block10
  · exact fast38Shell16Block11

private def fast38Blocks17 : Fin 12 → Ball := ![⟨177860626408261778560292960198801624539362,82660155014900547185606211963477168573903,131⟩,⟨-1927510488665085936379962019578,-857173060365164268784624536535,182⟩,⟨-9848789391496515276,-10923057352925264975,18802⟩,⟨0,0,43033⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast38Shell17Block0 : fourCells 1 23549 17 0 = fast38Blocks17 0 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast38Shell17Block1 : fourCells 1 23549 17 1 = fast38Blocks17 1 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast38Shell17Block2 : fourCells 1 23549 17 2 = fast38Blocks17 2 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast38Shell17Block3 : fourCells 1 23549 17 3 = fast38Blocks17 3 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast38Shell17Block4 : fourCells 1 23549 17 4 = fast38Blocks17 4 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast38Shell17Block5 : fourCells 1 23549 17 5 = fast38Blocks17 5 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast38Shell17Block6 : fourCells 1 23549 17 6 = fast38Blocks17 6 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast38Shell17Block7 : fourCells 1 23549 17 7 = fast38Blocks17 7 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast38Shell17Block8 : fourCells 1 23549 17 8 = fast38Blocks17 8 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast38Shell17Block9 : fourCells 1 23549 17 9 = fast38Blocks17 9 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast38Shell17Block10 : fourCells 1 23549 17 10 = fast38Blocks17 10 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast38Shell17Block11 : fourCells 1 23549 17 11 = fast38Blocks17 11 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast38Shell17 : weightedShellBall 1 23549 17 = fast38Shells 17 := by
  apply shell_from_blocks 1 23549 17 fast38Blocks17 _ _ (by decide +kernel) (by decide +kernel)
  intro b
  fin_cases b
  · exact fast38Shell17Block0
  · exact fast38Shell17Block1
  · exact fast38Shell17Block2
  · exact fast38Shell17Block3
  · exact fast38Shell17Block4
  · exact fast38Shell17Block5
  · exact fast38Shell17Block6
  · exact fast38Shell17Block7
  · exact fast38Shell17Block8
  · exact fast38Shell17Block9
  · exact fast38Shell17Block10
  · exact fast38Shell17Block11

private def fast38Blocks18 : Fin 12 → Ball := ![⟨7377791553624672480734290763315575368368,3226983274538651548660126542771006873662,141⟩,⟨-16502614161529891650239817633,-7023661869716759143939687599,200⟩,⟨-17618682692614555,-19065284939175903,26931⟩,⟨0,0,40747⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast38Shell18Block0 : fourCells 1 23549 18 0 = fast38Blocks18 0 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast38Shell18Block1 : fourCells 1 23549 18 1 = fast38Blocks18 1 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast38Shell18Block2 : fourCells 1 23549 18 2 = fast38Blocks18 2 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast38Shell18Block3 : fourCells 1 23549 18 3 = fast38Blocks18 3 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast38Shell18Block4 : fourCells 1 23549 18 4 = fast38Blocks18 4 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast38Shell18Block5 : fourCells 1 23549 18 5 = fast38Blocks18 5 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast38Shell18Block6 : fourCells 1 23549 18 6 = fast38Blocks18 6 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast38Shell18Block7 : fourCells 1 23549 18 7 = fast38Blocks18 7 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast38Shell18Block8 : fourCells 1 23549 18 8 = fast38Blocks18 8 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast38Shell18Block9 : fourCells 1 23549 18 9 = fast38Blocks18 9 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast38Shell18Block10 : fourCells 1 23549 18 10 = fast38Blocks18 10 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast38Shell18Block11 : fourCells 1 23549 18 11 = fast38Blocks18 11 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast38Shell18 : weightedShellBall 1 23549 18 = fast38Shells 18 := by
  apply shell_from_blocks 1 23549 18 fast38Blocks18 _ _ (by decide +kernel) (by decide +kernel)
  intro b
  fin_cases b
  · exact fast38Shell18Block0
  · exact fast38Shell18Block1
  · exact fast38Shell18Block2
  · exact fast38Shell18Block3
  · exact fast38Shell18Block4
  · exact fast38Shell18Block5
  · exact fast38Shell18Block6
  · exact fast38Shell18Block7
  · exact fast38Shell18Block8
  · exact fast38Shell18Block9
  · exact fast38Shell18Block10
  · exact fast38Shell18Block11
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast38Shell19 : weightedShellBall 1 23549 19 = fast38Shells 19 := by decide +kernel


end A263979EndpointRuntime
namespace A263979EndpointRuntime



private def fast38Blocks20 : Fin 12 → Ball := ![⟨12718627415963963137198128994249627340,4978006929097587689066369927468445654,171⟩,⟨-1215795290002491356803521,-478456248614062185399015,251⟩,⟨-56592176110,-58727548776,55743⟩,⟨0,0,20144⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast38Shell20Block0 : fourCells 1 23549 20 0 = fast38Blocks20 0 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast38Shell20Block1 : fourCells 1 23549 20 1 = fast38Blocks20 1 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast38Shell20Block2 : fourCells 1 23549 20 2 = fast38Blocks20 2 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast38Shell20Block3 : fourCells 1 23549 20 3 = fast38Blocks20 3 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast38Shell20Block4 : fourCells 1 23549 20 4 = fast38Blocks20 4 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast38Shell20Block5 : fourCells 1 23549 20 5 = fast38Blocks20 5 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast38Shell20Block6 : fourCells 1 23549 20 6 = fast38Blocks20 6 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast38Shell20Block7 : fourCells 1 23549 20 7 = fast38Blocks20 7 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast38Shell20Block8 : fourCells 1 23549 20 8 = fast38Blocks20 8 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast38Shell20Block9 : fourCells 1 23549 20 9 = fast38Blocks20 9 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast38Shell20Block10 : fourCells 1 23549 20 10 = fast38Blocks20 10 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast38Shell20Block11 : fourCells 1 23549 20 11 = fast38Blocks20 11 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast38Shell20 : weightedShellBall 1 23549 20 = fast38Shells 20 := by
  apply shell_from_blocks 1 23549 20 fast38Blocks20 _ _ (by decide +kernel) (by decide +kernel)
  intro b
  fin_cases b
  · exact fast38Shell20Block0
  · exact fast38Shell20Block1
  · exact fast38Shell20Block2
  · exact fast38Shell20Block3
  · exact fast38Shell20Block4
  · exact fast38Shell20Block5
  · exact fast38Shell20Block6
  · exact fast38Shell20Block7
  · exact fast38Shell20Block8
  · exact fast38Shell20Block9
  · exact fast38Shell20Block10
  · exact fast38Shell20Block11
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast38Shell21 : weightedShellBall 1 23549 21 = fast38Shells 21 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast38Shell22 : weightedShellBall 1 23549 22 = fast38Shells 22 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast38Shell23 : weightedShellBall 1 23549 23 = fast38Shells 23 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast38Shell24 : weightedShellBall 1 23549 24 = fast38Shells 24 := by decide +kernel

private def fast38Blocks25 : Fin 12 → Ball := ![⟨1593205846712465232374582997222,494026619719134558016047153760,309⟩,⟨-58159246986745,-19597996850031,487⟩,⟨0,0,242880⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast38Shell25Block0 : fourCells 1 23549 25 0 = fast38Blocks25 0 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast38Shell25Block1 : fourCells 1 23549 25 1 = fast38Blocks25 1 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast38Shell25Block2 : fourCells 1 23549 25 2 = fast38Blocks25 2 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast38Shell25Block3 : fourCells 1 23549 25 3 = fast38Blocks25 3 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast38Shell25Block4 : fourCells 1 23549 25 4 = fast38Blocks25 4 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast38Shell25Block5 : fourCells 1 23549 25 5 = fast38Blocks25 5 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast38Shell25Block6 : fourCells 1 23549 25 6 = fast38Blocks25 6 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast38Shell25Block7 : fourCells 1 23549 25 7 = fast38Blocks25 7 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast38Shell25Block8 : fourCells 1 23549 25 8 = fast38Blocks25 8 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast38Shell25Block9 : fourCells 1 23549 25 9 = fast38Blocks25 9 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast38Shell25Block10 : fourCells 1 23549 25 10 = fast38Blocks25 10 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast38Shell25Block11 : fourCells 1 23549 25 11 = fast38Blocks25 11 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast38Shell25 : weightedShellBall 1 23549 25 = fast38Shells 25 := by
  apply shell_from_blocks 1 23549 25 fast38Blocks25 _ _ (by decide +kernel) (by decide +kernel)
  intro b
  fin_cases b
  · exact fast38Shell25Block0
  · exact fast38Shell25Block1
  · exact fast38Shell25Block2
  · exact fast38Shell25Block3
  · exact fast38Shell25Block4
  · exact fast38Shell25Block5
  · exact fast38Shell25Block6
  · exact fast38Shell25Block7
  · exact fast38Shell25Block8
  · exact fast38Shell25Block9
  · exact fast38Shell25Block10
  · exact fast38Shell25Block11

private def fast38Blocks26 : Fin 12 → Ball := ![⟨66532497157171746444753867152,19808746475182505980181828431,352⟩,⟨-503834967522,-165458408130,562⟩,⟨0,0,197126⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast38Shell26Block0 : fourCells 1 23549 26 0 = fast38Blocks26 0 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast38Shell26Block1 : fourCells 1 23549 26 1 = fast38Blocks26 1 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast38Shell26Block2 : fourCells 1 23549 26 2 = fast38Blocks26 2 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast38Shell26Block3 : fourCells 1 23549 26 3 = fast38Blocks26 3 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast38Shell26Block4 : fourCells 1 23549 26 4 = fast38Blocks26 4 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast38Shell26Block5 : fourCells 1 23549 26 5 = fast38Blocks26 5 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast38Shell26Block6 : fourCells 1 23549 26 6 = fast38Blocks26 6 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast38Shell26Block7 : fourCells 1 23549 26 7 = fast38Blocks26 7 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast38Shell26Block8 : fourCells 1 23549 26 8 = fast38Blocks26 8 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast38Shell26Block9 : fourCells 1 23549 26 9 = fast38Blocks26 9 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast38Shell26Block10 : fourCells 1 23549 26 10 = fast38Blocks26 10 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast38Shell26Block11 : fourCells 1 23549 26 11 = fast38Blocks26 11 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast38Shell26 : weightedShellBall 1 23549 26 = fast38Shells 26 := by
  apply shell_from_blocks 1 23549 26 fast38Blocks26 _ _ (by decide +kernel) (by decide +kernel)
  intro b
  fin_cases b
  · exact fast38Shell26Block0
  · exact fast38Shell26Block1
  · exact fast38Shell26Block2
  · exact fast38Shell26Block3
  · exact fast38Shell26Block4
  · exact fast38Shell26Block5
  · exact fast38Shell26Block6
  · exact fast38Shell26Block7
  · exact fast38Shell26Block8
  · exact fast38Shell26Block9
  · exact fast38Shell26Block10
  · exact fast38Shell26Block11
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast38Shell27 : weightedShellBall 1 23549 27 = fast38Shells 27 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast38Shell28 : weightedShellBall 1 23549 28 = fast38Shells 28 := by decide +kernel

private def fast38Blocks29 : Fin 12 → Ball := ![⟨4870801990821056789498240,1295455135837389406815917,548⟩,⟨-329769,-101031,892⟩,⟨0,0,319260⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast38Shell29Block0 : fourCells 1 23549 29 0 = fast38Blocks29 0 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast38Shell29Block1 : fourCells 1 23549 29 1 = fast38Blocks29 1 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast38Shell29Block2 : fourCells 1 23549 29 2 = fast38Blocks29 2 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast38Shell29Block3 : fourCells 1 23549 29 3 = fast38Blocks29 3 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast38Shell29Block4 : fourCells 1 23549 29 4 = fast38Blocks29 4 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast38Shell29Block5 : fourCells 1 23549 29 5 = fast38Blocks29 5 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast38Shell29Block6 : fourCells 1 23549 29 6 = fast38Blocks29 6 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast38Shell29Block7 : fourCells 1 23549 29 7 = fast38Blocks29 7 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast38Shell29Block8 : fourCells 1 23549 29 8 = fast38Blocks29 8 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast38Shell29Block9 : fourCells 1 23549 29 9 = fast38Blocks29 9 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast38Shell29Block10 : fourCells 1 23549 29 10 = fast38Blocks29 10 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast38Shell29Block11 : fourCells 1 23549 29 11 = fast38Blocks29 11 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast38Shell29 : weightedShellBall 1 23549 29 = fast38Shells 29 := by
  apply shell_from_blocks 1 23549 29 fast38Blocks29 _ _ (by decide +kernel) (by decide +kernel)
  intro b
  fin_cases b
  · exact fast38Shell29Block0
  · exact fast38Shell29Block1
  · exact fast38Shell29Block2
  · exact fast38Shell29Block3
  · exact fast38Shell29Block4
  · exact fast38Shell29Block5
  · exact fast38Shell29Block6
  · exact fast38Shell29Block7
  · exact fast38Shell29Block8
  · exact fast38Shell29Block9
  · exact fast38Shell29Block10
  · exact fast38Shell29Block11
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast38Shell30 : weightedShellBall 1 23549 30 = fast38Shells 30 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast38Shell31 : weightedShellBall 1 23549 31 = fast38Shells 31 := by decide +kernel


end A263979EndpointRuntime
namespace A263979EndpointRuntime



private def fast38Blocks32 : Fin 12 → Ball := ![⟨359205534003310315940,86330377158744007764,879⟩,⟨0,0,1453⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast38Shell32Block0 : fourCells 1 23549 32 0 = fast38Blocks32 0 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast38Shell32Block1 : fourCells 1 23549 32 1 = fast38Blocks32 1 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast38Shell32Block2 : fourCells 1 23549 32 2 = fast38Blocks32 2 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast38Shell32Block3 : fourCells 1 23549 32 3 = fast38Blocks32 3 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast38Shell32Block4 : fourCells 1 23549 32 4 = fast38Blocks32 4 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast38Shell32Block5 : fourCells 1 23549 32 5 = fast38Blocks32 5 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast38Shell32Block6 : fourCells 1 23549 32 6 = fast38Blocks32 6 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast38Shell32Block7 : fourCells 1 23549 32 7 = fast38Blocks32 7 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast38Shell32Block8 : fourCells 1 23549 32 8 = fast38Blocks32 8 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast38Shell32Block9 : fourCells 1 23549 32 9 = fast38Blocks32 9 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast38Shell32Block10 : fourCells 1 23549 32 10 = fast38Blocks32 10 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast38Shell32Block11 : fourCells 1 23549 32 11 = fast38Blocks32 11 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast38Shell32 : weightedShellBall 1 23549 32 = fast38Shells 32 := by
  apply shell_from_blocks 1 23549 32 fast38Blocks32 _ _ (by decide +kernel) (by decide +kernel)
  intro b
  fin_cases b
  · exact fast38Shell32Block0
  · exact fast38Shell32Block1
  · exact fast38Shell32Block2
  · exact fast38Shell32Block3
  · exact fast38Shell32Block4
  · exact fast38Shell32Block5
  · exact fast38Shell32Block6
  · exact fast38Shell32Block7
  · exact fast38Shell32Block8
  · exact fast38Shell32Block9
  · exact fast38Shell32Block10
  · exact fast38Shell32Block11
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast38Shell33 : weightedShellBall 1 23549 33 = fast38Shells 33 := by decide +kernel

private def fast38Blocks34 : Fin 12 → Ball := ![⟨634020670206150223,143184640726288550,1221⟩,⟨0,0,2036⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast38Shell34Block0 : fourCells 1 23549 34 0 = fast38Blocks34 0 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast38Shell34Block1 : fourCells 1 23549 34 1 = fast38Blocks34 1 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast38Shell34Block2 : fourCells 1 23549 34 2 = fast38Blocks34 2 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast38Shell34Block3 : fourCells 1 23549 34 3 = fast38Blocks34 3 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast38Shell34Block4 : fourCells 1 23549 34 4 = fast38Blocks34 4 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast38Shell34Block5 : fourCells 1 23549 34 5 = fast38Blocks34 5 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast38Shell34Block6 : fourCells 1 23549 34 6 = fast38Blocks34 6 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast38Shell34Block7 : fourCells 1 23549 34 7 = fast38Blocks34 7 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast38Shell34Block8 : fourCells 1 23549 34 8 = fast38Blocks34 8 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast38Shell34Block9 : fourCells 1 23549 34 9 = fast38Blocks34 9 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast38Shell34Block10 : fourCells 1 23549 34 10 = fast38Blocks34 10 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast38Shell34Block11 : fourCells 1 23549 34 11 = fast38Blocks34 11 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast38Shell34 : weightedShellBall 1 23549 34 = fast38Shells 34 := by
  apply shell_from_blocks 1 23549 34 fast38Blocks34 _ _ (by decide +kernel) (by decide +kernel)
  intro b
  fin_cases b
  · exact fast38Shell34Block0
  · exact fast38Shell34Block1
  · exact fast38Shell34Block2
  · exact fast38Shell34Block3
  · exact fast38Shell34Block4
  · exact fast38Shell34Block5
  · exact fast38Shell34Block6
  · exact fast38Shell34Block7
  · exact fast38Shell34Block8
  · exact fast38Shell34Block9
  · exact fast38Shell34Block10
  · exact fast38Shell34Block11
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast38Shell35 : weightedShellBall 1 23549 35 = fast38Shells 35 := by decide +kernel

private def fast38Blocks36 : Fin 12 → Ball := ![⟨1122095943916972,238992940326465,1723⟩,⟨0,0,2019⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast38Shell36Block0 : fourCells 1 23549 36 0 = fast38Blocks36 0 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast38Shell36Block1 : fourCells 1 23549 36 1 = fast38Blocks36 1 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast38Shell36Block2 : fourCells 1 23549 36 2 = fast38Blocks36 2 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast38Shell36Block3 : fourCells 1 23549 36 3 = fast38Blocks36 3 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast38Shell36Block4 : fourCells 1 23549 36 4 = fast38Blocks36 4 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast38Shell36Block5 : fourCells 1 23549 36 5 = fast38Blocks36 5 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast38Shell36Block6 : fourCells 1 23549 36 6 = fast38Blocks36 6 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast38Shell36Block7 : fourCells 1 23549 36 7 = fast38Blocks36 7 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast38Shell36Block8 : fourCells 1 23549 36 8 = fast38Blocks36 8 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast38Shell36Block9 : fourCells 1 23549 36 9 = fast38Blocks36 9 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast38Shell36Block10 : fourCells 1 23549 36 10 = fast38Blocks36 10 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast38Shell36Block11 : fourCells 1 23549 36 11 = fast38Blocks36 11 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast38Shell36 : weightedShellBall 1 23549 36 = fast38Shells 36 := by
  apply shell_from_blocks 1 23549 36 fast38Blocks36 _ _ (by decide +kernel) (by decide +kernel)
  intro b
  fin_cases b
  · exact fast38Shell36Block0
  · exact fast38Shell36Block1
  · exact fast38Shell36Block2
  · exact fast38Shell36Block3
  · exact fast38Shell36Block4
  · exact fast38Shell36Block5
  · exact fast38Shell36Block6
  · exact fast38Shell36Block7
  · exact fast38Shell36Block8
  · exact fast38Shell36Block9
  · exact fast38Shell36Block10
  · exact fast38Shell36Block11

private def fast38Blocks37 : Fin 12 → Ball := ![⟨47250041144265,9785382153149,2054⟩,⟨0,0,1527⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast38Shell37Block0 : fourCells 1 23549 37 0 = fast38Blocks37 0 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast38Shell37Block1 : fourCells 1 23549 37 1 = fast38Blocks37 1 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast38Shell37Block2 : fourCells 1 23549 37 2 = fast38Blocks37 2 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast38Shell37Block3 : fourCells 1 23549 37 3 = fast38Blocks37 3 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast38Shell37Block4 : fourCells 1 23549 37 4 = fast38Blocks37 4 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast38Shell37Block5 : fourCells 1 23549 37 5 = fast38Blocks37 5 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast38Shell37Block6 : fourCells 1 23549 37 6 = fast38Blocks37 6 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast38Shell37Block7 : fourCells 1 23549 37 7 = fast38Blocks37 7 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast38Shell37Block8 : fourCells 1 23549 37 8 = fast38Blocks37 8 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast38Shell37Block9 : fourCells 1 23549 37 9 = fast38Blocks37 9 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast38Shell37Block10 : fourCells 1 23549 37 10 = fast38Blocks37 10 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast38Shell37Block11 : fourCells 1 23549 37 11 = fast38Blocks37 11 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast38Shell37 : weightedShellBall 1 23549 37 = fast38Shells 37 := by
  apply shell_from_blocks 1 23549 37 fast38Blocks37 _ _ (by decide +kernel) (by decide +kernel)
  intro b
  fin_cases b
  · exact fast38Shell37Block0
  · exact fast38Shell37Block1
  · exact fast38Shell37Block2
  · exact fast38Shell37Block3
  · exact fast38Shell37Block4
  · exact fast38Shell37Block5
  · exact fast38Shell37Block6
  · exact fast38Shell37Block7
  · exact fast38Shell37Block8
  · exact fast38Shell37Block9
  · exact fast38Shell37Block10
  · exact fast38Shell37Block11
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast38Shell38 : weightedShellBall 1 23549 38 = fast38Shells 38 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast38Shell39 : weightedShellBall 1 23549 39 = fast38Shells 39 := by decide +kernel

private def fast38Blocks40 : Fin 12 → Ball := ![⟨3540206480,677010258,3490⟩,⟨0,0,1264⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast38Shell40Block0 : fourCells 1 23549 40 0 = fast38Blocks40 0 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast38Shell40Block1 : fourCells 1 23549 40 1 = fast38Blocks40 1 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast38Shell40Block2 : fourCells 1 23549 40 2 = fast38Blocks40 2 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast38Shell40Block3 : fourCells 1 23549 40 3 = fast38Blocks40 3 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast38Shell40Block4 : fourCells 1 23549 40 4 = fast38Blocks40 4 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast38Shell40Block5 : fourCells 1 23549 40 5 = fast38Blocks40 5 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast38Shell40Block6 : fourCells 1 23549 40 6 = fast38Blocks40 6 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast38Shell40Block7 : fourCells 1 23549 40 7 = fast38Blocks40 7 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast38Shell40Block8 : fourCells 1 23549 40 8 = fast38Blocks40 8 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast38Shell40Block9 : fourCells 1 23549 40 9 = fast38Blocks40 9 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast38Shell40Block10 : fourCells 1 23549 40 10 = fast38Blocks40 10 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast38Shell40Block11 : fourCells 1 23549 40 11 = fast38Blocks40 11 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast38Shell40 : weightedShellBall 1 23549 40 = fast38Shells 40 := by
  apply shell_from_blocks 1 23549 40 fast38Blocks40 _ _ (by decide +kernel) (by decide +kernel)
  intro b
  fin_cases b
  · exact fast38Shell40Block0
  · exact fast38Shell40Block1
  · exact fast38Shell40Block2
  · exact fast38Shell40Block3
  · exact fast38Shell40Block4
  · exact fast38Shell40Block5
  · exact fast38Shell40Block6
  · exact fast38Shell40Block7
  · exact fast38Shell40Block8
  · exact fast38Shell40Block9
  · exact fast38Shell40Block10
  · exact fast38Shell40Block11

private def fast38Blocks41 : Fin 12 → Ball := ![⟨149408405,27860812,4177⟩,⟨0,0,2355⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast38Shell41Block0 : fourCells 1 23549 41 0 = fast38Blocks41 0 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast38Shell41Block1 : fourCells 1 23549 41 1 = fast38Blocks41 1 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast38Shell41Block2 : fourCells 1 23549 41 2 = fast38Blocks41 2 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast38Shell41Block3 : fourCells 1 23549 41 3 = fast38Blocks41 3 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast38Shell41Block4 : fourCells 1 23549 41 4 = fast38Blocks41 4 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast38Shell41Block5 : fourCells 1 23549 41 5 = fast38Blocks41 5 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast38Shell41Block6 : fourCells 1 23549 41 6 = fast38Blocks41 6 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast38Shell41Block7 : fourCells 1 23549 41 7 = fast38Blocks41 7 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast38Shell41Block8 : fourCells 1 23549 41 8 = fast38Blocks41 8 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast38Shell41Block9 : fourCells 1 23549 41 9 = fast38Blocks41 9 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast38Shell41Block10 : fourCells 1 23549 41 10 = fast38Blocks41 10 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast38Shell41Block11 : fourCells 1 23549 41 11 = fast38Blocks41 11 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast38Shell41 : weightedShellBall 1 23549 41 = fast38Shells 41 := by
  apply shell_from_blocks 1 23549 41 fast38Blocks41 _ _ (by decide +kernel) (by decide +kernel)
  intro b
  fin_cases b
  · exact fast38Shell41Block0
  · exact fast38Shell41Block1
  · exact fast38Shell41Block2
  · exact fast38Shell41Block3
  · exact fast38Shell41Block4
  · exact fast38Shell41Block5
  · exact fast38Shell41Block6
  · exact fast38Shell41Block7
  · exact fast38Shell41Block8
  · exact fast38Shell41Block9
  · exact fast38Shell41Block10
  · exact fast38Shell41Block11
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast38Shell42 : weightedShellBall 1 23549 42 = fast38Shells 42 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast38Shell43 : weightedShellBall 1 23549 43 = fast38Shells 43 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast38Shell44 : weightedShellBall 1 23549 44 = fast38Shells 44 := by decide +kernel

private def fast38Blocks45 : Fin 12 → Ball := ![⟨428,95,8605⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast38Shell45Block0 : fourCells 1 23549 45 0 = fast38Blocks45 0 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast38Shell45Block1 : fourCells 1 23549 45 1 = fast38Blocks45 1 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast38Shell45Block2 : fourCells 1 23549 45 2 = fast38Blocks45 2 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast38Shell45Block3 : fourCells 1 23549 45 3 = fast38Blocks45 3 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast38Shell45Block4 : fourCells 1 23549 45 4 = fast38Blocks45 4 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast38Shell45Block5 : fourCells 1 23549 45 5 = fast38Blocks45 5 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast38Shell45Block6 : fourCells 1 23549 45 6 = fast38Blocks45 6 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast38Shell45Block7 : fourCells 1 23549 45 7 = fast38Blocks45 7 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast38Shell45Block8 : fourCells 1 23549 45 8 = fast38Blocks45 8 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast38Shell45Block9 : fourCells 1 23549 45 9 = fast38Blocks45 9 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast38Shell45Block10 : fourCells 1 23549 45 10 = fast38Blocks45 10 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast38Shell45Block11 : fourCells 1 23549 45 11 = fast38Blocks45 11 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast38Shell45 : weightedShellBall 1 23549 45 = fast38Shells 45 := by
  apply shell_from_blocks 1 23549 45 fast38Blocks45 _ _ (by decide +kernel) (by decide +kernel)
  intro b
  fin_cases b
  · exact fast38Shell45Block0
  · exact fast38Shell45Block1
  · exact fast38Shell45Block2
  · exact fast38Shell45Block3
  · exact fast38Shell45Block4
  · exact fast38Shell45Block5
  · exact fast38Shell45Block6
  · exact fast38Shell45Block7
  · exact fast38Shell45Block8
  · exact fast38Shell45Block9
  · exact fast38Shell45Block10
  · exact fast38Shell45Block11
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast38Shell46 : weightedShellBall 1 23549 46 = fast38Shells 46 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast38Shell47 : weightedShellBall 1 23549 47 = fast38Shells 47 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast38Shell48 : weightedShellBall 1 23549 48 = fast38Shells 48 := by decide +kernel

private def fast38Blocks49 : Fin 12 → Ball := ![⟨0,0,13209⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast38Shell49Block0 : fourCells 1 23549 49 0 = fast38Blocks49 0 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast38Shell49Block1 : fourCells 1 23549 49 1 = fast38Blocks49 1 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast38Shell49Block2 : fourCells 1 23549 49 2 = fast38Blocks49 2 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast38Shell49Block3 : fourCells 1 23549 49 3 = fast38Blocks49 3 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast38Shell49Block4 : fourCells 1 23549 49 4 = fast38Blocks49 4 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast38Shell49Block5 : fourCells 1 23549 49 5 = fast38Blocks49 5 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast38Shell49Block6 : fourCells 1 23549 49 6 = fast38Blocks49 6 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast38Shell49Block7 : fourCells 1 23549 49 7 = fast38Blocks49 7 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast38Shell49Block8 : fourCells 1 23549 49 8 = fast38Blocks49 8 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast38Shell49Block9 : fourCells 1 23549 49 9 = fast38Blocks49 9 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast38Shell49Block10 : fourCells 1 23549 49 10 = fast38Blocks49 10 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast38Shell49Block11 : fourCells 1 23549 49 11 = fast38Blocks49 11 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast38Shell49 : weightedShellBall 1 23549 49 = fast38Shells 49 := by
  apply shell_from_blocks 1 23549 49 fast38Blocks49 _ _ (by decide +kernel) (by decide +kernel)
  intro b
  fin_cases b
  · exact fast38Shell49Block0
  · exact fast38Shell49Block1
  · exact fast38Shell49Block2
  · exact fast38Shell49Block3
  · exact fast38Shell49Block4
  · exact fast38Shell49Block5
  · exact fast38Shell49Block6
  · exact fast38Shell49Block7
  · exact fast38Shell49Block8
  · exact fast38Shell49Block9
  · exact fast38Shell49Block10
  · exact fast38Shell49Block11


end A263979EndpointRuntime
namespace A263979EndpointRuntime



private def fast38Blocks50 : Fin 12 → Ball := ![⟨0,0,14620⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast38Shell50Block0 : fourCells 1 23549 50 0 = fast38Blocks50 0 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast38Shell50Block1 : fourCells 1 23549 50 1 = fast38Blocks50 1 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast38Shell50Block2 : fourCells 1 23549 50 2 = fast38Blocks50 2 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast38Shell50Block3 : fourCells 1 23549 50 3 = fast38Blocks50 3 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast38Shell50Block4 : fourCells 1 23549 50 4 = fast38Blocks50 4 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast38Shell50Block5 : fourCells 1 23549 50 5 = fast38Blocks50 5 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast38Shell50Block6 : fourCells 1 23549 50 6 = fast38Blocks50 6 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast38Shell50Block7 : fourCells 1 23549 50 7 = fast38Blocks50 7 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast38Shell50Block8 : fourCells 1 23549 50 8 = fast38Blocks50 8 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast38Shell50Block9 : fourCells 1 23549 50 9 = fast38Blocks50 9 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast38Shell50Block10 : fourCells 1 23549 50 10 = fast38Blocks50 10 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast38Shell50Block11 : fourCells 1 23549 50 11 = fast38Blocks50 11 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast38Shell50 : weightedShellBall 1 23549 50 = fast38Shells 50 := by
  apply shell_from_blocks 1 23549 50 fast38Blocks50 _ _ (by decide +kernel) (by decide +kernel)
  intro b
  fin_cases b
  · exact fast38Shell50Block0
  · exact fast38Shell50Block1
  · exact fast38Shell50Block2
  · exact fast38Shell50Block3
  · exact fast38Shell50Block4
  · exact fast38Shell50Block5
  · exact fast38Shell50Block6
  · exact fast38Shell50Block7
  · exact fast38Shell50Block8
  · exact fast38Shell50Block9
  · exact fast38Shell50Block10
  · exact fast38Shell50Block11
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast38Shell51 : weightedShellBall 1 23549 51 = fast38Shells 51 := by decide +kernel

private def fast38Blocks52 : Fin 12 → Ball := ![⟨0,0,14070⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast38Shell52Block0 : fourCells 1 23549 52 0 = fast38Blocks52 0 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast38Shell52Block1 : fourCells 1 23549 52 1 = fast38Blocks52 1 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast38Shell52Block2 : fourCells 1 23549 52 2 = fast38Blocks52 2 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast38Shell52Block3 : fourCells 1 23549 52 3 = fast38Blocks52 3 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast38Shell52Block4 : fourCells 1 23549 52 4 = fast38Blocks52 4 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast38Shell52Block5 : fourCells 1 23549 52 5 = fast38Blocks52 5 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast38Shell52Block6 : fourCells 1 23549 52 6 = fast38Blocks52 6 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast38Shell52Block7 : fourCells 1 23549 52 7 = fast38Blocks52 7 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast38Shell52Block8 : fourCells 1 23549 52 8 = fast38Blocks52 8 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast38Shell52Block9 : fourCells 1 23549 52 9 = fast38Blocks52 9 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast38Shell52Block10 : fourCells 1 23549 52 10 = fast38Blocks52 10 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast38Shell52Block11 : fourCells 1 23549 52 11 = fast38Blocks52 11 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast38Shell52 : weightedShellBall 1 23549 52 = fast38Shells 52 := by
  apply shell_from_blocks 1 23549 52 fast38Blocks52 _ _ (by decide +kernel) (by decide +kernel)
  intro b
  fin_cases b
  · exact fast38Shell52Block0
  · exact fast38Shell52Block1
  · exact fast38Shell52Block2
  · exact fast38Shell52Block3
  · exact fast38Shell52Block4
  · exact fast38Shell52Block5
  · exact fast38Shell52Block6
  · exact fast38Shell52Block7
  · exact fast38Shell52Block8
  · exact fast38Shell52Block9
  · exact fast38Shell52Block10
  · exact fast38Shell52Block11

private def fast38Blocks53 : Fin 12 → Ball := ![⟨0,0,17045⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast38Shell53Block0 : fourCells 1 23549 53 0 = fast38Blocks53 0 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast38Shell53Block1 : fourCells 1 23549 53 1 = fast38Blocks53 1 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast38Shell53Block2 : fourCells 1 23549 53 2 = fast38Blocks53 2 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast38Shell53Block3 : fourCells 1 23549 53 3 = fast38Blocks53 3 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast38Shell53Block4 : fourCells 1 23549 53 4 = fast38Blocks53 4 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast38Shell53Block5 : fourCells 1 23549 53 5 = fast38Blocks53 5 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast38Shell53Block6 : fourCells 1 23549 53 6 = fast38Blocks53 6 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast38Shell53Block7 : fourCells 1 23549 53 7 = fast38Blocks53 7 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast38Shell53Block8 : fourCells 1 23549 53 8 = fast38Blocks53 8 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast38Shell53Block9 : fourCells 1 23549 53 9 = fast38Blocks53 9 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast38Shell53Block10 : fourCells 1 23549 53 10 = fast38Blocks53 10 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast38Shell53Block11 : fourCells 1 23549 53 11 = fast38Blocks53 11 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast38Shell53 : weightedShellBall 1 23549 53 = fast38Shells 53 := by
  apply shell_from_blocks 1 23549 53 fast38Blocks53 _ _ (by decide +kernel) (by decide +kernel)
  intro b
  fin_cases b
  · exact fast38Shell53Block0
  · exact fast38Shell53Block1
  · exact fast38Shell53Block2
  · exact fast38Shell53Block3
  · exact fast38Shell53Block4
  · exact fast38Shell53Block5
  · exact fast38Shell53Block6
  · exact fast38Shell53Block7
  · exact fast38Shell53Block8
  · exact fast38Shell53Block9
  · exact fast38Shell53Block10
  · exact fast38Shell53Block11
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast38Shell54 : weightedShellBall 1 23549 54 = fast38Shells 54 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast38Shell55 : weightedShellBall 1 23549 55 = fast38Shells 55 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast38Shell56 : weightedShellBall 1 23549 56 = fast38Shells 56 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast38Shell57 : weightedShellBall 1 23549 57 = fast38Shells 57 := by decide +kernel

private def fast38Blocks58 : Fin 12 → Ball := ![⟨0,0,20230⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast38Shell58Block0 : fourCells 1 23549 58 0 = fast38Blocks58 0 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast38Shell58Block1 : fourCells 1 23549 58 1 = fast38Blocks58 1 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast38Shell58Block2 : fourCells 1 23549 58 2 = fast38Blocks58 2 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast38Shell58Block3 : fourCells 1 23549 58 3 = fast38Blocks58 3 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast38Shell58Block4 : fourCells 1 23549 58 4 = fast38Blocks58 4 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast38Shell58Block5 : fourCells 1 23549 58 5 = fast38Blocks58 5 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast38Shell58Block6 : fourCells 1 23549 58 6 = fast38Blocks58 6 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast38Shell58Block7 : fourCells 1 23549 58 7 = fast38Blocks58 7 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast38Shell58Block8 : fourCells 1 23549 58 8 = fast38Blocks58 8 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast38Shell58Block9 : fourCells 1 23549 58 9 = fast38Blocks58 9 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast38Shell58Block10 : fourCells 1 23549 58 10 = fast38Blocks58 10 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast38Shell58Block11 : fourCells 1 23549 58 11 = fast38Blocks58 11 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast38Shell58 : weightedShellBall 1 23549 58 = fast38Shells 58 := by
  apply shell_from_blocks 1 23549 58 fast38Blocks58 _ _ (by decide +kernel) (by decide +kernel)
  intro b
  fin_cases b
  · exact fast38Shell58Block0
  · exact fast38Shell58Block1
  · exact fast38Shell58Block2
  · exact fast38Shell58Block3
  · exact fast38Shell58Block4
  · exact fast38Shell58Block5
  · exact fast38Shell58Block6
  · exact fast38Shell58Block7
  · exact fast38Shell58Block8
  · exact fast38Shell58Block9
  · exact fast38Shell58Block10
  · exact fast38Shell58Block11
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast38Shell59 : weightedShellBall 1 23549 59 = fast38Shells 59 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast38Shell60 : weightedShellBall 1 23549 60 = fast38Shells 60 := by decide +kernel


end A263979EndpointRuntime
namespace A263979EndpointRuntime



set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast38Shells_correct : ∀ n : Fin 61, weightedShellBall 1 23549 n.val = fast38Shells n := by
  intro n
  fin_cases n
  · exact fast38Shell0
  · exact fast38Shell1
  · exact fast38Shell2
  · exact fast38Shell3
  · exact fast38Shell4
  · exact fast38Shell5
  · exact fast38Shell6
  · exact fast38Shell7
  · exact fast38Shell8
  · exact fast38Shell9
  · exact fast38Shell10
  · exact fast38Shell11
  · exact fast38Shell12
  · exact fast38Shell13
  · exact fast38Shell14
  · exact fast38Shell15
  · exact fast38Shell16
  · exact fast38Shell17
  · exact fast38Shell18
  · exact fast38Shell19
  · exact fast38Shell20
  · exact fast38Shell21
  · exact fast38Shell22
  · exact fast38Shell23
  · exact fast38Shell24
  · exact fast38Shell25
  · exact fast38Shell26
  · exact fast38Shell27
  · exact fast38Shell28
  · exact fast38Shell29
  · exact fast38Shell30
  · exact fast38Shell31
  · exact fast38Shell32
  · exact fast38Shell33
  · exact fast38Shell34
  · exact fast38Shell35
  · exact fast38Shell36
  · exact fast38Shell37
  · exact fast38Shell38
  · exact fast38Shell39
  · exact fast38Shell40
  · exact fast38Shell41
  · exact fast38Shell42
  · exact fast38Shell43
  · exact fast38Shell44
  · exact fast38Shell45
  · exact fast38Shell46
  · exact fast38Shell47
  · exact fast38Shell48
  · exact fast38Shell49
  · exact fast38Shell50
  · exact fast38Shell51
  · exact fast38Shell52
  · exact fast38Shell53
  · exact fast38Shell54
  · exact fast38Shell55
  · exact fast38Shell56
  · exact fast38Shell57
  · exact fast38Shell58
  · exact fast38Shell59
  · exact fast38Shell60

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private def endpointCert38 : endpointGuard 1 9 false := by
  have h := endpointSum_eq_table 1 23549 fast38Shells fast38Shells_correct
  unfold endpointGuard
  rw [show endpointMilli 1 9 false = 23549 by decide, h]
  decide +kernel

end A263979EndpointRuntime
namespace A263979EndpointRuntime

def fast39Shells : Fin 61 → Ball := ![⟨0,0,0⟩,⟨-726362847342999994152831358221719524123613559066021497340833496,12395730707259426096369221575123423549073722301584817728541282164,43145760936⟩,⟨662272768067574370571672207249779162276653686194622204125555392,8600626426621738505370327095312515541515359852001869932061642304,32915032576⟩,⟨0,0,0⟩,⟨82710574872150315935249188281228904301214016141067044970503168,231554676692849361935982235905882601715530852617231975054410752,20435352576⟩,⟨-18628238026768816840087409590579352226789655438797485655973344,-37279979279825726320429735370128874825913596093943732020273432,165644582592⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨7292577726161744192968620554668677657605015460786674614272,7895683426303319247034572834529797197240243733194050142208,16540696576⟩,⟨505076289239773651756028328968531734964755371245431730940,475263416916883719952696945992243223628724181257425255904,41780894148⟩,⟨-55223626978599015563187439285841536311282130801501384960,-45986692035334233832275269931036454683488863827638033152,122784557952⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨-114743549330243415684220120316532155860626616016392,-71229230923392613766295970223460805593335056307024,9470099672⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨1124384383507335638577576366604813646957490208768,557494248028409732354671923015407944655305179136,11478761472⟩,⟨-45074897994091301935965835482332399614625582872,-20949314104183668285680425553575231278162473560,15750798800⟩,⟨3097922196770000037375652049541121338624694656,1355062942270717630379725487475590751893910912,28561870080⟩,⟨0,0,0⟩,⟨-13727009954991803294038150679007290886240256,-5372912694791427159454294221171284502945792,82366474240⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨4590253410178509207142408180149506280,1423421889275014035204997151940609336,702096449340⟩,⟨-2035348191552513486591126710125952,-606010844912201772477803537130112,6059449216⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨-27429047857692035115703824466224,-7295433903861915145720790056648,1806160421016⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨1506610274335902653927653376,362109588052410922860281856,9781116928⟩,⟨0,0,0⟩,⟨-2570887507325735504684800,-580623440979886877851136,13206848384⟩,⟨0,0,0⟩,⟨7538733620466660725760,1605727875926567420928,25140492288⟩,⟨174998803506212247016,36243417881552906080,13262906728⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨-61134709266087936,-11691573819637760,82095570944⟩,⟨2138280423093616,398750948692392,93483946016⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨-11838983328,-2627811720,238052080656⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,304658203248⟩,⟨0,0,673961882880⟩,⟨0,0,0⟩,⟨0,0,6886871040⟩,⟨0,0,655935098840⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,1822846116992⟩,⟨0,0,0⟩,⟨0,0,0⟩]

end A263979EndpointRuntime
namespace A263979EndpointRuntime



set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast39Shell0 : weightedShellBall 1 23550 0 = fast39Shells 0 := by decide +kernel

private def fast39Blocks1 : Fin 12 → Ball := ![⟨-643397704875659083384436513161264876465450012871058362978364067,7092116321681554687240293310962331533989299991491879680792413001,2661⟩,⟨-1103060058881774579458459828487449541614135005660615695356081733,-1375481670135149136946264836380340988180300826717206379332222815,2183⟩,⟨1970034113117594369910251307308986546304409236272654824069409231,-3313994771389466174142198616778477262358005046705469682630147476,2678⟩,⟨-309769378264054421619300311551861939113845334795445407728873679,618743238537087659067316301449876493749587957106862862564793888,815⟩,⟨-96300191340584709402473429063176815548117384686425585729459445,78453679931212560293582758288095926961233459714594536310923611,4262⟩,⟨895730832377171825639231187403482745341958118350547700293803,-900682884368574492488443699956456697914576987292238087241516,11237⟩,⟨6777681314957291473624562080285339263191087750695525202152,-3438994015612872345405980354169585266760617351048464391345,138328⟩,⟨-104962478583798514537126897044250459869576334484193220,68000843679536714791314224516533452454278882903646389,311382⟩,⟨-1225117103469142904030571636448023818935142123356,272264873626771232302802841401937472139680028426,9257774⟩,⟨63329883902778710418120444198120670684,-15642865718305810380104606738677492486,26291078⟩,⟨2158806452541234681668311256,376231903823042417075010864,3325629552⟩,⟨0,0,7424788284⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast39Shell1Block0 : fourCells 1 23550 1 0 = fast39Blocks1 0 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast39Shell1Block1 : fourCells 1 23550 1 1 = fast39Blocks1 1 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast39Shell1Block2 : fourCells 1 23550 1 2 = fast39Blocks1 2 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast39Shell1Block3 : fourCells 1 23550 1 3 = fast39Blocks1 3 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast39Shell1Block4 : fourCells 1 23550 1 4 = fast39Blocks1 4 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast39Shell1Block5 : fourCells 1 23550 1 5 = fast39Blocks1 5 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast39Shell1Block6 : fourCells 1 23550 1 6 = fast39Blocks1 6 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast39Shell1Block7 : fourCells 1 23550 1 7 = fast39Blocks1 7 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast39Shell1Block8 : fourCells 1 23550 1 8 = fast39Blocks1 8 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast39Shell1Block9 : fourCells 1 23550 1 9 = fast39Blocks1 9 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast39Shell1Block10 : fourCells 1 23550 1 10 = fast39Blocks1 10 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast39Shell1Block11 : fourCells 1 23550 1 11 = fast39Blocks1 11 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast39Shell1 : weightedShellBall 1 23550 1 = fast39Shells 1 := by
  apply shell_from_blocks 1 23550 1 fast39Blocks1 _ _ (by decide +kernel) (by decide +kernel)
  intro b
  fin_cases b
  · exact fast39Shell1Block0
  · exact fast39Shell1Block1
  · exact fast39Shell1Block2
  · exact fast39Shell1Block3
  · exact fast39Shell1Block4
  · exact fast39Shell1Block5
  · exact fast39Shell1Block6
  · exact fast39Shell1Block7
  · exact fast39Shell1Block8
  · exact fast39Shell1Block9
  · exact fast39Shell1Block10
  · exact fast39Shell1Block11


end A263979EndpointRuntime
namespace A263979EndpointRuntime



private def fast39Blocks2 : Fin 12 → Ball := ![⟨13500216069502494089888539505589551646883140740278536632866348,169847592324724872912774844200008307025435275576808725797644970,136⟩,⟨-4614948387632323712345579919139766603556699936339376427809974,-30230101140168976566303641112142725782992524466236936198920744,93⟩,⟨1472232014724945365474691628722600811102553380781660195944198,-5288357567337790275255019410730773626192667704209932225940436,299⟩,⟨-9330928222699970452618494360443767973177757103824497430136,55357246675483358959343569054184604924355226439100604045314,586⟩,⟨-156769368145427605583495951255979829176883247434209681657,297057203412173482415100724894325499976182023736419414885,6254⟩,⟨2051541941709915236219546291396445119391024629304359,-5132296366786358039184122455731400605394662420769971,17000⟩,⟨37253513015662904583826507617630884217332276034,-41090460225624156303818627188532341849266371813,439621⟩,⟨-1885707016726466205797556510167270545,2180684595022339558527348879724561930,934863⟩,⟨-87491782650297321548736824,41522113483092155254799026,141204084⟩,⟨0,0,371694448⟩,⟨0,0,0⟩,⟨0,0,0⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast39Shell2Block0 : fourCells 1 23550 2 0 = fast39Blocks2 0 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast39Shell2Block1 : fourCells 1 23550 2 1 = fast39Blocks2 1 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast39Shell2Block2 : fourCells 1 23550 2 2 = fast39Blocks2 2 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast39Shell2Block3 : fourCells 1 23550 2 3 = fast39Blocks2 3 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast39Shell2Block4 : fourCells 1 23550 2 4 = fast39Blocks2 4 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast39Shell2Block5 : fourCells 1 23550 2 5 = fast39Blocks2 5 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast39Shell2Block6 : fourCells 1 23550 2 6 = fast39Blocks2 6 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast39Shell2Block7 : fourCells 1 23550 2 7 = fast39Blocks2 7 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast39Shell2Block8 : fourCells 1 23550 2 8 = fast39Blocks2 8 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast39Shell2Block9 : fourCells 1 23550 2 9 = fast39Blocks2 9 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast39Shell2Block10 : fourCells 1 23550 2 10 = fast39Blocks2 10 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast39Shell2Block11 : fourCells 1 23550 2 11 = fast39Blocks2 11 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast39Shell2 : weightedShellBall 1 23550 2 = fast39Shells 2 := by
  apply shell_from_blocks 1 23550 2 fast39Blocks2 _ _ (by decide +kernel) (by decide +kernel)
  intro b
  fin_cases b
  · exact fast39Shell2Block0
  · exact fast39Shell2Block1
  · exact fast39Shell2Block2
  · exact fast39Shell2Block3
  · exact fast39Shell2Block4
  · exact fast39Shell2Block5
  · exact fast39Shell2Block6
  · exact fast39Shell2Block7
  · exact fast39Shell2Block8
  · exact fast39Shell2Block9
  · exact fast39Shell2Block10
  · exact fast39Shell2Block11
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast39Shell3 : weightedShellBall 1 23550 3 = fast39Shells 3 := by decide +kernel


end A263979EndpointRuntime
namespace A263979EndpointRuntime



private def fast39Blocks4 : Fin 12 → Ball := ![⟨81850125894620226877846050727933847255712787611951723425586,228377762338802281194236493621058658388688185833195582373901,76⟩,⟨-1076154988603504517762064459687907452937445198866103403773,-2235429771373949206209195000874018452880099267109454538609,86⟩,⟨-1925189397815630858400519436088013972061588749644787965,-14718847102150349558450670823676081832080470188264447535,390⟩,⟨56965681581002682012314267192097161549795401359493,237532090059005681357518968654282342270240519664179,832⟩,⟨-295404711494711576896005253619089704164670798,2433318133249750572966872335041654056364204837,19458⟩,⟨12381340376784023873865087608419455,-126805614417411708813532445800699366,50643⟩,⟨2096983615488245965762009,-3731061478228733345918334,6668946⟩,⟨0,0,13215968⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast39Shell4Block0 : fourCells 1 23550 4 0 = fast39Blocks4 0 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast39Shell4Block1 : fourCells 1 23550 4 1 = fast39Blocks4 1 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast39Shell4Block2 : fourCells 1 23550 4 2 = fast39Blocks4 2 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast39Shell4Block3 : fourCells 1 23550 4 3 = fast39Blocks4 3 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast39Shell4Block4 : fourCells 1 23550 4 4 = fast39Blocks4 4 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast39Shell4Block5 : fourCells 1 23550 4 5 = fast39Blocks4 5 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast39Shell4Block6 : fourCells 1 23550 4 6 = fast39Blocks4 6 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast39Shell4Block7 : fourCells 1 23550 4 7 = fast39Blocks4 7 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast39Shell4Block8 : fourCells 1 23550 4 8 = fast39Blocks4 8 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast39Shell4Block9 : fourCells 1 23550 4 9 = fast39Blocks4 9 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast39Shell4Block10 : fourCells 1 23550 4 10 = fast39Blocks4 10 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast39Shell4Block11 : fourCells 1 23550 4 11 = fast39Blocks4 11 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast39Shell4 : weightedShellBall 1 23550 4 = fast39Shells 4 := by
  apply shell_from_blocks 1 23550 4 fast39Blocks4 _ _ (by decide +kernel) (by decide +kernel)
  intro b
  fin_cases b
  · exact fast39Shell4Block0
  · exact fast39Shell4Block1
  · exact fast39Shell4Block2
  · exact fast39Shell4Block3
  · exact fast39Shell4Block4
  · exact fast39Shell4Block5
  · exact fast39Shell4Block6
  · exact fast39Shell4Block7
  · exact fast39Shell4Block8
  · exact fast39Shell4Block9
  · exact fast39Shell4Block10
  · exact fast39Shell4Block11


end A263979EndpointRuntime
namespace A263979EndpointRuntime



private def fast39Blocks5 : Fin 12 → Ball := ![⟨4429612500963683003071215018107814939104617078298185740759,8859419179200371651798709391739645841591359779643424420935,76⟩,⟨-11143756052847786922084335392685347881689384738855993032,-16896058914778430937241157939069264866851241328951994084,88⟩,⟨-6214847853531000015978495684985423300049872750930799,-23291120395438724081759099994966483177702646484668904,474⟩,⟨5523258180471035518283903086426213126082523791,15477334315231276698986721286495440565572117440,1034⟩,⟨-234849119581359638886524292943745961631,6988970334495045833577392766306859189464,36934⟩,⟨23973166897229260543447575,-668523285106079710682681607,94402⟩,⟨18729527334621,-37321261046367,28463475⟩,⟨0,0,10693029⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast39Shell5Block0 : fourCells 1 23550 5 0 = fast39Blocks5 0 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast39Shell5Block1 : fourCells 1 23550 5 1 = fast39Blocks5 1 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast39Shell5Block2 : fourCells 1 23550 5 2 = fast39Blocks5 2 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast39Shell5Block3 : fourCells 1 23550 5 3 = fast39Blocks5 3 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast39Shell5Block4 : fourCells 1 23550 5 4 = fast39Blocks5 4 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast39Shell5Block5 : fourCells 1 23550 5 5 = fast39Blocks5 5 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast39Shell5Block6 : fourCells 1 23550 5 6 = fast39Blocks5 6 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast39Shell5Block7 : fourCells 1 23550 5 7 = fast39Blocks5 7 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast39Shell5Block8 : fourCells 1 23550 5 8 = fast39Blocks5 8 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast39Shell5Block9 : fourCells 1 23550 5 9 = fast39Blocks5 9 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast39Shell5Block10 : fourCells 1 23550 5 10 = fast39Blocks5 10 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast39Shell5Block11 : fourCells 1 23550 5 11 = fast39Blocks5 11 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast39Shell5 : weightedShellBall 1 23550 5 = fast39Shells 5 := by
  apply shell_from_blocks 1 23550 5 fast39Blocks5 _ _ (by decide +kernel) (by decide +kernel)
  intro b
  fin_cases b
  · exact fast39Shell5Block0
  · exact fast39Shell5Block1
  · exact fast39Shell5Block2
  · exact fast39Shell5Block3
  · exact fast39Shell5Block4
  · exact fast39Shell5Block5
  · exact fast39Shell5Block6
  · exact fast39Shell5Block7
  · exact fast39Shell5Block8
  · exact fast39Shell5Block9
  · exact fast39Shell5Block10
  · exact fast39Shell5Block11
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast39Shell6 : weightedShellBall 1 23550 6 = fast39Shells 6 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast39Shell7 : weightedShellBall 1 23550 7 = fast39Shells 7 := by decide +kernel


end A263979EndpointRuntime
namespace A263979EndpointRuntime



private def fast39Blocks8 : Fin 12 → Ball := ![⟨445111738591459763179015294643397807396147340208343635,481921388007167504980908321866239254160583604845222986,82⟩,⟨-8117558463614541124996691346328977643863423149650,-7116286875750525589297760788385048479242086819733,98⟩,⟨-51444379050309975692790376583108239201122754,-95333304323822658914305850436565654355771653,983⟩,⟨2789584641883741817632337585012468,4891136916198413215257678774556470,2261⟩,⟨19564159778544263696734,188135323573957866394092,292851⟩,⟨0,0,713289⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast39Shell8Block0 : fourCells 1 23550 8 0 = fast39Blocks8 0 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast39Shell8Block1 : fourCells 1 23550 8 1 = fast39Blocks8 1 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast39Shell8Block2 : fourCells 1 23550 8 2 = fast39Blocks8 2 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast39Shell8Block3 : fourCells 1 23550 8 3 = fast39Blocks8 3 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast39Shell8Block4 : fourCells 1 23550 8 4 = fast39Blocks8 4 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast39Shell8Block5 : fourCells 1 23550 8 5 = fast39Blocks8 5 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast39Shell8Block6 : fourCells 1 23550 8 6 = fast39Blocks8 6 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast39Shell8Block7 : fourCells 1 23550 8 7 = fast39Blocks8 7 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast39Shell8Block8 : fourCells 1 23550 8 8 = fast39Blocks8 8 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast39Shell8Block9 : fourCells 1 23550 8 9 = fast39Blocks8 9 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast39Shell8Block10 : fourCells 1 23550 8 10 = fast39Blocks8 10 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast39Shell8Block11 : fourCells 1 23550 8 11 = fast39Blocks8 11 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast39Shell8 : weightedShellBall 1 23550 8 = fast39Shells 8 := by
  apply shell_from_blocks 1 23550 8 fast39Blocks8 _ _ (by decide +kernel) (by decide +kernel)
  intro b
  fin_cases b
  · exact fast39Shell8Block0
  · exact fast39Shell8Block1
  · exact fast39Shell8Block2
  · exact fast39Shell8Block3
  · exact fast39Shell8Block4
  · exact fast39Shell8Block5
  · exact fast39Shell8Block6
  · exact fast39Shell8Block7
  · exact fast39Shell8Block8
  · exact fast39Shell8Block9
  · exact fast39Shell8Block10
  · exact fast39Shell8Block11

private def fast39Blocks9 : Fin 12 → Ball := ![⟨19245470133681042622239225206674637511885659852458161,18109466535631479118274107781950697403309775149610887,85⟩,⟨-69690065598669764093904432131320466773321806053,-54215825874696878709126613259439686675786790321,106⟩,⟨-94119011306759831281821490319968925603449,-156018994147727595956290638029221421622971,1309⟩,⟨212928084115366421859451604031,345477436533223955565241425773,3032⟩,⟨75931264219274445,582470225360945648,602091⟩,⟨0,0,985394⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast39Shell9Block0 : fourCells 1 23550 9 0 = fast39Blocks9 0 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast39Shell9Block1 : fourCells 1 23550 9 1 = fast39Blocks9 1 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast39Shell9Block2 : fourCells 1 23550 9 2 = fast39Blocks9 2 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast39Shell9Block3 : fourCells 1 23550 9 3 = fast39Blocks9 3 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast39Shell9Block4 : fourCells 1 23550 9 4 = fast39Blocks9 4 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast39Shell9Block5 : fourCells 1 23550 9 5 = fast39Blocks9 5 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast39Shell9Block6 : fourCells 1 23550 9 6 = fast39Blocks9 6 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast39Shell9Block7 : fourCells 1 23550 9 7 = fast39Blocks9 7 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast39Shell9Block8 : fourCells 1 23550 9 8 = fast39Blocks9 8 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast39Shell9Block9 : fourCells 1 23550 9 9 = fast39Blocks9 9 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast39Shell9Block10 : fourCells 1 23550 9 10 = fast39Blocks9 10 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast39Shell9Block11 : fourCells 1 23550 9 11 = fast39Blocks9 11 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast39Shell9 : weightedShellBall 1 23550 9 = fast39Shells 9 := by
  apply shell_from_blocks 1 23550 9 fast39Blocks9 _ _ (by decide +kernel) (by decide +kernel)
  intro b
  fin_cases b
  · exact fast39Shell9Block0
  · exact fast39Shell9Block1
  · exact fast39Shell9Block2
  · exact fast39Shell9Block3
  · exact fast39Shell9Block4
  · exact fast39Shell9Block5
  · exact fast39Shell9Block6
  · exact fast39Shell9Block7
  · exact fast39Shell9Block8
  · exact fast39Shell9Block9
  · exact fast39Shell9Block10
  · exact fast39Shell9Block11


end A263979EndpointRuntime
namespace A263979EndpointRuntime



private def fast39Blocks10 : Fin 12 → Ball := ![⟨818662047362650753909826942179382548721469016017663,681729130031926878713673665397248012620498247076254,89⟩,⟨-594287898675970641396547363640189555216028924,-417458521281308903909166802492595591699224358,107⟩,⟨-169897507682963307828955007703021338328,-258155631239332506755928928507599017752,1764⟩,⟨16196942878414585811507591,24732140204375698214648170,4119⟩,⟨276743592908,1824560717728,1250373⟩,⟨0,0,563765⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast39Shell10Block0 : fourCells 1 23550 10 0 = fast39Blocks10 0 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast39Shell10Block1 : fourCells 1 23550 10 1 = fast39Blocks10 1 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast39Shell10Block2 : fourCells 1 23550 10 2 = fast39Blocks10 2 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast39Shell10Block3 : fourCells 1 23550 10 3 = fast39Blocks10 3 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast39Shell10Block4 : fourCells 1 23550 10 4 = fast39Blocks10 4 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast39Shell10Block5 : fourCells 1 23550 10 5 = fast39Blocks10 5 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast39Shell10Block6 : fourCells 1 23550 10 6 = fast39Blocks10 6 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast39Shell10Block7 : fourCells 1 23550 10 7 = fast39Blocks10 7 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast39Shell10Block8 : fourCells 1 23550 10 8 = fast39Blocks10 8 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast39Shell10Block9 : fourCells 1 23550 10 9 = fast39Blocks10 9 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast39Shell10Block10 : fourCells 1 23550 10 10 = fast39Blocks10 10 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast39Shell10Block11 : fourCells 1 23550 10 11 = fast39Blocks10 11 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast39Shell10 : weightedShellBall 1 23550 10 = fast39Shells 10 := by
  apply shell_from_blocks 1 23550 10 fast39Blocks10 _ _ (by decide +kernel) (by decide +kernel)
  intro b
  fin_cases b
  · exact fast39Shell10Block0
  · exact fast39Shell10Block1
  · exact fast39Shell10Block2
  · exact fast39Shell10Block3
  · exact fast39Shell10Block4
  · exact fast39Shell10Block5
  · exact fast39Shell10Block6
  · exact fast39Shell10Block7
  · exact fast39Shell10Block8
  · exact fast39Shell10Block9
  · exact fast39Shell10Block10
  · exact fast39Shell10Block11
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast39Shell11 : weightedShellBall 1 23550 11 = fast39Shells 11 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast39Shell12 : weightedShellBall 1 23550 12 = fast39Shells 12 := by decide +kernel

private def fast39Blocks13 : Fin 12 → Ball := ![⟨60012316960021296088055598759129011543288837641,37253782065851581601801310820593298862647650415,101⟩,⟨-364705701140763179239573680342200871891,-202152514589127125492872360767622611449,130⟩,⟨-970189846132247725444520485676,-1235322736466078266988499813088,4662⟩,⟨7141249787717,9643127000224,10873⟩,⟨0,0,4937215⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast39Shell13Block0 : fourCells 1 23550 13 0 = fast39Blocks13 0 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast39Shell13Block1 : fourCells 1 23550 13 1 = fast39Blocks13 1 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast39Shell13Block2 : fourCells 1 23550 13 2 = fast39Blocks13 2 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast39Shell13Block3 : fourCells 1 23550 13 3 = fast39Blocks13 3 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast39Shell13Block4 : fourCells 1 23550 13 4 = fast39Blocks13 4 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast39Shell13Block5 : fourCells 1 23550 13 5 = fast39Blocks13 5 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast39Shell13Block6 : fourCells 1 23550 13 6 = fast39Blocks13 6 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast39Shell13Block7 : fourCells 1 23550 13 7 = fast39Blocks13 7 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast39Shell13Block8 : fourCells 1 23550 13 8 = fast39Blocks13 8 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast39Shell13Block9 : fourCells 1 23550 13 9 = fast39Blocks13 9 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast39Shell13Block10 : fourCells 1 23550 13 10 = fast39Blocks13 10 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast39Shell13Block11 : fourCells 1 23550 13 11 = fast39Blocks13 11 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast39Shell13 : weightedShellBall 1 23550 13 = fast39Shells 13 := by
  apply shell_from_blocks 1 23550 13 fast39Blocks13 _ _ (by decide +kernel) (by decide +kernel)
  intro b
  fin_cases b
  · exact fast39Shell13Block0
  · exact fast39Shell13Block1
  · exact fast39Shell13Block2
  · exact fast39Shell13Block3
  · exact fast39Shell13Block4
  · exact fast39Shell13Block5
  · exact fast39Shell13Block6
  · exact fast39Shell13Block7
  · exact fast39Shell13Block8
  · exact fast39Shell13Block9
  · exact fast39Shell13Block10
  · exact fast39Shell13Block11
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast39Shell14 : weightedShellBall 1 23550 14 = fast39Shells 14 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast39Shell15 : weightedShellBall 1 23550 15 = fast39Shells 15 := by decide +kernel


end A263979EndpointRuntime
namespace A263979EndpointRuntime



private def fast39Blocks16 : Fin 12 → Ball := ![⟨4289186033502363195154290829957330841731358,2126671783660917122184873033608631280297220,120⟩,⟨-225478587537789579958148335358962,-105276968848079350510890046209679,165⟩,⟨-5507419872177322360974,-6288605676904042867047,13178⟩,⟨0,0,30325⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast39Shell16Block0 : fourCells 1 23550 16 0 = fast39Blocks16 0 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast39Shell16Block1 : fourCells 1 23550 16 1 = fast39Blocks16 1 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast39Shell16Block2 : fourCells 1 23550 16 2 = fast39Blocks16 2 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast39Shell16Block3 : fourCells 1 23550 16 3 = fast39Blocks16 3 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast39Shell16Block4 : fourCells 1 23550 16 4 = fast39Blocks16 4 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast39Shell16Block5 : fourCells 1 23550 16 5 = fast39Blocks16 5 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast39Shell16Block6 : fourCells 1 23550 16 6 = fast39Blocks16 6 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast39Shell16Block7 : fourCells 1 23550 16 7 = fast39Blocks16 7 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast39Shell16Block8 : fourCells 1 23550 16 8 = fast39Blocks16 8 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast39Shell16Block9 : fourCells 1 23550 16 9 = fast39Blocks16 9 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast39Shell16Block10 : fourCells 1 23550 16 10 = fast39Blocks16 10 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast39Shell16Block11 : fourCells 1 23550 16 11 = fast39Blocks16 11 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast39Shell16 : weightedShellBall 1 23550 16 = fast39Shells 16 := by
  apply shell_from_blocks 1 23550 16 fast39Blocks16 _ _ (by decide +kernel) (by decide +kernel)
  intro b
  fin_cases b
  · exact fast39Shell16Block0
  · exact fast39Shell16Block1
  · exact fast39Shell16Block2
  · exact fast39Shell16Block3
  · exact fast39Shell16Block4
  · exact fast39Shell16Block5
  · exact fast39Shell16Block6
  · exact fast39Shell16Block7
  · exact fast39Shell16Block8
  · exact fast39Shell16Block9
  · exact fast39Shell16Block10
  · exact fast39Shell16Block11

private def fast39Blocks17 : Fin 12 → Ball := ![⟨177857957931830638426634850095953055181229,82662466083214063118302179665383693281033,131⟩,⟨-1927145829139942069553054951181,-857974362015698272110946845627,182⟩,⟨-9841095892409970627,-10929949196105450201,18803⟩,⟨0,0,43034⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast39Shell17Block0 : fourCells 1 23550 17 0 = fast39Blocks17 0 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast39Shell17Block1 : fourCells 1 23550 17 1 = fast39Blocks17 1 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast39Shell17Block2 : fourCells 1 23550 17 2 = fast39Blocks17 2 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast39Shell17Block3 : fourCells 1 23550 17 3 = fast39Blocks17 3 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast39Shell17Block4 : fourCells 1 23550 17 4 = fast39Blocks17 4 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast39Shell17Block5 : fourCells 1 23550 17 5 = fast39Blocks17 5 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast39Shell17Block6 : fourCells 1 23550 17 6 = fast39Blocks17 6 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast39Shell17Block7 : fourCells 1 23550 17 7 = fast39Blocks17 7 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast39Shell17Block8 : fourCells 1 23550 17 8 = fast39Blocks17 8 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast39Shell17Block9 : fourCells 1 23550 17 9 = fast39Blocks17 9 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast39Shell17Block10 : fourCells 1 23550 17 10 = fast39Blocks17 10 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast39Shell17Block11 : fourCells 1 23550 17 11 = fast39Blocks17 11 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast39Shell17 : weightedShellBall 1 23550 17 = fast39Shells 17 := by
  apply shell_from_blocks 1 23550 17 fast39Blocks17 _ _ (by decide +kernel) (by decide +kernel)
  intro b
  fin_cases b
  · exact fast39Shell17Block0
  · exact fast39Shell17Block1
  · exact fast39Shell17Block2
  · exact fast39Shell17Block3
  · exact fast39Shell17Block4
  · exact fast39Shell17Block5
  · exact fast39Shell17Block6
  · exact fast39Shell17Block7
  · exact fast39Shell17Block8
  · exact fast39Shell17Block9
  · exact fast39Shell17Block10
  · exact fast39Shell17Block11

private def fast39Blocks18 : Fin 12 → Ball := ![⟨7377691559920668294504740536214874089188,3227077956565476328715436425995727667238,141⟩,⟨-16499633630684937642787258789,-7030516387538863122752492329,200⟩,⟨-17605266185151385,-19077610651520231,26932⟩,⟨0,0,40747⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast39Shell18Block0 : fourCells 1 23550 18 0 = fast39Blocks18 0 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast39Shell18Block1 : fourCells 1 23550 18 1 = fast39Blocks18 1 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast39Shell18Block2 : fourCells 1 23550 18 2 = fast39Blocks18 2 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast39Shell18Block3 : fourCells 1 23550 18 3 = fast39Blocks18 3 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast39Shell18Block4 : fourCells 1 23550 18 4 = fast39Blocks18 4 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast39Shell18Block5 : fourCells 1 23550 18 5 = fast39Blocks18 5 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast39Shell18Block6 : fourCells 1 23550 18 6 = fast39Blocks18 6 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast39Shell18Block7 : fourCells 1 23550 18 7 = fast39Blocks18 7 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast39Shell18Block8 : fourCells 1 23550 18 8 = fast39Blocks18 8 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast39Shell18Block9 : fourCells 1 23550 18 9 = fast39Blocks18 9 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast39Shell18Block10 : fourCells 1 23550 18 10 = fast39Blocks18 10 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast39Shell18Block11 : fourCells 1 23550 18 11 = fast39Blocks18 11 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast39Shell18 : weightedShellBall 1 23550 18 = fast39Shells 18 := by
  apply shell_from_blocks 1 23550 18 fast39Blocks18 _ _ (by decide +kernel) (by decide +kernel)
  intro b
  fin_cases b
  · exact fast39Shell18Block0
  · exact fast39Shell18Block1
  · exact fast39Shell18Block2
  · exact fast39Shell18Block3
  · exact fast39Shell18Block4
  · exact fast39Shell18Block5
  · exact fast39Shell18Block6
  · exact fast39Shell18Block7
  · exact fast39Shell18Block8
  · exact fast39Shell18Block9
  · exact fast39Shell18Block10
  · exact fast39Shell18Block11
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast39Shell19 : weightedShellBall 1 23550 19 = fast39Shells 19 := by decide +kernel


end A263979EndpointRuntime
namespace A263979EndpointRuntime



private def fast39Blocks20 : Fin 12 → Ball := ![⟨12718484970752337893271321273355819505,4978164187388764620181307672412953860,171⟩,⟨-1215593144061707821931412,-478960404662262258186291,251⟩,⟨-56550911332,-58767118117,55749⟩,⟨0,0,20144⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast39Shell20Block0 : fourCells 1 23550 20 0 = fast39Blocks20 0 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast39Shell20Block1 : fourCells 1 23550 20 1 = fast39Blocks20 1 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast39Shell20Block2 : fourCells 1 23550 20 2 = fast39Blocks20 2 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast39Shell20Block3 : fourCells 1 23550 20 3 = fast39Blocks20 3 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast39Shell20Block4 : fourCells 1 23550 20 4 = fast39Blocks20 4 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast39Shell20Block5 : fourCells 1 23550 20 5 = fast39Blocks20 5 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast39Shell20Block6 : fourCells 1 23550 20 6 = fast39Blocks20 6 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast39Shell20Block7 : fourCells 1 23550 20 7 = fast39Blocks20 7 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast39Shell20Block8 : fourCells 1 23550 20 8 = fast39Blocks20 8 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast39Shell20Block9 : fourCells 1 23550 20 9 = fast39Blocks20 9 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast39Shell20Block10 : fourCells 1 23550 20 10 = fast39Blocks20 10 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast39Shell20Block11 : fourCells 1 23550 20 11 = fast39Blocks20 11 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast39Shell20 : weightedShellBall 1 23550 20 = fast39Shells 20 := by
  apply shell_from_blocks 1 23550 20 fast39Blocks20 _ _ (by decide +kernel) (by decide +kernel)
  intro b
  fin_cases b
  · exact fast39Shell20Block0
  · exact fast39Shell20Block1
  · exact fast39Shell20Block2
  · exact fast39Shell20Block3
  · exact fast39Shell20Block4
  · exact fast39Shell20Block5
  · exact fast39Shell20Block6
  · exact fast39Shell20Block7
  · exact fast39Shell20Block8
  · exact fast39Shell20Block9
  · exact fast39Shell20Block10
  · exact fast39Shell20Block11
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast39Shell21 : weightedShellBall 1 23550 21 = fast39Shells 21 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast39Shell22 : weightedShellBall 1 23550 22 = fast39Shells 22 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast39Shell23 : weightedShellBall 1 23550 23 = fast39Shells 23 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast39Shell24 : weightedShellBall 1 23550 24 = fast39Shells 24 := by decide +kernel

private def fast39Blocks25 : Fin 12 → Ball := ![⟨1593194073707192431491257192339,494044035422840939196546981701,309⟩,⟨-58151034914069,-19622028782827,487⟩,⟨0,0,242889⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast39Shell25Block0 : fourCells 1 23550 25 0 = fast39Blocks25 0 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast39Shell25Block1 : fourCells 1 23550 25 1 = fast39Blocks25 1 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast39Shell25Block2 : fourCells 1 23550 25 2 = fast39Blocks25 2 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast39Shell25Block3 : fourCells 1 23550 25 3 = fast39Blocks25 3 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast39Shell25Block4 : fourCells 1 23550 25 4 = fast39Blocks25 4 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast39Shell25Block5 : fourCells 1 23550 25 5 = fast39Blocks25 5 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast39Shell25Block6 : fourCells 1 23550 25 6 = fast39Blocks25 6 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast39Shell25Block7 : fourCells 1 23550 25 7 = fast39Blocks25 7 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast39Shell25Block8 : fourCells 1 23550 25 8 = fast39Blocks25 8 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast39Shell25Block9 : fourCells 1 23550 25 9 = fast39Blocks25 9 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast39Shell25Block10 : fourCells 1 23550 25 10 = fast39Blocks25 10 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast39Shell25Block11 : fourCells 1 23550 25 11 = fast39Blocks25 11 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast39Shell25 : weightedShellBall 1 23550 25 = fast39Shells 25 := by
  apply shell_from_blocks 1 23550 25 fast39Blocks25 _ _ (by decide +kernel) (by decide +kernel)
  intro b
  fin_cases b
  · exact fast39Shell25Block0
  · exact fast39Shell25Block1
  · exact fast39Shell25Block2
  · exact fast39Shell25Block3
  · exact fast39Shell25Block4
  · exact fast39Shell25Block5
  · exact fast39Shell25Block6
  · exact fast39Shell25Block7
  · exact fast39Shell25Block8
  · exact fast39Shell25Block9
  · exact fast39Shell25Block10
  · exact fast39Shell25Block11

private def fast39Blocks26 : Fin 12 → Ball := ![⟨66532040780351513533025882732,19809454919985675259736933056,352⟩,⟨-503765726151,-165666472245,562⟩,⟨0,0,197159⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast39Shell26Block0 : fourCells 1 23550 26 0 = fast39Blocks26 0 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast39Shell26Block1 : fourCells 1 23550 26 1 = fast39Blocks26 1 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast39Shell26Block2 : fourCells 1 23550 26 2 = fast39Blocks26 2 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast39Shell26Block3 : fourCells 1 23550 26 3 = fast39Blocks26 3 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast39Shell26Block4 : fourCells 1 23550 26 4 = fast39Blocks26 4 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast39Shell26Block5 : fourCells 1 23550 26 5 = fast39Blocks26 5 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast39Shell26Block6 : fourCells 1 23550 26 6 = fast39Blocks26 6 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast39Shell26Block7 : fourCells 1 23550 26 7 = fast39Blocks26 7 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast39Shell26Block8 : fourCells 1 23550 26 8 = fast39Blocks26 8 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast39Shell26Block9 : fourCells 1 23550 26 9 = fast39Blocks26 9 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast39Shell26Block10 : fourCells 1 23550 26 10 = fast39Blocks26 10 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast39Shell26Block11 : fourCells 1 23550 26 11 = fast39Blocks26 11 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast39Shell26 : weightedShellBall 1 23550 26 = fast39Shells 26 := by
  apply shell_from_blocks 1 23550 26 fast39Blocks26 _ _ (by decide +kernel) (by decide +kernel)
  intro b
  fin_cases b
  · exact fast39Shell26Block0
  · exact fast39Shell26Block1
  · exact fast39Shell26Block2
  · exact fast39Shell26Block3
  · exact fast39Shell26Block4
  · exact fast39Shell26Block5
  · exact fast39Shell26Block6
  · exact fast39Shell26Block7
  · exact fast39Shell26Block8
  · exact fast39Shell26Block9
  · exact fast39Shell26Block10
  · exact fast39Shell26Block11
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast39Shell27 : weightedShellBall 1 23550 27 = fast39Shells 27 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast39Shell28 : weightedShellBall 1 23550 28 = fast39Shells 28 := by decide +kernel

private def fast39Blocks29 : Fin 12 → Ball := ![⟨4870774879228298127618490,1295503087688696275120164,548⟩,⟨-329728,-101165,892⟩,⟨0,0,319293⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast39Shell29Block0 : fourCells 1 23550 29 0 = fast39Blocks29 0 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast39Shell29Block1 : fourCells 1 23550 29 1 = fast39Blocks29 1 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast39Shell29Block2 : fourCells 1 23550 29 2 = fast39Blocks29 2 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast39Shell29Block3 : fourCells 1 23550 29 3 = fast39Blocks29 3 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast39Shell29Block4 : fourCells 1 23550 29 4 = fast39Blocks29 4 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast39Shell29Block5 : fourCells 1 23550 29 5 = fast39Blocks29 5 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast39Shell29Block6 : fourCells 1 23550 29 6 = fast39Blocks29 6 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast39Shell29Block7 : fourCells 1 23550 29 7 = fast39Blocks29 7 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast39Shell29Block8 : fourCells 1 23550 29 8 = fast39Blocks29 8 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast39Shell29Block9 : fourCells 1 23550 29 9 = fast39Blocks29 9 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast39Shell29Block10 : fourCells 1 23550 29 10 = fast39Blocks29 10 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast39Shell29Block11 : fourCells 1 23550 29 11 = fast39Blocks29 11 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast39Shell29 : weightedShellBall 1 23550 29 = fast39Shells 29 := by
  apply shell_from_blocks 1 23550 29 fast39Blocks29 _ _ (by decide +kernel) (by decide +kernel)
  intro b
  fin_cases b
  · exact fast39Shell29Block0
  · exact fast39Shell29Block1
  · exact fast39Shell29Block2
  · exact fast39Shell29Block3
  · exact fast39Shell29Block4
  · exact fast39Shell29Block5
  · exact fast39Shell29Block6
  · exact fast39Shell29Block7
  · exact fast39Shell29Block8
  · exact fast39Shell29Block9
  · exact fast39Shell29Block10
  · exact fast39Shell29Block11
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast39Shell30 : weightedShellBall 1 23550 30 = fast39Shells 30 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast39Shell31 : weightedShellBall 1 23550 31 = fast39Shells 31 := by decide +kernel


end A263979EndpointRuntime
namespace A263979EndpointRuntime



private def fast39Blocks32 : Fin 12 → Ball := ![⟨359203880866981185419,86333653462507944789,879⟩,⟨0,0,1453⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast39Shell32Block0 : fourCells 1 23550 32 0 = fast39Blocks32 0 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast39Shell32Block1 : fourCells 1 23550 32 1 = fast39Blocks32 1 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast39Shell32Block2 : fourCells 1 23550 32 2 = fast39Blocks32 2 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast39Shell32Block3 : fourCells 1 23550 32 3 = fast39Blocks32 3 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast39Shell32Block4 : fourCells 1 23550 32 4 = fast39Blocks32 4 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast39Shell32Block5 : fourCells 1 23550 32 5 = fast39Blocks32 5 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast39Shell32Block6 : fourCells 1 23550 32 6 = fast39Blocks32 6 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast39Shell32Block7 : fourCells 1 23550 32 7 = fast39Blocks32 7 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast39Shell32Block8 : fourCells 1 23550 32 8 = fast39Blocks32 8 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast39Shell32Block9 : fourCells 1 23550 32 9 = fast39Blocks32 9 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast39Shell32Block10 : fourCells 1 23550 32 10 = fast39Blocks32 10 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast39Shell32Block11 : fourCells 1 23550 32 11 = fast39Blocks32 11 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast39Shell32 : weightedShellBall 1 23550 32 = fast39Shells 32 := by
  apply shell_from_blocks 1 23550 32 fast39Blocks32 _ _ (by decide +kernel) (by decide +kernel)
  intro b
  fin_cases b
  · exact fast39Shell32Block0
  · exact fast39Shell32Block1
  · exact fast39Shell32Block2
  · exact fast39Shell32Block3
  · exact fast39Shell32Block4
  · exact fast39Shell32Block5
  · exact fast39Shell32Block6
  · exact fast39Shell32Block7
  · exact fast39Shell32Block8
  · exact fast39Shell32Block9
  · exact fast39Shell32Block10
  · exact fast39Shell32Block11
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast39Shell33 : weightedShellBall 1 23550 33 = fast39Shells 33 := by decide +kernel

private def fast39Blocks34 : Fin 12 → Ball := ![⟨634018076674841650,143190145921757828,1221⟩,⟨0,0,2036⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast39Shell34Block0 : fourCells 1 23550 34 0 = fast39Blocks34 0 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast39Shell34Block1 : fourCells 1 23550 34 1 = fast39Blocks34 1 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast39Shell34Block2 : fourCells 1 23550 34 2 = fast39Blocks34 2 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast39Shell34Block3 : fourCells 1 23550 34 3 = fast39Blocks34 3 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast39Shell34Block4 : fourCells 1 23550 34 4 = fast39Blocks34 4 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast39Shell34Block5 : fourCells 1 23550 34 5 = fast39Blocks34 5 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast39Shell34Block6 : fourCells 1 23550 34 6 = fast39Blocks34 6 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast39Shell34Block7 : fourCells 1 23550 34 7 = fast39Blocks34 7 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast39Shell34Block8 : fourCells 1 23550 34 8 = fast39Blocks34 8 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast39Shell34Block9 : fourCells 1 23550 34 9 = fast39Blocks34 9 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast39Shell34Block10 : fourCells 1 23550 34 10 = fast39Blocks34 10 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast39Shell34Block11 : fourCells 1 23550 34 11 = fast39Blocks34 11 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast39Shell34 : weightedShellBall 1 23550 34 = fast39Shells 34 := by
  apply shell_from_blocks 1 23550 34 fast39Blocks34 _ _ (by decide +kernel) (by decide +kernel)
  intro b
  fin_cases b
  · exact fast39Shell34Block0
  · exact fast39Shell34Block1
  · exact fast39Shell34Block2
  · exact fast39Shell34Block3
  · exact fast39Shell34Block4
  · exact fast39Shell34Block5
  · exact fast39Shell34Block6
  · exact fast39Shell34Block7
  · exact fast39Shell34Block8
  · exact fast39Shell34Block9
  · exact fast39Shell34Block10
  · exact fast39Shell34Block11
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast39Shell35 : weightedShellBall 1 23550 35 = fast39Shells 35 := by decide +kernel

private def fast39Blocks36 : Fin 12 → Ball := ![⟨1122091838322965,239002229665377,1723⟩,⟨0,0,2019⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast39Shell36Block0 : fourCells 1 23550 36 0 = fast39Blocks36 0 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast39Shell36Block1 : fourCells 1 23550 36 1 = fast39Blocks36 1 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast39Shell36Block2 : fourCells 1 23550 36 2 = fast39Blocks36 2 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast39Shell36Block3 : fourCells 1 23550 36 3 = fast39Blocks36 3 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast39Shell36Block4 : fourCells 1 23550 36 4 = fast39Blocks36 4 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast39Shell36Block5 : fourCells 1 23550 36 5 = fast39Blocks36 5 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast39Shell36Block6 : fourCells 1 23550 36 6 = fast39Blocks36 6 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast39Shell36Block7 : fourCells 1 23550 36 7 = fast39Blocks36 7 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast39Shell36Block8 : fourCells 1 23550 36 8 = fast39Blocks36 8 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast39Shell36Block9 : fourCells 1 23550 36 9 = fast39Blocks36 9 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast39Shell36Block10 : fourCells 1 23550 36 10 = fast39Blocks36 10 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast39Shell36Block11 : fourCells 1 23550 36 11 = fast39Blocks36 11 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast39Shell36 : weightedShellBall 1 23550 36 = fast39Shells 36 := by
  apply shell_from_blocks 1 23550 36 fast39Blocks36 _ _ (by decide +kernel) (by decide +kernel)
  intro b
  fin_cases b
  · exact fast39Shell36Block0
  · exact fast39Shell36Block1
  · exact fast39Shell36Block2
  · exact fast39Shell36Block3
  · exact fast39Shell36Block4
  · exact fast39Shell36Block5
  · exact fast39Shell36Block6
  · exact fast39Shell36Block7
  · exact fast39Shell36Block8
  · exact fast39Shell36Block9
  · exact fast39Shell36Block10
  · exact fast39Shell36Block11

private def fast39Blocks37 : Fin 12 → Ball := ![⟨47249877286157,9785764319660,2054⟩,⟨0,0,1527⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast39Shell37Block0 : fourCells 1 23550 37 0 = fast39Blocks37 0 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast39Shell37Block1 : fourCells 1 23550 37 1 = fast39Blocks37 1 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast39Shell37Block2 : fourCells 1 23550 37 2 = fast39Blocks37 2 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast39Shell37Block3 : fourCells 1 23550 37 3 = fast39Blocks37 3 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast39Shell37Block4 : fourCells 1 23550 37 4 = fast39Blocks37 4 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast39Shell37Block5 : fourCells 1 23550 37 5 = fast39Blocks37 5 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast39Shell37Block6 : fourCells 1 23550 37 6 = fast39Blocks37 6 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast39Shell37Block7 : fourCells 1 23550 37 7 = fast39Blocks37 7 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast39Shell37Block8 : fourCells 1 23550 37 8 = fast39Blocks37 8 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast39Shell37Block9 : fourCells 1 23550 37 9 = fast39Blocks37 9 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast39Shell37Block10 : fourCells 1 23550 37 10 = fast39Blocks37 10 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast39Shell37Block11 : fourCells 1 23550 37 11 = fast39Blocks37 11 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast39Shell37 : weightedShellBall 1 23550 37 = fast39Shells 37 := by
  apply shell_from_blocks 1 23550 37 fast39Blocks37 _ _ (by decide +kernel) (by decide +kernel)
  intro b
  fin_cases b
  · exact fast39Shell37Block0
  · exact fast39Shell37Block1
  · exact fast39Shell37Block2
  · exact fast39Shell37Block3
  · exact fast39Shell37Block4
  · exact fast39Shell37Block5
  · exact fast39Shell37Block6
  · exact fast39Shell37Block7
  · exact fast39Shell37Block8
  · exact fast39Shell37Block9
  · exact fast39Shell37Block10
  · exact fast39Shell37Block11
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast39Shell38 : weightedShellBall 1 23550 38 = fast39Shells 38 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast39Shell39 : weightedShellBall 1 23550 39 = fast39Shells 39 := by decide +kernel

private def fast39Blocks40 : Fin 12 → Ball := ![⟨3540195951,677037035,3490⟩,⟨0,0,1264⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast39Shell40Block0 : fourCells 1 23550 40 0 = fast39Blocks40 0 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast39Shell40Block1 : fourCells 1 23550 40 1 = fast39Blocks40 1 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast39Shell40Block2 : fourCells 1 23550 40 2 = fast39Blocks40 2 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast39Shell40Block3 : fourCells 1 23550 40 3 = fast39Blocks40 3 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast39Shell40Block4 : fourCells 1 23550 40 4 = fast39Blocks40 4 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast39Shell40Block5 : fourCells 1 23550 40 5 = fast39Blocks40 5 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast39Shell40Block6 : fourCells 1 23550 40 6 = fast39Blocks40 6 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast39Shell40Block7 : fourCells 1 23550 40 7 = fast39Blocks40 7 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast39Shell40Block8 : fourCells 1 23550 40 8 = fast39Blocks40 8 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast39Shell40Block9 : fourCells 1 23550 40 9 = fast39Blocks40 9 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast39Shell40Block10 : fourCells 1 23550 40 10 = fast39Blocks40 10 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast39Shell40Block11 : fourCells 1 23550 40 11 = fast39Blocks40 11 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast39Shell40 : weightedShellBall 1 23550 40 = fast39Shells 40 := by
  apply shell_from_blocks 1 23550 40 fast39Blocks40 _ _ (by decide +kernel) (by decide +kernel)
  intro b
  fin_cases b
  · exact fast39Shell40Block0
  · exact fast39Shell40Block1
  · exact fast39Shell40Block2
  · exact fast39Shell40Block3
  · exact fast39Shell40Block4
  · exact fast39Shell40Block5
  · exact fast39Shell40Block6
  · exact fast39Shell40Block7
  · exact fast39Shell40Block8
  · exact fast39Shell40Block9
  · exact fast39Shell40Block10
  · exact fast39Shell40Block11

private def fast39Blocks41 : Fin 12 → Ball := ![⟨149407982,27861909,4177⟩,⟨0,0,2355⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast39Shell41Block0 : fourCells 1 23550 41 0 = fast39Blocks41 0 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast39Shell41Block1 : fourCells 1 23550 41 1 = fast39Blocks41 1 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast39Shell41Block2 : fourCells 1 23550 41 2 = fast39Blocks41 2 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast39Shell41Block3 : fourCells 1 23550 41 3 = fast39Blocks41 3 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast39Shell41Block4 : fourCells 1 23550 41 4 = fast39Blocks41 4 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast39Shell41Block5 : fourCells 1 23550 41 5 = fast39Blocks41 5 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast39Shell41Block6 : fourCells 1 23550 41 6 = fast39Blocks41 6 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast39Shell41Block7 : fourCells 1 23550 41 7 = fast39Blocks41 7 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast39Shell41Block8 : fourCells 1 23550 41 8 = fast39Blocks41 8 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast39Shell41Block9 : fourCells 1 23550 41 9 = fast39Blocks41 9 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast39Shell41Block10 : fourCells 1 23550 41 10 = fast39Blocks41 10 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast39Shell41Block11 : fourCells 1 23550 41 11 = fast39Blocks41 11 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast39Shell41 : weightedShellBall 1 23550 41 = fast39Shells 41 := by
  apply shell_from_blocks 1 23550 41 fast39Blocks41 _ _ (by decide +kernel) (by decide +kernel)
  intro b
  fin_cases b
  · exact fast39Shell41Block0
  · exact fast39Shell41Block1
  · exact fast39Shell41Block2
  · exact fast39Shell41Block3
  · exact fast39Shell41Block4
  · exact fast39Shell41Block5
  · exact fast39Shell41Block6
  · exact fast39Shell41Block7
  · exact fast39Shell41Block8
  · exact fast39Shell41Block9
  · exact fast39Shell41Block10
  · exact fast39Shell41Block11
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast39Shell42 : weightedShellBall 1 23550 42 = fast39Shells 42 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast39Shell43 : weightedShellBall 1 23550 43 = fast39Shells 43 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast39Shell44 : weightedShellBall 1 23550 44 = fast39Shells 44 := by decide +kernel

private def fast39Blocks45 : Fin 12 → Ball := ![⟨428,95,8606⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast39Shell45Block0 : fourCells 1 23550 45 0 = fast39Blocks45 0 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast39Shell45Block1 : fourCells 1 23550 45 1 = fast39Blocks45 1 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast39Shell45Block2 : fourCells 1 23550 45 2 = fast39Blocks45 2 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast39Shell45Block3 : fourCells 1 23550 45 3 = fast39Blocks45 3 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast39Shell45Block4 : fourCells 1 23550 45 4 = fast39Blocks45 4 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast39Shell45Block5 : fourCells 1 23550 45 5 = fast39Blocks45 5 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast39Shell45Block6 : fourCells 1 23550 45 6 = fast39Blocks45 6 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast39Shell45Block7 : fourCells 1 23550 45 7 = fast39Blocks45 7 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast39Shell45Block8 : fourCells 1 23550 45 8 = fast39Blocks45 8 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast39Shell45Block9 : fourCells 1 23550 45 9 = fast39Blocks45 9 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast39Shell45Block10 : fourCells 1 23550 45 10 = fast39Blocks45 10 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast39Shell45Block11 : fourCells 1 23550 45 11 = fast39Blocks45 11 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast39Shell45 : weightedShellBall 1 23550 45 = fast39Shells 45 := by
  apply shell_from_blocks 1 23550 45 fast39Blocks45 _ _ (by decide +kernel) (by decide +kernel)
  intro b
  fin_cases b
  · exact fast39Shell45Block0
  · exact fast39Shell45Block1
  · exact fast39Shell45Block2
  · exact fast39Shell45Block3
  · exact fast39Shell45Block4
  · exact fast39Shell45Block5
  · exact fast39Shell45Block6
  · exact fast39Shell45Block7
  · exact fast39Shell45Block8
  · exact fast39Shell45Block9
  · exact fast39Shell45Block10
  · exact fast39Shell45Block11
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast39Shell46 : weightedShellBall 1 23550 46 = fast39Shells 46 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast39Shell47 : weightedShellBall 1 23550 47 = fast39Shells 47 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast39Shell48 : weightedShellBall 1 23550 48 = fast39Shells 48 := by decide +kernel

private def fast39Blocks49 : Fin 12 → Ball := ![⟨0,0,13212⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast39Shell49Block0 : fourCells 1 23550 49 0 = fast39Blocks49 0 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast39Shell49Block1 : fourCells 1 23550 49 1 = fast39Blocks49 1 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast39Shell49Block2 : fourCells 1 23550 49 2 = fast39Blocks49 2 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast39Shell49Block3 : fourCells 1 23550 49 3 = fast39Blocks49 3 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast39Shell49Block4 : fourCells 1 23550 49 4 = fast39Blocks49 4 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast39Shell49Block5 : fourCells 1 23550 49 5 = fast39Blocks49 5 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast39Shell49Block6 : fourCells 1 23550 49 6 = fast39Blocks49 6 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast39Shell49Block7 : fourCells 1 23550 49 7 = fast39Blocks49 7 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast39Shell49Block8 : fourCells 1 23550 49 8 = fast39Blocks49 8 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast39Shell49Block9 : fourCells 1 23550 49 9 = fast39Blocks49 9 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast39Shell49Block10 : fourCells 1 23550 49 10 = fast39Blocks49 10 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast39Shell49Block11 : fourCells 1 23550 49 11 = fast39Blocks49 11 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast39Shell49 : weightedShellBall 1 23550 49 = fast39Shells 49 := by
  apply shell_from_blocks 1 23550 49 fast39Blocks49 _ _ (by decide +kernel) (by decide +kernel)
  intro b
  fin_cases b
  · exact fast39Shell49Block0
  · exact fast39Shell49Block1
  · exact fast39Shell49Block2
  · exact fast39Shell49Block3
  · exact fast39Shell49Block4
  · exact fast39Shell49Block5
  · exact fast39Shell49Block6
  · exact fast39Shell49Block7
  · exact fast39Shell49Block8
  · exact fast39Shell49Block9
  · exact fast39Shell49Block10
  · exact fast39Shell49Block11


end A263979EndpointRuntime
namespace A263979EndpointRuntime



private def fast39Blocks50 : Fin 12 → Ball := ![⟨0,0,14620⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast39Shell50Block0 : fourCells 1 23550 50 0 = fast39Blocks50 0 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast39Shell50Block1 : fourCells 1 23550 50 1 = fast39Blocks50 1 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast39Shell50Block2 : fourCells 1 23550 50 2 = fast39Blocks50 2 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast39Shell50Block3 : fourCells 1 23550 50 3 = fast39Blocks50 3 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast39Shell50Block4 : fourCells 1 23550 50 4 = fast39Blocks50 4 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast39Shell50Block5 : fourCells 1 23550 50 5 = fast39Blocks50 5 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast39Shell50Block6 : fourCells 1 23550 50 6 = fast39Blocks50 6 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast39Shell50Block7 : fourCells 1 23550 50 7 = fast39Blocks50 7 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast39Shell50Block8 : fourCells 1 23550 50 8 = fast39Blocks50 8 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast39Shell50Block9 : fourCells 1 23550 50 9 = fast39Blocks50 9 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast39Shell50Block10 : fourCells 1 23550 50 10 = fast39Blocks50 10 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast39Shell50Block11 : fourCells 1 23550 50 11 = fast39Blocks50 11 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast39Shell50 : weightedShellBall 1 23550 50 = fast39Shells 50 := by
  apply shell_from_blocks 1 23550 50 fast39Blocks50 _ _ (by decide +kernel) (by decide +kernel)
  intro b
  fin_cases b
  · exact fast39Shell50Block0
  · exact fast39Shell50Block1
  · exact fast39Shell50Block2
  · exact fast39Shell50Block3
  · exact fast39Shell50Block4
  · exact fast39Shell50Block5
  · exact fast39Shell50Block6
  · exact fast39Shell50Block7
  · exact fast39Shell50Block8
  · exact fast39Shell50Block9
  · exact fast39Shell50Block10
  · exact fast39Shell50Block11
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast39Shell51 : weightedShellBall 1 23550 51 = fast39Shells 51 := by decide +kernel

private def fast39Blocks52 : Fin 12 → Ball := ![⟨0,0,14070⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast39Shell52Block0 : fourCells 1 23550 52 0 = fast39Blocks52 0 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast39Shell52Block1 : fourCells 1 23550 52 1 = fast39Blocks52 1 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast39Shell52Block2 : fourCells 1 23550 52 2 = fast39Blocks52 2 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast39Shell52Block3 : fourCells 1 23550 52 3 = fast39Blocks52 3 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast39Shell52Block4 : fourCells 1 23550 52 4 = fast39Blocks52 4 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast39Shell52Block5 : fourCells 1 23550 52 5 = fast39Blocks52 5 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast39Shell52Block6 : fourCells 1 23550 52 6 = fast39Blocks52 6 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast39Shell52Block7 : fourCells 1 23550 52 7 = fast39Blocks52 7 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast39Shell52Block8 : fourCells 1 23550 52 8 = fast39Blocks52 8 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast39Shell52Block9 : fourCells 1 23550 52 9 = fast39Blocks52 9 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast39Shell52Block10 : fourCells 1 23550 52 10 = fast39Blocks52 10 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast39Shell52Block11 : fourCells 1 23550 52 11 = fast39Blocks52 11 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast39Shell52 : weightedShellBall 1 23550 52 = fast39Shells 52 := by
  apply shell_from_blocks 1 23550 52 fast39Blocks52 _ _ (by decide +kernel) (by decide +kernel)
  intro b
  fin_cases b
  · exact fast39Shell52Block0
  · exact fast39Shell52Block1
  · exact fast39Shell52Block2
  · exact fast39Shell52Block3
  · exact fast39Shell52Block4
  · exact fast39Shell52Block5
  · exact fast39Shell52Block6
  · exact fast39Shell52Block7
  · exact fast39Shell52Block8
  · exact fast39Shell52Block9
  · exact fast39Shell52Block10
  · exact fast39Shell52Block11

private def fast39Blocks53 : Fin 12 → Ball := ![⟨0,0,17045⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast39Shell53Block0 : fourCells 1 23550 53 0 = fast39Blocks53 0 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast39Shell53Block1 : fourCells 1 23550 53 1 = fast39Blocks53 1 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast39Shell53Block2 : fourCells 1 23550 53 2 = fast39Blocks53 2 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast39Shell53Block3 : fourCells 1 23550 53 3 = fast39Blocks53 3 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast39Shell53Block4 : fourCells 1 23550 53 4 = fast39Blocks53 4 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast39Shell53Block5 : fourCells 1 23550 53 5 = fast39Blocks53 5 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast39Shell53Block6 : fourCells 1 23550 53 6 = fast39Blocks53 6 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast39Shell53Block7 : fourCells 1 23550 53 7 = fast39Blocks53 7 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast39Shell53Block8 : fourCells 1 23550 53 8 = fast39Blocks53 8 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast39Shell53Block9 : fourCells 1 23550 53 9 = fast39Blocks53 9 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast39Shell53Block10 : fourCells 1 23550 53 10 = fast39Blocks53 10 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast39Shell53Block11 : fourCells 1 23550 53 11 = fast39Blocks53 11 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast39Shell53 : weightedShellBall 1 23550 53 = fast39Shells 53 := by
  apply shell_from_blocks 1 23550 53 fast39Blocks53 _ _ (by decide +kernel) (by decide +kernel)
  intro b
  fin_cases b
  · exact fast39Shell53Block0
  · exact fast39Shell53Block1
  · exact fast39Shell53Block2
  · exact fast39Shell53Block3
  · exact fast39Shell53Block4
  · exact fast39Shell53Block5
  · exact fast39Shell53Block6
  · exact fast39Shell53Block7
  · exact fast39Shell53Block8
  · exact fast39Shell53Block9
  · exact fast39Shell53Block10
  · exact fast39Shell53Block11
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast39Shell54 : weightedShellBall 1 23550 54 = fast39Shells 54 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast39Shell55 : weightedShellBall 1 23550 55 = fast39Shells 55 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast39Shell56 : weightedShellBall 1 23550 56 = fast39Shells 56 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast39Shell57 : weightedShellBall 1 23550 57 = fast39Shells 57 := by decide +kernel

private def fast39Blocks58 : Fin 12 → Ball := ![⟨0,0,20231⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast39Shell58Block0 : fourCells 1 23550 58 0 = fast39Blocks58 0 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast39Shell58Block1 : fourCells 1 23550 58 1 = fast39Blocks58 1 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast39Shell58Block2 : fourCells 1 23550 58 2 = fast39Blocks58 2 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast39Shell58Block3 : fourCells 1 23550 58 3 = fast39Blocks58 3 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast39Shell58Block4 : fourCells 1 23550 58 4 = fast39Blocks58 4 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast39Shell58Block5 : fourCells 1 23550 58 5 = fast39Blocks58 5 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast39Shell58Block6 : fourCells 1 23550 58 6 = fast39Blocks58 6 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast39Shell58Block7 : fourCells 1 23550 58 7 = fast39Blocks58 7 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast39Shell58Block8 : fourCells 1 23550 58 8 = fast39Blocks58 8 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast39Shell58Block9 : fourCells 1 23550 58 9 = fast39Blocks58 9 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast39Shell58Block10 : fourCells 1 23550 58 10 = fast39Blocks58 10 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast39Shell58Block11 : fourCells 1 23550 58 11 = fast39Blocks58 11 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast39Shell58 : weightedShellBall 1 23550 58 = fast39Shells 58 := by
  apply shell_from_blocks 1 23550 58 fast39Blocks58 _ _ (by decide +kernel) (by decide +kernel)
  intro b
  fin_cases b
  · exact fast39Shell58Block0
  · exact fast39Shell58Block1
  · exact fast39Shell58Block2
  · exact fast39Shell58Block3
  · exact fast39Shell58Block4
  · exact fast39Shell58Block5
  · exact fast39Shell58Block6
  · exact fast39Shell58Block7
  · exact fast39Shell58Block8
  · exact fast39Shell58Block9
  · exact fast39Shell58Block10
  · exact fast39Shell58Block11
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast39Shell59 : weightedShellBall 1 23550 59 = fast39Shells 59 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast39Shell60 : weightedShellBall 1 23550 60 = fast39Shells 60 := by decide +kernel


end A263979EndpointRuntime
namespace A263979EndpointRuntime



set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast39Shells_correct : ∀ n : Fin 61, weightedShellBall 1 23550 n.val = fast39Shells n := by
  intro n
  fin_cases n
  · exact fast39Shell0
  · exact fast39Shell1
  · exact fast39Shell2
  · exact fast39Shell3
  · exact fast39Shell4
  · exact fast39Shell5
  · exact fast39Shell6
  · exact fast39Shell7
  · exact fast39Shell8
  · exact fast39Shell9
  · exact fast39Shell10
  · exact fast39Shell11
  · exact fast39Shell12
  · exact fast39Shell13
  · exact fast39Shell14
  · exact fast39Shell15
  · exact fast39Shell16
  · exact fast39Shell17
  · exact fast39Shell18
  · exact fast39Shell19
  · exact fast39Shell20
  · exact fast39Shell21
  · exact fast39Shell22
  · exact fast39Shell23
  · exact fast39Shell24
  · exact fast39Shell25
  · exact fast39Shell26
  · exact fast39Shell27
  · exact fast39Shell28
  · exact fast39Shell29
  · exact fast39Shell30
  · exact fast39Shell31
  · exact fast39Shell32
  · exact fast39Shell33
  · exact fast39Shell34
  · exact fast39Shell35
  · exact fast39Shell36
  · exact fast39Shell37
  · exact fast39Shell38
  · exact fast39Shell39
  · exact fast39Shell40
  · exact fast39Shell41
  · exact fast39Shell42
  · exact fast39Shell43
  · exact fast39Shell44
  · exact fast39Shell45
  · exact fast39Shell46
  · exact fast39Shell47
  · exact fast39Shell48
  · exact fast39Shell49
  · exact fast39Shell50
  · exact fast39Shell51
  · exact fast39Shell52
  · exact fast39Shell53
  · exact fast39Shell54
  · exact fast39Shell55
  · exact fast39Shell56
  · exact fast39Shell57
  · exact fast39Shell58
  · exact fast39Shell59
  · exact fast39Shell60

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private def endpointCert39 : endpointGuard 1 9 true := by
  have h := endpointSum_eq_table 1 23550 fast39Shells fast39Shells_correct
  unfold endpointGuard
  rw [show endpointMilli 1 9 true = 23550 by decide, h]
  decide +kernel

end A263979EndpointRuntime
theorem OMA.solution : OMA.R_oeis_a263979_R1_H2_R1_H3_R1_H2_R1_H1_R1_H4_R1.H2 := by
  intro i hbounds
  have h (b : Bool) : A263979Quadrature.endpointGuard 1 i b := by
    apply (A263979EndpointRuntime.endpointGuard_agrees 1 i b).mp
    have ih : i=8 ∨ i=9 := by
      have e : i.val = 8 ∨ i.val = 9 := by omega
      rcases e with e|e
      · exact Or.inl (Fin.ext e)
      · exact Or.inr (Fin.ext e)
    rcases ih with rfl|rfl <;> cases b
    · exact A263979EndpointRuntime.endpointCert36
    · exact A263979EndpointRuntime.endpointCert37
    · exact A263979EndpointRuntime.endpointCert38
    · exact A263979EndpointRuntime.endpointCert39
  simpa [A263979Hecke.thetaUpper,A263979Hecke.harmonicTheta,
    A263979Hecke.thetaGeneratorTerm,A263979Known.left,A263979Known.right,
    A263979Known.upperMillis] using A263979Quadrature.sign_at 1 i h
