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

def fast56Shells : Fin 61 → Ball := ![⟨0,0,0⟩,⟨-2305109793818014973236959482873920257254214916737746103815132416,13881349551906741956056876877003008360014086786591086642938301464,97273387504640⟩,⟨465709259694316607079998713899192413672716080226789890281406208,-39768031310411338063276511389163931347985848046984525278302490368,66050750969600⟩,⟨0,0,0⟩,⟨1372453935411083590721430303233090263734087060885513095999225856,4394159187745993333379898202319599504569967818902155466650976256,45890715893760⟩,⟨467444805927437521037614054765045793877898633352805791401632888,976597696336927473126224158300507998075270198824381689412135432,328205229036216⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨-539477794146487638903346180071053686730442729656965332467712,-556791556524981895804485823437563320953170419643717567643648,33245889560576⟩,⟨46864169430811742560807172325811365479669976728165149659036,41530402528772558656392880143394758078741171550156808602992,89237317284396⟩,⟨-5586270407753234368847283427969489041590324196308871417344,-4342184424501207337159543723122631665080028905829231967744,232923895070720⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨1829510659283816327436628874696416158281280459654738648,1042457452580432122352359556770095838326662091931838424,2018057990656680⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨310927865309607555692582126457077350594197348941824,140144647663057235652642600487238447581428447182848,25314671460352⟩,⟨-36147881892725514667011794663734319053730692542384,-15235778222563873603518308347454224127270968340704,101340780543968⟩,⟨-1073078537203465995244045479733077492363051075840,-424761411616323584409709120952187653432664412416,68563201628160⟩,⟨0,0,0⟩,⟨5193395314702818549280225990588771916687310848,1832958981309005956257028378229972342405070848,176647128154112⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨2053523709804734941349586934676139686412,570534743981332681059983482717646411520,1399578908369520⟩,⟨-122729592113468822194640606969394030080,-32707665164330613905556668163443768320,1460013077462016⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨-3503658126730114356062994162217792,-831988422391711661660835966429856,641828393418672⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨-1592660052754389422704462659584,-341052204131209564945742036992,20903605829632⟩,⟨0,0,0⟩,⟨7905533079963469790164907008,1588881173323909081784688640,82960793696256⟩,⟨0,0,0⟩,⟨10040707478116339997589504,1901223836204770334343168,57780510326784⟩,⟨-397815588474167589477104,-73208733362392961393504,44487011980600⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨-89363102221100646400,-15165881117302587392,155503143419904⟩,⟨-1397530351707820904,-231181399886870328,82893022220568⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨20087219850768,4197329521056,520418892402360⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,865578736401736⟩,⟨0,0,1297355790582528⟩,⟨0,0,0⟩,⟨0,0,1495034367934464⟩,⟨0,0,2772566010661536⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,777054516418048⟩,⟨0,0,0⟩,⟨0,0,0⟩]

end A263979EndpointRuntime
namespace A263979EndpointRuntime



set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast56Shell0 : weightedShellBall 2 20567 0 = fast56Shells 0 := by decide +kernel

private def fast56Blocks1 : Fin 12 → Ball := ![⟨8105388773312461139466860808722076840067466566983455708547739542,9090225938090725642350060111769025709600643268640963238247528762,3968⟩,⟨5259855815574266020953199656787728196676105640476962672841490636,-3790103532719507923888745008403645046203176022842630577399912165,5855⟩,⟨-17672754968884922483182325360838275508893562953423366587580778046,5756315776344921110004069156312855878183261955974517542124658791,12891⟩,⟨3881093359211169123919428538314047534534440405207074426675565087,-5289231610429529742902937814468045516513123928011025428892627257,6979⟩,⟨-202321788715607029594186979128782842435197599101594710353158922,-2304828694710644369096235864520996785094182250862034547142780440,90807⟩,⟨51959301678659098885013122767365352767471296823646451506691908,8179654430191011054092976250405340227363553102927798971457566,432264⟩,⟨502056052378534543360703575345742501551039847567474004086751,-220162297643735540640264516157285750465037510802140281791648,11439215⟩,⟨3316879483239788530598085341470477684756205970866406784,19267906633217126981381739416039510200428893768732032003,56768309⟩,⟨212368459658018543656946573379028275739538458431788,266863817416385404236115951252379101325138639430142,3194685718⟩,⟨-36910059726007340906276135340721629390088,12560041332666882826881802969967696295944,15243186242⟩,⟨-1660234778562894786749290868544,1596679610696822666900040283668,4338402617032⟩,⟨0,0,19961437626880⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast56Shell1Block0 : fourCells 2 20567 1 0 = fast56Blocks1 0 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast56Shell1Block1 : fourCells 2 20567 1 1 = fast56Blocks1 1 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast56Shell1Block2 : fourCells 2 20567 1 2 = fast56Blocks1 2 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast56Shell1Block3 : fourCells 2 20567 1 3 = fast56Blocks1 3 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast56Shell1Block4 : fourCells 2 20567 1 4 = fast56Blocks1 4 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast56Shell1Block5 : fourCells 2 20567 1 5 = fast56Blocks1 5 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast56Shell1Block6 : fourCells 2 20567 1 6 = fast56Blocks1 6 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast56Shell1Block7 : fourCells 2 20567 1 7 = fast56Blocks1 7 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast56Shell1Block8 : fourCells 2 20567 1 8 = fast56Blocks1 8 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast56Shell1Block9 : fourCells 2 20567 1 9 = fast56Blocks1 9 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast56Shell1Block10 : fourCells 2 20567 1 10 = fast56Blocks1 10 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast56Shell1Block11 : fourCells 2 20567 1 11 = fast56Blocks1 11 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast56Shell1 : weightedShellBall 2 20567 1 = fast56Shells 1 := by
  apply shell_from_blocks 2 20567 1 fast56Blocks1 _ _ (by decide +kernel) (by decide +kernel)
  intro b
  fin_cases b
  · exact fast56Shell1Block0
  · exact fast56Shell1Block1
  · exact fast56Shell1Block2
  · exact fast56Shell1Block3
  · exact fast56Shell1Block4
  · exact fast56Shell1Block5
  · exact fast56Shell1Block6
  · exact fast56Shell1Block7
  · exact fast56Shell1Block8
  · exact fast56Shell1Block9
  · exact fast56Shell1Block10
  · exact fast56Shell1Block11


end A263979EndpointRuntime
namespace A263979EndpointRuntime



private def fast56Blocks2 : Fin 12 → Ball := ![⟨86291127112495256488419803485909846717225396883718552625617491,186344914765615016431610362972625861932302218865752393332695493,157⟩,⟨-63108311386739006537368202036955010364696059067640247165969561,-35652597660065119512645692870104525712312462989058892796819411,143⟩,⟨-25020621695404476479595882417933449044569153796134054376199107,5237514077742273907720872535403970845598877143422597156704818,1171⟩,⟨21701681392929450378528131619533944426092367464471687008063,-580739196002938919276980481207508888531010710078115596210589,5277⟩,⟨-3072714467249909266892092244176198495374806474282195744001,-5219619374745327645377270015121775008460780789987337319773,134033⟩,⟨207038973135331862538558222313152700415082910480019964,-61617518016338479796567477151334704174548676655818324,639159⟩,⟨2649605694351293227398024529057103315297311682752,-2679253751220958756732125051969141553165415154611,35043939⟩,⟨186121648894551971514673666486655758164,388482543123579169476993997146889700858,165237012⟩,⟨19690546779038614966968914492,16123237753726390002290590642,47091336416⟩,⟨0,0,210718348668⟩,⟨0,0,0⟩,⟨0,0,0⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast56Shell2Block0 : fourCells 2 20567 2 0 = fast56Blocks2 0 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast56Shell2Block1 : fourCells 2 20567 2 1 = fast56Blocks2 1 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast56Shell2Block2 : fourCells 2 20567 2 2 = fast56Blocks2 2 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast56Shell2Block3 : fourCells 2 20567 2 3 = fast56Blocks2 3 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast56Shell2Block4 : fourCells 2 20567 2 4 = fast56Blocks2 4 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast56Shell2Block5 : fourCells 2 20567 2 5 = fast56Blocks2 5 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast56Shell2Block6 : fourCells 2 20567 2 6 = fast56Blocks2 6 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast56Shell2Block7 : fourCells 2 20567 2 7 = fast56Blocks2 7 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast56Shell2Block8 : fourCells 2 20567 2 8 = fast56Blocks2 8 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast56Shell2Block9 : fourCells 2 20567 2 9 = fast56Blocks2 9 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast56Shell2Block10 : fourCells 2 20567 2 10 = fast56Blocks2 10 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast56Shell2Block11 : fourCells 2 20567 2 11 = fast56Blocks2 11 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast56Shell2 : weightedShellBall 2 20567 2 = fast56Shells 2 := by
  apply shell_from_blocks 2 20567 2 fast56Blocks2 _ _ (by decide +kernel) (by decide +kernel)
  intro b
  fin_cases b
  · exact fast56Shell2Block0
  · exact fast56Shell2Block1
  · exact fast56Shell2Block2
  · exact fast56Shell2Block3
  · exact fast56Shell2Block4
  · exact fast56Shell2Block5
  · exact fast56Shell2Block6
  · exact fast56Shell2Block7
  · exact fast56Shell2Block8
  · exact fast56Shell2Block9
  · exact fast56Shell2Block10
  · exact fast56Shell2Block11
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast56Shell3 : weightedShellBall 2 20567 3 = fast56Shells 3 := by decide +kernel


end A263979EndpointRuntime
namespace A263979EndpointRuntime



private def fast56Blocks4 : Fin 12 → Ball := ![⟨90220700625554993964255294363747363215209607704415115022086,267635321989591958319233095654793712552757127630488472852986,79⟩,⟨-6399519873436135029266943869984423281846107339499510315956,522328557138994136322251350941096480918393241265421926203,127⟩,⟨-53239411263439407340191910394132573634420915918910241400,40544255421762734673013651065442829190883305368950389013,1676⟩,⟨-947079661997918570126488346230209123038622059610127,-2190677366971741133568748222447426209469773086663682,7750⟩,⟨-32862588240057888572676734202937501994638533859,-25559804184249146352752250022565535357409380448,409919⟩,⟨4018213008608921652658411759426360478,-2550554028171836360412288110746301538,1858637⟩,⟨151100394034892111132494512,-237130206641999716840453700,516491175⟩,⟨0,0,2282177652⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast56Shell4Block0 : fourCells 2 20567 4 0 = fast56Blocks4 0 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast56Shell4Block1 : fourCells 2 20567 4 1 = fast56Blocks4 1 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast56Shell4Block2 : fourCells 2 20567 4 2 = fast56Blocks4 2 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast56Shell4Block3 : fourCells 2 20567 4 3 = fast56Blocks4 3 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast56Shell4Block4 : fourCells 2 20567 4 4 = fast56Blocks4 4 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast56Shell4Block5 : fourCells 2 20567 4 5 = fast56Blocks4 5 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast56Shell4Block6 : fourCells 2 20567 4 6 = fast56Blocks4 6 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast56Shell4Block7 : fourCells 2 20567 4 7 = fast56Blocks4 7 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast56Shell4Block8 : fourCells 2 20567 4 8 = fast56Blocks4 8 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast56Shell4Block9 : fourCells 2 20567 4 9 = fast56Blocks4 9 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast56Shell4Block10 : fourCells 2 20567 4 10 = fast56Blocks4 10 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast56Shell4Block11 : fourCells 2 20567 4 11 = fast56Blocks4 11 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast56Shell4 : weightedShellBall 2 20567 4 = fast56Shells 4 := by
  apply shell_from_blocks 2 20567 4 fast56Blocks4 _ _ (by decide +kernel) (by decide +kernel)
  intro b
  fin_cases b
  · exact fast56Shell4Block0
  · exact fast56Shell4Block1
  · exact fast56Shell4Block2
  · exact fast56Shell4Block3
  · exact fast56Shell4Block4
  · exact fast56Shell4Block5
  · exact fast56Shell4Block6
  · exact fast56Shell4Block7
  · exact fast56Shell4Block8
  · exact fast56Shell4Block9
  · exact fast56Shell4Block10
  · exact fast56Shell4Block11


end A263979EndpointRuntime
namespace A263979EndpointRuntime



private def fast56Blocks5 : Fin 12 → Ball := ![⟨5021736333462758776090935441127753548626508951585730159883,10374339582541895853814626084191813704873795471717677171721,80⟩,⟨-50113772278897558243246115486046898759209507429912211855,12270002120700428292520716239852662569532074664692484333,134⟩,⟨-74808112829593793883928187571934645768497645085081288,75690903520137080507448917105102392556069200396499721,2125⟩,⟨-77779579151955130963394717186141128643413535634,-137210191695384479233516535665519987603793142198,9807⟩,⟨-98190222865368113847750499053552793428464,-63893357170120928460704375448894310678150,773138⟩,⟨20122444519611330588005594090,-14449015845907978977049326073,3440525⟩,⟨1365414045030555,-2360147797542961,2188342646⟩,⟨0,0,1298085304⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast56Shell5Block0 : fourCells 2 20567 5 0 = fast56Blocks5 0 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast56Shell5Block1 : fourCells 2 20567 5 1 = fast56Blocks5 1 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast56Shell5Block2 : fourCells 2 20567 5 2 = fast56Blocks5 2 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast56Shell5Block3 : fourCells 2 20567 5 3 = fast56Blocks5 3 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast56Shell5Block4 : fourCells 2 20567 5 4 = fast56Blocks5 4 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast56Shell5Block5 : fourCells 2 20567 5 5 = fast56Blocks5 5 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast56Shell5Block6 : fourCells 2 20567 5 6 = fast56Blocks5 6 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast56Shell5Block7 : fourCells 2 20567 5 7 = fast56Blocks5 7 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast56Shell5Block8 : fourCells 2 20567 5 8 = fast56Blocks5 8 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast56Shell5Block9 : fourCells 2 20567 5 9 = fast56Blocks5 9 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast56Shell5Block10 : fourCells 2 20567 5 10 = fast56Blocks5 10 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast56Shell5Block11 : fourCells 2 20567 5 11 = fast56Blocks5 11 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast56Shell5 : weightedShellBall 2 20567 5 = fast56Shells 5 := by
  apply shell_from_blocks 2 20567 5 fast56Blocks5 _ _ (by decide +kernel) (by decide +kernel)
  intro b
  fin_cases b
  · exact fast56Shell5Block0
  · exact fast56Shell5Block1
  · exact fast56Shell5Block2
  · exact fast56Shell5Block3
  · exact fast56Shell5Block4
  · exact fast56Shell5Block5
  · exact fast56Shell5Block6
  · exact fast56Shell5Block7
  · exact fast56Shell5Block8
  · exact fast56Shell5Block9
  · exact fast56Shell5Block10
  · exact fast56Shell5Block11
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast56Shell6 : weightedShellBall 2 20567 6 = fast56Shells 6 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast56Shell7 : weightedShellBall 2 20567 7 = fast56Shells 7 := by decide +kernel


end A263979EndpointRuntime
namespace A263979EndpointRuntime



private def fast56Blocks8 : Fin 12 → Ball := ![⟨514508909916119727346602532971769038900514992294866615,530984548109117707009452977793182454397620095085157725,87⟩,⟨-22793129737787334182875635807729530177368188421586,13258546623755800735062438834228373507090674220163,158⟩,⟨-237378683273562698028151424123376144624763551,393992553462555017159902731053362482482478812,4886⟩,⟨-33242697610051215346055032242438962,-40742874821484899687402569853451428,22322⟩,⟨-2799328155107640422220829,-1347179548873731266024474,6034058⟩,⟨0,0,25644240⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast56Shell8Block0 : fourCells 2 20567 8 0 = fast56Blocks8 0 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast56Shell8Block1 : fourCells 2 20567 8 1 = fast56Blocks8 1 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast56Shell8Block2 : fourCells 2 20567 8 2 = fast56Blocks8 2 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast56Shell8Block3 : fourCells 2 20567 8 3 = fast56Blocks8 3 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast56Shell8Block4 : fourCells 2 20567 8 4 = fast56Blocks8 4 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast56Shell8Block5 : fourCells 2 20567 8 5 = fast56Blocks8 5 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast56Shell8Block6 : fourCells 2 20567 8 6 = fast56Blocks8 6 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast56Shell8Block7 : fourCells 2 20567 8 7 = fast56Blocks8 7 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast56Shell8Block8 : fourCells 2 20567 8 8 = fast56Blocks8 8 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast56Shell8Block9 : fourCells 2 20567 8 9 = fast56Blocks8 9 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast56Shell8Block10 : fourCells 2 20567 8 10 = fast56Blocks8 10 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast56Shell8Block11 : fourCells 2 20567 8 11 = fast56Blocks8 11 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast56Shell8 : weightedShellBall 2 20567 8 = fast56Shells 8 := by
  apply shell_from_blocks 2 20567 8 fast56Blocks8 _ _ (by decide +kernel) (by decide +kernel)
  intro b
  fin_cases b
  · exact fast56Shell8Block0
  · exact fast56Shell8Block1
  · exact fast56Shell8Block2
  · exact fast56Shell8Block3
  · exact fast56Shell8Block4
  · exact fast56Shell8Block5
  · exact fast56Shell8Block6
  · exact fast56Shell8Block7
  · exact fast56Shell8Block8
  · exact fast56Shell8Block9
  · exact fast56Shell8Block10
  · exact fast56Shell8Block11

private def fast56Blocks9 : Fin 12 → Ball := ![⟨22045978611991159325297686638250920253458149909310593,19536576700751344858142475111316516216457983026394607,90⟩,⟨-177934405095319527366550390139140118456645980263,118119246021631039682305685104061788289991623008,180⟩,⟨-365195385917676390334465414035669281546390,675369833570005127519666154190208861231169,6638⟩,⟨-2475792805291116106852244567897,-2845055188149498793671406057180,30185⟩,⟨-8760335378646277844,-3961807192055457176,12353008⟩,⟨0,0,29588838⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast56Shell9Block0 : fourCells 2 20567 9 0 = fast56Blocks9 0 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast56Shell9Block1 : fourCells 2 20567 9 1 = fast56Blocks9 1 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast56Shell9Block2 : fourCells 2 20567 9 2 = fast56Blocks9 2 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast56Shell9Block3 : fourCells 2 20567 9 3 = fast56Blocks9 3 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast56Shell9Block4 : fourCells 2 20567 9 4 = fast56Blocks9 4 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast56Shell9Block5 : fourCells 2 20567 9 5 = fast56Blocks9 5 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast56Shell9Block6 : fourCells 2 20567 9 6 = fast56Blocks9 6 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast56Shell9Block7 : fourCells 2 20567 9 7 = fast56Blocks9 7 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast56Shell9Block8 : fourCells 2 20567 9 8 = fast56Blocks9 8 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast56Shell9Block9 : fourCells 2 20567 9 9 = fast56Blocks9 9 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast56Shell9Block10 : fourCells 2 20567 9 10 = fast56Blocks9 10 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast56Shell9Block11 : fourCells 2 20567 9 11 = fast56Blocks9 11 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast56Shell9 : weightedShellBall 2 20567 9 = fast56Shells 9 := by
  apply shell_from_blocks 2 20567 9 fast56Blocks9 _ _ (by decide +kernel) (by decide +kernel)
  intro b
  fin_cases b
  · exact fast56Shell9Block0
  · exact fast56Shell9Block1
  · exact fast56Shell9Block2
  · exact fast56Shell9Block3
  · exact fast56Shell9Block4
  · exact fast56Shell9Block5
  · exact fast56Shell9Block6
  · exact fast56Shell9Block7
  · exact fast56Shell9Block8
  · exact fast56Shell9Block9
  · exact fast56Shell9Block10
  · exact fast56Shell9Block11


end A263979EndpointRuntime
namespace A263979EndpointRuntime



private def fast56Blocks10 : Fin 12 → Ball := ![⟨928333266812564191096115363094375362834023282867605,721587408641303159397709191572873716472309171560455,93⟩,⟨-1403445784380332187126946370097506286671139838,1032955759447803616169036206341126304193611755,184⟩,⟨-572384859490848421113917457961205391352,1160874496091146361148441685173332687114,9110⟩,⟨-184863545114169322053208460,-201837590877314998729223509,41223⟩,⟨-27680278515876,-11889180522336,25557425⟩,⟨0,0,13099485⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast56Shell10Block0 : fourCells 2 20567 10 0 = fast56Blocks10 0 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast56Shell10Block1 : fourCells 2 20567 10 1 = fast56Blocks10 1 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast56Shell10Block2 : fourCells 2 20567 10 2 = fast56Blocks10 2 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast56Shell10Block3 : fourCells 2 20567 10 3 = fast56Blocks10 3 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast56Shell10Block4 : fourCells 2 20567 10 4 = fast56Blocks10 4 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast56Shell10Block5 : fourCells 2 20567 10 5 = fast56Blocks10 5 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast56Shell10Block6 : fourCells 2 20567 10 6 = fast56Blocks10 6 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast56Shell10Block7 : fourCells 2 20567 10 7 = fast56Blocks10 7 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast56Shell10Block8 : fourCells 2 20567 10 8 = fast56Blocks10 8 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast56Shell10Block9 : fourCells 2 20567 10 9 = fast56Blocks10 9 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast56Shell10Block10 : fourCells 2 20567 10 10 = fast56Blocks10 10 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast56Shell10Block11 : fourCells 2 20567 10 11 = fast56Blocks10 11 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast56Shell10 : weightedShellBall 2 20567 10 = fast56Shells 10 := by
  apply shell_from_blocks 2 20567 10 fast56Blocks10 _ _ (by decide +kernel) (by decide +kernel)
  intro b
  fin_cases b
  · exact fast56Shell10Block0
  · exact fast56Shell10Block1
  · exact fast56Shell10Block2
  · exact fast56Shell10Block3
  · exact fast56Shell10Block4
  · exact fast56Shell10Block5
  · exact fast56Shell10Block6
  · exact fast56Shell10Block7
  · exact fast56Shell10Block8
  · exact fast56Shell10Block9
  · exact fast56Shell10Block10
  · exact fast56Shell10Block11
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast56Shell11 : weightedShellBall 2 20567 11 = fast56Shells 11 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast56Shell12 : weightedShellBall 2 20567 12 = fast56Shells 12 := by decide +kernel

private def fast56Blocks13 : Fin 12 → Ball := ![⟨66178412319550150872461423073971293701167111449,37708540698090260682868386579937250630098435919,109⟩,⟨-728045984426355725047368796018192104571,661545764713415996911706223538994744281,242⟩,⟨-2405460674617905734456808641297,6035813147645492080938332760910,24688⟩,⟨-78650089146490,-77263855743427,109792⟩,⟨0,0,72863854⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast56Shell13Block0 : fourCells 2 20567 13 0 = fast56Blocks13 0 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast56Shell13Block1 : fourCells 2 20567 13 1 = fast56Blocks13 1 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast56Shell13Block2 : fourCells 2 20567 13 2 = fast56Blocks13 2 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast56Shell13Block3 : fourCells 2 20567 13 3 = fast56Blocks13 3 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast56Shell13Block4 : fourCells 2 20567 13 4 = fast56Blocks13 4 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast56Shell13Block5 : fourCells 2 20567 13 5 = fast56Blocks13 5 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast56Shell13Block6 : fourCells 2 20567 13 6 = fast56Blocks13 6 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast56Shell13Block7 : fourCells 2 20567 13 7 = fast56Blocks13 7 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast56Shell13Block8 : fourCells 2 20567 13 8 = fast56Blocks13 8 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast56Shell13Block9 : fourCells 2 20567 13 9 = fast56Blocks13 9 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast56Shell13Block10 : fourCells 2 20567 13 10 = fast56Blocks13 10 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast56Shell13Block11 : fourCells 2 20567 13 11 = fast56Blocks13 11 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast56Shell13 : weightedShellBall 2 20567 13 = fast56Shells 13 := by
  apply shell_from_blocks 2 20567 13 fast56Blocks13 _ _ (by decide +kernel) (by decide +kernel)
  intro b
  fin_cases b
  · exact fast56Shell13Block0
  · exact fast56Shell13Block1
  · exact fast56Shell13Block2
  · exact fast56Shell13Block3
  · exact fast56Shell13Block4
  · exact fast56Shell13Block5
  · exact fast56Shell13Block6
  · exact fast56Shell13Block7
  · exact fast56Shell13Block8
  · exact fast56Shell13Block9
  · exact fast56Shell13Block10
  · exact fast56Shell13Block11
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast56Shell14 : weightedShellBall 2 20567 14 = fast56Shells 14 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast56Shell15 : weightedShellBall 2 20567 15 = fast56Shells 15 := by decide +kernel


end A263979EndpointRuntime
namespace A263979EndpointRuntime



private def fast56Blocks16 : Fin 12 → Ball := ![⟨4633186241040864574645223489203039790756112,2088317984864158020510930004723087037035446,135⟩,⟨-403449587359371358999318121347627,418043085597247791632258828413842,338⟩,⟨-11114079846061754405344,32474509832379910707919,70232⟩,⟨0,0,306513⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast56Shell16Block0 : fourCells 2 20567 16 0 = fast56Blocks16 0 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast56Shell16Block1 : fourCells 2 20567 16 1 = fast56Blocks16 1 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast56Shell16Block2 : fourCells 2 20567 16 2 = fast56Blocks16 2 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast56Shell16Block3 : fourCells 2 20567 16 3 = fast56Blocks16 3 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast56Shell16Block4 : fourCells 2 20567 16 4 = fast56Blocks16 4 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast56Shell16Block5 : fourCells 2 20567 16 5 = fast56Blocks16 5 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast56Shell16Block6 : fourCells 2 20567 16 6 = fast56Blocks16 6 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast56Shell16Block7 : fourCells 2 20567 16 7 = fast56Blocks16 7 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast56Shell16Block8 : fourCells 2 20567 16 8 = fast56Blocks16 8 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast56Shell16Block9 : fourCells 2 20567 16 9 = fast56Blocks16 9 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast56Shell16Block10 : fourCells 2 20567 16 10 = fast56Blocks16 10 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast56Shell16Block11 : fourCells 2 20567 16 11 = fast56Blocks16 11 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast56Shell16 : weightedShellBall 2 20567 16 = fast56Shells 16 := by
  apply shell_from_blocks 2 20567 16 fast56Blocks16 _ _ (by decide +kernel) (by decide +kernel)
  intro b
  fin_cases b
  · exact fast56Shell16Block0
  · exact fast56Shell16Block1
  · exact fast56Shell16Block2
  · exact fast56Shell16Block3
  · exact fast56Shell16Block4
  · exact fast56Shell16Block5
  · exact fast56Shell16Block6
  · exact fast56Shell16Block7
  · exact fast56Shell16Block8
  · exact fast56Shell16Block9
  · exact fast56Shell16Block10
  · exact fast56Shell16Block11

private def fast56Blocks17 : Fin 12 → Ball := ![⟨191076503064441636795708806510176508579213,80535817636326059198584612748040274030305,146⟩,⟨-3351408540604376621621433625704,3591439141872758932967556678993,381⟩,⟨-18797735482700565467,57273573396152047154,100288⟩,⟨0,0,434869⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast56Shell17Block0 : fourCells 2 20567 17 0 = fast56Blocks17 0 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast56Shell17Block1 : fourCells 2 20567 17 1 = fast56Blocks17 1 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast56Shell17Block2 : fourCells 2 20567 17 2 = fast56Blocks17 2 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast56Shell17Block3 : fourCells 2 20567 17 3 = fast56Blocks17 3 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast56Shell17Block4 : fourCells 2 20567 17 4 = fast56Blocks17 4 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast56Shell17Block5 : fourCells 2 20567 17 5 = fast56Blocks17 5 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast56Shell17Block6 : fourCells 2 20567 17 6 = fast56Blocks17 6 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast56Shell17Block7 : fourCells 2 20567 17 7 = fast56Blocks17 7 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast56Shell17Block8 : fourCells 2 20567 17 8 = fast56Blocks17 8 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast56Shell17Block9 : fourCells 2 20567 17 9 = fast56Blocks17 9 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast56Shell17Block10 : fourCells 2 20567 17 10 = fast56Blocks17 10 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast56Shell17Block11 : fourCells 2 20567 17 11 = fast56Blocks17 11 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast56Shell17 : weightedShellBall 2 20567 17 = fast56Shells 17 := by
  apply shell_from_blocks 2 20567 17 fast56Blocks17 _ _ (by decide +kernel) (by decide +kernel)
  intro b
  fin_cases b
  · exact fast56Shell17Block0
  · exact fast56Shell17Block1
  · exact fast56Shell17Block2
  · exact fast56Shell17Block3
  · exact fast56Shell17Block4
  · exact fast56Shell17Block5
  · exact fast56Shell17Block6
  · exact fast56Shell17Block7
  · exact fast56Shell17Block8
  · exact fast56Shell17Block9
  · exact fast56Shell17Block10
  · exact fast56Shell17Block11

private def fast56Blocks18 : Fin 12 → Ball := ![⟨7887447592424942139260174567274389462481,3122123178508714422426336930057476047877,160⟩,⟨-27970426648483603199498540440,30886401748637190757648686092,434⟩,⟨-31993074659561376,101294366396867152,143622⟩,⟨0,0,359744⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast56Shell18Block0 : fourCells 2 20567 18 0 = fast56Blocks18 0 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast56Shell18Block1 : fourCells 2 20567 18 1 = fast56Blocks18 1 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast56Shell18Block2 : fourCells 2 20567 18 2 = fast56Blocks18 2 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast56Shell18Block3 : fourCells 2 20567 18 3 = fast56Blocks18 3 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast56Shell18Block4 : fourCells 2 20567 18 4 = fast56Blocks18 4 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast56Shell18Block5 : fourCells 2 20567 18 5 = fast56Blocks18 5 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast56Shell18Block6 : fourCells 2 20567 18 6 = fast56Blocks18 6 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast56Shell18Block7 : fourCells 2 20567 18 7 = fast56Blocks18 7 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast56Shell18Block8 : fourCells 2 20567 18 8 = fast56Blocks18 8 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast56Shell18Block9 : fourCells 2 20567 18 9 = fast56Blocks18 9 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast56Shell18Block10 : fourCells 2 20567 18 10 = fast56Blocks18 10 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast56Shell18Block11 : fourCells 2 20567 18 11 = fast56Blocks18 11 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast56Shell18 : weightedShellBall 2 20567 18 = fast56Shells 18 := by
  apply shell_from_blocks 2 20567 18 fast56Blocks18 _ _ (by decide +kernel) (by decide +kernel)
  intro b
  fin_cases b
  · exact fast56Shell18Block0
  · exact fast56Shell18Block1
  · exact fast56Shell18Block2
  · exact fast56Shell18Block3
  · exact fast56Shell18Block4
  · exact fast56Shell18Block5
  · exact fast56Shell18Block6
  · exact fast56Shell18Block7
  · exact fast56Shell18Block8
  · exact fast56Shell18Block9
  · exact fast56Shell18Block10
  · exact fast56Shell18Block11
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast56Shell19 : weightedShellBall 2 20567 19 = fast56Shells 19 := by decide +kernel


end A263979EndpointRuntime
namespace A263979EndpointRuntime



private def fast56Blocks20 : Fin 12 → Ball := ![⟨13485054645662844035700745493061123960,4759420480897733507003004611985050338,196⟩,⟨-1972238256819662001549272,2292361810421097277212003,570⟩,⟨-94188277001,319238990971,296980⟩,⟨0,0,160932⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast56Shell20Block0 : fourCells 2 20567 20 0 = fast56Blocks20 0 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast56Shell20Block1 : fourCells 2 20567 20 1 = fast56Blocks20 1 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast56Shell20Block2 : fourCells 2 20567 20 2 = fast56Blocks20 2 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast56Shell20Block3 : fourCells 2 20567 20 3 = fast56Blocks20 3 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast56Shell20Block4 : fourCells 2 20567 20 4 = fast56Blocks20 4 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast56Shell20Block5 : fourCells 2 20567 20 5 = fast56Blocks20 5 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast56Shell20Block6 : fourCells 2 20567 20 6 = fast56Blocks20 6 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast56Shell20Block7 : fourCells 2 20567 20 7 = fast56Blocks20 7 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast56Shell20Block8 : fourCells 2 20567 20 8 = fast56Blocks20 8 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast56Shell20Block9 : fourCells 2 20567 20 9 = fast56Blocks20 9 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast56Shell20Block10 : fourCells 2 20567 20 10 = fast56Blocks20 10 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast56Shell20Block11 : fourCells 2 20567 20 11 = fast56Blocks20 11 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast56Shell20 : weightedShellBall 2 20567 20 = fast56Shells 20 := by
  apply shell_from_blocks 2 20567 20 fast56Blocks20 _ _ (by decide +kernel) (by decide +kernel)
  intro b
  fin_cases b
  · exact fast56Shell20Block0
  · exact fast56Shell20Block1
  · exact fast56Shell20Block2
  · exact fast56Shell20Block3
  · exact fast56Shell20Block4
  · exact fast56Shell20Block5
  · exact fast56Shell20Block6
  · exact fast56Shell20Block7
  · exact fast56Shell20Block8
  · exact fast56Shell20Block9
  · exact fast56Shell20Block10
  · exact fast56Shell20Block11
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast56Shell21 : weightedShellBall 2 20567 21 = fast56Shells 21 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast56Shell22 : weightedShellBall 2 20567 22 = fast56Shells 22 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast56Shell23 : weightedShellBall 2 20567 23 = fast56Shells 23 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast56Shell24 : weightedShellBall 2 20567 24 = fast56Shells 24 := by decide +kernel

private def fast56Blocks25 : Fin 12 → Ball := ![⟨1664705660207844641242471101276,462508620239534284608124075229,361⟩,⟨-87045737218603,111066066314851,1203⟩,⟨0,0,1133016⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast56Shell25Block0 : fourCells 2 20567 25 0 = fast56Blocks25 0 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast56Shell25Block1 : fourCells 2 20567 25 1 = fast56Blocks25 1 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast56Shell25Block2 : fourCells 2 20567 25 2 = fast56Blocks25 2 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast56Shell25Block3 : fourCells 2 20567 25 3 = fast56Blocks25 3 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast56Shell25Block4 : fourCells 2 20567 25 4 = fast56Blocks25 4 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast56Shell25Block5 : fourCells 2 20567 25 5 = fast56Blocks25 5 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast56Shell25Block6 : fourCells 2 20567 25 6 = fast56Blocks25 6 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast56Shell25Block7 : fourCells 2 20567 25 7 = fast56Blocks25 7 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast56Shell25Block8 : fourCells 2 20567 25 8 = fast56Blocks25 8 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast56Shell25Block9 : fourCells 2 20567 25 9 = fast56Blocks25 9 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast56Shell25Block10 : fourCells 2 20567 25 10 = fast56Blocks25 10 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast56Shell25Block11 : fourCells 2 20567 25 11 = fast56Blocks25 11 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast56Shell25 : weightedShellBall 2 20567 25 = fast56Shells 25 := by
  apply shell_from_blocks 2 20567 25 fast56Blocks25 _ _ (by decide +kernel) (by decide +kernel)
  intro b
  fin_cases b
  · exact fast56Shell25Block0
  · exact fast56Shell25Block1
  · exact fast56Shell25Block2
  · exact fast56Shell25Block3
  · exact fast56Shell25Block4
  · exact fast56Shell25Block5
  · exact fast56Shell25Block6
  · exact fast56Shell25Block7
  · exact fast56Shell25Block8
  · exact fast56Shell25Block9
  · exact fast56Shell25Block10
  · exact fast56Shell25Block11

private def fast56Blocks26 : Fin 12 → Ball := ![⟨69366648502150193241185606976,18486341180719648526281324437,415⟩,⟨-744653867861,964013057273,1409⟩,⟨0,0,823374⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast56Shell26Block0 : fourCells 2 20567 26 0 = fast56Blocks26 0 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast56Shell26Block1 : fourCells 2 20567 26 1 = fast56Blocks26 1 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast56Shell26Block2 : fourCells 2 20567 26 2 = fast56Blocks26 2 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast56Shell26Block3 : fourCells 2 20567 26 3 = fast56Blocks26 3 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast56Shell26Block4 : fourCells 2 20567 26 4 = fast56Blocks26 4 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast56Shell26Block5 : fourCells 2 20567 26 5 = fast56Blocks26 5 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast56Shell26Block6 : fourCells 2 20567 26 6 = fast56Blocks26 6 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast56Shell26Block7 : fourCells 2 20567 26 7 = fast56Blocks26 7 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast56Shell26Block8 : fourCells 2 20567 26 8 = fast56Blocks26 8 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast56Shell26Block9 : fourCells 2 20567 26 9 = fast56Blocks26 9 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast56Shell26Block10 : fourCells 2 20567 26 10 = fast56Blocks26 10 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast56Shell26Block11 : fourCells 2 20567 26 11 = fast56Blocks26 11 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast56Shell26 : weightedShellBall 2 20567 26 = fast56Shells 26 := by
  apply shell_from_blocks 2 20567 26 fast56Blocks26 _ _ (by decide +kernel) (by decide +kernel)
  intro b
  fin_cases b
  · exact fast56Shell26Block0
  · exact fast56Shell26Block1
  · exact fast56Shell26Block2
  · exact fast56Shell26Block3
  · exact fast56Shell26Block4
  · exact fast56Shell26Block5
  · exact fast56Shell26Block6
  · exact fast56Shell26Block7
  · exact fast56Shell26Block8
  · exact fast56Shell26Block9
  · exact fast56Shell26Block10
  · exact fast56Shell26Block11
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast56Shell27 : weightedShellBall 2 20567 27 = fast56Shells 27 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast56Shell28 : weightedShellBall 2 20567 28 = fast56Shells 28 := by decide +kernel

private def fast56Blocks29 : Fin 12 → Ball := ![⟨5050252270777087852587714,1199246977719652464605240,651⟩,⟨-471658,634068,2299⟩,⟨0,0,922196⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast56Shell29Block0 : fourCells 2 20567 29 0 = fast56Blocks29 0 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast56Shell29Block1 : fourCells 2 20567 29 1 = fast56Blocks29 1 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast56Shell29Block2 : fourCells 2 20567 29 2 = fast56Blocks29 2 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast56Shell29Block3 : fourCells 2 20567 29 3 = fast56Blocks29 3 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast56Shell29Block4 : fourCells 2 20567 29 4 = fast56Blocks29 4 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast56Shell29Block5 : fourCells 2 20567 29 5 = fast56Blocks29 5 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast56Shell29Block6 : fourCells 2 20567 29 6 = fast56Blocks29 6 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast56Shell29Block7 : fourCells 2 20567 29 7 = fast56Blocks29 7 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast56Shell29Block8 : fourCells 2 20567 29 8 = fast56Blocks29 8 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast56Shell29Block9 : fourCells 2 20567 29 9 = fast56Blocks29 9 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast56Shell29Block10 : fourCells 2 20567 29 10 = fast56Blocks29 10 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast56Shell29Block11 : fourCells 2 20567 29 11 = fast56Blocks29 11 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast56Shell29 : weightedShellBall 2 20567 29 = fast56Shells 29 := by
  apply shell_from_blocks 2 20567 29 fast56Blocks29 _ _ (by decide +kernel) (by decide +kernel)
  intro b
  fin_cases b
  · exact fast56Shell29Block0
  · exact fast56Shell29Block1
  · exact fast56Shell29Block2
  · exact fast56Shell29Block3
  · exact fast56Shell29Block4
  · exact fast56Shell29Block5
  · exact fast56Shell29Block6
  · exact fast56Shell29Block7
  · exact fast56Shell29Block8
  · exact fast56Shell29Block9
  · exact fast56Shell29Block10
  · exact fast56Shell29Block11
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast56Shell30 : weightedShellBall 2 20567 30 = fast56Shells 30 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast56Shell31 : weightedShellBall 2 20567 31 = fast56Shells 31 := by decide +kernel


end A263979EndpointRuntime
namespace A263979EndpointRuntime



private def fast56Blocks32 : Fin 12 → Ball := ![⟨370820065204610448029,79407404207440457527,1056⟩,⟨0,0,3811⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast56Shell32Block0 : fourCells 2 20567 32 0 = fast56Blocks32 0 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast56Shell32Block1 : fourCells 2 20567 32 1 = fast56Blocks32 1 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast56Shell32Block2 : fourCells 2 20567 32 2 = fast56Blocks32 2 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast56Shell32Block3 : fourCells 2 20567 32 3 = fast56Blocks32 3 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast56Shell32Block4 : fourCells 2 20567 32 4 = fast56Blocks32 4 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast56Shell32Block5 : fourCells 2 20567 32 5 = fast56Blocks32 5 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast56Shell32Block6 : fourCells 2 20567 32 6 = fast56Blocks32 6 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast56Shell32Block7 : fourCells 2 20567 32 7 = fast56Blocks32 7 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast56Shell32Block8 : fourCells 2 20567 32 8 = fast56Blocks32 8 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast56Shell32Block9 : fourCells 2 20567 32 9 = fast56Blocks32 9 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast56Shell32Block10 : fourCells 2 20567 32 10 = fast56Blocks32 10 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast56Shell32Block11 : fourCells 2 20567 32 11 = fast56Blocks32 11 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast56Shell32 : weightedShellBall 2 20567 32 = fast56Shells 32 := by
  apply shell_from_blocks 2 20567 32 fast56Blocks32 _ _ (by decide +kernel) (by decide +kernel)
  intro b
  fin_cases b
  · exact fast56Shell32Block0
  · exact fast56Shell32Block1
  · exact fast56Shell32Block2
  · exact fast56Shell32Block3
  · exact fast56Shell32Block4
  · exact fast56Shell32Block5
  · exact fast56Shell32Block6
  · exact fast56Shell32Block7
  · exact fast56Shell32Block8
  · exact fast56Shell32Block9
  · exact fast56Shell32Block10
  · exact fast56Shell32Block11
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast56Shell33 : weightedShellBall 2 20567 33 = fast56Shells 33 := by decide +kernel

private def fast56Blocks34 : Fin 12 → Ball := ![⟨652943520070906886,131230829823976880,1476⟩,⟨0,0,5376⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast56Shell34Block0 : fourCells 2 20567 34 0 = fast56Blocks34 0 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast56Shell34Block1 : fourCells 2 20567 34 1 = fast56Blocks34 1 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast56Shell34Block2 : fourCells 2 20567 34 2 = fast56Blocks34 2 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast56Shell34Block3 : fourCells 2 20567 34 3 = fast56Blocks34 3 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast56Shell34Block4 : fourCells 2 20567 34 4 = fast56Blocks34 4 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast56Shell34Block5 : fourCells 2 20567 34 5 = fast56Blocks34 5 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast56Shell34Block6 : fourCells 2 20567 34 6 = fast56Blocks34 6 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast56Shell34Block7 : fourCells 2 20567 34 7 = fast56Blocks34 7 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast56Shell34Block8 : fourCells 2 20567 34 8 = fast56Blocks34 8 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast56Shell34Block9 : fourCells 2 20567 34 9 = fast56Blocks34 9 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast56Shell34Block10 : fourCells 2 20567 34 10 = fast56Blocks34 10 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast56Shell34Block11 : fourCells 2 20567 34 11 = fast56Blocks34 11 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast56Shell34 : weightedShellBall 2 20567 34 = fast56Shells 34 := by
  apply shell_from_blocks 2 20567 34 fast56Blocks34 _ _ (by decide +kernel) (by decide +kernel)
  intro b
  fin_cases b
  · exact fast56Shell34Block0
  · exact fast56Shell34Block1
  · exact fast56Shell34Block2
  · exact fast56Shell34Block3
  · exact fast56Shell34Block4
  · exact fast56Shell34Block5
  · exact fast56Shell34Block6
  · exact fast56Shell34Block7
  · exact fast56Shell34Block8
  · exact fast56Shell34Block9
  · exact fast56Shell34Block10
  · exact fast56Shell34Block11
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast56Shell35 : weightedShellBall 2 20567 35 = fast56Shells 35 := by decide +kernel

private def fast56Blocks36 : Fin 12 → Ball := ![⟨1153159334314391,218352543196672,2080⟩,⟨0,0,4556⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast56Shell36Block0 : fourCells 2 20567 36 0 = fast56Blocks36 0 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast56Shell36Block1 : fourCells 2 20567 36 1 = fast56Blocks36 1 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast56Shell36Block2 : fourCells 2 20567 36 2 = fast56Blocks36 2 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast56Shell36Block3 : fourCells 2 20567 36 3 = fast56Blocks36 3 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast56Shell36Block4 : fourCells 2 20567 36 4 = fast56Blocks36 4 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast56Shell36Block5 : fourCells 2 20567 36 5 = fast56Blocks36 5 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast56Shell36Block6 : fourCells 2 20567 36 6 = fast56Blocks36 6 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast56Shell36Block7 : fourCells 2 20567 36 7 = fast56Blocks36 7 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast56Shell36Block8 : fourCells 2 20567 36 8 = fast56Blocks36 8 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast56Shell36Block9 : fourCells 2 20567 36 9 = fast56Blocks36 9 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast56Shell36Block10 : fourCells 2 20567 36 10 = fast56Blocks36 10 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast56Shell36Block11 : fourCells 2 20567 36 11 = fast56Blocks36 11 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast56Shell36 : weightedShellBall 2 20567 36 = fast56Shells 36 := by
  apply shell_from_blocks 2 20567 36 fast56Blocks36 _ _ (by decide +kernel) (by decide +kernel)
  intro b
  fin_cases b
  · exact fast56Shell36Block0
  · exact fast56Shell36Block1
  · exact fast56Shell36Block2
  · exact fast56Shell36Block3
  · exact fast56Shell36Block4
  · exact fast56Shell36Block5
  · exact fast56Shell36Block6
  · exact fast56Shell36Block7
  · exact fast56Shell36Block8
  · exact fast56Shell36Block9
  · exact fast56Shell36Block10
  · exact fast56Shell36Block11

private def fast56Blocks37 : Fin 12 → Ball := ![⟨48511902044882,8927490537332,2474⟩,⟨0,0,2951⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast56Shell37Block0 : fourCells 2 20567 37 0 = fast56Blocks37 0 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast56Shell37Block1 : fourCells 2 20567 37 1 = fast56Blocks37 1 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast56Shell37Block2 : fourCells 2 20567 37 2 = fast56Blocks37 2 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast56Shell37Block3 : fourCells 2 20567 37 3 = fast56Blocks37 3 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast56Shell37Block4 : fourCells 2 20567 37 4 = fast56Blocks37 4 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast56Shell37Block5 : fourCells 2 20567 37 5 = fast56Blocks37 5 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast56Shell37Block6 : fourCells 2 20567 37 6 = fast56Blocks37 6 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast56Shell37Block7 : fourCells 2 20567 37 7 = fast56Blocks37 7 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast56Shell37Block8 : fourCells 2 20567 37 8 = fast56Blocks37 8 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast56Shell37Block9 : fourCells 2 20567 37 9 = fast56Blocks37 9 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast56Shell37Block10 : fourCells 2 20567 37 10 = fast56Blocks37 10 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast56Shell37Block11 : fourCells 2 20567 37 11 = fast56Blocks37 11 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast56Shell37 : weightedShellBall 2 20567 37 = fast56Shells 37 := by
  apply shell_from_blocks 2 20567 37 fast56Blocks37 _ _ (by decide +kernel) (by decide +kernel)
  intro b
  fin_cases b
  · exact fast56Shell37Block0
  · exact fast56Shell37Block1
  · exact fast56Shell37Block2
  · exact fast56Shell37Block3
  · exact fast56Shell37Block4
  · exact fast56Shell37Block5
  · exact fast56Shell37Block6
  · exact fast56Shell37Block7
  · exact fast56Shell37Block8
  · exact fast56Shell37Block9
  · exact fast56Shell37Block10
  · exact fast56Shell37Block11
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast56Shell38 : weightedShellBall 2 20567 38 = fast56Shells 38 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast56Shell39 : weightedShellBall 2 20567 39 = fast56Shells 39 := by decide +kernel

private def fast56Blocks40 : Fin 12 → Ball := ![⟨3625597525,615302957,4207⟩,⟨0,0,2102⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast56Shell40Block0 : fourCells 2 20567 40 0 = fast56Blocks40 0 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast56Shell40Block1 : fourCells 2 20567 40 1 = fast56Blocks40 1 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast56Shell40Block2 : fourCells 2 20567 40 2 = fast56Blocks40 2 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast56Shell40Block3 : fourCells 2 20567 40 3 = fast56Blocks40 3 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast56Shell40Block4 : fourCells 2 20567 40 4 = fast56Blocks40 4 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast56Shell40Block5 : fourCells 2 20567 40 5 = fast56Blocks40 5 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast56Shell40Block6 : fourCells 2 20567 40 6 = fast56Blocks40 6 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast56Shell40Block7 : fourCells 2 20567 40 7 = fast56Blocks40 7 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast56Shell40Block8 : fourCells 2 20567 40 8 = fast56Blocks40 8 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast56Shell40Block9 : fourCells 2 20567 40 9 = fast56Blocks40 9 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast56Shell40Block10 : fourCells 2 20567 40 10 = fast56Blocks40 10 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast56Shell40Block11 : fourCells 2 20567 40 11 = fast56Blocks40 11 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast56Shell40 : weightedShellBall 2 20567 40 = fast56Shells 40 := by
  apply shell_from_blocks 2 20567 40 fast56Blocks40 _ _ (by decide +kernel) (by decide +kernel)
  intro b
  fin_cases b
  · exact fast56Shell40Block0
  · exact fast56Shell40Block1
  · exact fast56Shell40Block2
  · exact fast56Shell40Block3
  · exact fast56Shell40Block4
  · exact fast56Shell40Block5
  · exact fast56Shell40Block6
  · exact fast56Shell40Block7
  · exact fast56Shell40Block8
  · exact fast56Shell40Block9
  · exact fast56Shell40Block10
  · exact fast56Shell40Block11

private def fast56Blocks41 : Fin 12 → Ball := ![⟨152898307,25292649,5030⟩,⟨0,0,4039⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast56Shell41Block0 : fourCells 2 20567 41 0 = fast56Blocks41 0 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast56Shell41Block1 : fourCells 2 20567 41 1 = fast56Blocks41 1 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast56Shell41Block2 : fourCells 2 20567 41 2 = fast56Blocks41 2 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast56Shell41Block3 : fourCells 2 20567 41 3 = fast56Blocks41 3 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast56Shell41Block4 : fourCells 2 20567 41 4 = fast56Blocks41 4 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast56Shell41Block5 : fourCells 2 20567 41 5 = fast56Blocks41 5 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast56Shell41Block6 : fourCells 2 20567 41 6 = fast56Blocks41 6 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast56Shell41Block7 : fourCells 2 20567 41 7 = fast56Blocks41 7 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast56Shell41Block8 : fourCells 2 20567 41 8 = fast56Blocks41 8 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast56Shell41Block9 : fourCells 2 20567 41 9 = fast56Blocks41 9 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast56Shell41Block10 : fourCells 2 20567 41 10 = fast56Blocks41 10 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast56Shell41Block11 : fourCells 2 20567 41 11 = fast56Blocks41 11 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast56Shell41 : weightedShellBall 2 20567 41 = fast56Shells 41 := by
  apply shell_from_blocks 2 20567 41 fast56Blocks41 _ _ (by decide +kernel) (by decide +kernel)
  intro b
  fin_cases b
  · exact fast56Shell41Block0
  · exact fast56Shell41Block1
  · exact fast56Shell41Block2
  · exact fast56Shell41Block3
  · exact fast56Shell41Block4
  · exact fast56Shell41Block5
  · exact fast56Shell41Block6
  · exact fast56Shell41Block7
  · exact fast56Shell41Block8
  · exact fast56Shell41Block9
  · exact fast56Shell41Block10
  · exact fast56Shell41Block11
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast56Shell42 : weightedShellBall 2 20567 42 = fast56Shells 42 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast56Shell43 : weightedShellBall 2 20567 43 = fast56Shells 43 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast56Shell44 : weightedShellBall 2 20567 44 = fast56Shells 44 := by decide +kernel

private def fast56Blocks45 : Fin 12 → Ball := ![⟨402,84,10415⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast56Shell45Block0 : fourCells 2 20567 45 0 = fast56Blocks45 0 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast56Shell45Block1 : fourCells 2 20567 45 1 = fast56Blocks45 1 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast56Shell45Block2 : fourCells 2 20567 45 2 = fast56Blocks45 2 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast56Shell45Block3 : fourCells 2 20567 45 3 = fast56Blocks45 3 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast56Shell45Block4 : fourCells 2 20567 45 4 = fast56Blocks45 4 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast56Shell45Block5 : fourCells 2 20567 45 5 = fast56Blocks45 5 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast56Shell45Block6 : fourCells 2 20567 45 6 = fast56Blocks45 6 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast56Shell45Block7 : fourCells 2 20567 45 7 = fast56Blocks45 7 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast56Shell45Block8 : fourCells 2 20567 45 8 = fast56Blocks45 8 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast56Shell45Block9 : fourCells 2 20567 45 9 = fast56Blocks45 9 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast56Shell45Block10 : fourCells 2 20567 45 10 = fast56Blocks45 10 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast56Shell45Block11 : fourCells 2 20567 45 11 = fast56Blocks45 11 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast56Shell45 : weightedShellBall 2 20567 45 = fast56Shells 45 := by
  apply shell_from_blocks 2 20567 45 fast56Blocks45 _ _ (by decide +kernel) (by decide +kernel)
  intro b
  fin_cases b
  · exact fast56Shell45Block0
  · exact fast56Shell45Block1
  · exact fast56Shell45Block2
  · exact fast56Shell45Block3
  · exact fast56Shell45Block4
  · exact fast56Shell45Block5
  · exact fast56Shell45Block6
  · exact fast56Shell45Block7
  · exact fast56Shell45Block8
  · exact fast56Shell45Block9
  · exact fast56Shell45Block10
  · exact fast56Shell45Block11
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast56Shell46 : weightedShellBall 2 20567 46 = fast56Shells 46 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast56Shell47 : weightedShellBall 2 20567 47 = fast56Shells 47 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast56Shell48 : weightedShellBall 2 20567 48 = fast56Shells 48 := by decide +kernel

private def fast56Blocks49 : Fin 12 → Ball := ![⟨0,0,15634⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast56Shell49Block0 : fourCells 2 20567 49 0 = fast56Blocks49 0 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast56Shell49Block1 : fourCells 2 20567 49 1 = fast56Blocks49 1 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast56Shell49Block2 : fourCells 2 20567 49 2 = fast56Blocks49 2 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast56Shell49Block3 : fourCells 2 20567 49 3 = fast56Blocks49 3 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast56Shell49Block4 : fourCells 2 20567 49 4 = fast56Blocks49 4 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast56Shell49Block5 : fourCells 2 20567 49 5 = fast56Blocks49 5 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast56Shell49Block6 : fourCells 2 20567 49 6 = fast56Blocks49 6 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast56Shell49Block7 : fourCells 2 20567 49 7 = fast56Blocks49 7 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast56Shell49Block8 : fourCells 2 20567 49 8 = fast56Blocks49 8 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast56Shell49Block9 : fourCells 2 20567 49 9 = fast56Blocks49 9 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast56Shell49Block10 : fourCells 2 20567 49 10 = fast56Blocks49 10 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast56Shell49Block11 : fourCells 2 20567 49 11 = fast56Blocks49 11 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast56Shell49 : weightedShellBall 2 20567 49 = fast56Shells 49 := by
  apply shell_from_blocks 2 20567 49 fast56Blocks49 _ _ (by decide +kernel) (by decide +kernel)
  intro b
  fin_cases b
  · exact fast56Shell49Block0
  · exact fast56Shell49Block1
  · exact fast56Shell49Block2
  · exact fast56Shell49Block3
  · exact fast56Shell49Block4
  · exact fast56Shell49Block5
  · exact fast56Shell49Block6
  · exact fast56Shell49Block7
  · exact fast56Shell49Block8
  · exact fast56Shell49Block9
  · exact fast56Shell49Block10
  · exact fast56Shell49Block11


end A263979EndpointRuntime
namespace A263979EndpointRuntime



private def fast56Blocks50 : Fin 12 → Ball := ![⟨0,0,16433⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast56Shell50Block0 : fourCells 2 20567 50 0 = fast56Blocks50 0 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast56Shell50Block1 : fourCells 2 20567 50 1 = fast56Blocks50 1 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast56Shell50Block2 : fourCells 2 20567 50 2 = fast56Blocks50 2 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast56Shell50Block3 : fourCells 2 20567 50 3 = fast56Blocks50 3 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast56Shell50Block4 : fourCells 2 20567 50 4 = fast56Blocks50 4 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast56Shell50Block5 : fourCells 2 20567 50 5 = fast56Blocks50 5 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast56Shell50Block6 : fourCells 2 20567 50 6 = fast56Blocks50 6 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast56Shell50Block7 : fourCells 2 20567 50 7 = fast56Blocks50 7 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast56Shell50Block8 : fourCells 2 20567 50 8 = fast56Blocks50 8 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast56Shell50Block9 : fourCells 2 20567 50 9 = fast56Blocks50 9 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast56Shell50Block10 : fourCells 2 20567 50 10 = fast56Blocks50 10 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast56Shell50Block11 : fourCells 2 20567 50 11 = fast56Blocks50 11 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast56Shell50 : weightedShellBall 2 20567 50 = fast56Shells 50 := by
  apply shell_from_blocks 2 20567 50 fast56Blocks50 _ _ (by decide +kernel) (by decide +kernel)
  intro b
  fin_cases b
  · exact fast56Shell50Block0
  · exact fast56Shell50Block1
  · exact fast56Shell50Block2
  · exact fast56Shell50Block3
  · exact fast56Shell50Block4
  · exact fast56Shell50Block5
  · exact fast56Shell50Block6
  · exact fast56Shell50Block7
  · exact fast56Shell50Block8
  · exact fast56Shell50Block9
  · exact fast56Shell50Block10
  · exact fast56Shell50Block11
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast56Shell51 : weightedShellBall 2 20567 51 = fast56Shells 51 := by decide +kernel

private def fast56Blocks52 : Fin 12 → Ball := ![⟨0,0,13203⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast56Shell52Block0 : fourCells 2 20567 52 0 = fast56Blocks52 0 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast56Shell52Block1 : fourCells 2 20567 52 1 = fast56Blocks52 1 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast56Shell52Block2 : fourCells 2 20567 52 2 = fast56Blocks52 2 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast56Shell52Block3 : fourCells 2 20567 52 3 = fast56Blocks52 3 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast56Shell52Block4 : fourCells 2 20567 52 4 = fast56Blocks52 4 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast56Shell52Block5 : fourCells 2 20567 52 5 = fast56Blocks52 5 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast56Shell52Block6 : fourCells 2 20567 52 6 = fast56Blocks52 6 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast56Shell52Block7 : fourCells 2 20567 52 7 = fast56Blocks52 7 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast56Shell52Block8 : fourCells 2 20567 52 8 = fast56Blocks52 8 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast56Shell52Block9 : fourCells 2 20567 52 9 = fast56Blocks52 9 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast56Shell52Block10 : fourCells 2 20567 52 10 = fast56Blocks52 10 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast56Shell52Block11 : fourCells 2 20567 52 11 = fast56Blocks52 11 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast56Shell52 : weightedShellBall 2 20567 52 = fast56Shells 52 := by
  apply shell_from_blocks 2 20567 52 fast56Blocks52 _ _ (by decide +kernel) (by decide +kernel)
  intro b
  fin_cases b
  · exact fast56Shell52Block0
  · exact fast56Shell52Block1
  · exact fast56Shell52Block2
  · exact fast56Shell52Block3
  · exact fast56Shell52Block4
  · exact fast56Shell52Block5
  · exact fast56Shell52Block6
  · exact fast56Shell52Block7
  · exact fast56Shell52Block8
  · exact fast56Shell52Block9
  · exact fast56Shell52Block10
  · exact fast56Shell52Block11

private def fast56Blocks53 : Fin 12 → Ball := ![⟨0,0,15948⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast56Shell53Block0 : fourCells 2 20567 53 0 = fast56Blocks53 0 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast56Shell53Block1 : fourCells 2 20567 53 1 = fast56Blocks53 1 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast56Shell53Block2 : fourCells 2 20567 53 2 = fast56Blocks53 2 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast56Shell53Block3 : fourCells 2 20567 53 3 = fast56Blocks53 3 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast56Shell53Block4 : fourCells 2 20567 53 4 = fast56Blocks53 4 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast56Shell53Block5 : fourCells 2 20567 53 5 = fast56Blocks53 5 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast56Shell53Block6 : fourCells 2 20567 53 6 = fast56Blocks53 6 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast56Shell53Block7 : fourCells 2 20567 53 7 = fast56Blocks53 7 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast56Shell53Block8 : fourCells 2 20567 53 8 = fast56Blocks53 8 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast56Shell53Block9 : fourCells 2 20567 53 9 = fast56Blocks53 9 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast56Shell53Block10 : fourCells 2 20567 53 10 = fast56Blocks53 10 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast56Shell53Block11 : fourCells 2 20567 53 11 = fast56Blocks53 11 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast56Shell53 : weightedShellBall 2 20567 53 = fast56Shells 53 := by
  apply shell_from_blocks 2 20567 53 fast56Blocks53 _ _ (by decide +kernel) (by decide +kernel)
  intro b
  fin_cases b
  · exact fast56Shell53Block0
  · exact fast56Shell53Block1
  · exact fast56Shell53Block2
  · exact fast56Shell53Block3
  · exact fast56Shell53Block4
  · exact fast56Shell53Block5
  · exact fast56Shell53Block6
  · exact fast56Shell53Block7
  · exact fast56Shell53Block8
  · exact fast56Shell53Block9
  · exact fast56Shell53Block10
  · exact fast56Shell53Block11
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast56Shell54 : weightedShellBall 2 20567 54 = fast56Shells 54 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast56Shell55 : weightedShellBall 2 20567 55 = fast56Shells 55 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast56Shell56 : weightedShellBall 2 20567 56 = fast56Shells 56 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast56Shell57 : weightedShellBall 2 20567 57 = fast56Shells 57 := by decide +kernel

private def fast56Blocks58 : Fin 12 → Ball := ![⟨0,0,17501⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast56Shell58Block0 : fourCells 2 20567 58 0 = fast56Blocks58 0 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast56Shell58Block1 : fourCells 2 20567 58 1 = fast56Blocks58 1 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast56Shell58Block2 : fourCells 2 20567 58 2 = fast56Blocks58 2 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast56Shell58Block3 : fourCells 2 20567 58 3 = fast56Blocks58 3 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast56Shell58Block4 : fourCells 2 20567 58 4 = fast56Blocks58 4 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast56Shell58Block5 : fourCells 2 20567 58 5 = fast56Blocks58 5 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast56Shell58Block6 : fourCells 2 20567 58 6 = fast56Blocks58 6 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast56Shell58Block7 : fourCells 2 20567 58 7 = fast56Blocks58 7 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast56Shell58Block8 : fourCells 2 20567 58 8 = fast56Blocks58 8 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast56Shell58Block9 : fourCells 2 20567 58 9 = fast56Blocks58 9 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast56Shell58Block10 : fourCells 2 20567 58 10 = fast56Blocks58 10 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast56Shell58Block11 : fourCells 2 20567 58 11 = fast56Blocks58 11 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast56Shell58 : weightedShellBall 2 20567 58 = fast56Shells 58 := by
  apply shell_from_blocks 2 20567 58 fast56Blocks58 _ _ (by decide +kernel) (by decide +kernel)
  intro b
  fin_cases b
  · exact fast56Shell58Block0
  · exact fast56Shell58Block1
  · exact fast56Shell58Block2
  · exact fast56Shell58Block3
  · exact fast56Shell58Block4
  · exact fast56Shell58Block5
  · exact fast56Shell58Block6
  · exact fast56Shell58Block7
  · exact fast56Shell58Block8
  · exact fast56Shell58Block9
  · exact fast56Shell58Block10
  · exact fast56Shell58Block11
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast56Shell59 : weightedShellBall 2 20567 59 = fast56Shells 59 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast56Shell60 : weightedShellBall 2 20567 60 = fast56Shells 60 := by decide +kernel


end A263979EndpointRuntime
namespace A263979EndpointRuntime



set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast56Shells_correct : ∀ n : Fin 61, weightedShellBall 2 20567 n.val = fast56Shells n := by
  intro n
  fin_cases n
  · exact fast56Shell0
  · exact fast56Shell1
  · exact fast56Shell2
  · exact fast56Shell3
  · exact fast56Shell4
  · exact fast56Shell5
  · exact fast56Shell6
  · exact fast56Shell7
  · exact fast56Shell8
  · exact fast56Shell9
  · exact fast56Shell10
  · exact fast56Shell11
  · exact fast56Shell12
  · exact fast56Shell13
  · exact fast56Shell14
  · exact fast56Shell15
  · exact fast56Shell16
  · exact fast56Shell17
  · exact fast56Shell18
  · exact fast56Shell19
  · exact fast56Shell20
  · exact fast56Shell21
  · exact fast56Shell22
  · exact fast56Shell23
  · exact fast56Shell24
  · exact fast56Shell25
  · exact fast56Shell26
  · exact fast56Shell27
  · exact fast56Shell28
  · exact fast56Shell29
  · exact fast56Shell30
  · exact fast56Shell31
  · exact fast56Shell32
  · exact fast56Shell33
  · exact fast56Shell34
  · exact fast56Shell35
  · exact fast56Shell36
  · exact fast56Shell37
  · exact fast56Shell38
  · exact fast56Shell39
  · exact fast56Shell40
  · exact fast56Shell41
  · exact fast56Shell42
  · exact fast56Shell43
  · exact fast56Shell44
  · exact fast56Shell45
  · exact fast56Shell46
  · exact fast56Shell47
  · exact fast56Shell48
  · exact fast56Shell49
  · exact fast56Shell50
  · exact fast56Shell51
  · exact fast56Shell52
  · exact fast56Shell53
  · exact fast56Shell54
  · exact fast56Shell55
  · exact fast56Shell56
  · exact fast56Shell57
  · exact fast56Shell58
  · exact fast56Shell59
  · exact fast56Shell60

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private def endpointCert56 : endpointGuard 2 8 false := by
  have h := endpointSum_eq_table 2 20567 fast56Shells fast56Shells_correct
  unfold endpointGuard
  rw [show endpointMilli 2 8 false = 20567 by decide, h]
  decide +kernel

end A263979EndpointRuntime
namespace A263979EndpointRuntime

def fast57Shells : Fin 61 → Ball := ![⟨0,0,0⟩,⟨-2304886619347376588672202189551674887315578011526696448927614456,13880702626809561443600312414259668014123758358249067527893445352,97490529168344⟩,⟨465658155639169360382174438878900780624400060034718610806301696,-39766036906436251452647973745699260668726083438112025136131487488,66077555394560⟩,⟨0,0,0⟩,⟨1372321828005870512700997584763021894161057478374047076394958848,4393975440656547686291240774255276975681867073093782085154553856,45904708222976⟩,⟨467404803543164661632102265158214708650029236769653901757045592,976567361196854169115131077555147934100800025390120270459571040,328259426444320⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨-539449862710816680412171439104962862551927597013211009777664,-556791628964683903407855594684813597471440449479260288057344,33220622024704⟩,⟨46862123128469717508493451079941566713349762350520467493872,41530716159995152632659713614152113913043895263293109079272,89183969111052⟩,⟨-5586063298665680798688833898655276507994963135375625232896,-4342243509603481827795877042242798655027791088272865824768,232673354959360⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨1829467132347346955962296747052800815114486192511250792,1042484472065069740040865777230394897367534009691049288,2017616276801496⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨310922796373243304070463567025686016506054068666368,140149264935807975378166924976554224442336700530688,25299706183680⟩,⟨-36147355887455008644123429366181732188370587099536,-15236305399822575734620129136864479653913276620600,101277783553352⟩,⟨-1073064524132097302345176494589190891921147477760,-424776709766255767358378263143899877678935554560,68514768221184⟩,⟨0,0,0⟩,⟨5193339895743966974112276409644632664852922368,1833029159732486875783708542941043329992982528,176546226110464⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨2053509535292189237095544234950287760308,570558646850659802665583253844645503192,1399633185257856⟩,⟨-122728808085501831950908152866237871616,-32709051663771962243942935011910892544,1460069694684160⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨-3503640102991527350967165494914288,-832024689867235958514608696686576,641864468888336⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨-1592653319810648353370326171648,-341067373858198807071585992704,20903605829632⟩,⟨0,0,0⟩,⟨7905503476029569533549418496,1588952590170210209145005056,82960793696256⟩,⟨0,0,0⟩,⟨10040673948053954864873472,1901310041530583062659072,57780510326784⟩,⟨-397814331065609319218320,-73212065525932013244792,44487011980600⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨-89362860770982887424,-15166578404341317632,155527791247360⟩,⟨-1397526832707539184,-231192139692924928,82893022220568⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨20087219850768,4197329521056,520468860610944⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,865634101550540⟩,⟨0,0,1297355790582528⟩,⟨0,0,0⟩,⟨0,0,1495600540155904⟩,⟨0,0,2772739861050968⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,777098916996096⟩,⟨0,0,0⟩,⟨0,0,0⟩]

end A263979EndpointRuntime
namespace A263979EndpointRuntime



set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast57Shell0 : weightedShellBall 2 20568 0 = fast57Shells 0 := by decide +kernel

private def fast57Blocks1 : Fin 12 → Ball := ![⟨8102762983387916619078168410491336100667389444105542263001297225,9093266839291709205942191439540382888388266714520767200132207136,3969⟩,⟨5260567792584888752298311193287238800537067148030643988105891452,-3783745069440897605924104299339995699274626819616083277021654579,5855⟩,⟨-17678988662263408225927595406622061069032954443455279225182094642,5742244045432848097413291008740804290266613290661675313060537154,12888⟩,⟨3886069949234843685005583052123901661631156658497608870504577772,-5284620329439348230111084368626303912183491372350872916560070396,6976⟩,⟨-199078688794167789883272191860046795590238012537585937623380168,-2305024324923200336480715170411375155476963604182462261699894915,90740⟩,⟨51942461835873716998081242014832945500086803167955571358584205,8273575819284911194699208365321582009764849787774514994945789,431919⟩,⟨502505908483465291274651809568517241445852222123165251877928,-219099314178805025913142739076112935696160338173242499316842,11427363⟩,⟨3268514008855351174624406624927828096449072871061182716,19275905670521928172792281834671662157471501113410549515,56799372⟩,⟨211621116084276558940216822709607825921772002135906,267453369772813095618894309305941824487864724268578,3196925246⟩,⟨-36949816034058762537966326584885649163804,12442147256802859947008867918473564921162,15247951350⟩,⟨-1665770847690861092565062812204,1590896157582915734099866868736,4340066238536⟩,⟨0,0,20014052397872⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast57Shell1Block0 : fourCells 2 20568 1 0 = fast57Blocks1 0 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast57Shell1Block1 : fourCells 2 20568 1 1 = fast57Blocks1 1 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast57Shell1Block2 : fourCells 2 20568 1 2 = fast57Blocks1 2 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast57Shell1Block3 : fourCells 2 20568 1 3 = fast57Blocks1 3 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast57Shell1Block4 : fourCells 2 20568 1 4 = fast57Blocks1 4 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast57Shell1Block5 : fourCells 2 20568 1 5 = fast57Blocks1 5 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast57Shell1Block6 : fourCells 2 20568 1 6 = fast57Blocks1 6 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast57Shell1Block7 : fourCells 2 20568 1 7 = fast57Blocks1 7 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast57Shell1Block8 : fourCells 2 20568 1 8 = fast57Blocks1 8 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast57Shell1Block9 : fourCells 2 20568 1 9 = fast57Blocks1 9 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast57Shell1Block10 : fourCells 2 20568 1 10 = fast57Blocks1 10 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast57Shell1Block11 : fourCells 2 20568 1 11 = fast57Blocks1 11 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast57Shell1 : weightedShellBall 2 20568 1 = fast57Shells 1 := by
  apply shell_from_blocks 2 20568 1 fast57Blocks1 _ _ (by decide +kernel) (by decide +kernel)
  intro b
  fin_cases b
  · exact fast57Shell1Block0
  · exact fast57Shell1Block1
  · exact fast57Shell1Block2
  · exact fast57Shell1Block3
  · exact fast57Shell1Block4
  · exact fast57Shell1Block5
  · exact fast57Shell1Block6
  · exact fast57Shell1Block7
  · exact fast57Shell1Block8
  · exact fast57Shell1Block9
  · exact fast57Shell1Block10
  · exact fast57Shell1Block11


end A263979EndpointRuntime
namespace A263979EndpointRuntime



private def fast57Blocks2 : Fin 12 → Ball := ![⟨86274116873922848588625251960768960460123781263008368584306212,186371972040937039739051789530259807520734749231470844985233798,157⟩,⟨-63088978140584954991995394599765621146876392768650943710713786,-35669510801702461358821823868306766579814010078147366615574081,143⟩,⟨-25023402459878937750827444043208069584577132409107065873261849,5219537373922886413779215906239868249712200366690689850814353,1170⟩,⟨22351612389540373460640511811267943341722978579296980804087,-580693063114795689857339919356315902250171092939034372434642,5274⟩,⟨-3065263464314487218466095336088353970488300445453067328560,-5223823032400009324338725088268246549816157288861144686728,133932⟩,⟨207147657754525076407524237118038022958997141064480620,-61240988190001194089040617920209685069088078700930202,638657⟩,⟨2655199437281806367156140554947815305607796592939,-2673667920550335392768797701278901924908953151260,35008731⟩,⟨185149967431603485863645542680403499681,388944822782485357695566193561964198211,165331138⟩,⟨19645565612082259748248158540,16177931579565158251174544174,47124020454⟩,⟨0,0,210790311104⟩,⟨0,0,0⟩,⟨0,0,0⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast57Shell2Block0 : fourCells 2 20568 2 0 = fast57Blocks2 0 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast57Shell2Block1 : fourCells 2 20568 2 1 = fast57Blocks2 1 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast57Shell2Block2 : fourCells 2 20568 2 2 = fast57Blocks2 2 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast57Shell2Block3 : fourCells 2 20568 2 3 = fast57Blocks2 3 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast57Shell2Block4 : fourCells 2 20568 2 4 = fast57Blocks2 4 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast57Shell2Block5 : fourCells 2 20568 2 5 = fast57Blocks2 5 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast57Shell2Block6 : fourCells 2 20568 2 6 = fast57Blocks2 6 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast57Shell2Block7 : fourCells 2 20568 2 7 = fast57Blocks2 7 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast57Shell2Block8 : fourCells 2 20568 2 8 = fast57Blocks2 8 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast57Shell2Block9 : fourCells 2 20568 2 9 = fast57Blocks2 9 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast57Shell2Block10 : fourCells 2 20568 2 10 = fast57Blocks2 10 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast57Shell2Block11 : fourCells 2 20568 2 11 = fast57Blocks2 11 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast57Shell2 : weightedShellBall 2 20568 2 = fast57Shells 2 := by
  apply shell_from_blocks 2 20568 2 fast57Blocks2 _ _ (by decide +kernel) (by decide +kernel)
  intro b
  fin_cases b
  · exact fast57Shell2Block0
  · exact fast57Shell2Block1
  · exact fast57Shell2Block2
  · exact fast57Shell2Block3
  · exact fast57Shell2Block4
  · exact fast57Shell2Block5
  · exact fast57Shell2Block6
  · exact fast57Shell2Block7
  · exact fast57Shell2Block8
  · exact fast57Shell2Block9
  · exact fast57Shell2Block10
  · exact fast57Shell2Block11
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast57Shell3 : weightedShellBall 2 20568 3 = fast57Shells 3 := by decide +kernel


end A263979EndpointRuntime
namespace A263979EndpointRuntime



private def fast57Blocks4 : Fin 12 → Ball := ![⟨90212651533521352266248228335287432851226634176058602663940,267626900931637547167505132342677032982727195840817352546661,79⟩,⟨-6399506169873140275859695077052735917429162707710495896929,519573890425700407333385591721160604054320570399388637176,127⟩,⟨-53267221380865976252459610464755280046901109614522167021,40504948805854582880005572858690980964634693886790038060,1676⟩,⟨-944610586965500904310638385752540443265110078723068,-2191708505801371695954405265366085630750477160478163,7744⟩,⟨-32826388666195015176794056399042192914818157313,-25605737982420601486630947781648144995055409979,409618⟩,⟨4022794928747092270045861237561255833,-2543288322943842626115738301653988202,1857192⟩,⟨151595209975095844710277180,-236813482549373320500874694,515991130⟩,⟨0,0,2283533473⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast57Shell4Block0 : fourCells 2 20568 4 0 = fast57Blocks4 0 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast57Shell4Block1 : fourCells 2 20568 4 1 = fast57Blocks4 1 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast57Shell4Block2 : fourCells 2 20568 4 2 = fast57Blocks4 2 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast57Shell4Block3 : fourCells 2 20568 4 3 = fast57Blocks4 3 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast57Shell4Block4 : fourCells 2 20568 4 4 = fast57Blocks4 4 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast57Shell4Block5 : fourCells 2 20568 4 5 = fast57Blocks4 5 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast57Shell4Block6 : fourCells 2 20568 4 6 = fast57Blocks4 6 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast57Shell4Block7 : fourCells 2 20568 4 7 = fast57Blocks4 7 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast57Shell4Block8 : fourCells 2 20568 4 8 = fast57Blocks4 8 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast57Shell4Block9 : fourCells 2 20568 4 9 = fast57Blocks4 9 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast57Shell4Block10 : fourCells 2 20568 4 10 = fast57Blocks4 10 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast57Shell4Block11 : fourCells 2 20568 4 11 = fast57Blocks4 11 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast57Shell4 : weightedShellBall 2 20568 4 = fast57Shells 4 := by
  apply shell_from_blocks 2 20568 4 fast57Blocks4 _ _ (by decide +kernel) (by decide +kernel)
  intro b
  fin_cases b
  · exact fast57Shell4Block0
  · exact fast57Shell4Block1
  · exact fast57Shell4Block2
  · exact fast57Shell4Block3
  · exact fast57Shell4Block4
  · exact fast57Shell4Block5
  · exact fast57Shell4Block6
  · exact fast57Shell4Block7
  · exact fast57Shell4Block8
  · exact fast57Shell4Block9
  · exact fast57Shell4Block10
  · exact fast57Shell4Block11


end A263979EndpointRuntime
namespace A263979EndpointRuntime



private def fast57Blocks5 : Fin 12 → Ball := ![⟨5021314839134481409969909959008753003339440634149203173327,10374038940945900223174575719869280422879202861594722307987,80⟩,⟨-50117673647025666836514425849078516964457395591246746266,12248066904807331733638226779870423376758864771085229549,134⟩,⟨-74861070888433818149816270342751799315630021801900248,75635833493054037291617739435274485955226943824324906,2125⟩,⟨-77625434306079710465389829615305057737273602223,-137295827873193739204929467264128786918007283672,9800⟩,⟨-98100054873560840198040654165723633784104,-64030587610552253257815958506253266368253,772571⟩,⟨20148406349553802506487360653,-14412690088781852856349118519,3437861⟩,⟨1370335966317344,-2357289238411538,2186255253⟩,⟨0,0,1300752356⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast57Shell5Block0 : fourCells 2 20568 5 0 = fast57Blocks5 0 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast57Shell5Block1 : fourCells 2 20568 5 1 = fast57Blocks5 1 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast57Shell5Block2 : fourCells 2 20568 5 2 = fast57Blocks5 2 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast57Shell5Block3 : fourCells 2 20568 5 3 = fast57Blocks5 3 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast57Shell5Block4 : fourCells 2 20568 5 4 = fast57Blocks5 4 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast57Shell5Block5 : fourCells 2 20568 5 5 = fast57Blocks5 5 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast57Shell5Block6 : fourCells 2 20568 5 6 = fast57Blocks5 6 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast57Shell5Block7 : fourCells 2 20568 5 7 = fast57Blocks5 7 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast57Shell5Block8 : fourCells 2 20568 5 8 = fast57Blocks5 8 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast57Shell5Block9 : fourCells 2 20568 5 9 = fast57Blocks5 9 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast57Shell5Block10 : fourCells 2 20568 5 10 = fast57Blocks5 10 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast57Shell5Block11 : fourCells 2 20568 5 11 = fast57Blocks5 11 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast57Shell5 : weightedShellBall 2 20568 5 = fast57Shells 5 := by
  apply shell_from_blocks 2 20568 5 fast57Blocks5 _ _ (by decide +kernel) (by decide +kernel)
  intro b
  fin_cases b
  · exact fast57Shell5Block0
  · exact fast57Shell5Block1
  · exact fast57Shell5Block2
  · exact fast57Shell5Block3
  · exact fast57Shell5Block4
  · exact fast57Shell5Block5
  · exact fast57Shell5Block6
  · exact fast57Shell5Block7
  · exact fast57Shell5Block8
  · exact fast57Shell5Block9
  · exact fast57Shell5Block10
  · exact fast57Shell5Block11
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast57Shell6 : weightedShellBall 2 20568 6 = fast57Shells 6 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast57Shell7 : weightedShellBall 2 20568 7 = fast57Shells 7 := by decide +kernel


end A263979EndpointRuntime
namespace A263979EndpointRuntime



private def fast57Blocks8 : Fin 12 → Ball := ![⟨514482277791078019792328223420225003102325347983477714,530984627124553437604058192614657089294961662295364933,87⟩,⟨-22798497237420480510607683250653880434821479243001,13248615243481003494914525846658838398397480846609,158⟩,⟨-237657089058882882403226875162489189457974514,393820390438826136320369277294511973094726491,4885⟩,⟨-33197261650344278220814201263474993,-40779654412267762913131480954106830,22308⟩,⟨-2797438552584407307966967,-1351084017959727752192409,6029670⟩,⟨0,0,25624546⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast57Shell8Block0 : fourCells 2 20568 8 0 = fast57Blocks8 0 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast57Shell8Block1 : fourCells 2 20568 8 1 = fast57Blocks8 1 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast57Shell8Block2 : fourCells 2 20568 8 2 = fast57Blocks8 2 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast57Shell8Block3 : fourCells 2 20568 8 3 = fast57Blocks8 3 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast57Shell8Block4 : fourCells 2 20568 8 4 = fast57Blocks8 4 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast57Shell8Block5 : fourCells 2 20568 8 5 = fast57Blocks8 5 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast57Shell8Block6 : fourCells 2 20568 8 6 = fast57Blocks8 6 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast57Shell8Block7 : fourCells 2 20568 8 7 = fast57Blocks8 7 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast57Shell8Block8 : fourCells 2 20568 8 8 = fast57Blocks8 8 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast57Shell8Block9 : fourCells 2 20568 8 9 = fast57Blocks8 9 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast57Shell8Block10 : fourCells 2 20568 8 10 = fast57Blocks8 10 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast57Shell8Block11 : fourCells 2 20568 8 11 = fast57Blocks8 11 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast57Shell8 : weightedShellBall 2 20568 8 = fast57Shells 8 := by
  apply shell_from_blocks 2 20568 8 fast57Blocks8 _ _ (by decide +kernel) (by decide +kernel)
  intro b
  fin_cases b
  · exact fast57Shell8Block0
  · exact fast57Shell8Block1
  · exact fast57Shell8Block2
  · exact fast57Shell8Block3
  · exact fast57Shell8Block4
  · exact fast57Shell8Block5
  · exact fast57Shell8Block6
  · exact fast57Shell8Block7
  · exact fast57Shell8Block8
  · exact fast57Shell8Block9
  · exact fast57Shell8Block10
  · exact fast57Shell8Block11

private def fast57Blocks9 : Fin 12 → Ball := ![⟨22045016040681451301594562026386863189871796438909177,19536724316021544492388746758075518437022931359988598,90⟩,⟨-177982812821114983662463620796654050928664772320,118042095366160509979714484496866578098263185193,180⟩,⟨-365672422485292347034519845106623676910615,675106067991159400099771158638599867894936,6636⟩,⟨-2472625089506782259544267082914,-2847794043287941768555538426057,30164⟩,⟨-8754784884013090980,-3974019118202477972,12344081⟩,⟨0,0,29572692⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast57Shell9Block0 : fourCells 2 20568 9 0 = fast57Blocks9 0 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast57Shell9Block1 : fourCells 2 20568 9 1 = fast57Blocks9 1 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast57Shell9Block2 : fourCells 2 20568 9 2 = fast57Blocks9 2 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast57Shell9Block3 : fourCells 2 20568 9 3 = fast57Blocks9 3 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast57Shell9Block4 : fourCells 2 20568 9 4 = fast57Blocks9 4 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast57Shell9Block5 : fourCells 2 20568 9 5 = fast57Blocks9 5 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast57Shell9Block6 : fourCells 2 20568 9 6 = fast57Blocks9 6 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast57Shell9Block7 : fourCells 2 20568 9 7 = fast57Blocks9 7 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast57Shell9Block8 : fourCells 2 20568 9 8 = fast57Blocks9 8 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast57Shell9Block9 : fourCells 2 20568 9 9 = fast57Blocks9 9 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast57Shell9Block10 : fourCells 2 20568 9 10 = fast57Blocks9 10 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast57Shell9Block11 : fourCells 2 20568 9 11 = fast57Blocks9 11 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast57Shell9 : weightedShellBall 2 20568 9 = fast57Shells 9 := by
  apply shell_from_blocks 2 20568 9 fast57Blocks9 _ _ (by decide +kernel) (by decide +kernel)
  intro b
  fin_cases b
  · exact fast57Shell9Block0
  · exact fast57Shell9Block1
  · exact fast57Shell9Block2
  · exact fast57Shell9Block3
  · exact fast57Shell9Block4
  · exact fast57Shell9Block5
  · exact fast57Shell9Block6
  · exact fast57Shell9Block7
  · exact fast57Shell9Block8
  · exact fast57Shell9Block9
  · exact fast57Shell9Block10
  · exact fast57Shell9Block11


end A263979EndpointRuntime
namespace A263979EndpointRuntime



private def fast57Blocks10 : Fin 12 → Ball := ![⟨928298849648538126633478438710610160807242692435816,721597228066817071789061732948742997557041538022992,93⟩,⟨-1403871873047171040954056090035189962672851148,1032350154044376577167322855318578168140593811,184⟩,⟨-573204201726953013700962035890120198466,1160462572881028489617538514155338779271,9107⟩,⟨-184639110073987006073833625,-202042040654850050689666246,41193⟩,⟨-27663637193816,-11927748194140,25538946⟩,⟨0,0,13076362⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast57Shell10Block0 : fourCells 2 20568 10 0 = fast57Blocks10 0 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast57Shell10Block1 : fourCells 2 20568 10 1 = fast57Blocks10 1 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast57Shell10Block2 : fourCells 2 20568 10 2 = fast57Blocks10 2 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast57Shell10Block3 : fourCells 2 20568 10 3 = fast57Blocks10 3 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast57Shell10Block4 : fourCells 2 20568 10 4 = fast57Blocks10 4 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast57Shell10Block5 : fourCells 2 20568 10 5 = fast57Blocks10 5 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast57Shell10Block6 : fourCells 2 20568 10 6 = fast57Blocks10 6 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast57Shell10Block7 : fourCells 2 20568 10 7 = fast57Blocks10 7 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast57Shell10Block8 : fourCells 2 20568 10 8 = fast57Blocks10 8 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast57Shell10Block9 : fourCells 2 20568 10 9 = fast57Blocks10 9 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast57Shell10Block10 : fourCells 2 20568 10 10 = fast57Blocks10 10 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast57Shell10Block11 : fourCells 2 20568 10 11 = fast57Blocks10 11 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast57Shell10 : weightedShellBall 2 20568 10 = fast57Shells 10 := by
  apply shell_from_blocks 2 20568 10 fast57Blocks10 _ _ (by decide +kernel) (by decide +kernel)
  intro b
  fin_cases b
  · exact fast57Shell10Block0
  · exact fast57Shell10Block1
  · exact fast57Shell10Block2
  · exact fast57Shell10Block3
  · exact fast57Shell10Block4
  · exact fast57Shell10Block5
  · exact fast57Shell10Block6
  · exact fast57Shell10Block7
  · exact fast57Shell10Block8
  · exact fast57Shell10Block9
  · exact fast57Shell10Block10
  · exact fast57Shell10Block11
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast57Shell11 : weightedShellBall 2 20568 11 = fast57Shells 11 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast57Shell12 : weightedShellBall 2 20568 12 = fast57Shells 12 := by decide +kernel

private def fast57Blocks13 : Fin 12 → Ball := ![⟨66176837831311951330030318098379053586920115486,37709518067166531274985503193121777389511460939,109⟩,⟨-728320530108214207041754622119740320756,661235434280301750082017109947641478484,242⟩,⟨-2409709444484026070300695260532,6034096083174972576633604934024,24680⟩,⟨-78564411351809,-77350752568726,109715⟩,⟨0,0,72847961⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast57Shell13Block0 : fourCells 2 20568 13 0 = fast57Blocks13 0 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast57Shell13Block1 : fourCells 2 20568 13 1 = fast57Blocks13 1 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast57Shell13Block2 : fourCells 2 20568 13 2 = fast57Blocks13 2 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast57Shell13Block3 : fourCells 2 20568 13 3 = fast57Blocks13 3 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast57Shell13Block4 : fourCells 2 20568 13 4 = fast57Blocks13 4 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast57Shell13Block5 : fourCells 2 20568 13 5 = fast57Blocks13 5 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast57Shell13Block6 : fourCells 2 20568 13 6 = fast57Blocks13 6 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast57Shell13Block7 : fourCells 2 20568 13 7 = fast57Blocks13 7 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast57Shell13Block8 : fourCells 2 20568 13 8 = fast57Blocks13 8 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast57Shell13Block9 : fourCells 2 20568 13 9 = fast57Blocks13 9 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast57Shell13Block10 : fourCells 2 20568 13 10 = fast57Blocks13 10 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast57Shell13Block11 : fourCells 2 20568 13 11 = fast57Blocks13 11 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast57Shell13 : weightedShellBall 2 20568 13 = fast57Shells 13 := by
  apply shell_from_blocks 2 20568 13 fast57Blocks13 _ _ (by decide +kernel) (by decide +kernel)
  intro b
  fin_cases b
  · exact fast57Shell13Block0
  · exact fast57Shell13Block1
  · exact fast57Shell13Block2
  · exact fast57Shell13Block3
  · exact fast57Shell13Block4
  · exact fast57Shell13Block5
  · exact fast57Shell13Block6
  · exact fast57Shell13Block7
  · exact fast57Shell13Block8
  · exact fast57Shell13Block9
  · exact fast57Shell13Block10
  · exact fast57Shell13Block11
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast57Shell14 : weightedShellBall 2 20568 14 = fast57Shells 14 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast57Shell15 : weightedShellBall 2 20568 15 = fast57Shells 15 := by decide +kernel


end A263979EndpointRuntime
namespace A263979EndpointRuntime



private def fast57Blocks16 : Fin 12 → Ball := ![⟨4633110708003192945140882911254558865856388,2088386787589863187774771568476861535856528,135⟩,⟨-403623027354598362029770870242633,417872651353545773230659387195234,338⟩,⟨-11136887275302209264368,32466619358400628568255,70217⟩,⟨0,0,306305⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast57Shell16Block0 : fourCells 2 20568 16 0 = fast57Blocks16 0 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast57Shell16Block1 : fourCells 2 20568 16 1 = fast57Blocks16 1 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast57Shell16Block2 : fourCells 2 20568 16 2 = fast57Blocks16 2 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast57Shell16Block3 : fourCells 2 20568 16 3 = fast57Blocks16 3 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast57Shell16Block4 : fourCells 2 20568 16 4 = fast57Blocks16 4 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast57Shell16Block5 : fourCells 2 20568 16 5 = fast57Blocks16 5 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast57Shell16Block6 : fourCells 2 20568 16 6 = fast57Blocks16 6 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast57Shell16Block7 : fourCells 2 20568 16 7 = fast57Blocks16 7 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast57Shell16Block8 : fourCells 2 20568 16 8 = fast57Blocks16 8 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast57Shell16Block9 : fourCells 2 20568 16 9 = fast57Blocks16 9 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast57Shell16Block10 : fourCells 2 20568 16 10 = fast57Blocks16 10 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast57Shell16Block11 : fourCells 2 20568 16 11 = fast57Blocks16 11 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast57Shell16 : weightedShellBall 2 20568 16 = fast57Shells 16 := by
  apply shell_from_blocks 2 20568 16 fast57Blocks16 _ _ (by decide +kernel) (by decide +kernel)
  intro b
  fin_cases b
  · exact fast57Shell16Block0
  · exact fast57Shell16Block1
  · exact fast57Shell16Block2
  · exact fast57Shell16Block3
  · exact fast57Shell16Block4
  · exact fast57Shell16Block5
  · exact fast57Shell16Block6
  · exact fast57Shell16Block7
  · exact fast57Shell16Block8
  · exact fast57Shell16Block9
  · exact fast57Shell16Block10
  · exact fast57Shell16Block11

private def fast57Blocks17 : Fin 12 → Ball := ![⟨191073722618054088301913705958696908992417,80538604277807187322585418284982074168065,146⟩,⟨-3352897850776986661967012905751,3590026771043688402142954161399,381⟩,⟨-18837933669503850748,57260246677200848961,100254⟩,⟨0,0,434570⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast57Shell17Block0 : fourCells 2 20568 17 0 = fast57Blocks17 0 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast57Shell17Block1 : fourCells 2 20568 17 1 = fast57Blocks17 1 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast57Shell17Block2 : fourCells 2 20568 17 2 = fast57Blocks17 2 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast57Shell17Block3 : fourCells 2 20568 17 3 = fast57Blocks17 3 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast57Shell17Block4 : fourCells 2 20568 17 4 = fast57Blocks17 4 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast57Shell17Block5 : fourCells 2 20568 17 5 = fast57Blocks17 5 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast57Shell17Block6 : fourCells 2 20568 17 6 = fast57Blocks17 6 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast57Shell17Block7 : fourCells 2 20568 17 7 = fast57Blocks17 7 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast57Shell17Block8 : fourCells 2 20568 17 8 = fast57Blocks17 8 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast57Shell17Block9 : fourCells 2 20568 17 9 = fast57Blocks17 9 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast57Shell17Block10 : fourCells 2 20568 17 10 = fast57Blocks17 10 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast57Shell17Block11 : fourCells 2 20568 17 11 = fast57Blocks17 11 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast57Shell17 : weightedShellBall 2 20568 17 = fast57Shells 17 := by
  apply shell_from_blocks 2 20568 17 fast57Blocks17 _ _ (by decide +kernel) (by decide +kernel)
  intro b
  fin_cases b
  · exact fast57Shell17Block0
  · exact fast57Shell17Block1
  · exact fast57Shell17Block2
  · exact fast57Shell17Block3
  · exact fast57Shell17Block4
  · exact fast57Shell17Block5
  · exact fast57Shell17Block6
  · exact fast57Shell17Block7
  · exact fast57Shell17Block8
  · exact fast57Shell17Block9
  · exact fast57Shell17Block10
  · exact fast57Shell17Block11

private def fast57Blocks18 : Fin 12 → Ball := ![⟨7887344592167101374801288718192118348997,3122235624477653289364630626524670134826,160⟩,⟨-27983227564130271288771923222,30874639876077693806804592287,435⟩,⟨-32064127032739840,101271713284516497,143581⟩,⟨0,0,359428⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast57Shell18Block0 : fourCells 2 20568 18 0 = fast57Blocks18 0 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast57Shell18Block1 : fourCells 2 20568 18 1 = fast57Blocks18 1 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast57Shell18Block2 : fourCells 2 20568 18 2 = fast57Blocks18 2 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast57Shell18Block3 : fourCells 2 20568 18 3 = fast57Blocks18 3 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast57Shell18Block4 : fourCells 2 20568 18 4 = fast57Blocks18 4 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast57Shell18Block5 : fourCells 2 20568 18 5 = fast57Blocks18 5 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast57Shell18Block6 : fourCells 2 20568 18 6 = fast57Blocks18 6 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast57Shell18Block7 : fourCells 2 20568 18 7 = fast57Blocks18 7 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast57Shell18Block8 : fourCells 2 20568 18 8 = fast57Blocks18 8 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast57Shell18Block9 : fourCells 2 20568 18 9 = fast57Blocks18 9 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast57Shell18Block10 : fourCells 2 20568 18 10 = fast57Blocks18 10 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast57Shell18Block11 : fourCells 2 20568 18 11 = fast57Blocks18 11 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast57Shell18 : weightedShellBall 2 20568 18 = fast57Shells 18 := by
  apply shell_from_blocks 2 20568 18 fast57Blocks18 _ _ (by decide +kernel) (by decide +kernel)
  intro b
  fin_cases b
  · exact fast57Shell18Block0
  · exact fast57Shell18Block1
  · exact fast57Shell18Block2
  · exact fast57Shell18Block3
  · exact fast57Shell18Block4
  · exact fast57Shell18Block5
  · exact fast57Shell18Block6
  · exact fast57Shell18Block7
  · exact fast57Shell18Block8
  · exact fast57Shell18Block9
  · exact fast57Shell18Block10
  · exact fast57Shell18Block11
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast57Shell19 : weightedShellBall 2 20568 19 = fast57Shells 19 := by decide +kernel


end A263979EndpointRuntime
namespace A263979EndpointRuntime



private def fast57Blocks20 : Fin 12 → Ball := ![⟨13484910746028167957021132496993556893,4759602704629655399875228623768490991,196⟩,⟨-1973187184388775173727026,2291535568189423555553281,570⟩,⟨-94411969675,319172442335,296896⟩,⟨0,0,160754⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast57Shell20Block0 : fourCells 2 20568 20 0 = fast57Blocks20 0 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast57Shell20Block1 : fourCells 2 20568 20 1 = fast57Blocks20 1 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast57Shell20Block2 : fourCells 2 20568 20 2 = fast57Blocks20 2 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast57Shell20Block3 : fourCells 2 20568 20 3 = fast57Blocks20 3 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast57Shell20Block4 : fourCells 2 20568 20 4 = fast57Blocks20 4 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast57Shell20Block5 : fourCells 2 20568 20 5 = fast57Blocks20 5 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast57Shell20Block6 : fourCells 2 20568 20 6 = fast57Blocks20 6 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast57Shell20Block7 : fourCells 2 20568 20 7 = fast57Blocks20 7 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast57Shell20Block8 : fourCells 2 20568 20 8 = fast57Blocks20 8 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast57Shell20Block9 : fourCells 2 20568 20 9 = fast57Blocks20 9 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast57Shell20Block10 : fourCells 2 20568 20 10 = fast57Blocks20 10 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast57Shell20Block11 : fourCells 2 20568 20 11 = fast57Blocks20 11 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast57Shell20 : weightedShellBall 2 20568 20 = fast57Shells 20 := by
  apply shell_from_blocks 2 20568 20 fast57Blocks20 _ _ (by decide +kernel) (by decide +kernel)
  intro b
  fin_cases b
  · exact fast57Shell20Block0
  · exact fast57Shell20Block1
  · exact fast57Shell20Block2
  · exact fast57Shell20Block3
  · exact fast57Shell20Block4
  · exact fast57Shell20Block5
  · exact fast57Shell20Block6
  · exact fast57Shell20Block7
  · exact fast57Shell20Block8
  · exact fast57Shell20Block9
  · exact fast57Shell20Block10
  · exact fast57Shell20Block11
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast57Shell21 : weightedShellBall 2 20568 21 = fast57Shells 21 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast57Shell22 : weightedShellBall 2 20568 22 = fast57Shells 22 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast57Shell23 : weightedShellBall 2 20568 23 = fast57Shells 23 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast57Shell24 : weightedShellBall 2 20568 24 = fast57Shells 24 := by decide +kernel

private def fast57Blocks25 : Fin 12 → Ball := ![⟨1664694169524219778391238504942,462527997294532033597213198868,361⟩,⟨-87091580166735,111029849107550,1203⟩,⟨0,0,1133060⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast57Shell25Block0 : fourCells 2 20568 25 0 = fast57Blocks25 0 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast57Shell25Block1 : fourCells 2 20568 25 1 = fast57Blocks25 1 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast57Shell25Block2 : fourCells 2 20568 25 2 = fast57Blocks25 2 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast57Shell25Block3 : fourCells 2 20568 25 3 = fast57Blocks25 3 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast57Shell25Block4 : fourCells 2 20568 25 4 = fast57Blocks25 4 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast57Shell25Block5 : fourCells 2 20568 25 5 = fast57Blocks25 5 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast57Shell25Block6 : fourCells 2 20568 25 6 = fast57Blocks25 6 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast57Shell25Block7 : fourCells 2 20568 25 7 = fast57Blocks25 7 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast57Shell25Block8 : fourCells 2 20568 25 8 = fast57Blocks25 8 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast57Shell25Block9 : fourCells 2 20568 25 9 = fast57Blocks25 9 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast57Shell25Block10 : fourCells 2 20568 25 10 = fast57Blocks25 10 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast57Shell25Block11 : fourCells 2 20568 25 11 = fast57Blocks25 11 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast57Shell25 : weightedShellBall 2 20568 25 = fast57Shells 25 := by
  apply shell_from_blocks 2 20568 25 fast57Blocks25 _ _ (by decide +kernel) (by decide +kernel)
  intro b
  fin_cases b
  · exact fast57Shell25Block0
  · exact fast57Shell25Block1
  · exact fast57Shell25Block2
  · exact fast57Shell25Block3
  · exact fast57Shell25Block4
  · exact fast57Shell25Block5
  · exact fast57Shell25Block6
  · exact fast57Shell25Block7
  · exact fast57Shell25Block8
  · exact fast57Shell25Block9
  · exact fast57Shell25Block10
  · exact fast57Shell25Block11

private def fast57Blocks26 : Fin 12 → Ball := ![⟨69366205370290423138210308058,18487124828882575020810183211,415⟩,⟨-745051560935,963703556771,1409⟩,⟨0,0,823406⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast57Shell26Block0 : fourCells 2 20568 26 0 = fast57Blocks26 0 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast57Shell26Block1 : fourCells 2 20568 26 1 = fast57Blocks26 1 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast57Shell26Block2 : fourCells 2 20568 26 2 = fast57Blocks26 2 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast57Shell26Block3 : fourCells 2 20568 26 3 = fast57Blocks26 3 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast57Shell26Block4 : fourCells 2 20568 26 4 = fast57Blocks26 4 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast57Shell26Block5 : fourCells 2 20568 26 5 = fast57Blocks26 5 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast57Shell26Block6 : fourCells 2 20568 26 6 = fast57Blocks26 6 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast57Shell26Block7 : fourCells 2 20568 26 7 = fast57Blocks26 7 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast57Shell26Block8 : fourCells 2 20568 26 8 = fast57Blocks26 8 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast57Shell26Block9 : fourCells 2 20568 26 9 = fast57Blocks26 9 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast57Shell26Block10 : fourCells 2 20568 26 10 = fast57Blocks26 10 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast57Shell26Block11 : fourCells 2 20568 26 11 = fast57Blocks26 11 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast57Shell26 : weightedShellBall 2 20568 26 = fast57Shells 26 := by
  apply shell_from_blocks 2 20568 26 fast57Blocks26 _ _ (by decide +kernel) (by decide +kernel)
  intro b
  fin_cases b
  · exact fast57Shell26Block0
  · exact fast57Shell26Block1
  · exact fast57Shell26Block2
  · exact fast57Shell26Block3
  · exact fast57Shell26Block4
  · exact fast57Shell26Block5
  · exact fast57Shell26Block6
  · exact fast57Shell26Block7
  · exact fast57Shell26Block8
  · exact fast57Shell26Block9
  · exact fast57Shell26Block10
  · exact fast57Shell26Block11
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast57Shell27 : weightedShellBall 2 20568 27 = fast57Shells 27 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast57Shell28 : weightedShellBall 2 20568 28 = fast57Shells 28 := by decide +kernel

private def fast57Blocks29 : Fin 12 → Ball := ![⟨5050226290951592758931552,1199299254481253309398144,651⟩,⟨-471918,633874,2299⟩,⟨0,0,922248⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast57Shell29Block0 : fourCells 2 20568 29 0 = fast57Blocks29 0 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast57Shell29Block1 : fourCells 2 20568 29 1 = fast57Blocks29 1 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast57Shell29Block2 : fourCells 2 20568 29 2 = fast57Blocks29 2 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast57Shell29Block3 : fourCells 2 20568 29 3 = fast57Blocks29 3 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast57Shell29Block4 : fourCells 2 20568 29 4 = fast57Blocks29 4 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast57Shell29Block5 : fourCells 2 20568 29 5 = fast57Blocks29 5 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast57Shell29Block6 : fourCells 2 20568 29 6 = fast57Blocks29 6 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast57Shell29Block7 : fourCells 2 20568 29 7 = fast57Blocks29 7 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast57Shell29Block8 : fourCells 2 20568 29 8 = fast57Blocks29 8 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast57Shell29Block9 : fourCells 2 20568 29 9 = fast57Blocks29 9 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast57Shell29Block10 : fourCells 2 20568 29 10 = fast57Blocks29 10 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast57Shell29Block11 : fourCells 2 20568 29 11 = fast57Blocks29 11 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast57Shell29 : weightedShellBall 2 20568 29 = fast57Shells 29 := by
  apply shell_from_blocks 2 20568 29 fast57Blocks29 _ _ (by decide +kernel) (by decide +kernel)
  intro b
  fin_cases b
  · exact fast57Shell29Block0
  · exact fast57Shell29Block1
  · exact fast57Shell29Block2
  · exact fast57Shell29Block3
  · exact fast57Shell29Block4
  · exact fast57Shell29Block5
  · exact fast57Shell29Block6
  · exact fast57Shell29Block7
  · exact fast57Shell29Block8
  · exact fast57Shell29Block9
  · exact fast57Shell29Block10
  · exact fast57Shell29Block11
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast57Shell30 : weightedShellBall 2 20568 30 = fast57Shells 30 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast57Shell31 : weightedShellBall 2 20568 31 = fast57Shells 31 := by decide +kernel


end A263979EndpointRuntime
namespace A263979EndpointRuntime



private def fast57Blocks32 : Fin 12 → Ball := ![⟨370818497568985529563,79410936184739416249,1056⟩,⟨0,0,3811⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast57Shell32Block0 : fourCells 2 20568 32 0 = fast57Blocks32 0 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast57Shell32Block1 : fourCells 2 20568 32 1 = fast57Blocks32 1 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast57Shell32Block2 : fourCells 2 20568 32 2 = fast57Blocks32 2 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast57Shell32Block3 : fourCells 2 20568 32 3 = fast57Blocks32 3 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast57Shell32Block4 : fourCells 2 20568 32 4 = fast57Blocks32 4 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast57Shell32Block5 : fourCells 2 20568 32 5 = fast57Blocks32 5 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast57Shell32Block6 : fourCells 2 20568 32 6 = fast57Blocks32 6 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast57Shell32Block7 : fourCells 2 20568 32 7 = fast57Blocks32 7 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast57Shell32Block8 : fourCells 2 20568 32 8 = fast57Blocks32 8 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast57Shell32Block9 : fourCells 2 20568 32 9 = fast57Blocks32 9 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast57Shell32Block10 : fourCells 2 20568 32 10 = fast57Blocks32 10 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast57Shell32Block11 : fourCells 2 20568 32 11 = fast57Blocks32 11 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast57Shell32 : weightedShellBall 2 20568 32 = fast57Shells 32 := by
  apply shell_from_blocks 2 20568 32 fast57Blocks32 _ _ (by decide +kernel) (by decide +kernel)
  intro b
  fin_cases b
  · exact fast57Shell32Block0
  · exact fast57Shell32Block1
  · exact fast57Shell32Block2
  · exact fast57Shell32Block3
  · exact fast57Shell32Block4
  · exact fast57Shell32Block5
  · exact fast57Shell32Block6
  · exact fast57Shell32Block7
  · exact fast57Shell32Block8
  · exact fast57Shell32Block9
  · exact fast57Shell32Block10
  · exact fast57Shell32Block11
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast57Shell33 : weightedShellBall 2 20568 33 = fast57Shells 33 := by decide +kernel

private def fast57Blocks34 : Fin 12 → Ball := ![⟨652941074986354932,131236728372062702,1476⟩,⟨0,0,5376⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast57Shell34Block0 : fourCells 2 20568 34 0 = fast57Blocks34 0 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast57Shell34Block1 : fourCells 2 20568 34 1 = fast57Blocks34 1 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast57Shell34Block2 : fourCells 2 20568 34 2 = fast57Blocks34 2 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast57Shell34Block3 : fourCells 2 20568 34 3 = fast57Blocks34 3 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast57Shell34Block4 : fourCells 2 20568 34 4 = fast57Blocks34 4 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast57Shell34Block5 : fourCells 2 20568 34 5 = fast57Blocks34 5 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast57Shell34Block6 : fourCells 2 20568 34 6 = fast57Blocks34 6 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast57Shell34Block7 : fourCells 2 20568 34 7 = fast57Blocks34 7 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast57Shell34Block8 : fourCells 2 20568 34 8 = fast57Blocks34 8 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast57Shell34Block9 : fourCells 2 20568 34 9 = fast57Blocks34 9 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast57Shell34Block10 : fourCells 2 20568 34 10 = fast57Blocks34 10 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast57Shell34Block11 : fourCells 2 20568 34 11 = fast57Blocks34 11 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast57Shell34 : weightedShellBall 2 20568 34 = fast57Shells 34 := by
  apply shell_from_blocks 2 20568 34 fast57Blocks34 _ _ (by decide +kernel) (by decide +kernel)
  intro b
  fin_cases b
  · exact fast57Shell34Block0
  · exact fast57Shell34Block1
  · exact fast57Shell34Block2
  · exact fast57Shell34Block3
  · exact fast57Shell34Block4
  · exact fast57Shell34Block5
  · exact fast57Shell34Block6
  · exact fast57Shell34Block7
  · exact fast57Shell34Block8
  · exact fast57Shell34Block9
  · exact fast57Shell34Block10
  · exact fast57Shell34Block11
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast57Shell35 : weightedShellBall 2 20568 35 = fast57Shells 35 := by decide +kernel

private def fast57Blocks36 : Fin 12 → Ball := ![⟨1153155483439888,218362443741663,2080⟩,⟨0,0,4556⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast57Shell36Block0 : fourCells 2 20568 36 0 = fast57Blocks36 0 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast57Shell36Block1 : fourCells 2 20568 36 1 = fast57Blocks36 1 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast57Shell36Block2 : fourCells 2 20568 36 2 = fast57Blocks36 2 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast57Shell36Block3 : fourCells 2 20568 36 3 = fast57Blocks36 3 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast57Shell36Block4 : fourCells 2 20568 36 4 = fast57Blocks36 4 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast57Shell36Block5 : fourCells 2 20568 36 5 = fast57Blocks36 5 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast57Shell36Block6 : fourCells 2 20568 36 6 = fast57Blocks36 6 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast57Shell36Block7 : fourCells 2 20568 36 7 = fast57Blocks36 7 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast57Shell36Block8 : fourCells 2 20568 36 8 = fast57Blocks36 8 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast57Shell36Block9 : fourCells 2 20568 36 9 = fast57Blocks36 9 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast57Shell36Block10 : fourCells 2 20568 36 10 = fast57Blocks36 10 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast57Shell36Block11 : fourCells 2 20568 36 11 = fast57Blocks36 11 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast57Shell36 : weightedShellBall 2 20568 36 = fast57Shells 36 := by
  apply shell_from_blocks 2 20568 36 fast57Blocks36 _ _ (by decide +kernel) (by decide +kernel)
  intro b
  fin_cases b
  · exact fast57Shell36Block0
  · exact fast57Shell36Block1
  · exact fast57Shell36Block2
  · exact fast57Shell36Block3
  · exact fast57Shell36Block4
  · exact fast57Shell36Block5
  · exact fast57Shell36Block6
  · exact fast57Shell36Block7
  · exact fast57Shell36Block8
  · exact fast57Shell36Block9
  · exact fast57Shell36Block10
  · exact fast57Shell36Block11

private def fast57Blocks37 : Fin 12 → Ball := ![⟨48511748709310,8927896880361,2474⟩,⟨0,0,2951⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast57Shell37Block0 : fourCells 2 20568 37 0 = fast57Blocks37 0 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast57Shell37Block1 : fourCells 2 20568 37 1 = fast57Blocks37 1 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast57Shell37Block2 : fourCells 2 20568 37 2 = fast57Blocks37 2 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast57Shell37Block3 : fourCells 2 20568 37 3 = fast57Blocks37 3 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast57Shell37Block4 : fourCells 2 20568 37 4 = fast57Blocks37 4 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast57Shell37Block5 : fourCells 2 20568 37 5 = fast57Blocks37 5 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast57Shell37Block6 : fourCells 2 20568 37 6 = fast57Blocks37 6 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast57Shell37Block7 : fourCells 2 20568 37 7 = fast57Blocks37 7 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast57Shell37Block8 : fourCells 2 20568 37 8 = fast57Blocks37 8 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast57Shell37Block9 : fourCells 2 20568 37 9 = fast57Blocks37 9 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast57Shell37Block10 : fourCells 2 20568 37 10 = fast57Blocks37 10 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast57Shell37Block11 : fourCells 2 20568 37 11 = fast57Blocks37 11 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast57Shell37 : weightedShellBall 2 20568 37 = fast57Shells 37 := by
  apply shell_from_blocks 2 20568 37 fast57Blocks37 _ _ (by decide +kernel) (by decide +kernel)
  intro b
  fin_cases b
  · exact fast57Shell37Block0
  · exact fast57Shell37Block1
  · exact fast57Shell37Block2
  · exact fast57Shell37Block3
  · exact fast57Shell37Block4
  · exact fast57Shell37Block5
  · exact fast57Shell37Block6
  · exact fast57Shell37Block7
  · exact fast57Shell37Block8
  · exact fast57Shell37Block9
  · exact fast57Shell37Block10
  · exact fast57Shell37Block11
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast57Shell38 : weightedShellBall 2 20568 38 = fast57Shells 38 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast57Shell39 : weightedShellBall 2 20568 39 = fast57Shells 39 := by decide +kernel

private def fast57Blocks40 : Fin 12 → Ball := ![⟨3625587729,615331247,4207⟩,⟨0,0,2103⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast57Shell40Block0 : fourCells 2 20568 40 0 = fast57Blocks40 0 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast57Shell40Block1 : fourCells 2 20568 40 1 = fast57Blocks40 1 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast57Shell40Block2 : fourCells 2 20568 40 2 = fast57Blocks40 2 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast57Shell40Block3 : fourCells 2 20568 40 3 = fast57Blocks40 3 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast57Shell40Block4 : fourCells 2 20568 40 4 = fast57Blocks40 4 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast57Shell40Block5 : fourCells 2 20568 40 5 = fast57Blocks40 5 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast57Shell40Block6 : fourCells 2 20568 40 6 = fast57Blocks40 6 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast57Shell40Block7 : fourCells 2 20568 40 7 = fast57Blocks40 7 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast57Shell40Block8 : fourCells 2 20568 40 8 = fast57Blocks40 8 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast57Shell40Block9 : fourCells 2 20568 40 9 = fast57Blocks40 9 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast57Shell40Block10 : fourCells 2 20568 40 10 = fast57Blocks40 10 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast57Shell40Block11 : fourCells 2 20568 40 11 = fast57Blocks40 11 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast57Shell40 : weightedShellBall 2 20568 40 = fast57Shells 40 := by
  apply shell_from_blocks 2 20568 40 fast57Blocks40 _ _ (by decide +kernel) (by decide +kernel)
  intro b
  fin_cases b
  · exact fast57Shell40Block0
  · exact fast57Shell40Block1
  · exact fast57Shell40Block2
  · exact fast57Shell40Block3
  · exact fast57Shell40Block4
  · exact fast57Shell40Block5
  · exact fast57Shell40Block6
  · exact fast57Shell40Block7
  · exact fast57Shell40Block8
  · exact fast57Shell40Block9
  · exact fast57Shell40Block10
  · exact fast57Shell40Block11

private def fast57Blocks41 : Fin 12 → Ball := ![⟨152897922,25293824,5030⟩,⟨0,0,4039⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast57Shell41Block0 : fourCells 2 20568 41 0 = fast57Blocks41 0 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast57Shell41Block1 : fourCells 2 20568 41 1 = fast57Blocks41 1 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast57Shell41Block2 : fourCells 2 20568 41 2 = fast57Blocks41 2 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast57Shell41Block3 : fourCells 2 20568 41 3 = fast57Blocks41 3 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast57Shell41Block4 : fourCells 2 20568 41 4 = fast57Blocks41 4 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast57Shell41Block5 : fourCells 2 20568 41 5 = fast57Blocks41 5 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast57Shell41Block6 : fourCells 2 20568 41 6 = fast57Blocks41 6 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast57Shell41Block7 : fourCells 2 20568 41 7 = fast57Blocks41 7 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast57Shell41Block8 : fourCells 2 20568 41 8 = fast57Blocks41 8 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast57Shell41Block9 : fourCells 2 20568 41 9 = fast57Blocks41 9 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast57Shell41Block10 : fourCells 2 20568 41 10 = fast57Blocks41 10 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast57Shell41Block11 : fourCells 2 20568 41 11 = fast57Blocks41 11 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast57Shell41 : weightedShellBall 2 20568 41 = fast57Shells 41 := by
  apply shell_from_blocks 2 20568 41 fast57Blocks41 _ _ (by decide +kernel) (by decide +kernel)
  intro b
  fin_cases b
  · exact fast57Shell41Block0
  · exact fast57Shell41Block1
  · exact fast57Shell41Block2
  · exact fast57Shell41Block3
  · exact fast57Shell41Block4
  · exact fast57Shell41Block5
  · exact fast57Shell41Block6
  · exact fast57Shell41Block7
  · exact fast57Shell41Block8
  · exact fast57Shell41Block9
  · exact fast57Shell41Block10
  · exact fast57Shell41Block11
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast57Shell42 : weightedShellBall 2 20568 42 = fast57Shells 42 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast57Shell43 : weightedShellBall 2 20568 43 = fast57Shells 43 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast57Shell44 : weightedShellBall 2 20568 44 = fast57Shells 44 := by decide +kernel

private def fast57Blocks45 : Fin 12 → Ball := ![⟨402,84,10416⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast57Shell45Block0 : fourCells 2 20568 45 0 = fast57Blocks45 0 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast57Shell45Block1 : fourCells 2 20568 45 1 = fast57Blocks45 1 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast57Shell45Block2 : fourCells 2 20568 45 2 = fast57Blocks45 2 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast57Shell45Block3 : fourCells 2 20568 45 3 = fast57Blocks45 3 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast57Shell45Block4 : fourCells 2 20568 45 4 = fast57Blocks45 4 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast57Shell45Block5 : fourCells 2 20568 45 5 = fast57Blocks45 5 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast57Shell45Block6 : fourCells 2 20568 45 6 = fast57Blocks45 6 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast57Shell45Block7 : fourCells 2 20568 45 7 = fast57Blocks45 7 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast57Shell45Block8 : fourCells 2 20568 45 8 = fast57Blocks45 8 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast57Shell45Block9 : fourCells 2 20568 45 9 = fast57Blocks45 9 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast57Shell45Block10 : fourCells 2 20568 45 10 = fast57Blocks45 10 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast57Shell45Block11 : fourCells 2 20568 45 11 = fast57Blocks45 11 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast57Shell45 : weightedShellBall 2 20568 45 = fast57Shells 45 := by
  apply shell_from_blocks 2 20568 45 fast57Blocks45 _ _ (by decide +kernel) (by decide +kernel)
  intro b
  fin_cases b
  · exact fast57Shell45Block0
  · exact fast57Shell45Block1
  · exact fast57Shell45Block2
  · exact fast57Shell45Block3
  · exact fast57Shell45Block4
  · exact fast57Shell45Block5
  · exact fast57Shell45Block6
  · exact fast57Shell45Block7
  · exact fast57Shell45Block8
  · exact fast57Shell45Block9
  · exact fast57Shell45Block10
  · exact fast57Shell45Block11
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast57Shell46 : weightedShellBall 2 20568 46 = fast57Shells 46 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast57Shell47 : weightedShellBall 2 20568 47 = fast57Shells 47 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast57Shell48 : weightedShellBall 2 20568 48 = fast57Shells 48 := by decide +kernel

private def fast57Blocks49 : Fin 12 → Ball := ![⟨0,0,15635⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast57Shell49Block0 : fourCells 2 20568 49 0 = fast57Blocks49 0 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast57Shell49Block1 : fourCells 2 20568 49 1 = fast57Blocks49 1 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast57Shell49Block2 : fourCells 2 20568 49 2 = fast57Blocks49 2 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast57Shell49Block3 : fourCells 2 20568 49 3 = fast57Blocks49 3 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast57Shell49Block4 : fourCells 2 20568 49 4 = fast57Blocks49 4 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast57Shell49Block5 : fourCells 2 20568 49 5 = fast57Blocks49 5 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast57Shell49Block6 : fourCells 2 20568 49 6 = fast57Blocks49 6 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast57Shell49Block7 : fourCells 2 20568 49 7 = fast57Blocks49 7 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast57Shell49Block8 : fourCells 2 20568 49 8 = fast57Blocks49 8 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast57Shell49Block9 : fourCells 2 20568 49 9 = fast57Blocks49 9 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast57Shell49Block10 : fourCells 2 20568 49 10 = fast57Blocks49 10 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast57Shell49Block11 : fourCells 2 20568 49 11 = fast57Blocks49 11 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast57Shell49 : weightedShellBall 2 20568 49 = fast57Shells 49 := by
  apply shell_from_blocks 2 20568 49 fast57Blocks49 _ _ (by decide +kernel) (by decide +kernel)
  intro b
  fin_cases b
  · exact fast57Shell49Block0
  · exact fast57Shell49Block1
  · exact fast57Shell49Block2
  · exact fast57Shell49Block3
  · exact fast57Shell49Block4
  · exact fast57Shell49Block5
  · exact fast57Shell49Block6
  · exact fast57Shell49Block7
  · exact fast57Shell49Block8
  · exact fast57Shell49Block9
  · exact fast57Shell49Block10
  · exact fast57Shell49Block11


end A263979EndpointRuntime
namespace A263979EndpointRuntime



private def fast57Blocks50 : Fin 12 → Ball := ![⟨0,0,16433⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast57Shell50Block0 : fourCells 2 20568 50 0 = fast57Blocks50 0 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast57Shell50Block1 : fourCells 2 20568 50 1 = fast57Blocks50 1 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast57Shell50Block2 : fourCells 2 20568 50 2 = fast57Blocks50 2 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast57Shell50Block3 : fourCells 2 20568 50 3 = fast57Blocks50 3 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast57Shell50Block4 : fourCells 2 20568 50 4 = fast57Blocks50 4 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast57Shell50Block5 : fourCells 2 20568 50 5 = fast57Blocks50 5 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast57Shell50Block6 : fourCells 2 20568 50 6 = fast57Blocks50 6 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast57Shell50Block7 : fourCells 2 20568 50 7 = fast57Blocks50 7 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast57Shell50Block8 : fourCells 2 20568 50 8 = fast57Blocks50 8 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast57Shell50Block9 : fourCells 2 20568 50 9 = fast57Blocks50 9 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast57Shell50Block10 : fourCells 2 20568 50 10 = fast57Blocks50 10 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast57Shell50Block11 : fourCells 2 20568 50 11 = fast57Blocks50 11 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast57Shell50 : weightedShellBall 2 20568 50 = fast57Shells 50 := by
  apply shell_from_blocks 2 20568 50 fast57Blocks50 _ _ (by decide +kernel) (by decide +kernel)
  intro b
  fin_cases b
  · exact fast57Shell50Block0
  · exact fast57Shell50Block1
  · exact fast57Shell50Block2
  · exact fast57Shell50Block3
  · exact fast57Shell50Block4
  · exact fast57Shell50Block5
  · exact fast57Shell50Block6
  · exact fast57Shell50Block7
  · exact fast57Shell50Block8
  · exact fast57Shell50Block9
  · exact fast57Shell50Block10
  · exact fast57Shell50Block11
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast57Shell51 : weightedShellBall 2 20568 51 = fast57Shells 51 := by decide +kernel

private def fast57Blocks52 : Fin 12 → Ball := ![⟨0,0,13208⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast57Shell52Block0 : fourCells 2 20568 52 0 = fast57Blocks52 0 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast57Shell52Block1 : fourCells 2 20568 52 1 = fast57Blocks52 1 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast57Shell52Block2 : fourCells 2 20568 52 2 = fast57Blocks52 2 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast57Shell52Block3 : fourCells 2 20568 52 3 = fast57Blocks52 3 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast57Shell52Block4 : fourCells 2 20568 52 4 = fast57Blocks52 4 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast57Shell52Block5 : fourCells 2 20568 52 5 = fast57Blocks52 5 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast57Shell52Block6 : fourCells 2 20568 52 6 = fast57Blocks52 6 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast57Shell52Block7 : fourCells 2 20568 52 7 = fast57Blocks52 7 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast57Shell52Block8 : fourCells 2 20568 52 8 = fast57Blocks52 8 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast57Shell52Block9 : fourCells 2 20568 52 9 = fast57Blocks52 9 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast57Shell52Block10 : fourCells 2 20568 52 10 = fast57Blocks52 10 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast57Shell52Block11 : fourCells 2 20568 52 11 = fast57Blocks52 11 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast57Shell52 : weightedShellBall 2 20568 52 = fast57Shells 52 := by
  apply shell_from_blocks 2 20568 52 fast57Blocks52 _ _ (by decide +kernel) (by decide +kernel)
  intro b
  fin_cases b
  · exact fast57Shell52Block0
  · exact fast57Shell52Block1
  · exact fast57Shell52Block2
  · exact fast57Shell52Block3
  · exact fast57Shell52Block4
  · exact fast57Shell52Block5
  · exact fast57Shell52Block6
  · exact fast57Shell52Block7
  · exact fast57Shell52Block8
  · exact fast57Shell52Block9
  · exact fast57Shell52Block10
  · exact fast57Shell52Block11

private def fast57Blocks53 : Fin 12 → Ball := ![⟨0,0,15949⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast57Shell53Block0 : fourCells 2 20568 53 0 = fast57Blocks53 0 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast57Shell53Block1 : fourCells 2 20568 53 1 = fast57Blocks53 1 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast57Shell53Block2 : fourCells 2 20568 53 2 = fast57Blocks53 2 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast57Shell53Block3 : fourCells 2 20568 53 3 = fast57Blocks53 3 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast57Shell53Block4 : fourCells 2 20568 53 4 = fast57Blocks53 4 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast57Shell53Block5 : fourCells 2 20568 53 5 = fast57Blocks53 5 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast57Shell53Block6 : fourCells 2 20568 53 6 = fast57Blocks53 6 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast57Shell53Block7 : fourCells 2 20568 53 7 = fast57Blocks53 7 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast57Shell53Block8 : fourCells 2 20568 53 8 = fast57Blocks53 8 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast57Shell53Block9 : fourCells 2 20568 53 9 = fast57Blocks53 9 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast57Shell53Block10 : fourCells 2 20568 53 10 = fast57Blocks53 10 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast57Shell53Block11 : fourCells 2 20568 53 11 = fast57Blocks53 11 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast57Shell53 : weightedShellBall 2 20568 53 = fast57Shells 53 := by
  apply shell_from_blocks 2 20568 53 fast57Blocks53 _ _ (by decide +kernel) (by decide +kernel)
  intro b
  fin_cases b
  · exact fast57Shell53Block0
  · exact fast57Shell53Block1
  · exact fast57Shell53Block2
  · exact fast57Shell53Block3
  · exact fast57Shell53Block4
  · exact fast57Shell53Block5
  · exact fast57Shell53Block6
  · exact fast57Shell53Block7
  · exact fast57Shell53Block8
  · exact fast57Shell53Block9
  · exact fast57Shell53Block10
  · exact fast57Shell53Block11
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast57Shell54 : weightedShellBall 2 20568 54 = fast57Shells 54 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast57Shell55 : weightedShellBall 2 20568 55 = fast57Shells 55 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast57Shell56 : weightedShellBall 2 20568 56 = fast57Shells 56 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast57Shell57 : weightedShellBall 2 20568 57 = fast57Shells 57 := by decide +kernel

private def fast57Blocks58 : Fin 12 → Ball := ![⟨0,0,17502⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast57Shell58Block0 : fourCells 2 20568 58 0 = fast57Blocks58 0 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast57Shell58Block1 : fourCells 2 20568 58 1 = fast57Blocks58 1 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast57Shell58Block2 : fourCells 2 20568 58 2 = fast57Blocks58 2 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast57Shell58Block3 : fourCells 2 20568 58 3 = fast57Blocks58 3 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast57Shell58Block4 : fourCells 2 20568 58 4 = fast57Blocks58 4 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast57Shell58Block5 : fourCells 2 20568 58 5 = fast57Blocks58 5 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast57Shell58Block6 : fourCells 2 20568 58 6 = fast57Blocks58 6 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast57Shell58Block7 : fourCells 2 20568 58 7 = fast57Blocks58 7 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast57Shell58Block8 : fourCells 2 20568 58 8 = fast57Blocks58 8 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast57Shell58Block9 : fourCells 2 20568 58 9 = fast57Blocks58 9 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast57Shell58Block10 : fourCells 2 20568 58 10 = fast57Blocks58 10 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast57Shell58Block11 : fourCells 2 20568 58 11 = fast57Blocks58 11 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast57Shell58 : weightedShellBall 2 20568 58 = fast57Shells 58 := by
  apply shell_from_blocks 2 20568 58 fast57Blocks58 _ _ (by decide +kernel) (by decide +kernel)
  intro b
  fin_cases b
  · exact fast57Shell58Block0
  · exact fast57Shell58Block1
  · exact fast57Shell58Block2
  · exact fast57Shell58Block3
  · exact fast57Shell58Block4
  · exact fast57Shell58Block5
  · exact fast57Shell58Block6
  · exact fast57Shell58Block7
  · exact fast57Shell58Block8
  · exact fast57Shell58Block9
  · exact fast57Shell58Block10
  · exact fast57Shell58Block11
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast57Shell59 : weightedShellBall 2 20568 59 = fast57Shells 59 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast57Shell60 : weightedShellBall 2 20568 60 = fast57Shells 60 := by decide +kernel


end A263979EndpointRuntime
namespace A263979EndpointRuntime



set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast57Shells_correct : ∀ n : Fin 61, weightedShellBall 2 20568 n.val = fast57Shells n := by
  intro n
  fin_cases n
  · exact fast57Shell0
  · exact fast57Shell1
  · exact fast57Shell2
  · exact fast57Shell3
  · exact fast57Shell4
  · exact fast57Shell5
  · exact fast57Shell6
  · exact fast57Shell7
  · exact fast57Shell8
  · exact fast57Shell9
  · exact fast57Shell10
  · exact fast57Shell11
  · exact fast57Shell12
  · exact fast57Shell13
  · exact fast57Shell14
  · exact fast57Shell15
  · exact fast57Shell16
  · exact fast57Shell17
  · exact fast57Shell18
  · exact fast57Shell19
  · exact fast57Shell20
  · exact fast57Shell21
  · exact fast57Shell22
  · exact fast57Shell23
  · exact fast57Shell24
  · exact fast57Shell25
  · exact fast57Shell26
  · exact fast57Shell27
  · exact fast57Shell28
  · exact fast57Shell29
  · exact fast57Shell30
  · exact fast57Shell31
  · exact fast57Shell32
  · exact fast57Shell33
  · exact fast57Shell34
  · exact fast57Shell35
  · exact fast57Shell36
  · exact fast57Shell37
  · exact fast57Shell38
  · exact fast57Shell39
  · exact fast57Shell40
  · exact fast57Shell41
  · exact fast57Shell42
  · exact fast57Shell43
  · exact fast57Shell44
  · exact fast57Shell45
  · exact fast57Shell46
  · exact fast57Shell47
  · exact fast57Shell48
  · exact fast57Shell49
  · exact fast57Shell50
  · exact fast57Shell51
  · exact fast57Shell52
  · exact fast57Shell53
  · exact fast57Shell54
  · exact fast57Shell55
  · exact fast57Shell56
  · exact fast57Shell57
  · exact fast57Shell58
  · exact fast57Shell59
  · exact fast57Shell60

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private def endpointCert57 : endpointGuard 2 8 true := by
  have h := endpointSum_eq_table 2 20568 fast57Shells fast57Shells_correct
  unfold endpointGuard
  rw [show endpointMilli 2 8 true = 20568 by decide, h]
  decide +kernel

end A263979EndpointRuntime
namespace A263979EndpointRuntime

def fast58Shells : Fin 61 → Ball := ![⟨0,0,0⟩,⟨-2063778580152940878704458309848030579736025168659492874922119732,13160291457124696859602948093083453434489696945009353512999765556,103817415921852⟩,⟨411220028091438549018384239166728848460959025825168361018323712,-37558570443488232984962105311877285145824198826620782215272343808,83716582011136⟩,⟨0,0,0⟩,⟨1229463898535937208249454790361590500657380489550977652901183488,4187204601668445069942518622768339029910917113902849834255171584,47112081833984⟩,⟨423563098684672490328035721391890225315621021830641622652544944,941505427592419739866189722112003051529663309489149023305545232,365472100743456⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨-507612726536002845201954606982480604243559985957153741471744,-555904275035934810789745031964515121140090362244881352491008,40989947330560⟩,⟨44508825584703473791734435166370542240429513074769320512472,41820272203947110694198375333366139332353327702294453685132,114707547665208⟩,⟨-5346170860963286188824074480551993508462317002088434963456,-4403339569085543652334182590919537583222166285044092328448,272122497661952⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨1778321298010242944266078856751766539872703940758939592,1072509525677918120938612066221286114602708151276121840,2126177478071864⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨304918007594272244568884215401812027403286326804480,145389430008547321018783171173139222738896567664640,27378336137216⟩,⟨-35523044410512579969433903091326794293979275717000,-15837094822037776361263597753608097730338562921480,109644654135856⟩,⟨-1056405304053280194448629345574387053015314926848,-442270078011656193690251339890492436791969928448,76189694591232⟩,⟨0,0,0⟩,⟨5127282575604622703048612837696418298143506432,1913691834748713163731272498102324480595623936,198296778473472⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨2036543132518679459345024917082199190536,598241632998018979081249443128284546020,1416979585343784⟩,⟨-121789812408242948467631411669021388800,-34316414418404823689342614012003638272,1422194542358016⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨-3482023607617648504682199938135208,-874169059940662801236571124171952,811328987634976⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨-1584569874982094265867036524544,-358725515167107376877708247040,20882130993152⟩,⟨0,0,0⟩,⟨7869942020386223597672520192,1672158902569564069230911488,82960793696256⟩,⟨0,0,0⟩,⟨10000377625350864084664320,2001821093404204692602880,60035656826880⟩,⟨-396302872597278432742184,-77098473041299733747960,46045082446280⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨-89072405423662825472,-15980267346958745600,155552439074816⟩,⟨-1393203891675743952,-243633185868136400,83477998890776⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨21886075359792,3597711018048,503029955815128⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,882132915894132⟩,⟨0,0,1345514193324288⟩,⟨0,0,0⟩,⟨0,0,1587546908917760⟩,⟨0,0,2939636234905688⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,825806351114752⟩,⟨0,0,0⟩,⟨0,0,0⟩]

end A263979EndpointRuntime
namespace A263979EndpointRuntime



set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast58Shell0 : weightedShellBall 2 21741 0 = fast58Shells 0 := by decide +kernel

private def fast58Blocks1 : Fin 12 → Ball := ![⟨4386938160226434225623566087986756110747576292079070672569518529,11747882185303106912054737083856339974121620573190586824833238321,4110⟩,⟨2891837563621201424447127275728199779730309534720482063320254685,2293667267318021403894479136894009937741844820468224613584899759,6118⟩,⟨-15645719538836212202078795353432108978087669909319726395396912641,-12216825892070304684634313792583427283751315804647132854420916997,12942⟩,⟨5669095015864380366832567546572675557272503461311969173263773759,1446369685937205465185388393793179705457707619800613313300482429,7285⟩,⟨2215134438850113009548714890870216082042889280621297572609693139,-19618018136460024817619417122302147639968510533140542552312674,91561⟩,⟨-32981262647251266232461570526456250237056174714650750408466984,38127170089329223846209243064131572012273835644187153773458831,541311⟩,⟨-249015179185903732468162539026598328672839173003066773096983,470483789824856634998009575715704600917840155260823091154505,13264226⟩,⟨-6937541985238720792983268610650602108534739879900443125,-17949258726090432547250843143134383588648413979601487233,55651322⟩,⟨-172888845681838414929236681928874968147713555790616,-290211172719691617375484549977033398557916684757106,3716708606⟩,⟨37339275932235918397787542924172417221856,10604661434128311693481333443861418059938,19573815714⟩,⟨2263340247258269650933123718448,395452011002887267081508121616,4534689487920⟩,⟨0,0,21396304389348⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast58Shell1Block0 : fourCells 2 21741 1 0 = fast58Blocks1 0 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast58Shell1Block1 : fourCells 2 21741 1 1 = fast58Blocks1 1 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast58Shell1Block2 : fourCells 2 21741 1 2 = fast58Blocks1 2 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast58Shell1Block3 : fourCells 2 21741 1 3 = fast58Blocks1 3 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast58Shell1Block4 : fourCells 2 21741 1 4 = fast58Blocks1 4 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast58Shell1Block5 : fourCells 2 21741 1 5 = fast58Blocks1 5 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast58Shell1Block6 : fourCells 2 21741 1 6 = fast58Blocks1 6 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast58Shell1Block7 : fourCells 2 21741 1 7 = fast58Blocks1 7 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast58Shell1Block8 : fourCells 2 21741 1 8 = fast58Blocks1 8 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast58Shell1Block9 : fourCells 2 21741 1 9 = fast58Blocks1 9 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast58Shell1Block10 : fourCells 2 21741 1 10 = fast58Blocks1 10 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast58Shell1Block11 : fourCells 2 21741 1 11 = fast58Blocks1 11 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast58Shell1 : weightedShellBall 2 21741 1 = fast58Shells 1 := by
  apply shell_from_blocks 2 21741 1 fast58Blocks1 _ _ (by decide +kernel) (by decide +kernel)
  intro b
  fin_cases b
  · exact fast58Shell1Block0
  · exact fast58Shell1Block1
  · exact fast58Shell1Block2
  · exact fast58Shell1Block3
  · exact fast58Shell1Block4
  · exact fast58Shell1Block5
  · exact fast58Shell1Block6
  · exact fast58Shell1Block7
  · exact fast58Shell1Block8
  · exact fast58Shell1Block9
  · exact fast58Shell1Block10
  · exact fast58Shell1Block11


end A263979EndpointRuntime
namespace A263979EndpointRuntime



private def fast58Blocks2 : Fin 12 → Ball := ![⟨58413827244795211894546701037620451548621769946545628705168814,211396155124669249684545497395410234871474612493651352299945268,159⟩,⟨-40783920442747595787620483204252776056572771380735115293256950,-50151916705639248335797367206172596576531788432051856429695978,145⟩,⟨-19785178401374281886277306257736472281873301542939207925705989,-14407318219029944331476395195875700439406414310326831236345175,1236⟩,⟨543636761640200821086013823586562116545948175546195215002476,-121218936139356576336152165070488264210313965042168005859631,5587⟩,⟨5306659547477224201271491792462583377551338838843056040735,-2535673928851336505092899345977421063812753509358821810884,136575⟩,⟨-56592817879425789939025190991880307762618825733003087,204940347735934510680460005153574124967099948008114214,806327⟩,⟨-376218613208861916501503020834135260310836261611,3713257143563156240666372689929799971073662373895,40978145⟩,⟨-261524313552498815362905044534911446075,-339891125480187879270059987930979814012,163169711⟩,⟨-17480683312928962236186766140,-18407771291073316797968500104,55031260432⟩,⟨0,0,271781540164⟩,⟨0,0,0⟩,⟨0,0,0⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast58Shell2Block0 : fourCells 2 21741 2 0 = fast58Blocks2 0 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast58Shell2Block1 : fourCells 2 21741 2 1 = fast58Blocks2 1 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast58Shell2Block2 : fourCells 2 21741 2 2 = fast58Blocks2 2 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast58Shell2Block3 : fourCells 2 21741 2 3 = fast58Blocks2 3 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast58Shell2Block4 : fourCells 2 21741 2 4 = fast58Blocks2 4 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast58Shell2Block5 : fourCells 2 21741 2 5 = fast58Blocks2 5 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast58Shell2Block6 : fourCells 2 21741 2 6 = fast58Blocks2 6 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast58Shell2Block7 : fourCells 2 21741 2 7 = fast58Blocks2 7 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast58Shell2Block8 : fourCells 2 21741 2 8 = fast58Blocks2 8 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast58Shell2Block9 : fourCells 2 21741 2 9 = fast58Blocks2 9 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast58Shell2Block10 : fourCells 2 21741 2 10 = fast58Blocks2 10 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast58Shell2Block11 : fourCells 2 21741 2 11 = fast58Blocks2 11 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast58Shell2 : weightedShellBall 2 21741 2 = fast58Shells 2 := by
  apply shell_from_blocks 2 21741 2 fast58Blocks2 _ _ (by decide +kernel) (by decide +kernel)
  intro b
  fin_cases b
  · exact fast58Shell2Block0
  · exact fast58Shell2Block1
  · exact fast58Shell2Block2
  · exact fast58Shell2Block3
  · exact fast58Shell2Block4
  · exact fast58Shell2Block5
  · exact fast58Shell2Block6
  · exact fast58Shell2Block7
  · exact fast58Shell2Block8
  · exact fast58Shell2Block9
  · exact fast58Shell2Block10
  · exact fast58Shell2Block11
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast58Shell3 : weightedShellBall 2 21741 3 = fast58Shells 3 := by decide +kernel


end A263979EndpointRuntime
namespace A263979EndpointRuntime



private def fast58Blocks4 : Fin 12 → Ball := ![⟨80726210052314382716103620367512116392035349192073539292481,258082038148173996726736962266341816231498600980146126088056,78⟩,⟨-5621910611295521686850853847956654758348277049274642852802,-2502918193346027348847850825376776503604169855190950570846,127⟩,⟨-63780141394520093489334751762404514989826543802525110152,-12431395231902430778310989625935302070829248736118429012,1776⟩,⟨1851222951447529092919926830124705218685907906828598,-1446013038252104611969670213444807064423899216082145,8266⟩,⟨27781362401654153796822391344732227289452551747,-30473156527123369717543775781506460341542388308,421151⟩,⟨83265513926627647558687178193818594,4737547248754627838378463258469329789,2364238⟩,⟨33943744190696073488856616,278410512840172622719006517,607452338⟩,⟨0,0,2265245302⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast58Shell4Block0 : fourCells 2 21741 4 0 = fast58Blocks4 0 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast58Shell4Block1 : fourCells 2 21741 4 1 = fast58Blocks4 1 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast58Shell4Block2 : fourCells 2 21741 4 2 = fast58Blocks4 2 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast58Shell4Block3 : fourCells 2 21741 4 3 = fast58Blocks4 3 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast58Shell4Block4 : fourCells 2 21741 4 4 = fast58Blocks4 4 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast58Shell4Block5 : fourCells 2 21741 4 5 = fast58Blocks4 5 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast58Shell4Block6 : fourCells 2 21741 4 6 = fast58Blocks4 6 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast58Shell4Block7 : fourCells 2 21741 4 7 = fast58Blocks4 7 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast58Shell4Block8 : fourCells 2 21741 4 8 = fast58Blocks4 8 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast58Shell4Block9 : fourCells 2 21741 4 9 = fast58Blocks4 9 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast58Shell4Block10 : fourCells 2 21741 4 10 = fast58Blocks4 10 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast58Shell4Block11 : fourCells 2 21741 4 11 = fast58Blocks4 11 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast58Shell4 : weightedShellBall 2 21741 4 = fast58Shells 4 := by
  apply shell_from_blocks 2 21741 4 fast58Blocks4 _ _ (by decide +kernel) (by decide +kernel)
  intro b
  fin_cases b
  · exact fast58Shell4Block0
  · exact fast58Shell4Block1
  · exact fast58Shell4Block2
  · exact fast58Shell4Block3
  · exact fast58Shell4Block4
  · exact fast58Shell4Block5
  · exact fast58Shell4Block6
  · exact fast58Shell4Block7
  · exact fast58Shell4Block8
  · exact fast58Shell4Block9
  · exact fast58Shell4Block10
  · exact fast58Shell4Block11


end A263979EndpointRuntime
namespace A263979EndpointRuntime



private def fast58Blocks5 : Fin 12 → Ball := ![⟨4553158978307399362921716207487764475562948858319169841141,10026538098015104856043322390202433332082340876806321416366,79⟩,⟨-48214697375311871000484867214653750193162127983155903993,-13074254773297357072703584553741411601167370072167660363,133⟩,⟨-104041480637974455395603747611360124564648876414074440,-5283696616120809943612060188927693257682974591633263,2262⟩,⟨111560817030740576309103242453165293672401137948,-109092631354701637199077958242261166685737122702,10487⟩,⟨70591866227279731969629174988827077111828,-92566739721308089726650937365256136201690,796037⟩,⟨1914734716394279308516811412,24627547649218906055967231952,4386550⟩,⟨450991760375310,2684636650096918,2576777348⟩,⟨0,0,1305035748⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast58Shell5Block0 : fourCells 2 21741 5 0 = fast58Blocks5 0 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast58Shell5Block1 : fourCells 2 21741 5 1 = fast58Blocks5 1 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast58Shell5Block2 : fourCells 2 21741 5 2 = fast58Blocks5 2 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast58Shell5Block3 : fourCells 2 21741 5 3 = fast58Blocks5 3 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast58Shell5Block4 : fourCells 2 21741 5 4 = fast58Blocks5 4 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast58Shell5Block5 : fourCells 2 21741 5 5 = fast58Blocks5 5 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast58Shell5Block6 : fourCells 2 21741 5 6 = fast58Blocks5 6 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast58Shell5Block7 : fourCells 2 21741 5 7 = fast58Blocks5 7 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast58Shell5Block8 : fourCells 2 21741 5 8 = fast58Blocks5 8 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast58Shell5Block9 : fourCells 2 21741 5 9 = fast58Blocks5 9 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast58Shell5Block10 : fourCells 2 21741 5 10 = fast58Blocks5 10 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast58Shell5Block11 : fourCells 2 21741 5 11 = fast58Blocks5 11 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast58Shell5 : weightedShellBall 2 21741 5 = fast58Shells 5 := by
  apply shell_from_blocks 2 21741 5 fast58Blocks5 _ _ (by decide +kernel) (by decide +kernel)
  intro b
  fin_cases b
  · exact fast58Shell5Block0
  · exact fast58Shell5Block1
  · exact fast58Shell5Block2
  · exact fast58Shell5Block3
  · exact fast58Shell5Block4
  · exact fast58Shell5Block5
  · exact fast58Shell5Block6
  · exact fast58Shell5Block7
  · exact fast58Shell5Block8
  · exact fast58Shell5Block9
  · exact fast58Shell5Block10
  · exact fast58Shell5Block11
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast58Shell6 : weightedShellBall 2 21741 6 = fast58Shells 6 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast58Shell7 : weightedShellBall 2 21741 7 = fast58Shells 7 := by decide +kernel


end A263979EndpointRuntime
namespace A263979EndpointRuntime



private def fast58Blocks8 : Fin 12 → Ball := ![⟨484123165851256054385586826967807957606061172599319705,530150984074954193030389902316666178681309896466898829,86⟩,⟨-25945425808980299959920756458193425052962710175768,645319723040405037705173656396013952925058912719,158⟩,⟨-447111841188794446902764302237681729751743459,87529884441007249761769486133711183278548503,5236⟩,⟨30446638230243139908148037024509402,-42586827192907126903519179539712531,24008⟩,⟨1531471470401995324694564,-2693920264937740909406362,6233772⟩,⟨0,0,32827800⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast58Shell8Block0 : fourCells 2 21741 8 0 = fast58Blocks8 0 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast58Shell8Block1 : fourCells 2 21741 8 1 = fast58Blocks8 1 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast58Shell8Block2 : fourCells 2 21741 8 2 = fast58Blocks8 2 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast58Shell8Block3 : fourCells 2 21741 8 3 = fast58Blocks8 3 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast58Shell8Block4 : fourCells 2 21741 8 4 = fast58Blocks8 4 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast58Shell8Block5 : fourCells 2 21741 8 5 = fast58Blocks8 5 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast58Shell8Block6 : fourCells 2 21741 8 6 = fast58Blocks8 6 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast58Shell8Block7 : fourCells 2 21741 8 7 = fast58Blocks8 7 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast58Shell8Block8 : fourCells 2 21741 8 8 = fast58Blocks8 8 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast58Shell8Block9 : fourCells 2 21741 8 9 = fast58Blocks8 9 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast58Shell8Block10 : fourCells 2 21741 8 10 = fast58Blocks8 10 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast58Shell8Block11 : fourCells 2 21741 8 11 = fast58Blocks8 11 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast58Shell8 : weightedShellBall 2 21741 8 = fast58Shells 8 := by
  apply shell_from_blocks 2 21741 8 fast58Blocks8 _ _ (by decide +kernel) (by decide +kernel)
  intro b
  fin_cases b
  · exact fast58Shell8Block0
  · exact fast58Shell8Block1
  · exact fast58Shell8Block2
  · exact fast58Shell8Block3
  · exact fast58Shell8Block4
  · exact fast58Shell8Block5
  · exact fast58Shell8Block6
  · exact fast58Shell8Block7
  · exact fast58Shell8Block8
  · exact fast58Shell8Block9
  · exact fast58Shell8Block10
  · exact fast58Shell8Block11

private def fast58Blocks9 : Fin 12 → Ball := ![⟨20938011975646716357647549589585425638708538565132113,19673036981010209602581525614271451679887173156807474,88⟩,⟨-210043599698779189697956464545354633485097304288,18072871286176538675747998768565831214808808838,181⟩,⟨-739744620721241243670057074941379807899151,182412864645063925177501994755951574611175,7123⟩,⟨2082695186292015032213302640981,-3128317696537578446263621490510,32503⟩,⟨4531568763297181343,-8457918246369316414,12769592⟩,⟨0,0,41151135⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast58Shell9Block0 : fourCells 2 21741 9 0 = fast58Blocks9 0 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast58Shell9Block1 : fourCells 2 21741 9 1 = fast58Blocks9 1 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast58Shell9Block2 : fourCells 2 21741 9 2 = fast58Blocks9 2 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast58Shell9Block3 : fourCells 2 21741 9 3 = fast58Blocks9 3 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast58Shell9Block4 : fourCells 2 21741 9 4 = fast58Blocks9 4 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast58Shell9Block5 : fourCells 2 21741 9 5 = fast58Blocks9 5 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast58Shell9Block6 : fourCells 2 21741 9 6 = fast58Blocks9 6 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast58Shell9Block7 : fourCells 2 21741 9 7 = fast58Blocks9 7 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast58Shell9Block8 : fourCells 2 21741 9 8 = fast58Blocks9 8 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast58Shell9Block9 : fourCells 2 21741 9 9 = fast58Blocks9 9 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast58Shell9Block10 : fourCells 2 21741 9 10 = fast58Blocks9 10 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast58Shell9Block11 : fourCells 2 21741 9 11 = fast58Blocks9 11 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast58Shell9 : weightedShellBall 2 21741 9 = fast58Shells 9 := by
  apply shell_from_blocks 2 21741 9 fast58Blocks9 _ _ (by decide +kernel) (by decide +kernel)
  intro b
  fin_cases b
  · exact fast58Shell9Block0
  · exact fast58Shell9Block1
  · exact fast58Shell9Block2
  · exact fast58Shell9Block3
  · exact fast58Shell9Block4
  · exact fast58Shell9Block5
  · exact fast58Shell9Block6
  · exact fast58Shell9Block7
  · exact fast58Shell9Block8
  · exact fast58Shell9Block9
  · exact fast58Shell9Block10
  · exact fast58Shell9Block11


end A263979EndpointRuntime
namespace A263979EndpointRuntime



private def fast58Blocks10 : Fin 12 → Ball := ![⟨888433594621020007150405885865626896434652477229613,731751029482786123537133849618593507793534040414010,93⟩,⟨-1708053042309720595510235690276384819736946246,233672664399504407417941156414185228913319411,184⟩,⟨-1235730481199913263565592897478254506598,356713065427428895892167457120641528161,9788⟩,⟨145123470912867623268343360,-231137023707529505068570384,44438⟩,⟨13670071516217,-26790887324505,26431523⟩,⟨0,0,18735556⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast58Shell10Block0 : fourCells 2 21741 10 0 = fast58Blocks10 0 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast58Shell10Block1 : fourCells 2 21741 10 1 = fast58Blocks10 1 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast58Shell10Block2 : fourCells 2 21741 10 2 = fast58Blocks10 2 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast58Shell10Block3 : fourCells 2 21741 10 3 = fast58Blocks10 3 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast58Shell10Block4 : fourCells 2 21741 10 4 = fast58Blocks10 4 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast58Shell10Block5 : fourCells 2 21741 10 5 = fast58Blocks10 5 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast58Shell10Block6 : fourCells 2 21741 10 6 = fast58Blocks10 6 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast58Shell10Block7 : fourCells 2 21741 10 7 = fast58Blocks10 7 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast58Shell10Block8 : fourCells 2 21741 10 8 = fast58Blocks10 8 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast58Shell10Block9 : fourCells 2 21741 10 9 = fast58Blocks10 9 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast58Shell10Block10 : fourCells 2 21741 10 10 = fast58Blocks10 10 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast58Shell10Block11 : fourCells 2 21741 10 11 = fast58Blocks10 11 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast58Shell10 : weightedShellBall 2 21741 10 = fast58Shells 10 := by
  apply shell_from_blocks 2 21741 10 fast58Blocks10 _ _ (by decide +kernel) (by decide +kernel)
  intro b
  fin_cases b
  · exact fast58Shell10Block0
  · exact fast58Shell10Block1
  · exact fast58Shell10Block2
  · exact fast58Shell10Block3
  · exact fast58Shell10Block4
  · exact fast58Shell10Block5
  · exact fast58Shell10Block6
  · exact fast58Shell10Block7
  · exact fast58Shell10Block8
  · exact fast58Shell10Block9
  · exact fast58Shell10Block10
  · exact fast58Shell10Block11
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast58Shell11 : weightedShellBall 2 21741 11 = fast58Shells 11 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast58Shell12 : weightedShellBall 2 21741 12 = fast58Shells 12 := by decide +kernel

private def fast58Blocks13 : Fin 12 → Ball := ![⟨64326753134608542269374146636499595751174161956,38795606921088673532885226862063803565265197221,108⟩,⟨-948464093543709904850411333293942851375,235366455099486734268836655842434008254,243⟩,⟨-6049686078228597587520844234685,2302041222494846861326717619505,26601⟩,⟨53262545623593,-96319224818950,118631⟩,⟨0,0,76764080⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast58Shell13Block0 : fourCells 2 21741 13 0 = fast58Blocks13 0 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast58Shell13Block1 : fourCells 2 21741 13 1 = fast58Blocks13 1 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast58Shell13Block2 : fourCells 2 21741 13 2 = fast58Blocks13 2 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast58Shell13Block3 : fourCells 2 21741 13 3 = fast58Blocks13 3 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast58Shell13Block4 : fourCells 2 21741 13 4 = fast58Blocks13 4 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast58Shell13Block5 : fourCells 2 21741 13 5 = fast58Blocks13 5 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast58Shell13Block6 : fourCells 2 21741 13 6 = fast58Blocks13 6 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast58Shell13Block7 : fourCells 2 21741 13 7 = fast58Blocks13 7 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast58Shell13Block8 : fourCells 2 21741 13 8 = fast58Blocks13 8 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast58Shell13Block9 : fourCells 2 21741 13 9 = fast58Blocks13 9 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast58Shell13Block10 : fourCells 2 21741 13 10 = fast58Blocks13 10 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast58Shell13Block11 : fourCells 2 21741 13 11 = fast58Blocks13 11 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast58Shell13 : weightedShellBall 2 21741 13 = fast58Shells 13 := by
  apply shell_from_blocks 2 21741 13 fast58Blocks13 _ _ (by decide +kernel) (by decide +kernel)
  intro b
  fin_cases b
  · exact fast58Shell13Block0
  · exact fast58Shell13Block1
  · exact fast58Shell13Block2
  · exact fast58Shell13Block3
  · exact fast58Shell13Block4
  · exact fast58Shell13Block5
  · exact fast58Shell13Block6
  · exact fast58Shell13Block7
  · exact fast58Shell13Block8
  · exact fast58Shell13Block9
  · exact fast58Shell13Block10
  · exact fast58Shell13Block11
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast58Shell14 : weightedShellBall 2 21741 14 = fast58Shells 14 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast58Shell15 : weightedShellBall 2 21741 15 = fast58Shells 15 := by decide +kernel


end A263979EndpointRuntime
namespace A263979EndpointRuntime



private def fast58Blocks16 : Fin 12 → Ball := ![⟨4543632382619616485117278255358289319687034,2166471332261518981650765100328717969665648,132⟩,⟨-550501970364260827456335560179050,177476275635299150265504122165433,338⟩,⟨-31322609735876214173789,13823453854764300471679,75793⟩,⟨0,0,331706⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast58Shell16Block0 : fourCells 2 21741 16 0 = fast58Blocks16 0 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast58Shell16Block1 : fourCells 2 21741 16 1 = fast58Blocks16 1 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast58Shell16Block2 : fourCells 2 21741 16 2 = fast58Blocks16 2 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast58Shell16Block3 : fourCells 2 21741 16 3 = fast58Blocks16 3 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast58Shell16Block4 : fourCells 2 21741 16 4 = fast58Blocks16 4 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast58Shell16Block5 : fourCells 2 21741 16 5 = fast58Blocks16 5 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast58Shell16Block6 : fourCells 2 21741 16 6 = fast58Blocks16 6 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast58Shell16Block7 : fourCells 2 21741 16 7 = fast58Blocks16 7 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast58Shell16Block8 : fourCells 2 21741 16 8 = fast58Blocks16 8 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast58Shell16Block9 : fourCells 2 21741 16 9 = fast58Blocks16 9 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast58Shell16Block10 : fourCells 2 21741 16 10 = fast58Blocks16 10 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast58Shell16Block11 : fourCells 2 21741 16 11 = fast58Blocks16 11 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast58Shell16 : weightedShellBall 2 21741 16 = fast58Shells 16 := by
  apply shell_from_blocks 2 21741 16 fast58Blocks16 _ _ (by decide +kernel) (by decide +kernel)
  intro b
  fin_cases b
  · exact fast58Shell16Block0
  · exact fast58Shell16Block1
  · exact fast58Shell16Block2
  · exact fast58Shell16Block3
  · exact fast58Shell16Block4
  · exact fast58Shell16Block5
  · exact fast58Shell16Block6
  · exact fast58Shell16Block7
  · exact fast58Shell16Block8
  · exact fast58Shell16Block9
  · exact fast58Shell16Block10
  · exact fast58Shell16Block11

private def fast58Blocks17 : Fin 12 → Ball := ![⟨187773632888234681316726007879793455271055,83714357210888996975994729503131522307886,143⟩,⟨-4629746009113765471878276527474,1583146302856563444580846241928,384⟩,⟨-54697516383458788206,25011970406619589801,108247⟩,⟨0,0,470804⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast58Shell17Block0 : fourCells 2 21741 17 0 = fast58Blocks17 0 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast58Shell17Block1 : fourCells 2 21741 17 1 = fast58Blocks17 1 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast58Shell17Block2 : fourCells 2 21741 17 2 = fast58Blocks17 2 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast58Shell17Block3 : fourCells 2 21741 17 3 = fast58Blocks17 3 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast58Shell17Block4 : fourCells 2 21741 17 4 = fast58Blocks17 4 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast58Shell17Block5 : fourCells 2 21741 17 5 = fast58Blocks17 5 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast58Shell17Block6 : fourCells 2 21741 17 6 = fast58Blocks17 6 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast58Shell17Block7 : fourCells 2 21741 17 7 = fast58Blocks17 7 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast58Shell17Block8 : fourCells 2 21741 17 8 = fast58Blocks17 8 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast58Shell17Block9 : fourCells 2 21741 17 9 = fast58Blocks17 9 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast58Shell17Block10 : fourCells 2 21741 17 10 = fast58Blocks17 10 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast58Shell17Block11 : fourCells 2 21741 17 11 = fast58Blocks17 11 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast58Shell17 : weightedShellBall 2 21741 17 = fast58Shells 17 := by
  apply shell_from_blocks 2 21741 17 fast58Blocks17 _ _ (by decide +kernel) (by decide +kernel)
  intro b
  fin_cases b
  · exact fast58Shell17Block0
  · exact fast58Shell17Block1
  · exact fast58Shell17Block2
  · exact fast58Shell17Block3
  · exact fast58Shell17Block4
  · exact fast58Shell17Block5
  · exact fast58Shell17Block6
  · exact fast58Shell17Block7
  · exact fast58Shell17Block8
  · exact fast58Shell17Block9
  · exact fast58Shell17Block10
  · exact fast58Shell17Block11

private def fast58Blocks18 : Fin 12 → Ball := ![⟨7764894351355824928171580375716101775201,3250817103357786619412306073966432617144,156⟩,⟨-39073379899976681147145969499,14049589315511809260321031848,437⟩,⟨-95886270481608489,45221891662282821,155086⟩,⟨0,0,404338⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast58Shell18Block0 : fourCells 2 21741 18 0 = fast58Blocks18 0 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast58Shell18Block1 : fourCells 2 21741 18 1 = fast58Blocks18 1 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast58Shell18Block2 : fourCells 2 21741 18 2 = fast58Blocks18 2 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast58Shell18Block3 : fourCells 2 21741 18 3 = fast58Blocks18 3 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast58Shell18Block4 : fourCells 2 21741 18 4 = fast58Blocks18 4 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast58Shell18Block5 : fourCells 2 21741 18 5 = fast58Blocks18 5 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast58Shell18Block6 : fourCells 2 21741 18 6 = fast58Blocks18 6 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast58Shell18Block7 : fourCells 2 21741 18 7 = fast58Blocks18 7 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast58Shell18Block8 : fourCells 2 21741 18 8 = fast58Blocks18 8 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast58Shell18Block9 : fourCells 2 21741 18 9 = fast58Blocks18 9 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast58Shell18Block10 : fourCells 2 21741 18 10 = fast58Blocks18 10 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast58Shell18Block11 : fourCells 2 21741 18 11 = fast58Blocks18 11 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast58Shell18 : weightedShellBall 2 21741 18 = fast58Shells 18 := by
  apply shell_from_blocks 2 21741 18 fast58Blocks18 _ _ (by decide +kernel) (by decide +kernel)
  intro b
  fin_cases b
  · exact fast58Shell18Block0
  · exact fast58Shell18Block1
  · exact fast58Shell18Block2
  · exact fast58Shell18Block3
  · exact fast58Shell18Block4
  · exact fast58Shell18Block5
  · exact fast58Shell18Block6
  · exact fast58Shell18Block7
  · exact fast58Shell18Block8
  · exact fast58Shell18Block9
  · exact fast58Shell18Block10
  · exact fast58Shell18Block11
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast58Shell19 : weightedShellBall 2 21741 19 = fast58Shells 19 := by decide +kernel


end A263979EndpointRuntime
namespace A263979EndpointRuntime



private def fast58Blocks20 : Fin 12 → Ball := ![⟨13313387779290250106416832829870705277,4969049610661581373979010182680184840,190⟩,⟨-2809244387161984501048406,1095705692990432487019771,572⟩,⟨-297656018613,147744528698,320818⟩,⟨0,0,193313⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast58Shell20Block0 : fourCells 2 21741 20 0 = fast58Blocks20 0 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast58Shell20Block1 : fourCells 2 21741 20 1 = fast58Blocks20 1 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast58Shell20Block2 : fourCells 2 21741 20 2 = fast58Blocks20 2 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast58Shell20Block3 : fourCells 2 21741 20 3 = fast58Blocks20 3 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast58Shell20Block4 : fourCells 2 21741 20 4 = fast58Blocks20 4 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast58Shell20Block5 : fourCells 2 21741 20 5 = fast58Blocks20 5 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast58Shell20Block6 : fourCells 2 21741 20 6 = fast58Blocks20 6 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast58Shell20Block7 : fourCells 2 21741 20 7 = fast58Blocks20 7 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast58Shell20Block8 : fourCells 2 21741 20 8 = fast58Blocks20 8 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast58Shell20Block9 : fourCells 2 21741 20 9 = fast58Blocks20 9 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast58Shell20Block10 : fourCells 2 21741 20 10 = fast58Blocks20 10 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast58Shell20Block11 : fourCells 2 21741 20 11 = fast58Blocks20 11 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast58Shell20 : weightedShellBall 2 21741 20 = fast58Shells 20 := by
  apply shell_from_blocks 2 21741 20 fast58Blocks20 _ _ (by decide +kernel) (by decide +kernel)
  intro b
  fin_cases b
  · exact fast58Shell20Block0
  · exact fast58Shell20Block1
  · exact fast58Shell20Block2
  · exact fast58Shell20Block3
  · exact fast58Shell20Block4
  · exact fast58Shell20Block5
  · exact fast58Shell20Block6
  · exact fast58Shell20Block7
  · exact fast58Shell20Block8
  · exact fast58Shell20Block9
  · exact fast58Shell20Block10
  · exact fast58Shell20Block11
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast58Shell21 : weightedShellBall 2 21741 21 = fast58Shells 21 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast58Shell22 : weightedShellBall 2 21741 22 = fast58Shells 22 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast58Shell23 : weightedShellBall 2 21741 23 = fast58Shells 23 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast58Shell24 : weightedShellBall 2 21741 24 = fast58Shells 24 := by decide +kernel

private def fast58Blocks25 : Fin 12 → Ball := ![⟨1650940217429304165992381988190,484969434669192933707792641685,350⟩,⟨-128610302533096,57436543608270,1211⟩,⟨0,0,1147125⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast58Shell25Block0 : fourCells 2 21741 25 0 = fast58Blocks25 0 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast58Shell25Block1 : fourCells 2 21741 25 1 = fast58Blocks25 1 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast58Shell25Block2 : fourCells 2 21741 25 2 = fast58Blocks25 2 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast58Shell25Block3 : fourCells 2 21741 25 3 = fast58Blocks25 3 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast58Shell25Block4 : fourCells 2 21741 25 4 = fast58Blocks25 4 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast58Shell25Block5 : fourCells 2 21741 25 5 = fast58Blocks25 5 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast58Shell25Block6 : fourCells 2 21741 25 6 = fast58Blocks25 6 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast58Shell25Block7 : fourCells 2 21741 25 7 = fast58Blocks25 7 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast58Shell25Block8 : fourCells 2 21741 25 8 = fast58Blocks25 8 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast58Shell25Block9 : fourCells 2 21741 25 9 = fast58Blocks25 9 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast58Shell25Block10 : fourCells 2 21741 25 10 = fast58Blocks25 10 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast58Shell25Block11 : fourCells 2 21741 25 11 = fast58Blocks25 11 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast58Shell25 : weightedShellBall 2 21741 25 = fast58Shells 25 := by
  apply shell_from_blocks 2 21741 25 fast58Blocks25 _ _ (by decide +kernel) (by decide +kernel)
  intro b
  fin_cases b
  · exact fast58Shell25Block0
  · exact fast58Shell25Block1
  · exact fast58Shell25Block2
  · exact fast58Shell25Block3
  · exact fast58Shell25Block4
  · exact fast58Shell25Block5
  · exact fast58Shell25Block6
  · exact fast58Shell25Block7
  · exact fast58Shell25Block8
  · exact fast58Shell25Block9
  · exact fast58Shell25Block10
  · exact fast58Shell25Block11

private def fast58Blocks26 : Fin 12 → Ball := ![⟨68835485908359552554811366760,19395604725996398215646995158,402⟩,⟨-1106659605360,504083235208,1419⟩,⟨0,0,802002⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast58Shell26Block0 : fourCells 2 21741 26 0 = fast58Blocks26 0 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast58Shell26Block1 : fourCells 2 21741 26 1 = fast58Blocks26 1 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast58Shell26Block2 : fourCells 2 21741 26 2 = fast58Blocks26 2 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast58Shell26Block3 : fourCells 2 21741 26 3 = fast58Blocks26 3 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast58Shell26Block4 : fourCells 2 21741 26 4 = fast58Blocks26 4 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast58Shell26Block5 : fourCells 2 21741 26 5 = fast58Blocks26 5 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast58Shell26Block6 : fourCells 2 21741 26 6 = fast58Blocks26 6 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast58Shell26Block7 : fourCells 2 21741 26 7 = fast58Blocks26 7 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast58Shell26Block8 : fourCells 2 21741 26 8 = fast58Blocks26 8 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast58Shell26Block9 : fourCells 2 21741 26 9 = fast58Blocks26 9 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast58Shell26Block10 : fourCells 2 21741 26 10 = fast58Blocks26 10 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast58Shell26Block11 : fourCells 2 21741 26 11 = fast58Blocks26 11 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast58Shell26 : weightedShellBall 2 21741 26 = fast58Shells 26 := by
  apply shell_from_blocks 2 21741 26 fast58Blocks26 _ _ (by decide +kernel) (by decide +kernel)
  intro b
  fin_cases b
  · exact fast58Shell26Block0
  · exact fast58Shell26Block1
  · exact fast58Shell26Block2
  · exact fast58Shell26Block3
  · exact fast58Shell26Block4
  · exact fast58Shell26Block5
  · exact fast58Shell26Block6
  · exact fast58Shell26Block7
  · exact fast58Shell26Block8
  · exact fast58Shell26Block9
  · exact fast58Shell26Block10
  · exact fast58Shell26Block11
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast58Shell27 : weightedShellBall 2 21741 27 = fast58Shells 27 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast58Shell28 : weightedShellBall 2 21741 28 = fast58Shells 28 := by decide +kernel

private def fast58Blocks29 : Fin 12 → Ball := ![⟨5019067784356641723946611,1260047105146247380315369,633⟩,⟨-711792,340817,2318⟩,⟨0,0,1166517⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast58Shell29Block0 : fourCells 2 21741 29 0 = fast58Blocks29 0 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast58Shell29Block1 : fourCells 2 21741 29 1 = fast58Blocks29 1 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast58Shell29Block2 : fourCells 2 21741 29 2 = fast58Blocks29 2 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast58Shell29Block3 : fourCells 2 21741 29 3 = fast58Blocks29 3 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast58Shell29Block4 : fourCells 2 21741 29 4 = fast58Blocks29 4 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast58Shell29Block5 : fourCells 2 21741 29 5 = fast58Blocks29 5 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast58Shell29Block6 : fourCells 2 21741 29 6 = fast58Blocks29 6 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast58Shell29Block7 : fourCells 2 21741 29 7 = fast58Blocks29 7 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast58Shell29Block8 : fourCells 2 21741 29 8 = fast58Blocks29 8 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast58Shell29Block9 : fourCells 2 21741 29 9 = fast58Blocks29 9 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast58Shell29Block10 : fourCells 2 21741 29 10 = fast58Blocks29 10 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast58Shell29Block11 : fourCells 2 21741 29 11 = fast58Blocks29 11 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast58Shell29 : weightedShellBall 2 21741 29 = fast58Shells 29 := by
  apply shell_from_blocks 2 21741 29 fast58Blocks29 _ _ (by decide +kernel) (by decide +kernel)
  intro b
  fin_cases b
  · exact fast58Shell29Block0
  · exact fast58Shell29Block1
  · exact fast58Shell29Block2
  · exact fast58Shell29Block3
  · exact fast58Shell29Block4
  · exact fast58Shell29Block5
  · exact fast58Shell29Block6
  · exact fast58Shell29Block7
  · exact fast58Shell29Block8
  · exact fast58Shell29Block9
  · exact fast58Shell29Block10
  · exact fast58Shell29Block11
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast58Shell30 : weightedShellBall 2 21741 30 = fast58Shells 30 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast58Shell31 : weightedShellBall 2 21741 31 = fast58Shells 31 := by decide +kernel


end A263979EndpointRuntime
namespace A263979EndpointRuntime



private def fast58Blocks32 : Fin 12 → Ball := ![⟨368936423906612737539,83522292591423582490,1018⟩,⟨0,0,3844⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast58Shell32Block0 : fourCells 2 21741 32 0 = fast58Blocks32 0 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast58Shell32Block1 : fourCells 2 21741 32 1 = fast58Blocks32 1 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast58Shell32Block2 : fourCells 2 21741 32 2 = fast58Blocks32 2 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast58Shell32Block3 : fourCells 2 21741 32 3 = fast58Blocks32 3 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast58Shell32Block4 : fourCells 2 21741 32 4 = fast58Blocks32 4 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast58Shell32Block5 : fourCells 2 21741 32 5 = fast58Blocks32 5 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast58Shell32Block6 : fourCells 2 21741 32 6 = fast58Blocks32 6 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast58Shell32Block7 : fourCells 2 21741 32 7 = fast58Blocks32 7 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast58Shell32Block8 : fourCells 2 21741 32 8 = fast58Blocks32 8 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast58Shell32Block9 : fourCells 2 21741 32 9 = fast58Blocks32 9 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast58Shell32Block10 : fourCells 2 21741 32 10 = fast58Blocks32 10 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast58Shell32Block11 : fourCells 2 21741 32 11 = fast58Blocks32 11 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast58Shell32 : weightedShellBall 2 21741 32 = fast58Shells 32 := by
  apply shell_from_blocks 2 21741 32 fast58Blocks32 _ _ (by decide +kernel) (by decide +kernel)
  intro b
  fin_cases b
  · exact fast58Shell32Block0
  · exact fast58Shell32Block1
  · exact fast58Shell32Block2
  · exact fast58Shell32Block3
  · exact fast58Shell32Block4
  · exact fast58Shell32Block5
  · exact fast58Shell32Block6
  · exact fast58Shell32Block7
  · exact fast58Shell32Block8
  · exact fast58Shell32Block9
  · exact fast58Shell32Block10
  · exact fast58Shell32Block11
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast58Shell33 : weightedShellBall 2 21741 33 = fast58Shells 33 := by decide +kernel

private def fast58Blocks34 : Fin 12 → Ball := ![⟨650003939464721139,138109006555029296,1424⟩,⟨0,0,5428⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast58Shell34Block0 : fourCells 2 21741 34 0 = fast58Blocks34 0 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast58Shell34Block1 : fourCells 2 21741 34 1 = fast58Blocks34 1 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast58Shell34Block2 : fourCells 2 21741 34 2 = fast58Blocks34 2 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast58Shell34Block3 : fourCells 2 21741 34 3 = fast58Blocks34 3 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast58Shell34Block4 : fourCells 2 21741 34 4 = fast58Blocks34 4 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast58Shell34Block5 : fourCells 2 21741 34 5 = fast58Blocks34 5 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast58Shell34Block6 : fourCells 2 21741 34 6 = fast58Blocks34 6 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast58Shell34Block7 : fourCells 2 21741 34 7 = fast58Blocks34 7 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast58Shell34Block8 : fourCells 2 21741 34 8 = fast58Blocks34 8 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast58Shell34Block9 : fourCells 2 21741 34 9 = fast58Blocks34 9 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast58Shell34Block10 : fourCells 2 21741 34 10 = fast58Blocks34 10 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast58Shell34Block11 : fourCells 2 21741 34 11 = fast58Blocks34 11 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast58Shell34 : weightedShellBall 2 21741 34 = fast58Shells 34 := by
  apply shell_from_blocks 2 21741 34 fast58Blocks34 _ _ (by decide +kernel) (by decide +kernel)
  intro b
  fin_cases b
  · exact fast58Shell34Block0
  · exact fast58Shell34Block1
  · exact fast58Shell34Block2
  · exact fast58Shell34Block3
  · exact fast58Shell34Block4
  · exact fast58Shell34Block5
  · exact fast58Shell34Block6
  · exact fast58Shell34Block7
  · exact fast58Shell34Block8
  · exact fast58Shell34Block9
  · exact fast58Shell34Block10
  · exact fast58Shell34Block11
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast58Shell35 : weightedShellBall 2 21741 35 = fast58Shells 35 := by decide +kernel

private def fast58Blocks36 : Fin 12 → Ball := ![⟨1148527514667280,229905978689020,2009⟩,⟨0,0,4886⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast58Shell36Block0 : fourCells 2 21741 36 0 = fast58Blocks36 0 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast58Shell36Block1 : fourCells 2 21741 36 1 = fast58Blocks36 1 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast58Shell36Block2 : fourCells 2 21741 36 2 = fast58Blocks36 2 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast58Shell36Block3 : fourCells 2 21741 36 3 = fast58Blocks36 3 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast58Shell36Block4 : fourCells 2 21741 36 4 = fast58Blocks36 4 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast58Shell36Block5 : fourCells 2 21741 36 5 = fast58Blocks36 5 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast58Shell36Block6 : fourCells 2 21741 36 6 = fast58Blocks36 6 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast58Shell36Block7 : fourCells 2 21741 36 7 = fast58Blocks36 7 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast58Shell36Block8 : fourCells 2 21741 36 8 = fast58Blocks36 8 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast58Shell36Block9 : fourCells 2 21741 36 9 = fast58Blocks36 9 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast58Shell36Block10 : fourCells 2 21741 36 10 = fast58Blocks36 10 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast58Shell36Block11 : fourCells 2 21741 36 11 = fast58Blocks36 11 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast58Shell36 : weightedShellBall 2 21741 36 = fast58Shells 36 := by
  apply shell_from_blocks 2 21741 36 fast58Blocks36 _ _ (by decide +kernel) (by decide +kernel)
  intro b
  fin_cases b
  · exact fast58Shell36Block0
  · exact fast58Shell36Block1
  · exact fast58Shell36Block2
  · exact fast58Shell36Block3
  · exact fast58Shell36Block4
  · exact fast58Shell36Block5
  · exact fast58Shell36Block6
  · exact fast58Shell36Block7
  · exact fast58Shell36Block8
  · exact fast58Shell36Block9
  · exact fast58Shell36Block10
  · exact fast58Shell36Block11

private def fast58Blocks37 : Fin 12 → Ball := ![⟨48327432842147,9401827581305,2389⟩,⟨0,0,3226⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast58Shell37Block0 : fourCells 2 21741 37 0 = fast58Blocks37 0 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast58Shell37Block1 : fourCells 2 21741 37 1 = fast58Blocks37 1 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast58Shell37Block2 : fourCells 2 21741 37 2 = fast58Blocks37 2 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast58Shell37Block3 : fourCells 2 21741 37 3 = fast58Blocks37 3 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast58Shell37Block4 : fourCells 2 21741 37 4 = fast58Blocks37 4 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast58Shell37Block5 : fourCells 2 21741 37 5 = fast58Blocks37 5 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast58Shell37Block6 : fourCells 2 21741 37 6 = fast58Blocks37 6 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast58Shell37Block7 : fourCells 2 21741 37 7 = fast58Blocks37 7 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast58Shell37Block8 : fourCells 2 21741 37 8 = fast58Blocks37 8 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast58Shell37Block9 : fourCells 2 21741 37 9 = fast58Blocks37 9 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast58Shell37Block10 : fourCells 2 21741 37 10 = fast58Blocks37 10 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast58Shell37Block11 : fourCells 2 21741 37 11 = fast58Blocks37 11 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast58Shell37 : weightedShellBall 2 21741 37 = fast58Shells 37 := by
  apply shell_from_blocks 2 21741 37 fast58Blocks37 _ _ (by decide +kernel) (by decide +kernel)
  intro b
  fin_cases b
  · exact fast58Shell37Block0
  · exact fast58Shell37Block1
  · exact fast58Shell37Block2
  · exact fast58Shell37Block3
  · exact fast58Shell37Block4
  · exact fast58Shell37Block5
  · exact fast58Shell37Block6
  · exact fast58Shell37Block7
  · exact fast58Shell37Block8
  · exact fast58Shell37Block9
  · exact fast58Shell37Block10
  · exact fast58Shell37Block11
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast58Shell38 : weightedShellBall 2 21741 38 = fast58Shells 38 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast58Shell39 : weightedShellBall 2 21741 39 = fast58Shells 39 := by decide +kernel

private def fast58Blocks40 : Fin 12 → Ball := ![⟨3613803512,648343850,4069⟩,⟨0,0,2242⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast58Shell40Block0 : fourCells 2 21741 40 0 = fast58Blocks40 0 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast58Shell40Block1 : fourCells 2 21741 40 1 = fast58Blocks40 1 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast58Shell40Block2 : fourCells 2 21741 40 2 = fast58Blocks40 2 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast58Shell40Block3 : fourCells 2 21741 40 3 = fast58Blocks40 3 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast58Shell40Block4 : fourCells 2 21741 40 4 = fast58Blocks40 4 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast58Shell40Block5 : fourCells 2 21741 40 5 = fast58Blocks40 5 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast58Shell40Block6 : fourCells 2 21741 40 6 = fast58Blocks40 6 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast58Shell40Block7 : fourCells 2 21741 40 7 = fast58Blocks40 7 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast58Shell40Block8 : fourCells 2 21741 40 8 = fast58Blocks40 8 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast58Shell40Block9 : fourCells 2 21741 40 9 = fast58Blocks40 9 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast58Shell40Block10 : fourCells 2 21741 40 10 = fast58Blocks40 10 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast58Shell40Block11 : fourCells 2 21741 40 11 = fast58Blocks40 11 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast58Shell40 : weightedShellBall 2 21741 40 = fast58Shells 40 := by
  apply shell_from_blocks 2 21741 40 fast58Blocks40 _ _ (by decide +kernel) (by decide +kernel)
  intro b
  fin_cases b
  · exact fast58Shell40Block0
  · exact fast58Shell40Block1
  · exact fast58Shell40Block2
  · exact fast58Shell40Block3
  · exact fast58Shell40Block4
  · exact fast58Shell40Block5
  · exact fast58Shell40Block6
  · exact fast58Shell40Block7
  · exact fast58Shell40Block8
  · exact fast58Shell40Block9
  · exact fast58Shell40Block10
  · exact fast58Shell40Block11

private def fast58Blocks41 : Fin 12 → Ball := ![⟨152424966,26654950,4864⟩,⟨0,0,4269⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast58Shell41Block0 : fourCells 2 21741 41 0 = fast58Blocks41 0 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast58Shell41Block1 : fourCells 2 21741 41 1 = fast58Blocks41 1 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast58Shell41Block2 : fourCells 2 21741 41 2 = fast58Blocks41 2 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast58Shell41Block3 : fourCells 2 21741 41 3 = fast58Blocks41 3 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast58Shell41Block4 : fourCells 2 21741 41 4 = fast58Blocks41 4 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast58Shell41Block5 : fourCells 2 21741 41 5 = fast58Blocks41 5 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast58Shell41Block6 : fourCells 2 21741 41 6 = fast58Blocks41 6 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast58Shell41Block7 : fourCells 2 21741 41 7 = fast58Blocks41 7 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast58Shell41Block8 : fourCells 2 21741 41 8 = fast58Blocks41 8 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast58Shell41Block9 : fourCells 2 21741 41 9 = fast58Blocks41 9 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast58Shell41Block10 : fourCells 2 21741 41 10 = fast58Blocks41 10 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast58Shell41Block11 : fourCells 2 21741 41 11 = fast58Blocks41 11 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast58Shell41 : weightedShellBall 2 21741 41 = fast58Shells 41 := by
  apply shell_from_blocks 2 21741 41 fast58Blocks41 _ _ (by decide +kernel) (by decide +kernel)
  intro b
  fin_cases b
  · exact fast58Shell41Block0
  · exact fast58Shell41Block1
  · exact fast58Shell41Block2
  · exact fast58Shell41Block3
  · exact fast58Shell41Block4
  · exact fast58Shell41Block5
  · exact fast58Shell41Block6
  · exact fast58Shell41Block7
  · exact fast58Shell41Block8
  · exact fast58Shell41Block9
  · exact fast58Shell41Block10
  · exact fast58Shell41Block11
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast58Shell42 : weightedShellBall 2 21741 42 = fast58Shells 42 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast58Shell43 : weightedShellBall 2 21741 43 = fast58Shells 43 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast58Shell44 : weightedShellBall 2 21741 44 = fast58Shells 44 := by decide +kernel

private def fast58Blocks45 : Fin 12 → Ball := ![⟨438,72,10067⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast58Shell45Block0 : fourCells 2 21741 45 0 = fast58Blocks45 0 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast58Shell45Block1 : fourCells 2 21741 45 1 = fast58Blocks45 1 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast58Shell45Block2 : fourCells 2 21741 45 2 = fast58Blocks45 2 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast58Shell45Block3 : fourCells 2 21741 45 3 = fast58Blocks45 3 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast58Shell45Block4 : fourCells 2 21741 45 4 = fast58Blocks45 4 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast58Shell45Block5 : fourCells 2 21741 45 5 = fast58Blocks45 5 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast58Shell45Block6 : fourCells 2 21741 45 6 = fast58Blocks45 6 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast58Shell45Block7 : fourCells 2 21741 45 7 = fast58Blocks45 7 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast58Shell45Block8 : fourCells 2 21741 45 8 = fast58Blocks45 8 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast58Shell45Block9 : fourCells 2 21741 45 9 = fast58Blocks45 9 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast58Shell45Block10 : fourCells 2 21741 45 10 = fast58Blocks45 10 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast58Shell45Block11 : fourCells 2 21741 45 11 = fast58Blocks45 11 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast58Shell45 : weightedShellBall 2 21741 45 = fast58Shells 45 := by
  apply shell_from_blocks 2 21741 45 fast58Blocks45 _ _ (by decide +kernel) (by decide +kernel)
  intro b
  fin_cases b
  · exact fast58Shell45Block0
  · exact fast58Shell45Block1
  · exact fast58Shell45Block2
  · exact fast58Shell45Block3
  · exact fast58Shell45Block4
  · exact fast58Shell45Block5
  · exact fast58Shell45Block6
  · exact fast58Shell45Block7
  · exact fast58Shell45Block8
  · exact fast58Shell45Block9
  · exact fast58Shell45Block10
  · exact fast58Shell45Block11
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast58Shell46 : weightedShellBall 2 21741 46 = fast58Shells 46 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast58Shell47 : weightedShellBall 2 21741 47 = fast58Shells 47 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast58Shell48 : weightedShellBall 2 21741 48 = fast58Shells 48 := by decide +kernel

private def fast58Blocks49 : Fin 12 → Ball := ![⟨0,0,15933⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast58Shell49Block0 : fourCells 2 21741 49 0 = fast58Blocks49 0 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast58Shell49Block1 : fourCells 2 21741 49 1 = fast58Blocks49 1 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast58Shell49Block2 : fourCells 2 21741 49 2 = fast58Blocks49 2 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast58Shell49Block3 : fourCells 2 21741 49 3 = fast58Blocks49 3 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast58Shell49Block4 : fourCells 2 21741 49 4 = fast58Blocks49 4 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast58Shell49Block5 : fourCells 2 21741 49 5 = fast58Blocks49 5 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast58Shell49Block6 : fourCells 2 21741 49 6 = fast58Blocks49 6 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast58Shell49Block7 : fourCells 2 21741 49 7 = fast58Blocks49 7 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast58Shell49Block8 : fourCells 2 21741 49 8 = fast58Blocks49 8 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast58Shell49Block9 : fourCells 2 21741 49 9 = fast58Blocks49 9 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast58Shell49Block10 : fourCells 2 21741 49 10 = fast58Blocks49 10 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast58Shell49Block11 : fourCells 2 21741 49 11 = fast58Blocks49 11 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast58Shell49 : weightedShellBall 2 21741 49 = fast58Shells 49 := by
  apply shell_from_blocks 2 21741 49 fast58Blocks49 _ _ (by decide +kernel) (by decide +kernel)
  intro b
  fin_cases b
  · exact fast58Shell49Block0
  · exact fast58Shell49Block1
  · exact fast58Shell49Block2
  · exact fast58Shell49Block3
  · exact fast58Shell49Block4
  · exact fast58Shell49Block5
  · exact fast58Shell49Block6
  · exact fast58Shell49Block7
  · exact fast58Shell49Block8
  · exact fast58Shell49Block9
  · exact fast58Shell49Block10
  · exact fast58Shell49Block11


end A263979EndpointRuntime
namespace A263979EndpointRuntime



private def fast58Blocks50 : Fin 12 → Ball := ![⟨0,0,17043⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast58Shell50Block0 : fourCells 2 21741 50 0 = fast58Blocks50 0 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast58Shell50Block1 : fourCells 2 21741 50 1 = fast58Blocks50 1 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast58Shell50Block2 : fourCells 2 21741 50 2 = fast58Blocks50 2 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast58Shell50Block3 : fourCells 2 21741 50 3 = fast58Blocks50 3 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast58Shell50Block4 : fourCells 2 21741 50 4 = fast58Blocks50 4 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast58Shell50Block5 : fourCells 2 21741 50 5 = fast58Blocks50 5 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast58Shell50Block6 : fourCells 2 21741 50 6 = fast58Blocks50 6 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast58Shell50Block7 : fourCells 2 21741 50 7 = fast58Blocks50 7 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast58Shell50Block8 : fourCells 2 21741 50 8 = fast58Blocks50 8 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast58Shell50Block9 : fourCells 2 21741 50 9 = fast58Blocks50 9 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast58Shell50Block10 : fourCells 2 21741 50 10 = fast58Blocks50 10 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast58Shell50Block11 : fourCells 2 21741 50 11 = fast58Blocks50 11 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast58Shell50 : weightedShellBall 2 21741 50 = fast58Shells 50 := by
  apply shell_from_blocks 2 21741 50 fast58Blocks50 _ _ (by decide +kernel) (by decide +kernel)
  intro b
  fin_cases b
  · exact fast58Shell50Block0
  · exact fast58Shell50Block1
  · exact fast58Shell50Block2
  · exact fast58Shell50Block3
  · exact fast58Shell50Block4
  · exact fast58Shell50Block5
  · exact fast58Shell50Block6
  · exact fast58Shell50Block7
  · exact fast58Shell50Block8
  · exact fast58Shell50Block9
  · exact fast58Shell50Block10
  · exact fast58Shell50Block11
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast58Shell51 : weightedShellBall 2 21741 51 = fast58Shells 51 := by decide +kernel

private def fast58Blocks52 : Fin 12 → Ball := ![⟨0,0,14020⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast58Shell52Block0 : fourCells 2 21741 52 0 = fast58Blocks52 0 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast58Shell52Block1 : fourCells 2 21741 52 1 = fast58Blocks52 1 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast58Shell52Block2 : fourCells 2 21741 52 2 = fast58Blocks52 2 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast58Shell52Block3 : fourCells 2 21741 52 3 = fast58Blocks52 3 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast58Shell52Block4 : fourCells 2 21741 52 4 = fast58Blocks52 4 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast58Shell52Block5 : fourCells 2 21741 52 5 = fast58Blocks52 5 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast58Shell52Block6 : fourCells 2 21741 52 6 = fast58Blocks52 6 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast58Shell52Block7 : fourCells 2 21741 52 7 = fast58Blocks52 7 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast58Shell52Block8 : fourCells 2 21741 52 8 = fast58Blocks52 8 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast58Shell52Block9 : fourCells 2 21741 52 9 = fast58Blocks52 9 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast58Shell52Block10 : fourCells 2 21741 52 10 = fast58Blocks52 10 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast58Shell52Block11 : fourCells 2 21741 52 11 = fast58Blocks52 11 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast58Shell52 : weightedShellBall 2 21741 52 = fast58Shells 52 := by
  apply shell_from_blocks 2 21741 52 fast58Blocks52 _ _ (by decide +kernel) (by decide +kernel)
  intro b
  fin_cases b
  · exact fast58Shell52Block0
  · exact fast58Shell52Block1
  · exact fast58Shell52Block2
  · exact fast58Shell52Block3
  · exact fast58Shell52Block4
  · exact fast58Shell52Block5
  · exact fast58Shell52Block6
  · exact fast58Shell52Block7
  · exact fast58Shell52Block8
  · exact fast58Shell52Block9
  · exact fast58Shell52Block10
  · exact fast58Shell52Block11

private def fast58Blocks53 : Fin 12 → Ball := ![⟨0,0,16909⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast58Shell53Block0 : fourCells 2 21741 53 0 = fast58Blocks53 0 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast58Shell53Block1 : fourCells 2 21741 53 1 = fast58Blocks53 1 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast58Shell53Block2 : fourCells 2 21741 53 2 = fast58Blocks53 2 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast58Shell53Block3 : fourCells 2 21741 53 3 = fast58Blocks53 3 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast58Shell53Block4 : fourCells 2 21741 53 4 = fast58Blocks53 4 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast58Shell53Block5 : fourCells 2 21741 53 5 = fast58Blocks53 5 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast58Shell53Block6 : fourCells 2 21741 53 6 = fast58Blocks53 6 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast58Shell53Block7 : fourCells 2 21741 53 7 = fast58Blocks53 7 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast58Shell53Block8 : fourCells 2 21741 53 8 = fast58Blocks53 8 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast58Shell53Block9 : fourCells 2 21741 53 9 = fast58Blocks53 9 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast58Shell53Block10 : fourCells 2 21741 53 10 = fast58Blocks53 10 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast58Shell53Block11 : fourCells 2 21741 53 11 = fast58Blocks53 11 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast58Shell53 : weightedShellBall 2 21741 53 = fast58Shells 53 := by
  apply shell_from_blocks 2 21741 53 fast58Blocks53 _ _ (by decide +kernel) (by decide +kernel)
  intro b
  fin_cases b
  · exact fast58Shell53Block0
  · exact fast58Shell53Block1
  · exact fast58Shell53Block2
  · exact fast58Shell53Block3
  · exact fast58Shell53Block4
  · exact fast58Shell53Block5
  · exact fast58Shell53Block6
  · exact fast58Shell53Block7
  · exact fast58Shell53Block8
  · exact fast58Shell53Block9
  · exact fast58Shell53Block10
  · exact fast58Shell53Block11
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast58Shell54 : weightedShellBall 2 21741 54 = fast58Shells 54 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast58Shell55 : weightedShellBall 2 21741 55 = fast58Shells 55 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast58Shell56 : weightedShellBall 2 21741 56 = fast58Shells 56 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast58Shell57 : weightedShellBall 2 21741 57 = fast58Shells 57 := by decide +kernel

private def fast58Blocks58 : Fin 12 → Ball := ![⟨0,0,18599⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast58Shell58Block0 : fourCells 2 21741 58 0 = fast58Blocks58 0 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast58Shell58Block1 : fourCells 2 21741 58 1 = fast58Blocks58 1 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast58Shell58Block2 : fourCells 2 21741 58 2 = fast58Blocks58 2 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast58Shell58Block3 : fourCells 2 21741 58 3 = fast58Blocks58 3 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast58Shell58Block4 : fourCells 2 21741 58 4 = fast58Blocks58 4 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast58Shell58Block5 : fourCells 2 21741 58 5 = fast58Blocks58 5 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast58Shell58Block6 : fourCells 2 21741 58 6 = fast58Blocks58 6 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast58Shell58Block7 : fourCells 2 21741 58 7 = fast58Blocks58 7 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast58Shell58Block8 : fourCells 2 21741 58 8 = fast58Blocks58 8 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast58Shell58Block9 : fourCells 2 21741 58 9 = fast58Blocks58 9 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast58Shell58Block10 : fourCells 2 21741 58 10 = fast58Blocks58 10 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast58Shell58Block11 : fourCells 2 21741 58 11 = fast58Blocks58 11 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast58Shell58 : weightedShellBall 2 21741 58 = fast58Shells 58 := by
  apply shell_from_blocks 2 21741 58 fast58Blocks58 _ _ (by decide +kernel) (by decide +kernel)
  intro b
  fin_cases b
  · exact fast58Shell58Block0
  · exact fast58Shell58Block1
  · exact fast58Shell58Block2
  · exact fast58Shell58Block3
  · exact fast58Shell58Block4
  · exact fast58Shell58Block5
  · exact fast58Shell58Block6
  · exact fast58Shell58Block7
  · exact fast58Shell58Block8
  · exact fast58Shell58Block9
  · exact fast58Shell58Block10
  · exact fast58Shell58Block11
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast58Shell59 : weightedShellBall 2 21741 59 = fast58Shells 59 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast58Shell60 : weightedShellBall 2 21741 60 = fast58Shells 60 := by decide +kernel


end A263979EndpointRuntime
namespace A263979EndpointRuntime



set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast58Shells_correct : ∀ n : Fin 61, weightedShellBall 2 21741 n.val = fast58Shells n := by
  intro n
  fin_cases n
  · exact fast58Shell0
  · exact fast58Shell1
  · exact fast58Shell2
  · exact fast58Shell3
  · exact fast58Shell4
  · exact fast58Shell5
  · exact fast58Shell6
  · exact fast58Shell7
  · exact fast58Shell8
  · exact fast58Shell9
  · exact fast58Shell10
  · exact fast58Shell11
  · exact fast58Shell12
  · exact fast58Shell13
  · exact fast58Shell14
  · exact fast58Shell15
  · exact fast58Shell16
  · exact fast58Shell17
  · exact fast58Shell18
  · exact fast58Shell19
  · exact fast58Shell20
  · exact fast58Shell21
  · exact fast58Shell22
  · exact fast58Shell23
  · exact fast58Shell24
  · exact fast58Shell25
  · exact fast58Shell26
  · exact fast58Shell27
  · exact fast58Shell28
  · exact fast58Shell29
  · exact fast58Shell30
  · exact fast58Shell31
  · exact fast58Shell32
  · exact fast58Shell33
  · exact fast58Shell34
  · exact fast58Shell35
  · exact fast58Shell36
  · exact fast58Shell37
  · exact fast58Shell38
  · exact fast58Shell39
  · exact fast58Shell40
  · exact fast58Shell41
  · exact fast58Shell42
  · exact fast58Shell43
  · exact fast58Shell44
  · exact fast58Shell45
  · exact fast58Shell46
  · exact fast58Shell47
  · exact fast58Shell48
  · exact fast58Shell49
  · exact fast58Shell50
  · exact fast58Shell51
  · exact fast58Shell52
  · exact fast58Shell53
  · exact fast58Shell54
  · exact fast58Shell55
  · exact fast58Shell56
  · exact fast58Shell57
  · exact fast58Shell58
  · exact fast58Shell59
  · exact fast58Shell60

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private def endpointCert58 : endpointGuard 2 9 false := by
  have h := endpointSum_eq_table 2 21741 fast58Shells fast58Shells_correct
  unfold endpointGuard
  rw [show endpointMilli 2 9 false = 21741 by decide, h]
  decide +kernel

end A263979EndpointRuntime
namespace A263979EndpointRuntime

def fast59Shells : Fin 61 → Ball := ![⟨0,0,0⟩,⟨-2063589419621923881001852639872401938035404134844905569502953824,13159708454079037847527978472475457226803601354677003225074751160,103988587916344⟩,⟨411177912811111117485366031190092381668613916809594794810590976,-37556794608931220355443949523101742457248637931242651961874894848,83702088102400⟩,⟨0,0,0⟩,⟨1229351717485992325237417716567648659577358221270518637651640320,4187035589709867269526494559923081289964578216055424744637104128,47108158210048⟩,⟨423528213756198272314434439920560098014844701645912981208961056,941476030354951885948107692655167223919806493719171537693251296,365120421365896⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨-507586378368363283006824782138042539309649868731579840331776,-555902736241918313726625307019339992786586409508713129836544,41004591742976⟩,⟨44506860487972231486680998352978299782174692852776632255716,41820454989054702008997517511939619583899096763158050917332,114738398878140⟩,⟨-5345969092786191373757577768073482453432404870338886641664,-4403384864862165021713873614408365631699189852146530588672,272196206460416⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨1778277655320618106951626534380521851263356324237127056,1072533716136848775514172124104626066921352069434597024,2126937995543144⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨304912841776613580265674238813412886629274582253568,145393747656614942326840907279864287210555278622720,27361022050304⟩,⟨-35522506295672302788175756228454211648122192907160,-15837592004010216500705901198095730356437188802992,109575035839920⟩,⟨-1056390921370101871614321399068315734268973341952,-442284605738914243687458655250262310810033738752,76136635521792⟩,⟨0,0,0⟩,⟨5127225394907157917269284070802063461254299648,1913759181315203617150953730720800485486788608,198219754012672⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨2036528384301968806095935490858342138000,598264927463625553346282850649693493916,1416117322958628⟩,⟨-121788995705638941323480646453635206656,-34317768350394538395217330119806323712,1420198785277440⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨-3482004780040902840937578414149536,-874204645788571139260013637103664,811401138574304⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨-1584562827127206085745746903040,-358740451566282417725807525888,20882130993152⟩,⟨0,0,0⟩,⟨7869910997748499553882180096,1672229348300728363453221376,82960793696256⟩,⟨0,0,0⟩,⟨10000342455896130171125760,2001906254989069646856192,60035656826880⟩,⟨-396301553170733921708256,-77101767042625251897152,46045082446280⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨-89072151649631338496,-15980957831197097984,155552439074816⟩,⟨-1393200025345564296,-243643651466376840,83477998890776⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨21886075359792,3597711018048,503029955815128⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,882132915894132⟩,⟨0,0,1345514193324288⟩,⟨0,0,0⟩,⟨0,0,1587660143362048⟩,⟨0,0,2939636234905688⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,825850751692800⟩,⟨0,0,0⟩,⟨0,0,0⟩]

end A263979EndpointRuntime
namespace A263979EndpointRuntime



set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast59Shell0 : weightedShellBall 2 21742 0 = fast59Shells 0 := by decide +kernel

private def fast59Blocks1 : Fin 12 → Ball := ![⟨4383361856288399433822893343532554511835187759210736933210056793,11749309726808220807204889392518785027529453809089271261713450681,4110⟩,⟨2887645175720894924098860442306661386539503018594348386004846284,2296980905146848434751324504562572079715424159808611060789483623,6119⟩,⟨-15635909582152069438722827960330973479503576076880463254148896475,-12230320842039462039820160904713014906683291268917670570558087909,12942⟩,⟨5667226632153734817601508589560617637948318951847549792788304556,1451923931565180010000839093314415941968229193045091490931763748,7282⟩,⟨2215077665969532383093582515482254902531706299224412544067017684,-16502562275349250317721349517190434230497470514110372801491534,91577⟩,⟨-33049097780963433476792602424748215503760633378497344230378400,38066025235308196109827522356688495541820177578843413487890903,541519⟩,⟨-249998212405042621106853676364884804004662306722639636426625,469947045650222531098299768470781388138959973062562919332398,13258992⟩,⟨-6892432537196275084337178093540942558467374269358844983,-17966346228467284859021034976743683034213514103713636848,55649337⟩,⟨-172076850342855182939536419432193646189953619956626,-290690110827804866586795936632936151494557997831474,3719279278⟩,⟨37305102013024461005262368604714886218312,10723715758690836617861000756106090281658,19566924314⟩,⟨2261947143799722368697662321024,403315320887970404515407532544,4526539921320⟩,⟨0,0,21447251282296⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast59Shell1Block0 : fourCells 2 21742 1 0 = fast59Blocks1 0 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast59Shell1Block1 : fourCells 2 21742 1 1 = fast59Blocks1 1 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast59Shell1Block2 : fourCells 2 21742 1 2 = fast59Blocks1 2 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast59Shell1Block3 : fourCells 2 21742 1 3 = fast59Blocks1 3 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast59Shell1Block4 : fourCells 2 21742 1 4 = fast59Blocks1 4 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast59Shell1Block5 : fourCells 2 21742 1 5 = fast59Blocks1 5 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast59Shell1Block6 : fourCells 2 21742 1 6 = fast59Blocks1 6 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast59Shell1Block7 : fourCells 2 21742 1 7 = fast59Blocks1 7 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast59Shell1Block8 : fourCells 2 21742 1 8 = fast59Blocks1 8 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast59Shell1Block9 : fourCells 2 21742 1 9 = fast59Blocks1 9 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast59Shell1Block10 : fourCells 2 21742 1 10 = fast59Blocks1 10 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast59Shell1Block11 : fourCells 2 21742 1 11 = fast59Blocks1 11 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast59Shell1 : weightedShellBall 2 21742 1 = fast59Shells 1 := by
  apply shell_from_blocks 2 21742 1 fast59Blocks1 _ _ (by decide +kernel) (by decide +kernel)
  intro b
  fin_cases b
  · exact fast59Shell1Block0
  · exact fast59Shell1Block1
  · exact fast59Shell1Block2
  · exact fast59Shell1Block3
  · exact fast59Shell1Block4
  · exact fast59Shell1Block5
  · exact fast59Shell1Block6
  · exact fast59Shell1Block7
  · exact fast59Shell1Block8
  · exact fast59Shell1Block9
  · exact fast59Shell1Block10
  · exact fast59Shell1Block11


end A263979EndpointRuntime
namespace A263979EndpointRuntime



private def fast59Blocks2 : Fin 12 → Ball := ![⟨58384499091185767108784037743600836795654739723692426751015306,211410909310512554016174774218440664834631943610579095968547636,159⟩,⟨-40765558296069929819879522625184813120224681295550430069101503,-50160659068070976695159455319418910397983210950680603231656046,145⟩,⟨-19774167295142124128685340829888689758457195497194085517460874,-14420886622258959209810172925714121113763117040850771655398489,1235⟩,⟨543752736829270161964303191695993274290397973669110645705483,-120606762417070145753277191738797642332939604566328557284784,5584⟩,⟨5310098242609169765060008215592198984432166668257578506009,-2528121466249710125967057152229080090031608734025664506847,136598⟩,⟨-56963611291252514403015336755698462994475411900138292,204834568829114866804306115650871941367878148167040398,806637⟩,⟨-384003372973471270908242823831327326985769344661,3712429012499837892556697857995829689806037592230,40962748⟩,⟨-260673488955328260942125911095812531343,-340541999079019265511788730002166758550,163165974⟩,⟨-17429357479736109265573878996,-18456299577895668709671501740,55069475976⟩,⟨0,0,271686726594⟩,⟨0,0,0⟩,⟨0,0,0⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast59Shell2Block0 : fourCells 2 21742 2 0 = fast59Blocks2 0 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast59Shell2Block1 : fourCells 2 21742 2 1 = fast59Blocks2 1 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast59Shell2Block2 : fourCells 2 21742 2 2 = fast59Blocks2 2 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast59Shell2Block3 : fourCells 2 21742 2 3 = fast59Blocks2 3 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast59Shell2Block4 : fourCells 2 21742 2 4 = fast59Blocks2 4 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast59Shell2Block5 : fourCells 2 21742 2 5 = fast59Blocks2 5 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast59Shell2Block6 : fourCells 2 21742 2 6 = fast59Blocks2 6 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast59Shell2Block7 : fourCells 2 21742 2 7 = fast59Blocks2 7 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast59Shell2Block8 : fourCells 2 21742 2 8 = fast59Blocks2 8 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast59Shell2Block9 : fourCells 2 21742 2 9 = fast59Blocks2 9 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast59Shell2Block10 : fourCells 2 21742 2 10 = fast59Blocks2 10 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast59Shell2Block11 : fourCells 2 21742 2 11 = fast59Blocks2 11 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast59Shell2 : weightedShellBall 2 21742 2 = fast59Shells 2 := by
  apply shell_from_blocks 2 21742 2 fast59Blocks2 _ _ (by decide +kernel) (by decide +kernel)
  intro b
  fin_cases b
  · exact fast59Shell2Block0
  · exact fast59Shell2Block1
  · exact fast59Shell2Block2
  · exact fast59Shell2Block3
  · exact fast59Shell2Block4
  · exact fast59Shell2Block5
  · exact fast59Shell2Block6
  · exact fast59Shell2Block7
  · exact fast59Shell2Block8
  · exact fast59Shell2Block9
  · exact fast59Shell2Block10
  · exact fast59Shell2Block11
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast59Shell3 : weightedShellBall 2 21742 3 = fast59Shells 3 := by decide +kernel


end A263979EndpointRuntime
namespace A263979EndpointRuntime



private def fast59Blocks4 : Fin 12 → Ball := ![⟨80718089758101889481301520188274083145693574392581414768249,258074068151655762811628458040529640107921103851908457759264,78⟩,⟨-5620647844674435807038254438773077105843940805375336547782,-2505218416372308478183817004499802252524936272713727550865,127⟩,⟨-63769603308367579222141960601093861929921260294050474316,-12476849082145189018679965190630698726499261585043965282,1776⟩,⟨1852816488761232986596019021132414732949447073467099,-1443918234324816383718790472029083782858831693757533,8260⟩,⟨27823900892423577136507342000737729220871080919,-30433857303856043847922796616860253277445844066,421216⟩,⟨74715169175618176300989747448034328,4737671479163703257497151517873751200,2365167⟩,⟨33361895634002140758239108,278480213066025270687556324,607236266⟩,⟨0,0,2265220907⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast59Shell4Block0 : fourCells 2 21742 4 0 = fast59Blocks4 0 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast59Shell4Block1 : fourCells 2 21742 4 1 = fast59Blocks4 1 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast59Shell4Block2 : fourCells 2 21742 4 2 = fast59Blocks4 2 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast59Shell4Block3 : fourCells 2 21742 4 3 = fast59Blocks4 3 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast59Shell4Block4 : fourCells 2 21742 4 4 = fast59Blocks4 4 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast59Shell4Block5 : fourCells 2 21742 4 5 = fast59Blocks4 5 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast59Shell4Block6 : fourCells 2 21742 4 6 = fast59Blocks4 6 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast59Shell4Block7 : fourCells 2 21742 4 7 = fast59Blocks4 7 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast59Shell4Block8 : fourCells 2 21742 4 8 = fast59Blocks4 8 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast59Shell4Block9 : fourCells 2 21742 4 9 = fast59Blocks4 9 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast59Shell4Block10 : fourCells 2 21742 4 10 = fast59Blocks4 10 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast59Shell4Block11 : fourCells 2 21742 4 11 = fast59Blocks4 11 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast59Shell4 : weightedShellBall 2 21742 4 = fast59Shells 4 := by
  apply shell_from_blocks 2 21742 4 fast59Blocks4 _ _ (by decide +kernel) (by decide +kernel)
  intro b
  fin_cases b
  · exact fast59Shell4Block0
  · exact fast59Shell4Block1
  · exact fast59Shell4Block2
  · exact fast59Shell4Block3
  · exact fast59Shell4Block4
  · exact fast59Shell4Block5
  · exact fast59Shell4Block6
  · exact fast59Shell4Block7
  · exact fast59Shell4Block8
  · exact fast59Shell4Block9
  · exact fast59Shell4Block10
  · exact fast59Shell4Block11


end A263979EndpointRuntime
namespace A263979EndpointRuntime



private def fast59Blocks5 : Fin 12 → Ball := ![⟨4552781014939398176345626360142247375891390773909948433895,10026245851962292756812998803932869707581414912072322361161,79⟩,⟨-48207761259305953689086727899902465824282012702497329940,-13094590993465445548508305207697932845140269505616708717,133⟩,⟨-104035760225886509390753032316114065991283198855047163,-5358165315490813966216385419360564269804481567239685,2261⟩,⟨111681626766044149297496511255893475473927546491,-108966867648638293371704057884033959553788274899,10481⟩,⟨70721139056070712601359494689721334195852,-92467208750679405792055617816273421890109,796162⟩,⟨1870340499088883394969116805,24630897009523918207545429195,4388279⟩,⟨445386123535104,2685568427642858,2575879403⟩,⟨0,0,1302191531⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast59Shell5Block0 : fourCells 2 21742 5 0 = fast59Blocks5 0 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast59Shell5Block1 : fourCells 2 21742 5 1 = fast59Blocks5 1 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast59Shell5Block2 : fourCells 2 21742 5 2 = fast59Blocks5 2 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast59Shell5Block3 : fourCells 2 21742 5 3 = fast59Blocks5 3 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast59Shell5Block4 : fourCells 2 21742 5 4 = fast59Blocks5 4 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast59Shell5Block5 : fourCells 2 21742 5 5 = fast59Blocks5 5 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast59Shell5Block6 : fourCells 2 21742 5 6 = fast59Blocks5 6 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast59Shell5Block7 : fourCells 2 21742 5 7 = fast59Blocks5 7 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast59Shell5Block8 : fourCells 2 21742 5 8 = fast59Blocks5 8 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast59Shell5Block9 : fourCells 2 21742 5 9 = fast59Blocks5 9 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast59Shell5Block10 : fourCells 2 21742 5 10 = fast59Blocks5 10 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast59Shell5Block11 : fourCells 2 21742 5 11 = fast59Blocks5 11 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast59Shell5 : weightedShellBall 2 21742 5 = fast59Shells 5 := by
  apply shell_from_blocks 2 21742 5 fast59Blocks5 _ _ (by decide +kernel) (by decide +kernel)
  intro b
  fin_cases b
  · exact fast59Shell5Block0
  · exact fast59Shell5Block1
  · exact fast59Shell5Block2
  · exact fast59Shell5Block3
  · exact fast59Shell5Block4
  · exact fast59Shell5Block5
  · exact fast59Shell5Block6
  · exact fast59Shell5Block7
  · exact fast59Shell5Block8
  · exact fast59Shell5Block9
  · exact fast59Shell5Block10
  · exact fast59Shell5Block11
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast59Shell6 : weightedShellBall 2 21742 6 = fast59Shells 6 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast59Shell7 : weightedShellBall 2 21742 7 = fast59Shells 7 := by decide +kernel


end A263979EndpointRuntime
namespace A263979EndpointRuntime



private def fast59Blocks8 : Fin 12 → Ball := ![⟨484098038198150364634210945978825751158926683453299131,530149527660792136609802429654846297330995784384113668,86⟩,⟨-25945343407075904845856545116286317815029193284167,634225872085604458612185443108803861893879253977,158⟩,⟨-447170272586663297905725498037626311980723798,87211122797683866555132745174362230940106991,5234⟩,⟨30493839629350109295544366547456499,-42552792781329780494469150448666209,23990⟩,⟨1535227899583523529876786,-2691773445951158622139808,6234760⟩,⟨0,0,32840798⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast59Shell8Block0 : fourCells 2 21742 8 0 = fast59Blocks8 0 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast59Shell8Block1 : fourCells 2 21742 8 1 = fast59Blocks8 1 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast59Shell8Block2 : fourCells 2 21742 8 2 = fast59Blocks8 2 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast59Shell8Block3 : fourCells 2 21742 8 3 = fast59Blocks8 3 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast59Shell8Block4 : fourCells 2 21742 8 4 = fast59Blocks8 4 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast59Shell8Block5 : fourCells 2 21742 8 5 = fast59Blocks8 5 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast59Shell8Block6 : fourCells 2 21742 8 6 = fast59Blocks8 6 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast59Shell8Block7 : fourCells 2 21742 8 7 = fast59Blocks8 7 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast59Shell8Block8 : fourCells 2 21742 8 8 = fast59Blocks8 8 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast59Shell8Block9 : fourCells 2 21742 8 9 = fast59Blocks8 9 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast59Shell8Block10 : fourCells 2 21742 8 10 = fast59Blocks8 10 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast59Shell8Block11 : fourCells 2 21742 8 11 = fast59Blocks8 11 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast59Shell8 : weightedShellBall 2 21742 8 = fast59Shells 8 := by
  apply shell_from_blocks 2 21742 8 fast59Blocks8 _ _ (by decide +kernel) (by decide +kernel)
  intro b
  fin_cases b
  · exact fast59Shell8Block0
  · exact fast59Shell8Block1
  · exact fast59Shell8Block2
  · exact fast59Shell8Block3
  · exact fast59Shell8Block4
  · exact fast59Shell8Block5
  · exact fast59Shell8Block6
  · exact fast59Shell8Block7
  · exact fast59Shell8Block8
  · exact fast59Shell8Block9
  · exact fast59Shell8Block10
  · exact fast59Shell8Block11

private def fast59Blocks9 : Fin 12 → Ball := ![⟨20937087561918327753103014433407275513080490825065910,19673123056261396951357012991965743610416576592343913,88⟩,⟨-210048918287176121965912912653001173140531191088,17983227489871074808204071753947742071490116037,181⟩,⟨-739868946133709085048236295170546397687715,181886607264119951291529718076989578322048,7120⟩,⟨2086160705533810166864083634446,-3125993840851942591454585481763,32480⟩,⟨4543356573915693016,-8451573032767383622,12771625⟩,⟨0,0,41163641⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast59Shell9Block0 : fourCells 2 21742 9 0 = fast59Blocks9 0 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast59Shell9Block1 : fourCells 2 21742 9 1 = fast59Blocks9 1 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast59Shell9Block2 : fourCells 2 21742 9 2 = fast59Blocks9 2 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast59Shell9Block3 : fourCells 2 21742 9 3 = fast59Blocks9 3 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast59Shell9Block4 : fourCells 2 21742 9 4 = fast59Blocks9 4 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast59Shell9Block5 : fourCells 2 21742 9 5 = fast59Blocks9 5 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast59Shell9Block6 : fourCells 2 21742 9 6 = fast59Blocks9 6 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast59Shell9Block7 : fourCells 2 21742 9 7 = fast59Blocks9 7 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast59Shell9Block8 : fourCells 2 21742 9 8 = fast59Blocks9 8 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast59Shell9Block9 : fourCells 2 21742 9 9 = fast59Blocks9 9 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast59Shell9Block10 : fourCells 2 21742 9 10 = fast59Blocks9 10 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast59Shell9Block11 : fourCells 2 21742 9 11 = fast59Blocks9 11 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast59Shell9 : weightedShellBall 2 21742 9 = fast59Shells 9 := by
  apply shell_from_blocks 2 21742 9 fast59Blocks9 _ _ (by decide +kernel) (by decide +kernel)
  intro b
  fin_cases b
  · exact fast59Shell9Block0
  · exact fast59Shell9Block1
  · exact fast59Shell9Block2
  · exact fast59Shell9Block3
  · exact fast59Shell9Block4
  · exact fast59Shell9Block5
  · exact fast59Shell9Block6
  · exact fast59Shell9Block7
  · exact fast59Shell9Block8
  · exact fast59Shell9Block9
  · exact fast59Shell9Block10
  · exact fast59Shell9Block11


end A263979EndpointRuntime
namespace A263979EndpointRuntime



private def fast59Blocks10 : Fin 12 → Ball := ![⟨888400064671709670804248473859617434339162854301840,731758557506278854007503900556819685277902257289559,93⟩,⟨-1708136139479914892208798163166459618329970116,232945498047279248942140923264709670219011952,184⟩,⟨-1235976061629950960833940278473209761332,355835719535944658208219397711527228834,9786⟩,⟨145379386514626365320227390,-230975338634311079229048054,44407⟩,⟨13707393312542,-26771763338439,26435747⟩,⟨0,0,18743614⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast59Shell10Block0 : fourCells 2 21742 10 0 = fast59Blocks10 0 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast59Shell10Block1 : fourCells 2 21742 10 1 = fast59Blocks10 1 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast59Shell10Block2 : fourCells 2 21742 10 2 = fast59Blocks10 2 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast59Shell10Block3 : fourCells 2 21742 10 3 = fast59Blocks10 3 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast59Shell10Block4 : fourCells 2 21742 10 4 = fast59Blocks10 4 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast59Shell10Block5 : fourCells 2 21742 10 5 = fast59Blocks10 5 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast59Shell10Block6 : fourCells 2 21742 10 6 = fast59Blocks10 6 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast59Shell10Block7 : fourCells 2 21742 10 7 = fast59Blocks10 7 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast59Shell10Block8 : fourCells 2 21742 10 8 = fast59Blocks10 8 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast59Shell10Block9 : fourCells 2 21742 10 9 = fast59Blocks10 9 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast59Shell10Block10 : fourCells 2 21742 10 10 = fast59Blocks10 10 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast59Shell10Block11 : fourCells 2 21742 10 11 = fast59Blocks10 11 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast59Shell10 : weightedShellBall 2 21742 10 = fast59Shells 10 := by
  apply shell_from_blocks 2 21742 10 fast59Blocks10 _ _ (by decide +kernel) (by decide +kernel)
  intro b
  fin_cases b
  · exact fast59Shell10Block0
  · exact fast59Shell10Block1
  · exact fast59Shell10Block2
  · exact fast59Shell10Block3
  · exact fast59Shell10Block4
  · exact fast59Shell10Block5
  · exact fast59Shell10Block6
  · exact fast59Shell10Block7
  · exact fast59Shell10Block8
  · exact fast59Shell10Block9
  · exact fast59Shell10Block10
  · exact fast59Shell10Block11
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast59Shell11 : weightedShellBall 2 21742 11 = fast59Shells 11 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast59Shell12 : weightedShellBall 2 21742 12 = fast59Shells 12 := by decide +kernel

private def fast59Blocks13 : Fin 12 → Ball := ![⟨64325174459080655262035654728948539337833417926,38796481956646717228501035991803297361180905803,108⟩,⟨-948557633837057770128821531406614028605,234965805310447388633238784635440979229,243⟩,⟨-6051287933358790003600135093799,2297766823143195009473648674227,26592⟩,⟨53369041250080,-96260071059751,118546⟩,⟨0,0,76791684⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast59Shell13Block0 : fourCells 2 21742 13 0 = fast59Blocks13 0 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast59Shell13Block1 : fourCells 2 21742 13 1 = fast59Blocks13 1 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast59Shell13Block2 : fourCells 2 21742 13 2 = fast59Blocks13 2 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast59Shell13Block3 : fourCells 2 21742 13 3 = fast59Blocks13 3 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast59Shell13Block4 : fourCells 2 21742 13 4 = fast59Blocks13 4 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast59Shell13Block5 : fourCells 2 21742 13 5 = fast59Blocks13 5 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast59Shell13Block6 : fourCells 2 21742 13 6 = fast59Blocks13 6 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast59Shell13Block7 : fourCells 2 21742 13 7 = fast59Blocks13 7 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast59Shell13Block8 : fourCells 2 21742 13 8 = fast59Blocks13 8 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast59Shell13Block9 : fourCells 2 21742 13 9 = fast59Blocks13 9 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast59Shell13Block10 : fourCells 2 21742 13 10 = fast59Blocks13 10 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast59Shell13Block11 : fourCells 2 21742 13 11 = fast59Blocks13 11 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast59Shell13 : weightedShellBall 2 21742 13 = fast59Shells 13 := by
  apply shell_from_blocks 2 21742 13 fast59Blocks13 _ _ (by decide +kernel) (by decide +kernel)
  intro b
  fin_cases b
  · exact fast59Shell13Block0
  · exact fast59Shell13Block1
  · exact fast59Shell13Block2
  · exact fast59Shell13Block3
  · exact fast59Shell13Block4
  · exact fast59Shell13Block5
  · exact fast59Shell13Block6
  · exact fast59Shell13Block7
  · exact fast59Shell13Block8
  · exact fast59Shell13Block9
  · exact fast59Shell13Block10
  · exact fast59Shell13Block11
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast59Shell14 : weightedShellBall 2 21742 14 = fast59Shells 14 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast59Shell15 : weightedShellBall 2 21742 15 = fast59Shells 15 := by decide +kernel


end A263979EndpointRuntime
namespace A263979EndpointRuntime



private def fast59Blocks16 : Fin 12 → Ball := ![⟨4543555405938058785690234479271557872649251,2166535670231583954352892122525479136647578,132⟩,⟨-550574052410039024828502938142239,177245232890013839000362450835651,338⟩,⟨-31332251909737031386575,13801398024519557216751,75768⟩,⟨0,0,331473⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast59Shell16Block0 : fourCells 2 21742 16 0 = fast59Blocks16 0 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast59Shell16Block1 : fourCells 2 21742 16 1 = fast59Blocks16 1 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast59Shell16Block2 : fourCells 2 21742 16 2 = fast59Blocks16 2 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast59Shell16Block3 : fourCells 2 21742 16 3 = fast59Blocks16 3 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast59Shell16Block4 : fourCells 2 21742 16 4 = fast59Blocks16 4 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast59Shell16Block5 : fourCells 2 21742 16 5 = fast59Blocks16 5 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast59Shell16Block6 : fourCells 2 21742 16 6 = fast59Blocks16 6 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast59Shell16Block7 : fourCells 2 21742 16 7 = fast59Blocks16 7 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast59Shell16Block8 : fourCells 2 21742 16 8 = fast59Blocks16 8 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast59Shell16Block9 : fourCells 2 21742 16 9 = fast59Blocks16 9 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast59Shell16Block10 : fourCells 2 21742 16 10 = fast59Blocks16 10 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast59Shell16Block11 : fourCells 2 21742 16 11 = fast59Blocks16 11 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast59Shell16 : weightedShellBall 2 21742 16 = fast59Shells 16 := by
  apply shell_from_blocks 2 21742 16 fast59Blocks16 _ _ (by decide +kernel) (by decide +kernel)
  intro b
  fin_cases b
  · exact fast59Shell16Block0
  · exact fast59Shell16Block1
  · exact fast59Shell16Block2
  · exact fast59Shell16Block3
  · exact fast59Shell16Block4
  · exact fast59Shell16Block5
  · exact fast59Shell16Block6
  · exact fast59Shell16Block7
  · exact fast59Shell16Block8
  · exact fast59Shell16Block9
  · exact fast59Shell16Block10
  · exact fast59Shell16Block11

private def fast59Blocks17 : Fin 12 → Ball := ![⟨187770788431062688140008369413588430107307,83716985298283741567336382484386439237693,143⟩,⟨-4630391013055499567654685022313,1581206742363552155191660640583,384⟩,⟨-54714967327813696789,24973489767997467270,108212⟩,⟨0,0,470471⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast59Shell17Block0 : fourCells 2 21742 17 0 = fast59Blocks17 0 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast59Shell17Block1 : fourCells 2 21742 17 1 = fast59Blocks17 1 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast59Shell17Block2 : fourCells 2 21742 17 2 = fast59Blocks17 2 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast59Shell17Block3 : fourCells 2 21742 17 3 = fast59Blocks17 3 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast59Shell17Block4 : fourCells 2 21742 17 4 = fast59Blocks17 4 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast59Shell17Block5 : fourCells 2 21742 17 5 = fast59Blocks17 5 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast59Shell17Block6 : fourCells 2 21742 17 6 = fast59Blocks17 6 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast59Shell17Block7 : fourCells 2 21742 17 7 = fast59Blocks17 7 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast59Shell17Block8 : fourCells 2 21742 17 8 = fast59Blocks17 8 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast59Shell17Block9 : fourCells 2 21742 17 9 = fast59Blocks17 9 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast59Shell17Block10 : fourCells 2 21742 17 10 = fast59Blocks17 10 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast59Shell17Block11 : fourCells 2 21742 17 11 = fast59Blocks17 11 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast59Shell17 : weightedShellBall 2 21742 17 = fast59Shells 17 := by
  apply shell_from_blocks 2 21742 17 fast59Blocks17 _ _ (by decide +kernel) (by decide +kernel)
  intro b
  fin_cases b
  · exact fast59Shell17Block0
  · exact fast59Shell17Block1
  · exact fast59Shell17Block2
  · exact fast59Shell17Block3
  · exact fast59Shell17Block4
  · exact fast59Shell17Block5
  · exact fast59Shell17Block6
  · exact fast59Shell17Block7
  · exact fast59Shell17Block8
  · exact fast59Shell17Block9
  · exact fast59Shell17Block10
  · exact fast59Shell17Block11

private def fast59Blocks18 : Fin 12 → Ball := ![⟨7764788634340836858142753591847124776843,3250923886490082476590297753758112667699,156⟩,⟨-39079116467771910388610506173,14033247270133366770381569280,437⟩,⟨-95917826035148833,45154488557800033,155030⟩,⟨0,0,404004⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast59Shell18Block0 : fourCells 2 21742 18 0 = fast59Blocks18 0 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast59Shell18Block1 : fourCells 2 21742 18 1 = fast59Blocks18 1 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast59Shell18Block2 : fourCells 2 21742 18 2 = fast59Blocks18 2 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast59Shell18Block3 : fourCells 2 21742 18 3 = fast59Blocks18 3 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast59Shell18Block4 : fourCells 2 21742 18 4 = fast59Blocks18 4 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast59Shell18Block5 : fourCells 2 21742 18 5 = fast59Blocks18 5 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast59Shell18Block6 : fourCells 2 21742 18 6 = fast59Blocks18 6 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast59Shell18Block7 : fourCells 2 21742 18 7 = fast59Blocks18 7 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast59Shell18Block8 : fourCells 2 21742 18 8 = fast59Blocks18 8 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast59Shell18Block9 : fourCells 2 21742 18 9 = fast59Blocks18 9 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast59Shell18Block10 : fourCells 2 21742 18 10 = fast59Blocks18 10 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast59Shell18Block11 : fourCells 2 21742 18 11 = fast59Blocks18 11 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast59Shell18 : weightedShellBall 2 21742 18 = fast59Shells 18 := by
  apply shell_from_blocks 2 21742 18 fast59Blocks18 _ _ (by decide +kernel) (by decide +kernel)
  intro b
  fin_cases b
  · exact fast59Shell18Block0
  · exact fast59Shell18Block1
  · exact fast59Shell18Block2
  · exact fast59Shell18Block3
  · exact fast59Shell18Block4
  · exact fast59Shell18Block5
  · exact fast59Shell18Block6
  · exact fast59Shell18Block7
  · exact fast59Shell18Block8
  · exact fast59Shell18Block9
  · exact fast59Shell18Block10
  · exact fast59Shell18Block11
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast59Shell19 : weightedShellBall 2 21742 19 = fast59Shells 19 := by decide +kernel


end A263979EndpointRuntime
namespace A263979EndpointRuntime



private def fast59Blocks20 : Fin 12 → Ball := ![⟨13313239305164314743742641819765244379,4969224481256692127672586498831629494,190⟩,⟨-2809692949000469209395438,1094534174330770082395840,572⟩,⟨-297759115929,147535582543,320702⟩,⟨0,0,193229⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast59Shell20Block0 : fourCells 2 21742 20 0 = fast59Blocks20 0 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast59Shell20Block1 : fourCells 2 21742 20 1 = fast59Blocks20 1 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast59Shell20Block2 : fourCells 2 21742 20 2 = fast59Blocks20 2 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast59Shell20Block3 : fourCells 2 21742 20 3 = fast59Blocks20 3 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast59Shell20Block4 : fourCells 2 21742 20 4 = fast59Blocks20 4 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast59Shell20Block5 : fourCells 2 21742 20 5 = fast59Blocks20 5 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast59Shell20Block6 : fourCells 2 21742 20 6 = fast59Blocks20 6 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast59Shell20Block7 : fourCells 2 21742 20 7 = fast59Blocks20 7 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast59Shell20Block8 : fourCells 2 21742 20 8 = fast59Blocks20 8 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast59Shell20Block9 : fourCells 2 21742 20 9 = fast59Blocks20 9 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast59Shell20Block10 : fourCells 2 21742 20 10 = fast59Blocks20 10 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast59Shell20Block11 : fourCells 2 21742 20 11 = fast59Blocks20 11 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast59Shell20 : weightedShellBall 2 21742 20 = fast59Shells 20 := by
  apply shell_from_blocks 2 21742 20 fast59Blocks20 _ _ (by decide +kernel) (by decide +kernel)
  intro b
  fin_cases b
  · exact fast59Shell20Block0
  · exact fast59Shell20Block1
  · exact fast59Shell20Block2
  · exact fast59Shell20Block3
  · exact fast59Shell20Block4
  · exact fast59Shell20Block5
  · exact fast59Shell20Block6
  · exact fast59Shell20Block7
  · exact fast59Shell20Block8
  · exact fast59Shell20Block9
  · exact fast59Shell20Block10
  · exact fast59Shell20Block11
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast59Shell21 : weightedShellBall 2 21742 21 = fast59Shells 21 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast59Shell22 : weightedShellBall 2 21742 22 = fast59Shells 22 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast59Shell23 : weightedShellBall 2 21742 23 = fast59Shells 23 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast59Shell24 : weightedShellBall 2 21742 24 = fast59Shells 24 := by decide +kernel

private def fast59Blocks25 : Fin 12 → Ball := ![⟨1650928261667742235511099668974,484988318516777273800545585834,350⟩,⟨-128633862829474,57383203603155,1211⟩,⟨0,0,1146426⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast59Shell25Block0 : fourCells 2 21742 25 0 = fast59Blocks25 0 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast59Shell25Block1 : fourCells 2 21742 25 1 = fast59Blocks25 1 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast59Shell25Block2 : fourCells 2 21742 25 2 = fast59Blocks25 2 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast59Shell25Block3 : fourCells 2 21742 25 3 = fast59Blocks25 3 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast59Shell25Block4 : fourCells 2 21742 25 4 = fast59Blocks25 4 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast59Shell25Block5 : fourCells 2 21742 25 5 = fast59Blocks25 5 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast59Shell25Block6 : fourCells 2 21742 25 6 = fast59Blocks25 6 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast59Shell25Block7 : fourCells 2 21742 25 7 = fast59Blocks25 7 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast59Shell25Block8 : fourCells 2 21742 25 8 = fast59Blocks25 8 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast59Shell25Block9 : fourCells 2 21742 25 9 = fast59Blocks25 9 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast59Shell25Block10 : fourCells 2 21742 25 10 = fast59Blocks25 10 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast59Shell25Block11 : fourCells 2 21742 25 11 = fast59Blocks25 11 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast59Shell25 : weightedShellBall 2 21742 25 = fast59Shells 25 := by
  apply shell_from_blocks 2 21742 25 fast59Blocks25 _ _ (by decide +kernel) (by decide +kernel)
  intro b
  fin_cases b
  · exact fast59Shell25Block0
  · exact fast59Shell25Block1
  · exact fast59Shell25Block2
  · exact fast59Shell25Block3
  · exact fast59Shell25Block4
  · exact fast59Shell25Block5
  · exact fast59Shell25Block6
  · exact fast59Shell25Block7
  · exact fast59Shell25Block8
  · exact fast59Shell25Block9
  · exact fast59Shell25Block10
  · exact fast59Shell25Block11

private def fast59Blocks26 : Fin 12 → Ball := ![⟨68835024308826079183965005113,19396369967066697918797943082,402⟩,⟨-1106866389370,503624654604,1419⟩,⟨0,0,800874⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast59Shell26Block0 : fourCells 2 21742 26 0 = fast59Blocks26 0 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast59Shell26Block1 : fourCells 2 21742 26 1 = fast59Blocks26 1 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast59Shell26Block2 : fourCells 2 21742 26 2 = fast59Blocks26 2 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast59Shell26Block3 : fourCells 2 21742 26 3 = fast59Blocks26 3 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast59Shell26Block4 : fourCells 2 21742 26 4 = fast59Blocks26 4 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast59Shell26Block5 : fourCells 2 21742 26 5 = fast59Blocks26 5 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast59Shell26Block6 : fourCells 2 21742 26 6 = fast59Blocks26 6 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast59Shell26Block7 : fourCells 2 21742 26 7 = fast59Blocks26 7 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast59Shell26Block8 : fourCells 2 21742 26 8 = fast59Blocks26 8 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast59Shell26Block9 : fourCells 2 21742 26 9 = fast59Blocks26 9 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast59Shell26Block10 : fourCells 2 21742 26 10 = fast59Blocks26 10 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast59Shell26Block11 : fourCells 2 21742 26 11 = fast59Blocks26 11 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast59Shell26 : weightedShellBall 2 21742 26 = fast59Shells 26 := by
  apply shell_from_blocks 2 21742 26 fast59Blocks26 _ _ (by decide +kernel) (by decide +kernel)
  intro b
  fin_cases b
  · exact fast59Shell26Block0
  · exact fast59Shell26Block1
  · exact fast59Shell26Block2
  · exact fast59Shell26Block3
  · exact fast59Shell26Block4
  · exact fast59Shell26Block5
  · exact fast59Shell26Block6
  · exact fast59Shell26Block7
  · exact fast59Shell26Block8
  · exact fast59Shell26Block9
  · exact fast59Shell26Block10
  · exact fast59Shell26Block11
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast59Shell27 : weightedShellBall 2 21742 27 = fast59Shells 27 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast59Shell28 : weightedShellBall 2 21742 28 = fast59Shells 28 := by decide +kernel

private def fast59Blocks29 : Fin 12 → Ball := ![⟨5019040645860597374437480,1260098399394346391765281,633⟩,⟨-711932,340521,2318⟩,⟨0,0,1166621⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast59Shell29Block0 : fourCells 2 21742 29 0 = fast59Blocks29 0 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast59Shell29Block1 : fourCells 2 21742 29 1 = fast59Blocks29 1 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast59Shell29Block2 : fourCells 2 21742 29 2 = fast59Blocks29 2 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast59Shell29Block3 : fourCells 2 21742 29 3 = fast59Blocks29 3 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast59Shell29Block4 : fourCells 2 21742 29 4 = fast59Blocks29 4 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast59Shell29Block5 : fourCells 2 21742 29 5 = fast59Blocks29 5 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast59Shell29Block6 : fourCells 2 21742 29 6 = fast59Blocks29 6 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast59Shell29Block7 : fourCells 2 21742 29 7 = fast59Blocks29 7 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast59Shell29Block8 : fourCells 2 21742 29 8 = fast59Blocks29 8 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast59Shell29Block9 : fourCells 2 21742 29 9 = fast59Blocks29 9 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast59Shell29Block10 : fourCells 2 21742 29 10 = fast59Blocks29 10 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast59Shell29Block11 : fourCells 2 21742 29 11 = fast59Blocks29 11 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast59Shell29 : weightedShellBall 2 21742 29 = fast59Shells 29 := by
  apply shell_from_blocks 2 21742 29 fast59Blocks29 _ _ (by decide +kernel) (by decide +kernel)
  intro b
  fin_cases b
  · exact fast59Shell29Block0
  · exact fast59Shell29Block1
  · exact fast59Shell29Block2
  · exact fast59Shell29Block3
  · exact fast59Shell29Block4
  · exact fast59Shell29Block5
  · exact fast59Shell29Block6
  · exact fast59Shell29Block7
  · exact fast59Shell29Block8
  · exact fast59Shell29Block9
  · exact fast59Shell29Block10
  · exact fast59Shell29Block11
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast59Shell30 : weightedShellBall 2 21742 30 = fast59Shells 30 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast59Shell31 : weightedShellBall 2 21742 31 = fast59Shells 31 := by decide +kernel


end A263979EndpointRuntime
namespace A263979EndpointRuntime



private def fast59Blocks32 : Fin 12 → Ball := ![⟨368934782950022743490,83525770242857378378,1018⟩,⟨0,0,3844⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast59Shell32Block0 : fourCells 2 21742 32 0 = fast59Blocks32 0 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast59Shell32Block1 : fourCells 2 21742 32 1 = fast59Blocks32 1 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast59Shell32Block2 : fourCells 2 21742 32 2 = fast59Blocks32 2 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast59Shell32Block3 : fourCells 2 21742 32 3 = fast59Blocks32 3 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast59Shell32Block4 : fourCells 2 21742 32 4 = fast59Blocks32 4 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast59Shell32Block5 : fourCells 2 21742 32 5 = fast59Blocks32 5 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast59Shell32Block6 : fourCells 2 21742 32 6 = fast59Blocks32 6 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast59Shell32Block7 : fourCells 2 21742 32 7 = fast59Blocks32 7 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast59Shell32Block8 : fourCells 2 21742 32 8 = fast59Blocks32 8 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast59Shell32Block9 : fourCells 2 21742 32 9 = fast59Blocks32 9 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast59Shell32Block10 : fourCells 2 21742 32 10 = fast59Blocks32 10 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast59Shell32Block11 : fourCells 2 21742 32 11 = fast59Blocks32 11 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast59Shell32 : weightedShellBall 2 21742 32 = fast59Shells 32 := by
  apply shell_from_blocks 2 21742 32 fast59Blocks32 _ _ (by decide +kernel) (by decide +kernel)
  intro b
  fin_cases b
  · exact fast59Shell32Block0
  · exact fast59Shell32Block1
  · exact fast59Shell32Block2
  · exact fast59Shell32Block3
  · exact fast59Shell32Block4
  · exact fast59Shell32Block5
  · exact fast59Shell32Block6
  · exact fast59Shell32Block7
  · exact fast59Shell32Block8
  · exact fast59Shell32Block9
  · exact fast59Shell32Block10
  · exact fast59Shell32Block11
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast59Shell33 : weightedShellBall 2 21742 33 = fast59Shells 33 := by decide +kernel

private def fast59Blocks34 : Fin 12 → Ball := ![⟨650001377204836507,138114824895578267,1424⟩,⟨0,0,5428⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast59Shell34Block0 : fourCells 2 21742 34 0 = fast59Blocks34 0 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast59Shell34Block1 : fourCells 2 21742 34 1 = fast59Blocks34 1 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast59Shell34Block2 : fourCells 2 21742 34 2 = fast59Blocks34 2 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast59Shell34Block3 : fourCells 2 21742 34 3 = fast59Blocks34 3 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast59Shell34Block4 : fourCells 2 21742 34 4 = fast59Blocks34 4 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast59Shell34Block5 : fourCells 2 21742 34 5 = fast59Blocks34 5 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast59Shell34Block6 : fourCells 2 21742 34 6 = fast59Blocks34 6 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast59Shell34Block7 : fourCells 2 21742 34 7 = fast59Blocks34 7 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast59Shell34Block8 : fourCells 2 21742 34 8 = fast59Blocks34 8 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast59Shell34Block9 : fourCells 2 21742 34 9 = fast59Blocks34 9 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast59Shell34Block10 : fourCells 2 21742 34 10 = fast59Blocks34 10 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast59Shell34Block11 : fourCells 2 21742 34 11 = fast59Blocks34 11 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast59Shell34 : weightedShellBall 2 21742 34 = fast59Shells 34 := by
  apply shell_from_blocks 2 21742 34 fast59Blocks34 _ _ (by decide +kernel) (by decide +kernel)
  intro b
  fin_cases b
  · exact fast59Shell34Block0
  · exact fast59Shell34Block1
  · exact fast59Shell34Block2
  · exact fast59Shell34Block3
  · exact fast59Shell34Block4
  · exact fast59Shell34Block5
  · exact fast59Shell34Block6
  · exact fast59Shell34Block7
  · exact fast59Shell34Block8
  · exact fast59Shell34Block9
  · exact fast59Shell34Block10
  · exact fast59Shell34Block11
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast59Shell35 : weightedShellBall 2 21742 35 = fast59Shells 35 := by decide +kernel

private def fast59Blocks36 : Fin 12 → Ball := ![⟨1148523475511165,229915759362018,2009⟩,⟨0,0,4886⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast59Shell36Block0 : fourCells 2 21742 36 0 = fast59Blocks36 0 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast59Shell36Block1 : fourCells 2 21742 36 1 = fast59Blocks36 1 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast59Shell36Block2 : fourCells 2 21742 36 2 = fast59Blocks36 2 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast59Shell36Block3 : fourCells 2 21742 36 3 = fast59Blocks36 3 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast59Shell36Block4 : fourCells 2 21742 36 4 = fast59Blocks36 4 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast59Shell36Block5 : fourCells 2 21742 36 5 = fast59Blocks36 5 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast59Shell36Block6 : fourCells 2 21742 36 6 = fast59Blocks36 6 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast59Shell36Block7 : fourCells 2 21742 36 7 = fast59Blocks36 7 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast59Shell36Block8 : fourCells 2 21742 36 8 = fast59Blocks36 8 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast59Shell36Block9 : fourCells 2 21742 36 9 = fast59Blocks36 9 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast59Shell36Block10 : fourCells 2 21742 36 10 = fast59Blocks36 10 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast59Shell36Block11 : fourCells 2 21742 36 11 = fast59Blocks36 11 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast59Shell36 : weightedShellBall 2 21742 36 = fast59Shells 36 := by
  apply shell_from_blocks 2 21742 36 fast59Blocks36 _ _ (by decide +kernel) (by decide +kernel)
  intro b
  fin_cases b
  · exact fast59Shell36Block0
  · exact fast59Shell36Block1
  · exact fast59Shell36Block2
  · exact fast59Shell36Block3
  · exact fast59Shell36Block4
  · exact fast59Shell36Block5
  · exact fast59Shell36Block6
  · exact fast59Shell36Block7
  · exact fast59Shell36Block8
  · exact fast59Shell36Block9
  · exact fast59Shell36Block10
  · exact fast59Shell36Block11

private def fast59Blocks37 : Fin 12 → Ball := ![⟨48327271943748,9402229270616,2389⟩,⟨0,0,3226⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast59Shell37Block0 : fourCells 2 21742 37 0 = fast59Blocks37 0 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast59Shell37Block1 : fourCells 2 21742 37 1 = fast59Blocks37 1 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast59Shell37Block2 : fourCells 2 21742 37 2 = fast59Blocks37 2 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast59Shell37Block3 : fourCells 2 21742 37 3 = fast59Blocks37 3 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast59Shell37Block4 : fourCells 2 21742 37 4 = fast59Blocks37 4 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast59Shell37Block5 : fourCells 2 21742 37 5 = fast59Blocks37 5 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast59Shell37Block6 : fourCells 2 21742 37 6 = fast59Blocks37 6 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast59Shell37Block7 : fourCells 2 21742 37 7 = fast59Blocks37 7 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast59Shell37Block8 : fourCells 2 21742 37 8 = fast59Blocks37 8 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast59Shell37Block9 : fourCells 2 21742 37 9 = fast59Blocks37 9 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast59Shell37Block10 : fourCells 2 21742 37 10 = fast59Blocks37 10 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast59Shell37Block11 : fourCells 2 21742 37 11 = fast59Blocks37 11 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast59Shell37 : weightedShellBall 2 21742 37 = fast59Shells 37 := by
  apply shell_from_blocks 2 21742 37 fast59Blocks37 _ _ (by decide +kernel) (by decide +kernel)
  intro b
  fin_cases b
  · exact fast59Shell37Block0
  · exact fast59Shell37Block1
  · exact fast59Shell37Block2
  · exact fast59Shell37Block3
  · exact fast59Shell37Block4
  · exact fast59Shell37Block5
  · exact fast59Shell37Block6
  · exact fast59Shell37Block7
  · exact fast59Shell37Block8
  · exact fast59Shell37Block9
  · exact fast59Shell37Block10
  · exact fast59Shell37Block11
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast59Shell38 : weightedShellBall 2 21742 38 = fast59Shells 38 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast59Shell39 : weightedShellBall 2 21742 39 = fast59Shells 39 := by decide +kernel

private def fast59Blocks40 : Fin 12 → Ball := ![⟨3613793216,648371864,4069⟩,⟨0,0,2242⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast59Shell40Block0 : fourCells 2 21742 40 0 = fast59Blocks40 0 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast59Shell40Block1 : fourCells 2 21742 40 1 = fast59Blocks40 1 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast59Shell40Block2 : fourCells 2 21742 40 2 = fast59Blocks40 2 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast59Shell40Block3 : fourCells 2 21742 40 3 = fast59Blocks40 3 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast59Shell40Block4 : fourCells 2 21742 40 4 = fast59Blocks40 4 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast59Shell40Block5 : fourCells 2 21742 40 5 = fast59Blocks40 5 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast59Shell40Block6 : fourCells 2 21742 40 6 = fast59Blocks40 6 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast59Shell40Block7 : fourCells 2 21742 40 7 = fast59Blocks40 7 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast59Shell40Block8 : fourCells 2 21742 40 8 = fast59Blocks40 8 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast59Shell40Block9 : fourCells 2 21742 40 9 = fast59Blocks40 9 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast59Shell40Block10 : fourCells 2 21742 40 10 = fast59Blocks40 10 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast59Shell40Block11 : fourCells 2 21742 40 11 = fast59Blocks40 11 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast59Shell40 : weightedShellBall 2 21742 40 = fast59Shells 40 := by
  apply shell_from_blocks 2 21742 40 fast59Blocks40 _ _ (by decide +kernel) (by decide +kernel)
  intro b
  fin_cases b
  · exact fast59Shell40Block0
  · exact fast59Shell40Block1
  · exact fast59Shell40Block2
  · exact fast59Shell40Block3
  · exact fast59Shell40Block4
  · exact fast59Shell40Block5
  · exact fast59Shell40Block6
  · exact fast59Shell40Block7
  · exact fast59Shell40Block8
  · exact fast59Shell40Block9
  · exact fast59Shell40Block10
  · exact fast59Shell40Block11

private def fast59Blocks41 : Fin 12 → Ball := ![⟨152424543,26656095,4864⟩,⟨0,0,4269⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast59Shell41Block0 : fourCells 2 21742 41 0 = fast59Blocks41 0 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast59Shell41Block1 : fourCells 2 21742 41 1 = fast59Blocks41 1 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast59Shell41Block2 : fourCells 2 21742 41 2 = fast59Blocks41 2 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast59Shell41Block3 : fourCells 2 21742 41 3 = fast59Blocks41 3 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast59Shell41Block4 : fourCells 2 21742 41 4 = fast59Blocks41 4 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast59Shell41Block5 : fourCells 2 21742 41 5 = fast59Blocks41 5 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast59Shell41Block6 : fourCells 2 21742 41 6 = fast59Blocks41 6 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast59Shell41Block7 : fourCells 2 21742 41 7 = fast59Blocks41 7 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast59Shell41Block8 : fourCells 2 21742 41 8 = fast59Blocks41 8 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast59Shell41Block9 : fourCells 2 21742 41 9 = fast59Blocks41 9 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast59Shell41Block10 : fourCells 2 21742 41 10 = fast59Blocks41 10 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast59Shell41Block11 : fourCells 2 21742 41 11 = fast59Blocks41 11 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast59Shell41 : weightedShellBall 2 21742 41 = fast59Shells 41 := by
  apply shell_from_blocks 2 21742 41 fast59Blocks41 _ _ (by decide +kernel) (by decide +kernel)
  intro b
  fin_cases b
  · exact fast59Shell41Block0
  · exact fast59Shell41Block1
  · exact fast59Shell41Block2
  · exact fast59Shell41Block3
  · exact fast59Shell41Block4
  · exact fast59Shell41Block5
  · exact fast59Shell41Block6
  · exact fast59Shell41Block7
  · exact fast59Shell41Block8
  · exact fast59Shell41Block9
  · exact fast59Shell41Block10
  · exact fast59Shell41Block11
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast59Shell42 : weightedShellBall 2 21742 42 = fast59Shells 42 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast59Shell43 : weightedShellBall 2 21742 43 = fast59Shells 43 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast59Shell44 : weightedShellBall 2 21742 44 = fast59Shells 44 := by decide +kernel

private def fast59Blocks45 : Fin 12 → Ball := ![⟨438,72,10067⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast59Shell45Block0 : fourCells 2 21742 45 0 = fast59Blocks45 0 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast59Shell45Block1 : fourCells 2 21742 45 1 = fast59Blocks45 1 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast59Shell45Block2 : fourCells 2 21742 45 2 = fast59Blocks45 2 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast59Shell45Block3 : fourCells 2 21742 45 3 = fast59Blocks45 3 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast59Shell45Block4 : fourCells 2 21742 45 4 = fast59Blocks45 4 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast59Shell45Block5 : fourCells 2 21742 45 5 = fast59Blocks45 5 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast59Shell45Block6 : fourCells 2 21742 45 6 = fast59Blocks45 6 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast59Shell45Block7 : fourCells 2 21742 45 7 = fast59Blocks45 7 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast59Shell45Block8 : fourCells 2 21742 45 8 = fast59Blocks45 8 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast59Shell45Block9 : fourCells 2 21742 45 9 = fast59Blocks45 9 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast59Shell45Block10 : fourCells 2 21742 45 10 = fast59Blocks45 10 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast59Shell45Block11 : fourCells 2 21742 45 11 = fast59Blocks45 11 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast59Shell45 : weightedShellBall 2 21742 45 = fast59Shells 45 := by
  apply shell_from_blocks 2 21742 45 fast59Blocks45 _ _ (by decide +kernel) (by decide +kernel)
  intro b
  fin_cases b
  · exact fast59Shell45Block0
  · exact fast59Shell45Block1
  · exact fast59Shell45Block2
  · exact fast59Shell45Block3
  · exact fast59Shell45Block4
  · exact fast59Shell45Block5
  · exact fast59Shell45Block6
  · exact fast59Shell45Block7
  · exact fast59Shell45Block8
  · exact fast59Shell45Block9
  · exact fast59Shell45Block10
  · exact fast59Shell45Block11
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast59Shell46 : weightedShellBall 2 21742 46 = fast59Shells 46 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast59Shell47 : weightedShellBall 2 21742 47 = fast59Shells 47 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast59Shell48 : weightedShellBall 2 21742 48 = fast59Shells 48 := by decide +kernel

private def fast59Blocks49 : Fin 12 → Ball := ![⟨0,0,15933⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast59Shell49Block0 : fourCells 2 21742 49 0 = fast59Blocks49 0 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast59Shell49Block1 : fourCells 2 21742 49 1 = fast59Blocks49 1 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast59Shell49Block2 : fourCells 2 21742 49 2 = fast59Blocks49 2 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast59Shell49Block3 : fourCells 2 21742 49 3 = fast59Blocks49 3 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast59Shell49Block4 : fourCells 2 21742 49 4 = fast59Blocks49 4 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast59Shell49Block5 : fourCells 2 21742 49 5 = fast59Blocks49 5 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast59Shell49Block6 : fourCells 2 21742 49 6 = fast59Blocks49 6 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast59Shell49Block7 : fourCells 2 21742 49 7 = fast59Blocks49 7 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast59Shell49Block8 : fourCells 2 21742 49 8 = fast59Blocks49 8 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast59Shell49Block9 : fourCells 2 21742 49 9 = fast59Blocks49 9 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast59Shell49Block10 : fourCells 2 21742 49 10 = fast59Blocks49 10 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast59Shell49Block11 : fourCells 2 21742 49 11 = fast59Blocks49 11 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast59Shell49 : weightedShellBall 2 21742 49 = fast59Shells 49 := by
  apply shell_from_blocks 2 21742 49 fast59Blocks49 _ _ (by decide +kernel) (by decide +kernel)
  intro b
  fin_cases b
  · exact fast59Shell49Block0
  · exact fast59Shell49Block1
  · exact fast59Shell49Block2
  · exact fast59Shell49Block3
  · exact fast59Shell49Block4
  · exact fast59Shell49Block5
  · exact fast59Shell49Block6
  · exact fast59Shell49Block7
  · exact fast59Shell49Block8
  · exact fast59Shell49Block9
  · exact fast59Shell49Block10
  · exact fast59Shell49Block11


end A263979EndpointRuntime
namespace A263979EndpointRuntime



private def fast59Blocks50 : Fin 12 → Ball := ![⟨0,0,17043⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast59Shell50Block0 : fourCells 2 21742 50 0 = fast59Blocks50 0 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast59Shell50Block1 : fourCells 2 21742 50 1 = fast59Blocks50 1 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast59Shell50Block2 : fourCells 2 21742 50 2 = fast59Blocks50 2 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast59Shell50Block3 : fourCells 2 21742 50 3 = fast59Blocks50 3 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast59Shell50Block4 : fourCells 2 21742 50 4 = fast59Blocks50 4 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast59Shell50Block5 : fourCells 2 21742 50 5 = fast59Blocks50 5 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast59Shell50Block6 : fourCells 2 21742 50 6 = fast59Blocks50 6 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast59Shell50Block7 : fourCells 2 21742 50 7 = fast59Blocks50 7 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast59Shell50Block8 : fourCells 2 21742 50 8 = fast59Blocks50 8 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast59Shell50Block9 : fourCells 2 21742 50 9 = fast59Blocks50 9 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast59Shell50Block10 : fourCells 2 21742 50 10 = fast59Blocks50 10 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast59Shell50Block11 : fourCells 2 21742 50 11 = fast59Blocks50 11 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast59Shell50 : weightedShellBall 2 21742 50 = fast59Shells 50 := by
  apply shell_from_blocks 2 21742 50 fast59Blocks50 _ _ (by decide +kernel) (by decide +kernel)
  intro b
  fin_cases b
  · exact fast59Shell50Block0
  · exact fast59Shell50Block1
  · exact fast59Shell50Block2
  · exact fast59Shell50Block3
  · exact fast59Shell50Block4
  · exact fast59Shell50Block5
  · exact fast59Shell50Block6
  · exact fast59Shell50Block7
  · exact fast59Shell50Block8
  · exact fast59Shell50Block9
  · exact fast59Shell50Block10
  · exact fast59Shell50Block11
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast59Shell51 : weightedShellBall 2 21742 51 = fast59Shells 51 := by decide +kernel

private def fast59Blocks52 : Fin 12 → Ball := ![⟨0,0,14021⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast59Shell52Block0 : fourCells 2 21742 52 0 = fast59Blocks52 0 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast59Shell52Block1 : fourCells 2 21742 52 1 = fast59Blocks52 1 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast59Shell52Block2 : fourCells 2 21742 52 2 = fast59Blocks52 2 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast59Shell52Block3 : fourCells 2 21742 52 3 = fast59Blocks52 3 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast59Shell52Block4 : fourCells 2 21742 52 4 = fast59Blocks52 4 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast59Shell52Block5 : fourCells 2 21742 52 5 = fast59Blocks52 5 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast59Shell52Block6 : fourCells 2 21742 52 6 = fast59Blocks52 6 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast59Shell52Block7 : fourCells 2 21742 52 7 = fast59Blocks52 7 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast59Shell52Block8 : fourCells 2 21742 52 8 = fast59Blocks52 8 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast59Shell52Block9 : fourCells 2 21742 52 9 = fast59Blocks52 9 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast59Shell52Block10 : fourCells 2 21742 52 10 = fast59Blocks52 10 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast59Shell52Block11 : fourCells 2 21742 52 11 = fast59Blocks52 11 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast59Shell52 : weightedShellBall 2 21742 52 = fast59Shells 52 := by
  apply shell_from_blocks 2 21742 52 fast59Blocks52 _ _ (by decide +kernel) (by decide +kernel)
  intro b
  fin_cases b
  · exact fast59Shell52Block0
  · exact fast59Shell52Block1
  · exact fast59Shell52Block2
  · exact fast59Shell52Block3
  · exact fast59Shell52Block4
  · exact fast59Shell52Block5
  · exact fast59Shell52Block6
  · exact fast59Shell52Block7
  · exact fast59Shell52Block8
  · exact fast59Shell52Block9
  · exact fast59Shell52Block10
  · exact fast59Shell52Block11

private def fast59Blocks53 : Fin 12 → Ball := ![⟨0,0,16909⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast59Shell53Block0 : fourCells 2 21742 53 0 = fast59Blocks53 0 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast59Shell53Block1 : fourCells 2 21742 53 1 = fast59Blocks53 1 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast59Shell53Block2 : fourCells 2 21742 53 2 = fast59Blocks53 2 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast59Shell53Block3 : fourCells 2 21742 53 3 = fast59Blocks53 3 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast59Shell53Block4 : fourCells 2 21742 53 4 = fast59Blocks53 4 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast59Shell53Block5 : fourCells 2 21742 53 5 = fast59Blocks53 5 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast59Shell53Block6 : fourCells 2 21742 53 6 = fast59Blocks53 6 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast59Shell53Block7 : fourCells 2 21742 53 7 = fast59Blocks53 7 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast59Shell53Block8 : fourCells 2 21742 53 8 = fast59Blocks53 8 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast59Shell53Block9 : fourCells 2 21742 53 9 = fast59Blocks53 9 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast59Shell53Block10 : fourCells 2 21742 53 10 = fast59Blocks53 10 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast59Shell53Block11 : fourCells 2 21742 53 11 = fast59Blocks53 11 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast59Shell53 : weightedShellBall 2 21742 53 = fast59Shells 53 := by
  apply shell_from_blocks 2 21742 53 fast59Blocks53 _ _ (by decide +kernel) (by decide +kernel)
  intro b
  fin_cases b
  · exact fast59Shell53Block0
  · exact fast59Shell53Block1
  · exact fast59Shell53Block2
  · exact fast59Shell53Block3
  · exact fast59Shell53Block4
  · exact fast59Shell53Block5
  · exact fast59Shell53Block6
  · exact fast59Shell53Block7
  · exact fast59Shell53Block8
  · exact fast59Shell53Block9
  · exact fast59Shell53Block10
  · exact fast59Shell53Block11
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast59Shell54 : weightedShellBall 2 21742 54 = fast59Shells 54 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast59Shell55 : weightedShellBall 2 21742 55 = fast59Shells 55 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast59Shell56 : weightedShellBall 2 21742 56 = fast59Shells 56 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast59Shell57 : weightedShellBall 2 21742 57 = fast59Shells 57 := by decide +kernel

private def fast59Blocks58 : Fin 12 → Ball := ![⟨0,0,18600⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast59Shell58Block0 : fourCells 2 21742 58 0 = fast59Blocks58 0 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast59Shell58Block1 : fourCells 2 21742 58 1 = fast59Blocks58 1 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast59Shell58Block2 : fourCells 2 21742 58 2 = fast59Blocks58 2 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast59Shell58Block3 : fourCells 2 21742 58 3 = fast59Blocks58 3 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast59Shell58Block4 : fourCells 2 21742 58 4 = fast59Blocks58 4 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast59Shell58Block5 : fourCells 2 21742 58 5 = fast59Blocks58 5 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast59Shell58Block6 : fourCells 2 21742 58 6 = fast59Blocks58 6 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast59Shell58Block7 : fourCells 2 21742 58 7 = fast59Blocks58 7 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast59Shell58Block8 : fourCells 2 21742 58 8 = fast59Blocks58 8 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast59Shell58Block9 : fourCells 2 21742 58 9 = fast59Blocks58 9 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast59Shell58Block10 : fourCells 2 21742 58 10 = fast59Blocks58 10 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast59Shell58Block11 : fourCells 2 21742 58 11 = fast59Blocks58 11 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast59Shell58 : weightedShellBall 2 21742 58 = fast59Shells 58 := by
  apply shell_from_blocks 2 21742 58 fast59Blocks58 _ _ (by decide +kernel) (by decide +kernel)
  intro b
  fin_cases b
  · exact fast59Shell58Block0
  · exact fast59Shell58Block1
  · exact fast59Shell58Block2
  · exact fast59Shell58Block3
  · exact fast59Shell58Block4
  · exact fast59Shell58Block5
  · exact fast59Shell58Block6
  · exact fast59Shell58Block7
  · exact fast59Shell58Block8
  · exact fast59Shell58Block9
  · exact fast59Shell58Block10
  · exact fast59Shell58Block11
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast59Shell59 : weightedShellBall 2 21742 59 = fast59Shells 59 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast59Shell60 : weightedShellBall 2 21742 60 = fast59Shells 60 := by decide +kernel


end A263979EndpointRuntime
namespace A263979EndpointRuntime



set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast59Shells_correct : ∀ n : Fin 61, weightedShellBall 2 21742 n.val = fast59Shells n := by
  intro n
  fin_cases n
  · exact fast59Shell0
  · exact fast59Shell1
  · exact fast59Shell2
  · exact fast59Shell3
  · exact fast59Shell4
  · exact fast59Shell5
  · exact fast59Shell6
  · exact fast59Shell7
  · exact fast59Shell8
  · exact fast59Shell9
  · exact fast59Shell10
  · exact fast59Shell11
  · exact fast59Shell12
  · exact fast59Shell13
  · exact fast59Shell14
  · exact fast59Shell15
  · exact fast59Shell16
  · exact fast59Shell17
  · exact fast59Shell18
  · exact fast59Shell19
  · exact fast59Shell20
  · exact fast59Shell21
  · exact fast59Shell22
  · exact fast59Shell23
  · exact fast59Shell24
  · exact fast59Shell25
  · exact fast59Shell26
  · exact fast59Shell27
  · exact fast59Shell28
  · exact fast59Shell29
  · exact fast59Shell30
  · exact fast59Shell31
  · exact fast59Shell32
  · exact fast59Shell33
  · exact fast59Shell34
  · exact fast59Shell35
  · exact fast59Shell36
  · exact fast59Shell37
  · exact fast59Shell38
  · exact fast59Shell39
  · exact fast59Shell40
  · exact fast59Shell41
  · exact fast59Shell42
  · exact fast59Shell43
  · exact fast59Shell44
  · exact fast59Shell45
  · exact fast59Shell46
  · exact fast59Shell47
  · exact fast59Shell48
  · exact fast59Shell49
  · exact fast59Shell50
  · exact fast59Shell51
  · exact fast59Shell52
  · exact fast59Shell53
  · exact fast59Shell54
  · exact fast59Shell55
  · exact fast59Shell56
  · exact fast59Shell57
  · exact fast59Shell58
  · exact fast59Shell59
  · exact fast59Shell60

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private def endpointCert59 : endpointGuard 2 9 true := by
  have h := endpointSum_eq_table 2 21742 fast59Shells fast59Shells_correct
  unfold endpointGuard
  rw [show endpointMilli 2 9 true = 21742 by decide, h]
  decide +kernel

end A263979EndpointRuntime
theorem OMA.solution : OMA.R_oeis_a263979_R1_H2_R1_H3_R1_H2_R1_H1_R1_H4_R1.H3 := by
  intro i hbounds
  have h (b : Bool) : A263979Quadrature.endpointGuard 2 i b := by
    apply (A263979EndpointRuntime.endpointGuard_agrees 2 i b).mp
    have ih : i=8 ∨ i=9 := by
      have e : i.val = 8 ∨ i.val = 9 := by omega
      rcases e with e|e
      · exact Or.inl (Fin.ext e)
      · exact Or.inr (Fin.ext e)
    rcases ih with rfl|rfl <;> cases b
    · exact A263979EndpointRuntime.endpointCert56
    · exact A263979EndpointRuntime.endpointCert57
    · exact A263979EndpointRuntime.endpointCert58
    · exact A263979EndpointRuntime.endpointCert59
  simpa [A263979Hecke.thetaUpper,A263979Hecke.harmonicTheta,
    A263979Hecke.thetaGeneratorTerm,A263979Known.left,A263979Known.right,
    A263979Known.upperMillis] using A263979Quadrature.sign_at 2 i h
