import OMAReductions.R_mo_89219_R1
import Mathlib

namespace H1_Part
/-!
# Interval bounds at every minimax branching factor

The rational interval certificates cover branching factors 4 through 83.
For larger branching factors, a cut near the interior fixed point yields a
positive score on an interval and a geometric bound on the remaining tail.

The iterate, derivative, and interval hypotheses below are from @Oceanswave's
merged H3 proof, `proofs/mo-89219.R1.H3.lean`.
https://github.com/lefttosolve2/open-math-agents/blob/f9bb78b92c4f2e6d546ec9475d62a92d1e950f75/proofs/mo-89219.R1.H3.lean
Source problem: https://mathoverflow.net/questions/89219
-/

namespace MinimaxArity
open Set

noncomputable def U (k : ℕ) (z : ℝ) := 1-(1-z^(k+1))^(k+1)
noncomputable def B (k n : ℕ) := (U k)^[n]
noncomputable def v (k : ℕ) (z : ℝ) := (k+1:ℕ)*z^k
noncomputable def speed (k : ℕ) (z : ℝ) := ((k+1:ℕ):ℝ)^2*(z*(1-z^(k+1)))^k

theorem pow_deriv (k : ℕ) (z : ℝ) : HasDerivAt (fun y : ℝ => y^(k+1)) (v k z) z := by
  convert (hasDerivAt_id z).pow (k+1) using 1 <;> first | rfl | simp [v]
theorem U_deriv (k : ℕ) (z : ℝ) : HasDerivAt (U k) (speed k z) z := by
  have h := (hasDerivAt_const z (1:ℝ)).sub (((hasDerivAt_const z (1:ℝ)).sub (pow_deriv k z)).pow (k+1))
  convert h using 1 <;> try rfl
  simp [speed,v,mul_pow]
  ring
theorem U_cont (k : ℕ) : Continuous (U k) := by unfold U; fun_prop
theorem U_step (k n : ℕ) (z : ℝ) : B k (n+1) z=U k (B k n z) := Function.iterate_succ_apply' _ _ _

theorem U_r {k : ℕ} {r : ℝ} (hr : r^(k+1)=1-r) : U k r=r := by simp [U,hr]
theorem U_one (k : ℕ) : U k 1=1 := by simp [U]

theorem U_le (k : ℕ) {x y : ℝ} (hx : 0≤x) (xy : x≤y) (hy : y≤1) : U k x≤U k y := by
  have h : y^(k+1) ≤ 1 := pow_le_one₀ (hx.trans xy) hy
  exact sub_le_sub_left (pow_le_pow_left₀ (sub_nonneg.mpr h)
    (sub_le_sub_left (pow_le_pow_left₀ hx xy _) 1) _) 1
theorem B_mem (k n : ℕ) {r z : ℝ} (hr₀ : 0≤r) (hr : r^(k+1)=1-r) (hz : z ∈ Icc r 1) :
    B k n z ∈ Icc r 1 := by
  induction n with
  | zero => exact hz
  | succ n ih =>
    rw [U_step]
    exact ⟨U_r hr ▸ U_le k hr₀ ih.1 ih.2,U_one k ▸ U_le k (hr₀.trans ih.1) ih.2 le_rfl⟩

noncomputable def score (k : ℕ) (w z : ℝ) :=
    v k w*((U k (U k z))^(k+1)-2*(U k z)^(k+1)+z^(k+1)) - (U k (U k z)-2*U k z+z)

theorem speed_dec (k : ℕ) {r x y : ℝ} (h₀ : 0≤r) (hr : r^(k+1)=1-r) (hx : r≤x) (xy : x≤y) (hy : y≤1) :
    speed k y ≤ speed k x := by
  rcases eq_or_lt_of_le xy with rfl|xy
  · exact le_rfl
  obtain ⟨s,hs,hslope⟩ := exists_hasDerivAt_eq_slope (fun z : ℝ => z-z^(k+2)) (fun z => 1-v (k+1) z) xy
    (by fun_prop) (fun z _ => (hasDerivAt_id z).sub (pow_deriv (k+1) z))
  have bern := one_add_mul_sub_le_pow (by linarith : -1 ≤ r) (k+1)
  have hp := pow_le_pow_left₀ h₀ (hx.trans hs.1.le) (k+1)
  have hcrit : 1 ≤ ((k+1:ℕ)+1:ℝ)*r^(k+1) := by
    rw [hr] at bern ⊢
    push_cast at *
    linarith only [bern]
  have d : 1-v (k+1) s ≤ 0 := by
    change 1-((k+1+1:ℕ):ℝ)*s^(k+1) ≤ 0
    push_cast at *
    linarith only [mul_le_mul_of_nonneg_left hp (show 0≤(k:ℝ)+1+1 by positivity),hcrit]
  have delta := (eq_div_iff (sub_ne_zero.mpr xy.ne')).mp hslope
  have nn := mul_nonpos_of_nonpos_of_nonneg d (sub_nonneg.mpr xy.le)
  have core : y*(1-y^(k+1)) ≤ x*(1-x^(k+1)) := by
    rw [pow_succ y (k+1),pow_succ x (k+1)] at delta
    linarith only [delta,nn]
  have yn := h₀.trans (hx.trans xy.le)
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (mul_nonneg yn (sub_nonneg.mpr (pow_le_one₀ yn hy))) core k) (sq_nonneg _)

def HasBands (k : ℕ) : Prop :=
  ∃ r a b t γ β : ℝ, 0<r ∧ r^(k+1)=1-r ∧ r≤a ∧ a≤b ∧ b≤t ∧ t<1 ∧ 0<γ ∧ 0<β ∧
    (∀ w ∈ Icc r 1, ∀ z ∈ Icc r t, 0 ≤ score k w z) ∧
    (∀ w ∈ Icc r 1, ∀ z ∈ Icc a b, γ ≤ score k w z) ∧
    (∀ w ∈ Icc r 1, ∀ z ∈ Icc t 1, -β ≤ score k w z) ∧
    β*(1-B k 3 t) < γ*(B k 3 b-B k 3 a)

end MinimaxArity

namespace MinimaxSmall

open Set MinimaxArity

def C {R : Type*} [Ring R] (c : ℕ) (x : R) : R := 1 - (1 - x^c)^c

def dd {R : Type*} [Semiring R] : ℕ → R → R → R
  | 0, _, _ => 0
  | k+1, x, y => y * dd k x y + x^k

theorem pow_diff {R : Type*} [CommRing R] (c : ℕ) (x y : R) :
    y^c-x^c = (y-x)*dd c x y := by
  induction c with
  | zero => simp [dd]
  | succ c ih =>
    rw [pow_succ, pow_succ, dd]
    linear_combination y * ih

theorem dd_pos (c : ℕ) {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) : 0 ≤ dd c x y := by
  induction c with
  | zero => exact le_rfl
  | succ c ih => exact add_nonneg (mul_nonneg hy ih) (pow_nonneg hx _)

theorem dd_le (c : ℕ) {x y X Y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (xx : x ≤ X) (yy : y ≤ Y) :
    dd c x y ≤ dd c X Y := by
  induction c with
  | zero => exact le_rfl
  | succ c ih =>
    exact add_le_add (mul_le_mul yy ih (dd_pos c hx hy) (hy.trans yy)) (pow_le_pow_left₀ hx xx _)

def raw {R : Type*} [Ring R] (c : ℕ) (s z : R) : R :=
  s*((C c (C c z))^c-2*(C c z)^c+z^c)-(C c (C c z)-2*C c z+z)

def factored {R : Type*} [Ring R] (c : ℕ) (s z : R) : R :=
  dd c z (C c z)*dd c (1-(C c z)^c) (1-z^c)*
    (s*dd c (C c z) (C c (C c z))-1)-s*dd c z (C c z)+1

theorem factor_identity (c : ℕ) (s z : ℝ) :
    raw c s z = (C c z-z)*factored c s z := by
  have hv : C c (C c z)-C c z =
      (C c z-z)*dd c z (C c z)*dd c (1-(C c z)^c) (1-z^c) := by
    calc
      _ = (1-z^c)^c-(1-(C c z)^c)^c := by unfold C; ring
      _ = ((1-z^c)-(1-(C c z)^c))*dd c (1-(C c z)^c) (1-z^c) := pow_diff _ _ _
      _ = ((C c z)^c-z^c)*dd c (1-(C c z)^c) (1-z^c) := by ring
      _ = _ := by rw [pow_diff]
  have h := pow_diff c (C c z) (C c (C c z))
  rw [hv] at h
  unfold raw factored
  linear_combination s*h - s*(pow_diff c z (C c z)) - hv

def grid : ℚ := 4294967296

def down (x : ℚ) : ℚ :=
  max 0 (min 1 (((Int.floor (x*grid) : ℤ) : ℚ) / grid))

def up (x : ℚ) : ℚ :=
  min 1 (max 0 (((Int.ceil (x*grid) : ℤ) : ℚ) / grid))

theorem down_bounds (x : ℚ) (hx : x ∈ Icc 0 1) : down x ∈ Icc 0 x := by
  have hp : 0 < grid := by norm_num [grid]
  have hb := (div_le_iff₀ hp).mpr (Int.floor_le (x * grid))
  exact ⟨le_max_left .., max_le hx.1 ((min_le_right ..).trans hb)⟩

theorem up_bounds (x : ℚ) (hx : x ∈ Icc 0 1) : up x ∈ Icc x 1 := by
  have hp : 0 < grid := by norm_num [grid]
  have hb := (le_div_iff₀ hp).mpr (Int.le_ceil (x * grid))
  exact ⟨le_min hx.2 (hb.trans (le_max_right ..)), min_le_left ..⟩

def loU (c : ℕ) (z : ℚ) : ℚ := 1 - up ((1-down (z^c))^c)

def hiU (c : ℕ) (z : ℚ) : ℚ := 1 - down ((1-up (z^c))^c)

theorem pow_mem {R : Type*} [Field R] [LinearOrder R] [IsStrictOrderedRing R] {x : R} (hx : x ∈ Icc 0 1) (c : ℕ) :
    x^c ∈ Icc 0 1 := ⟨pow_nonneg hx.1 _, pow_le_one₀ hx.1 hx.2⟩

theorem reflect_mem {R : Type*} [Field R] [LinearOrder R] [IsStrictOrderedRing R] {x : R} (hx : x ∈ Icc 0 1) :
    1-x ∈ Icc 0 1 := ⟨sub_nonneg.mpr hx.2, sub_le_self _ hx.1⟩

theorem C_mem (c : ℕ) {x : ℝ} (hx : x ∈ Icc 0 1) : C c x ∈ Icc 0 1 :=
  reflect_mem (pow_mem (reflect_mem (pow_mem hx c)) c)

theorem C_le (c : ℕ) {x y : ℝ} (hx : 0 ≤ x) (hxy : x ≤ y) (hy : y ≤ 1) : C c x ≤ C c y := by
  have h : y^c ≤ 1 := pow_le_one₀ (hx.trans hxy) hy
  exact sub_le_sub_left (pow_le_pow_left₀ (sub_nonneg.mpr h)
    (sub_le_sub_left (pow_le_pow_left₀ hx hxy _) 1) _) 1

theorem loU_bound (c : ℕ) (l : ℚ) (hl : l ∈ Icc 0 1) : 0 ≤ loU c l ∧ loU c l ≤ C c l := by
  have hd := down_bounds (l^c) (pow_mem hl c)
  have low : down (l^c) ∈ Icc 0 1 := ⟨hd.1,hd.2.trans (pow_mem hl c).2⟩
  have hh := up_bounds ((1-down (l^c))^c) (pow_mem (reflect_mem low) c)
  exact ⟨sub_nonneg.mpr hh.2, sub_le_sub_left
    ((pow_le_pow_left₀ (reflect_mem (pow_mem hl c)).1 (sub_le_sub_left hd.2 1) c).trans hh.1) 1⟩

theorem hiU_bound (c : ℕ) (h : ℚ) (hh : h ∈ Icc 0 1) : C c h ≤ hiU c h ∧ hiU c h ≤ 1 := by
  have hu := up_bounds (h^c) (pow_mem hh c)
  have high : up (h^c) ∈ Icc 0 1 := ⟨(pow_mem hh c).1.trans hu.1,hu.2⟩
  have hl := down_bounds ((1-up (h^c))^c) (pow_mem (reflect_mem high) c)
  exact ⟨sub_le_sub_left
    (hl.2.trans (pow_le_pow_left₀ (reflect_mem high).1 (sub_le_sub_left hu.1 1) c)) 1,
    sub_le_self _ hl.1⟩

theorem bracket (c : ℕ) (l h : ℚ) (z : ℝ) (hl : 0 ≤ l) (lz : (l:ℝ) ≤ z)
    (zh : z ≤ (h:ℝ)) (hh : h ≤ 1) :
    0 ≤ loU c l ∧ (loU c l:ℝ) ≤ C c z ∧ C c z ≤ (hiU c h:ℝ) ∧ hiU c h ≤ 1 := by
  have lh : l ≤ h := by exact_mod_cast lz.trans zh
  have l0 : (0:ℝ) ≤ l := by exact_mod_cast hl
  have h1 : (h:ℝ) ≤ 1 := by exact_mod_cast hh
  have hlow := loU_bound c l ⟨hl,lh.trans hh⟩
  have hhigh := hiU_bound c h ⟨hl.trans lh,hh⟩
  have left : (loU c l:ℝ) ≤ C c (l:ℝ) := by
    unfold C at hlow ⊢
    exact_mod_cast hlow.2
  have right : C c (h:ℝ) ≤ (hiU c h:ℝ) := by
    unfold C at hhigh ⊢
    exact_mod_cast hhigh.1
  exact ⟨hlow.1,left.trans (C_le c l0 lz (zh.trans h1)),
    (C_le c (l0.trans lz) zh h1).trans right,hhigh.2⟩

def factorBase (c : ℕ) (s l : ℚ) : ℚ :=
  s*dd c (loU c l) (loU c (loU c l))-1

def factorLow (c : ℕ) (s l h : ℚ) : ℚ :=
  dd c l (loU c l)*dd c (1-up ((hiU c h)^c)) (1-up (h^c))*factorBase c s l
    -s*dd c h (hiU c h)+1

theorem cast_dd (c : ℕ) (x y : ℚ) : ((dd c x y : ℚ) : ℝ) = dd c (x:ℝ) (y:ℝ) := by
  induction c with
  | zero => simp [dd]
  | succ c ih => simp [dd,ih]

theorem factor_bound (c : ℕ) (s l h : ℚ) (z : ℝ) (hs : 0 ≤ s) (hl : 0 ≤ l)
    (lz : (l:ℝ) ≤ z) (zh : z ≤ (h:ℝ)) (hh : h ≤ 1) (hp : 0 ≤ factorBase c s l) :
    (factorLow c s l h : ℝ) ≤ factored c (s:ℝ) z := by
  have br := bracket c l h z hl lz zh hh
  have br₂ := bracket c (loU c l) (hiU c h) (C c z) br.1 br.2.1 br.2.2.1 br.2.2.2
  have hl' : (0:ℝ) ≤ l := by exact_mod_cast hl
  have h0 := hl'.trans lz
  have h1 : z ≤ 1 := zh.trans (by exact_mod_cast hh)
  have lh : l ≤ h := by exact_mod_cast lz.trans zh
  have um := C_mem c (show z ∈ Icc 0 1 from ⟨h0,h1⟩)
  have ulo : (0:ℝ) ≤ loU c l := by exact_mod_cast br.1
  have ull : (0:ℝ) ≤ loU c (loU c l) := by exact_mod_cast br₂.1
  have uhi : (0:ℝ) ≤ hiU c h := um.1.trans br.2.2.1
  have uhi₀ : 0 ≤ hiU c h := by exact_mod_cast uhi
  have h0q := hl.trans lh
  have ap := up_bounds ((hiU c h)^c) (pow_mem ⟨uhi₀,br.2.2.2⟩ c)
  have bp := up_bounds (h^c) (pow_mem ⟨h0q,hh⟩ c)
  have ua : (0:ℝ) ≤ (1-up ((hiU c h)^c):ℚ) := by exact_mod_cast (sub_nonneg.mpr ap.2)
  have ub : (0:ℝ) ≤ (1-up (h^c):ℚ) := by exact_mod_cast (sub_nonneg.mpr bp.2)
  have a : ((1-up ((hiU c h)^c):ℚ):ℝ) ≤ 1-(C c z)^c := by
    push_cast
    exact sub_le_sub_left ((pow_le_pow_left₀ um.1 br.2.2.1 c).trans (by exact_mod_cast ap.1)) 1
  have b : ((1-up (h^c):ℚ):ℝ) ≤ 1-z^c := by
    push_cast
    exact sub_le_sub_left ((pow_le_pow_left₀ h0 zh c).trans (by exact_mod_cast bp.1)) 1
  have f₁ := dd_le c hl' ulo lz br.2.1
  have f₂ := dd_le c ua ub a b
  have one : 0 ≤ (s:ℝ) := by exact_mod_cast hs
  have ddK := mul_le_mul f₁ f₂ (dd_pos c ua ub) (dd_pos c h0 um.1)
  have tk := sub_le_sub_right (mul_le_mul_of_nonneg_left (dd_le c ulo ull br.2.1 br₂.2.1) one) 1
  have tail := mul_le_mul_of_nonneg_left (dd_le c h0 um.1 zh br.2.2.1) one
  have tp : 0 ≤ s*dd c (loU c l) (loU c (loU c l))-1 := hp
  have tp' : (0:ℝ) ≤ (s:ℝ)*dd c (loU c l:ℝ) (loU c (loU c l):ℝ)-1 := by
    simpa only [Rat.cast_nonneg, Rat.cast_sub,Rat.cast_mul,Rat.cast_one,cast_dd] using
      (show (0:ℝ) ≤ (s*dd c (loU c l) (loU c (loU c l))-1:ℚ) by exact_mod_cast tp)
  have coeff := mul_nonneg (dd_pos c h0 um.1) (dd_pos c (ua.trans a) (ub.trans b))
  unfold factorLow factorBase factored
  push_cast [cast_dd]
  push_cast at ddK
  linarith only [mul_le_mul ddK tk tp' coeff, tail]

def cell (c : ℕ) (s g l h : ℚ) : Bool :=
  let d := loU c l-h
  decide (0 ≤ factorBase c s l ∧ 0 ≤ factorLow c s l h ∧
    (0<g → 0 ≤ d ∧ g ≤ d*factorLow c s l h))

def check (c : ℕ) (s g : ℚ) : ℕ → ℚ → ℚ → Bool
  | 0,l,h => cell c s g l h
  | n+1,l,h => cell c s g l h ||
    (check c s g n l ((l+h)/2) && check c s g n ((l+h)/2) h)

theorem cell_sound (c : ℕ) (s g l h : ℚ) (z : ℝ) (hs : 0 ≤ s) (hg : 0 ≤ g)
    (hl : 0 ≤ l) (lz : (l:ℝ) ≤ z) (zh : z ≤ (h:ℝ)) (hh : h ≤ 1)
    (increasing : z ≤ C c z) (pass : cell c s g l h=true) : (g:ℝ) ≤ raw c (s:ℝ) z := by
  simp only [cell,decide_eq_true_eq] at pass
  obtain ⟨hbase, hfactor, hmid⟩ := pass
  have fl := factor_bound c s l h z hs hl lz zh hh hbase
  have nonneg : (0:ℝ) ≤ (factorLow c s l h:ℝ) := by exact_mod_cast hfactor
  rw [factor_identity]
  rcases eq_or_lt_of_le hg with hzero|hpos
  · rw [← hzero, Rat.cast_zero]
    exact mul_nonneg (sub_nonneg.mpr increasing) (nonneg.trans fl)
  · obtain ⟨hd, hprod⟩ := hmid hpos
    have below := (bracket c l h z hl lz zh hh).2.1
    have leDelta : ((loU c l-h:ℚ):ℝ) ≤ C c z-z := by push_cast; linarith only [below,zh]
    have prod : (g:ℝ) ≤ ((loU c l-h:ℚ):ℝ)*(factorLow c s l h:ℝ) := by exact_mod_cast hprod
    exact prod.trans (mul_le_mul leDelta fl nonneg (sub_nonneg.mpr increasing))

theorem check_sound (c : ℕ) (s g : ℚ) (depth : ℕ) (l h : ℚ) (z : ℝ)
    (hs : 0 ≤ s) (hg : 0 ≤ g) (hl : 0 ≤ l) (lz : (l:ℝ) ≤ z) (zh : z ≤ (h:ℝ)) (hh : h ≤ 1)
    (increasing : z ≤ C c z) (pass : check c s g depth l h=true) :
    (g:ℝ) ≤ raw c (s:ℝ) z := by
  induction depth generalizing l h with
  | zero => exact cell_sound c s g l h z hs hg hl lz zh hh increasing pass
  | succ n ih =>
    simp only [check,Bool.or_eq_true,Bool.and_eq_true] at pass
    rcases pass with ok|⟨passL, passR⟩
    · exact cell_sound c s g l h z hs hg hl lz zh hh increasing ok
    · have lh : l ≤ h := by exact_mod_cast lz.trans zh
      by_cases mid : z ≤ (((l+h)/2:ℚ):ℝ)
      · exact ih l _ hl lz mid (by linarith) passL
      · exact ih _ h (by linarith) (le_of_lt (lt_of_not_ge mid)) zh hh passR

theorem U_above (k : ℕ) {r z : ℝ} (hr0 : 0 ≤ r) (hr : r^(k+1)=1-r)
    (hrz : r ≤ z) (hz : z ≤ 1) : z ≤ U k z := by
  rcases eq_or_lt_of_le hrz with rfl|hrz
  · rw [U_r hr]
  rcases eq_or_lt_of_le hz with rfl|hz
  · rw [U_one]
  obtain ⟨x,hx,dx⟩ := exists_hasDerivAt_eq_slope (U k) (speed k) hrz
    (U_cont k).continuousOn (fun z _ => U_deriv k z)
  obtain ⟨y,hy,dy⟩ := exists_hasDerivAt_eq_slope (U k) (speed k) hz
    (U_cont k).continuousOn (fun z _ => U_deriv k z)
  have dec := speed_dec k hr0 hr hx.1.le (hx.2.le.trans hy.1.le) hy.2.le
  have dx' := (eq_div_iff (sub_ne_zero.mpr hrz.ne')).mp dx
  have dy' := (eq_div_iff (sub_ne_zero.mpr hz.ne')).mp dy
  rw [U_r hr] at dx'
  rw [U_one] at dy'
  by_contra! h
  have sx : speed k x < 1 := by
    by_contra! h'
    linarith only [dx', h, mul_le_mul_of_nonneg_right h' (sub_nonneg.mpr hrz.le)]
  have sy : 1 < speed k y := by
    by_contra! h'
    linarith only [dy', h, mul_le_mul_of_nonneg_right h' (sub_nonneg.mpr hz.le)]
  exact (not_lt_of_ge dec) (sx.trans sy)

theorem interpolation (c : ℕ) (s s₀ s₁ g z : ℝ) (lo : s₀ ≤ s) (hi : s ≤ s₁)
    (a : g ≤ raw c s₀ z) (b : g ≤ raw c s₁ z) : g ≤ raw c s z := by
  unfold raw at *
  by_cases sign : 0 ≤ (C c (C c z))^c-2*(C c z)^c+z^c
  · linarith only [a,mul_le_mul_of_nonneg_right lo sign]
  · linarith only [b,mul_le_mul_of_nonpos_right hi (le_of_not_ge sign)]

theorem tail (k : ℕ) {r w z : ℝ} (hr0 : 0 ≤ r) (hr : r^(k+1)=1-r)
    (w_mem : w∈Icc r 1) (z_mem : z∈Icc r 1) :
    -((k+1:ℕ):ℝ)-1 ≤ score k w z := by
  let c := k+1
  have zz := C_mem c (show z∈Icc 0 1 from ⟨hr0.trans z_mem.1,z_mem.2⟩)
  have AA := C_mem c zz
  have zC : z ≤ C c z := U_above k hr0 hr z_mem.1 z_mem.2
  have CzCC : C c z ≤ C c (C c z) := C_le c (hr0.trans z_mem.1) zC zz.2
  have p := pow_le_pow_left₀ zz.1 CzCC c
  have q := pow_le_one₀ (n:=c) zz.1 zz.2
  have zp := pow_nonneg (hr0.trans z_mem.1) c
  have P : (-1:ℝ) ≤ (C c (C c z))^c-2*(C c z)^c+z^c := by linarith only [p,q,zp]
  have Q : C c (C c z)-2*C c z+z ≤ 1 := by linarith only [AA.2,zz.1,zC]
  have v_pos : 0 ≤ v k w := mul_nonneg (Nat.cast_nonneg _) (pow_nonneg (hr0.trans w_mem.1) _)
  have v_le : v k w ≤ (c:ℝ) := by
    unfold v
    simpa only [mul_one] using mul_le_mul_of_nonneg_left
      (pow_le_one₀ (n:=k) (hr0.trans w_mem.1) w_mem.2) (Nat.cast_nonneg (α:=ℝ) c)
  change -(c:ℝ)-1 ≤ raw c (v k w) z
  unfold raw
  linarith only [mul_le_mul_of_nonneg_left P v_pos,Q,v_le]

def lowerThree (c : ℕ) (z : ℚ) := loU c (loU c (loU c z))
def upperThree (c : ℕ) (z : ℚ) := hiU c (hiU c (hiU c z))

theorem three_bounds (k : ℕ) {z : ℚ} (hz : z∈Icc 0 1) :
    (lowerThree (k+1) z:ℝ) ≤ B k 3 (z:ℝ) ∧ B k 3 (z:ℝ) ≤ (upperThree (k+1) z:ℝ) := by
  let c := k+1
  have a := bracket c z z (z:ℝ) hz.1 le_rfl le_rfl hz.2
  have b := bracket c (loU c z) (hiU c z) (C c (z:ℝ)) a.1 a.2.1 a.2.2.1 a.2.2.2
  have d := bracket c (loU c (loU c z)) (hiU c (hiU c z)) (C c (C c (z:ℝ))) b.1 b.2.1 b.2.2.1 b.2.2.2
  exact ⟨d.2.1,d.2.2.1⟩

structure Bands where
  lo : ℚ
  hi : ℚ
  a : ℚ
  b : ℚ
  t : ℚ

def gamma : ℚ := 1/50

def valid (c : ℕ) (d : Bands) : Prop :=
  0<d.lo ∧ d.lo ≤ d.hi ∧ d.hi ≤ d.a ∧ d.a ≤ d.b ∧ d.b ≤ d.t ∧ d.t<1 ∧
  d.lo^c+d.lo ≤ 1 ∧ 1 ≤ d.hi^c+d.hi ∧
  check c (c*d.lo^(c-1)) 0 10 d.lo d.t=true ∧
  check c c 0 10 d.lo d.t=true ∧
  check c (c*d.lo^(c-1)) gamma 10 d.a d.b=true ∧
  check c c gamma 10 d.a d.b=true ∧
  (c+1)*(1-lowerThree c d.t)<gamma*(lowerThree c d.b-upperThree c d.a)

theorem valid_bands (k : ℕ) (d : Bands) (h : valid (k+1) d) : HasBands k := by
  obtain ⟨l0,lh,ha,ab,bt,t1,lv,hv,low₀,low₁,mid₀,mid₁,comparison⟩ := h
  let c := k+1
  let f := fun z : ℝ => z^c+z
  obtain ⟨r, hrb, hrv⟩ := intermediate_value_Icc (by exact_mod_cast lh : (d.lo:ℝ) ≤ d.hi)
    (show ContinuousOn f _ from (show Continuous f by dsimp [f]; fun_prop).continuousOn)
    (show (1:ℝ) ∈ Icc (f d.lo) (f d.hi) by
      constructor <;> dsimp [f,c] <;> exact_mod_cast (by assumption))
  have hr : r^c=1-r := by change r^c+r=1 at hrv; linarith
  have hr₀ : 0<r := lt_of_lt_of_le (by exact_mod_cast l0) hrb.1
  have ra : r ≤ d.a := hrb.2.trans (by exact_mod_cast ha)
  have l0' : (0:ℝ) ≤ d.lo := by exact_mod_cast l0.le
  have t1' : (d.t:ℝ)<1 := by exact_mod_cast t1
  have ab' : (d.a:ℝ) ≤ d.b := by exact_mod_cast ab
  have bt' : (d.b:ℝ) ≤ d.t := by exact_mod_cast bt
  have hwcomp (w : ℝ) (hw : w∈Icc r 1) :
      ((c*(d.lo)^(c-1):ℚ):ℝ) ≤ v k w ∧ v k w ≤ (c:ℝ) := by
    have wl : (d.lo:ℝ) ≤ w := hrb.1.trans hw.1
    have cs : 0 ≤ (c:ℝ) := Nat.cast_nonneg _
    have w0 := l0'.trans wl
    constructor
    · push_cast
      exact mul_le_mul_of_nonneg_left
        (show (d.lo:ℝ)^k ≤ w^k from pow_le_pow_left₀ l0' wl _) cs
    · unfold v
      simpa only [mul_one] using mul_le_mul_of_nonneg_left (pow_le_one₀ (n:=k) w0 hw.2) cs
  refine ⟨r,d.a,d.b,d.t,gamma,(c:ℝ)+1,hr₀,hr,ra,ab',bt',t1',
    by norm_num [gamma],by positivity,?_,?_,?_,?_⟩
  · intro w hw z hz
    have hcomp := hwcomp w hw
    have iz := U_above k hr₀.le hr hz.1 (hz.2.trans t1'.le)
    change 0 ≤ raw c (v k w) z
    have bound₀ := check_sound c (c*d.lo^(c-1)) 0 10 d.lo d.t z (by positivity) le_rfl
      l0.le (hrb.1.trans hz.1) hz.2 t1.le iz low₀
    have bound₁ := check_sound c c 0 10 d.lo d.t z (by positivity) le_rfl
      l0.le (hrb.1.trans hz.1) hz.2 t1.le iz low₁
    simpa using interpolation c (v k w) _ _ _ z hcomp.1 hcomp.2 bound₀
      (by exact_mod_cast bound₁)
  · intro w hw z hz
    have hcomp := hwcomp w hw
    have iz := U_above k hr₀.le hr (ra.trans hz.1) (hz.2.trans (bt'.trans t1'.le))
    change (gamma:ℝ) ≤ raw c (v k w) z
    have an : 0 ≤ d.a := l0.le.trans (lh.trans ha)
    have b1 : d.b ≤ 1 := bt.trans t1.le
    have bound₀ := check_sound c (c*d.lo^(c-1)) gamma 10 d.a d.b z (by positivity)
      (by norm_num [gamma]) an hz.1 hz.2 b1 iz mid₀
    have bound₁ := check_sound c c gamma 10 d.a d.b z (by positivity)
      (by norm_num [gamma]) an hz.1 hz.2 b1 iz mid₁
    exact interpolation c (v k w) _ _ _ z hcomp.1 hcomp.2 bound₀ (by exact_mod_cast bound₁)
  · intro w hw z hz
    have ht := ra.trans (ab'.trans bt')
    have tail' := tail k hr₀.le hr hw (show z ∈ Icc r 1 from ⟨ht.trans hz.1,hz.2⟩)
    convert tail' using 1; ring
  · have at0 : d.a∈Icc 0 1 := ⟨l0.le.trans (lh.trans ha),(ab.trans bt).trans t1.le⟩
    have bt0 : d.b∈Icc 0 1 := ⟨at0.1.trans ab,bt.trans t1.le⟩
    have tt0 : d.t∈Icc 0 1 := ⟨bt0.1.trans bt,t1.le⟩
    have ha' := (three_bounds k at0).2
    have hb' := (three_bounds k bt0).1
    have ht' := (three_bounds k tt0).1
    have comp : ((c:ℝ)+1)*(1-(lowerThree c d.t:ℝ)) <
        (gamma:ℝ)*((lowerThree c d.b:ℝ)-(upperThree c d.a:ℝ)) := by exact_mod_cast comparison
    have nonneg : (0:ℝ) ≤ gamma := by norm_num [gamma]
    have cpos : (0:ℝ) ≤ (c:ℝ)+1 := by positivity
    exact (mul_le_mul_of_nonneg_left (sub_le_sub_left ht' 1) cpos).trans_lt
      (comp.trans_le (mul_le_mul_of_nonneg_left (sub_le_sub hb' ha') nonneg))

def data (k : ℕ) : Bands :=
  match k with
  | 3 => ⟨724491/1000000, 724492/1000000, 734480/1000000, 752373/1000000, 825000/1000000⟩
  | 4 => ⟨754877/1000000, 754878/1000000, 760949/1000000, 772054/1000000, 835000/1000000⟩
  | 5 => ⟨778089/1000000, 778090/1000000, 782129/1000000, 789628/1000000, 844000/1000000⟩
  | 6 => ⟨796544/1000000, 796545/1000000, 799406/1000000, 804780/1000000, 852000/1000000⟩
  | 7 => ⟨811652/1000000, 811653/1000000, 813776/1000000, 817800/1000000, 860000/1000000⟩
  | 8 => ⟨824300/1000000, 824301/1000000, 825934/1000000, 829051/1000000, 866000/1000000⟩
  | 9 => ⟨835079/1000000, 835080/1000000, 836370/1000000, 838851/1000000, 872000/1000000⟩
  | 10 => ⟨844397/1000000, 844398/1000000, 845442/1000000, 847460/1000000, 878000/1000000⟩
  | 11 => ⟨852550/1000000, 852551/1000000, 853412/1000000, 855083/1000000, 882000/1000000⟩
  | 12 => ⟨859756/1000000, 859757/1000000, 860478/1000000, 861883/1000000, 887000/1000000⟩
  | 13 => ⟨866180/1000000, 866181/1000000, 866793/1000000, 867990/1000000, 891000/1000000⟩
  | 14 => ⟨871950/1000000, 871951/1000000, 872476/1000000, 873508/1000000, 895000/1000000⟩
  | 15 => ⟨877166/1000000, 877167/1000000, 877623/1000000, 878521/1000000, 888335/1000000⟩
  | 16 => ⟨881910/1000000, 881911/1000000, 882309/1000000, 883097/1000000, 892332/1000000⟩
  | 17 => ⟨886245/1000000, 886246/1000000, 886597/1000000, 887294/1000000, 896007/1000000⟩
  | 18 => ⟨890225/1000000, 890226/1000000, 890538/1000000, 891159/1000000, 899401/1000000⟩
  | 19 => ⟨893895/1000000, 893896/1000000, 894175/1000000, 894731/1000000, 902547/1000000⟩
  | 20 => ⟨897291/1000000, 897292/1000000, 897543/1000000, 898044/1000000, 905471/1000000⟩
  | 21 => ⟨900445/1000000, 900446/1000000, 900672/1000000, 901126/1000000, 908198/1000000⟩
  | 22 => ⟨903382/1000000, 903383/1000000, 903589/1000000, 904002/1000000, 910749/1000000⟩
  | 23 => ⟨906127/1000000, 906128/1000000, 906315/1000000, 906692/1000000, 913140/1000000⟩
  | 24 => ⟨908697/1000000, 908698/1000000, 908869/1000000, 909215/1000000, 915388/1000000⟩
  | 25 => ⟨911110/1000000, 911111/1000000, 911269/1000000, 911586/1000000, 917505/1000000⟩
  | 26 => ⟨913381/1000000, 913382/1000000, 913527/1000000, 913820/1000000, 919502/1000000⟩
  | 27 => ⟨915522/1000000, 915523/1000000, 915657/1000000, 915929/1000000, 921391/1000000⟩
  | 28 => ⟨917546/1000000, 917547/1000000, 917671/1000000, 917923/1000000, 923181/1000000⟩
  | 29 => ⟨919461/1000000, 919462/1000000, 919577/1000000, 919812/1000000, 924879/1000000⟩
  | 30 => ⟨921277/1000000, 921278/1000000, 921385/1000000, 921604/1000000, 926493/1000000⟩
  | 31 => ⟨923001/1000000, 923002/1000000, 923103/1000000, 923307/1000000, 928028/1000000⟩
  | _ => ⟨0,0,0,0,0⟩

set_option maxRecDepth 16000 in
set_option maxHeartbeats 12000000 in
theorem data_valid (k : ℕ) (lo : 3 ≤ k) (hi : k ≤ 31) : valid (k+1) (data k) := by
  interval_cases k <;> unfold valid <;> decide +kernel

theorem hasBands_small (k : ℕ) (lo : 3 ≤ k) (hi : k ≤ 31) : HasBands k :=
  valid_bands k (data k) (data_valid k lo hi)


end MinimaxSmall

namespace MinimaxModerate

open MinimaxSmall

/-- Rational certificates for the finite range below the large-arity cutoff. -/
def data (k : ℕ) : Bands :=
  match k with
  | 32 => ⟨92464200/100000000, 92464201/100000000, 92482495/100000000, 92492892/100000000, 92949274/100000000⟩
  | 33 => ⟨92620430/100000000, 92620431/100000000, 92637601/100000000, 92647368/100000000, 93088972/100000000⟩
  | 34 => ⟨92769436/100000000, 92769437/100000000, 92785582/100000000, 92794775/100000000, 93222456/100000000⟩
  | 35 => ⟨92911732/100000000, 92911733/100000000, 92926943/100000000, 92935610/100000000, 93350155/100000000⟩
  | 36 => ⟨93047783/100000000, 93047784/100000000, 93062137/100000000, 93070323/100000000, 93472455/100000000⟩
  | 37 => ⟨93178012/100000000, 93178013/100000000, 93191579/100000000, 93199322/100000000, 93589709/100000000⟩
  | 38 => ⟨93302803/100000000, 93302804/100000000, 93315646/100000000, 93322981/100000000, 93702238/100000000⟩
  | 39 => ⟨93422505/100000000, 93422506/100000000, 93434680/100000000, 93441639/100000000, 93810338/100000000⟩
  | 40 => ⟨93537439/100000000, 93537440/100000000, 93548997/100000000, 93555608/100000000, 93914277/100000000⟩
  | 41 => ⟨93647898/100000000, 93647899/100000000, 93658884/100000000, 93665173/100000000, 94014303/100000000⟩
  | 42 => ⟨93754150/100000000, 93754151/100000000, 93764606/100000000, 93770595/100000000, 94110644/100000000⟩
  | 43 => ⟨93856442/100000000, 93856443/100000000, 93866405/100000000, 93872117/100000000, 94203511/100000000⟩
  | 44 => ⟨93955003/100000000, 93955004/100000000, 93964508/100000000, 93969959/100000000, 94293096/100000000⟩
  | 45 => ⟨94050042/100000000, 94050043/100000000, 94059119/100000000, 94064329/100000000, 94379580/100000000⟩
  | 46 => ⟨94141754/100000000, 94141755/100000000, 94150432/100000000, 94155415/100000000, 94463128/100000000⟩
  | 47 => ⟨94230319/100000000, 94230320/100000000, 94238622/100000000, 94243394/100000000, 94543896/100000000⟩
  | 48 => ⟨94315903/100000000, 94315904/100000000, 94323856/100000000, 94328430/100000000, 94622025/100000000⟩
  | 49 => ⟨94398661/100000000, 94398662/100000000, 94406286/100000000, 94410673/100000000, 94697651/100000000⟩
  | 50 => ⟨94478738/100000000, 94478739/100000000, 94486055/100000000, 94490267/100000000, 94770896/100000000⟩
  | 51 => ⟨94556267/100000000, 94556268/100000000, 94563295/100000000, 94567341/100000000, 94841877/100000000⟩
  | 52 => ⟨94631375/100000000, 94631376/100000000, 94638129/100000000, 94642021/100000000, 94910703/100000000⟩
  | 53 => ⟨94704177/100000000, 94704178/100000000, 94710674/100000000, 94714419/100000000, 94977474/100000000⟩
  | 54 => ⟨94774784/100000000, 94774785/100000000, 94781038/100000000, 94784645/100000000, 95042287/100000000⟩
  | 55 => ⟨94843297/100000000, 94843298/100000000, 94849321/100000000, 94852798/100000000, 95105229/100000000⟩
  | 56 => ⟨94909813/100000000, 94909814/100000000, 94915620/100000000, 94918973/100000000, 95166385/100000000⟩
  | 57 => ⟨94974421/100000000, 94974422/100000000, 94980023/100000000, 94983259/100000000, 95225833/100000000⟩
  | 58 => ⟨95037206/100000000, 95037207/100000000, 95042614/100000000, 95045738/100000000, 95283647/100000000⟩
  | 59 => ⟨95098249/100000000, 95098250/100000000, 95103471/100000000, 95106490/100000000, 95339897/100000000⟩
  | 60 => ⟨95157622/100000000, 95157623/100000000, 95162670/100000000, 95165589/100000000, 95394648/100000000⟩
  | 61 => ⟨95215398/100000000, 95215399/100000000, 95220279/100000000, 95223103/100000000, 95447962/100000000⟩
  | 62 => ⟨95271643/100000000, 95271644/100000000, 95276365/100000000, 95279098/100000000, 95499898/100000000⟩
  | 63 => ⟨95326418/100000000, 95326419/100000000, 95330990/100000000, 95333637/100000000, 95550511/100000000⟩
  | 64 => ⟨95379785/100000000, 95379786/100000000, 95384213/100000000, 95386778/100000000, 95599853/100000000⟩
  | 65 => ⟨95431798/100000000, 95431799/100000000, 95436089/100000000, 95438576/100000000, 95647974/100000000⟩
  | 66 => ⟨95482511/100000000, 95482512/100000000, 95486672/100000000, 95489084/100000000, 95694920/100000000⟩
  | 67 => ⟨95531975/100000000, 95531976/100000000, 95536011/100000000, 95538351/100000000, 95740736/100000000⟩
  | 68 => ⟨95580236/100000000, 95580237/100000000, 95584153/100000000, 95586425/100000000, 95785465/100000000⟩
  | 69 => ⟨95627341/100000000, 95627342/100000000, 95631143/100000000, 95633350/100000000, 95829145/100000000⟩
  | 70 => ⟨95673331/100000000, 95673332/100000000, 95677025/100000000, 95679169/100000000, 95871816/100000000⟩
  | 71 => ⟨95718248/100000000, 95718249/100000000, 95721838/100000000, 95723922/100000000, 95913514/100000000⟩
  | 72 => ⟨95762130/100000000, 95762131/100000000, 95765620/100000000, 95767648/100000000, 95954273/100000000⟩
  | 73 => ⟨95805015/100000000, 95805016/100000000, 95808409/100000000, 95810382/100000000, 95994125/100000000⟩
  | 74 => ⟨95846938/100000000, 95846939/100000000, 95850240/100000000, 95852160/100000000, 96033102/100000000⟩
  | 75 => ⟨95887931/100000000, 95887932/100000000, 95891145/100000000, 95893015/100000000, 96071234/100000000⟩
  | 76 => ⟨95928027/100000000, 95928028/100000000, 95931157/100000000, 95932978/100000000, 96108550/100000000⟩
  | 77 => ⟨95967257/100000000, 95967258/100000000, 95970305/100000000, 95972079/100000000, 96145076/100000000⟩
  | 78 => ⟨96005648/100000000, 96005649/100000000, 96008619/100000000, 96010348/100000000, 96180838/100000000⟩
  | 79 => ⟨96043230/100000000, 96043231/100000000, 96046125/100000000, 96047811/100000000, 96215861/100000000⟩
  | 80 => ⟨96080028/100000000, 96080029/100000000, 96082851/100000000, 96084495/100000000, 96250169/100000000⟩
  | 81 => ⟨96116067/100000000, 96116068/100000000, 96118821/100000000, 96120425/100000000, 96283785/100000000⟩
  | 82 => ⟨96151373/100000000, 96151374/100000000, 96154059/100000000, 96155625/100000000, 96316730/100000000⟩

  | _ => ⟨0,0,0,0,0⟩

set_option maxRecDepth 16000 in
set_option maxHeartbeats 12000000 in
private theorem valid_32_43 (k : ℕ) (lo : 32 ≤ k) (hi : k ≤ 43) :
    valid (k+1) (data k) := by
  interval_cases k <;> unfold valid <;> decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 12000000 in
private theorem valid_44_55 (k : ℕ) (lo : 44 ≤ k) (hi : k ≤ 55) :
    valid (k+1) (data k) := by
  interval_cases k <;> unfold valid <;> decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 12000000 in
private theorem valid_56_67 (k : ℕ) (lo : 56 ≤ k) (hi : k ≤ 67) :
    valid (k+1) (data k) := by
  interval_cases k <;> unfold valid <;> decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 12000000 in
private theorem valid_68_82 (k : ℕ) (lo : 68 ≤ k) (hi : k ≤ 82) :
    valid (k+1) (data k) := by
  interval_cases k <;> unfold valid <;> decide +kernel

theorem hasBands_moderate (k : ℕ) (lo : 32 ≤ k) (hi : k ≤ 82) :
    MinimaxArity.HasBands k := by
  apply valid_bands k (data k)
  by_cases h43 : k ≤ 43
  · exact valid_32_43 k lo h43
  by_cases h55 : k ≤ 55
  · exact valid_44_55 k (by omega) h55
  by_cases h67 : k ≤ 67
  · exact valid_56_67 k (by omega) h67
  exact valid_68_82 k (by omega) hi


end MinimaxModerate

open Set

namespace MinimaxArity

private theorem derivative_slope (k : ℕ) {x y : ℝ} (hxy : x < y) :
    ∃ ξ ∈ Ioo x y, U k y - U k x = speed k ξ * (y - x) := by
  obtain ⟨ξ, hξ, h⟩ := exists_hasDerivAt_eq_slope (U k) (speed k) hxy
    (U_cont k).continuousOn (fun z _ => U_deriv k z)
  exact ⟨ξ, hξ, ((eq_div_iff (sub_ne_zero.mpr hxy.ne')).mp h).symm⟩

theorem power_slope (k : ℕ) {x y : ℝ} (hxy : x < y) :
    ∃ ξ ∈ Ioo x y, y ^ (k + 1) - x ^ (k + 1) = v k ξ * (y - x) := by
  obtain ⟨ξ, hξ, h⟩ := exists_hasDerivAt_eq_slope (fun z : ℝ => z ^ (k + 1))
    (v k) hxy (by fun_prop) (fun z _ => pow_deriv k z)
  exact ⟨ξ, hξ, ((eq_div_iff (sub_ne_zero.mpr hxy.ne')).mp h).symm⟩

private theorem v_le_v (k : ℕ) {x y : ℝ} (hx : 0 ≤ x) (hxy : x ≤ y) :
    v k x ≤ v k y := by
  unfold v
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hx hxy _) (by positivity)

theorem v_upper (k : ℕ) {x : ℝ} (hx : 0 ≤ x) (hx' : x ≤ 1) :
    v k x ≤ (k + 1 : ℕ) := by
  unfold v
  exact mul_le_of_le_one_right (by positivity) (pow_le_one₀ hx hx')

theorem speed_at_fixed (k : ℕ) {r : ℝ} (hr : r ^ (k + 1) = 1-r) :
    speed k r = (v k r)^2 := by
  simp only [speed,v,hr,sub_sub_cancel,mul_pow,pow_two]
  ring

private theorem slopes_bounds (k : ℕ) {r q x y : ℝ}
    (hr : 0 < r) (hr' : r ^ (k + 1) = 1-r) (hq : q ≤ 1) (hs : 2 ≤ speed k q)
    (hx : r ≤ x) (hxy : x ≤ y) (hy : y ≤ q) :
    2 * (y-x) ≤ U k y - U k x ∧ U k y - U k x ≤ (v k r)^2 * (y-x) := by
  rcases eq_or_lt_of_le hxy with rfl | hlt
  · simp
  obtain ⟨ξ, hξ, heq⟩ := derivative_slope k hlt
  have hlow := hs.trans (speed_dec k hr.le hr' (hx.trans hξ.1.le)
    (hξ.2.le.trans hy) hq)
  have hhigh := speed_dec k hr.le hr' le_rfl (hx.trans hξ.1.le) (hξ.2.le.trans (hy.trans hq))
  rw [speed_at_fixed k hr'] at hhigh
  rw [heq]
  exact ⟨mul_le_mul_of_nonneg_right hlow (sub_nonneg.mpr hxy),
    mul_le_mul_of_nonneg_right hhigh (sub_nonneg.mpr hxy)⟩

private theorem score_ge_increment (k : ℕ) {r q t w z : ℝ}
    (hr : 0 < r) (hr' : r^(k+1)=1-r) (hq : q ≤ 1)
    (hs : 2 ≤ speed k q) (hv : 2 ≤ v k r)
    (htq : t ≤ q) (hvt : U k t = q) (hw : w ∈ Icc r 1) (hz : z ∈ Icc r t) :
    U k z-z ≤ score k w z := by
  have hzq := hz.2.trans htq
  have hUzq : U k z ≤ q :=
    (U_le k (hr.le.trans hz.1) hz.2 (htq.trans hq)).trans_eq hvt
  have hzU : z ≤ U k z := by
    have hp := (slopes_bounds k hr hr' hq hs le_rfl hz.1 hzq).1
    rw [U_r hr'] at hp
    linarith only [hp,hz.1]
  rcases eq_or_lt_of_le hzU with he | hlt
  · simp [score, ← he]
    ring_nf
    simp
  have hA := (slopes_bounds k hr hr' hq hs hz.1 hzU hUzq).1
  have hU : U k z < U k (U k z) := by linarith
  obtain ⟨x,hx,ex⟩ := power_slope k hlt
  obtain ⟨y,hy,ey⟩ := power_slope k hU
  have hxv : 2 ≤ v k x := hv.trans (v_le_v k hr.le (hz.1.trans hx.1.le))
  have hwv : 2 ≤ v k w := hv.trans (v_le_v k hr.le hw.1)
  have hxy : v k x ≤ v k y :=
    v_le_v k (hr.le.trans (hz.1.trans hx.1.le)) (hx.2.le.trans hy.1.le)
  let A := U k z-z
  let D := U k (U k z)-U k z
  have hD : 2 * A ≤ D := hA
  have hAn : 0 ≤ A := sub_nonneg.mpr hzU
  have hDn : 0 ≤ D := by linarith
  have hd : A ≤ D - A := by linarith
  have hvx : 1 ≤ v k w * v k x - 1 := by nlinarith
  have m1 := mul_le_mul_of_nonneg_right hvx (sub_nonneg.mpr (show A ≤ D by linarith))
  have m2 : 0 ≤ v k w * (v k y-v k x) * D :=
    mul_nonneg (mul_nonneg (by linarith) (sub_nonneg.mpr hxy)) hDn
  have escore : score k w z = (v k w * v k x-1)*(D-A) + v k w*(v k y-v k x)*D := by
    unfold score
    dsimp [A,D]
    linear_combination v k w * (ey - ex)
  rw [escore]
  linarith only [m1,m2,hd]

private theorem score_tail (k : ℕ) {r w z : ℝ}
    (hr : 0 < r) (hr' : r^(k+1)=1-r) (hw : w ∈ Icc r 1) (hz : z ∈ Icc r 1) :
    -(2*((k+1:ℕ):ℝ)+2) ≤ score k w z := by
  have h₁ : U k z ∈ Icc r 1 := by simpa [B] using B_mem k 1 hr.le hr' hz
  have h₂ : U k (U k z) ∈ Icc r 1 := by simpa [B] using B_mem k 1 hr.le hr' h₁
  have hc := v_upper k (hr.le.trans hw.1) hw.2
  have wn : 0 ≤ w := hr.le.trans hw.1
  have vn : 0 ≤ v k w := by unfold v; positivity
  have htwo : -2 ≤ (U k (U k z))^(k+1)-2*(U k z)^(k+1)+z^(k+1) := by
    linarith only [pow_nonneg (hr.le.trans h₂.1) (k+1),
      pow_nonneg (hr.le.trans hz.1) (k+1), pow_le_one₀ (hr.le.trans h₁.1) h₁.2 (n:=k+1)]
  unfold score
  linarith only [mul_le_mul_of_nonneg_left htwo vn, hc, h₂.2, hr.le.trans h₁.1, hz.2]

theorem bands_of_cut_gamma (k : ℕ) {r q γ : ℝ}
    (hr : 1/2 ≤ r) (hr' : r^(k+1)=1-r)
    (hrq : r < q) (hq : q < 1)
    (hs : 2 ≤ speed k q) (hv : 2 ≤ v k r)
    (hγ : 0 < γ) (hwidth : γ ≤ (q-r)/(2*((v k r)^2+1)))
    (hsep : (2*((k+1:ℕ):ℝ)+2)*(1-U k (U k q)) <
      γ*(U k (U k q)-U k q)) :
    HasBands k := by
  have hr₀ : 0 < r := by linarith
  have hzid (x : ℝ) (hx : x ∈ Icc r q) : x ≤ U k x := by
    have hh := (slopes_bounds k hr₀ hr' hq.le hs le_rfl hx.1 hx.2).1
    rw [U_r hr'] at hh
    linarith [hx.1]
  obtain ⟨t, ht, hUt⟩ := intermediate_value_Icc hrq.le (U_cont k).continuousOn
    (show q ∈ Icc (U k r) (U k q) from ⟨by simpa only [U_r hr'] using hrq.le,
      hzid q ⟨hrq.le,le_rfl⟩⟩)
  obtain ⟨a, ha, hUa⟩ := intermediate_value_Icc ht.1 (U_cont k).continuousOn
    (show t ∈ Icc (U k r) (U k t) from ⟨by simpa only [U_r hr'] using ht.1,
      hzid t ht⟩)
  have haTrend := (slopes_bounds k hr₀ hr' hq.le hs le_rfl ha.1 (ha.2.trans ht.2)).1
  have htTrend := (slopes_bounds k hr₀ hr' hq.le hs le_rfl ht.1 ht.2).1
  rw [U_r hr',hUa] at haTrend
  rw [U_r hr',hUt] at htTrend
  have gap1 : (q-r)/2 ≤ q-a := by linarith
  have upper := (slopes_bounds k hr₀ hr' hq.le hs ha.1 ha.2 ht.2).2
  rw [hUa,hUt] at upper
  have hgap : (q-r)/(2*((v k r)^2+1)) ≤ t-a := by
    apply (div_le_iff₀ (by positivity)).2
    nlinarith only [gap1,upper]
  refine ⟨r,a,t,t,γ,2*((k+1:ℕ):ℝ)+2,
    hr₀,hr',ha.1,ha.2,le_rfl,ht.2.trans_lt hq,hγ,by positivity,?_,?_,?_,?_⟩
  · intro w hw z hz
    have h := score_ge_increment k hr₀ hr' hq.le hs hv ht.2 hUt hw hz
    linarith only [h,hzid z ⟨hz.1,hz.2.trans ht.2⟩]
  · intro w hw z hz
    have h := score_ge_increment k hr₀ hr' hq.le hs hv ht.2 hUt hw ⟨ha.1.trans hz.1,hz.2⟩
    have mono := (slopes_bounds k hr₀ hr' hq.le hs ha.1 hz.1 (hz.2.trans ht.2)).1
    rw [hUa] at mono
    linarith only [h,hwidth.trans hgap,mono,hz.1]
  · intro w hw z hz
    exact score_tail k hr₀ hr' hw ⟨ht.1.trans hz.1,hz.2⟩
  · simpa only [B,Function.iterate_succ_apply',Function.iterate_zero, id_eq,hUa,hUt] using hsep

theorem bands_of_cut (k : ℕ) {r q : ℝ}
    (hr : 1/2 ≤ r) (hr' : r^(k+1)=1-r)
    (hrq : r < q) (hq : q < 1)
    (hs : 2 ≤ speed k q) (hv : 2 ≤ v k r)
    (hwidth : 1/(8*((k+1:ℕ):ℝ)^4) ≤ (q-r)/(2*(((k+1:ℕ):ℝ)^2+1)))
    (hsep : (2*((k+1:ℕ):ℝ)+2)*(1-U k (U k q)) <
      (1/(8*((k+1:ℕ):ℝ)^4))*(U k (U k q)-U k q)) :
    HasBands k := by
  have h := v_upper k (show 0 ≤ r by linarith) ((hrq.trans hq).le)
  have hh := pow_le_pow_left₀ (show 0 ≤ v k r by linarith) h 2
  apply bands_of_cut_gamma k hr hr' hrq hq hs hv (by positivity) _ hsep
  exact hwidth.trans (div_le_div_of_nonneg_left (sub_nonneg.mpr hrq.le)
    (by positivity) (by linarith))

end MinimaxArity

open Set

namespace MinimaxArity

theorem bands_of_large_parameters (k : ℕ) (hk : 1 ≤ k) {r : ℝ}
    (hr : 1/2 ≤ r) (hr1 : r < 1) (hr' : r^(k+1)=1-r)
    (hL : 3 ≤ ((k+1:ℕ):ℝ)*(1-r))
    (hgeo : 16*((k+1:ℕ):ℝ)^7*(2/3:ℝ)^(k+1) < 1) :
    HasBands k := by
  let C := ((k+1:ℕ):ℝ)
  let L := C*(1-r)
  have C2 : 2 ≤ C := by dsimp [C]; exact_mod_cast (show 2 ≤ k+1 by omega)
  have C0 : 0 < C := by linarith
  have L3 : 3 ≤ L := hL
  have L0 : 0 < L := by linarith
  have r0 : 0 < r := by linarith
  have s0 : 0 < 1-r := sub_pos.mpr hr1
  have CL : L ≤ C/2 := by
    dsimp [L]
    nlinarith [mul_nonneg C0.le (show 0≤r-1/2 by linarith)]
  have Lsq : 9 ≤ L^2 := by nlinarith
  have epos : 0 < 2/L^2 := by positivity
  have eupper : 2/L^2 ≤ 2/9 :=
    div_le_div_of_nonneg_left (by norm_num) (by norm_num) Lsq
  have eone : 2/L^2 < 1 := eupper.trans_lt (by norm_num)
  let power := fun x : ℝ => x^(k+1)
  obtain ⟨p,hp,hpower⟩ := intermediate_value_Icc (show (0:ℝ)≤1 by norm_num)
    (show ContinuousOn power _ from (show Continuous power by fun_prop).continuousOn)
    (show 2/L^2 ∈ Icc (power 0) (power 1) from by
      simpa [power,zero_pow (Nat.succ_ne_zero k)] using
        (show 2/L^2 ∈ Icc (0:ℝ) 1 from ⟨epos.le,eone.le⟩))
  have hp0 : 0 < p := by
    rcases eq_or_lt_of_le hp.1 with he|h
    · subst p
      simp [power,zero_pow (Nat.succ_ne_zero k)] at hpower
      linarith
    · exact h
  have hp1 : p < 1 := by
    rcases eq_or_lt_of_le hp.2 with he|h
    · subst p
      simp [power] at hpower
      linarith
    · exact h
  have hpC : p^(k+1)=2/L^2 := hpower
  have hbnd : r^(k+1) < 1-r*p := by
    rw [hr']
    nlinarith only [mul_pos r0 (sub_pos.mpr hp1)]
  have hbnd' : 1-r*p < 1 := by linarith only [mul_pos r0 hp0]
  obtain ⟨q,hq,hqC⟩ := intermediate_value_Icc hr1.le
    (show ContinuousOn power _ from (show Continuous power by fun_prop).continuousOn)
    (show 1-r*p ∈ Icc (power r) (power 1) from by
      simpa [power] using (show 1-r*p ∈ Icc (r^(k+1)) 1 from ⟨hbnd.le,hbnd'.le⟩))
  change q^(k+1)=1-r*p at hqC
  have hrq : r < q := by
    rcases eq_or_lt_of_le hq.1 with he|h
    · subst q
      linarith only [hqC,hbnd]
    · exact h
  have hq1 : q < 1 := by
    rcases eq_or_lt_of_le hq.2 with he|h
    · subst q
      simp at hqC
      linarith only [hqC,mul_pos r0 hp0]
    · exact h
  have d : L ≤ v k r := by
    have h := mul_le_of_le_one_right (pow_nonneg r0.le k) hr1.le
    rw [←pow_succ,hr'] at h
    exact mul_le_mul_of_nonneg_left h C0.le
  have hs : 2 ≤ speed k q := by
    have hqr := pow_le_pow_left₀ r0.le hrq.le k
    have hpp := mul_le_of_le_one_right (pow_nonneg hp0.le k) hp1.le
    rw [←pow_succ,hpC] at hpp
    have rd := mul_le_mul_of_nonneg_right hqr (pow_nonneg r0.le k)
    have hcore : L^2 ≤ C^2*(q ^ k * r ^ k) := by
      have hdd := pow_le_pow_left₀ L0.le d 2
      dsimp [v] at hdd
      change L^2 ≤ (C*r^k)^2 at hdd
      nlinarith only [hdd,mul_le_mul_of_nonneg_left rd (sq_nonneg C)]
    have q0 : 0 ≤ q := r0.le.trans hrq.le
    have hprod : L^2 * (2/L^2) ≤ (C^2*(q^k*r^k))*p^k :=
      mul_le_mul hcore hpp epos.le (by positivity)
    have htwo : L^2*(2/L^2)=2 := by field_simp
    rw [htwo] at hprod
    unfold speed
    rw [hqC,sub_sub_cancel,mul_pow,mul_pow]
    change 2 ≤ C^2*(q^k*(r^k*p^k))
    nlinarith only [hprod]
  have hv : 2 ≤ v k r := (by norm_num : (2:ℝ)≤3).trans (L3.trans d)
  have rdiff : r*(1-p) ≤ C*(q-r) := by
    obtain ⟨ξ,hξ,he⟩ := power_slope k hrq
    have h := mul_le_mul_of_nonneg_right
      (v_upper k (r0.le.trans hξ.1.le) (hξ.2.le.trans hq.2)) (sub_nonneg.mpr hrq.le)
    change v k ξ * (q-r) ≤ C*(q-r) at h
    rw [hqC,hr'] at he
    nlinarith only [he,h]
  have pdiff : 7/9 ≤ C*(1-p) := by
    have bern := one_add_mul_sub_le_pow (by linarith : -1 ≤ p) (k+1)
    have hb : 1-C*(1-p) ≤ p^(k+1) := by
      change 1+C*(p-1) ≤ _ at bern
      nlinarith only [bern]
    linarith only [hb,hpC,eupper]
  have gap : (7/18:ℝ) ≤ C^2*(q-r) := by
    have h := mul_le_mul_of_nonneg_left rdiff C0.le
    have hu := mul_le_mul_of_nonneg_left pdiff r0.le
    nlinarith only [h,hu,hr]
  have hsquare : 4 ≤ C^2 := by nlinarith
  have width : 1/(8*C^4) ≤ (q-r)/(2*(C^2+1)) := by
    have d1 : 0<8*C^4 := by positivity
    have d2 : 0<2*(C^2+1) := by positivity
    refine (div_le_div_iff₀ d1 d2).2 ?_
    have hm := mul_le_mul_of_nonneg_left gap (show 0≤8*C^2 by positivity)
    nlinarith only [hm,hsquare]
  let ε := 1-U k q
  let τ := 1-U k (U k q)
  have eps : ε = 2/(C*L) := by
    dsimp [ε,U]
    rw [hqC,sub_sub_cancel,sub_sub_cancel,mul_pow,hr',hpC]
    dsimp [L]
    field_simp
  have eps0 : 0 < ε := by rw [eps]; positivity
  have eps1 : ε < 1 := by
    have cv : 6 ≤ C*L := by nlinarith
    rw [eps]
    exact (div_lt_one (mul_pos C0 L0)).2 (by linarith)
  have epLow : 4/C^2 ≤ ε := by
    rw [eps]
    refine (div_le_div_iff₀ (by positivity) (mul_pos C0 L0)).2 ?_
    nlinarith only [mul_le_mul_of_nonneg_left CL C0.le]
  have epHi : C*ε ≤ 2/3 := by
    rw [eps]
    have he : C*(2/(C*L)) = 2/L := by field_simp
    rw [he]
    exact div_le_div_of_nonneg_left (by norm_num) (by norm_num) L3
  have tau : τ ≤ (2/3:ℝ)^(k+1) := by
    have h1 : U k q = 1-ε := by dsimp [ε]; ring
    have h : 1-C*ε ≤ (1-ε)^(k+1) := by
      have hh := one_add_mul_sub_le_pow (by linarith : -1 ≤ 1-ε) (k+1)
      change 1+C*((1-ε)-1) ≤ _ at hh
      nlinarith only [hh]
    have hn : 0 ≤ 1-(1-ε)^(k+1) :=
      sub_nonneg.mpr (pow_le_one₀ (by linarith) (by linarith))
    have hbound : 1-(1-ε)^(k+1) ≤ 2/3 := by linarith only [h,epHi]
    dsimp [τ,U]
    change 1-U k (U k q) ≤ _
    rw [h1]
    simpa only [U,sub_sub_cancel] using pow_le_pow_left₀ hn hbound (k+1)
  have tau' : τ < 1/(16*C^7) := by
    apply tau.trans_lt
    apply (lt_div_iff₀ (by positivity)).2
    nlinarith only [hgeo]
  have gamma0 : 0 < 1/(8*C^4) := by positivity
  have gamma1 : 1/(8*C^4) ≤ 1 := by
    apply (div_le_one (by positivity)).2
    have h := pow_le_pow_left₀ (show (0:ℝ)≤1 by norm_num) (show 1≤C by linarith) 4
    norm_num at h
    linarith
  have coeff : 2*C+2+1/(8*C^4) ≤ 4*C := by linarith
  have point : U k (U k q)-U k q = ε-τ := by
    dsimp [ε,τ]
    ring
  have bound : (2*C+2+1/(8*C^4))*τ < (1/(8*C^4))*ε := by
    have one := mul_lt_mul_of_pos_left tau'
      (show 0 < 2*C+2+1/(8*C^4) by positivity)
    have two := mul_le_mul_of_nonneg_right coeff (show 0≤1/(16*C^7) by positivity)
    have three := mul_le_mul_of_nonneg_left epLow gamma0.le
    have compare : (4*C)*(1/(16*C^7)) < (1/(8*C^4))*(4/C^2) := by
      calc
        (4*C)*(1/(16*C^7)) = 1/(4*C^6) := by
          field_simp
          norm_num
        _ < 1/(2*C^6) := by
          apply one_div_lt_one_div_of_lt (by positivity)
          have hp : 0<C^6 := by positivity
          linarith
        _ = (1/(8*C^4))*(4/C^2) := by
          field_simp
          norm_num
    exact (one.trans_le two).trans (compare.trans_le three)
  apply bands_of_cut k hr hr' hrq hq1 hs hv width
  rw [point]
  change (2*C+2)*τ < (1/(8*C^4))*(ε-τ)
  linarith only [bound]

end MinimaxArity

namespace MinimaxArity

theorem linear_lower84 (c : ℕ) (hc : 84 ≤ c) {r s : ℝ}
    (hr : 1/2 ≤ r) (hr1 : r < 1) (hs : s = 1-r) (he : r^c = s) :
    3 ≤ (c : ℝ)*s := by
  have hc' : (84:ℝ) ≤ c := by exact_mod_cast hc
  have hr0 : 0 < r := by linarith
  have hs0 : 0 < s := by linarith
  have hcs0 : (0:ℝ) ≤ c := by positivity
  have aux : Real.exp (-(s/r)) ≤ r := by
    rw [Real.exp_neg, inv_le_iff_one_le_mul₀ (Real.exp_pos _)]
    have h := mul_le_mul_of_nonneg_left (Real.add_one_le_exp (s/r)) hr0.le
    have hrdiv : r*(s/r+1)=1 := by rw [hs]; field_simp; ring
    rwa [hrdiv] at h
  have aux' := pow_le_pow_left₀ (Real.exp_pos _).le aux c
  rw [← Real.exp_nat_mul,he] at aux'
  by_contra! hh
  have hsmall : s < 3/84 := by
    have h := mul_le_mul_of_nonneg_right hc' hs0.le
    linarith
  have hsmall' : (c:ℝ) * (-(s/r)) ≥ -(13/4) := by
    have h1 : (c:ℝ)*s ≤ (13/4)*r := by linarith
    have h2 := (div_le_iff₀ hr0).2 h1
    calc
      -(13/4:ℝ) ≤ -(((c:ℝ)*s)/r) := neg_le_neg h2
      _ = (c:ℝ)*(-(s/r)) := by ring
  have lower : Real.exp (-(13/4)) ≤ s :=
    (Real.exp_le_exp.mpr hsmall').trans aux'
  have upper : Real.exp (13/4) < 28 := by
    rw [show (13/4:ℝ)= (↑(3:ℕ))*1+1/4 by norm_num, Real.exp_add, Real.exp_nat_mul]
    have h1 : Real.exp 1 ^ (3:ℕ) < 21 := by
      have ht : Real.exp 1 < 11/4 := Real.exp_one_lt_d9.trans (by norm_num)
      exact (pow_lt_pow_left₀ ht (Real.exp_pos 1).le (by norm_num)).trans_le
        (by norm_num)
    have h2 : Real.exp (1/4) ≤ 4/3 := by
      convert Real.exp_bound_div_one_sub_of_interval (x := (1/4:ℝ))
        (by norm_num) (by norm_num) using 1
      norm_num
    calc
      Real.exp 1 ^ 3 * Real.exp (1/4) < 21 * Real.exp (1/4) :=
        mul_lt_mul_of_pos_right h1 (Real.exp_pos _)
      _ ≤ 21 * (4/3) := mul_le_mul_of_nonneg_left h2 (by norm_num)
      _ = 28 := by norm_num
  have hnum : (1/28:ℝ) < Real.exp (-(13/4)) := by
    rw [Real.exp_neg,one_div]
    exact (inv_lt_inv₀ (by norm_num) (Real.exp_pos _)).2 upper
  linarith only [hnum.trans_le lower,hsmall]

theorem geometric84 (c : ℕ) (hc : 84 ≤ c) :
    16*(c:ℝ)^7*(2/3:ℝ)^c < 1 := by
  induction c, hc using Nat.le_induction with
  | base => norm_num
  | succ n hn ih =>
    have hn' : (84:ℝ) ≤ n := by exact_mod_cast hn
    have hx : (n:ℝ)+1 ≤ (85/84)*(n:ℝ) := by linarith
    have ha : ((n:ℝ)+1)^7 ≤ ((85/84)*(n:ℝ))^7 :=
      pow_le_pow_left₀ (by positivity) hx 7
    have hnum : (85/84:ℝ)^7*(2/3) ≤ 1 := by norm_num
    rw [Nat.cast_succ,pow_succ]
    calc
      16*((n:ℝ)+1)^7*((2/3:ℝ)^n*(2/3))
          ≤ 16*((85/84)*(n:ℝ))^7*((2/3:ℝ)^n*(2/3)) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ha (by norm_num))
          (by positivity)
      _ = (16*(n:ℝ)^7*(2/3:ℝ)^n)*((85/84:ℝ)^7*(2/3)) := by rw [mul_pow]; ring
      _ ≤ 16*(n:ℝ)^7*(2/3:ℝ)^n := mul_le_of_le_one_right (by positivity) hnum
      _ < 1 := ih


end MinimaxArity

open Set

namespace MinimaxArity

theorem large_bands84 (k : ℕ) (hk : 84 ≤ k+1) : HasBands k := by
  let f := fun x : ℝ => x^(k+1)+x
  have hlo : f (1/2) ≤ 1 := by
    have h := pow_le_one₀ (n:=k) (show (0:ℝ) ≤ 1/2 by norm_num)
      (show (1/2:ℝ) ≤ 1 by norm_num)
    dsimp [f]
    rw [pow_succ]
    linarith
  have hhi : 1 ≤ f 1 := by simp [f]
  obtain ⟨r,hr,he⟩ := intermediate_value_Icc (show (1/2:ℝ)≤1 by norm_num)
    (show ContinuousOn f _ from (show Continuous f by fun_prop).continuousOn)
    (show (1:ℝ) ∈ Icc (f (1/2)) (f 1) from ⟨hlo,hhi⟩)
  have hr' : r^(k+1)=1-r := by dsimp [f] at he; linarith
  have hr1 : r < 1 := by
    rcases eq_or_lt_of_le hr.2 with h|h
    · subst r
      norm_num at hr'
    · exact h
  exact bands_of_large_parameters k (by omega) hr.1 hr1 hr'
    (linear_lower84 (k+1) hk hr.1 hr1 rfl hr') (geometric84 (k+1) hk)

end MinimaxArity

theorem h1_proof : OMA.R_mo_89219_R1.H1 := by
  intro k hk
  left
  change MinimaxArity.HasBands k
  by_cases small : k ≤ 31
  · exact MinimaxSmall.hasBands_small k hk small
  by_cases moderate : k ≤ 82
  · exact MinimaxModerate.hasBands_moderate k (by omega) moderate
  exact MinimaxArity.large_bands84 k (by omega)
end H1_Part

theorem OMA.solution : OMA.R_mo_89219_R1.H1 := H1_Part.h1_proof
