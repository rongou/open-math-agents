import FormalConjectures.Wikipedia.Hall
import Mathlib.Data.Nat.Sqrt

/-!
## Square-root coordinates for weak Hall

Write $x=t^2+r$ with $0\le r\le 2t$. With $k=2y-2t^3-3tr$ and
$a=3r^2-4tk$, the signed gap satisfies
$8(y^2-x^3)=r^3+2k^2-(2t^2+3r)a$.

The elementary estimate below handles the noncanonical quotient, zero
remainder, and small $r$. The remaining case uses one Euclidean residue
and its corresponding quotient for each pair $(t,r)$.
-/

namespace OMA.R_Hall_weak_hall_conjecture_R3

private theorem gap_identity (t r y : ℤ) :
    let k := 2*y - 2*t^3 - 3*t*r
    let a := 3*r^2 - 4*t*k
    8*(y^2 - (t^2+r)^3) = r^3 + 2*k^2 - (2*t^2+3*r)*a := by
  dsimp
  ring

private theorem nonpositive_coordinates {x y : ℤ} {C e : ℝ}
    (hC : 0 < C) (hsmall : C ≤ 1/32) (he : e ≤ 3)
    (hx : x ≤ 0) (hgap : y^2 ≠ x^3) :
    C * |(x : ℝ)|^e < |(y : ℝ)^2 - (x : ℝ)^3| := by
  by_cases hz : x = 0
  · have hone : (1:ℝ) ≤ |(y:ℝ)^2 - (x:ℝ)^3| := by
      exact_mod_cast Int.one_le_abs (sub_ne_zero.mpr hgap)
    have hw : C * |(x:ℝ)|^e ≤ C := by
      rw [hz, Int.cast_zero, abs_zero]
      simpa only [mul_one] using mul_le_mul_of_nonneg_left (Real.zero_rpow_le_one e) hC.le
    linarith only [hone,hw,hsmall]
  · have hx1 : 1 ≤ |(x : ℝ)| := by exact_mod_cast Int.one_le_abs hz
    have hxr : (x : ℝ) ≤ 0 := by exact_mod_cast hx
    have hpow : |(x:ℝ)|^e ≤ |(x:ℝ)|^3 := by
      have := Real.rpow_le_rpow_of_exponent_le hx1 (show e ≤ ((3:ℕ):ℝ) by norm_num; exact he)
      rwa [Real.rpow_natCast] at this
    have hcube : 0 < |(x:ℝ)|^3 := pow_pos (by linarith only [hx1]) _
    have habs : |(x:ℝ)|^3 ≤ |(y:ℝ)^2 - (x:ℝ)^3| := by
      rw [abs_of_nonpos hxr]
      calc
        _ = -(x:ℝ)^3 := by ring
        _ ≤ (y:ℝ)^2 - (x:ℝ)^3 := by nlinarith only [sq_nonneg (y:ℝ)]
        _ ≤ _ := le_abs_self _
    calc
      _ ≤ C * |(x:ℝ)|^3 := mul_le_mul_of_nonneg_left hpow hC.le
      _ < 1 * |(x:ℝ)|^3 := mul_lt_mul_of_pos_right (by linarith only [hsmall]) hcube
      _ ≤ _ := by simpa only [one_mul] using habs

/-- An elementary gap bound outside the remaining Euclidean residue range. -/
def H1 : Prop :=
  ∀ t r y : ℤ, 1 ≤ t → 0 ≤ r → r ≤ 2*t → 0 ≤ y →
    y^2 ≠ (t^2+r)^3 →
    let k := 2*y - 2*t^3 - 3*t*r
    let a := 3*r^2 - 4*t*k
    (k ≤ 0 ∨ a ≤ 0 ∨ 4*t ≤ a ∨ 8*r^3 ≤ t^2) →
    t ≤ |8*(y^2 - (t^2+r)^3)|

/-- The required bound on the residual quotient and remainder. -/
def H2 : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 < C ∧
    ∀ t r : ℤ, 1 ≤ t → 0 ≤ r → r ≤ 2*t → t^2 < 8*r^3 →
      let k := (3*r^2) / (4*t)
      let a := (3*r^2) % (4*t)
      let D : ℤ := r^3 + 2*k^2 - (2*t^2+3*r)*a
      0 < k → 0 < a → k % 2 = (t*r) % 2 → D ≠ 0 → |D| < t →
      8*C*((t^2+r : ℤ) : ℝ)^(2⁻¹-ε) < ((|D| : ℤ) : ℝ)

theorem elementary_bound : H1 := by
  intro t r y ht hr hrle hy hne k a heasy
  have hid : 8*(y^2-(t^2+r)^3) = r^3+2*k^2-(2*t^2+3*r)*a := gap_identity t r y
  have ht0 : 0 < t := by omega
  have ht2 : t ≤ t^2 := by
    nlinarith only [mul_nonneg ht0.le (show 0 ≤ t-1 by omega)]
  have hr3 : 0 ≤ r^3 := pow_nonneg hr 3
  by_cases hk : k ≤ 0
  · let L := 2*t^3+3*t*r
    have hlin : 2*y ≤ L := by
      dsimp [k] at hk
      dsimp [L]
      linarith only [hk]
    have ht3 : t ≤ t^3 := by
      nlinarith only [ht2, mul_nonneg (sq_nonneg t) (show 0 ≤ t-1 by omega)]
    have hLt : t ≤ L := by
      dsimp [L]
      nlinarith only [ht3, mul_nonneg ht0.le hr, ht]
    have hsum : 0 ≤ L+2*y := by omega
    have hprod := mul_nonneg (show 0 ≤ L-2*y by omega) hsum
    have hid' : -(8*(y^2-(t^2+r)^3)) =
        2*((L-2*y)*(L+2*y)+3*t^2*r^2+4*r^3) := by
      dsimp [L]
      ring
    suffices h : t ≤ -(8*(y^2-(t^2+r)^3)) from h.trans (neg_le_abs _)
    rw [hid']
    by_cases hrr : 0 < r
    · have hr2 : 1 ≤ r^2 := by
        nlinarith only [show 1 ≤ r by omega, mul_nonneg hr (show 0 ≤ r-1 by omega)]
      have hb := mul_le_mul_of_nonneg_left hr2 (sq_nonneg t)
      nlinarith only [hb,hprod,hr3,ht2,ht]
    · have hr0 : r = 0 := by omega
      have hlt : 2*y < L := by
        by_contra! heq
        have hh : 2*y = L := by omega
        dsimp [L] at hh
        rw [hr0] at hh hne
        have hy' : y = t^3 := by nlinarith only [hh]
        exact hne (by rw [hy']; ring)
      have hlarge : L+2*y ≤ (L-2*y)*(L+2*y) := by
        simpa only [one_mul] using
          mul_le_mul_of_nonneg_right (show 1 ≤ L-2*y by omega) hsum
      nlinarith only [hlarge,hLt,hy,hr3, mul_nonneg (sq_nonneg t) (sq_nonneg r),ht]
  have hk0 : 0 < k := by omega
  have k_bound (ha : 0 ≤ a) : 2*k ≤ 3*r := by
    dsimp [a] at ha
    have hrsq := mul_le_mul_of_nonneg_right hrle hr
    have hscaled : t*(2*k) ≤ t*(3*r) := by nlinarith only [ha,hrsq]
    exact le_of_mul_le_mul_left hscaled ht0
  have r_pos (ha : 0 ≤ a) : 1 ≤ r := by
    by_contra! h
    have hr0 : r = 0 := by omega
    dsimp [a] at ha
    rw [hr0] at ha
    nlinarith only [ha,mul_pos ht0 hk0]
  have coeff0 : 0 ≤ 2*t^2+3*r := by positivity
  rw [hid]
  by_cases ha : a ≤ 0
  · rcases lt_or_eq_of_le ha with hneg | heq
    · have hmul := mul_le_mul_of_nonneg_left (show 1 ≤ -a by omega) coeff0
      have hp : t ≤ r^3+2*k^2-(2*t^2+3*r)*a := by
        nlinarith only [hmul,hr3,sq_nonneg k,ht2,ht,hr]
      exact hp.trans (le_abs_self _)
    · have he : 3*r^2 = 4*t*k := by
        dsimp [a] at heq
        omega
      have hr1 := r_pos (by omega)
      have hpower : r^2 ≤ r^3 := by
        nlinarith only [mul_nonneg (sq_nonneg r) (show 0 ≤ r-1 by omega)]
      have htk := mul_le_mul_of_nonneg_left (show 1 ≤ k by omega) ht0.le
      have hp : t ≤ r^3+2*k^2-(2*t^2+3*r)*a := by
        rw [heq]
        nlinarith only [he,hpower,htk,sq_nonneg k,ht]
      exact hp.trans (le_abs_self _)
  by_cases hb : 4*t ≤ a
  · have hK : (2*k)^2 ≤ (3*r)^2 :=
      pow_le_pow_left₀ (by omega : 0 ≤ 2*k) (k_bound (by omega)) 2
    have hsquare : 2*k^2 ≤ 9*t*r := by
      nlinarith only [hK,mul_le_mul_of_nonneg_right hrle hr]
    have hcube : r^3 ≤ (2*t)^3 := pow_le_pow_left₀ hr hrle 3
    have hh := mul_le_mul_of_nonneg_left hb coeff0
    have htr := mul_le_mul_of_nonneg_left (r_pos (by omega)) ht0.le
    have hp : t ≤ -(r^3+2*k^2-(2*t^2+3*r)*a) := by
      nlinarith only [hsquare,hcube,hh,htr,ht]
    exact hp.trans (neg_le_abs _)
  have hsmall : 8*r^3 ≤ t^2 := by omega
  have hK : (2*k)^2 ≤ (3*r)^2 :=
    pow_le_pow_left₀ (by omega : 0 ≤ 2*k) (k_bound (by omega)) 2
  have hr1 := r_pos (by omega)
  have hpower : r^2 ≤ r^3 := by
    nlinarith only [mul_nonneg (sq_nonneg r) (show 0 ≤ r-1 by omega)]
  have hh := mul_le_mul_of_nonneg_left (show 1 ≤ a by omega) coeff0
  have hp : t ≤ -(r^3+2*k^2-(2*t^2+3*r)*a) := by
    nlinarith only [hK,hpower,hsmall,hh,ht2,ht,hr]
  exact hp.trans (neg_le_abs _)

theorem main : H1 → H2 → type_of% @Hall.weak_hall_conjecture := by
  intro easy hard ε he
  obtain ⟨c,hc,hard⟩ := hard ε he
  let C : ℝ := min c (1/32)
  let e : ℝ := 2⁻¹-ε
  have hC : 0 < C := lt_min hc (by norm_num)
  have hsmall : C ≤ 1/32 := min_le_right _ _
  have hCc : C ≤ c := min_le_left _ _
  change Hall.HallConjectureExp e
  unfold Hall.HallConjectureExp Hall.HallIneq
  refine ⟨C,hC,fun x y hneq => ?_⟩
  have result : C * |(x:ℝ)|^e < |(y:ℝ)^2-(x:ℝ)^3| := by
    by_cases hx : x ≤ 0
    · exact nonpositive_coordinates hC hsmall (by dsimp [e]; norm_num; linarith) hx hneq
    have hx0 : 0 < x := by omega
    obtain ⟨n,rfl⟩ := Int.eq_ofNat_of_zero_le hx0.le
    let t : ℤ := n.sqrt
    let r : ℤ := (n:ℤ)-t^2
    let z : ℤ := |y|
    have hn0 : 0 < n := by exact_mod_cast hx0
    have ht : 1 ≤ t := by
      dsimp only [t]
      exact_mod_cast (show 1 ≤ n.sqrt from Nat.sqrt_pos.mpr hn0)
    have hr : 0 ≤ r := by
      have ht_le : t^2 ≤ (n:ℤ) := by
        dsimp only [t]
        exact_mod_cast Nat.sqrt_le' n
      exact sub_nonneg.mpr ht_le
    have hrle : r ≤ 2*t := by
      have hi := Nat.sqrt_le_add n
      have hj : (n:ℤ) ≤ t*t+t+t := by
        dsimp only [t]
        exact_mod_cast hi
      dsimp only [r]
      nlinarith only [hj]
    have hxr : t^2+r = (n:ℤ) := by dsimp [r]; ring
    have hz : 0 ≤ z := abs_nonneg _
    have hz2 : z^2 = y^2 := sq_abs y
    have hz_ne : z^2 ≠ (t^2+r)^3 := by rwa [hz2,hxr]
    have gap_eq : z^2-(t^2+r)^3 = y^2-(n:ℤ)^3 := by rw [hz2,hxr]
    rw [abs_of_nonneg (by positivity : 0 ≤ ((n:ℤ):ℝ))]
    let k := 2*z-2*t^3-3*t*r
    let a := 3*r^2-4*t*k
    have budget_gap (hg : t ≤ |8*(z^2-(t^2+r)^3)|) :
        C * ((n:ℤ):ℝ)^e < |(y:ℝ)^2-((n:ℤ):ℝ)^3| := by
      rw [gap_eq, abs_mul, show |(8:ℤ)| = 8 by norm_num] at hg
      have hgap : (t:ℝ) ≤ 8*|(y:ℝ)^2-((n:ℤ):ℝ)^3| := by exact_mod_cast hg
      have htR : (1:ℝ) ≤ t := by exact_mod_cast ht
      have hnR : (1:ℝ) ≤ ((n:ℤ):ℝ) := by exact_mod_cast (show 1 ≤ n from hn0)
      have hX : ((n:ℤ):ℝ) ≤ ((t:ℝ)+1)^2 := by
        have bound : (n:ℤ) ≤ (t+1)^2 := by
          have hn : n ≤ (n.sqrt+1)^2 := (Nat.lt_succ_sqrt' n).le
          dsimp only [t]
          exact_mod_cast hn
        exact_mod_cast bound
      have power : (((n:ℤ):ℝ)^e) ≤ 2*(t:ℝ) := calc
        _ ≤ ((n:ℤ):ℝ)^(1/2:ℝ) :=
          Real.rpow_le_rpow_of_exponent_le hnR (by dsimp [e]; norm_num; linarith)
        _ = Real.sqrt ((n:ℤ):ℝ) := (Real.sqrt_eq_rpow _).symm
        _ ≤ Real.sqrt (((t:ℝ)+1)^2) := Real.sqrt_le_sqrt hX
        _ = (t:ℝ)+1 := Real.sqrt_sq (by linarith only [htR])
        _ ≤ _ := by linarith only [htR]
      have upper : C * ((n:ℤ):ℝ)^e ≤ (1/32:ℝ)*(2*(t:ℝ)) :=
        mul_le_mul hsmall power (Real.rpow_nonneg (by positivity) _) (by norm_num)
      linarith only [hgap,upper,htR]
    by_cases hbudget : k ≤ 0 ∨ a ≤ 0 ∨ 4*t ≤ a ∨ 8*r^3 ≤ t^2
    · exact budget_gap (easy t r z ht hr hrle hz hz_ne hbudget)
    by_cases hgap : t ≤ |8*(z^2-(t^2+r)^3)|
    · exact budget_gap hgap
    have hk : 0 < k := by omega
    have ha : 0 < a := by omega
    have ha' : a < 4*t := by omega
    have ht' : 0 < 4*t := by omega
    have hlarge : t^2 < 8*r^3 := by omega
    have ⟨hdiv,hmod⟩ := (Int.ediv_emod_unique'' (a := 3*r^2) (b := 4*t)
      (r := a) (q := k) ht'.ne').mpr
        ⟨by dsimp [a]; ring,ha.le,by rwa [abs_of_pos ht']⟩
    have hpar : k % 2 = (t*r) % 2 := by
      dsimp only [k]
      rw [show 3*t*r = 3*(t*r) by ring]
      omega
    have hD : r^3+2*k^2-(2*t^2+3*r)*a = 8*(z^2-(t^2+r)^3) :=
      (gap_identity t r z).symm
    have core := hard t r ht hr hrle hlarge
    dsimp only at core
    rw [hdiv,hmod] at core
    have hne : r^3+2*k^2-(2*t^2+3*r)*a ≠ 0 := by
      rw [hD]
      exact mul_ne_zero (by norm_num) (sub_ne_zero.mpr hz_ne)
    have hDsmall : |r^3+2*k^2-(2*t^2+3*r)*a| < t := by rw [hD]; omega
    have bound := core hk ha hpar hne hDsmall
    rw [hxr,hD,gap_eq,abs_mul,show |(8:ℤ)| = 8 by norm_num] at bound
    have bound' : 8*c*((n:ℤ):ℝ)^e < 8*|(y:ℝ)^2-((n:ℤ):ℝ)^3| := by
      exact_mod_cast bound
    have cmp := mul_le_mul_of_nonneg_right hCc
      (Real.rpow_nonneg (by positivity : 0 ≤ ((n:ℤ):ℝ)) e)
    linarith only [cmp,bound']
  rw [gt_iff_lt]
  exact_mod_cast result

end OMA.R_Hall_weak_hall_conjecture_R3
