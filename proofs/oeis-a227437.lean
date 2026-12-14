import OMAStatements.S_oeis_a227437

/-!
# A227437 — A lone king against a king and three knights

Following Muxi Li, *A lone king against a king and knights on large
finite chessboards*, v1.0, December 2026.
https://github.com/limuxi33/lone-king-vs-knights/releases/tag/v1.0

We specialize the four-centre pursuit argument to three knights.
Nine separated interior squares replace the edge-entry argument, since
we can choose the starting square after seeing White's placement.
Finite mate rank replaces an infinite play. In each requested direction
a run either contradicts the rank or ends with a smaller one.

The strip certificates are verified here by kernel reduction. The
two-knight tables use parallel 16-bit fields in natural numbers.
For the axial run the strip has 18 files and the inequality is
T + 16 P + 8 ΔQ + ΔV ≤ 7 Y. Since T ≥ Y, the pass coefficient is 3/8.
After captures we retain stationary labels for the centre estimates.
-/

/-!
Norm layer for the frozen `pursue_evade` statement in `proof/Interfaces.lean`.

`gNorm` is Li's octagonal norm `g` (main.tex lines 148–174 and Lemma evade,
lines 522–541). It is the maximum of the eight linear forms
`±x ± y/2` and `±y ± x/2`. Each of those forms attains the value 1 at an
axial vertex of `Dir`.

`waypoint_error_bound` is the detour estimate in main.tex lines 592–604:
the reference path has `g`-length at most `179 B h`, and splitting it into
`J = 720000` pieces keeps each chord at most `(δ/4) B h` with `δ = 1/1000`.
-/

namespace OMA.S_oeis_a227437



def gNorm (p : ℚ × ℚ) : ℚ :=
  max |p.1| |p.2| + (1 / 2) * min |p.1| |p.2|

def vadd (p q : ℚ × ℚ) : ℚ × ℚ := (p.1 + q.1, p.2 + q.2)

def vsub (p q : ℚ × ℚ) : ℚ × ℚ := (p.1 - q.1, p.2 - q.2)

def scale (t : ℚ) (p : ℚ × ℚ) : ℚ × ℚ := (t * p.1, t * p.2)

inductive Dir : Type where
  | east | west | north | south | northEast | northWest | southEast | southWest
  deriving DecidableEq

def dirVec : Dir → ℚ × ℚ
  | Dir.east => (1, 0)
  | Dir.west => (-1, 0)
  | Dir.north => (0, 1)
  | Dir.south => (0, -1)
  | Dir.northEast => (2 / 3, 2 / 3)
  | Dir.northWest => (-(2 / 3), 2 / 3)
  | Dir.southEast => (2 / 3, -(2 / 3))
  | Dir.southWest => (-(2 / 3), -(2 / 3))

def octLin : Fin 8 → ℚ → ℚ → ℚ
  | 0, x, y => x + y / 2
  | 1, x, y => x - y / 2
  | 2, x, y => -x + y / 2
  | 3, x, y => -x - y / 2
  | 4, x, y => y + x / 2
  | 5, x, y => y - x / 2
  | 6, x, y => -y + x / 2
  | 7, x, y => -y - x / 2

set_option maxHeartbeats 1000000 in
lemma max_add_min (a b : ℚ) : max a b + min a b = a + b := by
  rcases le_total a b with h | h
  · rw [max_eq_right h, min_eq_left h]; ring
  · rw [max_eq_left h, min_eq_right h]

set_option maxHeartbeats 1000000 in
lemma gNorm_half (p : ℚ × ℚ) :
    gNorm p = (1 / 2) * (|p.1| + |p.2| + max |p.1| |p.2|) := by
  unfold gNorm
  rcases le_total |p.1| |p.2| with h | h
  · rw [max_eq_right h, min_eq_left h]; ring
  · rw [max_eq_left h, min_eq_right h]; ring

set_option maxHeartbeats 1000000 in
lemma gNorm_nonneg (p : ℚ × ℚ) : 0 ≤ gNorm p := by
  unfold gNorm
  have hmax : 0 ≤ max |p.1| |p.2| := le_trans (abs_nonneg p.1) (le_max_left _ _)
  have hmin : 0 ≤ min |p.1| |p.2| := le_min (abs_nonneg _) (abs_nonneg _)
  have hhalf : 0 ≤ (1 / 2) * min |p.1| |p.2| := mul_nonneg (by norm_num) hmin
  linarith

set_option maxHeartbeats 1000000 in
lemma gNorm_triangle (p q : ℚ × ℚ) : gNorm (vadd p q) ≤ gNorm p + gNorm q := by
  rw [gNorm_half (vadd p q), gNorm_half p, gNorm_half q]
  simp only [vadd]
  have hx : |p.1 + q.1| ≤ |p.1| + |q.1| := abs_add_le _ _
  have hy : |p.2 + q.2| ≤ |p.2| + |q.2| := abs_add_le _ _
  have hm : max |p.1 + q.1| |p.2 + q.2| ≤ max |p.1| |p.2| + max |q.1| |q.2| := by
    apply max_le
    · exact le_trans hx (add_le_add (le_max_left _ _) (le_max_left _ _))
    · exact le_trans hy (add_le_add (le_max_right _ _) (le_max_right _ _))
  have hs : |p.1 + q.1| + |p.2 + q.2| ≤ |p.1| + |p.2| + (|q.1| + |q.2|) := by
    linarith
  linarith

set_option maxHeartbeats 1000000 in
lemma gNorm_scale (t : ℚ) (p : ℚ × ℚ) : gNorm (scale t p) = |t| * gNorm p := by
  rw [gNorm_half (scale t p), gNorm_half p]
  simp only [scale, abs_mul]
  have ht : 0 ≤ |t| := abs_nonneg t
  have hmax : max (|t| * |p.1|) (|t| * |p.2|) = |t| * max |p.1| |p.2| := by
    rcases le_total |p.1| |p.2| with h | h
    · have h' : |t| * |p.1| ≤ |t| * |p.2| := mul_le_mul_of_nonneg_left h ht
      rw [max_eq_right h, max_eq_right h']
    · have h' : |t| * |p.2| ≤ |t| * |p.1| := mul_le_mul_of_nonneg_left h ht
      rw [max_eq_left h, max_eq_left h']
  rw [hmax]
  ring

set_option maxHeartbeats 1000000 in
lemma form_le_abs (x y : ℚ) : x + y / 2 ≤ |x| + |y| / 2 := by
  have hx : x ≤ |x| := le_abs_self x
  have hy : y ≤ |y| := le_abs_self y
  have hy2 : y / 2 ≤ |y| / 2 := div_le_div_of_nonneg_right hy (by norm_num)
  linarith

set_option maxHeartbeats 1000000 in
lemma abs_lin_le (x y : ℚ) : |x| + |y| / 2 ≤ gNorm (x, y) := by
  unfold gNorm
  rcases le_total |x| |y| with h | h
  · rw [max_eq_right h, min_eq_left h]
    linarith
  · rw [max_eq_left h, min_eq_right h]
    linarith

set_option maxHeartbeats 1000000 in
lemma gNorm_comm (x y : ℚ) : gNorm (x, y) = gNorm (y, x) := by
  unfold gNorm
  rw [max_comm, min_comm]

set_option maxHeartbeats 1000000 in
lemma gNorm_neg₁ (x y : ℚ) : gNorm (-x, y) = gNorm (x, y) := by
  simp [gNorm, abs_neg]

set_option maxHeartbeats 1000000 in
lemma gNorm_neg₂ (x y : ℚ) : gNorm (x, -y) = gNorm (x, y) := by
  simp [gNorm, abs_neg]

set_option maxHeartbeats 1000000 in
lemma gNorm_neg₁₂ (x y : ℚ) : gNorm (-x, -y) = gNorm (x, y) := by
  simp [gNorm, abs_neg]

set_option maxHeartbeats 1000000 in
lemma sub_lin_le (x y : ℚ) : x - y / 2 ≤ gNorm (x, y) := by
  have h := form_le_abs x (-y)
  have hre : x + -y / 2 = x - y / 2 := by ring
  rw [hre] at h
  have habs : |x| + |-y| / 2 = |x| + |y| / 2 := by simp [abs_neg]
  rw [habs] at h
  exact le_trans h (abs_lin_le x y)

set_option maxHeartbeats 1000000 in
lemma octLin_le (i : Fin 8) (x y : ℚ) : octLin i x y ≤ gNorm (x, y) := by
  fin_cases i <;> simp only [octLin]
  · exact le_trans (form_le_abs x y) (abs_lin_le x y)
  · exact sub_lin_le x y
  · have h := sub_lin_le (-x) (-y)
    have hre : (-x) - (-y) / 2 = -x + y / 2 := by ring
    rw [hre, gNorm_neg₁₂ x y] at h
    exact h
  · have h := sub_lin_le (-x) y
    rw [gNorm_neg₁ x y] at h
    exact h
  · have h := abs_lin_le y x
    rw [gNorm_comm y x] at h
    exact le_trans (form_le_abs y x) h
  · have h := sub_lin_le y x
    rw [gNorm_comm y x] at h
    exact h
  · have h := sub_lin_le (-y) (-x)
    have hre : (-y) - (-x) / 2 = -y + x / 2 := by ring
    rw [hre, gNorm_neg₁₂ y x, gNorm_comm y x] at h
    exact h
  · have h := sub_lin_le (-y) x
    rw [gNorm_neg₁ y x, gNorm_comm y x] at h
    exact h

set_option maxHeartbeats 1000000 in
lemma exists_octLin (x y : ℚ) : ∃ i : Fin 8, octLin i x y = gNorm (x, y) := by
  rcases le_total |y| |x| with h | h
  · rcases le_total (0 : ℚ) x with hx | hx
    · rcases le_total (0 : ℚ) y with hy | hy
      · refine ⟨0, ?_⟩
        simp only [octLin, gNorm, abs_of_nonneg hx, abs_of_nonneg hy]
        have hxy : y ≤ x := by
          rw [abs_of_nonneg hx, abs_of_nonneg hy] at h
          exact h
        rw [max_eq_left hxy, min_eq_right hxy]
        ring
      · refine ⟨1, ?_⟩
        simp only [octLin, gNorm, abs_of_nonneg hx, abs_of_nonpos hy]
        have hxy : -y ≤ x := by
          rw [abs_of_nonneg hx, abs_of_nonpos hy] at h
          exact h
        rw [max_eq_left hxy, min_eq_right hxy]
        ring
    · rcases le_total (0 : ℚ) y with hy | hy
      · refine ⟨2, ?_⟩
        simp only [octLin, gNorm, abs_of_nonpos hx, abs_of_nonneg hy]
        have hxy : y ≤ -x := by
          rw [abs_of_nonpos hx, abs_of_nonneg hy] at h
          exact h
        rw [max_eq_left hxy, min_eq_right hxy]
        ring
      · refine ⟨3, ?_⟩
        simp only [octLin, gNorm, abs_of_nonpos hx, abs_of_nonpos hy]
        have hxy : -y ≤ -x := by
          rw [abs_of_nonpos hx, abs_of_nonpos hy] at h
          exact h
        rw [max_eq_left hxy, min_eq_right hxy]
        ring
  · rcases le_total (0 : ℚ) y with hy | hy
    · rcases le_total (0 : ℚ) x with hx | hx
      · refine ⟨4, ?_⟩
        simp only [octLin, gNorm, abs_of_nonneg hy, abs_of_nonneg hx]
        have hyx : x ≤ y := by
          rw [abs_of_nonneg hy, abs_of_nonneg hx] at h
          exact h
        rw [max_eq_right hyx, min_eq_left hyx]
        ring
      · refine ⟨5, ?_⟩
        simp only [octLin, gNorm, abs_of_nonneg hy, abs_of_nonpos hx]
        have hyx : -x ≤ y := by
          rw [abs_of_nonneg hy, abs_of_nonpos hx] at h
          exact h
        rw [max_eq_right hyx, min_eq_left hyx]
        ring
    · rcases le_total (0 : ℚ) x with hx | hx
      · refine ⟨6, ?_⟩
        simp only [octLin, gNorm, abs_of_nonpos hy, abs_of_nonneg hx]
        have hyx : x ≤ -y := by
          rw [abs_of_nonpos hy, abs_of_nonneg hx] at h
          exact h
        rw [max_eq_right hyx, min_eq_left hyx]
        ring
      · refine ⟨7, ?_⟩
        simp only [octLin, gNorm, abs_of_nonpos hy, abs_of_nonpos hx]
        have hyx : -x ≤ -y := by
          rw [abs_of_nonpos hy, abs_of_nonpos hx] at h
          exact h
        rw [max_eq_right hyx, min_eq_left hyx]
        ring

set_option maxHeartbeats 1000000 in
lemma gNorm_dir (d : Dir) : gNorm (dirVec d) = 1 := by
  cases d <;> simp [gNorm, dirVec] <;> norm_num

/- Each supporting form attains 1 at an axial direction. -/
set_option maxHeartbeats 1000000 in
lemma octLin_axial (i : Fin 8) :
    ∃ d : Dir, octLin i (dirVec d).1 (dirVec d).2 = 1 := by
  fin_cases i
  · exact ⟨Dir.east, by simp [octLin, dirVec]⟩
  · exact ⟨Dir.east, by simp [octLin, dirVec]⟩
  · exact ⟨Dir.west, by simp [octLin, dirVec]⟩
  · exact ⟨Dir.west, by simp [octLin, dirVec]⟩
  · exact ⟨Dir.north, by simp [octLin, dirVec]⟩
  · exact ⟨Dir.north, by simp [octLin, dirVec]⟩
  · exact ⟨Dir.south, by simp [octLin, dirVec]⟩
  · exact ⟨Dir.south, by simp [octLin, dirVec]⟩

set_option maxHeartbeats 1000000 in
lemma vadd_vsub_reassoc (x' x d : ℚ × ℚ) :
    vsub x' x = vadd (vsub x' (vadd x d)) d := by
  simp [vsub, vadd]
  constructor <;> ring

set_option maxHeartbeats 1000000 in
lemma vsub_as_vadd (a b : ℚ × ℚ) : vsub a b = vadd a (scale (-1) b) := by
  simp [vsub, vadd, scale]
  constructor <;> ring

set_option maxHeartbeats 1000000 in
lemma gNorm_neg (p : ℚ × ℚ) : gNorm (scale (-1) p) = gNorm p := by
  rw [gNorm_scale, abs_neg, abs_one, one_mul]

set_option maxHeartbeats 1000000 in
lemma gNorm_vsub_le (a b : ℚ × ℚ) : gNorm (vsub a b) ≤ gNorm a + gNorm b := by
  rw [vsub_as_vadd]
  have htri := gNorm_triangle a (scale (-1) b)
  rw [gNorm_neg] at htri
  exact htri

set_option maxHeartbeats 1000000 in
lemma vsub_sub_vsub (x' c' x c : ℚ × ℚ) :
    vsub (vsub x' c') (vsub x c) = vsub (vsub x' x) (vsub c' c) := by
  simp [vsub]
  constructor <;> ring

/- One elementary step moves the evader by at most `(1 + 10^{-5}) H`. -/
set_option maxHeartbeats 1000000 in
lemma evader_step_bound (x x' : ℚ × ℚ) (u : Dir)
    (herr : gNorm (vsub x' (vadd x (scale (10 ^ 9) (dirVec u)))) ≤
      (1 / 100000) * (10 ^ 9)) :
    gNorm (vsub x' x) ≤ (1 + 1 / 100000) * (10 ^ 9 : ℚ) := by
  have hsplit : vsub x' x = vadd (vsub x' (vadd x (scale (10 ^ 9) (dirVec u))))
      (scale (10 ^ 9) (dirVec u)) := vadd_vsub_reassoc _ _ _
  rw [hsplit]
  have htri := gNorm_triangle
    (vsub x' (vadd x (scale (10 ^ 9) (dirVec u))))
    (scale (10 ^ 9) (dirVec u))
  have hsc : gNorm (scale (10 ^ 9) (dirVec u)) = (10 ^ 9 : ℚ) := by
    rw [gNorm_scale, gNorm_dir, abs_of_nonneg (by norm_num : (0 : ℚ) ≤ 10 ^ 9)]
    ring
  have hcoef : (1 / 100000) * (10 ^ 9 : ℚ) + 10 ^ 9 =
      (1 + 1 / 100000) * (10 ^ 9) := by ring
  refine le_trans htri ?_
  rw [hsc, ← hcoef]
  exact add_le_add_left herr _

/- Relative `g`-drift of one elementary step is at most `2 H`. -/
set_option maxHeartbeats 1000000 in
lemma relative_drift (x x' c c' : ℚ × ℚ) (u : Dir)
    (herr : gNorm (vsub x' (vadd x (scale (10 ^ 9) (dirVec u)))) ≤
      (1 / 100000) * (10 ^ 9))
    (hc : gNorm (vsub c' c) ≤ (999 / 1000) * (10 ^ 9)) :
    gNorm (vsub (vsub x' c') (vsub x c)) ≤ 2 * (10 ^ 9 : ℚ) := by
  rw [vsub_sub_vsub]
  have htri := gNorm_vsub_le (vsub x' x) (vsub c' c)
  have hev := evader_step_bound x x' u herr
  have hsum : (1 + 1 / 100000) * (10 ^ 9 : ℚ) + (999 / 1000) * (10 ^ 9) ≤
      2 * (10 ^ 9 : ℚ) := by norm_num
  linarith

set_option maxHeartbeats 1000000 in
lemma eps_room : (1 : ℚ) / 100000 + 8 * (720000 : ℚ) * (10 ^ 5) /
    (16 * 4 * 720000 * (10 ^ 5) * 1000) ≤ (1 / 1000) / 4 := by
  norm_num

set_option maxHeartbeats 1000000 in
lemma slack_room : (1 : ℚ) / 100000 + 8 * 720000 * (10 ^ 5) /
    (16 * 4 * 720000 * (10 ^ 5) * 1000) + 8 / (10 ^ 5) ≤
    3 * ((1 : ℚ) / 1000) / 8 := by
  norm_num

set_option maxHeartbeats 1000000 in
lemma octLin_add (i : Fin 8) (x y a b : ℚ) :
    octLin i (x + a) (y + b) = octLin i x y + octLin i a b := by
  fin_cases i <;> simp only [octLin] <;> ring

set_option maxHeartbeats 1000000 in
lemma octLin_smul (i : Fin 8) (t x y : ℚ) :
    octLin i (t * x) (t * y) = t * octLin i x y := by
  fin_cases i <;> simp only [octLin] <;> ring

set_option maxHeartbeats 1000000 in
lemma octLin_sub (i : Fin 8) (x y a b : ℚ) :
    octLin i (x - a) (y - b) = octLin i x y - octLin i a b := by
  fin_cases i <;> simp only [octLin] <;> ring

set_option maxHeartbeats 1000000 in
lemma octLin_lipschitz (i : Fin 8) (x y a b : ℚ) :
    octLin i x y - octLin i a b ≤ gNorm (x - a, y - b) := by
  rw [← octLin_sub]
  exact octLin_le i (x - a) (y - b)

set_option maxHeartbeats 1000000 in
lemma gNorm_vsub_comm (a b : ℚ × ℚ) : gNorm (vsub a b) = gNorm (vsub b a) := by
  have h : vsub a b = scale (-1) (vsub b a) := by
    simp [vsub, scale]
  rw [h, gNorm_neg]

/- Moving `H` along a supporting vertex raises `g` by `H`, up to an error of size `eps`. -/
set_option maxHeartbeats 1000000 in
lemma support_increase (i : Fin 8) (z z' : ℚ × ℚ) (d : Dir) (H eps : ℚ)
    (hsup : octLin i z.1 z.2 = gNorm z)
    (hatt : octLin i (dirVec d).1 (dirVec d).2 = 1)
    (herr : gNorm (vsub z' (vadd z (scale H (dirVec d)))) ≤ eps) :
    gNorm z + H - eps ≤ gNorm z' := by
  set nom : ℚ × ℚ := vadd z (scale H (dirVec d))
  have hnom : octLin i nom.1 nom.2 = gNorm z + H := by
    have h1 : nom.1 = z.1 + H * (dirVec d).1 := by simp [nom, vadd, scale]
    have h2 : nom.2 = z.2 + H * (dirVec d).2 := by simp [nom, vadd, scale]
    rw [h1, h2, octLin_add, octLin_smul, hatt, mul_one, hsup]
  have hlip : octLin i nom.1 nom.2 - octLin i z'.1 z'.2 ≤ gNorm (vsub nom z') :=
    octLin_lipschitz i nom.1 nom.2 z'.1 z'.2
  have h1 : octLin i nom.1 nom.2 - octLin i z'.1 z'.2 ≤ eps := by
    calc
      octLin i nom.1 nom.2 - octLin i z'.1 z'.2 ≤ gNorm (vsub nom z') := hlip
      _ = gNorm (vsub z' nom) := gNorm_vsub_comm nom z'
      _ ≤ eps := herr
  have hkey : octLin i nom.1 nom.2 - eps ≤ octLin i z'.1 z'.2 := by
    rw [sub_le_iff_le_add, add_comm]
    exact (sub_le_iff_le_add).mp h1
  rw [hnom] at hkey
  exact le_trans hkey (octLin_le i z'.1 z'.2)

/- Sign toward the origin on one axis. Zero uses `+1`. -/
def qsign (a : ℚ) : ℚ :=
  if a < 0 then -1 else 1

set_option maxHeartbeats 1000000 in
lemma abs_pull (a H : ℚ) (_hH : 0 ≤ H) (hdom : H ≤ |a|) :
    |a - qsign a * H| = |a| - H := by
  by_cases ha : a < 0
  · have hs : qsign a = -1 := by simp [qsign, ha]
    rw [hs]
    have hmove : a - (-1) * H = a + H := by ring
    rw [hmove]
    have haabs : |a| = -a := abs_of_neg ha
    have hle : a + H ≤ 0 := by
      rw [haabs] at hdom
      linarith
    rw [abs_of_nonpos hle, haabs]
    ring
  · have hs : qsign a = 1 := by simp [qsign, ha]
    rw [hs]
    have hmove : a - 1 * H = a - H := by ring
    rw [hmove]
    have ha0 : 0 ≤ a := not_lt.mp ha
    have haabs : |a| = a := abs_of_nonneg ha0
    have hle : 0 ≤ a - H := by
      rw [haabs] at hdom
      linarith
    rw [abs_of_nonneg hle, haabs]

/- An axial step of length `H` toward the origin, on a longest coordinate, drops `g` by `H / 2`. -/
set_option maxHeartbeats 1000000 in
lemma axial_pull (a b H : ℚ) (hH : 0 ≤ H) (hdom : H ≤ |a|) (hbig : |b| ≤ |a|) :
    gNorm (a - qsign a * H, b) ≤ gNorm (a, b) - H / 2 := by
  have habs : |a - qsign a * H| = |a| - H := abs_pull a H hH hdom
  rw [gNorm_half (a - qsign a * H, b), gNorm_half (a, b), habs]
  have hmax0 : max |a| |b| = |a| := max_eq_left hbig
  have hmax1 : max (|a| - H) |b| ≤ |a| := max_le (sub_le_self _ hH) hbig
  have hsum : (|a| - H) + |b| + max (|a| - H) |b| ≤ |a| + |b| + |a| - H := by
    linarith
  have hmul := mul_le_mul_of_nonneg_left hsum (by norm_num : (0 : ℚ) ≤ 1 / 2)
  have hident : (1 / 2) * (|a| + |b| + |a| - H) =
      (1 / 2) * (|a| + |b| + max |a| |b|) - H / 2 := by
    rw [hmax0]
    ring
  linarith

set_option maxHeartbeats 1000000 in
lemma vadd_vsub_cancel (p q : ℚ × ℚ) : vadd (vsub p q) q = p := by
  simp [vadd, vsub]

/- A coefficient that is `⌊t⌋` or `⌊t⌋ + 1` differs from `t` by at most 1. -/
set_option maxHeartbeats 1000000 in
lemma round_unit (t : ℚ) (m : ℤ) (hm : m = ⌊t⌋ ∨ m = ⌊t⌋ + 1) :
    |(m : ℚ) - t| ≤ 1 := by
  rcases hm with rfl | rfl
  · have hle : (⌊t⌋ : ℚ) ≤ t := Int.floor_le t
    have hlt : t < (⌊t⌋ : ℚ) + 1 := Int.lt_floor_add_one t
    have habs : |(⌊t⌋ : ℚ) - t| = t - (⌊t⌋ : ℚ) := by
      rw [abs_of_nonpos (sub_nonpos.mpr hle)]
      ring
    rw [habs]
    linarith
  · have hcast : ((⌊t⌋ + 1 : ℤ) : ℚ) = (⌊t⌋ : ℚ) + 1 := by
      simp [Int.cast_add]
    have hle : (⌊t⌋ : ℚ) ≤ t := Int.floor_le t
    have hlt : t < (⌊t⌋ : ℚ) + 1 := Int.lt_floor_add_one t
    have hnn : 0 ≤ ((⌊t⌋ + 1 : ℤ) : ℚ) - t := by
      rw [hcast]
      linarith
    rw [abs_of_nonneg hnn, hcast]
    linarith

/- Right-nested sum of eight scaled vectors. -/
def combo8 (c : Fin 8 → ℚ) (v : Fin 8 → ℚ × ℚ) : ℚ × ℚ :=
  vadd (scale (c 0) (v 0))
    (vadd (scale (c 1) (v 1))
      (vadd (scale (c 2) (v 2))
        (vadd (scale (c 3) (v 3))
          (vadd (scale (c 4) (v 4))
            (vadd (scale (c 5) (v 5))
              (vadd (scale (c 6) (v 6)) (scale (c 7) (v 7))))))))

set_option maxHeartbeats 1000000 in
lemma gNorm_combo8 (c : Fin 8 → ℚ) (v : Fin 8 → ℚ × ℚ) :
    gNorm (combo8 c v) ≤
      |c 0| * gNorm (v 0) + (|c 1| * gNorm (v 1) + (|c 2| * gNorm (v 2) +
        (|c 3| * gNorm (v 3) + (|c 4| * gNorm (v 4) + (|c 5| * gNorm (v 5) +
          (|c 6| * gNorm (v 6) + |c 7| * gNorm (v 7))))))) := by
  unfold combo8
  refine le_trans (gNorm_triangle _ _) ?_
  refine add_le_add (le_of_eq (gNorm_scale _ _)) ?_
  refine le_trans (gNorm_triangle _ _) ?_
  refine add_le_add (le_of_eq (gNorm_scale _ _)) ?_
  refine le_trans (gNorm_triangle _ _) ?_
  refine add_le_add (le_of_eq (gNorm_scale _ _)) ?_
  refine le_trans (gNorm_triangle _ _) ?_
  refine add_le_add (le_of_eq (gNorm_scale _ _)) ?_
  refine le_trans (gNorm_triangle _ _) ?_
  refine add_le_add (le_of_eq (gNorm_scale _ _)) ?_
  refine le_trans (gNorm_triangle _ _) ?_
  refine add_le_add (le_of_eq (gNorm_scale _ _)) ?_
  refine le_trans (gNorm_triangle _ _) ?_
  exact add_le_add (le_of_eq (gNorm_scale _ _)) (le_of_eq (gNorm_scale _ _))

/- Eight vertex errors of size at most 1 move the combination by at most 8 in `g`. -/
set_option maxHeartbeats 1000000 in
lemma combo8_err (c : Fin 8 → ℚ) (v : Fin 8 → ℚ × ℚ)
    (hc : ∀ i, |c i| ≤ 1) (hv : ∀ i, gNorm (v i) = 1) :
    gNorm (combo8 c v) ≤ 8 := by
  refine le_trans (gNorm_combo8 c v) ?_
  have hb (i : Fin 8) : |c i| * gNorm (v i) ≤ 1 := by
    rw [hv i, mul_one]
    exact hc i
  have hsum :
      |c 0| * gNorm (v 0) + (|c 1| * gNorm (v 1) + (|c 2| * gNorm (v 2) +
        (|c 3| * gNorm (v 3) + (|c 4| * gNorm (v 4) + (|c 5| * gNorm (v 5) +
          (|c 6| * gNorm (v 6) + |c 7| * gNorm (v 7))))))) ≤
        1 + (1 + (1 + (1 + (1 + (1 + (1 + 1)))))) := by
    exact add_le_add (hb 0) (add_le_add (hb 1) (add_le_add (hb 2)
      (add_le_add (hb 3) (add_le_add (hb 4) (add_le_add (hb 5)
        (add_le_add (hb 6) (hb 7)))))))
  refine le_trans hsum ?_
  norm_num

set_option maxHeartbeats 1000000 in
lemma axial_pull_err (a b H eps : ℚ) (p : ℚ × ℚ)
    (hH : 0 ≤ H) (hdom : H ≤ |a|) (hbig : |b| ≤ |a|)
    (herr : gNorm (vsub p (a - qsign a * H, b)) ≤ eps) :
    gNorm p ≤ gNorm (a, b) - H / 2 + eps := by
  set nom : ℚ × ℚ := (a - qsign a * H, b)
  have hnom := axial_pull a b H hH hdom hbig
  have hback : p = vadd (vsub p nom) nom := (vadd_vsub_cancel p nom).symm
  rw [hback]
  refine le_trans (gNorm_triangle (vsub p nom) nom) ?_
  refine le_trans (add_le_add herr hnom) ?_
  exact le_of_eq (add_comm _ _)

/- The eight vertices, in the order `combo8` reads. -/
def dirOf : Fin 8 → Dir
  | 0 => .east
  | 1 => .west
  | 2 => .north
  | 3 => .south
  | 4 => .northEast
  | 5 => .northWest
  | 6 => .southEast
  | 7 => .southWest

def vertex (i : Fin 8) : ℚ × ℚ := dirVec (dirOf i)

/- Weights for `x ≥ y ≥ 0` inside the unit ball.
The diagonal vertex carries the `y` coordinate. The two opposite axial
vertices carry `x - y` and the slack `1 - g`. -/
def sectorW (x y : ℚ) : Fin 8 → ℚ
  | 0 => (x - y) + (1 - (x + y / 2)) / 2
  | 1 => (1 - (x + y / 2)) / 2
  | 4 => (3 / 2) * y
  | _ => 0

set_option maxHeartbeats 1000000 in
lemma gNorm_sector (x y : ℚ) (hy : 0 ≤ y) (hxy : y ≤ x) :
    gNorm (x, y) = x + y / 2 := by
  have hx : 0 ≤ x := le_trans hy hxy
  rw [gNorm, abs_of_nonneg hx, abs_of_nonneg hy, max_eq_left hxy, min_eq_right hxy]
  ring

set_option maxHeartbeats 1000000 in
lemma sectorW_nonneg (x y : ℚ) (hy : 0 ≤ y) (hxy : y ≤ x) (hg : x + y / 2 ≤ 1) :
    ∀ i, 0 ≤ sectorW x y i := by
  have h2 : (0 : ℚ) ≤ 2 := by norm_num
  have h32 : (0 : ℚ) ≤ 3 / 2 := by norm_num
  intro i
  fin_cases i <;> simp only [sectorW]
  · exact add_nonneg (sub_nonneg.mpr hxy) (div_nonneg (sub_nonneg.mpr hg) h2)
  · exact div_nonneg (sub_nonneg.mpr hg) h2
  · exact le_refl (0 : ℚ)
  · exact le_refl (0 : ℚ)
  · exact mul_nonneg h32 hy
  · exact le_refl (0 : ℚ)
  · exact le_refl (0 : ℚ)
  · exact le_refl (0 : ℚ)

set_option maxHeartbeats 1000000 in
lemma sectorW_sum (x y : ℚ) :
    sectorW x y 0 + (sectorW x y 1 + (sectorW x y 2 + (sectorW x y 3 +
      (sectorW x y 4 + (sectorW x y 5 + (sectorW x y 6 + sectorW x y 7)))))) = 1 := by
  simp only [sectorW]
  ring

set_option maxHeartbeats 1000000 in
lemma sector_combo (x y : ℚ) :
    combo8 (sectorW x y) vertex = (x, y) := by
  apply Prod.ext
  · simp only [combo8, vertex, dirOf, dirVec, sectorW, vadd, scale]
    ring
  · simp only [combo8, vertex, dirOf, dirVec, sectorW, vadd, scale]
    ring

/- In the sector `x ≥ y ≥ 0`, a point of `g ≤ 1` is a convex combination of the eight vertices. -/
set_option maxHeartbeats 1000000 in
lemma sector_convex (x y : ℚ) (hy : 0 ≤ y) (hxy : y ≤ x) (hg : gNorm (x, y) ≤ 1) :
    (∀ i, 0 ≤ sectorW x y i) ∧
      sectorW x y 0 + (sectorW x y 1 + (sectorW x y 2 + (sectorW x y 3 +
        (sectorW x y 4 + (sectorW x y 5 + (sectorW x y 6 + sectorW x y 7)))))) = 1 ∧
      combo8 (sectorW x y) vertex = (x, y) := by
  have hg' : x + y / 2 ≤ 1 := by rw [← gNorm_sector x y hy hxy]; exact hg
  exact ⟨sectorW_nonneg x y hy hxy hg', sectorW_sum x y, sector_combo x y⟩

def sum8 (c : Fin 8 → ℚ) : ℚ :=
  c 0 + (c 1 + (c 2 + (c 3 + (c 4 + (c 5 + (c 6 + c 7))))))

def reflectX : Fin 8 → Fin 8
  | 0 => 1 | 1 => 0 | 2 => 2 | 3 => 3
  | 4 => 5 | 5 => 4 | 6 => 7 | 7 => 6

def reflectY : Fin 8 → Fin 8
  | 0 => 0 | 1 => 1 | 2 => 3 | 3 => 2
  | 4 => 6 | 5 => 7 | 6 => 4 | 7 => 5

def swapXY : Fin 8 → Fin 8
  | 0 => 2 | 1 => 3 | 2 => 0 | 3 => 1
  | 4 => 4 | 5 => 6 | 6 => 5 | 7 => 7

set_option maxHeartbeats 1000000 in
lemma gNorm_abs (x y : ℚ) : gNorm (x, y) = gNorm (|x|, |y|) := by
  simp only [gNorm, abs_abs]

set_option maxHeartbeats 1000000 in
lemma sum8_reflectX (c : Fin 8 → ℚ) : sum8 (fun i => c (reflectX i)) = sum8 c := by
  simp only [sum8, reflectX]
  ring

set_option maxHeartbeats 1000000 in
lemma sum8_reflectY (c : Fin 8 → ℚ) : sum8 (fun i => c (reflectY i)) = sum8 c := by
  simp only [sum8, reflectY]
  ring

set_option maxHeartbeats 1000000 in
lemma sum8_swapXY (c : Fin 8 → ℚ) : sum8 (fun i => c (swapXY i)) = sum8 c := by
  simp only [sum8, swapXY]
  ring

set_option maxHeartbeats 1000000 in
lemma combo_reflectX (c : Fin 8 → ℚ) :
    combo8 (fun i => c (reflectX i)) vertex = (-(combo8 c vertex).1, (combo8 c vertex).2) := by
  apply Prod.ext
  · simp only [combo8, vertex, dirOf, dirVec, reflectX, vadd, scale]
    ring
  · simp only [combo8, vertex, dirOf, dirVec, reflectX, vadd, scale]
    ring

set_option maxHeartbeats 1000000 in
lemma combo_reflectY (c : Fin 8 → ℚ) :
    combo8 (fun i => c (reflectY i)) vertex = ((combo8 c vertex).1, -(combo8 c vertex).2) := by
  apply Prod.ext
  · simp only [combo8, vertex, dirOf, dirVec, reflectY, vadd, scale]
    ring
  · simp only [combo8, vertex, dirOf, dirVec, reflectY, vadd, scale]
    ring

set_option maxHeartbeats 1000000 in
lemma combo_swapXY (c : Fin 8 → ℚ) :
    combo8 (fun i => c (swapXY i)) vertex = ((combo8 c vertex).2, (combo8 c vertex).1) := by
  apply Prod.ext
  · simp only [combo8, vertex, dirOf, dirVec, swapXY, vadd, scale]
    ring
  · simp only [combo8, vertex, dirOf, dirVec, swapXY, vadd, scale]
    ring

set_option maxHeartbeats 1000000 in
lemma exists_convex (x y : ℚ) (hg : gNorm (x, y) ≤ 1) :
    ∃ c : Fin 8 → ℚ, (∀ i, 0 ≤ c i) ∧ sum8 c = 1 ∧ combo8 c vertex = (x, y) := by
  have hgabs : gNorm (|x|, |y|) ≤ 1 := by
    rw [gNorm_abs] at hg
    exact hg
  rcases le_total |y| |x| with hord | hord
  · obtain ⟨hnn, hsum, hcombo⟩ :=
      sector_convex |x| |y| (abs_nonneg y) hord hgabs
    have hsum8 : sum8 (sectorW |x| |y|) = 1 := by
      simpa [sum8] using hsum
    by_cases hx : 0 ≤ x <;> by_cases hy : 0 ≤ y
    · refine ⟨sectorW |x| |y|, hnn, hsum8, ?_⟩
      simpa [abs_of_nonneg hx, abs_of_nonneg hy] using hcombo
    · let c : Fin 8 → ℚ := fun i => sectorW |x| |y| (reflectY i)
      refine ⟨c, ?_, ?_, ?_⟩
      · intro i
        exact hnn (reflectY i)
      · simpa [c, sum8_reflectY] using hsum8
      · have hpt := combo_reflectY (sectorW |x| |y|)
        rw [hcombo] at hpt
        have hy' : y < 0 := lt_of_not_ge hy
        simpa [c, abs_of_nonneg hx, abs_of_neg hy'] using hpt
    · let c : Fin 8 → ℚ := fun i => sectorW |x| |y| (reflectX i)
      refine ⟨c, ?_, ?_, ?_⟩
      · intro i
        exact hnn (reflectX i)
      · simpa [c, sum8_reflectX] using hsum8
      · have hpt := combo_reflectX (sectorW |x| |y|)
        rw [hcombo] at hpt
        have hx' : x < 0 := lt_of_not_ge hx
        simpa [c, abs_of_neg hx', abs_of_nonneg hy] using hpt
    · let c : Fin 8 → ℚ := fun i => sectorW |x| |y| (reflectY (reflectX i))
      refine ⟨c, ?_, ?_, ?_⟩
      · intro i
        exact hnn (reflectY (reflectX i))
      · have hsumY : sum8 (fun i => sectorW |x| |y| (reflectY i)) = 1 := by
          simpa [sum8_reflectY] using hsum8
        have hrewrite := sum8_reflectX (fun i => sectorW |x| |y| (reflectY i))
        simpa [c] using hrewrite.trans hsumY
      · have hptY := combo_reflectY (sectorW |x| |y|)
        rw [hcombo] at hptY
        have hpt := combo_reflectX (fun i => sectorW |x| |y| (reflectY i))
        rw [hptY] at hpt
        have hx' : x < 0 := lt_of_not_ge hx
        have hy' : y < 0 := lt_of_not_ge hy
        simpa [c, abs_of_neg hx', abs_of_neg hy'] using hpt
  · have hgswap : gNorm (|y|, |x|) ≤ 1 := by
      rw [gNorm_comm]
      exact hgabs
    obtain ⟨hnn, hsum, hcombo⟩ :=
      sector_convex |y| |x| (abs_nonneg x) hord hgswap
    have hsum8 : sum8 (sectorW |y| |x|) = 1 := by
      simpa [sum8] using hsum
    let cS : Fin 8 → ℚ := fun i => sectorW |y| |x| (swapXY i)
    have hnnS : ∀ i, 0 ≤ cS i := fun i => hnn (swapXY i)
    have hsumS : sum8 cS = 1 := by
      simpa [cS, sum8_swapXY] using hsum8
    have hcomboS : combo8 cS vertex = (|x|, |y|) := by
      have hpt := combo_swapXY (sectorW |y| |x|)
      rw [hcombo] at hpt
      simpa [cS] using hpt
    by_cases hx : 0 ≤ x <;> by_cases hy : 0 ≤ y
    · refine ⟨cS, hnnS, hsumS, ?_⟩
      simpa [abs_of_nonneg hx, abs_of_nonneg hy] using hcomboS
    · let c : Fin 8 → ℚ := fun i => cS (reflectY i)
      refine ⟨c, fun i => hnnS (reflectY i), ?_, ?_⟩
      · simpa [c, sum8_reflectY] using hsumS
      · have hpt := combo_reflectY cS
        rw [hcomboS] at hpt
        have hy' : y < 0 := lt_of_not_ge hy
        simpa [c, abs_of_nonneg hx, abs_of_neg hy'] using hpt
    · let c : Fin 8 → ℚ := fun i => cS (reflectX i)
      refine ⟨c, fun i => hnnS (reflectX i), ?_, ?_⟩
      · simpa [c, sum8_reflectX] using hsumS
      · have hpt := combo_reflectX cS
        rw [hcomboS] at hpt
        have hx' : x < 0 := lt_of_not_ge hx
        simpa [c, abs_of_neg hx', abs_of_nonneg hy] using hpt
    · let c : Fin 8 → ℚ := fun i => cS (reflectY (reflectX i))
      refine ⟨c, fun i => hnnS (reflectY (reflectX i)), ?_, ?_⟩
      · have hsumY : sum8 (fun i => cS (reflectY i)) = 1 := by
          simpa [sum8_reflectY] using hsumS
        have hrewrite := sum8_reflectX (fun i => cS (reflectY i))
        simpa [c] using hrewrite.trans hsumY
      · have hptY := combo_reflectY cS
        rw [hcomboS] at hptY
        have hpt := combo_reflectX (fun i => cS (reflectY i))
        rw [hptY] at hpt
        have hx' : x < 0 := lt_of_not_ge hx
        have hy' : y < 0 := lt_of_not_ge hy
        simpa [c, abs_of_neg hx', abs_of_neg hy'] using hpt

set_option maxHeartbeats 1000000 in
lemma vertex_norm (i : Fin 8) : gNorm (vertex i) = 1 := by
  unfold vertex
  exact gNorm_dir (dirOf i)

/- Scaling a unit-ball convex combination by `B` and taking floors moves the
combination by at most 8 in `g`. That is the paper's `8h` rounding error. -/
set_option maxHeartbeats 1000000 in
lemma convex_round (p : ℚ × ℚ) (B : ℚ) (hg : gNorm p ≤ 1) :
    ∃ c : Fin 8 → ℚ, ∃ m : Fin 8 → ℤ,
      (∀ i, 0 ≤ c i) ∧ sum8 c = 1 ∧ combo8 c vertex = p ∧
        (∀ i, m i = ⌊B * c i⌋) ∧
        gNorm (combo8 (fun i => (m i : ℚ) - B * c i) vertex) ≤ 8 := by
  obtain ⟨c, hnn, hsum, hcombo⟩ := exists_convex p.1 p.2 hg
  refine ⟨c, fun i => ⌊B * c i⌋, hnn, hsum, ?_, fun _ => rfl, ?_⟩
  · simpa using hcombo
  · refine combo8_err _ _ ?_ ?_
    · intro i
      exact round_unit (B * c i) (⌊B * c i⌋) (Or.inl rfl)
    · intro i
      exact vertex_norm i

/- The same rounding error, scaled by a step length `h ≥ 0`, is at most `8h`. -/
set_option maxHeartbeats 1000000 in
lemma round_at_scale (p : ℚ × ℚ) (B h : ℚ) (hg : gNorm p ≤ 1) (hh : 0 ≤ h) :
    ∃ c : Fin 8 → ℚ, ∃ m : Fin 8 → ℤ,
      (∀ i, 0 ≤ c i) ∧ sum8 c = 1 ∧ combo8 c vertex = p ∧
        (∀ i, m i = ⌊B * c i⌋) ∧
        gNorm (scale h (combo8 (fun i => (m i : ℚ) - B * c i) vertex)) ≤ 8 * h := by
  obtain ⟨c, m, hnn, hsum, hcombo, hm, herr⟩ := convex_round p B hg
  refine ⟨c, m, hnn, hsum, hcombo, hm, ?_⟩
  set err : ℚ × ℚ := combo8 (fun i => (m i : ℚ) - B * c i) vertex
  have herr' : gNorm err ≤ 8 := herr
  rw [gNorm_scale, abs_of_nonneg hh]
  exact le_trans (mul_le_mul_of_nonneg_left herr' hh) (le_of_eq (mul_comm _ _))

set_option maxHeartbeats 1000000 in
lemma gNorm_eq_zero {p : ℚ × ℚ} (h : gNorm p = 0) : p = (0, 0) := by
  have hhalf := gNorm_half p
  rw [h] at hhalf
  have hsum : |p.1| + |p.2| + max |p.1| |p.2| = 0 := by linarith
  have h1 : |p.1| = 0 := by
    have := abs_nonneg p.1
    have := abs_nonneg p.2
    have := le_max_left |p.1| |p.2|
    linarith
  have h2 : |p.2| = 0 := by
    have := abs_nonneg p.1
    have := abs_nonneg p.2
    have := le_max_right |p.1| |p.2|
    linarith
  apply Prod.ext
  · exact abs_eq_zero.mp h1
  · exact abs_eq_zero.mp h2

/- The paper's interruption radius `8Bh + 3h` still lies inside the outer octagon `11Bh`. -/
set_option maxHeartbeats 1000000 in
lemma detour_radius_room (B h : ℚ) (hB : (1 : ℚ) ≤ B) (hh : 0 ≤ h) :
    8 * B * h + 3 * h ≤ 11 * B * h := by
  have : 0 ≤ (B - 1) * h := mul_nonneg (sub_nonneg.mpr hB) hh
  linarith

/- Counterclockwise vertices of the octagon, starting at east. -/
def cycDir : Fin 8 → Dir
  | 0 => .east
  | 1 => .northEast
  | 2 => .north
  | 3 => .northWest
  | 4 => .west
  | 5 => .southWest
  | 6 => .south
  | 7 => .southEast

def cycVertex (R : ℚ) (i : Fin 8) : ℚ × ℚ := scale R (dirVec (cycDir i))

def vertexIndex : Dir → Fin 8
  | .east => 0
  | .northEast => 1
  | .north => 2
  | .northWest => 3
  | .west => 4
  | .southWest => 5
  | .south => 6
  | .southEast => 7

set_option maxHeartbeats 1000000 in
lemma cycDir_vertexIndex (u : Dir) : cycDir (vertexIndex u) = u := by
  cases u <;> rfl

set_option maxHeartbeats 1000000 in
lemma cycVertex_index (R : ℚ) (u : Dir) :
    cycVertex R (vertexIndex u) = scale R (dirVec u) := by
  simp [cycVertex, cycDir_vertexIndex]

set_option maxHeartbeats 1000000 in
lemma cycVertex_norm (R : ℚ) (hR : 0 ≤ R) (i : Fin 8) : gNorm (cycVertex R i) = R := by
  unfold cycVertex
  rw [gNorm_scale, gNorm_dir, abs_of_nonneg hR, mul_one]

set_option maxHeartbeats 1000000 in
lemma vsub_scale (t : ℚ) (a b : ℚ × ℚ) :
    vsub (scale t a) (scale t b) = scale t (vsub a b) := by
  simp [vsub, scale]
  constructor <;> ring

set_option maxHeartbeats 1000000 in
lemma scale_add_scale (s t : ℚ) (a : ℚ × ℚ) :
    vadd (scale s a) (scale t a) = scale (s + t) a := by
  simp [vadd, scale]
  constructor <;> ring

set_option maxHeartbeats 1000000 in
lemma vsub_triangle (a b c : ℚ × ℚ) :
    vsub c a = vadd (vsub c b) (vsub b a) := by
  simp [vsub, vadd]

set_option maxHeartbeats 1000000 in
lemma unit_edge_g (i : Fin 8) :
    gNorm (vsub (cycVertex 1 (i + 1)) (cycVertex 1 i)) = 5 / 6 := by
  fin_cases i <;> simp [cycVertex, cycDir, dirVec, vsub, scale, gNorm] <;> norm_num

set_option maxHeartbeats 1000000 in
lemma edge_g (R : ℚ) (hR : 0 ≤ R) (i : Fin 8) :
    gNorm (vsub (cycVertex R (i + 1)) (cycVertex R i)) = (5 / 6) * R := by
  have hsub : vsub (cycVertex R (i + 1)) (cycVertex R i) =
      scale R (vsub (cycVertex 1 (i + 1)) (cycVertex 1 i)) := by
    simp only [cycVertex, vsub, scale]
    apply Prod.ext <;> ring
  rw [hsub, gNorm_scale, unit_edge_g, abs_of_nonneg hR]
  ring

/- Counterclockwise successor. Definitional on each vertex, unlike `i + 1`. -/
def cycSucc : Fin 8 → Fin 8
  | 0 => 1
  | 1 => 2
  | 2 => 3
  | 3 => 4
  | 4 => 5
  | 5 => 6
  | 6 => 7
  | 7 => 0

set_option maxHeartbeats 1000000 in
lemma cycSucc_add (i : Fin 8) : cycSucc i = i + 1 := by
  fin_cases i <;> decide

/- Point at fraction `t` along octagon edge `i`, from vertex `i` toward `i + 1`. -/
def edgePoint (R : ℚ) (i : Fin 8) (t : ℚ) : ℚ × ℚ :=
  vadd (scale (1 - t) (cycVertex R i)) (scale t (cycVertex R (i + 1)))

set_option maxHeartbeats 1000000 in
lemma edgePoint_scale (R : ℚ) (i : Fin 8) (t : ℚ) :
    edgePoint R i t = scale R (edgePoint 1 i t) := by
  simp only [edgePoint, cycVertex, vadd, scale]
  apply Prod.ext <;> ring

set_option maxHeartbeats 1000000 in
lemma unit_edge0 (t : ℚ) (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    gNorm (1 - t / 3, 2 * t / 3) = 1 := by
  have hy : 0 ≤ 2 * t / 3 := by linarith
  have hx : 0 ≤ 1 - t / 3 := by linarith
  have hxy : 2 * t / 3 ≤ 1 - t / 3 := by linarith
  rw [gNorm_sector (1 - t / 3) (2 * t / 3) hy hxy]
  ring

set_option maxHeartbeats 1000000 in
lemma unit_edge1 (t : ℚ) (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    gNorm (2 * (1 - t) / 3, 2 / 3 + t / 3) = 1 := by
  have hx : 0 ≤ 2 * (1 - t) / 3 := by linarith
  have hy : 0 ≤ 2 / 3 + t / 3 := by linarith
  have hxy : 2 * (1 - t) / 3 ≤ 2 / 3 + t / 3 := by linarith
  rw [gNorm_comm, gNorm_sector (2 / 3 + t / 3) (2 * (1 - t) / 3) hx hxy]
  ring

set_option maxHeartbeats 1000000 in
lemma edgePoint_unit_coord (i : Fin 8) (t : ℚ) :
    edgePoint 1 i t =
      match i with
      | 0 => (1 - t / 3, 2 * t / 3)
      | 1 => (2 * (1 - t) / 3, 2 / 3 + t / 3)
      | 2 => (-(2 * t / 3), 1 - t / 3)
      | 3 => (-(2 / 3 + t / 3), 2 * (1 - t) / 3)
      | 4 => (-(1 - t / 3), -(2 * t / 3))
      | 5 => (-(2 * (1 - t) / 3), -(2 / 3 + t / 3))
      | 6 => (2 * t / 3, -(1 - t / 3))
      | 7 => (2 / 3 + t / 3, -(2 * (1 - t) / 3)) := by
  fin_cases i <;>
    simp only [edgePoint, cycVertex, cycDir, dirVec, vadd, scale, ← cycSucc_add, cycSucc] <;>
    apply Prod.ext <;> ring

set_option maxHeartbeats 1000000 in
lemma edge_on_sphere (R : ℚ) (hR : 0 ≤ R) (i : Fin 8) (t : ℚ) (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    gNorm (edgePoint R i t) = R := by
  rw [edgePoint_scale, gNorm_scale, abs_of_nonneg hR]
  have hunit : gNorm (edgePoint 1 i t) = 1 := by
    rw [edgePoint_unit_coord]
    fin_cases i <;> simp only []
    · exact unit_edge0 t ht0 ht1
    · exact unit_edge1 t ht0 ht1
    · rw [gNorm_neg₁, gNorm_comm]
      exact unit_edge0 t ht0 ht1
    · rw [gNorm_neg₁, gNorm_comm]
      exact unit_edge1 t ht0 ht1
    · rw [gNorm_neg₁₂]
      exact unit_edge0 t ht0 ht1
    · rw [gNorm_neg₁₂]
      exact unit_edge1 t ht0 ht1
    · rw [gNorm_neg₂, gNorm_comm]
      exact unit_edge0 t ht0 ht1
    · rw [gNorm_neg₂, gNorm_comm]
      exact unit_edge1 t ht0 ht1
  rw [hunit, mul_one]

set_option maxHeartbeats 1000000 in
lemma edgePoint_to_end (R : ℚ) (i : Fin 8) (t : ℚ) :
    vsub (cycVertex R (i + 1)) (edgePoint R i t) =
      scale (1 - t) (vsub (cycVertex R (i + 1)) (cycVertex R i)) := by
  simp only [edgePoint, vsub, vadd, scale]
  apply Prod.ext <;> ring

/- Polygonal `g`-length. -/
def pathLen : List (ℚ × ℚ) → ℚ
  | [] => 0
  | [_] => 0
  | a :: b :: rest => gNorm (vsub b a) + pathLen (b :: rest)

set_option maxHeartbeats 1000000 in
lemma pathLen_cons2 (a b : ℚ × ℚ) (rest : List (ℚ × ℚ)) :
    pathLen (a :: b :: rest) = gNorm (vsub b a) + pathLen (b :: rest) := rfl

set_option maxHeartbeats 1000000 in
lemma pathLen_nonneg : ∀ xs : List (ℚ × ℚ), 0 ≤ pathLen xs
  | [] => by simp [pathLen]
  | [_] => by simp [pathLen]
  | a :: b :: rest => by
      rw [pathLen_cons2]
      exact add_nonneg (gNorm_nonneg _) (pathLen_nonneg (b :: rest))

/- Last element, with a dummy value on the empty list. -/
def listLast : List (ℚ × ℚ) → ℚ × ℚ
  | [] => (0, 0)
  | [a] => a
  | _ :: b :: rest => listLast (b :: rest)

set_option maxHeartbeats 1000000 in
lemma listLast_cons_ne (a : ℚ × ℚ) (xs : List (ℚ × ℚ)) (h : xs ≠ []) :
    listLast (a :: xs) = listLast xs := by
  cases xs with
  | nil => contradiction
  | cons _ _ => rfl

set_option maxHeartbeats 1000000 in
lemma listLast_eq_getLast : ∀ xs : List (ℚ × ℚ), (h : xs ≠ []) → listLast xs = xs.getLast h
  | [], h => absurd rfl h
  | [a], _ => by simp [listLast, List.getLast_singleton]
  | a :: b :: rest, _ => by
      rw [listLast, List.getLast_cons_cons]
      exact listLast_eq_getLast (b :: rest) (by simp)

def cycTake (R : ℚ) (i : Fin 8) : ℕ → List (ℚ × ℚ)
  | 0 => []
  | n + 1 => cycVertex R i :: cycTake R (i + 1) n

set_option maxHeartbeats 1000000 in
lemma cycTake_succ (R : ℚ) (i : Fin 8) (n : ℕ) :
    cycTake R i (n + 1) = cycVertex R i :: cycTake R (i + 1) n := rfl

set_option maxHeartbeats 1000000 in
lemma cycTake_ne (R : ℚ) (i : Fin 8) {n : ℕ} (hn : n ≠ 0) : cycTake R i n ≠ [] := by
  cases n with
  | zero => contradiction
  | succ _ => simp [cycTake]

set_option maxHeartbeats 1000000 in
lemma pathLen_along (R : ℚ) (hR : 0 ≤ R) (i : Fin 8) :
    ∀ n : ℕ, pathLen (cycVertex R i :: cycTake R (i + 1) n) = (n : ℚ) * ((5 / 6) * R)
  | 0 => by simp [cycTake, pathLen]
  | n + 1 => by
      rw [cycTake_succ, pathLen_cons2, edge_g R hR i, pathLen_along R hR (i + 1) n]
      have hcast : ((n + 1 : ℕ) : ℚ) = (n : ℚ) + 1 := by simp [Nat.cast_add]
      rw [hcast]
      ring

set_option maxHeartbeats 1000000 in
lemma pathLen_from_edge (R : ℚ) (i : Fin 8) (t : ℚ) (n : ℕ)
    (hR : 0 ≤ R) (_ht0 : 0 ≤ t) (ht1 : t ≤ 1) (hn : n ≠ 0) :
    pathLen (edgePoint R i t :: cycTake R (i + 1) n) =
      (1 - t) * ((5 / 6) * R) + ((n - 1 : ℕ) : ℚ) * ((5 / 6) * R) := by
  cases n with
  | zero => contradiction
  | succ n =>
      rw [cycTake_succ, pathLen_cons2, edgePoint_to_end, gNorm_scale,
        abs_of_nonneg (sub_nonneg.mpr ht1), edge_g R hR i, pathLen_along R hR (i + 1) n]
      have hn' : (n + 1 - 1 : ℕ) = n := by omega
      rw [hn']

set_option maxHeartbeats 1000000 in
lemma pathLen_from_edge_le (R : ℚ) (i : Fin 8) (t : ℚ) (n : ℕ)
    (hR : 0 ≤ R) (ht0 : 0 ≤ t) (ht1 : t ≤ 1) (hn : n ≠ 0) (hn8 : n ≤ 8) :
    pathLen (edgePoint R i t :: cycTake R (i + 1) n) ≤ (20 / 3) * R := by
  rw [pathLen_from_edge R i t n hR ht0 ht1 hn]
  have h1 : 1 - t ≤ 1 := by linarith
  have h2 : ((n - 1 : ℕ) : ℚ) ≤ 7 := by
    have : n - 1 ≤ 7 := by omega
    exact_mod_cast this
  have hc : 0 ≤ (5 / 6) * R := mul_nonneg (by norm_num) hR
  have ha := mul_le_mul_of_nonneg_right h1 hc
  have hb := mul_le_mul_of_nonneg_right h2 hc
  have hsum : (1 - t) * ((5 / 6) * R) + ((n - 1 : ℕ) : ℚ) * ((5 / 6) * R) ≤
      1 * ((5 / 6) * R) + 7 * ((5 / 6) * R) := add_le_add ha hb
  have h83 : 1 * ((5 / 6) * R) + 7 * ((5 / 6) * R) = (20 / 3) * R := by ring
  linarith

/- Number of counterclockwise vertices from `i + 1` through `k`, inclusive. -/
def ccwCount (i k : Fin 8) : ℕ := (k - (i + 1)).val + 1

set_option maxHeartbeats 1000000 in
lemma ccwCount_bounds (i k : Fin 8) : ccwCount i k ≠ 0 ∧ ccwCount i k ≤ 8 := by
  unfold ccwCount
  have hlt : (k - (i + 1)).val < 8 := (k - (i + 1)).isLt
  constructor <;> omega

set_option maxHeartbeats 1000000 in
lemma ccwCount_pred (i k : Fin 8) : ccwCount i k - 1 = (k - (i + 1)).val := by
  unfold ccwCount
  exact Nat.add_sub_cancel _ 1

/- Value of the last counterclockwise index, stated on `ℕ` so the `Fin` proof is irrelevant. -/
set_option maxHeartbeats 1000000 in
lemma ccw_index_val (i k : Fin 8) :
    ((i + 1).val + (ccwCount i k - 1)) % 8 = k.val := by
  rw [ccwCount_pred, Fin.val_sub]
  have ha : (i + 1).val ≤ 8 := Nat.le_of_lt (i + 1).isLt
  have hb : k.val < 8 := k.isLt
  have hsum : (i + 1).val + (8 - (i + 1).val) = 8 := by omega
  calc
    ((i + 1).val + (((8 - (i + 1).val) + k.val) % 8)) % 8
        = ((i + 1).val + ((8 - (i + 1).val) + k.val)) % 8 := by
          rw [Nat.add_mod_mod]
    _ = ((i + 1).val + (8 - (i + 1).val) + k.val) % 8 := by
          congr 1
          omega
    _ = (8 + k.val) % 8 := by rw [hsum]
    _ = (k.val + 8) % 8 := by rw [Nat.add_comm]
    _ = k.val % 8 := Nat.add_mod_right k.val 8
    _ = k.val := Nat.mod_eq_of_lt hb

/- `n - 1` as a `Fin 8`, for `1 ≤ n ≤ 8`. The bound proof lives in this definition. -/
def finSubOne (n : ℕ) (_hn : n ≠ 0) (hn8 : n ≤ 8) : Fin 8 :=
  ⟨n - 1, by omega⟩

set_option maxHeartbeats 1000000 in
lemma ccw_last (i k : Fin 8) :
    i + 1 + finSubOne (ccwCount i k) (ccwCount_bounds i k).1 (ccwCount_bounds i k).2 = k := by
  apply Fin.ext
  rw [Fin.val_add, finSubOne, Fin.val_mk]
  exact ccw_index_val i k

set_option maxHeartbeats 1000000 in
lemma fin_succ_add (i : Fin 8) (n : ℕ) (hn : n < 8) (hn1 : n + 1 < 8) :
    i + 1 + (⟨n, hn⟩ : Fin 8) = i + (⟨n + 1, hn1⟩ : Fin 8) := by
  apply Fin.ext
  have h1 : (i + 1).val = (i.val + 1) % 8 := by
    rw [Fin.val_add]
    rfl
  calc
    (i + 1 + (⟨n, hn⟩ : Fin 8)).val = ((i + 1).val + n) % 8 := by
      rw [Fin.val_add, Fin.val_mk]
    _ = ((i.val + 1) % 8 + n) % 8 := by rw [h1]
    _ = (i.val + 1 + n) % 8 := Nat.mod_add_mod _ _ _
    _ = (i.val + (n + 1)) % 8 := by
      have : i.val + 1 + n = i.val + (n + 1) := by omega
      rw [this]
    _ = (i + (⟨n + 1, hn1⟩ : Fin 8)).val := by rw [Fin.val_add, Fin.val_mk]

set_option maxHeartbeats 1000000 in
lemma listLast_cycTake (R : ℚ) (i : Fin 8) :
    ∀ n : ℕ, (hn : n ≠ 0) → (hn8 : n ≤ 8) →
      listLast (cycTake R i n) = cycVertex R (i + finSubOne n hn hn8)
  | 0, hn, _ => absurd rfl hn
  | 1, _hn, hn8 => by
      simp only [cycTake, listLast]
      apply congrArg (cycVertex R)
      apply Fin.ext
      have h0 : (finSubOne 1 _hn hn8).val = 0 := by simp [finSubOne]
      rw [Fin.val_add, h0]
      exact (Nat.mod_eq_of_lt i.isLt).symm
  | n + 2, hn, hn8 => by
      rw [cycTake_succ]
      have htail : cycTake R (i + 1) (n + 1) ≠ [] := cycTake_ne R (i + 1) (by omega)
      rw [listLast_cons_ne (cycVertex R i) (cycTake R (i + 1) (n + 1)) htail]
      rw [listLast_cycTake R (i + 1) (n + 1) (by omega) (by omega)]
      apply congrArg (cycVertex R)
      apply Fin.ext
      simp only [Fin.val_add, finSubOne]
      have h1 : (n + 1) - 1 = n := by omega
      have h2 : (n + 2) - 1 = n + 1 := by omega
      rw [h1, h2]
      have hone : ((1 : Fin 8) : ℕ) = 1 := Fin.val_one 6
      rw [hone, Nat.mod_add_mod]
      have : i.val + 1 + n = i.val + (n + 1) := by omega
      rw [this]

set_option maxHeartbeats 1000000 in
lemma cycTake_g (R : ℚ) (hR : 0 ≤ R) (i : Fin 8) :
    ∀ n : ℕ, ∀ q ∈ cycTake R i n, gNorm q = R
  | 0, _, hq => by simp [cycTake] at hq
  | n + 1, q, hq => by
      simp only [cycTake, List.mem_cons] at hq
      rcases hq with rfl | hq
      · exact cycVertex_norm R hR i
      · exact cycTake_g R hR (i + 1) n q hq

/- `g` is at least `r` along every segment of a polyline. -/
def segLower (r : ℚ) : List (ℚ × ℚ) → Prop
  | [] => True
  | [_] => True
  | a :: b :: rest =>
      (∀ t, 0 ≤ t → t ≤ 1 →
        r ≤ gNorm (vadd (scale (1 - t) a) (scale t b))) ∧
      segLower r (b :: rest)

set_option maxHeartbeats 1000000 in
lemma edgePoint_segment (R : ℚ) (i : Fin 8) (t s : ℚ) :
    vadd (scale (1 - s) (edgePoint R i t)) (scale s (cycVertex R (i + 1))) =
      edgePoint R i ((1 - s) * t + s) := by
  simp only [edgePoint, vadd, scale]
  apply Prod.ext <;> ring

set_option maxHeartbeats 1000000 in
lemma segLower_edge (R r : ℚ) (hR : 0 ≤ R) (hr : r ≤ R) (i : Fin 8) :
    ∀ n : ℕ, segLower r (cycTake R i n)
  | 0 => by simp [cycTake, segLower]
  | 1 => by simp [cycTake, segLower]
  | n + 2 => by
      rw [cycTake_succ, cycTake_succ]
      refine ⟨?_, ?_⟩
      · intro t ht0 ht1
        exact le_trans hr (le_of_eq (edge_on_sphere R hR i t ht0 ht1).symm)
      · simpa [cycTake_succ] using segLower_edge R r hR hr (i + 1) (n + 1)

set_option maxHeartbeats 1000000 in
lemma segLower_from_edge (R r : ℚ) (i : Fin 8) (t : ℚ) (n : ℕ)
    (hR : 0 ≤ R) (hr : r ≤ R) (ht0 : 0 ≤ t) (ht1 : t ≤ 1) (hn : n ≠ 0) :
    segLower r (edgePoint R i t :: cycTake R (i + 1) n) := by
  cases n with
  | zero => contradiction
  | succ n =>
      rw [cycTake_succ]
      refine ⟨?_, segLower_edge R r hR hr (i + 1) (n + 1)⟩
      intro s hs0 hs1
      rw [edgePoint_segment]
      have ht'0 : 0 ≤ (1 - s) * t + s := by nlinarith
      have ht'1 : (1 - s) * t + s ≤ 1 := by nlinarith
      exact le_trans hr (le_of_eq (edge_on_sphere R hR i _ ht'0 ht'1).symm)

/- The positive east–northeast edge. -/
set_option maxHeartbeats 1000000 in
lemma on_edge_0 (R x y : ℚ) (hR : 0 < R) (hy : 0 ≤ y) (hxy : y ≤ x)
    (hg : x + y / 2 = R) :
    ∃ t : ℚ, 0 ≤ t ∧ t ≤ 1 ∧ edgePoint R 0 t = (x, y) := by
  have hxeq : x = R - y / 2 := by linarith
  have hyR : y ≤ (2 / 3) * R := by linarith
  have hden : 0 < 2 * R := mul_pos (by norm_num : (0 : ℚ) < 2) hR
  refine ⟨3 * y / (2 * R), ?_, ?_, ?_⟩
  · exact div_nonneg (mul_nonneg (by norm_num : (0 : ℚ) ≤ 3) hy) (le_of_lt hden)
  · rw [div_le_one hden]; linarith
  · rw [hxeq]
    simp only [edgePoint, cycVertex, cycDir, dirVec, vadd, scale, ← cycSucc_add, cycSucc]
    apply Prod.ext <;> field_simp [hR.ne'] <;> ring

set_option maxHeartbeats 1000000 in
lemma on_edge_1 (R x y : ℚ) (hR : 0 < R) (hx : 0 ≤ x) (hxy : x ≤ y)
    (hg : y + x / 2 = R) :
    ∃ t : ℚ, 0 ≤ t ∧ t ≤ 1 ∧ edgePoint R 1 t = (x, y) := by
  have hyeq : y = R - x / 2 := by linarith
  have hxR : x ≤ (2 / 3) * R := by linarith
  have hden : 0 < 2 * R := mul_pos (by norm_num : (0 : ℚ) < 2) hR
  refine ⟨1 - 3 * x / (2 * R), ?_, ?_, ?_⟩
  · have : 3 * x / (2 * R) ≤ 1 := by rw [div_le_one hden]; linarith
    linarith
  · have : 0 ≤ 3 * x / (2 * R) :=
      div_nonneg (mul_nonneg (by norm_num : (0 : ℚ) ≤ 3) hx) (le_of_lt hden)
    linarith
  · rw [hyeq]
    simp only [edgePoint, cycVertex, cycDir, dirVec, vadd, scale, ← cycSucc_add, cycSucc]
    apply Prod.ext <;> field_simp [hR.ne'] <;> ring

set_option maxHeartbeats 1000000 in
lemma on_edge_2 (R x y : ℚ) (hR : 0 < R) (hx : x ≤ 0) (hxy : -x ≤ y)
    (hg : y - x / 2 = R) :
    ∃ t : ℚ, 0 ≤ t ∧ t ≤ 1 ∧ edgePoint R 2 t = (x, y) := by
  have hyeq : y = R + x / 2 := by linarith
  have hxR : -x ≤ (2 / 3) * R := by linarith
  have hden : 0 < 2 * R := mul_pos (by norm_num : (0 : ℚ) < 2) hR
  have hxnn : 0 ≤ -x := neg_nonneg.mpr hx
  refine ⟨-3 * x / (2 * R), ?_, ?_, ?_⟩
  · have hnum : 0 ≤ 3 * (-x) := mul_nonneg (by norm_num : (0 : ℚ) ≤ 3) hxnn
    have heq : 3 * (-x) / (2 * R) = -3 * x / (2 * R) := by ring
    exact heq ▸ div_nonneg hnum (le_of_lt hden)
  · have : 3 * (-x) / (2 * R) ≤ 1 := by rw [div_le_one hden]; linarith
    have heq : 3 * (-x) / (2 * R) = -3 * x / (2 * R) := by ring
    linarith
  · rw [hyeq]
    simp only [edgePoint, cycVertex, cycDir, dirVec, vadd, scale, ← cycSucc_add, cycSucc]
    apply Prod.ext <;> field_simp [hR.ne'] <;> ring

set_option maxHeartbeats 1000000 in
lemma on_edge_3 (R x y : ℚ) (hR : 0 < R) (hy : 0 ≤ y) (hxy : y ≤ -x)
    (hg : -x + y / 2 = R) :
    ∃ t : ℚ, 0 ≤ t ∧ t ≤ 1 ∧ edgePoint R 3 t = (x, y) := by
  have hxeq : x = -R + y / 2 := by linarith
  have hyR : y ≤ (2 / 3) * R := by linarith
  have hden : 0 < 2 * R := mul_pos (by norm_num : (0 : ℚ) < 2) hR
  refine ⟨1 - 3 * y / (2 * R), ?_, ?_, ?_⟩
  · have : 3 * y / (2 * R) ≤ 1 := by rw [div_le_one hden]; linarith
    linarith
  · have : 0 ≤ 3 * y / (2 * R) :=
      div_nonneg (mul_nonneg (by norm_num : (0 : ℚ) ≤ 3) hy) (le_of_lt hden)
    linarith
  · rw [hxeq]
    simp only [edgePoint, cycVertex, cycDir, dirVec, vadd, scale, ← cycSucc_add, cycSucc]
    apply Prod.ext <;> field_simp [hR.ne'] <;> ring

set_option maxHeartbeats 1000000 in
lemma on_edge_4 (R x y : ℚ) (hR : 0 < R) (hy : y ≤ 0) (hxy : -y ≤ -x)
    (hg : -x - y / 2 = R) :
    ∃ t : ℚ, 0 ≤ t ∧ t ≤ 1 ∧ edgePoint R 4 t = (x, y) := by
  have hxeq : x = -R - y / 2 := by linarith
  have hyR : -y ≤ (2 / 3) * R := by linarith
  have hden : 0 < 2 * R := mul_pos (by norm_num : (0 : ℚ) < 2) hR
  have hynn : 0 ≤ -y := neg_nonneg.mpr hy
  refine ⟨-3 * y / (2 * R), ?_, ?_, ?_⟩
  · have hnum : 0 ≤ 3 * (-y) := mul_nonneg (by norm_num : (0 : ℚ) ≤ 3) hynn
    have heq : 3 * (-y) / (2 * R) = -3 * y / (2 * R) := by ring
    exact heq ▸ div_nonneg hnum (le_of_lt hden)
  · have : 3 * (-y) / (2 * R) ≤ 1 := by rw [div_le_one hden]; linarith
    have heq : 3 * (-y) / (2 * R) = -3 * y / (2 * R) := by ring
    linarith
  · rw [hxeq]
    simp only [edgePoint, cycVertex, cycDir, dirVec, vadd, scale, ← cycSucc_add, cycSucc]
    apply Prod.ext <;> field_simp [hR.ne'] <;> ring

set_option maxHeartbeats 1000000 in
lemma on_edge_5 (R x y : ℚ) (hR : 0 < R) (hx : x ≤ 0) (hxy : -x ≤ -y)
    (hg : -y - x / 2 = R) :
    ∃ t : ℚ, 0 ≤ t ∧ t ≤ 1 ∧ edgePoint R 5 t = (x, y) := by
  have hyeq : y = -R - x / 2 := by linarith
  have hxR : -x ≤ (2 / 3) * R := by linarith
  have hden : 0 < 2 * R := mul_pos (by norm_num : (0 : ℚ) < 2) hR
  have hxnn : 0 ≤ -x := neg_nonneg.mpr hx
  refine ⟨1 + 3 * x / (2 * R), ?_, ?_, ?_⟩
  · have hnum : 0 ≤ 2 * R + 3 * x := by linarith
    have hdiv : 0 ≤ (2 * R + 3 * x) / (2 * R) := div_nonneg hnum (le_of_lt hden)
    have heq : (2 * R + 3 * x) / (2 * R) = 1 + 3 * x / (2 * R) := by
      rw [add_div, div_self (ne_of_gt hden)]
    linarith
  · have hnonneg : 0 ≤ 3 * (-x) / (2 * R) :=
      div_nonneg (mul_nonneg (by norm_num : (0 : ℚ) ≤ 3) hxnn) (le_of_lt hden)
    have heq : 3 * (-x) / (2 * R) = -(3 * x / (2 * R)) := by ring
    linarith
  · rw [hyeq]
    simp only [edgePoint, cycVertex, cycDir, dirVec, vadd, scale, ← cycSucc_add, cycSucc]
    apply Prod.ext <;> field_simp [hR.ne'] <;> ring

set_option maxHeartbeats 1000000 in
lemma on_edge_6 (R x y : ℚ) (hR : 0 < R) (hx : 0 ≤ x) (hxy : x ≤ -y)
    (hg : -y + x / 2 = R) :
    ∃ t : ℚ, 0 ≤ t ∧ t ≤ 1 ∧ edgePoint R 6 t = (x, y) := by
  have hyeq : y = -R + x / 2 := by linarith
  have hxR : x ≤ (2 / 3) * R := by linarith
  have hden : 0 < 2 * R := mul_pos (by norm_num : (0 : ℚ) < 2) hR
  refine ⟨3 * x / (2 * R), ?_, ?_, ?_⟩
  · exact div_nonneg (mul_nonneg (by norm_num : (0 : ℚ) ≤ 3) hx) (le_of_lt hden)
  · rw [div_le_one hden]; linarith
  · rw [hyeq]
    simp only [edgePoint, cycVertex, cycDir, dirVec, vadd, scale, ← cycSucc_add, cycSucc]
    apply Prod.ext <;> field_simp [hR.ne'] <;> ring

set_option maxHeartbeats 1000000 in
lemma on_edge_7 (R x y : ℚ) (hR : 0 < R) (hy : y ≤ 0) (hxy : -y ≤ x)
    (hg : x - y / 2 = R) :
    ∃ t : ℚ, 0 ≤ t ∧ t ≤ 1 ∧ edgePoint R 7 t = (x, y) := by
  have hxeq : x = R + y / 2 := by linarith
  have hyR : -y ≤ (2 / 3) * R := by linarith
  have hden : 0 < 2 * R := mul_pos (by norm_num : (0 : ℚ) < 2) hR
  have hynn : 0 ≤ -y := neg_nonneg.mpr hy
  refine ⟨1 + 3 * y / (2 * R), ?_, ?_, ?_⟩
  · have hnum : 0 ≤ 2 * R + 3 * y := by linarith
    have hdiv : 0 ≤ (2 * R + 3 * y) / (2 * R) := div_nonneg hnum (le_of_lt hden)
    have heq : (2 * R + 3 * y) / (2 * R) = 1 + 3 * y / (2 * R) := by
      rw [add_div, div_self (ne_of_gt hden)]
    linarith
  · have hnonneg : 0 ≤ 3 * (-y) / (2 * R) :=
      div_nonneg (mul_nonneg (by norm_num : (0 : ℚ) ≤ 3) hynn) (le_of_lt hden)
    have heq : 3 * (-y) / (2 * R) = -(3 * y / (2 * R)) := by ring
    linarith
  · rw [hxeq]
    simp only [edgePoint, cycVertex, cycDir, dirVec, vadd, scale, ← cycSucc_add, cycSucc]
    apply Prod.ext <;> field_simp [hR.ne'] <;> ring

set_option maxHeartbeats 1000000 in
lemma on_octagon_edge (R : ℚ) (p : ℚ × ℚ) (hR : 0 < R) (hp : gNorm p = R) :
    ∃ i : Fin 8, ∃ t : ℚ, 0 ≤ t ∧ t ≤ 1 ∧ edgePoint R i t = p := by
  rcases le_total |p.2| |p.1| with hord | hord
  · by_cases hx : 0 ≤ p.1 <;> by_cases hy : 0 ≤ p.2
    · have hxy : p.2 ≤ p.1 := by simpa [abs_of_nonneg hx, abs_of_nonneg hy] using hord
      have hgform : p.1 + p.2 / 2 = R := by rw [← gNorm_sector p.1 p.2 hy hxy]; exact hp
      obtain ⟨t, ht0, ht1, heq⟩ := on_edge_0 R p.1 p.2 hR hy hxy hgform
      exact ⟨0, t, ht0, ht1, heq⟩
    · have hy' : p.2 < 0 := lt_of_not_ge hy
      have hxy : -p.2 ≤ p.1 := by simpa [abs_of_nonneg hx, abs_of_neg hy'] using hord
      have hgform : p.1 - p.2 / 2 = R := by
        have hgabs : p.1 + (-p.2) / 2 = R := by
          rw [← gNorm_sector p.1 (-p.2) (neg_nonneg.mpr (le_of_lt hy')) hxy, gNorm_neg₂]
          exact hp
        linarith
      obtain ⟨t, ht0, ht1, heq⟩ := on_edge_7 R p.1 p.2 hR (le_of_lt hy') hxy hgform
      exact ⟨7, t, ht0, ht1, heq⟩
    · have hx' : p.1 < 0 := lt_of_not_ge hx
      have hxy : p.2 ≤ -p.1 := by simpa [abs_of_neg hx', abs_of_nonneg hy] using hord
      have hgform : -p.1 + p.2 / 2 = R := by
        rw [← gNorm_sector (-p.1) p.2 hy hxy, gNorm_neg₁]
        exact hp
      obtain ⟨t, ht0, ht1, heq⟩ := on_edge_3 R p.1 p.2 hR hy hxy hgform
      exact ⟨3, t, ht0, ht1, heq⟩
    · have hx' : p.1 < 0 := lt_of_not_ge hx
      have hy' : p.2 < 0 := lt_of_not_ge hy
      have hxy : -p.2 ≤ -p.1 := by simpa [abs_of_neg hx', abs_of_neg hy'] using hord
      have hgform : -p.1 - p.2 / 2 = R := by
        have hgabs : -p.1 + (-p.2) / 2 = R := by
          rw [← gNorm_sector (-p.1) (-p.2) (neg_nonneg.mpr (le_of_lt hy')) hxy, gNorm_neg₁₂]
          exact hp
        linarith
      obtain ⟨t, ht0, ht1, heq⟩ := on_edge_4 R p.1 p.2 hR (le_of_lt hy') hxy hgform
      exact ⟨4, t, ht0, ht1, heq⟩
  · by_cases hy : 0 ≤ p.2 <;> by_cases hx : 0 ≤ p.1
    · have hxy : p.1 ≤ p.2 := by simpa [abs_of_nonneg hy, abs_of_nonneg hx] using hord
      have hgform : p.2 + p.1 / 2 = R := by
        rw [← gNorm_sector p.2 p.1 hx hxy, gNorm_comm]
        exact hp
      obtain ⟨t, ht0, ht1, heq⟩ := on_edge_1 R p.1 p.2 hR hx hxy hgform
      exact ⟨1, t, ht0, ht1, heq⟩
    · have hx' : p.1 < 0 := lt_of_not_ge hx
      have hxy : -p.1 ≤ p.2 := by simpa [abs_of_nonneg hy, abs_of_neg hx'] using hord
      have hgform : p.2 - p.1 / 2 = R := by
        have hgabs : p.2 + (-p.1) / 2 = R := by
          rw [← gNorm_sector p.2 (-p.1) (neg_nonneg.mpr (le_of_lt hx')) hxy, gNorm_comm, gNorm_neg₁]
          exact hp
        linarith
      obtain ⟨t, ht0, ht1, heq⟩ := on_edge_2 R p.1 p.2 hR (le_of_lt hx') hxy hgform
      exact ⟨2, t, ht0, ht1, heq⟩
    · have hy' : p.2 < 0 := lt_of_not_ge hy
      have hxy : p.1 ≤ -p.2 := by simpa [abs_of_neg hy', abs_of_nonneg hx] using hord
      have hgform : -p.2 + p.1 / 2 = R := by
        rw [← gNorm_sector (-p.2) p.1 hx hxy, gNorm_comm, gNorm_neg₂]
        exact hp
      obtain ⟨t, ht0, ht1, heq⟩ := on_edge_6 R p.1 p.2 hR hx hxy hgform
      exact ⟨6, t, ht0, ht1, heq⟩
    · have hx' : p.1 < 0 := lt_of_not_ge hx
      have hy' : p.2 < 0 := lt_of_not_ge hy
      have hxy : -p.1 ≤ -p.2 := by simpa [abs_of_neg hy', abs_of_neg hx'] using hord
      have hgform : -p.2 - p.1 / 2 = R := by
        have hgabs : -p.2 + (-p.1) / 2 = R := by
          rw [← gNorm_sector (-p.2) (-p.1) (neg_nonneg.mpr (le_of_lt hx')) hxy,
            gNorm_comm, gNorm_neg₁₂]
          exact hp
        linarith
      obtain ⟨t, ht0, ht1, heq⟩ := on_edge_5 R p.1 p.2 hR (le_of_lt hx') hxy hgform
      exact ⟨5, t, ht0, ht1, heq⟩

set_option maxHeartbeats 1000000 in
lemma radial_ratio (R ρ : ℚ) (hρ : 0 < ρ) (hg : ρ ≤ R) : 1 ≤ R / ρ := by
  have hdiv : ρ / ρ ≤ R / ρ := div_le_div_of_nonneg_right hg (le_of_lt hρ)
  simpa [div_self (ne_of_gt hρ)] using hdiv

set_option maxHeartbeats 1000000 in
lemma radial_g (z : ℚ × ℚ) (R : ℚ) (hR : 0 ≤ R) (hρ : 0 < gNorm z) :
    gNorm (scale (R / gNorm z) z) = R := by
  rw [gNorm_scale, abs_of_nonneg (div_nonneg hR (le_of_lt hρ))]
  exact div_mul_cancel₀ R (ne_of_gt hρ)

set_option maxHeartbeats 1000000 in
lemma radial_len (z : ℚ × ℚ) (R : ℚ) (_hR : 0 ≤ R) (hρ : 0 < gNorm z) (hg : gNorm z ≤ R) :
    gNorm (vsub (scale (R / gNorm z) z) z) = R - gNorm z := by
  set ρ := gNorm z
  have hsub : vsub (scale (R / ρ) z) z = scale (R / ρ - 1) z := by
    simp [vsub, scale]
    constructor <;> ring
  rw [hsub, gNorm_scale]
  have hnn : 0 ≤ R / ρ - 1 := by
    have := radial_ratio R ρ hρ hg
    linarith
  rw [abs_of_nonneg hnn, sub_mul, div_mul_cancel₀ R (ne_of_gt hρ), one_mul]

set_option maxHeartbeats 1000000 in
lemma radial_segment_lower (z : ℚ × ℚ) (R t : ℚ) (_hR : 0 ≤ R) (hρ : 0 < gNorm z)
    (hg : gNorm z ≤ R) (ht0 : 0 ≤ t) (_ht1 : t ≤ 1) :
    gNorm z ≤
      gNorm (vadd (scale (1 - t) z) (scale t (scale (R / gNorm z) z))) := by
  set ρ := gNorm z
  have hq : vadd (scale (1 - t) z) (scale t (scale (R / ρ) z)) =
      scale ((1 - t) + t * (R / ρ)) z := by
    simp [vadd, scale]
    constructor <;> ring
  rw [hq, gNorm_scale]
  have hα : 1 ≤ (1 - t) + t * (R / ρ) := by
    have hge := radial_ratio R ρ hρ hg
    have := mul_le_mul_of_nonneg_left hge ht0
    linarith
  rw [abs_of_nonneg (by linarith : 0 ≤ (1 - t) + t * (R / ρ))]
  have := mul_le_mul_of_nonneg_right hα (le_of_lt hρ)
  simpa using this

/- Reference detour: radially out to radius `11 B h`, then once around that
octagon to `11 B h · u`. The path has `g`-length at most `179 B h` and stays
at radius at least `8 B h`. -/
set_option maxHeartbeats 1000000 in
lemma detour_reference (B h : ℚ) (z : ℚ × ℚ) (u : Dir)
    (hB : (1 : ℚ) ≤ B) (hh : 0 ≤ h)
    (hzlo : 8 * B * h ≤ gNorm z) (hzhi : gNorm z ≤ 11 * B * h)
    (hpos : 0 < gNorm z) :
    ∃ xs : List (ℚ × ℚ), ∃ hne : xs ≠ [],
      xs.head hne = z ∧
      xs.getLast hne = scale (11 * B * h) (dirVec u) ∧
      pathLen xs ≤ 179 * B * h ∧
      (∀ q ∈ xs, 8 * B * h ≤ gNorm q) ∧
      segLower (8 * B * h) xs := by
  set R : ℚ := 11 * B * h
  have hB0 : 0 ≤ B := le_trans (by norm_num) hB
  have hRnn : 0 ≤ R := by positivity
  have hRpos : 0 < R := by linarith
  have hrR : 8 * B * h ≤ R := by nlinarith
  set ρ : ℚ := gNorm z
  let P : ℚ × ℚ := scale (R / ρ) z
  have hPg : gNorm P = R := radial_g z R hRnn hpos
  obtain ⟨i, t, ht0, ht1, hpt⟩ := on_octagon_edge R P hRpos hPg
  let k : Fin 8 := vertexIndex u
  let n : ℕ := ccwCount i k
  have hn0 : n ≠ 0 := (ccwCount_bounds i k).1
  have hn8 : n ≤ 8 := (ccwCount_bounds i k).2
  let xs : List (ℚ × ℚ) := z :: P :: cycTake R (i + 1) n
  have hne : xs ≠ [] := by simp [xs]
  refine ⟨xs, hne, ?_, ?_, ?_, ?_, ?_⟩
  · simp [xs, List.head_cons]
  · have hlast : listLast xs = cycVertex R k := by
      have htake : cycTake R (i + 1) n ≠ [] := cycTake_ne R (i + 1) hn0
      simp only [xs]
      rw [listLast_cons_ne z (P :: cycTake R (i + 1) n) (by simp),
        listLast_cons_ne P (cycTake R (i + 1) n) htake,
        listLast_cycTake R (i + 1) n hn0 hn8]
      apply congrArg (cycVertex R)
      apply Fin.ext
      rw [Fin.val_add, finSubOne, Fin.val_mk]
      simpa [n] using ccw_index_val i k
    rw [listLast_eq_getLast xs hne] at hlast
    simpa [k, R] using hlast.trans (cycVertex_index R u)
  · have hrad : gNorm (vsub P z) = R - ρ := radial_len z R hRnn hpos hzhi
    have hbnd : pathLen (P :: cycTake R (i + 1) n) ≤ (20 / 3) * R := by
      simpa [hpt] using pathLen_from_edge_le R i t n hRnn ht0 ht1 hn0 hn8
    have hsplit : pathLen xs = gNorm (vsub P z) + pathLen (P :: cycTake R (i + 1) n) := by
      simp [xs, pathLen_cons2]
    have hsum : pathLen xs ≤ (R - ρ) + (20 / 3) * R := by linarith
    have hradle : R - ρ ≤ 3 * B * h := by nlinarith [hzlo]
    have hper : (20 / 3) * R = (220 / 3) * B * h := by simp [R]; ring
    have htot : pathLen xs ≤ (229 / 3) * B * h := by nlinarith
    have hnum : (229 / 3 : ℚ) ≤ 179 := by norm_num
    have hmul : (229 / 3) * B * h ≤ 179 * B * h := by
      simpa [mul_assoc] using
        mul_le_mul_of_nonneg_right hnum (mul_nonneg hB0 hh)
    linarith
  · intro q hq
    simp only [xs, List.mem_cons] at hq
    rcases hq with rfl | rfl | hq
    · exact hzlo
    · exact le_trans hrR (le_of_eq hPg.symm)
    · exact le_trans hrR (le_of_eq (cycTake_g R hRnn (i + 1) n q hq).symm)
  · simp only [xs, segLower]
    refine ⟨?_, ?_⟩
    · intro s hs0 hs1
      exact le_trans hzlo (radial_segment_lower z R s hRnn hpos hzhi hs0 hs1)
    · have htail := segLower_from_edge R (8 * B * h) i t n hRnn hrR ht0 ht1 hn0
      simpa [hpt] using htail

/- A point of a polyline: a vertex, or a point of one of its segments. -/
def OnPath (p : ℚ × ℚ) : List (ℚ × ℚ) → Prop
  | [] => False
  | [a] => p = a
  | a :: b :: rest =>
      (∃ t, 0 ≤ t ∧ t ≤ 1 ∧ p = vadd (scale (1 - t) a) (scale t b)) ∨
        OnPath p (b :: rest)

set_option maxHeartbeats 1000000 in
lemma OnPath_head : ∀ (a : ℚ × ℚ) (xs : List (ℚ × ℚ)), OnPath a (a :: xs)
  | _, [] => by simp [OnPath]
  | a, _ :: _ => by
      refine Or.inl ⟨0, by norm_num, by norm_num, ?_⟩
      simp [vadd, scale]

set_option maxHeartbeats 1000000 in
lemma OnPath_tail {p a : ℚ × ℚ} {xs : List (ℚ × ℚ)} (hp : OnPath p xs) :
    OnPath p (a :: xs) := by
  cases xs with
  | nil => simp [OnPath] at hp
  | cons _ _ => exact Or.inr hp

set_option maxHeartbeats 1000000 in
lemma onPath_radius (r : ℚ) :
    ∀ (xs : List (ℚ × ℚ)) (p : ℚ × ℚ),
      (∀ q ∈ xs, r ≤ gNorm q) → segLower r xs → OnPath p xs → r ≤ gNorm p
  | [], _, _, _, hp => by simp [OnPath] at hp
  | [a], p, hmem, _, hp => by
      simp [OnPath] at hp
      simpa [hp] using hmem a (List.mem_singleton_self a)
  | a :: b :: rest, p, hmem, hs, hp => by
      simp only [segLower] at hs
      rcases hp with ⟨t, ht0, ht1, rfl⟩ | hp
      · exact hs.1 t ht0 ht1
      · exact onPath_radius r (b :: rest) p
          (fun q hq => hmem q (List.mem_cons_of_mem a hq)) hs.2 hp

/- Advance arc length `β` along a polyline. The suffix starts at the point reached. -/
def cutAt (β : ℚ) : List (ℚ × ℚ) → (ℚ × ℚ) × List (ℚ × ℚ)
  | [] => ((0, 0), [])
  | [a] => (a, [a])
  | a :: b :: rest =>
      if gNorm (vsub b a) ≤ β then
        cutAt (β - gNorm (vsub b a)) (b :: rest)
      else
        (vadd a (scale (β / gNorm (vsub b a)) (vsub b a)),
          vadd a (scale (β / gNorm (vsub b a)) (vsub b a)) :: b :: rest)

set_option maxHeartbeats 1000000 in
lemma cutAt_spec :
    ∀ (β : ℚ) (xs : List (ℚ × ℚ)),
      0 ≤ β → (hne : xs ≠ []) →
        (cutAt β xs).2 ≠ [] ∧
        (cutAt β xs).2.head? = some (cutAt β xs).1 ∧
        listLast (cutAt β xs).2 = listLast xs ∧
        OnPath (cutAt β xs).1 xs ∧
        gNorm (vsub (cutAt β xs).1 (xs.head hne)) ≤ β ∧
        pathLen (cutAt β xs).2 ≤ max (pathLen xs - β) 0 ∧
        (∀ q, OnPath q (cutAt β xs).2 → OnPath q xs)
  | _, [], _, hne => absurd rfl hne
  | β, [a], hβ, hne => by
      refine ⟨by simp [cutAt], ?_, ?_, ?_, ?_, ?_, ?_⟩
      · simp [cutAt]
      · simp [cutAt, listLast]
      · simp [cutAt, OnPath]
      · simp [cutAt, List.head, vsub, gNorm]; exact hβ
      · simp [cutAt, pathLen]
      · intro q hq; simpa [cutAt] using hq
  | β, a :: b :: rest, hβ, hne => by
      by_cases hd : gNorm (vsub b a) ≤ β
      · have htail : b :: rest ≠ [] := by simp
        have hβ' : 0 ≤ β - gNorm (vsub b a) := sub_nonneg.mpr hd
        have ih := cutAt_spec (β - gNorm (vsub b a)) (b :: rest) hβ' htail
        simp only [cutAt, if_pos hd] at ih ⊢
        rcases ih with ⟨hsuf, hhead, hlast, hon, hg, hlen, hlift⟩
        refine ⟨hsuf, hhead, ?_, OnPath_tail hon, ?_, ?_, fun q hq => OnPath_tail (hlift q hq)⟩
        · rw [listLast_cons_ne a (b :: rest) htail]; exact hlast
        · calc
            gNorm (vsub (cutAt (β - gNorm (vsub b a)) (b :: rest)).1 a) ≤
                gNorm (vsub (cutAt (β - gNorm (vsub b a)) (b :: rest)).1 b) +
                  gNorm (vsub b a) := by
              rw [vsub_triangle a b (cutAt (β - gNorm (vsub b a)) (b :: rest)).1]
              exact gNorm_triangle _ _
          _ ≤ (β - gNorm (vsub b a)) + gNorm (vsub b a) := add_le_add hg le_rfl
          _ = β := by ring
        · have hsplit : pathLen (a :: b :: rest) =
              gNorm (vsub b a) + pathLen (b :: rest) := rfl
          have hdiff : pathLen (b :: rest) - (β - gNorm (vsub b a)) =
              pathLen (a :: b :: rest) - β := by linarith
          rw [hdiff] at hlen
          exact hlen
      · have hdlt : β < gNorm (vsub b a) := lt_of_not_ge hd
        have hdpos : 0 < gNorm (vsub b a) := lt_of_le_of_lt hβ hdlt
        simp only [cutAt, if_neg hd]
        set d : ℚ := gNorm (vsub b a)
        set t : ℚ := β / d
        set p : ℚ × ℚ := vadd a (scale t (vsub b a))
        have ht0 : 0 ≤ t := div_nonneg hβ (le_of_lt hdpos)
        have ht1 : t ≤ 1 := (div_le_one hdpos).mpr (le_of_lt hdlt)
        refine ⟨by simp, ?_, ?_, ?_, ?_, ?_, ?_⟩
        · simp [List.head?]
        · simp [listLast]
        · refine Or.inl ⟨t, ht0, ht1, ?_⟩
          simp only [p, t, vadd, scale, vsub]
          apply Prod.ext <;> ring
        · have hpa : vsub p a = scale t (vsub b a) := by
            simp only [p, vsub, vadd, scale]
            apply Prod.ext <;> ring
          simp only [List.head_cons]
          rw [hpa, gNorm_scale, abs_of_nonneg ht0]
          simp only [t, d]
          exact le_of_eq (div_mul_cancel₀ β (ne_of_gt hdpos))
        · have hsub : vsub b p = scale (1 - t) (vsub b a) := by
            simp only [p, vsub, vadd, scale]
            apply Prod.ext <;> ring
          have hbp : gNorm (vsub b p) = d - β := by
            rw [hsub, gNorm_scale, abs_of_nonneg (sub_nonneg.mpr ht1)]
            simp only [t, d]
            rw [sub_mul, div_mul_cancel₀ β (ne_of_gt hdpos), one_mul]
          have hlen : pathLen (p :: b :: rest) = pathLen (a :: b :: rest) - β := by
            rw [pathLen_cons2, pathLen_cons2, hbp]
            ring
          rw [hlen]
          exact le_max_left _ _
        · intro q hq
          rcases hq with ⟨s, hs0, hs1, hq⟩ | hq
          · refine Or.inl ⟨(1 - s) * t + s, ?_, ?_, ?_⟩
            · nlinarith
            · nlinarith
            · rw [hq]
              simp only [p, vadd, scale, vsub]
              apply Prod.ext <;> ring
          · exact Or.inr hq

/- `walkPoints β n xs` places `n` steps of arc length `β`, starting at the head. -/
def walkPoints (β : ℚ) : ℕ → List (ℚ × ℚ) → List (ℚ × ℚ)
  | _, [] => []
  | 0, a :: _ => [a]
  | n + 1, a :: xs => a :: walkPoints β n (cutAt β (a :: xs)).2

/- Successive points differ by at most `β` in `g`. -/
def consecBound (β : ℚ) : List (ℚ × ℚ) → Prop
  | [] => True
  | [_] => True
  | a :: b :: rest => gNorm (vsub b a) ≤ β ∧ consecBound β (b :: rest)

set_option maxHeartbeats 1000000 in
lemma consecBound_cons (β : ℚ) (a : ℚ × ℚ) (ws : List (ℚ × ℚ)) (hne : ws ≠ [])
    (hg : gNorm (vsub (ws.head hne) a) ≤ β) (hc : consecBound β ws) :
    consecBound β (a :: ws) := by
  cases ws with
  | nil => contradiction
  | cons _ _ =>
      simp [consecBound, List.head] at hg ⊢
      exact ⟨hg, hc⟩

set_option maxHeartbeats 1000000 in
lemma pathLen_zero_listLast :
    ∀ xs : List (ℚ × ℚ), (hne : xs ≠ []) → pathLen xs = 0 → listLast xs = xs.head hne
  | [], hne, _ => absurd rfl hne
  | [a], _, _ => by simp [listLast, List.head]
  | a :: b :: rest, hne, h0 => by
      have hsum : gNorm (vsub b a) + pathLen (b :: rest) = 0 := by simpa [pathLen] using h0
      have hg : gNorm (vsub b a) = 0 := by
        have := pathLen_nonneg (b :: rest)
        have := gNorm_nonneg (vsub b a)
        linarith
      have hb : b = a := by
        have hb0 := gNorm_eq_zero hg
        apply Prod.ext
        · have := congrArg Prod.fst hb0
          simp [vsub] at this
          linarith
        · have := congrArg Prod.snd hb0
          simp [vsub] at this
          linarith
      have hrest : pathLen (b :: rest) = 0 := by linarith
      have ih := pathLen_zero_listLast (b :: rest) (by simp) hrest
      simp [listLast, List.head] 
      rw [ih, List.head_cons, hb]

set_option maxHeartbeats 1000000 in
lemma walk_spec (β : ℚ) (hβ : 0 ≤ β) (n : ℕ) :
    ∀ (xs : List (ℚ × ℚ)) (hne : xs ≠ []),
      pathLen xs ≤ (n : ℚ) * β →
        walkPoints β n xs ≠ [] ∧
        (walkPoints β n xs).head? = xs.head? ∧
        listLast (walkPoints β n xs) = listLast xs ∧
        consecBound β (walkPoints β n xs) ∧
        ∀ q, q ∈ walkPoints β n xs → OnPath q xs := by
  induction n with
  | zero =>
      intro xs hne hcover
      have hcover0 : pathLen xs ≤ 0 := by simpa using hcover
      have h0 : pathLen xs = 0 := le_antisymm hcover0 (pathLen_nonneg xs)
      cases xs with
      | nil => contradiction
      | cons a xs =>
          refine ⟨by simp [walkPoints], ?_, ?_, ?_, ?_⟩
          · simp [walkPoints]
          · have hz := pathLen_zero_listLast (a :: xs) (by simp) h0
            simpa [walkPoints, listLast, List.head] using hz.symm
          · simp [walkPoints, consecBound]
          · intro q hq
            simp [walkPoints] at hq
            subst hq
            exact OnPath_head q xs
  | succ n ih =>
      intro xs hne hcover
      cases xs with
      | nil => contradiction
      | cons a xs =>
          have hxs : a :: xs ≠ [] := by simp
          rcases cutAt_spec β (a :: xs) hβ hxs with
            ⟨hsuf, hhead, hlast, _hon, hg, hlen, hlift⟩
          set suf := (cutAt β (a :: xs)).2
          set p := (cutAt β (a :: xs)).1
          have hcover2 : pathLen suf ≤ (n : ℚ) * β := by
            refine le_trans hlen ?_
            apply max_le
            · have hcast : ((n + 1 : ℕ) : ℚ) * β = (n : ℚ) * β + β := by
                simp [Nat.cast_add]
                ring
              have : pathLen (a :: xs) ≤ ((n + 1 : ℕ) : ℚ) * β := hcover
              linarith
            · exact mul_nonneg (Nat.cast_nonneg n) hβ
          rcases ih suf hsuf hcover2 with ⟨hwsne, hwshead, hwslast, hwscon, hwson⟩
          have hws : walkPoints β (n + 1) (a :: xs) = a :: walkPoints β n suf := by
            simp [walkPoints, suf]
          refine ⟨by simp [hws], ?_, ?_, ?_, ?_⟩
          · simp [hws]
          · rw [hws, listLast_cons_ne a _ hwsne, hwslast, hlast]
          · rw [hws]
            apply consecBound_cons β a _ hwsne
            · have hp : (walkPoints β n suf).head hwsne = p := by
                have hsome : (walkPoints β n suf).head? = some p := by rw [hwshead, hhead]
                exact List.head_of_head?_eq_some hsome
              simpa [hp] using hg
            · exact hwscon
          · intro q hq
            rw [hws] at hq
            rw [List.mem_cons] at hq
            rcases hq with hqa | hq
            · rw [hqa]
              exact OnPath_head a xs
            · exact hlift q (hwson q hq)

/- Waypoint bound for the detour in `main.tex` lines 592–604.
From `z` with `8 B h ≤ g(z) ≤ 11 B h`, the evader's reference path runs radially
out to the octagon of radius `11 B h` and then once around that octagon to
`11 B h · u`. Its `g`-length is at most `179 B h`, and every point of it stays
at radius at least `8 B h`. Cutting that path into `J = 720000` pieces of arc
length `(1/1000)/4 · B h` produces waypoints whose successive chords satisfy
`g(z_{a+1} - z_a) ≤ (δ/4) B h` for `δ = 1/1000`. Terminal repeats pad the list
after the target is reached, so there are exactly `J` gaps. -/
set_option maxHeartbeats 1000000 in
theorem waypoint_error_bound
    (B h : ℚ) (z : ℚ × ℚ) (u : Dir)
    (hB : (1 : ℚ) ≤ B) (hh : 0 ≤ h)
    (hzlo : 8 * B * h ≤ gNorm z) (hzhi : gNorm z ≤ 11 * B * h) :
    ∃ ws : List (ℚ × ℚ), ∃ hne : ws ≠ [],
      ws.head hne = z ∧
      ws.getLast hne = scale (11 * B * h) (dirVec u) ∧
      consecBound (((1 : ℚ) / 1000) / 4 * B * h) ws ∧
      ∀ q ∈ ws, 8 * B * h ≤ gNorm q := by
  by_cases hzero : gNorm z = 0
  · have hz0 := gNorm_eq_zero hzero
    have hBh : B * h = 0 := by
      have hnn : 0 ≤ B * h := mul_nonneg (le_trans (by norm_num) hB) hh
      have : 8 * B * h ≤ 0 := by simpa [hzero] using hzlo
      linarith
    have htarget : scale (11 * B * h) (dirVec u) = z := by
      have h0 : 11 * B * h = 0 := by rw [mul_assoc, hBh, mul_zero]
      simp [scale, hz0, h0]
    refine ⟨[z], by simp, by simp [List.head], ?_, by simp [consecBound], ?_⟩
    · simp [List.getLast_singleton, htarget]
    · intro q hq
      simp at hq
      simpa [hq] using hzlo
  · have hpos : 0 < gNorm z := lt_of_le_of_ne (gNorm_nonneg z) (Ne.symm hzero)
    obtain ⟨xs, hxs, hhead, hget, hlen, hmem, hseg⟩ :=
      detour_reference B h z u hB hh hzlo hzhi hpos
    set step : ℚ := ((1 : ℚ) / 1000) / 4 * B * h
    have hstep : 0 ≤ step := by positivity
    have hB0 : 0 ≤ B := le_trans (by norm_num) hB
    have hcover : pathLen xs ≤ (720000 : ℚ) * step := by
      have hnum : (179 : ℚ) ≤ 720000 * (((1 : ℚ) / 1000) / 4) := by norm_num
      have hmul := mul_le_mul_of_nonneg_right hnum (mul_nonneg hB0 hh)
      calc
        pathLen xs ≤ 179 * B * h := hlen
        _ = 179 * (B * h) := by ring
        _ ≤ (720000 * (((1 : ℚ) / 1000) / 4)) * (B * h) := hmul
        _ = (720000 : ℚ) * step := by simp [step]; ring
    rcases walk_spec step hstep 720000 xs hxs hcover with
      ⟨hwne, hwh, hwlast, hwcon, hwon⟩
    refine ⟨walkPoints step 720000 xs, hwne, ?_, ?_, hwcon, ?_⟩
    · rw [List.head_eq_iff_head?_eq_some hwne, hwh, ← List.head_eq_iff_head?_eq_some hxs]
      exact hhead
    · have hwalk := listLast_eq_getLast (walkPoints step 720000 xs) hwne
      have hxsLast := listLast_eq_getLast xs hxs
      rw [← hwalk, hwlast, hxsLast, hget]
    · intro q hq
      exact onPath_radius (8 * B * h) xs q hmem hseg (hwon q hq)

/-!
Level-j induction for Lemma evade (main.tex 516–680), specialised to
`m = 4`, `H = 10^9`, `B = 10^5`, `J = 720000`, `v = 999/1000`,
`ε₀ = 10^{-5}`. `L3 = h_4 = H q^4`.
-/

def L3 : ℕ := 450868486864896 * 10 ^ 57

abbrev Centres := Fin 4 → ℚ × ℚ

abbrev Reply := ℕ → (ℚ × ℚ) → Centres → Dir → (ℚ × ℚ) × Centres

abbrev Strategy := ℕ → (ℚ × ℚ) → Centres → Dir

def pursueRun (strat : Strategy) (reply : Reply) (C0 : Centres) : ℕ → (ℚ × ℚ) × Centres
  | 0 => ((0, 0), C0)
  | t + 1 =>
      let prev := pursueRun strat reply C0 t
      let u := strat t prev.1 prev.2
      reply t prev.1 prev.2 u

instance : Nonempty Dir := ⟨Dir.east⟩

def Hc : ℚ := 10 ^ 9
def Bc : ℚ := 10 ^ 5
def Bn : ℕ := 100000
def Jn : ℕ := 720000
def qc : ℕ := 4608000000000000
def Rc : ℚ := (10 ^ 5 : ℚ) * (10 ^ 9)
def vc : ℚ := 999 / 1000
def eps0 : ℚ := 1 / 100000

def hOf (j : ℕ) : ℚ := (qc : ℚ) ^ j * Hc

def epsOf (j : ℕ) : ℚ :=
  eps0 + (2 : ℚ) * (j : ℚ) * (Jn : ℚ) * Bc / (qc : ℚ)

def rOf (k : ℕ) : ℚ := 8 * Bc * hOf k

def eOf (j : ℕ) : ℚ := epsOf j + 8 / Bc

def StepHyp (reply : Reply) : Prop :=
  ∀ t x C u,
    gNorm (vsub (reply t x C u).1 (vadd x (scale (10 ^ 9) (dirVec u)))) ≤
        (1 / 100000) * (10 ^ 9) ∧
      ∀ i : Fin 4,
        gNorm (vsub ((reply t x C u).2 i) (C i)) ≤ (999 / 1000) * (10 ^ 9)

set_option maxHeartbeats 1000000 in
lemma Hc_pos : (0 : ℚ) < Hc := by norm_num [Hc]
set_option maxHeartbeats 1000000 in
lemma Bc_pos : (0 : ℚ) < Bc := by norm_num [Bc]
set_option maxHeartbeats 1000000 in
lemma qc_pos : 0 < qc := by norm_num [qc]
set_option maxHeartbeats 1000000 in
lemma Bn_cast : (Bn : ℚ) = Bc := by norm_num [Bn, Bc]
set_option maxHeartbeats 1000000 in
lemma Rc_eq : Rc = Bc * Hc := by norm_num [Rc, Bc, Hc]
set_option maxHeartbeats 1000000 in
lemma qc_expand : (qc : ℚ) = 16 * 4 * (720000 : ℚ) * (10 ^ 5) * 1000 := by
  norm_num [qc]

set_option maxHeartbeats 1000000 in
lemma hOf_zero : hOf 0 = Hc := by simp [hOf]
set_option maxHeartbeats 1000000 in
lemma hOf_succ (j : ℕ) : hOf (j + 1) = (qc : ℚ) * hOf j := by
  simp only [hOf, pow_succ]
  ring

set_option maxHeartbeats 1000000 in
lemma hOf_pos (j : ℕ) : 0 < hOf j := by
  have hq : (0 : ℚ) < qc := by exact_mod_cast qc_pos
  exact mul_pos (pow_pos hq j) Hc_pos

set_option maxHeartbeats 1000000 in
lemma hOf_ge (j : ℕ) : Hc ≤ hOf j := by
  induction j with
  | zero => simp [hOf_zero]
  | succ j ih =>
      rw [hOf_succ]
      have hq : (1 : ℚ) ≤ qc := by norm_num [qc]
      have hnn : 0 ≤ hOf j := le_of_lt (hOf_pos j)
      calc
        Hc ≤ hOf j := ih
        _ ≤ (qc : ℚ) * hOf j := by
          have := mul_le_mul_of_nonneg_right hq hnn
          simpa [one_mul] using this

set_option maxHeartbeats 1000000 in
lemma L3_hOf : (L3 : ℚ) = hOf 4 := by
  have hqc : (qc : ℚ) = 4608 * (10 : ℚ) ^ 12 := by norm_num [qc]
  have hpow : (4608 : ℚ) ^ 4 = 450868486864896 := by norm_num
  have hmul : (4608 * (10 : ℚ) ^ 12) ^ 4 = (4608 : ℚ) ^ 4 * ((10 : ℚ) ^ 12) ^ 4 := by ring
  have h12 : ((10 : ℚ) ^ 12) ^ 4 = (10 : ℚ) ^ 48 := by
    rw [← pow_mul]
  have hten : (450868486864896 : ℚ) * (10 : ℚ) ^ 48 * (10 : ℚ) ^ 9 =
      450868486864896 * (10 : ℚ) ^ 57 := by
    have hpow10 : (10 : ℚ) ^ 48 * (10 : ℚ) ^ 9 = (10 : ℚ) ^ 57 := by
      rw [← pow_add]
    calc
      (450868486864896 : ℚ) * (10 : ℚ) ^ 48 * (10 : ℚ) ^ 9
          = 450868486864896 * ((10 : ℚ) ^ 48 * (10 : ℚ) ^ 9) := by ring
      _ = 450868486864896 * (10 : ℚ) ^ 57 := by rw [hpow10]
  have hL : (L3 : ℚ) = 450868486864896 * (10 : ℚ) ^ 57 := by norm_num [L3]
  calc
    (L3 : ℚ) = 450868486864896 * (10 : ℚ) ^ 57 := hL
    _ = 450868486864896 * (10 : ℚ) ^ 48 * (10 : ℚ) ^ 9 := hten.symm
    _ = 450868486864896 * ((10 : ℚ) ^ 12) ^ 4 * (10 : ℚ) ^ 9 := by rw [← h12]
    _ = (4608 : ℚ) ^ 4 * ((10 : ℚ) ^ 12) ^ 4 * (10 : ℚ) ^ 9 := by rw [← hpow]
    _ = (4608 * (10 : ℚ) ^ 12) ^ 4 * (10 : ℚ) ^ 9 := by rw [← hmul]
    _ = (qc : ℚ) ^ 4 * (10 : ℚ) ^ 9 := by rw [← hqc]
    _ = hOf 4 := by simp [hOf, Hc]

set_option maxHeartbeats 1000000 in
lemma epsOf_le (j : ℕ) (hj : j ≤ 4) : epsOf j ≤ (1 : ℚ) / 1000 / 4 := by
  have hden : (0 : ℚ) < qc := by exact_mod_cast qc_pos
  have h4 : epsOf 4 ≤ (1 : ℚ) / 1000 / 4 := by
    have hfrac : (8 : ℚ) * (Jn : ℚ) * Bc / (qc : ℚ) =
        8 * (720000 : ℚ) * (10 ^ 5) / (16 * 4 * 720000 * (10 ^ 5) * 1000) := by
      simp only [Jn, Bc, qc_expand]
      ring
    have he : epsOf 4 = eps0 + (8 : ℚ) * (Jn : ℚ) * Bc / (qc : ℚ) := by
      simp only [epsOf]
      ring
    rw [he, hfrac, eps0]
    exact eps_room
  have hmono : epsOf j ≤ epsOf 4 := by
    have hj' : (j : ℚ) ≤ 4 := by exact_mod_cast hj
    have hnum : (2 : ℚ) * (j : ℚ) * (Jn : ℚ) * Bc ≤ (2 : ℚ) * 4 * (Jn : ℚ) * Bc := by
      have hnn : (0 : ℚ) ≤ (Jn : ℚ) * Bc :=
        mul_nonneg (Nat.cast_nonneg _) (le_of_lt Bc_pos)
      nlinarith
    have hdiv := div_le_div_of_nonneg_right hnum (le_of_lt hden)
    simp only [epsOf] at hdiv ⊢
    linarith
  exact le_trans hmono h4

set_option maxHeartbeats 1000000 in
lemma eOf_le (j : ℕ) (hj : j ≤ 4) : eOf j ≤ 3 * ((1 : ℚ) / 1000) / 8 := by
  have h4 : eOf 4 ≤ 3 * ((1 : ℚ) / 1000) / 8 := by
    have hfrac : (8 : ℚ) * (Jn : ℚ) * Bc / (qc : ℚ) =
        8 * (720000 : ℚ) * (10 ^ 5) / (16 * 4 * 720000 * (10 ^ 5) * 1000) := by
      simp only [Jn, Bc, qc_expand]
      ring
    have he : eOf 4 = eps0 + (8 : ℚ) * (Jn : ℚ) * Bc / (qc : ℚ) + 8 / Bc := by
      simp only [eOf, epsOf, Bc]
      ring
    rw [he, hfrac, eps0, Bc]
    exact slack_room
  have hmono : eOf j ≤ eOf 4 := by
    have hden : (0 : ℚ) < qc := by exact_mod_cast qc_pos
    have hj' : (j : ℚ) ≤ 4 := by exact_mod_cast hj
    have hnum : (2 : ℚ) * (j : ℚ) * (Jn : ℚ) * Bc ≤ (2 : ℚ) * 4 * (Jn : ℚ) * Bc := by
      have hnn : (0 : ℚ) ≤ (Jn : ℚ) * Bc :=
        mul_nonneg (Nat.cast_nonneg _) (le_of_lt Bc_pos)
      nlinarith
    have hdiv := div_le_div_of_nonneg_right hnum (le_of_lt hden)
    simp only [eOf, epsOf] at hdiv ⊢
    linarith
  exact le_trans hmono h4

set_option maxHeartbeats 1000000 in
lemma ve_lt (j : ℕ) (hj : j ≤ 4) : vc + eOf j + ((1 : ℚ) / 1000) / 4 < 1 := by
  have he := eOf_le j hj
  have hnum : vc + 3 * ((1 : ℚ) / 1000) / 8 + ((1 : ℚ) / 1000) / 4 < 1 := by
    norm_num [vc]
  linarith

set_option maxHeartbeats 1000000 in
lemma six_margin (j : ℕ) (hj : j ≤ 4) : (5 : ℚ) ≤ 6 - vc - eOf j := by
  have he := eOf_le j hj
  have hnum : (5 : ℚ) ≤ 6 - vc - 3 * ((1 : ℚ) / 1000) / 8 := by norm_num [vc]
  linarith

set_option maxHeartbeats 1000000 in
lemma eleven_margin (j : ℕ) (hj : j ≤ 4) : (10 : ℚ) < 11 - vc - eOf j := by
  have he := eOf_le j hj
  have hnum : (10 : ℚ) < 11 - vc - 3 * ((1 : ℚ) / 1000) / 8 := by norm_num [vc]
  linarith

set_option maxHeartbeats 1000000 in
lemma gain_pos (j : ℕ) (hj : j ≤ 4) : 0 < 1 - vc - epsOf j := by
  have he := epsOf_le j hj
  have hnum : (0 : ℚ) < 1 - vc - (1 : ℚ) / 1000 / 4 := by norm_num [vc]
  linarith

set_option maxHeartbeats 1000000 in
lemma eps_half (j : ℕ) (hj : j ≤ 4) : epsOf j ≤ (1 : ℚ) / 2 := by
  have he := epsOf_le j hj
  have : (1 : ℚ) / 1000 / 4 ≤ 1 / 2 := by norm_num
  linarith

set_option maxHeartbeats 1000000 in
lemma JB_le_q : Jn * Bn ≤ qc := by norm_num [Jn, Bn, qc]
set_option maxHeartbeats 1000000 in
lemma q_pos_pow (j : ℕ) : 0 < qc ^ j := Nat.pow_pos qc_pos

def sum8N (m : Fin 8 → ℕ) : ℕ :=
  m 0 + (m 1 + (m 2 + (m 3 + (m 4 + (m 5 + (m 6 + m 7))))))

set_option maxHeartbeats 1000000 in
lemma sum8N_add (m n : Fin 8 → ℕ) :
    sum8N (fun i => m i + n i) = sum8N m + sum8N n := by
  simp only [sum8N]
  omega

set_option maxHeartbeats 1000000 in
lemma indicator_sum (d : ℕ) (hd : d ≤ 8) :
    sum8N (fun i : Fin 8 => if i.val < d then 1 else 0) = d := by
  interval_cases d <;> simp [sum8N]

set_option maxHeartbeats 1000000 in
lemma vadd_assoc (a b c : ℚ × ℚ) : vadd (vadd a b) c = vadd a (vadd b c) := by
  simp [vadd]; constructor <;> ring

set_option maxHeartbeats 1000000 in
lemma vadd_comm (a b : ℚ × ℚ) : vadd a b = vadd b a := by
  simp [vadd]; constructor <;> ring

set_option maxHeartbeats 1000000 in
lemma vadd_zero (a : ℚ × ℚ) : vadd a (0, 0) = a := by simp [vadd]

set_option maxHeartbeats 1000000 in
lemma zero_vadd (a : ℚ × ℚ) : vadd (0, 0) a = a := by simp [vadd]

set_option maxHeartbeats 1000000 in
lemma scale_zero (p : ℚ × ℚ) : scale 0 p = (0, 0) := by simp [scale]
set_option maxHeartbeats 1000000 in
lemma scale_one (p : ℚ × ℚ) : scale 1 p = p := by simp [scale]
set_option maxHeartbeats 1000000 in
lemma scale_scale (s t : ℚ) (p : ℚ × ℚ) : scale s (scale t p) = scale (s * t) p := by
  simp [scale]; constructor <;> ring

set_option maxHeartbeats 1000000 in
lemma scale_vadd (t : ℚ) (a b : ℚ × ℚ) :
    scale t (vadd a b) = vadd (scale t a) (scale t b) := by
  simp [scale, vadd]; constructor <;> ring

set_option maxHeartbeats 1000000 in
lemma vadd_scale_scale (s t : ℚ) (p : ℚ × ℚ) :
    vadd (scale s p) (scale t p) = scale (s + t) p := by
  simp [vadd, scale]; constructor <;> ring

set_option maxHeartbeats 1000000 in
lemma vsub_self (p : ℚ × ℚ) : vsub p p = (0, 0) := by simp [vsub]
set_option maxHeartbeats 1000000 in
lemma gNorm_zero : gNorm (0, 0) = 0 := by simp [gNorm, abs_zero]

set_option maxHeartbeats 1000000 in
lemma vsub_vadd_eq (x' x s : ℚ × ℚ) :
    vsub x' (vadd x s) = vsub (vsub x' x) s := by
  simp [vsub, vadd]; constructor <;> ring

set_option maxHeartbeats 1000000 in
lemma rel_split (x' C' x C s : ℚ × ℚ) :
    vsub (vsub x' C') (vadd (vsub x C) s) =
      vsub (vsub x' (vadd x s)) (vsub C' C) := by
  simp [vsub, vadd]; constructor <;> ring

set_option maxHeartbeats 1000000 in
lemma disp_add (x0 x1 x2 s1 s2 : ℚ × ℚ) :
    vsub x2 (vadd x0 (vadd s1 s2)) =
      vadd (vsub x2 (vadd x1 s2)) (vsub x1 (vadd x0 s1)) := by
  simp [vsub, vadd]; constructor <;> ring

set_option maxHeartbeats 1000000 in
lemma g_lower (a b : ℚ × ℚ) : gNorm b ≤ gNorm a + gNorm (vsub b a) →
    gNorm a - gNorm (vsub b a) ≤ gNorm b := by
  intro _
  have h := gNorm_triangle b (vsub a b)
  have he : vadd b (vsub a b) = a := by simp [vadd, vsub]
  rw [he] at h
  have hc : gNorm (vsub b a) = gNorm (vsub a b) := gNorm_vsub_comm b a
  linarith

set_option maxHeartbeats 1000000 in
lemma g_ge_sub (a b : ℚ × ℚ) : gNorm a - gNorm (vsub a b) ≤ gNorm b := by
  have h := gNorm_triangle b (vsub a b)
  have he : vadd b (vsub a b) = a := by simp [vadd, vsub]
  rw [he] at h
  linarith

set_option maxHeartbeats 1000000 in
lemma combo8_add (c d : Fin 8 → ℚ) :
    combo8 (fun i => c i + d i) vertex = vadd (combo8 c vertex) (combo8 d vertex) := by
  apply Prod.ext
  · simp only [combo8, vertex, dirOf, dirVec, vadd, scale]; ring
  · simp only [combo8, vertex, dirOf, dirVec, vadd, scale]; ring

set_option maxHeartbeats 1000000 in
lemma combo8_smul (t : ℚ) (c : Fin 8 → ℚ) :
    combo8 (fun i => t * c i) vertex = scale t (combo8 c vertex) := by
  apply Prod.ext
  · simp only [combo8, vertex, dirOf, dirVec, vadd, scale]; ring
  · simp only [combo8, vertex, dirOf, dirVec, vadd, scale]; ring

def dirSum : List Dir → ℚ × ℚ
  | [] => (0, 0)
  | d :: ds => vadd (dirVec d) (dirSum ds)

set_option maxHeartbeats 1000000 in
lemma dirSum_append : ∀ a b : List Dir, dirSum (a ++ b) = vadd (dirSum a) (dirSum b)
  | [], b => by simp [dirSum, zero_vadd]
  | d :: ds, b => by
      simp only [List.cons_append, dirSum, dirSum_append ds]
      simp [vadd_assoc]

set_option maxHeartbeats 1000000 in
lemma dirSum_replicate (d : Dir) : ∀ n : ℕ,
    dirSum (List.replicate n d) = scale (n : ℚ) (dirVec d)
  | 0 => by simp [dirSum, scale]
  | n + 1 => by
      rw [List.replicate_succ, dirSum, dirSum_replicate d n]
      simp only [vadd, scale, Nat.cast_add, Nat.cast_one]
      apply Prod.ext <;> ring

def batchList (m : Fin 8 → ℕ) : List Dir :=
  List.replicate (m 0) (dirOf 0) ++
    (List.replicate (m 1) (dirOf 1) ++
      (List.replicate (m 2) (dirOf 2) ++
        (List.replicate (m 3) (dirOf 3) ++
          (List.replicate (m 4) (dirOf 4) ++
            (List.replicate (m 5) (dirOf 5) ++
              (List.replicate (m 6) (dirOf 6) ++
                List.replicate (m 7) (dirOf 7)))))))

set_option maxHeartbeats 1000000 in
lemma batchList_length (m : Fin 8 → ℕ) : (batchList m).length = sum8N m := by
  simp only [batchList, sum8N, List.length_append, List.length_replicate]

set_option maxHeartbeats 1000000 in
lemma batch_dirSum (m : Fin 8 → ℕ) :
    dirSum (batchList m) = combo8 (fun i => (m i : ℚ)) vertex := by
  apply Prod.ext <;>
    simp [batchList, dirSum_append, dirSum_replicate, combo8, vertex, vadd, scale]

/- Integer weights summing to `B`, each within `1` of `B cᵢ`. -/
set_option maxHeartbeats 1000000 in
lemma round_mass (c : Fin 8 → ℚ) (hnn : ∀ i, 0 ≤ c i) (hs : sum8 c = 1) :
    ∃ m : Fin 8 → ℕ, sum8N m = Bn ∧ ∀ i, |(m i : ℚ) - Bc * c i| ≤ 1 := by
  let f : Fin 8 → ℤ := fun i => ⌊Bc * c i⌋
  have hf0 : ∀ i, 0 ≤ f i := by
    intro i
    exact (Int.floor_nonneg).mpr (mul_nonneg (le_of_lt Bc_pos) (hnn i))
  let raw : Fin 8 → ℕ := fun i => (f i).toNat
  have hraw : ∀ i, (raw i : ℤ) = f i := fun i => Int.toNat_of_nonneg (hf0 i)
  have hrawQ : ∀ i, (raw i : ℚ) = (f i : ℚ) := by
    intro i
    exact_mod_cast hraw i
  have hfloor_le : ∀ i, (raw i : ℚ) ≤ Bc * c i := by
    intro i
    rw [hrawQ]
    exact Int.floor_le (Bc * c i)
  have hfloor_gt : ∀ i, Bc * c i - 1 < (raw i : ℚ) := by
    intro i
    rw [hrawQ]
    have := Int.lt_floor_add_one (Bc * c i)
    linarith
  have hcast_raw : (sum8N raw : ℚ) =
      (raw 0 : ℚ) + ((raw 1 : ℚ) + ((raw 2 : ℚ) + ((raw 3 : ℚ) +
        ((raw 4 : ℚ) + ((raw 5 : ℚ) + ((raw 6 : ℚ) + (raw 7 : ℚ))))))) := by
    simp only [sum8N, Nat.cast_add]
  have hsum_le : (sum8N raw : ℚ) ≤ Bc := by
    have hle := add_le_add (hfloor_le 0) (add_le_add (hfloor_le 1) (add_le_add (hfloor_le 2)
      (add_le_add (hfloor_le 3) (add_le_add (hfloor_le 4) (add_le_add (hfloor_le 5)
        (add_le_add (hfloor_le 6) (hfloor_le 7)))))))
    have hs' : c 0 + (c 1 + (c 2 + (c 3 + (c 4 + (c 5 + (c 6 + c 7)))))) = 1 := by
      simpa [sum8] using hs
    have hsumc :
        Bc * c 0 + (Bc * c 1 + (Bc * c 2 + (Bc * c 3 +
          (Bc * c 4 + (Bc * c 5 + (Bc * c 6 + Bc * c 7)))))) = Bc := by
      calc
        Bc * c 0 + (Bc * c 1 + (Bc * c 2 + (Bc * c 3 +
          (Bc * c 4 + (Bc * c 5 + (Bc * c 6 + Bc * c 7))))))
            = Bc * (c 0 + (c 1 + (c 2 + (c 3 + (c 4 + (c 5 + (c 6 + c 7))))))) := by ring
        _ = Bc * 1 := by rw [hs']
        _ = Bc := by ring
    linarith [hcast_raw, hle, hsumc]
  have hsum_gt : Bc - 8 < (sum8N raw : ℚ) := by
    have hlt := add_lt_add (hfloor_gt 0) (add_lt_add (hfloor_gt 1) (add_lt_add (hfloor_gt 2)
      (add_lt_add (hfloor_gt 3) (add_lt_add (hfloor_gt 4) (add_lt_add (hfloor_gt 5)
        (add_lt_add (hfloor_gt 6) (hfloor_gt 7)))))))
    have hs' : c 0 + (c 1 + (c 2 + (c 3 + (c 4 + (c 5 + (c 6 + c 7)))))) = 1 := by
      simpa [sum8] using hs
    have hsumc :
        (Bc * c 0 - 1) + ((Bc * c 1 - 1) + ((Bc * c 2 - 1) + ((Bc * c 3 - 1) +
          ((Bc * c 4 - 1) + ((Bc * c 5 - 1) + ((Bc * c 6 - 1) + (Bc * c 7 - 1))))))) =
        Bc - 8 := by
      calc
        (Bc * c 0 - 1) + ((Bc * c 1 - 1) + ((Bc * c 2 - 1) + ((Bc * c 3 - 1) +
          ((Bc * c 4 - 1) + ((Bc * c 5 - 1) + ((Bc * c 6 - 1) + (Bc * c 7 - 1)))))))
            = Bc * (c 0 + (c 1 + (c 2 + (c 3 + (c 4 + (c 5 + (c 6 + c 7))))))) - 8 := by ring
        _ = Bc * 1 - 8 := by rw [hs']
        _ = Bc - 8 := by ring
    linarith [hcast_raw, hlt, hsumc]
  have hnat_le : sum8N raw ≤ Bn := by
    have : (sum8N raw : ℚ) ≤ (Bn : ℚ) := by rw [Bn_cast]; exact hsum_le
    exact_mod_cast this
  have hnat_ge : Bn - 7 ≤ sum8N raw := by
    have hnot : ¬ sum8N raw + 8 ≤ Bn := by
      intro hle
      have hc : (sum8N raw : ℚ) + 8 ≤ (Bn : ℚ) := by exact_mod_cast hle
      rw [Bn_cast] at hc
      linarith
    have hlt : Bn < sum8N raw + 8 := (Nat.not_le).mp hnot
    have hsucc : sum8N raw + 8 = (sum8N raw + 7).succ := by
      simp [Nat.succ_eq_add_one, Nat.add_assoc]
    rw [hsucc] at hlt
    have hle : Bn ≤ sum8N raw + 7 := Nat.lt_succ_iff.mp hlt
    exact Nat.sub_le_iff_le_add.mpr hle
  let d : ℕ := Bn - sum8N raw
  have hd7 : d ≤ 7 := by
    have h7 : 7 ≤ Bn := by decide
    have hsub : Bn - sum8N raw ≤ Bn - (Bn - 7) := Nat.sub_le_sub_left hnat_ge Bn
    have hself : Bn - (Bn - 7) = 7 := Nat.sub_sub_self h7
    rw [hself] at hsub
    simpa [d] using hsub
  have hd8 : d ≤ 8 := le_trans hd7 (by norm_num)
  let extra : Fin 8 → ℕ := fun i => if i.val < d then 1 else 0
  have hextra : sum8N extra = d := indicator_sum d hd8
  let m : Fin 8 → ℕ := fun i => raw i + extra i
  have hsum : sum8N m = Bn := by
    rw [show m = fun i => raw i + extra i from rfl, sum8N_add, hextra]
    simp only [d]
    exact Nat.add_sub_of_le hnat_le
  refine ⟨m, hsum, ?_⟩
  intro i
  by_cases hi : i.val < d
  · have he : extra i = 1 := by simp only [extra, hi, if_true]
    have hm : (m i : ℚ) = ((⌊Bc * c i⌋ + 1 : ℤ) : ℚ) := by
      simp only [m, he]
      rw [Nat.cast_add, Nat.cast_one, hrawQ i]
      simp only [f]
      rw [Int.cast_add, Int.cast_one]
    rw [hm]
    exact round_unit (Bc * c i) (⌊Bc * c i⌋ + 1) (Or.inr rfl)
  · have he : extra i = 0 := by simp only [extra, hi, if_false]
    have hm : (m i : ℚ) = (⌊Bc * c i⌋ : ℚ) := by
      simp only [m, he]
      rw [Nat.cast_add, Nat.cast_zero, add_zero, hrawQ i]
    rw [hm]
    exact round_unit (Bc * c i) ⌊Bc * c i⌋ (Or.inl rfl)

def play (reply : Reply) : ℕ → ℚ × ℚ → Centres → List Dir → (ℚ × ℚ) × Centres
  | _, x, C, [] => (x, C)
  | t, x, C, u :: us =>
      let s := reply t x C u
      play reply (t + 1) s.1 s.2 us

set_option maxHeartbeats 1000000 in
lemma play_nil (reply : Reply) (t : ℕ) (x : ℚ × ℚ) (C : Centres) :
    play reply t x C [] = (x, C) := rfl

set_option maxHeartbeats 1000000 in
lemma play_cons (reply : Reply) (t : ℕ) (x : ℚ × ℚ) (C : Centres) (u : Dir) (us : List Dir) :
    play reply t x C (u :: us) = play reply (t + 1) (reply t x C u).1 (reply t x C u).2 us := rfl

set_option maxHeartbeats 1000000 in
lemma play_append (reply : Reply) (t : ℕ) (x : ℚ × ℚ) (C : Centres) :
    ∀ a b : List Dir,
      play reply t x C (a ++ b) =
        play reply (t + a.length) (play reply t x C a).1 (play reply t x C a).2 b := by
  intro a
  induction a generalizing t x C with
  | nil => intro b; simp [play]
  | cons u us ih =>
      intro b
      simp only [List.cons_append, play_cons, List.length_cons]
      rw [ih (t + 1) (reply t x C u).1 (reply t x C u).2]
      have htime : t + 1 + us.length = t + (us.length + 1) := by omega
      rw [htime]

def farEnds (reply : Reply) (t : ℕ) (x : ℚ × ℚ) (C : Centres) (dirs : List Dir)
    (P : ℚ × ℚ → Centres → Prop) : Prop :=
  match dirs with
  | [] => True
  | u :: us =>
      let s := reply t x C u
      P s.1 s.2 ∧ farEnds reply (t + 1) s.1 s.2 us P

set_option maxHeartbeats 1000000 in
lemma farEnds_nil (reply : Reply) (t : ℕ) (x : ℚ × ℚ) (C : Centres)
    (P : ℚ × ℚ → Centres → Prop) : farEnds reply t x C [] P := trivial

set_option maxHeartbeats 1000000 in
lemma farEnds_cons (reply : Reply) (t : ℕ) (x : ℚ × ℚ) (C : Centres) (u : Dir) (us : List Dir)
    (P : ℚ × ℚ → Centres → Prop) :
    farEnds reply t x C (u :: us) P =
      (P (reply t x C u).1 (reply t x C u).2 ∧
        farEnds reply (t + 1) (reply t x C u).1 (reply t x C u).2 us P) := rfl

set_option maxHeartbeats 1000000 in
lemma farEnds_append (reply : Reply) (t : ℕ) (x : ℚ × ℚ) (C : Centres)
    (a b : List Dir) (P : ℚ × ℚ → Centres → Prop) :
    farEnds reply t x C (a ++ b) P ↔
      farEnds reply t x C a P ∧
        farEnds reply (t + a.length) (play reply t x C a).1 (play reply t x C a).2 b P := by
  induction a generalizing t x C with
  | nil => simp [farEnds, play]
  | cons u us ih =>
      rw [List.cons_append, farEnds_cons, play_cons, List.length_cons]
      have ih' := ih (t + 1) (reply t x C u).1 (reply t x C u).2
      have htime : t + 1 + us.length = t + (us.length + 1) := by omega
      constructor
      · intro h
        refine ⟨⟨h.1, (ih'.mp h.2).1⟩, ?_⟩
        simpa [htime] using (ih'.mp h.2).2
      · intro h
        refine ⟨h.1.1, ih'.mpr ⟨h.1.2, ?_⟩⟩
        simpa [htime] using h.2

set_option maxHeartbeats 1000000 in
lemma farEnds_mono (reply : Reply) (t : ℕ) (x : ℚ × ℚ) (C : Centres) (dirs : List Dir)
    (P Q : ℚ × ℚ → Centres → Prop)
    (h : ∀ y D, P y D → Q y D) (hp : farEnds reply t x C dirs P) :
    farEnds reply t x C dirs Q := by
  induction dirs generalizing t x C with
  | nil => trivial
  | cons u us ih =>
      rw [farEnds_cons] at hp ⊢
      exact ⟨h _ _ hp.1, ih (t + 1) _ _ hp.2⟩

set_option maxHeartbeats 1000000 in
lemma farEnds_and (reply : Reply) (t : ℕ) (x : ℚ × ℚ) (C : Centres) (dirs : List Dir)
    (P Q : ℚ × ℚ → Centres → Prop) :
    farEnds reply t x C dirs P → farEnds reply t x C dirs Q →
      farEnds reply t x C dirs (fun y D => P y D ∧ Q y D) := by
  induction dirs generalizing t x C with
  | nil => intro _ _; trivial
  | cons u us ih =>
      simp only [farEnds_cons]
      intro hp hq
      exact ⟨⟨hp.1, hq.1⟩, ih _ _ _ hp.2 hq.2⟩

def playFun (reply : Reply) (t : ℕ) (x : ℚ × ℚ) (C : Centres) (dirs : ℕ → Dir) :
    ℕ → (ℚ × ℚ) × Centres
  | 0 => (x, C)
  | n + 1 =>
      let s := playFun reply t x C dirs n
      reply (t + n) s.1 s.2 (dirs n)

set_option maxHeartbeats 1000000 in
lemma playFun_zero (reply : Reply) (t : ℕ) (x : ℚ × ℚ) (C : Centres) (dirs : ℕ → Dir) :
    playFun reply t x C dirs 0 = (x, C) := rfl

set_option maxHeartbeats 1000000 in
lemma playFun_succ (reply : Reply) (t : ℕ) (x : ℚ × ℚ) (C : Centres) (dirs : ℕ → Dir) (n : ℕ) :
    playFun reply t x C dirs (n + 1) =
      reply (t + n) (playFun reply t x C dirs n).1 (playFun reply t x C dirs n).2 (dirs n) := rfl

set_option maxHeartbeats 1000000 in
lemma playFun_tail (reply : Reply) (t : ℕ) (x : ℚ × ℚ) (C : Centres) (dirs : ℕ → Dir) :
    ∀ n,
      playFun reply (t + 1) (reply t x C (dirs 0)).1 (reply t x C (dirs 0)).2
          (fun k => dirs (k + 1)) n =
        playFun reply t x C dirs (n + 1)
  | 0 => by simp [playFun]
  | n + 1 => by
      simp only [playFun_succ, playFun_tail reply t x C dirs n]
      rw [show t + 1 + n = t + (n + 1) from by omega]

set_option maxHeartbeats 1000000 in
lemma rel_total (reply : Reply) (hstep : StepHyp reply) :
    ∀ (dirs : List Dir) (t : ℕ) (x : ℚ × ℚ) (C : Centres) (i : Fin 4),
      gNorm (vsub (vsub (play reply t x C dirs).1 ((play reply t x C dirs).2 i))
        (vsub x (C i))) ≤ (dirs.length : ℚ) * 2 * (10 ^ 9) := by
  intro dirs
  induction dirs with
  | nil =>
      intro t x C i
      simp [play, vsub_self, gNorm_zero]
  | cons u us ih =>
      intro t x C i
      let s := reply t x C u
      have hs := hstep t x C u
      have hone := relative_drift x s.1 (C i) (s.2 i) u hs.1 (hs.2 i)
      have ih' := ih (t + 1) s.1 s.2 i
      have hsplit : vsub (vsub (play reply (t + 1) s.1 s.2 us).1
            ((play reply (t + 1) s.1 s.2 us).2 i)) (vsub x (C i)) =
          vadd (vsub (vsub (play reply (t + 1) s.1 s.2 us).1
            ((play reply (t + 1) s.1 s.2 us).2 i)) (vsub s.1 (s.2 i)))
            (vsub (vsub s.1 (s.2 i)) (vsub x (C i))) := by
        apply Prod.ext <;> simp only [vadd, vsub] <;> ring
      rw [play_cons, hsplit]
      refine le_trans (gNorm_triangle _ _) ?_
      have hlen : ((us.length + 1 : ℕ) : ℚ) * 2 * (10 ^ 9) =
          (us.length : ℚ) * 2 * (10 ^ 9) + 2 * (10 ^ 9) := by
        simp [Nat.cast_add]; ring
      rw [List.length_cons, hlen]
      linarith

set_option maxHeartbeats 1000000 in
lemma centre_total (reply : Reply) (hstep : StepHyp reply) :
    ∀ (dirs : List Dir) (t : ℕ) (x : ℚ × ℚ) (C : Centres) (i : Fin 4),
      gNorm (vsub ((play reply t x C dirs).2 i) (C i)) ≤
        (dirs.length : ℚ) * (999 / 1000) * (10 ^ 9) := by
  intro dirs
  induction dirs with
  | nil =>
      intro t x C i
      simp [play, vsub_self, gNorm_zero]
  | cons u us ih =>
      intro t x C i
      let s := reply t x C u
      have hs := (hstep t x C u).2 i
      have ih' := ih (t + 1) s.1 s.2 i
      have hsplit : vsub ((play reply (t + 1) s.1 s.2 us).2 i) (C i) =
          vadd (vsub ((play reply (t + 1) s.1 s.2 us).2 i) (s.2 i))
            (vsub (s.2 i) (C i)) := by
        apply Prod.ext <;> simp only [vadd, vsub] <;> ring
      rw [play_cons, hsplit]
      refine le_trans (gNorm_triangle _ _) ?_
      have hlen : ((us.length + 1 : ℕ) : ℚ) * (999 / 1000) * (10 ^ 9) =
          (us.length : ℚ) * (999 / 1000) * (10 ^ 9) + (999 / 1000) * (10 ^ 9) := by
        simp [Nat.cast_add]; ring
      rw [List.length_cons, hlen]
      linarith

set_option maxHeartbeats 1000000 in
lemma evader_total (reply : Reply) (hstep : StepHyp reply) :
    ∀ (dirs : List Dir) (t : ℕ) (x : ℚ × ℚ) (C : Centres),
      gNorm (vsub (play reply t x C dirs).1 x) ≤
        (dirs.length : ℚ) * (1 + 1 / 100000) * (10 ^ 9) := by
  intro dirs
  induction dirs with
  | nil =>
      intro t x C
      simp [play, vsub_self, gNorm_zero]
  | cons u us ih =>
      intro t x C
      let s := reply t x C u
      have hone := evader_step_bound x s.1 u (hstep t x C u).1
      have ih' := ih (t + 1) s.1 s.2
      have hsplit : vsub (play reply (t + 1) s.1 s.2 us).1 x =
          vadd (vsub (play reply (t + 1) s.1 s.2 us).1 s.1) (vsub s.1 x) := by
        apply Prod.ext <;> simp only [vadd, vsub] <;> ring
      rw [play_cons, hsplit]
      refine le_trans (gNorm_triangle _ _) ?_
      have hlen : ((us.length + 1 : ℕ) : ℚ) * (1 + 1 / 100000) * (10 ^ 9) =
          (us.length : ℚ) * (1 + 1 / 100000) * (10 ^ 9) +
            (1 + 1 / 100000) * (10 ^ 9) := by
        simp [Nat.cast_add]; ring
      rw [List.length_cons, hlen]
      linarith

set_option maxHeartbeats 1000000 in
lemma g_along (reply : Reply) (hstep : StepHyp reply) (bound : ℚ) :
    ∀ (dirs : List Dir) (t : ℕ) (x : ℚ × ℚ) (C : Centres),
      gNorm x + (dirs.length : ℚ) * (1 + 1 / 100000) * (10 ^ 9) ≤ bound →
        farEnds reply t x C dirs (fun y _ => gNorm y ≤ bound) := by
  intro dirs
  induction dirs with
  | nil =>
      intro t x C _
      trivial
  | cons u us ih =>
      intro t x C hb
      let s := reply t x C u
      have hone := evader_step_bound x s.1 u (hstep t x C u).1
      have hgx : gNorm s.1 ≤ gNorm x + (1 + 1 / 100000) * (10 ^ 9) := by
        have htri := gNorm_triangle (vsub s.1 x) x
        have he : vadd (vsub s.1 x) x = s.1 := by
          apply Prod.ext <;> simp only [vadd, vsub] <;> ring
        rw [he] at htri
        linarith
      have hlen : ((us.length + 1 : ℕ) : ℚ) * (1 + 1 / 100000) * (10 ^ 9) =
          (us.length : ℚ) * (1 + 1 / 100000) * (10 ^ 9) + (1 + 1 / 100000) * (10 ^ 9) := by
        simp [Nat.cast_add]; ring
      have htail : gNorm s.1 + (us.length : ℚ) * (1 + 1 / 100000) * (10 ^ 9) ≤ bound := by
        rw [List.length_cons, hlen] at hb
        linarith
      have ih' := ih (t + 1) s.1 s.2 htail
      have hs : gNorm s.1 ≤ bound := by
        have hnn : 0 ≤ (us.length : ℚ) * (1 + 1 / 100000) * (10 ^ 9) :=
          mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (by norm_num)) (by norm_num)
        linarith
      simpa [farEnds_cons] using ⟨hs, ih'⟩

set_option maxHeartbeats 1000000 in
lemma far_of_drift (reply : Reply) (hstep : StepHyp reply) (i : Fin 4) :
    ∀ (dirs : List Dir) (t : ℕ) (x : ℚ × ℚ) (C : Centres),
      (dirs.length : ℚ) * 2 * (10 ^ 9) ≤ gNorm (vsub x (C i)) - Rc →
        farEnds reply t x C dirs (fun y D => Rc ≤ gNorm (vsub y (D i))) := by
  intro dirs
  induction dirs with
  | nil =>
      intro t x C _
      trivial
  | cons u us ih =>
      intro t x C hb
      let s := reply t x C u
      have hs := hstep t x C u
      have hone := relative_drift x s.1 (C i) (s.2 i) u hs.1 (hs.2 i)
      have hge : gNorm (vsub x (C i)) - 2 * (10 ^ 9) ≤ gNorm (vsub s.1 (s.2 i)) := by
        have h := g_ge_sub (vsub x (C i)) (vsub s.1 (s.2 i))
        have hcomm : gNorm (vsub (vsub x (C i)) (vsub s.1 (s.2 i))) =
            gNorm (vsub (vsub s.1 (s.2 i)) (vsub x (C i))) := gNorm_vsub_comm _ _
        linarith
      have hlen : ((us.length + 1 : ℕ) : ℚ) * 2 * (10 ^ 9) =
          (us.length : ℚ) * 2 * (10 ^ 9) + 2 * (10 ^ 9) := by
        simp [Nat.cast_add]; ring
      have hnow : Rc ≤ gNorm (vsub s.1 (s.2 i)) := by
        rw [List.length_cons, hlen] at hb
        linarith
      have htail_hyp : (us.length : ℚ) * 2 * (10 ^ 9) ≤
          gNorm (vsub s.1 (s.2 i)) - Rc := by
        rw [List.length_cons, hlen] at hb
        linarith
      have ih' := ih (t + 1) s.1 s.2 htail_hyp
      simpa [farEnds_cons] using ⟨hnow, ih'⟩

set_option maxHeartbeats 1000000 in
lemma elem_h (j k : ℕ) :
    ((k * qc ^ j : ℕ) : ℚ) * (10 ^ 9) = (k : ℚ) * hOf j := by
  simp only [hOf, Hc, Nat.cast_mul, Nat.cast_pow]
  ring

set_option maxHeartbeats 1000000 in
lemma two_elem (j k : ℕ) :
    ((k * qc ^ j : ℕ) : ℚ) * 2 * (10 ^ 9) = (k : ℚ) * 2 * hOf j := by
  have h := elem_h j k
  calc
    ((k * qc ^ j : ℕ) : ℚ) * 2 * (10 ^ 9) = 2 * (((k * qc ^ j : ℕ) : ℚ) * (10 ^ 9)) := by ring
    _ = 2 * ((k : ℚ) * hOf j) := by rw [h]
    _ = (k : ℚ) * 2 * hOf j := by ring

set_option maxHeartbeats 1000000 in
lemma v_elem (j k : ℕ) :
    ((k * qc ^ j : ℕ) : ℚ) * (999 / 1000) * (10 ^ 9) = (k : ℚ) * vc * hOf j := by
  simp only [vc, hOf, Hc, Nat.cast_mul, Nat.cast_pow]
  ring

/- A level-`j` macro-step. Indices `i` with `i.val < j` stay outside radius `rOf`. -/
def Prot (j : ℕ) (x : ℚ × ℚ) (C : Centres) : Prop :=
  ∀ i : Fin 4, i.val < j → rOf i.val ≤ gNorm (vsub x (C i))

def Level (reply : Reply) (j : ℕ) : Prop :=
  ∀ (t : ℕ) (x : ℚ × ℚ) (C : Centres) (u : Dir),
    Prot j x C →
      ∃ dirs : List Dir,
        dirs.length = qc ^ j ∧
        gNorm (vsub (play reply t x C dirs).1
          (vadd x (scale (hOf j) (dirVec u)))) ≤ epsOf j * hOf j ∧
        Prot j (play reply t x C dirs).1 (play reply t x C dirs).2 ∧
        farEnds reply t x C dirs (fun y D =>
          ∀ i : Fin 4, i.val < j → Rc ≤ gNorm (vsub y (D i)))

set_option maxHeartbeats 1000000 in
lemma level_zero (reply : Reply) (hstep : StepHyp reply) : Level reply 0 := by
  intro t x C u _
  refine ⟨[u], ?_, ?_, ?_, ?_⟩
  · simp [pow_zero, List.length_cons, List.length_nil]
  · have hs := (hstep t x C u).1
    simpa [play, hOf, Hc, epsOf, eps0] using hs
  · intro i hi
    exact absurd hi (Nat.not_lt_zero _)
  · simpa [farEnds] using trivial

set_option maxHeartbeats 1000000 in
lemma octLin_step (i : Fin 8) (z z' : ℚ × ℚ) (d : Dir) (H eps : ℚ)
    (hatt : octLin i (dirVec d).1 (dirVec d).2 = 1)
    (herr : gNorm (vsub z' (vadd z (scale H (dirVec d)))) ≤ eps) :
    octLin i z.1 z.2 + H - eps ≤ octLin i z'.1 z'.2 := by
  set nom : ℚ × ℚ := vadd z (scale H (dirVec d))
  have hnom : octLin i nom.1 nom.2 = octLin i z.1 z.2 + H := by
    have h1 : nom.1 = z.1 + H * (dirVec d).1 := by simp [nom, vadd, scale]
    have h2 : nom.2 = z.2 + H * (dirVec d).2 := by simp [nom, vadd, scale]
    rw [h1, h2, octLin_add, octLin_smul, hatt, mul_one]
  have hlip : octLin i nom.1 nom.2 - octLin i z'.1 z'.2 ≤ gNorm (vsub nom z') :=
    octLin_lipschitz i nom.1 nom.2 z'.1 z'.2
  have h1 : octLin i nom.1 nom.2 - octLin i z'.1 z'.2 ≤ eps := by
    calc
      octLin i nom.1 nom.2 - octLin i z'.1 z'.2 ≤ gNorm (vsub nom z') := hlip
      _ = gNorm (vsub z' nom) := gNorm_vsub_comm nom z'
      _ ≤ eps := herr
  have hkey : octLin i nom.1 nom.2 - eps ≤ octLin i z'.1 z'.2 := by
    rw [sub_le_iff_le_add, add_comm]
    exact (sub_le_iff_le_add).mp h1
  rw [hnom] at hkey
  exact hkey

set_option maxHeartbeats 1000000 in
lemma walkPoints_length (β : ℚ) (hβ : 0 ≤ β) :
    ∀ n xs, xs ≠ [] → (walkPoints β n xs).length = n + 1 := by
  intro n
  induction n with
  | zero =>
      intro xs hne
      cases xs with
      | nil => exact absurd rfl hne
      | cons _ _ => simp [walkPoints]
  | succ n ih =>
      intro xs hne
      cases xs with
      | nil => exact absurd rfl hne
      | cons a xs =>
          have hspec := cutAt_spec β (a :: xs) hβ (by simp)
          simp only [walkPoints, List.length_cons]
          rw [ih (cutAt β (a :: xs)).2 hspec.1]

set_option maxHeartbeats 1000000 in
lemma take_succ_get (l : List Dir) (r : ℕ) (hr : r < l.length) :
    l.take (r + 1) = l.take r ++ [l.get ⟨r, hr⟩] := by
  induction l generalizing r with
  | nil => simp at hr
  | cons a as ih =>
      cases r with
      | zero => simp
      | succ r =>
          have hr' : r < as.length := by
            simp at hr
            omega
          rw [List.take_succ_cons, List.take_succ_cons, ih r hr', List.cons_append]
          simp [List.get_cons_succ]

set_option maxHeartbeats 1000000 in
lemma exec_targets (reply : Reply) (hstep : StepHyp reply) (j : ℕ)
    (ih : Level reply j) :
    ∀ (targets : List Dir) (t : ℕ) (x : ℚ × ℚ) (C : Centres),
      Prot j x C →
        ∃ dirs : List Dir,
          dirs.length = targets.length * qc ^ j ∧
          gNorm (vsub (play reply t x C dirs).1
            (vadd x (scale (hOf j) (dirSum targets)))) ≤
            (targets.length : ℚ) * epsOf j * hOf j ∧
          Prot j (play reply t x C dirs).1 (play reply t x C dirs).2 ∧
          farEnds reply t x C dirs (fun y D =>
            ∀ i : Fin 4, i.val < j → Rc ≤ gNorm (vsub y (D i)))
  | [], _, x, C, hprot => by
      refine ⟨[], ?_, ?_, ?_, trivial⟩
      · simp
      · have hz : scale (hOf j) (0, 0) = (0, 0) := by simp [scale]
        simp [play, dirSum, hz, vadd, vsub, gNorm, abs_zero, add_zero, sub_self]
      · simpa [play] using hprot
  | u :: ts, t, x, C, hprot => by
      obtain ⟨d1, hlen1, herr1, hprot1, hfar1⟩ := ih t x C u hprot
      obtain ⟨d2, hlen2, herr2, hprot2, hfar2⟩ :=
        exec_targets reply hstep j ih ts (t + d1.length) (play reply t x C d1).1
          (play reply t x C d1).2 hprot1
      refine ⟨d1 ++ d2, ?_, ?_, ?_, ?_⟩
      · rw [List.length_append, hlen1, hlen2, List.length_cons, Nat.succ_mul, Nat.add_comm]
      · set x1 := (play reply t x C d1).1
        set C1 := (play reply t x C d1).2
        set x2 := (play reply (t + d1.length) x1 C1 d2).1
        have hplay : play reply t x C (d1 ++ d2) =
            play reply (t + d1.length) x1 C1 d2 := by
          simpa [x1, C1] using play_append reply t x C d1 d2
        rw [hplay]
        have hsum : dirSum (u :: ts) = vadd (dirVec u) (dirSum ts) := rfl
        have hvec : vsub x2 (vadd x (scale (hOf j) (dirSum (u :: ts)))) =
            vadd (vsub x2 (vadd x1 (scale (hOf j) (dirSum ts))))
              (vsub x1 (vadd x (scale (hOf j) (dirVec u)))) := by
          simp only [hsum, scale_vadd]
          simpa using disp_add x x1 x2 (scale (hOf j) (dirVec u)) (scale (hOf j) (dirSum ts))
        rw [hvec]
        refine le_trans (gNorm_triangle _ _) ?_
        have hlenQ : ((ts.length + 1 : ℕ) : ℚ) * epsOf j * hOf j =
            (ts.length : ℚ) * epsOf j * hOf j + epsOf j * hOf j := by
          simp [Nat.cast_add]; ring
        rw [List.length_cons, hlenQ]
        linarith
      · simpa [play_append] using hprot2
      · exact (farEnds_append reply t x C d1 d2 _).2 ⟨hfar1, hfar2⟩



/-! Level-`j` induction, confinement, and the memoryless strategy. -/

def OldFar (j : ℕ) (y : ℚ × ℚ) (D : Centres) : Prop :=
  ∀ i : Fin 4, i.val < j → Rc ≤ gNorm (vsub y (D i))

def NewFar (idx : Fin 4) (y : ℚ × ℚ) (D : Centres) : Prop :=
  Rc ≤ gNorm (vsub y (D idx))

set_option maxHeartbeats 1000000 in
lemma approach_room (j : ℕ) : Rc + 2 * hOf j ≤ rOf j + 3 * hOf j := by
  rw [rOf, Rc_eq]
  have hh := hOf_ge j
  have hB := le_of_lt Bc_pos
  have hnn := le_of_lt (hOf_pos j)
  have h1 : Bc * Hc ≤ Bc * hOf j := mul_le_mul_of_nonneg_left hh hB
  have h8 : Bc * hOf j ≤ 8 * Bc * hOf j := by
    calc
      Bc * hOf j = 1 * (Bc * hOf j) := by ring
      _ ≤ 8 * (Bc * hOf j) :=
        mul_le_mul_of_nonneg_right (by norm_num : (1 : ℚ) ≤ 8) (mul_nonneg hB hnn)
      _ = 8 * Bc * hOf j := by ring
  linarith

set_option maxHeartbeats 1000000 in
lemma flee_room (j : ℕ) : Rc + 2 * hOf j ≤ rOf j := by
  rw [rOf, Rc_eq]
  have hh := hOf_ge j
  have hB := le_of_lt Bc_pos
  have hnn := le_of_lt (hOf_pos j)
  have h1 : Bc * Hc ≤ Bc * hOf j := mul_le_mul_of_nonneg_left hh hB
  have hc : (1 : ℚ) ≤ Bc := by norm_num [Bc]
  have h2 : hOf j ≤ Bc * hOf j := by
    have := mul_le_mul_of_nonneg_right hc hnn
    simpa [one_mul] using this
  have h8 : Bc * hOf j ≤ 6 * Bc * hOf j := by
    calc
      Bc * hOf j = 1 * (Bc * hOf j) := by ring
      _ ≤ 6 * (Bc * hOf j) :=
        mul_le_mul_of_nonneg_right (by norm_num : (1 : ℚ) ≤ 6) (mul_nonneg hB hnn)
      _ = 6 * Bc * hOf j := by ring
  linarith

set_option maxHeartbeats 1000000 in
lemma batch_room (j : ℕ) (hj : j ≤ 4) :
    Rc + 2 * Bc * hOf j ≤ Bc * hOf j * (8 - vc - eOf j) := by
  have h6 := six_margin j hj
  have hcoef : (3 : ℚ) ≤ 8 - vc - eOf j := by linarith
  have hh := hOf_ge j
  have hB := le_of_lt Bc_pos
  have hnn := le_of_lt (hOf_pos j)
  have h1 : Bc * Hc ≤ Bc * hOf j := mul_le_mul_of_nonneg_left hh hB
  have h3 : 3 * (Bc * hOf j) ≤ (8 - vc - eOf j) * (Bc * hOf j) :=
    mul_le_mul_of_nonneg_right hcoef (mul_nonneg hB hnn)
  rw [Rc_eq]
  calc
    Bc * Hc + 2 * Bc * hOf j ≤ Bc * hOf j + 2 * Bc * hOf j := by linarith
    _ = 3 * (Bc * hOf j) := by ring
    _ ≤ (8 - vc - eOf j) * (Bc * hOf j) := h3
    _ = Bc * hOf j * (8 - vc - eOf j) := by ring

set_option maxHeartbeats 1000000 in
lemma resume_low (j : ℕ) (hj : j ≤ 4) :
    Rc + 2 * hOf j ≤ (11 - vc - eOf j) * Bc * hOf j := by
  have h11 := eleven_margin j hj
  have hB := le_of_lt Bc_pos
  have hnn := le_of_lt (hOf_pos j)
  have h10 : (10 : ℚ) * (Bc * hOf j) ≤ (11 - vc - eOf j) * (Bc * hOf j) :=
    mul_le_mul_of_nonneg_right (le_of_lt h11) (mul_nonneg hB hnn)
  have hleft : Rc + 2 * hOf j ≤ 10 * (Bc * hOf j) := by
    rw [Rc_eq]
    have h1 : Bc * Hc ≤ Bc * hOf j := mul_le_mul_of_nonneg_left (hOf_ge j) hB
    have hc : (1 : ℚ) ≤ Bc := by norm_num [Bc]
    have h2 : hOf j ≤ Bc * hOf j := by
      have := mul_le_mul_of_nonneg_right hc hnn
      simpa [one_mul] using this
    linarith
  have hassoc : (11 - vc - eOf j) * Bc * hOf j = (11 - vc - eOf j) * (Bc * hOf j) := by ring
  have h10a : 10 * Bc * hOf j = 10 * (Bc * hOf j) := by ring
  linarith

set_option maxHeartbeats 1000000 in
lemma resume_r (j : ℕ) (hj : j ≤ 4) :
    rOf j ≤ (11 - vc - eOf j) * Bc * hOf j := by
  have h11 := eleven_margin j hj
  have h8 : (8 : ℚ) ≤ 11 - vc - eOf j := by linarith
  rw [rOf]
  have hnn := mul_nonneg (le_of_lt Bc_pos) (le_of_lt (hOf_pos j))
  calc
    8 * Bc * hOf j = 8 * (Bc * hOf j) := by ring
    _ ≤ (11 - vc - eOf j) * (Bc * hOf j) := mul_le_mul_of_nonneg_right h8 hnn
    _ = (11 - vc - eOf j) * Bc * hOf j := by ring

set_option maxHeartbeats 1000000 in
lemma eps_succ_mul (j : ℕ) :
    epsOf (j + 1) * hOf (j + 1) =
      (qc : ℚ) * epsOf j * hOf j + 2 * (Jn : ℚ) * Bc * hOf j := by
  have hden : (qc : ℚ) ≠ 0 := by exact_mod_cast qc_pos.ne'
  have hstep : epsOf (j + 1) = epsOf j + 2 * (Jn : ℚ) * Bc / (qc : ℚ) := by
    simp only [epsOf, Nat.cast_add, Nat.cast_one]
    field_simp [hden]
    ring
  rw [hOf_succ, hstep]
  field_simp [hden]

set_option maxHeartbeats 1000000 in
lemma err_budget (j rem : ℕ) (hrem : rem ≤ Jn * Bn) :
    (qc : ℚ) * epsOf j * hOf j + 2 * (rem : ℚ) * hOf j ≤
      epsOf (j + 1) * hOf (j + 1) := by
  rw [eps_succ_mul]
  have hle : (rem : ℚ) ≤ (Jn : ℚ) * Bc := by
    have h1 : (rem : ℚ) ≤ ((Jn * Bn : ℕ) : ℚ) := by exact_mod_cast hrem
    have h2 : ((Jn * Bn : ℕ) : ℚ) = (Jn : ℚ) * Bc := by simp [Nat.cast_mul, Bn_cast]
    linarith
  have hmul := mul_le_mul_of_nonneg_right hle
    (mul_nonneg (by norm_num : (0 : ℚ) ≤ 2) (le_of_lt (hOf_pos j)))
  have hdiff : 2 * (rem : ℚ) * hOf j ≤ 2 * (Jn : ℚ) * Bc * hOf j := by
    calc
      2 * (rem : ℚ) * hOf j = (rem : ℚ) * (2 * hOf j) := by ring
      _ ≤ ((Jn : ℚ) * Bc) * (2 * hOf j) := hmul
      _ = 2 * (Jn : ℚ) * Bc * hOf j := by ring
  linarith

set_option maxHeartbeats 1000000 in
lemma jb_cast : ((Jn * Bn : ℕ) : ℚ) = (Jn : ℚ) * Bc := by
  simp [Nat.cast_mul, Bn_cast]

set_option maxHeartbeats 1000000 in
lemma elem_two_pow (j : ℕ) :
    ((qc ^ j : ℕ) : ℚ) * 2 * (10 ^ 9) = 2 * hOf j := by
  have h := two_elem j 1
  have hcast : ((1 * qc ^ j : ℕ) : ℚ) = ((qc ^ j : ℕ) : ℚ) := by simp
  rw [hcast] at h
  have h1 : (1 : ℚ) * 2 * hOf j = 2 * hOf j := by ring
  calc
    ((qc ^ j : ℕ) : ℚ) * 2 * (10 ^ 9) = (1 : ℚ) * 2 * hOf j := h
    _ = 2 * hOf j := h1

set_option maxHeartbeats 1000000 in
lemma elem_v_pow (j : ℕ) :
    ((qc ^ j : ℕ) : ℚ) * (999 / 1000) * (10 ^ 9) = vc * hOf j := by
  have h := v_elem j 1
  have hcast : ((1 * qc ^ j : ℕ) : ℚ) = ((qc ^ j : ℕ) : ℚ) := by simp
  rw [hcast] at h
  have h1 : (1 : ℚ) * vc * hOf j = vc * hOf j := by ring
  calc
    ((qc ^ j : ℕ) : ℚ) * (999 / 1000) * (10 ^ 9) = (1 : ℚ) * vc * hOf j := h
    _ = vc * hOf j := h1

set_option maxHeartbeats 1000000 in
lemma elem_eps_pow (j : ℕ) :
    ((qc ^ j : ℕ) : ℚ) * (1 + 1 / 100000) * (10 ^ 9) = (1 + eps0) * hOf j := by
  simp only [eps0, hOf, Hc, Nat.cast_pow]
  ring

set_option maxHeartbeats 1000000 in
lemma gNorm_scale_dir (t : ℚ) (ht : 0 ≤ t) (d : Dir) :
    gNorm (scale t (dirVec d)) = t := by
  rw [gNorm_scale, gNorm_dir, abs_of_nonneg ht, mul_one]

set_option maxHeartbeats 1000000 in
lemma gNorm_dirSum_le : ∀ ds : List Dir, gNorm (dirSum ds) ≤ (ds.length : ℚ)
  | [] => by simp [dirSum, gNorm_zero]
  | d :: ds => by
      rw [dirSum, List.length_cons]
      refine le_trans (gNorm_triangle _ _) ?_
      have hlen : ((ds.length + 1 : ℕ) : ℚ) = (ds.length : ℚ) + 1 := by simp [Nat.cast_add]
      rw [hlen, gNorm_dir]
      linarith [gNorm_dirSum_le ds]

set_option maxHeartbeats 1000000 in
lemma dirSum_loose (ds : List Dir) (u : Dir) :
    gNorm (vsub (dirSum ds) (scale (ds.length : ℚ) (dirVec u))) ≤ 2 * (ds.length : ℚ) := by
  have htri := gNorm_vsub_le (dirSum ds) (scale (ds.length : ℚ) (dirVec u))
  have hsc : gNorm (scale (ds.length : ℚ) (dirVec u)) = (ds.length : ℚ) :=
    gNorm_scale_dir _ (Nat.cast_nonneg _) u
  linarith [gNorm_dirSum_le ds]

set_option maxHeartbeats 1000000 in
lemma vsub_scale_scale (h : ℚ) (a b : ℚ × ℚ) :
    vsub (scale h a) (scale h b) = scale h (vsub a b) := by
  simp [vsub, scale]; constructor <;> ring

set_option maxHeartbeats 1000000 in
lemma join_disp (x x1 x2 s1 s2 : ℚ × ℚ) {e1 e2 : ℚ}
    (herr1 : gNorm (vsub x1 (vadd x s1)) ≤ e1)
    (herr2 : gNorm (vsub x2 (vadd x1 s2)) ≤ e2) :
    gNorm (vsub x2 (vadd x (vadd s1 s2))) ≤ e1 + e2 := by
  rw [disp_add x x1 x2 s1 s2]
  exact le_trans (gNorm_triangle _ _) (by linarith)

set_option maxHeartbeats 1000000 in
lemma loose_from_tight (x x' : ℚ × ℚ) (h : ℚ) (hh : 0 ≤ h) (w u : Dir) (e : ℚ)
    (herr : gNorm (vsub x' (vadd x (scale h (dirVec w)))) ≤ e) :
    gNorm (vsub x' (vadd x (scale h (dirVec u)))) ≤ e + 2 * h := by
  have hsum : vsub x' (vadd x (scale h (dirVec u))) =
      vadd (vsub x' (vadd x (scale h (dirVec w))))
        (vsub (vadd x (scale h (dirVec w))) (vadd x (scale h (dirVec u)))) := by
    simp [vadd, vsub]; constructor <;> ring
  have hdiff : vsub (vadd x (scale h (dirVec w))) (vadd x (scale h (dirVec u))) =
      vsub (scale h (dirVec w)) (scale h (dirVec u)) := by
    simp [vadd, vsub, scale]
  rw [hsum, hdiff, vsub_scale_scale]
  refine le_trans (gNorm_triangle _ _) ?_
  rw [gNorm_scale, abs_of_nonneg hh]
  have hle : gNorm (vsub (dirVec w) (dirVec u)) ≤ 2 := by
    have h := gNorm_vsub_le (dirVec w) (dirVec u)
    simp [gNorm_dir] at h
    linarith
  have := mul_le_mul_of_nonneg_left hle hh
  linarith

set_option maxHeartbeats 1000000 in
lemma drift_level (reply : Reply) (hstep : StepHyp reply) (j : ℕ)
    (dirs : List Dir) (t : ℕ) (x : ℚ × ℚ) (C : Centres) (i : Fin 4)
    (hlen : dirs.length = qc ^ j) :
    gNorm (vsub (vsub (play reply t x C dirs).1 ((play reply t x C dirs).2 i))
      (vsub x (C i))) ≤ 2 * hOf j := by
  have hrel := rel_total reply hstep dirs t x C i
  rw [hlen] at hrel
  have h2 := elem_two_pow j
  linarith

set_option maxHeartbeats 1000000 in
lemma centre_level (reply : Reply) (hstep : StepHyp reply) (j : ℕ)
    (dirs : List Dir) (t : ℕ) (x : ℚ × ℚ) (C : Centres) (i : Fin 4)
    (hlen : dirs.length = qc ^ j) :
    gNorm (vsub ((play reply t x C dirs).2 i) (C i)) ≤ vc * hOf j := by
  have hc := centre_total reply hstep dirs t x C i
  rw [hlen] at hc
  have hv := elem_v_pow j
  linarith

set_option maxHeartbeats 1000000 in
lemma centre_batch (reply : Reply) (hstep : StepHyp reply) (j : ℕ)
    (dirs : List Dir) (t : ℕ) (x : ℚ × ℚ) (C : Centres) (i : Fin 4)
    (hlen : dirs.length = Bn * qc ^ j) :
    gNorm (vsub ((play reply t x C dirs).2 i) (C i)) ≤ vc * Bc * hOf j := by
  have hc := centre_total reply hstep dirs t x C i
  rw [hlen] at hc
  have hv := v_elem j Bn
  rw [Bn_cast] at hv
  linarith

set_option maxHeartbeats 1000000 in
lemma rel_level (reply : Reply) (hstep : StepHyp reply) (j : ℕ)
    (dirs : List Dir) (t : ℕ) (x : ℚ × ℚ) (C : Centres) (i : Fin 4) (d : Dir)
    (hlen : dirs.length = qc ^ j)
    (herr : gNorm (vsub (play reply t x C dirs).1
      (vadd x (scale (hOf j) (dirVec d)))) ≤ epsOf j * hOf j) :
    gNorm (vsub (vsub (play reply t x C dirs).1 ((play reply t x C dirs).2 i))
      (vadd (vsub x (C i)) (scale (hOf j) (dirVec d)))) ≤
      (epsOf j + vc) * hOf j := by
  have hc := centre_level reply hstep j dirs t x C i hlen
  rw [rel_split (play reply t x C dirs).1 ((play reply t x C dirs).2 i)
    x (C i) (scale (hOf j) (dirVec d))]
  exact le_trans (gNorm_vsub_le _ _) (by linarith)

set_option maxHeartbeats 1000000 in
lemma waypoint_with_length (B h : ℚ) (z : ℚ × ℚ) (u : Dir)
    (hB : (1 : ℚ) ≤ B) (hh : 0 ≤ h)
    (hzlo : 8 * B * h ≤ gNorm z) (hzhi : gNorm z ≤ 11 * B * h)
    (hpos : 0 < gNorm z) :
    ∃ ws : List (ℚ × ℚ), ∃ hne : ws ≠ [],
      ws.length = 720000 + 1 ∧
      ws.head hne = z ∧
      listLast ws = scale (11 * B * h) (dirVec u) ∧
      consecBound (((1 : ℚ) / 1000) / 4 * B * h) ws ∧
      ∀ q ∈ ws, 8 * B * h ≤ gNorm q := by
  obtain ⟨xs, hxs, hhead, hget, hlen, hmem, hseg⟩ :=
    detour_reference B h z u hB hh hzlo hzhi hpos
  set step : ℚ := ((1 : ℚ) / 1000) / 4 * B * h
  have hstep0 : 0 ≤ step := by positivity
  have hB0 : 0 ≤ B := le_trans (by norm_num) hB
  have hcover : pathLen xs ≤ (720000 : ℚ) * step := by
    have hnum : (179 : ℚ) ≤ 720000 * (((1 : ℚ) / 1000) / 4) := by norm_num
    have hmul := mul_le_mul_of_nonneg_right hnum (mul_nonneg hB0 hh)
    calc
      pathLen xs ≤ 179 * B * h := hlen
      _ = 179 * (B * h) := by ring
      _ ≤ (720000 * (((1 : ℚ) / 1000) / 4)) * (B * h) := hmul
      _ = (720000 : ℚ) * step := by simp [step]; ring
  rcases walk_spec step hstep0 720000 xs hxs hcover with
    ⟨hwne, hwh, hwlast, hwcon, hwon⟩
  refine ⟨walkPoints step 720000 xs, hwne, ?_, ?_, ?_, hwcon, ?_⟩
  · exact walkPoints_length step hstep0 720000 xs hxs
  · rw [List.head_eq_iff_head?_eq_some hwne, hwh, ← List.head_eq_iff_head?_eq_some hxs]
    exact hhead
  · rw [hwlast, listLast_eq_getLast xs hxs, hget]
  · intro q hq
    exact onPath_radius (8 * B * h) xs q hmem hseg (hwon q hq)

set_option maxHeartbeats 1000000 in
lemma r_le_top (k : ℕ) (hk : k < 4) : rOf k ≤ hOf 4 := by
  have hexp : (4 : ℕ) = (4 - k) + k := by omega
  have hpow : (qc : ℚ) ^ 4 = (qc : ℚ) ^ (4 - k) * (qc : ℚ) ^ k := by
    conv_lhs => rw [hexp]
    exact pow_add (qc : ℚ) (4 - k) k
  have hone : (1 : ℚ) ≤ (qc : ℚ) := by norm_num [qc]
  have hself : (qc : ℚ) ≤ (qc : ℚ) ^ (4 - k) :=
    le_self_pow₀ hone (by omega : 4 - k ≠ 0)
  have h8 : (8 : ℚ) * Bc ≤ (qc : ℚ) := by norm_num [Bc, qc]
  have hge : 8 * Bc ≤ (qc : ℚ) ^ (4 - k) := le_trans h8 hself
  have hnn : 0 ≤ (qc : ℚ) ^ k * Hc :=
    mul_nonneg (pow_nonneg (by norm_num : (0 : ℚ) ≤ (qc : ℚ)) k) (le_of_lt Hc_pos)
  have hmul := mul_le_mul_of_nonneg_right hge hnn
  rw [rOf, hOf, hOf]
  calc
    8 * Bc * ((qc : ℚ) ^ k * Hc) = (8 * Bc) * ((qc : ℚ) ^ k * Hc) := by ring
    _ ≤ (qc : ℚ) ^ (4 - k) * ((qc : ℚ) ^ k * Hc) := hmul
    _ = ((qc : ℚ) ^ (4 - k) * (qc : ℚ) ^ k) * Hc := by ring
    _ = (qc : ℚ) ^ 4 * Hc := by rw [← hpow]

set_option maxHeartbeats 1000000 in
lemma rOf_ge_Rc (k : ℕ) : Rc ≤ rOf k := by
  rw [rOf, Rc_eq]
  have hB := le_of_lt Bc_pos
  have hnn := le_of_lt (hOf_pos k)
  have h1 : Bc * Hc ≤ Bc * hOf k := mul_le_mul_of_nonneg_left (hOf_ge k) hB
  have h8 : Bc * hOf k ≤ 8 * Bc * hOf k := by
    calc
      Bc * hOf k = 1 * (Bc * hOf k) := by ring
      _ ≤ 8 * (Bc * hOf k) :=
        mul_le_mul_of_nonneg_right (by norm_num : (1 : ℚ) ≤ 8) (mul_nonneg hB hnn)
      _ = 8 * Bc * hOf k := by ring
  linarith

set_option maxHeartbeats 1000000 in
lemma prot_down {j : ℕ} {x : ℚ × ℚ} {C : Centres} (h : Prot (j + 1) x C) : Prot j x C := by
  intro i hi
  exact h i (Nat.lt_trans hi (Nat.lt_succ_self j))

set_option maxHeartbeats 1000000 in
lemma approach_one (reply : Reply) (hstep : StepHyp reply) (j : ℕ)
    (ih : Level reply j) (idx : Fin 4) (hidx : idx.val = j)
    (t : ℕ) (x : ℚ × ℚ) (C : Centres) (u : Dir)
    (hprot : Prot j x C)
    (hfar : rOf j + 3 * hOf j ≤ gNorm (vsub x (C idx))) :
    ∃ dirs : List Dir,
      dirs.length = qc ^ j ∧
      gNorm (vsub (play reply t x C dirs).1
        (vadd x (scale (hOf j) (dirVec u)))) ≤ epsOf j * hOf j ∧
      Prot j (play reply t x C dirs).1 (play reply t x C dirs).2 ∧
      farEnds reply t x C dirs (fun y D => OldFar j y D) ∧
      farEnds reply t x C dirs (fun y D => NewFar idx y D) ∧
      rOf j + hOf j ≤ gNorm (vsub (play reply t x C dirs).1
        ((play reply t x C dirs).2 idx)) := by
  obtain ⟨dirs, hlen, herr, hprot', hfar'⟩ := ih t x C u hprot
  refine ⟨dirs, hlen, herr, hprot', hfar', ?_, ?_⟩
  · have hroom := approach_room j
    have hdrift := drift_level reply hstep j dirs t x C idx hlen
    have hneed : (dirs.length : ℚ) * 2 * (10 ^ 9) ≤
        gNorm (vsub x (C idx)) - Rc := by
      rw [hlen, elem_two_pow]
      linarith
    exact far_of_drift reply hstep idx dirs t x C hneed
  · have hdrift := drift_level reply hstep j dirs t x C idx hlen
    have hge := g_ge_sub (vsub x (C idx))
        (vsub (play reply t x C dirs).1 ((play reply t x C dirs).2 idx))
    have hcomm := gNorm_vsub_comm (vsub x (C idx))
        (vsub (play reply t x C dirs).1 ((play reply t x C dirs).2 idx))
    linarith

set_option maxHeartbeats 1000000 in
lemma approach_fuel (reply : Reply) (hstep : StepHyp reply) (j : ℕ)
    (ih : Level reply j) (idx : Fin 4) (hidx : idx.val = j) (u : Dir) :
    ∀ (n t : ℕ) (x : ℚ × ℚ) (C : Centres),
      Prot j x C →
      rOf j ≤ gNorm (vsub x (C idx)) →
      ∃ (k : ℕ) (dirs : List Dir),
        k ≤ n ∧
        dirs.length = k * qc ^ j ∧
        gNorm (vsub (play reply t x C dirs).1
          (vadd x (scale ((k : ℚ) * hOf j) (dirVec u)))) ≤
          (k : ℚ) * epsOf j * hOf j ∧
        Prot j (play reply t x C dirs).1 (play reply t x C dirs).2 ∧
        farEnds reply t x C dirs (fun y D => OldFar j y D) ∧
        farEnds reply t x C dirs (fun y D => NewFar idx y D) ∧
        rOf j ≤ gNorm (vsub (play reply t x C dirs).1
          ((play reply t x C dirs).2 idx)) ∧
        (k < n → gNorm (vsub (play reply t x C dirs).1
          ((play reply t x C dirs).2 idx)) < rOf j + 3 * hOf j) := by
  intro n
  induction n with
  | zero =>
      intro t x C hprot hlo
      refine ⟨0, [], Nat.zero_le _, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · simp [Nat.zero_mul]
      · simp [play, scale_zero, vadd_zero, vsub_self, gNorm_zero, Nat.cast_zero, zero_mul, mul_zero]
      · simpa [play] using hprot
      · trivial
      · trivial
      · simpa [play] using hlo
      · intro hk
        exact absurd hk (Nat.not_lt_zero _)
  | succ n ihf =>
      intro t x C hprot hlo
      by_cases hlt : gNorm (vsub x (C idx)) < rOf j + 3 * hOf j
      · refine ⟨0, [], Nat.zero_le _, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
        · simp [Nat.zero_mul]
        · simp [play, scale_zero, vadd_zero, vsub_self, gNorm_zero, Nat.cast_zero, zero_mul, mul_zero]
        · simpa [play] using hprot
        · trivial
        · trivial
        · simpa [play] using hlo
        · intro _
          simpa [play] using hlt
      · have hgo : rOf j + 3 * hOf j ≤ gNorm (vsub x (C idx)) := not_lt.mp hlt
        obtain ⟨d1, hlen1, herr1, hprot1, hfar1, hfarN1, hge1⟩ :=
          approach_one reply hstep j ih idx hidx t x C u hprot hgo
        set x1 := (play reply t x C d1).1
        set C1 := (play reply t x C d1).2
        have hlo1 : rOf j ≤ gNorm (vsub x1 (C1 idx)) :=
          le_trans (le_add_of_nonneg_right (le_of_lt (hOf_pos j))) hge1
        obtain ⟨k2, d2, hk2, hlen2, herr2, hprot2, hfar2, hfarN2, hlo2, hhi2⟩ :=
          ihf (t + d1.length) x1 C1 hprot1 hlo1
        refine ⟨k2 + 1, d1 ++ d2, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
        · omega
        · rw [List.length_append, hlen1, hlen2, Nat.add_comm, ← Nat.succ_mul]
        · have hplay : play reply t x C (d1 ++ d2) =
              play reply (t + d1.length) x1 C1 d2 := by
            simpa [x1, C1] using play_append reply t x C d1 d2
          rw [hplay]
          have hscale : scale (((k2 + 1 : ℕ) : ℚ) * hOf j) (dirVec u) =
              vadd (scale (hOf j) (dirVec u)) (scale ((k2 : ℚ) * hOf j) (dirVec u)) := by
            have hcoef : ((k2 + 1 : ℕ) : ℚ) * hOf j = hOf j + (k2 : ℚ) * hOf j := by
              simp [Nat.cast_add]; ring
            rw [hcoef]
            simpa using (vadd_scale_scale (hOf j) ((k2 : ℚ) * hOf j) (dirVec u)).symm
          have herr2' : gNorm (vsub (play reply (t + d1.length) x1 C1 d2).1
              (vadd x1 (scale ((k2 : ℚ) * hOf j) (dirVec u)))) ≤
              (k2 : ℚ) * epsOf j * hOf j := by
            simpa [x1, C1] using herr2
          have herr1' : gNorm (vsub x1 (vadd x (scale (hOf j) (dirVec u)))) ≤
              epsOf j * hOf j := by
            simpa [x1] using herr1
          rw [hscale]
          have hjoin := join_disp x x1 (play reply (t + d1.length) x1 C1 d2).1
            (scale (hOf j) (dirVec u)) (scale ((k2 : ℚ) * hOf j) (dirVec u)) herr1' herr2'
          have hcoef : (epsOf j * hOf j) + (k2 : ℚ) * epsOf j * hOf j =
              ((k2 + 1 : ℕ) : ℚ) * epsOf j * hOf j := by
            simp [Nat.cast_add]; ring
          linarith
        · have hplay : play reply t x C (d1 ++ d2) =
              play reply (t + d1.length) x1 C1 d2 := by
            simpa [x1, C1] using play_append reply t x C d1 d2
          simpa [hplay] using hprot2
        · exact (farEnds_append reply t x C d1 d2 (fun y D => OldFar j y D)).2 ⟨hfar1, hfar2⟩
        · exact (farEnds_append reply t x C d1 d2 (fun y D => NewFar idx y D)).2
            ⟨hfarN1, hfarN2⟩
        · have hplay : play reply t x C (d1 ++ d2) =
              play reply (t + d1.length) x1 C1 d2 := by
            simpa [x1, C1] using play_append reply t x C d1 d2
          simpa [hplay] using hlo2
        · intro hk
          have hk2' : k2 < n := by omega
          have hplay : play reply t x C (d1 ++ d2) =
              play reply (t + d1.length) x1 C1 d2 := by
            simpa [x1, C1] using play_append reply t x C d1 d2
          simpa [hplay] using hhi2 hk2'

set_option maxHeartbeats 1000000 in
lemma flee_one (reply : Reply) (hstep : StepHyp reply) (j : ℕ) (hj : j ≤ 4)
    (ih : Level reply j) (idx : Fin 4) (hidx : idx.val = j)
    (t : ℕ) (x : ℚ × ℚ) (C : Centres) (u : Dir)
    (hprot : Prot j x C)
    (hlo : rOf j ≤ gNorm (vsub x (C idx))) :
    ∃ dirs : List Dir,
      dirs.length = qc ^ j ∧
      gNorm (vsub (play reply t x C dirs).1
        (vadd x (scale (hOf j) (dirVec u)))) ≤
        epsOf j * hOf j + 2 * hOf j ∧
      Prot j (play reply t x C dirs).1 (play reply t x C dirs).2 ∧
      farEnds reply t x C dirs (fun y D => OldFar j y D) ∧
      farEnds reply t x C dirs (fun y D => NewFar idx y D) ∧
      rOf j ≤ gNorm (vsub (play reply t x C dirs).1
        ((play reply t x C dirs).2 idx)) := by
  let z : ℚ × ℚ := vsub x (C idx)
  obtain ⟨i, hsup⟩ := exists_octLin z.1 z.2
  obtain ⟨w, hatt⟩ := octLin_axial i
  have hsup' : octLin i z.1 z.2 = gNorm z := by
    rw [hsup, ← Prod.eta z]
  obtain ⟨dirs, hlen, herr, hprot', hfar'⟩ := ih t x C w hprot
  set x' := (play reply t x C dirs).1
  set C' := (play reply t x C dirs).2
  have hrel := rel_level reply hstep j dirs t x C idx w hlen (by simpa [x'] using herr)
  have hinc := support_increase i z (vsub x' (C' idx)) w (hOf j)
    ((epsOf j + vc) * hOf j) hsup' hatt (by simpa [z, x', C'] using hrel)
  have hgain := gain_pos j hj
  refine ⟨dirs, hlen, ?_, hprot', hfar', ?_, ?_⟩
  · have herrw : gNorm (vsub x' (vadd x (scale (hOf j) (dirVec w)))) ≤ epsOf j * hOf j := by
      simpa [x'] using herr
    exact loose_from_tight x x' (hOf j) (le_of_lt (hOf_pos j)) w u _ herrw
  · have hroom := flee_room j
    have hneed : (dirs.length : ℚ) * 2 * (10 ^ 9) ≤ gNorm (vsub x (C idx)) - Rc := by
      rw [hlen, elem_two_pow]
      linarith
    exact far_of_drift reply hstep idx dirs t x C hneed
  · have hge : gNorm z ≤ gNorm (vsub x' (C' idx)) := by
      have hnn : 0 ≤ (1 - vc - epsOf j) * hOf j := by
        exact mul_nonneg (le_of_lt hgain) (le_of_lt (hOf_pos j))
      linarith
    exact le_trans (by simpa [z] using hlo) (by simpa [z, x', C'] using hge)

set_option maxHeartbeats 1000000 in
lemma flee_fuel (reply : Reply) (hstep : StepHyp reply) (j : ℕ) (hj : j ≤ 4)
    (ih : Level reply j) (idx : Fin 4) (hidx : idx.val = j) (u : Dir) :
    ∀ (n t : ℕ) (x : ℚ × ℚ) (C : Centres),
      Prot j x C →
      rOf j ≤ gNorm (vsub x (C idx)) →
      ∃ dirs : List Dir,
        dirs.length = n * qc ^ j ∧
        gNorm (vsub (play reply t x C dirs).1
          (vadd x (scale ((n : ℚ) * hOf j) (dirVec u)))) ≤
          (n : ℚ) * epsOf j * hOf j + 2 * (n : ℚ) * hOf j ∧
        Prot j (play reply t x C dirs).1 (play reply t x C dirs).2 ∧
        farEnds reply t x C dirs (fun y D => OldFar j y D) ∧
        farEnds reply t x C dirs (fun y D => NewFar idx y D) ∧
        rOf j ≤ gNorm (vsub (play reply t x C dirs).1
          ((play reply t x C dirs).2 idx)) := by
  intro n
  induction n with
  | zero =>
      intro t x C hprot hlo
      refine ⟨[], ?_, ?_, ?_, ?_, ?_, ?_⟩
      · simp [Nat.zero_mul]
      · simp [play, scale_zero, vadd_zero, vsub_self, gNorm_zero, Nat.cast_zero, zero_mul, mul_zero]
      · simpa [play] using hprot
      · trivial
      · trivial
      · simpa [play] using hlo
  | succ n ihf =>
      intro t x C hprot hlo
      obtain ⟨d1, hlen1, herr1, hprot1, hfar1, hfarN1, hlo1⟩ :=
        flee_one reply hstep j hj ih idx hidx t x C u hprot hlo
      set x1 := (play reply t x C d1).1
      set C1 := (play reply t x C d1).2
      obtain ⟨d2, hlen2, herr2, hprot2, hfar2, hfarN2, hlo2⟩ :=
        ihf (t + d1.length) x1 C1 hprot1 (by simpa [x1, C1] using hlo1)
      refine ⟨d1 ++ d2, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · rw [List.length_append, hlen1, hlen2, Nat.add_comm, ← Nat.succ_mul]
      · have hplay : play reply t x C (d1 ++ d2) =
            play reply (t + d1.length) x1 C1 d2 := by
          simpa [x1, C1] using play_append reply t x C d1 d2
        rw [hplay]
        have hscale : scale (((n + 1 : ℕ) : ℚ) * hOf j) (dirVec u) =
            vadd (scale (hOf j) (dirVec u)) (scale ((n : ℚ) * hOf j) (dirVec u)) := by
          have hcoef : ((n + 1 : ℕ) : ℚ) * hOf j = hOf j + (n : ℚ) * hOf j := by
            simp [Nat.cast_add]; ring
          rw [hcoef]
          simpa using (vadd_scale_scale (hOf j) ((n : ℚ) * hOf j) (dirVec u)).symm
        rw [hscale]
        have herr1' := by simpa [x1] using herr1
        have herr2' := by simpa [x1, C1] using herr2
        have hjoin := join_disp x x1 (play reply (t + d1.length) x1 C1 d2).1
          (scale (hOf j) (dirVec u)) (scale ((n : ℚ) * hOf j) (dirVec u)) herr1' herr2'
        have hcoef : epsOf j * hOf j + 2 * hOf j +
            ((n : ℚ) * epsOf j * hOf j + 2 * (n : ℚ) * hOf j) =
            ((n + 1 : ℕ) : ℚ) * epsOf j * hOf j + 2 * ((n + 1 : ℕ) : ℚ) * hOf j := by
          simp [Nat.cast_add]; ring
        linarith
      · simpa [play_append, x1, C1] using hprot2
      · exact (farEnds_append reply t x C d1 d2 _).2 ⟨hfar1, hfar2⟩
      · exact (farEnds_append reply t x C d1 d2 _).2 ⟨hfarN1, hfarN2⟩
      · simpa [play_append, x1, C1] using hlo2

/- One batch of `B` level-`j` steps tracking the chord from `a` to `b`. -/
set_option maxHeartbeats 1000000 in
lemma one_batch (reply : Reply) (hstep : StepHyp reply) (j : ℕ) (hj : j ≤ 4)
    (ih : Level reply j) (idx : Fin 4) (hidx : idx.val = j)
    (t : ℕ) (x : ℚ × ℚ) (C : Centres) (u : Dir) (a b : ℚ × ℚ)
    (hprot : Prot j x C)
    (hchord : gNorm (vsub b a) ≤ ((1 : ℚ) / 1000) / 4 * Bc * hOf j)
    (hrad : 8 * Bc * hOf j ≤ gNorm a)
    (htrack : gNorm (vsub (vsub x (C idx)) a) ≤ (vc + eOf j) * Bc * hOf j) :
    ∃ dirs : List Dir,
      dirs.length = Bn * qc ^ j ∧
      gNorm (vsub (play reply t x C dirs).1
        (vadd x (scale ((Bn : ℚ) * hOf j) (dirVec u)))) ≤
        (Bn : ℚ) * epsOf j * hOf j + 2 * (Bn : ℚ) * hOf j ∧
      Prot j (play reply t x C dirs).1 (play reply t x C dirs).2 ∧
      farEnds reply t x C dirs (fun y D => OldFar j y D) ∧
      farEnds reply t x C dirs (fun y D => NewFar idx y D) ∧
      gNorm (vsub (vsub (play reply t x C dirs).1 ((play reply t x C dirs).2 idx)) b) ≤
        (vc + eOf j) * Bc * hOf j := by
  let z : ℚ × ℚ := vsub x (C idx)
  let D : ℚ × ℚ := vsub (vadd (C idx) b) x
  have hD_id : D = vsub (vsub b a) (vsub z a) := by
    simp [D, z, vsub, vadd]; constructor <;> ring
  have hgD : gNorm D ≤ ((1 : ℚ) / 1000) / 4 * Bc * hOf j + (vc + eOf j) * Bc * hOf j := by
    rw [hD_id]
    exact le_trans (gNorm_vsub_le _ _) (by linarith [hchord, htrack])
  have hBh : 0 < Bc * hOf j := mul_pos Bc_pos (hOf_pos j)
  have hlt1 := ve_lt j hj
  have hgDlt : gNorm D < Bc * hOf j := by
    have hsum : ((1 : ℚ) / 1000) / 4 * Bc * hOf j + (vc + eOf j) * Bc * hOf j =
        (vc + eOf j + ((1 : ℚ) / 1000) / 4) * (Bc * hOf j) := by ring
    have hmul := mul_lt_mul_of_pos_right hlt1 hBh
    linarith
  let p : ℚ × ℚ := scale (1 / (Bc * hOf j)) D
  have hgp : gNorm p ≤ 1 := by
    have ht : 0 < 1 / (Bc * hOf j) := one_div_pos.mpr hBh
    rw [show p = scale (1 / (Bc * hOf j)) D from rfl, gNorm_scale, abs_of_pos ht]
    have hdiv : gNorm D / (Bc * hOf j) < 1 := (div_lt_one hBh).mpr hgDlt
    have hmul : (1 / (Bc * hOf j)) * gNorm D = gNorm D / (Bc * hOf j) := by ring
    linarith
  obtain ⟨c, hcnn, hcsum, hcombo⟩ := exists_convex p.1 p.2 (by simpa [p, Prod.eta] using hgp)
  have hcombo' : combo8 c vertex = p := by simpa [Prod.eta p] using hcombo
  obtain ⟨m, hmSum, hmErr⟩ := round_mass c hcnn hcsum
  let targets : List Dir := batchList m
  have htar : targets.length = Bn := by
    simpa [targets, batchList_length] using hmSum
  have hdir : dirSum targets = combo8 (fun i => (m i : ℚ)) vertex := batch_dirSum m
  let e : Fin 8 → ℚ := fun i => (m i : ℚ) - Bc * c i
  have he_abs : ∀ i, |e i| ≤ 1 := hmErr
  have hm_split : ∀ i, (m i : ℚ) = e i + Bc * c i := by
    intro i
    simp [e]
  have hcombo_m : combo8 (fun i => (m i : ℚ)) vertex =
      vadd (combo8 e vertex) (scale Bc p) := by
    have h1 : combo8 (fun i => (m i : ℚ)) vertex =
        combo8 (fun i => e i + Bc * c i) vertex := by
      congr
      ext i
      exact hm_split i
    rw [h1, combo8_add, combo8_smul, hcombo']
  have herr8 : gNorm (combo8 e vertex) ≤ 8 :=
    combo8_err e vertex he_abs vertex_norm
  have hnom : scale (hOf j) (dirSum targets) =
      vadd (scale (hOf j) (combo8 e vertex)) (scale (Bc * hOf j) p) := by
    rw [hdir, hcombo_m, scale_vadd, scale_scale]
    have hcomm : hOf j * Bc = Bc * hOf j := by ring
    rw [hcomm]
  have hscale_p : scale (Bc * hOf j) p = D := by
    simp only [p, scale_scale]
    have hne : Bc * hOf j ≠ 0 := ne_of_gt hBh
    have hmul : (Bc * hOf j) * (1 / (Bc * hOf j)) = 1 := by
      calc
        (Bc * hOf j) * (1 / (Bc * hOf j)) = (Bc * hOf j) / (Bc * hOf j) := by ring
        _ = 1 := div_self hne
    rw [hmul, scale_one]
  have hnomD : scale (hOf j) (dirSum targets) =
      vadd (scale (hOf j) (combo8 e vertex)) D := by
    rw [hnom, hscale_p]
  have herrVec : gNorm (scale (hOf j) (combo8 e vertex)) ≤ 8 * hOf j := by
    rw [gNorm_scale, abs_of_nonneg (le_of_lt (hOf_pos j))]
    calc
      hOf j * gNorm (combo8 e vertex) ≤ hOf j * 8 :=
        mul_le_mul_of_nonneg_left herr8 (le_of_lt (hOf_pos j))
      _ = 8 * hOf j := by ring
  obtain ⟨dirs, hlen, herr, hprot', hfar'⟩ :=
    exec_targets reply hstep j ih targets t x C hprot
  have hlen' : dirs.length = Bn * qc ^ j := by
    rw [hlen, htar]
  refine ⟨dirs, hlen', ?_, hprot', hfar', ?_, ?_⟩
  · set x' := (play reply t x C dirs).1
    have herr0 : gNorm (vsub x' (vadd x (scale (hOf j) (dirSum targets)))) ≤
        (Bn : ℚ) * epsOf j * hOf j := by
      have herr' := herr
      rw [htar] at herr'
      simpa [x'] using herr'
    have hclose : gNorm (vsub (scale (hOf j) (dirSum targets))
        (scale ((Bn : ℚ) * hOf j) (dirVec u))) ≤ 2 * (Bn : ℚ) * hOf j := by
      have hrew : scale ((Bn : ℚ) * hOf j) (dirVec u) =
          scale (hOf j) (scale (Bn : ℚ) (dirVec u)) := by
        rw [scale_scale]
        congr 1
        ring
      rw [hrew, vsub_scale_scale, gNorm_scale, abs_of_nonneg (le_of_lt (hOf_pos j))]
      have hloose := dirSum_loose targets u
      rw [htar] at hloose
      calc
        hOf j * gNorm (vsub (dirSum targets) (scale (Bn : ℚ) (dirVec u)))
            ≤ hOf j * (2 * (Bn : ℚ)) :=
          mul_le_mul_of_nonneg_left hloose (le_of_lt (hOf_pos j))
        _ = 2 * (Bn : ℚ) * hOf j := by ring
    have hsum : vsub x' (vadd x (scale ((Bn : ℚ) * hOf j) (dirVec u))) =
        vadd (vsub x' (vadd x (scale (hOf j) (dirSum targets))))
          (vsub (vadd x (scale (hOf j) (dirSum targets)))
            (vadd x (scale ((Bn : ℚ) * hOf j) (dirVec u)))) := by
      apply Prod.ext <;> simp [vadd, vsub] <;> ring
    have hdiff : vsub (vadd x (scale (hOf j) (dirSum targets)))
        (vadd x (scale ((Bn : ℚ) * hOf j) (dirVec u))) =
        vsub (scale (hOf j) (dirSum targets)) (scale ((Bn : ℚ) * hOf j) (dirVec u)) := by
      simp [vadd, vsub]
    rw [hsum, hdiff]
    exact le_trans (gNorm_triangle _ _) (by linarith)
  · have hdist : Bc * hOf j * (8 - vc - eOf j) ≤ gNorm (vsub x (C idx)) := by
      have hge := g_ge_sub a z
      have hcomm := gNorm_vsub_comm a z
      have htrack' : gNorm (vsub z a) ≤ (vc + eOf j) * Bc * hOf j := by
        simpa [z] using htrack
      have hcoef : 8 * Bc * hOf j - (vc + eOf j) * Bc * hOf j =
          Bc * hOf j * (8 - vc - eOf j) := by ring
      linarith
    have hroom := batch_room j hj
    have hneed : (dirs.length : ℚ) * 2 * (10 ^ 9) ≤ gNorm (vsub x (C idx)) - Rc := by
      rw [hlen']
      have h2 := two_elem j Bn
      rw [Bn_cast] at h2
      linarith
    exact far_of_drift reply hstep idx dirs t x C hneed
  · set x' := (play reply t x C dirs).1
    set C' := (play reply t x C dirs).2
    have herr0 : gNorm (vsub x' (vadd x (scale (hOf j) (dirSum targets)))) ≤
        (targets.length : ℚ) * epsOf j * hOf j := by
      simpa [x'] using herr
    have htoD : gNorm (vsub x' (vadd x D)) ≤
        (Bn : ℚ) * epsOf j * hOf j + 8 * hOf j := by
      have hsum : vsub x' (vadd x D) =
          vadd (vsub x' (vadd x (vadd (scale (hOf j) (combo8 e vertex)) D)))
            (scale (hOf j) (combo8 e vertex)) := by
        apply Prod.ext <;> simp [vadd, vsub] <;> ring
      rw [← hnomD] at hsum
      rw [hsum]
      have herr0' : gNorm (vsub x' (vadd x (scale (hOf j) (dirSum targets)))) ≤
          (Bn : ℚ) * epsOf j * hOf j := by
        rw [htar] at herr0
        exact herr0
      exact le_trans (gNorm_triangle _ _) (by linarith [herrVec])
    have hxD : vadd x D = vadd (C idx) b := by
      simp [D, vadd, vsub]
    have hplan : gNorm (vsub x' (vadd (C idx) b)) ≤ eOf j * Bc * hOf j := by
      rw [← hxD]
      have hcoef : (Bn : ℚ) * epsOf j * hOf j + 8 * hOf j = eOf j * Bc * hOf j := by
        simp only [eOf, Bn_cast]
        field_simp [ne_of_gt Bc_pos]
      linarith
    have hcmov := centre_batch reply hstep j dirs t x C idx hlen'
    have hsplit : vsub (vsub x' (C' idx)) b =
        vsub (vsub x' (vadd (C idx) b)) (vsub (C' idx) (C idx)) := by
      apply Prod.ext <;> simp [vsub, vadd] <;> ring
    rw [hsplit]
    exact le_trans (gNorm_vsub_le _ _) (by
      have hc : gNorm (vsub (C' idx) (C idx)) ≤ vc * Bc * hOf j := by
        simpa [C'] using hcmov
      have hcoef : eOf j * Bc * hOf j + vc * Bc * hOf j = (vc + eOf j) * Bc * hOf j := by ring
      linarith)

set_option maxHeartbeats 1000000 in
lemma detour_run (reply : Reply) (hstep : StepHyp reply) (j : ℕ) (hj : j ≤ 4)
    (ih : Level reply j) (idx : Fin 4) (hidx : idx.val = j) (u : Dir) :
    ∀ (ws : List (ℚ × ℚ)) (t : ℕ) (x : ℚ × ℚ) (C : Centres),
      (hne : ws ≠ []) →
      consecBound (((1 : ℚ) / 1000) / 4 * Bc * hOf j) ws →
      (∀ q ∈ ws, 8 * Bc * hOf j ≤ gNorm q) →
      Prot j x C →
      gNorm (vsub (vsub x (C idx)) (ws.head hne)) ≤ (vc + eOf j) * Bc * hOf j →
      ∃ dirs : List Dir,
        dirs.length = (ws.length - 1) * Bn * qc ^ j ∧
        gNorm (vsub (play reply t x C dirs).1
          (vadd x (scale ((((ws.length - 1) * Bn : ℕ) : ℚ) * hOf j) (dirVec u)))) ≤
          (((ws.length - 1) * Bn : ℕ) : ℚ) * epsOf j * hOf j +
            2 * (((ws.length - 1) * Bn : ℕ) : ℚ) * hOf j ∧
        Prot j (play reply t x C dirs).1 (play reply t x C dirs).2 ∧
        farEnds reply t x C dirs (fun y D => OldFar j y D) ∧
        farEnds reply t x C dirs (fun y D => NewFar idx y D) ∧
        gNorm (vsub (vsub (play reply t x C dirs).1 ((play reply t x C dirs).2 idx))
          (listLast ws)) ≤ (vc + eOf j) * Bc * hOf j := by
  intro ws
  induction ws with
  | nil =>
      intro t x C hne
      exact absurd rfl hne
  | cons a ws ihw =>
      intro t x C hne hcon hrad hprot htrack
      cases ws with
      | nil =>
          refine ⟨[], ?_, ?_, ?_, ?_, ?_, ?_⟩
          · simp
          · simp [play, scale_zero, vadd_zero, vsub_self, gNorm_zero, Nat.cast_zero, zero_mul, mul_zero]
          · simpa [play] using hprot
          · trivial
          · trivial
          · simpa [play, listLast, List.head] using htrack
      | cons b rest =>
          have htail : b :: rest ≠ [] := by simp
          have hchord : gNorm (vsub b a) ≤ ((1 : ℚ) / 1000) / 4 * Bc * hOf j := by
            simpa [consecBound] using hcon.1
          have hcon' : consecBound (((1 : ℚ) / 1000) / 4 * Bc * hOf j) (b :: rest) := hcon.2
          have hrad_a : 8 * Bc * hOf j ≤ gNorm a := hrad a (by simp)
          have hrad' : ∀ q ∈ b :: rest, 8 * Bc * hOf j ≤ gNorm q := by
            intro q hq
            exact hrad q (List.mem_cons_of_mem a hq)
          have hhead : (b :: rest).head htail = b := by simp
          obtain ⟨d1, hlen1, herr1, hprot1, hfar1, hfarN1, htrack1⟩ :=
            one_batch reply hstep j hj ih idx hidx t x C u a b hprot hchord hrad_a
              (by simpa [List.head] using htrack)
          set x1 := (play reply t x C d1).1
          set C1 := (play reply t x C d1).2
          have htrack1' : gNorm (vsub (vsub x1 (C1 idx)) ((b :: rest).head htail)) ≤
              (vc + eOf j) * Bc * hOf j := by
            simpa [x1, C1, hhead] using htrack1
          obtain ⟨d2, hlen2, herr2, hprot2, hfar2, hfarN2, htrack2⟩ :=
            ihw (t + d1.length) x1 C1 htail hcon' hrad' hprot1 htrack1'
          refine ⟨d1 ++ d2, ?_, ?_, ?_, ?_, ?_, ?_⟩
          · have hlenTail : (b :: rest).length ≥ 1 := by simp
            have hsteps : Bn + ((b :: rest).length - 1) * Bn =
                ((a :: b :: rest).length - 1) * Bn := by
              have hlen : (a :: b :: rest).length = (b :: rest).length + 1 := rfl
              have hsub : (b :: rest).length - 1 + 1 = (b :: rest).length :=
                Nat.sub_add_cancel hlenTail
              rw [hlen, Nat.add_sub_cancel]
              rw [← hsub, Nat.add_mul, Nat.one_mul, Nat.add_comm]
              simp [Nat.add_sub_cancel]
            rw [List.length_append, hlen1, hlen2, ← hsteps, ← Nat.add_mul]
          · have hplay : play reply t x C (d1 ++ d2) =
                play reply (t + d1.length) x1 C1 d2 := by
              simpa [x1, C1] using play_append reply t x C d1 d2
            rw [hplay]
            let n1 : ℕ := Bn
            let n2 : ℕ := ((b :: rest).length - 1) * Bn
            let nFull : ℕ := ((a :: b :: rest).length - 1) * Bn
            have hsumN : n1 + n2 = nFull := by
              simp only [n1, n2, nFull]
              have hlenTail : (b :: rest).length ≥ 1 := by simp
              have hlen : (a :: b :: rest).length = (b :: rest).length + 1 := rfl
              have hsub : (b :: rest).length - 1 + 1 = (b :: rest).length :=
                Nat.sub_add_cancel hlenTail
              rw [hlen, Nat.add_sub_cancel, ← hsub, Nat.add_mul, Nat.one_mul, Nat.add_comm]
              simp [Nat.add_sub_cancel]
            have hscale : scale ((nFull : ℚ) * hOf j) (dirVec u) =
                vadd (scale ((Bn : ℚ) * hOf j) (dirVec u))
                  (scale ((n2 : ℚ) * hOf j) (dirVec u)) := by
              have hcoef : (nFull : ℚ) * hOf j = (Bn : ℚ) * hOf j + (n2 : ℚ) * hOf j := by
                rw [← hsumN, Nat.cast_add]
                simp [n1]
                ring
              rw [hcoef]
              exact (vadd_scale_scale ((Bn : ℚ) * hOf j) ((n2 : ℚ) * hOf j) (dirVec u)).symm
            rw [hscale]
            have herr1' : gNorm (vsub x1 (vadd x (scale ((Bn : ℚ) * hOf j) (dirVec u)))) ≤
                (Bn : ℚ) * epsOf j * hOf j + 2 * (Bn : ℚ) * hOf j := by
              simpa [x1] using herr1
            have herr2' : gNorm (vsub (play reply (t + d1.length) x1 C1 d2).1
                (vadd x1 (scale ((n2 : ℚ) * hOf j) (dirVec u)))) ≤
                (n2 : ℚ) * epsOf j * hOf j + 2 * (n2 : ℚ) * hOf j := by
              simpa [x1, C1, n2] using herr2
            have hjoin := join_disp x x1 (play reply (t + d1.length) x1 C1 d2).1
              (scale ((Bn : ℚ) * hOf j) (dirVec u))
              (scale ((n2 : ℚ) * hOf j) (dirVec u)) herr1' herr2'
            have hcoef :
                ((Bn : ℚ) * epsOf j * hOf j + 2 * (Bn : ℚ) * hOf j) +
                  ((n2 : ℚ) * epsOf j * hOf j + 2 * (n2 : ℚ) * hOf j) =
                (nFull : ℚ) * epsOf j * hOf j + 2 * (nFull : ℚ) * hOf j := by
              have hcast : (Bn : ℚ) + (n2 : ℚ) = (nFull : ℚ) := by
                have := congrArg (fun k : ℕ => (k : ℚ)) hsumN
                simpa [n1, Nat.cast_add] using this
              calc
                (Bn : ℚ) * epsOf j * hOf j + 2 * (Bn : ℚ) * hOf j +
                    ((n2 : ℚ) * epsOf j * hOf j + 2 * (n2 : ℚ) * hOf j)
                    = ((Bn : ℚ) + (n2 : ℚ)) * epsOf j * hOf j +
                      2 * ((Bn : ℚ) + (n2 : ℚ)) * hOf j := by ring
                _ = (nFull : ℚ) * epsOf j * hOf j + 2 * (nFull : ℚ) * hOf j := by rw [hcast]
            linarith
          · simpa [play_append, x1, C1] using hprot2
          · exact (farEnds_append reply t x C d1 d2 _).2 ⟨hfar1, hfar2⟩
          · exact (farEnds_append reply t x C d1 d2 _).2 ⟨hfarN1, hfarN2⟩
          · have hplay : play reply t x C (d1 ++ d2) =
                play reply (t + d1.length) x1 C1 d2 := by
              simpa [x1, C1] using play_append reply t x C d1 d2
            have hlast : listLast (a :: b :: rest) = listLast (b :: rest) :=
              listLast_cons_ne a (b :: rest) (by simp)
            simpa [hplay, hlast, x1, C1] using htrack2
set_option maxHeartbeats 1000000 in
lemma resume_one (reply : Reply) (hstep : StepHyp reply) (j : ℕ) (hj : j ≤ 4)
    (ih : Level reply j) (idx : Fin 4) (hidx : idx.val = j)
    (i : Fin 8) (u : Dir)
    (hatt : octLin i (dirVec u).1 (dirVec u).2 = 1)
    (t : ℕ) (x : ℚ × ℚ) (C : Centres)
    (hprot : Prot j x C)
    (hlin : (11 - vc - eOf j) * Bc * hOf j ≤
      octLin i (vsub x (C idx)).1 (vsub x (C idx)).2) :
    ∃ dirs : List Dir,
      dirs.length = qc ^ j ∧
      gNorm (vsub (play reply t x C dirs).1
        (vadd x (scale (hOf j) (dirVec u)))) ≤ epsOf j * hOf j ∧
      Prot j (play reply t x C dirs).1 (play reply t x C dirs).2 ∧
      farEnds reply t x C dirs (fun y D => OldFar j y D) ∧
      farEnds reply t x C dirs (fun y D => NewFar idx y D) ∧
      (11 - vc - eOf j) * Bc * hOf j ≤
        octLin i (vsub (play reply t x C dirs).1 ((play reply t x C dirs).2 idx)).1
          (vsub (play reply t x C dirs).1 ((play reply t x C dirs).2 idx)).2 := by
  obtain ⟨dirs, hlen, herr, hprot', hfar'⟩ := ih t x C u hprot
  set x' := (play reply t x C dirs).1
  set C' := (play reply t x C dirs).2
  let z : ℚ × ℚ := vsub x (C idx)
  let z' : ℚ × ℚ := vsub x' (C' idx)
  have hrel := rel_level reply hstep j dirs t x C idx u hlen (by simpa [x'] using herr)
  have hstepL := octLin_step i z z' u (hOf j) ((epsOf j + vc) * hOf j) hatt
    (by simpa [z, z', x', C'] using hrel)
  have hgain := gain_pos j hj
  have hkeep : (11 - vc - eOf j) * Bc * hOf j ≤ octLin i z'.1 z'.2 := by
    have hnn : 0 ≤ (1 - vc - epsOf j) * hOf j :=
      mul_nonneg (le_of_lt hgain) (le_of_lt (hOf_pos j))
    simpa [z, z'] using by linarith
  refine ⟨dirs, hlen, by simpa [x'] using herr, hprot', hfar', ?_, hkeep⟩
  · have hg : (11 - vc - eOf j) * Bc * hOf j ≤ gNorm z :=
      le_trans hlin (octLin_le i z.1 z.2)
    have hlow := resume_low j hj
    have hneed : (dirs.length : ℚ) * 2 * (10 ^ 9) ≤ gNorm (vsub x (C idx)) - Rc := by
      rw [hlen, elem_two_pow]
      simpa [z] using by linarith
    exact far_of_drift reply hstep idx dirs t x C hneed

set_option maxHeartbeats 1000000 in
lemma resume_fuel (reply : Reply) (hstep : StepHyp reply) (j : ℕ) (hj : j ≤ 4)
    (ih : Level reply j) (idx : Fin 4) (hidx : idx.val = j)
    (i : Fin 8) (u : Dir)
    (hatt : octLin i (dirVec u).1 (dirVec u).2 = 1) :
    ∀ (n t : ℕ) (x : ℚ × ℚ) (C : Centres),
      Prot j x C →
      (11 - vc - eOf j) * Bc * hOf j ≤
        octLin i (vsub x (C idx)).1 (vsub x (C idx)).2 →
      ∃ dirs : List Dir,
        dirs.length = n * qc ^ j ∧
        gNorm (vsub (play reply t x C dirs).1
          (vadd x (scale ((n : ℚ) * hOf j) (dirVec u)))) ≤
          (n : ℚ) * epsOf j * hOf j ∧
        Prot j (play reply t x C dirs).1 (play reply t x C dirs).2 ∧
        farEnds reply t x C dirs (fun y D => OldFar j y D) ∧
        farEnds reply t x C dirs (fun y D => NewFar idx y D) ∧
        rOf j ≤ gNorm (vsub (play reply t x C dirs).1
          ((play reply t x C dirs).2 idx)) := by
  intro n
  induction n with
  | zero =>
      intro t x C hprot hlin
      refine ⟨[], ?_, ?_, ?_, ?_, ?_, ?_⟩
      · simp [Nat.zero_mul]
      · simp [play, scale_zero, vadd_zero, vsub_self, gNorm_zero, Nat.cast_zero, zero_mul, mul_zero]
      · simpa [play] using hprot
      · trivial
      · trivial
      · have hg : (11 - vc - eOf j) * Bc * hOf j ≤
            gNorm (vsub x (C idx)) :=
          le_trans hlin (octLin_le i _ _)
        have hr := resume_r j hj
        simpa [play] using le_trans hr hg
  | succ n ihf =>
      intro t x C hprot hlin
      obtain ⟨d1, hlen1, herr1, hprot1, hfar1, hfarN1, hlin1⟩ :=
        resume_one reply hstep j hj ih idx hidx i u hatt t x C hprot hlin
      set x1 := (play reply t x C d1).1
      set C1 := (play reply t x C d1).2
      obtain ⟨d2, hlen2, herr2, hprot2, hfar2, hfarN2, hlo2⟩ :=
        ihf (t + d1.length) x1 C1 hprot1 (by simpa [x1, C1] using hlin1)
      refine ⟨d1 ++ d2, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · rw [List.length_append, hlen1, hlen2, Nat.add_comm, ← Nat.succ_mul]
      · have hplay : play reply t x C (d1 ++ d2) =
            play reply (t + d1.length) x1 C1 d2 := by
          simpa [x1, C1] using play_append reply t x C d1 d2
        rw [hplay]
        have hscale : scale (((n + 1 : ℕ) : ℚ) * hOf j) (dirVec u) =
            vadd (scale (hOf j) (dirVec u)) (scale ((n : ℚ) * hOf j) (dirVec u)) := by
          have hcoef : ((n + 1 : ℕ) : ℚ) * hOf j = hOf j + (n : ℚ) * hOf j := by
            simp [Nat.cast_add]; ring
          rw [hcoef]
          exact (vadd_scale_scale (hOf j) ((n : ℚ) * hOf j) (dirVec u)).symm
        rw [hscale]
        have herr1' := by simpa [x1] using herr1
        have herr2' := by simpa [x1, C1] using herr2
        have hjoin := join_disp x x1 (play reply (t + d1.length) x1 C1 d2).1
          (scale (hOf j) (dirVec u)) (scale ((n : ℚ) * hOf j) (dirVec u)) herr1' herr2'
        have hcoef : epsOf j * hOf j + (n : ℚ) * epsOf j * hOf j =
            ((n + 1 : ℕ) : ℚ) * epsOf j * hOf j := by
          simp [Nat.cast_add]; ring
        linarith
      · simpa [play_append, x1, C1] using hprot2
      · exact (farEnds_append reply t x C d1 d2 _).2 ⟨hfar1, hfar2⟩
      · exact (farEnds_append reply t x C d1 d2 _).2 ⟨hfarN1, hfarN2⟩
      · simpa [play_append, x1, C1] using hlo2

set_option maxHeartbeats 1000000 in
lemma package_succ (reply : Reply) (j : ℕ) (hj : j < 4)
    (idx : Fin 4) (hidx : idx.val = j)
    (t : ℕ) (x : ℚ × ℚ) (C : Centres) (u : Dir) (dirs : List Dir)
    (hlen : dirs.length = qc ^ (j + 1))
    (herr : gNorm (vsub (play reply t x C dirs).1
      (vadd x (scale (hOf (j + 1)) (dirVec u)))) ≤ epsOf (j + 1) * hOf (j + 1))
    (hprot : Prot j (play reply t x C dirs).1 (play reply t x C dirs).2)
    (hnew : rOf j ≤ gNorm (vsub (play reply t x C dirs).1
      ((play reply t x C dirs).2 idx)))
    (hfarO : farEnds reply t x C dirs (fun y D => OldFar j y D))
    (hfarN : farEnds reply t x C dirs (fun y D => NewFar idx y D)) :
    ∃ dirs' : List Dir,
      dirs'.length = qc ^ (j + 1) ∧
      gNorm (vsub (play reply t x C dirs').1
        (vadd x (scale (hOf (j + 1)) (dirVec u)))) ≤ epsOf (j + 1) * hOf (j + 1) ∧
      Prot (j + 1) (play reply t x C dirs').1 (play reply t x C dirs').2 ∧
      farEnds reply t x C dirs' (fun y D => OldFar (j + 1) y D) := by
  refine ⟨dirs, hlen, herr, ?_, ?_⟩
  · intro i hi
    by_cases hlt : i.val < j
    · exact hprot i hlt
    · have hval : i.val = j := by omega
      have hiidx : i = idx := by
        apply Fin.ext
        rw [hval, hidx]
      simpa [hiidx, hidx] using hnew
  · have hboth := farEnds_and reply t x C dirs _ _ hfarO hfarN
    refine farEnds_mono reply t x C dirs _ _ ?_ hboth
    intro y D h i hi
    by_cases hlt : i.val < j
    · exact h.1 i hlt
    · have hval : i.val = j := by omega
      have hiidx : i = idx := by
        apply Fin.ext
        rw [hval, hidx]
      simpa [NewFar, hiidx] using h.2

set_option maxHeartbeats 1000000 in
lemma level_succ (reply : Reply) (hstep : StepHyp reply) (j : ℕ) (hj : j < 4)
    (ih : Level reply j) : Level reply (j + 1) := by
  intro t x C u hprotS
  have hj4 : j ≤ 4 := by omega
  let idx : Fin 4 := ⟨j, hj⟩
  have hidx : idx.val = j := rfl
  have hprot : Prot j x C := prot_down hprotS
  have hstart : rOf j ≤ gNorm (vsub x (C idx)) := by
    have hlt : idx.val < j + 1 := by
      simpa [hidx] using Nat.lt_succ_self j
    simpa [hidx] using hprotS idx hlt
  obtain ⟨k, dA, hk, hlenA, herrA, hprotA, hfarA, hfarNA, hloA, hhiA⟩ :=
    approach_fuel reply hstep j ih idx hidx u qc t x C hprot hstart
  by_cases hall : k = qc
  · have hlen : dA.length = qc ^ (j + 1) := by
      rw [hlenA, hall]
      exact (Nat.pow_succ' (m := qc) (n := j)).symm
    have herr : gNorm (vsub (play reply t x C dA).1
        (vadd x (scale (hOf (j + 1)) (dirVec u)))) ≤
        epsOf (j + 1) * hOf (j + 1) := by
      have herr0 : gNorm (vsub (play reply t x C dA).1
          (vadd x (scale ((qc : ℚ) * hOf j) (dirVec u)))) ≤
          (qc : ℚ) * epsOf j * hOf j := by
        simpa [hall, hOf] using herrA
      have hbud := err_budget j 0 (Nat.zero_le _)
      have hzero : (qc : ℚ) * epsOf j * hOf j + 2 * ((0 : ℕ) : ℚ) * hOf j =
          (qc : ℚ) * epsOf j * hOf j := by ring
      have hbud' : (qc : ℚ) * epsOf j * hOf j ≤
          epsOf (j + 1) * ((qc : ℚ) * hOf j) := by
        rw [hOf_succ] at hbud
        linarith
      rw [hOf_succ]
      exact le_trans herr0 hbud'
    exact package_succ reply j hj idx hidx t x C u dA hlen herr hprotA
      (by simpa [hall] using hloA) hfarA hfarNA
  · have hklt : k < qc := lt_of_le_of_ne hk hall
    have hband := hhiA hklt
    have hremAdd : k + (qc - k) = qc := Nat.add_sub_of_le hk
    set rem : ℕ := qc - k
    by_cases hshort : rem < Jn * Bn
    · obtain ⟨dF, hlenF, herrF, hprotF, hfarF, hfarNF, hloF⟩ :=
        flee_fuel reply hstep j hj4 ih idx hidx u rem (t + dA.length)
          (play reply t x C dA).1 (play reply t x C dA).2 hprotA
          (by simpa using hloA)
      set xA := (play reply t x C dA).1
      set CA := (play reply t x C dA).2
      let dirs : List Dir := dA ++ dF
      have hlen : dirs.length = qc ^ (j + 1) := by
        have hF : dF.length = rem * qc ^ j := hlenF
        rw [show dirs = dA ++ dF from rfl, List.length_append, hlenA, hF,
          ← Nat.add_mul, show k + rem = qc from hremAdd]
        exact (Nat.pow_succ' (m := qc) (n := j)).symm
      have herr : gNorm (vsub (play reply t x C dirs).1
          (vadd x (scale (hOf (j + 1)) (dirVec u)))) ≤
          epsOf (j + 1) * hOf (j + 1) := by
        have hplay : play reply t x C dirs = play reply (t + dA.length) xA CA dF := by
          simpa [dirs, xA, CA] using play_append reply t x C dA dF
        rw [hplay, hOf_succ]
        have hscale : scale ((qc : ℚ) * hOf j) (dirVec u) =
            vadd (scale ((k : ℚ) * hOf j) (dirVec u))
              (scale ((rem : ℚ) * hOf j) (dirVec u)) := by
          have hcoef : (qc : ℚ) * hOf j = (k : ℚ) * hOf j + (rem : ℚ) * hOf j := by
            have hcast : (qc : ℚ) = (k : ℚ) + (rem : ℚ) := by
              have := congrArg (fun n : ℕ => (n : ℚ)) hremAdd
              simpa [rem, Nat.cast_add] using this.symm
            rw [hcast]; ring
          rw [hcoef]
          exact (vadd_scale_scale ((k : ℚ) * hOf j) ((rem : ℚ) * hOf j) (dirVec u)).symm
        rw [hscale]
        have herrA' := herrA
        have herrF' : gNorm (vsub (play reply (t + dA.length) xA CA dF).1
            (vadd xA (scale ((rem : ℚ) * hOf j) (dirVec u)))) ≤
            (rem : ℚ) * epsOf j * hOf j + 2 * (rem : ℚ) * hOf j := by
          simpa [xA, CA] using herrF
        have hjoin := join_disp x xA (play reply (t + dA.length) xA CA dF).1
          (scale ((k : ℚ) * hOf j) (dirVec u))
          (scale ((rem : ℚ) * hOf j) (dirVec u)) herrA' herrF'
        have hcast : (k : ℚ) + (rem : ℚ) = (qc : ℚ) := by
          have := congrArg (fun n : ℕ => (n : ℚ)) hremAdd
          simpa [rem, Nat.cast_add] using this
        have hsum : (k : ℚ) * epsOf j * hOf j +
            ((rem : ℚ) * epsOf j * hOf j + 2 * (rem : ℚ) * hOf j) =
            (qc : ℚ) * epsOf j * hOf j + 2 * (rem : ℚ) * hOf j := by
          rw [← hcast]; ring
        have hbud := err_budget j rem (Nat.le_of_lt hshort)
        rw [hOf_succ] at hbud
        exact le_trans (le_trans hjoin (le_of_eq hsum)) hbud
      have hprotF' : Prot j (play reply t x C dirs).1 (play reply t x C dirs).2 := by
        simpa [dirs, play_append, xA, CA] using hprotF
      have hnew : rOf j ≤ gNorm (vsub (play reply t x C dirs).1
          ((play reply t x C dirs).2 idx)) := by
        simpa [dirs, play_append, xA, CA] using hloF
      have hfarO := (farEnds_append reply t x C dA dF _).2 ⟨hfarA, by simpa [xA, CA] using hfarF⟩
      have hfarN := (farEnds_append reply t x C dA dF _).2 ⟨hfarNA, by simpa [xA, CA] using hfarNF⟩
      exact package_succ reply j hj idx hidx t x C u dirs hlen herr hprotF' hnew hfarO hfarN
    · have hlong : Jn * Bn ≤ rem := not_lt.mp hshort
      set xA := (play reply t x C dA).1
      set CA := (play reply t x C dA).2
      let z : ℚ × ℚ := vsub xA (CA idx)
      have hloz : rOf j ≤ gNorm z := by simpa [z, xA, CA] using hloA
      have hhiz : gNorm z < rOf j + 3 * hOf j := by simpa [z, xA, CA] using hband
      have hB : (1 : ℚ) ≤ Bc := by norm_num [Bc]
      have h11 := detour_radius_room Bc (hOf j) hB (le_of_lt (hOf_pos j))
      have hzhi : gNorm z ≤ 11 * Bc * hOf j := by
        have hlt : gNorm z < 8 * Bc * hOf j + 3 * hOf j := by simpa [rOf] using hhiz
        exact le_trans (le_of_lt hlt) h11
      have hzlo : 8 * Bc * hOf j ≤ gNorm z := by simpa [rOf] using hloz
      have hpos : 0 < gNorm z := lt_of_lt_of_le
        (mul_pos (mul_pos (by norm_num) Bc_pos) (hOf_pos j)) hzlo
      obtain ⟨ws, hwsne, hlenW, hhead, hlast, hcon, hrad⟩ :=
        waypoint_with_length Bc (hOf j) z u hB (le_of_lt (hOf_pos j)) hzlo hzhi hpos
      have hlenJn : ws.length = Jn + 1 := by simpa [Jn] using hlenW
      have htrack0 : gNorm (vsub z (ws.head hwsne)) ≤ (vc + eOf j) * Bc * hOf j := by
        have hz : z = ws.head hwsne := by simpa [z] using hhead.symm
        rw [hz, vsub_self, gNorm_zero]
        apply mul_nonneg
        · apply mul_nonneg
          · apply add_nonneg
            · norm_num [vc]
            · unfold eOf epsOf eps0
              apply add_nonneg
              · apply add_nonneg
                · norm_num
                · apply div_nonneg
                  · apply mul_nonneg
                    · apply mul_nonneg
                      · apply mul_nonneg
                        · norm_num
                        · exact Nat.cast_nonneg j
                      · exact Nat.cast_nonneg Jn
                    · exact le_of_lt Bc_pos
                  · exact Nat.cast_nonneg qc
              · apply div_nonneg
                · norm_num
                · exact le_of_lt Bc_pos
          · exact le_of_lt Bc_pos
        · exact le_of_lt (hOf_pos j)
      obtain ⟨dD, hlenD, herrD, hprotD, hfarD, hfarND, htrackD⟩ :=
        detour_run reply hstep j hj4 ih idx hidx u ws (t + dA.length) xA CA hwsne hcon hrad
          hprotA (by simpa [z] using htrack0)
      have hgap : ws.length - 1 = Jn := by
        rw [hlenJn]
        simp
      set xD := (play reply (t + dA.length) xA CA dD).1
      set CD := (play reply (t + dA.length) xA CA dD).2
      let target : ℚ × ℚ := scale (11 * Bc * hOf j) (dirVec u)
      have htarget : listLast ws = target := by simpa [target] using hlast
      obtain ⟨iLin, hiLin⟩ := exists_octLin (dirVec u).1 (dirVec u).2
      have hatt : octLin iLin (dirVec u).1 (dirVec u).2 = 1 := by
        rw [hiLin, gNorm_dir]
      have hlin : (11 - vc - eOf j) * Bc * hOf j ≤
          octLin iLin (vsub xD (CD idx)).1 (vsub xD (CD idx)).2 := by
        have htr : gNorm (vsub (vsub xD (CD idx)) target) ≤
            (vc + eOf j) * Bc * hOf j := by
          simpa [xD, CD, htarget] using htrackD
        have ht1 : target.1 = (11 * Bc * hOf j) * (dirVec u).1 := by simp [target, scale]
        have ht2 : target.2 = (11 * Bc * hOf j) * (dirVec u).2 := by simp [target, scale]
        have hval : octLin iLin target.1 target.2 = 11 * Bc * hOf j := by
          rw [ht1, ht2, octLin_smul, hatt, mul_one]
        have hlip := octLin_lipschitz iLin target.1 target.2
          (vsub xD (CD idx)).1 (vsub xD (CD idx)).2
        have hgsub : gNorm (target.1 - (vsub xD (CD idx)).1,
            target.2 - (vsub xD (CD idx)).2) =
            gNorm (vsub target (vsub xD (CD idx))) := by
          simp [vsub]
        have hcomm := gNorm_vsub_comm target (vsub xD (CD idx))
        linarith
      set rem2 : ℕ := rem - Jn * Bn
      have hrem2 : Jn * Bn + rem2 = rem := Nat.add_sub_of_le hlong
      obtain ⟨dR, hlenR, herrR, hprotR, hfarR, hfarNR, hloR⟩ :=
        resume_fuel reply hstep j hj4 ih idx hidx iLin u hatt rem2
          (t + dA.length + dD.length) xD CD hprotD hlin
      let dirs : List Dir := dA ++ (dD ++ dR)
      have hlen : dirs.length = qc ^ (j + 1) := by
        have hD : dD.length = Jn * Bn * qc ^ j := by
          rw [hlenD, hgap, Nat.mul_assoc]
        have hR : dR.length = rem2 * qc ^ j := hlenR
        have hA : dA.length = k * qc ^ j := hlenA
        have hsum : k + (Jn * Bn + rem2) = qc := by
          rw [hrem2, hremAdd]
        rw [show dirs = dA ++ (dD ++ dR) from rfl, List.length_append, List.length_append,
          hA, hD, hR]
        have hgroup : k * qc ^ j + (Jn * Bn * qc ^ j + rem2 * qc ^ j) =
            (k + (Jn * Bn + rem2)) * qc ^ j := by
          rw [← Nat.add_mul, ← Nat.add_mul]
        rw [hgroup, hsum]
        exact (Nat.pow_succ' (m := qc) (n := j)).symm
      have herr : gNorm (vsub (play reply t x C dirs).1
          (vadd x (scale (hOf (j + 1)) (dirVec u)))) ≤
          epsOf (j + 1) * hOf (j + 1) := by
        have hplayA : play reply t x C (dA ++ (dD ++ dR)) =
            play reply (t + dA.length) xA CA (dD ++ dR) := by
          simpa [xA, CA] using play_append reply t x C dA (dD ++ dR)
        have hplayD : play reply (t + dA.length) xA CA (dD ++ dR) =
            play reply (t + dA.length + dD.length) xD CD dR := by
          simpa [xD, CD] using play_append reply (t + dA.length) xA CA dD dR
        have hplay : play reply t x C dirs = play reply (t + dA.length + dD.length) xD CD dR := by
          simpa [dirs] using hplayA.trans hplayD
        rw [hplay, hOf_succ]
        let nJ : ℕ := Jn * Bn
        have hcast3 : (k : ℚ) + (nJ : ℚ) + (rem2 : ℚ) = (qc : ℚ) := by
          have hsum : k + (nJ + rem2) = qc := by
            simpa only [nJ, hrem2] using (show k + rem = qc from hremAdd)
          have hc := congrArg (fun n : ℕ => (n : ℚ)) hsum
          rw [Nat.cast_add, Nat.cast_add] at hc
          calc
            (k : ℚ) + (nJ : ℚ) + (rem2 : ℚ) = (k : ℚ) + ((nJ : ℚ) + (rem2 : ℚ)) := by ring
            _ = (qc : ℚ) := hc
        have hscale : scale ((qc : ℚ) * hOf j) (dirVec u) =
            vadd (vadd (scale ((k : ℚ) * hOf j) (dirVec u))
                (scale ((nJ : ℚ) * hOf j) (dirVec u)))
              (scale ((rem2 : ℚ) * hOf j) (dirVec u)) := by
          have hcoef : (qc : ℚ) * hOf j =
              ((k : ℚ) * hOf j + (nJ : ℚ) * hOf j) + (rem2 : ℚ) * hOf j := by
            rw [← hcast3]; ring
          rw [hcoef]
          have h1 := (vadd_scale_scale ((k : ℚ) * hOf j) ((nJ : ℚ) * hOf j) (dirVec u)).symm
          have h2 := (vadd_scale_scale ((k : ℚ) * hOf j + (nJ : ℚ) * hOf j)
            ((rem2 : ℚ) * hOf j) (dirVec u)).symm
          rw [h2, h1]
        -- Compare through the intermediate state xD, which already includes approach and detour.
        -- Bound the prefix error at xD, then join the tight resume.
        have hscaleAD : scale (((k + nJ : ℕ) : ℚ) * hOf j) (dirVec u) =
            vadd (scale ((k : ℚ) * hOf j) (dirVec u))
              (scale ((nJ : ℚ) * hOf j) (dirVec u)) := by
          have hcoef : ((k + nJ : ℕ) : ℚ) * hOf j = (k : ℚ) * hOf j + (nJ : ℚ) * hOf j := by
            simp [Nat.cast_add]; ring
          rw [hcoef]
          exact (vadd_scale_scale ((k : ℚ) * hOf j) ((nJ : ℚ) * hOf j) (dirVec u)).symm
        have herrA' := herrA
        have herrD' : gNorm (vsub xD (vadd xA (scale ((nJ : ℚ) * hOf j) (dirVec u)))) ≤
            (nJ : ℚ) * epsOf j * hOf j + 2 * (nJ : ℚ) * hOf j := by
          have hrew : ((((ws.length - 1) * Bn : ℕ) : ℚ)) = (nJ : ℚ) := by
            simp [nJ, hgap, Nat.cast_mul]
          simpa [xD, xA, hrew] using herrD
        have hjoinAD := join_disp x xA xD
          (scale ((k : ℚ) * hOf j) (dirVec u))
          (scale ((nJ : ℚ) * hOf j) (dirVec u)) herrA' herrD'
        have herrR' : gNorm (vsub (play reply (t + dA.length + dD.length) xD CD dR).1
            (vadd xD (scale ((rem2 : ℚ) * hOf j) (dirVec u)))) ≤
            (rem2 : ℚ) * epsOf j * hOf j := by
          simpa only [xD, CD] using herrR
        have hscaleAll : scale ((qc : ℚ) * hOf j) (dirVec u) =
            vadd (scale (((k + nJ : ℕ) : ℚ) * hOf j) (dirVec u))
              (scale ((rem2 : ℚ) * hOf j) (dirVec u)) := by
          have hcoef : (qc : ℚ) * hOf j =
              ((k + nJ : ℕ) : ℚ) * hOf j + (rem2 : ℚ) * hOf j := by
            have hkn : (k : ℚ) + (nJ : ℚ) = ((k + nJ : ℕ) : ℚ) := by simp [Nat.cast_add]
            rw [← hcast3, hkn]; ring
          rw [hcoef]
          exact (vadd_scale_scale (((k + nJ : ℕ) : ℚ) * hOf j)
            ((rem2 : ℚ) * hOf j) (dirVec u)).symm
        rw [hscaleAll]
        have hpre : gNorm (vsub xD (vadd x (scale (((k + nJ : ℕ) : ℚ) * hOf j) (dirVec u)))) ≤
            (k : ℚ) * epsOf j * hOf j +
              ((nJ : ℚ) * epsOf j * hOf j + 2 * (nJ : ℚ) * hOf j) := by
          rw [hscaleAD]
          exact hjoinAD
        have hjoin := join_disp x xD (play reply (t + dA.length + dD.length) xD CD dR).1
          (scale (((k + nJ : ℕ) : ℚ) * hOf j) (dirVec u))
          (scale ((rem2 : ℚ) * hOf j) (dirVec u))
          hpre herrR'
        have hsumErr : (k : ℚ) * epsOf j * hOf j +
            ((nJ : ℚ) * epsOf j * hOf j + 2 * (nJ : ℚ) * hOf j) +
            (rem2 : ℚ) * epsOf j * hOf j =
            (qc : ℚ) * epsOf j * hOf j + 2 * (nJ : ℚ) * hOf j := by
          rw [← hcast3]; ring
        have hbud := err_budget j nJ (by
          simp only [nJ]
          exact Nat.le_refl _)
        rw [hOf_succ] at hbud
        exact le_trans (le_trans hjoin (le_of_eq hsumErr)) hbud
      have hprotE : Prot j (play reply t x C dirs).1 (play reply t x C dirs).2 := by
        simpa [dirs, play_append, xA, CA, xD, CD] using hprotR
      have hnew : rOf j ≤ gNorm (vsub (play reply t x C dirs).1
          ((play reply t x C dirs).2 idx)) := by
        simpa [dirs, play_append, xA, CA, xD, CD] using hloR
      have hfarO : farEnds reply t x C dirs (fun y D => OldFar j y D) := by
        have h1 := (farEnds_append reply (t + dA.length) xA CA dD dR _).2
          ⟨hfarD, by simpa [xD, CD] using hfarR⟩
        exact (farEnds_append reply t x C dA (dD ++ dR) _).2 ⟨hfarA, by simpa [xA, CA] using h1⟩
      have hfarN : farEnds reply t x C dirs (fun y D => NewFar idx y D) := by
        have h1 := (farEnds_append reply (t + dA.length) xA CA dD dR _).2
          ⟨hfarND, by simpa [xD, CD] using hfarNR⟩
        exact (farEnds_append reply t x C dA (dD ++ dR) _).2 ⟨hfarNA, by simpa [xA, CA] using h1⟩
      exact package_succ reply j hj idx hidx t x C u dirs hlen herr hprotE hnew hfarO hfarN

set_option maxHeartbeats 1000000 in
lemma level_le (reply : Reply) (hstep : StepHyp reply) :
    ∀ j, j ≤ 4 → Level reply j
  | 0, _ => level_zero reply hstep
  | j + 1, hj =>
      level_succ reply hstep j (by omega) (level_le reply hstep j (by omega))

def Inv (x : ℚ × ℚ) (C : Centres) : Prop :=
  gNorm x ≤ 3 * hOf 4 ∧ Prot 4 x C

def StateSafe (y : ℚ × ℚ) (D : Centres) : Prop :=
  gNorm y ≤ 5 * (L3 : ℚ) ∧ ∀ i, Rc ≤ gNorm (vsub y (D i))

set_option maxHeartbeats 1000000 in
lemma inv_safe {x : ℚ × ℚ} {C : Centres} (h : Inv x C) : StateSafe x C := by
  refine ⟨?_, ?_⟩
  · have h3 : gNorm x ≤ 3 * hOf 4 := h.1
    rw [L3_hOf]
    have h5 : (3 : ℚ) ≤ 5 := by norm_num
    have := mul_le_mul_of_nonneg_right h5 (le_of_lt (hOf_pos 4))
    linarith
  · intro i
    have hr := h.2 i i.isLt
    exact le_trans (rOf_ge_Rc i.val) hr

set_option maxHeartbeats 1000000 in
lemma initial_inv (C0 : Centres)
    (hC0 : ∀ i, (L3 : ℚ) ≤ gNorm (vsub (0, 0) (C0 i))) : Inv (0, 0) C0 := by
  refine ⟨?_, ?_⟩
  · have hpos := hOf_pos 4
    simp [gNorm_zero]
    linarith
  · intro i hi
    exact le_trans (r_le_top i.val hi) (by rw [← L3_hOf]; exact hC0 i)

def axialToward (p : ℚ × ℚ) : Dir :=
  if |p.2| ≤ |p.1| then
    if p.1 < 0 then Dir.east else Dir.west
  else
    if p.2 < 0 then Dir.north else Dir.south

set_option maxHeartbeats 1000000 in
lemma axial_move (p : ℚ × ℚ) (H : ℚ) :
    vadd p (scale H (dirVec (axialToward p))) =
      if |p.2| ≤ |p.1| then (p.1 - qsign p.1 * H, p.2)
      else (p.1, p.2 - qsign p.2 * H) := by
  unfold axialToward
  by_cases hxy : |p.2| ≤ |p.1|
  · rw [if_pos hxy, if_pos hxy]
    by_cases hx : p.1 < 0
    · rw [if_pos hx]
      simp only [dirVec, scale, vadd, qsign, hx, if_pos]
      apply Prod.ext <;> ring
    · rw [if_neg hx]
      simp only [dirVec, scale, vadd, qsign, hx, if_neg, if_false]
      apply Prod.ext <;> ring
  · rw [if_neg hxy, if_neg hxy]
    by_cases hy : p.2 < 0
    · rw [if_pos hy]
      simp only [dirVec, scale, vadd, qsign, hy, if_pos]
      apply Prod.ext <;> ring
    · rw [if_neg hy]
      simp only [dirVec, scale, vadd, qsign, hy, if_neg, if_false]
      apply Prod.ext <;> ring

set_option maxHeartbeats 1000000 in
lemma confine_g (x x' : ℚ × ℚ)
    (herr : gNorm (vsub x' (vadd x (scale (hOf 4) (dirVec (axialToward x))))) ≤
      epsOf 4 * hOf 4)
    (hstart : gNorm x ≤ 3 * hOf 4) :
    gNorm x' ≤ 3 * hOf 4 := by
  have heps : epsOf 4 * hOf 4 ≤ hOf 4 / 2 := by
    have he := eps_half 4 (by norm_num)
    have := mul_le_mul_of_nonneg_right he (le_of_lt (hOf_pos 4))
    have hid : (1 : ℚ) / 2 * hOf 4 = hOf 4 / 2 := by ring
    linarith
  by_cases hdom : hOf 4 ≤ max |x.1| |x.2|
  · by_cases hxy : |x.2| ≤ |x.1|
    · have hmax : max |x.1| |x.2| = |x.1| := max_eq_left hxy
      have hmove := axial_move x (hOf 4)
      rw [if_pos hxy] at hmove
      have herr' : gNorm (vsub x' (x.1 - qsign x.1 * hOf 4, x.2)) ≤ epsOf 4 * hOf 4 := by
        simpa [hmove] using herr
      have hpull := axial_pull_err x.1 x.2 (hOf 4) (epsOf 4 * hOf 4) x'
        (le_of_lt (hOf_pos 4)) (by simpa [hmax] using hdom) hxy herr'
      linarith
    · have hyx : |x.1| ≤ |x.2| := le_of_lt (lt_of_not_ge hxy)
      have hmax : max |x.1| |x.2| = |x.2| := max_eq_right hyx
      have hmove := axial_move x (hOf 4)
      rw [if_neg hxy] at hmove
      let p : ℚ × ℚ := (x'.2, x'.1)
      have herr' : gNorm (vsub p (x.2 - qsign x.2 * hOf 4, x.1)) ≤ epsOf 4 * hOf 4 := by
        have hswap : gNorm (vsub p (x.2 - qsign x.2 * hOf 4, x.1)) =
            gNorm (vsub x' (x.1, x.2 - qsign x.2 * hOf 4)) := by
          simp [p, vsub, gNorm_comm]
        simpa [hmove, hswap] using herr
      have hpull := axial_pull_err x.2 x.1 (hOf 4) (epsOf 4 * hOf 4) p
        (le_of_lt (hOf_pos 4)) (by simpa [hmax] using hdom) hyx herr'
      have hcomm : gNorm p = gNorm x' := by simp [p, gNorm_comm]
      have hgx : gNorm (x.2, x.1) = gNorm x := gNorm_comm x.2 x.1
      have hle : gNorm x' ≤ gNorm x - hOf 4 / 2 + epsOf 4 * hOf 4 := by
        rw [← hcomm, ← hgx]
        exact hpull
      linarith [hstart, heps, hle]
  · have hmax : max |x.1| |x.2| < hOf 4 := lt_of_not_ge hdom
    have hg : gNorm x ≤ (3 / 2) * max |x.1| |x.2| := by
      rw [gNorm_half]
      have hsum : |x.1| + |x.2| + max |x.1| |x.2| ≤ 3 * max |x.1| |x.2| := by
        linarith [le_max_left |x.1| |x.2|, le_max_right |x.1| |x.2|]
      have hmul := mul_le_mul_of_nonneg_left hsum (by norm_num : (0 : ℚ) ≤ 1 / 2)
      have hid : (1 / 2) * (3 * max |x.1| |x.2|) = (3 / 2) * max |x.1| |x.2| := by ring
      linarith
    have hstrict : (3 / 2) * max |x.1| |x.2| < (3 / 2) * hOf 4 := by
      exact mul_lt_mul_of_pos_left hmax (by norm_num : (0 : ℚ) < 3 / 2)
    have hgx : gNorm x < (3 / 2) * hOf 4 := lt_of_le_of_lt hg hstrict
    have hmove : gNorm (vsub x' x) ≤ hOf 4 + epsOf 4 * hOf 4 := by
      have hsplit := vadd_vsub_reassoc x' x (scale (hOf 4) (dirVec (axialToward x)))
      rw [hsplit]
      refine le_trans (gNorm_triangle _ _) ?_
      have hgdir := gNorm_scale_dir (hOf 4) (le_of_lt (hOf_pos 4)) (axialToward x)
      linarith
    have htri := gNorm_triangle (vsub x' x) x
    have he : vadd (vsub x' x) x = x' := by simp [vadd, vsub]
    rw [he] at htri
    have hlt : gNorm x' < 3 * hOf 4 := by
      have hadd : gNorm x + hOf 4 + epsOf 4 * hOf 4 <
          (3 / 2) * hOf 4 + hOf 4 + hOf 4 / 2 := by linarith
      have hid : (3 / 2) * hOf 4 + hOf 4 + hOf 4 / 2 = 3 * hOf 4 := by ring
      linarith
    exact le_of_lt hlt

set_option maxHeartbeats 1000000 in
lemma block_exists (reply : Reply) (hstep : StepHyp reply)
    (t : ℕ) (x : ℚ × ℚ) (C : Centres) (hinv : Inv x C) :
    ∃ dirs : List Dir,
      dirs.length = qc ^ 4 ∧
      farEnds reply t x C dirs StateSafe ∧
      Inv (play reply t x C dirs).1 (play reply t x C dirs).2 := by
  let u : Dir := axialToward x
  obtain ⟨dirs, hlen, herr, hprot, hfar⟩ :=
    level_le reply hstep 4 (le_rfl) t x C u hinv.2
  have hgrow : gNorm x + ((qc ^ 4 : ℕ) : ℚ) * (1 + 1 / 100000) * (10 ^ 9) ≤
      5 * (L3 : ℚ) := by
    have hfac := elem_eps_pow 4
    have he : eps0 ≤ (1 : ℚ) := by norm_num [eps0]
    have h4 : (4 + eps0) * hOf 4 ≤ 5 * hOf 4 :=
      mul_le_mul_of_nonneg_right (by linarith) (le_of_lt (hOf_pos 4))
    have hsum : 3 * hOf 4 + (1 + eps0) * hOf 4 = (4 + eps0) * hOf 4 := by ring
    rw [hfac, L3_hOf]
    linarith [hinv.1]
  have hgrow' := hgrow
  rw [← hlen] at hgrow'
  have hfarG := g_along reply hstep (5 * (L3 : ℚ)) dirs t x C hgrow'
  have hfarD : farEnds reply t x C dirs (fun y D => ∀ i, Rc ≤ gNorm (vsub y (D i))) := by
    refine farEnds_mono reply t x C dirs _ _ ?_ hfar
    intro y D h i
    exact h i i.isLt
  have hsafe := farEnds_and reply t x C dirs _ _ hfarG hfarD
  have hsafe' : farEnds reply t x C dirs StateSafe := by
    refine farEnds_mono reply t x C dirs _ _ ?_ hsafe
    intro y D h
    exact h
  have hendG : gNorm (play reply t x C dirs).1 ≤ 3 * hOf 4 :=
    confine_g x (play reply t x C dirs).1 (by simpa [u] using herr) hinv.1
  exact ⟨dirs, hlen, hsafe', ⟨hendG, hprot⟩⟩

structure Good (reply : Reply) where
  t : ℕ
  x : ℚ × ℚ
  C : Centres
  inv : Inv x C
  dirs : List Dir
  len : dirs.length = qc ^ 4
  along : farEnds reply t x C dirs StateSafe
  inv' : Inv (play reply t x C dirs).1 (play reply t x C dirs).2

noncomputable def seed (reply : Reply) (hstep : StepHyp reply)
    (t : ℕ) (x : ℚ × ℚ) (C : Centres) (h : Inv x C) : Good reply :=
  let hex := block_exists reply hstep t x C h
  let dirs := Classical.choose hex
  let spec := Classical.choose_spec hex
  { t := t, x := x, C := C, inv := h, dirs := dirs,
    len := spec.1, along := spec.2.1, inv' := spec.2.2 }

noncomputable def advance (reply : Reply) (hstep : StepHyp reply) (g : Good reply) :
    Good reply :=
  seed reply hstep (g.t + qc ^ 4)
    (play reply g.t g.x g.C g.dirs).1
    (play reply g.t g.x g.C g.dirs).2 g.inv'

noncomputable def orbit (reply : Reply) (hstep : StepHyp reply) (C0 : Centres)
    (h0 : Inv (0, 0) C0) : ℕ → Good reply
  | 0 => seed reply hstep 0 (0, 0) C0 h0
  | n + 1 => advance reply hstep (orbit reply hstep C0 h0 n)

set_option maxHeartbeats 1000000 in
lemma orbit_time (reply : Reply) (hstep : StepHyp reply) (C0 : Centres)
    (h0 : Inv (0, 0) C0) : ∀ n, (orbit reply hstep C0 h0 n).t = n * qc ^ 4 := by
  intro n
  induction n with
  | zero => rfl
  | succ n ih =>
      have ht : (orbit reply hstep C0 h0 (n + 1)).t =
          (orbit reply hstep C0 h0 n).t + qc ^ 4 := rfl
      rw [ht, ih]
      exact (Nat.succ_mul n (qc ^ 4)).symm

set_option maxHeartbeats 1000000 in
lemma advance_state (reply : Reply) (hstep : StepHyp reply) (g : Good reply) :
    ((advance reply hstep g).x, (advance reply hstep g).C) =
      play reply g.t g.x g.C g.dirs := rfl

noncomputable def dirsOf (reply : Reply) (hstep : StepHyp reply) (C0 : Centres)
    (h0 : Inv (0, 0) C0) (n : ℕ) : Dir :=
  (orbit reply hstep C0 h0 (n / qc ^ 4)).dirs.getD (n % qc ^ 4) Dir.east

set_option maxHeartbeats 1000000 in
lemma getD_get (l : List Dir) (i : ℕ) (hi : i < l.length) :
    l.getD i Dir.east = l.get ⟨i, hi⟩ := by
  simp [List.getD, hi]

set_option maxHeartbeats 1000000 in
lemma playFun_agree (reply : Reply) (t : ℕ) (x : ℚ × ℚ) (C : Centres)
    (d1 d2 : ℕ → Dir) (n : ℕ) (h : ∀ i, i < n → d1 i = d2 i) :
    playFun reply t x C d1 n = playFun reply t x C d2 n := by
  induction n with
  | zero => rfl
  | succ n ih =>
      simp only [playFun_succ, ih (fun i hi => h i (Nat.lt_of_lt_of_le hi (Nat.le_succ n)))]
      rw [h n (Nat.lt_succ_self n)]

set_option maxHeartbeats 1000000 in
lemma play_take_dirs (reply : Reply) (t : ℕ) (x : ℚ × ℚ) (C : Centres)
    (l : List Dir) (r : ℕ) (hr : r ≤ l.length) :
    play reply t x C (l.take r) =
      playFun reply t x C (fun i => l.getD i Dir.east) r := by
  induction r with
  | zero => simp [play, playFun]
  | succ r ih =>
      have hr' : r < l.length := by omega
      have hrle : r ≤ l.length := Nat.le_of_lt hr'
      rw [take_succ_get l r hr', play_append, List.length_take_of_le hrle]
      simp only [play_cons, play_nil]
      rw [ih hrle, ← getD_get l r hr']
      exact (playFun_succ reply t x C (fun i => l.getD i Dir.east) r).symm

set_option maxHeartbeats 1000000 in
lemma playFun_add (reply : Reply) (t : ℕ) (x : ℚ × ℚ) (C : Centres) (dirs : ℕ → Dir) :
    ∀ a b,
      playFun reply t x C dirs (a + b) =
        playFun reply (t + a) (playFun reply t x C dirs a).1 (playFun reply t x C dirs a).2
          (fun i => dirs (a + i)) b
  | a, 0 => by simp [playFun]
  | a, b + 1 => by
      rw [← Nat.add_assoc, playFun_succ, playFun_add reply t x C dirs a b, playFun_succ]
      rw [show t + (a + b) = t + a + b from by omega]

set_option maxHeartbeats 1000000 in
lemma farEnds_take (reply : Reply) (t : ℕ) (x : ℚ × ℚ) (C : Centres)
    (l : List Dir) (P : ℚ × ℚ → Centres → Prop) :
    ∀ n, n ≤ l.length → farEnds reply t x C l P →
      farEnds reply t x C (l.take n) P := by
  intro n hn h
  induction n generalizing l t x C with
  | zero => exact farEnds_nil reply t x C P
  | succ n ih =>
      cases l with
      | nil => simp at hn
      | cons u us =>
          rw [farEnds_cons] at h
          rw [List.take_succ_cons, farEnds_cons]
          refine ⟨h.1, ?_⟩
          exact ih (t + 1) (reply t x C u).1 (reply t x C u).2 us
            (by simp at hn; omega) h.2

set_option maxHeartbeats 1000000 in
lemma farEnds_endpoint (reply : Reply) (t : ℕ) (x : ℚ × ℚ) (C : Centres)
    (l : List Dir) (P : ℚ × ℚ → Centres → Prop) (hl : l ≠ [])
    (h : farEnds reply t x C l P) :
    P (play reply t x C l).1 (play reply t x C l).2 := by
  induction l generalizing t x C with
  | nil => exact absurd rfl hl
  | cons u us ih =>
      rw [farEnds_cons] at h
      rw [play_cons]
      cases us with
      | nil =>
          rw [play_nil]
          exact h.1
      | cons v vs =>
          exact ih (t + 1) (reply t x C u).1 (reply t x C u).2
            (List.cons_ne_nil v vs) h.2

set_option maxHeartbeats 1000000 in
lemma schedule_play (reply : Reply) (hstep : StepHyp reply) (C0 : Centres)
    (h0 : Inv (0, 0) C0) :
    ∀ b r, r ≤ qc ^ 4 →
      playFun reply 0 (0, 0) C0 (dirsOf reply hstep C0 h0) (b * qc ^ 4 + r) =
        play reply (orbit reply hstep C0 h0 b).t (orbit reply hstep C0 h0 b).x
          (orbit reply hstep C0 h0 b).C
          ((orbit reply hstep C0 h0 b).dirs.take r) := by
  intro b
  induction b with
  | zero =>
      intro r hr
      have hx : (orbit reply hstep C0 h0 0).x = (0, 0) := rfl
      have hC : (orbit reply hstep C0 h0 0).C = C0 := rfl
      have ht : (orbit reply hstep C0 h0 0).t = 0 := rfl
      have hlen := (orbit reply hstep C0 h0 0).len
      have hagree : ∀ i, i < r →
          dirsOf reply hstep C0 h0 i =
            (orbit reply hstep C0 h0 0).dirs.getD i Dir.east := by
        intro i hi
        have hiQ : i < qc ^ 4 := lt_of_lt_of_le hi hr
        simp only [dirsOf, Nat.div_eq_of_lt hiQ, Nat.mod_eq_of_lt hiQ]
      have h0r : 0 * qc ^ 4 + r = r := by simp
      rw [h0r, hx, hC, ht, play_take_dirs reply 0 (0, 0) C0 _ r (by rw [hlen]; exact hr)]
      exact playFun_agree reply 0 (0, 0) C0 _ _ r hagree
  | succ b ih =>
      intro r hr
      have hQ : 0 < qc ^ 4 := q_pos_pow 4
      have ihQ := ih (qc ^ 4) le_rfl
      have hsumQ : b * qc ^ 4 + qc ^ 4 = (b + 1) * qc ^ 4 := (Nat.succ_mul b (qc ^ 4)).symm
      have hfull : playFun reply 0 (0, 0) C0 (dirsOf reply hstep C0 h0) ((b + 1) * qc ^ 4) =
          ((orbit reply hstep C0 h0 (b + 1)).x, (orbit reply hstep C0 h0 (b + 1)).C) := by
        rw [← hsumQ, ihQ]
        have hlen := (orbit reply hstep C0 h0 b).len
        have htake : (orbit reply hstep C0 h0 b).dirs.take (qc ^ 4) =
            (orbit reply hstep C0 h0 b).dirs := by
          rw [← hlen]; exact List.take_length
        rw [htake]
        have horb : orbit reply hstep C0 h0 (b + 1) =
            advance reply hstep (orbit reply hstep C0 h0 b) := rfl
        rw [horb]
        exact advance_state reply hstep (orbit reply hstep C0 h0 b)
      have htime : (orbit reply hstep C0 h0 (b + 1)).t = (b + 1) * qc ^ 4 :=
        orbit_time reply hstep C0 h0 (b + 1)
      rw [playFun_add reply 0 (0, 0) C0 (dirsOf reply hstep C0 h0) ((b + 1) * qc ^ 4) r]
      have hbase := hfull
      simp only [hbase]
      have hagree : ∀ i, i < r →
          dirsOf reply hstep C0 h0 ((b + 1) * qc ^ 4 + i) =
            (orbit reply hstep C0 h0 (b + 1)).dirs.getD i Dir.east := by
        intro i hi
        have hiQ : i < qc ^ 4 := lt_of_lt_of_le hi hr
        have hdiv : ((b + 1) * qc ^ 4 + i) / qc ^ 4 = b + 1 := by
          have hdiv' := Nat.add_mul_div_left i (b + 1) hQ
          have h0 : i / qc ^ 4 = 0 := Nat.div_eq_of_lt hiQ
          simpa [Nat.add_comm, Nat.mul_comm, h0] using hdiv'
        have hmod : ((b + 1) * qc ^ 4 + i) % qc ^ 4 = i := by
          have hmod' := Nat.add_mul_mod_self_left i (qc ^ 4) (b + 1)
          have h0 : i % qc ^ 4 = i := Nat.mod_eq_of_lt hiQ
          simpa [Nat.add_comm, Nat.mul_comm, h0] using hmod'
        simp only [dirsOf, hdiv, hmod]
      have hfun := playFun_agree reply ((b + 1) * qc ^ 4)
        (orbit reply hstep C0 h0 (b + 1)).x (orbit reply hstep C0 h0 (b + 1)).C
        (fun i => dirsOf reply hstep C0 h0 ((b + 1) * qc ^ 4 + i))
        (fun i => (orbit reply hstep C0 h0 (b + 1)).dirs.getD i Dir.east) r hagree
      rw [show 0 + (b + 1) * qc ^ 4 = (b + 1) * qc ^ 4 from by omega, hfun, htime]
      exact (play_take_dirs reply _ _ _ _ r (by
        rw [(orbit reply hstep C0 h0 (b + 1)).len]; exact hr)).symm

def CanForce (reply : Reply) (t : ℕ) (x : ℚ × ℚ) (C : Centres) : Prop :=
  ∃ dirs : ℕ → Dir, ∀ n,
    StateSafe (playFun reply t x C dirs n).1 (playFun reply t x C dirs n).2

set_option maxHeartbeats 1000000 in
lemma schedule_safe (reply : Reply) (hstep : StepHyp reply) (C0 : Centres)
    (h0 : Inv (0, 0) C0) (n : ℕ) :
    StateSafe (playFun reply 0 (0, 0) C0 (dirsOf reply hstep C0 h0) n).1
      (playFun reply 0 (0, 0) C0 (dirsOf reply hstep C0 h0) n).2 := by
  have hQ : 0 < qc ^ 4 := q_pos_pow 4
  have hsplit : n / qc ^ 4 * qc ^ 4 + n % qc ^ 4 = n := Nat.div_add_mod' n (qc ^ 4)
  have hr : n % qc ^ 4 < qc ^ 4 := Nat.mod_lt n hQ
  have hplay := schedule_play reply hstep C0 h0 (n / qc ^ 4) (n % qc ^ 4) (le_of_lt hr)
  rw [hsplit] at hplay
  rw [hplay]
  set g := orbit reply hstep C0 h0 (n / qc ^ 4)
  by_cases hr0 : n % qc ^ 4 = 0
  · simpa [g, hr0, play] using inv_safe g.inv
  · have hfar := farEnds_take reply g.t g.x g.C g.dirs StateSafe (n % qc ^ 4)
      (by rw [g.len]; exact le_of_lt hr) g.along
    have hne : g.dirs.take (n % qc ^ 4) ≠ [] := by
      intro hempty
      have hlen0 : (g.dirs.take (n % qc ^ 4)).length = 0 := by simp [hempty]
      rw [List.length_take_of_le (by rw [g.len]; exact le_of_lt hr)] at hlen0
      exact hr0 hlen0
    exact farEnds_endpoint reply g.t g.x g.C _ StateSafe hne hfar

set_option maxHeartbeats 1000000 in
lemma initial_can (reply : Reply) (hstep : StepHyp reply) (C0 : Centres)
    (h0 : Inv (0, 0) C0) : CanForce reply 0 (0, 0) C0 :=
  ⟨dirsOf reply hstep C0 h0, fun n => schedule_safe reply hstep C0 h0 n⟩

set_option maxHeartbeats 1000000 in
lemma can_step (reply : Reply) (t : ℕ) (x : ℚ × ℚ) (C : Centres)
    (h : CanForce reply t x C) :
    ∃ u : Dir, CanForce reply (t + 1) (reply t x C u).1 (reply t x C u).2 := by
  obtain ⟨dirs, hdirs⟩ := h
  refine ⟨dirs 0, ⟨fun k => dirs (k + 1), ?_⟩⟩
  intro n
  have htail := playFun_tail reply t x C dirs n
  rw [htail]
  exact hdirs (n + 1)

set_option maxHeartbeats 1000000 in
lemma gNorm_from_origin (y : ℚ × ℚ) : gNorm (vsub y (0, 0)) = gNorm y := by
  simp [vsub, sub_zero]

set_option maxHeartbeats 1000000 in
theorem pursue_evade (reply : Reply)
    (hstep : ∀ t x C u,
      gNorm (vsub (reply t x C u).1 (vadd x (scale (10 ^ 9) (dirVec u)))) ≤
          (1 / 100000) * (10 ^ 9) ∧
        ∀ i : Fin 4,
          gNorm (vsub ((reply t x C u).2 i) (C i)) ≤ (999 / 1000) * (10 ^ 9)) :
    ∃ strat : Strategy, ∀ C0 : Centres,
      (∀ i, (L3 : ℚ) ≤ gNorm (vsub (0, 0) (C0 i))) →
        ∀ t,
          let st := pursueRun strat reply C0 t
          gNorm (vsub st.1 (0, 0)) ≤ 5 * (L3 : ℚ) ∧
            ∀ i, (10 ^ 5 : ℚ) * (10 ^ 9) ≤ gNorm (vsub st.1 (st.2 i)) := by
  have hstep' : StepHyp reply := hstep
  let strat : Strategy := fun t x C =>
    @Classical.epsilon Dir ⟨Dir.east⟩ (fun u =>
      CanForce reply (t + 1) (reply t x C u).1 (reply t x C u).2)
  refine ⟨strat, ?_⟩
  intro C0 hC0 t
  have hInv0 : Inv (0, 0) C0 := initial_inv C0 hC0
  have hcan0 : CanForce reply 0 (0, 0) C0 := initial_can reply hstep' C0 hInv0
  have hrun : ∀ s, CanForce reply s (pursueRun strat reply C0 s).1
      (pursueRun strat reply C0 s).2 := by
    intro s
    induction s with
    | zero =>
        simpa [pursueRun] using hcan0
    | succ s ih =>
        have hex := can_step reply s (pursueRun strat reply C0 s).1
          (pursueRun strat reply C0 s).2 ih
        have hpick := Classical.epsilon_spec_aux ⟨Dir.east⟩
          (fun u => CanForce reply (s + 1)
            (reply s (pursueRun strat reply C0 s).1 (pursueRun strat reply C0 s).2 u).1
            (reply s (pursueRun strat reply C0 s).1 (pursueRun strat reply C0 s).2 u).2) hex
        have hrec : pursueRun strat reply C0 (s + 1) =
            reply s (pursueRun strat reply C0 s).1 (pursueRun strat reply C0 s).2
              (strat s (pursueRun strat reply C0 s).1 (pursueRun strat reply C0 s).2) := rfl
        have hstrat : strat s (pursueRun strat reply C0 s).1 (pursueRun strat reply C0 s).2 =
            @Classical.epsilon Dir ⟨Dir.east⟩ (fun u =>
              CanForce reply (s + 1)
                (reply s (pursueRun strat reply C0 s).1 (pursueRun strat reply C0 s).2 u).1
                (reply s (pursueRun strat reply C0 s).1 (pursueRun strat reply C0 s).2 u).2) := rfl
        rw [hrec, hstrat]
        exact hpick
  have hcan := hrun t
  obtain ⟨_, hdirs⟩ := hcan
  have hsafe := hdirs 0
  simp only [playFun] at hsafe
  show gNorm (vsub (pursueRun strat reply C0 t).1 (0, 0)) ≤ 5 * (L3 : ℚ) ∧
      ∀ i, (10 ^ 5 : ℚ) * (10 ^ 9) ≤
        gNorm (vsub (pursueRun strat reply C0 t).1 ((pursueRun strat reply C0 t).2 i))
  refine ⟨?_, ?_⟩
  · rw [gNorm_from_origin]
    exact hsafe.1
  · intro i
    simpa [Rc] using hsafe.2 i

/-!
Origin translation of `pursue_evade` for the step boundary in
Prop "Interior starting positions" (main.tex 691-716).
`O` is the black king on Black's first turn. A translation cancels
in every `gNorm` of a difference, so `StepHyp` is unchanged.
-/

def edgeClear (n : ℕ) (x y : ℤ) : ℤ :=
  min (min x y) (min ((n : ℤ) - 1 - x) ((n : ℤ) - 1 - y))

set_option maxHeartbeats 1000000 in
lemma chebyshev_le_gNorm (p : ℚ × ℚ) : max |p.1| |p.2| ≤ gNorm p := by
  have hmin : (0 : ℚ) ≤ (1 / 2) * min |p.1| |p.2| :=
    mul_nonneg (by norm_num) (le_min (abs_nonneg _) (abs_nonneg _))
  unfold gNorm
  exact le_add_of_nonneg_right hmin

set_option maxHeartbeats 1000000 in
lemma abs_le_fiveL3 {d : ℤ} (h : |(d : ℚ)| ≤ 5 * (L3 : ℚ)) : |d| ≤ 5 * (L3 : ℤ) := by
  rw [← Int.cast_abs] at h
  exact_mod_cast h

set_option maxHeartbeats 1000000 in
lemma clear_drop (a k : ℤ) (hgt : 6 * (L3 : ℤ) < a) (hd : |k - a| ≤ 5 * (L3 : ℤ)) :
    (L3 : ℤ) < k := by
  have habs : -(5 * (L3 : ℤ)) ≤ k - a ∧ k - a ≤ 5 * (L3 : ℤ) := abs_le.mp hd
  have hge : a - 5 * (L3 : ℤ) ≤ k := by linarith [habs.1]
  have hwide : (L3 : ℤ) < a - 5 * (L3 : ℤ) := by linarith
  exact lt_of_lt_of_le hwide hge

set_option maxHeartbeats 1000000 in
lemma L3_gt_twoH : 2 * 10 ^ 9 < L3 := by
  have hsmall : 2 * 10 ^ 9 < 10 ^ 57 := by norm_num
  have hmul : 10 ^ 57 ≤ 450868486864896 * 10 ^ 57 := by
    have hc : 1 ≤ 450868486864896 := by decide
    have hmul' := Nat.mul_le_mul_right (10 ^ 57) hc
    rwa [one_mul] at hmul'
  unfold L3
  exact lt_of_lt_of_le hsmall hmul

set_option maxHeartbeats 1000000 in
lemma edgeClear_gt_twoH (n : ℕ) (x y : ℤ) (h : (L3 : ℤ) < edgeClear n x y) :
    (2 * 10 ^ 9 : ℤ) < edgeClear n x y := by
  have hL : (2 * 10 ^ 9 : ℤ) < (L3 : ℤ) := by exact_mod_cast L3_gt_twoH
  exact lt_trans hL h

set_option maxHeartbeats 1000000 in
theorem edgeClear_of_origin (n : ℕ) (Ox Oy kx ky : ℤ)
    (hO : 6 * (L3 : ℤ) < edgeClear n Ox Oy)
    (hk : gNorm (vsub ((kx : ℚ), (ky : ℚ)) ((Ox : ℚ), (Oy : ℚ))) ≤ 5 * (L3 : ℚ)) :
    (L3 : ℤ) < edgeClear n kx ky := by
  have hcheb := chebyshev_le_gNorm (vsub ((kx : ℚ), (ky : ℚ)) ((Ox : ℚ), (Oy : ℚ)))
  have hmax : max |(kx : ℚ) - (Ox : ℚ)| |(ky : ℚ) - (Oy : ℚ)| ≤ 5 * (L3 : ℚ) := by
    simpa [vsub] using le_trans hcheb hk
  have hx : |kx - Ox| ≤ 5 * (L3 : ℤ) := by
    apply abs_le_fiveL3
    have hxeq : ((kx - Ox : ℤ) : ℚ) = (kx : ℚ) - (Ox : ℚ) := by simp [Int.cast_sub]
    rw [hxeq]
    exact le_trans (le_max_left _ _) hmax
  have hy : |ky - Oy| ≤ 5 * (L3 : ℤ) := by
    apply abs_le_fiveL3
    have hyeq : ((ky - Oy : ℤ) : ℚ) = (ky : ℚ) - (Oy : ℚ) := by simp [Int.cast_sub]
    rw [hyeq]
    exact le_trans (le_max_right _ _) hmax
  unfold edgeClear at hO
  have hx0 : 6 * (L3 : ℤ) < Ox :=
    lt_of_lt_of_le hO (le_trans (min_le_left _ _) (min_le_left _ _))
  have hy0 : 6 * (L3 : ℤ) < Oy :=
    lt_of_lt_of_le hO (le_trans (min_le_left _ _) (min_le_right _ _))
  have hx1 : 6 * (L3 : ℤ) < (n : ℤ) - 1 - Ox :=
    lt_of_lt_of_le hO (le_trans (min_le_right _ _) (min_le_left _ _))
  have hy1 : 6 * (L3 : ℤ) < (n : ℤ) - 1 - Oy :=
    lt_of_lt_of_le hO (le_trans (min_le_right _ _) (min_le_right _ _))
  have hxopp : |((n : ℤ) - 1 - kx) - ((n : ℤ) - 1 - Ox)| ≤ 5 * (L3 : ℤ) := by
    have hsub : ((n : ℤ) - 1 - kx) - ((n : ℤ) - 1 - Ox) = Ox - kx := by omega
    rw [hsub, abs_sub_comm]
    exact hx
  have hyopp : |((n : ℤ) - 1 - ky) - ((n : ℤ) - 1 - Oy)| ≤ 5 * (L3 : ℤ) := by
    have hsub : ((n : ℤ) - 1 - ky) - ((n : ℤ) - 1 - Oy) = Oy - ky := by omega
    rw [hsub, abs_sub_comm]
    exact hy
  have hxmin := clear_drop Ox kx hx0 hx
  have hymin := clear_drop Oy ky hy0 hy
  have hxmax := clear_drop ((n : ℤ) - 1 - Ox) ((n : ℤ) - 1 - kx) hx1 hxopp
  have hymax := clear_drop ((n : ℤ) - 1 - Oy) ((n : ℤ) - 1 - ky) hy1 hyopp
  unfold edgeClear
  exact lt_min (lt_min hxmin hymin) (lt_min hxmax hymax)

/- Every `pursueRun` state of `interior_origin_invariant` has
`g(k - O) ≤ 5 L3` and every centre at least `(10 ^ 5) * (10 ^ 9)` from `k`.
A lattice square realizing that displacement keeps `edgeClear` above `L3`
and above `2 H`. -/

end OMA.S_oeis_a227437

namespace OMA.S_oeis_a227437

abbrev Pt := ℚ × ℚ

def Tracks (x : Pt) (C : Centres) (u : Dir) (y : Pt) (D : Centres) : Prop :=
  gNorm (vsub y (vadd x (scale (10 ^ 9) (dirVec u)))) ≤ (1 / 100000) * (10 ^ 9) ∧
  ∀ i, gNorm (vsub (D i) (C i)) ≤ (999 / 1000) * (10 ^ 9)

/-- A forced mate gives White a finite rank. Each completed run consumes
at least one Black turn. Time in the pursuit game therefore gives an upper
bound on the rank, even when different board states have the same centres. -/
theorem descent (loss : ℕ → Pt → Centres → Prop) (O : Pt)
    (run : ∀ m x C u, loss m x C → gNorm (vsub x O) ≤ 5 * (L3 : ℚ) →
      (∀ i, Rc ≤ gNorm (vsub x (C i))) →
      ∃ y D, Tracks x C u y D ∧ ∃ j < m, loss j y D)
    (C₀ : Centres) (sep : ∀ i, (L3 : ℚ) ≤ gNorm (vsub O (C₀ i)))
    (m : ℕ) (start : loss m O C₀) : False := by
  classical
  let bad (t : ℕ) (x : Pt) (C : Centres) :=
    ∃ d, d + t ≤ m ∧ loss d (vadd x O) (fun i => vadd (C i) O)
  have step (t : ℕ) (x : Pt) (C : Centres) (u : Dir) :
      ∃ r : Pt × Centres, Tracks x C u r.1 r.2 ∧
        (bad t x C → gNorm x ≤ 5 * (L3 : ℚ) →
        (∀ i, Rc ≤ gNorm (vsub x (C i))) → bad (t + 1) r.1 r.2) := by
    by_cases h : bad t x C ∧ gNorm x ≤ 5 * (L3 : ℚ) ∧ ∀ i, Rc ≤ gNorm (vsub x (C i))
    · obtain ⟨⟨d, hd, hl⟩, hx, hc⟩ := h
      obtain ⟨y,D,⟨hy,hD⟩,j,hj,hL⟩ := run d _ _ u hl
        (by simpa [vsub,vadd]) (fun i => by simpa [vsub,vadd] using hc i)
      refine ⟨(vsub y O, fun i => vsub (D i) O), ⟨?_, ?_⟩, fun _ _ _ => ⟨j, by omega, ?_⟩⟩
      · convert hy using 2
        ext <;> simp [vadd,vsub] <;> ring
      · intro i
        convert hD i using 2
        ext <;> simp [vadd,vsub] <;> ring
      · simpa only [vadd_vsub_cancel] using hL
    · refine ⟨(vadd x (scale (10^9) (dirVec u)), C), ?_, fun hb hx hc => (h ⟨hb,hx,hc⟩).elim⟩
      norm_num [Tracks, vsub_self, gNorm_zero]
  choose r hr using step
  obtain ⟨s,hs⟩ := pursue_evade r (fun t x C u => (hr t x C u).1)
  let D₀ : Centres := fun i => vsub (C₀ i) O
  have hs₀ := hs D₀ (fun i => by
    simpa [D₀,vsub] using sep i)
  have path (t : ℕ) : bad t (pursueRun s r D₀ t).1 (pursueRun s r D₀ t).2 := by
    induction t with
    | zero =>
      change bad 0 (0,0) D₀
      refine ⟨m, le_rfl, ?_⟩
      simpa only [D₀, zero_vadd, vadd_vsub_cancel] using start
    | succ t ih =>
      let st := pursueRun s r D₀ t
      exact (hr t st.1 st.2 (s t st.1 st.2)).2 ih
        (by simpa only [gNorm_from_origin] using (hs₀ t).1) (hs₀ t).2
  obtain ⟨d,hd,_⟩ := path (m+1)
  omega

end OMA.S_oeis_a227437

namespace OMA.S_oeis_a227437

variable {n : ℕ}

def loc (s : Square n) : Pt := ((s.1.val : ℚ), (s.2.val : ℚ))

/-- Label 0 is the white king. A captured knight leaves a stationary
label, so the same four centres can be used for every run. -/
def Labels (p : Position n) (a : Centres) : Prop :=
  a 0 = loc p.whiteKing ∧ (∀ s ∈ p.knights, ∃ i : Fin 3, a i.succ = loc s) ∧
    ∀ i, ∃ t : Square n, a i = loc t

def cloud (a : Centres) : Centres := fun i =>
  if i = 0 then scale (1/3) (vadd (a 1) (vadd (a 2) (a 3)))
  else vadd (scale (5/8) (a 0)) (scale (3/8) (a i))

def Shift (a b : Centres) : Prop :=
  ∃ i, (∀ j, j ≠ i → b j = a j) ∧
    gNorm (vsub (b i) (a i)) ≤ if i = 0 then 3/2 else 5/2

lemma king_length {s t : Square n} (h : kingStep s t) :
    gNorm (vsub (loc t) (loc s)) ≤ 3/2 := by
  have aux (a b : ℕ) (hab : dist a b ≤ 1) : |(b:ℚ) - a| ≤ 1 := by
    unfold dist at hab
    rw [abs_le]
    have h1 : (a:ℚ) ≤ b+1 := by exact_mod_cast (show a ≤ b+1 by omega)
    have h2 : (b:ℚ) ≤ a+1 := by exact_mod_cast (show b ≤ a+1 by omega)
    constructor <;> linarith
  have hx := aux _ _ h.2.1
  have hy := aux _ _ h.2.2
  dsimp [gNorm, vsub, loc]
  linarith [max_le hx hy, show
    min |(t.1.val:ℚ) - s.1.val| |(t.2.val:ℚ) - s.2.val| ≤ 1 by exact (min_le_left _ _).trans hx]

lemma knight_length {s t : Square n} (h : knightStep s t) :
    gNorm (vsub (loc t) (loc s)) ≤ 5/2 := by
  have aux (a b : ℕ) : |(b:ℚ) - a| = (dist a b : ℚ) := by
    unfold dist
    rcases le_total a b with h|h
    · rw [max_eq_right h,min_eq_left h,Nat.cast_sub h, abs_of_nonneg (sub_nonneg.mpr (by exact_mod_cast h))]
    · rw [max_eq_left h,min_eq_right h,Nat.cast_sub h, abs_of_nonpos (sub_nonpos.mpr (by exact_mod_cast h))]
      ring
  dsimp [gNorm,vsub,loc]
  rw [aux,aux]
  rcases h with ⟨hx,hy⟩|⟨hx,hy⟩ <;> norm_num [hx,hy]

lemma labels_move {p q : Position n} {a : Centres} (ha : Labels p a) (hw : whiteMove p q) :
    ∃ b, Labels q b ∧ Shift a b := by
  have keep (i : Fin 4) (s : Square n) (j : Fin 4) :
      ∃ t : Square n, Function.update a i (loc s) j = loc t := by
    by_cases he : j = i
    · exact ⟨s,by simp [he]⟩
    · rw [Function.update_of_ne he]
      exact ha.2.2 j
  rcases hw.2.2 with ⟨hk,he⟩|⟨hk,s,hs,t,_,_,_,hj,he⟩
  · refine ⟨Function.update a 0 (loc q.whiteKing), ⟨by simp, ?_, keep _ _⟩,
      0, fun j h => Function.update_of_ne h _ _, ?_⟩
    · intro s hs
      obtain ⟨i,hi⟩ := ha.2.1 s (he ▸ hs)
      exact ⟨i,by simpa using hi⟩
    · simpa [ha.1] using king_length hk
  · obtain ⟨i,hi⟩ := ha.2.1 s hs
    refine ⟨Function.update a i.succ (loc t), ⟨by rw [Function.update_of_ne (Ne.symm (Fin.succ_ne_zero i)),ha.1,hk], ?_, keep _ _⟩,
      i.succ, fun j h => Function.update_of_ne h _ _, ?_⟩
    · intro r hr
      rw [he,Finset.mem_insert,Finset.mem_erase] at hr
      rcases hr with rfl|⟨hne,hr⟩
      · exact ⟨i,by simp⟩
      obtain ⟨j,hj⟩ := ha.2.1 r hr
      have hji : j ≠ i := by
        rintro rfl
        have h := hj.symm.trans hi
        simp [loc,Prod.ext_iff] at h
        exact hne (Prod.ext (Fin.ext h.1) (Fin.ext h.2))
      exact ⟨j,by rw [Function.update_of_ne (by simpa using hji),hj]⟩
    · simpa [hi] using knight_length hj

set_option maxHeartbeats 1000000 in
lemma cloud_speed {a b : Centres} (h : Shift a b) (i : Fin 4) :
    gNorm (vsub (cloud b i) (cloud a i)) ≤ 15/16 := by
  obtain ⟨j,hj,hm⟩ := h
  have split : vsub (cloud b i) (cloud a i) =
      scale (if i = 0 then (if j = 0 then 0 else 1/3)
        else if j = 0 then 5/8 else if i = j then 3/8 else 0) (vsub (b j) (a j)) := by
    have hs (k : Fin 4) : b k = if k = j then b j else a k := by split <;> grind
    have e : b = fun k => if k = j then b j else a k := funext hs
    conv => lhs; rw [e]
    fin_cases j <;> fin_cases i <;>
      ext <;> simp +decide [cloud,scale,vadd,vsub] <;> ring
  rw [split,gNorm_scale]
  split_ifs at * <;> norm_num <;> linarith

end OMA.S_oeis_a227437

namespace OMA.S_oeis_a227437

variable {n : ℕ}

/-- Black to move, including the case of no legal Black reply. -/
def Forced (m : ℕ) (p : Position n) := ∀ q, blackMove p q → matesWithin m q

lemma white_turn {m : ℕ} {p : Position n} (h : matesWithin m p) :
    ∃ d < m, ∃ q, whiteMove p q ∧ Forced d q := by
  cases m with
  | zero => simp [matesWithin] at h
  | succ m =>
    obtain ⟨q,hw,hq⟩ := h
    refine ⟨m,lt_add_one _,q,hw,?_⟩
    rcases hq with hc | ⟨_,hf⟩
    · exact fun r hr => (hc.2 ⟨r,hr⟩).elim
    · exact hf

def Lost (n m : ℕ) (x : Pt) (C : Centres) : Prop :=
  ∃ (p : Position n) (a : Centres), p.legal ∧ Labels p a ∧ Forced m p ∧
    loc p.blackKing = x ∧ cloud a = C

def clearance (s : Square n) := edgeClear n s.1.val s.2.val

/-- Li's Proposition 4.1 in the contrapositive form needed for a forced mate. -/
def LocalRun : Prop :=
  ∀ {n m : ℕ} (p : Position n) (a : Centres) (u : Dir),
    p.legal → Labels p a → Forced m p →
    2 * 10^9 < clearance p.blackKing →
    (∀ i, Rc ≤ gNorm (vsub (loc p.blackKing) (cloud a i))) →
    ∃ y D, Tracks (loc p.blackKing) (cloud a) u y D ∧ ∃ j < m, Lost n j y D

lemma safe_start (run : LocalRun) (p : Position n) (a : Centres)
    (ha : Labels p a) (hO : 6 * (L3:ℤ) < clearance p.blackKing)
    (hc : ∀ i, (L3:ℚ) + 1 ≤ gNorm (vsub (loc p.blackKing) (cloud a i)))
    (m : ℕ) : ¬ matesWithin m p := by
  intro hw
  obtain ⟨d,_,q,hq,hf⟩ := white_turn hw
  obtain ⟨b,hb,hmove⟩ := labels_move ha hq
  apply descent (Lost n) (loc p.blackKing) _ (cloud b) _ d
    ⟨q,b,hq.1,hb,hf,congrArg loc hq.2.1,rfl⟩
  · rintro k x C u ⟨r,c,hr,hl,hk,rfl,rfl⟩ hx hs
    apply run r c u hr hl hk _ hs
    apply edgeClear_gt_twoH
    apply edgeClear_of_origin n _ _ _ _ hO
    simpa [loc] using hx
  · intro i
    have ht := gNorm_triangle (vsub (loc p.blackKing) (cloud b i)) (vsub (cloud b i) (cloud a i))
    rw [← vsub_triangle] at ht
    linarith [hc i,cloud_speed hmove i]

/-- Nine separated starting files suffice. Each white piece or centre
can exclude at most one of them. -/
lemma spare_file (a : Centres) :
    ∃ k : ℕ, 6*L3 < k ∧ k ≤ 40*L3 ∧
      (∀ i, (L3 : ℚ) + 1 ≤ |(k : ℚ) - (a i).1|) ∧
      (∀ i, (L3 : ℚ) + 1 ≤ |(k : ℚ) - (cloud a i).1|) := by
  let f (i : Fin 9) := 7*L3 + i.val * (4*L3)
  let g : Fin 4 ⊕ Fin 4 → ℚ := Sum.elim (fun i => (a i).1) (fun i => (cloud a i).1)
  have big := L3_gt_twoH
  have aux : ∃ i, ∀ j, (L3:ℚ) + 1 ≤ |(f i:ℚ) - g j| := by
    by_contra! h
    choose b hb using h
    have gap (i j : Fin 9) (hij : i < j) (h : b i = b j) : False := by
      have hi := (abs_lt.mp (hb i)).1
      rw [h] at hi
      have hj := (abs_lt.mp (hb j)).2
      have hd : f i + 4*L3 ≤ f j := by
        have hmul := Nat.mul_le_mul_right (4*L3) (show i.val + 1 ≤ j.val from hij)
        rw [Nat.add_mul, one_mul] at hmul
        unfold f
        omega
      have hd' : (f i:ℚ) + 4*L3 ≤ f j := by exact_mod_cast hd
      have hbig : (2:ℚ) ≤ L3 := by exact_mod_cast (show 2 ≤ L3 by omega)
      linarith
    have hinj : Function.Injective b := by
      intro i j h
      rcases lt_trichotomy i j with hlt|he|hgt
      · exact (gap i j hlt h).elim
      · exact he
      · exact (gap j i hgt h.symm).elim
    have := Fintype.card_le_of_injective b hinj
    simp at this
  obtain ⟨i,hi⟩ := aux
  refine ⟨f i, ?_, ?_, fun j => hi (.inl j), fun j => hi (.inr j)⟩
  · unfold f
    omega
  · have hmul := Nat.mul_le_mul_right (4*L3) (show i.val ≤ 8 by omega)
    unfold f
    omega

set_option maxHeartbeats 800000 in
theorem eventual_draw (run : LocalRun) : ∃ N : ℕ, ∀ n : ℕ, N ≤ n → ¬ GeneralWin n := by
  refine ⟨50*L3, ?_⟩
  rintro n hn ⟨_,w,S,hS,hw,hwin⟩
  obtain ⟨x,y,z,_,_,_,rfl⟩ := Finset.card_eq_three.mp hS
  let a : Centres := ![loc w,loc x,loc y,loc z]
  obtain ⟨k,lo,hi,ha,hc⟩ := spare_file a
  have big := L3_gt_twoH
  let s : Square n := (⟨k,by omega⟩,⟨k,by omega⟩)
  let p : Position n := ⟨w,s,{x,y,z}⟩
  have hl : Labels p a := by
    refine ⟨rfl,?_,?_⟩
    swap
    · intro i
      fin_cases i
      · exact ⟨w,rfl⟩
      · exact ⟨x,rfl⟩
      · exact ⟨y,rfl⟩
      · exact ⟨z,rfl⟩
    intro t ht
    simp only [p,Finset.mem_insert,Finset.mem_singleton] at ht
    rcases ht with rfl|rfl|rfl
    · exact ⟨0,rfl⟩
    · exact ⟨1,rfl⟩
    · exact ⟨2,rfl⟩
  have far (t : Square n) (i : Fin 4) (ht : a i = loc t) : 2 < dist t.1.val k := by
    have h := ha i
    rw [ht] at h
    change (L3:ℚ) + 1 ≤ |(k:ℚ) - t.1.val| at h
    have hbig : (3:ℚ) ≤ L3 := by exact_mod_cast (show 3 ≤ L3 by omega)
    by_contra! hle
    unfold dist at hle
    have h1 : (k:ℚ) ≤ t.1.val + 2 := by exact_mod_cast (show k ≤ t.1.val + 2 by omega)
    have h2 : (t.1.val:ℚ) ≤ k + 2 := by exact_mod_cast (show t.1.val ≤ k + 2 by omega)
    rcases le_total (0:ℚ) ((k:ℚ) - t.1.val) with h'|h'
    · rw [abs_of_nonneg h'] at h
      linarith
    · rw [abs_of_nonpos h'] at h
      linarith
  have fw : 2 < dist w.1.val s.1.val := far w 0 rfl
  have fn (t : Square n) (ht : t ∈ p.knights) : 2 < dist t.1.val s.1.val := by
    obtain ⟨i,hi⟩ := hl.2.1 t ht
    exact far t i.succ hi
  have hp : p.legal := by
    refine ⟨?_,?_,hw,?_,le_of_eq hS⟩
    · change w ≠ s
      rintro he
      rw [he] at fw
      simp [dist] at fw
    · exact fun h => (not_le_of_gt fw) (h.2.1.trans (by decide))
    · intro h
      have := fn s h
      simp [dist] at this
  have hncheck : ¬ p.blackInCheck := by
    rintro ⟨t,ht,h⟩
    have := fn t ht
    change knightStep t s at h
    unfold knightStep at h
    omega
  obtain ⟨m,hm⟩ := hwin s (by simp [Interior,s]; omega) hp hncheck
  apply safe_start run p a hl _ _ m hm
  · simp only [clearance,edgeClear,p,s,lt_min_iff]
    omega
  · intro i
    apply le_trans _ (chebyshev_le_gNorm (vsub (loc p.blackKing) (cloud a i)))
    exact le_trans (hc i) (le_max_left _ _)

end OMA.S_oeis_a227437

namespace OMA.S_oeis_a227437

open Relation

/-! Li §4, first and last contacts. The same decomposition bounds
each centre, each external piece, and backwards travel. The fast
credit includes a fixed allowance for each surviving local knight. -/

variable {S : Type} {R : S → S → Prop}

lemma last_block (C : S → Prop) {x y : S} (h : ReflTransGen R x y) :
    ReflTransGen (fun p q => R p q ∧ ¬ C p) x y ∨
    ∃ a b c, ReflTransGen (fun p q => R p q ∧ ¬ C p) x a ∧ C a ∧
      ReflTransGen R a b ∧ C b ∧ R b c ∧
      ReflTransGen (fun p q => R p q ∧ ¬ C p) c y := by
  induction h with
  | refl => exact .inl .refl
  | @tail b c h hbc ih =>
    by_cases hc : C b
    · right
      rcases ih with hfast|⟨a,u,v,ha,ca,hu,_,huv,hv⟩
      · exact ⟨b,b,c,hfast,hc,.refl,hc,hbc,.refl⟩
      · exact ⟨a,b,c,ha,ca,(hu.tail huv).trans (ReflTransGen.mono (r := fun p q => R p q ∧ ¬ C p) (fun _ _ e => e.1) _ _ hv),hc,hbc,.refl⟩
    · rcases ih with hfast|⟨a,u,v,ha,ca,hu,cu,huv,hv⟩
      · exact .inl (hfast.tail ⟨hbc,hc⟩)
      · exact .inr ⟨a,u,v,ha,ca,hu,cu,huv,hv.tail ⟨hbc,hc⟩⟩

lemma telescope (f : S → ℚ) (cost : S → S → ℚ)
    (zero : ∀ p, cost p p = 0)
    (tri : ∀ x y z, cost x z ≤ cost x y + cost y z)
    (one : ∀ x y, R x y → cost x y ≤ f y - f x)
    {x y : S} (h : ReflTransGen R x y) : cost x y ≤ f y - f x := by
  induction h with
  | refl => simp [zero]
  | @tail u v _ huv ih => linarith [one u v huv,tri x u v]

lemma travel (C : S → Prop) (F : S → ℚ) (cost : S → S → ℚ)
    (zero : ∀ p, cost p p = 0)
    (tri : ∀ x y z, cost x z ≤ cost x y + cost y z)
    (fb : ∀ p, 0 ≤ F p ∧ F p ≤ 220)
    (fast : ∀ p q, R p q → ¬C p → cost p q ≤ F p - F q)
    (step : ∀ p q, R p q → cost p q ≤ 4)
    (block : ∀ p q, ReflTransGen R p q → C p → C q → cost p q ≤ 2000)
    {x y : S} (h : ReflTransGen R x y) : cost x y ≤ 2500 := by
  have small (a b : S) (h : ReflTransGen (fun p q => R p q ∧ ¬C p) a b) :
      cost a b ≤ 220 := by
    have ht := telescope (R := fun p q => R p q ∧ ¬C p) (fun p => -F p) cost zero tri
      (fun p q hp => by linarith [fast p q hp.1 hp.2]) h
    linarith [(fb a).2,(fb b).1]
  rcases last_block C h with hf|⟨a,b,c,ha,ca,hab,cb,hbc,hc⟩
  · linarith [small _ _ hf]
  · linarith [small _ _ ha,block a b hab ca cb,step b c hbc,small _ _ hc,
      tri x a y,tri a b y,tri b c y]

def gap (x y : Pt) := gNorm (vsub y x)

lemma gap_self (x : Pt) : gap x x = 0 := by simp [gap,vsub_self,gNorm_zero]

lemma gap_tri (x y z : Pt) : gap x z ≤ gap x y + gap y z := by
  unfold gap
  rw [vsub_triangle x y z, add_comm]
  exact gNorm_triangle _ _

lemma gap_symm (x y : Pt) : gap x y = gap y x := gNorm_vsub_comm _ _

lemma gap_track (x y u : Pt) (A : ℚ) (hu : gNorm u = 1)
    (h : gap (vadd x (scale A u)) y ≤ 50) :
    gap x y ≤ |A| + 50 := by
  have e : gap x (vadd x (scale A u)) = |A| := by
    unfold gap
    rw [show vsub (vadd x (scale A u)) x = scale A u by simp [vsub,vadd],
      gNorm_scale, hu,mul_one]
  linarith [gap_tri x (vadd x (scale A u)) y]

end OMA.S_oeis_a227437

namespace OMA.S_oeis_a227437

abbrev Idx := Fin 4

structure Game (n : ℕ) where
  p : Position n
  rank : ℕ
  sq : Idx → Square n
  live : Idx → Prop
  legal : p.legal
  loss : Forced rank p
  king : sq 0 = p.whiteKing
  full : ∀ t ∈ p.knights, ∃ i, live i ∧ sq i = t
  real : ∀ i, live i → i ≠ 0 ∧ sq i ∈ p.knights
  uniq : ∀ i j, live i → live j → sq i = sq j → i = j

variable {n : ℕ}

def Game.atK (g : Game n) := loc g.p.blackKing
def Game.army (g : Game n) : Centres := fun i => loc (g.sq i)
def Game.centres (g : Game n) := cloud g.army

lemma Game.labels (g : Game n) : Labels g.p g.army := by
  refine ⟨congrArg loc g.king,?_,fun i => ⟨g.sq i,rfl⟩⟩
  intro s hs
  obtain ⟨i,hi,rfl⟩ := g.full s hs
  obtain ⟨j,rfl⟩ := Fin.exists_succ_eq_of_ne_zero (g.real i hi).1
  exact ⟨j,rfl⟩

lemma initGame {p : Position n} {a : Centres} {m : ℕ}
    (hp : p.legal) (ha : Labels p a) (hf : Forced m p) :
    ∃ g : Game n, g.p = p ∧ g.rank = m ∧ g.army = a := by
  classical
  choose s hs using ha.2.2
  have inj : Function.Injective (@loc n) := by
    intro x y he
    simp [loc,Prod.ext_iff] at he
    exact Prod.ext (Fin.ext he.1) (Fin.ext he.2)
  have hk := inj ((hs 0).symm.trans ha.1)
  have chooseSlot (t : Square n) (ht : t ∈ p.knights) : ∃ i : Idx, i ≠ 0 ∧ s i = t := by
    obtain ⟨i,hi⟩ := ha.2.1 t ht
    exact ⟨i.succ,Fin.succ_ne_zero _,inj ((hs _).symm.trans hi)⟩
  choose! slot hslot using chooseSlot
  let live (i : Idx) := s i ∈ p.knights ∧ slot (s i) = i
  have full : ∀ t ∈ p.knights, ∃ i, live i ∧ s i = t := by
    intro t ht
    have h := (hslot t ht).2
    exact ⟨slot t,⟨h.symm ▸ ht,congrArg slot h⟩,h⟩
  have real : ∀ i, live i → i ≠ 0 ∧ s i ∈ p.knights :=
    fun i hi => ⟨hi.2 ▸ (hslot _ hi.1).1,hi.1⟩
  have uniq : ∀ i j, live i → live j → s i = s j → i = j :=
    fun i j hi hj e => hi.2.symm.trans ((congrArg slot e).trans hj.2)
  exact ⟨⟨p,m,s,live,hp,hf,hk,full,real,uniq⟩,rfl,rfl,funext fun i => (hs i).symm⟩

def Game.Lands (g : Game n) (t : Square n) :=
  kingStep g.p.blackKing t ∧ 1 < max (dist (g.sq 0).1.val t.1.val) (dist (g.sq 0).2.val t.2.val) ∧
    ∀ i, g.live i → ¬knightStep (g.sq i) t

def Game.play (g : Game n) (t : Square n) : Position n :=
  ⟨g.p.whiteKing,t,g.p.knights.erase t⟩

lemma Game.move {g : Game n} {t : Square n} (h : g.Lands t) : blackMove g.p (g.play t) := by
  obtain ⟨hs,hw,hn⟩ := h
  rw [g.king] at hw
  refine ⟨⟨?_,?_,?_,Finset.notMem_erase _ _,(Finset.card_erase_le ..).trans g.legal.2.2.2.2⟩,
    rfl,hs,rfl,?_⟩
  · change g.p.whiteKing ≠ t
    intro he
    rw [he] at hw
    simp [dist] at hw
  · exact fun h => (not_le_of_gt hw) (max_le h.2.1 h.2.2)
  · exact fun h => g.legal.2.2.1 (Finset.mem_of_mem_erase h)
  · rintro ⟨s,hmem,hcheck⟩
    obtain ⟨i,hi,rfl⟩ := g.full s (Finset.mem_of_mem_erase hmem)
    exact hn i hi hcheck

structure Round (g h : Game n) (i : Idx) : Prop where
  less : h.rank < g.rank
  step : kingStep g.p.blackKing h.p.blackKing
  alive : ∀ j, h.live j ↔ g.live j ∧ g.sq j ≠ h.p.blackKing
  still : ∀ j, j ≠ i → h.sq j = g.sq j
  jump : if i = 0 then kingStep (g.sq i) (h.sq i)
    else h.live i ∧ knightStep (g.sq i) (h.sq i)

lemma respond (g : Game n) (t : Square n) (ht : g.Lands t) :
    ∃ h : Game n, h.p.blackKing = t ∧ ∃ i, Round g h i := by
  classical
  obtain ⟨d,hd,q,hw,hf⟩ := white_turn (g.loss _ (Game.move ht))
  have hb : q.blackKing = t := hw.2.1
  let L (j : Idx) := g.live j ∧ g.sq j ≠ t
  have keep (i : Idx) (hi : L i) : i ≠ 0 ∧ g.sq i ∈ (g.play t).knights :=
    ⟨(g.real i hi.1).1,Finset.mem_erase.mpr ⟨hi.2,(g.real i hi.1).2⟩⟩
  have cover (s : Square n) (hs : s ∈ (g.play t).knights) : ∃ i, L i ∧ g.sq i = s := by
    obtain ⟨hne,h⟩ := Finset.mem_erase.mp hs
    obtain ⟨i,hi,rfl⟩ := g.full _ h
    exact ⟨i,⟨hi,hne⟩,rfl⟩
  have build (i : Idx) (u : Square n)
      (hk : Function.update g.sq i u 0 = q.whiteKing)
      (fresh : u ∉ (g.play t).knights)
      (hc : ∀ s ∈ q.knights, ∃ j, L j ∧ Function.update g.sq i u j = s)
      (hr : ∀ j, L j → Function.update g.sq i u j ∈ q.knights)
      (hm : if i = 0 then kingStep (g.sq i) u else L i ∧ knightStep (g.sq i) u) :
      ∃ h : Game n, h.p.blackKing = t ∧ ∃ i, Round g h i := by
    have hu : ∀ j k, L j → L k → Function.update g.sq i u j = Function.update g.sq i u k →
        j = k := by
      intro j k hj hk' he
      by_cases hji : j = i <;> by_cases hki : k = i
      · exact hji.trans hki.symm
      · rw [hji,Function.update_self,Function.update_of_ne hki] at he
        exact (fresh (he.symm ▸ (keep k hk').2)).elim
      · rw [hki,Function.update_self,Function.update_of_ne hji] at he
        exact (fresh (he ▸ (keep j hj).2)).elim
      · rw [Function.update_of_ne hji,Function.update_of_ne hki] at he
        exact g.uniq j k hj.1 hk'.1 he
    refine ⟨⟨q,d,Function.update g.sq i u,L,hw.1,hf,hk,hc,
      fun j hj => ⟨(keep j hj).1,hr j hj⟩,hu⟩,hb,i,
      ⟨hd,?_,?_,fun j hj => Function.update_of_ne hj _ _,?_⟩⟩
    · change kingStep _ q.blackKing
      rw [hb]; exact ht.1
    · intro j
      change L j ↔ _ ∧ _ ≠ q.blackKing
      rw [hb]
    · simpa only [Function.update_self] using hm
  rcases hw.2.2 with ⟨hk,he⟩|⟨hk,s,hs,u,hu,_,_,hj,he⟩
  · apply build 0 q.whiteKing (by simp) (he ▸ hw.1.2.2.1)
    · intro s hs
      obtain ⟨j,hj,h⟩ := cover s (he ▸ hs)
      exact ⟨j,hj,by rw [Function.update_of_ne (keep _ hj).1,h]⟩
    · intro j hj
      rw [Function.update_of_ne (keep _ hj).1,he]
      exact (keep _ hj).2
    · simp [g.king]; exact hk
  · obtain ⟨i,hi,rfl⟩ := cover s hs
    have hi0 := (keep _ hi).1
    apply build i u (by rw [Function.update_of_ne (Ne.symm hi0),hk,g.king]; rfl) hu
    · intro s hs
      rw [he,Finset.mem_insert,Finset.mem_erase] at hs
      rcases hs with rfl|⟨hne,hs⟩
      · exact ⟨i,hi,by simp⟩
      obtain ⟨j,hj,rfl⟩ := cover s hs
      exact ⟨j,hj,Function.update_of_ne (fun e => hne (congrArg g.sq e)) _ _⟩
    · intro j h
      rw [he,Finset.mem_insert,Finset.mem_erase]
      by_cases e : j = i
      · simp [e]
      rw [Function.update_of_ne e]
      exact .inr ⟨fun he => e (g.uniq _ _ h.1 hi.1 he),(keep _ h).2⟩
    · rw [if_neg hi0]
      exact ⟨hi,hj⟩

end OMA.S_oeis_a227437

/-! Packed comparisons for Li's finite strip inequalities. Only natural
number arithmetic is evaluated by the kernel. Lane i occupies bits
16i through 16i+15. The low two bits absorb carry from neighbouring
lanes, so testing the high bit is a signed comparison of credits. -/

namespace OMA.S_oeis_a227437.Lanes

def lane (x i : Nat) := (x >>> (16*i)) % 65536
def hit (x i : Nat) : Prop := x.testBit (16*i+15) = true

theorem hit_iff (x i : Nat) : hit x i ↔ 32768 ≤ lane x i := by
  unfold hit lane
  rw [← Nat.testBit_shiftRight, Nat.testBit_eq_decide_div_mod_eq, decide_eq_true_eq]
  change (x >>> (16*i)) / 32768 % 2 = 1 ↔ _
  omega

def copies (n v : Nat) := (((1:Nat) <<< (16*n))-1)/65535*v

theorem copies_succ (n v : Nat) : copies (n+1) v = v + 65536 * copies n v := by
  unfold copies
  rw [Nat.shiftLeft_eq, Nat.shiftLeft_eq, Nat.mul_add,Nat.mul_one,Nat.pow_add]
  have h : ∀ m : Nat, 0 < m → (m*65536-1)/65535 = 1+65536*((m-1)/65535) →
      (m*65536-1)/65535*v = v+65536*((m-1)/65535*v) := by
    intro m _ he
    rw [he,Nat.add_mul,Nat.one_mul,Nat.mul_assoc]
  simp only [Nat.one_mul]
  apply h (2^(16*n)) (Nat.two_pow_pos _)
  suffices hd : 65535 ∣ 2^(16*n)-1 by
    obtain ⟨k,hk⟩ := hd
    have := Nat.two_pow_pos (16*n)
    omega
  induction n with
  | zero => exact ⟨0,rfl⟩
  | succ n ih =>
    obtain ⟨k,hk⟩ := ih
    refine ⟨65536*k+1,?_⟩
    rw [Nat.mul_add,Nat.mul_one,Nat.pow_add]
    have := Nat.two_pow_pos (16*n)
    omega

theorem lane_copies {n v i : Nat} (hi : i < n) (hv : v < 65536) :
    lane (copies n v) i = v := by
  induction i generalizing n with
  | zero =>
    cases n with
    | zero => omega
    | succ n => rw [copies_succ]; simp [lane,Nat.mod_eq_of_lt hv]
  | succ i ih =>
    cases n with
    | zero => omega
    | succ n =>
      rw [copies_succ]
      unfold lane
      rw [show 16*(i+1) = 16 + 16*i by omega, Nat.shiftRight_add,
          Nat.shiftRight_eq_div_pow (v + _) 16]
      rw [show (v + 65536 * copies n v) / 2 ^ 16 = copies n v by omega]
      exact ih (by omega)

theorem carry (a b i : Nat) : ∃ c ≤ 1,
    ((a+b) >>> (16*i)) = (a >>> (16*i)) + (b >>> (16*i)) + c := by
  simp only [Nat.shiftRight_eq_div_pow]
  rw [Nat.add_div (Nat.two_pow_pos _)]
  split
  · exact ⟨1,by decide,rfl⟩
  · exact ⟨0,by decide,rfl⟩

def compareAt (n a b : Nat) (cost : Int) :=
  a + copies n (32769-4*cost).toNat - b

def value (a i : Nat) : Int := ↑(lane a i / 4)

def fits (a i : Nat) : Prop := lane a i < 16384 ∧ lane a i % 4 = 0

theorem compare_sound {n a b i : Nat} {cost : Int}
    (hi : i < n) (ha : fits a i) (hb : fits b i) (hc : -1000 ≤ cost ∧ cost ≤ 1000)
    (h : hit (compareAt n a b cost) i) :
    cost + value b i ≤ value a i := by
  let t := copies n (32769-4*cost).toNat
  have ht : lane t i = (32769-4*cost).toNat := lane_copies hi (by omega)
  rw [hit_iff] at h
  change 32768 ≤ lane (a+t-b) i at h
  have hle : b ≤ a+t := by
    apply Nat.le_of_not_gt
    intro hn
    rw [Nat.sub_eq_zero_of_le (by omega : a+t ≤ b)] at h
    simp [lane] at h
  obtain ⟨c,hc',he⟩ := carry a t i
  obtain ⟨d,hd,hf⟩ := carry (a+t-b) b i
  rw [Nat.sub_add_cancel hle,he] at hf
  unfold fits lane at ha hb
  unfold value lane
  unfold lane at ht h
  omega

end OMA.S_oeis_a227437.Lanes

namespace OMA.S_oeis_a227437.Lanes

def mask (n : Nat) := ((1:Nat) <<< n) - 1

@[simp] theorem hit_and (a b i : Nat) : hit (a &&& b) i ↔ hit a i ∧ hit b i := by
  simp [hit]

@[simp] theorem hit_or (a b i : Nat) : hit (a ||| b) i ↔ hit a i ∨ hit b i := by
  simp [hit]

def diff (a b : Nat) := a ^^^ (a &&& b)

@[simp] theorem hit_diff (a b i : Nat) : hit (diff a b) i ↔ hit a i ∧ ¬ hit b i := by
  unfold diff hit
  rw [Nat.testBit_xor,Nat.testBit_and]
  cases a.testBit (16*i+15) <;> cases b.testBit (16*i+15) <;> decide

theorem hit_mask (n i : Nat) : hit (mask (16*n)) i ↔ i < n := by
  simp [hit,mask,Nat.shiftLeft_eq]
  omega

theorem hit_mono {a b i : Nat} (h : a &&& b = a) (ha : hit a i) : hit b i :=
  ((hit_and a b i).mp (h.symm ▸ ha : hit (a &&& b) i)).2

theorem hit_single (a i : Nat) : hit ((1:Nat) <<< (16*a+15)) i ↔ i = a := by
  simp [hit,Nat.shiftLeft_eq,Nat.testBit_two_pow]
  omega

def translate (x : Nat) (d : Int) :=
  (x <<< (16*(-d).toNat)) >>> (16*d.toNat)

theorem bit_translate {i j : Nat} {d : Int} (h : (i:Int) + d = j) (x k : Nat) :
    (translate x d).testBit (16*i+k) = x.testBit (16*j+k) := by
  rw [translate,Nat.testBit_shiftRight,Nat.testBit_shiftLeft,decide_eq_true (by omega),
      Bool.true_and,show 16*d.toNat+(16*i+k)-16*(-d).toNat = 16*j+k by omega]

theorem lane_bits {x y i j : Nat} (h : ∀ k < 16,
    x.testBit (16*i+k) = y.testBit (16*j+k)) : lane x i = lane y j := by
  unfold lane
  apply Nat.eq_of_testBit_eq
  intro k
  change ((x >>> (16*i)) % 2^16).testBit k = ((y >>> (16*j)) % 2^16).testBit k
  rw [Nat.testBit_mod_two_pow,Nat.testBit_mod_two_pow,Nat.testBit_shiftRight,Nat.testBit_shiftRight]
  by_cases hk : k < 16
  · rw [h k hk]
  · simp [hk]

theorem lane_translate {i j : Nat} {d : Int} (h : (i:Int) + d = j) (x : Nat) :
    lane (translate x d) i = lane x j :=
  lane_bits fun k _ => bit_translate h x k

theorem lane_and (a b i : Nat) : lane (a &&& b) i = lane a i &&& lane b i := by
  unfold lane
  rw [Nat.shiftRight_and_distrib]
  exact Nat.and_mod_two_pow (n := 16)

def clean (n a : Nat) := a &&& copies n 16380

theorem fits_clean {n i : Nat} (a : Nat) (hi : i < n) : fits (clean n a) i := by
  unfold fits clean
  rw [lane_and,lane_copies hi (by decide)]
  constructor
  · exact Nat.lt_of_le_of_lt Nat.and_le_right (by decide)
  · change (_ % 2^2) = 0
    rw [Nat.and_mod_two_pow]
    exact Nat.and_zero _

/-- Double the number of copies at each level. Truncation before
duplication makes the read lemma independent of the source's size. -/
def tile (w x : Nat) : Nat → Nat
  | 0 => x &&& mask (16*w)
  | k+1 =>
    let y := tile w x k
    y ||| (y <<< (16*(2^k*w)))

theorem mask_bit (n i : Nat) : (mask n).testBit i = decide (i < n) := by
  simp [mask,Nat.shiftLeft_eq]

theorem tile_end (w x k i : Nat) (h : 16*(2^k*w) ≤ i) :
    (tile w x k).testBit i = false := by
  induction k generalizing i with
  | zero =>
    simp only [Nat.pow_zero,Nat.one_mul] at h
    simp [tile,mask_bit, Nat.not_lt.mpr h]
  | succ k ih =>
    rw [Nat.pow_succ,Nat.mul_right_comm (2^k) 2 w] at h
    rw [tile,Nat.testBit_or,Nat.testBit_shiftLeft,ih i (by omega),ih _ (by omega)]
    simp

theorem tile_bit (w x k j i : Nat) (hj : j < 2^k) (hi : i < 16*w) :
    (tile w x k).testBit (16*(j*w)+i) = x.testBit i := by
  induction k generalizing j with
  | zero =>
    have : j = 0 := by omega
    simp [tile,this,mask_bit,hi]
  | succ k ih =>
    rw [tile,Nat.testBit_or,Nat.testBit_shiftLeft]
    by_cases h : j < 2^k
    · have hw := Nat.mul_le_mul_right w h
      rw [Nat.succ_mul] at hw
      rw [ih _ h,decide_eq_false (by omega)]
      simp
    · have hw := Nat.mul_le_mul_right w (Nat.le_of_not_gt h)
      rw [tile_end _ _ _ _ (by omega),decide_eq_true (by omega),Bool.true_and,Bool.false_or,
          show 16*(j*w)+i-16*(2^k*w) = 16*((j-2^k)*w)+i by rw [Nat.sub_mul]; omega]
      rw [Nat.pow_succ] at hj
      exact ih _ (by omega)

theorem tile_hit (w x k j i : Nat) (hj : j < 2^k) (hi : i < w) :
    hit (tile w x k) (j*w+i) ↔ hit x i := by
  unfold hit
  rw [Nat.mul_add,Nat.add_assoc,tile_bit _ _ _ _ _ hj (by omega)]

end OMA.S_oeis_a227437.Lanes

namespace OMA.S_oeis_a227437.Lanes

abbrev Z := Int × Int

def box (r : Int) (p : Z) : Prop :=
  -r ≤ p.1 ∧ p.1 ≤ r ∧ -r ≤ p.2 ∧ p.2 ≤ r

def flat (p : Z) : Int := 37*p.1 + p.2
def cell (p : Z) := (684 + flat p).toNat
def addr (a b : Z) := cell b * 1369 + cell a
def size := 1874161
def top := copies size 32768

variable {a b : Z}

theorem cell_info (h : box 18 a) : (cell a : Int) = 684 + flat a ∧ cell a < 1369 := by
  unfold cell flat
  unfold box at h
  omega

theorem addr_lt (ha : box 18 a) (hb : box 18 b) : addr a b < size := by
  have := cell_info ha
  have := cell_info hb
  unfold addr size
  omega

theorem top_hit {i : Nat} (hi : i < size) : hit top i := by
  rw [hit_iff,top,lane_copies hi (by decide)]
  all_goals exact Nat.le_refl _

theorem inj (ha : box 18 a) (hb : box 18 b) : cell a = cell b ↔ a = b := by
  have h := cell_info ha
  have g := cell_info hb
  unfold box at ha hb
  unfold flat at h g
  constructor
  · intro he
    apply Prod.ext <;> omega
  · intro he; rw [he]

def loBit (p : Z) := tile 1369 (1 <<< (16*cell p+15)) 11
def hiBit (p : Z) := (mask (16*1369)) <<< (16*(cell p*1369))
def atPiece (p : Z) := loBit p ||| hiBit p

theorem atPiece_hit (ha : box 18 a) (hb : box 18 b) {p : Z} (hp : box 18 p) :
    hit (atPiece p) (addr a b) ↔ a = p ∨ b = p := by
  have h := (cell_info ha).2
  have g := (cell_info hb).2
  rw [atPiece,hit_or,loBit,addr,tile_hit _ _ _ _ _ (by omega) h,hit_single,inj ha hp,← inj hb hp]
  apply or_congr Iff.rfl
  unfold hiBit hit
  rw [Nat.testBit_shiftLeft,mask_bit,Bool.and_eq_true,decide_eq_true_eq,decide_eq_true_eq]
  omega

def same := tile 1370 32768 11

theorem same_hit (ha : box 18 a) (hb : box 18 b) :
    hit same (addr a b) ↔ a = b := by
  have h := (cell_info ha).2
  have g := (cell_info hb).2
  rw [← inj ha hb,same,addr]
  by_cases he : cell b ≤ cell a
  · rw [show cell b*1369+cell a = cell b*1370 + (cell a-cell b) by omega,
        tile_hit _ _ _ _ _ (by omega) (by omega)]
    change hit (1 <<< (16*0+15)) _ ↔ _
    rw [hit_single]
    omega
  · rw [show cell b*1369+cell a = (cell b-1)*1370 + (1370+cell a-cell b) by omega,
        tile_hit _ _ _ _ _ (by omega) (by omega)]
    change hit (1 <<< (16*0+15)) _ ↔ _
    rw [hit_single]
    omega

def zone (w k r : Nat) :=
  tile (37*w) (diff (mask (16*((19+r)*w))) (mask (16*((18-r)*w)))) k

def low (r : Nat) := zone 1 16 r &&& zone 37 11 r
def high (r : Nat) := zone 1369 6 r &&& zone 50653 0 r
def both (r : Nat) := low r &&& high r

theorem zone_hit {w k r j i : Nat} (hj : j < 2^k) (hi : i < 37*w) :
    hit (zone w k r) (j*(37*w)+i) ↔ (18-r)*w ≤ i ∧ i < (19+r)*w := by
  rw [zone,tile_hit _ _ _ _ _ hj hi,hit_diff,hit_mask,hit_mask]
  omega

theorem low_hit (ha : box 18 a) (hb : box 18 b) {r : Nat} (hr : r ≤ 18) :
    hit (low r) (addr a b) ↔ box r a := by
  have h := cell_info ha
  have g := cell_info hb
  unfold box at ha
  unfold flat at h
  rw [low,hit_and]
  conv => lhs; lhs; rw [show addr a b = (cell b*37+(18+a.1).toNat)*(37*1)+(18+a.2).toNat by
    unfold addr; omega]
  rw [zone_hit (by omega) (by omega),addr,zone_hit (by omega) (by omega)]
  unfold box
  omega

theorem high_hit (ha : box 18 a) (hb : box 18 b) {r : Nat} (hr : r ≤ 18) :
    hit (high r) (addr a b) ↔ box r b := by
  have h := cell_info ha
  have g := cell_info hb
  unfold box at hb
  unfold flat at g
  rw [high,hit_and]
  conv => lhs; lhs; rw [show addr a b =
    (18+b.1).toNat*(37*1369)+((18+b.2).toNat*1369+cell a) by unfold addr; omega]
  rw [zone_hit (by omega) (by omega)]
  conv => lhs; rhs; rw [show addr a b = 0*(37*50653)+addr a b by simp]
  rw [zone_hit (by decide) (by unfold addr; omega)]
  unfold box addr
  omega

theorem both_hit (ha : box 18 a) (hb : box 18 b) {r : Nat} (hr : r ≤ 18) :
    hit (both r) (addr a b) ↔ box r a ∧ box r b := by
  rw [both,hit_and,low_hit ha hb hr,high_hit ha hb hr]

end OMA.S_oeis_a227437.Lanes

namespace OMA.S_oeis_a227437.Lanes

def kings : List Z := [(1,1),(0,1),(-1,1),(1,0),(-1,0),(1,-1),(0,-1),(-1,-1)]
def jumps : List Z := [(1,2),(-1,2),(2,1),(-2,1),(2,-1),(-2,-1),(1,-2),(-1,-2)]
def plus (a b : Z) : Z := (a.1+b.1,a.2+b.2)
def sub (a b : Z) : Z := (a.1-b.1,a.2-b.2)

def unionM (f : Z → Nat) : List Z → Nat
  | [] => 0
  | m::ms => f m ||| unionM f ms

def interM (f : Z → Nat) : List Z → Nat
  | [] => top
  | m::ms => f m &&& interM f ms

def endZ (diag : Bool) : Int := if diag then 14 else 17
def advance (diag : Bool) (z : Int) (m : Z) :=
  z + m.1 - (if diag then m.2 else 0)

def allowed (diag : Bool) (z : Int) : Prop := 0 ≤ z ∧ z ≤ endZ diag

def regular (v : Nat) := diff top (v <<< 2)

def price (diag : Bool) (m j : Z) : Int :=
  if diag then
    151 - 143*(m.1+m.2) - (if j = (0,0) then 0 else 50*(3-j.1-j.2))
  else
    17 - 23*m.2 - (if j = (0,0) then 0 else 8*(2-j.2))

def charge (diag : Bool) (m : Z) := if diag then 32-24*(m.1+m.2) else 1-m.2

def testPay (diag : Bool) (v w : Nat) (m j : Z) :=
  let w := w &&& mask (16*size)
  regular w &&& compareAt size v w (price diag m j) &&&
    (both 14 ||| compareAt size v w (charge diag m))

def allPay (diag : Bool) (v w : Nat) (m : Z) :=
  let next := translate w (-(flat m + 1369*flat m))
  testPay diag v next m (0,0) &&&
    interM (fun j => testPay diag v (translate w (flat j - (flat m + 1369*flat m))) m j &&&
      testPay diag v (translate w (1369*flat j - (flat m + 1369*flat m))) m j) jumps

abbrev Data := Int → Nat
def table (T : Data) (z : Int) := clean size (T z)

def moveMask (diag : Bool) (T : Data) (z : Int) (m : Z) :=
  let z' := advance diag z m
  if z' < 0 ∨ endZ diag < z' then 0
  else diff top (unionM (fun j => atPiece (plus m j)) jumps) &&&
    ((if diag then decide (0 < m.1+m.2) else decide (1 = m.2)) |> fun quick =>
      (if quick then top else both 14) &&&
      (atPiece m ||| allPay diag (table T z) (table T z') m))

def domain (v : Nat) :=
  diff (both 15 &&& regular v) (atPiece (0,0) ||| (same &&& both 14))

def check (diag : Bool) (T : Data) (z : Int) : Bool :=
  let src := domain (table T z)
  (src &&& unionM (moveMask diag T z) kings) == src

end OMA.S_oeis_a227437.Lanes

namespace OMA.S_oeis_a227437.Lanes

/-! The packed input is untrusted. This decoder only constructs a
candidate. Soundness is independent of how the numbers were obtained. -/

def combine (a b : Nat × Nat) : Nat × Nat :=
  if a.1 < b.1 then (a.1, a.2 ||| (b.2 <<< (16*(b.1-a.1))))
  else (b.1,b.2 ||| (a.2 <<< (16*(a.1-b.1))))

def unpack (idx : Nat → Nat) (bits : Nat) : Nat → Nat → Nat → Nat × Nat
  | 0, _, s => (idx (s &&& 1048575), ((s >>> 20) &&& 2047)*4 + (if ((s >>> 20) &&& 2047) == 2047 then 8192 else 0))
  | k+1, n, s =>
    if n ≤ 1 then unpack idx bits 0 1 s
    else combine (unpack idx bits k (n/2) s)
      (unpack idx bits k (n-n/2) (s >>> (bits*(n/2))))

def put (idx : Nat → Nat) (n s : Nat) :=
  let p := unpack idx 31 12 n s
  p.2 <<< (16*p.1)

def pointIdx (d r : Bool) (u : Nat) :=
  let x := u % 32
  let y := (u >>> 5) % 32
  if r then
    if d then 37*(y+3)+(x+3) else 37*(33-x)+(y+3)
  else 37*(x+3)+(y+3)

def pairs (d r : Bool) (n s : Nat) :=
  let f := pointIdx d r
  put (fun u => f u + 1369*f (u >>> 10)) n s |||
  put (fun u => f (u >>> 10) + 1369*f u) n s

end OMA.S_oeis_a227437.Lanes

namespace OMA.S_oeis_a227437.Lanes

theorem union_hit (f : Z → Nat) (ms : List Z) (i : Nat) :
    hit (unionM f ms) i ↔ ∃ j ∈ ms, hit (f j) i := by
  induction ms with
  | nil => simp [unionM,hit]
  | cons m ms ih => simp [unionM,ih]

theorem inter_hit {f : Z → Nat} {ms : List Z} {i : Nat} (h : hit (interM f ms) i) :
    ∀ j ∈ ms, hit (f j) i := by
  induction ms with
  | nil => simp
  | cons m ms ih =>
    rw [interM,hit_and] at h
    intro j hj
    rcases List.mem_cons.mp hj with rfl | hm
    · exact h.1
    · exact ih h.2 _ hm

theorem reg_iff {v i : Nat} (hi : i < size) (hf : fits v i) :
    hit (regular v) i ↔ value v i < 2048 := by
  rw [regular,hit_diff,and_iff_right (top_hit hi)]
  unfold hit value
  rw [Nat.testBit_shiftLeft,decide_eq_true (by omega),Bool.true_and,
    show 16*i+15-2 = 16*i+13 by omega,← Nat.testBit_shiftRight,
    Nat.testBit_eq_decide_div_mod_eq,decide_eq_true_eq]
  unfold fits lane at hf
  unfold lane
  change ¬(v >>> (16*i))/8192 % 2 = 1 ↔ _
  omega

theorem king_small {m : Z} (h : m ∈ kings) : box 1 m := by
  simp [kings] at h
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> unfold box <;> decide

theorem jump_small {m : Z} (h : m ∈ jumps) : box 2 m := by
  simp [jumps] at h
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> unfold box <;> decide

def pot (T : Data) (z : Int) (a b : Z) := value (table T z) (addr a b)

def Pay (d : Bool) (T : Data) (z : Int) (a b m j p q : Z) : Prop :=
  let v := pot T z a b
  let w := pot T (advance d z m) p q
  w < 2048 ∧ price d m j + w ≤ v ∧
    (¬(box 14 a ∧ box 14 b) → charge d m + w ≤ v)

def Works (d : Bool) (T : Data) (z : Int) (a b m : Z) : Prop :=
  allowed d (advance d z m) ∧
  (∀ j ∈ jumps, a ≠ plus m j ∧ b ≠ plus m j) ∧
  (¬(box 14 a ∧ box 14 b) → if d then 0 < m.1+m.2 else 1 = m.2) ∧
  (a = m ∨ b = m ∨
    (Pay d T z a b m (0,0) (sub a m) (sub b m) ∧
    ∀ j ∈ jumps,
      Pay d T z a b m j (plus (sub a m) j) (sub b m) ∧
      Pay d T z a b m j (sub a m) (plus (sub b m) j)))

variable {a b m j p q : Z} {z : Int} {T : Data} {d : Bool}

theorem pay_hit (ha : box 18 a) (hb : box 18 b) (hp : box 18 p) (hq : box 18 q)
    (hm : box 1 m) (hj : box 2 j) {δ : Int}
    (he : flat a + 1369*flat b + δ = flat p + 1369*flat q)
    (h : hit (testPay d (table T z) (translate (table T (advance d z m)) δ) m j) (addr a b)) :
    Pay d T z a b m j p q := by
  have hi := addr_lt ha hb
  have ht : (addr a b:Int) + δ = addr p q := by
    unfold addr
    have := cell_info ha
    have := cell_info hb
    have := cell_info hp
    have := cell_info hq
    omega
  have hv := fits_clean (T z) hi
  have hw := fits_clean (T (advance d z m)) (addr_lt hp hq)
  have hw' : fits (translate (table T (advance d z m)) δ) (addr a b) := by
    unfold fits
    rw [lane_translate ht]
    exact hw
  let w := translate (table T (advance d z m)) δ
  have trunc : lane (w &&& mask (16*size)) (addr a b) = lane w (addr a b) := by
    apply lane_bits
    intro k hk
    rw [Nat.testBit_and, mask_bit, decide_eq_true (by omega),Bool.and_true]
  have hw2 : fits (w &&& mask (16*size)) (addr a b) := by
    unfold fits
    rw [trunc]
    exact hw'
  unfold testPay at h
  rw [hit_and,hit_and,reg_iff hi hw2,hit_or,both_hit ha hb (by decide)] at h
  have hc : -1000 ≤ price d m j ∧ price d m j ≤ 1000 := by
    unfold box at hm hj
    unfold price
    split <;> split <;> omega
  have hf : -1000 ≤ charge d m ∧ charge d m ≤ 1000 := by
    unfold box at hm
    unfold charge
    split <;> omega
  have h1 := compare_sound hi hv hw2 hc h.1.2
  have h2 := h.1.1
  unfold Pay pot value
  unfold value at h1 h2
  rw [trunc] at h1 h2
  unfold w at h1 h2
  rw [lane_translate ht] at h1 h2
  refine ⟨h2,h1,fun hn => ?_⟩
  have h3 := compare_sound hi hv hw2 hf (h.2.resolve_left hn)
  unfold value at h3
  rw [trunc] at h3
  unfold w at h3
  rw [lane_translate ht] at h3
  exact h3

theorem after_small (ha : box 15 a) (hm : box 1 m) (hj : box 2 j) :
    box 18 (plus (sub a m) j) := by
  unfold box at *
  simp only [plus,sub]
  omega

theorem play_sound (ha : box 15 a) (hb : box 15 b)
    (hm : m ∈ kings) (h : hit (moveMask d T z m) (addr a b)) : Works d T z a b m := by
  have ha' : box 18 a := by unfold box at *; omega
  have hb' : box 18 b := by unfold box at *; omega
  have km := king_small hm
  have km' : box 18 m := by unfold box at *; omega
  unfold moveMask at h
  dsimp only at h
  split at h
  · simp [hit] at h
  simp only [hit_and,hit_diff,hit_or,union_hit,atPiece_hit ha' hb' km'] at h
  refine ⟨by unfold allowed; omega, ?_, ?_, ?_⟩
  · intro j hj
    have hj' := jump_small hj
    have hq : box 18 (plus m j) := by
      unfold box at *
      simp only [plus]
      omega
    have hn : ¬hit (atPiece (plus m j)) (addr a b) := fun ht => h.1.2 ⟨j,hj,ht⟩
    rw [atPiece_hit ha' hb' hq,not_or] at hn
    exact hn
  · intro hn
    have fast := h.2.1
    have hh := mt (both_hit ha' hb' (r := 14) (by decide)).mp hn
    cases d <;> simp only [Bool.false_eq_true,↓reduceIte] at fast ⊢ <;>
      split at fast <;> simp_all only [decide_eq_true_eq] <;> contradiction
  · rcases h.2.2 with (hc|hc)|hp
    · exact .inl hc
    · exact .inr (.inl hc)
    right; right
    unfold allPay at hp
    rw [hit_and] at hp
    have pa : box 18 (sub a m) := by unfold box at *; simp only [sub]; omega
    have pb : box 18 (sub b m) := by unfold box at *; simp only [sub]; omega
    constructor
    · exact pay_hit ha' hb' pa pb km (by unfold box; decide)
        (by simp only [flat,sub]; omega) hp.1
    · intro j hj
      have h' := (hit_and ..).mp (inter_hit hp.2 j hj)
      have kj := jump_small hj
      exact ⟨pay_hit ha' hb' (after_small ha km kj) pb km kj
        (by simp only [flat,plus,sub]; omega) h'.1,
        pay_hit ha' hb' pa (after_small hb km kj) km kj
        (by simp only [flat,plus,sub]; omega) h'.2⟩

theorem check_sound (hc : check d T z = true)
    (ha : box 15 a) (hb : box 15 b) (ha0 : a ≠ (0,0)) (hb0 : b ≠ (0,0))
    (hne : box 14 a → box 14 b → a ≠ b) (hv : pot T z a b < 2048) :
    ∃ m ∈ kings, Works d T z a b m := by
  have ha' : box 18 a := by unfold box at *; omega
  have hb' : box 18 b := by unfold box at *; omega
  have hi := addr_lt ha' hb'
  have hd : hit (domain (table T z)) (addr a b) := by
    rw [domain,hit_diff,hit_and,both_hit ha' hb' (by decide),
        reg_iff hi (v := table T z) (fits_clean (T z) hi),hit_or,atPiece_hit ha' hb' (by unfold box; decide),
        hit_and,same_hit ha' hb',both_hit ha' hb' (by decide)]
    exact ⟨⟨⟨ha,hb⟩,hv⟩,fun h => h.elim (fun h => h.elim ha0 hb0)
      (fun h => hne h.2.1 h.2.2 h.1)⟩
  have hh := hit_mono (eq_of_beq hc) hd
  obtain ⟨m,hm,hp⟩ := (union_hit ..).mp hh
  exact ⟨m,hm,play_sound ha hb hm hp⟩

end OMA.S_oeis_a227437.Lanes

namespace OMA.S_oeis_a227437.Lanes

/-! The six outer cells on either side of each axis have the same
value as the boundary. This lets a single move and reply use ordinary
linear index shifts, even when an offset starts outside the checked box. -/
def seam (w k : Nat) := tile (37*w)
  (mask (16*(6*w)) ||| (mask (16*(6*w)) <<< (16*(30*w)))) k

def stable (x w k : Nat) := (x &&& seam w k) == ((x >>> (16*w)) &&& seam w k)

def padded (x : Nat) :=
  stable x 1 16 && stable x 37 11 && stable x 1369 6 && stable x 50653 0

theorem seam_step {x w k j i : Nat} (hs : stable x w k = true)
    (hj : j < 2^k) (hi : i < 6*w ∨ 30*w ≤ i ∧ i < 36*w) :
    lane x (j*(37*w)+i) = lane x (j*(37*w)+(i+w)) := by
  apply lane_bits
  intro l hl
  have on : (seam w k).testBit (16*(j*(37*w)+i)+l) = true := by
    rw [seam,Nat.mul_add 16 (j*_ ), Nat.add_assoc,tile_bit _ _ _ _ _ hj (by omega),
      Nat.testBit_or,Nat.testBit_shiftLeft,mask_bit,mask_bit,
      Bool.or_eq_true,Bool.and_eq_true,decide_eq_true_eq,decide_eq_true_eq,decide_eq_true_eq]
    omega
  have h := congrArg (fun t : Nat => t.testBit (16*(j*(37*w)+i)+l)) (eq_of_beq hs)
  simp only [Nat.testBit_and,on,Bool.and_true,Nat.testBit_shiftRight] at h
  rw [h]
  congr 1
  omega

def crop (t : Int) := max (-12) (min 12 t)
def short (p : Z) : Z := (crop p.1,crop p.2)

theorem strip_lane {x w k j r : Nat} (hs : stable x w k = true) (hj : j < 2^k)
    (hr : r < w) {c : Int} (hc : -18 ≤ c ∧ c ≤ 18) :
    lane x (j*(37*w)+((18+c).toNat*w+r)) =
    lane x (j*(37*w)+((18+crop c).toNat*w+r)) := by
  have move (i : Nat) (hi : i < 6 ∨ 30 ≤ i ∧ i < 36) :
      lane x (j*(37*w)+(i*w+r)) = lane x (j*(37*w)+((i+1)*w+r)) := by
    rw [Nat.succ_mul i w,show i*w+w+r = i*w+r+w by omega]
    apply seam_step hs hj
    rcases hi with h|⟨hl,hu⟩
    · have h' := Nat.mul_le_mul_right w h
      rw [Nat.succ_mul] at h'
      omega
    · have h' := Nat.mul_le_mul_right w hu
      have h'' := Nat.mul_le_mul_right w hl
      rw [Nat.succ_mul] at h'
      omega
  have h0 := move 0 (by decide)
  have h1 := move 1 (by decide)
  have h2 := move 2 (by decide)
  have h3 := move 3 (by decide)
  have h4 := move 4 (by decide)
  have h5 := move 5 (by decide)
  have h30 := move 30 (by decide)
  have h31 := move 31 (by decide)
  have h32 := move 32 (by decide)
  have h33 := move 33 (by decide)
  have h34 := move 34 (by decide)
  have h35 := move 35 (by decide)
  by_cases small : -12 ≤ c ∧ c ≤ 12
  · rw [show crop c = c by unfold crop; omega]
  have he : c = -18 ∨ c = -17 ∨ c = -16 ∨ c = -15 ∨ c = -14 ∨ c = -13 ∨ c = 13 ∨ c = 14 ∨ c = 15 ∨ c = 16 ∨ c = 17 ∨ c = 18 := by omega
  rcases he with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact h0.trans (h1.trans (h2.trans (h3.trans (h4.trans (h5)))))
  · exact h1.trans (h2.trans (h3.trans (h4.trans (h5))))
  · exact h2.trans (h3.trans (h4.trans (h5)))
  · exact h3.trans (h4.trans (h5))
  · exact h4.trans (h5)
  · exact h5
  · exact (h30).symm
  · exact (h30.trans (h31)).symm
  · exact (h30.trans (h31.trans (h32))).symm
  · exact (h30.trans (h31.trans (h32.trans (h33)))).symm
  · exact (h30.trans (h31.trans (h32.trans (h33.trans (h34))))).symm
  · exact (h30.trans (h31.trans (h32.trans (h33.trans (h34.trans (h35)))))).symm

theorem short_box (a : Z) : box 15 (short a) := by
  unfold box short crop
  dsimp
  omega

theorem lift_box {a : Z} (h : box 15 a) : box 18 a := by unfold box at *; omega

theorem cell_formula {a : Z} (ha : box 18 a) :
    cell a = (18+a.1).toNat * 37 + (18+a.2).toNat := by
  have h := cell_info ha
  unfold box at ha
  unfold flat at h
  omega

theorem short_lane {x : Nat} (h : padded x = true) {a b : Z}
    (ha : box 18 a) (hb : box 18 b) :
    lane x (addr a b) = lane x (addr (short a) (short b)) := by
  simp only [padded,Bool.and_eq_true] at h
  have ea := cell_formula ha
  have eb := cell_formula hb
  have ea' := cell_formula (lift_box (short_box a))
  have eb' := cell_formula (lift_box (short_box b))
  have h1 := (cell_info hb).2
  have h2 := (cell_info (lift_box (short_box a))).2
  have h3 := short_box a
  have h4 := short_box b
  unfold box at ha hb h3 h4
  simp only [short] at ea' eb' h3 h4
  have p := strip_lane h.1.1.1 (j := cell b*37+(18+a.1).toNat) (r := 0)
    (by omega) (by decide) ⟨ha.2.2.1,ha.2.2.2⟩
  have q := strip_lane h.1.1.2 (j := cell b) (r := (18+crop a.2).toNat)
    (by omega) (by omega) ⟨ha.1,ha.2.1⟩
  have s := strip_lane h.1.2 (j := (18+b.1).toNat) (r := cell (short a))
    (by omega) (by omega) ⟨hb.2.2.1,hb.2.2.2⟩
  have t := strip_lane h.2 (j := 0) (r := (18+crop b.2).toNat * 1369 + cell (short a))
    (by decide) (by omega) ⟨hb.1,hb.2.1⟩
  unfold addr
  change cell (short a) = _ at ea'
  change cell (short b) = _ at eb'
  refine Eq.trans ?_ (p.trans (Eq.trans ?_ (q.trans (Eq.trans ?_ (s.trans (Eq.trans ?_ (t.trans ?_)))))))
  all_goals apply congrArg (lane x); omega

end OMA.S_oeis_a227437.Lanes

namespace OMA.S_oeis_a227437.Lanes

def startZ (diag : Bool) : Int := if diag then 7 else 8

def audit (d : Bool) (T : Data) (z : Int) :=
  check d T z && padded (table T z) &&
    (decide (z ≠ startZ d) || (regular (table T z) == top))

def clip (t : Int) := max (-15) (min 15 t)
def trim (p : Z) : Z := (clip p.1,clip p.2)

theorem trim_box (a : Z) : box 15 (trim a) := by
  simp only [box,trim,clip]
  omega

def credit (T : Data) (z : Int) (a b : Z) := pot T z (short a) (short b)

def GoodTables (d : Bool) (T : Data) := ∀ z, allowed d z → audit d T z = true

variable {a b j m : Z} {z : Int} {d : Bool} {T : Data}

theorem start_ok (d : Bool) : allowed d (startZ d) := by
  cases d <;> unfold allowed startZ endZ <;> decide

theorem initial (ht : GoodTables d T) (a b : Z) : credit T (startZ d) a b < 2048 := by
  have h := ht _ (start_ok d)
  simp only [audit,Bool.and_eq_true,Bool.or_eq_true,decide_eq_true_eq] at h
  have hi := addr_lt (lift_box (short_box a)) (lift_box (short_box b))
  have he := eq_of_beq (h.2.resolve_left (fun hn => hn rfl))
  apply (reg_iff hi (v := table T (startZ d)) (fits_clean _ hi)).mp
  rw [he]
  exact top_hit hi

theorem near_trim (a : Z) : box 14 (trim a) ↔ box 14 a := by
  simp only [box,trim,clip]
  omega

theorem trim_eq (a : Z) (h : box 14 a) : trim a = a := by
  unfold box at h
  apply Prod.ext <;> simp only [trim,clip] <;> omega

theorem trim_iff {p : Z} (hp : box 14 p) : trim a = p ↔ a = p := by
  constructor
  · intro he
    have h := (near_trim a).mp (he.symm ▸ hp)
    exact (trim_eq a h).symm.trans he
  · intro he; rw [he,trim_eq p hp]

theorem trim_after (a : Z) (hm : box 1 m) (hj : box 2 j) :
    short (plus (sub (trim a) m) j) = short (plus (sub a m) j) := by
  unfold box at hm hj
  apply Prod.ext <;> simp only [short,crop,trim,sub,plus,clip] <;> omega

theorem trim_move (a : Z) (hm : box 1 m) :
    short (sub (trim a) m) = short (sub a m) := by
  simpa [plus] using trim_after a hm (j := (0,0)) (by unfold box; decide)

theorem read_credit (ht : GoodTables d T) (hz : allowed d z)
    (ha : box 18 a) (hb : box 18 b) : pot T z a b = credit T z a b := by
  have h := ht z hz
  simp only [audit,Bool.and_eq_true] at h
  unfold credit pot value
  rw [short_lane h.1.2 ha hb]

def Pays (d : Bool) (T : Data) (z : Int) (a b m j p q : Z) : Prop :=
  let v := credit T z a b
  let w := credit T (advance d z m) p q
  w < 2048 ∧ price d m j + w ≤ v ∧
    (¬(box 14 a ∧ box 14 b) → charge d m + w ≤ v)

theorem short_trim (a : Z) : short (trim a) = short a := by
  apply Prod.ext <;> simp only [short,trim,clip,crop] <;> omega

theorem lift_pay {p q r s : Z} (ht : GoodTables d T) (hz0 : allowed d z) (hz : allowed d (advance d z m))
    (hp : box 18 p) (hq : box 18 q) (er : short p = short r) (es : short q = short s)
    (h : Pay d T z (trim a) (trim b) m j p q) : Pays d T z a b m j r s := by
  unfold Pay at h
  simp only [read_credit ht hz hp hq,read_credit ht hz0 (lift_box (trim_box a)) (lift_box (trim_box b)),near_trim,credit,er,es,short_trim] at h
  exact h

def Response (d : Bool) (T : Data) (z : Int) (a b m : Z) : Prop :=
  allowed d (advance d z m) ∧
  (∀ j ∈ jumps, a ≠ plus m j ∧ b ≠ plus m j) ∧
  (¬(box 14 a ∧ box 14 b) → if d then 0 < m.1+m.2 else 1 = m.2) ∧
  (a = m ∨ b = m ∨
    (Pays d T z a b m (0,0) (sub a m) (sub b m) ∧
    ∀ j ∈ jumps,
      Pays d T z a b m j (plus (sub a m) j) (sub b m) ∧
      Pays d T z a b m j (sub a m) (plus (sub b m) j)))

theorem two_knights (ht : GoodTables d T) (hz : allowed d z)
    (ha : a ≠ (0,0)) (hb : b ≠ (0,0)) (hab : box 14 a → box 14 b → a ≠ b) (hv : credit T z a b < 2048) :
    ∃ m ∈ kings, Response d T z a b m := by
  have h := ht z hz
  simp only [audit,Bool.and_eq_true] at h
  have h0 : box 14 (0,0) := by unfold box; decide
  obtain ⟨m,hm,hs,hj,hf,hp⟩ := check_sound h.1.1 (trim_box a) (trim_box b)
    (mt (trim_iff h0).mp ha) (mt (trim_iff h0).mp hb)
    (fun ha hb => by rw [trim_eq a ((near_trim a).mp ha),trim_eq b ((near_trim b).mp hb)]; exact hab ((near_trim a).mp ha) ((near_trim b).mp hb)) (by rw [read_credit ht hz (lift_box (trim_box a)) (lift_box (trim_box b))]; simpa only [credit,short_trim] using hv)
  have km := king_small hm
  have km' : box 14 m := by unfold box at *; omega
  simp only [near_trim] at hf
  refine ⟨m,hm,hs,?_,hf,?_⟩
  · intro j hj'
    have js := jump_small hj'
    have hq : box 14 (plus m j) := by unfold box at *; simp only [plus]; omega
    simpa only [ne_eq,trim_iff hq] using hj j hj'
  · rcases hp with e|e|⟨hp,hs'⟩
    · exact .inl ((trim_iff km').mp e)
    · exact .inr (.inl ((trim_iff km').mp e))
    have p (x : Z) : box 18 (sub (trim x) m) := by
      have hx := trim_box x
      unfold box at *
      simp only [sub]
      omega
    refine .inr (.inr ⟨lift_pay ht hz hs (p a) (p b) (trim_move a km) (trim_move b km) hp,?_⟩)
    intro j hj'
    have js := jump_small hj'
    exact ⟨lift_pay ht hz hs (after_small (trim_box a) km js) (p b)
      (trim_after a km js) (trim_move b km) (hs' j hj').1,
      lift_pay ht hz hs (p a) (after_small (trim_box b) km js)
      (trim_move a km) (trim_after b km js) (hs' j hj').2⟩

end OMA.S_oeis_a227437.Lanes

/-! Candidate tables for Li's two-knight runs. The diagonal entries
are Li's cert15b. The axial strip uses width 18 and weights 7,8,1.
Each entry stores two pairs of biased five-bit coordinates and an
eleven-bit potential. Both orders and the strip reflection are expanded
before the kernel checks every level. -/

namespace OMA.S_oeis_a227437.Lanes
def ax0 (r : Bool) := pairs false r 1798 1818352589256566528387226097239890245405527579637107970889571615865017293076020610058840268048181084923217805118205401142572774078388032006064526440791985095541407306178430238530041099355101816860344354165462639413975676482146751560712199392600216983164943926565001133901978748755549609723044705606054955237921946977016758944640835131624158497498029163703106071120625702523328131676432776665887341292937774344150433229563069119738892723687409931796991315504666788093625973272148657010171837041892853434928560267599961497460782462163030692312119748529308266974397046945075761225433457587483959093753165538853474884057121914849558494858263870953349617399831848913453230793832208434229466080728014025113507107856032776599406145891932833271860677525340712574656324254013277620486311213599611935557471538676275333794205975091722158688065948215788692291068073286829744712295952458440245077243460865898546259713081952553663160394668116076541911314364683769981552695502844511987378548748166689082844858985252063470843136722750664945492333937605699377648233387665182549367183393300867811433784495405402714882850557693937571363248677981281762802301800801215258877624455866793797511953348122482967505812942168190864501795906155064575184877049966114953086786400111909673475742352818125630498070564616299380131895194371628327898779751499992316010542930424090687216161303964641015509253605338391600136502025570232430994715975765480926513274859642229651566494613044154372312749996418838675540759757861557972501084123963276832750743375328053110122552554294926455090548048361862128049440559014162388145948457335935205763127468846255901841417069598085580530796236428269140577036748325681563256584514519025976015590966997035089758930146580358854418375121010436100500443140296974104240578203749788077151253448653865365863006991278560063332432712648318757031023769204700315813273581816651966014941126505149075767070140073694849940202827586101098282583731134726764511288065775628771367052795781347810022492209801744841912910302963758834695324440103260272677534751768835998879478147725543203110517475064671015426833018340994122001693904295665944585129511854006641338294886304790067862676360138971204062012273762028314727637800178504097689257683623622760213204061835197319364455446364978424060493925611492483478185326780436075810895236313433685647414688119693158295189276534578668897876227597130055466036165063938899557039621591955606935940481890771430818988400385216017995326742120270407753370699852521884848154608357778051085157743691630563449242968414467009360577064950740875809051923130836037311394586350682582806706654534762457849825656043515986872570026491416653112057907062930313695723390431989793182124778930032575128157089161842381536982542409795228252873094227175175527035988534500395018052585427900627367804812487784547879603275062751890045292566825351090307494386944786600741088436155023813691279347295638933720777442470975113037243558271634574898375784010505919413212895329081810326104155854476905096242039101488283516907289420032184514842355618519804205740980449118133383393697886692045159184105207196567563375220274224181029074955368169455322395767186984132932547651809690894443450488673065012932968039377324900504669022958874226054589837293549895051478111806259158547918175354837861452090673769881433699598925837963010263656865910002718675233109596973617500801107575459764609050801549944241504780545814476866045047851099459624035154145035819576223346227690286215883292309413660092582713432477883307564434498787559338290200872864101462571144752164105356553479289918406577823732844554400226128714116125340797664753840373893796355017618836798949831228097666864899271226545419386887370078921384022444398179701525354921567616715351879871245468962663296073369357448921928222246203754113392584955290062064988735116465533039196489036028939292385010009563998126755459625844893850675743645627496706897048433934098277323348994149428543010184228100992713345814119483889161945848878769124011865917140289719964135772735526651097802499827067935155889359084365585997377024046516123956721224308170926112366050808180519365809708700563280405812366443784608537249317749008553546351673337746389879108695929101351885494489737091602243931750940753201584147296723139828219525750702873132167362642060011703451625976766195693505449780572604290235967183394481583470124374517470285330174072356391722823976103025074112919966586352518708808881845845309251441010856895862117913643261554789324024556324371732252161423727836515015277670215509836036494709588139022571600152884418054197305127231369373437219000918160319023115571369164910277836776026128457127271574896093315293477760876039064982039947159335199310968038085037431882720653014785283824328191934824444248216879856390205489788224352401392408854409536348495949715237681280589850944221334708057862109226696422887802983506737723639248989561560500442028574438893485107106320339391015245961732352464928621509790684602630246790793397867959713282161268758888616822380456601439240918648385029385660565990305214585488865505852742681237122292862854626170821340915116713865449857217707910155257163917029834759243219860276601449259789488799308405304599662896669814245172397464684946985081926409157600436462570893168611090636997745087021094692467000854242367424122838147905006416753755635026123144792814606158544706678891313870852270252530634020253718524758202506724102912954510040895666321091167608171804717092222143271483340517570499318957160197289896072066807935493773817509200066241651835611870946362525017596402212344830207035313754878751129105698005613681650184504848523737193029711461325758071997305995774058348716380777306203626954338731935169647033023044571657788029096990879817780337896939622078472866301974849652125525818526195798682512408938512600535904410433784887192287158822012368849270249889440173418387622541632039087396932902100422932575707304271212268535155667325853267021542954143553344333027281011493652223053447274154978175671026804894729576932442296885775697104210863669908242109491116506029315654318214394107574485074840208213365839333999728359392897733409868074799817800798650494679493071824819816048192316385977448815672408338090558495008467614590102239327539894537652681113072799985107681264350538372377002692135831261231308128853126695789176122660246773493476130547142771473346266132426949351940428802282895443556142787404492150065160055495555740730068849045252853304928203339249191902414033176696257405697545977877202507993715052230007139432879829717933239035737959462281120574178255693418908305802162726205947039832242988803145184120276528593017136050094054594569883528644708278895509846021597987191148125242397298342156412727392390953612585272779241080657101796620165665447161781617511942900127109730863404235149565133039635666993193443434985062882808873181450436443232128498068179301053995331454661480454312184661136767047801786960582543146189230861047148319247160000643837963588802699502735764262106190286383589371937288251667712944732896732826247563040153313423288115636511095310051929203548711703362062986378163460129552420767640261345781828370167948507455251011572822474492000556569224504344870157801038371386554093538051725637222768368330015794704689573896439752107309877383207389479334082458060526614916200314759280671966174419368704983707095642180976231892510647679887148422341894177640873964875350104574972545426722146924698861664053313603863993672431720594244227756471228176689870785292593707872542371506706781438621302171969609436295841231893664747149811053201060749455086567013486538943734301729256809692533820659262107087607905087512120784130098327496212917469183726641092132745631307697321668221623159556061573134400775211156558224055200199320336688438560976863889100896180505201449969338188086152071744278767046345199653191329544457565029299923471638963952415257640325760722072026219875867659138725129207061474158640805625026034175273944676392228445755480387984742516251978394987044180987440216272971660476457852642896982093660287226280009013211158744199813388915638914755103238741377217287807391806411116910557755644727772826305103814254403743242286165977859677268188211504106951988046845361607329666715604059635842392037416003712134937016817034496413128554928216823184837063376134409339808515278525136824233594864817138839286547074189679235964733288357160096207188010010913046845558317403059860371198052786327296289689314393645220757184192800640937530986643907005048004329677746002517354741742127699285232427762977062847850600305590145510960471871518901342228025364088797182832725838537562204243837477174742783062506874947721145449409916276718355624143975668712115240213967220909858703797819845750521716199488256973811907490160549324707235344690508628206053660342706555505023479343313990147627861910513956930940324394916825152398032313195550989050328400549798762715172721116441326500474658972404057257764943883942849373140922755438791248952853664213558740051736547451055513593418531581221389712219124222429958156367527873430621701531740339819969320991607304944215176164638066563182233622810135110289103186605053345921322788719165081797364982132288264746533775289494276578162882090657108652214497587532794800821678395695454284095522570218453190538186286834587151413132527420457426528887529872468732302580568032069549018039299175788576400791975085474903420361892626862280292686244065036718258813974845265925506955113312370228739267711501917792854638439599713816797822636349166733432804176760263971551783225289186875021927803273915658916881232826403162080143238303425466653351592803632116563864998312733277248319346654624169365872921857520581799046017976112395951130324111943191794142216038406338340723186282370189216497178825928078165460037986123807095306924501618487156076143349475242237295457449956368615701548511266375216263434926093232805206660953360632702015997588682330608610889405089670952771066863852719448324959427629146574385150165789598038461144615740007395728442323031942638090212383981787285972270356000058583830187152291152187670428276789069768194201291194217858084348919619165253883134864081439061246574538518965130005172663219376302659749878515748888607418237409829093665944108113643573025263217040280535927863073468249615882897489656945861425610673263433639123174630101320166125192151853038987605783183981954716297551368224262252183060900655640523528701667150330019436436072158087164676361091562355981290646878616095849258483212549681627434887316027288152119551547682784387784013062723096843899431252574719475143674457229446494958661220634870876578946872226622506392749815973837061099866835722234675063913894210556417629228959513411361828940112785528622776633692613288421737084982119670452822874996269424312913187610489745496299419752063432775361851507790850401917507045109437137225755041747947233022538788378350379721116478822108770072533311530752942875043205350246391086357079444811143395007717511125658257214013178647638931986052383946567613635964657431789413720440332191540744470181463474617302219301319680471367828299611878985892436641708725455598437742361628381231050784404977929635753451096433376689816393643426584710890818618597123308482736312234229089112814857635456252592691643042587382182329857489858828045908118525260433255136479254345361559733860079004004734059076237174214534482850441684251427173265388740737021905053563329009834676837673434920058613193902177386575386896289643764508509700360014863042761948033321058439653179923889834982917336291345202069399180474690947173628972782226427906023247154549580987686017472111357261436189046462595010793222103942279775494288830313903412152961085703051136254233132743568344780407042973803415875775568084882657882436647467445264680271279262102839136166226134268024972244472144643144906897632689169387277065767040427579004253052373088899581792598020723115579837358198366624715417348596439349298090893978240958641612531723821072482798938866106290957790892604095222486022755344006310402461783814654108141235365253953321475637828625635558913743789504609896528179934118317962502305581176982447673359471199557172299773384575521445416709467387617482730125847637475237498287177537988953090946750417927205762954226328894303611104115025310577075900322339958565893277239207695996155375525777803543708097665980877434264717795544963623922108880587502470390078807041505854821931243272731818829435407977270022999569708585583321668132148560464360518474266410667747267570444319721532150502986909310208229409169427245720000070260419258840800549976352618445167689901818843760263577545223548578244141198100729728451962245208451301350678622819788558089695378846182699671545497110016465686435686880913060955613842172266284665326849367323792646155266004886179894607128033859346735556682316551455231250269019596921215161239408267640934523282286310895327833505700687907503146703668377105438366849211476597629358999690677409889771354480311718183161600208368695462666062054815973616349983080211583046827396680124576794920573888463052696311466923518839476846855995584065797150470717541308126619763207657043181988755205388470010719403646779749549094486870108084387085101059439075156693652492797513288360213800336473729011545316951829557195478494961815534505937780496235983143282682710632248046675686424064206059595705090051683153257055564858957034731506791335847097842110445425208201426370208868511374496847096974224730944794661885070440350462243290838898265957566266128065101671877615482983642401297364349708804031684469574901929571295123838074185355952188907832947157758004130257027558637002732501634236731813961801204436104749666858328410593158813031211836798626332901549322571853740325436735465001817420625131817966639167108027526860683994531275720513589875364274795945229495244172652458590367804924610419980621983806061332189975589373702279609012787922542707535237017133602035666593290712011772521168606202227501122675099640371470525513152978144867729913209533341022382271263126964592718676538058425670394282936302021447252829395976751392739584056127692156437511133871583832527055124602194714797272583704501572790185102267351951812243912367164751222775280989652304705271159544190687609519814719878732122189715301604031006902090373245762678746663666746080564370153321108131875638317649167685051212068941199442028327328250717531909382246750709835386781844373404499575601866985161551804087984434865676163470528567950485351340757899912202075263421467241226524595422093415302912823914043353412062792648922270929466470961142918036223715903485086761987706173767748470067012032165572236622545960646827657907209549058319257395588977980575825229980544790502781211149507158163431426663854732839082617012282930605913626947486466339632225702995479561022468174934416916559858673484880970891589142544408738580255038288046942624631922223491929655826815080350520206000851719530000343197988056383992171568313136489106326009437889402850820267680329212462681045863736797676670415564992154845928943265783790332525036929369821167953224589787035488166075936410594280207060774163381873207845634188526827888244107604633088258411325208643851398240232450847838987176083662650526876886358413721593248555488037043600936849211775423676346063910621232498494312321566961699901209431275395566082264297396960161476377935844147475757588977124392680895228892670400649941550175538001417742195268643159531184499089916406170618301627941710146187109229570907434092360540370419848292516571331785138695044094637870627683618192458600258973615733555326160579331486788218268053516243003707019780027550685859300409788493529127566314495403939698954382198382345789338564449134539612639813984374122163918519787397970209676404328726418063743819410239980345227266025476540751455239592657897971489655699894775281704661389633915002719395152520744913383668772086535309271021710767153591844727261827695835447973794236143382640807624776859650696089399789117181267191398315981489742219040450105335855462263142136451931959227928527296891271317483028813173328920519047915881163717351090334271260296451444422941250344976096268654402073523844831315946073976679599432796093911747544674076835137361993245514100263926081141930220218528101662946456372448565602464479294916051643508705004035966134275312231517411358108024087074491461183120922674291500344601277322869005192156392021377538800245935430822816680407494145282675653218639181598010236548727316547725331755994686168662037334168107414631544174741185717420723550575694997465232450437701002825441577223989983133970607556755790433175206182812256479867176578443267825821444136756386939424077679294243926728191620980744177098359619923362643976218112685195869448864560316271078703915266769326123887242864211067971895508038858725441570905568294683188087161268344929220766777010448630663139129385280638775050197200732271357135131127330772275443976666259293518902935045589175660777023619939821
def ax1 (r : Bool) := pairs false r 981 94049356814228305537019799854840154924359323889585215447183250149236784397353041108275445070266758037684971062387153608966826201913979600675602364761204856652230089333340595612809239681126503202448705171458905622225043597475755430490593760841115705306975107298387627483350479419901192043167821895909389427946688719555292758538513774165744178866760628226573558294905104478801129913088047471764474123576859391069449365368518024285506010586669936657301750905793931731511805601941585357696198008147231632622115412963726909050253576683646728751330195302769447003325596381878677232413500885522307012735458370162643279316882140536779095991402375918458659092659358325743395438080150886818500216762639300597648232555079992231718179194407868759558545354707079140499616900961742414809932701547241289951854338692553877860164521267333088750770484871427807937060481932279033297493074972361708562154538161324754234115402555988856673402715392356737793092820318671636417009105027619736085253728929085322695731755769877949413405047343872902352662189831449171639016958220425007254472815095672666679376074898235794988969582708542050612597999069767116799414313664085155703223410539013002226313779650232261466960904852748895076482552344087798018499245983114308626391143432209814005456611218985959548532168528813637916195626226937873491356107376843668878851831868070984741038227234294901688146000146328965752755715670515058127691922960788323560599324655571119218796807286759487608403294467438793898345456523123088797849503210350435471564740902263905489971240050560454386597924482281079903959486646675013111133518339212376749224856249685463731881433988117379489098227412221281336351806384870709164006892974078515222965519858253091723968068507551329204845897745973237136503728478699521613334029094403188138994390428838816142312332191269409554712938880530691969142584014798833792488387738254990767203887256522918997001129679744280616453279750327459093075197494223971754816311365890761831419048126147598398831176449479255251961199300197911856508182153690202390278832557158935632343811726193953169714917147038803916227165857423546177910135240729540272461863154998645059624721503948572865206151798742438423628379817577958419690897123835023864222033165022248004556759627150308788916167006176146740162451359072991756781775978198140708377326564397612112451172540745730246669510133053255297042968497166392589264457126242209862475869887653065675279385179327489603200447958264827788577515666312444717732519107153253369841647319261919065634703411111958728410831879896883170397963224151533926838393674462027800071004612888599331484433716069094836616322366537082210961346601057337970466685702532643576586141732435915695178978148098065266752611396654788798871254811595465395132565604184025659368148579610536638038071804223110288750660010220236666987103521448368027730165721306140490900672549621786529172240602253905670824139277599900323283774961995875383732313814879889759781052764605641254322796071712230957878268368713648430894731339650551921537045348902871728902458771254093279632928658030967585708322945556271091027702155996015339348250535439014071850025467024023628608052072868420436849235874214527025435910819281072585037367837645618328557149554857288829222658943557574320704007857566396023258268902580445414480751523775640535664454533275689092192499666797796596068985283061636369642502310057077484487064296119445753350844673286908909983210150293724530774832000480084835168305556717563629387519265386477106306489423595914657332729971088158785599264307045595835250167075579618648724192074856264200072666201391273634638073592906416840756789653049807333711675125984377482563359274138178469441806234827918057378863905299872244208240105264732533119273427553136211871561574100178522898438784119108478093277529766373434365232575352193390924203246351350807936409753835799122720446487318148231005637024672486795645769126473095811325084157100657909070527012431894668357367823716145379855618845710820240733804397487365420574300513912593753102240508160710065629982411027350375774949969297730596862210238373633513953588803586291574147467656684047189045386273050156947144283027601405001269104108459050505316939194903760042709852866507277002509868019865101964537046469254329070129405297121268785851624037085676364537384657200682828372252084998670176893672714005165170912617038843495852781937136444081880621048087125880495466211575172561370566797112401856067447578896685038565655721668706844269572282292798136115075673066005385006100627942694959326068534912844213144038633040282745613714933569506123119068779432496573975206480071069880027348427489126098254392119471195167814587958344927153052242784231558100883998965745977725599175981391259359862193722226734665915935849096116979140012093660877649703032860658670681878970307751290387699983280181530992631591058323974080859100619585923161714436096856640508685533904508235286565546277106069862312438672308853050919791721802684212457982541077092773283605434329168247445152782433116972692924992307923549563059741819831092118564162333388272459625564157028218285068901681376911140304410572871882362095257831663485957290717465450691846776446063498690554832707618824483284566628893985711342348649703390821859478438445389557036917383321796459548531605227908714686927050348166606097139438969048350385711643512109675474759139675734180359425268389481683961775606195577444242021877879735435733512713820754508055655114586045302756545060515943140974651635775562084814965118933910373306323234561198568681450002437844785772226922305861507148124538712071292330452888818331006742859071158885705875246477064122038643431622957866815035189784389317128857223684253822779329496042018298095778024771512001527037978310078242717268368972099323184317425975320303707598094787189555515498673481073503932243725327927643870138703379509301847176698651995960168966642404793941515288151685776536129350804667155437111690392523094680275038590816830526586667011322689755685384871404859779625599620847232869741205802275622309638316774258521392587026961480758077502997658047055458463183532167834492613943023063214577389555580285755734625629091320794041687588948957383652267362796751202424185922539571564462262155172846854193990537912280497785039513139859440606578360817266509928315925558004370734262889763852422679216435236254012284076930977203376364034361382105379842093751378382929558604860945566244825249129701316969420560365900861717716176514933472451977940012674518959333754397973531794268696441361977724636170173688682757795780881020485686656570850276093869855345438517385602463458409371157558312604558658364095008191841667470593960241221680147615207540012779287587005396914723555331099792840181386877855923622624616769937794688506459966952616096310865158073976879166090164397856912884598555344135672252235569072456194827683722604022070865841936744973220536044294648439556538912704071222816037381040927669224653532946287984149291635124582027049548840823287973780388554395335419774194618896217885370986956202611237446919487703464342252763356954422539225610242146656633303380932018218090141894853084533667495893309910574731273997572838014142651142970254473127218954604934683447721533795798044732345639471091000306713820272330848861689331085252800280224820505098855222911447051480922286657742486062547694322830236691014986263211579976077456419737268135963353774782767232439026546415438423857566239325797489159260007771298105971370675005004550941908168502180515049130310474881938107246698394416894083947655475487719640127912324982413469843227945863788961999032009254371484534587966137555025200378779677576304277448801567514448698833113562230479983219182812303836881589583628981284079258858017279102597415591170207595899416085964309656010370904381090782348146974533681026939130419649881165594772127372406516939223126138454279965621726224433415980529234758926677188911598491847660006859830656384691761623388026042914885112134955828568003369960627471560053286913231477036231520605038889741888302324033750806329407482741006893807638883184979980065326009693072853597648611923281768345459171121617568558326601606259974557214671708884363245692812826607169793601189073579917404113235024931890461513573879337775147813273940245623073414027713295304242978625951507200709684173365036616562443666264379240620596878330196033137039374745808146267603363886376042173757371265418834824263458370075530539485465034972587461902152627603048487450093071298087013296846450840559165831984955216539606252632509633299806665317180964366955417941632446302001017302311428370236349735554236243991207573333590626392257096847202525451196170341259997609202180299412797953667900606923606446731171882715379556649445543420006224373916986343240381778583114903063052315262103906855750161460610683359925655725828985722973142308457969150556777662150964963455932288229356755666560140210714957259986594456483423974519180622150145849992396416235449367658535169656082036715091701027560445152058648377685545174894186852627779498853653874884028204864968597284291875462606912312713576011723969275997502241284038962744502613168480867014384197872319107698592482822639841683402901907167325534428847256735202485636639727188720925620984823277
def ax2 (r : Bool) := pairs false r 582 19925506434422130634573428446145864307223155617212398184383033312943243132811567585751044948079412930279459499930647384160425898585783002122762183895185668142697509436951551561588531802160958410543722584471275009943965476757217850146833037194243236783317237042266142020471518888840263345894976608316345068608860871346217072851336943136620177169751302469736956120321409284091690045792367355974812328354605462368928469284477205089677739818712056846491194815417868352468856195980248961320080407182319713267056551105552986301909631211108383130128116493912335306232891143683439706653968272043070407955572634134702857086567456369949482716386912804640737879983675855437419593364888017982588458107792475295390404878789825439674932294550949212396588020980809232728782310077179234569371151158866107025357260585619194118588597049019244675749486327989314987337928835807002065395953159324572921046390646621727681795819042365720380539458515178203983927442202668345706147650613052846406932087245192149790258760353035923458496423878217303924086735593531690372936655962164317093632404149940926766384434083367642805489623169895612009803447136718146354267924977684045180055022833456639622177997376762787193363985061928690542373289555590102126299163651777701835671315532059546250996558398256105730755603034630525698904828486799941082530646723655491066430440486781365269221192696641473616576992026016180071550029438850009962827409834810056186390911513452987653199488112641508216781331806695424718749309207470116286200948970720799555974619972433522904437261050381175686131208571969857910618537229504345632516503796622758054119484056236271348581387526466737404458044497816268959312652121516898476621918944513569914583323191495102884140721863515132375749096312999353014709657906427604579027174331025573242762391568408637158808987144124581004747161151368663848177856211539331394022061164246725939063417803946012495474850979198476055674283013767419955570532608472053275720770330695754641759536110788590301944238682615005077827656169373077558290096640877795232645156973267423597890495426516403164896012252495957408887974332510011730494170493042624927769615547869530495253061560524504301727038798923418865062590406373931128479679788872199522916367181721507143521933969022863059401437284201061410973803471396929457961196225600711464432289630512094398312655055149524277848537761493215330645943626655377023585759495517108016500481345967109798975792476890652527545679912004409348099783546239116104371121591033508905072682134600022183860141203063942584090615460357399736210924223325511335006976706979859016096599555174380688357421481334361643377611639509220143281646904651187236683474712909617429759536503010119252568986878900514725444567491410098567320226651058128870162485249818833825076680754281794717456358668405659835070388809303038165902794814779195339073583688331874060675491497593239607589876044498418131772717858335397702724397626875702153144226383683710346152641306773363155882295837309092090878884791099550203037894923605525628440277044362975285097622419831749872689525534400330563936176040151386252178228844479982036834345333262920780909772984020439051707403577963374567716150765458782981697380628792374590268450439174395806161803847363968213568910062711757903670509147774453312804806449026593286821166354062039463821606122026434241016462277169035034526140181634890861779055551231369332110803867189581536990876068182591356461088715991840188129097989562662317716824576534030703628910565332992282859751928187311644408226285679916887523468986431624787273245841481764255900606494563640194451322279311782308667802098220897682870369923098608566464085467043242066558197515947989561703115149281461719637386707368931522901867577614953083505521648173131587746437920527074575020876582089587264449670540237171797255361583878280879343907274459980015664864961850358816949282106530023222635129958241478581830275898918090863338787891595894358757923405571236711826335714572518522377968522379248886821517195371874409264338047114860563658508764620712378166125665790343432058468928930114746436608245355059424264155946854643743870289420891064760194097977454777128312434201399853480682206712495071647500118767745808875921778059567823278075429910160303533249091812595556295659123913468967586273802653329603589364109892249601178954576908361756355752988234051836048554083453726157624657519823491724662978120492028905995450236112933150624037523859361963471418704585544083779527702527576179753442586726904994215983404534366005510895246583899957299567610384764325015852210544827199994544058554115758019800183185106461540346286549638303653588473987420183600797219519963911491307891275650413733242662027977135206968169248933118833579534895254821801168737794789295196698791092745005628195694768030210639537492209891847406485527770461881824413875478104955029523847955499344560137911120281663355376380476134130559119893870165153258406812641107798645420088520643643072659894182723112040436968892413460093806671577186424265715752449008570673906743323201217633086582260920804667068702979957882323847016672144275960333586640896522779749356411122399945067379771912701852023258778847640751359724351269610720656320403972776241292848164570389660334450386721796580965597386489642009074906540288596842762872701378237836183318889174368834351226653794926390837946599074753831096824625721845509095850797883394394751806902990040284210824528877745837414807598603110617268580558191140884678910098925
def ax3 (r : Bool) := pairs false r 324 1138806307723572309563402445132584122926534042697507450058910958046310632839632624997088283672744209052659966645875566067193082817399068176182920083678390034333389843290588321697314690082491554214750608142911141499351742571051324452296728430076758754900929249688791840851094160576947006996326388624711636479499237735290336987879079448100393589270156854697971985965492150671958540059469087524873643794051932835059787151955842829446841516284150286128641565648703105536833069941304999010070219426427106639194744262016777293600658113459355403790178228248781577762301048092139395287707181654186983208048472820753752414208920315643063620421005449215839183762537028549053689899478493075242693635862141028841275270138018765181592694756483376073820593531844535107231500010799843481217667963201369578689940856112884607334001531247280533309218565626767207378891682674137402036649550827377215120936764012397911561741201563756692113601512013149499939408945530488374657559836033039704973163672226736702538265332843051996173638802894227453002036636080472323771786610046984462949057910283739201574864736251735384330735683773266776552329578349032525393625590059245151787821234932444757441325815279523999611913470159049944433144876382059998486401525914288799051923054782364685003112710810107124148302955509559992470375978304844428923206272851516302829593995103724049436813846240679624392825217715378042399318537733033994864672612764411967144882212063102387048495928580414395109904505360957573028118748176256636182355137849544549746591756122845243725038180304936491660285363749507947428252156651977708106345187275006971029823869171150573676864088792778543613923878812282811449677904845500862749694601492663136893519713482921950568724393655800630272914252462275978409234241593388718588999886644159009582260477488708425210139237126872756679428992455919688294114662698045755628840693231170358860510426700631712062810472170918174145660142060559941600277977646102587991516737898050361113151237067382588048599042325739957730645161004736696247180638920531410315109790771009295778186522650992798802469340374120868788783669286798178357311273089548686326602506582776257167374507031510472514989727511139372071879959701632290340000701532245360858727258249080381923525741891151705996744136621508234747100504361712221491955711331215215873928347841135553718495110889382826089462389037760640548942483759976383701656559487201276129076729626635380838102952109539956848534361094163541770664378786782288059486837699281731086971398075608996868432892009936672767466905064737474091518831274323064229928243272676429957325434612727460831984890506420881100970030292591203366454720490798421495516814394464348495919261315929488298217228573176726662922809002108270102181819683756644290907550819753785617115418847319574319389811455857143158484973048717539233458956196383607260204609236302111489896535792328298320319452700887523845434485912229722692230957218996767048821433573029487691901297335956825390381315805065808493565944612124902236432494764933759421938161317002733
def ax4 (r : Bool) := pairs false r 162 2500247895857771083375374831843197461946462948641931301656457495439387565471950202684985507769231376418932564859713783201517019130163929072115437572274893431450614988092282926867333437549639752161544015879457678483593002048550583130002379794029948744535669352119971859125758998474380072493435552157006367940446926246025494480277478116201870777784304204385353191616943938677186495358938356210913075201826918755805867669207650227087872580581751560561492401462946541144707702885513492922821823973339504638797983776772889699520104511676498059570668153271102872147953005762203648412745191131717895179573857088435449657106532345095958464185839683900665556279701380600484902278032971732055959594083784040828186150581102529105918028867101583059390913685083360192072053776396239070505396714556258283751706291883676691295356699827760436879295282241155497444941943999737627916893610936909614254104301124053011499060735203361029212555437794345837650989212039257399596481998173199361917284961878309293486310206210266143184895756317096087606334221535495637762328006960554189185789296887356793604203107046991542286877137126586768077952656005690616400605232301520809783341387804108631491570969473388600968684248856319769489843038131794762530243331832475096766201012258199076329575140520687379499716191219594437877360426764863940607360439282518470260947008748384362696069797221249568026267158571680728090247381823147976365406748374338922876622451783227033262962687552534342203545836685742259028968707251930320788791050244668909
def ax5 (r : Bool) := pairs false r 75 21620241209744610442709104177803757076579691000106854592359759166969124149782862969277836334899076045440109484829291467364766969241392099156693606189407468941057447488426255231931078338760813033891599466839420649272704345839506160367913457344364207242970797400052092544403641616329387067393786374117900693000619699697125833327561490153392433193619932132480458080444877504464282315568337478256311089199275108975675317193166247745111003190548295750052956928921074525688317233717490016937678734083326717037095295379707481060786773776798577840634480997479947419050441087075852181092551858417957573382355427014783626011784092853198133937198831077522919269876423670335551807669835899578536460822523624941
def ax6 (r : Bool) := pairs false r 37 5265574589542296416308571940389621427047961656086249208676631450781601387739420873874480454800040497871094942530903114310844602905158164932134924427058158242041241691316705678111121468815347084424710343465339689944625484316312122808757724440748724450211076018887478072522586201496150032265248104009040831863463664829602011610893938336160234989
def ax7 (r : Bool) := pairs false r 20 24665855186047971750455612122240181151592432352457223897827474199980213347836195031005303066954302797634108660383866947219099901306226923699012852594606424350258980711820304883085950445
def ax8 (r : Bool) := pairs false r 17 2490614892814872519107068880134136648697658451157562879850025224382930083929605342443703748532837012922423479606820495281880817946127386314909188604888038893
def ax : Data := fun z =>
  if z = 0 then ax0 false else
  if z = 1 then ax1 false else
  if z = 2 then ax2 false else
  if z = 3 then ax3 false else
  if z = 4 then ax4 false else
  if z = 5 then ax5 false else
  if z = 6 then ax6 false else
  if z = 7 then ax7 false else
  if z = 8 then ax8 false else
  if z = 9 then ax8 true else
  if z = 10 then ax7 true else
  if z = 11 then ax6 true else
  if z = 12 then ax5 true else
  if z = 13 then ax4 true else
  if z = 14 then ax3 true else
  if z = 15 then ax2 true else
  if z = 16 then ax1 true else
  if z = 17 then ax0 true else
  0
def layer (s : Nat) :=
  let one := put (pointIdx false false) (s%64) (s >>> 6)
  let many := put (fun u => 1369 * pointIdx false false u) (s%64) (s >>> 6)
  tile 1369 one 11 ||| (copies 1369 1 * many)
def dgBase (s t u : Nat) :=
  let l := layer s
  let m := layer t
  let h := layer u
  ((l ||| m ||| h)+(m ||| h)+h) <<< 3
def overrideD (pairs singles : Nat) :=
  let used := (((pairs + copies size 32767) &&& top) >>> 15) * 65535
  pairs ||| diff singles (used ||| (((atPiece (0,0) ||| same) &&& top) >>> 15) * 65535)
def dg0 (r : Bool) := pairs true r 1916 5358842123720338354782376809913430380815360968468969331203488958123562712456116116675847816567151123308450899258636032347718213567583616145469791077661114115977168197164074132618632542266563003869487003881086333759278162480358945839341997048612531255284585927292153376622228087402858448790701878829288294916596041019893668714538901888861555668997902568506181867852326496495554738819895945900713026535954996991442962828112370699557619006373053683821297059317375578428370044509265658845899157856779695436700835315490832561747621667088684298387342377314770254589637910366902817847466889525357013194998277373888627015101084873366599289272071817585356066945856528459690253078652918885281598113243209303445861063627576288694548228972004742014979068274586837582682433137750032856368606049651388958877927851932190380662364161600944549328438043604364428210620708749697566139959295047633881808758610668313608973668567515323123880270561488520765119945393866987549894726166069437538792364125086471756060054502171741430909530803913140405525652134307807032415500021851872364220742377098603054874975771475083822245426776535649477156195171537829531140687051822085721519739817030148396754822653167283524786299827056534567440667091910330173215851697940302222827441246550863111509912050630839333546964717054271110466219165409229465432690414924323387675301154525621514350641932858858111438141013468912585813754951607840245231944805159145251758784642638526247344760214153016721763465120671421313140205832776049334696730215669163150479787684207767199506465575344167458364794335378202057939104661909943116466541946546500418267202931399261202933661811589190972393978871452424697964517599541728243685372287609076742821491769476743513205250900423738791712405832237896746439413330215671155155754929448539323543336183246665006063681354751112528669213594352101641986479888932064664687514841767383139821911039799719637206441837834701819600818587842164991997754277086599309831957298931431017830537140467982316104627116125513068077136619665985772140620121676235696930781678851886287942900688709226972297898429089506505771169538968689246833457149783448556008273080848002044828043265053528820517922450751763904384857666993931256236353600468677627504092545061289863603669383387381871336042040141045701442326913531346482450779568083477958891666107031759456277437303277581381580158966381877722044726652003561786552538030375010826689968494223299800065138891293803369400105887025689180375826795168463844719990343907116269449501532032949441807063790220022645982932804326595167236780000339986364568053331830816342169554365658261921462500105348395047492147945293548882167375698062211235250169810960983345022689497919459291218632937080924853900291876824682399548421769682811909304146785523191893368624918107435828140369890906239864149655560125146829892206934298607940093336366962497905240198626998220727824866707377902440221150306244082442390144691152953968396316139812264275816327517276081774358137351282180408388452493398996784032920134630564799564890188835491303364837776235217439870374617181804000716173037141217729046594193592993380935077105444879882818441861450601694960810025854725061968116466687700073638992769826191983804963218008288624076379889777178201491294653645880588761027891571336643798850485526134111264340377801492424447802599108284454131152788203020114663692766989826593501250332103663971516454292347068329712291577805859911047468411251354304257751019629356575647518871802964945268269265847470483299342028320617506937973592385419010910887771799256131915606177133349342588912847572231948947247885285663001445827401410301817405454770039060313477427517542016392036780221516983787555299318741233628035286205626882597847771904371436319580561777191662742058166910422809275600427048565928492092076463516285650205591756072112103523260408986785965629929005111084707872413367528387589237955395657046871619231188328189896130828344529572024278932274330970472790403944327803680467344052854728660226641326481940908932311450983821665624128084136386510299254727578260416935235695941964436967127923060900875372723596007727102082032102360749665468787275792981133264091016005265664493004458670852886710013009960570816094665598101054153773769922578979870285566896726342888019392640326725058870680770923662800532880419097566277827022616816453871117795496300981097954416142980132739613808191431265030753112943757813694707513676386907408412470461497966503742641836140981112064937514027447574216590976071797013391618452903924918366709068428936219592371872488446113218831272167909021871441514860082232343261018195951406377605286748884009929542483053103209034313928400063190748937173644236696323442408052766936893276773026955842642946467625626118790761315820971148848348225810727617679052925567552357788467919920290543462297092007920809840010423750851130810607695556708804251406061293910131895603357173223997558588095347845580252457431127291339758060603914139249785412534678624350309522628922719673978946851581373820160794276332307468454317694911242974618346791378029532221751591032531536119689211536661182762366090991005204050878683977426529877082315990232130285446733749368046967584683926097453087926095285068346680515693546409375839924463092913670921340282430231665487984121667348844745978319380257376768357388899191210734302073181610714450326706421528767963345491496252967288971149750800372326102392697687013571139610213222683612052345516969709484288428495156637326262331216889722250660535203493604676782407303384705238461518845547470553264510104272473372952111874991008664844838424240501347201535265013573544336525112855779561415600405857100691492259669499159588328735391298487507891544708769678847514957982950379506817507008267890379260359047326401905268822747433965901768609550013987953627446029529996352703386495076145400179430904648180683338289039142598381422875087230713307633352449312485267452747643084186422430045372973625166346830674723094024348865659879055685313611906999249866114679855531022730760302039161506478407734385542142205054790470381379438279438699499051005285368193107646837803669553579748885292362267806123977410108572824943361313536670767550014467189848937398412710549003224853035870071134956232996450581931031619985531238148862679216319949752967437015434043030178604319330151323733725653909663610423350598558103241073794296125376925887651228571515371004914797216598958413195062167851582887220832259908927064751227350800453281298041567236182698166627986173811099537672467689538379036873383004354865717854179165825594985892828425686968310613564535132913585888648090313218971248431590911486618225173935030779576350189266159711432714971042677647186056168699165777296650433369464181170478115599257815899034420299487864961930820547833588638096276863256787013898741236388218561694307440052649459251625033287684332153287878666935988986126487187829072775788128816508398853017580872341273887341996092474763233393308624921538682345237214711190894419042660834434585071893455674076759470815726584916471581354447759756218610475791327449153490068834634372438747284744147970056576821428650894634261839295995962439568974217355084151207826816283783865813473665404153084761448549812135876057749863029280353111463843968964059998042262399640060497460460943828376422445778879571165624469951262041181798979023336266733978825893243841964423341513579077418291730768271713452718946211463115849183174120190364045951892480803617783882607026154717442645616358841514582733892526437170200001408951129517842146207456096276350806415611099776010791191648741745671317658681485100114113341697671201706169358773544668301263561344858031985093915374883409939532798165868871054465675804845088719747073765261241288583693899653626113069009364265813501804075941669634499960032542365376032032608674255903983019783684917741948922069270274954985625217296877468932192453941693376100792618857271279734356391806662988305701683093108994045975971124826833832386403839656830634045866353989717050071362858233701767206228933540855038268835443471345884480722231385696720120353832607506154177209340596942096692551481049340373528577314585294050822450914044110024653000404949541813365844483489138802936600285338086750691032883428797499458086043774636038760642233700625714054765677400420800973901862157393105767140719290209036035701212378158975003996423838676260486606795592304209455100989198297611093060305650974869920584863269454757459719252174253521667400191571134398573623597769127740174354895438484485936652988909183307697487425927324183601603257381170057967502180397969478774178780336744349816409321685129096847027678977479998591783041050987680559905673521919756961587693401906803926383181387294120144569571456175092718650864677380765690717380631416522087859770303504689324635203127639668029417075853590676792512406597938647756355915187479303329409891351424842933475834761979794627582540041421469768467828720687824716678925856534277379483451021995309804027954980101778716607746034306127523490834065966159872875758982167424781135528861145975620003789246990991232774031796096338384204899610895804035934414047930315602871243262423882587086739027299808704193772884670066536798071245395263651208444117311502732006624118765738513434505060322303193445295406028971133302065728685771051102191819111047472846974424666842939773797895123478164539811949478771635382579730304024055250328432950699862089845522909381685309028281629353549005668664677448891329591506084013297763676149539957642691385101996385143281082506966004029084357958161428147648427177253666113746991040783956838281070261441663680416571897716379865543088598536496439309059445576020980945997896118147278897120701073459203620208653947441273725437305175107164461609952840945500839402325843848035726795275446073549925753658605935306540623015301334689622517837987439309680455289193938431829160768489362259408717586264853338731151279760280720341893968354632592082325862091433014302368618753593466901441033593026808594519232346029455893382572914948259832957450001247394531193433818446527733764671900514626281061421709859447845308128487485815017729040343274097969658398372127451875623766431986545551929809911022628837241912537728193991115348236154795961008230997586736645250538732735739344094078435478574682386831838799881586296645404397102601375832465757786762082009121699665971819113595518387508660414919786292592920838118928119423043066704421441899938921508437531235524351974147069198848798502995982108421383260042140774331939465099965385948737676189803428216014316321998963557270782053227756157116228169964549761958588348459622685284121094233512100726549102886004278363656972289533673484357010592612143164692508841588139802320362395779932096838678878555041049248613870818363870220571769921809458262001933473923597719276218111712537856302418011150311742814269134380405569900427551947733018632791424937433942960531991032970494793591826369078849595375392609855358775577157103835529423199345649001251525705666440071090187006521825833503838092222375213547319227450765086653053114343516183694784515169774642850948122854525059563132181454757884656199448843058405368542401488032911889732912717012808323009023760264075802213902816206004369323773967120466493635460340831098161347542260055672169813223833002409065109480805160365419771178426234104839679261475150232166407537865623267938186020024944144483998313752478370421976368496032170568921546302067355092937113734509885878605879353749080391560134863885348076675611524430665984489679783190149623451884712764934332591956582698651947889626142999422034393253964958680336830300897883830390782040631684206750017966818082763178952166966906042199241530875386095254838634001659762727623400057461733362822773054747691053070366468939199359515899876709234231496353330207867200362639644720340500874890119200314211711833370415640812865911929540162301360769761595673022577679998433638962283546538621566143278537023206023654879901529924027883845164019638774823024929511153839692004734940316216465579822303573311291494820128254351702413231149471491117403510300051640529921952976227924229562634080351706341833010384189077745409563887556375577701859552667364569377997316509146318751522628627560479855218250800620230712071853911015149258766804862622574626876645804010742900146814167504942205006820665277011878638766715557231523627882746230041257213585312956665936123128001898130426610878388407849026938820811337524774363864371856675291696008402432635563133286215889295117707092424118690017215578243739370738074546945846184692618788720317928553014198218722816327720526127800946984039235508038710720751083711556654176462345019923060624999144201592057201995437522523887867066524107664229240834765825977175784133824811420354737105263459063146753368878615471192488717771609121180641216022117700794966187033097928804953622690676826568175486876725092571193515451571017621847757203299485690329254161725520845112058583493170097806683869094310849613602722527098284736837200898144826327578038787706684955516436145774729560220965812521021270144097448724769311009003406754713096424347078311195460195426071306056336891121052630187953791404558839679143232982443723675186570276757981447056396524927294114098877394842710836452596435516750694053851518286865448802863843551079068186299988484919248566861161083248843943581313530523586767559477670764825092049570738635776683512097966533169880429392874340863716352631399758989850422772154759293369238913369145661096669090776027286513912061011121135702031677676585399373247414820434363820430069740368288959097570849483154745055339694477772473148801187654999598993060719514180476371707744733304862400815817057669184895739497343862887880054421608611515361102208546349456349126819023173465803734218743883201319869984244434570089194990656248795222013221341341214331871129624861588686907233176993681641183887922116854122978705879506106839870809711307122640863854839122916457186963959801828727776946686357171216901606540257007892575310399179674371068648926271922200707131768057481885893460325595312022752225887987981437135365334033438977462283764513158243352374919287811648233556538098530808334321203258902426478026360185784902475914992833790912439522991545191767178007943922019415595563003151710806375392903476954236967996684843048923998500571212210525469165337320789614977661180462647264061161297946176602791958571201259143987784187516709817874752413652808458367303533126714330439385953953952800916333871149572175784097621329671903659207224053685798588637210285815069883010766541628123055039973259377861675637068389203063823502305949711991209758182410231825635981973340502803242361975714882019909831131829820702169200450219799537580314933062653342541598938663397717508951788402057204501208110963685808329257761216476862312663318916979872018173543694050910773694287257928366334427108930492210473385875902188546647724917800685274331699464755954125087730584173187215697607483505464276346188247385619990650395358863669447721630470150319945116532419291460808559361759823995548240729577874317730393730256412771924999727174705786462107416100002971195468136488208213536929182741422623359833202902226677115019194679771153012871748575999902107928396656410937215076879191744322143784748335124256440271198048287155275106637054072205431810467628003605017429275534134820982220582457083546453865738469490673253591183569987090819669333162540581328387834926717394245782671910168957538335262202304450666633214614881183067768841736620072027368209148105451013172450582353212706090206504807731342383352301274731122278300455308009842742288116306630695283656762200973049907241526178283093099601090200752550139205804669235422627217102742112212415118753619925740471980119175016889839710493480097754306519027183119033513631011766495130327526651380524760578141541166172226090223853778350384153332788840040754810530069924343891899602637911429570267131047697596359660604600185122626094592993774390727303736703384168814886709709416226986513263571647132946334212827833661676350014848515601435027755418891087369347541403553616082335763032250827390593312872393845964947720366451990502933233501355738191056715129030424133662276332008868348194863478405146341579752083066730624432943844404461174541491102067705322130192417061892991354274211633391829624424461546485959060272792692835484885750413112729255992811809849133850610173740305052677191809658166330426575815205535229500501346686595144382172155806823779648653861944594521237647279651503295061930630916517179034559302423211298469129777717177589412992584632388577177060749543015746525273098223076998005222965777612672765891073946065979574655312949051016396886105688904939672855025745831492468624452925762413910538850665784415342320238110701058245042530158993446575823839547866142616195787676420399927165831145704964603447695038184049828035336976266241864306689224216646900422637392484251032037488191904780392936521209608435513362772233836655473114604127610824906747267922373213796863846053596326787118584578906708630233030595682421307414878378646407772447359526025767792640651202461819849119287614438067950275299942206599740373325524115160309323122822261263194875119566467301567349361650819257267287964669788828999518755157708928212093353124286851205342751462704717536275327337411040024338009278882857024678875758136415949653642710309283339375192274930165391270193810972335414732496178451119229056720158414345704588940024284474636822627364826178895869100679954232610595244876260995432073089104075199469622264484297207144919852105148686603077321060021864379923359909000972342375915486508677511449547049192084204804686943053729060107025961435201053059075723585994737496120388023223390842703129217425387893323696590854314586128807085560780460231598909221778987489155917290722418865346659177990093060425498025368152391846185706753776356387868050325006549609353059537623725375874318562900366192251306528133908177974708810133391701183382156697624954577624939887394115507418006501344681845253123420363706456333703400116750786434240448980806955089390
def dg1 (r : Bool) := pairs true r 1390 4552782921302537816078503274982009350085495491532380173679510562068865314260591733503196106993979188980181867721733309126454020739360793919652726182306919856758317192255574658966068008624599789714993724769508888647308775764103978544626824072820299636271170898799937778068096375791715639951532684289116005373843139970209421735963464514688553758019444924190651236198474369377485183863514360534180716681385925487998187659300584664982596590444180936861698725813206225231540262854679787245068220921277606725608509827807239529256934813556951471217006599940410559266560317150260707392524940169289338543275543994438756734817938130784130266002376425658794161460060910132468368457442373549655271885546936013651038560595979984030303203387590781113874999933017796559726653330520830630274294834761667511462046425614298751323000196075480493244350298316674629899087786421833347657602462100795870893673039709766963956543834785514688356261776716994299866464699502629904650163374916366828236479551187021592601927495730551005114884021185545881914772825125887657411477661298961248802501452799743992233184374380268480947360924660298093965825594922629955848282671382286917350834780895802779741267631893503959875486987083529109840882079318602881994842219744461766325215424350608136431107306561466303772086750867393364001321547997334152002292937225166212354627941816482134014483902867409011282018712604186354992233487515275299233189919904512761491757847235961466025649793324948044527021640929923361624580963003047382193706944130174038535119160954176145381854492355880523349136492606996018131347070475331104575279693940763666570417127395882541574375376976267648139880001065481459755212495618173072387633615857215479594704073545044802613138165852502499996536066115101396126201348885992525761672526001981493577178630068670432713372168072723617113509416173221008367552592513244978262317440902893034386996168374119838010313768910468450055028670333564480522024115477040673496472980967600299841272817769261830836544278905879482374753457318207164436502362170520000532795070006851544568948333492003214597823755218758302617575003829214404987243681234499490794728868415834941998179960233560625002599048940904287864733058737029684030852832948364667658082539265306986801878095749703788255394590372197990274225841900308225029866103818476548924306422181033270980254789977002987138524510322229017776093419817585095975402645745015826124923305114040750701384263884276200909928530284271435248338517536743475162767379853050972445517838069808962223213146036671413427443230121161882324750451987620549079538798745587896450496826476698075532199487085369390787015496283827794395506566087548307610671221476647586749451471044050510705834745918880658598640850202125984631810441136178617361903109827469274499581860626782616181690357721980436980851698451124585341739560569246918695657569361190956937726507379773486657221547716431963843902187075113830533358729005636143960990289119755374668994205162222815667763095070144169494769747631158253575403892913481576308480836255669163446362433050188665994158012961195438844904961274787348904637563767466421590823883521382714107243757738757100482312697401073152493726439174066640719794497502631564812475902063203616021488208476652631834325864141534176518983572782862234080069126729512211539471876979735026373641279936690116472413363751786566737185454038309235132489490556194731611639616419229940097151997490708127421344292270167042082187258538545972219483514868748363203156104712343850989837109659487502154195702130246617847669411515843431064885597773370672975841622225531198533931285593273433935092194639064095807356580567519903094959262330693528181990864028403426734154793477159963672485962573774735536937560811297863749719213721799359222958605394663739413734845993924374238328853358362416063764373206716380503989034268121740383464961910708615244356523419910610838226401765424653014046184964328383923499702757410212400176905221974308916047941541195885342570680566416464755271384019856642414386421093562381134208233059744282480761888686895461408753466167393925901935675886584058262986983263671427995168464233411758310493503536330391379476761918357952977461007529808720672734908524787197659086620347190211198176344749778906275181849553681441035905226192488729526382633751991687442125712738239112303459266438596329599111980093755663519545522571347030223074507377090725667339036950175320950802240007512523635832790676233159645408045059866270497121838932902908587407614109972839110808690894386734255410738390134180512129069892276959751205335897423376888182085473777702236249111827717537329259819185030100074357754200201736255689049946514261090115222667661664364458791614252318906896823119861535969446071549886200236058552407778122173044011011307215310315541124773404268848479071761310876412158354019133438762221590496755393567730449353151264601264535371385156048249753018728432380647013670897101904251489757987286645935629792084782908824544355569921552211701794620179402058361277989162572075576806652094623308477715643477429499425962133370620760162437929060441195118914039599725149503876854307881194059751636423820014917594167300284377209620064766020099971129683913422523430257104924454640923588480036025854957532928532312678278910961149084594638318350126868162127374307420946201315920495020701125334197990783430275233674152863325166878581606322007642257283070186797036070818872739917095985197824108256143083712184181410630220273049845602893460032176720536581840747590789543853158203332911277726502242809144626835073900184216606791683787146514003815800317317487737718271698419294668685841946021104711777547131919188842879053718798315993079792947728277121036491829767571429377853578556622440029494252050543041942587825533788215140744596850610334361020244485315801231177970036409848843089287404757065964415175834328522279415335454782392400439932617618002747031156604046917513562364964474420688233449871537661552580817929562927319597090361946820518658446906720747138344021553636510722402564021434694537040264007600317488924968123756067795339638330051313030464569201420351602066577506397944747279255708770033410914816204345355260072784425185597359628225516811591406167929257773933201335029578317325948194703174645244442643370251298828839666064420878547853761930429613499716342379658964559246603993760880354689637524241313047538045771977973298073442023503571521395347540996367429690481631712359394529805169947044908085275604346669670948288312908166665621079311243604068132696023028506302159228596972882310003032028639882314876055736258982593690998214773347638597386466118548041004570309971115469091116779099124011369591310294625915235829613158038533196042070904976303961769153177932154022048371046212255099523045791955331503134584423147372942423760357417668337320677035702718338516297702154590357881472515228008335830705385994883504883034001505027633836294733173477671055188694222315156208398623419320376253515361771239609587061635765175835973059733617998231375882212773778555398255550911544083610230227233913098744066077655075934717637510606762073518708443744416535548065583843389021301848066723939772357829441653723338232826233148186580520266845345134620876652108942332859037218994892706485867995404261011050200684565800359334698799729443034527203282504643364593110859059033614936126274106645099041221062309866003434242153610430391288861751830603152432454698090815605553600703498866876430893310085719797251907112574232389128909009711787551219134599734773545469942659513588231160332756655967958822774627621147198060034936673463153723046650461752329283129389847806704301037689006689047301417453430050891620776106376358710108249504571721775024901290779732668259654324005263668263259925233066120237782856275319902808252395680627223641706065843061046395860948049747206510470597443341720498839353329143629992334871065554771486935892608404836255749756467181643859849831559046880737651718361541647981058831639000304496712238962042801755380645018434257335337861921257945090682512850676393719844642405805861708316474913337856705107066353709823798759515782148401012732156322911768213438784939998863329186199826804862269183076933071125935796340729689037401189069914911063670385530748561905779553681078531762155938268730660199026048830193136842028320053783930246990324140756708367734047353047534347225568911708556425416956670917735498673367454376048741863128053983395435142989568973515939954445284962952967552171960376904183533439275475445542594077585211535836353838593836984474468729572731791518784225591356070626368200119334572348111039083354656369362754028575087137657563765948468843610326134066740850037853021809337774987033282517785295467334848074954234811349623227219867305820022939430671247434016026366670726781657036603547232904453790556714897685616177687920305626258636948238307215000264650851318187870996272237962082530906654094338957066321317643132011020724540783773670824336732698517003854636648627903915816232543691298933928794126063108727059181820938652381386692283121211309713177683611150511834241857508288055567913865240542911190533973378657115262382891063090058975532823601940791370009027755556385305690441126340056378934694465826921895644688939077260470654118070044206437363357857184421564458595210530647477899634616849419904534270427442905591282456207872557912654030253612396708193746823105528824360376319786787349094195742672640182233043488503814889205222628020246825154912028852166669010602487096660375834490090733930640185099889442664788622170786260486014859015926479064661467992830136242007476412219885311965159513866660776745165991209968530529870936255227293937703477907651268860211245635546590430162417171557200706501325616582043269229070214296809729145028341702995755443634872015879258836795996752832585144396119804628612674075893162148822962925128505191411827847206698114923529086061853743835607940751184124328731591255129476755009921674681587086368966959631555471269095853614840001412937394763236308310046973464292642799274264471130020812267257383914030022398371151455436073889514206474960334390591249461981455660818960385763758694732115755933534703822689656580260417866907936741803863028303569967380446834290354598933428883031410135497893815706750570795655404872968364176600730107274900591982540272398070614663363409879830332177612187471799588423793981640556368337967883087639861606806573680556029539078662881221285176706523046960032378645358326424679696538552495525981763896182814938452155923508016357219398125372515466752591868534423437341540996921978729160465596783686289642770057465403062499429954428588904643488988740738632974754586912108810815439824556651297350156352369975808262617410116163757010531624005023625327199024380811149606155565764388550945330839738477731342711327869945562209888037093430396860217617397154728963703423461475952999678375546847704422199273709367622809877289622790832745030979642929718266463046001003853055671803407444901775354841682464434315121847152262337879419095876334000008052242556234771950951845362160644900484958370767593139219029468561345494241094785766186477111600801566599118114787329784607108842329781360062823729650007072541515568128044486923775143601756340079771167313953414686527615334242533709587271408442305866981140713467113725555682564037208681225084031571744834643687716934362290993757335624748959001907942934774412209279773109043298089068248859151596287245366790518693473749857043866845288796521543171391573957604290233721548110450748365085775432003000286038748036581934749597190488994765058986231689427220926289722870284303964774413617176986456853754106773809792413772256184784914028757177929586785820308510616077510838841245743007686593605064146066426259274184267281075492197479489057384916199987288999901439980781069242026369586654457083962463383861681484053903847823206280125958090280032863340278320739268129461579100719543310372768919325748529050680738658288730533947488018529790132675880857208508767015615241146287062375274777697382841915599124094815325045610791322110081229850775679821093648455543849955942835545032372899933514714453488418997547675993683737606477143227948149312978266210047723095358115721765670890845962530594812165064675020223351317099905691576870492701043186047420584691611259041276215796452334008626818917413281268538014313536995136562438494353847013158188836448368016772493557102240906313198194092519887018203711290014804558516717903876475133793614536872264020145785318288787036803606031467022641983135455651212595342105714735060014054648040181751486638163544129114481011882532298099427743652934060988591471951901640406795299808912225004597611871694846132128948519397850514228243312417878240367010854546736102393785767617890359435657694071455597707090014531951474937510833562990063694077331226928823452009374518663906137154189054871200232041595209156633074609572443063186601119612665214921794213641123494720363339296277395593711869502481723030205764523607499296365138572507750698859257711075827693558341864844948218644395041186582434515312642779358171734480271434137115189542361291237047549422
def dg2 (r : Bool) := pairs true r 984 1755398043311350288217442033427225454031956089346217346082887271467633566515559701605783845614797699137906836577595053513759901543297053055562165195774951206177535773538820781079798581777400298385556836668222439835601248481776704189546671922644271228708760009089933457046910811977042289071399211656364525562317453776347484375136013617869334718235298357593086439220212495769287051370505668225356098090413928362216317391957338368108077273709182338480001818246273143702805261072116213676599984845968749469778132517391045994237116449679309848407231581136156035580094826316554298965167126161427586969105949075980900687424121604815320435460588082084827564896108206940997070274666158730622060952857203160333295521424536309777224583847720180171953256285981887443902940590934848191403404269263798932392321127689129628296601238373658158698503393402165629611833230926084965242322778272982187519942851658026355056161139332967209462291917614175838129905130219674154280874962597721883569618819303897860462862331923478563369795879198473650396131184449469973894986644620348375829618175297332919234054208102415823816895360571124553159063894732517984822205054116457997710460584527800765434546038141558622199594398969663888265332112838773015261714186749452806395532934947803592444091719150644015072880545780318787368422124047662613724598233858797404798694377779302240463038687906785901989333498753383088627749446678557123536141215110783579874586054929614958647911422979705605745522800807454280823878195138158483127109564362273659153174983455238553873488572076482741161326961805460694560571368424877330971774333523731170403555034062655711139188338592476832234765378640077176819272510969997184348801209982479880092943856811740216815984093504138563765791343975298401756760836554873312497605197908896937554786907113852713868329805310992593685073024774714542336955077129283291055062686536558044524614816002848381632032870390117897512280137266897436233725817138424332564782423192201220605630916702735875384505124262746775458813761699089071905037158767729832229316818099130180077299410846762598258831757557335880433996119503491955198518566983284993602885584684664566156156827206846749806768534405641502603134817547743370898586774205166895524320894174235095429427531658970049492775279146668991730602922159296802345152921692273640695452162016541119729885387104540114790228386791333893890589255262594587513259028861086421217991711077010088337158873556282779871738564569990133907375578170357196951290710260941852101303657211164660858102486177528802744722819132442752245277862046326143794617044899844669597398878637536202132316592682186328292751262555550179932244164718400133505467305501440577747152140241672072290088850789886212227143214338838194947932606963695871271799680525115296893921053689537901123600478964718131213787768160562550389702173461712940581824168816722672077622306401614311739337444243558899287779767634121558404186993532820051103518886151342555681125879249224292801309746987233784134189741969233242456666098723119967849449715701113370564578774129412092025509885558802382031395482922887654908834165860546746697930340240630700284922255979017807429742625926904288254978730865672935167672231917689674856112655782569109217120423870829191191964444174363865108794295948795358047807246033144399375492095541783447683241620158729653942051894248406584183388945694971340325097969019016332880930000024753140681921459175376185932877790249655745481870171792341968103465257350417933235755029220085304532037449271710243037308021222738458203341756309865963697552051609167729025207362183403823701408637996778539642871922115989030851841568256663805986170255309030360748998279623568444013363585073599487120483575424059542113762978524060349135045809165231670224345505066558060583553815505172093743438554636673173605229826651692353466538116057336549063679841675390015183306273822837105557715326602211270342154920613512701810738268106941854810572961112883383922660146309400866545479804099416144810797177960205252559490427886432016560914969220067103532574128452717671947247376131976976228364230310053375027357729007183647622336581647901975719493180580333648801391883947057973666337376896043032497524771281011505098672299569930028327299495005082806106814076318412036200318390893790390469559131015708274831504057107654275098516663597193579136181310476926325610969712899706042166113805463128377911548326120078161912214227409218902726648365018216541097354020782321612237917403323361031691570124874757300449814332181847426935482374592496745328311086161163172211080221081943014027201998638774865385732626722169292555257356400311742407047969278547585060889201368142913051181664780070360346745358721617874009978888749372885512403101286233542950238890569999106058741872465229609798133005224113545132026169469212225247684733343367614195055041391705822071878935864139082323791920797014354867035843484771198316231253244398842505783364849669236345838980966762177183825862628828902542110193949052788125257193336319776685977167862633357058310547576918619670444611209660058766173845981629791736006551627260442088789230648320715863530055462671689234306793273221198273435889372137450268023116731543246458042151192774244364978700880294859898775903863723209115876185747382311219491340218834502887788885924435393125741769784956308384726424319767952128714156320812752726436556463560535793166237031992886406423598225384143269944435346565781857539899806604464915725782976857253335139029295817841479822548654958987310065691972963470510583336744188528112842250840812762592887262451003565208332858710021368929706654084726329642520487074893217262738396398912611800214250421469767928069427751770373740734820024291455466616030157333036517947983662206302684314860458690895438190384252581679619915802777541859870474996506597840568930556093828848800484826670437119049744166091877599184942246978625359089456937532861523906272223422464526335853803987941900088985120735444027532625254069459963318660786403328943334340655762140546507367204888296493160899077629875981599355486519992607441015296716890135896600912373665200724516761304424270465743323907624057319848227862971096209006545710607982399967836570766284513480978425311643642723194826209542409424007827942299314985897680760223478233680674088147194328527095988096369691623022061232764728825013480170519104594876111697079436339962540840069190529881990141657166850655179627691716193224246876168860159343878644209679163988102611325969459848879637008221427127022925869663497943792959893835948283513811525235945265950666687668739691958082018048274909452359243082216106879221495832117968924328341019898050453909730366517541966165872759811362194823941533063238138090667875871395829627939067847985002818781625273456574832312466392942909864591607773343908305569629140742607608375188224572460634747117536002926778336609835213857919243238510746810392975377440218732216123935665039205683155187461455972969414609248633626397874449207534395427224289012807412945825437500292759294838448504540933233819427744014205777853365294052662242737248448483756128264221864876146250063683011205528743207892599267670824263690550895630674180334888483293522309855516541987466132932907474185851118866456190424963021083551589507300486840312692077908436120466630070102816424296010606081673973442758475356479969162375405512688190018697779193534613559260336529018535298412894805192932391369632537737396183166878496164891738532133505019529518731270833231694163120250591409381147881587774817221709202238248615850906068521506334030229007397628269146753798586661554132321796261278998530531642480197150209444934868248914363875182366758599010302358464721935724454035435891898699455950625968720666587090928346839293183427049165852607310841305247775134003613763759237489275001052561462795351554656805251961931619530317206926870195272515440643836187622876435364800626156240909731952943319497795005457295715260287050149966109891464648450223531019906196048881056663941187161142939935970796122947048932266814142665146666934349317549717314446194895324647610134445453201799172801081530330614217288214115547455235650199697553269625448523161771438302654006972524862245253462416429261366090029392060402096139183135946327435172979303210163232546156830409009744707881289143261248509811211436508877681341614640406918829129123274083770447687473007484381783712844465793285433994627997006949967799596843658962777889378709338592849595316667626592328454790306734152378474295308914741375251573438296854131946042418662821231540815115207336926252639454910403663078919087794568931788225107983357013116971651677445191912619652444884813523227571407002660650867301329060994936190039096377308555222463730715833808632853994697794531113297612117512934644676820424509096478525660869869881183900588125749547627495328634179974219417547504034347725694387617428247623306049319932661674942713634897304314079889088958861882180752197260378821667830305651936732755121622062028629031329914255655861557121169018119720554393588477828496519169203785235178880692438466642909437277851291335046944345598273422125022128098882117091987889819697788574812743802183389210528689755639072819279485894437560975838172812891344644052242324158862252516511060756663419970846072151393238732943834606
def dg3 (r : Bool) := pairs true r 751 8030025594030150004431545412864024172270432886789958345337261876337664015413945260470044175634375563455245040484206664523902239492659195178568995910804057918756679728317622958711345913941010486406043510765931981760270188785905060668712645387703183426748021364440093524944086592115071937795168340925507224517260098351766797082704215377583815724957908835114113168407504927091951335846249469772683474006101259403365326542232134426287060762543712534134290505257845225855965393897014018660836719897470345695302317587770099713792356863186008128337316210852126917266311533012152522697021214443629230661399322300965945469286813489711148733769339406285065017547990726748016511772592217577268361774719560456713946982098046654761103672879835293696000484626299082268746353440866807423488556177253629842802126604329023213779097914260136757144615121348973762142118157008926716532185575880787440689035787144510136615813110094096682217313128876876330191307528633513391419259189716748109113037185094782160478083111977488917284924546533983913488385632992122219779145166053487656736193086373402315551103472362518056143105427117997805664549898754275316032525915353425225091135669116822463348370091489451067031430335305985063725985438842277025549603223093164910693393902572470025337594733366097939041755103731220176400337175445575576546838013534586798525119523465004883904331265368408376523415372095857384860767438466112822784358436859717081895596992685423281035774825766644276362222297790615592213837490461679847664168373361915764875087054943322993831789438163030105013310217245863373824074660553910835491892030002683361261938547423925751109234293591551841463896739115414229614250976322982760605048166143258945860176950939188207523423580358062379120249847504896797310865777479408856020568542434896083416079248320773526347077957132995029358745450734798653234881345370674282734956351344312443718298474649366412474672651173864782650431101693211104526895747742301698442007658580337529106484984238372607673598444935014753321563759024573410211747523548551793607240412607015785577878504662986329263485711225680089676045967466050666828353169313368414235569894435858606838080657571643345351051381320732636695887127064102253713336926857385247785892320038506104781096822737823448131957714092995714095140055602302237617291308705769304324768899433437984837710692526880251454464202389047724671262053396526848597220968892769312813019957552231774115282130997290432094308671883472668795706120977820674328167558530754006854371912957822950403318952158964618944406854022090952006689309156497281843667611257325883595681716110742220700459330209318815660323612877414295431219327904025308104488279491690874505688141993671023236953393093671844488763109168513759303194427096809687143499596137527874087378435057647876227543716499878812979749262467888349956591651127814300248894501625075344334645992324458009891625462329797335983691382193044702357806518392366889634938569264943706225673352082292675594373351682754607246053718977215458891393105093597390602317456371092303502058501627247309008660735626859599881097320425891273290149612766240753810219684086190124567705102071068858915348621813350387322100961147908269285365276784800067397824833633886727341270910599630169896669170254929752184358585398305502904566421411020445563401926877227862479664556625945582405666282132084123719833631732685019233915341124010967384934316161099908436483333363017264413632248413948048600443728558629618403222006033686567353649548862570013103025889188325162916176985132136062564803084826403533819340927832317050828557752596309766023742812207775590169936676335404647540768249223854181782793631587092142553707032104753445410952992164930802862115802583813780142479632972793002977094538946652743323196412149804118500866908164087079254595371191146712828399804262985832559962059938259240452026661031081675414742295025324939882674931103005649261761651208741641317421408973892648963250068470578484601659003366661927588957410711947162475702827830337996472615436509316118605428204092379643027428314091198829457484096989237406011541378141746043301223391798565444823910015291650951678863247747698923876975233258628729057368821392161705215578837094826162616944834211604421265981224463518527127846517557580316608508661536086941455651324196983364851355466901978444116235429347474866741624342035431540231783494200414401430719041623806547544723918427129991114128619756850263551319478639648174133339114410061332349056641256651091289371941781172752088549485543966842139184899847973973510961882946389847531352629579977469042179398556589296584328324643875238618869249602438910410413076984159579186150754688015455809951941786514512250992998945319150762110465779726327567997639974645145937324542603474711027095532082315323369431614049687348731588658332188498897145451709898903775943909796343134137411685917571200703552757553118863031571998895697587490113821234729812773381104479237910025008126179400481657946959696228611131942825975565299232110334574723789530807878618487203840719844526081011510883921347434256028169246309782656943354261462417661238954512346297496546313240798557354783640258190352295428525239170438917182300529349505316488508842075692846587063118073749258836591503745319821871370815386770742413431898040723287483189896196129953295382491502660307829790731348902830003825106133464476466171317374925439183584808399661329915400814683475330139380019480386035401414824480146036441783748622080680712683552053295648338219719159456487488164972574965453244579784382335197696314784403935188344809894305606550584522747067873924877664512931960847979748193912766840267655224216907004491797117616368852523396651157244279726711141157998999112555354905490136290765648989775903762297458326551092946951236735001297200832695273436643480859624955796115010788415355982341052615722991996323233779316394251331229641835122766182062652189103102798664219353003743899616176706033315438695099170400264197197411012962319663202873495665971605691741391585906743156354256105203232818193288147175679299316877307443042071272956045314939723219056309633237041161578524705749753507322577983393593314541657761034134712717544711137426159495155415278586339979929992458739493032979922516210560905418602563277643948548945200925268012633049035533940139507697169268896311195450710942027990642284954602832357321680466279458919382558235317859045229877641577781409927070837368777460171591585312026272480179155796309362899761558315492433959997338130412322667723243942904643916059735371089277475984315107954627798871388779038496423617650156970679791747061696209743766057010684384637026604452207589386165443664283134452989391900849579757109759138043114177258928668253407932633429584373265976312598739860761812036503987829957730386151559979369801280877991594943024288875891109143471562398121591855158714368111693940092244018496372048011056390167302765743643205844305836074604696749768858751671022315190531223333570586859025556794793639054532636237190749761399718969626558039081007743745635208823917314955286420008076771564148178319
def dg4 (r : Bool) := pairs true r 587 15169485279663102500501901034760140225810718497017841316214737584785435103482169935671980715850804331478949067082843926159874262706465045585810472219565649772097855480750737897164485039509920962362792971507554527266142276753529265188631144703823468349621877983002908346673507347657755445332144352927342139293321824795997671020798164660632249318463853410432912733332359874529393161499539522049905323678516955920430716970198700125482946259732233381504411074931733823301474842735348432309905989943573025271748868058632372585548603332838611605000219269952981746788355278270805767424903905784401212589648552591058932845425788979205747607039319321051945214783382549299815169915957769030925297896359413892531298154597991357899011291897322584434708860837411877486561829185007857130018717635143932265407060900516242320658816931354475202852410118383867697301020057815478596078429927875266067895667236908404972058481707094014948639209162237504697675037780606450522522646357022746720693629526661858644533162039247299592633016937503488825298975408520205779083768169055806817492550010574420573319893912674095445716545591747503767774757704863031750607347277782908480643469627039974233052385440629234382967078337208258319768688740047880600782228477589614258863769596798555103159382213557539899127635564885921838472350427524375930258591056807909254999480679751720867752690341258414712070227892445219543960640752851310121228775055487527904092770898943387605888184132093515451792082093047134774531324882953822920879172527181937471259407034377965107442647828226709143876596538704112714282210514490356719795194090763472653410761494992635338048172450092279766404267245943581806836886141620661753395318371863933063657880802619229131310861464824294371506780369051720864079382259427457309217545786600117078172239604699468909559335305741227855818457196990903866788251292435649817283417799075015628748799972281846637056998288310103638216545944543395260408756737772423323536746082974449049581999816806920936817277990917066469779033412197395428463123202014343584703814547590474993251540949220486143172358203364972669867516975221349412554484766478878231425847677566769017681393703015961374344472827088055493559611695962241144948661850812278749275499290476954151966444979538899138606235817684743370224268108870878803745955834692100801227073973437783588585861557537926441903513734084329109287135096783118423834177649052027302633775224904219576305581645382093593579279853289631800276337123460140105361522703508990832896758170759571807214774132322902105670202125491500810429524124010503473255995592750536398306663609810343619222280454865255484200142881864419208300160835785208536971868420977336049760286536980416314964150108685686757198467513425257709017278887910313999874471338338334651361640515947890503017857076244506010812607316128062813742429227517086382510720893374594035447898166326834073962179882575778816168939259910166885217775066337315321134555807284531967955512985975419335836426852465794588948948478959126127921481206791217319504272045057966430178023375906788961350284794287616886137138929684911066416235353932548683485821433851017217373660443825544446689597292948785970548144140181476347535675433543144796068092398926821861314548733582952671312756887951752743115720452314397960225310540964980709725557773389275944338122935295157002721052908114578653669649346693064060886023277612037246417965283842778997004595538478805091711031858187582535211468929815137697151903332490164402272682130436723240075543163530551165953699215061091456870422093095707019992232242041954679841284489656681529296027788307090769919517944136857066867891032594605895941854462844200658049166560341421472768846624242992440642931368008609245043610519555429289541200598334538946261255944889209955855419125965499096237805305644744695827381467687276041176450929988890842365328671914995448120157446533653079134397898531200666184017580404279206887043647978797282984477679186378920426587803516708147235654224576854546294337894487297902009022975280387268954799334198619629735785754168760636984474050084209609516876794145423999714843683405447979502919667266671735945336795546528243748366758089063990658288782694973108314829289500858265554289983574797749568141547168504308561227854186582579555017248317037616203730984884361366132812500580251475319819763650333082527806453201672114402394365670923513691158972970304977621988368523328315322999607049317755400570496061272970778090199334967716646350844940123957324094523046727775258443152296962076539586330617081533664436109159568829720298630954343434295752443216918602419942502431619684035665923305015385927471480705703502767249842289850861956991232131586425733575741803735129439110872156633846724056106216795899441750855629843744945765579650311661617139473770197892964678202459134476359439751111052407537163998066508430340644509560072724004747372313423453084029062292319576612584671263648077120407299856572985431238326419457208764056312026331921692336896607417803321454130254505287040115507427790285855133298756363141435101723852314277527502092065866250492481990784376325661732872066983582305566546536588870696001631218468130995425002031212925936987902972358653217650119361593403656539017773463376077684051113207194351562487409284214388600725659209343091944994294773627555390125232391968633179821697600318463982382382339123670898431499193096787597015914216872193669292116403707486525463626270652613650576483535087206376010735640938861911486479019432272135804631666793489448552194207648267663
def dg5 (r : Bool) := pairs true r 508 139782740438377030568332276067406848193320561360393399495023902839184003653304307799238167915077989583109531685993704121406757543561724355108405209553535753347274628930671584639207337164498872634030550203855167078621390747127688645689491694816373821103728440558479511344524208820722108583647437650093703377598580268580749548683428207235427623880722550314261376986980716399757655977633415032982317741553102932826161184387461905308973183803349778186453959578798919570137947456729287575116801031022708540479651809331513208494898646753286519361401081239071829354700398513824706237989439148900412882141360167915561838144358391132227921695966282877775872988104214213110249760289359706329814706942567602308608234346721532732530437190810112156282306042943945649790586403320063640983938091290960139715140992864687971448627393129102456237683360454335201441741501857903619041197223540852799247573866026570134550534976776375973350831130833091180152798509416277233198335592851613467009256588460716099010446348833658463590208447494474674262984336730607527619129623835304667327491829295314887866359897308723111270063259674945973193159112489385048150276282948229245077142131348364972536812017470472240637459608279414973643897762231800563297522946991345350380292367862064578172544555519907176140359919754091673128327465162488243236150209319501189190874134291538412250347997216193049286433943083348293975741105791364736880196784473497233882258861973725898954504989164794570538028366499769397395352951748726187678045188235571029016574939261954162375010675707232372294384335721418467821771729148322702106943634931683332028350914362321281002348777316267759051445573574281489820237594748810452933272029971012987778133776199719229357320230078015786638813158066147524399000321413503413323489188489785151547464216117283161592698403619732268693771790329460875829460473007221634808287051203536529923247353703313953690059244207387606918410108354241867211943010629618722850010192123446899815973474805695463202953947508021752819015229583977972763602316393490274991583578940344226216960491680324143074439405532736465130015715574511693641736357181257335536542437215869166972962802812821653014113548633993750419142459653976555609084727736947672329365837212541064287656990502279940140565226426572742185943041108772563111580996434127714578346687181265329916701738672611447963534062611780791962637547407297425784492157312041383427744983835611836565135206109173287047152018491534124424352023744903868664637695367087347213636672078044882056490817634544519860534007801697758022332929142326920054602607747919853270930703234252998790900188173706546459062868105402663785313213741752690778699898643394341895019105455150345349643295896825581232250718848179698813406533750897336905203011666407950629456556736814802634455232773816236366052622873271577512727840900567207323170077438397975038927998060030235256732348589592248475883561498902321692572349256283607702024789657147400296258159107814665590792492565390171136999364754129036877874479694634309335024140836659207317323046615438697791444261555756316158350979156932611880115395157751542816069985347363136598909361105619471849197023805749575826074484552581585652904825795924034933330021832736253770238662438101196888874110539511925239455349067373069625703244049619047384777302272041233724335964425121199659794085499187556273365352594883321661324098733069303703214561824187958022058766225636690617849861680998543003620926004692212596849545532808648415617844566587799639600911646334168597443911404205216010992315033070805603173752274491972765743407335621613112809602611187932191737301383222089703490178360224564313742251802989185386030905396310742616746225040500399309947294260269864538838385856938524441210951657506819440608848228994916171614790993538720321486543443248342328837751838130860832906813089526509812529175686189525036191326860837774801670081248234711200468298598137694334718736699678444489396262826621095925094267524770366409821482111288767671750270218042574491253115871034294258281963194111243225067777916165735952124061877720325600510883607136596881968486153117663004866374232324550679285234139202099868115160905619746823961599914432833454987377808775589612459315087004697448881524901875039359964739154308051540579993468151104875760894886210557929933877405375107603715009340559153795123639370157188545141738636968115116277074241876467565703457413594295188213416665544301772942717025042346096968375010423036258887197777557996483298638499997715508805909038639912657689954905941765356522945226016039185182169753985935522800266991949505862837789420171155186466195210671187759004426747874532213071552336577015395913281624191163815497038732377287814074718914518693362228040337817574393627996274385605759454386753115802017676687
def dg6 (r : Bool) := pairs true r 452 15065722810348198654778382133298056903316909131813866416404309946522326587578147569058914566228383132555921938330449030772694497661913527871985712400923171992809494273847625686519664743887764401531360686062186733513723754808969767626597524106171480612226686632429198463769874987980105904074521546893732756481704056476445462483027442533025386581829498728501655638733459011035966974317689186907603165515172698358045504159379613972782041764783278561543919877677623160263700452068243319503643130449602452658709121667271230053281238923233659309138277396889637798870569055698792504735350659222818353939815989650969885178109115170689630995990382986371889766742549519881135319870059397408514616497451202452155363622662102093129732704970695918906376688170350088069811741652277919904440831973709614232939088276324766490469238921825222232280083233296712860232116411959264953008226299253925780121129723143225135401868928654533007280281452381606066151949895231099112944630377814397178726991024332135568749107467763353978780072376416078679457186609013924388335161127076380503754088304666894623130902081555924172106952300029419010396766768710965111631481463348877925242304190658427418740993163123966944620114490815064354946991096826808610628975181530041866217572737337097537519762683341369383913006784322309994130374052667386550126182329813416033657443612717254757291949398649991167579905058275945508588536743383799126581114714650558720265649805462260834217988959231987704087148291560374319218243956154810180073763305194206474210144698597994093755959544528786143497369157582575962165281252745582326328995301914264779945404616966377734864848984575027975563381059672987012970726065472800889347812889432570422838724048255367306676197053544518923533521941198809433009066825568717184560108856395937624815629111398781322158880562539786768325274485376648607117182913856344790145449123066326830182275741172891108063707180328445612578331697268643732607248563657177159551841583378991347095921751085411718112086913642614371227210460953734118196026351393488081989900494309206331727957829802823782701652666793518187234410247081127198822831821867402200407055390232434247459495382793237153318381733938225182547256868434801628982726436034085491772081857325858013036876928123445225362389981534391660498218797620937121845815855838908547068681351924367561857823190700856578959650655851219073042787486312385920709056744276808471941765031920867116645248323754939543749659577777193524808200935210908931432402385245599793651618536337647261971792805839704381265525446786508571422651836564030898040960315640599369718032189501435578518862989686677721560963222106341788417009138461099553588683326399882566843206429582120245885207822497015872281211995194818539517834116420617555795221946876348487918450292347473413595496365375171237646698911667249792276500927193170671216359739698212137976043489066171401622961455438709797533210893596321810221791647662444615935345903379867304066018659576085810425928647150398872817679446175638310981292925934500059702232804805372327090595326182674984091183728374061095523870423148468293316507048655612181794378171128318889843670791358180409572705875400353442002909022248265005101468159015541094795815909798935291324732888931251495510124818448418753795224112747081722825882807714282451742603245225299132145278091057261537495041132366526616370481403102759255236169165137962333296814880045249966918639979696430581788249769092629160856273192313753483322133301209609010393768444042653546846320691998294771860871364185619840821666485908963602493948779211821503413018387807525417261547481291748388643761482684195437024764239167604937310908743009884294822732552783797980366609067144597179250425116430496586547409432168830205219446375114269661568735576340253105570966014473700654344260876204539074037817177227980946681522310814799358833424504940356585963494272203031681834054803511910380767891964801291442206421844574612104796802850787033840867260979610732062083794548870534897920307960765939161375048748597187126705424584185114188349371572154198497771694246020666761533271152701165832075051082501693808903767913153961989344640236318155443496064160780031219773314394566347767314916677471743452937337660009810743137874907007623570603407
def dg7 (r : Bool) := pairs true r 238 271257711035256609673466724775815428917872890980923116425384299393885626758407185804399334067961260371358343981765167726379694414488929090148229461349734824901657975996691820463734250757747107291108116679122127902882045897628213915882680845492559686581337562956305118326191838173020460829079682747921264786027600834860711415836152352980016209591004036158222628601881787648784737183093013555575222429621287509923859386156563842363986663635456123869054503005715265864040899238212013685425798591221467931528703250852526975210104690789521924936478272840902656185808729950065731085473067793491764447401389787496999352750922948377386495006437630023298347391700078006566894542543429459883023101878084209961251736566841631078644171119355482302089714586009622590938685244240593145763498267350430750935841236980037230292331545178468100467197595377732205362973838867984200831921233059206077005337139678607437228669970972582176776735884470853134015793426341617495085487755939536322997641402848346704325810482538846313637563577518368087800510643594319505385150026962718764094100305642368801112157391407947125506258641404629695107835394403155944654147464367645762368306554772024300283184752092841695827481544136254132188473860454872940294749782736528101832458053637593938880540627040048942445933080181617802506009438594919841032760369640727808152359879850865864462254137434321779263726359344766869285886998557061938584930931326971344660298389882526447820608940575500310660106648666623614847580936722648562390370508171681269420520751663600599490676612362479180765050780440062965748057141676933151819100245132973340165899349160782436425529889542910840891841892735545315876650214882622884918801950575460466417575389238536511678311786281192854123084489831237720113312679300755659256051778557228326910860620864307006532078652086560854368414261338431555448535572989865289943917770786399571650326997426685599089753088433329805703942931327874063090203516928107563188548930102492352498828546143636904054926661788715003591006373184747117860141325054875824562465814876388678967070918076814750395351141447208670202853118271023632858057492991510043716096681778174913846131247014266405265265166619577985141080463784391783153861014556369303472913869
def dg : Data := fun z =>
  if z = 0 then overrideD (dg0 false) (dgBase 19223717343397657222652146367047223096946001697708152490678053455852516183279559258648090972144102739846671838631520119376732283730737074782971483300576589328885899585388323140346922985430190891944128534260832785554471121964946893432930019091035973671235734590558090051707987347995236149279398646466127166736444735504348314467 0 4548336324652170262968431505683092508371773262075493254) else
  if z = 1 then overrideD (dg1 false) (dgBase 207740225246057439952233076758657325816987508166213083163603278294137724751826884234236780684579402699 2117941953032580345156413555466584906944969605 99587137) else
  if z = 2 then overrideD (dg2 false) (dgBase 958032692232199364896988241489811504718825386625953074343601138238707930801992779648546610608128412653921821837499528141 459255453335223161230160963 99587137) else
  if z = 3 then overrideD (dg3 false) (dgBase 986261957225904401624653152864138180 986263224876523519319994924241220676 0) else
  if z = 4 then overrideD (dg4 false) (dgBase 986261957225904401624653152864138180 986263224876523519319994924241220676 0) else
  if z = 5 then overrideD (dg5 false) (dgBase 986261957225904401624653152864138180 986263224876523519319994924241220676 0) else
  if z = 6 then overrideD (dg6 false) (dgBase 986261957225904401624653152864138180 986263224876523519319994924241220676 0) else
  if z = 7 then overrideD ((dg7 false ||| dg7 true)) (dgBase 986261957225904401624653152864138180 986263224876523519319994924241220676 0) else
  if z = 8 then overrideD (dg6 true) (dgBase 986261957225904401624653152864138180 986263224876523519319994924241220676 0) else
  if z = 9 then overrideD (dg5 true) (dgBase 986261957225904401624653152864138180 986263224876523519319994924241220676 0) else
  if z = 10 then overrideD (dg4 true) (dgBase 986261957225904401624653152864138180 986263224876523519319994924241220676 0) else
  if z = 11 then overrideD (dg3 true) (dgBase 986261957225904401624653152864138180 986263224876523519319994924241220676 0) else
  if z = 12 then overrideD (dg2 true) (dgBase 958032692232189904215189272493435749618007270189441420281218478023737748067525328972795799791615878138881925199627776973 459264602920283721167762499 99585153) else
  if z = 13 then overrideD (dg1 true) (dgBase 207740225246055388493881149507418648444708791876850725753506625702606046467922396930870974223146253195 2117984148046099457760804488577341902975628229 99585153) else
  if z = 14 then overrideD (dg0 true) (dgBase 19223717343397657222652146367047223096946001697708152490678053455852516183279559258648090972144102739846671838631520119376732302867000015113824385137231259180271390735203567006213324391551323784601487566550385331975692743781423415304805313391800470629104344563669617167758859492454146367962296490605608101321385099056271813603 0 4548336324652170262968452421918013983031208718847931334) else
  0

set_option maxHeartbeats 500000000 in
set_option maxRecDepth 4096 in
theorem checked : GoodTables false ax ∧ GoodTables true dg := by
  constructor
  · intro z hz
    simp [allowed,endZ] at hz
    have hs : z = 0 ∨ z = 1 ∨ z = 2 ∨ z = 3 ∨ z = 4 ∨ z = 5 ∨ z = 6 ∨ z = 7 ∨ z = 8 ∨ z = 9 ∨ z = 10 ∨ z = 11 ∨ z = 12 ∨ z = 13 ∨ z = 14 ∨ z = 15 ∨ z = 16 ∨ z = 17 := by omega
    rcases hs with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide +kernel
  · intro z hz
    simp [allowed,endZ] at hz
    have hs : z = 0 ∨ z = 1 ∨ z = 2 ∨ z = 3 ∨ z = 4 ∨ z = 5 ∨ z = 6 ∨ z = 7 ∨ z = 8 ∨ z = 9 ∨ z = 10 ∨ z = 11 ∨ z = 12 ∨ z = 13 ∨ z = 14 := by omega
    rcases hs with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide +kernel

end OMA.S_oeis_a227437.Lanes

namespace OMA.S_oeis_a227437.Lanes

def kingZ (d : Bool) : Int := if d then 11 else 10
def kingRange (d : Bool) (z : Int) := -kingZ d ≤ z ∧ z ≤ kingZ d

def inBox (r : Int) (a : Z) :=
  decide (-r ≤ a.1 ∧ a.1 ≤ r ∧ -r ≤ a.2 ∧ a.2 ≤ r)

@[simp] theorem inBox_iff (r : Int) (a : Z) : inBox r a = true ↔ box r a := by
  simp [inBox,box]

def royal (K : Data) (z : Int) (a : Z) : Int :=
  if inBox 7 a then
    ↑((K z >>> (5 * ((7+a.1).toNat*15+(7+a.2).toNat))) % 32)
  else 0

def fee (d : Bool) (m j : Z) : Int :=
  if d then (if j = (0,0) then 4 else 2*(j.1+j.2)) - 3*(m.1+m.2)
  else (if j = (0,0) then 10 else 10*j.2) - 13*m.2

def kPlay (d : Bool) (K : Data) (z : Int) (a m : Z) :=
  let p := sub a m
  let t := advance d z m
  decide (-kingZ d ≤ t ∧ t ≤ kingZ d) && !(inBox 1 p) &&
    ((0,0)::kings).all (fun j => decide (fee d m j + royal K t (plus p j) ≤ royal K z a))

def kCell (d : Bool) (K : Data) (z : Int) (a : Z) :=
  inBox 1 a || kings.any (kPlay d K z a)

def scan (f : Z → Bool) :=
  (List.range 19).all fun x => (List.range 19).all fun y => f ((x:Int)-9,(y:Int)-9)

def KingsOK (d : Bool) (K : Data) :=
  ∀ z, kingRange d z → scan (kCell d K z) = true

theorem king_bound (K : Data) (z : Int) (a : Z) :
    0 ≤ royal K z a ∧ royal K z a ≤ 31 := by
  unfold royal
  split <;> omega

theorem royal_far {a : Z} (ha : ¬box 7 a) (K : Data) (z : Int) : royal K z a = 0 := by
  simp [royal,ha]

theorem royal_step {d : Bool} {K : Data} {z : Int} {a : Z}
    (ht : KingsOK d K) (hz : kingRange d z) (ha : ¬ box 1 a) :
    ∃ m ∈ kings, kingRange d (advance d z m) ∧ ¬ box 1 (sub a m) ∧
      (¬box 14 a → if d then m = (1,1) else m = (0,1)) ∧
      ∀ j ∈ (0,0)::kings, fee d m j + royal K (advance d z m) (plus (sub a m) j) ≤ royal K z a := by
  by_cases near : box 9 a
  · have hh := ht z hz
    unfold scan at hh
    simp only [List.all_eq_true,List.mem_range] at hh
    have h := hh (a.1+9).toNat (by unfold box at near; omega)
      (a.2+9).toNat (by unfold box at near; omega)
    rw [show (((a.1+9).toNat:Int)-9,((a.2+9).toNat:Int)-9) = a by
      unfold box at near; apply Prod.ext <;> dsimp <;> omega] at h
    simp only [kCell,Bool.or_eq_true,inBox_iff,List.any_eq_true,kPlay,Bool.and_eq_true,
      decide_eq_true_eq,Bool.not_eq_true',Bool.eq_false_iff,inBox_iff,List.all_eq_true] at h
    obtain ⟨m,hm,⟨hs,hp⟩,hr⟩ := h.resolve_left ha
    exact ⟨m,hm,hs,mt (inBox_iff ..).mpr hp,fun hn => (hn (by unfold box at *; omega)).elim,hr⟩
  · let m : Z := if d then (1,1) else (0,1)
    have hm : m ∈ kings := by cases d <;> decide
    have hstep : advance d z m = z := by cases d <;> simp [advance,m]
    have hb := king_small hm
    refine ⟨m,hm,hstep.symm ▸ hz,?_,by cases d <;> exact fun _ => rfl,?_⟩
    · unfold box at *
      simp only [sub]
      omega
    · intro j hj
      have hjs : box 1 j := by
        rcases List.mem_cons.mp hj with rfl|h
        · unfold box; decide
        · exact king_small h
      rw [royal_far (by unfold box at *; simp only [plus,sub]; omega),
          royal_far (by unfold box at *; omega)]
      unfold box at hjs
      cases d <;> simp only [m,fee,Bool.false_eq_true,↓reduceIte] <;> split <;> omega

end OMA.S_oeis_a227437.Lanes

namespace OMA.S_oeis_a227437.Lanes

def ka : Data := fun z =>
  if z = -10 then 848936580655866155799119897888951110362392576241761947862650978811671412771348389346336164182782580603907964497568162822662418993403511502764820873973966586536743579981393093379306030147482426609880885013570561948805120631328698740520258748779929964853853354948099451446826363373005441102734193488201921368339207603052387338551296 else
  if z = -9 then 22471164185778948846636835718199802576491342944052858064978215469846469678689660884613657226536465844478694871609088792280514223805016100596814485182549755782507121609225974666280601629083843199865019221897931201007498350485830710672630678387452182891105260919424243186711515765610179364153366121363745538048 else
  if z = -8 then 594806763391113225119768181195633593549540156752726376254277095714479598866390986264112835975256414999660030629946520975044797386530636006371395643656135117553764584179433187772394703124766382909341599609963697568635520466243959308631795665162812731449865752596095858358413933309591552 else
  if z = -7 then 15744403932561434696698851209573526230992176158240686187080077431165145204130391421314774779796398826448287387049135331342245036550374326287190899178049473883862912393487078033995473459134792965333876727360527912641435024553001754509154900701060300570467149807616 else
  if z = -6 then 416750902054990892130371316926232649445159701918737753413584568454756397735948251267871838764871920730203962452024063584264783469339291330360599214926285725720351511455292751774986556002085507573480765546918235570228111193259420966344196096 else
  if z = -5 then 11031304526203974597467530283745537398258985963720986179212486487929921504495023940326114900521163921909327357105252040579609615963813626909734003286563090510367210882199093105344380994844697354851517658650486033612800 else
  if z = -4 then 291996199527820493993073628140048817376613577982817155430511310418850675051341925088892935115734665190078469750375861293663701738328343053659943975248832137924685088245791627612790918111930875904 else
  if z = -3 then 38645375230172583446953518909319873442989273297064349986572352514515191422895604245361937665819225779624636160315021771773650786610429876557429086734670807486969808148234240 else
  if z = -2 then 38645375230172583446953518909319873442989273297064349986572352514515191422895604245361937665819225779624636160315021771773650786610429876557429086734670807486969808148234240 else
  if z = -1 then 38645375230172583446953518909319873442989273297064349986572352514515191422895604245361937665819225779624636160315021771773650786610429876557429086734670807486969808148234240 else
  if z = 0 then 38645375230172583446953518909319873442989273297064349986572352514515191422895604245361937665819225779624636160315021771773650786610429876557429086734670807486969808148234240 else
  if z = 1 then 38645375230172583446953518909319873442989273297064349986572352514515191422895604245361937665819225779624636160315021771773650786610429876557429086734670807486969808148234240 else
  if z = 2 then 38645375230172583446953518909319873442989273297064349986572352514515191422895604245361937665819225779624636160315021771773650786610429876557429086734670807486969808148234240 else
  if z = 3 then 38645375230172583446953518909319873442989273297064349986572352514515191422895604245361937665819225779624636160315021771773650786610429876557429086734670807486969808148234240 else
  if z = 4 then 38645375230172583446953723496232866951856149121420401711519366054643069114444946951072443674181501071784316364695792140783472717028187849061867162813204925324035641181208576 else
  if z = 5 then 38645375230172583446960577157818149498896489242763504993574036171541061984752387950648686117161115107513446142339531744420369931023029939882690324915565081774732399014313984 else
  if z = 6 then 38645375230172583446970704210011328187806842729802977005496709915443172874157773264976963162653322020576154229245218128540184343502836660924075672397659789320270783155535872 else
  if z = 7 then 38645375230172583446977557871596610734847188659130937601172350535957710908476177725957912915214400118347497283781932196477172011112483765543734550160444214781063491215163392 else
  if z = 8 then 38645375230172583446977864751966100998147508209065242998543557872529240223254970252457373881691247872333106000716189357622841714224649979118472908058094378162185677744111616 else
  if z = 9 then 38645375230172583446978171632335591261447822213660160154285046054694335790351871422343714908020136428352901422129798102359339343166680979380421549345424463608521672913584128 else
  if z = 10 then 38645375230172583446978478512705081524748136218255077310026534234510888774674939364340701611037682629386624059763481477994312124931268965998638410159163512792038124864667648 else
  0

set_option maxHeartbeats 500000000 in
set_option maxRecDepth 4096 in
theorem ka_ok : KingsOK false ka := by
  intro z hz
  simp [kingRange,kingZ] at hz
  have hs : z = -10 ∨ z = -9 ∨ z = -8 ∨ z = -7 ∨ z = -6 ∨ z = -5 ∨ z = -4 ∨ z = -3 ∨ z = -2 ∨ z = -1 ∨ z = 0 ∨ z = 1 ∨ z = 2 ∨ z = 3 ∨ z = 4 ∨ z = 5 ∨ z = 6 ∨ z = 7 ∨ z = 8 ∨ z = 9 ∨ z = 10 := by omega
  rcases hs with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide +kernel

def kd : Data := fun z =>
  if z = -11 then 448238514586297330261538589279332540359313797977801489447577315062299842539487580813619621283038300033776969147501632000005552895088216279558510131382320313445634541560135804100839253428631509016247189273121284678021339588994850256863424577298183623530825754328570256271982416924377057846955136716226796471095238639810128326133022720 else
  if z = -10 then 23752020544368348930873484128302661798219089282534808668405779872782530057611984010395276436650800468232107355946845532305756749295759315705880871704222750888643284545878248338079641601235180186043270432494087140997285394674932110722922426238458078607906414420493985462608922723023836755689599738805250284322816 else
  if z = -9 then 11876010272184174465437056428819638780435164294687476554410065467469202720173508391071189866690359143944502689052608351392915189032264901431577821955214577234180167322515318473561527879196086581695181301384623220942875315492313068151677794436875063530901836909766585010544124869672310057671628391381484986957824 else
  if z = -8 then 23010472126237643618935145123126848368642026365614326168961736890700433698012200615994509180268983682846036360327735672881011035668593534879874226725359580332326555228262912730491653073464467936392869559144743074986505119886233521588070417993704404123673470423906159278529150374205276349955783633000585096069120 else
  if z = -7 then 11505236063118821809467886619534494692103876134126591367262374480925566762559171213415964286058652561203633407518773927193371266527848918129734739850962233240163073681141664527227474129701180893441046918253385418751085003218414401636106247061921952392630389296183901453371090997440154126475547690980061430677504 else
  if z = -6 then 19033816428515623203815735793440451616396678209912703192141954661875761468981677605072989720050744988091666291141158646821326602285556723236424519501894012441261398923717618773160890612363211544397495074416167890847104095167229141182915078562482778109369692351874203834026193220465065984 else
  if z = -5 then 314057971070507782862951579210947668769708070650821052331560122405514097980704720291452183492344779758176875655969975350261669389489318373702288448452100800495939853122540600546829611767104505674153984007050740241038998398829470115302653571484191887403354224234494150242909170250337484800 else
  if z = -4 then 519565329774527344990601814998521309407391636347639969879352449657172508053784856364207638571105270362214092488747812442876487877637696693768351230711869381861506446495683421417418819796340001866658158278643297138681324755561775087773437085305174069380962909683712 else
  if z = -3 then 304541062856249971261043963470696675390737295640223728411780651723807422904174465430798911606738246006652347885704245653740471056147493311742163713089939642105460547431760274782235863136371519296797912751987400856934113197562391402596681404296923449614557509452864472959692076879123054592 else
  if z = -2 then 503820925841965910293917328264619688355635534934593060904104043631475817855397228641538568224479618332560311070398027317850566814880153518973139357865266420568782533695190767961255956213584302299950830877645503304236537752802899325195260489113553457733834169647104 else
  if z = -1 then 8313045276392437519849422539904372702531215770986986938628107679628184617745779502820293934984896230011836550549721026064402512793577710617083541593538711882822287736907231085652278953819274594760490337941305156098455371460423503648450016737072252478681806477983744 else
  if z = 0 then 16122269626942909129404927751544125716706796007039380816352111315624893417636161776999049301749177379214130048373739376701886446116574195044900378827869392596527312082408831827879495718006887465183493461036466986070039283829087095627447681658498032248326759601143808 else
  if z = 1 then 8061134813471454564702683920248347893544442638992989623181314533656269578167788228432205960957640455889991448373718154596754214002425163420337158275776248114874672454237742217163489314081073153643566302019017121670193355752212247149891255075052650021466657798488064 else
  if z = 2 then 440088952570070382089270946603816389680937222117153473054749117116143714061623495884974613341674873347982099037976190307085974257160063782141552561590738346107098370414684985964290527557611419386663202605946936022902038069753598896333435961344 else
  if z = 3 then 257956314031086546070479057609543314650140952733241459749536610140093385580605031843232772822090423405807548231301722946952349051136573080165450489462993706732117514601687550412535835505768156590685390732391930685297696672463543674566321894283936179252286321271504896 else
  if z = 4 then 440088952570070382089282242659651222550925018561866169951092778339568494879672945265130145993066170390972632539521647394227140513712762155969232792512880698466204629689474923616751226906092506729128216628962270962075204544290654580909721780224 else
  if z = 5 then 257956314031086546070485885656322583620917610512771214152353756360411881783258173954893242624960053134067838878376107146157467842460623886880143659387152975146689236063025934049917813033277573565093652201514282293568202146562109197262428800406691778870041403746942976 else
  if z = 6 then 14096182511108011935404830006112622023973377859408562887655460623904617275672254308734471385561114907196002707992636517051613703777748394928079727294251115510277236466761928755107289476914314372646926428778275051215588607349584077469571811901440 else
  if z = 7 then 8512558363025856020325808681070453098419460395555670343729867177159780205895631054675968663162042986938132744806445932611525424491115118215341923396670544115895218989074767401475780049736617397854835253713409514967736882776130523842493321620545211123976389510572277760 else
  if z = 8 then 16509204097989538948510646030917213599667467659368040918806249392523755210090915712534929180642660747281075076986285643996906304269941528178570953701707295994259215475256275447732422939611309338054406819775017371440844090387353458252732747715481582980867277123372449792 else
  if z = 9 then 8512558363025856020326027178567389705484313450284203072054445289961756561347075594014623672096224875446467816920263015601561151610150429583818013512838249364214121954184475359316827261547743736851574015870207077708542381118286512056272377190435992885673082650043088896 else
  if z = 10 then 16509204097989538948511083025911086813797173768463632588740753778518212122056037980593132885147715380062966439236235141419734984821504206105521470534526716685982076033357934154733362601641620952175470696171621429608113419952965291167125995518228430957203344649936175104 else
  if z = 11 then 272659823930858479196503348551721537605112980132111863139585203051395898567493281307663838231917860415905570338880718181074721776158535079675273985220395289772542245312695333990022765147687108281398399442078343125228456427657119878681865016577702426366786932557278609408 else
  0

set_option maxHeartbeats 500000000 in
set_option maxRecDepth 4096 in
theorem kd_ok : KingsOK true kd := by
  intro z hz
  simp [kingRange,kingZ] at hz
  have hs : z = -11 ∨ z = -10 ∨ z = -9 ∨ z = -8 ∨ z = -7 ∨ z = -6 ∨ z = -5 ∨ z = -4 ∨ z = -3 ∨ z = -2 ∨ z = -1 ∨ z = 0 ∨ z = 1 ∨ z = 2 ∨ z = 3 ∨ z = 4 ∨ z = 5 ∨ z = 6 ∨ z = 7 ∨ z = 8 ∨ z = 9 ∨ z = 10 ∨ z = 11 := by omega
  rcases hs with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide +kernel

end OMA.S_oeis_a227437.Lanes

namespace OMA.S_oeis_a227437.Lanes

def nn (d : Bool) : Data := if d then dg else ax

theorem nn_ok (d : Bool) : GoodTables d (nn d) := by
  cases d
  · exact checked.1
  · exact checked.2

def outer (v : Nat) := (top &&& (both 11 ||| regular v)) == top

set_option maxHeartbeats 100000000 in
set_option maxRecDepth 4096 in
theorem outer_ok (d : Bool) (z : Int) (hz : allowed d z) :
    outer (table (nn d) z) = true := by
  have h : 0 ≤ z ∧ z ≤ 17 := by unfold allowed endZ at hz; split at hz <;> omega
  have casesZ : z = 0 ∨ z = 1 ∨ z = 2 ∨ z = 3 ∨ z = 4 ∨ z = 5 ∨ z = 6 ∨ z = 7 ∨
      z = 8 ∨ z = 9 ∨ z = 10 ∨ z = 11 ∨ z = 12 ∨ z = 13 ∨ z = 14 ∨ z = 15 ∨ z = 16 ∨ z = 17 := by omega
  rcases casesZ with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
    cases d <;> decide +kernel

theorem outer_bound {d : Bool} {z : Int} (hz : allowed d z) {a b : Z}
    (h : ¬(box 14 a ∧ box 14 b)) : credit (nn d) z a b < 2048 := by
  have ha := lift_box (short_box a)
  have hb := lift_box (short_box b)
  have hi := addr_lt ha hb
  have hp := hit_mono (eq_of_beq (outer_ok d z hz)) (top_hit hi)
  rw [hit_or,both_hit ha hb (by decide),reg_iff hi (v := table (nn d) z) (fits_clean _ hi)] at hp
  apply hp.resolve_left
  simp only [box,short,crop] at *
  omega

end OMA.S_oeis_a227437.Lanes

namespace OMA.S_oeis_a227437
open Lanes

variable {n : ℕ}

def diagonal : Dir → Bool
  | .north | .south | .east | .west => false
  | _ => true

def rot : Dir → Z → Z
  | .north, p | .northEast, p => p
  | .south, p | .southEast, p => (p.1,-p.2)
  | .east, p => (p.2,p.1)
  | .west, p => (-p.2,-p.1)
  | .northWest, p => (-p.1,p.2)
  | .southWest, p => (-p.1,-p.2)

def coords (s : Square n) : Z := (s.1.val,s.2.val)
def rel (u : Dir) (s t : Square n) := rot u (Lanes.sub (coords t) (coords s))

lemma rot_inv (u : Dir) (p : Z) : rot u (rot u p) = p := by
  cases u <;> simp [rot]

lemma rot_box (u : Dir) (p : Z) (r : ℤ) : box r (rot u p) ↔ box r p := by
  cases u <;> simp only [rot,box] <;> omega

lemma rel_add (u : Dir) (s t v : Square n) :
    rel u s v = plus (rel u s t) (rel u t v) := by
  cases u <;> apply Prod.ext <;> simp [rel,rot,Lanes.sub,plus]

lemma rel_self (u : Dir) (s : Square n) : rel u s s = (0,0) := by
  cases u <;> simp [rel,rot,Lanes.sub]

lemma rel_zero (u : Dir) (s t : Square n) : rel u s t = (0,0) ↔ s = t := by
  constructor
  · intro h
    have h' := congrArg (rot u) h
    unfold rel at h'
    rw [rot_inv,show rot u (0,0) = (0,0) by cases u <;> simp [rot]] at h'
    simp [Lanes.sub,coords,Prod.ext_iff,sub_eq_zero] at h'
    exact (Prod.ext (Fin.ext h'.1) (Fin.ext h'.2)).symm
  · rintro rfl
    exact rel_self _ _

lemma kings_iff (m : Z) : m ∈ kings ↔ box 1 m ∧ m ≠ (0,0) := by
  rcases m with ⟨a,b⟩
  simp [kings,box,Prod.ext_iff]
  omega

lemma jumps_iff (j : Z) : j ∈ jumps ↔
    (|j.1| = 1 ∧ |j.2| = 2) ∨ (|j.1| = 2 ∧ |j.2| = 1) := by
  rcases j with ⟨a,b⟩
  simp [jumps,Prod.ext_iff,abs_eq_max_neg]
  omega

lemma dist_cast (a b : ℕ) : (dist a b : ℤ) = |(b:ℤ)-a| := by
  rw [abs_eq_max_neg]
  unfold dist
  omega

lemma rel_box (u : Dir) (s t : Square n) (r : ℕ) :
    box r (rel u s t) ↔ max (dist s.1.val t.1.val) (dist s.2.val t.2.val) ≤ r := by
  rw [rel,rot_box]
  simp only [coords,Lanes.sub,box,dist]
  omega

lemma rel_knight (u : Dir) (s t : Square n) : rel u s t ∈ jumps ↔ knightStep s t := by
  have e (p : Z) : rot u p ∈ jumps ↔ p ∈ jumps := by
    rw [jumps_iff,jumps_iff]
    cases u <;> simp only [rot,abs_neg] <;> tauto
  rw [rel,e,jumps_iff]
  simp only [coords,Lanes.sub,← dist_cast,knightStep]
  omega

lemma rel_king (u : Dir) (s t : Square n) : rel u s t ∈ kings ↔ kingStep s t := by
  rw [kings_iff,ne_eq,rel_zero,← Nat.cast_one (R := ℤ),rel_box]
  simp [kingStep,and_comm]

lemma can_land (u : Dir) (s : Square n) (hc : 0 < clearance s)
    (m : Z) (hm : m ∈ kings) : ∃ t : Square n, rel u s t = m := by
  have hb := (rot_box u m 1).mpr (king_small hm)
  unfold box at hb
  simp only [clearance,edgeClear,lt_min_iff] at hc
  let x := (s.1.val:ℤ) + (rot u m).1
  let y := (s.2.val:ℤ) + (rot u m).2
  have hx : 0 ≤ x ∧ x < (n:ℤ) := by unfold x; omega
  have hy : 0 ≤ y ∧ y < (n:ℤ) := by unfold y; omega
  refine ⟨(⟨x.toNat,by omega⟩,⟨y.toNat,by omega⟩),?_⟩
  rw [rel]
  apply Eq.trans _ (rot_inv u m)
  apply congrArg (rot u)
  apply Prod.ext <;> simp only [Lanes.sub,coords] <;> unfold x y at * <;> omega

def toPt (a : Z) : Pt := (a.1,a.2)

lemma gap_rel (u : Dir) (s t : Square n) :
    gap (loc s) (loc t) = gNorm (toPt (rel u s t)) := by
  cases u <;> simp [rel,rot,Lanes.sub,coords,toPt,gap,loc,vsub,gNorm,max_comm,min_comm,abs_sub_comm]

lemma small_gap (u : Dir) (s t : Square n) {r : ℤ} (h : box r (rel u s t)) :
    gap (loc s) (loc t) ≤ (3/2)*(r:ℚ) := by
  rw [gap_rel u]
  unfold box at h
  have x : |((rel u s t).1:ℚ)| ≤ (r:ℚ) := by rw [abs_le]; exact_mod_cast And.intro h.1 h.2.1
  have y : |((rel u s t).2:ℚ)| ≤ (r:ℚ) := by rw [abs_le]; exact_mod_cast h.2.2
  unfold gNorm toPt
  dsimp
  linarith [max_le x y, min_le_left |((rel u s t).1:ℚ)| |((rel u s t).2:ℚ)|]

def progress (d : Bool) (m : Z) : ℚ :=
  if d then 3/4*((m.1:ℚ)+m.2) else m.2

def lateral (d : Bool) (m : Z) := m.1 - if d then m.2 else 0

lemma progress_add (d : Bool) (m j : Z) :
    progress d (plus m j) = progress d m + progress d j := by
  cases d <;> simp [progress,plus] <;> ring

lemma progress_bound (d : Bool) {m : Z} (hm : m ∈ kings) :
    -3/2 ≤ progress d m ∧ progress d m ≤ 3/2 := by
  have h := king_small hm
  unfold box at h
  have hx : (-1:ℚ) ≤ m.1 ∧ (m.1:ℚ) ≤ 1 := by exact_mod_cast And.intro h.1 h.2.1
  have hy : (-1:ℚ) ≤ m.2 ∧ (m.2:ℚ) ≤ 1 := by exact_mod_cast h.2.2
  cases d <;> simp [progress] <;> constructor <;> linarith

lemma residual (u : Dir) (s t : Square n)
    (h : -22 ≤ lateral (diagonal u) (rel u s t) ∧ lateral (diagonal u) (rel u s t) ≤ 22) :
    gap (vadd (loc s) (scale (progress (diagonal u) (rel u s t)) (dirVec u))) (loc t) ≤ 50 := by
  let w := vsub (loc t) (vadd (loc s) (scale (progress (diagonal u) (rel u s t)) (dirVec u)))
  have ex : |(lateral (diagonal u) (rel u s t):ℚ)| ≤ 22 := by rw [abs_le]; exact_mod_cast h
  have hxy : |w.1| ≤ 22 ∧ |w.2| ≤ 22 := by
    rw [abs_le] at ex
    rw [abs_le,abs_le]
    cases u <;> simp [w,loc,vsub,vadd,scale,progress,dirVec,diagonal,rel,rot,Lanes.sub,
      coords,lateral] at ex ⊢ <;> (repeat' constructor) <;> linarith
  change gNorm w ≤ 50
  unfold gNorm
  linarith [max_le hxy.1 hxy.2, min_le_left |w.1| |w.2|,hxy.1]

end OMA.S_oeis_a227437

namespace OMA.S_oeis_a227437
open Lanes

structure Team where
  solo : Bool
  i : Idx
  j : Idx
  left : i ≠ 0
  right : j ≠ 0
  ne : i ≠ j

def Team.uses (t : Team) (k : Idx) : Prop :=
  if t.solo then k = 0 else k = t.i ∨ k = t.j

structure Plan (n : ℕ) where
  u : Dir
  team : Team
  start : Game n

namespace Plan

variable {n : ℕ} (P : Plan n) (g : Game n)

def d := diagonal P.u

def kt (d : Bool) := if d then kd else ka

theorem kt_ok (b : Bool) : KingsOK b (kt b) := by
  cases b
  · exact ka_ok
  · exact kd_ok

def displacement := rel P.u P.start.p.blackKing g.p.blackKing
def A := progress P.d (P.displacement g)
def offset (i : Idx) := rel P.u g.p.blackKing (g.sq i)

open scoped Classical in
noncomputable def horse (i : Idx) : Z :=
  if g.live i then P.offset g i else (100,100)

def z := (if P.team.solo then 0 else startZ P.d) + lateral P.d (P.displacement g)
noncomputable def V : ℤ :=
  if P.team.solo then royal (kt P.d) (P.z g) (P.offset g 0)
  else credit (nn P.d) (P.z g) (P.horse g P.team.i) (P.horse g P.team.j)

def valid : Prop :=
  (if P.team.solo then kingRange P.d (P.z g) else allowed P.d (P.z g)) ∧ P.V g < 2048

def contact : Prop :=
  if P.team.solo then box 14 (P.offset g 0)
  else box 14 (P.horse g P.team.i) ∧ box 14 (P.horse g P.team.j)

def intact : Prop := P.team.solo = true ∨ (g.live P.team.i ∧ g.live P.team.j)

open scoped Classical in
noncomputable def count (g : Game n) : ℚ :=
  (if g.live P.team.i then 1 else 0) + (if g.live P.team.j then 1 else 0)

noncomputable def F : ℚ := (P.V g:ℚ)/32 + 74 * P.count g

theorem first : P.valid P.start := by
  have hl : lateral P.d (P.displacement P.start) = 0 := by
    simp [displacement,rel_self,lateral]
  unfold valid V z
  rw [hl,add_zero]
  split
  · exact ⟨by unfold kingRange kingZ; split <;> decide,lt_of_le_of_lt (king_bound _ _ _).2 (by decide)⟩
  · exact ⟨start_ok _,initial (nn_ok _) _ _⟩

theorem bounds (hv : P.valid g) : 0 ≤ (P.V g:ℚ) ∧ (P.V g:ℚ) ≤ 2048 := by
  have h0 : 0 ≤ P.V g := by
    unfold V
    split
    · exact (king_bound _ _ _).1
    · unfold credit pot value
      omega
  exact_mod_cast And.intro h0 (le_of_lt hv.2)

theorem F_bounds (hv : P.valid g) : 0 ≤ P.F g ∧ P.F g ≤ 220 := by
  unfold F count
  have := P.bounds g hv
  split_ifs <;> constructor <;> linarith

theorem strip (hv : P.valid g) : -11 ≤ P.z g ∧ P.z g ≤ 17 := by
  have hh := hv.1
  unfold kingRange kingZ allowed endZ at hh
  split_ifs at hh <;> omega

theorem lat (hv : P.valid g) :
    -11 ≤ lateral P.d (P.displacement g) ∧ lateral P.d (P.displacement g) ≤ 11 := by
  have hh := hv.1
  unfold kingRange kingZ allowed endZ z startZ at hh
  split_ifs at hh <;> omega

theorem motion {h : Game n} (hg : P.valid g) (hh : P.valid h) :
    gap (vadd g.atK (scale (P.A h - P.A g) (dirVec P.u))) h.atK ≤ 50 := by
  have hr : P.displacement h = plus (P.displacement g) (rel P.u g.p.blackKing h.p.blackKing) :=
    rel_add _ _ _ _
  have ht := P.lat h hh
  rw [hr] at ht
  have ht' := P.lat g hg
  unfold A
  rw [hr,progress_add,add_sub_cancel_left]
  apply residual
  unfold lateral d at *
  simp only [plus] at ht
  split_ifs at * <;> omega

theorem drift {h : Game n} (hg : P.valid g) (hh : P.valid h) :
    gap g.atK h.atK ≤ |P.A h - P.A g| + 50 :=
  gap_track _ _ _ _ (gNorm_dir P.u) (P.motion g hg hh)

theorem active (i : Idx) (h : box 14 (P.horse g i)) : g.live i := by
  by_contra hn
  simp [horse,hn,box] at h

theorem intact_contact (hc : P.contact g) : P.intact g := by
  unfold contact at hc
  split at hc
  · exact .inl (by assumption)
  · exact .inr ⟨P.active g _ hc.1,P.active g _ hc.2⟩

theorem near_contact (hc : P.contact g) {i : Idx} (hi : P.team.uses i) :
    box 14 (P.offset g i) := by
  unfold contact at hc
  unfold Team.uses at hi
  split at hc <;> rename_i e
  · rw [if_pos e] at hi
    exact hi.symm ▸ hc
  · rw [if_neg e] at hi
    have h : box 14 (P.horse g i) := hi.elim (fun e => e.symm ▸ hc.1) (fun e => e.symm ▸ hc.2)
    simpa [horse,P.active g i h] using h

theorem shift {h : Game n} (m : Z) (hm : rel P.u g.p.blackKing h.p.blackKing = m) :
    P.z h = Lanes.advance P.d (P.z g) m ∧ P.A h - P.A g = progress P.d m := by
  have hr : P.displacement h = plus (P.displacement g) m := hm ▸ rel_add _ _ _ _
  unfold z A
  rw [hr,progress_add,add_sub_cancel_left]
  constructor
  · simp only [lateral,Lanes.advance,plus]
    by_cases hd : P.d = true <;> simp [hd] <;> ring
  · rfl

theorem offset_step {h : Game n} (m : Z) (hm : rel P.u g.p.blackKing h.p.blackKing = m)
    (i : Idx) : P.offset h i =
      plus (Lanes.sub (P.offset g i) m) (rel P.u (g.sq i) (h.sq i)) := by
  have e := (rel_add P.u g.p.blackKing h.p.blackKing (h.sq i)).symm.trans
    (rel_add _ _ (g.sq i) _)
  rw [hm] at e
  unfold offset
  simp only [Prod.ext_iff,plus,Lanes.sub] at e ⊢
  constructor <;> omega

end Plan
end OMA.S_oeis_a227437

namespace OMA.S_oeis_a227437.Plan
open Lanes
variable {n : ℕ} (P : Plan n) (g : Game n) {h : Game n} {i : Idx}

def slope : ℚ := if P.team.solo then (if P.d then 1/3 else 3/10)
  else if P.d then 86/225 else 3/8

def line (d : Bool) (a : Z) : ℚ := if d then (a.1:ℚ)+a.2 else a.2

noncomputable def tally : ℚ :=
  if P.team.solo then
    line P.d (P.offset g 0) / (if P.d then 2 else 1) + (P.V g:ℚ) / (if P.d then 4 else 10)
  else
    (line P.d (P.offset g P.team.i) + line P.d (P.offset g P.team.j)) /
      (if P.d then 3 else 2) + (P.V g:ℚ) / (if P.d then 150 else 16)

noncomputable def budget := P.slope * P.A g - P.tally g

open scoped Classical in
noncomputable def pass (i : Idx) : ℚ := if P.team.uses i then 0 else 1

theorem slope_limits : 3/10 ≤ P.slope ∧ P.slope ≤ 39/100 := by
  unfold slope; split_ifs <;> norm_num

theorem line_bound {p : Z} (hp : box 14 p) (d : Bool) :
    -28 ≤ line d p ∧ line d p ≤ 28 := by
  have hx : (-14:ℚ) ≤ p.1 ∧ (p.1:ℚ) ≤ 14 := by exact_mod_cast And.intro hp.1 hp.2.1
  have hy : (-14:ℚ) ≤ p.2 ∧ (p.2:ℚ) ≤ 14 := by exact_mod_cast hp.2.2
  unfold line
  split <;> constructor <;> linarith

theorem tally_bound (hv : P.valid g) (hc : P.contact g) :
    -28 ≤ P.tally g ∧ P.tally g ≤ 156 := by
  unfold tally
  split <;> rename_i e
  · have hu := line_bound (P.near_contact g hc (i := 0) (by simp [Team.uses,e])) P.d
    have hk : P.V g ≤ 31 := by rw [V,if_pos e]; exact (king_bound _ _ _).2
    have hk' : (P.V g:ℚ) ≤ 31 := by exact_mod_cast hk
    split <;> constructor <;> linarith [(P.bounds g hv).1]
  · have hu := line_bound (P.near_contact g hc (i := P.team.i) (by simp [Team.uses,e])) P.d
    have hw := line_bound (P.near_contact g hc (i := P.team.j) (by simp [Team.uses,e])) P.d
    split <;> constructor <;> linarith [P.bounds g hv]

theorem line_move (m : Z) (hm : rel P.u g.p.blackKing h.p.blackKing = m) (k : Idx) :
    line P.d (P.offset h k) = line P.d (P.offset g k) - line P.d m +
      line P.d (rel P.u (g.sq k) (h.sq k)) := by
  rw [P.offset_step g m hm]
  simp [line,plus,Lanes.sub]
  split <;> ring

theorem accountK (e : P.team.solo = true)
    (m j : Z) (hm : rel P.u g.p.blackKing h.p.blackKing = m)
    (hj : rel P.u (g.sq 0) (h.sq 0) = j)
    (hp : P.pass i = if j = (0,0) then 1 else 0)
    (hc : fee P.d m j + P.V h ≤ P.V g) :
    P.pass i ≤ P.budget h - P.budget g := by
  have hq := P.line_move g m hm 0
  rw [hj] at hq
  have ha := (P.shift g m hm).2
  have hf : (fee P.d m j:ℚ) + P.V h ≤ P.V g := by exact_mod_cast hc
  unfold budget slope tally
  rw [if_pos e,if_pos e,if_pos e,hq,hp]
  by_cases hd : P.d = true <;> by_cases hj' : j = (0,0) <;>
    simp [hd,hj',fee,line,progress] at hf ha ⊢ <;> linarith

theorem accountN (e : P.team.solo ≠ true)
    (m j : Z) (hm : rel P.u g.p.blackKing h.p.blackKing = m)
    (km : m ∈ kings)
    (hj : line P.d (rel P.u (g.sq P.team.i) (h.sq P.team.i)) +
      line P.d (rel P.u (g.sq P.team.j) (h.sq P.team.j)) = line P.d j)
    (hp : P.pass i = if j = (0,0) then 1 else 0)
    (hc : price P.d m j + P.V h ≤ P.V g) :
    P.pass i ≤ P.budget h - P.budget g := by
  have hq := P.line_move g m hm P.team.i
  have hr := P.line_move g m hm P.team.j
  have ha := (P.shift g m hm).2
  have hf : (price P.d m j:ℚ) + P.V h ≤ P.V g := by exact_mod_cast hc
  have hm' : (m.2:ℚ) ≤ 1 := by exact_mod_cast (king_small km).2.2.2
  unfold budget slope tally
  rw [if_neg e,if_neg e,if_neg e,hp,hq,hr]
  by_cases hd : P.d = true <;> by_cases hj' : j = (0,0) <;>
    simp [hd,hj',price,line,progress] at hf ha hj ⊢ <;> linarith

structure Edge (h : Game n) : Prop where
  before : P.valid g
  after : P.valid h
  move : ∃ i, Round g h i ∧ (P.intact h → P.pass i ≤ P.budget h - P.budget g)
  fast : ¬ P.contact g → 1 - (P.A h - P.A g) ≤ P.F g - P.F h

theorem count_le (r : Round g h i) : P.count h ≤ P.count g := by
  unfold count
  split_ifs <;> first | norm_num; done | grind [r.alive]

theorem fast_pay (r : Round g h i) (m : Z) (hm : rel P.u g.p.blackKing h.p.blackKing = m)
    (hc : charge P.d m + P.V h ≤ P.V g) (hd : P.d = false → m.2 = 1) :
    1 - (P.A h - P.A g) ≤ P.F g - P.F h := by
  have hf : (charge P.d m:ℚ) + P.V h ≤ P.V g := by exact_mod_cast hc
  rw [(P.shift g m hm).2]
  unfold F
  cases e : P.d <;> simp [e,charge,progress] at hf ⊢
  · rw [hd e] at hf ⊢
    norm_num at hf ⊢
    have hc' : (P.V h:ℚ) ≤ P.V g := by exact_mod_cast hf
    linarith [P.count_le g r]
  · linarith [P.count_le g r]

theorem fast_reset (r : Round g h i) (hg : P.valid g) (hh : P.valid h)
    (drop : P.count h + 1 ≤ P.count g) :
    1 - (P.A h - P.A g) ≤ P.F g - P.F h := by
  have ht := progress_bound P.d ((rel_king P.u _ _).mpr r.step)
  rw [← (P.shift g _ (h := h) rfl).2] at ht
  unfold F
  linarith [P.bounds g hg,P.bounds h hh]

end OMA.S_oeis_a227437.Plan

namespace OMA.S_oeis_a227437.Plan
open Lanes

variable {n : ℕ} (P : Plan n) (g : Game n) {h : Game n} {i : Idx}

def clear : Prop :=
  0 < clearance g.p.blackKing ∧ ∀ k, ¬P.team.uses k → 8 < gap g.atK (g.army k)

lemma away (hc : P.clear g) (k : Idx) (he : ¬P.team.uses k) :
    ¬box 3 (P.offset g k) := by
  intro h
  have hh := hc.2 k he
  unfold Game.atK Game.army at hh
  have hl := small_gap P.u g.p.blackKing (g.sq k) (r := 3) h
  norm_num at hl
  linarith

lemma knight_reverse {s t : Square n} (h : knightStep s t) : knightStep t s := by
  simpa [knightStep,dist,max_comm,min_comm] using h

lemma land (hc : P.clear g) (m : Z) (hm : m ∈ kings)
    (hk : P.team.solo = true → ¬box 1 (Lanes.sub (P.offset g 0) m))
    (hn : P.team.solo ≠ true → ∀ j ∈ jumps,
      P.horse g P.team.i ≠ plus m j ∧ P.horse g P.team.j ≠ plus m j) :
    ∃ h : Game n, rel P.u g.p.blackKing h.p.blackKing = m ∧ ∃ i, Round g h i := by
  obtain ⟨t,he⟩ := can_land P.u _ hc.1 m hm
  have km := king_small hm
  have hw : ¬box 1 (rel P.u (g.sq 0) t) := by
    intro h
    have e := rel_add P.u g.p.blackKing (g.sq 0) t
    rw [he] at e
    change m = plus (P.offset g 0) _ at e
    by_cases hs : P.team.solo = true
    · apply hk hs
      simp only [box,Lanes.sub,plus,Prod.ext_iff] at e h ⊢
      omega
    · apply P.away g hc 0 (by simp [Team.uses,hs,Ne.symm P.team.left,Ne.symm P.team.right])
      simp only [box,plus,Prod.ext_iff] at e h km ⊢
      omega
  have hl : g.Lands t := by
    refine ⟨(rel_king _ _ _).mp (he.symm ▸ hm : rel P.u g.p.blackKing t ∈ kings),
      lt_of_not_ge (fun h => hw ((rel_box P.u _ _ 1).mpr h)),?_⟩
    intro i hi h
    let j := rel P.u t (g.sq i)
    have hj : j ∈ jumps := (rel_knight _ _ _).mpr (knight_reverse h)
    have e : P.offset g i = plus m j := by rw [← he]; exact rel_add _ _ _ _
    by_cases u : P.team.uses i
    · have ha : P.horse g i = plus m j := by simp [horse,hi,e]
      unfold Team.uses at u
      split at u
      · exact (g.real i hi).1 u
      · rename_i hs
        rcases u with hu|hu
        · exact (hn hs j hj).1 (hu ▸ ha)
        · exact (hn hs j hj).2 (hu ▸ ha)
    · apply P.away g hc i u
      rw [e]
      have js := jump_small hj
      simp only [box,plus] at km js ⊢
      omega
  obtain ⟨h,ht,hr⟩ := respond g t hl
  exact ⟨h,by rw [ht,he],hr⟩

lemma no_adj : ¬box 1 (P.offset g 0) := by
  intro h
  have hz : rel P.u g.p.blackKing g.p.whiteKing ≠ (0,0) :=
    mt (rel_zero ..).mp (Ne.symm g.legal.1)
  rw [offset,g.king] at h
  have hh := (rel_king _ _ _).mp ((kings_iff _).mpr ⟨h,hz⟩)
  apply g.legal.2.1
  simpa [kingStep,dist,max_comm,min_comm,ne_comm] using hh

lemma knight_off (k : Idx) : P.horse g k ≠ (0,0) := by
  intro he
  unfold horse at he
  split at he
  · rename_i hk
    have hs := (rel_zero _ _ _).mp he
    exact g.legal.2.2.2.1 (hs.symm ▸ (g.real _ hk).2)
  · contradiction

lemma distinct (ha : box 14 (P.horse g P.team.i)) (hb : box 14 (P.horse g P.team.j)) :
    P.horse g P.team.i ≠ P.horse g P.team.j := by
  intro e
  have hi := P.active g _ ha
  have hj := P.active g _ hb
  simp only [horse,if_pos hi,if_pos hj,offset] at e
  apply P.team.ne (g.uniq _ _ hi hj _)
  apply (rel_zero P.u _ _).mp
  have eq := rel_add P.u g.p.blackKing (g.sq P.team.i) (g.sq P.team.j)
  rw [e] at eq
  simp only [Prod.ext_iff,plus] at eq ⊢
  omega

lemma offset_static (r : Round g h i) (k : Idx) (hki : k ≠ i) :
    rel P.u (g.sq k) (h.sq k) = (0,0) := by rw [r.still k hki,rel_self]

lemma playK (e : P.team.solo = true) (hg : P.valid g) (hc : P.clear g) :
    ∃ h, P.Edge g h := by
  have hz := hg.1
  rw [if_pos e] at hz
  obtain ⟨m,hm,ht,hp,hquick,hr⟩ := royal_step (kt_ok P.d) hz (P.no_adj g)
  obtain ⟨h,he,i,r⟩ := P.land g hc m hm (fun _ => hp) (fun h => (h e).elim)
  let j := rel P.u (g.sq 0) (h.sq 0)
  have hj : j ∈ (0,0)::kings ∧ P.pass i = if j = (0,0) then 1 else 0 := by
    by_cases hi : i = 0
    · subst i
      have h0 := r.jump
      rw [if_pos rfl] at h0
      have hm : j ∈ kings := (rel_king _ _ _).mpr h0
      exact ⟨List.mem_cons_of_mem _ hm,by simp [pass,Team.uses,e,(kings_iff _).mp hm |>.2]⟩
    · have h0 : j = (0,0) := P.offset_static g r _ (Ne.symm hi)
      simp [h0,pass,Team.uses,e,hi]
  have hs := P.shift g m he
  have hh : P.valid h := by
    unfold valid V
    rw [if_pos e,if_pos e,hs.1]
    exact ⟨ht,lt_of_le_of_lt (king_bound _ _ _).2 (by decide)⟩
  have hf : fee P.d m j + P.V h ≤ P.V g := by
    unfold V
    rw [if_pos e,if_pos e,hs.1,P.offset_step g m he]
    exact hr j hj.1
  refine ⟨h,hg,hh,⟨i,r,fun _ => P.accountK g e m j he rfl hj.2 hf⟩,?_⟩
  intro hn
  rw [contact,if_pos e] at hn
  have h0 : P.V h = 0 := by
    rw [V,if_pos e,P.offset_step g m he]
    apply royal_far
    have km := king_small hm
    have js : box 1 j := by
      rcases List.mem_cons.mp hj.1 with eq|hj'
      · rw [eq]; unfold box; decide
      · exact king_small hj'
    change ¬box 7 (plus (Lanes.sub (P.offset g 0) m) j)
    simp only [box,plus,Lanes.sub] at km hn js ⊢
    omega
  have hq := hquick hn
  have hp' : 1 ≤ progress P.d m := by
    split at hq <;> rename_i hd <;> rw [hq] <;> norm_num [progress,hd]
  unfold F
  rw [hs.2,h0,Int.cast_zero]
  linarith [P.count_le g r,(P.bounds g hg).1]

end OMA.S_oeis_a227437.Plan

namespace OMA.S_oeis_a227437.Plan
open Lanes

variable {n : ℕ} (P : Plan n) (g : Game n) {h : Game n} {i : Idx} {m : Z}

lemma taken (r : Round g h i) (hm : m ∈ kings)
    (he : rel P.u g.p.blackKing h.p.blackKing = m) (k : Idx) :
    P.horse g k = m ↔ g.live k ∧ ¬h.live k := by
  have ks := king_small hm
  have e : P.offset g k = m ↔ g.sq k = h.p.blackKing := by
    rw [← he]
    constructor
    · intro e
      have hl := rel_add P.u g.p.blackKing (g.sq k) h.p.blackKing
      rw [← e] at hl
      apply (rel_zero P.u _ _).mp
      simp only [Prod.ext_iff,plus,offset] at hl ⊢
      omega
    · intro h; rw [offset,h]
  rw [r.alive,horse]
  by_cases hk : g.live k
  · simp [hk,e]
  · simp [hk]
    unfold box at ks
    intro eq
    rw [← eq] at ks
    simp at ks

lemma short_next (r : Round g h i) (hm : m ∈ kings)
    (he : rel P.u g.p.blackKing h.p.blackKing = m) (k : Idx)
    (hs : P.horse g k ≠ m) (j : Z) (hj : rel P.u (g.sq k) (h.sq k) = j)
    (js : box 2 j) :
    short (P.horse h k) = short (plus (Lanes.sub (P.horse g k) m) j) := by
  by_cases hk : g.live k
  · have hh : h.live k := by
      by_contra hn
      exact hs ((P.taken g r hm he k).mpr ⟨hk,hn⟩)
    simp only [horse,if_pos hk,if_pos hh,P.offset_step g m he,hj]
  · have hh : ¬h.live k := fun h => hk ((r.alive k).mp h).1
    have ks := king_small hm
    unfold box at ks js
    simp only [horse,if_neg hk,if_neg hh,short,crop,plus,Lanes.sub,Prod.ext_iff]
    omega

lemma step_capture (e : P.team.solo ≠ true) (hg : P.valid g)
    (r : Round g h i) (hm : m ∈ kings)
    (he : rel P.u g.p.blackKing h.p.blackKing = m)
    (hz : allowed P.d (Lanes.advance P.d (P.z g) m))
    (hc : P.horse g P.team.i = m ∨ P.horse g P.team.j = m) :
    P.Edge g h := by
  rw [P.taken g r hm he,P.taken g r hm he] at hc
  rw [← (P.shift g m he).1] at hz
  have hn : ¬P.intact h := by unfold intact; tauto
  have ht : ¬P.contact h := mt (P.intact_contact h) hn
  rw [contact,if_neg e] at ht
  have hv : P.valid h := by
    unfold valid V
    rw [if_neg e,if_neg e]
    exact ⟨hz,outer_bound hz ht⟩
  refine ⟨hg,hv,⟨i,r,fun hi => (hn hi).elim⟩,fun _ => P.fast_reset g r hg hv ?_⟩
  have hl := (r.alive P.team.i).mp
  have hr := (r.alive P.team.j).mp
  unfold count
  split_ifs <;> first | norm_num; done | tauto

lemma playN (e : P.team.solo ≠ true) (hg : P.valid g) (hc : P.clear g) :
    ∃ h, P.Edge g h := by
  have hz := hg.1
  have hv := hg.2
  rw [if_neg e] at hz
  rw [V,if_neg e] at hv
  obtain ⟨m,hm,ha,hn,hq,hp⟩ := two_knights (nn_ok P.d) hz
    (P.knight_off g _) (P.knight_off g _) (P.distinct g) hv
  obtain ⟨h,he,i,r⟩ := P.land g hc m hm (fun h => (e h).elim) (fun _ => hn)
  refine ⟨h,?_⟩
  by_cases take : P.horse g P.team.i = m ∨ P.horse g P.team.j = m
  · exact P.step_capture g e hg r hm he ha take
  have no := not_or.mp take
  have pays := (hp.resolve_left no.1).resolve_left no.2
  have still (k : Idx) (hs : P.horse g k ≠ m) (hi : k ≠ i) :
      short (P.horse h k) = short (Lanes.sub (P.horse g k) m) := by
    simpa [plus] using P.short_next g r hm he k hs _ (P.offset_static g r k hi) (by unfold box; decide)
  have finish (j a b : Z)
      (pay : Pays P.d (nn P.d) (P.z g) (P.horse g P.team.i) (P.horse g P.team.j) m j a b)
      (sa : short (P.horse h P.team.i) = short a)
      (sb : short (P.horse h P.team.j) = short b)
      (lj : line P.d (rel P.u (g.sq P.team.i) (h.sq P.team.i)) +
        line P.d (rel P.u (g.sq P.team.j) (h.sq P.team.j)) = line P.d j)
      (pj : P.pass i = if j = (0,0) then 1 else 0) : P.Edge g h := by
    have eq : credit (nn P.d) (Lanes.advance P.d (P.z g) m) a b = P.V h := by
      rw [V,if_neg e,(P.shift g m he).1]
      unfold credit
      rw [sa,sb]
    have vg : credit (nn P.d) (P.z g) (P.horse g P.team.i) (P.horse g P.team.j) = P.V g :=
      (if_neg e).symm
    simp only [Pays,eq,vg] at pay
    have hh : P.valid h := by rw [valid,if_neg e,(P.shift g m he).1]; exact ⟨ha,pay.1⟩
    refine ⟨hg,hh,⟨i,r,fun _ => P.accountN g e m j he hm lj pj pay.2.1⟩,?_⟩
    intro out
    rw [contact,if_neg e] at out
    refine P.fast_pay g r m he (pay.2.2 out) ?_
    intro hd
    simpa [hd,eq_comm] using hq out
  by_cases hi : i = P.team.i
  · subst i
    have hj := r.jump
    rw [if_neg P.team.left] at hj
    have j := (rel_knight P.u _ _).mpr hj.2
    apply finish _ _ _ (pays.2 _ j).1 (P.short_next g r hm he _ no.1 _ rfl (jump_small j))
      (still _ no.2 (Ne.symm P.team.ne))
    · rw [P.offset_static g r _ (Ne.symm P.team.ne)]
      simp [line]
    · have hne := mt (rel_zero P.u _ _).mp (show g.sq P.team.i ≠ h.sq P.team.i by
        intro eq; have hv := hj.2; rw [eq] at hv; simp [knightStep,dist] at hv)
      simp [pass,Team.uses,e,hne]
  by_cases hj : i = P.team.j
  · subst i
    have hh := r.jump
    rw [if_neg P.team.right] at hh
    have j := (rel_knight P.u _ _).mpr hh.2
    apply finish _ _ _ (pays.2 _ j).2 (still _ no.1 P.team.ne)
      (P.short_next g r hm he _ no.2 _ rfl (jump_small j))
    · rw [P.offset_static g r _ P.team.ne]
      simp [line]
    · have hne := mt (rel_zero P.u _ _).mp (show g.sq P.team.j ≠ h.sq P.team.j by
        intro eq; have hv := hh.2; rw [eq] at hv; simp [knightStep,dist] at hv)
      simp [pass,Team.uses,e,hne]
  apply finish _ _ _ pays.1 (still _ no.1 (Ne.symm hi)) (still _ no.2 (Ne.symm hj))
  · rw [P.offset_static g r _ (Ne.symm hi),P.offset_static g r _ (Ne.symm hj)]
    simp [line]
  · simp [pass,Team.uses,e,hi,hj]

lemma extend (hg : P.valid g) (hc : P.clear g) : ∃ h, P.Edge g h := by
  by_cases e : P.team.solo = true
  · exact P.playK g e hg hc
  · exact P.playN g e hg hc

end OMA.S_oeis_a227437.Plan

namespace OMA.S_oeis_a227437
open Lanes Relation

def wt (k i : Idx) : ℚ :=
  if k = 0 then (if i = 0 then 0 else 1/3)
  else if i = 0 then 5/8 else if i = k then 3/8 else 0

def inner (k : Idx) : ℚ := if k = 0 then 2/3 else 5/8
def speed (k : Idx) : ℚ := if k = 0 then 5/6 else 15/16

lemma wt_pos (k i : Idx) : 0 ≤ wt k i := by
  unfold wt; split_ifs <;> norm_num

def mass (w : Idx → ℚ) (a b : Centres) := ∑ i, w i * gap (a i) (b i)

lemma mass_tri (w : Idx → ℚ) (hw : ∀ i, 0 ≤ w i) (a b c : Centres) :
    mass w a c ≤ mass w a b + mass w b c := by
  unfold mass
  rw [← Finset.sum_add_distrib]
  exact Finset.sum_le_sum (fun i _ => by
    rw [← mul_add]
    exact mul_le_mul_of_nonneg_left (gap_tri _ _ _) (hw i))

lemma gap_add (a b c d : Pt) : gap (vadd a b) (vadd c d) ≤ gap a c + gap b d := by
  unfold gap
  rw [show vsub (vadd c d) (vadd a b) = vadd (vsub c a) (vsub d b) by
    ext <;> simp [vadd,vsub] <;> ring]
  exact gNorm_triangle _ _

lemma gap_scale (t : ℚ) (a b : Pt) : gap (scale t a) (scale t b) = |t| * gap a b := by
  unfold gap
  rw [show vsub (scale t b) (scale t a) = scale t (vsub b a) by
    ext <;> simp [scale,vsub] <;> ring,gNorm_scale]

lemma cloud_gap (k : Idx) (a b : Centres) : gap (cloud a k) (cloud b k) ≤ mass (wt k) a b := by
  by_cases hk : k = 0
  · subst k
    simp [cloud,mass,wt,Fin.sum_univ_succ,gap_scale]
    have h1 := gap_add (a 1) (vadd (a 2) (a 3)) (b 1) (vadd (b 2) (b 3))
    have h2 := gap_add (a 2) (a 3) (b 2) (b 3)
    linarith
  · have hw (i : Idx) : wt k i = (if i = 0 then 5/8 else 0) + (if i = k then 3/8 else 0) := by
      unfold wt
      split_ifs <;> first | norm_num; done | grind
    rw [cloud,cloud,if_neg hk,if_neg hk]
    apply le_trans (gap_add ..)
    norm_num [gap_scale,mass,hw,add_mul,Finset.sum_add_distrib,ite_mul]

variable {n : ℕ} {g h : Game n} {i : Idx}

lemma one_weight (r : Round g h i) (k : Idx) :
    wt k i * gap (g.army i) (h.army i) ≤ speed k := by
  have hb : gap (g.army i) (h.army i) ≤ if i = 0 then 3/2 else 5/2 := by
    have hj := r.jump
    split at hj <;> rename_i hi
    · rw [if_pos hi]
      exact king_length hj
    · rw [if_neg hi]
      exact knight_length hj.2
  apply le_trans (mul_le_mul_of_nonneg_left hb (wt_pos k i))
  unfold wt speed
  split_ifs <;> norm_num

lemma mass_one (r : Round g h i) (w : Idx → ℚ) :
    mass w g.army h.army = w i * gap (g.army i) (h.army i) := by
  unfold mass
  rw [Finset.sum_eq_single i]
  · intro j _ hji
    simp [Game.army,r.still _ hji,gap_self]
  · simp

namespace Plan

variable (P : Plan n)

open scoped Classical in
noncomputable def localW (k i : Idx) : ℚ := if P.team.uses i then wt k i else 0

open scoped Classical in
noncomputable def outerW (k i : Idx) : ℚ := if P.team.uses i then 0 else wt k i

lemma split_mass (k : Idx) (a b : Centres) :
    mass (wt k) a b = mass (P.localW k) a b + mass (P.outerW k) a b := by
  unfold mass
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  unfold localW outerW
  split <;> simp

lemma local_weight (k : Idx) : ∑ i, P.localW k i ≤ inner k := by
  classical
  by_cases hs : P.team.solo = true
  · simp [localW,Team.uses,hs]
    unfold inner wt
    split_ifs <;> norm_num
  · have he (a : Idx) : P.localW k a =
        (if a = P.team.i then wt k a else 0) + (if a = P.team.j then wt k a else 0) := by
      simp only [localW,Team.uses,if_neg hs]
      have hn := P.team.ne
      split_ifs <;> simp_all
    simp only [he,Finset.sum_add_distrib,Finset.sum_ite_eq',Finset.mem_univ,ite_true]
    have hn := P.team.ne
    simp [wt,inner,P.team.left,P.team.right]
    split_ifs <;> first | norm_num; done | grind

lemma one_outer (k : Idx) (r : Round g h i) :
    mass (P.outerW k) g.army h.army ≤ speed k * P.pass i := by
  rw [mass_one r]
  unfold pass outerW
  split
  · simp
  · rw [mul_one]
    exact one_weight r k

lemma account_span (k : Idx) (hr : ReflTransGen P.Edge g h) (hh : P.intact h) :
    mass (P.outerW k) g.army h.army ≤ speed k * (P.budget h - P.budget g) := by
  induction hr with
  | refl => simp [mass,gap_self]
  | @tail u v _ huv ih =>
    obtain ⟨i,r,hi⟩ := huv.move
    have hu : P.intact u := hh.imp_right fun hp =>
      ⟨((r.alive _).mp hp.1).1,((r.alive _).mp hp.2).1⟩
    have ht := mass_tri (P.outerW k) (fun j => by unfold outerW; split; exact le_rfl; exact wt_pos _ _)
      g.army u.army v.army
    have hp : 0 ≤ speed k := by unfold speed; split <;> norm_num
    linarith [ih hu,P.one_outer k r,mul_le_mul_of_nonneg_left (hi hh) hp]

end Plan
end OMA.S_oeis_a227437

namespace OMA.S_oeis_a227437.Plan
open Lanes Relation

variable {n : ℕ} (P : Plan n) {g h : Game n}

lemma contact_motion (k : Idx) (hg : P.valid g) (hh : P.valid h)
    (cg : P.contact g) (ch : P.contact h) :
    mass (P.localW k) g.army h.army ≤ inner k * (|P.A h - P.A g| + 92) := by
  have hn := abs_nonneg (P.A h - P.A g)
  apply le_trans _ (mul_le_mul_of_nonneg_right (P.local_weight k) (by linarith :
    0 ≤ |P.A h - P.A g| + 92))
  rw [Finset.sum_mul]
  apply Finset.sum_le_sum
  intro i _
  unfold localW
  split
  · rename_i hu
    apply mul_le_mul_of_nonneg_left _ (wt_pos _ _)
    have eg : gap g.atK (g.army i) ≤ 21 := by
      have := small_gap _ _ _ (P.near_contact g cg hu)
      norm_num at this
      exact this
    have eh : gap h.atK (h.army i) ≤ 21 := by
      have := small_gap _ _ _ (P.near_contact h ch hu)
      norm_num at this
      exact this
    linarith [P.drift g hg hh,gap_symm g.atK (g.army i),
      gap_tri (g.army i) g.atK (h.army i),gap_tri g.atK h.atK (h.army i)]
  · simp

lemma mass_nonneg (w : Idx → ℚ) (hw : ∀ i, 0 ≤ w i) (a b : Centres) :
    0 ≤ mass w a b :=
  Finset.sum_nonneg fun i _ => mul_nonneg (hw i) (gNorm_nonneg _)

lemma combine_cost (k : Idx) (A E M : ℚ)
    (he : 0 ≤ E) (hm : M ≤ inner k * (|A| + 92) + E)
    (hb : E ≤ speed k * (P.slope*A + 184)) : M - 0.992*A ≤ 2000 := by
  have hs := P.slope_limits
  rcases le_total 0 A with h | h
  · rw [abs_of_nonneg h] at hm
    have := mul_le_mul_of_nonneg_right hs.2 h
    unfold inner speed at *
    split_ifs at * <;> linarith
  · rw [abs_of_nonpos h] at hm
    have := mul_le_mul_of_nonpos_right hs.1 h
    unfold inner speed at *
    split_ifs at * <;> linarith

def cost (k : Idx) (g h : Game n) :=
  mass (wt k) g.army h.army - 0.992*(P.A h - P.A g)

lemma contact_cost (k : Idx) (r : ReflTransGen P.Edge g h)
    (hg : P.valid g) (hh : P.valid h) (cg : P.contact g) (ch : P.contact h) :
    P.cost k g h ≤ 2000 := by
  have ho := P.account_span k r (P.intact_contact _ ch)
  unfold cost
  apply P.combine_cost k _ (mass (P.outerW k) g.army h.army)
  · apply mass_nonneg
    intro i
    unfold outerW
    split
    · exact le_rfl
    · exact wt_pos _ _
  · rw [P.split_mass]
    exact add_le_add_left (P.contact_motion k hg hh cg ch) _
  · have hs : 0 ≤ speed k := by unfold speed; split <;> norm_num
    apply ho.trans (mul_le_mul_of_nonneg_left _ hs)
    unfold budget
    linarith [P.tally_bound g hg cg,P.tally_bound h hh ch]

noncomputable def allowance (g : Game n) := min 220 (max 0 (0.992 * P.F g))

lemma allow_eq (hg : P.valid g) : P.allowance g = 0.992*P.F g := by
  have := P.F_bounds g hg
  unfold allowance
  rw [max_eq_right (by linarith),min_eq_right (by linarith)]

lemma valid_path (r : ReflTransGen P.Edge g h) : g = h ∨ P.valid g ∧ P.valid h := by
  induction r with
  | refl => exact .inl rfl
  | tail _ he ih =>
    exact .inr ⟨ih.elim (fun eq => eq.symm ▸ he.before) And.left,he.after⟩

lemma prefix_cost (k : Idx) (r : ReflTransGen P.Edge g h) : P.cost k g h ≤ 2500 := by
  apply travel P.contact P.allowance (P.cost k) _ _ _ _ _ _ r
  · intro a; simp [cost,mass,gap_self]
  · intro a b c
    unfold cost
    linarith [mass_tri _ (wt_pos k) a.army b.army c.army]
  · intro p
    unfold allowance
    exact ⟨le_min (by norm_num) (le_max_left _ _),min_le_left _ _⟩
  · intro a b he hn
    obtain ⟨i,hi,_⟩ := he.move
    rw [P.allow_eq he.before,P.allow_eq he.after,cost,mass_one hi]
    have hl := one_weight hi k
    have hs : speed k ≤ 15/16 := by unfold speed; split <;> norm_num
    linarith [he.fast hn]
  · intro a b he
    obtain ⟨i,hi,_⟩ := he.move
    have hh := (P.shift a _ (h := b) rfl).2
    have hl := progress_bound P.d ((rel_king P.u _ _).mpr hi.step)
    rw [cost,mass_one hi]
    have hs : speed k ≤ 15/16 := by unfold speed; split <;> norm_num
    linarith [one_weight hi k]
  · intro a b h ca cb
    rcases P.valid_path h with he|⟨va,vb⟩
    · subst b; norm_num [cost,mass,gap_self]
    · exact P.contact_cost k h va vb ca cb

lemma zero_A : P.A P.start = 0 := by
  simp [A,progress,displacement,rel_self]

lemma prefix_mass (k : Idx) (r : ReflTransGen P.Edge P.start g) :
    mass (wt k) P.start.army g.army ≤ 0.992 * P.A g + 2500 := by
  have h := P.prefix_cost k r
  rw [cost,P.zero_A] at h
  linarith

lemma abs_A (r : ReflTransGen P.Edge P.start g) (ha : P.A g ≤ 10^9+2) :
    |P.A g| ≤ 10^9+2 := by
  rw [abs_le]
  exact ⟨by linarith [mass_nonneg _ (wt_pos 0) P.start.army g.army,P.prefix_mass 0 r],ha⟩

lemma near_start (r : ReflTransGen P.Edge P.start g) (hg : P.valid g) (ha : P.A g ≤ 10^9+2) :
    gap P.start.atK g.atK ≤ 10^9+52 := by
  have hh := P.drift P.start P.first hg
  rw [P.zero_A,sub_zero] at hh
  linarith [P.abs_A r ha]

lemma rank_path (r : ReflTransGen P.Edge g h) : g = h ∨ h.rank < g.rank := by
  induction r with
  | refl => exact .inl rfl
  | tail _ e ih =>
    obtain ⟨i,hi,_⟩ := e.move
    exact .inr (ih.elim (fun h => h.symm ▸ hi.less) (fun h => hi.less.trans h))

end OMA.S_oeis_a227437.Plan

namespace OMA.S_oeis_a227437
open Lanes Relation

variable {n : ℕ}

def Remote (g : Game n) (i : Idx) : Prop := 10^12 < gap g.atK (g.army i)

lemma team_exists (g : Game n) (hs : ∀ i, Rc ≤ gNorm (vsub g.atK (g.centres i))) :
    ∃ t : Team, ∀ i, ¬ t.uses i → Remote g i := by
  have pair (k : Idx) (hk : k ≠ 0) : Remote g 0 ∨ Remote g k := by
    have h := hs k
    change Rc ≤ gap (g.centres k) g.atK at h
    rw [gap_symm] at h
    have ho : vadd (scale (5/8) g.atK) (scale (3/8) g.atK) = g.atK := by
      ext <;> simp [scale,vadd] <;> ring
    have ht := gap_add (scale (5/8) g.atK) (scale (3/8) g.atK)
      (scale (5/8) (g.army 0)) (scale (3/8) (g.army k))
    rw [ho,gap_scale,gap_scale] at ht
    rw [Game.centres,cloud,if_neg hk] at h
    norm_num [Rc] at h ht
    unfold Remote
    by_contra! he
    linarith
  by_cases hw : Remote g 0
  · have triple : Remote g 1 ∨ Remote g 2 ∨ Remote g 3 := by
      have h := hs 0
      change Rc ≤ gap (g.centres 0) g.atK at h
      rw [gap_symm,Game.centres,cloud,if_pos rfl] at h
      have ho : scale (1/3) (vadd g.atK (vadd g.atK g.atK)) = g.atK := by
        ext <;> simp [scale,vadd] <;> ring
      have ht := gap_scale (1/3) (vadd g.atK (vadd g.atK g.atK))
        (vadd (g.army 1) (vadd (g.army 2) (g.army 3)))
      rw [ho] at ht
      norm_num [Rc] at h ht
      unfold Remote
      by_contra! he
      linarith [gap_add g.atK (vadd g.atK g.atK) (g.army 1) (vadd (g.army 2) (g.army 3)),
        gap_add g.atK g.atK (g.army 2) (g.army 3)]
    rcases triple with hx|hy|hz
    · refine ⟨⟨false,2,3,by decide,by decide,by decide⟩,?_⟩
      intro i; fin_cases i <;> simp +decide [Team.uses] <;> assumption
    · refine ⟨⟨false,1,3,by decide,by decide,by decide⟩,?_⟩
      intro i; fin_cases i <;> simp +decide [Team.uses] <;> assumption
    · refine ⟨⟨false,1,2,by decide,by decide,by decide⟩,?_⟩
      intro i; fin_cases i <;> simp +decide [Team.uses] <;> assumption
  · refine ⟨⟨true,1,2,by decide,by decide,by decide⟩,?_⟩
    intro i hi
    exact (pair i (by simpa [Team.uses] using hi)).resolve_left hw

lemma clearance_step {s t : Square n} (h : 2*10^9 < clearance s)
    (hg : gap (loc s) (loc t) ≤ 10^9+52) : 0 < clearance t := by
  have hb := (chebyshev_le_gNorm _).trans hg
  simp only [vsub,loc,max_le_iff,abs_le] at hb
  have hx : (-(10^9+52):ℤ) ≤ (t.1.val:ℤ)-s.1.val ∧
      (t.1.val:ℤ)-s.1.val ≤ 10^9+52 := by exact_mod_cast hb.1
  have hy : (-(10^9+52):ℤ) ≤ (t.2.val:ℤ)-s.2.val ∧
      (t.2.val:ℤ)-s.2.val ≤ 10^9+52 := by exact_mod_cast hb.2
  simp only [clearance,edgeClear,lt_min_iff] at h ⊢
  omega

namespace Plan

variable (P : Plan n) {g : Game n}

lemma room (hc : 2*10^9 < clearance P.start.p.blackKing)
    (ht : ∀ i, ¬P.team.uses i → Remote P.start i)
    (r : ReflTransGen P.Edge P.start g) (hg : P.valid g) (ha : P.A g ≤ 10^9+2) :
    P.clear g := by
  have hb := P.near_start r hg ha
  refine ⟨clearance_step hc hb,?_⟩
  intro i hi
  have hx := ht i hi
  unfold Remote at hx
  let k : Idx := if i = 0 then 1 else 0
  have hw : 1/3 ≤ wt k i := by
    unfold k wt
    by_cases h : i = 0 <;> norm_num [h]
  have hle : wt k i * gap (P.start.army i) (g.army i) ≤ mass (wt k) P.start.army g.army := by
    unfold mass
    exact Finset.single_le_sum (f := fun j => wt k j * gap (P.start.army j) (g.army j))
      (fun j _ => mul_nonneg (wt_pos _ _) (gNorm_nonneg _)) (Finset.mem_univ i)
  have hm := mul_le_mul_of_nonneg_right hw
    (show 0 ≤ gap (P.start.army i) (g.army i) from gNorm_nonneg _)
  linarith [P.prefix_mass k r,gap_tri P.start.atK g.atK (P.start.army i),
    gap_tri g.atK (g.army i) (P.start.army i),gap_symm (P.start.army i) (g.army i)]

lemma end_run (hc : 2*10^9 < clearance P.start.p.blackKing)
    (ht : ∀ i, ¬P.team.uses i → Remote P.start i) :
    ∃ h, ReflTransGen P.Edge P.start h ∧ P.valid h ∧ 10^9 ≤ P.A h ∧ P.A h ≤ 10^9+2 := by
  suffices ∀ m (g : Game n), g.rank = m → ReflTransGen P.Edge P.start g → P.valid g →
      P.A g ≤ 10^9+2 →
      ∃ h, ReflTransGen P.Edge P.start h ∧ P.valid h ∧ 10^9 ≤ P.A h ∧ P.A h ≤ 10^9+2 by
    exact this _ _ rfl .refl P.first (by rw [P.zero_A]; norm_num)
  intro m
  induction m using Nat.strong_induction_on with
  | h m ih =>
    intro g eq r hg ha
    by_cases stop : 10^9 ≤ P.A g
    · exact ⟨g,r,hg,stop,ha⟩
    obtain ⟨h,he⟩ := P.extend g hg (P.room hc ht r hg ha)
    obtain ⟨i,hi,_⟩ := he.move
    refine ih h.rank (by rw [← eq]; exact hi.less) h rfl (r.tail he) he.after ?_
    have hp := progress_bound P.d ((rel_king P.u _ _).mpr hi.step)
    linarith [(P.shift g _ (h := h) rfl).2]

lemma tracks_run (r : ReflTransGen P.Edge P.start g) (hg : P.valid g)
    (lo : 10^9 ≤ P.A g) (hi : P.A g ≤ 10^9 + 2) :
    Tracks P.start.atK P.start.centres P.u g.atK g.centres := by
  constructor
  · have hm := P.motion P.start P.first hg
    rw [P.zero_A,sub_zero] at hm
    let point (t : ℚ) := vadd P.start.atK (scale t (dirVec P.u))
    have he : gap (point (10^9)) (point (P.A g)) = P.A g - 10^9 := by
      unfold gap
      rw [show vsub (point (P.A g)) (point (10^9)) = scale (P.A g - 10^9) (dirVec P.u) by
        ext <;> simp [point,scale,vsub,vadd] <;> ring,
        gNorm_scale,gNorm_dir,abs_of_nonneg (sub_nonneg.mpr lo),mul_one]
    change gap (point (10^9)) g.atK ≤ (1 / 100000:ℚ) * 10^9
    change gap (point (P.A g)) g.atK ≤ 50 at hm
    apply le_trans (gap_tri (point (10^9)) (point (P.A g)) g.atK)
    rw [he]
    linarith
  · intro i
    apply le_trans (cloud_gap i P.start.army g.army)
    linarith [P.prefix_mass i r]

end Plan

theorem local_run : LocalRun := by
  intro n m p a u hp hl hf hc hs
  obtain ⟨g,rfl,rfl,rfl⟩ := initGame hp hl hf
  obtain ⟨t,ht⟩ := team_exists g hs
  let P : Plan n := ⟨u,t,g⟩
  obtain ⟨h,r,hv,lo,hi⟩ := P.end_run hc ht
  have he : P.start ≠ h := by
    intro eq
    rw [← eq,P.zero_A] at lo
    norm_num at lo
  exact ⟨h.atK,h.centres,P.tracks_run r hv lo hi,h.rank,
    (P.rank_path r).resolve_left he,h.p,h.army,h.legal,h.labels,h.loss,rfl,rfl⟩

end OMA.S_oeis_a227437

theorem OMA.solution : type_of% @OMA.S_oeis_a227437.main :=
  OMA.S_oeis_a227437.eventual_draw OMA.S_oeis_a227437.local_run
