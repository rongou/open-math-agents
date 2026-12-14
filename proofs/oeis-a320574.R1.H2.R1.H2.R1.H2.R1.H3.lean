import OMAReductions.R_oeis_a320574_R1_H2_R1_H2_R1_H2_R1
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Indicator
import Mathlib.Algebra.BigOperators.Group.Finset.Lemmas
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Algebra.Prime.Lemmas
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Max
import Mathlib.Data.Finset.Prod
import Mathlib.Data.Finset.Sort
import Mathlib.Data.Int.GCD
import Mathlib.Data.Int.Interval
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Data.Nat.GCD.Basic
import Mathlib.Data.Nat.Prime.Defs
import Mathlib.Data.Nat.Prime.Int
import Mathlib.Data.Real.Basic
import Mathlib.NumberTheory.LegendreSymbol.Basic
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

-- Credit: @mathceo

noncomputable section
/-! Uniform estimates for the five-anchor half-turn argument.
The two inputs to the small-radius estimate bound the number of lattice
points of one color by counting deficit sums and by arc length, respectively.
The large-radius estimate uses a common linear cap on the number of old
colors. All statements use N = n - 1. -/

namespace H2UniformCorners

private theorem square_mod_two (z : ℤ) : z^2 % 2 = z % 2 := by
  rw [pow_two, Int.mul_emod]
  have h : z % 2 = 0 ∨ z % 2 = 1 := by omega
  rcases h with h | h <;> simp [h]

theorem deficit_sum_parity (N a b : ℤ) :
    ((N-a)^2+(N-b)^2) % 2 = (a+b) % 2 := by
  rw [Int.add_emod, square_mod_two, square_mod_two]
  omega

/-- The sum of deficits and the color determine the unordered coordinates. -/
theorem ordered_coordinates (N a b c d : ℤ) (sums : a+b = c+d)
    (colors : (N-a)^2+(N-b)^2 = (N-c)^2+(N-d)^2) :
    (a = c ∧ b = d) ∨ (a = d ∧ b = c) := by
  rw [show b = c+d-a by omega] at colors
  have prod : (a-c)*(a-d) = 0 := by nlinarith only [colors]
  rcases mul_eq_zero.mp prod with h | h
  · left; omega
  · right; omega

/-- A fixed color in a deficit-sum interval of width h occupies at most
h+2 lattice points. The coding assigns the two possible orders of each sum
to adjacent integer slots. Consecutive eligible sums differ by at least two. -/
theorem circle_points (S : Finset (ℕ × ℕ)) (N lo hi : ℕ) (color : ℤ)
    (bounds : ∀ p ∈ S, lo ≤ p.1+p.2 ∧ p.1+p.2 ≤ hi)
    (norm : ∀ p ∈ S, ((N:ℤ)-p.1)^2+((N:ℤ)-p.2)^2 = color) :
    S.card ≤ hi-lo+2 := by
  let code (p : ℕ × ℕ) := p.1+p.2-lo + if p.1 ≤ p.2 then 0 else 1
  suffices S.card ≤ (Finset.range (hi-lo+2)).card by simpa using this
  apply Finset.card_le_card_of_injOn code
  · intro p hp
    apply Finset.mem_range.mpr
    obtain ⟨hl, hh⟩ := bounds p hp
    dsimp [code]
    split <;> omega
  · intro p hp q hq heq
    have bp := bounds p hp
    have bq := bounds q hq
    have eqNorm := (norm p hp).trans (norm q hq).symm
    have eqParity : ((p.1:ℤ)+p.2)%2 = ((q.1:ℤ)+q.2)%2 := by
      rw [← deficit_sum_parity N p.1 p.2, ← deficit_sum_parity N q.1 q.2, eqNorm]
    dsimp [code] at heq
    split at heq <;> split at heq
    all_goals
      have sums : (p.1:ℤ)+p.2 = (q.1:ℤ)+q.2 := by omega
      rcases ordered_coordinates N p.1 p.2 q.1 q.2 sums eqNorm with h | h <;>
        apply Prod.ext <;> omega

/-- Two representations of one color have nearby sums of coordinate deficits.
The inequality on their norms is (5) in the corner proof. -/
theorem deficit_sum_spread (N u d e : ℝ) (hu : u < N) (hd : 0 ≤ d)
    (hde : d ≤ e) (he : e ≤ 2*u) (h : 2*N*(e-d) ≤ e^2-d^2/2) :
    e-d ≤ u^2/(N-u) := by
  apply (le_div_iff₀ (by linarith : 0 < N-u)).2
  have h₁ := mul_nonneg (sub_nonneg.mpr he) (sub_nonneg.mpr hde)
  have h₂ := mul_nonneg (sub_nonneg.mpr he) (show 0 ≤ 2*u+e by linarith)
  nlinarith only [h, h₁, h₂, sq_nonneg (e-d)]

/-- The cardinality bound from deficit sums for any finite subset of a
circle in the nonnegative integer quadrant. -/
theorem diagonal_multiplicity (S : Finset (ℕ × ℕ)) (N : ℕ) (u : ℝ)
    (hu : u < N) (color : ℤ)
    (norm : ∀ p ∈ S, ((N:ℤ)-p.1)^2+((N:ℤ)-p.2)^2 = color)
    (window : ∀ p ∈ S, (p.1:ℝ)+p.2 ≤ 2*u) :
    (S.card:ℝ) ≤ 2+u^2/(N-u) := by
  by_cases nonempty : S.Nonempty
  · obtain ⟨p, hp, low⟩ := S.exists_min_image (fun z => z.1+z.2) nonempty
    obtain ⟨q, hq, high⟩ := S.exists_max_image (fun z => z.1+z.2) nonempty
    have sorted : p.1+p.2 ≤ q.1+q.2 := low q hq
    have sortedR : (p.1:ℝ)+p.2 ≤ (q.1:ℝ)+q.2 := by exact_mod_cast sorted
    have equalN := (norm p hp).trans (norm q hq).symm
    have equalR : ((N:ℝ)-p.1)^2+((N:ℝ)-p.2)^2 =
        ((N:ℝ)-q.1)^2+((N:ℝ)-q.2)^2 := by exact_mod_cast equalN
    have spread := deficit_sum_spread N u (p.1+p.2) (q.1+q.2) hu
      (by positivity) sortedR (window q hq) (by
        nlinarith only [equalR, mul_nonneg (Nat.cast_nonneg (α := ℝ) q.1)
          (Nat.cast_nonneg (α := ℝ) q.2), sq_nonneg ((p.1:ℝ)-p.2)])
    have bound := circle_points S N (p.1+p.2) (q.1+q.2) color
      (fun r hr => ⟨low r hr, high r hr⟩) norm
    have boundR : (S.card:ℝ) ≤ ((q.1+q.2-(p.1+p.2):ℕ):ℝ)+2 := by
      exact_mod_cast bound
    rw [Nat.cast_sub sorted, Nat.cast_add, Nat.cast_add] at boundR
    linarith
  · rw [Finset.not_nonempty_iff_eq_empty.mp nonempty]
    simp only [Finset.card_empty, Nat.cast_zero]
    have h := div_nonneg (sq_nonneg u) (sub_nonneg.mpr hu.le)
    linarith

/-- The small-radius choice of s satisfies the constraint on anchor weights. -/
theorem small_radius (N u : ℝ) (hu : 0 ≤ u) (ht : u ≤ N/20) :
    N*(37*u/40) ≤ N*u-3*u^2/2 := by
  nlinarith only [mul_nonneg hu (show 0 ≤ N-20*u by linarith)]

/-- The two circle estimates together give a single multiplicity bound. -/
theorem small_multiplicity (N u B : ℝ) (hn : 1000000 ≤ N) (hu : 220 ≤ u)
    (diagonal : B ≤ 2+u^2/(N-u)) (arc : 8000 < u → B ≤ 2+(37*u/40)/95) :
    B ≤ (u-10)/100 := by
  by_cases h : u ≤ 8000
  · have hd : 0 < N-u := by linarith
    have h₁ := mul_nonneg (sub_nonneg.mpr hu) (sub_nonneg.mpr h)
    have h₂ := mul_nonneg (sub_nonneg.mpr hn) (show 0 ≤ u-210 by linarith)
    have h₃ : u^2/(N-u) ≤ (u-210)/100 := by
      apply (div_le_iff₀ hd).2
      nlinarith only [h₁, h₂, hu]
    linarith
  · have hArc := arc (lt_of_not_ge h)
    linarith

/-- Apply the common small-radius bound to a geometric color fiber.
Only the arc bound for u above 8000 is an external circle estimate. -/
theorem small_circle_multiplicity (S : Finset (ℕ × ℕ)) (N : ℕ) (u : ℝ)
    (hn : 1000000 ≤ (N:ℝ)) (hu : 220 ≤ u) (hi : u ≤ (N:ℝ)/20) (color : ℤ)
    (norm : ∀ p ∈ S, ((N:ℤ)-p.1)^2+((N:ℤ)-p.2)^2 = color)
    (window : ∀ p ∈ S, (p.1:ℝ)+p.2 ≤ 2*u)
    (arc : 8000 < u → (S.card:ℝ) ≤ 2+(37*u/40)/95) :
    (S.card:ℝ) ≤ (u-10)/100 :=
  small_multiplicity N u S.card hn hu
    (diagonal_multiplicity S N u (by linarith) color norm window) arc

/-- A single five-anchor budget throughout 220 ≤ u ≤ N/20. -/
theorem small_budget (N u B : ℝ) (hn : 1000000 ≤ N) (hu : 220 ≤ u)
    (diagonal : B ≤ 2+u^2/(N-u)) (arc : 8000 < u → B ≤ 2+(37*u/40)/95) :
    5*(8*(2*u+1))*B + 14*(37*u/40+1) < (37*u/40)^2 := by
  have h := small_multiplicity N u B hn hu diagonal arc
  have hm := mul_le_mul_of_nonneg_left h (show 0 ≤ 2*u+1 by linarith)
  nlinarith only [hm, hu, sq_nonneg (u-220)]

/-- Each of the first nine rows has normalized weight at most N/4+8. -/
theorem first_nine_weight (N i b : ℝ) (hn : 0 ≤ N) (hi : i ≤ 8) :
    N*(i+b)-(i^2+b^2) ≤ N*(N/4+8) := by
  nlinarith only [mul_nonneg hn (sub_nonneg.mpr hi), sq_nonneg i, sq_nonneg (b-N/2)]

/-- If both orientations of an old rook orbit yield eligible colors, its
upper representative lies in one of the first 64 rows. Here P and Q are the
normalized weights of the two rook orbits. -/
theorem two_orientations_depth (N t P Q i L L' : ℝ) (hn : 0 < N)
    (ht : t ≤ N/4+8) (hp : 0 ≤ P) (hi : i ≤ 2*Q)
    (hL : 2*N^2-4*N*t < L) (hL' : 2*N^2-4*N*t < L')
    (parallelogram : L+L' = 2*N^2-2*N*(P+Q)) : i < 64 := by
  have hQ : Q < 4*t-N-P := by
    by_contra! hc
    have h := mul_nonneg hn.le (sub_nonneg.mpr hc)
    nlinarith only [hL, hL', parallelogram, h]
  linarith

/-- Count each eligible orbit once and then count the double orientations.
A central singleton contributes to at most one of these two sets. -/
theorem count_orientations {ι : Type*} [DecidableEq ι] (S T : Finset ι)
    (k : ℕ) (orbits : (S ∪ T).card ≤ k) (both : (S ∩ T).card ≤ 64) :
    S.card+T.card ≤ k+64 := by
  have h := Finset.card_union_add_card_inter S T
  omega

/-- The affine choice joins the two endpoints of the allowed parabola. -/
theorem middle_radius (N u : ℝ) (lo : N/20 ≤ u) (hi : u ≤ N/6) :
    N*(N/80+27*u/40) ≤ N*u-3*u^2/2 := by
  nlinarith only [mul_nonneg (sub_nonneg.mpr lo) (sub_nonneg.mpr hi)]

/-- The local row count fits the same linear cap as the large-radius count. -/
theorem middle_old_colors (N u : ℝ) (hn : 0 ≤ N) (lo : N/20 ≤ u) :
    8*(2*u+1) ≤ 40*(N/80+27*u/40)-N+520 := by linarith

/-- At s=N/8 each of the eight possible first orbits has at most N/2+1
choices of second orbit, and at most 64 choices of an additional orientation. -/
theorem wide_old_colors (N : ℝ) :
    8*(N/2+1+64) = 40*(N/8)-N+520 := by linarith

/-- One budget for all u ≥ N/20, including the case t > N/4 where u need
not exist. For N/20 ≤ u ≤ N/6 take s=N/80+27u/40. For larger anchors take
s=N/8. The circle multiplicity estimate is the Gaussian-integer bound. -/
theorem large_budget (N s M B : ℝ) (hn : 1000000 ≤ N) (hm : 0 ≤ M)
    (old : M ≤ 40*s-N+520) (circle : B ≤ 460*N/1000000) :
    5*M*B+14*(s+1) < s^2 := by
  have h₁ := mul_le_mul_of_nonneg_left circle hm
  have h₂ := mul_le_mul_of_nonneg_right old (show 0 ≤ 460*N/1000000 by linarith)
  have h₃ := mul_nonneg (sub_nonneg.mpr hn) (show 0 ≤ N by linarith)
  nlinarith only [h₁, h₂, h₃, hn, sq_nonneg (s-23*N/500-7)]

end H2UniformCorners
end

noncomputable section
namespace H2PrimeLegs

private theorem split_prime {p : ℕ} (hp : Nat.Prime p) {u v : ℤ}
    (h : (p : ℤ) ∣ u*v) : (p : ℤ) ∣ u ∨ (p : ℤ) ∣ v := by
  simpa only [Int.natCast_dvd, Int.natAbs_mul, hp.dvd_mul] using h

private theorem squares_zero {x y : ℤ} (h : x^2+y^2=0) : x=0 ∧ y=0 := by
  have hx : x^2=0 := by nlinarith only [h,sq_nonneg x,sq_nonneg y]
  have hy : y^2=0 := by nlinarith only [h,sq_nonneg x,sq_nonneg y]
  simpa using And.intro hx hy

private theorem positive_reps {a b c d m : ℤ}
    (ha : 0< a) (hb : 0< b) (hc : 0< c) (hd : 0< d)
    (A : a^2+b^2=m) (C : c^2+d^2=m)
    (divisor : m ∣ a*d-b*c ∨ m ∣ a*d+b*c) :
    (a=c ∧ b=d) ∨ (a=d ∧ b=c) := by
  have ad := mul_pos ha hd
  have bc := mul_pos hb hc
  have dot_le : a*d+b*c ≤ m := by nlinarith only [A,C,sq_nonneg (a-d),sq_nonneg (b-c)]
  have hm : 0< m := by omega
  rcases divisor with hu | hv
  · have zero := Int.eq_zero_of_abs_lt_dvd hu (abs_lt.mpr (by constructor <;> omega))
    have det : (a*c+b*d)^2 + (a*d-b*c)^2 = m*m := by
      calc _ = (a^2+b^2)*(c^2+d^2) := by ring
           _ = _ := by rw [A,C]
    rw [zero] at det
    have prod : (a*c+b*d-m)*(a*c+b*d+m)=0 := by nlinarith only [det]
    have dot : a*c+b*d=m := by
      rcases mul_eq_zero.mp prod with h | h
      · omega
      · have := mul_pos ha hc
        have := mul_pos hb hd
        omega
    have z := squares_zero (x := a-c) (y := b-d) (by nlinarith only [A,C,dot])
    exact Or.inl (by omega)
  · have dot : a*d+b*c=m := by
      by_contra ne
      have zero := Int.eq_zero_of_dvd_of_nonneg_of_lt (by omega) (lt_of_le_of_ne dot_le ne) hv
      omega
    have z := squares_zero (x := a-d) (y := b-c) (by nlinarith only [A,C,dot])
    exact Or.inr (by omega)

private theorem product_identity {a b c d m : ℤ} (A : a^2+b^2=m) (C : c^2+d^2=m) :
    (a*d-b*c)*(a*d+b*c)=m*(d^2-b^2) := by
  calc _ = (a^2+b^2)*d^2 - b^2*(c^2+d^2) := by ring
       _ = _ := by rw [A,C]; ring

/-- A prime norm has at most one unordered pair of positive legs. -/
theorem prime {a b c d p : ℕ} (hp : Nat.Prime p)
    (ha : 0< a) (hb : 0< b) (hc : 0< c) (hd : 0< d)
    (A : a^2+b^2=p) (C : c^2+d^2=p) :
    (a=c ∧ b=d) ∨ (a=d ∧ b=c) := by
  have A' : (a:ℤ)^2+(b:ℤ)^2=p := by exact_mod_cast A
  have C' : (c:ℤ)^2+(d:ℤ)^2=p := by exact_mod_cast C
  have split := split_prime hp ⟨_,product_identity A' C'⟩
  have eq := positive_reps (by exact_mod_cast ha) (by exact_mod_cast hb)
    (by exact_mod_cast hc) (by exact_mod_cast hd) A' C' split
  exact_mod_cast eq

private theorem even_factors {a b c d m : ℤ} (A : a^2+b^2=2*m) (C : c^2+d^2=2*m) :
    (a*d-b*c)%2=0 ∧ (a*d+b*c)%2=0 := by
  have square (x : ℤ) : x^2%2 = x%2 := by
    rw [pow_two,Int.mul_emod]
    rcases Int.emod_two_eq_zero_or_one x with h | h <;> simp [h]
  have eqA : (a%2+b%2)%2=0 := by
    rw [← square a,← square b,← Int.add_emod,A]; omega
  have eqC : (c%2+d%2)%2=0 := by
    rw [← square c,← square d,← Int.add_emod,C]; omega
  rw [Int.sub_emod, Int.add_emod (a*d), Int.mul_emod a, Int.mul_emod b]
  have bb : b%2 = a%2 := by omega
  have dd : d%2 = c%2 := by omega
  rw [bb, dd]
  rcases Int.emod_two_eq_zero_or_one a with aa | aa <;>
    rcases Int.emod_two_eq_zero_or_one c with cc | cc <;> simp [aa,cc]

private theorem double_divides {p : ℕ} (odd : p%2=1) {x : ℤ}
    (hx : x%2=0) (div : (p:ℤ) ∣ x) : 2*(p:ℤ) ∣ x := by
  obtain ⟨k,rfl⟩ := div
  have odd' : (p:ℤ)%2=1 := by exact_mod_cast odd
  rw [Int.mul_emod,odd',one_mul,Int.emod_emod] at hx
  obtain ⟨l,hl⟩ := Int.dvd_of_emod_eq_zero hx
  exact ⟨l,by rw [hl]; ring⟩

/-- The odd prime factor in a twice-prime norm also forces uniqueness.
The determinant and the companion sum are even, so divisibility by p
lifts to divisibility by the complete norm. -/
theorem twice_prime {a b c d p : ℕ} (hp : Nat.Prime p) (odd : p%2=1)
    (ha : 0< a) (hb : 0< b) (hc : 0< c) (hd : 0< d)
    (A : a^2+b^2=2*p) (C : c^2+d^2=2*p) :
    (a=c ∧ b=d) ∨ (a=d ∧ b=c) := by
  have A' : (a:ℤ)^2+(b:ℤ)^2=2*p := by exact_mod_cast A
  have C' : (c:ℤ)^2+(d:ℤ)^2=2*p := by exact_mod_cast C
  have prod := product_identity A' C'
  have split := split_prime hp (u := (a:ℤ)*d-b*c) (v := (a:ℤ)*d+b*c)
    ⟨2*((d:ℤ)^2-b^2),by rw [prod]; ring⟩
  have even := even_factors A' C'
  have eq := positive_reps (by exact_mod_cast ha) (by exact_mod_cast hb)
    (by exact_mod_cast hc) (by exact_mod_cast hd) A' C'
    (split.imp (double_divides odd even.1) (double_divides odd even.2))
  exact_mod_cast eq


private theorem mod_four_cases (z : ℕ) : z%4=0 ∨ z%4=1 ∨ z%4=2 ∨ z%4=3 := by omega

/-- Certificate obligation for a surviving entry of the odd-divisor sieve.
Excluding odd prime factors up to sqrt(2*g^2) suffices; no primality test
on the norm itself is assumed. -/
theorem sieve {g b a c : ℕ} (godd : g%2=1) (bp : 0< b) (bg : b< g)
    (survives : ∀ q : ℕ, Nat.Prime q → q≠2 → q^2 ≤ 2*g^2 → ¬q ∣ g^2+b^2)
    (ap : 0< a) (cp : 0< c) (eq : a^2+c^2=g^2+b^2) :
    (a=g ∧ c=b) ∨ (a=b ∧ c=g) := by
  let m := g^2+b^2
  have gp : 0< g := by omega
  have gm : 2 ≤ g := by omega
  have big : 4< m := by
    unfold m
    nlinarith [Nat.mul_self_le_mul_self gm, Nat.mul_self_le_mul_self bp]
  have lim : m ≤ 2*g^2 := by
    unfold m
    nlinarith [Nat.mul_self_le_mul_self bg.le]
  have primeCore (u : ℕ) (hu : 1< u) (odd : u%2=1) (dv : u∣m) (ub : u≤ m) :
      Nat.Prime u := by
    by_contra composite
    have qp := Nat.minFac_prime (by omega : u≠1)
    have qd := Nat.minFac_dvd u
    have ne : u.minFac ≠ 2 := by
      intro two
      rw [two] at qd
      have := Nat.mod_eq_zero_of_dvd qd
      omega
    exact survives u.minFac qp ne ((Nat.minFac_sq_le_self (by omega) composite).trans
      (ub.trans lim)) (dvd_trans qd dv)
  by_cases even : m%2=0
  · have g4 : g^2%4=1 := by
      rw [pow_two,Nat.mul_mod]
      rcases mod_four_cases g with h | h | h | h <;> simp [h] <;> omega
    have b4 : b^2%4=0 ∨ b^2%4=1 := by
      rw [pow_two,Nat.mul_mod]
      rcases mod_four_cases b with h | h | h | h <;> simp [h]
    have m4 : m%4=2 := by
      have e : m%4=(g^2%4+b^2%4)%4 := Nat.add_mod _ _ _
      omega
    have half : m=2*(m/2) := by omega
    have odd : (m/2)%2=1 := by omega
    have hp := primeCore (m/2) (by omega) odd ⟨2,by omega⟩ (by omega)
    exact twice_prime hp odd ap cp gp bp (eq.trans half) half
  · have hp := primeCore m (by omega) (by omega) (dvd_refl _) (le_refl _)
    exact prime hp ap cp gp bp eq rfl

end H2PrimeLegs
end

noncomputable section
namespace H2DivisorProduct

open Finset

def exceptions : Finset ℕ := {5,13,17,29,37,41,53,61}

noncomputable def correction (p : ℕ) : ℝ :=
  if p=5 then 4096/125 else if p ∈ exceptions then 64/p else 1

private theorem successor_ratio {a K : ℝ} (start : 0 < a) (_base : 0 ≤ K)
    (h : (a+1)^6 ≤ K*a^6) {x : ℝ} (large : a ≤ x) :
    (x+1)^6 ≤ K*x^6 := by
  have xp : 0 ≤ x := by linarith
  have first : a*(x+1) ≤ (a+1)*x := by linarith
  have powers := pow_le_pow_left₀ (mul_nonneg start.le (by linarith : 0≤ x+1)) first 6
  rw [mul_pow,mul_pow] at powers
  have second := mul_le_mul_of_nonneg_right h (pow_nonneg xp 6)
  by_contra! fail
  have contra := mul_lt_mul_of_pos_left fail (pow_pos start 6)
  nlinarith only [powers,second,contra]

private theorem propagate (p : ℕ) (C : ℝ) (k : ℕ)
    (initial : ((k:ℝ)+1)^6 ≤ C*(p:ℝ)^k)
    (ratio : ∀ x : ℝ, (k:ℝ)+1 ≤ x → (x+1)^6 ≤ (p:ℝ)*x^6) :
    ∀ e : ℕ, k ≤ e → ((e:ℝ)+1)^6 ≤ C*(p:ℝ)^e := by
  intro e he
  induction e,he using Nat.le_induction with
  | base => exact initial
  | succ i bound ih =>
    have b : (k:ℝ) ≤ i := by exact_mod_cast bound
    have r := ratio ((i:ℝ)+1) (by linarith)
    have t := mul_le_mul_of_nonneg_left ih (Nat.cast_nonneg (α := ℝ) p)
    rw [Nat.cast_succ,pow_succ (p:ℝ)]
    exact (r.trans t).trans_eq (by ring)

private theorem large_factor (p e : ℕ) (hp : 64 ≤ p) :
    ((e:ℝ)+1)^6 ≤ (p:ℝ)^e := by
  have pr : (64:ℝ) ≤ p := by exact_mod_cast hp
  have result := propagate p 1 0 (by norm_num) (by
    intro x hx
    exact successor_ratio (a:=1) (by norm_num) (by positivity)
      (by norm_num; linarith) (by simpa using hx)) e (Nat.zero_le _)
  simpa using result

private theorem five_factor (e : ℕ) : ((e:ℝ)+1)^6 ≤ (4096/125:ℝ)*5^e := by
  by_cases he : 3 ≤ e
  · apply propagate 5 (4096/125) 3 (by norm_num) _ e he
    intro x hx
    exact successor_ratio (a:=4) (by norm_num) (by norm_num) (by norm_num) (by norm_num at hx; exact hx)
  · interval_cases e <;> norm_num

private theorem medium_factor (p e : ℕ) (hp : 13 ≤ p) (small : p ≤ 64) :
    ((e:ℝ)+1)^6 ≤ (64/(p:ℝ))*(p:ℝ)^e := by
  have pr : (13:ℝ) ≤ p := by exact_mod_cast hp
  have pos : 0 < (p:ℝ) := by linarith
  cases e with
  | zero =>
    simp only [pow_zero,zero_add,one_pow,mul_one,Nat.cast_zero]
    apply (le_div_iff₀ pos).2
    simpa using (show (p:ℝ) ≤ 64 by exact_mod_cast small)
  | succ e =>
    apply propagate p (64/p) 1 _ _ (e+1) (by omega)
    · norm_num [div_mul_cancel₀ _ pos.ne']
    · intro x hx
      exact successor_ratio (a:=2) (by norm_num) pos.le (by norm_num; linarith) (by norm_num at hx; exact hx)

private theorem small_primes : ∀ p : Fin 64, Nat.Prime p.val → p.val%4=1 →
    p.val ∈ exceptions := by decide +kernel

theorem factor (p e : ℕ) (hp : Nat.Prime p) (split : p%4=1) :
    ((e:ℝ)+1)^6 ≤ correction p * (p:ℝ)^e := by
  by_cases five : p=5
  · subst p; simpa [correction] using five_factor e
  by_cases small : p < 64
  · have member := small_primes ⟨p,small⟩ hp split
    have lo : 13 ≤ p := by
      simp [exceptions] at member
      omega
    simpa [correction,five,member] using medium_factor p e lo small.le
  · have outside : p ∉ exceptions := by simp [exceptions]; omega
    simpa [correction,five,outside] using large_factor p e (by omega)


private theorem one_le_correction (p : ℕ) : 1 ≤ correction p := by
  unfold correction
  split
  · norm_num
  split
  next h =>
    simp [exceptions] at h
    rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> norm_num
  · rfl

private theorem correction_cap (S : Finset ℕ) : ∏ p ∈ S, correction p < 4585 := by
  have enlarge : ∏ p ∈ S, correction p ≤ ∏ p ∈ S ∪ exceptions, correction p := by
    have rhs := prod_sdiff (f := correction) (show S ⊆ S ∪ exceptions from subset_union_left)
    rw [← rhs]
    apply le_mul_of_one_le_left
    · exact prod_nonneg (fun p _ => (by linarith [one_le_correction p]))
    · simpa using (prod_le_prod (s := (S ∪ exceptions) \ S) (f := fun _ => (1:ℝ))
        (g := correction) (fun _ _ => zero_le_one) (fun p _ => one_le_correction p))
  have reduce : ∏ p ∈ S ∪ exceptions, correction p = ∏ p ∈ exceptions, correction p := by
    symm
    apply prod_subset subset_union_right
    intro p _ out
    have five : p ≠ 5 := by intro e; subst p; simp [exceptions] at out
    simp [correction,five,out]
  rw [reduce] at enlarge
  apply enlarge.trans_lt
  norm_num [exceptions,correction,Finset.prod_insert]

/-- The sixth power of the split-prime divisor product is at most 4585m
when the corresponding prime powers divide the squared radius m. -/
theorem product (S : Finset ℕ) (exp : ℕ → ℕ) (m : ℕ)
    (primes : ∀ p ∈ S, Nat.Prime p ∧ p%4=1)
    (powers : ∏ p ∈ S, p^(exp p) ≤ m) :
    ((∏ p ∈ S, ((exp p:ℝ)+1))^6) ≤ 4585*(m:ℝ) := by
  rw [← prod_pow]
  have bound := prod_le_prod (s := S)
    (f := fun p => ((exp p:ℝ)+1)^6) (g := fun p => correction p * (p:ℝ)^(exp p))
    (fun p _ => by positivity) (fun p hp => factor p _ (primes p hp).1 (primes p hp).2)
  rw [prod_mul_distrib] at bound
  have cap := correction_cap S
  have realP : ∏ p ∈ S, (p:ℝ)^(exp p) ≤ m := by exact_mod_cast powers
  have positive : 0 ≤ ∏ p ∈ S, (p:ℝ)^(exp p) := by positivity
  exact bound.trans ((mul_le_mul_of_nonneg_right cap.le positive).trans
    (mul_le_mul_of_nonneg_left realP (by norm_num)))

end H2DivisorProduct
end

noncomputable section
/-! Count ordered positive representations of an integer as a sum of two
squares by roots of -1. A Bézout identity supplies the root for each
primitive pair, with no prime assumption on the norm. -/
namespace H2PrimitiveRoots
open Finset

def positive (m : ℕ) : Finset (ℕ × ℕ) :=
  ((range (m+1)) ×ˢ (range (m+1))).filter
    (fun p => 0 < p.1 ∧ 0 < p.2 ∧ p.1^2+p.2^2=m)

def primitive (m : ℕ) : Finset (ℕ × ℕ) :=
  (positive m).filter (fun p => p.1.Coprime p.2)

def roots (m : ℕ) : Finset ℤ :=
  (Ico 0 (m:ℤ)).filter (fun r => (m:ℤ) ∣ r^2+1)

def root (m : ℕ) (p : ℕ × ℕ) : ℤ :=
  (Nat.gcdB p.1 p.2 * (p.1:ℤ) - Nat.gcdA p.1 p.2 * (p.2:ℤ)) % m

private theorem residue {M x y a b : ℤ} (hm : x^2+y^2=M) (bezout : x*a+y*b=1) :
    let q := b*x-a*y
    let r := q%M
    (M ∣ r^2+1) ∧ (M ∣ r*y-x) := by
  let q := b*x-a*y
  let r := q%M
  change (M ∣ r^2+1) ∧ (M ∣ r*y-x)
  have modId : r+M*(q/M) = q := Int.emod_add_mul_ediv q M
  have normId : q^2+1 = M*(a^2+b^2) := by
    dsimp [q]
    nlinarith only [congrArg (fun z : ℤ => z^2) bezout,
      congrArg (fun z : ℤ => z*(a^2+b^2)) hm]
  have yId : q*y-x = -a*M := by
    dsimp [q]
    nlinarith only [congrArg (fun z : ℤ => z*x) bezout,congrArg (fun z : ℤ => z*a) hm]
  constructor
  · exact ⟨a^2+b^2-(q/M)*(r+q),by
      nlinarith only [normId,congrArg (fun z : ℤ => z*(r+q)) modId]⟩
  · exact ⟨-a-(q/M)*y,by nlinarith only [yId,congrArg (fun z : ℤ => z*y) modId]⟩

theorem root_spec {m : ℕ} {p : ℕ × ℕ} (hp : p ∈ primitive m) :
    root m p ∈ roots m ∧ (m:ℤ) ∣ root m p*p.2-p.1 := by
  obtain ⟨hpos,co⟩ := mem_filter.mp hp
  obtain ⟨px,py,pm⟩ := (mem_filter.mp hpos).2
  have hm : (p.1:ℤ)^2+(p.2:ℤ)^2=m := by exact_mod_cast pm
  have mpos : 0 < (m:ℤ) := by
    nlinarith only [hm,sq_pos_of_pos (show (0:ℤ)< p.1 by omega),sq_nonneg (p.2:ℤ)]
  have bez := Nat.gcd_eq_gcd_ab p.1 p.2
  rw [co.gcd_eq_one] at bez
  have e : (p.1:ℤ)*Nat.gcdA p.1 p.2+(p.2:ℤ)*Nat.gcdB p.1 p.2=1 := by simpa using bez.symm
  have spec := residue hm e
  refine ⟨mem_filter.mpr ⟨mem_Ico.mpr ⟨?_,?_⟩,spec.1⟩,spec.2⟩
  · exact Int.emod_nonneg _ mpos.ne'
  · exact Int.emod_lt_of_pos _ mpos

theorem small_multiple_zero {M z : ℤ} (hm : 0 < M) (lo : -M < z) (hi : z < M)
    (div : M ∣ z) : z=0 := by
  obtain ⟨v,eq⟩ := div
  rcases lt_trichotomy v 0 with h|h|h
  · have e := mul_le_mul_of_nonneg_left (show v ≤ -1 by omega) hm.le
    nlinarith only [lo,eq,e]
  · rw [eq,h,mul_zero]
  · have e := mul_le_mul_of_nonneg_left (show 1 ≤ v by omega) hm.le
    nlinarith only [hi,eq,e]

/-- For two positive pairs of equal norm, the determinant is strictly
smaller than that norm in absolute value. If divisible by it, the pairs agree. -/
theorem determinant_unique {M a b c d : ℤ} (pa : 0 < a) (pb : 0 < b) (pc : 0 < c)
    (pd : 0 < d) (p : a^2+b^2=M) (q : c^2+d^2=M) (div : M ∣ a*d-c*b) :
    a=c ∧ b=d := by
  have mpos : 0 < M := by nlinarith only [p,sq_pos_of_pos pa,sq_pos_of_pos pb]
  have upper : a*d-c*b < M := by
    nlinarith only [p,q,sq_nonneg (a-d),sq_pos_of_pos pb,sq_pos_of_pos pc,mul_pos pc pb]
  have lower : -M < a*d-c*b := by
    nlinarith only [p,q,sq_nonneg (c-b),sq_pos_of_pos pa,sq_pos_of_pos pd,mul_pos pa pd]
  have zero := small_multiple_zero mpos lower upper div
  have det : a*d=c*b := by omega
  have prod : (a^2-c^2)*M=0 := by
    nlinarith only [congrArg (fun v : ℤ => v^2) det,congrArg (fun v : ℤ => a^2*v) q,
      congrArg (fun v : ℤ => c^2*v) p]
  have same : a^2=c^2 := by have h := (mul_eq_zero.mp prod).resolve_right mpos.ne'; omega
  exact ⟨(sq_eq_sq₀ pa.le pc.le).mp same,
    (sq_eq_sq₀ pb.le pd.le).mp (by omega)⟩

theorem root_injective (m : ℕ) : Set.InjOn (root m) ↑(primitive m) := by
  intro p hp q hq eq
  obtain ⟨_,hpRoot⟩ := root_spec hp
  obtain ⟨_,hqRoot⟩ := root_spec hq
  obtain ⟨u,eu⟩ := hpRoot
  obtain ⟨v,ev⟩ := hqRoot
  rw [← eq] at ev
  have d : (m:ℤ) ∣ (p.1:ℤ)*q.2-q.1*p.2 := by
    refine ⟨v*p.2-u*q.2,?_⟩
    nlinarith only [congrArg (fun z : ℤ => z*(q.2:ℤ)) eu,
      congrArg (fun z : ℤ => z*(p.2:ℤ)) ev]
  obtain ⟨pa,pb,pnorm⟩ := (mem_filter.mp (mem_filter.mp hp).1).2
  obtain ⟨qa,qb,qnorm⟩ := (mem_filter.mp (mem_filter.mp hq).1).2
  obtain ⟨a,b⟩ := determinant_unique (M := (m:ℤ)) (by exact_mod_cast pa) (by exact_mod_cast pb)
    (by exact_mod_cast qa) (by exact_mod_cast qb) (by exact_mod_cast pnorm)
    (by exact_mod_cast qnorm) d
  exact Prod.ext (by exact_mod_cast a) (by exact_mod_cast b)

theorem primitive_card (m : ℕ) : (primitive m).card ≤ (roots m).card :=
  card_le_card_of_injOn (root m) (fun _ hp => (root_spec hp).1) (root_injective m)

def squareFactors (m : ℕ) : Finset ℕ :=
  (range (m+1)).filter (fun g => 0 < g ∧ g^2 ∣ m)

def rootSum (m : ℕ) : ℕ := ∑ g ∈ squareFactors m, (roots (m/g^2)).card

theorem mem_squareFactors {m g : ℕ} (hm : 0 < m) :
    g ∈ squareFactors m ↔ 0 < g ∧ g^2 ∣ m := by
  constructor
  · exact fun h => (mem_filter.mp h).2
  · rintro ⟨hg,dvd⟩
    have le := Nat.le_of_dvd hm dvd
    have sq := Nat.mul_le_mul_left g (show 1 ≤ g by omega)
    exact mem_filter.mpr ⟨mem_range.mpr (by nlinarith),hg,dvd⟩

def reduceBy (g : ℕ) (p : ℕ × ℕ) := (p.1/g,p.2/g)

private theorem coordinate_bound {x y m : ℕ} (xpos : 0 < x) (ypos : 0 < y)
    (norm : x^2+y^2=m) : x ≤ m ∧ y ≤ m := by
  have xle := Nat.mul_le_mul_left x (show 1 ≤ x by omega)
  have yle := Nat.mul_le_mul_left y (show 1 ≤ y by omega)
  constructor <;> nlinarith only [norm,xle,yle,sq_nonneg x,sq_nonneg y]

private theorem reduce_spec {m : ℕ} {p : ℕ × ℕ} (hp : p ∈ positive m) :
    p.1.gcd p.2 ∈ squareFactors m ∧ reduceBy (p.1.gcd p.2) p ∈ primitive (m/(p.1.gcd p.2)^2) := by
  let g := p.1.gcd p.2
  obtain ⟨px,py,norm⟩ := (mem_filter.mp hp).2
  have gpos : 0 < g := Nat.gcd_pos_of_pos_left _ px
  have x : p.1/g*g=p.1 := Nat.div_mul_cancel (Nat.gcd_dvd_left _ _)
  have y : p.2/g*g=p.2 := Nat.div_mul_cancel (Nat.gcd_dvd_right _ _)
  have xp : 0 < p.1/g := by
    apply Nat.pos_of_ne_zero
    intro bad
    rw [bad,zero_mul] at x
    exact px.ne' x.symm
  have yp : 0 < p.2/g := by
    apply Nat.pos_of_ne_zero
    intro bad
    rw [bad,zero_mul] at y
    exact py.ne' y.symm
  have fac : ((p.1/g)^2+(p.2/g)^2)*g^2=m := by
    calc
      _ = (p.1/g*g)^2+(p.2/g*g)^2 := by ring
      _ = _ := by rw [x,y]; exact norm
  have reduced : (p.1/g)^2+(p.2/g)^2=m/g^2 := by
    rw [← fac,Nat.mul_div_cancel _ (pow_pos gpos 2)]
  have bound := coordinate_bound xp yp reduced
  have first := (coordinate_bound px py norm).1
  have gsmall : g ≤ p.1 := Nat.le_of_dvd px (Nat.gcd_dvd_left _ _)
  refine ⟨mem_filter.mpr ⟨mem_range.mpr (show g < m+1 by omega),gpos,
    ⟨(p.1/g)^2+(p.2/g)^2,by rw [Nat.mul_comm]; exact fac.symm⟩⟩,?_⟩
  apply mem_filter.mpr
  refine ⟨mem_filter.mpr ⟨mem_product.mpr ⟨mem_range.mpr (show p.1/g < m/g^2+1 by omega),
    mem_range.mpr (show p.2/g < m/g^2+1 by omega)⟩,xp,yp,reduced⟩,?_⟩
  exact Nat.coprime_div_gcd_div_gcd gpos

theorem gcd_fiber (m g : ℕ) :
    ((positive m).filter (fun p => p.1.gcd p.2=g)).card ≤ (primitive (m/g^2)).card := by
  apply card_le_card_of_injOn (reduceBy g)
  · intro p hp
    obtain ⟨pm,eq⟩ := mem_filter.mp hp
    have key := (reduce_spec pm).2
    rwa [eq] at key
  · intro p hp q hq eq
    have pg := (mem_filter.mp hp).2
    have qg := (mem_filter.mp hq).2
    obtain ⟨a,b⟩ := Prod.mk.inj eq
    have pa := Nat.div_mul_cancel (pg ▸ Nat.gcd_dvd_left p.1 p.2)
    have pb := Nat.div_mul_cancel (pg ▸ Nat.gcd_dvd_right p.1 p.2)
    have qa := Nat.div_mul_cancel (qg ▸ Nat.gcd_dvd_left q.1 q.2)
    have qb := Nat.div_mul_cancel (qg ▸ Nat.gcd_dvd_right q.1 q.2)
    exact Prod.ext (pa.symm.trans ((congrArg (fun z => z*g) a).trans qa))
      (pb.symm.trans ((congrArg (fun z => z*g) b).trans qb))

/-- Separate arbitrary common divisors on the actual quadrant circle.
The inner cardinality is the number of residue classes solving r²=-1. -/
theorem positive_card (m : ℕ) :
    (positive m).card ≤ rootSum m := by
  have into (p : ℕ × ℕ) (hp : p ∈ positive m) : p.1.gcd p.2 ∈ squareFactors m :=
    (reduce_spec hp).1
  have total := sum_le_sum (s := squareFactors m)
    (fun g _ => (gcd_fiber m g).trans (primitive_card (m/g^2)))
  rw [sum_card_fiberwise_eq_card_filter,filter_true_of_mem into] at total
  exact total

/-- Reducing a root modulo a positive divisor gives a root there. -/
theorem reduce_root {m q : ℕ} (hq : 0 < q) (factor : q ∣ m) {r : ℤ}
    (h : r ∈ roots m) : r%(q:ℤ) ∈ roots q := by
  have fp : (q:ℤ) ∣ m := by exact_mod_cast factor
  obtain ⟨v,hv⟩ := fp.trans (mem_filter.mp h).2
  have rem := Int.emod_add_mul_ediv r (q:ℤ)
  refine mem_filter.mpr ⟨mem_Ico.mpr ⟨Int.emod_nonneg _ (by omega),
    Int.emod_lt_of_pos _ (by omega)⟩,?_⟩
  refine ⟨v-(r/q)*(r%q+r),?_⟩
  nlinarith only [hv,congrArg (fun z : ℤ => z*(r%q+r)) rem]

private theorem difference_dvd {x y : ℤ} (m : ℕ) (eq : x%(m:ℤ)=y%m) :
    (m:ℤ) ∣ x-y := by
  exact ⟨x/m-y/m,by
    nlinarith only [Int.emod_add_mul_ediv x (m:ℤ),Int.emod_add_mul_ediv y (m:ℤ),eq]⟩

/-- The injective half of Chinese remaindering for sets of roots. -/
theorem roots_mul {a b : ℕ} (ha : 0 < a) (hb : 0 < b) (cop : a.Coprime b) :
    (roots (a*b)).card ≤ (roots a).card*(roots b).card := by
  rw [← card_product]
  apply card_le_card_of_injOn (fun r : ℤ => (r%(a:ℤ),r%(b:ℤ)))
  · intro r hr
    exact mem_product.mpr ⟨reduce_root ha (dvd_mul_right a b) hr,
      reduce_root hb (dvd_mul_left b a) hr⟩
  · intro x hx y hy eq
    obtain ⟨ea,eb⟩ := Prod.mk.inj eq
    obtain ⟨u,eu⟩ := difference_dvd a ea
    obtain ⟨v,ev⟩ := difference_dvd b eb
    have bez := Nat.gcd_eq_gcd_ab a b
    rw [cop.gcd_eq_one] at bez
    norm_cast at bez
    have div : (a:ℤ)*b ∣ x-y := by
      refine ⟨Nat.gcdA a b*v+Nat.gcdB a b*u,?_⟩
      nlinarith only [congrArg (fun z : ℤ => z*(x-y)) bez,
        congrArg (fun z : ℤ => z*((b:ℤ)*Nat.gcdB a b)) eu,
        congrArg (fun z : ℤ => z*((a:ℤ)*Nat.gcdA a b)) ev]
    have xx := mem_Ico.mp (mem_filter.mp hx).1
    have yy := mem_Ico.mp (mem_filter.mp hy).1
    push_cast at xx yy
    have zero := small_multiple_zero (mul_pos (show (0:ℤ)< a by omega) (show (0:ℤ)< b by omega))
      (show -((a:ℤ)*b)< x-y by omega) (show x-y<(a:ℤ)*b by omega) div
    omega

theorem roots_four_dvd {m : ℕ} (factor : 4 ∣ m) : roots m = ∅ := by
  have empty : roots 4 = ∅ := by decide
  apply eq_empty_iff_forall_notMem.mpr
  intro r hr
  have bad := reduce_root (by decide : 0 < 4) factor hr
  simp only [empty,notMem_empty] at bad

end H2PrimitiveRoots
end

noncomputable section
/-! Local bounds for the primitive-root count, including the ramified prime
2 and the obstruction at primes congruent to 3 modulo 4. -/
namespace H2RootPrimePowers
open H2PrimitiveRoots Finset

private theorem prime_dvd_power (p k : ℕ) : p ∣ p^(k+1) := ⟨p^k,by ring⟩

/-- Two roots modulo a positive odd prime power agree up to sign. -/
theorem same_or_opposite {p : ℕ} (hp : p.Prime) (odd : p ≠ 2) (k : ℕ)
    {x y : ℤ} (hx : x ∈ roots (p^(k+1))) (hy : y ∈ roots (p^(k+1))) :
    x=y ∨ x+y=(p:ℤ)^(k+1) := by
  let M := (p:ℤ)^(k+1)
  have prime : Prime (p:ℤ) := Nat.prime_iff_prime_int.mp hp
  have lo : (3:ℤ) ≤ p := by have := hp.two_le; omega
  have mpos : 0 < M := pow_pos (by omega : (0:ℤ)< p) _
  obtain ⟨xr,xd⟩ := mem_filter.mp hx
  obtain ⟨yr,yd⟩ := mem_filter.mp hy
  obtain ⟨xl,xu⟩ := mem_Ico.mp xr
  obtain ⟨yl,yu⟩ := mem_Ico.mp yr
  push_cast at xu yu xd yd
  change x < M at xu
  change y < M at yu
  change M ∣ x^2+1 at xd
  change M ∣ y^2+1 at yd
  have pm : (p:ℤ) ∣ M := ⟨(p:ℤ)^k,by dsimp [M]; ring⟩
  have nx : ¬(p:ℤ) ∣ x := by
    intro div
    have d₁ := pm.trans xd
    have d₂ : (p:ℤ) ∣ x^2 := by rw [pow_two]; exact dvd_mul_of_dvd_left div _
    have unit : (p:ℤ) ∣ 1 := by simpa using dvd_sub d₁ d₂
    have := Int.le_of_dvd (by decide : (0:ℤ)<1) unit
    omega
  have two : ¬(p:ℤ) ∣ 2 := fun d => by have := Int.le_of_dvd (by decide : (0:ℤ)<2) d; omega
  have prod : M ∣ (x-y)*(x+y) := by
    obtain ⟨a,ha⟩ := xd
    obtain ⟨b,hb⟩ := yd
    exact ⟨a-b,by nlinarith only [ha,hb]⟩
  by_cases ps : (p:ℤ) ∣ x-y
  · have noSum : ¬(p:ℤ) ∣ x+y := by
      intro sm
      have ds := dvd_add ps sm
      rw [show x-y+(x+y)=2*x by ring] at ds
      exact (prime.dvd_mul.mp ds).elim two nx
    have full : M ∣ x-y := prime.pow_dvd_of_dvd_mul_right (k+1) noSum prod
    left
    have zero := small_multiple_zero mpos (show -M< x-y by omega) (show x-y< M by omega) full
    omega
  · have full : M ∣ x+y := prime.pow_dvd_of_dvd_mul_left (k+1) ps prod
    obtain ⟨z,hz⟩ := full
    have low : 0 ≤ z := by
      by_contra! bad
      have t := mul_neg_of_pos_of_neg mpos bad
      omega
    have high : z ≤ 1 := by
      by_contra! bad
      have t := mul_le_mul_of_nonneg_left (show 2 ≤ z by omega) mpos.le
      nlinarith only [xu,yu,hz,t]
    rcases (show z=0 ∨ z=1 by omega) with h|h
    · rw [h,mul_zero] at hz
      left; omega
    · right; simpa [h] using hz

theorem odd_prime_power {p : ℕ} (hp : p.Prime) (odd : p≠2) (k : ℕ) :
    (roots (p^(k+1))).card ≤ 2 := by
  by_cases nonempty : (roots (p^(k+1))).Nonempty
  · obtain ⟨z,hz⟩ := nonempty
    have sub : roots (p^(k+1)) ⊆ {z,(p:ℤ)^(k+1)-z} := by
      intro x hx
      rcases same_or_opposite hp odd k hx hz with same|opposite
      · exact mem_insert.mpr (Or.inl same)
      · exact mem_insert.mpr (Or.inr (mem_singleton.mpr (by omega)))
    exact (card_le_card sub).trans ((card_insert_le _ _).trans (by simp))
  · simp [not_nonempty_iff_eq_empty.mp nonempty]

theorem three_mod_four {m p : ℕ} (hp : p.Prime) (odd : p%4=3) (factor : p ∣ m) :
    roots m = ∅ := by
  let _ : Fact p.Prime := ⟨hp⟩
  apply eq_empty_iff_forall_notMem.mpr
  intro r hr
  have div : (p:ℤ) ∣ r^2+1 := (show (p:ℤ) ∣ m by exact_mod_cast factor).trans
    (mem_filter.mp hr).2
  have zero := (ZMod.intCast_zmod_eq_zero_iff_dvd (r^2+1) p).mpr div
  push_cast at zero
  have minus : (r:ZMod p)^2 = -1 := eq_neg_of_add_eq_zero_left zero
  exact (ZMod.mod_four_ne_three_of_sq_eq_neg_one minus) odd

theorem roots_one : (roots 1).card=1 := by decide
theorem roots_two : (roots 2).card=1 := by decide

theorem two_power (k : ℕ) : roots (2^(k+2)) = ∅ := by
  apply roots_four_dvd
  refine ⟨2^k,?_⟩
  rw [pow_add]
  ring

private theorem shifted_power (p e : ℕ) : p^(e+2)=p^2*p^e := by rw [pow_add]; ring

private theorem squareFactors_step {p : ℕ} (hp : p.Prime) (e : ℕ) :
    squareFactors (p^(e+2)) =
      insert 1 ((squareFactors (p^e)).image (fun g => p*g)) := by
  ext g
  rw [mem_squareFactors (pow_pos hp.pos _),mem_insert]
  constructor
  · rintro ⟨gp,dvd⟩
    by_cases unit : g=1
    · exact Or.inl unit
    right
    have gpwr := (dvd_pow_self g (by decide : 2 ≠ 0)).trans dvd
    obtain ⟨k,_,eq⟩ := (Nat.dvd_prime_pow hp).mp gpwr
    cases k with
    | zero => simp [eq] at unit
    | succ k =>
      have eq' : g=p*p^k := by rw [eq,pow_succ,mul_comm]
      rw [eq',mul_pow,shifted_power p e] at dvd
      exact mem_image.mpr ⟨p^k,(mem_squareFactors (pow_pos hp.pos _)).mpr
        ⟨pow_pos hp.pos _,Nat.dvd_of_mul_dvd_mul_left (pow_pos hp.pos 2) dvd⟩,eq'.symm⟩
  · rintro (rfl|h)
    · simp
    · obtain ⟨a,ha,rfl⟩ := mem_image.mp h
      obtain ⟨ap,dvd⟩ := (mem_squareFactors (pow_pos hp.pos _)).mp ha
      refine ⟨Nat.mul_pos hp.pos ap,?_⟩
      rw [mul_pow,shifted_power p e]
      exact Nat.mul_dvd_mul_left _ dvd

theorem rootSum_step {p : ℕ} (hp : p.Prime) (e : ℕ) :
    rootSum (p^(e+2)) = (roots (p^(e+2))).card+rootSum (p^e) := by
  have notOne : 1 ∉ (squareFactors (p^e)).image (fun g => p*g) := by
    intro h
    obtain ⟨g,hg,eq⟩ := mem_image.mp h
    have gp := ((mem_squareFactors (pow_pos hp.pos _)).mp hg).1
    have t := Nat.mul_le_mul hp.two_le (show 1 ≤ g by omega)
    omega
  unfold rootSum
  rw [squareFactors_step hp e,sum_insert notOne,one_pow,Nat.div_one,sum_image
    (show Set.InjOn (fun g : ℕ => p*g) _ from fun _ _ _ _ eq => Nat.mul_left_cancel hp.pos eq)]
  apply congrArg (_ + ·)
  apply sum_congr rfl
  intro g _
  rw [shifted_power p e,mul_pow,Nat.mul_div_mul_left _ _ (pow_pos hp.pos 2)]

theorem rootSum_one : rootSum 1 = 1 := by decide

theorem rootSum_prime {p : ℕ} (hp : p.Prime) : rootSum p = (roots p).card := by
  have onlyOne : squareFactors p = {1} := by
    ext g
    rw [mem_squareFactors hp.pos,mem_singleton]
    constructor
    · rintro ⟨gp,factor⟩
      have d := (dvd_pow_self g (by decide : 2 ≠ 0)).trans factor
      rcases (Nat.dvd_prime hp).mp d with r|r
      · exact r
      · subst g
        have small := Nat.le_of_dvd hp.pos factor
        have large := Nat.mul_le_mul_left p hp.two_le
        nlinarith only [small,large,hp.two_le]
    · rintro rfl
      simp
  simp [rootSum,onlyOne]

/-- A split odd prime contributes at most its valuation plus one, counting
both primitive and imprimitive coordinate pairs at this prime. -/
theorem odd_rootSum {p : ℕ} (hp : p.Prime) (odd : p ≠ 2) (e : ℕ) :
    rootSum (p^e) ≤ e+1 := by
  induction e using Nat.twoStepInduction with
  | zero => simp [rootSum_one]
  | one => simpa [rootSum_prime hp] using odd_prime_power hp odd 0
  | more e first _ =>
    rw [rootSum_step hp]
    have localBound : (roots (p^(e+2))).card ≤ 2 := by
      simpa [Nat.add_assoc] using odd_prime_power hp odd (e+1)
    omega

/-- The ramified prime contributes at most one for every valuation. -/
theorem two_rootSum (e : ℕ) : rootSum (2^e) ≤ 1 := by
  induction e using Nat.twoStepInduction with
  | zero => simp [rootSum_one]
  | one => simp [rootSum_prime Nat.prime_two,roots_two]
  | more e first _ => simpa [rootSum_step Nat.prime_two e,two_power] using first

/-- An inert prime contributes at most one for every valuation. -/
theorem inert_rootSum {p : ℕ} (hp : p.Prime) (mod4 : p%4=3) (e : ℕ) :
    rootSum (p^e) ≤ 1 := by
  induction e using Nat.twoStepInduction with
  | zero => simp [rootSum_one]
  | one => simp [rootSum_prime hp,three_mod_four hp mod4 (dvd_refl p)]
  | more e first _ =>
    have empty := three_mod_four hp mod4 (prime_dvd_power p (e+1))
    simpa [rootSum_step hp e,empty] using first

end H2RootPrimePowers
end

noncomputable section
/-! Submultiplicativity of the positive-quadrant root bound at coprime
arguments. Each square divisor splits uniquely, and its two residual
moduli are coprime, so the previously proved root count applies. -/
namespace H2RootProduct
open H2PrimitiveRoots Finset

private def splitFactor (a b g : ℕ) : ℕ × ℕ := (g.gcd a,g.gcd b)

private theorem square_dvd_square {m n : ℕ} (dvd : m ∣ n) : m^2 ∣ n^2 := by
  obtain ⟨j,rfl⟩ := dvd
  exact ⟨j^2,by ring⟩

private theorem split_data {a b g : ℕ} (ha : 0< a) (hb : 0< b) (cop : a.Coprime b)
    (hg : g ∈ squareFactors (a*b)) :
    (splitFactor a b g).1*(splitFactor a b g).2=g ∧
    splitFactor a b g ∈ squareFactors a ×ˢ squareFactors b ∧
    (roots ((a*b)/g^2)).card ≤
      (roots (a/(splitFactor a b g).1^2)).card * (roots (b/(splitFactor a b g).2^2)).card := by
  let y := g.gcd a
  let z := g.gcd b
  obtain ⟨gp,gSquare⟩ := (mem_squareFactors (Nat.mul_pos ha hb)).mp hg
  have full : y*z=g := (Nat.gcd_mul_gcd_eq_iff_dvd_mul_of_coprime cop).mpr
    ((dvd_pow_self g (by decide : 2≠0)).trans gSquare)
  have aCross : y.Coprime b := Nat.Coprime.coprime_dvd_left (Nat.gcd_dvd_right g a) cop
  have bCross : z.Coprime a := Nat.Coprime.coprime_dvd_left (Nat.gcd_dvd_right g b) cop.symm
  have ySquare : y^2 ∣ a := (aCross.pow_left 2).dvd_of_dvd_mul_right
    ((square_dvd_square (Nat.gcd_dvd_left g a)).trans gSquare)
  have zSquare : z^2 ∣ b := (bCross.pow_left 2).dvd_of_dvd_mul_left
    ((square_dvd_square (Nat.gcd_dvd_left g b)).trans gSquare)
  have yp : 0< y := Nat.gcd_pos_of_pos_left a gp
  have zp : 0< z := Nat.gcd_pos_of_pos_left b gp
  have index : (y,z) ∈ squareFactors a ×ˢ squareFactors b :=
    mem_product.mpr ⟨(mem_squareFactors ha).mpr ⟨yp,ySquare⟩,
      (mem_squareFactors hb).mpr ⟨zp,zSquare⟩⟩
  have residual : (a/y^2)*(b/z^2)=(a*b)/g^2 := by
    apply Nat.eq_div_of_mul_eq_left (pow_ne_zero 2 gp.ne')
    calc
      _ = (a/y^2*y^2)*(b/z^2*z^2) := by rw [← full]; ring
      _ = _ := by rw [Nat.div_mul_cancel ySquare,Nat.div_mul_cancel zSquare]
  have cop' : (a/y^2).Coprime (b/z^2) := Nat.Coprime.coprime_dvd_right
    (Nat.div_dvd_of_dvd zSquare) (Nat.Coprime.coprime_dvd_left (Nat.div_dvd_of_dvd ySquare) cop)
  have pA := Nat.div_pos (Nat.le_of_dvd ha ySquare) (pow_pos yp 2)
  have pB := Nat.div_pos (Nat.le_of_dvd hb zSquare) (pow_pos zp 2)
  refine ⟨full,index,?_⟩
  change (roots ((a*b)/g^2)).card ≤ (roots (a/y^2)).card*(roots (b/z^2)).card
  rw [← residual]
  exact roots_mul pA pB cop'

theorem submultiplicative {a b : ℕ} (ha : 0< a) (hb : 0< b) (cop : a.Coprime b) :
    rootSum (a*b) ≤ rootSum a * rootSum b := by
  let D := squareFactors (a*b)
  let W := squareFactors a ×ˢ squareFactors b
  let weight := fun yz : ℕ × ℕ => (roots (a/yz.1^2)).card*(roots (b/yz.2^2)).card
  have inj : Set.InjOn (splitFactor a b) ↑D := by
    intro g hg j hj eq
    have first := (split_data ha hb cop hg).1
    have second := (split_data ha hb cop hj).1
    exact first.symm.trans ((congrArg (fun yz : ℕ × ℕ => yz.1*yz.2) eq).trans second)
  have subset : D.image (splitFactor a b) ⊆ W := by
    intro yz h
    obtain ⟨g,hg,rfl⟩ := mem_image.mp h
    exact (split_data ha hb cop hg).2.1
  calc
    rootSum (a*b) ≤ ∑ g ∈ D, weight (splitFactor a b g) :=
      sum_le_sum (fun g hg => (split_data ha hb cop hg).2.2)
    _ = ∑ yz ∈ D.image (splitFactor a b), weight yz := (sum_image inj).symm
    _ ≤ ∑ yz ∈ W, weight yz := sum_le_sum_of_subset subset
    _ = rootSum a * rootSum b := by
      rw [show W = squareFactors a ×ˢ squareFactors b from rfl,sum_product]
      exact (sum_mul_sum (squareFactors a) (squareFactors b)
        (fun y => (roots (a/y^2)).card) (fun z => (roots (b/z^2)).card)).symm

end H2RootProduct
end

noncomputable section
namespace H2CircleBound
open Finset H2PrimitiveRoots H2RootPrimePowers

private def Bound (m : ℕ) : Prop := ∃ (S : Finset ℕ) (e : ℕ → ℕ),
  (∀ p ∈ S, Nat.Prime p ∧ p%4=1 ∧ p ∣ m) ∧
  (∏ p ∈ S, p^(e p)) ≤ m ∧ rootSum m ≤ ∏ p ∈ S, (e p+1)

private theorem trivial_bound {m : ℕ} (hm : 0< m) (h : rootSum m ≤ 1) : Bound m :=
  ⟨∅,fun _ => 0,by simp,by simpa using (show 1 ≤ m by omega),h.trans (by simp)⟩

private theorem prime_bound (p e : ℕ) (hp : p.Prime) : Bound (p^e) := by
  by_cases zero : e=0
  · subst e; simp only [pow_zero]; exact trivial_bound (by decide) rootSum_one.le
  by_cases two : p=2
  · subst p; exact trivial_bound (by positivity) (two_rootSum e)
  by_cases split : p%4=1
  · refine ⟨{p},fun _ => e,?_,by simp,?_⟩
    · intro q hq
      have eq : q=p := mem_singleton.mp hq
      subst q
      exact ⟨hp,split,dvd_pow_self p zero⟩
    · simpa using odd_rootSum hp two e
  · have odd := hp.odd_of_ne_two two
    have inert : p%4=3 := by obtain ⟨k,hk⟩ := odd; omega
    exact trivial_bound (pow_pos hp.pos e) (inert_rootSum hp inert e)

private theorem combine {a b : ℕ} (cop : a.Coprime b)
    (h : rootSum (a*b) ≤ rootSum a * rootSum b) (ha : Bound a) (hb : Bound b) : Bound (a*b) := by
  classical
  obtain ⟨S,f,ps,pa,ra⟩ := ha
  obtain ⟨T,g,pt,pb,rb⟩ := hb
  have dis : Disjoint S T := disjoint_left.mpr (by
    intro p hp hq
    have one := Nat.dvd_gcd (ps p hp).2.2 (pt p hq).2.2
    rw [cop.gcd_eq_one] at one
    exact (ps p hp).1.not_dvd_one one)
  let e (p : ℕ) := if p∈S then f p else g p
  have left (p) (hp : p∈S) : e p=f p := if_pos hp
  have right (p) (hp : p∈T) : e p=g p :=
    if_neg (fun hs => disjoint_left.mp dis hs hp)
  refine ⟨S ∪ T,e,?_,?_,?_⟩
  · intro p hp
    rcases mem_union.mp hp with hs | ht
    · exact ⟨(ps p hs).1,(ps p hs).2.1,dvd_mul_of_dvd_left (ps p hs).2.2 b⟩
    · exact ⟨(pt p ht).1,(pt p ht).2.1,dvd_mul_of_dvd_right (pt p ht).2.2 a⟩
  · rw [prod_union dis]
    have l : (∏ p ∈ S, p^(e p)) = ∏ p ∈ S, p^(f p) := prod_congr rfl (fun p hp => by rw [left p hp])
    have r : (∏ p ∈ T, p^(e p)) = ∏ p ∈ T, p^(g p) := prod_congr rfl (fun p hp => by rw [right p hp])
    rw [l,r]
    exact Nat.mul_le_mul pa pb
  · rw [prod_union dis]
    have l : (∏ p ∈ S, (e p+1)) = ∏ p ∈ S, (f p+1) := prod_congr rfl (fun p hp => by rw [left p hp])
    have r : (∏ p ∈ T, (e p+1)) = ∏ p ∈ T, (g p+1) := prod_congr rfl (fun p hp => by rw [right p hp])
    rw [l,r]
    exact h.trans (Nat.mul_le_mul ra rb)

theorem radius_factors (m : ℕ) (hm : 0< m) :
    ∃ (S : Finset ℕ) (e : ℕ → ℕ), (∀ p∈S, Nat.Prime p ∧ p%4=1) ∧
      (∏ p∈S, p^(e p)) ≤ m ∧ (positive m).card ≤ ∏ p∈S, (e p+1) := by
  have all : ∀ k : ℕ, 0< k → Bound k := Nat.recOnPrimeCoprime (fun h => by omega)
    (fun p e hp _ => prime_bound p e hp)
    (fun a b ha hb cop A B _ => combine cop (H2RootProduct.submultiplicative (by omega) (by omega) cop)
      (A (by omega)) (B (by omega)))
  obtain ⟨S,e,pr,pow,rs⟩ := all m hm
  exact ⟨S,e,fun p hp => ⟨(pr p hp).1,(pr p hp).2.1⟩,pow,(positive_card m).trans rs⟩

theorem radius_bound (m : ℕ) (hm : 0< m) : ((positive m).card:ℝ)^6 ≤ 4585*(m:ℝ) := by
  obtain ⟨S,e,pr,pow,c⟩ := radius_factors m hm
  have cr : ((positive m).card:ℝ) ≤ ∏ p ∈ S, ((e p:ℝ)+1) := by exact_mod_cast c
  exact (pow_le_pow_left₀ (by positivity) cr 6).trans
    (H2DivisorProduct.product S e m pr pow)

end H2CircleBound
end

noncomputable section
namespace H2DivisorEnvelope

/-- Enumerate affordable exponents in increasing order, dividing the
integer cost bound at each step. A zero budget ends the search. -/
def search (p : Nat) (weight next : Nat → Nat) : Nat → Nat → Nat → Nat
  | 0, _, _ => 0
  | fuel+1, e, L =>
    if L=0 then 0 else
    max (weight e * next L) (search p weight next fuel (e+1) (L/p))

def tail (L : Nat) := search 53 (fun e => 2^e) (fun _ => 1) 8 0 L

def cap : List Nat → Nat → Nat
  | [], L => tail L
  | p::ps, L => search p (fun e => e+1) (cap ps) 18 0 L

theorem numerical : cap [5,13,17,29,37,41] 2000000000000 ≤ 384 := by decide +kernel

end H2DivisorEnvelope
end

noncomputable section
namespace H2DivisorEnvelope
open Finset

private theorem entry (p : ℕ) (wp : 0< p) (w f : ℕ → ℕ) (fuel e d L : ℕ)
    (ht : d< fuel) (fit : p^d≤ L) :
    w (e+d)*f (L/p^d) ≤ search p w f fuel e L := by
  induction fuel generalizing e d L with
  | zero => omega
  | succ fuel ih =>
    have ln : L≠0 := by have := pow_pos wp d; omega
    rw [search,if_neg ln]
    cases d with
    | zero => simpa using le_max_left (w e*f L) _
    | succ d =>
      have good : p^d≤ L/p := (Nat.le_div_iff_mul_le wp).mpr (by simpa only [pow_succ] using fit)
      have h := ih (e+1) d (L/p) (by omega) good
      apply le_trans _ (le_max_right _ _)
      simpa only [Nat.div_div_eq_div_mul,pow_succ,Nat.mul_comm p (p^d),
        show e+1+d=e+(d+1) by omega] using h

private theorem linear (e : ℕ) : e+1≤2^e := by
  induction e with
  | zero => decide
  | succ k ih => rw [pow_succ]; omega

private theorem exponent_sum (S : Finset ℕ) (e : ℕ → ℕ) (a : ℕ) :
    a^(∑ p∈S, e p)=∏ p∈S, a^(e p) := by
  induction S using Finset.induction_on with
  | empty => simp
  | @insert x T hx ih => simp [hx,pow_add,ih]

private theorem at_tail (S : Finset ℕ) (e : ℕ → ℕ) (L : ℕ) (limit : L≤2000000000000)
    (large : ∀ p∈S, 53≤ p) (cost : ∏ p∈S, p^(e p) ≤ L) :
    ∏ p∈S, (e p+1) ≤ tail L := by
  let k := ∑ p∈S, e p
  have powers (a : ℕ) : a^k=∏ p∈S, a^(e p) := exponent_sum S e a
  have low : 53^k≤ L := by
    rw [powers]
    exact (prod_le_prod' (fun p hp => Nat.pow_le_pow_left (large p hp) _)).trans cost
  have rangeK : k<8 := by
    by_contra! bad
    have h := Nat.pow_le_pow_right (by decide : 0<53) bad
    have constant : 2000000000000 < 53^8 := by decide
    omega
  have product : ∏ p∈S, (e p+1) ≤ 2^k := by
    rw [powers]
    exact prod_le_prod' (fun p _ => linear (e p))
  have found := entry 53 (by decide) (fun t => 2^t) (fun _ => 1) 8 0 k L rangeK low
  exact product.trans (by simpa [tail] using found)

theorem bound (ps : List ℕ) (S : Finset ℕ) (e : ℕ → ℕ) (L : ℕ)
    (smalls : ∀ p∈ps, 5≤ p) (limit : L≤2000000000000)
    (cover : ∀ p∈S, p∈ps ∨ 53≤ p) (cost : ∏ p∈S, p^(e p) ≤ L) :
    ∏ p∈S, (e p+1) ≤ cap ps L := by
  induction ps generalizing S L with
  | nil =>
    exact at_tail S e L limit (fun p hp => (cover p hp).resolve_left (by simp)) cost
  | cons p ps ih =>
    have p5 := smalls p (by simp)
    have tail5 : ∀ a∈ps, 5≤ a := fun a ha => smalls a (List.mem_cons_of_mem _ ha)
    let t := if p∈S then e p else 0
    have cut (f : ℕ → ℕ) (v : ℕ) (absent : p∉S → v=1) (present : p∈S → v=f p) :
        (∏ q∈S, f q) = v * ∏ q∈S.erase p, f q := by
      by_cases member : p∈S
      · rw [present member,Finset.mul_prod_erase _ _ member]
      · rw [absent member,erase_eq_of_notMem member,one_mul]
    have ce := cut (fun a => a^(e a)) (p^t) (by intro h; simp [t,h]) (by intro h; simp [t,h])
    have ve := cut (fun a => e a+1) (t+1) (by intro h; simp [t,h]) (by intro h; simp [t,h])
    have pos : 0<∏ q∈S.erase p, q^(e q) := by
      apply prod_pos
      intro q hq
      rcases cover q (mem_erase.mp hq).2 with h|h
      · have := smalls q h
        exact pow_pos (by omega) _
      · exact pow_pos (by omega) _
    rw [ce] at cost
    have weight : p^t≤ L := (Nat.le_mul_of_pos_right _ pos).trans cost
    have ht : t<18 := by
      by_contra! bad
      have h := (Nat.pow_le_pow_right (by decide : 0<5) bad).trans (Nat.pow_le_pow_left p5 t)
      have c : 2000000000000<5^18 := by decide
      omega
    have tailCost : ∏ q∈S.erase p, q^(e q) ≤ L/p^t :=
      (Nat.le_div_iff_mul_le (by positivity)).mpr (by simpa only [Nat.mul_comm (p^t)] using cost)
    have rest := ih (S.erase p) (L/p^t) tail5 ((Nat.div_le_self ..).trans limit) (by
      intro q member
      obtain ⟨ne,old⟩ := mem_erase.mp member
      rcases cover q old with h|h
      · exact Or.inl ((List.mem_cons.mp h).resolve_left ne)
      · exact Or.inr h) tailCost
    rw [ve]
    have found := entry p (by omega) (fun z=> z+1) (cap ps) 18 0 t L ht weight
    exact (Nat.mul_le_mul_left _ rest).trans (by simpa [cap] using found)

theorem finite_radius (S : Finset ℕ) (e : ℕ → ℕ)
    (primes : ∀ p∈S, Nat.Prime p ∧ p%4=1)
    (cost : ∏ p∈S, p^(e p) ≤ 2000000000000) : ∏ p∈S, (e p+1) ≤ 384 := by
  let ps : List ℕ := [5,13,17,29,37,41]
  have cover (p : ℕ) (hp : p∈S) : p∈ps ∨ 53≤ p := by
    by_cases h : 53≤ p
    · exact Or.inr h
    · left
      obtain ⟨prime,mod4⟩ := primes p hp
      have lt : p<53 := by omega
      have table : ∀ i : Fin 53, i.val.Prime → i.val%4=1 → i.val∈ps := by decide +kernel
      exact table ⟨p,lt⟩ prime mod4
  have h := bound ps S e 2000000000000 (by decide) le_rfl cover cost
  exact h.trans numerical

end H2DivisorEnvelope
end

noncomputable section
namespace H2FiniteCircle

theorem representations {m : ℕ} (positive : 0< m) (upper : m≤2000000000000) :
    (H2PrimitiveRoots.positive m).card ≤ 384 := by
  obtain ⟨S,e,pr,cost,reps⟩ := H2CircleBound.radius_factors m positive
  exact reps.trans (H2DivisorEnvelope.finite_radius S e pr (cost.trans upper))

end H2FiniteCircle
end

noncomputable section
/- Finite incidence argument for the half-turn problem.
   Geometry is an explicit input: this file does not assert the four-gain conjecture. -/
namespace H2Counting

open Finset

variable {X A C : Type*} [LinearOrder A] [DecidableEq C]

def pairs (a : Finset A) := (a ×ˢ a).filter (fun p => p.1 < p.2)

def ties (a : Finset A) (f : A → C) :=
  (pairs a).filter (fun p => f p.1 = f p.2)

theorem distinct_plus_ties (a : Finset A) (f : A → C) :
    a.card ≤ (a.image f).card + (ties a f).card := by
  induction a using Finset.induction_on with
  | empty => simp
  | @insert x a hx ih =>
    have mono : ties a f ⊆ ties (insert x a) f := by
      intro p h
      simp only [ties, pairs, mem_filter, mem_product, mem_insert] at *
      exact ⟨⟨⟨Or.inr h.1.1.1, Or.inr h.1.1.2⟩, h.1.2⟩, h.2⟩
    rw [card_insert_of_notMem hx, image_insert]
    by_cases ex : f x ∈ a.image f
    · rw [insert_eq_of_mem ex]
      obtain ⟨y, hy, eq⟩ := mem_image.mp ex
      have hxy : x ≠ y := fun e => hx (e.symm ▸ hy)
      have strict : ties a f ⊂ ties (insert x a) f := by
        refine ⟨mono, ?_⟩
        intro sub
        rcases lt_or_gt_of_ne hxy with lt | gt
        · have h := sub (show (x,y) ∈ ties (insert x a) f by simp [ties, pairs, lt, hy, eq])
          exact hx (mem_product.mp (mem_filter.mp (mem_filter.mp h).1).1).1
        · have h := sub (show (y,x) ∈ ties (insert x a) f by simp [ties, pairs, gt, hy, eq])
          exact hx (mem_product.mp (mem_filter.mp (mem_filter.mp h).1).1).2
      have := card_lt_card strict
      omega
    · rw [card_insert_of_notMem ex]
      have := card_le_card mono
      omega

private theorem count_by_columns {Y : Type*} (s : Finset X) (t : Finset Y)
    (p : X → Y → Prop) [DecidableRel' : ∀ x y, Decidable (p x y)]
    (b : ℕ) (cap : ∀ y ∈ t, (s.filter (fun x => p x y)).card ≤ b) :
    ∑ x ∈ s, (t.filter (p x)).card ≤ t.card * b := by
  calc
    _ = ∑ x ∈ s, ∑ y ∈ t, if p x y then 1 else 0 := by simp
    _ = ∑ y ∈ t, (s.filter (fun x => p x y)).card := by rw [sum_comm]; simp
    _ ≤ ∑ _y ∈ t, b := sum_le_sum cap
    _ = _ := by simp

/-- At a candidate cell x, f x gives the color of each anchor.
    A fixed anchor sees any one old color at most B times. A fixed pair
    of anchors ties at most L times. The budget forces four fresh colors. -/
theorem exists_four (s : Finset X) (a : Finset A) (old : Finset C)
    (f : X → A → C) (B L : ℕ)
    (circle : ∀ i ∈ a, ∀ c ∈ old, (s.filter (fun x => f x i = c)).card ≤ B)
    (line : ∀ p ∈ pairs a, (s.filter (fun x => f x p.1 = f x p.2)).card ≤ L)
    (budget : 3 * s.card + a.card * (old.card * B) + a.card.choose 2 * L < a.card * s.card) :
    ∃ x ∈ s, 4 ≤ (a.image (f x) \ old).card := by
  have oldCap (i : A) (hi : i ∈ a) :
      (s.filter (fun x => f x i ∈ old)).card ≤ old.card * B := by
    rw [← sum_card_fiberwise_eq_card_filter s old (fun x => f x i)]
    exact (sum_le_sum (circle i hi)).trans (by simp)
  have totalOld := count_by_columns s a (fun x i => f x i ∈ old) (old.card * B) oldCap
  have totalTies : ∑ x ∈ s, (ties a (f x)).card ≤ a.card.choose 2 * L := by
    have h := count_by_columns s (pairs a) (fun x p => f x p.1 = f x p.2) L line
    rw [show (pairs a).card = a.card.choose 2 from card_product_filter_lt] at h
    exact h
  by_contra! bad
  have one (x : X) (hx : x ∈ s) :
      a.card ≤ 3 + (a.filter (fun i => f x i ∈ old)).card + (ties a (f x)).card := by
    have hsub : a.image (f x) ∩ old ⊆ (a.filter (fun i => f x i ∈ old)).image (f x) := by
      intro c hc
      obtain ⟨hmem, hold⟩ := mem_inter.mp hc
      obtain ⟨i, hi, eq⟩ := mem_image.mp hmem
      exact mem_image.mpr ⟨i, mem_filter.mpr ⟨hi, eq.symm ▸ hold⟩, eq⟩
    have hm := (card_le_card hsub).trans card_image_le
    have he := card_sdiff_add_card_inter (a.image (f x)) old
    have hd := distinct_plus_ties a (f x)
    have hb := bad x hx
    omega
  have tot := sum_le_sum one
  rw [sum_const, smul_eq_mul, sum_add_distrib, sum_add_distrib, sum_const, smul_eq_mul,
    Nat.mul_comm s.card a.card, Nat.mul_comm s.card 3] at tot
  omega

end H2Counting
end

noncomputable section
namespace H2Bridge

open Finset H2Counting

def colors {n : ℕ} (σ : Equiv.Perm (Fin n)) : Finset ℤ :=
  (univ.filter (fun p : Fin n × Fin n => p.1 < p.2)).image
    (fun p => ((p.1 : ℤ) - p.2)^2 + ((σ p.1 : ℤ) - σ p.2)^2)

def view {n : ℕ} (σ : Equiv.Perm (Fin n)) (p : Fin n × Fin n) (i : Fin n) : ℤ :=
  ((p.1 : ℤ) - i)^2 + ((σ p.2 : ℤ) - σ i)^2

/-- Two different anchors can tie at most once in each candidate row. -/
theorem bisector_unique {n : ℕ} (σ : Equiv.Perm (Fin n)) {x y z i j : Fin n}
    (hne : i ≠ j) (h : view σ (x,y) i = view σ (x,y) j)
    (h' : view σ (x,z) i = view σ (x,z) j) : y = z := by
  dsimp only [view] at h h'
  have eq : ((σ y : ℤ) - σ z) * ((σ i : ℤ) - σ j) = 0 := by
    nlinarith only [h, h']
  rcases mul_eq_zero.mp eq with e | e
  · apply σ.injective
    apply Fin.ext
    exact_mod_cast (sub_eq_zero.mp e)
  · apply False.elim
    apply hne
    apply σ.injective
    apply Fin.ext
    exact_mod_cast (sub_eq_zero.mp e)

theorem bisector_bound {n : ℕ} (σ : Equiv.Perm (Fin n))
    (s : Finset (Fin n × Fin n)) {i j : Fin n} (hne : i ≠ j) :
    (s.filter (fun p => view σ p i = view σ p j)).card ≤ (s.image Prod.fst).card := by
  apply card_le_card_of_injOn Prod.fst
  · intro p hp
    exact mem_image_of_mem _ (mem_filter.mp hp).1
  · rintro ⟨x,y⟩ hp ⟨x',z⟩ hq he
    change x = x' at he
    subst x'
    exact Prod.ext rfl (bisector_unique σ hne (mem_filter.mp hp).2 (mem_filter.mp hq).2)

/-- The hypotheses still to be instantiated by the geometry. A cell (x,σ y)
    is encoded by (x,y). Only old colors seen from the candidate cells matter. -/
def certificate {n : ℕ} (σ : Equiv.Perm (Fin n)) : Prop :=
  ∃ (s : Finset (Fin n × Fin n)) (a : Finset (Fin n)) (old : Finset ℤ) (B L : ℕ),
    (∀ p ∈ s, p.1 ≠ p.2 ∧
      (∀ i : Fin n, (i = p.1 ∨ i = p.2) → ¬ (i.rev = p.1 ∨ i.rev = p.2))) ∧
    (∀ p ∈ s, ∀ i ∈ a, i ≠ p.1 ∧ i ≠ p.2) ∧
    (∀ p ∈ s, ∀ i ∈ a, view σ p i ∈ colors σ → view σ p i ∈ old) ∧
    (∀ i ∈ a, ∀ c ∈ old, (s.filter (fun p => view σ p i = c)).card ≤ B) ∧
    (s.image Prod.fst).card ≤ L ∧
    3 * s.card + a.card * (old.card * B) + a.card.choose 2 * L < a.card * s.card

theorem visible {n : ℕ} (σ : Equiv.Perm (Fin n)) (x y i : Fin n)
    (hx : i ≠ x) (hy : i ≠ y) :
    view σ (x,y) i ∈ colors (σ * Equiv.swap x y) := by
  have e : (σ * Equiv.swap x y) i = σ i := by
    rw [Equiv.Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne hx hy]
  have ex : (σ * Equiv.swap x y) x = σ y := by
    rw [Equiv.Perm.mul_apply, Equiv.swap_apply_left]
  apply mem_image.mpr
  rcases lt_or_gt_of_ne hx with h | h
  · refine ⟨(i,x), by simp [h], ?_⟩
    dsimp only [view]
    rw [e, ex]
    ring
  · refine ⟨(x,i), by simp [h], ?_⟩
    dsimp only [view]
    rw [ex, e]

theorem certified_swap {n : ℕ} (σ : Equiv.Perm (Fin n)) (h : certificate σ) :
    ∃ x y : Fin n, x ≠ y ∧
      (∀ i : Fin n, (i = x ∨ i = y) → ¬ (i.rev = x ∨ i.rev = y)) ∧
      4 ≤ (colors (σ * Equiv.swap x y) \ colors σ).card := by
  obtain ⟨s, a, old, B, L, good, fixed, cover, circle, line, budget⟩ := h
  have tiesCap (ij : Fin n × Fin n) (hij : ij ∈ pairs a) :
      (s.filter (fun p => view σ p ij.1 = view σ p ij.2)).card ≤ L :=
    (bisector_bound σ s (mem_filter.mp hij).2.ne).trans line
  obtain ⟨⟨x,y⟩, hv, gain⟩ := exists_four s a old (view σ) B L circle tiesCap budget
  refine ⟨x, y, (good _ hv).1, (good _ hv).2, gain.trans (card_le_card ?_)⟩
  intro c hc
  obtain ⟨hm, hn⟩ := mem_sdiff.mp hc
  obtain ⟨i, hi, rfl⟩ := mem_image.mp hm
  obtain ⟨hx, hy⟩ := fixed _ hv i hi
  exact mem_sdiff.mpr ⟨visible σ x y i hx hy, fun hold => hn (cover _ hv i hi hold)⟩

/-- This is an implication, not an unconditional proof of the target. -/
theorem to_submitted_step
    (geometry : ∀ n : ℕ, 6 ≤ n → ∀ σ : Equiv.Perm (Fin n),
      Fin.revPerm * σ * Fin.revPerm = σ → certificate σ) :
    OMA.R_oeis_a320574_R1_H2_R1.H2 := by
  intro n hn σ hσ
  exact certified_swap σ (geometry n hn σ hσ)

end H2Bridge
end

noncomputable section
/-! Selecting upper-half representatives and corner anchors on a half-turn
invariant rook board. The integer weight below equals N times the normalized
weight P in the corner proof. The parameter k gives rank 2k+1. -/

namespace H2CornerAnchors
open Finset

variable {N : ℕ}

def weight (σ : Equiv.Perm (Fin (N+1))) (i : Fin (N+1)) : ℤ :=
  (i:ℤ)*(N-i)+(σ i:ℤ)*(N-σ i)

def upper (N : ℕ) : Finset (Fin (N+1)) :=
  univ.filter (fun i => i < i.rev)

def below (σ : Equiv.Perm (Fin (N+1))) (t : ℤ) : Finset (Fin (N+1)) :=
  (upper N).filter (fun i => weight σ i < t)

def edge (σ : Equiv.Perm (Fin (N+1))) (i j : Fin (N+1)) : ℤ :=
  ((i:ℤ)-j)^2+((σ i:ℤ)-σ j)^2

theorem reverse_column (σ : Equiv.Perm (Fin (N+1)))
    (hs : Fin.revPerm * σ * Fin.revPerm = σ) (i : Fin (N+1)) :
    σ i.rev = (σ i).rev := by
  have h := DFunLike.congr_fun hs i.rev
  change (σ i.rev.rev).rev = σ i.rev at h
  simpa only [Fin.rev_rev] using h.symm

private theorem revval (i : Fin (N+1)) : (i.rev:ℤ) = N-i := by
  have h : i.rev.val+i.val=N := by rw [Fin.val_rev]; have := i.isLt; omega
  omega

theorem weight_rev (σ : Equiv.Perm (Fin (N+1)))
    (hs : Fin.revPerm * σ * Fin.revPerm = σ) (i : Fin (N+1)) :
    weight σ i.rev = weight σ i := by
  unfold weight
  rw [reverse_column σ hs, revval, revval]
  ring

theorem edge_rev (σ : Equiv.Perm (Fin (N+1)))
    (hs : Fin.revPerm * σ * Fin.revPerm = σ) (i j : Fin (N+1)) :
    edge σ i.rev j.rev = edge σ i j := by
  unfold edge
  simp only [reverse_column σ hs, revval]
  ring

private theorem first_rows_cap (σ : Equiv.Perm (Fin (N+1))) (k : ℕ)
    (i : Fin (N+1)) (hi : i.val ≤ 2*k) :
    4*weight σ i ≤ (N:ℤ)^2+8*k*N := by
  have le : (i:ℤ) ≤ 2*(k:ℤ) := by exact_mod_cast hi
  have h := mul_nonneg (Int.natCast_nonneg N) (sub_nonneg.mpr le)
  unfold weight
  nlinarith only [h, sq_nonneg (i:ℤ), sq_nonneg ((N:ℤ)-2*σ i)]

/-- Among upper rows the (2k+1)st weight admits k+1 upper anchors in a
single strict quadrant. The estimate on the strict lower set allows ties.
The first 2k+1 rows give an explicit cap on the weight. -/
theorem rank (σ : Equiv.Perm (Fin (N+1)))
    (hs : Fin.revPerm * σ * Fin.revPerm = σ) (k : ℕ) (hn : 4*k < N) :
    ∃ (t : ℤ) (R A : Finset (Fin (N+1))),
      R.card = 2*k+1 ∧ below σ t ⊆ R ∧
      R ⊆ (upper N).filter (fun i => weight σ i ≤ t) ∧
      A ⊆ R ∧ A.card = k+1 ∧ (below σ t).card ≤ 2*k ∧
      4*t ≤ (N:ℤ)^2+8*k*N ∧
      (∀ i ∈ A, i < i.rev ∧ weight σ i ≤ t) ∧
      ((∀ i ∈ A, σ i < (σ i).rev) ∨ (∀ i ∈ A, (σ i).rev < σ i)) := by
  let emb (r : Fin (2*k+1)) : Fin (N+1) := ⟨r.val, by have := r.isLt; omega⟩
  let U := (univ : Finset (Fin (2*k+1))).image emb
  have cardU : U.card = 2*k+1 := by
    have inj : Function.Injective emb := by
      intro i j h
      exact Fin.ext (congrArg (fun z : Fin (N+1) => z.val) h)
    rw [show U = univ.image emb from rfl, card_image_of_injective _ inj, card_univ,
      Fintype.card_fin]
  have upperU (i : Fin (N+1)) (hi : i ∈ U) : i ∈ upper N ∧ i.val ≤ 2*k := by
    obtain ⟨r, _, rfl⟩ := mem_image.mp hi
    have rlt := r.isLt
    constructor
    · apply mem_filter.mpr
      refine ⟨mem_univ _, ?_⟩
      change r.val < (emb r).rev.val
      rw [Fin.val_rev]
      change r.val < N+1-(r.val+1)
      omega
    · change r.val ≤ 2*k
      omega
  let B := fun t : ℤ => (upper N).filter (fun i => weight σ i ≤ t)
  let T := (upper N).filter (fun i => 2*k+1 ≤ (B (weight σ i)).card)
  obtain ⟨j, jU, largest⟩ := U.exists_max_image (weight σ) (card_pos.mp (by omega))
  have jT : j ∈ T := by
    apply mem_filter.mpr
    refine ⟨(upperU j jU).1, ?_⟩
    rw [← cardU]
    exact card_le_card (fun i hi => mem_filter.mpr ⟨(upperU i hi).1, largest i hi⟩)
  obtain ⟨r, rT, least⟩ := T.exists_min_image (weight σ) ⟨j,jT⟩
  let t := weight σ r
  have many : 2*k+1 ≤ (B t).card := (mem_filter.mp rT).2
  have few : (below σ t).card ≤ 2*k := by
    by_contra! bad
    obtain ⟨v, hv, largestV⟩ :=
      (below σ t).exists_max_image (weight σ) (card_pos.mp (by omega))
    have sub : below σ t ⊆ B (weight σ v) :=
      fun i hi => mem_filter.mpr ⟨(mem_filter.mp hi).1, largestV i hi⟩
    have vT : v ∈ T :=
      mem_filter.mpr ⟨(mem_filter.mp hv).1, le_trans (by omega) (card_le_card sub)⟩
    exact ((mem_filter.mp hv).2).not_ge (least v vT)
  have cap : 4*t ≤ (N:ℤ)^2+8*k*N := by
    have low := least j jT
    have high := first_rows_cap σ k j (upperU _ jU).2
    change 4*weight σ r ≤ _
    linarith
  have lowSet : below σ t ⊆ B t := by
    intro i hi
    exact mem_filter.mpr ⟨(mem_filter.mp hi).1,(mem_filter.mp hi).2.le⟩
  have tieSize := card_sdiff_add_card_eq_card lowSet
  have room : 2*k+1-(below σ t).card ≤ (B t \ below σ t).card := by omega
  obtain ⟨E, subE, sizeE⟩ := exists_subset_card_eq room
  let R := below σ t ∪ E
  have dis : Disjoint (below σ t) E :=
    disjoint_left.mpr (fun _ hi he => (mem_sdiff.mp (subE he)).2 hi)
  have sizeR : R.card = 2*k+1 := by
    change (below σ t ∪ E).card = _
    rw [card_union_of_disjoint dis]
    omega
  have lowR : below σ t ⊆ R := subset_union_left
  have subR : R ⊆ B t :=
    union_subset lowSet (fun _ hi => (mem_sdiff.mp (subE hi)).1)
  let L := R.filter (fun i => σ i < (σ i).rev)
  have splitCard := card_sdiff_add_card_eq_card (show L ⊆ R from filter_subset _ _)
  have members (A : Finset (Fin (N+1))) (sub : A ⊆ B t) (i : Fin (N+1)) (hi : i ∈ A) :
      i < i.rev ∧ weight σ i ≤ t := by
    obtain ⟨hup, hle⟩ := mem_filter.mp (sub hi)
    exact ⟨(mem_filter.mp hup).2, hle⟩
  by_cases left : k+1 ≤ L.card
  · obtain ⟨A, sub, size⟩ := exists_subset_card_eq left
    have aR : A ⊆ R := sub.trans (filter_subset _ _)
    exact ⟨t, R, A, sizeR, lowR, subR, aR, size, few, cap, members A (aR.trans subR),
      Or.inl (fun i hi => (mem_filter.mp (sub hi)).2)⟩
  · have right : k+1 ≤ (R \ L).card := by omega
    obtain ⟨A, sub, size⟩ := exists_subset_card_eq right
    have aR : A ⊆ R := fun i hi => (mem_sdiff.mp (sub hi)).1
    have bA : A ⊆ B t := aR.trans subR
    refine ⟨t, R, A, sizeR, lowR, subR, aR, size, few, cap, members A bA, Or.inr ?_⟩
    intro i hi
    have hm := mem_sdiff.mp (sub hi)
    have neq : σ i ≠ (σ i).rev := by
      intro eq
      exact (members A bA i hi).1.ne (σ.injective (eq.trans (reverse_column σ hs i).symm))
    exact lt_of_le_of_ne (le_of_not_gt (fun h => hm.2 (mem_filter.mpr ⟨hm.1,h⟩))) neq.symm

/-- Every row strictly below a threshold at most the central weight has
an upper representative strictly below it. -/
theorem rare_representative (σ : Equiv.Perm (Fin (N+1)))
    (hs : Fin.revPerm * σ * Fin.revPerm = σ) {t : ℤ} (ht : 2*t ≤ (N:ℤ)^2)
    (i : Fin (N+1)) (hi : weight σ i < t) : i ∈ below σ t ∨ i.rev ∈ below σ t := by
  rcases lt_trichotomy i i.rev with h | h | h
  · exact Or.inl (mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _,h⟩,hi⟩)
  · exfalso
    have e : σ i = (σ i).rev := (congrArg σ h).trans (reverse_column σ hs i)
    have h₁ := revval i
    have h₂ := revval (σ i)
    rw [← h] at h₁
    rw [← e] at h₂
    have center : 2*weight σ i = (N:ℤ)^2 := by
      unfold weight
      nlinarith only [congrArg (fun x : ℤ => x^2) (show (N:ℤ)-2*i = 0 by omega),
        congrArg (fun x : ℤ => x^2) (show (N:ℤ)-2*σ i = 0 by omega)]
    omega
  · right
    exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _,by simpa using h⟩,
      by rwa [weight_rev σ hs]⟩

/-- An actual long old-edge color is realized from a rare upper row after
at most one half-turn. Both endpoints and the color live on the original board. -/
theorem edge_from_rare (σ : Equiv.Perm (Fin (N+1)))
    (hs : Fin.revPerm * σ * Fin.revPerm = σ) {t : ℤ} (ht : 2*t ≤ (N:ℤ)^2)
    (i j : Fin (N+1)) (far : 2*(N:ℤ)^2-4*t < edge σ i j) :
    ∃ r ∈ below σ t, ∃ w, edge σ r w = edge σ i j := by
  have low : weight σ i < t ∨ weight σ j < t := by
    by_contra! bad
    unfold weight at bad
    unfold edge at far
    nlinarith only [bad.1, bad.2, far, sq_nonneg ((N:ℤ)-i-j),
      sq_nonneg ((N:ℤ)-σ i-σ j)]
  have comm : edge σ j i = edge σ i j := by unfold edge; ring
  rcases low with hi | hj
  · rcases rare_representative σ hs ht i hi with h | h
    · exact ⟨i,h,j,rfl⟩
    · exact ⟨i.rev,h,j.rev,edge_rev σ hs i j⟩
  · rcases rare_representative σ hs ht j hj with h | h
    · exact ⟨j,h,i,comm⟩
    · exact ⟨j.rev,h,i.rev,(edge_rev σ hs j i).trans comm⟩

def farPartners (σ : Equiv.Perm (Fin (N+1))) (r : Fin (N+1)) (t : ℤ) :
    Finset (Fin (N+1)) :=
  univ.filter (fun j => 2*(N:ℤ)^2-4*t < edge σ r j)

def highColors (σ : Equiv.Perm (Fin (N+1))) (t : ℤ) : Finset ℤ :=
  ((univ : Finset (Fin (N+1) × Fin (N+1))).filter (fun p =>
    p.1 < p.2 ∧ 2*(N:ℤ)^2-4*t < edge σ p.1 p.2)).image (fun p => edge σ p.1 p.2)

private theorem prefix_card (S : Finset (Fin (N+1))) (m : ℕ)
    (bound : ∀ i ∈ S, i.val < m) : S.card ≤ m := by
  rw [← card_range m]
  exact card_le_card_of_injOn Fin.val (fun i hi => mem_range.mpr (bound i hi))
    (fun _ _ _ _ h => Fin.ext h)

private theorem double_short (σ : Equiv.Perm (Fin (N+1)))
    (hs : Fin.revPerm * σ * Fin.revPerm = σ) {t : ℤ} (cap : 4*t ≤ (N:ℤ)^2+32*N)
    (r j : Fin (N+1)) (ordered : j ≤ j.rev)
    (one : j ∈ farPartners σ r t) (two : j.rev ∈ farPartners σ r t) : j.val < 64 := by
  have h₁ := (mem_filter.mp one).2
  have h₂ := (mem_filter.mp two).2
  have para : edge σ r j + edge σ r j.rev =
      2*(N:ℤ)^2-2*(weight σ r+weight σ j) := by
    unfold edge weight
    rw [reverse_column σ hs, revval, revval]
    ring
  have nonneg (i : Fin (N+1)) : 0 ≤ (i:ℤ)*((N:ℤ)-i) := by
    have h := i.isLt
    exact mul_nonneg (Int.natCast_nonneg _) (by omega)
  have rpos : 0 ≤ weight σ r := add_nonneg (nonneg r) (nonneg (σ r))
  have half : (j:ℤ) ≤ (j.rev:ℤ) := by exact_mod_cast ordered
  rw [revval] at half
  have rowBound : (N:ℤ)*j ≤ 2*weight σ j := by
    unfold weight
    nlinarith only [nonneg (σ j),
      mul_nonneg (Int.natCast_nonneg j.val) (show 0 ≤ (N:ℤ)-2*j by omega)]
  by_contra! h
  have deep : (64:ℤ) ≤ j := by exact_mod_cast h
  have scaled := mul_nonneg (Int.natCast_nonneg N) (sub_nonneg.mpr deep)
  nlinarith only [h₁, h₂, para, cap, rpos, rowBound, scaled]

/-- At the ninth-weight threshold every first row has at most N/2+65
possible far partners, counting both orientations and a central singleton. -/
theorem far_partners_card (σ : Equiv.Perm (Fin (N+1)))
    (hs : Fin.revPerm * σ * Fin.revPerm = σ) {t : ℤ} (cap : 4*t ≤ (N:ℤ)^2+32*N)
    (r : Fin (N+1)) : (farPartners σ r t).card ≤ N/2+65 := by
  let E := farPartners σ r t
  let U := E.filter (fun j => j ≤ j.rev)
  let V := (E \ U).image Fin.rev
  have subsetU : U ⊆ E := filter_subset _ _
  have inject : Function.Injective (Fin.rev : Fin (N+1) → Fin (N+1)) := by
    intro i j h
    simpa only [Fin.rev_rev] using congrArg Fin.rev h
  have cardV : V.card = (E \ U).card := card_image_of_injective _ inject
  have upperV (i : Fin (N+1)) (hi : i ∈ V) : i ≤ i.rev := by
    obtain ⟨j,hj,rfl⟩ := mem_image.mp hi
    have h := mem_sdiff.mp hj
    have hlt : j.rev < j := lt_of_not_ge (fun le => h.2 (mem_filter.mpr ⟨h.1,le⟩))
    simpa only [Fin.rev_rev] using hlt.le
  have unionCap : (U ∪ V).card ≤ N/2+1 := by
    apply prefix_card
    intro i hi
    have h : i ≤ i.rev := (mem_union.mp hi).elim (fun h => (mem_filter.mp h).2) (upperV i)
    change i.val ≤ i.rev.val at h
    rw [Fin.val_rev] at h
    have := i.isLt
    omega
  have interCap : (U ∩ V).card ≤ 64 := by
    apply prefix_card
    intro i hi
    obtain ⟨ui, vi⟩ := mem_inter.mp hi
    obtain ⟨j,hj,eq⟩ := mem_image.mp vi
    have jmem : j ∈ E := (mem_sdiff.mp hj).1
    have revmem : i.rev ∈ E := by rwa [← eq, Fin.rev_rev]
    exact double_short σ hs cap r i (mem_filter.mp ui).2 (subsetU ui) revmem
  have h₁ := card_union_add_card_inter U V
  have h₂ := card_sdiff_add_card_eq_card subsetU
  change E.card ≤ N/2+65
  omega

/-- Count actual old colors of all long edges of the half-turn board. -/
theorem high_colors_card (σ : Equiv.Perm (Fin (N+1)))
    (hs : Fin.revPerm * σ * Fin.revPerm = σ) {t : ℤ} (hn : 32 ≤ N)
    (cap : 4*t ≤ (N:ℤ)^2+32*N) (few : (below σ t).card ≤ 8) :
    (highColors σ t).card ≤ 4*N+520 := by
  have cap' : 2*t ≤ (N:ℤ)^2 := by
    have h : 0 ≤ (N:ℤ)-32 := by omega
    nlinarith only [cap, mul_nonneg (Int.natCast_nonneg N) h]
  let C := fun r : Fin (N+1) => (farPartners σ r t).image (edge σ r)
  have sub : highColors σ t ⊆ (below σ t).biUnion C := by
    intro c hc
    obtain ⟨⟨i,j⟩,hij,rfl⟩ := mem_image.mp hc
    have far := (mem_filter.mp hij).2.2
    obtain ⟨r,hr,w,eq⟩ := edge_from_rare σ hs cap' i j far
    apply mem_biUnion.mpr
    exact ⟨r,hr,mem_image.mpr ⟨w,mem_filter.mpr ⟨mem_univ _,by rwa [eq]⟩,eq⟩⟩
  have one (r : Fin (N+1)) : (C r).card ≤ N/2+65 :=
    card_image_le.trans (far_partners_card σ hs cap r)
  calc
    _ ≤ ((below σ t).biUnion C).card := card_le_card sub
    _ ≤ ∑ r ∈ below σ t, (C r).card := card_biUnion_le
    _ ≤ ∑ _r ∈ below σ t, (N/2+65) := sum_le_sum (fun r _ => one r)
    _ = (below σ t).card*(N/2+65) := by simp
    _ ≤ 8*(N/2+65) := Nat.mul_le_mul_right _ few
    _ ≤ _ := by omega

/-- The five upper-quadrant anchors and the uniform global old-color count
for their ninth-weight threshold on the actual board. -/
theorem five_anchors (σ : Equiv.Perm (Fin (N+1)))
    (hs : Fin.revPerm * σ * Fin.revPerm = σ) (hn : 32 ≤ N) :
    ∃ (t : ℤ) (R A : Finset (Fin (N+1))),
      R.card = 9 ∧ below σ t ⊆ R ∧
      R ⊆ (upper N).filter (fun i => weight σ i ≤ t) ∧ A ⊆ R ∧
      A.card = 5 ∧ (below σ t).card ≤ 8 ∧ 4*t ≤ (N:ℤ)^2+32*N ∧
      (∀ i ∈ A, i < i.rev ∧ weight σ i ≤ t) ∧
      ((∀ i ∈ A, σ i < (σ i).rev) ∨ (∀ i ∈ A, (σ i).rev < σ i)) ∧
      (highColors σ t).card ≤ 4*N+520 := by
  obtain ⟨t,R,A,sizeR,low,sub,aR,size,few,cap,members,side⟩ := rank σ hs 4 (by omega)
  have cap' : 4*t ≤ (N:ℤ)^2+32*N := by simpa using cap
  exact ⟨t,R,A,sizeR,low,sub,aR,size,few,cap',members,side,high_colors_card σ hs hn cap' few⟩

end H2CornerAnchors
end

noncomputable section
/-! A corner cell specifies an ordered pair of rows. The first row carries
the rook whose distances are tested. Reversing the order may describe the same
transposition, while specifying a different cell. -/
namespace H2CornerCells
open Finset

variable {N : ℕ}

/-- For upper-left anchors the candidate column is measured from the right. -/
def flip (left : Bool) (j : Fin (N+1)) : Fin (N+1) := if left then j.rev else j

def anchorSide (left : Bool) (j : Fin (N+1)) : Prop :=
  if left then j < j.rev else j.rev < j

theorem common_side (σ : Equiv.Perm (Fin (N+1))) (A : Finset (Fin (N+1)))
    (side : (∀ i ∈ A, σ i < (σ i).rev) ∨ (∀ i ∈ A, (σ i).rev < σ i)) :
    ∃ left, ∀ i ∈ A, anchorSide left (σ i) := by
  rcases side with h | h
  · exact ⟨true,h⟩
  · exact ⟨false,h⟩

def offsets (N h : ℕ) : Finset (Fin (N+1) × Fin (N+1)) :=
  univ.filter (fun d => d.1.val+d.2.val < h)

/-- Place the new rook at physical row d₁.rev and physical column flip left d₂. -/
def toRows (σ : Equiv.Perm (Fin (N+1))) (left : Bool)
    (d : Fin (N+1) × Fin (N+1)) : Fin (N+1) × Fin (N+1) :=
  (d.1.rev, σ.symm (flip left d.2))

theorem toRows_injective (σ : Equiv.Perm (Fin (N+1))) (left : Bool) :
    Function.Injective (toRows σ left) := by
  intro p q h
  have h₁ := congrArg (fun z : Fin (N+1) × Fin (N+1) => z.1.rev) h
  have h₂ := congrArg (fun z : Fin (N+1) × Fin (N+1) => flip left (σ z.2)) h
  apply Prod.ext
  · simpa [toRows] using h₁
  · cases left <;> simpa [toRows,flip] using h₂

theorem swapped_position (σ : Equiv.Perm (Fin (N+1))) (left : Bool)
    (d : Fin (N+1) × Fin (N+1)) :
    (σ * Equiv.swap (toRows σ left d).1 (toRows σ left d).2) (toRows σ left d).1 =
      flip left d.2 := by
  rw [Equiv.Perm.mul_apply,Equiv.swap_apply_left]
  exact σ.apply_symm_apply _

def triangle (σ : Equiv.Perm (Fin (N+1))) (left : Bool) (h : ℕ) :=
  (offsets N h).image (toRows σ left)

def cells (σ : Equiv.Perm (Fin (N+1))) (left : Bool) (h : ℕ) :=
  (triangle σ left h).filter (fun p => p.1 ≠ p.2 ∧ p.1.rev ≠ p.2)

/-- The exact integer triangle size; h can be the ceiling of a real cutoff. -/
theorem triangle_card (σ : Equiv.Perm (Fin (N+1))) (left : Bool) (h : ℕ)
    (fits : h ≤ N+1) : (triangle σ left h).card = (h+1).choose 2 := by
  let code (d : Fin (N+1) × Fin (N+1)) := (d.1.val,h-d.2.val)
  have img : (offsets N h).image code = H2Counting.pairs (range (h+1)) := by
    ext p
    constructor
    · intro hp
      obtain ⟨d,hd,rfl⟩ := mem_image.mp hp
      have z := (mem_filter.mp hd).2
      change (d.1.val,h-d.2.val) ∈ H2Counting.pairs (range (h+1))
      apply mem_filter.mpr
      refine ⟨mem_product.mpr ⟨mem_range.mpr (by omega),mem_range.mpr (by omega)⟩,?_⟩
      change d.1.val < h-d.2.val
      omega
    · intro hp
      obtain ⟨both,lt⟩ := mem_filter.mp hp
      obtain ⟨hu,hv⟩ := mem_product.mp both
      have u := mem_range.mp hu
      have v := mem_range.mp hv
      let a : Fin (N+1) := ⟨p.1,by omega⟩
      let b : Fin (N+1) := ⟨h-p.2,by omega⟩
      refine mem_image.mpr ⟨(a,b),mem_filter.mpr ⟨mem_univ _,?_⟩,?_⟩
      · change p.1+(h-p.2) < h
        omega
      · exact Prod.ext rfl (show h-(h-p.2) = p.2 by omega)
  have inj : Set.InjOn code ↑(offsets N h) := by
    intro p hp q hq eq
    have bp := (mem_filter.mp hp).2
    have bq := (mem_filter.mp hq).2
    obtain ⟨e₁,e₂⟩ := Prod.mk.inj (show (p.1.val,h-p.2.val)=(q.1.val,h-q.2.val) from eq)
    exact Prod.ext (Fin.ext e₁) (Fin.ext (by omega))
  have c := congrArg Finset.card img
  rw [card_image_of_injOn inj,
    show (H2Counting.pairs (range (h+1))).card = (range (h+1)).card.choose 2 from
      card_product_filter_lt, card_range] at c
  exact (card_image_of_injective _ (toRows_injective σ left)).trans c

/-- A row in the projected triangle is recovered from a single offset below h. -/
theorem triangle_rows (σ : Equiv.Perm (Fin (N+1))) (left : Bool) (h : ℕ) :
    ((triangle σ left h).image Prod.fst).card ≤ h := by
  suffices ((triangle σ left h).image Prod.fst).card ≤ (range h).card by simpa using this
  apply card_le_card_of_injOn (fun i : Fin (N+1) => i.rev.val)
  · intro i hi
    obtain ⟨p,hp,rfl⟩ := mem_image.mp hi
    obtain ⟨d,hd,rfl⟩ := mem_image.mp hp
    have z := (mem_filter.mp hd).2
    apply mem_range.mpr
    simp only [toRows,Fin.rev_rev]
    omega
  · intro i _ j _ eq
    have e : i.rev = j.rev := Fin.ext eq
    simpa only [Fin.rev_rev] using congrArg Fin.rev e

theorem rows (σ : Equiv.Perm (Fin (N+1))) (left : Bool) (h : ℕ) :
    ((cells σ left h).image Prod.fst).card ≤ h :=
  (card_le_card (image_subset_image (filter_subset _ _))).trans (triangle_rows σ left h)

/-- Excluded cells are covered by the unchanged and opposite mate choices
in each projected row. -/
theorem excluded_card (σ : Equiv.Perm (Fin (N+1))) (left : Bool) (h : ℕ) :
    (triangle σ left h \ cells σ left h).card ≤ 2*h := by
  let R := (triangle σ left h).image Prod.fst
  let D := R.image (fun i => (i,i))
  let E := R.image (fun i => (i,i.rev))
  have cover : triangle σ left h \ cells σ left h ⊆ D ∪ E := by
    intro p hp
    obtain ⟨pt,pc⟩ := mem_sdiff.mp hp
    have rmem : p.1 ∈ R := mem_image_of_mem _ pt
    apply mem_union.mpr
    by_cases eq : p.1 = p.2
    · exact Or.inl (mem_image.mpr ⟨p.1,rmem,Prod.ext rfl eq⟩)
    · have opposite : p.1.rev = p.2 := by
        by_contra hne
        exact pc (mem_filter.mpr ⟨pt,eq,hne⟩)
      exact Or.inr (mem_image.mpr ⟨p.1,rmem,Prod.ext rfl opposite⟩)
  have hc := (card_le_card cover).trans (card_union_le D E)
  have d : D.card ≤ R.card := card_image_le
  have e : E.card ≤ R.card := card_image_le
  have r : R.card ≤ h := triangle_rows σ left h
  omega

theorem cell_count (σ : Equiv.Perm (Fin (N+1))) (left : Bool) (h : ℕ) (fits : h ≤ N+1) :
    (h+1).choose 2 ≤ (cells σ left h).card + 2*h := by
  have count := card_sdiff_add_card_eq_card
    (show cells σ left h ⊆ triangle σ left h from filter_subset _ _)
  rw [triangle_card σ left h fits] at count
  have bound := excluded_card σ left h
  omega

private theorem near_half {h : ℕ} (fits : 2*h ≤ N+1) (i : Fin (N+1))
    (small : i.val < h) : i < i.rev := by
  change i.val < i.rev.val
  rw [Fin.val_rev]
  omega

private theorem position (σ : Equiv.Perm (Fin (N+1))) (left : Bool) {h : ℕ}
    (fits : 2*h ≤ N+1) {p} (hp : p ∈ triangle σ left h) :
    p.1.rev < p.1 ∧ σ p.2 ≠ (σ p.2).rev ∧ ¬anchorSide left (σ p.2) := by
  obtain ⟨d,hd,rfl⟩ := mem_image.mp hp
  have z := (mem_filter.mp hd).2
  have a := near_half fits d.1 (by omega)
  have b := near_half fits d.2 (by omega)
  cases left <;> simp only [toRows,flip,anchorSide,Bool.false_eq_true,if_false,if_true,
    Equiv.apply_symm_apply,Fin.rev_rev] <;> omega

/-- The two rows and their half-turn mates are four distinct original rows. -/
theorem admissible (σ : Equiv.Perm (Fin (N+1)))
    (hs : Fin.revPerm * σ * Fin.revPerm = σ) (left : Bool) {h : ℕ} (fits : 2*h ≤ N+1)
    {p} (hp : p ∈ cells σ left h) : p.1 ≠ p.2 ∧
    ∀ i, (i = p.1 ∨ i = p.2) → ¬ (i.rev = p.1 ∨ i.rev = p.2) := by
  obtain ⟨pt,ne,mate⟩ := mem_filter.mp hp
  obtain ⟨row,col,_⟩ := position σ left fits pt
  have second : p.2.rev ≠ p.2 := by
    intro eq
    exact col ((congrArg σ eq).symm.trans (H2CornerAnchors.reverse_column σ hs p.2))
  have other : p.2.rev ≠ p.1 := by
    intro eq
    apply mate
    simpa only [Fin.rev_rev] using (congrArg Fin.rev eq).symm
  refine ⟨ne,?_⟩
  rintro i (rfl | rfl)
  · exact fun bad => bad.elim row.ne mate
  · exact fun bad => bad.elim other second

theorem anchor_stays (σ : Equiv.Perm (Fin (N+1))) (left : Bool) {h : ℕ}
    (fits : 2*h ≤ N+1) {p} (hp : p ∈ cells σ left h) {i : Fin (N+1)}
    (upper : i < i.rev) (side : anchorSide left (σ i)) : i ≠ p.1 ∧ i ≠ p.2 := by
  obtain ⟨row,_,col⟩ := position σ left fits (mem_filter.mp hp).1
  constructor
  · intro eq
    exact row.not_gt (eq ▸ upper)
  · intro eq
    exact col (eq ▸ side)

theorem swapped_anchor (σ : Equiv.Perm (Fin (N+1))) (left : Bool) {h : ℕ}
    (fits : 2*h ≤ N+1) {p} (hp : p ∈ cells σ left h) {i : Fin (N+1)}
    (upper : i < i.rev) (side : anchorSide left (σ i)) :
    (σ * Equiv.swap p.1 p.2) i = σ i := by
  obtain ⟨a,b⟩ := anchor_stays σ left fits hp upper side
  rw [Equiv.Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne a b]

private theorem rev_number (i : Fin (N+1)) : (i.rev:ℤ) = N-i := by
  have eq : i.rev.val+i.val=N := by rw [Fin.val_rev]; have := i.isLt; omega
  omega

def columnDepth (left : Bool) (j : Fin (N+1)) : ℕ := if left then j.val else j.rev.val

/-- Twice N times the anchor's normalized corner deficit F. -/
def cornerCost (σ : Equiv.Perm (Fin (N+1))) (left : Bool) (i : Fin (N+1)) : ℤ :=
  2*(N:ℤ)*(i+columnDepth left (σ i))-(i:ℤ)^2-(columnDepth left (σ i):ℤ)^2

theorem cornerCost_weight (σ : Equiv.Perm (Fin (N+1))) (left : Bool) (i : Fin (N+1)) :
    cornerCost σ left i = (N:ℤ)*(i+columnDepth left (σ i))+H2CornerAnchors.weight σ i := by
  cases left <;> simp only [cornerCost,columnDepth,H2CornerAnchors.weight,Bool.false_eq_true,
    if_false,if_true,rev_number] <;> ring

theorem view_offsets (σ : Equiv.Perm (Fin (N+1))) (left : Bool)
    (d : Fin (N+1) × Fin (N+1)) (i : Fin (N+1)) :
    H2Bridge.view σ (toRows σ left d) i =
      ((N:ℤ)-i-d.1)^2+((N:ℤ)-columnDepth left (σ i)-d.2)^2 := by
  cases left <;> simp only [H2Bridge.view,toRows,flip,columnDepth,Bool.false_eq_true,if_false,
    if_true,Equiv.apply_symm_apply,rev_number] <;> ring

/-- An integer cutoff valid for real s too: every occupied depth sum is
at most ceil(s)-1. This gives the needed strict bound on the old color. -/
theorem view_high (σ : Equiv.Perm (Fin (N+1))) (left : Bool) {h : ℕ} {t : ℤ}
    {p} (hp : p ∈ triangle σ left h) (i : Fin (N+1))
    (height : cornerCost σ left i + 2*(N:ℤ)*(h-1:ℕ) < 4*t) :
    2*(N:ℤ)^2-4*t < H2Bridge.view σ p i := by
  obtain ⟨d,hd,rfl⟩ := mem_image.mp hp
  have z := (mem_filter.mp hd).2
  have bound : (d.1:ℤ)+d.2 ≤ (h-1:ℕ) := by omega
  have sumBound := mul_le_mul_of_nonneg_left bound (Int.natCast_nonneg N)
  unfold cornerCost at height
  rw [view_offsets]
  nlinarith only [height, sumBound, sq_nonneg (d.1:ℤ), sq_nonneg (d.2:ℤ),
    mul_nonneg (Int.natCast_nonneg i.val) (Int.natCast_nonneg d.1.val),
    mul_nonneg (Int.natCast_nonneg (columnDepth left (σ i))) (Int.natCast_nonneg d.2.val)]

theorem old_high {σ : Equiv.Perm (Fin (N+1))} {t c : ℤ}
    (present : c ∈ H2Bridge.colors σ) (large : 2*(N:ℤ)^2-4*t < c) :
    c ∈ H2CornerAnchors.highColors σ t := by
  obtain ⟨p,hp,rfl⟩ := mem_image.mp present
  exact mem_image.mpr ⟨p,mem_filter.mpr ⟨mem_univ _,(mem_filter.mp hp).2,large⟩,rfl⟩

/-- The three remaining certificate conditions refer to actual cell/anchor
labels, their multiplicity, and the scalar incidence budget. -/
theorem certificate (σ : Equiv.Perm (Fin (N+1)))
    (hs : Fin.revPerm * σ * Fin.revPerm = σ) (left : Bool) (h : ℕ) (fits : 2*h ≤ N+1)
    (A : Finset (Fin (N+1))) (anchors : ∀ i ∈ A, i < i.rev ∧ anchorSide left (σ i))
    (old : Finset ℤ) (B : ℕ)
    (cover : ∀ p ∈ cells σ left h, ∀ i ∈ A,
      H2Bridge.view σ p i ∈ H2Bridge.colors σ → H2Bridge.view σ p i ∈ old)
    (circle : ∀ i ∈ A, ∀ c ∈ old,
      ((cells σ left h).filter (fun p => H2Bridge.view σ p i = c)).card ≤ B)
    (three : 3 ≤ A.card)
    (budget : A.card*(old.card*B) + A.card.choose 2*h + (A.card-3)*(2*h) <
      (A.card-3)*(h+1).choose 2) : H2Bridge.certificate σ := by
  refine ⟨cells σ left h,A,old,B,h,fun _ hp => admissible σ hs left fits hp,
    fun _ hp i hi => anchor_stays σ left fits hp (anchors i hi).1 (anchors i hi).2,
    cover,circle,rows σ left h,?_⟩
  have many := Nat.mul_le_mul_left (A.card-3) (cell_count σ left h (by omega))
  rw [Nat.mul_add] at many
  have eq := congrArg (fun v => v*(cells σ left h).card) (Nat.sub_add_cancel three)
  simp only [Nat.add_mul] at eq
  omega

/-- Specialize the bridge to the actual long old colors of the ranked frame.
Only the anchor height, circle bound and scalar budget are geometric inputs. -/
theorem high_certificate (σ : Equiv.Perm (Fin (N+1)))
    (hs : Fin.revPerm * σ * Fin.revPerm = σ) (left : Bool) (h : ℕ) (fits : 2*h ≤ N+1)
    (A : Finset (Fin (N+1))) (anchors : ∀ i ∈ A, i < i.rev ∧ anchorSide left (σ i))
    (t : ℤ) (B : ℕ)
    (height : ∀ i ∈ A, cornerCost σ left i + 2*(N:ℤ)*(h-1:ℕ) < 4*t)
    (circle : ∀ i ∈ A, ∀ c ∈ H2CornerAnchors.highColors σ t,
      ((cells σ left h).filter (fun p => H2Bridge.view σ p i = c)).card ≤ B)
    (three : 3 ≤ A.card)
    (budget : A.card*((H2CornerAnchors.highColors σ t).card*B) +
      A.card.choose 2*h + (A.card-3)*(2*h) < (A.card-3)*(h+1).choose 2) :
    H2Bridge.certificate σ :=
  certificate σ hs left h fits A anchors _ B
    (fun _ hp i hi present =>
      old_high present (view_high σ left (mem_filter.mp hp).1 i (height i hi)))
    circle three budget

private theorem twice_triangle (h : ℕ) : 2*(h+1).choose 2 = h*(h+1) := by
  induction h with
  | zero => decide
  | succ h ih =>
    change 2*(h+1+1).choose (1+1) = _
    rw [Nat.choose_succ_succ,Nat.choose_one_right]
    nlinarith only [ih]

/-- Put the real five-anchor inequality directly into the integer budget
for h = ceil(s). Both rounding inequalities are stated explicitly. -/
theorem five_budget {M B h : ℕ} {s : ℝ} (pos : 0 ≤ s) (lo : s ≤ h) (hi : (h:ℝ) ≤ s+1)
    (analytic : 5*(M:ℝ)*B + 14*(s+1) < s^2) :
    5*(M*B)+10*h+2*(2*h) < 2*(h+1).choose 2 := by
  rw [twice_triangle]
  have sq : s^2 ≤ (h:ℝ)^2 := by
    nlinarith only [mul_nonneg (sub_nonneg.mpr lo) (show 0 ≤ (h:ℝ)+s by linarith)]
  have goal : 5*((M:ℝ)*B)+10*h+2*(2*h) < (h:ℝ)*((h:ℝ)+1) := by
    nlinarith only [analytic, sq, hi, Nat.cast_nonneg (α := ℝ) h]
  exact_mod_cast goal

theorem five_high_certificate (σ : Equiv.Perm (Fin (N+1)))
    (hs : Fin.revPerm * σ * Fin.revPerm = σ) (left : Bool) (h : ℕ) (fits : 2*h ≤ N+1)
    (A : Finset (Fin (N+1))) (five : A.card = 5)
    (anchors : ∀ i ∈ A, i < i.rev ∧ anchorSide left (σ i))
    (t : ℤ) (B : ℕ) (s : ℝ) (pos : 0 ≤ s) (lo : s ≤ h) (hi : (h:ℝ) ≤ s+1)
    (height : ∀ i ∈ A, cornerCost σ left i + 2*(N:ℤ)*(h-1:ℕ) < 4*t)
    (circle : ∀ i ∈ A, ∀ c ∈ H2CornerAnchors.highColors σ t,
      ((cells σ left h).filter (fun p => H2Bridge.view σ p i = c)).card ≤ B)
    (analytic : 5*((H2CornerAnchors.highColors σ t).card:ℝ)*B+14*(s+1) < s^2) :
    H2Bridge.certificate σ := by
  apply high_certificate σ hs left h fits A anchors t B height circle (by omega)
  rw [five]
  exact five_budget pos lo hi analytic

end H2CornerCells
end

noncomputable section
/- The real inequalities used in the corner argument. Here N is the maximum
   coordinate. The geometric and number-theoretic hypotheses are separate. -/
namespace H2Bounds

/-- Difference between the squared corner radius and the squared rook radius. -/
def deficit (N a b : ℝ) := a * (N-a) + b * (N-b)

/-- Twice N times the normalized squared-distance deficit of an anchor
    seen from its opposite corner. -/
def corner (N a b : ℝ) := 2*N*(a+b) - a^2 - b^2

theorem weight (N a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (ha' : 2*a ≤ N) (hb' : 2*b ≤ N) :
    N*(a+b) ≤ 2 * deficit N a b ∧
    (a+b)*(N-(a+b)) ≤ deficit N a b ∧
    corner N a b = N*(a+b) + deficit N a b ∧
    corner N a b ≤ 3 * deficit N a b := by
  unfold deficit corner
  have h₁ := mul_nonneg ha (sub_nonneg.mpr ha')
  have h₂ := mul_nonneg hb (sub_nonneg.mpr hb')
  have h₃ := mul_nonneg ha hb
  refine ⟨?_, ?_, ?_, ?_⟩ <;> nlinarith

theorem opposite_cell (N a b i j : ℝ)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hi : 0 ≤ i) (hj : 0 ≤ j) :
    2*N^2 - ((N-a-i)^2 + (N-b-j)^2) ≤ corner N a b + 2*N*(i+j) := by
  unfold corner
  nlinarith [mul_nonneg ha hi, mul_nonneg hb hj]

/-- For actual coordinates on [0,N] the deficit is invariant under reversal. -/
theorem reflect (N a b : ℝ) : deficit N (N-a) b = deficit N a b := by
  unfold deficit
  ring

theorem old_edge (N a b c d : ℝ) :
    2 * (deficit N a b + deficit N c d) ≤ 2*N^2 - ((a-c)^2+(b-d)^2) := by
  unfold deficit
  nlinarith [sq_nonneg (N-a-c), sq_nonneg (N-b-d)]

theorem two_orientations (N a b c d : ℝ) :
    (a-c)^2+(b-d)^2 + ((a-(N-c))^2+(b-(N-d))^2) =
      2*N^2 - 2*(deficit N a b + deficit N c d) := by
  unfold deficit
  ring

theorem weight_inverse (N w u : ℝ) (hn : 0 < N) (_hu : 0 ≤ u) (_hut : 2*u ≤ N)
    (h₁ : N*w ≤ 2*u*(N-u)) (h₂ : w*(N-w) ≤ u*(N-u)) : w ≤ u := by
  have hmid : 2*w ≤ N := by
    by_contra! h
    nlinarith [mul_pos hn (show 0 < 2*w-N by linarith), sq_nonneg (N-2*u)]
  by_contra! h
  have hp := mul_pos (show 0 < w-u by linarith) (show 0 < N-w-u by linarith)
  nlinarith

theorem arc_constants : (16:ℝ) * 1270000 > 272^3 ∧
    (71:ℝ)^2 * 19^2 > 181 * 100^2 ∧ 71 * 380 < (100:ℝ) * 272 := by norm_num

theorem parity_window (N d e : ℝ) (hn : 1000000 ≤ N) (hd : 0 ≤ d)
    (_hde : d ≤ e) (he : e ≤ 5200)
    (h : 2*N*(e-d) ≤ e^2 - d^2/2) : e-d < 8 := by
  by_contra! hge
  have h₁ := mul_nonneg (sub_nonneg.mpr hn) (sub_nonneg.mpr hge)
  have h₂ := mul_nonneg (show 0 ≤ 5200-e by linarith) (show 0 ≤ 5200+e by linarith)
  have h₃ := mul_nonneg (show 0 ≤ e-d by linarith) (show 0 ≤ 10400-e-d by linarith)
  nlinarith

theorem one_sum (N d e : ℝ) (hn : 1000000 ≤ N) (hd : 0 ≤ d)
    (hd' : d ≤ 2600) (he : e ≤ N)
    (h : 2*N*(e-d) ≤ e^2 - d^2/2) : e-d < 2 := by
  by_contra! hge
  have h₁ := mul_nonneg (show 0 ≤ e-d-2 by linarith) (show 0 ≤ 2*N-e-d-2 by linarith)
  have h₂ := mul_nonneg (show 0 ≤ 2600-d by linarith) (show 0 ≤ 2600+d by linarith)
  nlinarith

theorem gap (N u : ℝ) (h₁ : N/6 ≤ u) (h₂ : u ≤ N/2) :
    N^2/8 ≤ N*u - 3*u^2/2 := by
  nlinarith [mul_nonneg (sub_nonneg.mpr h₁) (sub_nonneg.mpr h₂)]

theorem prime_constant :
    (4096/125 : ℝ) * (64/13) * (64/17) * (64/29) * (64/37) * (64/41) *
      (64/53) * (64/61) < 4585 := by norm_num

theorem sixth_power_bound (N b : ℝ) (hn : 1000000 ≤ N)
    (h : b^6 ≤ 4585 * (2*N^2)) : b < 460*N/1000000 := by
  have h₁ : (1000000 : ℝ)^4 ≤ N^4 := by gcongr
  have h₂ := mul_le_mul_of_nonneg_right h₁ (sq_nonneg N)
  have h₃ : b^6 < (460*N/1000000)^6 := by
    have hp : 0 < N^2 := by positivity
    linarith only [h, h₂, hp]
  by_contra! hge
  exact (not_le.mpr h₃) (by gcongr)

/-- The inequality compared against the incidence count for five anchors. -/
def enough (s m b : ℝ) : Prop := 5*m*b + 14*(s+1) < s^2

theorem twelve : (24:ℝ)*((2600+2)^2/8 + (2600+1)/2) + 84*2201 < 9*2200^2/2 := by
  norm_num

theorem sparse : enough 550 (22*771) 2 := by norm_num [enough]

theorem small (u : ℝ) (hu : 220 ≤ u) : enough (37*u/40) (8*(2*u+1)) 2 := by
  unfold enough
  nlinarith [sq_nonneg (u-220)]

theorem middle (u : ℝ) (hu : 1300 ≤ u) : enough (37*u/40) (8*(2*u+1)) 8 := by
  unfold enough
  nlinarith [sq_nonneg (u-1300)]

theorem arc (u : ℝ) (hu : 2600 ≤ u) :
    enough (37*u/40) (8*(2*u+1)) (2+(37*u/40)/95) := by
  unfold enough
  nlinarith [sq_nonneg (u-2600)]

theorem band₁ (N u : ℝ) (hn : 1000000 ≤ N) (hu : N/20 ≤ u) :
    enough (22*u/25) (8*(2*u+1)) (460*N/1000000) := by
  unfold enough
  have h₁ := mul_nonneg (show 0 ≤ 20*u-N by linarith) (show 0 ≤ 2*u+1 by linarith)
  nlinarith [sq_nonneg (u-50000)]

theorem band₂ (N u : ℝ) (hn : 1000000 ≤ N) (hu : 2*N/25 ≤ u) :
    enough (3*u/4) (8*(2*u+1)) (460*N/1000000) := by
  unfold enough
  have h₁ := mul_nonneg (show 0 ≤ 25*u-2*N by linarith) (show 0 ≤ 2*u+1 by linarith)
  nlinarith [sq_nonneg (u-80000)]

theorem wide (N : ℝ) (hn : 1000000 ≤ N) :
    enough (N/8) (6*N) (460*N/1000000) := by
  unfold enough
  nlinarith [sq_nonneg (N-1000000)]

theorem far (N : ℝ) (hn : 1000000 ≤ N) :
    enough (7*N/50) (8*(N+1)) (460*N/1000000) := by
  unfold enough
  nlinarith [sq_nonneg (N-1000000)]

end H2Bounds
end

noncomputable section
namespace H2CornerInequalities

theorem one_sum (N d e : ℝ) (hn : 900000 ≤ N) (hd : 0 ≤ d)
    (hd' : d ≤ 2600) (he : e ≤ N)
    (h : 2*N*(e-d) ≤ e^2 - d^2/2) : e-d < 2 := by
  by_contra! hge
  have h₁ := mul_nonneg (show 0 ≤ e-d-2 by linarith) (show 0 ≤ 2*N-e-d-2 by linarith)
  have h₂ := mul_nonneg (show 0 ≤ 2600-d by linarith) (show 0 ≤ 2600+d by linarith)
  nlinarith

theorem sixth_power_bound (N b : ℝ) (hn : 900000 ≤ N)
    (h : b^6 ≤ 4585 * (2*N^2)) : b < 492*N/1000000 := by
  have h₁ : (900000 : ℝ)^4 ≤ N^4 := by gcongr
  have h₂ := mul_le_mul_of_nonneg_right h₁ (sq_nonneg N)
  have h₃ : b^6 < (492*N/1000000)^6 := by
    have hp : 0 < N^2 := by positivity
    linarith only [h, h₂, hp]
  by_contra! hge
  exact (not_le.mpr h₃) (by gcongr)


theorem small_multiplicity (N u B : ℝ) (hn : 900000 ≤ N) (hu : 220 ≤ u)
    (diagonal : B ≤ 2+u^2/(N-u)) (arc : 8500 < u → B ≤ 2+(37*u/40)/91) :
    B ≤ (u-11)/96 := by
  by_cases h : u ≤ 8500
  · have hd : 0 < N-u := by linarith
    have h₁ := mul_nonneg (sub_nonneg.mpr hu) (sub_nonneg.mpr h)
    have h₂ := mul_nonneg (sub_nonneg.mpr hn) (show 0 ≤ u-203 by linarith)
    have h₃ : u^2/(N-u) ≤ (u-203)/96 := by
      apply (div_le_iff₀ hd).2
      nlinarith only [h₁, h₂, hu]
    linarith
  · have hArc := arc (lt_of_not_ge h)
    linarith

theorem one_sum790 (N d e : ℝ) (hn : 790000 ≤ N) (hd : 0 ≤ d)
    (hd' : d ≤ 2500) (he : e ≤ N)
    (h : 2*N*(e-d) ≤ e^2 - d^2/2) : e-d < 2 := by
  by_contra! hge
  have h₁ := mul_nonneg (show 0 ≤ e-d-2 by linarith) (show 0 ≤ 2*N-e-d-2 by linarith)
  have h₂ := mul_nonneg (show 0 ≤ 2500-d by linarith) (show 0 ≤ 2500+d by linarith)
  nlinarith

theorem small_multiplicity790 (N u B : ℝ) (hn : 790000 ≤ N) (hu : 220 ≤ u)
    (diagonal : B ≤ 2+u^2/(N-u)) (arc : 8000 < u → B ≤ 2+(37*u/40)/89) :
    B ≤ (64*u-980)/6000 := by
  by_cases h : u ≤ 8000
  · have hd : 0 < N-u := by linarith
    have h₁ := mul_nonneg (sub_nonneg.mpr hu) (sub_nonneg.mpr h)
    have h₂ := mul_nonneg (sub_nonneg.mpr hn) (show 0 ≤ 64*u-12980 by linarith)
    have h₃ : u^2/(N-u) ≤ (64*u-12980)/6000 := by
      apply (div_le_iff₀ hd).2
      nlinarith only [h₁, h₂, hu]
    linarith
  · have hArc := arc (lt_of_not_ge h)
    linarith

theorem large_budget (N s M B : ℝ) (hn : 790000 ≤ N) (hm : 0 ≤ M)
    (old : M ≤ 40*s-N+520) (circle : B ≤ 492*N/1000000) :
    5*M*B+14*(s+1) < s^2 := by
  have h₁ := mul_le_mul_of_nonneg_left circle hm
  have h₂ := mul_le_mul_of_nonneg_right old (show 0 ≤ 492*N/1000000 by linarith)
  have h₃ := mul_nonneg (sub_nonneg.mpr hn) (show 0 ≤ N by linarith)
  nlinarith only [h₁, h₂, h₃, hn, sq_nonneg (s-123*N/2500-7)]

end H2CornerInequalities
end

noncomputable section
/-! An integer determinant bound for lattice points on the short corner arc.
The bound is applied to the actual color fiber of an original rook anchor. -/
namespace H2CornerArc
open Finset

def inBand (N x : ℤ) : Prop := 9*N ≤ 10*x ∧ x ≤ N

private theorem parity (x y : ℤ) : (x^2+y^2)%2 = (x+y)%2 := by
  simpa only [zero_sub,neg_sq] using H2UniformCorners.deficit_sum_parity 0 x y

private theorem decreases {x y u v : ℤ} (hx : 0 ≤ x) (hy : 0 ≤ y) (hv : 0 ≤ v)
    (lt : x < u) (norm : x^2+y^2 = u^2+v^2) : v < y := by
  by_contra! bad
  have xx := mul_pos (sub_pos.mpr lt) (show 0 < u+x by omega)
  have yy := mul_nonneg (sub_nonneg.mpr bad) (show 0 ≤ v+y by omega)
  nlinarith only [norm,xx,yy]

private theorem balance {X Y a c : ℤ} (xp : 0 < X) (yp : 0 < Y)
    (xb : 9*X ≤ 10*Y) (yb : 9*Y ≤ 10*X) (ap : 0 ≤ a) (cp : 0 ≤ c)
    (eq : a*X = c*Y) : |19*(a-c)| ≤ a+c := by
  have ac : 9*a ≤ 10*c := by
    by_contra! bad
    nlinarith only [eq, mul_pos (sub_pos.mpr bad) xp, mul_le_mul_of_nonneg_left yb cp]
  have ca : 9*c ≤ 10*a := by
    by_contra! bad
    nlinarith only [eq, mul_pos (sub_pos.mpr bad) yp, mul_le_mul_of_nonneg_left xb ap]
  apply abs_le.mpr
  omega

private theorem chord_balance {N x y u v : ℤ} (_hn : 0 < N)
    (hx : inBand N x) (hy : inBand N y) (hu : inBand N u) (hv : inBand N v)
    (a : x < u) (c : v < y) (norm : x^2+y^2 = u^2+v^2) :
    |19*((u-x)-(y-v))| ≤ (u-x)+(y-v) := by
  obtain ⟨xlo,xhi⟩ := hx
  obtain ⟨ylo,yhi⟩ := hy
  obtain ⟨ulo,uhi⟩ := hu
  obtain ⟨vlo,vhi⟩ := hv
  apply balance (X := x+u) (Y := y+v) <;> first | omega | nlinarith only [norm]

private theorem determinant {x y a b c d : ℤ}
    (e : (x+a)^2+(y-c)^2 = x^2+y^2)
    (f : (x+a+b)^2+(y-c-d)^2 = (x+a)^2+(y-c)^2) :
    (2*x+2*y+a-c)*(a*d-b*c) = (a+c)*((a+b)*b+(c+d)*d) := by
  have h₁ := congrArg (fun z : ℤ => (b+d)*z) e
  have h₂ := congrArg (fun z : ℤ => (a+c)*z) f
  nlinarith only [h₁,h₂]

private theorem rhs_bound {a b c d w : ℤ}
    (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hd : 0 < d)
    (first : |19*(a-c)| ≤ a+c) (second : |19*(b-d)| ≤ b+d)
    (short : a+b+c+d ≤ w) :
    1444*((a+c)*((a+b)*b+(c+d)*d)) ≤ 181*w^3 := by
  let S := a+b+c+d
  let A := a+c
  let B := b+d
  let K := (a+b)*b+(c+d)*d
  have s0 : 0 ≤ S := by dsimp [S]; omega
  have a0 : 0 ≤ A := by dsimp [A]; omega
  have b0 : 0 ≤ B := by dsimp [B]; omega
  have whole : |19*(a-c+b-d)| ≤ S := by
    obtain ⟨l,u⟩ := abs_le.mp first
    obtain ⟨l',u'⟩ := abs_le.mp second
    apply abs_le.mpr
    dsimp [S]
    omega
  have absProd := mul_le_mul whole second (abs_nonneg _) s0
  rw [← abs_mul] at absProd
  have p := (le_abs_self _).trans absProd
  have k : 361*K ≤ 181*S*B := by
    dsimp [K,S,B] at *
    nlinarith only [p]
  have split : 4*A*B ≤ S^2 := by
    dsimp [S,A,B]
    nlinarith only [sq_nonneg ((a+c)-(b+d))]
  have cubic : S^3 ≤ w^3 := by
    exact pow_le_pow_left₀ s0 short 3
  change 1444*(A*K) ≤ _
  nlinarith only [mul_le_mul_of_nonneg_left k a0,
    mul_le_mul_of_nonneg_left split s0, cubic]

/-- Three quarter-circle points cannot fit in a strip of width 380 in x-y. -/
private theorem three_at {N x y u v w z D : ℤ} (hn : 0< N) (radius : 905*D^3<51984*N)
    (hx : inBand N x) (hy : inBand N y) (hu : inBand N u) (hv : inBand N v)
    (hw : inBand N w) (hz : inBand N z)
    (xu : x < u) (uw : u < w)
    (e : x^2+y^2 = u^2+v^2) (f : u^2+v^2 = w^2+z^2)
    (short : w-z-(x-y) ≤ D) : False := by
  have l₁ := hx.1
  have l₂ := hy.1
  have l₃ := hu.1
  have l₄ := hv.1
  have l₅ := hw.1
  have l₆ := hz.1
  have vy := decreases (by omega : 0 ≤ x) (by omega : 0 ≤ y) (by omega : 0 ≤ v) xu e
  have zv := decreases (by omega : 0 ≤ u) (by omega : 0 ≤ v) (by omega : 0 ≤ z) uw f
  let a := u-x
  let b := w-u
  let c := y-v
  let d := v-z
  have ha : 0 < a := sub_pos.mpr xu
  have hb : 0 < b := sub_pos.mpr uw
  have hc : 0 < c := sub_pos.mpr vy
  have hd : 0 < d := sub_pos.mpr zv
  have det := determinant (x := x) (y := y) (a := a) (b := b) (c := c) (d := d)
    (by dsimp [a,c]; simpa using e.symm) (by dsimp [a,b,c,d]; simpa using f.symm)
  have left : 18*N ≤ 5*(2*x+2*y+a-c) := by dsimp [a,c]; omega
  have pos : 0 < (a+c)*((a+b)*b+(c+d)*d) := by positivity
  have dp : 0 < a*d-b*c := by
    by_contra! bad
    have h := mul_nonpos_of_nonneg_of_nonpos (by omega : 0 ≤ 2*x+2*y+a-c) bad
    omega
  have eParity : (x+y)%2 = (u+v)%2 := by rw [← parity x y,← parity u v,e]
  have fParity : (u+v)%2 = (w+z)%2 := by rw [← parity u v,← parity w z,f]
  have firstParity : a%2 = c%2 := by dsimp [a,c]; omega
  have secondParity : b%2 = d%2 := by dsimp [b,d]; omega
  have even : (a*d-b*c)%2 = 0 := by
    rw [Int.sub_emod,Int.mul_emod a d 2,Int.mul_emod b c 2,firstParity,secondParity,
      mul_comm (c%2) (d%2)]
    simp
  have d2 : 2 ≤ a*d-b*c := by omega
  have high := mul_le_mul_of_nonneg_left d2 (by omega : 0 ≤ 2*x+2*y+a-c)
  have r := rhs_bound (w:=D) ha hb hc hd (chord_balance hn hx hy hu hv xu vy e)
    (chord_balance hn hu hv hw hz uw zv f) (by dsimp [a,b,c,d]; omega)
  omega

theorem three {N x y u v w z : ℤ} (hn : 1000000 ≤ N)
    (hx : inBand N x) (hy : inBand N y) (hu : inBand N u) (hv : inBand N v)
    (hw : inBand N w) (hz : inBand N z)
    (xu : x < u) (uw : u < w)
    (e : x^2+y^2 = u^2+v^2) (f : u^2+v^2 = w^2+z^2)
    (short : w-z-(x-y) ≤ 380) : False := by
  exact three_at (by omega) (D:=380) (by norm_num <;> omega) hx hy hu hv hw hz xu uw e f short

section Counting
variable {α : Type*} {T : Finset α} {X Y : α → ℤ} {N k : ℤ}

private theorem strip_two {D : ℤ} (hn : 0< N) (radius : 905*D^3<51984*N) (bx : ∀ p ∈ T, inBand N (X p))
    (by' : ∀ p ∈ T, inBand N (Y p)) (norm : ∀ p ∈ T, X p^2+Y p^2=k)
    (inj : ∀ p ∈ T, ∀ q ∈ T, X p = X q → Y p = Y q → p = q)
    (span : ∀ p ∈ T, ∀ q ∈ T, X p-Y p-(X q-Y q) ≤ D) : T.card ≤ 2 := by
  classical
  have diff {p q : α} (hp : p ∈ T) (hq : q ∈ T) (ne : p ≠ q) : X p ≠ X q := by
    intro eq
    have equal := (norm p hp).trans (norm q hq).symm
    rw [eq] at equal
    have lowP := (by' p hp).1
    have lowQ := (by' q hq).1
    have same : Y p^2 = Y q^2 := by omega
    exact ne (inj p hp q hq eq ((sq_eq_sq₀ (by omega) (by omega)).mp same))
  have ban {p q r : α} (hp : p ∈ T) (hq : q ∈ T) (hr : r ∈ T)
      (pq : X p < X q) (qr : X q < X r) : False :=
    three_at hn radius (bx _ hp) (by' _ hp) (bx _ hq) (by' _ hq) (bx _ hr) (by' _ hr)
      pq qr ((norm p hp).trans (norm q hq).symm) ((norm q hq).trans (norm r hr).symm)
      (span r hr p hp)
  by_contra! many
  obtain ⟨p,q,r,hp,hq,hr,pq,pr,qr⟩ := two_lt_card_iff.mp many
  rcases lt_or_gt_of_ne (diff hp hq pq) with a|a <;>
    rcases lt_or_gt_of_ne (diff hp hr pr) with b|b <;>
    rcases lt_or_gt_of_ne (diff hq hr qr) with c|c
  · exact ban hp hq hr a c
  · exact ban hp hr hq b c
  · omega
  · exact ban hr hp hq b a
  · exact ban hq hp hr a b
  · omega
  · exact ban hq hr hp c b
  · exact ban hr hq hp c a

/-- Partition the integer x-y range into bins of 381 consecutive integers. -/
theorem arc_count_at (δ : ℕ) (choice : δ=91 ∨ δ=95 ∨ δ=89) (T : Finset α) (X Y : α → ℤ) (hn : 0< N) (radius : 905*(4*(δ:ℤ))^3<51984*N)
    (bx : ∀ p ∈ T, inBand N (X p)) (by' : ∀ p ∈ T, inBand N (Y p))
    (norm : ∀ p ∈ T, X p^2+Y p^2=k)
    (inj : ∀ p ∈ T, ∀ q ∈ T, X p = X q → Y p = Y q → p = q)
    (z : ℤ) (l : ℕ) (span : ∀ p ∈ T, z ≤ X p-Y p ∧ X p-Y p ≤ z+2*l) :
    δ*T.card ≤ 2*δ+l := by
  let g := fun p => (X p-Y p-z).toNat / (4*δ+1)
  let W := range (2*l/(4*δ+1)+1)
  have into (p : α) (hp : p ∈ T) : g p ∈ W := by
    have := span p hp
    apply mem_range.mpr
    dsimp [g]
    rcases choice with rfl | rfl | rfl <;> omega
  have cap (j : ℕ) (_ : j ∈ W) : (T.filter (fun p => g p=j)).card ≤ 2 := by
    apply strip_two (X := X) (Y := Y) (k := k) hn radius
    · exact fun p hp => bx p (mem_filter.mp hp).1
    · exact fun p hp => by' p (mem_filter.mp hp).1
    · exact fun p hp => norm p (mem_filter.mp hp).1
    · exact fun p hp q hq => inj p (mem_filter.mp hp).1 q (mem_filter.mp hq).1
    · intro p hp q hq
      obtain ⟨pt,pg⟩ := mem_filter.mp hp
      obtain ⟨qt,qg⟩ := mem_filter.mp hq
      have loP := span p pt
      have loQ := span q qt
      dsimp [g] at pg qg
      rcases choice with rfl | rfl | rfl <;> omega
  have bound := sum_le_sum cap
  rw [sum_card_fiberwise_eq_card_filter,filter_true_of_mem into,sum_const,smul_eq_mul] at bound
  change T.card ≤ (range (2*l/(4*δ+1)+1)).card*2 at bound
  rw [card_range] at bound
  rcases choice with rfl | rfl | rfl <;> omega

theorem arc_count (T : Finset α) (X Y : α → ℤ) (hn : 1000000 ≤ N)
    (bx : ∀ p ∈ T, inBand N (X p)) (by' : ∀ p ∈ T, inBand N (Y p))
    (norm : ∀ p ∈ T, X p^2+Y p^2=k)
    (inj : ∀ p ∈ T, ∀ q ∈ T, X p = X q → Y p = Y q → p = q)
    (z : ℤ) (l : ℕ) (span : ∀ p ∈ T, z ≤ X p-Y p ∧ X p-Y p ≤ z+2*l) :
    95*T.card ≤ 190+l := by
  exact arc_count_at 95 (Or.inr (Or.inl rfl)) T X Y (by omega) (by norm_num <;> omega)
    bx by' norm inj z l span
end Counting

section Board
open H2CornerCells
variable {N : ℕ}

private theorem flip_flip (left : Bool) (j : Fin (N+1)) : flip left (flip left j)=j := by
  cases left <;> simp [H2CornerCells.flip]

def rowLeg (i r : Fin (N+1)) : ℤ := (N:ℤ)-i-r.rev
def colLeg (left : Bool) (j c : Fin (N+1)) : ℤ := (N:ℤ)-columnDepth left j-flip left c

theorem both_legs (σ : Equiv.Perm (Fin (N+1))) (left : Bool)
    (d : Fin (N+1) × Fin (N+1)) (i : Fin (N+1)) :
    rowLeg i (toRows σ left d).1 = (N:ℤ)-i-d.1 ∧
    colLeg left (σ i) (σ (toRows σ left d).2) = (N:ℤ)-columnDepth left (σ i)-d.2 := by
  simp only [rowLeg,colLeg,toRows,Equiv.apply_symm_apply,Fin.rev_rev,flip_flip,and_self]

theorem legs_inj (σ : Equiv.Perm (Fin (N+1))) (left : Bool) (i : Fin (N+1))
    {p q : Fin (N+1) × Fin (N+1)} (x : rowLeg i p.1 = rowLeg i q.1)
    (y : colLeg left (σ i) (σ p.2) = colLeg left (σ i) (σ q.2)) : p=q := by
  unfold rowLeg at x
  unfold colLeg at y
  have a : p.1.rev = q.1.rev := Fin.ext (by omega)
  have b : flip left (σ p.2) = flip left (σ q.2) := Fin.ext (by omega)
  have r := congrArg Fin.rev a
  have c := congrArg (flip left) b
  rw [flip_flip,flip_flip] at c
  exact Prod.ext (by simpa only [Fin.rev_rev] using r) (σ.injective c)

/-- For the actual triangle and anchor, the only placement condition is the
upper bound on anchor depth plus the maximum candidate depth. -/
theorem cells_arc_at (δ : ℕ) (choice : δ=91 ∨ δ=95 ∨ δ=89) (σ : Equiv.Perm (Fin (N+1))) (left : Bool) (i : Fin (N+1))
    (h : ℕ) (k : ℤ) (hn : 0< N) (radius : 905*(4*(δ:ℤ))^3<51984*(N:ℤ))
    (window : 10*(i.val+columnDepth left (σ i)+(h-1)) ≤ N) :
    δ*((cells σ left h).filter (fun p => H2Bridge.view σ p i=k)).card ≤ 2*δ+(h-1) := by
  let T := (cells σ left h).filter (fun p => H2Bridge.view σ p i=k)
  let X := fun p : Fin (N+1) × Fin (N+1) => rowLeg i p.1
  let Y := fun p : Fin (N+1) × Fin (N+1) => colLeg left (σ i) (σ p.2)
  let base : ℤ := (columnDepth left (σ i):ℤ)-i-(h-1:ℕ)
  have data (p : Fin (N+1) × Fin (N+1)) (hp : p ∈ T) :
      inBand N (X p) ∧ inBand N (Y p) ∧ X p^2+Y p^2=k ∧
      base ≤ X p-Y p ∧ X p-Y p ≤ base+2*(h-1:ℕ) := by
    obtain ⟨pc,col⟩ := mem_filter.mp hp
    obtain ⟨d,hd,rfl⟩ := mem_image.mp (mem_filter.mp pc).1
    have small := (mem_filter.mp hd).2
    have legs := both_legs σ left d i
    dsimp [X,Y,base]
    rw [legs.1,legs.2]
    rw [view_offsets] at col
    unfold inBand
    exact ⟨⟨by omega,by omega⟩,⟨by omega,by omega⟩,col,by omega,by omega⟩
  exact arc_count_at δ choice T X Y (N := (N:ℤ)) (by exact_mod_cast hn) radius
    (fun p hp => (data p hp).1) (fun p hp => (data p hp).2.1)
    (fun p hp => (data p hp).2.2.1) (fun _ _ _ _ => legs_inj σ left i)
    base (h-1) (fun p hp => (data p hp).2.2.2)

theorem cells_arc (σ : Equiv.Perm (Fin (N+1))) (left : Bool) (i : Fin (N+1))
    (h : ℕ) (k : ℤ) (hn : 1000000 ≤ N)
    (window : 10*(i.val+columnDepth left (σ i)+(h-1)) ≤ N) :
    95*((cells σ left h).filter (fun p => H2Bridge.view σ p i=k)).card ≤ 190+(h-1) := by
  exact cells_arc_at 95 (Or.inr (Or.inl rfl)) σ left i h k (by omega) (by norm_num <;> omega) window

/-- The short-diagonal and arc estimates together bound the actual finite
color class throughout the small-radius part of the corner proof. -/
private theorem cells_diagonal (σ : Equiv.Perm (Fin (N+1))) (left : Bool)
    (i : Fin (N+1)) (h : ℕ) (k : ℤ) (u : ℝ)
    (hi : u<(N:ℝ))
    (depth : (i:ℝ)+columnDepth left (σ i)+(h-1:ℕ) ≤ 2*u)
    :
    (((cells σ left h).filter (fun p => H2Bridge.view σ p i=k)).card:ℝ) ≤ 2+u^2/(N-u) := by
  let T := (cells σ left h).filter (fun p => H2Bridge.view σ p i=k)
  let D := fun p : Fin (N+1) × Fin (N+1) =>
    (i.val + p.1.rev.val, columnDepth left (σ i) + (flip left (σ p.2)).val)
  let S := T.image D
  have count : S.card = T.card := by
    apply card_image_of_injective
    intro p q eq
    obtain ⟨a,b⟩ := Prod.mk.inj eq
    apply legs_inj σ left i
    · unfold rowLeg
      omega
    · unfold colLeg
      omega
  have info (z : ℕ × ℕ) (hz : z ∈ S) :
      ((N:ℤ)-z.1)^2+((N:ℤ)-z.2)^2=k ∧
      z.1+z.2 ≤ i.val+columnDepth left (σ i)+(h-1) := by
    obtain ⟨p,pt,rfl⟩ := mem_image.mp hz
    obtain ⟨pc,old⟩ := mem_filter.mp pt
    obtain ⟨d,hd,rfl⟩ := mem_image.mp (mem_filter.mp pc).1
    have small := (mem_filter.mp hd).2
    simp only [D,toRows,Fin.rev_rev,Equiv.apply_symm_apply,flip_flip,Nat.cast_add]
    rw [view_offsets] at old
    exact ⟨by linarith only [old],by omega⟩
  have result := H2UniformCorners.diagonal_multiplicity S N u hi k
    (fun z hz => (info z hz).1) (fun z hz => by
      have le : (z.1:ℝ)+z.2 ≤ (i:ℝ)+columnDepth left (σ i)+(h-1:ℕ) := by
        exact_mod_cast (info z hz).2
      exact le.trans depth)
  rwa [count] at result

theorem cells_small_multiplicity (σ : Equiv.Perm (Fin (N+1))) (left : Bool)
    (i : Fin (N+1)) (h : ℕ) (k : ℤ) (u : ℝ)
    (hn : 1000000 ≤ N) (hu : 220 ≤ u) (hi : u ≤ (N:ℝ)/20)
    (depth : (i:ℝ)+columnDepth left (σ i)+(h-1:ℕ) ≤ 2*u)
    (scale : ((h-1:ℕ):ℝ) ≤ 37*u/40) :
    (((cells σ left h).filter (fun p => H2Bridge.view σ p i=k)).card:ℝ) ≤ (u-10)/100 := by
  apply H2UniformCorners.small_multiplicity N u _ (by exact_mod_cast hn) hu
  · exact cells_diagonal σ left i h k u (by linarith) depth
  · intro _
    have bandR : (10:ℝ)*((i:ℝ)+columnDepth left (σ i)+(h-1:ℕ)) ≤ N := by linarith
    have band : 10*(i.val+columnDepth left (σ i)+(h-1)) ≤ N := by exact_mod_cast bandR
    have a := cells_arc_at 95 (Or.inr (Or.inl rfl)) σ left i h k (by omega) (by norm_num <;> omega) band
    have bound : 95*(((cells σ left h).filter (fun p => H2Bridge.view σ p i=k)).card:ℝ)
        ≤ 190+(h-1:ℕ) := by exact_mod_cast a
    linarith

theorem cells_small_multiplicity900 (σ : Equiv.Perm (Fin (N+1))) (left : Bool)
    (i : Fin (N+1)) (h : ℕ) (k : ℤ) (u : ℝ)
    (hn : 900000 ≤ N) (hu : 220 ≤ u) (hi : u ≤ (N:ℝ)/20)
    (depth : (i:ℝ)+columnDepth left (σ i)+(h-1:ℕ) ≤ 2*u)
    (scale : ((h-1:ℕ):ℝ) ≤ 37*u/40) :
    (((cells σ left h).filter (fun p => H2Bridge.view σ p i=k)).card:ℝ) ≤ (u-11)/96 := by
  apply H2CornerInequalities.small_multiplicity N u _ (by exact_mod_cast hn) hu
  · exact cells_diagonal σ left i h k u (by linarith) depth
  · intro _
    have bandR : (10:ℝ)*((i:ℝ)+columnDepth left (σ i)+(h-1:ℕ)) ≤ N := by linarith
    have band : 10*(i.val+columnDepth left (σ i)+(h-1)) ≤ N := by exact_mod_cast bandR
    have a := cells_arc_at 91 (Or.inl rfl) σ left i h k (by omega) (by norm_num <;> omega) band
    have bound : 91*(((cells σ left h).filter (fun p => H2Bridge.view σ p i=k)).card:ℝ)
        ≤ 182+(h-1:ℕ) := by exact_mod_cast a
    linarith

theorem cells_small_multiplicity790 (σ : Equiv.Perm (Fin (N+1))) (left : Bool)
    (i : Fin (N+1)) (h : ℕ) (k : ℤ) (u : ℝ)
    (hn : 790000 ≤ N) (hu : 220 ≤ u) (hi : u ≤ (N:ℝ)/20)
    (depth : (i:ℝ)+columnDepth left (σ i)+(h-1:ℕ) ≤ 2*u)
    (scale : ((h-1:ℕ):ℝ) ≤ 37*u/40) :
    (((cells σ left h).filter (fun p => H2Bridge.view σ p i=k)).card:ℝ) ≤ (64*u-980)/6000 := by
  apply H2CornerInequalities.small_multiplicity790 N u _ (by exact_mod_cast hn) hu
  · exact cells_diagonal σ left i h k u (by linarith) depth
  · intro _
    have bandR : (10:ℝ)*((i:ℝ)+columnDepth left (σ i)+(h-1:ℕ)) ≤ N := by linarith
    have band : 10*(i.val+columnDepth left (σ i)+(h-1)) ≤ N := by exact_mod_cast bandR
    have a := cells_arc_at 89 (Or.inr (Or.inr rfl)) σ left i h k (by omega) (by norm_num <;> omega) band
    have bound : 89*(((cells σ left h).filter (fun p => H2Bridge.view σ p i=k)).card:ℝ)
        ≤ 178+(h-1:ℕ) := by exact_mod_cast a
    linarith

end Board
end H2CornerArc
end

noncomputable section
namespace H2RankedCorners

open Finset H2CornerCells H2CornerAnchors

variable {N : ℕ}

theorem floor_between {x : ℝ} (positive : 0 ≤ x) {K : ℕ} (bound : x < (K:ℝ)) :
    ∃ k : ℕ, (k:ℝ) ≤ x ∧ x < (k:ℝ)+1 := by
  classical
  have existsN : ∃ n : ℕ, x < (n:ℝ) := ⟨K,bound⟩
  have above := Nat.find_spec existsN
  cases e : Nat.find existsN with
  | zero => rw [e] at above; simp at above; linarith
  | succ k =>
    refine ⟨k,?_,?_⟩
    · by_contra! h
      have m := Nat.find_min' existsN h
      omega
    · simpa [e] using above

theorem ceil_between {x : ℝ} (positive : 0 < x) {K : ℕ} (bound : x ≤ (K:ℝ)) :
    ∃ h : ℕ, x ≤ (h:ℝ) ∧ ((h-1:ℕ):ℝ) < x ∧ (h:ℝ) ≤ x+1 := by
  classical
  have existsN : ∃ n : ℕ, x ≤ (n:ℝ) := ⟨K,bound⟩
  have above := Nat.find_spec existsN
  cases e : Nat.find existsN with
  | zero => rw [e] at above; simp at above; linarith
  | succ k =>
    have lower : (k:ℝ) < x := by
      by_contra! h
      have m := Nat.find_min' existsN h
      omega
    exact ⟨k+1,by simpa [e] using above,by simpa using lower,by push_cast; linarith⟩

private theorem rev_coe (i : Fin (N+1)) : (i.rev:ℤ) = N-i := by
  have h : i.rev.val+i.val=N := by rw [Fin.val_rev]; have := i.isLt; omega
  omega

theorem coordinate_bounds (left : Bool) (i j : Fin (N+1))
    (upper : i < i.rev) (side : anchorSide left j) :
    2*(i:ℝ) ≤ N ∧ 2*(columnDepth left j:ℝ) ≤ N := by
  have h : i.val < i.rev.val := upper
  have r := rev_coe i
  have c := rev_coe j
  constructor
  · exact_mod_cast (show 2*(i:ℤ) ≤ N by omega)
  · cases left
    · change j.rev.val < j.val at side
      change 2*(j.rev.val:ℝ) ≤ N
      exact_mod_cast (show 2*(j.rev:ℤ) ≤ N by omega)
    · change j.val < j.rev.val at side
      change 2*(j.val:ℝ) ≤ N
      exact_mod_cast (show 2*(j:ℤ) ≤ N by omega)

private theorem weight_eq (σ : Equiv.Perm (Fin (N+1))) (left : Bool) (i : Fin (N+1)) :
    (weight σ i:ℝ) = (i:ℝ)*(N-i) + (columnDepth left (σ i):ℝ)*(N-columnDepth left (σ i)) := by
  have e : weight σ i = (i:ℤ)*(N-i) +
      (columnDepth left (σ i):ℤ)*(N-columnDepth left (σ i)) := by
    cases left <;> simp only [columnDepth,weight,Bool.false_eq_true,if_false,if_true,rev_coe] <;> ring
  exact_mod_cast e

/-- The rank bound on an actual corner anchor bounds its sum of depths. -/
theorem depth_of_rank (σ : Equiv.Perm (Fin (N+1))) (left : Bool) (i : Fin (N+1))
    (upper : i < i.rev) (side : anchorSide left (σ i)) {u : ℝ}
    (hn : 0 < (N:ℝ)) (rank : (weight σ i:ℝ) ≤ u*(N-u)) :
    (i:ℝ)+columnDepth left (σ i) ≤ u := by
  obtain ⟨a,b⟩ := coordinate_bounds left i (σ i) upper side
  let x : ℝ := i
  let y : ℝ := columnDepth left (σ i)
  have xp : 0 ≤ x := Nat.cast_nonneg _
  have yp : 0 ≤ y := Nat.cast_nonneg _
  change 2*x ≤ N at a
  change 2*y ≤ N at b
  rw [weight_eq σ left i] at rank
  change x*(N-x)+y*(N-y) ≤ u*(N-u) at rank
  change x+y ≤ u
  have mid : 2*(x+y) ≤ N := by
    by_contra! h
    nlinarith only [mul_pos hn (sub_pos.mpr h),mul_nonneg xp (sub_nonneg.mpr a),
      mul_nonneg yp (sub_nonneg.mpr b),rank,sq_nonneg ((N:ℝ)-2*u)]
  by_contra! fail
  have sep : 0 < (N:ℝ)-(x+y)-u := by linarith
  nlinarith only [mul_pos (sub_pos.mpr fail) sep, mul_nonneg xp yp,rank]

/-- For h=ceil(s), every depth actually occurring in the triangular set is
strictly below s. This strictness survives the integer rank cutoff. -/
theorem height_of_rank (σ : Equiv.Perm (Fin (N+1))) (left : Bool) (i : Fin (N+1))
    {u s : ℝ} {t : ℤ} {h : ℕ} (hn : 0 < (N:ℝ))
    (rank : weight σ i ≤ t) (threshold : (t:ℝ) = u*(N-u))
    (depth : (i:ℝ)+columnDepth left (σ i) ≤ u)
    (scale : (N:ℝ)*s ≤ N*u-3*u^2/2) (rounding : ((h-1:ℕ):ℝ) < s) :
    cornerCost σ left i + 2*(N:ℤ)*(h-1:ℕ) < 4*t := by
  rw [cornerCost_weight]
  have rank' : (weight σ i:ℝ) ≤ t := by exact_mod_cast rank
  have z := mul_le_mul_of_nonneg_left depth hn.le
  have r := mul_lt_mul_of_pos_left rounding hn
  have e : (N:ℝ)*(i+columnDepth left (σ i))+(weight σ i:ℝ)+2*N*(h-1:ℕ) < 4*(t:ℝ) := by
    nlinarith only [z,r,scale,rank',threshold]
  exact_mod_cast e


private theorem opposite_row (σ : Equiv.Perm (Fin (N+1))) (r j : Fin (N+1))
    (upper : r < r.rev) {u : ℝ} {t : ℤ} (hi : 4*u ≤ N)
    (threshold : (t:ℝ) = u*(N-u)) (far : 2*(N:ℤ)^2-4*t < edge σ r j) :
    (j.rev:ℝ) < 2*u := by
  have revR : (r.rev:ℝ) = N-r := by exact_mod_cast rev_coe r
  have revJ : (j.rev:ℝ) = N-j := by exact_mod_cast rev_coe j
  have rle : (r:ℝ) ≤ r.rev := by exact_mod_cast (show r.val ≤ r.rev.val from upper.le)
  have rn : 0 ≤ (r:ℝ) := Nat.cast_nonneg _
  have jn : 0 ≤ (j:ℝ) := Nat.cast_nonneg _
  have pc (a : Fin (N+1)) : (σ a:ℝ) ≤ N := by
    exact_mod_cast (show (σ a).val ≤ N from Nat.le_of_lt_succ (σ a).isLt)
  have p0 (a : Fin (N+1)) : 0 ≤ (σ a:ℝ) := Nat.cast_nonneg _
  have bound : 2*(N:ℝ)^2-4*(t:ℝ) < ((r:ℝ)-j)^2+((σ r:ℝ)-σ j)^2 := by
    unfold edge at far
    exact_mod_cast far
  by_contra! fail
  have h₁ : 0 ≤ (N:ℝ)-2*u-((r:ℝ)-j) := by linarith
  have h₂ : 0 ≤ (N:ℝ)-2*u+((r:ℝ)-j) := by linarith
  have h₃ : 0 ≤ (N:ℝ)-((σ r:ℝ)-σ j) := by linarith [pc r,p0 j]
  have h₄ : 0 ≤ (N:ℝ)+((σ r:ℝ)-σ j) := by linarith [pc j,p0 r]
  nlinarith only [mul_nonneg h₁ h₂,mul_nonneg h₃ h₄,bound,threshold]

/-- The opposite row of every sufficiently long edge lies in a single
boundary strip after choosing the rare upper representative. -/
theorem local_colors (σ : Equiv.Perm (Fin (N+1)))
    (hs : Fin.revPerm * σ * Fin.revPerm = σ) {t : ℤ} {u : ℝ}
    (pos : 0 ≤ u) (hi : 4*u ≤ N) (threshold : (t:ℝ) = u*(N-u))
    (few : (below σ t).card ≤ 8) : ((highColors σ t).card:ℝ) ≤ 8*(2*u+1) := by
  have cap : 2*t ≤ (N:ℤ)^2 := by
    have e : 2*(t:ℝ) ≤ (N:ℝ)^2 := by nlinarith only [threshold,sq_nonneg ((N:ℝ)-u),sq_nonneg u]
    exact_mod_cast e
  let C := fun r : Fin (N+1) => (farPartners σ r t).image (edge σ r)
  have sub : highColors σ t ⊆ (below σ t).biUnion C := by
    intro c hc
    obtain ⟨⟨i,j⟩,hij,rfl⟩ := mem_image.mp hc
    have far := (mem_filter.mp hij).2.2
    obtain ⟨r,hr,w,eq⟩ := edge_from_rare σ hs cap i j far
    exact mem_biUnion.mpr ⟨r,hr,mem_image.mpr ⟨w,mem_filter.mpr ⟨mem_univ _,by rwa [eq]⟩,eq⟩⟩
  obtain ⟨k,klow,khigh⟩ := floor_between (show 0≤2*u by linarith)
    (K := N+1) (by push_cast; linarith)
  let m := k+1
  have one (r : Fin (N+1)) (hr : r ∈ below σ t) : (C r).card ≤ m := by
    apply card_image_le.trans
    rw [← card_range m]
    apply card_le_card_of_injOn (fun j : Fin (N+1) => j.rev.val)
    · intro j hj
      have e := opposite_row σ r j (mem_filter.mp (mem_filter.mp hr).1).2 hi threshold (mem_filter.mp hj).2
      apply mem_range.mpr
      have v : (j.rev.val:ℝ) < (k+1:ℕ) := by push_cast; linarith
      exact_mod_cast v
    · intro i _ j _ h
      simpa using congrArg Fin.rev (Fin.ext h : i.rev=j.rev)
  have count : (highColors σ t).card ≤ 8*m := calc
    _ ≤ ((below σ t).biUnion C).card := card_le_card sub
    _ ≤ ∑ r ∈ below σ t, (C r).card := card_biUnion_le
    _ ≤ ∑ _r ∈ below σ t, m := sum_le_sum one
    _ = (below σ t).card*m := by simp
    _ ≤ 8*m := Nat.mul_le_mul_right _ few
  have realCount : ((highColors σ t).card:ℝ) ≤ 8*(m:ℝ) := by exact_mod_cast count
  have fm : (m:ℝ) ≤ 2*u+1 := by
    dsimp [m]
    push_cast
    linarith
  linarith


/-- A full improving-swap certificate on a board in the small-radius
branch of the ninth-weight split. No old-color or circle estimate remains
as an assumption in this branch. -/
theorem small_rank_certificate (σ : Equiv.Perm (Fin (N+1)))
    (hs : Fin.revPerm * σ * Fin.revPerm = σ) (hn : 790000 ≤ N)
    {u : ℝ} {t : ℤ} (hu : 220 ≤ u) (hi : u ≤ (N:ℝ)/20)
    (threshold : (t:ℝ) = u*(N-u)) (few : (below σ t).card ≤ 8)
    (A : Finset (Fin (N+1))) (five : A.card=5)
    (members : ∀ i ∈ A, i < i.rev ∧ weight σ i ≤ t)
    (side : (∀ i ∈ A, σ i < (σ i).rev) ∨ (∀ i ∈ A, (σ i).rev < σ i)) :
    H2Bridge.certificate σ := by
  obtain ⟨left,sides⟩ := common_side σ A side
  have big : (790000:ℝ) ≤ N := by exact_mod_cast hn
  have np : 0 < (N:ℝ) := by linarith
  let s := 37*u/40
  have sp : 0 < s := by dsimp [s]; linarith
  obtain ⟨h,hlo,hstrict,hhi⟩ := ceil_between sp (K := N) (by dsimp [s]; linarith)
  obtain ⟨B,blo,bhi⟩ := floor_between (show 0 ≤ (64*u-980)/6000 by linarith)
    (K := N) (by linarith)
  have fits : 2*h ≤ N+1 := by
    have le : 2*(h:ℝ) ≤ (N:ℝ)+1 := by dsimp [s] at hhi; linarith
    exact_mod_cast le
  have depth (i) (hiA : i ∈ A) : (i:ℝ)+columnDepth left (σ i) ≤ u := by
    apply depth_of_rank σ left i (members i hiA).1 (sides i hiA) np
    rw [← threshold]
    exact_mod_cast (members i hiA).2
  apply five_high_certificate σ hs left h fits A five
    (fun i hA => ⟨(members i hA).1,sides i hA⟩) t B s sp.le hlo hhi
  · intro i hiA
    apply height_of_rank σ left i np (members i hiA).2 threshold (depth i hiA)
      (H2UniformCorners.small_radius N u (by linarith) hi) hstrict
  · intro i hiA c _
    have e := H2CornerArc.cells_small_multiplicity790 σ left i h c u hn hu hi
      (by have := depth i hiA; dsimp [s] at hstrict; linarith) hstrict.le
    have lt : (((cells σ left h).filter (fun p => H2Bridge.view σ p i = c)).card:ℝ) <
        (B+1:ℕ) := by push_cast; linarith
    exact Nat.le_of_lt_succ (by exact_mod_cast lt)
  · have old := local_colors σ hs (by linarith : 0 ≤ u) (by linarith) threshold few
    have p := mul_le_mul_of_nonneg_right old (Nat.cast_nonneg (α := ℝ) B)
    have q := mul_le_mul_of_nonneg_left blo (show 0 ≤ 8*(2*u+1) by linarith)
    dsimp [s]
    nlinarith only [p,q,hu,sq_nonneg (u-220)]


/-- Produce the actual ninth-order cutoff and a legal four-gain swap
whenever that cutoff belongs to the stated radius range. -/
theorem ninth_rank_swap (σ : Equiv.Perm (Fin (N+1)))
    (hs : Fin.revPerm * σ * Fin.revPerm = σ) (hn : 790000 ≤ N) :
    ∃ (t : ℤ) (R : Finset (Fin (N+1))), R.card=9 ∧
      R ⊆ (upper N).filter (fun i => weight σ i ≤ t) ∧ (below σ t).card ≤ 8 ∧
      (∀ u : ℝ, 220 ≤ u → u ≤ (N:ℝ)/20 → (t:ℝ) = u*(N-u) →
        ∃ x y : Fin (N+1), x ≠ y ∧
          (∀ i : Fin (N+1), (i=x ∨ i=y) → ¬(i.rev=x ∨ i.rev=y)) ∧
          4 ≤ (H2Bridge.colors (σ * Equiv.swap x y) \ H2Bridge.colors σ).card) := by
  obtain ⟨t,R,A,size,_,bound,_,five,few,_,members,side,_⟩ := five_anchors σ hs (by omega)
  refine ⟨t,R,size,bound,few,?_⟩
  intro u hu hi threshold
  exact H2Bridge.certified_swap σ (small_rank_certificate σ hs hn hu hi threshold few A five members side)

end H2RankedCorners
end

noncomputable section
namespace H2WideCorners
open Finset H2CornerCells H2CornerAnchors H2CornerArc H2RankedCorners

variable {N : ℕ}

/-- Inject each cell of a fixed color into the ordered positive integer
representations of its squared radius. Opposite strict quadrants fix the signs. -/
private theorem circle_le (σ : Equiv.Perm (Fin (N+1))) (left : Bool)
    (i : Fin (N+1)) (upper : i < i.rev) (side : anchorSide left (σ i))
    {h : ℕ} (fits : 2*h ≤ N+1) (c : ℤ) (B : ℝ) (nonneg : 0≤ B)
    (radius : ∀ m : ℕ, 0 < m → (m : ℝ) ≤ 2*(N : ℝ)^2 → ((H2PrimitiveRoots.positive m).card : ℝ) ≤ B) :
    (((cells σ left h).filter (fun p => H2Bridge.view σ p i=c)).card:ℝ) ≤ B := by
  let T := (cells σ left h).filter (fun p => H2Bridge.view σ p i=c)
  let X (p : Fin (N+1) × Fin (N+1)) := rowLeg i p.1
  let Y (p : Fin (N+1) × Fin (N+1)) := colLeg left (σ i) (σ p.2)
  have a := coordinate_bounds left i (σ i) upper side
  have ai : 2*i.val ≤ N := by exact_mod_cast a.1
  have aj : 2*columnDepth left (σ i) ≤ N := by exact_mod_cast a.2
  have data (p) (hp : p∈T) : 0< X p ∧ X p≤ N ∧ 0< Y p ∧ Y p≤ N ∧ X p^2+Y p^2=c := by
    obtain ⟨pc,col⟩ := mem_filter.mp hp
    obtain ⟨d,hd,rfl⟩ := mem_image.mp (mem_filter.mp pc).1
    have short := (mem_filter.mp hd).2
    have legs := both_legs σ left d i
    dsimp [X,Y]
    rw [legs.1,legs.2]
    rw [view_offsets] at col
    exact ⟨by omega,by omega,by omega,by omega,col⟩
  by_cases empty : T.Nonempty
  · obtain ⟨j,hj⟩ := empty
    obtain ⟨xp,xn,yp,yn,eq⟩ := data j hj
    have cp : 0< c := by nlinarith only [eq,pow_pos xp 2,sq_nonneg (Y j)]
    have cap : c ≤ 2*(N:ℤ)^2 := by
      nlinarith only [eq,pow_le_pow_left₀ xp.le xn 2,pow_le_pow_left₀ yp.le yn 2]
    let m := c.toNat
    have norm : (m:ℤ)=c := Int.toNat_of_nonneg cp.le
    have mm : 0 < m := by omega
    have rep (p) (hp : p∈T) : ((X p).toNat,(Y p).toNat) ∈ H2PrimitiveRoots.positive m := by
      obtain ⟨a,_,b,_,e⟩ := data p hp
      have a' := Int.toNat_of_nonneg a.le
      have b' := Int.toNat_of_nonneg b.le
      have rn : (X p).toNat^2+(Y p).toNat^2=m := by
        have rr : (((X p).toNat:ℤ)^2+((Y p).toNat:ℤ)^2)=(m:ℤ) := by rwa [a',b',norm]
        exact_mod_cast rr
      have ap : 0<(X p).toNat := by omega
      have bp : 0<(Y p).toNat := by omega
      have xa := Nat.le_mul_of_pos_right (X p).toNat ap
      have ya := Nat.le_mul_of_pos_right (Y p).toNat bp
      apply mem_filter.mpr
      exact ⟨mem_product.mpr ⟨mem_range.mpr (by nlinarith),mem_range.mpr (by nlinarith)⟩,ap,bp,rn⟩
    have inject : T.card ≤ (H2PrimitiveRoots.positive m).card := by
      apply card_le_card_of_injOn (fun p => ((X p).toNat,(Y p).toNat)) rep
      intro p hp q hq e
      obtain ⟨ex,ey⟩ := Prod.mk.inj e
      obtain ⟨px,_,py,_,_⟩ := data p hp
      obtain ⟨qx,_,qy,_,_⟩ := data q hq
      exact legs_inj σ left i (show X p=X q by omega) (show Y p=Y q by omega)
    have realInj : (T.card:ℝ) ≤ (H2PrimitiveRoots.positive m).card := by exact_mod_cast inject
    have cap' : (m:ℤ) ≤ 2*(N:ℤ)^2 := by rwa [norm]
    have realCap : (m:ℝ) ≤ 2*(N:ℝ)^2 := by exact_mod_cast cap'
    exact realInj.trans (radius m mm realCap)
  · change (T.card:ℝ) ≤ _
    rw [not_nonempty_iff_eq_empty.mp empty]
    simp only [card_empty,Nat.cast_zero]
    exact nonneg

theorem circle (σ : Equiv.Perm (Fin (N+1))) (left : Bool)
    (i : Fin (N+1)) (upper : i < i.rev) (side : anchorSide left (σ i))
    {h : ℕ} (fits : 2*h ≤ N+1) (c : ℤ) (big : 1000000 ≤ N) :
    (((cells σ left h).filter (fun p => H2Bridge.view σ p i=c)).card:ℝ) ≤ 460*N/1000000 := by
  exact circle_le σ left i upper side fits c _ (by positivity)
    (fun m hm cap => (H2Bounds.sixth_power_bound N _ (by exact_mod_cast big)
      ((H2CircleBound.radius_bound m hm).trans (mul_le_mul_of_nonneg_left cap (by norm_num)))).le)

theorem circle900 (σ : Equiv.Perm (Fin (N+1))) (left : Bool)
    (i : Fin (N+1)) (upper : i < i.rev) (side : anchorSide left (σ i))
    {h : ℕ} (fits : 2*h ≤ N+1) (c : ℤ) (big : 900000 ≤ N) :
    (((cells σ left h).filter (fun p => H2Bridge.view σ p i=c)).card:ℝ) ≤ 492*N/1000000 := by
  exact circle_le σ left i upper side fits c _ (by positivity)
    (fun m hm cap => (H2CornerInequalities.sixth_power_bound N _ (by exact_mod_cast big)
      ((H2CircleBound.radius_bound m hm).trans (mul_le_mul_of_nonneg_left cap (by norm_num)))).le)

theorem circle790 (σ : Equiv.Perm (Fin (N+1))) (left : Bool)
    (i : Fin (N+1)) (upper : i < i.rev) (side : anchorSide left (σ i))
    {h : ℕ} (fits : 2*h ≤ N+1) (c : ℤ) (big : 790000 ≤ N) :
    (((cells σ left h).filter (fun p => H2Bridge.view σ p i=c)).card:ℝ) ≤ 492*N/1000000 := by
  by_cases higher : 900000 ≤ N
  · exact circle900 σ left i upper side fits c higher
  apply circle_le σ left i upper side fits c _ (by positivity)
  intro m hm cap
  have leN : (N:ℝ) ≤ 1000000 := by exact_mod_cast (show N≤1000000 by omega)
  have sq := pow_le_pow_left₀ (Nat.cast_nonneg N : (0:ℝ)≤ N) leN 2
  have limit : (m:ℝ) ≤ 2000000000000 := by linarith only [cap,sq]
  have bound := H2FiniteCircle.representations hm (by exact_mod_cast limit)
  have realBound : ((H2PrimitiveRoots.positive m).card:ℝ) ≤ 384 := by exact_mod_cast bound
  have lower : (790000:ℝ) ≤ N := by exact_mod_cast big
  linarith


private theorem at_scale (σ : Equiv.Perm (Fin (N+1)))
    (hs : Fin.revPerm * σ * Fin.revPerm = σ) (big : 790000 ≤ N)
    (A : Finset (Fin (N+1))) (five : A.card=5) (left : Bool)
    (anchors : ∀ i ∈ A, i < i.rev ∧ anchorSide left (σ i))
    (t : ℤ) (s : ℝ) (sp : 0 < s) (fits : 2*(s+1) ≤ (N:ℝ)+1)
    (height : ∀ i∈A, ∀ h : ℕ, ((h-1:ℕ):ℝ) < s →
      cornerCost σ left i + 2*(N:ℤ)*(h-1:ℕ) < 4*t)
    (old : ((highColors σ t).card:ℝ) ≤ 40*s-N+520) : H2Bridge.certificate σ := by
  have bn : (790000:ℝ) ≤ N := by exact_mod_cast big
  obtain ⟨h,lo,strict,hi⟩ := ceil_between sp (K:=N) (by linarith)
  obtain ⟨B,bl,bh⟩ := floor_between (show 0 ≤ 492*(N:ℝ)/1000000 by positivity)
    (K:=N) (by linarith)
  have fit : 2*h ≤ N+1 := by exact_mod_cast (show 2*(h:ℝ) ≤ (N:ℝ)+1 by linarith)
  apply five_high_certificate σ hs left h fit A five anchors t B s sp.le lo hi
    (fun i hi => height i hi h strict)
  · intro i hi c _
    have count := circle790 σ left i (anchors i hi).1 (anchors i hi).2 fit c big
    have lt : (((cells σ left h).filter (fun p => H2Bridge.view σ p i=c)).card:ℝ) < (B+1:ℕ) := by
      push_cast; linarith
    exact Nat.le_of_lt_succ (by exact_mod_cast lt)
  · exact H2CornerInequalities.large_budget N s _ B bn (by positivity) old bl

/-- A moderately wide corner uses the affine radius between N/20 and N/6.
For larger u, a triangle of width N/8 and the global old-color bound suffice. -/
theorem wide_rank (σ : Equiv.Perm (Fin (N+1)))
    (hs : Fin.revPerm * σ * Fin.revPerm = σ) (big : 790000 ≤ N)
    {u : ℝ} {t : ℤ} (lo : (N:ℝ)/20 ≤ u) (hi : u ≤ (N:ℝ)/2)
    (threshold : (t:ℝ)=u*(N-u)) (few : (below σ t).card ≤ 8)
    (A : Finset (Fin (N+1))) (five : A.card=5)
    (members : ∀ i ∈ A, i < i.rev ∧ weight σ i ≤ t)
    (side : (∀ i∈A, σ i<(σ i).rev) ∨ (∀ i∈A, (σ i).rev<σ i))
    (globalOld : (highColors σ t).card ≤ 4*N+520) : H2Bridge.certificate σ := by
  have bn : (790000:ℝ) ≤ N := by exact_mod_cast big
  have np : 0 < (N:ℝ) := by linarith
  obtain ⟨left,sides⟩ := common_side σ A side
  have members' : ∀ i ∈ A, i < i.rev ∧ anchorSide left (σ i) :=
    fun i h => ⟨(members i h).1,sides i h⟩
  have depth (i) (h : i∈A) : (i:ℝ)+columnDepth left (σ i) ≤ u := by
    apply depth_of_rank σ left i (members i h).1 (sides i h) np
    rw [← threshold]
    exact_mod_cast (members i h).2
  by_cases mid : u ≤ (N:ℝ)/6
  · let s := (N:ℝ)/80+27*u/40
    apply at_scale σ hs big A five left members' t s (by dsimp [s]; linarith) (by dsimp [s]; linarith)
    · intro i h k strict
      exact height_of_rank σ left i np (members i h).2 threshold (depth i h)
        (H2UniformCorners.middle_radius N u lo mid) strict
    · exact (local_colors σ hs (by linarith) (by linarith) threshold few).trans
        (H2UniformCorners.middle_old_colors N u np.le lo)
  · apply at_scale σ hs big A five left members' t ((N:ℝ)/8) (by linarith) (by linarith)
    · intro i h k strict
      apply height_of_rank σ left i np (members i h).2 threshold (depth i h) _ strict
      have gap := H2Bounds.gap N u (by linarith) hi
      nlinarith only [gap]
    · have old : ((highColors σ t).card:ℝ) ≤ 4*N+520 := by exact_mod_cast globalOld
      linarith

/-- Above the quadratic threshold, corner cost is at most three times
the anchor weight, and radius N/8 fits the remaining height. -/
theorem above_quarter (σ : Equiv.Perm (Fin (N+1)))
    (hs : Fin.revPerm * σ * Fin.revPerm = σ) (big : 790000 ≤ N)
    {t : ℤ} (large : (N:ℤ)^2 ≤ 4*t) (A : Finset (Fin (N+1))) (five : A.card=5)
    (members : ∀ i ∈ A, i < i.rev ∧ weight σ i ≤ t)
    (side : (∀ i∈A, σ i<(σ i).rev) ∨ (∀ i∈A, (σ i).rev<σ i))
    (globalOld : (highColors σ t).card ≤ 4*N+520) : H2Bridge.certificate σ := by
  have bn : (790000:ℝ) ≤ N := by exact_mod_cast big
  obtain ⟨left,sides⟩ := common_side σ A side
  apply at_scale σ hs big A five left (fun i h => ⟨(members i h).1,sides i h⟩) t
    ((N:ℝ)/8) (by linarith) (by linarith)
  · intro i hi h strict
    obtain ⟨bx,by'⟩ := coordinate_bounds left i (σ i) (members i hi).1 (sides i hi)
    have bx' : 2*(i:ℤ) ≤ N := by exact_mod_cast bx
    have by'' : 2*(columnDepth left (σ i):ℤ) ≤ N := by exact_mod_cast by'
    have nonx := mul_nonneg (Int.natCast_nonneg i.val) (sub_nonneg.mpr bx')
    have nony := mul_nonneg (Int.natCast_nonneg (columnDepth left (σ i))) (sub_nonneg.mpr by'')
    have eq := cornerCost_weight σ left i
    have height := eq
    unfold cornerCost at eq
    have d : cornerCost σ left i ≤ 3*weight σ i := by nlinarith only [eq,height,nonx,nony]
    have less : 8*((h-1:ℕ):ℤ) < N := by exact_mod_cast (show 8*((h-1:ℕ):ℝ) < N by linarith)
    have prod := mul_lt_mul_of_pos_left less (show 0<(N:ℤ) by omega)
    nlinarith only [d,(members i hi).2,large,prod]
  · have old : ((highColors σ t).card:ℝ) ≤ 4*N+520 := by exact_mod_cast globalOld
    linarith

end H2WideCorners
end

noncomputable section
/-! Small ninth-weight corners on a half-turn invariant rook board. -/
namespace H2SparseCorners
open Finset H2CornerCells H2CornerAnchors

variable {N : ℕ}

/-- A color seen within total deficit 2600 admits no representation with
a larger total deficit anywhere in the board square. -/
theorem other_sum_le {N a b x y : ℤ} (hn : 900000 ≤ N)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (short : a+b ≤ 2600)
    (hx : 0 ≤ x) (hy : 0 ≤ y) (xn : x ≤ N) (yn : y ≤ N)
    (eq : (N-a)^2+(N-b)^2 = (N-x)^2+(N-y)^2) : x+y ≤ a+b := by
  have eN : x+y ≤ N := by
    by_contra! bad
    have c := mul_nonneg (show 0 ≤ N-x by omega) (show 0 ≤ N-y by omega)
    have d := mul_nonneg (show 0 ≤ x+y-N by omega) (show 0 ≤ 3*N-x-y by omega)
    have p := mul_pos (show 0 < N by omega) (show 0 < N-2*(a+b) by omega)
    nlinarith only [c,d,p,eq,sq_nonneg a,sq_nonneg b]
  have band : 4*N*((x+y)-(a+b)) ≤ 2*(x+y)^2-(a+b)^2 := by
    nlinarith only [eq,mul_nonneg hx hy,sq_nonneg (a-b)]
  have bandR : 4*(N:ℝ)*(((x+y:ℤ):ℝ)-((a+b:ℤ):ℝ)) ≤
      2*((x+y:ℤ):ℝ)^2-((a+b:ℤ):ℝ)^2 := by exact_mod_cast band
  have sep := H2CornerInequalities.one_sum (N:ℝ) ((a+b:ℤ):ℝ) ((x+y:ℤ):ℝ)
    (by exact_mod_cast hn) (by exact_mod_cast (show 0 ≤ a+b by omega))
    (by exact_mod_cast short) (by exact_mod_cast eN) (by linarith only [bandR])
  have lt : x+y-(a+b) < 2 := by exact_mod_cast sep
  have parity := congrArg (fun z : ℤ => z%2) eq
  change ((N-a)^2+(N-b)^2)%2 = ((N-x)^2+(N-y)^2)%2 at parity
  rw [H2UniformCorners.deficit_sum_parity,H2UniformCorners.deficit_sum_parity] at parity
  omega

theorem other_sum_le790 {N a b x y : ℤ} (hn : 790000 ≤ N)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (short : a+b ≤ 2500)
    (hx : 0 ≤ x) (hy : 0 ≤ y) (xn : x ≤ N) (yn : y ≤ N)
    (eq : (N-a)^2+(N-b)^2 = (N-x)^2+(N-y)^2) : x+y ≤ a+b := by
  have eN : x+y ≤ N := by
    by_contra! bad
    have c := mul_nonneg (show 0 ≤ N-x by omega) (show 0 ≤ N-y by omega)
    have d := mul_nonneg (show 0 ≤ x+y-N by omega) (show 0 ≤ 3*N-x-y by omega)
    have p := mul_pos (show 0 < N by omega) (show 0 < N-2*(a+b) by omega)
    nlinarith only [c,d,p,eq,sq_nonneg a,sq_nonneg b]
  have band : 4*N*((x+y)-(a+b)) ≤ 2*(x+y)^2-(a+b)^2 := by
    nlinarith only [eq,mul_nonneg hx hy,sq_nonneg (a-b)]
  have bandR : 4*(N:ℝ)*(((x+y:ℤ):ℝ)-((a+b:ℤ):ℝ)) ≤
      2*((x+y:ℤ):ℝ)^2-((a+b:ℤ):ℝ)^2 := by exact_mod_cast band
  have sep := H2CornerInequalities.one_sum790 (N:ℝ) ((a+b:ℤ):ℝ) ((x+y:ℤ):ℝ)
    (by exact_mod_cast hn) (by exact_mod_cast (show 0 ≤ a+b by omega))
    (by exact_mod_cast short) (by exact_mod_cast eN) (by linarith only [bandR])
  have lt : x+y-(a+b) < 2 := by exact_mod_cast sep
  have parity := congrArg (fun z : ℤ => z%2) eq
  change ((N-a)^2+(N-b)^2)%2 = ((N-x)^2+(N-y)^2)%2 at parity
  rw [H2UniformCorners.deficit_sum_parity,H2UniformCorners.deficit_sum_parity] at parity
  omega

private def deficits (σ : Equiv.Perm (Fin (N+1))) (left : Bool) (i : Fin (N+1))
    (p : Fin (N+1) × Fin (N+1)) : ℕ × ℕ :=
  (i.val+p.1.rev.val, columnDepth left (σ i)+(flip left (σ p.2)).val)

private theorem cell_data (σ : Equiv.Perm (Fin (N+1))) (left : Bool) (i : Fin (N+1))
    {h : ℕ} {p : Fin (N+1) × Fin (N+1)} (hp : p ∈ cells σ left h) :
    let z := deficits σ left i p
    ((N:ℤ)-z.1)^2+((N:ℤ)-z.2)^2 = H2Bridge.view σ p i ∧
      z.1+z.2 ≤ i.val+columnDepth left (σ i)+(h-1) := by
  obtain ⟨d,hd,rfl⟩ := mem_image.mp (mem_filter.mp hp).1
  have small := (mem_filter.mp hd).2
  have inv (j : Fin (N+1)) : flip left (flip left j) = j := by
    cases left <;> simp [H2CornerCells.flip]
  simp only [deficits,toRows,Fin.rev_rev,Equiv.apply_symm_apply,inv,Nat.cast_add]
  rw [show H2Bridge.view σ (d.1.rev,σ.symm (flip left d.2)) i =
    H2Bridge.view σ (toRows σ left d) i from rfl, view_offsets]
  exact ⟨by ring,by omega⟩

/-- A single anchor sees each color at most twice in the actual exchange
cells when all the candidate deficits sum to at most 2600. -/
theorem circle_two (σ : Equiv.Perm (Fin (N+1))) (left : Bool) (i : Fin (N+1))
    (h : ℕ) (c : ℤ) (hn : 900000 ≤ N)
    (depth : i.val+columnDepth left (σ i)+(h-1) ≤ 2600) :
    ((cells σ left h).filter (fun p => H2Bridge.view σ p i=c)).card ≤ 2 := by
  let T := (cells σ left h).filter (fun p => H2Bridge.view σ p i=c)
  let S := T.image (deficits σ left i)
  have count : S.card=T.card := by
    apply card_image_of_injective
    intro p q eq
    obtain ⟨a,b⟩ := Prod.mk.inj eq
    apply H2CornerArc.legs_inj σ left i
    · unfold H2CornerArc.rowLeg
      omega
    · unfold H2CornerArc.colLeg
      omega
  have data (z : ℕ × ℕ) (hz : z ∈ S) :
      ((N:ℤ)-z.1)^2+((N:ℤ)-z.2)^2=c ∧ z.1+z.2 ≤ 2600 := by
    obtain ⟨p,hp,rfl⟩ := mem_image.mp hz
    obtain ⟨pc,col⟩ := mem_filter.mp hp
    have e := cell_data σ left i pc
    exact ⟨e.1.trans col,e.2.trans depth⟩
  have compare {p q : ℕ × ℕ} (hp : p ∈ S) (hq : q ∈ S) : q.1+q.2 ≤ p.1+p.2 := by
    have a := data p hp
    have b := data q hq
    have upper : (q.1:ℤ) ≤ N ∧ (q.2:ℤ) ≤ N := by omega
    have e := other_sum_le (by exact_mod_cast hn) (Int.natCast_nonneg p.1)
      (Int.natCast_nonneg p.2) (by exact_mod_cast a.2) (Int.natCast_nonneg q.1)
      (Int.natCast_nonneg q.2) upper.1 upper.2 (a.1.trans b.1.symm)
    exact_mod_cast e
  change T.card ≤ 2
  rw [← count]
  rcases S.eq_empty_or_nonempty with empty | ⟨p,hp⟩
  · simp [empty]
  · have e := H2UniformCorners.circle_points S N (p.1+p.2) (p.1+p.2) c
        (fun q hq => ⟨compare hq hp,compare hp hq⟩) (fun q hq => (data q hq).1)
    simpa using e

theorem circle_two790 (σ : Equiv.Perm (Fin (N+1))) (left : Bool) (i : Fin (N+1))
    (h : ℕ) (c : ℤ) (hn : 790000 ≤ N)
    (depth : i.val+columnDepth left (σ i)+(h-1) ≤ 2500) :
    ((cells σ left h).filter (fun p => H2Bridge.view σ p i=c)).card ≤ 2 := by
  let T := (cells σ left h).filter (fun p => H2Bridge.view σ p i=c)
  let S := T.image (deficits σ left i)
  have count : S.card=T.card := by
    apply card_image_of_injective
    intro p q eq
    obtain ⟨a,b⟩ := Prod.mk.inj eq
    apply H2CornerArc.legs_inj σ left i
    · unfold H2CornerArc.rowLeg
      omega
    · unfold H2CornerArc.colLeg
      omega
  have data (z : ℕ × ℕ) (hz : z ∈ S) :
      ((N:ℤ)-z.1)^2+((N:ℤ)-z.2)^2=c ∧ z.1+z.2 ≤ 2500 := by
    obtain ⟨p,hp,rfl⟩ := mem_image.mp hz
    obtain ⟨pc,col⟩ := mem_filter.mp hp
    have e := cell_data σ left i pc
    exact ⟨e.1.trans col,e.2.trans depth⟩
  have compare {p q : ℕ × ℕ} (hp : p ∈ S) (hq : q ∈ S) : q.1+q.2 ≤ p.1+p.2 := by
    have a := data p hp
    have b := data q hq
    have upper : (q.1:ℤ) ≤ N ∧ (q.2:ℤ) ≤ N := by omega
    have e := other_sum_le790 (by exact_mod_cast hn) (Int.natCast_nonneg p.1)
      (Int.natCast_nonneg p.2) (by exact_mod_cast a.2) (Int.natCast_nonneg q.1)
      (Int.natCast_nonneg q.2) upper.1 upper.2 (a.1.trans b.1.symm)
    exact_mod_cast e
  change T.card ≤ 2
  rw [← count]
  rcases S.eq_empty_or_nonempty with empty | ⟨p,hp⟩
  · simp [empty]
  · have e := H2UniformCorners.circle_points S N (p.1+p.2) (p.1+p.2) c
        (fun q hq => ⟨compare hq hp,compare hp hq⟩) (fun q hq => (data q hq).1)
    simpa using e

private theorem rev_number (i : Fin (N+1)) : (i.rev:ℤ) = N-i := by
  have e : i.rev.val+i.val=N := by rw [Fin.val_rev]; have := i.isLt; omega
  omega

private def rowDef (i j : Fin (N+1)) : ℤ := (N:ℤ)-|(i:ℤ)-j|

private theorem rowDef_range (i j : Fin (N+1)) :
    0 ≤ rowDef i j ∧ rowDef i j ≤ N := by
  have a := i.isLt
  have b := j.isLt
  unfold rowDef
  constructor
  · apply sub_nonneg.mpr
    rw [abs_le]
    omega
  · linarith only [abs_nonneg ((i:ℤ)-j)]

private theorem edge_norm (σ : Equiv.Perm (Fin (N+1))) (i j : Fin (N+1)) :
    ((N:ℤ)-rowDef i j)^2+((N:ℤ)-rowDef (σ i) (σ j))^2 = edge σ i j := by
  simp only [rowDef,sub_sub_cancel,sq_abs,edge]

private theorem old_sum (σ : Equiv.Perm (Fin (N+1))) (left : Bool) (i : Fin (N+1))
    {h : ℕ} {p : Fin (N+1) × Fin (N+1)} (hp : p ∈ cells σ left h)
    (hn : 790000 ≤ N) (depth : i.val+columnDepth left (σ i)+(h-1) ≤ 2500)
    {r w : Fin (N+1)} (eq : H2Bridge.view σ p i = edge σ r w) :
    rowDef r w + rowDef (σ r) (σ w) ≤ i.val+columnDepth left (σ i)+(h-1:ℕ) := by
  have v := cell_data σ left i hp
  let z := deficits σ left i p
  have a := rowDef_range r w
  have b := rowDef_range (σ r) (σ w)
  have short : z.1+z.2 ≤ 2500 := v.2.trans depth
  have e := other_sum_le790 (by exact_mod_cast hn) (Int.natCast_nonneg z.1)
    (Int.natCast_nonneg z.2) (by exact_mod_cast short) a.1 b.1 a.2 b.2
    ((v.1.trans eq).trans (edge_norm σ r w).symm)
  have bound : (z.1:ℤ)+z.2 ≤ i.val+columnDepth left (σ i)+(h-1:ℕ) := by exact_mod_cast v.2
  exact e.trans bound

/-- A pair of opposite row depths is unordered under half-turn symmetry.
The two parity diagonals of this triangle fold into the complementary
halves of a square of side 626. -/
private def longPairs (N : ℕ) : Finset (Fin (N+1) × Fin (N+1)) :=
  univ.filter fun p => p.1.val ≤ p.2.val ∧ p.1.val+p.2.val ≤ 1250

private theorem mem_longPairs (p : Fin (N+1) × Fin (N+1)) :
    p ∈ longPairs N ↔ p.1.val ≤ p.2.val ∧ p.1.val+p.2.val ≤ 1250 := by
  simp [longPairs]

private def foldPair (x y : ℕ) : ℕ × ℕ :=
  if (y-x)%2=0 then (x+(y-x)/2,(y-x)/2) else ((y-x)/2,x+(y-x)/2+1)

set_option maxRecDepth 6000 in
theorem longPairs_card (N : ℕ) : (longPairs N).card ≤ 626^2 := by
  let S := (range 626) ×ˢ (range 626)
  have count : (longPairs N).card ≤ S.card := by
    apply card_le_card_of_injOn (fun p : Fin (N+1) × Fin (N+1) => foldPair p.1.val p.2.val)
    · intro p hp
      obtain ⟨ord,short⟩ := (mem_longPairs p).mp hp
      apply mem_product.mpr
      by_cases P : (p.2.val-p.1.val)%2=0 <;>
        simp only [foldPair,P,if_true,if_false,mem_range] <;> omega
    · intro p hp q hq eq
      obtain ⟨ordp,_⟩ := (mem_longPairs p).mp hp
      obtain ⟨ordq,_⟩ := (mem_longPairs q).mp hq
      change foldPair p.1.val p.2.val = foldPair q.1.val q.2.val at eq
      by_cases P : (p.2.val-p.1.val)%2=0 <;> by_cases Q : (q.2.val-q.1.val)%2=0 <;>
        simp only [foldPair,P,Q,if_true,if_false,Prod.mk.injEq] at eq <;>
        apply Prod.ext <;> apply Fin.ext <;> omega
  simpa [S,pow_two] using count

private def longColors (σ : Equiv.Perm (Fin (N+1))) : Finset ℤ :=
  (longPairs N).image (fun p => edge σ p.1 p.2.rev)

private theorem edge_comm (σ : Equiv.Perm (Fin (N+1))) (i j : Fin (N+1)) :
    edge σ i j = edge σ j i := by unfold edge; ring

private theorem long_mem_aux (σ : Equiv.Perm (Fin (N+1)))
    (hs : Fin.revPerm * σ * Fin.revPerm = σ) {i j : Fin (N+1)} (ord : i ≤ j)
    (short : rowDef i j ≤ 1250) : edge σ i j ∈ longColors σ := by
  have h : (i:ℤ) ≤ j := by exact_mod_cast (show i.val ≤ j.val from ord)
  rw [rowDef,abs_of_nonpos (sub_nonpos.mpr h)] at short
  have rev := rev_number j
  have bound : i.val+j.rev.val ≤ 1250 := by omega
  by_cases le : i.val ≤ j.rev.val
  · exact mem_image.mpr ⟨(i,j.rev),mem_filter.mpr ⟨mem_univ _,le,bound⟩,by simp⟩
  · refine mem_image.mpr ⟨(j.rev,i),(mem_longPairs _).mpr
      ⟨show j.rev.val ≤ i.val by omega,show j.rev.val+i.val ≤ 1250 by omega⟩,?_⟩
    exact (edge_rev σ hs j i).trans (edge_comm σ j i)

private theorem long_mem (σ : Equiv.Perm (Fin (N+1)))
    (hs : Fin.revPerm * σ * Fin.revPerm = σ) (i j : Fin (N+1))
    (short : rowDef i j ≤ 1250) : edge σ i j ∈ longColors σ := by
  rcases le_total i j with h | h
  · exact long_mem_aux σ hs h short
  · rw [edge_comm σ i j]
    apply long_mem_aux σ hs h
    simpa only [rowDef,abs_sub_comm (j:ℤ) (i:ℤ)] using short

private theorem symmetry_inverse (σ : Equiv.Perm (Fin (N+1)))
    (hs : Fin.revPerm * σ * Fin.revPerm = σ) :
    Fin.revPerm * σ.symm * Fin.revPerm = σ.symm := by
  apply Equiv.ext
  intro i
  change (σ.symm i.rev).rev = σ.symm i
  apply σ.injective
  rw [reverse_column σ hs,Equiv.apply_symm_apply,Fin.rev_rev,Equiv.apply_symm_apply]

private def denseColors (σ : Equiv.Perm (Fin (N+1))) : Finset ℤ :=
  longColors σ ∪ longColors σ.symm

theorem denseColors_card (σ : Equiv.Perm (Fin (N+1))) : (denseColors σ).card ≤ 783752 := by
  have one (π : Equiv.Perm (Fin (N+1))) : (longColors π).card ≤ 626^2 :=
    card_image_le.trans (longPairs_card N)
  exact (card_union_le _ _).trans (Nat.add_le_add (one σ) (one σ.symm))

private theorem dense_cover (σ : Equiv.Perm (Fin (N+1)))
    (hs : Fin.revPerm * σ * Fin.revPerm = σ) (left : Bool) (i : Fin (N+1))
    {h : ℕ} {p : Fin (N+1) × Fin (N+1)} (hp : p ∈ cells σ left h)
    (hn : 790000 ≤ N) (depth : i.val+columnDepth left (σ i)+(h-1) ≤ 2500)
    (present : H2Bridge.view σ p i ∈ H2Bridge.colors σ) :
    H2Bridge.view σ p i ∈ denseColors σ := by
  obtain ⟨⟨r,w⟩,_,eq⟩ := mem_image.mp present
  change edge σ r w = H2Bridge.view σ p i at eq
  have e := old_sum σ left i hp hn depth eq.symm
  have bound : rowDef r w + rowDef (σ r) (σ w) ≤ 2500 := by omega
  rw [← eq]
  apply mem_union.mpr
  by_cases row : rowDef r w ≤ 1250
  · exact Or.inl (long_mem σ hs r w row)
  · right
    have old := long_mem σ.symm (symmetry_inverse σ hs) (σ r) (σ w) (by omega)
    have transposed : edge σ.symm (σ r) (σ w) = edge σ r w := by
      simp only [edge,Equiv.symm_apply_apply]
      ring
    rwa [transposed] at old

private def oppositeStrip (N : ℕ) : Finset (Fin (N+1)) :=
  univ.filter fun w => w.rev.val ≤ 770

private def sparseColors (σ : Equiv.Perm (Fin (N+1))) : Finset ℤ :=
  ((below σ (385*(N:ℤ))) ×ˢ (oppositeStrip N)).image (fun p => edge σ p.1 p.2)

private theorem sparseColors_card (σ : Equiv.Perm (Fin (N+1))) {t' : ℤ}
    (rank : 400*(N:ℤ) ≤ t') (few : (below σ t').card ≤ 22) :
    (sparseColors σ).card ≤ 22*771 := by
  have lower : below σ (385*(N:ℤ)) ⊆ below σ t' := by
    intro i hi
    obtain ⟨upper,weight⟩ := mem_filter.mp hi
    exact mem_filter.mpr ⟨upper,by omega⟩
  have cap : (oppositeStrip N).card ≤ 771 := by
    rw [← card_range 771]
    apply card_le_card_of_injOn (fun w : Fin (N+1) => w.rev.val)
    · intro w hw
      have h : w.rev.val ≤ 770 := (mem_filter.mp hw).2
      exact mem_range.mpr (show w.rev.val < 771 by omega)
    · intro i _ j _ eq
      simpa using congrArg Fin.rev (Fin.ext eq : i.rev=j.rev)
  exact card_image_le.trans ((card_product _ _).le.trans
    (Nat.mul_le_mul ((card_le_card lower).trans few) cap))

private theorem sparse_cover (σ : Equiv.Perm (Fin (N+1)))
    (hs : Fin.revPerm * σ * Fin.revPerm = σ) (left : Bool) (i : Fin (N+1))
    {p : Fin (N+1) × Fin (N+1)} (hp : p ∈ cells σ left 550)
    (hn : 790000 ≤ N) (depth : i.val+columnDepth left (σ i) ≤ 219)
    (present : H2Bridge.view σ p i ∈ H2Bridge.colors σ) :
    H2Bridge.view σ p i ∈ sparseColors σ := by
  obtain ⟨⟨a,b⟩,_,eq⟩ := mem_image.mp present
  change edge σ a b = H2Bridge.view σ p i at eq
  have positive : 0 < (N:ℤ) := by omega
  have d : (i:ℤ)+columnDepth left (σ i) ≤ 219 := by exact_mod_cast depth
  have height : cornerCost σ left i+2*(N:ℤ)*(550-1:ℕ) < 4*(385*(N:ℤ)) := by
    unfold cornerCost
    change 2*(N:ℤ)*(i+columnDepth left (σ i))-(i:ℤ)^2-(columnDepth left (σ i):ℤ)^2+
      2*(N:ℤ)*549 < 4*(385*(N:ℤ))
    nlinarith only [mul_le_mul_of_nonneg_left d positive.le,positive,
      sq_nonneg (i:ℤ),sq_nonneg (columnDepth left (σ i):ℤ)]
  have high := view_high σ left (mem_filter.mp hp).1 i height
  rw [← eq] at high
  have cap : 2*(385*(N:ℤ)) ≤ (N:ℤ)^2 := by
    nlinarith only [mul_nonneg positive.le (show 0 ≤ (N:ℤ)-770 by omega)]
  obtain ⟨r,hr,w,old⟩ := edge_from_rare σ hs cap a b high
  have short := old_sum σ left i hp hn (by omega) (eq.symm.trans old.symm)
  have col := (rowDef_range (σ r) (σ w)).1
  have row : rowDef r w ≤ 770 := by omega
  have upper : r.val < r.rev.val := (mem_filter.mp (mem_filter.mp hr).1).2
  have rr := rev_number r
  have ww := rev_number w
  have far : w.rev.val ≤ 770 := by
    unfold rowDef at row
    rcases le_total (r:ℤ) (w:ℤ) with le | le
    · rw [abs_of_nonpos (sub_nonpos.mpr le)] at row
      omega
    · rw [abs_of_nonneg (sub_nonneg.mpr le)] at row
      omega
  exact mem_image.mpr ⟨(r,w),mem_product.mpr ⟨hr,mem_filter.mpr ⟨mem_univ _,far⟩⟩,old.trans eq⟩

private theorem certificate_of_five (σ : Equiv.Perm (Fin (N+1)))
    (hs : Fin.revPerm * σ * Fin.revPerm = σ) (hn : 790000 ≤ N)
    (left : Bool) (A : Finset (Fin (N+1))) (five : A.card=5)
    (anchors : ∀ i ∈ A, i < i.rev ∧ anchorSide left (σ i))
    (near : ∀ i ∈ A, i.val+columnDepth left (σ i) ≤ 219) : H2Bridge.certificate σ := by
  obtain ⟨t',_,A',_,_,_,_,size,few,_,members,side⟩ :=
    H2CornerAnchors.rank σ hs 11 (by omega)
  by_cases high : 400*(N:ℤ) ≤ t'
  · apply H2CornerCells.certificate σ hs left 550 (by omega) A anchors (sparseColors σ) 2
    · exact fun _ hp i hi => sparse_cover σ hs left i hp hn (near i hi)
    · intro i hi c _
      exact circle_two790 σ left i 550 c hn (by have d := near i hi; omega)
    · omega
    · have M := sparseColors_card σ high few
      rw [five]
      norm_num [Nat.choose_two_right]
      omega
  · obtain ⟨side',hsides⟩ := common_side σ A' side
    have big : (790000:ℝ) ≤ N := by exact_mod_cast hn
    have low : (t':ℝ) < 400*(N:ℝ) := by exact_mod_cast lt_of_not_ge high
    have depth (i : Fin (N+1)) (hi : i ∈ A') :
        i.val + columnDepth side' (σ i) ≤ 400 := by
      have wt : (weight σ i:ℝ) ≤ t' := by exact_mod_cast (members i hi).2
      have e := H2RankedCorners.depth_of_rank σ side' i (members i hi).1
        (hsides i hi) (u := 801/2) (by linarith only [big]) (by nlinarith only [wt,low,big])
      have d : (2:ℝ)*((i:ℝ)+columnDepth side' (σ i)) ≤ 801 := by linarith only [e]
      have k : 2*(i.val+columnDepth side' (σ i)) ≤ 801 := by exact_mod_cast d
      omega
    apply H2CornerCells.certificate σ hs side' 2100 (by omega) A'
      (fun i hi => ⟨(members i hi).1,hsides i hi⟩) (denseColors σ) 2
    · intro p hp i hi
      apply dense_cover σ hs side' i hp hn
      have d := depth i hi
      omega
    · intro i hi c _
      exact circle_two790 σ side' i 2100 c hn (by have d := depth i hi; omega)
    · omega
    · have M := denseColors_card σ
      rw [size]
      norm_num [Nat.choose_two_right]
      omega

/-- Complete both branches of the 23rd-weight split for any board and
its five ninth-rank anchors when the corresponding radius is below 220. -/
theorem sparse_rank_certificate (σ : Equiv.Perm (Fin (N+1)))
    (hs : Fin.revPerm * σ * Fin.revPerm = σ) (hn : 790000 ≤ N)
    {u : ℝ} {t : ℤ} (hu : u < 220) (_hu0 : 0 ≤ u)
    (threshold : (t:ℝ)=u*(N-u)) (A : Finset (Fin (N+1))) (five : A.card=5)
    (members : ∀ i ∈ A, i < i.rev ∧ weight σ i ≤ t)
    (side : (∀ i ∈ A, σ i < (σ i).rev) ∨ (∀ i ∈ A, (σ i).rev < σ i)) :
    H2Bridge.certificate σ := by
  obtain ⟨left,sides⟩ := common_side σ A side
  apply certificate_of_five σ hs hn left A five (fun i hi => ⟨(members i hi).1,sides i hi⟩)
  intro i hi
  have d := H2RankedCorners.depth_of_rank σ left i (members i hi).1 (sides i hi)
    (u := u) (by exact_mod_cast (show 0 < N by omega)) (by
      rw [← threshold]; exact_mod_cast (members i hi).2)
  have lt : (i:ℝ)+columnDepth left (σ i) < 220 := d.trans_lt hu
  have k : i.val+columnDepth left (σ i) < 220 := by exact_mod_cast lt
  omega


/-- A permutation-only criterion. Its strict lower weight set contains
nine rows exactly when its ninth upper-row weight is below this cutoff. -/
theorem swap_of_ninth_below (σ : Equiv.Perm (Fin (N+1)))
    (hs : Fin.revPerm * σ * Fin.revPerm = σ) (hn : 790000 ≤ N)
    (nine : 9 ≤ (below σ (220*((N:ℤ)-220))).card) :
    ∃ x y : Fin (N+1), x ≠ y ∧
      (∀ i : Fin (N+1), (i=x ∨ i=y) → ¬(i.rev=x ∨ i.rev=y)) ∧
      4 ≤ (H2Bridge.colors (σ * Equiv.swap x y) \ H2Bridge.colors σ).card := by
  obtain ⟨t,_,A,_,_,_,_,five,few,_,members,side⟩ :=
    H2CornerAnchors.rank σ hs 4 (by omega)
  have cut : t < 220*((N:ℤ)-220) := by
    by_contra! bad
    have sub : below σ (220*((N:ℤ)-220)) ⊆ below σ t := by
      intro i hi
      obtain ⟨up,low⟩ := mem_filter.mp hi
      exact mem_filter.mpr ⟨up,low.trans_le bad⟩
    have count := card_le_card sub
    omega
  obtain ⟨left,sides⟩ := common_side σ A side
  apply H2Bridge.certified_swap σ
  apply certificate_of_five σ hs hn left A five (fun i hi => ⟨(members i hi).1,sides i hi⟩)
  intro i hi
  have low := (members i hi).2.trans_lt cut
  have d := H2RankedCorners.depth_of_rank σ left i (members i hi).1 (sides i hi)
    (u := 220) (by exact_mod_cast (show 0 < N by omega)) (by exact_mod_cast low.le)
  have upperD : i.val+columnDepth left (σ i) ≤ 220 := by exact_mod_cast d
  by_contra! fail
  have w : (i:ℤ)+columnDepth left (σ i)=220 := by omega
  have formula := cornerCost_weight σ left i
  unfold cornerCost at formula
  have lower : ((i:ℤ)+columnDepth left (σ i))*
      ((N:ℤ)-((i:ℤ)+columnDepth left (σ i))) ≤ weight σ i := by
    nlinarith only [formula,mul_nonneg (Int.natCast_nonneg i.val)
      (Int.natCast_nonneg (columnDepth left (σ i)))]
  rw [w] at lower
  omega

end H2SparseCorners
end

noncomputable section
-- Adapted from initial attempt 6. Explicitly specialize universes and expand involutivity for Std.

namespace OMA.S_oeis_a320574

theorem loss_pair_cover {α β : Type} (D : α → α → β)
    (g : α → α) (x y : α) (c : β)
    (hg : ∀ a, g (g a) = a)
    (hsym : ∀ a b, D a b = D b a)
    (hinv : ∀ a b, D (g a) (g b) = D a b)
    (hsep : ∀ a, (a = x ∨ a = y) → ¬ (g a = x ∨ g a = y))
    (hcover : ∀ a b, a ≠ b → D a b = c →
      (a = x ∨ a = y) ∨ (b = x ∨ b = y))
    (hreal : ∃ a b, a ≠ b ∧ D a b = c) :
    c = D x (g x) ∨ c = D y (g y) ∨ c = D x (g y) := by
  have hcross : D y (g x) = D x (g y) := by
    simpa only [hg x, hsym (g y) x] using (hinv y (g x)).symm
  have forward (a b : α) (hab : a ≠ b) (h : D a b = c)
      (ha : a = x ∨ a = y) :
      c = D x (g x) ∨ c = D y (g y) ∨ c = D x (g y) := by
    have hne : g a ≠ g b := by
      intro e
      apply hab
      simpa only [hg a, hg b] using congrArg g e
    have hgb := (hcover (g a) (g b) hne ((hinv a b).trans h)).resolve_left (hsep a ha)
    have hb : b = g x ∨ b = g y := by
      rcases hgb with hx | hy
      · exact Or.inl (by simpa only [hg b] using congrArg g hx)
      · exact Or.inr (by simpa only [hg b] using congrArg g hy)
    rcases ha with hx | hy <;> rcases hb with hbx | hby
    · exact Or.inl (by simpa only [hx, hbx] using h.symm)
    · exact Or.inr (Or.inr (by simpa only [hx, hby] using h.symm))
    · have hc : c = D y (g x) := by simpa only [hy, hbx] using h.symm
      exact Or.inr (Or.inr (hc.trans hcross))
    · exact Or.inr (Or.inl (by simpa only [hy, hby] using h.symm))
  obtain ⟨a, b, hab, h⟩ := hreal
  rcases hcover a b hab h with ha | hb
  · exact forward a b hab h ha
  · exact forward b a (Ne.symm hab) ((hsym b a).trans h) hb

end OMA.S_oeis_a320574
end

noncomputable section
namespace H2SwapGain
open Finset H2CornerAnchors

/-- The finite loss argument applies at a single size, so it also gives
the original optimization conclusion restricted to the proved tail. -/
theorem improves {N : ℕ} (σ : Equiv.Perm (Fin (N+1)))
    (hs : Fin.revPerm * σ * Fin.revPerm = σ) (x y : Fin (N+1))
    (sep : ∀ i : Fin (N+1), (i=x ∨ i=y) → ¬(i.rev=x ∨ i.rev=y))
    (gain : 4 ≤ (H2Bridge.colors (σ * Equiv.swap x y) \ H2Bridge.colors σ).card) :
    OMA.S_oeis_a320574.numD (N+1) σ < OMA.S_oeis_a320574.numD (N+1) (σ * Equiv.swap x y) := by
  let τ := σ * Equiv.swap x y
  let D := edge σ
  have sym (a b : Fin (N+1)) : D a b = D b a := by dsimp [D,edge];ring
  have lost : H2Bridge.colors σ \ H2Bridge.colors τ ⊆ {D x x.rev,D y y.rev,D x y.rev} := by
    intro c hc
    obtain ⟨old,absent⟩ := mem_sdiff.mp hc
    obtain ⟨⟨i,j⟩,hlt,he⟩ := mem_image.mp old
    have ij : i< j := (mem_filter.mp hlt).2
    have keep (a b : Fin (N+1)) (ab : a< b) (eq : D a b=c) :
        (a=x ∨ a=y) ∨ (b=x ∨ b=y) := by
      by_contra! bad
      apply absent
      refine mem_image.mpr ⟨(a,b),by simp [ab],?_⟩
      change ((a:ℤ)-b)^2+((σ (Equiv.swap x y a):ℤ)-σ (Equiv.swap x y b))^2=c
      rw [Equiv.swap_apply_of_ne_of_ne bad.1.1 bad.1.2,Equiv.swap_apply_of_ne_of_ne bad.2.1 bad.2.2]
      exact eq
    have cover (a b : Fin (N+1)) (ne : a≠b) (eq : D a b=c) :
        (a=x ∨ a=y) ∨ (b=x ∨ b=y) := by
      rcases lt_or_gt_of_ne ne with h|h
      · exact keep a b h eq
      · exact (keep b a h ((sym b a).trans eq)).symm
    simp only [mem_insert,mem_singleton]
    exact OMA.S_oeis_a320574.loss_pair_cover D Fin.rev x y c Fin.rev_rev sym
      (edge_rev σ hs) sep cover ⟨i,j,ij.ne,he⟩
  have loss : (H2Bridge.colors σ \ H2Bridge.colors τ).card ≤ 3 := by
    apply (card_le_card lost).trans
    exact (card_insert_le _ _).trans (Nat.succ_le_succ ((card_insert_le _ _).trans (by simp)))
  have a := card_sdiff_add_card_inter (H2Bridge.colors σ) (H2Bridge.colors τ)
  have b := card_sdiff_add_card_inter (H2Bridge.colors τ) (H2Bridge.colors σ)
  rw [inter_comm] at b
  change 4 ≤ (H2Bridge.colors τ \ H2Bridge.colors σ).card at gain
  change (H2Bridge.colors σ).card < (H2Bridge.colors τ).card
  omega

theorem witness_of_trials {n : ℕ}
    (trials : ∀ σ : Equiv.Perm (Fin n), Fin.revPerm * σ * Fin.revPerm=σ →
      ∃ x : Fin n, ∃ s : Finset (Fin n),
        (∀ y ∈ s, x≠y ∧ ∀ i, (i=x ∨ i=y) → ¬(i.rev=x ∨ i.rev=y)) ∧
        3*s.card < ∑ y ∈ s, (H2Bridge.colors (σ * Equiv.swap x y) \ H2Bridge.colors σ).card) :
    ∃ τ : Equiv.Perm (Fin n), ∀ σ : Equiv.Perm (Fin n), Fin.revPerm*σ*Fin.revPerm=σ →
      OMA.S_oeis_a320574.numD n σ < OMA.S_oeis_a320574.numD n τ := by
  classical
  obtain ⟨τ,_,best⟩ := exists_max_image univ (OMA.S_oeis_a320574.numD n) univ_nonempty
  refine ⟨τ,?_⟩
  intro σ turn
  obtain ⟨x,s,legal,more⟩ := trials σ turn
  have hit : ∃ y ∈ s, 4 ≤ (H2Bridge.colors (σ * Equiv.swap x y) \ H2Bridge.colors σ).card := by
    by_contra! fail
    have low := sum_le_sum (s:=s) (g:=fun _ => 3)
      (fun y hy => Nat.le_of_lt_succ (fail y hy))
    simp only [sum_const,smul_eq_mul] at low
    omega
  obtain ⟨y,hy,good⟩ := hit
  cases n with
  | zero => exact Fin.elim0 x
  | succ N =>
    exact (improves σ turn x y (legal y hy).2 good).trans_le (best _ (mem_univ _))

end H2SwapGain
end

noncomputable section
namespace H2Million
open Finset H2CornerAnchors H2RankedCorners H2WideCorners

private theorem radius {N t : ℝ} (np : 0 ≤ N) (tn : 0 ≤ t) (low : 4*t ≤ N^2) :
    ∃ u : ℝ, 0 ≤ u ∧ u ≤ N/2 ∧ t=u*(N-u) := by
  let r := Real.sqrt (N^2-4*t)
  have r0 : 0 ≤ r := Real.sqrt_nonneg _
  have eq : r^2=N^2-4*t := Real.sq_sqrt (by linarith)
  have upper : r≤ N := by
    by_contra! bad
    nlinarith only [mul_nonneg (sub_nonneg.mpr bad.le) (show 0 ≤ r+N by linarith),
       mul_pos (sub_pos.mpr bad) (show 0 < r+N by linarith),eq,tn]
  exact ⟨(N-r)/2,by linarith,by linarith,by nlinarith only [eq]⟩

/-- Every half-turn board in the infinite tail is covered by the broad
and intermediate estimates or has a five-anchor frame of radius below 220. -/
theorem alternatives_790k {N : ℕ} (σ : Equiv.Perm (Fin (N+1)))
    (hs : Fin.revPerm * σ * Fin.revPerm = σ) (hn : 790000 ≤ N) :
    H2Bridge.certificate σ ∨
      ∃ (u : ℝ) (t : ℤ) (A : Finset (Fin (N+1))), u < 220 ∧ 0 ≤ u ∧
        (t:ℝ)=u*(N-u) ∧ A.card=5 ∧ (∀ i ∈ A, i < i.rev ∧ weight σ i ≤ t) ∧
        ((∀ i∈A, σ i<(σ i).rev) ∨ (∀ i∈A, (σ i).rev<σ i)) := by
  obtain ⟨t,R,A,_,_,_,_,five,few,_,members,side,globalOld⟩ := five_anchors σ hs (by omega)
  by_cases high : (N:ℤ)^2 ≤ 4*t
  · exact Or.inl (above_quarter σ hs hn high A five members side globalOld)
  obtain ⟨i,hi⟩ := card_pos.mp (show 0< A.card by omega)
  have wi := (members i hi).2
  have w0 : 0 ≤ weight σ i := by
    unfold weight
    have x := i.isLt
    have y := (σ i).isLt
    exact add_nonneg (mul_nonneg (Int.natCast_nonneg _) (by omega))
      (mul_nonneg (Int.natCast_nonneg _) (by omega))
  have tr : 0 ≤ (t:ℝ) := by exact_mod_cast w0.trans wi
  have low : 4*(t:ℝ) ≤ (N:ℝ)^2 := by exact_mod_cast (le_of_not_ge high)
  obtain ⟨u,u0,umax,eq⟩ := radius (Nat.cast_nonneg N) tr low
  by_cases wide : (N:ℝ)/20 ≤ u
  · exact Or.inl (wide_rank σ hs hn wide umax eq few A five members side globalOld)
  by_cases small : 220 ≤ u
  · exact Or.inl (small_rank_certificate σ hs hn small (by linarith) eq few A five members side)
  exact Or.inr ⟨u,t,A,by linarith,u0,eq,five,members,side⟩


theorem four_gain_790k {n : ℕ} (hn : 790001 ≤ n) (σ : Equiv.Perm (Fin n))
    (hs : Fin.revPerm * σ * Fin.revPerm = σ) :
    ∃ x y : Fin n, x ≠ y ∧ (∀ i : Fin n, (i=x ∨ i=y) → ¬(i.rev=x ∨ i.rev=y)) ∧
      4 ≤ (H2Bridge.colors (σ * Equiv.swap x y) \ H2Bridge.colors σ).card := by
  cases n with
  | zero => omega
  | succ N =>
    apply H2Bridge.certified_swap σ
    rcases alternatives_790k σ hs (by omega) with cert | ⟨u,t,A,hu,h0,eq,h5,mem,side⟩
    · exact cert
    · exact H2SparseCorners.sparse_rank_certificate σ hs (by omega) hu h0 eq A h5 mem side



end H2Million
end

theorem OMA.solution : OMA.R_oeis_a320574_R1_H2_R1_H2_R1_H2_R1.H3 := by
  intro n large σ turn
  exact H2Million.four_gain_790k large σ turn
