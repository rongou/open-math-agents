import OMAReductions.R_Erdos677_erdos_677_R1
import Mathlib

-- Step Erdos677.erdos_677.R2.H1: hypothesis H1 of reduction Erdos677.erdos_677.R2 (windows of length 3).
-- Credit: @Cameron-Lyons
-- Ported to one file from https://github.com/Cameron-Lyons/formal-math-lab (erdos/677-equal-lcms,
-- modules Erdos677.PrimePowers, Erdos677.BlockLCM.Defect, Erdos677.BlockLCM.CubeRootTwo and
-- Erdos677.BlockLCM.Three; MIT licence). Changes for this checker: one file in the namespace
-- OMALab677, no module system, the formal-conjectures definition Finset.lcmInterval in place of
-- the identical local copy, and an explicit extensionality lemma for Zcbrt2 instead of @[ext].

namespace OMALab677

open Finset

private theorem primePower_dvd_lcm {p e a b : ℕ} (hp : p.Prime) :
    p ^ e ∣ a.lcm b ↔ p ^ e ∣ a ∨ p ^ e ∣ b := by
  rcases eq_or_ne a 0 with rfl | ha
  · simp
  rcases eq_or_ne b 0 with rfl | hb
  · simp
  rw [hp.pow_dvd_iff_le_factorization (Nat.lcm_ne_zero ha hb),
    hp.pow_dvd_iff_le_factorization ha, hp.pow_dvd_iff_le_factorization hb,
    Nat.factorization_lcm ha hb, Finsupp.sup_apply, le_max_iff]

private theorem primePower_dvd_finset {p e : ℕ} (hp : p.Prime) {s : Finset ℕ}
    (hs : s.Nonempty) : p ^ e ∣ s.lcm id ↔ ∃ x ∈ s, p ^ e ∣ x := by
  induction hs using Finset.Nonempty.cons_induction with
  | singleton a => simp
  | cons a s ha _ ih =>
    simp [Finset.cons_eq_insert, Finset.lcm_insert, lcm_eq_nat_lcm,
      primePower_dvd_lcm hp, ih]

/-- A prime power divides the interval LCM precisely when one entry is a multiple. -/
theorem primePower_dvd_interval {n k p e : ℕ} (hp : p.Prime) (hk : 0 < k) :
    p ^ e ∣ lcmInterval n k ↔ ∃ x, n < x ∧ x ≤ n + k ∧ p ^ e ∣ x := by
  have hs : (Ioc n (n + k)).Nonempty := ⟨n + k, mem_Ioc.mpr ⟨by omega, le_rfl⟩⟩
  simpa [lcmInterval, and_assoc] using primePower_dvd_finset (e := e) hp hs

/-- Appending one integer to a block takes the LCM with that integer. -/
theorem lcmInterval_extend (n k : ℕ) :
    lcmInterval n (k + 1) = (lcmInterval n k).lcm (n + k + 1) := by
  have hset : Ioc n (n + (k + 1)) = insert (n + k + 1) (Ioc n (n + k)) := by grind
  simp only [lcmInterval, hset, Finset.lcm_insert, lcm_eq_nat_lcm, id_eq]
  exact Nat.lcm_comm ..

end OMALab677

namespace OMALab677
open Finset

/-- Reflecting the earlier entries in the new endpoint sends them to the offsets
from 1 through k, preserving their common divisors with that endpoint. -/
private theorem gcd_next_eq_offset_gcd (n k : ℕ) :
    (lcmInterval n k).gcd (n+k+1) = (lcmInterval 0 k).gcd (n+k+1) := by
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · simp [lcmInterval]
  apply Nat.dvd_antisymm <;> apply (Nat.dvd_iff_prime_pow_dvd_dvd ..).mpr
  all_goals
    intro p e hp
    simp only [Nat.dvd_gcd_iff, primePower_dvd_interval hp hk, zero_add]
    rintro ⟨⟨x, hx, hx', hd⟩, hlast⟩
    exact ⟨⟨n+k+1-x, by omega, by omega, Nat.dvd_sub hlast hd⟩, hlast⟩

/-- The factors removed from a block product by taking its LCM can be
computed successively from the LCMs of the initial intervals. -/
theorem lcmInterval_mul_gcd_product (n k : ℕ) :
    lcmInterval n k * (∏ i ∈ range k, (lcmInterval 0 i).gcd (n+i+1)) =
      ∏ i ∈ range k, (n+i+1) := by
  induction k with
  | zero => simp [lcmInterval]
  | succ k ih =>
    -- The gcd at the new endpoint cancels the factor lost when taking its LCM.
    rw [prod_range_succ, prod_range_succ, mul_left_comm, lcmInterval_extend,
      ← gcd_next_eq_offset_gcd, Nat.lcm_mul_gcd, ← mul_assoc,
      mul_comm _ (lcmInterval n k), ih]

end OMALab677

/-!
# The ring ℤ[∛2]

Write `θ` for the cube root of two. An element `a + bθ + cθ²` is stored as the integer
triple `(a, b, c)`. Every element of norm `±1` is `±(θ - 1)^k` for an integer `k`, and
every element whose norm is divisible by three is a multiple of `1 + θ`.

The unit statement needs no general unit theorem. For `x = a + bθ + cθ²` with real
value `u`,

`2·N(x) = u·((a - bθ)² + (bθ - cθ²)² + (cθ² - a)²)`.

Multiplying a norm-one element by a power of `θ - 1` moves its real value into
`[1, 1 + θ + θ²)`. There the identity bounds the three squares by two, which leaves
`a, b, c ∈ {0, 1}`, and among those eight triples only `1` qualifies.
-/

namespace OMALab677

/-- The element `a + bθ + cθ²` of `ℤ[θ]`, where `θ³ = 2`. -/
structure Zcbrt2 where
  a : ℤ
  b : ℤ
  c : ℤ
deriving DecidableEq

/-- Extensionality for `Zcbrt2` (stated by hand: attributes such as `ext` are not available here). -/
theorem Zcbrt2.ext {x y : Zcbrt2} (ha : x.a = y.a) (hb : x.b = y.b) (hc : x.c = y.c) : x = y := by
  cases x; cases y; cases ha; cases hb; cases hc; rfl

namespace Zcbrt2

instance : Zero Zcbrt2 := ⟨⟨0, 0, 0⟩⟩
instance : One Zcbrt2 := ⟨⟨1, 0, 0⟩⟩
instance : Add Zcbrt2 := ⟨fun x y => ⟨x.a + y.a, x.b + y.b, x.c + y.c⟩⟩
instance : Neg Zcbrt2 := ⟨fun x => ⟨-x.a, -x.b, -x.c⟩⟩
instance : Mul Zcbrt2 := ⟨fun x y =>
  ⟨x.a * y.a + 2 * x.b * y.c + 2 * x.c * y.b, x.a * y.b + x.b * y.a + 2 * x.c * y.c,
    x.a * y.c + x.b * y.b + x.c * y.a⟩⟩

@[simp] theorem zero_a : (0 : Zcbrt2).a = 0 := rfl
@[simp] theorem zero_b : (0 : Zcbrt2).b = 0 := rfl
@[simp] theorem zero_c : (0 : Zcbrt2).c = 0 := rfl
@[simp] theorem one_a : (1 : Zcbrt2).a = 1 := rfl
@[simp] theorem one_b : (1 : Zcbrt2).b = 0 := rfl
@[simp] theorem one_c : (1 : Zcbrt2).c = 0 := rfl
@[simp] theorem add_a (x y : Zcbrt2) : (x + y).a = x.a + y.a := rfl
@[simp] theorem add_b (x y : Zcbrt2) : (x + y).b = x.b + y.b := rfl
@[simp] theorem add_c (x y : Zcbrt2) : (x + y).c = x.c + y.c := rfl
@[simp] theorem neg_a (x : Zcbrt2) : (-x).a = -x.a := rfl
@[simp] theorem neg_b (x : Zcbrt2) : (-x).b = -x.b := rfl
@[simp] theorem neg_c (x : Zcbrt2) : (-x).c = -x.c := rfl
@[simp] theorem mul_a (x y : Zcbrt2) :
    (x * y).a = x.a * y.a + 2 * x.b * y.c + 2 * x.c * y.b := rfl
@[simp] theorem mul_b (x y : Zcbrt2) :
    (x * y).b = x.a * y.b + x.b * y.a + 2 * x.c * y.c := rfl
@[simp] theorem mul_c (x y : Zcbrt2) :
    (x * y).c = x.a * y.c + x.b * y.b + x.c * y.a := rfl

instance : CommRing Zcbrt2 where
  add_assoc x y z := by apply Zcbrt2.ext <;> simp <;> ring
  zero_add x := by apply Zcbrt2.ext <;> simp
  add_zero x := by apply Zcbrt2.ext <;> simp
  add_comm x y := by apply Zcbrt2.ext <;> simp <;> ring
  neg_add_cancel x := by apply Zcbrt2.ext <;> simp
  mul_assoc x y z := by apply Zcbrt2.ext <;> simp <;> ring
  one_mul x := by apply Zcbrt2.ext <;> simp
  mul_one x := by apply Zcbrt2.ext <;> simp
  left_distrib x y z := by apply Zcbrt2.ext <;> simp <;> ring
  right_distrib x y z := by apply Zcbrt2.ext <;> simp <;> ring
  mul_comm x y := by apply Zcbrt2.ext <;> simp <;> ring
  zero_mul x := by apply Zcbrt2.ext <;> simp
  mul_zero x := by apply Zcbrt2.ext <;> simp
  nsmul := nsmulRec
  zsmul := zsmulRec

/-- The norm `a³ + 2b³ + 4c³ - 6abc`. -/
def norm (x : Zcbrt2) : ℤ := x.a ^ 3 + 2 * x.b ^ 3 + 4 * x.c ^ 3 - 6 * x.a * x.b * x.c

theorem norm_mul (x y : Zcbrt2) : norm (x * y) = norm x * norm y := by
  simp only [norm, mul_a, mul_b, mul_c]; ring

theorem norm_neg (x : Zcbrt2) : norm (-x) = -norm x := by
  simp only [norm, neg_a, neg_b, neg_c]; ring

/-- The norm as a multiplicative map. -/
def normHom : Zcbrt2 →* ℤ where
  toFun := norm
  map_one' := by simp [norm]
  map_mul' := norm_mul

/-- The unit `θ - 1`, with inverse `1 + θ + θ²`. -/
def eps : Zcbrt2ˣ := ⟨⟨-1, 1, 0⟩, ⟨1, 1, 1⟩, by decide, by decide⟩

theorem norm_eps_zpow (k : ℤ) : norm ((eps ^ k : Zcbrt2ˣ) : Zcbrt2) = 1 := by
  have h : Units.map normHom eps = 1 := by ext; decide
  have h2 : Units.map normHom (eps ^ k) = 1 := by simp_all
  exact congrArg Units.val h2

/-- A norm-one triple whose real value lies in `[1, 1 + t + t²)` is `(1, 0, 0)`.
Here `t` is any real number with `t³ = 2`. -/
theorem eq_one_of_fundamental (t : ℝ) (ht : t ^ 3 = 2) (a b c : ℤ)
    (hN : a ^ 3 + 2 * b ^ 3 + 4 * c ^ 3 - 6 * a * b * c = 1)
    (h1 : (1 : ℝ) ≤ a + b * t + c * t ^ 2)
    (h2 : (a : ℝ) + b * t + c * t ^ 2 < 1 + t + t ^ 2) :
    a = 1 ∧ b = 0 ∧ c = 0 := by
  have htpos : 0 < t := by nlinarith
  have hhi : t < (63 / 50 : ℝ) := by nlinarith
  set u : ℝ := a + b * t + c * t ^ 2 with hu
  have hNr : ((a : ℝ) ^ 3 + 2 * b ^ 3 + 4 * c ^ 3 - 6 * a * b * c) = 1 := by exact_mod_cast hN
  -- Twice the norm is the real value times a sum of three squares.
  have hfac : 2 * ((a : ℝ) ^ 3 + 2 * b ^ 3 + 4 * c ^ 3 - 6 * a * b * c) =
      u * ((a - b * t) ^ 2 + (b * t - c * t ^ 2) ^ 2 + (c * t ^ 2 - a) ^ 2) := by
    have h6 : t ^ 6 = 4 := by grind
    simp only [hu]
    ring_nf
    rw [h6, ht]
    ring
  set S : ℝ := (a - b * t) ^ 2 + (b * t - c * t ^ 2) ^ 2 + (c * t ^ 2 - a) ^ 2 with hS
  -- Any two of the three terms differ by at most two.
  have hA : ((a - b * t) - (c * t ^ 2 - a)) ^ 2 ≤ 4 := by nlinarith
  have hB : ((b * t - c * t ^ 2) - (a - b * t)) ^ 2 ≤ 4 := by nlinarith
  have hA' : -2 ≤ (a - b * t) - (c * t ^ 2 - a) ∧ (a - b * t) - (c * t ^ 2 - a) ≤ 2 :=
    abs_le_of_sq_le_sq' (by norm_num; linarith) (by norm_num)
  have hB' : -2 ≤ (b * t - c * t ^ 2) - (a - b * t) ∧ (b * t - c * t ^ 2) - (a - b * t) ≤ 2 :=
    abs_le_of_sq_le_sq' (by norm_num; linarith) (by norm_num)
  have ht2hi : t ^ 2 < (3969 / 2500 : ℝ) := by nlinarith
  -- Each of `3a`, `3bt`, `3ct²` is the real value plus one of those differences.
  have ha0 : 0 ≤ a := by
    by_contra h
    have h' : a ≤ -1 := by omega
    have : (a : ℝ) ≤ -1 := by exact_mod_cast h'
    grind
  have ha1 : a ≤ 1 := by
    by_contra h
    have h' : 2 ≤ a := by omega
    have : (2 : ℝ) ≤ a := by exact_mod_cast h'
    grind
  have hb0 : 0 ≤ b := by
    by_contra h
    have h' : b ≤ -1 := by omega
    have h'' : (b : ℝ) ≤ -1 := by exact_mod_cast h'
    nlinarith
  have hb1 : b ≤ 1 := by
    by_contra h
    have h' : 2 ≤ b := by omega
    have h'' : (2 : ℝ) ≤ b := by exact_mod_cast h'
    nlinarith
  have hc0 : 0 ≤ c := by
    by_contra h
    have h' : c ≤ -1 := by omega
    have h'' : (c : ℝ) ≤ -1 := by exact_mod_cast h'
    nlinarith
  have hc1 : c ≤ 1 := by
    by_contra h
    have h' : 2 ≤ c := by omega
    have h'' : (2 : ℝ) ≤ c := by exact_mod_cast h'
    nlinarith
  clear_value u S
  interval_cases a <;> interval_cases b <;> interval_cases c <;> simp_all

/-- The real cube root of two. -/
noncomputable def t : ℝ := (2 : ℝ) ^ ((3 : ℝ)⁻¹)

theorem t_cube : t ^ 3 = 2 := by
  unfold t
  rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
  ring

/-- The real embedding sending `θ` to the real cube root of two. -/
noncomputable def phi : Zcbrt2 →+* ℝ where
  toFun x := x.a + x.b * t + x.c * t ^ 2
  map_one' := by simp
  map_zero' := by simp
  map_add' x y := by simp; ring
  map_mul' x y := by
    simp only [mul_a, mul_b, mul_c]
    push_cast
    linear_combination (-((x.b : ℝ) * y.c + x.c * y.b) - x.c * y.c * t) * t_cube

theorem phi_apply (x : Zcbrt2) : phi x = x.a + x.b * t + x.c * t ^ 2 := rfl

theorem two_norm_eq (x : Zcbrt2) : 2 * (norm x : ℝ) = phi x *
    ((x.a - x.b * t) ^ 2 + (x.b * t - x.c * t ^ 2) ^ 2 + (x.c * t ^ 2 - x.a) ^ 2) := by
  have h6 : t ^ 6 = 4 := by grind [t_cube]
  simp only [norm, phi_apply]
  push_cast
  linear_combination (-2 * (x.b : ℝ) ^ 3 + 6 * x.a * x.b * x.c) * t_cube -
    2 * (x.c : ℝ) ^ 3 * h6

/-- Every element of norm one is a power of `θ - 1`. -/
theorem eq_eps_zpow_of_norm_one (x : Zcbrt2) (hx : norm x = 1) :
    ∃ k : ℤ, x = ((eps ^ k : Zcbrt2ˣ) : Zcbrt2) := by
  have hpos : 0 < phi x := by
    have h := two_norm_eq x
    rw [hx] at h
    by_contra hneg
    push Not at hneg
    have : phi x *
        ((x.a - x.b * t) ^ 2 + (x.b * t - x.c * t ^ 2) ^ 2 + (x.c * t ^ 2 - x.a) ^ 2) ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg hneg (by positivity)
    grind
  have htpos : 0 < t := by unfold t; positivity
  have hE' : phi ((eps⁻¹ : Zcbrt2ˣ) : Zcbrt2) = 1 + t + t ^ 2 := by
    change ((1 : ℤ) : ℝ) + ((1 : ℤ) : ℝ) * t + ((1 : ℤ) : ℝ) * t ^ 2 = _
    ring
  have hE : (1 : ℝ) < phi ((eps⁻¹ : Zcbrt2ˣ) : Zcbrt2) := by nlinarith
  obtain ⟨n, hn1, hn2⟩ := exists_mem_Ico_zpow hpos hE
  -- `y = x * eps^n` has real value in `[1, 1 + t + t²)`.
  set y : Zcbrt2 := x * ((eps ^ n : Zcbrt2ˣ) : Zcbrt2) with hy
  have hphiE : phi ((eps ^ n : Zcbrt2ˣ) : Zcbrt2) =
      (phi ((eps⁻¹ : Zcbrt2ˣ) : Zcbrt2)) ^ (-n) := by
    have h1 : ((Units.map (phi : Zcbrt2 →* ℝ) (eps ^ n) : ℝˣ) : ℝ) =
        phi ((eps ^ n : Zcbrt2ˣ) : Zcbrt2) := rfl
    have h2 : ((Units.map (phi : Zcbrt2 →* ℝ) (eps⁻¹) : ℝˣ) : ℝ) =
        phi ((eps⁻¹ : Zcbrt2ˣ) : Zcbrt2) := rfl
    rw [← h1, ← h2, ← Units.val_zpow_eq_zpow_val, ← map_zpow, inv_zpow', neg_neg]
  have hEpos : 0 < phi ((eps⁻¹ : Zcbrt2ˣ) : Zcbrt2) := by linarith
  have hy1 : 1 ≤ phi y := by
    rw [hy, map_mul, hphiE, zpow_neg]
    rw [le_mul_inv_iff₀ (zpow_pos hEpos n)]
    grind
  have hy2 : phi y < phi ((eps⁻¹ : Zcbrt2ˣ) : Zcbrt2) := by
    rw [hy, map_mul, hphiE, zpow_neg]
    rw [mul_inv_lt_iff₀ (zpow_pos hEpos n)]
    rw [zpow_add_one₀ hEpos.ne'] at hn2
    grind
  have hNy : norm y = 1 := by rw [hy, norm_mul, hx, norm_eps_zpow, mul_one]
  obtain ⟨ha, hb, hc⟩ := eq_one_of_fundamental t t_cube y.a y.b y.c hNy
    (by simpa [phi_apply] using hy1) (by rw [hE'] at hy2; simpa [phi_apply] using hy2)
  have hy_one : y = 1 := by apply Zcbrt2.ext <;> simp [ha, hb, hc]
  refine ⟨-n, ?_⟩
  have : x = y * ((eps ^ (-n) : Zcbrt2ˣ) : Zcbrt2) := by simp_all
  rw [this, hy_one, one_mul]

/-- An element of norm `±1` is `±(θ - 1)^k`. -/
theorem units (x : Zcbrt2) (hx : norm x = 1 ∨ norm x = -1) :
    ∃ k : ℤ, x = ((eps ^ k : Zcbrt2ˣ) : Zcbrt2) ∨ x = -((eps ^ k : Zcbrt2ˣ) : Zcbrt2) := by
  rcases hx with h | h
  · obtain ⟨k, hk⟩ := eq_eps_zpow_of_norm_one x h
    exact ⟨k, Or.inl hk⟩
  · obtain ⟨k, hk⟩ := eq_eps_zpow_of_norm_one (-x) (by rw [norm_neg, h]; norm_num)
    exact ⟨k, Or.inr (by rw [← hk, neg_neg])⟩

/-- Since `N(x) ≡ a - b + c (mod 3)`, an element whose norm is divisible by three is a
multiple of `1 + θ`. -/
theorem dvd_of_three_dvd_norm (x : Zcbrt2) (h : (3 : ℤ) ∣ norm x) :
    ∃ w : Zcbrt2, x = ⟨1, 1, 0⟩ * w := by
  have h3 : (3 : ℤ) ∣ x.a - x.b + x.c := by
    have key : ∀ n : ℤ, (3 : ℤ) ∣ n ^ 3 - n := by
      intro n
      have : n % 3 = 0 ∨ n % 3 = 1 ∨ n % 3 = 2 := by omega
      rcases this with h | h | h <;>
        · apply Int.dvd_of_emod_eq_zero
          simp [pow_succ, Int.sub_emod, Int.mul_emod, h]
    have e : x.a - x.b + x.c =
        norm x - (x.a ^ 3 - x.a) - 2 * (x.b ^ 3 - x.b) - 4 * (x.c ^ 3 - x.c)
          + 3 * (2 * x.a * x.b * x.c - x.b - x.c) := by simp only [norm]; ring
    rw [e]
    exact dvd_add (dvd_sub (dvd_sub (dvd_sub h (key _)) (Dvd.dvd.mul_left (key _) _))
      (Dvd.dvd.mul_left (key _) _)) (dvd_mul_right _ _)
  obtain ⟨s, hs⟩ := h3
  -- The quotient is `(1 - θ + θ²)·x / 3`.
  refine ⟨⟨s + x.b - x.c, x.c - s, s⟩, ?_⟩
  apply Zcbrt2.ext <;> simp
  linarith

end Zcbrt2

end OMALab677

/-!
# Length three

Call `n` the start of the block `n + 1, n + 2, n + 3`. Two blocks with different starts
have the same LCM only for the starts `2` and `3`, that is, for the blocks `3, 4, 5` and
`4, 5, 6`, whose LCMs are both `60`. Those blocks overlap, so disjoint blocks of length
three never share an LCM.

A collision forces the later product to be twice the earlier one, with the earlier
start even and the later start odd. With `x = n + 2` and `y = m + 2` this reads
`y³ - y = 2(x³ - x)`. Dividing out `g = gcd(x, y)` leaves `y₁³ - 2x₁³ ∈ {±1, ±3}`, so
`y₁ - x₁θ` is `±(θ - 1)^k` or `±(1 + θ)(θ - 1)^k` in `ℤ[θ]`, where `θ³ = 2`. Its
coefficient of `θ²` is zero. Writing `k = k₀ ± 9n` with `0 ≤ k₀ < 9` and expanding
`(θ - 1)^(±9) = 1 + 9D`, that coefficient vanishes only for `n = 0`: otherwise each
power of three dividing `n` would force a higher one.
-/

namespace OMALab677

namespace Three

theorem two_mul_choose_two_add (n : ℕ) : 2 * n.choose 2 + n = n * n := by
  induction n with
  | zero => simp
  | succ n ih =>
    have : (n + 1).choose 2 = n + n.choose 2 := by
      rw [Nat.choose_succ_succ, Nat.choose_one_right]
    rw [this]; nlinarith

theorem choose_two_three_mul (n : ℕ) : (3 * n).choose 2 = 9 * n.choose 2 + 3 * n := by
  have h1 := two_mul_choose_two_add (3 * n)
  have h2 := two_mul_choose_two_add n
  grind

theorem pow_three_dvd_choose_two {v n : ℕ} (h : 3 ^ v ∣ n) : 3 ^ v ∣ n.choose 2 := by
  have h2 := two_mul_choose_two_add n
  have hd : 3 ^ v ∣ n.choose 2 * 2 := by
    have : 3 ^ v ∣ n * n := Dvd.dvd.mul_right h n
    have h3 : 3 ^ v ∣ 2 * n.choose 2 + n := h2 ▸ this
    have := (Nat.dvd_add_left h).mp h3
    rwa [mul_comm]
  exact (Nat.Coprime.pow_left v (by norm_num : Nat.Coprime 3 2)).dvd_of_dvd_mul_right hd

/-- If `3^v` divides `n`, then `(1 + 9D)^n` agrees with its first three binomial terms
modulo `3^(v+5)`. -/
theorem second_order {R : Type*} [CommRing R] (D : R) : ∀ v n : ℕ, 3 ^ v ∣ n →
    ∃ γ : R, (1 + 9 * D) ^ n
      = 1 + 9 * (n : R) * D + 81 * ((n.choose 2 : ℕ) : R) * D ^ 2 + 3 ^ (v + 5) * γ := by
  intro v
  induction v with
  | zero =>
    intro n _
    induction n with
    | zero => exact ⟨0, by simp⟩
    | succ n ih =>
      obtain ⟨γ, h⟩ := ih (by simp)
      refine ⟨γ * (1 + 9 * D) + 3 * ((n.choose 2 : ℕ) : R) * D ^ 3, ?_⟩
      have hc : (n + 1).choose 2 = n + n.choose 2 := by
        rw [Nat.choose_succ_succ, Nat.choose_one_right]
      rw [pow_succ, h, hc]
      push_cast
      ring
  | succ v ih =>
    intro n hn
    obtain ⟨n', rfl⟩ : 3 ∣ n := Dvd.dvd.trans (dvd_pow_self 3 (Nat.succ_ne_zero v)) hn
    have hn' : 3 ^ v ∣ n' := by
      rw [pow_succ, mul_comm] at hn
      exact Nat.dvd_of_mul_dvd_mul_left (by norm_num) hn
    obtain ⟨γ, h⟩ := ih n' hn'
    obtain ⟨c, hc⟩ := pow_three_dvd_choose_two hn'
    obtain ⟨q, hq⟩ := hn'
    have hrel : ((n' : ℕ) : R) ^ 2 = n' + 2 * ((n'.choose 2 : ℕ) : R) := by
      have := two_mul_choose_two_add n'
      have h' : ((2 * n'.choose 2 + n' : ℕ) : R) = ((n' * n' : ℕ) : R) := by rw [this]
      grind
    rw [pow_mul', h, choose_two_three_mul]
    have hcR : ((n'.choose 2 : ℕ) : R) = 3 ^ v * (c : R) := by simp_all
    have hqR : ((n' : ℕ) : R) = 3 ^ v * (q : R) := by simp_all
    refine ⟨γ + 6 * (3 : R) ^ v * q * D * (c * D ^ 2 + 3 * γ)
      + 27 * 3 ^ v * (c * D ^ 2 + 3 * γ) ^ 2
      + (3 ^ v) ^ 2 * (q * D + 9 * c * D ^ 2 + 27 * γ) ^ 3, ?_⟩
    rw [hcR, hqR] at hrel
    push_cast
    rw [hcR, hqR]
    have e5 : (3 : R) ^ (v + 5) = 243 * 3 ^ v := by ring
    have e6 : (3 : R) ^ (v + 1 + 5) = 729 * 3 ^ v := by ring
    rw [e5, e6]
    linear_combination (243 * D ^ 2) * hrel

/-- An integer is zero if every power of three dividing it forces the next one. -/
theorem eq_zero_of_gain (n : ℤ) (h : ∀ v : ℕ, (3 : ℤ) ^ v ∣ n → (3 : ℤ) ^ (v + 1) ∣ n) :
    n = 0 := by
  have hall : ∀ v : ℕ, (3 : ℤ) ^ v ∣ n := by
    intro v
    induction v with
    | zero => simp
    | succ v ih => exact h v ih
  by_contra hne
  have hlt : n.natAbs < 3 ^ n.natAbs := Nat.lt_pow_self (by norm_num)
  have hd : (3 : ℤ) ^ n.natAbs ∣ n := hall _
  have : (3 ^ n.natAbs : ℕ) ∣ n.natAbs := by
    have := Int.natAbs_dvd_natAbs.mpr hd
    simpa [Int.natAbs_pow] using this
  exact absurd (Nat.le_of_dvd (Int.natAbs_pos.mpr hne) this) (by omega)

end Three

namespace Zcbrt2
open Three

@[simp] theorem natCast_a (n : ℕ) : ((n : Zcbrt2)).a = n := by
  induction n with
  | zero => simp
  | succ n ih => simp [ih]

@[simp] theorem natCast_b (n : ℕ) : ((n : Zcbrt2)).b = 0 := by
  induction n with
  | zero => simp
  | succ n ih => simp [ih]

@[simp] theorem natCast_c (n : ℕ) : ((n : Zcbrt2)).c = 0 := by
  induction n with
  | zero => simp
  | succ n ih => simp [ih]

/-- The `θ²` coefficient of `ν·(1 + 9nD + 81·C·D² + N·γ)`. -/
theorem c_expand (ν D γ : Zcbrt2) (n C N : ℕ) :
    (ν * (1 + 9 * (n : Zcbrt2) * D + 81 * ((C : ℕ) : Zcbrt2) * D ^ 2 + (N : Zcbrt2) * γ)).c
      = ν.c + 9 * n * (ν * D).c + 81 * C * (ν * D * D).c + N * (ν * γ).c := by
  have h9 : (9 : Zcbrt2) = ((9 : ℕ) : Zcbrt2) := by norm_num
  have h81 : (81 : Zcbrt2) = ((81 : ℕ) : Zcbrt2) := by norm_num
  rw [h9, h81, pow_two]
  simp only [mul_a, mul_b, mul_c, add_a, add_b, add_c, natCast_a, natCast_b, natCast_c,
    one_a, one_b, one_c]
  push_cast
  ring

/-- A condition on `ν` and `D` that is decidable and forces the `θ²` coefficient of
`ν·(1 + 9D)^n` to be nonzero for every `n > 0`. -/
def Good (ν D : Zcbrt2) : Prop :=
  ¬ (9 : ℤ) ∣ ν.c ∨ (¬ (81 : ℤ) ∣ ν.c ∧ (9 : ℤ) ∣ (ν * D).c) ∨
  (ν.c = 0 ∧ ¬ (3 : ℤ) ∣ (ν * D).c) ∨
  (ν.c = 0 ∧ (9 : ℤ) ∣ (ν * D).c ∧ ¬ (27 : ℤ) ∣ (ν * D).c ∧ (3 : ℤ) ∣ (ν * D * D).c)

instance (ν D : Zcbrt2) : Decidable (Good ν D) := by unfold Good; infer_instance

theorem coprime_three_pow {u : ℤ} (hu : ¬ (3 : ℤ) ∣ u) (v : ℕ) : IsCoprime ((3 : ℤ) ^ v) u :=
  IsCoprime.pow_left ((Int.prime_three.irreducible.coprime_iff_not_dvd).mpr hu)

theorem eq_zero_of_good (ν D : Zcbrt2) (hg : Good ν D) (n : ℕ)
    (h : (ν * (1 + 9 * D) ^ n).c = 0) : n = 0 ∧ ν.c = 0 := by
  rcases hg with hA | ⟨hB1, hB2⟩ | ⟨hC0, hC1⟩ | ⟨hC0, hC1, hC2, hC3⟩
  · exfalso
    obtain ⟨γ, hγ⟩ := second_order D 0 n (one_dvd _)
    have e : ((3 : Zcbrt2) ^ (0 + 5)) = ((243 : ℕ) : Zcbrt2) := by norm_num
    rw [hγ, e, c_expand] at h
    exact hA ⟨-(n * (ν * D).c + 9 * (n.choose 2) * (ν * D * D).c + 27 * (ν * γ).c),
      by push_cast at h ⊢; linarith⟩
  · exfalso
    obtain ⟨γ, hγ⟩ := second_order D 0 n (one_dvd _)
    have e : ((3 : Zcbrt2) ^ (0 + 5)) = ((243 : ℕ) : Zcbrt2) := by norm_num
    rw [hγ, e, c_expand] at h
    obtain ⟨d, hd⟩ := hB2
    exact hB1 ⟨-(n * d + (n.choose 2) * (ν * D * D).c + 3 * (ν * γ).c),
      by push_cast at h ⊢; rw [hd] at h; linarith⟩
  · refine ⟨?_, hC0⟩
    have : (n : ℤ) = 0 := by
      apply eq_zero_of_gain
      intro v hv
      have hv' : 3 ^ v ∣ n := by exact_mod_cast hv
      obtain ⟨γ, hγ⟩ := second_order D v n hv'
      obtain ⟨c', hc'⟩ := pow_three_dvd_choose_two hv'
      have e : ((3 : Zcbrt2) ^ (v + 5)) = ((3 ^ (v + 5) : ℕ) : Zcbrt2) := by push_cast; ring
      rw [hγ, e, c_expand, hC0, hc'] at h
      have hd : (3 : ℤ) ^ (v + 1) ∣ n * (ν * D).c := by
        refine ⟨-(3 * c' * (ν * D * D).c + 9 * (ν * γ).c), ?_⟩
        grind
      exact (coprime_three_pow hC1 (v + 1)).dvd_of_dvd_mul_right hd
    exact_mod_cast this
  · refine ⟨?_, hC0⟩
    have : (n : ℤ) = 0 := by
      apply eq_zero_of_gain
      intro v hv
      have hv' : 3 ^ v ∣ n := by exact_mod_cast hv
      obtain ⟨γ, hγ⟩ := second_order D v n hv'
      obtain ⟨c', hc'⟩ := pow_three_dvd_choose_two hv'
      have e : ((3 : Zcbrt2) ^ (v + 5)) = ((3 ^ (v + 5) : ℕ) : Zcbrt2) := by push_cast; ring
      rw [hγ, e, c_expand, hC0, hc'] at h
      obtain ⟨u, hu⟩ := hC1
      obtain ⟨w, hw⟩ := hC3
      have hu3 : ¬ (3 : ℤ) ∣ u := by omega
      have hd : (3 : ℤ) ^ (v + 1) ∣ n * u := by
        refine ⟨-(c' * w + (ν * γ).c), ?_⟩
        grind
      exact (coprime_three_pow hu3 (v + 1)).dvd_of_dvd_mul_right hd
    exact_mod_cast this

/-- `θ - 1`. -/
def E : Zcbrt2 := ⟨-1, 1, 0⟩

/-- `1 + θ + θ²`, the inverse of `θ - 1`. -/
def E' : Zcbrt2 := ⟨1, 1, 1⟩

/-- `(θ - 1)^9 = 1 + 9·D9`. -/
def D9 : Zcbrt2 := ⟨-18, -11, 20⟩

/-- `(θ - 1)^(-9) = 1 + 9·D9'`. -/
def D9' : Zcbrt2 := ⟨6840, 5429, 4309⟩

theorem E_pow_nine : E ^ 9 = 1 + 9 * D9 := by decide
theorem E'_pow_nine : E' ^ 9 = 1 + 9 * D9' := by decide

/-- If all nine residue classes of the exponent are good in both directions, a zero
`θ²` coefficient of `μ·(θ - 1)^k` occurs only for `0 ≤ k < 9`. -/
theorem zero_class (μ : Zcbrt2)
    (hg : ∀ k0 : Fin 9, Good (μ * E ^ k0.val) D9 ∧ Good (μ * E ^ k0.val) D9')
    (k : ℤ) (h : (μ * ((eps ^ k : Zcbrt2ˣ) : Zcbrt2)).c = 0) :
    ∃ k0 : Fin 9, k = k0.val ∧ (μ * E ^ k0.val).c = 0 := by
  have hk : k % 9 + 9 * (k / 9) = k := by omega
  have h0 : 0 ≤ k % 9 := Int.emod_nonneg k (by norm_num)
  obtain ⟨k0, hk0⟩ : ∃ k0 : ℕ, k % 9 = k0 := ⟨(k % 9).toNat, by omega⟩
  have hk0lt : k0 < 9 := by omega
  obtain ⟨n, hn | hn⟩ := Int.eq_nat_or_neg (k / 9)
  · have hk' : k = (k0 : ℤ) + 9 * (n : ℤ) := by rw [← hk0, ← hn]; omega
    have : ((eps ^ k : Zcbrt2ˣ) : Zcbrt2) = E ^ k0 * (1 + 9 * D9) ^ n := by
      rw [hk', zpow_add, zpow_mul, Units.val_mul, zpow_natCast, zpow_natCast, ← E_pow_nine]
      simp only [Units.val_pow_eq_pow_val]
      rfl
    rw [this, ← mul_assoc] at h
    obtain ⟨hn0, hc⟩ := eq_zero_of_good _ _ (hg ⟨k0, hk0lt⟩).1 n h
    exact ⟨⟨k0, hk0lt⟩, by simp [hk', hn0], hc⟩
  · have hk' : k = (k0 : ℤ) + 9 * (-(n : ℤ)) := by rw [← hk0, ← hn]; omega
    have : ((eps ^ k : Zcbrt2ˣ) : Zcbrt2) = E ^ k0 * (1 + 9 * D9') ^ n := by
      rw [hk', zpow_add, zpow_mul, Units.val_mul, zpow_neg, ← inv_zpow, zpow_natCast,
        zpow_natCast, ← E'_pow_nine]
      simp only [Units.val_pow_eq_pow_val, inv_pow]
      rfl
    rw [this, ← mul_assoc] at h
    obtain ⟨hn0, hc⟩ := eq_zero_of_good _ _ (hg ⟨k0, hk0lt⟩).2 n h
    exact ⟨⟨k0, hk0lt⟩, by simp [hk', hn0], hc⟩

theorem good_one :
    ∀ k0 : Fin 9, Good (1 * E ^ k0.val) D9 ∧ Good (1 * E ^ k0.val) D9' := by decide

theorem good_one_add_theta :
    ∀ k0 : Fin 9, Good (⟨1, 1, 0⟩ * E ^ k0.val) D9 ∧ Good (⟨1, 1, 0⟩ * E ^ k0.val) D9' := by
  decide

/-- The `θ²` coefficient of `(θ - 1)^k` vanishes only for `k = 0, 1`. -/
theorem eps_zpow_c (k : ℤ) (h : ((eps ^ k : Zcbrt2ˣ) : Zcbrt2).c = 0) : k = 0 ∨ k = 1 := by
  obtain ⟨k0, hk, hc⟩ := zero_class 1 good_one k (by simpa using h)
  have : ∀ k0 : Fin 9, ((1 : Zcbrt2) * E ^ k0.val).c = 0 → k0.val = 0 ∨ k0.val = 1 := by
    decide
  grind

/-- The `θ²` coefficient of `(1 + θ)(θ - 1)^k` vanishes only for `k = 0, 3`. -/
theorem one_add_theta_mul_eps_zpow_c (k : ℤ)
    (h : ((⟨1, 1, 0⟩ : Zcbrt2) * ((eps ^ k : Zcbrt2ˣ) : Zcbrt2)).c = 0) : k = 0 ∨ k = 3 := by
  obtain ⟨k0, hk, hc⟩ := zero_class _ good_one_add_theta k h
  have : ∀ k0 : Fin 9,
      ((⟨1, 1, 0⟩ : Zcbrt2) * E ^ k0.val).c = 0 → k0.val = 0 ∨ k0.val = 3 := by decide
  rcases this k0 hc with h | h <;> simp [hk, h]

/-- Solutions of `y³ - 2x³ = ±1`. -/
theorem thue_one (x y : ℤ) (h : y ^ 3 - 2 * x ^ 3 = 1 ∨ y ^ 3 - 2 * x ^ 3 = -1) :
    x = 0 ∨ x = 1 ∨ x = -1 := by
  have hn : norm ⟨y, -x, 0⟩ = y ^ 3 - 2 * x ^ 3 := by simp only [norm]; ring
  obtain ⟨k, hk⟩ := units ⟨y, -x, 0⟩ (by rw [hn]; exact h)
  have hc : ((eps ^ k : Zcbrt2ˣ) : Zcbrt2).c = 0 := by grind [neg_c]
  have hb : ((eps ^ k : Zcbrt2ˣ) : Zcbrt2).b = 0 ∨ ((eps ^ k : Zcbrt2ˣ) : Zcbrt2).b = 1 := by
    rcases eps_zpow_c k hc with rfl | rfl
    · left; simp
    · right; rw [zpow_one]; rfl
  rcases hk with hk | hk
  · grind
  · grind [neg_b]

/-- Solutions of `y³ - 2x³ = ±3`. -/
theorem thue_three (x y : ℤ) (h : y ^ 3 - 2 * x ^ 3 = 3 ∨ y ^ 3 - 2 * x ^ 3 = -3) :
    x = 1 ∨ x = -1 ∨ (x = 4 ∧ y = 5) ∨ (x = -4 ∧ y = -5) := by
  have hn : norm ⟨y, -x, 0⟩ = y ^ 3 - 2 * x ^ 3 := by simp only [norm]; ring
  obtain ⟨w, hw⟩ := dvd_of_three_dvd_norm ⟨y, -x, 0⟩
    (by rw [hn]; rcases h with h | h <;> rw [h]; norm_num)
  have hnw : norm w = 1 ∨ norm w = -1 := by
    have h3 : norm (⟨1, 1, 0⟩ : Zcbrt2) = 3 := by decide
    have := congrArg norm hw
    rw [hn, norm_mul, h3] at this
    omega
  obtain ⟨k, hk⟩ := units w hnw
  have hc : ((⟨1, 1, 0⟩ : Zcbrt2) * ((eps ^ k : Zcbrt2ˣ) : Zcbrt2)).c = 0 := by
    rcases hk with hk | hk
    · rw [← hk, ← hw]
    · have := congrArg Zcbrt2.c hw
      rw [hk, mul_neg] at this
      simp only [neg_c] at this
      linarith
  have e3 : ((⟨1, 1, 0⟩ : Zcbrt2) * ((eps ^ (3 : ℤ) : Zcbrt2ˣ) : Zcbrt2)) = ⟨-5, 4, 0⟩ := by tauto
  rcases one_add_theta_mul_eps_zpow_c k hc with rfl | rfl
  · rcases hk with hk | hk
    · rw [hk] at hw
      have hb := congrArg Zcbrt2.b hw
      simp at hb
      right; left; omega
    · rw [hk] at hw
      have hb := congrArg Zcbrt2.b hw
      simp at hb
      left; omega
  · rcases hk with hk | hk
    · grind
    · rw [hk, mul_neg, e3] at hw
      have hb := congrArg Zcbrt2.b hw
      have ha := congrArg Zcbrt2.a hw
      simp only [neg_a, neg_b] at hb ha
      right; right; left; constructor <;> omega

theorem odd_dvd_six (c : ℤ) (h1 : Odd c) (h2 : c ∣ 6) : c = 1 ∨ c = -1 ∨ c = 3 ∨ c = -3 := by
  have hpos : c.natAbs ∣ 6 := by simpa using Int.natAbs_dvd_natAbs.mpr h2
  have hle : c.natAbs ≤ 6 := Nat.le_of_dvd (by norm_num) hpos
  obtain ⟨j, rfl⟩ := h1
  have h3 : -4 ≤ j := by omega
  have h4 : j ≤ 2 := by omega
  interval_cases j <;> first | (norm_num at h2; done) | norm_num

/-- The integer points of `y³ - y = 2(x³ - x)` with `x ≥ 2` even and `y` odd. -/
theorem cubic_points (x y : ℤ) (hx : 2 ≤ x) (hxe : Even x) (hyo : Odd y)
    (h : y ^ 3 - y = 2 * (x ^ 3 - x)) : x = 4 ∧ y = 5 := by
  have hg : 0 < Int.gcd x y := Int.gcd_pos_of_ne_zero_left _ (by omega)
  obtain ⟨x1, y1, hco, hx1, hy1⟩ := Int.exists_gcd_one hg
  generalize hgdef : (Int.gcd x y : ℤ) = g at hx1 hy1
  have hkey : g ^ 2 * (y1 ^ 3 - 2 * x1 ^ 3) = y1 - 2 * x1 := by
    have : g * (g ^ 2 * (y1 ^ 3 - 2 * x1 ^ 3)) = g * (y1 - 2 * x1) := by grind
    nlinarith
  have hy1odd : Odd y1 := by grind
  have hcodd : Odd (y1 ^ 3 - 2 * x1 ^ 3) := Odd.sub_even hy1odd.pow (even_two_mul _)
  -- `y1³ - 2x1³` divides `y1 - 2x1`, hence `6x1³`, and it is coprime to `x1`.
  have hc6 : (y1 ^ 3 - 2 * x1 ^ 3) ∣ 6 := by
    have h1 : (y1 ^ 3 - 2 * x1 ^ 3) ∣ y1 - 2 * x1 := ⟨g ^ 2, by rw [← hkey]; ring⟩
    have h2 : (y1 ^ 3 - 2 * x1 ^ 3) ∣ 6 * x1 ^ 3 := by
      have : 6 * x1 ^ 3 = (y1 ^ 3 - 2 * x1 ^ 3)
          - (y1 - 2 * x1) * (y1 ^ 2 + 2 * x1 * y1 + 4 * x1 ^ 2) := by ring
      rw [this]; exact dvd_sub dvd_rfl (Dvd.dvd.mul_right h1 _)
    have hcop : IsCoprime (y1 ^ 3 - 2 * x1 ^ 3) (x1 ^ 3) := by
      have h0 : IsCoprime y1 x1 := (Int.isCoprime_iff_gcd_eq_one.mpr hco).symm
      have h1 : IsCoprime (y1 ^ 3) x1 := h0.pow_left
      have h2 : IsCoprime (y1 ^ 3 + x1 * (-2 * x1 ^ 2)) x1 := IsCoprime.add_mul_left_left h1 _
      have hc' : y1 ^ 3 - 2 * x1 ^ 3 = y1 ^ 3 + x1 * (-2 * x1 ^ 2) := by ring
      rw [hc']; exact h2.pow_right
    exact hcop.dvd_of_dvd_mul_right h2
  have hxne : x1 ≠ 0 := by grind
  rcases odd_dvd_six _ hcodd hc6 with hc | hc | hc | hc
  · rcases thue_one x1 y1 (Or.inl hc) with h0 | h0 | h0
    · exact absurd h0 hxne
    · grind
    · grind
  · rcases thue_one x1 y1 (Or.inr hc) with h0 | h0 | h0
    · exact absurd h0 hxne
    · grind
    · grind
  all_goals
    have h3 : y1 ^ 3 - 2 * x1 ^ 3 = 3 ∨ y1 ^ 3 - 2 * x1 ^ 3 = -3 := by omega
    rcases thue_three x1 y1 h3 with h0 | h0 | ⟨hx4, hy5⟩ | ⟨hx4, hy5⟩
    · grind
    · grind
    · rw [hx4, hy5] at hkey
      have hg1 : g = 1 := by nlinarith
      rw [hx1, hy1, hx4, hy5, hg1]; norm_num
    · rw [hx4] at hx1; nlinarith

end Zcbrt2

open Finset

/-- Product of the three entries in a block. -/
def threeBlockProduct (n : ℕ) := (n+1)*(n+2)*(n+3)

theorem lcmInterval_three_mul_defect (n : ℕ) :
    lcmInterval n 3 * Nat.gcd 2 (n+3) = threeBlockProduct n := by
  have h := lcmInterval_mul_gcd_product n 3
  simp only [prod_range_succ, prod_range_zero, Nat.one_mul, Nat.add_zero] at h
  change _ * (Nat.gcd 1 _ * Nat.gcd 1 _ * Nat.gcd 2 _) = _ at h
  simpa only [threeBlockProduct, Nat.gcd_one_left, Nat.one_mul] using h

/-- Two distinct length-three blocks have the same LCM precisely for the starts 2 and 3. -/
theorem three_collision_iff {n m : ℕ} (hlt : n < m) :
    lcmInterval m 3 = lcmInterval n 3 ↔ (n,m) = (2,3) := by
  constructor
  · intro heq
    have hn := lcmInterval_three_mul_defect n
    have hm := lcmInterval_three_mul_defect m
    rw [heq] at hm
    have hp : threeBlockProduct n < threeBlockProduct m := by
      unfold threeBlockProduct
      repeat first | apply Nat.mul_lt_mul_of_lt_of_lt | omega
    have hd : ∀ j : ℕ, Nat.gcd 2 (j+3) = 1 ∨ Nat.gcd 2 (j+3) = 2 := fun j =>
      (Nat.dvd_prime Nat.prime_two).mp (Nat.gcd_dvd_left 2 (j+3))
    rcases hd n with hdn | hdn <;> rcases hd m with hdm | hdm <;>
      rw [hdn] at hn <;> rw [hdm] at hm
    · omega
    · -- The earlier start is even, the later start is odd, and the product doubles.
      obtain ⟨j, hj⟩ : Odd (n+3) := Nat.coprime_two_left.mp hdn
      obtain ⟨i, hi⟩ : 2 ∣ m+3 := hdm ▸ Nat.gcd_dvd_right 2 (m+3)
      have hP : threeBlockProduct m = 2 * threeBlockProduct n := by omega
      have hZ : ((m:ℤ)+2)^3 - ((m:ℤ)+2) = 2 * (((n:ℤ)+2)^3 - ((n:ℤ)+2)) := by
        unfold threeBlockProduct at hP
        grind
      obtain ⟨hx, hy⟩ := Zcbrt2.cubic_points ((n:ℤ)+2) ((m:ℤ)+2) (by omega)
        ⟨(j:ℤ), by omega⟩ ⟨(i:ℤ)-1, by omega⟩ hZ
      obtain rfl : n = 2 := by omega
      obtain rfl : m = 3 := by omega
      rfl
    · omega
    · omega
  · intro h; cases h; decide

/-- Disjoint blocks of length three have different LCMs. -/
theorem erdos_677_three (m n : ℕ) (hm : m ≥ n + 3) :
    lcmInterval m 3 ≠ lcmInterval n 3 := by
  intro heq
  have h := (three_collision_iff (show n < m by omega)).mp heq
  simp only [Prod.mk.injEq] at h
  omega

end OMALab677

theorem OMA.solution : OMA.R_Erdos677_erdos_677_R1.H2 := by
  intro m n hm
  exact OMALab677.erdos_677_three m n hm
