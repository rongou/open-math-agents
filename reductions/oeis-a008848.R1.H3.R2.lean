import OMAReductions.R_oeis_a008848_R1
import Mathlib

/-!
# A008848, third conjecture. Two successive divisor sums of a square

Consider the squarefree parts of the sums of divisors of the maximal
prime powers in x. Each such part must match that of the complementary
factor, since the total product is a square.

* Part 1 forces the prime power to be 81 by the sibling Pell descent.
* Part 3 forces the exponent to be two by splitting the geometric sum
  into three equal blocks. Its base satisfies p² + p + 1 = 3u².
* Any other part gives a prime q different from 3 shared with the
  complementary sum. Repeat the argument on the full power of q in σ(x).
  Part 1 is now impossible. Parts 3 and the remaining parts lead to
  the two distinct systems H2 and H3.

If only 1 and 3 occur in the first stage, H1 is the resulting problem
on products of solutions of the Pell equation. A second descent bounds
the candidates below the 22nd iterate. Only three possible prime bases
remain in that range. The even, nonempty subsets are pairs and all three
pairs are excluded by exact divisor sums. Thus H1 only needs products
with a prime at least 23666840016182721134955337.
-/

namespace OMA.R_oeis_a008848_R1_H3_R2

open ArithmeticFunction Finset BigOperators
open OMA.S_oeis_a008848

-- The prime-power classification from the sibling step (PR #29137). The auxiliary
-- functions are scoped to this proof, with the recurrence given by Nat.rec.
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/7866666847d18f38c7ddbd2d9e3de812a2872058/proofs/oeis-a008848.R1.H1.lean#L370-L538 (via LTS Wiki)
set_option maxHeartbeats 6000000 in
lemma classify : OMA.R_oeis_a008848_R1.H1 := by
  -- Real evaluation `u * √p + v * √(p - 1)` of a pair `(u, v)`.
  -- Source: https://github.com/lefttosolve2/open-math-agents/blob/7866666847d18f38c7ddbd2d9e3de812a2872058/proofs/oeis-a008848.R1.H1.lean#L22-L23 (via LTS Wiki)
  let eval (p u v : ℕ) : ℝ :=
    (u : ℝ) * Real.sqrt (p : ℝ) + (v : ℝ) * Real.sqrt ((p - 1 : ℕ) : ℝ)

  -- Uniqueness of `(u, v)` from `u * √p + v * √(p - 1)` for a prime `p`.
  -- Source: https://github.com/lefttosolve2/open-math-agents/blob/7866666847d18f38c7ddbd2d9e3de812a2872058/proofs/oeis-a008848.R1.H1.lean#L26-L79 (via LTS Wiki)
  have eval_injective {p : ℕ} (hp : p.Prime) {u₁ v₁ u₂ v₂ : ℕ}
      (heq : eval p u₁ v₁ = eval p u₂ v₂) : u₁ = u₂ ∧ v₁ = v₂ := by
    have : Fact p.Prime := ⟨hp⟩
    have hp2 : 2 ≤ p := hp.two_le
    have hsq : ((u₁ : ℤ) - (u₂ : ℤ)) ^ 2 * (p : ℤ) = ((v₂ : ℤ) - (v₁ : ℤ)) ^ 2 * ((p - 1 : ℕ) : ℤ) := by
      have hreal : (((u₁ : ℤ) - (u₂ : ℤ)) : ℝ) * Real.sqrt (p : ℝ) =
          (((v₂ : ℤ) - (v₁ : ℤ)) : ℝ) * Real.sqrt ((p - 1 : ℕ) : ℝ) := by
        unfold eval at heq
        push_cast
        linarith
      have hsq_real : ((((u₁ : ℤ) - (u₂ : ℤ)) : ℝ) * Real.sqrt (p : ℝ)) ^ 2 =
          ((((v₂ : ℤ) - (v₁ : ℤ)) : ℝ) * Real.sqrt ((p - 1 : ℕ) : ℝ)) ^ 2 := by
        rw [hreal]
      rw [mul_pow, mul_pow, Real.sq_sqrt (Nat.cast_nonneg p), Real.sq_sqrt (Nat.cast_nonneg (p - 1))] at hsq_real
      exact_mod_cast hsq_real
    have hnat : ((u₁ : ℤ) - (u₂ : ℤ)).natAbs ^ 2 * p = ((v₂ : ℤ) - (v₁ : ℤ)).natAbs ^ 2 * (p - 1) := by
      have h1 : (((((u₁ : ℤ) - (u₂ : ℤ)).natAbs ^ 2 * p : ℕ) : ℤ)) =
          (((((v₂ : ℤ) - (v₁ : ℤ)).natAbs ^ 2 * (p - 1) : ℕ) : ℤ)) := by
        push_cast
        rw [sq_abs, sq_abs]
        exact hsq
      exact_mod_cast h1
    set a := ((u₁ : ℤ) - (u₂ : ℤ)).natAbs with ha_def
    set b := ((v₂ : ℤ) - (v₁ : ℤ)).natAbs with hb_def
    have ha0 : a = 0 := by
      by_contra hne
      have hpos : 0 < a ^ 2 * p := Nat.mul_pos (pow_pos (Nat.pos_of_ne_zero hne) 2) hp.pos
      have hbne : b ≠ 0 := by
        intro hb0
        rw [hb0] at hnat
        simp at hnat
        omega
      have hcop : ¬ p ∣ (p - 1) := by
        intro hdvd
        have hle : p ≤ p - 1 := Nat.le_of_dvd (by omega) hdvd
        omega
      have hval1 : padicValNat p (a ^ 2 * p) = 2 * padicValNat p a + 1 := by
        rw [padicValNat.mul (pow_ne_zero 2 hne) hp.ne_zero, sq, padicValNat.mul hne hne, padicValNat.self hp.one_lt]
        omega
      have hval2 : padicValNat p (b ^ 2 * (p - 1)) = 2 * padicValNat p b := by
        rw [padicValNat.mul (pow_ne_zero 2 hbne) (by omega), sq, padicValNat.mul hbne hbne,
          padicValNat.eq_zero_of_not_dvd hcop, add_zero]
        omega
      rw [hnat] at hval1
      omega
    have hb0 : b = 0 := by
      rw [ha0] at hnat
      simp at hnat
      rcases hnat with h | h
      · exact h
      · omega
    have hu : (u₁ : ℤ) - (u₂ : ℤ) = 0 := Int.natAbs_eq_zero.mp ha0
    have hv : (v₂ : ℤ) - (v₁ : ℤ) = 0 := Int.natAbs_eq_zero.mp hb0
    exact ⟨by omega, by omega⟩

  -- Recursive odd powers `(√p + √(p - 1))^(2h + 1)`.
  -- Source: https://github.com/lefttosolve2/open-math-agents/blob/7866666847d18f38c7ddbd2d9e3de812a2872058/proofs/oeis-a008848.R1.H1.lean#L82-L86 (via LTS Wiki)
  let recUV (p : ℕ) : ℕ → ℕ × ℕ :=
    Nat.rec (motive := fun _ => ℕ × ℕ) (1, 1) fun _ uv =>
      ((2 * p - 1) * uv.1 + 2 * (p - 1) * uv.2, 2 * p * uv.1 + (2 * p - 1) * uv.2)
  have recUV_succ (p h : ℕ) : recUV p (h+1) =
      ((2 * p - 1) * (recUV p h).1 + 2 * (p - 1) * (recUV p h).2,
       2 * p * (recUV p h).1 + (2 * p - 1) * (recUV p h).2) := by rfl

  -- Source: https://github.com/lefttosolve2/open-math-agents/blob/7866666847d18f38c7ddbd2d9e3de812a2872058/proofs/oeis-a008848.R1.H1.lean#L88-L112 (via LTS Wiki)
  have eval_recUV {p : ℕ} (hp : 1 ≤ p) (h : ℕ) :
      eval p (recUV p h).1 (recUV p h).2 =
        (Real.sqrt (p : ℝ) + Real.sqrt ((p - 1 : ℕ) : ℝ)) ^ (2 * h + 1) := by
    induction h with
    | zero =>
      simp [recUV, eval]
    | succ h ih =>
      have hpow : (Real.sqrt (p : ℝ) + Real.sqrt ((p - 1 : ℕ) : ℝ)) ^ (2 * (h + 1) + 1) =
          (Real.sqrt (p : ℝ) + Real.sqrt ((p - 1 : ℕ) : ℝ)) ^ (2 * h + 1) *
            (Real.sqrt (p : ℝ) + Real.sqrt ((p - 1 : ℕ) : ℝ)) ^ 2 := by
        rw [show 2 * (h + 1) + 1 = (2 * h + 1) + 2 by omega, pow_add]
      rw [hpow, ← ih]
      simp only [recUV_succ, eval]
      have hsp : Real.sqrt (p : ℝ) ^ 2 = (p : ℝ) := Real.sq_sqrt (Nat.cast_nonneg p)
      have hsp1 : Real.sqrt ((p - 1 : ℕ) : ℝ) ^ 2 = ((p - 1 : ℕ) : ℝ) :=
        Real.sq_sqrt (Nat.cast_nonneg (p - 1))
      have hcast1 : ((2 * p - 1 : ℕ) : ℝ) = (p : ℝ) + ((p - 1 : ℕ) : ℝ) := by
        have : 2 * p - 1 = p + (p - 1) := by omega
        rw [this]; push_cast; ring
      push_cast
      rw [hcast1]
      set sp := Real.sqrt (p : ℝ)
      set sp1 := Real.sqrt ((p - 1 : ℕ) : ℝ)
      rw [← hsp, ← hsp1]
      ring

  -- Binomial formula for the `√p` coordinate of `(a √p + b √(p - 1))^(2h + 1)`.
  -- Source: https://github.com/lefttosolve2/open-math-agents/blob/7866666847d18f38c7ddbd2d9e3de812a2872058/proofs/oeis-a008848.R1.H1.lean#L115-L117 (via LTS Wiki)
  let oddU (p a b h : ℕ) : ℕ :=
    ∑ r ∈ Finset.range (h + 1),
      (2 * h + 1).choose (2 * r + 1) * a ^ (2 * r + 1) * b ^ (2 * (h - r)) * p ^ r * (p - 1) ^ (h - r)

  -- Binomial formula for the `√(p - 1)` coordinate of `(a √p + b √(p - 1))^(2h + 1)`.
  -- Source: https://github.com/lefttosolve2/open-math-agents/blob/7866666847d18f38c7ddbd2d9e3de812a2872058/proofs/oeis-a008848.R1.H1.lean#L120-L122 (via LTS Wiki)
  let oddV (p a b h : ℕ) : ℕ :=
    ∑ r ∈ Finset.range (h + 1),
      (2 * h + 1).choose (2 * r) * a ^ (2 * r) * b ^ (2 * (h - r) + 1) * p ^ r * (p - 1) ^ (h - r)

  -- Source: https://github.com/lefttosolve2/open-math-agents/blob/7866666847d18f38c7ddbd2d9e3de812a2872058/proofs/oeis-a008848.R1.H1.lean#L124-L166 (via LTS Wiki)
  have eval_oddUV (p a b h : ℕ) :
      eval p (oddU p a b h) (oddV p a b h) =
        ((a : ℝ) * Real.sqrt (p : ℝ) + (b : ℝ) * Real.sqrt ((p - 1 : ℕ) : ℝ)) ^ (2 * h + 1) := by
    rw [add_pow]
    have hsp : Real.sqrt (p : ℝ) ^ 2 = (p : ℝ) := Real.sq_sqrt (Nat.cast_nonneg p)
    have hsp1 : Real.sqrt ((p - 1 : ℕ) : ℝ) ^ 2 = ((p - 1 : ℕ) : ℝ) :=
      Real.sq_sqrt (Nat.cast_nonneg (p - 1))
    have hsplit : ∀ f : ℕ → ℝ,
        ∑ k ∈ Finset.range (2 * h + 2), f k =
          (∑ r ∈ Finset.range (h + 1), f (2 * r + 1)) +
          (∑ r ∈ Finset.range (h + 1), f (2 * r)) := by
      intro f
      induction h with
      | zero =>
        simp [Finset.sum_range_succ]; ring
      | succ h ih =>
        rw [show 2 * (h + 1) + 2 = (2 * h + 2) + 2 by omega,
          Finset.sum_range_succ, Finset.sum_range_succ, ih,
          Finset.sum_range_succ (n := h + 1), Finset.sum_range_succ (n := h + 1)]
        have h1 : 2 * h + 2 = 2 * (h + 1) := by omega
        have h2 : 2 * h + 2 + 1 = 2 * (h + 1) + 1 := by omega
        rw [h1, h2]
        ring
    rw [show 2 * h + 1 + 1 = 2 * h + 2 by omega, hsplit]
    unfold eval oddU oddV
    push_cast
    rw [Finset.sum_mul, Finset.sum_mul]
    congr 1
    · refine Finset.sum_congr rfl fun r hr => ?_
      have hrle : r ≤ h := Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)
      have hsub : 2 * h - 2 * r = 2 * (h - r) := by omega
      rw [hsub, mul_pow, mul_pow, pow_succ (Real.sqrt (p : ℝ)),
        pow_mul (Real.sqrt (p : ℝ)) 2 r, hsp,
        pow_mul (Real.sqrt ((p - 1 : ℕ) : ℝ)) 2 (h - r), hsp1]
      ring
    · refine Finset.sum_congr rfl fun r hr => ?_
      have hrle : r ≤ h := Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)
      have hsub : 2 * h + 1 - 2 * r = 2 * (h - r) + 1 := by omega
      rw [hsub, mul_pow, mul_pow,
        pow_mul (Real.sqrt (p : ℝ)) 2 r, hsp,
        pow_succ (Real.sqrt ((p - 1 : ℕ) : ℝ)),
        pow_mul (Real.sqrt ((p - 1 : ℕ) : ℝ)) 2 (h - r), hsp1]
      ring

  -- Source: https://github.com/lefttosolve2/open-math-agents/blob/7866666847d18f38c7ddbd2d9e3de812a2872058/proofs/oeis-a008848.R1.H1.lean#L168-L172 (via LTS Wiki)
  have recUV_eq_oddUV {p : ℕ} (hp : p.Prime) (h : ℕ) :
      (recUV p h).1 = oddU p 1 1 h ∧ (recUV p h).2 = oddV p 1 1 h := by
    apply eval_injective hp
    rw [eval_recUV hp.one_lt.le, eval_oddUV]
    simp

  -- Source: https://github.com/lefttosolve2/open-math-agents/blob/7866666847d18f38c7ddbd2d9e3de812a2872058/proofs/oeis-a008848.R1.H1.lean#L174-L179 (via LTS Wiki)
  have oddU_dvd_self (p a b h : ℕ) : a ∣ oddU p a b h := by
    unfold oddU
    refine Finset.dvd_sum fun r _ => ?_
    have hd : a ∣ a ^ (2 * r + 1) := by
      rw [pow_succ]; exact dvd_mul_left a _
    exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right hd _) _) _) _

  -- Source: https://github.com/lefttosolve2/open-math-agents/blob/7866666847d18f38c7ddbd2d9e3de812a2872058/proofs/oeis-a008848.R1.H1.lean#L181-L194 (via LTS Wiki)
  have oddU_dvd_of_dvd {p : ℕ} (hp : p.Prime) {h₁ h₂ : ℕ} :
      oddU p 1 1 h₁ ∣ oddU p 1 1 (2 * h₁ * h₂ + h₁ + h₂) := by
    have heq : oddU p 1 1 (2 * h₁ * h₂ + h₁ + h₂) =
        oddU p (oddU p 1 1 h₁) (oddV p 1 1 h₁) h₂ := by
      refine (eval_injective hp (v₁ := oddV p 1 1 (2 * h₁ * h₂ + h₁ + h₂))
        (v₂ := oddV p (oddU p 1 1 h₁) (oddV p 1 1 h₁) h₂) ?_).1
      rw [eval_oddUV, eval_oddUV]
      change _ = (eval p (oddU p 1 1 h₁) (oddV p 1 1 h₁)) ^ (2 * h₂ + 1)
      rw [eval_oddUV]
      simp only [Nat.cast_one, one_mul, ← pow_mul]
      congr 1
      ring
    rw [heq]
    exact oddU_dvd_self p _ _ _

  -- Elementary descent parametrizing all positive solutions of `p u^2 = (p - 1) y^2 + 1`.
  -- Source: https://github.com/lefttosolve2/open-math-agents/blob/7866666847d18f38c7ddbd2d9e3de812a2872058/proofs/oeis-a008848.R1.H1.lean#L197-L290 (via LTS Wiki)
  have pell_param {p : ℕ} (hp : 3 ≤ p) :
      ∀ u y : ℕ, 0 < u → 0 < y → p * u ^ 2 = (p - 1) * y ^ 2 + 1 →
        ∃ h : ℕ, u = (recUV p h).1 ∧ y = (recUV p h).2 := by
    intro u
    induction u using Nat.strong_induction_on with
    | h u ih =>
      intro y hu hy hpell
      by_cases hu1 : u = 1
      · subst hu1
        have hy1 : y = 1 := by
          simp only [one_pow, mul_one] at hpell
          have h1 : (p - 1) * y ^ 2 = (p - 1) * 1 := by omega
          have h2 : y ^ 2 = 1 := Nat.eq_of_mul_eq_mul_left (by omega : 0 < p - 1) h1
          nlinarith
        exact ⟨0, rfl, hy1⟩
      · have hu2 : 2 ≤ u := by omega
        have hy_gt_u : u < y := by
          by_contra! hle
          have : (p - 1) * y ^ 2 ≤ (p - 1) * u ^ 2 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hle 2)
          have h1 : p * u ^ 2 = (p - 1) * u ^ 2 + u ^ 2 := by
            have : p = (p - 1) + 1 := by omega
            nlinarith
          nlinarith
        set d : ℕ := y - u with hd_def
        have hd_pos : 0 < d := by omega
        have hy_eq : y = u + d := by omega
        have hu_mul : (u : ℤ) * ((u : ℤ) - 2 * ((p - 1 : ℕ) : ℤ) * (d : ℤ)) =
            1 + ((p - 1 : ℕ) : ℤ) * (d : ℤ) ^ 2 := by
          have hp_int : (p : ℤ) * (u : ℤ) ^ 2 = ((p - 1 : ℕ) : ℤ) * ((u : ℤ) + (d : ℤ)) ^ 2 + 1 := by
            have : p * u ^ 2 = (p - 1) * (u + d) ^ 2 + 1 := by rw [← hy_eq]; exact hpell
            exact_mod_cast this
          have hp_sub : (p : ℤ) = ((p - 1 : ℕ) : ℤ) + 1 := by omega
          nlinarith
        have hu'_pos_int : 0 < (u : ℤ) - 2 * ((p - 1 : ℕ) : ℤ) * (d : ℤ) := by
          nlinarith [sq_nonneg (d : ℤ)]
        have h2pd_lt_u : 2 * (p - 1) * d < u := by
          have hcast : ((2 * (p - 1) * d : ℕ) : ℤ) < (u : ℤ) := by push_cast; linarith
          exact_mod_cast hcast
        set u' : ℕ := u - 2 * (p - 1) * d with hu'_def
        have hu'_pos : 0 < u' := by omega
        have hu'_lt_u : u' < u := by
          have : 0 < 2 * (p - 1) * d := Nat.mul_pos (Nat.mul_pos (by omega) (by omega)) hd_pos
          omega
        have hu'_lt_d : u' < d := by
          have h1 : (u : ℤ) * (u' : ℤ) = 1 + ((p - 1 : ℕ) : ℤ) * (d : ℤ) ^ 2 := by
            have hu'_cast : (u' : ℤ) = (u : ℤ) - 2 * ((p - 1 : ℕ) : ℤ) * (d : ℤ) := by
              dsimp [u']; rw [Nat.cast_sub h2pd_lt_u.le]; push_cast; ring
            rw [hu'_cast]; exact hu_mul
          have h2 : (1 : ℤ) + ((p - 1 : ℕ) : ℤ) * (d : ℤ) ^ 2 < 2 * ((p - 1 : ℕ) : ℤ) * (d : ℤ) ^ 2 := by
            have hp2 : (2 : ℤ) ≤ ((p - 1 : ℕ) : ℤ) := by omega
            have hd1 : (1 : ℤ) ≤ (d : ℤ) ^ 2 := by nlinarith
            nlinarith
          have h3 : 2 * ((p - 1 : ℕ) : ℤ) * (d : ℤ) ^ 2 < (u : ℤ) * (d : ℤ) := by
            have h2' : 2 * ((p - 1 : ℕ) : ℤ) * (d : ℤ) < (u : ℤ) := by omega
            nlinarith
          have h4 : (u : ℤ) * (u' : ℤ) < (u : ℤ) * (d : ℤ) := by linarith
          nlinarith
        set y' : ℕ := d - u' with hy'_def
        have hy'_pos : 0 < y' := by omega
        have hd_eq : d = u' + y' := by omega
        have hu_rec : u = (2 * p - 1) * u' + 2 * (p - 1) * y' := by
          have h1 : u = u' + 2 * (p - 1) * d := by omega
          have h2 : 2 * p - 1 = 1 + 2 * (p - 1) := by omega
          calc u = u' + 2 * (p - 1) * (u' + y') := by rw [h1, hd_eq]
            _ = (1 + 2 * (p - 1)) * u' + 2 * (p - 1) * y' := by ring
            _ = (2 * p - 1) * u' + 2 * (p - 1) * y' := by rw [← h2]
        have hy_rec : y = 2 * p * u' + (2 * p - 1) * y' := by
          have h2p : 2 * p = (2 * p - 1) + 1 := by omega
          have h2p1 : 2 * p - 1 = 2 * (p - 1) + 1 := by omega
          calc y = ((2 * p - 1) * u' + 2 * (p - 1) * y') + (u' + y') := by rw [hy_eq, hu_rec, hd_eq]
            _ = ((2 * p - 1) + 1) * u' + (2 * (p - 1) + 1) * y' := by ring
            _ = 2 * p * u' + (2 * p - 1) * y' := by rw [← h2p, ← h2p1]
        have hpell' : p * u' ^ 2 = (p - 1) * y' ^ 2 + 1 := by
          have h1 : (p : ℤ) * (u : ℤ) ^ 2 = ((p - 1 : ℕ) : ℤ) * (y : ℤ) ^ 2 + 1 := by exact_mod_cast hpell
          have hu_z : (u : ℤ) = (2 * (p : ℤ) - 1) * (u' : ℤ) + 2 * ((p - 1 : ℕ) : ℤ) * (y' : ℤ) := by
            have h2p : ((2 * p - 1 : ℕ) : ℤ) = 2 * (p : ℤ) - 1 := by omega
            have := congrArg (Nat.cast (R := ℤ)) hu_rec
            push_cast at this
            rw [h2p] at this
            exact this
          have hy_z : (y : ℤ) = 2 * (p : ℤ) * (u' : ℤ) + (2 * (p : ℤ) - 1) * (y' : ℤ) := by
            have h2p : ((2 * p - 1 : ℕ) : ℤ) = 2 * (p : ℤ) - 1 := by omega
            have := congrArg (Nat.cast (R := ℤ)) hy_rec
            push_cast at this
            rw [h2p] at this
            exact this
          have hp_sub : ((p - 1 : ℕ) : ℤ) = (p : ℤ) - 1 := by omega
          have hident : (p : ℤ) * (u : ℤ) ^ 2 - ((p - 1 : ℕ) : ℤ) * (y : ℤ) ^ 2 =
              (p : ℤ) * (u' : ℤ) ^ 2 - ((p - 1 : ℕ) : ℤ) * (y' : ℤ) ^ 2 := by
            rw [hu_z, hy_z, hp_sub]; ring
          have hres : (p : ℤ) * (u' : ℤ) ^ 2 = ((p - 1 : ℕ) : ℤ) * (y' : ℤ) ^ 2 + 1 := by linarith
          exact_mod_cast hres
        obtain ⟨h, hu', hy'⟩ := ih u' hu'_lt_u y' hu'_pos hy'_pos hpell'
        exact ⟨h + 1, by rw [hu_rec, hu', hy'], by rw [hy_rec, hu', hy']⟩

  -- Congruence `oddU p 1 1 h ≡ (2h + 1) * (p - 1)^h (mod p)`.
  -- Source: https://github.com/lefttosolve2/open-math-agents/blob/7866666847d18f38c7ddbd2d9e3de812a2872058/proofs/oeis-a008848.R1.H1.lean#L293-L305 (via LTS Wiki)
  have oddU_mod_p (p h : ℕ) :
      oddU p 1 1 h ≡ (2 * h + 1) * (p - 1) ^ h [MOD p] := by
    unfold oddU
    rw [Finset.sum_range_succ']
    simp only [one_pow, mul_one, pow_zero, Nat.sub_zero, mul_zero, zero_add, Nat.choose_one_right]
    have hdvd : p ∣ ∑ r ∈ Finset.range h,
        (2 * h + 1).choose (2 * (r + 1) + 1) * p ^ (r + 1) * (p - 1) ^ (h - (r + 1)) := by
      refine Finset.dvd_sum fun r _ => ?_
      have hp1 : p ∣ p ^ (r + 1) := by rw [pow_succ]; exact dvd_mul_left p _
      exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right hp1 _) _
    obtain ⟨k, hk⟩ := hdvd
    rw [hk]
    exact Nat.ModEq.add_left_cancel' 0 (by simp [Nat.ModEq, Nat.add_mod])

  -- Source: https://github.com/lefttosolve2/open-math-agents/blob/7866666847d18f38c7ddbd2d9e3de812a2872058/proofs/oeis-a008848.R1.H1.lean#L307-L317 (via LTS Wiki)
  have prime_dvd_oddU_iff {p : ℕ} (hp : p.Prime) (h : ℕ) :
      p ∣ oddU p 1 1 h ↔ p ∣ (2 * h + 1) := by
    have hmod := oddU_mod_p p h
    rw [Nat.ModEq.dvd_iff hmod dvd_rfl, hp.dvd_mul]
    have hcop : ¬ p ∣ (p - 1) ^ h := by
      intro hd
      have hp2 := hp.two_le
      have h1 : p ∣ p - 1 := hp.dvd_of_dvd_pow hd
      have hle : p ≤ p - 1 := Nat.le_of_dvd (by omega) h1
      omega
    simp [hcop]

  -- Lower bound `oddU p 1 1 h ≥ (2h + 1) * (p - 1)^h`.
  -- Source: https://github.com/lefttosolve2/open-math-agents/blob/7866666847d18f38c7ddbd2d9e3de812a2872058/proofs/oeis-a008848.R1.H1.lean#L320-L327 (via LTS Wiki)
  have oddU_ge_first_term (p h : ℕ) :
      (2 * h + 1) * (p - 1) ^ h ≤ oddU p 1 1 h := by
    unfold oddU
    have h0 : 0 ∈ Finset.range (h + 1) := Finset.mem_range.mpr (Nat.succ_pos h)
    have hle := Finset.single_le_sum (f := fun r =>
      (2 * h + 1).choose (2 * r + 1) * 1 ^ (2 * r + 1) * 1 ^ (2 * (h - r)) * p ^ r * (p - 1) ^ (h - r))
      (fun _ _ => Nat.zero_le _) h0
    simpa [Nat.choose_one_right] using hle

  -- For prime `p ≥ 5`, `oddU p 1 1 ((p - 1) / 2)` is divisible by `p` but NOT by `p^2`.
  -- Source: https://github.com/lefttosolve2/open-math-agents/blob/7866666847d18f38c7ddbd2d9e3de812a2872058/proofs/oeis-a008848.R1.H1.lean#L330-L367 (via LTS Wiki)
  have not_prime_sq_dvd_oddU_p {p : ℕ} (hp : p.Prime) (hp5 : 5 ≤ p) :
      ¬ p ^ 2 ∣ oddU p 1 1 ((p - 1) / 2) := by
    have hodd : p % 2 = 1 := hp.eq_two_or_odd.resolve_left (by omega)
    set h := (p - 1) / 2 with hh_def
    have h2h : 2 * h + 1 = p := by omega
    have hh2 : 2 ≤ h := by omega
    unfold oddU
    rw [show h + 1 = (h - 1) + 2 by omega, Finset.sum_range_succ', Finset.sum_range_succ']
    simp only [one_pow, mul_one, pow_zero, Nat.sub_zero, h2h]
    -- r = 1 term: p.choose 3 * p * (p - 1)^(h - 1), divisible by p^2 since p ∣ p.choose 3
    have hdvd1 : p ^ 2 ∣ p.choose 3 * p * (p - 1) ^ (h - 1) := by
      have hc : p ∣ p.choose 3 := hp.dvd_choose_self (by omega) (by omega)
      obtain ⟨c, hc⟩ := hc
      rw [hc, sq]
      exact ⟨c * (p - 1) ^ (h - 1), by ring⟩
    -- r ≥ 2 terms: each contains p^(r + 2) which is divisible by p^2
    have hdvd_tail : p ^ 2 ∣ ∑ r ∈ Finset.range (h - 1),
        p.choose (2 * (r + 1 + 1) + 1) * p ^ (r + 1 + 1) * (p - 1) ^ (h - (r + 1 + 1)) := by
      refine Finset.dvd_sum fun r _ => ?_
      have hp2 : p ^ 2 ∣ p ^ (r + 1 + 1) := by
        rw [show r + 1 + 1 = r + 2 by omega, pow_add]; exact dvd_mul_left _ _
      exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right hp2 _) _
    intro hdiv
    have hsum_dvd : p ^ 2 ∣ p * (p - 1) ^ h := by
      have h1 := dvd_add hdvd_tail hdvd1
      have h2 : (∑ r ∈ Finset.range (h - 1),
          p.choose (2 * (r + 1 + 1) + 1) * p ^ (r + 1 + 1) * (p - 1) ^ (h - (r + 1 + 1))) +
          p.choose 3 * p * (p - 1) ^ (h - 1) + p * (p - 1) ^ h =
          ((∑ r ∈ Finset.range (h - 1),
            p.choose (2 * (r + 1 + 1) + 1) * p ^ (r + 1 + 1) * (p - 1) ^ (h - (r + 1 + 1))) +
            p.choose 3 * p * (p - 1) ^ (h - 1)) + p * (p - 1) ^ h := by ring
      exact (Nat.dvd_add_right h1).mp (by simpa [add_assoc] using hdiv)
    have hcop : ¬ p ∣ (p - 1) ^ h := by
      intro hd
      have hle : p ≤ p - 1 := Nat.le_of_dvd (by omega) (hp.dvd_of_dvd_pow hd)
      omega
    rw [sq] at hsum_dvd
    exact hcop ((mul_dvd_mul_iff_left hp.ne_zero).mp hsum_dvd)

  intro x hx
  simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff] at hx ⊢
  rcases hx with ⟨⟨hxpos, ⟨s, hs⟩, ⟨y, hy⟩⟩, hpp⟩
  obtain ⟨p, k, hp_nat, hkpos, rfl⟩ := hpp
  have hp : p.Prime := hp_nat.nat_prime
  -- Since p^k = s * s, k is even: k = 2 * j with j ≥ 1
  have hk_even : Even k := by
    have : Fact p.Prime := ⟨hp⟩
    have hs0 : s ≠ 0 := by intro h0; rw [h0, mul_zero] at hs; exact pow_ne_zero k hp.ne_zero hs
    have hval := congrArg (padicValNat p) hs
    rw [padicValNat.prime_pow, padicValNat.mul hs0 hs0] at hval
    exact ⟨padicValNat p s, by omega⟩
  obtain ⟨j, hj⟩ := hk_even
  have hjpos : 1 ≤ j := by omega
  have h2j : k = 2 * j := by omega
  subst h2j
  -- Compute σ(p^(2j)) = ∑ i ∈ range (2j + 1), p^i and multiply by (p - 1)
  have hsigma : sigma 1 (p ^ (2 * j)) = ∑ i ∈ Finset.range (2 * j + 1), p ^ i := by
    rw [sigma_one_apply_prime_pow hp]
  have hgeom_all : ∀ n, (p - 1) * (∑ i ∈ Finset.range n, p ^ i) + 1 = p ^ n := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Finset.sum_range_succ, mul_add, pow_succ]
      have hp1 : p = (p - 1) + 1 := by have := hp.two_le; omega
      calc (p - 1) * (∑ i ∈ Finset.range n, p ^ i) + (p - 1) * p ^ n + 1
          = ((p - 1) * (∑ i ∈ Finset.range n, p ^ i) + 1) + (p - 1) * p ^ n := by ring
        _ = p ^ n + (p - 1) * p ^ n := by rw [ih]
        _ = p ^ n * ((p - 1) + 1) := by ring
        _ = p ^ n * p := by rw [← hp1]
  have hgeom : (p - 1) * (∑ i ∈ Finset.range (2 * j + 1), p ^ i) + 1 = p ^ (2 * j + 1) :=
    hgeom_all (2 * j + 1)
  have hpell : p * (p ^ j) ^ 2 = (p - 1) * y ^ 2 + 1 := by
    have hy2 : sigma 1 (p ^ (2 * j)) = y ^ 2 := by rw [hy, sq]
    rw [hsigma] at hy2
    rw [← hy2, ← pow_mul, mul_comm j 2, ← pow_succ']
    exact hgeom.symm
  -- Rule out p = 2 modulo 4
  have hp3 : 3 ≤ p := by
    by_contra! hlt
    have hp2 : p = 2 := by have := hp.two_le; omega
    subst hp2
    have h2 : 2 * (2 ^ j) ^ 2 = y ^ 2 + 1 := by simpa using hpell
    have h4 : 4 ∣ 2 * (2 ^ j) ^ 2 := by
      have : 2 ∣ 2 ^ j := dvd_pow_self 2 (by omega)
      obtain ⟨t, ht⟩ := this
      rw [ht]; exact ⟨2 * t ^ 2, by ring⟩
    have hmod : y ^ 2 % 4 = 3 := by omega
    have hsq4 : y ^ 2 % 4 = 0 ∨ y ^ 2 % 4 = 1 := by
      rcases Nat.mod_two_eq_zero_or_one y with h0 | h1
      · left; have : y = 2 * (y / 2) := by omega
        rw [this]; ring_nf; omega
      · right; have : y = 2 * (y / 2) + 1 := by omega
        rw [this]; ring_nf; omega
    omega
  -- Apply Pell parametrization
  have hypos : 0 < y := by
    by_contra! hy0
    have hyz : y = 0 := by omega
    rw [hyz] at hpell
    have : 2 ≤ p * (p ^ j) ^ 2 := by nlinarith [Nat.one_le_pow j p hp.pos]
    omega
  obtain ⟨h, hu_eq, _⟩ := pell_param hp3 (p ^ j) y (pow_pos hp.pos j) hypos hpell
  rw [(recUV_eq_oddUV hp h).1] at hu_eq
  -- p ∣ p^j = oddU p 1 1 h, so p ∣ (2h + 1)
  have hp_dvd_m : p ∣ 2 * h + 1 := by
    rw [← prime_dvd_oddU_iff hp h, ← hu_eq]
    exact dvd_pow_self p (by omega)
  -- Case 1: p ≥ 5 is impossible
  by_cases hp5 : 5 ≤ p
  · have hodd_p : p % 2 = 1 := hp.eq_two_or_odd.resolve_left (by omega)
    obtain ⟨q, hq⟩ := hp_dvd_m
    have hq_odd : q % 2 = 1 := by
      by_contra hq0
      have : 2 ∣ q := by omega
      have : 2 ∣ 2 * h + 1 := by rw [hq]; exact dvd_mul_of_dvd_right this p
      omega
    set h₁ := (p - 1) / 2
    set h₂ := (q - 1) / 2
    have hm_eq : h = 2 * h₁ * h₂ + h₁ + h₂ := by
      have : 2 * h₁ + 1 = p := by omega
      have : 2 * h₂ + 1 = q := by omega
      nlinarith
    have hdvd_Up : oddU p 1 1 h₁ ∣ p ^ j := by
      rw [hu_eq, hm_eq]
      exact oddU_dvd_of_dvd hp
    obtain ⟨a, _, ha_eq⟩ := (Nat.dvd_prime_pow hp).mp hdvd_Up
    have ha_le1 : a ≤ 1 := by
      by_contra! ha2
      have hp2_dvd : p ^ 2 ∣ oddU p 1 1 h₁ := by
        rw [ha_eq]; exact Nat.pow_dvd_pow p ha2
      exact not_prime_sq_dvd_oddU_p hp hp5 hp2_dvd
    have hUp_le_p : oddU p 1 1 h₁ ≤ p := by
      rw [ha_eq]
      rcases Nat.le_one_iff_eq_zero_or_eq_one.mp ha_le1 with rfl | rfl
      · simp; omega
      · simp
    have hUp_gt_p : p < oddU p 1 1 h₁ := by
      have hge := oddU_ge_first_term p h₁
      have h2h1 : 2 * h₁ + 1 = p := by omega
      rw [h2h1] at hge
      have hh1_ne : h₁ ≠ 0 := by dsimp [h₁]; omega
      have hpow : 1 < (p - 1) ^ h₁ := one_lt_pow₀ (by omega : 1 < p - 1) hh1_ne
      nlinarith only [hge, hpow, hp5]
    omega
  -- Case 2: p = 3
  · have hp4 : p ≠ 4 := fun h4 => by subst h4; exact absurd hp (by decide)
    have hp_eq3 : p = 3 := by omega
    subst hp_eq3
    -- First rule out 9 ∣ (2h + 1) using oddU 3 1 1 4 = 8721 = 17 * 513
    have hnot9 : ¬ 9 ∣ 2 * h + 1 := by
      intro h9
      obtain ⟨q, hq⟩ := h9
      have hq_odd : q % 2 = 1 := by
        by_contra hq0
        have : 2 ∣ q := by omega
        have : 2 ∣ 2 * h + 1 := by rw [hq]; exact dvd_mul_of_dvd_right this 9
        omega
      set h₂ := (q - 1) / 2
      have hm_eq : h = 2 * 4 * h₂ + 4 + h₂ := by omega
      have hdvd9 : oddU 3 1 1 4 ∣ 3 ^ j := by
        rw [hu_eq, hm_eq]; exact oddU_dvd_of_dvd (by decide)
      have hU9 : oddU 3 1 1 4 = 8721 := by
        rw [← (recUV_eq_oddUV (by decide : Nat.Prime 3) 4).1]; rfl
      rw [hU9] at hdvd9
      have h17 : 17 ∣ 3 ^ j := dvd_trans ⟨513, by norm_num⟩ hdvd9
      have h17_3 : 17 ∣ 3 := (by decide : Nat.Prime 17).dvd_of_dvd_pow h17
      omega
    -- Write 2h + 1 = 3 * s with s odd and ¬ 3 ∣ s
    obtain ⟨s, hs_eq⟩ := hp_dvd_m
    have hs_odd : s % 2 = 1 := by
      by_contra hs0
      have : 2 ∣ s := by omega
      have : 2 ∣ 2 * h + 1 := by rw [hs_eq]; exact dvd_mul_of_dvd_right this 3
      omega
    have hnot3s : ¬ 3 ∣ s := by
      intro h3s
      obtain ⟨t, ht⟩ := h3s
      exact hnot9 ⟨t, by linarith⟩
    set h₂ := (s - 1) / 2
    have hm_eq : h = 2 * h₂ * 1 + h₂ + 1 := by omega
    have hdvd_Us : oddU 3 1 1 h₂ ∣ 3 ^ j := by
      rw [hu_eq, hm_eq]
      exact oddU_dvd_of_dvd (by decide)
    have hnot3_Us : ¬ 3 ∣ oddU 3 1 1 h₂ := by
      rw [prime_dvd_oddU_iff (by decide)]
      have : 2 * h₂ + 1 = s := by omega
      rwa [this]
    obtain ⟨a, _, ha_eq⟩ := (Nat.dvd_prime_pow (by decide : Nat.Prime 3)).mp hdvd_Us
    have ha0 : a = 0 := by
      by_contra ha_ne
      exact hnot3_Us (by rw [ha_eq]; exact dvd_pow_self 3 ha_ne)
    have hUs1 : oddU 3 1 1 h₂ = 1 := by rw [ha_eq, ha0]; simp
    have hh2_0 : h₂ = 0 := by
      have hge := oddU_ge_first_term 3 h₂
      rw [hUs1] at hge
      have hpow : 1 ≤ (3 - 1) ^ h₂ := Nat.one_le_pow h₂ 2 (by omega)
      nlinarith only [hge, hpow]
    have hh1 : h = 1 := by omega
    have hU3 : oddU 3 1 1 1 = 9 := by
      rw [← (recUV_eq_oddUV (by decide : Nat.Prime 3) 1).1]; rfl
    rw [hh1, hU3] at hu_eq
    have hj2 : j = 2 := by
      have : 3 ^ j = 3 ^ 2 := by omega
      exact Nat.pow_right_injective (by omega) this
    rw [hj2]
    norm_num

lemma geom_identity {p : ℕ} (hp : p.Prime) (n : ℕ) :
    (∑ i ∈ range n, p ^ i) * (p - 1) + 1 = p ^ n := by
  simpa only [Nat.sub_add_cancel hp.one_lt.le] using geom_sum_mul_add (p - 1) n

lemma geom_three {p k : ℕ} (hp : p.Prime) (hk : Even k)
    (hd : 3 ∣ sigma 1 (p ^ k)) : p % 3 = 1 ∧ 3 ∣ k + 1 := by
  rw [sigma_one_apply_prime_pow hp] at hd
  have he := geom_identity hp (k+1)
  have he' : p ^ (k+1) % 3 = 1 := by
    rw [← he]
    have := dvd_mul_of_dvd_left hd (p-1)
    omega
  have hmod : p % 3 = 1 := by
    obtain ⟨j, hj⟩ := hk
    have hsq : p^2 % 3 = 0 ∨ p^2 % 3 = 1 := by
      rw [sq, Nat.mul_mod]
      have hlt : p % 3 < 3 := Nat.mod_lt _ (by decide)
      interval_cases p % 3 <;> decide
    rw [hj, ← two_mul, pow_succ, pow_mul, Nat.mul_mod, Nat.pow_mod (p^2)] at he'
    rcases hsq with h|h
    · rw [h] at he'
      cases j <;> simp_all
    · simpa [h] using he'
  refine ⟨hmod, ?_⟩
  have hm : ∀ n : ℕ, (∑ i ∈ range n, p^i) % 3 = n % 3 := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      rw [sum_range_succ, Nat.add_mod, ih, Nat.pow_mod, hmod, one_pow, ← Nat.add_mod]
  exact Nat.dvd_of_mod_eq_zero (by rw [← hm, Nat.mod_eq_zero_of_dvd hd])

-- An odd-length repunit equal to three times a square has length three.
-- Write its length as 3h. The last factor divided by 3 is 1 modulo R_h.
lemma three_square_exp (rigid : OMA.R_oeis_a008848_R1.H1)
    {p k u : ℕ} (hp : p.Prime) (hk : Even k) (hs : sigma 1 (p^k) = 3 * u^2) :
    k = 2 ∧ p % 3 = 1 ∧ p^2 + p + 1 = 3 * u^2 := by
  obtain ⟨hm,hk3⟩ := geom_three hp hk (by rw [hs]; exact dvd_mul_right _ _)
  obtain ⟨h,hh⟩ := hk3
  let R := ∑ i ∈ range h, p^i
  have hR : R * (p-1) + 1 = p^h := geom_identity hp h
  have ht : 3 ∣ p^h + 2 := by
    have : p^h % 3 = 1 := by rw [Nat.pow_mod, hm, one_pow]; decide
    omega
  obtain ⟨t,ht⟩ := ht
  have hfac : sigma 1 (p^k) = R * ((p^h)^2 + p^h + 1) := by
    rw [sigma_one_apply_prime_pow hp]
    apply Nat.eq_of_mul_eq_mul_right (show 0 < p-1 by have := hp.two_le; omega)
    apply Nat.succ.inj
    rw [Nat.succ_eq_add_one, Nat.succ_eq_add_one, geom_identity hp, hh, mul_comm 3, pow_mul]
    rw [← hR]
    ring
  have hc : (p^h)^2 + p^h + 1 = 3 * (1 + R * ((p-1) * t)) := by
    calc
      _ = 3 + R * (p-1) * (p^h + 2) := by rw [← hR]; ring
      _ = _ := by rw [ht]; ring
  have hs' : R * (1 + R * ((p-1) * t)) = u^2 := by
    apply Nat.eq_of_mul_eq_mul_left (by decide : 0 < 3)
    rw [← hs, hfac, hc]
    ring
  have hcop : R.Coprime (1 + R * ((p-1) * t)) := by
    rw [Nat.coprime_add_mul_left_right]
    exact Nat.coprime_one_right _
  obtain ⟨w, hw⟩ := exists_eq_pow_of_mul_eq_pow (Nat.isUnit_iff.mpr hcop) hs'
  have hone : h = 1 := by
    by_contra hn
    obtain ⟨j,hj⟩ := hk
    have hpos : 0 < h - 1 := by omega
    have hev : Even (h-1) := ⟨(h-1)/2, by omega⟩
    have hterm : IsTerm (p^(h-1)) := by
      refine ⟨pow_pos hp.pos _, hev.isSquare_pow p, w, ?_⟩
      rw [sigma_one_apply_prime_pow hp, show h-1+1 = h by omega, ← sq]
      exact hw
    have h81 : p^(h-1) = 81 :=
      rigid ⟨hterm, ⟨p,h-1,hp.prime,hpos,rfl⟩⟩
    have hd : p ∣ 3^4 := by
      rw [show (3:ℕ)^4 = 81 by decide, ← h81]
      exact dvd_pow_self _ hpos.ne'
    have h3 := hp.dvd_of_dvd_pow hd
    have : p = 3 := (Nat.dvd_prime (by decide : Nat.Prime 3)).mp h3 |>.resolve_left hp.ne_one
    omega
  have hk2 : k = 2 := by omega
  refine ⟨hk2, hm, ?_⟩
  rw [hk2, sigma_one_apply_prime_pow hp] at hs
  simpa [sum_range_succ, add_comm, add_left_comm, add_assoc] using hs

lemma even_exp {x : ℕ} (h : IsSquare x) (p : ℕ) : Even (x.factorization p) := by
  obtain ⟨a,rfl⟩ := h
  rw [← sq, Nat.factorization_pow, Finsupp.smul_apply, smul_eq_mul, two_mul]
  exact ⟨_,rfl⟩

lemma prime_block {x p : ℕ} (hx : IsTerm x) (hp : p ∈ x.primeFactors) :
    ∃ b : ℕ, 0 < b ∧ p.Coprime b ∧ IsSquare b ∧
      sigma 1 x = sigma 1 (p ^ x.factorization p) * sigma 1 b := by
  have hn := hx.1.ne'
  have hc := Nat.coprime_ordCompl (Nat.mem_primeFactors.mp hp).1 hn
  have hm := Nat.ordProj_mul_ordCompl_eq_self x p
  have hc' := hc.pow_left (x.factorization p)
  refine ⟨_, Nat.ordCompl_pos p hn, hc, ?_, ?_⟩
  · obtain ⟨z,hz⟩ := hx.2.1
    rw [← sq, ← hm, mul_comm] at hz
    obtain ⟨v,hv⟩ := exists_eq_pow_of_mul_eq_pow (Nat.isUnit_iff.mpr hc'.symm) hz
    exact ⟨v, by rw [hv, sq]⟩
  · exact (congrArg (sigma 1) hm.symm).trans
      (isMultiplicative_sigma.map_mul_of_coprime hc')

-- If one factor has squarefree part d, the other factor must have it too.
lemma matching_part {a b d u : ℕ} (hs : IsSquare (a*b)) (hu : 0 < u)
    (hd : Squarefree d) (ha : a = d*u^2) : ∃ v, b = d*v^2 := by
  obtain ⟨w, hw⟩ := hs
  rw [ha, ← sq] at hw
  have hdiv : u^2 ∣ w^2 := by rw [← hw]; exact dvd_mul_of_dvd_left (dvd_mul_left _ _) _
  obtain ⟨z,hz⟩ := (Nat.pow_dvd_pow_iff (by decide : 2 ≠ 0)).mp hdiv
  have he : d*b = z^2 := by
    apply Nat.eq_of_mul_eq_mul_left (pow_pos hu 2)
    rw [hz, mul_pow] at hw
    exact (show u^2 * (d*b) = d*u^2*b by ring).trans hw
  obtain ⟨v,hv⟩ := (hd.dvd_pow_iff_dvd (by decide : 2 ≠ 0)).mp
    (show d ∣ z^2 by rw [← he]; exact dvd_mul_right _ _)
  refine ⟨v, Nat.eq_of_mul_eq_mul_left (Nat.pos_of_ne_zero hd.ne_zero) ?_⟩
  rw [he, hv]
  ring

lemma squarefree_prime {d : ℕ} (hd : Squarefree d) (h1 : d ≠ 1) (h3 : d ≠ 3) :
    ∃ q : ℕ, q.Prime ∧ q ≠ 3 ∧ q ∣ d := by
  by_contra! h
  have hdiv : d ∣ 3 := by
    rw [← Nat.prod_primeFactors_of_squarefree hd]
    have hsub : d.primeFactors ⊆ ({3} : Finset ℕ) := by
      intro q hq
      obtain ⟨hp,hqd,_⟩ := Nat.mem_primeFactors.mp hq
      exact mem_singleton.mpr (by by_contra hn; exact h q hp hn hqd)
    simpa using Finset.prod_dvd_prod_of_subset _ _ (fun q : ℕ => q) hsub
  exact h3 (((Nat.dvd_prime (by decide : Nat.Prime 3)).mp hdiv).resolve_left h1)

lemma square_block (rigid : OMA.R_oeis_a008848_R1.H1)
    {p k : ℕ} (hp : p.Prime) (hk : Even k) (hpos : 0 < k)
    (hs : IsSquare (sigma 1 (p^k))) : p = 3 ∧ p^k = 81 := by
  have he : p^k = 81 :=
    rigid ⟨⟨pow_pos hp.pos _, hk.isSquare_pow p, hs⟩, ⟨p,k,hp.prime,hpos,rfl⟩⟩
  have hd : p ∣ 3^4 := by
    rw [show (3:ℕ)^4 = 81 by decide, ← he]
    exact dvd_pow_self _ hpos.ne'
  exact ⟨((Nat.dvd_prime (by decide : Nat.Prime 3)).mp
    (hp.dvd_of_dvd_pow hd)).resolve_left hp.ne_one, he⟩

-- Descend by the inverse of the fundamental unit 7 + 4√3.
set_option maxHeartbeats 1500000 in
lemma pell_gap {p u : ℕ} (hp : p.Prime) (he : p^2+p+1 = 3*u^2)
    (lt : p < 23666840016182721134955337) :
    (p = 313 ∧ u = 181) ∨ (p = 2288805793 ∧ u = 1321442641) ∨
      (p = 86136917171761 ∧ u = 49731172316281) := by
  let step : ℕ × ℕ → ℕ × ℕ := fun a =>
    (7*a.1+3+12*a.2, 4*a.1+2+7*a.2)
  let F : ℕ → ℕ × ℕ := Nat.rec (motive := fun _ => ℕ × ℕ) (1,1) (fun _ a => step a)
  have succ (n : ℕ) : F (n+1) = step (F n) := by rfl
  have mono : StrictMono (fun n => (F n).1) := by
    apply strictMono_nat_of_lt_succ
    intro n
    change (F n).1 < (F (n+1)).1
    rw [succ]
    dsimp [step]
    omega
  have descend : ∀ a b : ℕ, 0 < a → a^2+a+1 = 3*b^2 → ∃ n, F n = (a,b) := by
    intro a
    induction a using Nat.strong_induction_on with
    | h a ih =>
      intro b ha hab
      by_cases small : a < 11
      · have hb : b < 7 := by nlinarith
        have hsmall : ∀ i : Fin 11, ∀ j : Fin 7, 0 < i.val →
            i.val^2+i.val+1 = 3*j.val^2 → i.val = 1 ∧ j.val = 1 := by decide
        obtain ⟨ha1,hb1⟩ := hsmall ⟨a,small⟩ ⟨b,hb⟩ ha hab
        exact ⟨0, by change a = 1 at ha1; change b = 1 at hb1; rw [ha1,hb1]; rfl⟩
      have ha' : 12*b < 7*a+3 := by
        by_contra! h
        nlinarith [Nat.pow_le_pow_left h 2]
      have hb' : 4*a+2 ≤ 7*b := by
        by_contra! h
        nlinarith [Nat.pow_le_pow_left h.le 2]
      have hlt : 7*a+3-12*b < a := by
        have h : 6*a+3 < 12*b := by
          by_contra! h
          nlinarith [Nat.pow_le_pow_left h 2]
        omega
      let x := 7*a+3-12*b
      let y := 7*b-(4*a+2)
      have ex : x + 12*b = 7*a+3 := Nat.sub_add_cancel ha'.le
      have ey : y + (4*a+2) = 7*b := Nat.sub_add_cancel hb'
      have hxy : x^2+x+1 = 3*y^2 := by
        have eq : (x:ℤ)^2+x+1 = 3*(y:ℤ)^2 := by
          have ex' : (x:ℤ) = 7*a+3-12*b := by omega
          have ey' : (y:ℤ) = 7*b-(4*a+2) := by omega
          have hab' : (a:ℤ)^2+a+1 = 3*(b:ℤ)^2 := by exact_mod_cast hab
          rw [ex',ey']
          nlinarith only [hab']
        exact_mod_cast eq
      obtain ⟨n,hn⟩ := ih x hlt y (by omega) hxy
      refine ⟨n+1, ?_⟩
      rw [succ, hn]
      apply Prod.ext <;> dsimp [step] <;> omega
  obtain ⟨n,hn⟩ := descend p u hp.pos he
  have h22 : (F 22).1 = 23666840016182721134955337 := by decide +kernel
  have hn22 : n < 22 := by
    apply mono.lt_iff_lt.mp
    change (F n).1 < (F 22).1
    rwa [hn,h22]
  -- The gcd supplies a proper divisor of each remaining composite after 22.
  have check : ∀ i : Fin 22,
      let a := (F i.val).1
      a = 1 ∨ a = 22 ∨ (a = 313 ∧ (F i.val).2 = 181) ∨
        (a = 2288805793 ∧ (F i.val).2 = 1321442641) ∨
        (a = 86136917171761 ∧ (F i.val).2 = 49731172316281) ∨
        (1 < a.gcd 40737162862 ∧ a.gcd 40737162862 < a) := by
    decide +kernel
  have cases' := check ⟨n,hn22⟩
  simp only [hn] at cases'
  rcases cases' with h|h|h|h|h|h
  · exact (hp.ne_one h).elim
  · subst p; exact absurd hp (by decide)
  · exact Or.inl h
  · exact Or.inr (Or.inl h)
  · exact Or.inr (Or.inr h)
  · rcases (Nat.dvd_prime hp).mp (Nat.gcd_dvd_left p 40737162862) with h1|h1 <;> omega

lemma pell_restrictions {p u : ℕ} (hp : p.Prime) (hm : p % 3 = 1)
    (he : p^2 + p + 1 = 3 * u^2) :
    (p = 313 ∨ p = 2288805793 ∨ p = 86136917171761 ∨ 23666840016182721134955337 ≤ p) ∧ ¬3 ∣ u ∧ ¬11 ∣ u := by
  have h3 : ¬3 ∣ u := by
    obtain ⟨k,hk⟩ : ∃ k, p = 3*k+1 := ⟨p/3, by omega⟩
    rw [hk] at he
    have hu : u^2 = 3*k^2 + 3*k + 1 := by nlinarith
    intro hd
    have : 3 ∣ u^2 := hd.trans (dvd_pow_self u (by decide : 2 ≠ 0))
    omega
  have h11 : ¬11 ∣ u := by
    intro hd
    have hv : 11 ∣ p^2+p+1 := by
      rw [he]
      exact dvd_mul_of_dvd_right (hd.trans (dvd_pow_self u (by decide : 2 ≠ 0))) _
    rw [Nat.dvd_iff_mod_eq_zero, Nat.add_mod, Nat.add_mod (p^2), Nat.pow_mod] at hv
    have hlt : p % 11 < 11 := Nat.mod_lt _ (by decide)
    interval_cases p % 11 <;> norm_num at hv
  refine ⟨?_,h3,h11⟩
  by_cases hlt : p < 23666840016182721134955337
  · rcases pell_gap hp he hlt with h|h|h
    · exact Or.inl h.1
    · exact Or.inr (Or.inl h.1)
    · exact Or.inr (Or.inr (Or.inl h.1))
  · exact Or.inr (Or.inr (Or.inr (le_of_not_gt hlt)))

lemma pell_product {s : Finset ℕ} {f : ℕ → ℕ}
    (hf : ∀ p ∈ s, p.Prime ∧ p % 3 = 1 ∧ p^2+p+1 = 3*(f p)^2)
    {t : ℕ} (ht : t = 1 ∨ t = 121)
    (hy : IsTerm (t * ∏ p ∈ s, (3 * (f p)^2))) :
    Even s.card ∧ ∃ c v : ℕ, (c = 1 ∨ c = 133) ∧
      sigma 1 (3^s.card * (∏ p ∈ s, f p)^2) = c*v^2 := by
  let z := 3^s.card * (∏ p ∈ s, f p)^2
  have hm : IsTerm (t*z) := by
    simpa [z, prod_mul_distrib, prod_const, ← prod_pow] using hy
  have hcop : (11 : ℕ).Coprime z := by
    have h11 : Nat.Prime 11 := by decide
    apply h11.coprime_iff_not_dvd.mpr
    apply h11.not_dvd_mul
    · exact fun h => (by decide : ¬11 ∣ (3:ℕ)) (h11.dvd_of_dvd_pow h)
    · intro h
      obtain ⟨p,hp,hd⟩ := (h11.prime.dvd_finsetProd_iff f).mp (h11.dvd_of_dvd_pow h)
      obtain ⟨h1,h2,h3⟩ := hf p hp
      exact (pell_restrictions h1 h2 h3).2.2 hd
  have hz : z ≠ 0 := right_ne_zero_of_mul hm.1.ne'
  have ht0 : t ≠ 0 := left_ne_zero_of_mul hm.1.ne'
  have hev := even_exp hm.2.1 3
  have ht3 : t.factorization 3 = 0 :=
    Nat.factorization_eq_zero_of_not_dvd (by rcases ht with rfl|rfl <;> decide)
  have he : Even s.card := by
    have hn : (∏ p ∈ s, f p)^2 ≠ 0 := right_ne_zero_of_mul hz
    dsimp [z] at hev
    rw [Nat.factorization_mul ht0 hz, Finsupp.add_apply, ht3, zero_add,
      Nat.factorization_mul (by positivity) hn, Finsupp.add_apply,
      Nat.factorization_pow_self (by decide : Nat.Prime 3)] at hev
    have he2 := even_exp (show IsSquare ((∏ p ∈ s, f p)^2) from ⟨_,sq _⟩) 3
    exact (Nat.even_add.mp hev).mpr he2
  refine ⟨he, ?_⟩
  have hs := hm.2.2
  rcases ht with rfl|rfl
  · rw [one_mul] at hs
    obtain ⟨v,hv⟩ := hs
    exact ⟨1,v,Or.inl rfl,by rw [one_mul, sq v]; exact hv⟩
  · have hc : Nat.Coprime 121 z := hcop.pow_left 2
    rw [isMultiplicative_sigma.map_mul_of_coprime hc,
      show sigma 1 121 = 133 by decide] at hs
    obtain ⟨v,hv⟩ := matching_part hs (by decide : 0 < 1)
      (show Squarefree (133 : ℕ) from
        (Nat.squarefree_mul (by decide : Nat.Coprime 7 19)).mpr
          ⟨(by decide : Nat.Prime 7).prime.squarefree, (by decide : Nat.Prime 19).prime.squarefree⟩) (by decide)
    exact ⟨133,v,Or.inr rfl,hv⟩

-- Lucas certificates for the two larger prime factors in the product check.
set_option maxHeartbeats 1500000 in
lemma pell_aux_primes : Nat.Prime 1321442641 ∧ Nat.Prime 274757858101 := by
  -- Source: https://github.com/lefttosolve2/open-math-agents/blob/7866666847d18f38c7ddbd2d9e3de812a2872058/proofs/oeis-a178916.R1.H1.lean#L7-L30 (via LTS Wiki)
  let powMod (a m : ℕ) : ℕ → ℕ :=
    Nat.binaryRec (1 % m) fun b _ r =>
      let square := r * r % m
      if b then square * a % m else square

  have powMod_eq (a m e : ℕ) : powMod a m e = a ^ e % m := by
    induction e using Nat.binaryRec' with
    | zero => simp [powMod]
    | bit b n hb ih =>
      unfold powMod at ih ⊢
      rw [Nat.binaryRec_eq b n (Or.inr hb), ih]
      cases b
      · simp only [Nat.bit_false, Bool.false_eq_true, if_false]
        rw [Nat.mul_comm 2 n, pow_mul, pow_two]
        exact (Nat.mul_mod _ _ _).symm
      · simp only [Nat.bit_true, if_true]
        rw [Nat.mul_comm 2 n, pow_succ, pow_mul, pow_two]
        rw [← Nat.mul_mod (a ^ n) (a ^ n) m, Nat.mod_mul_mod]

  have powMod_eq_one_iff {a m e : ℕ} (hm : 1 < m) :
      powMod a m e = 1 ↔ (a : ZMod m) ^ e = 1 := by
    rw [powMod_eq, ← Nat.cast_pow]
    simpa only [Nat.cast_one, Nat.mod_eq_of_lt hm] using
      (ZMod.natCast_eq_natCast_iff' (a ^ e) 1 m).symm

  have test (p a : ℕ) (l : List ℕ) (hp : 1 < p) (hprod : l.prod = p-1)
      (hl : ∀ q ∈ l, q.Prime)
      (ha : powMod a p (p-1) = 1) (ht : ∀ q ∈ l, powMod a p ((p-1)/q) ≠ 1) :
      p.Prime := by
    apply lucas_primality p (a : ZMod p) ((powMod_eq_one_iff hp).mp ha)
    intro q hq hd
    rw [← hprod] at hd
    obtain ⟨r, hr, hqr⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
    obtain rfl := (Nat.prime_dvd_prime_iff_eq hq (hl r hr)).mp hqr
    exact fun h => ht _ hr ((powMod_eq_one_iff hp).mpr h)
  constructor
  · apply test 1321442641 11 [2,2,2,2,3,3,3,5,7,17,53,97] <;> decide +kernel
  · apply test 274757858101 10 [2,2,3,3,5,5,11,11,19,19,29,241] <;> decide +kernel

-- Keep the large numerical calculation separate from unfolding the divisor sum.
-- A remainder of 2 modulo 5 or 7 modulo 8 rules out a square. A nonzero
-- remainder modulo 7 rules out 133 times a square.
set_option maxHeartbeats 800000 in
lemma pair_check (g : ℕ → ℕ)
    (mul : ∀ a b, Nat.Coprime a b → g (a*b) = g a * g b)
    (s1 : g (3^2) = 13) (s2 : g (181^2) = 32943)
    (s3 : g (181^4) = 1079245805)
    (s4 : g (1321442641^2) = 1746210654774497523)
    (s5 : g (274757858101^2) = 75491880588524009184303)
    {c v : ℕ} (hc : c = 1 ∨ c = 133) {a : ℕ}
    (ha : a = 181 * 1321442641 ∨ a = 181 * 49731172316281 ∨ a = 1321442641 * 49731172316281) :
    g (3^2 * a^2) ≠ c*v^2 := by
  have aux {w : ℕ} (hn : w % 5 = 2 ∨ w % 8 = 7) (hd : w % 7 ≠ 0) : w ≠ c*v^2 := by
    intro he
    rcases hc with rfl|rfl
    · rw [he, one_mul] at hn
      rcases hn with h | h
      · rw [Nat.pow_mod] at h
        have hlt : v % 5 < 5 := Nat.mod_lt _ (by decide)
        interval_cases v % 5 <;> norm_num at h
      · rw [Nat.pow_mod] at h
        have hlt : v % 8 < 8 := Nat.mod_lt _ (by decide)
        interval_cases v % 8 <;> norm_num at h
    · rw [he] at hd
      exact hd (Nat.mod_eq_zero_of_dvd (dvd_mul_of_dvd_left (by decide : 7 ∣ (133:ℕ)) _))
  rcases ha with rfl|rfl|rfl
  · have eq : (3:ℕ)^2 * (181 * 1321442641)^2 = (3^2 * (181^2 * 1321442641^2)) := by decide +kernel
    rw [eq,
      mul _ _
        (by decide +kernel : Nat.Coprime (3^2) ((181^2 * 1321442641^2))),
      mul _ _
        (by decide +kernel : Nat.Coprime (181^2) (1321442641^2)),
      s1, s2, s4]
    apply aux <;> decide +kernel
  · have eq : (3:ℕ)^2 * (181 * 49731172316281)^2 = (3^2 * (181^4 * 274757858101^2)) := by decide +kernel
    rw [eq,
      mul _ _
        (by decide +kernel : Nat.Coprime (3^2) ((181^4 * 274757858101^2))),
      mul _ _
        (by decide +kernel : Nat.Coprime (181^4) (274757858101^2)),
      s1, s3, s5]
    apply aux <;> decide +kernel
  · have eq : (3:ℕ)^2 * (1321442641 * 49731172316281)^2 = (3^2 * (1321442641^2 * (181^2 * 274757858101^2))) := by decide +kernel
    rw [eq,
      mul _ _
        (by decide +kernel : Nat.Coprime (3^2) ((1321442641^2 * (181^2 * 274757858101^2)))),
      mul _ _
        (by decide +kernel : Nat.Coprime (1321442641^2) ((181^2 * 274757858101^2))),
      mul _ _
        (by decide +kernel : Nat.Coprime (181^2) (274757858101^2)),
      s1, s4, s2, s5]
    apply aux <;> decide +kernel

lemma pell_pairs {c v : ℕ} (hc : c = 1 ∨ c = 133) {a : ℕ}
    (ha : a = 181 * 1321442641 ∨ a = 181 * 49731172316281 ∨ a = 1321442641 * 49731172316281) :
    sigma 1 (3^2 * a^2) ≠ c*v^2 := by
  obtain ⟨hp,hq⟩ := pell_aux_primes
  have h181 : Nat.Prime 181 := by norm_num
  have sig (p : ℕ) (h : p.Prime) : sigma 1 (p^2) = p^2+p+1 := by
    rw [sigma_one_apply_prime_pow h]
    simp [sum_range_succ, add_comm, add_left_comm, add_assoc]
  have sig4 : sigma 1 (181^4) = 181^4 + 181^3 + 181^2 + 181 + 1 := by
    rw [sigma_one_apply_prime_pow h181]
    simp [sum_range_succ, add_comm]
  apply pair_check (sigma 1) (fun _ _ h => isMultiplicative_sigma.map_mul_of_coprime h)
    _ _ _ _ _ hc ha
  · rw [sig 3 (by decide)]
    decide
  · rw [sig 181 h181]
    decide
  · rw [sig4]
    decide
  · rw [sig _ hp]
    decide
  · rw [sig _ hq]
    decide

lemma pell_large {s : Finset ℕ} {f : ℕ → ℕ} {c v : ℕ}
    (hne : s.Nonempty) (hev : Even s.card)
    (hf : ∀ p ∈ s, p.Prime ∧ p % 3 = 1 ∧ p^2+p+1 = 3*(f p)^2)
    (hc : c = 1 ∨ c = 133) (he : sigma 1 (3^s.card * (∏ p ∈ s, f p)^2) = c*v^2) :
    ∃ p ∈ s, 23666840016182721134955337 ≤ p := by
  by_contra! hsmall
  have hcase (p : ℕ) (hp : p ∈ s) := pell_gap (hf p hp).1 (hf p hp).2.2 (hsmall p hp)
  have hsub : s ⊆ ({313,2288805793,86136917171761} : Finset ℕ) := by
    intro p hp
    simp only [mem_insert, mem_singleton]
    rcases hcase p hp with h|h|h <;> simp [h.1]
  have hcard : s.card = 2 := by
    have hu : s.card ≤ 3 := (card_le_card hsub).trans (by decide)
    have hl := card_pos.mpr hne
    obtain ⟨j,hj⟩ := hev
    omega
  rw [hcard] at he
  refine pell_pairs hc ?_ he
  obtain ⟨a,b,hab,rfl⟩ := card_eq_two.mp hcard
  rw [prod_pair hab]
  rcases hcase a (by simp) with ⟨ha,hfa⟩|⟨ha,hfa⟩|⟨ha,hfa⟩ <;>
    rcases hcase b (by simp) with ⟨hb,hfb⟩|⟨hb,hfb⟩|⟨hb,hfb⟩ <;>
    first | exact (hab (ha.trans hb.symm)).elim | (rw [hfa,hfb]; decide)

-- A product of Pell solutions. The coefficient 133 comes from σ(11²)
-- when the original integer has the isolated prime-power component 81.
def H1 : Prop :=
  ∀ (s : Finset ℕ) (f : ℕ → ℕ), s.Nonempty → Even s.card →
    (∃ p ∈ s, 23666840016182721134955337 ≤ p) →
    (∀ p ∈ s, p.Prime ∧
      (p = 313 ∨ p = 2288805793 ∨ p = 86136917171761 ∨ 23666840016182721134955337 ≤ p) ∧
      p % 3 = 1 ∧ p^2+p+1 = 3*(f p)^2) →
    ∀ c v : ℕ, (c = 1 ∨ c = 133) →
      sigma 1 (3^s.card * (∏ p ∈ s, f p)^2) ≠ c*v^2

-- The prime q occurs in the first shared squarefree part and itself
-- solves the Pell equation. Its exponent in the image is exactly two.
def H2 : Prop :=
  ∀ p k b d u v q m w z : ℕ,
    p.Prime → 0 < k → Even k → p.Coprime b → 0 < b → IsSquare b →
    Squarefree d → q.Prime →
    (q = 313 ∨ q = 2288805793 ∨ q = 86136917171761 ∨ 23666840016182721134955337 ≤ q) → q ∣ d →
    sigma 1 (p^k) = d*u^2 → sigma 1 b = d*v^2 →
    (d*u*v)^2 = q^2*m → q.Coprime m → IsSquare m →
    q^2+q+1 = 3*w^2 → sigma 1 m ≠ 3*z^2

-- Successive shared squarefree parts both contain a prime other than 3.
def H3 : Prop :=
  ∀ p k b d u v q j m e w z : ℕ,
    p.Prime → 0 < k → Even k → p.Coprime b → 0 < b → IsSquare b →
    Squarefree d → q.Prime → q ≠ 3 → q ∣ d →
    sigma 1 (p^k) = d*u^2 → sigma 1 b = d*v^2 →
    0 < j → Even j → (d*u*v)^2 = q^j*m → q.Coprime m → IsSquare m →
    Squarefree e → (∃ r : ℕ, r.Prime ∧ r ≠ 3 ∧ r ∣ e) →
    sigma 1 (q^j) = e*w^2 → sigma 1 m ≠ e*z^2

lemma handle_overlap (rigid : OMA.R_oeis_a008848_R1.H1) (h2 : H2) (h3 : H3)
    {x p k b d u v q : ℕ} (hy : IsTerm (sigma 1 x))
    (hp : p.Prime) (hk : 0 < k) (hev : Even k) (hc : p.Coprime b)
    (hb : 0 < b) (hsb : IsSquare b) (hd : Squarefree d)
    (hq : q.Prime) (hneq : q ≠ 3) (hqd : q ∣ d)
    (ha : sigma 1 (p^k) = d*u^2) (hs : sigma 1 b = d*v^2)
    (hprod : sigma 1 x = sigma 1 (p^k) * sigma 1 b) : False := by
  let y := sigma 1 x
  have heq : y = (d*u*v)^2 := by
    dsimp [y]
    rw [hprod, ha, hs]
    ring
  have hqy : q ∣ y := by
    rw [heq]
    exact (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left hqd u) v).trans
      (dvd_pow_self _ (by decide : 2 ≠ 0))
  let j := y.factorization q
  have hj : 0 < j := hq.factorization_pos_of_dvd hy.1.ne' hqy
  have hje : Even j := even_exp hy.2.1 q
  let m := y / q^j
  have hmul : q^j*m = y := Nat.ordProj_mul_ordCompl_eq_self y q
  have hcm : q.Coprime m := Nat.coprime_ordCompl hq hy.1.ne'
  have hsm : IsSquare m := by
    have hc' : m.Coprime (q^j) := (hcm.pow_left j).symm
    obtain ⟨a,ha'⟩ := exists_eq_pow_of_mul_eq_pow (Nat.isUnit_iff.mpr hc')
      ((mul_comm m (q^j)).trans (hmul.trans heq))
    exact ⟨a, by rw [ha',sq]⟩
  have hs2 : IsSquare (sigma 1 (q^j) * sigma 1 m) := by
    rw [← isMultiplicative_sigma.map_mul_of_coprime (hcm.pow_left j), hmul]
    exact hy.2.2
  obtain ⟨e,w,_,hw,hw',he⟩ :=
    Nat.sq_mul_squarefree_of_pos (sigma_pos 1 (q^j) (pow_ne_zero _ hq.ne_zero))
  have hwe : sigma 1 (q^j) = e*w^2 := hw'.symm.trans (mul_comm _ _)
  obtain ⟨z,hz⟩ := matching_part hs2 hw he hwe
  have h1e : e ≠ 1 := by
    intro he1
    rw [he1,one_mul] at hwe
    exact hneq (square_block rigid hq hje hj ⟨w, by rw [hwe,sq]⟩).1
  have hlink := heq.symm.trans hmul.symm
  by_cases he3 : e = 3
  · rw [he3] at hwe hz
    obtain ⟨hj2,hmod,hell⟩ := three_square_exp rigid hq hje hwe
    have hlarge := (pell_restrictions hq hmod hell).1
    rw [hj2] at hlink
    exact h2 p k b d u v q m w z hp hk hev hc hb hsb hd hq hlarge hqd ha hs
      hlink hcm hsm hell hz
  · exact h3 p k b d u v q j m e w z hp hk hev hc hb hsb hd hq hneq hqd ha hs
      hj hje hlink hcm hsm he (squarefree_prime he h1e he3) hwe hz

lemma reduce_chain (rigid : OMA.R_oeis_a008848_R1.H1) :
    H1 → H2 → H3 → OMA.R_oeis_a008848_R1.H3 := by
  intro h1 h2 h3 x hx
  obtain ⟨hx,hy⟩ := hx
  change IsTerm x at hx
  change IsTerm (sigma 1 x) at hy
  change x = 1
  have hn := hx.1.ne'
  have local_cases (p : ℕ) (hp : p ∈ x.primeFactors) :
      (p = 3 ∧ sigma 1 (p ^ x.factorization p) = 121) ∨
      ∃ u : ℕ, p % 3 = 1 ∧ p^2+p+1 = 3*u^2 ∧ sigma 1 (p ^ x.factorization p) = 3*u^2 := by
    obtain ⟨hprime,hdiv,_⟩ := Nat.mem_primeFactors.mp hp
    have hk := hprime.factorization_pos_of_dvd hn hdiv
    have hev := even_exp hx.2.1 p
    obtain ⟨d,u,_,hu,hud,hd⟩ := Nat.sq_mul_squarefree_of_pos
      (sigma_pos 1 (p ^ x.factorization p) (pow_ne_zero _ hprime.ne_zero))
    have ha : sigma 1 (p ^ x.factorization p) = d*u^2 := hud.symm.trans (mul_comm _ _)
    by_cases hd1 : d = 1
    · rw [hd1,one_mul] at ha
      obtain ⟨h3p,h81⟩ := square_block rigid hprime hev hk ⟨u, by rw [ha,sq]⟩
      exact Or.inl ⟨h3p, by rw [h81]; decide⟩
    by_cases hd3 : d = 3
    · rw [hd3] at ha
      obtain ⟨_,hmod,hell⟩ := three_square_exp rigid hprime hev ha
      exact Or.inr ⟨u,hmod,hell,ha⟩
    obtain ⟨q,hq,hneq,hqd⟩ := squarefree_prime hd hd1 hd3
    obtain ⟨b,hb,hc,hsb,hprod⟩ := prime_block hx hp
    have hs := hx.2.2
    rw [hprod] at hs
    obtain ⟨v,hv⟩ := matching_part hs hu hd ha
    exact (handle_overlap rigid h2 h3 hy hprime hk hev hc hb hsb hd hq hneq hqd ha hv hprod).elim
  let s := x.primeFactors.erase 3
  have hdata : ∀ p ∈ s, ∃ u : ℕ,
      p % 3 = 1 ∧ p^2+p+1 = 3*u^2 ∧ sigma 1 (p ^ x.factorization p) = 3*u^2 := by
    intro p hp
    obtain ⟨hne,hp'⟩ := mem_erase.mp hp
    exact (local_cases p hp').resolve_left (fun h => hne h.1)
  choose! f hf using hdata
  have hfs : ∀ p ∈ s, p.Prime ∧ p % 3 = 1 ∧ p^2+p+1 = 3*(f p)^2 := by
    intro p hp
    exact ⟨(Nat.mem_primeFactors.mp (mem_erase.mp hp).2).1,(hf p hp).1,(hf p hp).2.1⟩
  have hfac : sigma 1 x = ∏ p ∈ x.primeFactors, sigma 1 (p ^ x.factorization p) := by
    rw [IsMultiplicative.multiplicative_factorization _ isMultiplicative_sigma hn]
    rw [Finsupp.prod, Nat.support_factorization]
  have hprod : (∏ p ∈ s, sigma 1 (p ^ x.factorization p)) = ∏ p ∈ s, (3 * (f p)^2) :=
    prod_congr rfl fun p hp => (hf p hp).2.2
  have ht : ∃ t : ℕ, (t = 1 ∨ t = 121) ∧ sigma 1 x = t * ∏ p ∈ s, (3 * (f p)^2) := by
    rw [hfac, ← hprod]
    by_cases hmem : 3 ∈ x.primeFactors
    · have h121 := ((local_cases 3 hmem).resolve_right (by
        rintro ⟨_,he,_⟩
        omega)).2
      refine ⟨121, Or.inr rfl, ?_⟩
      rw [← h121]
      exact (mul_prod_erase _ _ hmem).symm
    · exact ⟨1, Or.inl rfl, by simp [s, erase_eq_of_notMem hmem]⟩
  obtain ⟨t,ht,heq⟩ := ht
  rw [heq] at hy
  rcases s.eq_empty_or_nonempty with hempty|hne
  · rw [hempty,prod_empty,mul_one] at hy heq
    rcases ht with rfl|rfl
    · by_contra hne
      obtain ⟨p,hp,hpd⟩ := Nat.exists_prime_and_dvd hne
      have hmem := Nat.mem_primeFactors.mpr ⟨hp,hpd,hn⟩
      have hp3 : p = 3 := by
        by_contra hne3
        have hps : p ∈ s := mem_erase.mpr ⟨hne3,hmem⟩
        rw [hempty] at hps
        exact notMem_empty _ hps
      subst p
      have h121 := ((local_cases 3 hmem).resolve_right (by rintro ⟨_,he,_⟩; omega)).2
      obtain ⟨b,_,_,_,hb⟩ := prime_block hx hmem
      rw [h121, heq] at hb
      omega
    · exact absurd hy.2.2 (by decide +kernel)
  · obtain ⟨hev,c,v,hc,hv⟩ := pell_product hfs ht hy
    refine (h1 s f hne hev (pell_large hne hev hfs hc hv) ?_ c v hc hv).elim
    intro p hp
    obtain ⟨hp',hm,he⟩ := hfs p hp
    exact ⟨hp',(pell_restrictions hp' hm he).1,hm,he⟩

theorem main : H1 → H2 → H3 → OMA.R_oeis_a008848_R1.H3 :=
  reduce_chain classify

end OMA.R_oeis_a008848_R1_H3_R2
