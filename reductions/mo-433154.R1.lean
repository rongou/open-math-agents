import OMAStatements.S_mo_433154
import Mathlib.Analysis.Real.OfDigits
import Mathlib.Algebra.AlgebraicCard
import Mathlib.NumberTheory.Real.Irrational
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.RingTheory.Algebraic.Integral
import Mathlib.Tactic

/-!
# Decimal interlacement and transposition of digit pairs

Write `u` and `v` for the inputs' decimal digits evaluated in base 100.
The two orders of interlacement have values `z = 10 * u + v` and
`w = 10 * v + u`. If both are algebraic, `u = (10 * z - w) / 99` is
algebraic, so the single-stream base change in H1 applies. H2 concerns
algebraic irrational outputs for which transposition gives a transcendental value.
The converse uses diagonal interlacements for H1 and digit recovery for H2.

The rational-output observation comes from the desk notes by bepolabs and
sarrazola. Sarrazola also described the sum of the two spaced digit streams.
The positional-expansion lemmas use Mathlib's `Mathlib.Analysis.Real.OfDigits`.
-/

-- Uses note #449116
-- Uses note #450973
-- Uses note #483321

namespace OMA.R_mo_433154_R1

open OMA.S_mo_433154

/-- The single-stream question only involves irrational algebraic points in the
base-100 set with allowed digits 0 through 9. -/
def H1 : Prop :=
  ∀ a : ℕ → Fin 10,
    let u := Real.ofDigits (fun n ↦ (a n).castLE (by decide : 10 ≤ 100))
    Irrational u → IsAlgebraic ℚ u → IsAlgebraic ℚ (Real.ofDigits a)

/-- In the remaining case, swapping the two decimal places of each base-100
digit of an algebraic irrational gives a transcendental number. -/
def H2 : Prop :=
  ∀ z ∈ Set.Ico (0 : ℝ) 1, Irrational z → IsAlgebraic ℚ z →
    let p : ℕ → Fin 10 × Fin 10 := fun n ↦ finProdFinEquiv.symm (z.digits 100 n)
    Transcendental ℚ (Real.ofDigits (fun n ↦ finProdFinEquiv (p n).swap)) →
      IsAlgebraic ℚ (Real.ofDigits (fun n ↦ (p n).1)) ∨
      IsAlgebraic ℚ (Real.ofDigits (fun n ↦ (p n).2))

/-- Each base-100 digit packs the next decimal digit of each input. -/
theorem interleave_eq_blocks (x y : ℝ) :
    interleave x y = Real.ofDigits (fun n ↦ finProdFinEquiv (x.digits 10 n, y.digits 10 n)) := by
  apply tsum_congr
  intro n
  have hx : (x.digits 10 n).val = decimalDigit x n := rfl
  have hy : (y.digits 10 n).val = decimalDigit y n := rfl
  simp only [Real.ofDigitsTerm, finProdFinEquiv_apply_val, hx, hy, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat]
  rw [show (10 : ℝ) * 10 = 10 ^ 2 by norm_num, ← pow_mul, Nat.mul_add]
  ring

/-- The decimal tail after a canonical prefix has value strictly below one. -/
private theorem canonical_tail_lt_one {x : ℝ} (hx : x ∈ Set.Ico 0 1) (n : ℕ) :
    Real.ofDigits (fun i ↦ x.digits 10 (i + n)) < 1 := by
  have h := Real.ofDigits_eq_sum_add_ofDigits (x.digits 10) n
  rw [Real.ofDigits_digits (by decide) hx] at h
  have h' := congrArg ((10 : ℝ) ^ n * ·) h
  have hfloor := Real.ofDigits_digits_sum_eq (b := 10) hx n
  norm_num only [Nat.cast_ofNat] at hfloor h'
  simp only [mul_add, ← mul_assoc, mul_inv_cancel₀ (by positivity : (10 : ℝ) ^ n ≠ 0),
    one_mul] at h'
  rw [hfloor] at h'
  linarith [Nat.lt_floor_add_one ((10 : ℝ) ^ n * x)]

private theorem block_tail_lt_one {x : ℝ} (hx : x ∈ Set.Ico 0 1) (y : ℝ) (n : ℕ) :
    Real.ofDigits (fun i ↦ finProdFinEquiv (x.digits 10 (i + n), y.digits 10 (i + n))) < 1 := by
  obtain ⟨j, hj⟩ : ∃ j, (x.digits 10 (j + n)).val < 9 := by
    by_contra! hall
    have heq : (fun i ↦ x.digits 10 (i + n)) = fun _ ↦ Fin.last 9 := by
      funext i
      apply Fin.ext
      have := hall i
      have := (x.digits 10 (i + n)).isLt
      change _ = 9
      omega
    have ht := canonical_tail_lt_one hx n
    rw [heq, Real.ofDigits_const_last_eq_one] at ht
    exact lt_irrefl _ ht
  rw [← Real.ofDigits_const_last_eq_one 99]
  apply Summable.tsum_lt_tsum (i := j) _ _ Real.summable_ofDigitsTerm Real.summable_ofDigitsTerm
  · intro i
    apply mul_le_mul_of_nonneg_right _ (by positivity)
    change ((finProdFinEquiv (_, _)).val : ℝ) ≤ (99 : ℕ)
    exact_mod_cast (show (finProdFinEquiv (x.digits 10 (i + n), y.digits 10 (i + n))).val ≤ 99 from
      Nat.le_of_lt_succ (Fin.isLt _))
  · apply mul_lt_mul_of_pos_right _ (by positivity)
    change ((finProdFinEquiv (_, _)).val : ℝ) < (99 : ℕ)
    have := (y.digits 10 (j + n)).isLt
    exact_mod_cast (show (finProdFinEquiv (x.digits 10 (j + n), y.digits 10 (j + n))).val < 99 by
      change (y.digits 10 (j + n)).val + 10 * (x.digits 10 (j + n)).val < 99
      omega)

private theorem tail_step {b : ℕ} (hb : 0 < b) (a : ℕ → Fin b) (n : ℕ) :
    (b : ℝ) * Real.ofDigits (fun i ↦ a (i + n)) =
      (a n).val + Real.ofDigits (fun i ↦ a (i + (n + 1))) := by
  rw [Real.ofDigits_eq_sum_add_ofDigits (fun i ↦ a (i + n)) 1]
  simp only [Finset.sum_range_one, Real.ofDigitsTerm, zero_add, pow_one,
    mul_add, ← mul_assoc, mul_inv_cancel₀ (by positivity : (b : ℝ) ≠ 0), one_mul]
  simp only [Nat.add_right_comm _ 1 n, Nat.add_assoc]
  field_simp

private theorem prefix_and_tail {b : ℕ} (hb : 0 < b) (a : ℕ → Fin b) (n : ℕ) :
    ∃ p : ℕ, (b : ℝ) ^ n * Real.ofDigits a =
      p + Real.ofDigits (fun i ↦ a (i + n)) := by
  induction n with
  | zero => exact ⟨0, by simp⟩
  | succ n ih =>
    obtain ⟨p, hp⟩ := ih
    refine ⟨b * p + (a n).val, ?_⟩
    rw [pow_succ', mul_assoc, hp, mul_add, tail_step hb]
    push_cast
    ring

private theorem digits_ofDigits_of_tails_lt_one {b : ℕ} [NeZero b] (a : ℕ → Fin b)
    (ht : ∀ n, Real.ofDigits (fun i ↦ a (i + n)) < 1) (n : ℕ) :
    (Real.ofDigits a).digits b n = a n := by
  obtain ⟨p, hp⟩ := prefix_and_tail (NeZero.pos b) a n
  have ht0 := Real.ofDigits_nonneg (fun i ↦ a (i + (n + 1)))
  have hfloor : ⌊Real.ofDigits a * (b : ℝ) ^ (n + 1)⌋₊ = b * p + (a n).val := by
    rw [mul_comm, pow_succ', mul_assoc, hp, mul_add, tail_step (NeZero.pos b)]
    apply (Nat.floor_eq_iff (by positivity)).mpr
    push_cast
    constructor <;> linarith [ht (n + 1)]
  apply Fin.ext
  change ⌊Real.ofDigits a * (b : ℝ) ^ (n + 1)⌋₊ % b = (a n).val
  rw [hfloor, Nat.mul_add_mod_self_left, Nat.mod_eq_of_lt (a n).isLt]

private theorem digits_ofDigits_of_irrational {b : ℕ} [NeZero b] (a : ℕ → Fin b)
    (ha : Irrational (Real.ofDigits a)) : (Real.ofDigits a).digits b = a := by
  funext n
  apply digits_ofDigits_of_tails_lt_one
  intro j
  apply lt_of_le_of_ne (Real.ofDigits_le_one _)
  intro hone
  obtain ⟨p, hp⟩ := prefix_and_tail (NeZero.pos b) a j
  rw [hone] at hp
  apply ha
  refine ⟨((p : ℚ) + 1) / (b : ℚ) ^ j, ?_⟩
  push_cast
  apply (div_eq_iff (pow_ne_zero _ (Nat.cast_ne_zero.mpr (NeZero.ne b)))).mpr
  rw [mul_comm, hp]

/-- Canonical input streams can be read back as base-100 digits of the output. -/
theorem digits_interleave {x : ℝ} (hx : x ∈ Set.Ico 0 1) (y : ℝ) (n : ℕ) :
    (interleave x y).digits 100 n = finProdFinEquiv (x.digits 10 n, y.digits 10 n) := by
  rw [interleave_eq_blocks]
  exact digits_ofDigits_of_tails_lt_one _ (block_tail_lt_one hx y) n

theorem projections_interleave {x y : ℝ} (hx : x ∈ Set.Ico 0 1) (hy : y ∈ Set.Ico 0 1) :
    Real.ofDigits (fun n ↦ ((interleave x y).digits 100 n).divNat (m := 10) (n := 10)) = x ∧
    Real.ofDigits (fun n ↦ ((interleave x y).digits 100 n).modNat (m := 10) (n := 10)) = y := by
  have h (n : ℕ) : (finProdFinEquiv.symm ((interleave x y).digits 100 n) : Fin 10 × Fin 10) =
      (x.digits 10 n, y.digits 10 n) := by
    rw [digits_interleave hx, Equiv.symm_apply_apply]
  constructor
  · change Real.ofDigits (fun n ↦ (finProdFinEquiv.symm ((interleave x y).digits 100 n) :
        Fin 10 × Fin 10).1) = x
    simp only [h, Real.ofDigits_digits (b := 10) (by decide) hx]
  · change Real.ofDigits (fun n ↦ (finProdFinEquiv.symm ((interleave x y).digits 100 n) :
        Fin 10 × Fin 10).2) = y
    simp only [h, Real.ofDigits_digits (b := 10) (by decide) hy]

/-- A single countable set works for both coordinates, uniformly over all partners. -/
theorem countable_exceptional_inputs :
    ∃ E : Set ℝ, E.Countable ∧ ∀ x ∈ Set.Ico (0 : ℝ) 1, ∀ y ∈ Set.Ico (0 : ℝ) 1,
      x ∉ E ∨ y ∉ E → Transcendental ℚ (interleave x y) := by
  let A : Set ℝ := {z | IsAlgebraic ℚ z}
  let P (f : Fin 100 → Fin 10) (z : ℝ) := Real.ofDigits (fun n ↦ f (z.digits 100 n))
  refine ⟨P (Fin.divNat (m := 10) (n := 10)) '' A ∪ P (Fin.modNat (m := 10) (n := 10)) '' A,
    ((Algebraic.countable ℚ ℝ).image _).union ((Algebraic.countable ℚ ℝ).image _), ?_⟩
  intro x hx y hy hxy hz
  obtain ⟨h₁, h₂⟩ := projections_interleave hx hy
  exact hxy.elim (fun hx' ↦ hx' (Or.inl ⟨_, hz, h₁⟩)) (fun hy' ↦ hy' (Or.inr ⟨_, hz, h₂⟩))

private theorem rational_of_repeated_tails {b : ℕ} (hb : 1 < b) {a : ℕ → Fin b}
    {i j : ℕ} (hij : i < j) (h : ∀ k, a (k + i) = a (k + j)) :
    ∃ q : ℚ, (q : ℝ) = Real.ofDigits a := by
  obtain ⟨pi, hi⟩ := prefix_and_tail (by omega : 0 < b) a i
  obtain ⟨pj, hj⟩ := prefix_and_tail (by omega : 0 < b) a j
  rw [funext h] at hi
  refine ⟨((pj : ℚ) - pi) / ((b : ℚ) ^ j - (b : ℚ) ^ i), ?_⟩
  push_cast
  have hpow : (b : ℝ) ^ i < (b : ℝ) ^ j :=
    pow_lt_pow_right₀ (by exact_mod_cast hb) hij
  apply (div_eq_iff (sub_ne_zero.mpr hpow.ne')).mpr
  linarith

/-- Two equal residues of the scaled numerator give identical tails in long division. -/
private theorem rational_digits_repeat (b : ℕ) [NeZero b] (q : ℚ) (hq : 0 ≤ q) :
    ∃ i j : ℕ, i < j ∧ ∀ k, (q : ℝ).digits b (k + i) = (q : ℝ).digits b (k + j) := by
  let N := q.num.toNat
  let D := q.den
  have hD : 0 < D := q.den_pos
  have hb : 0 < b := NeZero.pos b
  have hq' : (q : ℝ) = (N : ℝ) / D := by
    rw [Rat.cast_def]
    congr 1
    exact_mod_cast (Int.toNat_of_nonneg (Rat.num_nonneg.mpr hq)).symm
  let s (n : ℕ) := N * b ^ (n + 1)
  have digit (n : ℕ) : ((q : ℝ).digits b n).val = (s n % (D * b)) / D := by
    change ⌊(q : ℝ) * (b : ℝ) ^ (n + 1)⌋₊ % b = _
    rw [Nat.mod_mul_right_div_self]
    congr 1
    have heq : (q : ℝ) * (b : ℝ) ^ (n + 1) = (s n : ℝ) / D := by
      simp only [hq', s, Nat.cast_mul, Nat.cast_pow]
      ring
    rw [heq, ← Nat.mul_cast_floor_div_cancel hD.ne', div_mul_cancel₀ _ (by positivity),
      Nat.floor_natCast]
  obtain ⟨i, j, hij, hs⟩ := Set.Finite.exists_lt_map_eq_of_forall_mem
    (f := fun n : ℕ ↦ s n % (D * b)) (fun n ↦ Set.mem_Iio.mpr (Nat.mod_lt _ (Nat.mul_pos hD hb)))
    (Set.finite_Iio _)
  refine ⟨i, j, hij, fun k ↦ Fin.ext ?_⟩
  rw [digit, digit]
  have hmod : s i ≡ s j [MOD D * b] := hs
  have hm := hmod.mul_right (b ^ k)
  have shift (t : ℕ) : s (k + t) = s t * b ^ k := by
    dsimp [s]
    rw [show k + t + 1 = (t + 1) + k by omega, pow_add, mul_assoc]
  rw [shift, shift]
  exact congrArg (· / D) hm

/-- Any digit-by-digit recoding of a nonnegative rational remains rational, even across bases. -/
theorem rational_digit_map {b c : ℕ} [NeZero b] (hc : 1 < c) (f : Fin b → Fin c)
    (q : ℚ) (hq : 0 ≤ q) :
    ∃ r : ℚ, (r : ℝ) = Real.ofDigits (fun n ↦ f ((q : ℝ).digits b n)) := by
  obtain ⟨i, j, hij, h⟩ := rational_digits_repeat b q hq
  exact rational_of_repeated_tails hc hij (fun k ↦ congrArg f (h k))

theorem irrational_interleave {x y : ℝ} (hx : x ∈ Set.Ico 0 1) (hy : y ∈ Set.Ico 0 1)
    (h : Irrational x ∨ Irrational y) : Irrational (interleave x y) := by
  rintro ⟨q, hq⟩
  have hn : 0 ≤ q := by
    have hz : 0 ≤ interleave x y := interleave_eq_blocks x y ▸ Real.ofDigits_nonneg _
    exact_mod_cast hq.symm ▸ hz
  obtain ⟨h₁, h₂⟩ := projections_interleave hx hy
  rw [← hq] at h₁ h₂
  obtain ⟨r, hr⟩ := rational_digit_map (by decide : 1 < 10) (Fin.divNat (m := 10) (n := 10)) q hn
  obtain ⟨s, hs⟩ := rational_digit_map (by decide : 1 < 10) (Fin.modNat (m := 10) (n := 10)) q hn
  exact h.elim (fun h ↦ h ⟨r, hr.trans h₁⟩) (fun h ↦ h ⟨s, hs.trans h₂⟩)

/-- Reading paired digits is a rational linear combination of their two sparse readings. -/
theorem paired_value (a b : ℕ → Fin 10) :
    Real.ofDigits (fun n ↦ finProdFinEquiv (a n, b n)) =
      10 * Real.ofDigits (fun n ↦ (a n).castLE (by decide : 10 ≤ 100)) +
      Real.ofDigits (fun n ↦ (b n).castLE (by decide : 10 ≤ 100)) := by
  let f := Real.ofDigitsTerm (fun n ↦ (a n).castLE (by decide : 10 ≤ 100))
  let g := Real.ofDigitsTerm (fun n ↦ (b n).castLE (by decide : 10 ≤ 100))
  have hf : Summable f := Real.summable_ofDigitsTerm
  have hg : Summable g := Real.summable_ofDigitsTerm
  calc
    _ = ∑' n, (10 * f n + g n) := by
      apply tsum_congr
      intro n
      simp only [Real.ofDigitsTerm, finProdFinEquiv_apply_val, Nat.cast_add, Nat.cast_mul,
        Nat.cast_ofNat, f, g, Fin.val_castLE]
      norm_num
      ring
    _ = _ := by rw [(hf.mul_left 10).tsum_add hg, tsum_mul_left]; rfl

/-- The output is rational exactly when both inputs are rational. -/
theorem irrational_interleave_iff {x y : ℝ} (hx : x ∈ Set.Ico 0 1) (hy : y ∈ Set.Ico 0 1) :
    Irrational (interleave x y) ↔ Irrational x ∨ Irrational y := by
  refine ⟨?_, irrational_interleave hx hy⟩
  intro hz
  by_contra! h
  obtain ⟨q, rfl⟩ := exists_rat_of_not_irrational h.1
  obtain ⟨r, rfl⟩ := exists_rat_of_not_irrational h.2
  have hq : 0 ≤ q := by exact_mod_cast hx.1
  have hr : 0 ≤ r := by exact_mod_cast hy.1
  let widen := Fin.castLE (by decide : 10 ≤ 100)
  obtain ⟨u, hu⟩ := rational_digit_map (by decide : 1 < 100) widen q hq
  obtain ⟨v, hv⟩ := rational_digit_map (by decide : 1 < 100) widen r hr
  apply hz
  refine ⟨10 * u + v, ?_⟩
  rw [interleave_eq_blocks, paired_value]
  push_cast
  rw [hu, hv]

private theorem zero_interleave (x : ℝ) :
    interleave 0 x = Real.ofDigits (fun n ↦ (x.digits 10 n).castLE (by decide : 10 ≤ 100)) := by
  rw [interleave_eq_blocks]
  apply congrArg Real.ofDigits
  funext n
  apply Fin.ext
  change (x.digits 10 n).val + 10 * ((0 : ℝ).digits 10 n).val = (x.digits 10 n).val
  simp [Real.digits]

theorem main : H1 → H2 → type_of% @OMA.S_mo_433154.main := by
  intro single asymmetric x y hx0 hx1 hy0 hy1 hxt hyt hz
  have hx : x ∈ Set.Ico 0 1 := ⟨hx0, hx1⟩
  have hy : y ∈ Set.Ico 0 1 := ⟨hy0, hy1⟩
  let z := interleave x y
  let w := interleave y x
  let u := Real.ofDigits (fun n ↦ (x.digits 10 n).castLE (by decide : 10 ≤ 100))
  let v := Real.ofDigits (fun n ↦ (y.digits 10 n).castLE (by decide : 10 ≤ 100))
  have hzv : z = 10 * u + v := (interleave_eq_blocks x y).trans (paired_value _ _)
  have hwv : w = 10 * v + u := (interleave_eq_blocks y x).trans (paired_value _ _)
  by_cases hw : IsAlgebraic ℚ w
  · have hu : u = ((1 / 99 : ℚ) : ℝ) * (10 * z - w) := by
      rw [hzv, hwv]
      push_cast
      ring
    have h10 : IsAlgebraic ℚ (10 : ℝ) := isAlgebraic_natCast 10
    have hua : IsAlgebraic ℚ u := hu ▸
      (isAlgebraic_ratCast ℚ (1 / 99)).mul ((h10.mul hz).sub hw)
    have hui : Irrational u := by
      change Irrational (Real.ofDigits _)
      rw [← zero_interleave x]
      exact irrational_interleave (x := 0) (by constructor <;> norm_num) hx (Or.inr hxt.irrational)
    have ha := single (x.digits 10) hui hua
    rw [Real.ofDigits_digits (b := 10) (by decide) hx] at ha
    exact hxt ha
  · have hzI : z ∈ Set.Ico 0 1 := by
      rw [show z = _ from interleave_eq_blocks x y]
      exact ⟨Real.ofDigits_nonneg _, by simpa using block_tail_lt_one hx y 0⟩
    have hzi : Irrational z := irrational_interleave hx hy (Or.inl hxt.irrational)
    have hpair (n : ℕ) : (finProdFinEquiv.symm (z.digits 100 n) : Fin 10 × Fin 10) =
        (x.digits 10 n, y.digits 10 n) := by
      rw [show z = interleave x y by rfl, digits_interleave hx, Equiv.symm_apply_apply]
    have hs := asymmetric z hzI hzi hz
    dsimp only at hs
    simp only [hpair, Prod.swap_prod_mk, Real.ofDigits_digits (b := 10) (by decide) hx,
      Real.ofDigits_digits (b := 10) (by decide) hy] at hs
    exact (hs (interleave_eq_blocks y x ▸ hw)).elim hxt hyt

private theorem irrational_word_mem_Ico {b : ℕ} {a : ℕ → Fin b}
    (h : Irrational (Real.ofDigits a)) : Real.ofDigits a ∈ Set.Ico 0 1 := by
  refine ⟨Real.ofDigits_nonneg a, lt_of_le_of_ne (Real.ofDigits_le_one a) ?_⟩
  intro he
  exact h ⟨1, by simpa using he.symm⟩

/-- Each hypothesis is also necessary. Thus a counterexample to either one
gives a counterexample to the original decimal interlacement question. -/
theorem necessary_hypotheses (solution : type_of% @OMA.S_mo_433154.main) : H1 ∧ H2 := by
  constructor
  · intro a
    dsimp only
    intro _ hua
    by_contra hxt
    let x := Real.ofDigits a
    have ht : Transcendental ℚ x := hxt
    have hx := irrational_word_mem_Ico ht.irrational
    have hd : x.digits 10 = a := digits_ofDigits_of_irrational a ht.irrational
    have hdiag : interleave x x = 11 * Real.ofDigits
        (fun n ↦ (a n).castLE (by decide : 10 ≤ 100)) := by
      rw [interleave_eq_blocks, hd, paired_value]
      ring
    apply solution x x hx.1 hx.2 hx.1 hx.2 ht ht
    rw [hdiag]
    exact (show IsAlgebraic ℚ (11 : ℝ) from isAlgebraic_natCast 11).mul hua
  · intro z hz _ hza
    dsimp only
    intro _
    by_contra! h
    let p : ℕ → Fin 10 × Fin 10 := fun n ↦ finProdFinEquiv.symm (z.digits 100 n)
    let x := Real.ofDigits (fun n ↦ (p n).1)
    let y := Real.ofDigits (fun n ↦ (p n).2)
    have ht : Transcendental ℚ x := h.1
    have ht' : Transcendental ℚ y := h.2
    have hx := irrational_word_mem_Ico ht.irrational
    have hy := irrational_word_mem_Ico ht'.irrational
    have hd : x.digits 10 = fun n ↦ (p n).1 := digits_ofDigits_of_irrational _ ht.irrational
    have hd' : y.digits 10 = fun n ↦ (p n).2 := digits_ofDigits_of_irrational _ ht'.irrational
    have hpair (n : ℕ) : finProdFinEquiv ((p n).1, (p n).2) = z.digits 100 n :=
      finProdFinEquiv.apply_symm_apply _
    have he : interleave x y = z := by
      rw [interleave_eq_blocks, hd, hd']
      simpa only [hpair] using Real.ofDigits_digits (b := 100) (by decide) hz
    apply solution x y hx.1 hx.2 hy.1 hy.2 ht ht'
    rwa [he]

end OMA.R_mo_433154_R1
