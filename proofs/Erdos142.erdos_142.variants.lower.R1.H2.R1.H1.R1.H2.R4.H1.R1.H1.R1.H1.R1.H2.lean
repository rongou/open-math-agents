import OMAReductions.R_Erdos142_erdos_142_variants_lower_R1_H2_R1_H1_R1_H2_R4_H1_R1_H1_R1_H1_R1
import Mathlib

/-! Published progression mathematics by OpenAI. Registry port and source extraction
by Thomas Fredrickson with Codex. Registry reduction R3 by @mucoucah. -/

section
namespace OAI

section

namespace Erdos3

theorem q0 {p : ℝ} (hp : 0 ≤ p) {a : ℕ} (ha : 1 ≤ a) :
    p ≤ (p + 2) ^ a := by
  have hbase : (1 : ℝ) ≤ p + 2 := by linarith
  calc
    p ≤ p + 2 := by linarith
    _ ≤ (p + 2) ^ a := by simpa only [pow_one] using pow_le_pow_right₀ hbase ha

end Erdos3

end

end OAI
end

section
namespace OAI

section

namespace Erdos3

theorem q1 {a b u v r D M E : ℝ} (hr : 0 < r)
    (hu : r ≤ u) (hv : r ≤ v) (hD : 0 ≤ D) (hM : 0 ≤ M) (hE : 0 ≤ E)
    (hab : |a - b| ≤ D) (hb : |b| ≤ M) (huv : |u - v| ≤ E) :
    |a / u - b / v| ≤ D / r + M * E / (r * r) := by
  have hu0 : 0 < u := hr.trans_le hu
  have hv0 : 0 < v := hr.trans_le hv
  have heq : a / u - b / v = (a - b) / u + b * (v - u) / (u * v) := by
    field_simp
    ring
  rw [heq]
  calc
    _ ≤ |(a - b) / u| + |b * (v - u) / (u * v)| := abs_add_le _ _
    _ = |a - b| / u + |b| * |u - v| / (u * v) := by
      rw [abs_div, abs_div, abs_mul, abs_of_pos hu0, abs_of_pos (mul_pos hu0 hv0), abs_sub_comm v u]
    _ ≤ D / r + M * E / (r * r) :=
      add_le_add (div_le_div₀ hD hab hr hu)
        (div_le_div₀ (mul_nonneg hM hE) (mul_le_mul hb huv (abs_nonneg _) hM)
          (mul_pos hr hr) (mul_le_mul hu hv hr.le hu0.le))

end Erdos3

end

end OAI
end

section
namespace OAI

section

namespace Erdos3

noncomputable def q2 (B : ℝ) (N : ℕ) (k : Fin (N + 1)) : ℝ :=
  -B + (2 * B / N) * k

theorem q3 {B : ℝ} (hB : 0 < B) {N : ℕ} (hN : 0 < N)
    (x : ℝ) (hx : |x| ≤ B) :
    ∃ k : Fin (N + 1), |x - q2 B N k| ≤ 2 * B / N := by
  have hNr : (0 : ℝ) < N := by exact_mod_cast hN
  let δ : ℝ := 2 * B / N
  have hδ : 0 < δ := by dsimp [δ]; positivity
  have hδN : δ * N = 2 * B := div_mul_cancel₀ _ hNr.ne'
  let q : ℝ := (x + B) / δ
  have hq0 : 0 ≤ q := div_nonneg (by linarith [(abs_le.mp hx).1]) hδ.le
  have hqN : q ≤ N := by
    apply (div_le_iff₀ hδ).mpr
    linarith [(abs_le.mp hx).2]
  let k : Fin (N + 1) := ⟨⌊q⌋₊, Nat.lt_succ_of_le (Nat.floor_le_of_le hqN)⟩
  refine ⟨k, ?_⟩
  have hq : δ * q = x + B := by dsimp [q]; field_simp
  have heq : x - q2 B N k = δ * (q - ⌊q⌋₊) := by
    change x - (-B + δ * (⌊q⌋₊ : ℝ)) = _
    rw [mul_sub, hq]
    ring
  rw [heq, abs_mul, abs_of_pos hδ]
  exact (mul_le_mul_of_nonneg_left (Nat.abs_sub_floor_le hq0) hδ.le).trans_eq (mul_one δ)

end Erdos3

end

end OAI
end

section
namespace OAI

section

namespace Erdos3

open scoped NNReal

variable {ι X : Type*} [Fintype ι] [PseudoMetricSpace X]

noncomputable def q4 (B : ℝ) (K : ℝ≥0) (ε : ℝ) : ℕ :=
  ⌈2 * B * K / ε⌉₊ + 1

theorem q5 (B : ℝ) (K : ℝ≥0) (ε : ℝ) : 0 < q4 B K ε := by
  unfold q4
  omega

theorem q6 {B ε : ℝ} (K : ℝ≥0) (hε : 0 < ε) :
    K * (2 * B / q4 B K ε) ≤ ε := by
  have hN : (0 : ℝ) < q4 B K ε := by exact_mod_cast q5 B K ε
  have hceil : 2 * B * K / ε ≤ (q4 B K ε : ℝ) := by
    exact (Nat.le_ceil _).trans (by unfold q4; push_cast; linarith)
  have hm := (div_le_iff₀ hε).mp hceil
  rw [← mul_div_assoc, div_le_iff₀ hN]
  nlinarith

end Erdos3

end

section

namespace Erdos3

open scoped NNReal

variable {X : Type*} [PseudoMetricSpace X]

noncomputable def q7 (c : X) (r : ℝ) (x : X) : ℝ := max 0 (2 * r - dist x c)

theorem q8 (c : X) (r : ℝ) (x : X) : 0 ≤ q7 c r x := le_max_left _ _

theorem q9 (c : X) {r : ℝ} (hr : 0 ≤ r) (x : X) : q7 c r x ≤ 2 * r :=
  max_le (by linarith) (by linarith [dist_nonneg (x := x) (y := c)])

theorem q10 (c x : X) {r : ℝ} (hx : 2 * r ≤ dist x c) : q7 c r x = 0 := by
  exact max_eq_left (by linarith)

theorem q11 (c : X) (r : ℝ) (x y : X) :
    |q7 c r x - q7 c r y| ≤ dist x y := by
  calc
    _ = |max (2 * r - dist x c) 0 - max (2 * r - dist y c) 0| := by
      simp only [q7, max_comm]
    _ ≤ |(2 * r - dist x c) - (2 * r - dist y c)| := abs_max_sub_max_le_abs _ _ _
    _ = |dist x c - dist y c| := by
      rw [show (2 * r - dist x c) - (2 * r - dist y c) = -(dist x c - dist y c) by ring, abs_neg]
    _ ≤ dist x y := abs_dist_sub_le x y c

variable {ι : Type*} [Fintype ι]

noncomputable def q12 (c : ι → X) (r : ℝ) (x : X) : ℝ := ∑ i, q7 (c i) r x

theorem q13 (c : ι → X) (r : ℝ) (x y : X) :
    |q12 c r x - q12 c r y| ≤ Fintype.card ι * dist x y := by
  unfold q12
  rw [← Finset.sum_sub_distrib]
  calc
    _ ≤ ∑ i, |q7 (c i) r x - q7 (c i) r y| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _i : ι, dist x y := Finset.sum_le_sum fun i _ => q11 (c i) r x y
    _ = _ := by simp

end Erdos3

end

end OAI
end

section
namespace OAI

section

open scoped BigOperators ComplexConjugate ENNReal Real

open Finset Function MeasureTheory Set

namespace Erdos3.CircleFourier

noncomputable section

abbrev q14 := UnitAddCircle

end
end Erdos3.CircleFourier

end

end OAI
end

section
namespace OAI

section

namespace Erdos3

theorem q15 (P : Polynomial ℕ) :
    ∃ N : ℕ, 2 ≤ N ∧ ∀ p : ℝ, 0 ≤ p →
      P.eval₂ (Nat.castRingHom ℝ) p ≤ (p + N) ^ N := by
  let N := P.eval 1 + P.natDegree + 2
  refine ⟨N, by dsimp [N]; omega, ?_⟩
  intro p hp
  have hN : (2 : ℝ) ≤ N := by exact_mod_cast (show 2 ≤ N by dsimp [N]; omega)
  have ht : 1 ≤ p + N := by linarith
  have hcoeff : ((P.eval 1 : ℕ) : ℝ) ≤ p + N := by
    have h : P.eval 1 ≤ N := by dsimp [N]; omega
    exact (Nat.cast_le.mpr h).trans (le_add_of_nonneg_left hp)
  have hsum : (∑ n ∈ P.support, (P.coeff n : ℝ)) = ((P.eval 1 : ℕ) : ℝ) := by
    rw [Polynomial.eval_eq_sum, Polynomial.sum_def]
    simp only [one_pow, mul_one, Nat.cast_sum]
  calc
    P.eval₂ (Nat.castRingHom ℝ) p = ∑ n ∈ P.support, (P.coeff n : ℝ) * p ^ n := by
      rw [Polynomial.eval₂_eq_sum, Polynomial.sum_def]
      rfl
    _ ≤ ∑ n ∈ P.support, (P.coeff n : ℝ) * (p + N) ^ P.natDegree := by
      apply Finset.sum_le_sum
      intro n hn
      apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
      apply (pow_le_pow_left₀ hp (le_add_of_nonneg_right (Nat.cast_nonneg N)) n).trans
      exact pow_le_pow_right₀ ht (Polynomial.le_natDegree_of_mem_supp n hn)
    _ = ((P.eval 1 : ℕ) : ℝ) * (p + N) ^ P.natDegree := by rw [← Finset.sum_mul, hsum]
    _ ≤ (p + N) * (p + N) ^ P.natDegree :=
      mul_le_mul_of_nonneg_right hcoeff (pow_nonneg (by linarith) _)
    _ = (p + N) ^ (P.natDegree + 1) := (pow_succ' _ _).symm
    _ ≤ (p + N) ^ N := pow_le_pow_right₀ ht (by dsimp [N]; omega)

end Erdos3

end

end OAI
end

section
namespace OAI

section

namespace Erdos3

noncomputable def q16 (B : ℝ) : Finset ℤ :=
  Finset.Icc (-⌊B⌋) ⌊B⌋

theorem q17 (B : ℝ) (z : ℤ) :
    z ∈ q16 B ↔ |(z : ℝ)| ≤ B := by
  rw [q16, Finset.mem_Icc, abs_le]
  constructor
  · rintro ⟨hlo, hhi⟩
    have hn : -z ≤ ⌊B⌋ := by omega
    have hn' := Int.le_floor.mp hn
    have hp := Int.le_floor.mp hhi
    push_cast at hn'
    exact ⟨by linarith, hp⟩
  · rintro ⟨hlo, hhi⟩
    have hn : (-z : ℤ) ≤ ⌊B⌋ := Int.le_floor.mpr (by push_cast; linarith)
    exact ⟨by omega, Int.le_floor.mpr hhi⟩

theorem q18 (B : ℝ) (hB : 0 ≤ B) :
    ((q16 B).card : ℝ) ≤ 2 * B + 1 := by
  have hf : (0 : ℤ) ≤ ⌊B⌋ := Int.floor_nonneg.mpr hB
  have hc : ((q16 B).card : ℤ) = 2 * ⌊B⌋ + 1 := by
    rw [q16, Int.card_Icc]
    omega
  have hc' : ((q16 B).card : ℝ) = 2 * (⌊B⌋ : ℝ) + 1 := by
    exact_mod_cast hc
  rw [hc']
  linarith [Int.floor_le B]

end Erdos3

end

end OAI
end

section
namespace OAI

section

namespace Erdos3

noncomputable def q19 (N : ℕ) [NeZero N] (a : ℤ) (δ : ℝ) : Finset (ZMod N) := by
  classical
  exact Finset.univ.filter (fun x => |(x.val : ℝ) - a| ≤ δ)

theorem q20 (N : ℕ) [NeZero N] (a : ℤ) (δ : ℝ) (x : ZMod N) :
    x ∈ q19 N a δ ↔ |(x.val : ℝ) - a| ≤ δ := by
  classical
  simp only [q19, Finset.mem_filter, Finset.mem_univ, true_and]

theorem q21 (N : ℕ) [NeZero N] (a : ℤ) {δ : ℝ} (hδ : 0 ≤ δ) :
    ((q19 N a δ).card : ℝ) ≤ 2 * δ + 1 := by
  have hcard : (q19 N a δ).card ≤ (q16 δ).card := by
    apply Finset.card_le_card_of_injOn (fun x : ZMod N => (x.val : ℤ) - a)
    · intro x hx
      change (x.val : ℤ) - a ∈ q16 δ
      rw [q17]
      simpa only [Int.cast_sub, Int.cast_natCast] using (q20 N a δ x).mp hx
    · intro x _ y _ hxy
      apply ZMod.val_injective N
      have hv : (x.val : ℤ) = (y.val : ℤ) := by dsimp only at hxy; omega
      exact_mod_cast hv
  exact (Nat.cast_le.mpr hcard).trans (q18 δ hδ)

end Erdos3

end

end OAI
end

section
namespace OAI

section

namespace Erdos3

open scoped NNReal

noncomputable def q22 (a : ℝ) (h : ℝ≥0) (t : ℝ) : ℝ :=
  max 0 (min 1 ((a + (h : ℝ) - t) / h))

theorem q23 (a : ℝ) (h : ℝ≥0) (t : ℝ) :
    0 ≤ q22 a h t ∧ q22 a h t ≤ 1 := by
  exact ⟨le_max_left _ _, max_le (by norm_num) (min_le_left _ _)⟩

theorem q24 (a : ℝ) (h : ℝ≥0) (hh : 0 < h) {t : ℝ} (ht : t ≤ a) :
    q22 a h t = 1 := by
  have hhR : (0 : ℝ) < h := hh
  have hfrac : (1 : ℝ) ≤ (a + (h : ℝ) - t) / h := (le_div_iff₀ hhR).mpr (by linarith)
  simp only [q22, min_eq_left hfrac, max_eq_right (by norm_num : (0 : ℝ) ≤ 1)]

theorem q25 (a : ℝ) (h : ℝ≥0) {t : ℝ} (ht : a + (h : ℝ) ≤ t) :
    q22 a h t = 0 := by
  have hfrac : (a + (h : ℝ) - t) / h ≤ 0 :=
    div_nonpos_of_nonpos_of_nonneg (by linarith) h.coe_nonneg
  exact max_eq_left ((min_le_right _ _).trans hfrac)

theorem q26 (a : ℝ) (h : ℝ≥0) (hh : 0 < h) :
    LipschitzWith h⁻¹ (q22 a h) := by
  have hhR : (0 : ℝ) < h := hh
  have haff : LipschitzWith h⁻¹ (fun t : ℝ => (a + (h : ℝ) - t) / h) := by
    apply LipschitzWith.of_dist_le_mul
    intro x y
    rw [Real.dist_eq, Real.dist_eq, ← sub_div]
    have heq : (a + (h : ℝ) - x) - (a + (h : ℝ) - y) = -(x - y) := by ring
    rw [heq, abs_div, abs_neg, abs_of_pos hhR]
    simp only [NNReal.coe_inv]
    exact le_of_eq (by ring)
  exact (haff.const_min 1).const_max 0

end Erdos3

end

end OAI
end

section
namespace OAI

section

namespace Erdos3

theorem q27 {N : ℕ} [NeZero N] (x : ZMod N) :
    0 ≤ (x.val : ℝ) / N ∧ (x.val : ℝ) / N ≤ 1 := by
  have hN : (0 : ℝ) < N := by exact_mod_cast NeZero.pos N
  exact ⟨by positivity, (div_le_one hN).mpr (by exact_mod_cast x.val_lt.le)⟩

end Erdos3

end

section

namespace Erdos3

open scoped BigOperators NNReal

def q28 {Z Ξ : Type*} (F : Z → Ξ → ℝ) (a : Option Ξ) (z : Z) : ℝ :=
  a.elim 0 (F z)

noncomputable def q29 {A X Ξ : Type*}
    (w : A → X → ℝ) (E : Set X) (xi : X → Ξ) (a : A) : Option Ξ := by
  classical
  exact if h : ∃ x, x ∉ E ∧ 0 < w a x then some (xi h.choose) else none

end Erdos3

end

section

namespace Erdos3

open scoped BigOperators

theorem q30 {X : Type*} [Fintype X] [Nonempty X]
    (E : Finset X) (f : X → ℝ) {M ε : ℝ} (hε : 0 ≤ ε)
    (hcap : ∀ x, |f x| ≤ M) (hgood : ∀ x, x ∉ E → |f x| ≤ ε) :
    (𝔼 x, |f x|) ≤ ε + M * (E.card : ℝ) / Fintype.card X := by
  classical
  have hbound (x : X) : |f x| ≤ ε + if x ∈ E then M else 0 := by
    by_cases hx : x ∈ E
    · simp only [hx, ↓reduceIte]
      exact (hcap x).trans (le_add_of_nonneg_left hε)
    · simpa only [hx, ↓reduceIte, add_zero] using hgood x hx
  calc
    _ ≤ (𝔼 x : X, (ε + if x ∈ E then M else 0)) := Finset.expect_le_expect (fun x _ => hbound x)
    _ = ε + M * (E.card : ℝ) / Fintype.card X := by
      rw [Finset.expect_add_distrib, Fintype.expect_const]
      congr 1
      simp [Fintype.expect_eq_sum_div_card, Finset.sum_ite_mem, mul_comm]

end Erdos3

end

section

namespace Erdos3

noncomputable def q31 {N : ℕ} [NeZero N] (h : ZMod N) (ρ : ℝ) : Finset (ZMod N) :=
  q19 N 0 (N * ρ) ∪ q19 N N (N * ρ) ∪
    q19 N ((N - h.val : ℕ) : ℤ) (N * ρ)

theorem q32 {N : ℕ} [NeZero N] (h : ZMod N)
    {ρ : ℝ} (hρ : 0 ≤ ρ) : ((q31 h ρ).card : ℝ) ≤ 6 * N * ρ + 3 := by
  have hδ : 0 ≤ (N : ℝ) * ρ := mul_nonneg (Nat.cast_nonneg _) hρ
  have h0 := q21 N 0 hδ
  have hN := q21 N N hδ
  have hw := q21 N ((N - h.val : ℕ) : ℤ) hδ
  have hu := Finset.card_union_le (q19 N 0 (N * ρ))
    (q19 N N (N * ρ))
  have hv := Finset.card_union_le
    (q19 N 0 (N * ρ) ∪ q19 N N (N * ρ))
    (q19 N ((N - h.val : ℕ) : ℤ) (N * ρ))
  have hu' : ((q19 N 0 (N * ρ) ∪ q19 N N (N * ρ)).card : ℝ) ≤
      (q19 N 0 (N * ρ)).card + (q19 N N (N * ρ)).card := by
    exact_mod_cast hu
  have hv' : ((q31 h ρ).card : ℝ) ≤
      (q19 N 0 (N * ρ) ∪ q19 N N (N * ρ)).card +
        (q19 N ((N - h.val : ℕ) : ℤ) (N * ρ)).card := by
    exact_mod_cast hv
  linarith

theorem q33 {N : ℕ} [NeZero N] (h : ZMod N)
    {ρ : ℝ} (hρ : 0 ≤ ρ) : ((q31 h ρ).card : ℝ) / N ≤ 6 * ρ + 3 / N := by
  have hN : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne N)
  calc
    _ ≤ (6 * (N : ℝ) * ρ + 3) / N :=
      div_le_div_of_nonneg_right (q32 h hρ) (Nat.cast_nonneg _)
    _ = _ := by field_simp

theorem q34 {N : ℕ} [NeZero N] (h x : ZMod N) {ρ : ℝ}
    (hx : x ∉ q31 h ρ) :
    ρ < (x.val : ℝ) / N ∧ (x.val : ℝ) / N < 1 - ρ ∧
      (N : ℝ) * ρ < |(x.val : ℝ) - ((N - h.val : ℕ) : ℝ)| := by
  have hN : (0 : ℝ) < N := Nat.cast_pos.mpr (NeZero.pos N)
  have hxN : (x.val : ℝ) < N := Nat.cast_lt.mpr x.val_lt
  simp only [q31, Finset.mem_union, not_or, q20] at hx
  have h0 : (N : ℝ) * ρ < (x.val : ℝ) := by
    simpa only [Int.cast_zero, sub_zero,
      abs_of_nonneg (show (0 : ℝ) ≤ x.val from Nat.cast_nonneg _)] using lt_of_not_ge hx.1.1
  have h1 : (N : ℝ) * ρ < (N : ℝ) - x.val := by
    simpa only [Int.cast_natCast, abs_of_neg (sub_neg.mpr hxN), neg_sub] using lt_of_not_ge hx.1.2
  refine ⟨(lt_div_iff₀ hN).mpr (by nlinarith), (div_lt_iff₀ hN).mpr (by nlinarith), ?_⟩
  simpa only [Int.cast_natCast] using lt_of_not_ge hx.2

end Erdos3

end

section

namespace Erdos3

open scoped BigOperators NNReal

noncomputable def q35 (eta : ℝ≥0) (x : ℝ) : ℝ :=
  q22 (1 / 2 - 2 * eta) eta |x - 1 / 2|

theorem q36 (eta : ℝ≥0) (x : ℝ) :
    0 ≤ q35 eta x ∧ q35 eta x ≤ 1 :=
  q23 _ _ _

theorem q37 (eta : ℝ≥0) (heta : 0 < eta) {x : ℝ}
    (hx : 2 * (eta : ℝ) ≤ x ∧ x ≤ 1 - 2 * eta) : q35 eta x = 1 := by
  apply q24 _ _ heta
  exact abs_le.mpr ⟨by linarith, by linarith⟩

theorem q38 (eta : ℝ≥0) {x : ℝ}
    (hx : q35 eta x ≠ 0) : (eta : ℝ) < x ∧ x < 1 - eta := by
  have h : |x - 1 / 2| < 1 / 2 - eta := by
    by_contra h
    apply hx
    exact q25 _ _ (by linarith [le_of_not_gt h])
  exact ⟨by linarith [(abs_lt.mp h).1], by linarith [(abs_lt.mp h).2]⟩

theorem q39 (eta : ℝ≥0) (heta : 0 < eta) :
    LipschitzWith eta⁻¹ (q35 eta) := by
  apply LipschitzWith.of_dist_le_mul
  intro x y
  apply ((q26 _ eta heta).dist_le_mul _ _).trans
  apply mul_le_mul_of_nonneg_left _ (NNReal.coe_nonneg _)
  rw [Real.dist_eq]
  exact (abs_abs_sub_abs_le_abs_sub _ _).trans_eq (by rw [sub_sub_sub_cancel_right]; rfl)

theorem q40 {N : ℕ} [NeZero N]
    (eta : ℝ≥0) (heta : 0 < eta) :
    (𝔼 x : ZMod N, |1 - q35 eta ((x.val : ℝ) / N)|) ≤
      12 * (eta : ℝ) + 3 / N := by
  let E := q31 (0 : ZMod N) (2 * eta)
  have hcap (x : ZMod N) : |1 - q35 eta ((x.val : ℝ) / N)| ≤ 1 := by
    have h := q36 eta ((x.val : ℝ) / N)
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  have hgood (x : ZMod N) (hx : x ∉ E) :
      |1 - q35 eta ((x.val : ℝ) / N)| ≤ 0 := by
    obtain ⟨h0, h1, _⟩ := q34 (0 : ZMod N) x hx
    rw [q37 eta heta ⟨h0.le, h1.le⟩]
    norm_num
  have h := q30 E _ (by norm_num : (0 : ℝ) ≤ 0) hcap hgood
  simp only [zero_add, one_mul, ZMod.card] at h
  apply h.trans
  calc
    _ ≤ 6 * (2 * (eta : ℝ)) + 3 / N :=
      q33 (0 : ZMod N) (show 0 ≤ 2 * (eta : ℝ) by positivity)
    _ = _ := by ring

end Erdos3

end

end OAI
end

section
namespace OAI

section

namespace Erdos3

open scoped BigOperators NNReal

theorem q41 {X : Type*} [Fintype X]
    (f b : X → ℝ) {M epsilon sigma : ℝ} (hM : 0 ≤ M)
    (hf : ∀ x, |f x| ≤ M) (hb : (𝔼 x, |1 - b x|) ≤ epsilon)
    (hscore : sigma ≤ 𝔼 x, f x) :
    sigma - M * epsilon ≤ 𝔼 x, f x * b x := by
  have hloss : (𝔼 x, f x * (1 - b x)) ≤ M * epsilon := by
    calc
      _ ≤ 𝔼 x, M * |1 - b x| := by
        apply Finset.expect_le_expect
        intro x _
        exact (le_abs_self _).trans (by
          rw [abs_mul]
          exact mul_le_mul_of_nonneg_right (hf x) (abs_nonneg _))
      _ = M * (𝔼 x, |1 - b x|) := (Finset.mul_expect ..).symm
      _ ≤ _ := mul_le_mul_of_nonneg_left hb hM
  have he : (𝔼 x, f x) = (𝔼 x, f x * b x) + (𝔼 x, f x * (1 - b x)) := by
    rw [← Finset.expect_add_distrib]
    apply Finset.expect_congr rfl
    intro x _
    ring
  linarith

theorem q42 {N : ℕ} [NeZero N] (f : ZMod N → ℝ)
    {M sigma : ℝ} (hM : 0 < M) (hsigma : 0 < sigma)
    (hf : ∀ x, |f x| ≤ M) (hscore : sigma ≤ 𝔼 x, f x)
    (eta : ℝ≥0) (heta : 0 < eta) (hwidth : (eta : ℝ) ≤ sigma / (100 * M))
    (hN : 1 / (N : ℝ) ≤ sigma / (100 * M)) :
    3 * sigma / 4 ≤ 𝔼 x, f x * q35 eta ((x.val : ℝ) / N) := by
  have h := q41 f
    (fun x => q35 eta ((x.val : ℝ) / N)) hM.le hf
    (q40 eta heta) hscore
  have he : M * (sigma / (100 * M)) = sigma / 100 := by field_simp [hM.ne']
  have hw := mul_le_mul_of_nonneg_left hwidth hM.le
  have hrec := mul_le_mul_of_nonneg_left hN hM.le
  have hthree : (3 : ℝ) / N = 3 * (1 / N) := by ring
  rw [he] at hw hrec
  rw [hthree] at h
  nlinarith

end Erdos3

end

end OAI
end

section
namespace OAI

section

namespace Erdos3

open scoped BigOperators

theorem q43 {Ω ι : Type*} [Fintype Ω] [Fintype ι] [Nonempty ι]
    (a : Ω → ℝ) (w : ι → Ω → ℝ) (hsum : ∀ x, ∑ i, w i x = 1)
    {S : ℝ} (hS : S ≤ 𝔼 x, a x) :
    ∃ i, S / Fintype.card ι ≤ 𝔼 x, a x * w i x := by
  have htotal : (∑ i, 𝔼 x, a x * w i x) = 𝔼 x, a x := by
    rw [← Finset.expect_sum_comm]
    apply Finset.expect_congr rfl
    intro x _
    rw [← Finset.mul_sum, hsum, mul_one]
  have hmean : (𝔼 i, 𝔼 x, a x * w i x) = (𝔼 x, a x) / Fintype.card ι := by
    rw [Fintype.expect_eq_sum_div_card, htotal]
  obtain ⟨i, _, hi⟩ := Finset.exists_le_of_le_expect Finset.univ_nonempty
    (show S / Fintype.card ι ≤ 𝔼 i, 𝔼 x, a x * w i x from
      hmean.symm ▸ div_le_div_of_nonneg_right hS (Nat.cast_nonneg _))
  exact ⟨i, hi⟩

end Erdos3

end

end OAI
end

section
namespace OAI

section

namespace Erdos3

open scoped NNReal

variable {X I : Type*} [PseudoMetricSpace X] [Fintype I]

noncomputable def q44 (c : I → X) (r : ℝ) (i : I) (x : X) : ℝ :=
  q7 (c i) r x / max r (q12 c r x)

theorem q45 (c : I → X) {r : ℝ} (hr : 0 < r) (i : I) (x : X) :
    0 ≤ q44 c r i x ∧ q44 c r i x ≤ 1 := by
  have hd : 0 < max r (q12 c r x) := hr.trans_le (le_max_left _ _)
  refine ⟨div_nonneg (q8 _ _ _) hd.le, (div_le_one hd).mpr ?_⟩
  exact (Finset.single_le_sum (fun j _ => q8 (c j) r x)
    (Finset.mem_univ i)).trans (le_max_right _ _)

theorem q46 (c : I → X) {r : ℝ} (hr : 0 < r) (x : X)
    (hx : ∃ i, dist x (c i) ≤ r) : ∑ i, q44 c r i x = 1 := by
  obtain ⟨i, hi⟩ := hx
  have hs : r ≤ q12 c r x := by
    calc
      r ≤ q7 (c i) r x := (by linarith : r ≤ 2 * r - dist x (c i)).trans (le_max_right _ _)
      _ ≤ q12 c r x := Finset.single_le_sum (fun j _ => q8 (c j) r x) (Finset.mem_univ i)
  simp only [q44, ← Finset.sum_div, max_eq_right hs]
  exact div_self (hr.trans_le hs).ne'

theorem q47 (c : I → X) (r : ℝ) (i : I) (x : X)
    (hx : 2 * r ≤ dist x (c i)) : q44 c r i x = 0 := by
  simp only [q44, q10 (c i) x hx, zero_div]

theorem q48 (c : I → X) {r : ℝ≥0} (hr : 0 < r) (i : I) :
    LipschitzWith ((2 * Fintype.card I + 1) / r) (q44 c r i) := by
  apply LipschitzWith.of_dist_le_mul
  intro x y
  have hd : |max (r : ℝ) (q12 c r x) - max (r : ℝ) (q12 c r y)| ≤
      Fintype.card I * dist x y := by
    rw [max_comm (r : ℝ), max_comm (r : ℝ)]
    exact (abs_max_sub_max_le_abs _ _ _).trans (q13 c r x y)
  have hb : |q7 (c i) (r : ℝ) y| ≤ 2 * (r : ℝ) := by
    rw [abs_of_nonneg (q8 _ _ _)]
    exact q9 (c i) r.coe_nonneg y
  have h := q1 (show (0 : ℝ) < r from hr)
    (le_max_left _ _) (le_max_left _ _) dist_nonneg
    (by positivity : (0 : ℝ) ≤ 2 * r) (by positivity : (0 : ℝ) ≤ Fintype.card I * dist x y)
    (q11 (c i) r x y) hb hd
  rw [Real.dist_eq]
  apply h.trans_eq
  push_cast
  field_simp
  ring

end Erdos3

end

section

namespace Erdos3

open scoped NNReal

noncomputable def q49 (B r : ℝ) : ℕ := q4 B 1 r + 1

noncomputable def q50 (B r : ℝ) (i : Fin (q49 B r)) : ℝ :=
  q2 B (q4 B 1 r) i

noncomputable def q51 (B r : ℝ) : Fin (q49 B r) → ℝ → ℝ :=
  q44 (q50 B r) r

theorem q52 (B : ℝ) {r : ℝ} (hr : 0 < r)
    (i : Fin (q49 B r)) (x : ℝ) :
    0 ≤ q51 B r i x ∧ q51 B r i x ≤ 1 :=
  q45 _ hr i x

theorem q53 {B r : ℝ} (hB : 0 < B) (hr : 0 < r) (x : ℝ) (hx : |x| ≤ B) :
    ∑ i, q51 B r i x = 1 := by
  apply q46 _ hr
  obtain ⟨i, hi⟩ := q3 hB (q5 B 1 r) x hx
  refine ⟨i, ?_⟩
  have he := q6 (1 : ℝ≥0) hr (B := B)
  simp only [NNReal.coe_one, one_mul] at he
  exact (show dist x (q50 B r i) ≤ 2 * B / q4 B 1 r from hi).trans he

theorem q54 (B r : ℝ) (i : Fin (q49 B r)) (x : ℝ)
    (hx : 0 < q51 B r i x) : dist x (q50 B r i) < 2 * r := by
  by_contra! hn
  exact hx.ne' (q47 _ _ i x hn)

theorem q55 (B : ℝ) {r : ℝ≥0} (hr : 0 < r)
    (i : Fin (q49 B r)) :
    LipschitzWith ((2 * q49 B r + 1) / r) (q51 B r i) := by
  have h := q48 (q50 B r) hr i
  apply LipschitzWith.of_dist_le_mul
  intro x y
  change dist (q44 (q50 B r) r i x)
    (q44 (q50 B r) r i y) ≤ _
  simpa only [Fintype.card_fin] using h.dist_le_mul x y

end Erdos3

end

section

namespace Erdos3

open scoped NNReal

theorem q56 {E : Type*} [PseudoMetricSpace E]
    (w b : E → ℝ) {B K Q : ℝ≥0} (hw : ∀ x, |w x| ≤ B)
    (hb : ∀ x, |b x| ≤ 1) (hwl : LipschitzWith K w) (hbl : LipschitzWith Q b) :
    LipschitzWith (K + B * Q) (fun x => w x * b x) := by
  apply LipschitzWith.of_dist_le_mul
  intro x y
  rw [Real.dist_eq]
  have hwxy := hwl.dist_le_mul x y
  have hbxy := hbl.dist_le_mul x y
  rw [Real.dist_eq] at hwxy hbxy
  calc
    _ = |(w x - w y) * b x + w y * (b x - b y)| := by congr 1; ring
    _ ≤ |(w x - w y) * b x| + |w y * (b x - b y)| := abs_add_le _ _
    _ ≤ (K : ℝ) * dist x y * 1 + B * ((Q : ℝ) * dist x y) := by
      simp only [abs_mul]
      exact add_le_add (mul_le_mul hwxy (hb x) (abs_nonneg _) (by positivity))
        (mul_le_mul (hw y) hbxy (abs_nonneg _) B.coe_nonneg)
    _ = _ := by simp only [NNReal.coe_add, NNReal.coe_mul]; ring

end Erdos3

end

section

namespace Erdos3

open scoped BigOperators NNReal

structure RepresentativeWindow where
  center : ℝ
  value : ℝ → ℝ
  lip : ℝ≥0
  nonneg : ∀ x, 0 ≤ value x
  le_one : ∀ x, value x ≤ 1
  interior : ∀ x, value x ≠ 0 → 0 < x ∧ x < 1
  small : ∀ x, value x ≠ 0 → |x - center| < 1 / 4
  lipschitz : LipschitzWith lip value

noncomputable def q57 : ℕ := q49 1 (1 / 16)

theorem q58 : 0 < q57 := by
  unfold q57 q49
  omega

noncomputable def q59 : ℝ≥0 :=
  (2 * q57 + 1) / (1 / 16)

noncomputable def q60 (eta : ℝ≥0) (heta : 0 < eta)
    (i : Fin q57) : RepresentativeWindow where
  center := q50 1 (1 / 16) i
  value x := q35 eta x * q51 1 (1 / 16) i x
  lip := eta⁻¹ + q59
  nonneg x := mul_nonneg (q36 eta x).1
    (q52 1 (by norm_num : (0 : ℝ) < 1 / 16) i x).1
  le_one x := (mul_le_of_le_one_right (q36 eta x).1
    (q52 1 (by norm_num : (0 : ℝ) < 1 / 16) i x).2).trans
      (q36 eta x).2
  interior x hx := by
    have h := q38 eta (mul_ne_zero_iff.mp hx).1
    exact ⟨lt_trans (show (0 : ℝ) < eta from heta) h.1, by linarith [eta.coe_nonneg]⟩
  small x hx := by
    have hi : 0 < q51 1 (1 / 16) i x :=
      lt_of_le_of_ne (q52 1 (by norm_num : (0 : ℝ) < 1 / 16) i x).1
        (Ne.symm (mul_ne_zero_iff.mp hx).2)
    have h := q54 1 (1 / 16) i x hi
    rw [Real.dist_eq] at h
    linarith
  lipschitz := by
    have h := q56 (q35 eta)
      (q51 1 (1 / 16) i) (B := 1)
      (fun x => by rw [abs_of_nonneg (q36 eta x).1]
                   exact (q36 eta x).2)
      (fun x => by rw [abs_of_nonneg (q52 1 (by norm_num : (0 : ℝ) < 1 / 16) i x).1]
                   exact (q52 1 (by norm_num : (0 : ℝ) < 1 / 16) i x).2)
      (q39 eta heta)
      (q55 1 (by norm_num : (0 : ℝ≥0) < 1 / 16) i)
    simpa only [one_mul, q59, q57,
      NNReal.coe_div, NNReal.coe_one, NNReal.coe_ofNat] using h

theorem q61 {N : ℕ} [NeZero N]
    (f : ZMod N → ℝ) {M sigma : ℝ} (hM : 0 < M) (hsigma : 0 < sigma)
    (hf : ∀ x, |f x| ≤ M) (hscore : sigma ≤ 𝔼 x, f x)
    (eta : ℝ≥0) (heta : 0 < eta) (hwidth : (eta : ℝ) ≤ sigma / (100 * M))
    (hN : 1 / (N : ℝ) ≤ sigma / (100 * M)) :
    ∃ i : Fin q57, 3 * sigma / (4 * q57) ≤
      𝔼 x, f x * (q60 eta heta i).value ((x.val : ℝ) / N) := by
  let : Nonempty (Fin q57) := ⟨⟨0, q58⟩⟩
  have hs := q42 f hM hsigma hf hscore eta heta hwidth hN
  have hsum (x : ZMod N) : (∑ i : Fin q57,
      q51 1 (1 / 16) i ((x.val : ℝ) / N)) = 1 :=
    q53 (by norm_num) (by norm_num) _
      (by rw [abs_of_nonneg (q27 x).1]
          exact (q27 x).2)
  obtain ⟨i, hi⟩ := q43 (ι := Fin q57)
    (fun x : ZMod N => f x * q35 eta ((x.val : ℝ) / N))
    (fun i x => q51 1 (1 / 16) i ((x.val : ℝ) / N)) hsum hs
  refine ⟨i, ?_⟩
  simpa only [Fintype.card_fin, div_div, mul_assoc, q60] using hi

end Erdos3

end

end OAI
end

section
namespace OAI

section

namespace Erdos3

theorem q62 {p : ℝ} (hp : 0 ≤ p) (C : ℕ) (hC : 2 ≤ C) :
    (p + C) ^ C ≤ (p + 2) ^ ((C + 1) * C) := by
  have hbase : 0 ≤ p + 2 := by linarith
  have hpTerm : p ≤ (p + 2) ^ C := q0 hp (by omega)
  have htwo : (C : ℝ) ≤ (2 : ℝ) ^ C := by
    exact_mod_cast (show C < 2 ^ C from Nat.lt_two_pow_self).le
  have hCTerm : (C : ℝ) ≤ (p + 2) ^ C :=
    htwo.trans (pow_le_pow_left₀ (by norm_num) (by linarith) C)
  have hsum : p + C ≤ (p + 2) ^ (C + 1) := by
    calc
      _ ≤ 2 * (p + 2) ^ C := by linarith
      _ ≤ (p + 2) * (p + 2) ^ C :=
        mul_le_mul_of_nonneg_right (by linarith) (pow_nonneg hbase _)
      _ = _ := (pow_succ' _ _).symm
  calc
    _ ≤ ((p + 2) ^ (C + 1)) ^ C := pow_le_pow_left₀ (by positivity) hsum C
    _ = _ := (pow_mul _ _ _).symm

theorem q63 (P : Polynomial ℕ) :
    ∃ C : ℕ, 2 ≤ C ∧ ∀ p : ℝ, 0 ≤ p →
      P.eval₂ (Nat.castRingHom ℝ) p ≤ (p + 2) ^ C := by
  obtain ⟨C, hC, hbound⟩ := q15 P
  refine ⟨(C + 1) * C, by nlinarith, ?_⟩
  intro p hp
  exact (hbound p hp).trans (q62 hp C hC)

end Erdos3

end

end OAI
end

section
namespace OAI

section

namespace Erdos3

open scoped BigOperators NNReal

theorem q64 :
    ∃ C : ℕ, 2 ≤ C ∧ ∀ p M sigma : ℝ, 0 ≤ p → 0 < M → M ≤ Real.exp p →
      Real.exp (-p) ≤ sigma →
      Real.log (2 + 100 * M / sigma + q59) ≤ (p + 2) ^ C ∧
      Real.exp (-((p + 2) ^ C)) ≤ 3 * sigma / (4 * q57) := by
  obtain ⟨a, ha⟩ := exists_nat_ge
    (Real.log (102 + (q59 : ℝ)))
  obtain ⟨b, hb⟩ := exists_nat_ge (Real.log (4 * (q57 : ℝ)))
  obtain ⟨C, hC, hbound⟩ := q63
    (2 * Polynomial.X + Polynomial.C (a + b))
  refine ⟨C, hC, ?_⟩
  intro p M sigma hp hM hMexp hsigma
  have hspos : 0 < sigma := lt_of_lt_of_le (Real.exp_pos _) hsigma
  have hbudget : 2 * p + a + b ≤ (p + 2) ^ C := by
    simpa [Nat.cast_add, add_assoc] using hbound p hp
  have ha0 : (0 : ℝ) ≤ a := Nat.cast_nonneg _
  have hb0 : (0 : ℝ) ≤ b := Nat.cast_nonneg _
  have hK : 0 ≤ (q59 : ℝ) := NNReal.coe_nonneg _
  have hdiv : M / sigma ≤ Real.exp (2 * p) := by
    calc
      _ ≤ Real.exp p / Real.exp (-p) :=
        div_le_div₀ (Real.exp_pos _).le hMexp (Real.exp_pos _) hsigma
      _ = Real.exp (2 * p) := by rw [← Real.exp_sub]; congr 1; ring
  have he : 1 ≤ Real.exp (2 * p) := Real.one_le_exp (by positivity)
  have hlip : 2 + 100 * M / sigma + q59 ≤
      (102 + (q59 : ℝ)) * Real.exp (2 * p) := by
    have hscaled := mul_le_mul_of_nonneg_left hdiv (by norm_num : (0 : ℝ) ≤ 100)
    have hrest := mul_le_mul_of_nonneg_left he (show 0 ≤ 2 +
      (q59 : ℝ) by positivity)
    rw [mul_div_assoc]
    nlinarith
  have hcount : 0 < (4 * (q57 : ℝ)) := by
    have : (0 : ℝ) < q57 := by exact_mod_cast q58
    positivity
  constructor
  · apply (Real.log_le_iff_le_exp (by positivity)).mpr
    calc
      _ ≤ (102 + (q59 : ℝ)) * Real.exp (2 * p) := hlip
      _ = Real.exp (Real.log (102 + (q59 : ℝ)) + 2 * p) := by
        rw [Real.exp_add, Real.exp_log (by positivity)]
      _ ≤ _ := Real.exp_le_exp.mpr (by linarith)
  · calc
      _ ≤ Real.exp (-p - Real.log (4 * (q57 : ℝ))) :=
        Real.exp_le_exp.mpr (by linarith)
      _ = Real.exp (-p) / (4 * q57) := by
        rw [Real.exp_sub, Real.exp_log hcount]
      _ ≤ 3 * sigma / (4 * q57) :=
        div_le_div_of_nonneg_right (by linarith) hcount.le

end Erdos3

end

end OAI
end

section
/- The representative-window selection in the published absolute CRT proof.
Single-coordinate specialization by Thomas Fredrickson with Codex. -/
namespace Erdos142Scored
open OAI.Erdos3 Real
open scoped NNReal BigOperators

theorem q65 : OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R1_H1_R1_H2_R4_H1_R1_H1_R1_H1_R1.H2 := by
  obtain ⟨D,hD,budget⟩ := q64
  refine ⟨D,hD,?_⟩
  intro N z q M σ hN hq hM hMe hs hz hm hn
  cases N with
  | zero => omega
  | succ n =>
    let η : ℝ≥0 := ⟨σ/(100*M), by have := (exp_pos (-q)).trans_le hs; positivity⟩
    have hσ := (exp_pos (-q)).trans_le hs
    have hη : 0 < η := by change 0 < σ/(100*M); positivity
    obtain ⟨i,hi⟩ := q61 (N := n+1) z hM hσ hz hm η hη le_rfl hn
    let W := q60 η hη i
    obtain ⟨hb,hv⟩ := budget q M σ hq hM hMe hs
    refine ⟨W.value,⟨W.center,W.lip,fun t => ⟨W.nonneg t,W.le_one t⟩,
      fun t h => ⟨(W.interior t h).1,(W.interior t h).2,W.small t h⟩,W.lipschitz,?_⟩,hv.trans hi⟩
    have hL : (W.lip:ℝ) = 100*M/σ+q59 := by
      change ((η⁻¹ + q59 : ℝ≥0):ℝ) = _
      change (σ/(100*M))⁻¹ + (q59:ℝ) = _
      rw [inv_div]
    have h := exp_le_exp.mpr hb
    rw [exp_log (by positivity)] at h
    rw [hL]
    linarith
end Erdos142Scored
end

theorem OMA.solution : OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R1_H1_R1_H2_R4_H1_R1_H1_R1_H1_R1.H2 := Erdos142Scored.q65
