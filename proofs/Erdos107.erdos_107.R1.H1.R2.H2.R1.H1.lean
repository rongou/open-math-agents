import OMAReductions.R_Erdos107_erdos_107_R1_H1_R2_H2_R1
import Mathlib

/-!
# Proof of `Erdos107.erdos_107.R1.H1.R2.H2.R1.H1`

Any 8-point general-position configuration in `ℝ × ℝ` with distinct first coordinates and no 4-cap
contains a 5-point `MixedFree` subset. We extract the x-sorted orientation signotope on `Fin 8`
and discharge the finite combinatorial core by a compact unit-propagation case split.
-/

namespace OMA.P_Erdos107_R1_H1_R2_H2_R1_H1

open Finset
open scoped Classical

private def orient (a b c : ℝ × ℝ) : ℝ :=
  (b.1 - a.1) * (c.2 - b.2) - (b.2 - a.2) * (c.1 - b.1)

private lemma of_nf {b : Bool} (h : b = false → False) : b = true := by
  cases b with
  | false => exact (h rfl).elim
  | true => rfl

private lemma of_nt {b : Bool} (h : b = true → False) : b = false := by
  cases b with
  | false => rfl
  | true => exact (h rfl).elim

private lemma id_abd (a b c d : ℝ × ℝ) :
    (c.1 - b.1) * orient a b d =
      (d.1 - b.1) * orient a b c + (b.1 - a.1) * orient b c d := by
  unfold orient; ring

private lemma id_acd (a b c d : ℝ × ℝ) :
    (c.1 - b.1) * orient a c d =
      (c.1 - a.1) * orient b c d + (d.1 - c.1) * orient a b c := by
  unfold orient; ring

private lemma id_abd_from_abc_acd (a b c d : ℝ × ℝ) :
    (c.1 - a.1) * orient a b d =
      (d.1 - a.1) * orient a b c + (b.1 - a.1) * orient a c d := by
  unfold orient; ring

private lemma id_acd_from_abd_bcd (a b c d : ℝ × ℝ) :
    (d.1 - b.1) * orient a c d =
      (d.1 - c.1) * orient a b d + (d.1 - a.1) * orient b c d := by
  unfold orient; ring

private lemma pos_of_pos_pos {x y z u v w : ℝ} (hx : 0 < x) (hy : 0 < y) (hz : 0 < z)
    (heq : x * u = y * v + z * w) (hv : 0 < v) (hw : 0 < w) : 0 < u := by
  have h : 0 < x * u := by rw [heq]; positivity
  exact pos_of_mul_pos_right h hx.le

private lemma neg_of_neg_neg {x y z u v w : ℝ} (hx : 0 < x) (hy : 0 < y) (hz : 0 < z)
    (heq : x * u = y * v + z * w) (hv : v < 0) (hw : w < 0) : u < 0 := by
  have h : x * u < 0 := by
    rw [heq]
    have h1 : y * v < 0 := mul_neg_of_pos_of_neg hy hv
    have h2 : z * w < 0 := mul_neg_of_pos_of_neg hz hw
    linarith
  exact neg_of_mul_neg_right h hx.le

private lemma signotope_core (o : Fin 8 → Fin 8 → Fin 8 → Bool)
    (sig_010 : ∀ a b c d : Fin 8, a < b ∧ b < c ∧ c < d →
      o a b c = false → o a b d = true → o a c d = false → False)
    (sig_101 : ∀ a b c d : Fin 8, a < b ∧ b < c ∧ c < d →
      o a b c = true → o a b d = false → o a c d = true → False)
    (sig_101r : ∀ a b c d : Fin 8, a < b ∧ b < c ∧ c < d →
      o a b d = true → o a c d = false → o b c d = true → False)
    (sig_11_abd : ∀ a b c d : Fin 8, a < b ∧ b < c ∧ c < d →
      o a b c = true → o a b d = false → o b c d = true → False)
    (sig_11_acd : ∀ a b c d : Fin 8, a < b ∧ b < c ∧ c < d →
      o a b c = true → o a c d = false → o b c d = true → False)
    (cap4 : ∀ a b c d : Fin 8, a < b ∧ b < c ∧ c < d →
      o a b c = false → o b c d = false → False)
    (cup5 : ∀ a b c d e : Fin 8, a < b ∧ b < c ∧ c < d ∧ d < e →
      o a b c = true → o b c d = true → o c d e = true → False)
    (no_mf5 : ∀ a b c d e : Fin 8, a < b ∧ b < c ∧ c < d ∧ d < e →
      ∀ s1 s2 s3 : Bool,
      o a b c = s1 → o a b d = s1 → o a b e = s1 →
      o a c d = s2 → o a c e = s2 → o b c d = s2 → o b c e = s2 →
      o a d e = s3 → o b d e = s3 → o c d e = s3 → False) : False := by
  cases h012 : o 0 1 2
  ·
    have h123 := of_nf (fun h => cap4 0 1 2 3 (by decide) h012 h)
    have h124 := of_nf (fun h => cap4 0 1 2 4 (by decide) h012 h)
    have h125 := of_nf (fun h => cap4 0 1 2 5 (by decide) h012 h)
    have h126 := of_nf (fun h => cap4 0 1 2 6 (by decide) h012 h)
    have h127 := of_nf (fun h => cap4 0 1 2 7 (by decide) h012 h)
    cases h234 : o 2 3 4
    ·
      have h023 := of_nf (fun h => cap4 0 2 3 4 (by decide) h h234)
      have h345 := of_nf (fun h => cap4 2 3 4 5 (by decide) h234 h)
      have h346 := of_nf (fun h => cap4 2 3 4 6 (by decide) h234 h)
      have h347 := of_nf (fun h => cap4 2 3 4 7 (by decide) h234 h)
      cases h134 : o 1 3 4
      ·
        have h013 := of_nf (fun h => cap4 0 1 3 4 (by decide) h h134)
        cases h235 : o 2 3 5
        ·
          have h356 := of_nf (fun h => cap4 2 3 5 6 (by decide) h235 h)
          have h357 := of_nf (fun h => cap4 2 3 5 7 (by decide) h235 h)
          have h135 := of_nt (fun h => cup5 0 1 3 5 6 (by decide) h013 h h356)
          cases h245 : o 2 4 5
          ·
            have h024 := of_nf (fun h => cap4 0 2 4 5 (by decide) h h245)
            have h456 := of_nf (fun h => cap4 2 4 5 6 (by decide) h245 h)
            have h457 := of_nf (fun h => cap4 2 4 5 7 (by decide) h245 h)
            have h034 := of_nt (fun h => cup5 0 3 4 5 6 (by decide) h h345 h456)
            have h567 := of_nt (fun h => cup5 3 4 5 6 7 (by decide) h345 h456 h)
            have h056 := of_nf (fun h => cap4 0 5 6 7 (by decide) h h567)
            have h156 := of_nf (fun h => cap4 1 5 6 7 (by decide) h h567)
            have h256 := of_nf (fun h => cap4 2 5 6 7 (by decide) h h567)
            cases h136 : o 1 3 6
            ·
              have h236 := of_nt (fun h => sig_101r 1 2 3 6 (by decide) h126 h136 h)
              have h367 := of_nf (fun h => cap4 1 3 6 7 (by decide) h136 h)
              exact no_mf5 1 2 3 5 6 (by decide) true false true h123 h125 h126 h135 h136 h235 h236 h156 h256 h356
            ·
              have h016 := of_nf (fun h => sig_11_abd 0 1 3 6 (by decide) h013 h h136)
              have h036 := of_nf (fun h => sig_11_acd 0 1 3 6 (by decide) h013 h h136)
              have h026 := of_nf (fun h => sig_101 0 2 3 6 (by decide) h023 h h036)
              have h046 := of_nf (fun h => sig_010 0 3 4 6 (by decide) h034 h036 h)
              have h146 := of_nf (fun h => sig_010 1 3 4 6 (by decide) h134 h136 h)
              have h367 := of_nt (fun h => cup5 0 1 3 6 7 (by decide) h013 h136 h)
              have h236 := of_nf (fun h => cap4 2 3 6 7 (by decide) h h367)
              have h467 := of_nt (fun h => sig_101r 3 4 6 7 (by decide) h347 h367 h)
              exact no_mf5 3 4 5 6 7 (by decide) true true false h345 h346 h347 h356 h357 h456 h457 h367 h467 h567
          ·
            have h145 := of_nf (fun h => sig_101r 1 2 4 5 (by decide) h125 h h245)
            have h456 := of_nt (fun h => cup5 1 2 4 5 6 (by decide) h124 h245 h)
            have h457 := of_nt (fun h => cup5 1 2 4 5 7 (by decide) h124 h245 h)
            exact no_mf5 1 2 3 4 5 (by decide) true false true h123 h124 h125 h134 h135 h234 h235 h145 h245 h345
        ·
          have h025 := of_nf (fun h => sig_11_abd 0 2 3 5 (by decide) h023 h h235)
          have h035 := of_nf (fun h => sig_11_acd 0 2 3 5 (by decide) h023 h h235)
          have h045 := of_nf (fun h => sig_101r 0 3 4 5 (by decide) h035 h h345)
          have h135 := of_nf (fun h => sig_101r 1 2 3 5 (by decide) h125 h h235)
          have h145 := of_nf (fun h => sig_010 1 3 4 5 (by decide) h134 h135 h)
          have h245 := of_nf (fun h => sig_010 2 3 4 5 (by decide) h234 h235 h)
          have h356 := of_nt (fun h => cup5 0 1 3 5 6 (by decide) h013 h135 h)
          have h357 := of_nt (fun h => cup5 0 1 3 5 7 (by decide) h013 h135 h)
          have h456 := of_nt (fun h => cup5 1 2 4 5 6 (by decide) h124 h245 h)
          have h457 := of_nt (fun h => cup5 1 2 4 5 7 (by decide) h124 h245 h)
          have h015 := of_nf (fun h => sig_101 0 1 3 5 (by decide) h013 h h035)
          have h567 := of_nf (fun h => cap4 3 5 6 7 (by decide) h356 h)
          have h156 := of_nt (fun h => cup5 0 1 5 6 7 (by decide) h015 h h567)
          have h256 := of_nt (fun h => cup5 0 2 5 6 7 (by decide) h025 h h567)
          cases h236 : o 2 3 6
          ·
            have h367 := of_nf (fun h => cap4 2 3 6 7 (by decide) h236 h)
            have h136 := of_nt (fun h => cup5 0 1 3 6 7 (by decide) h013 h h367)
            cases h467 : o 4 6 7
            ·
              have h046 := of_nf (fun h => cap4 0 4 6 7 (by decide) h h467)
              have h146 := of_nf (fun h => cap4 1 4 6 7 (by decide) h h467)
              have h246 := of_nf (fun h => cap4 2 4 6 7 (by decide) h h467)
              exact no_mf5 1 2 3 4 6 (by decide) true false true h123 h124 h126 h134 h136 h234 h236 h146 h246 h346
            ·
              have h034 := of_nt (fun h => cup5 0 3 4 6 7 (by decide) h h346 h467)
              have h246 := of_nt (fun h => cup5 1 2 4 6 7 (by decide) h124 h h467)
              exact no_mf5 3 4 5 6 7 (by decide) true false true h345 h346 h347 h356 h357 h456 h457 h367 h467 h567
          ·
            have h026 := of_nf (fun h => sig_11_abd 0 2 3 6 (by decide) h023 h h236)
            have h036 := of_nf (fun h => sig_11_acd 0 2 3 6 (by decide) h023 h h236)
            have h046 := of_nf (fun h => sig_101r 0 3 4 6 (by decide) h036 h h346)
            have h136 := of_nf (fun h => sig_101r 1 2 3 6 (by decide) h126 h h236)
            have h146 := of_nf (fun h => sig_010 1 3 4 6 (by decide) h134 h136 h)
            have h246 := of_nf (fun h => sig_010 2 3 4 6 (by decide) h234 h236 h)
            have h367 := of_nt (fun h => cup5 0 1 3 6 7 (by decide) h013 h136 h)
            have h467 := of_nt (fun h => cup5 1 2 4 6 7 (by decide) h124 h246 h)
            exact no_mf5 1 2 3 5 6 (by decide) true true false h123 h125 h126 h135 h136 h235 h236 h156 h256 h356
      ·
        have h135 := of_nf (fun h => sig_11_abd 1 3 4 5 (by decide) h134 h h345)
        have h145 := of_nf (fun h => sig_11_acd 1 3 4 5 (by decide) h134 h h345)
        have h136 := of_nf (fun h => sig_11_abd 1 3 4 6 (by decide) h134 h h346)
        have h146 := of_nf (fun h => sig_11_acd 1 3 4 6 (by decide) h134 h h346)
        have h137 := of_nf (fun h => sig_11_abd 1 3 4 7 (by decide) h134 h h347)
        have h147 := of_nf (fun h => sig_11_acd 1 3 4 7 (by decide) h134 h h347)
        have h013 := of_nt (fun h => cup5 0 1 3 4 5 (by decide) h h134 h345)
        have h456 := of_nt (fun h => cup5 1 3 4 5 6 (by decide) h134 h345 h)
        have h457 := of_nt (fun h => cup5 1 3 4 5 7 (by decide) h134 h345 h)
        have h467 := of_nt (fun h => cup5 1 3 4 6 7 (by decide) h134 h346 h)
        have h045 := of_nf (fun h => cap4 0 4 5 6 (by decide) h h456)
        have h046 := of_nf (fun h => cap4 0 4 6 7 (by decide) h h467)
        have h245 := of_nf (fun h => cap4 2 4 5 6 (by decide) h h456)
        have h246 := of_nf (fun h => cap4 2 4 6 7 (by decide) h h467)
        have h567 := of_nf (fun h => cap4 4 5 6 7 (by decide) h456 h)
        have h256 := of_nt (fun h => cup5 1 2 5 6 7 (by decide) h125 h h567)
        have h356 := of_nt (fun h => cup5 1 3 5 6 7 (by decide) h135 h h567)
        have h025 := of_nf (fun h => cap4 0 2 5 6 (by decide) h h256)
        have h035 := of_nf (fun h => cap4 0 3 5 6 (by decide) h h356)
        have h235 := of_nf (fun h => cap4 2 3 5 6 (by decide) h h356)
        have h357 := of_nt (fun h => cup5 0 2 3 5 7 (by decide) h023 h235 h)
        cases h156 : o 1 5 6
        ·
          have h015 := of_nf (fun h => cap4 0 1 5 6 (by decide) h h156)
          exact no_mf5 1 2 4 5 6 (by decide) true true false h124 h125 h126 h145 h146 h245 h246 h156 h256 h456
        ·
          have h157 := of_nf (fun h => sig_11_abd 1 5 6 7 (by decide) h156 h h567)
          have h167 := of_nf (fun h => sig_11_acd 1 5 6 7 (by decide) h156 h h567)
          have h015 := of_nt (fun h => cup5 0 1 5 6 7 (by decide) h h156 h567)
          exact no_mf5 0 1 2 3 5 (by decide) false true true h012 h013 h015 h023 h025 h123 h125 h035 h135 h235
    ·
      have h134 := of_nf (fun h => sig_101r 1 2 3 4 (by decide) h124 h h234)
      have h345 := of_nt (fun h => cup5 1 2 3 4 5 (by decide) h123 h234 h)
      have h346 := of_nt (fun h => cup5 1 2 3 4 6 (by decide) h123 h234 h)
      have h347 := of_nt (fun h => cup5 1 2 3 4 7 (by decide) h123 h234 h)
      have h034 := of_nf (fun h => cap4 0 3 4 5 (by decide) h h345)
      have h456 := of_nf (fun h => cap4 3 4 5 6 (by decide) h345 h)
      have h457 := of_nf (fun h => cap4 3 4 5 7 (by decide) h345 h)
      have h467 := of_nf (fun h => cap4 3 4 6 7 (by decide) h346 h)
      have h245 := of_nt (fun h => cup5 1 2 4 5 6 (by decide) h124 h h456)
      have h246 := of_nt (fun h => cup5 1 2 4 6 7 (by decide) h124 h h467)
      have h024 := of_nf (fun h => cap4 0 2 4 5 (by decide) h h245)
      cases h145 : o 1 4 5
      ·
        have h014 := of_nf (fun h => cap4 0 1 4 5 (by decide) h h145)
        have h146 := of_nt (fun h => cup5 0 1 4 6 7 (by decide) h014 h h467)
        cases h235 : o 2 3 5
        ·
          have h023 := of_nf (fun h => cap4 0 2 3 5 (by decide) h h235)
          have h356 := of_nf (fun h => cap4 2 3 5 6 (by decide) h235 h)
          have h357 := of_nf (fun h => cap4 2 3 5 7 (by decide) h235 h)
          cases h136 : o 1 3 6
          ·
            have h013 := of_nf (fun h => cap4 0 1 3 6 (by decide) h h136)
            have h236 := of_nt (fun h => sig_101r 1 2 3 6 (by decide) h126 h136 h)
            have h135 := of_nt (fun h => sig_11_abd 1 3 5 6 (by decide) h h136 h356)
            have h367 := of_nf (fun h => cap4 1 3 6 7 (by decide) h136 h)
            cases h567 : o 5 6 7
            ·
              have h056 := of_nf (fun h => cap4 0 5 6 7 (by decide) h h567)
              have h156 := of_nf (fun h => cap4 1 5 6 7 (by decide) h h567)
              have h256 := of_nf (fun h => cap4 2 5 6 7 (by decide) h h567)
              exact no_mf5 1 2 3 5 6 (by decide) true false true h123 h125 h126 h135 h136 h235 h236 h156 h256 h356
            ·
              have h035 := of_nt (fun h => cup5 0 3 5 6 7 (by decide) h h356 h567)
              have h045 := of_nt (fun h => cup5 0 4 5 6 7 (by decide) h h456 h567)
              have h256 := of_nt (fun h => cup5 1 2 5 6 7 (by decide) h125 h h567)
              exact no_mf5 3 4 5 6 7 (by decide) false true true h345 h346 h347 h356 h357 h456 h457 h367 h467 h567
          ·
            have h156 := of_nf (fun h => sig_101r 1 3 5 6 (by decide) h136 h h356)
            cases h135 : o 1 3 5
            ·
              have h013 := of_nf (fun h => cap4 0 1 3 5 (by decide) h h135)
              have h016 := of_nf (fun h => sig_11_abd 0 1 3 6 (by decide) h013 h h136)
              have h036 := of_nf (fun h => sig_11_acd 0 1 3 6 (by decide) h013 h h136)
              have h056 := of_nf (fun h => sig_101r 0 1 5 6 (by decide) h016 h h156)
              have h026 := of_nf (fun h => sig_101 0 2 3 6 (by decide) h023 h h036)
              have h367 := of_nt (fun h => cup5 0 1 3 6 7 (by decide) h013 h136 h)
              have h236 := of_nf (fun h => cap4 2 3 6 7 (by decide) h h367)
              have h567 := of_nt (fun h => sig_101r 3 5 6 7 (by decide) h357 h367 h)
              exact no_mf5 1 2 3 4 6 (by decide) true true false h123 h124 h126 h134 h136 h234 h236 h146 h246 h346
            ·
              have h137 := of_nf (fun h => sig_11_abd 1 3 5 7 (by decide) h135 h h357)
              have h157 := of_nf (fun h => sig_11_acd 1 3 5 7 (by decide) h135 h h357)
              have h013 := of_nt (fun h => cup5 0 1 3 5 6 (by decide) h h135 h356)
              have h567 := of_nt (fun h => cup5 1 3 5 6 7 (by decide) h135 h356 h)
              exact no_mf5 1 3 4 5 6 (by decide) true false true h134 h135 h136 h145 h146 h345 h346 h156 h356 h456
        ·
          have h135 := of_nf (fun h => sig_101r 1 2 3 5 (by decide) h125 h h235)
          have h356 := of_nt (fun h => cup5 1 2 3 5 6 (by decide) h123 h235 h)
          have h357 := of_nt (fun h => cup5 1 2 3 5 7 (by decide) h123 h235 h)
          exact no_mf5 1 2 3 4 5 (by decide) true true false h123 h124 h125 h134 h135 h234 h235 h145 h245 h345
      ·
        have h135 := of_nf (fun h => sig_101 1 3 4 5 (by decide) h134 h h145)
        have h146 := of_nf (fun h => sig_11_abd 1 4 5 6 (by decide) h145 h h456)
        have h156 := of_nf (fun h => sig_11_acd 1 4 5 6 (by decide) h145 h h456)
        have h147 := of_nf (fun h => sig_11_abd 1 4 5 7 (by decide) h145 h h457)
        have h157 := of_nf (fun h => sig_11_acd 1 4 5 7 (by decide) h145 h h457)
        have h167 := of_nf (fun h => sig_101r 1 4 6 7 (by decide) h147 h h467)
        have h014 := of_nt (fun h => cup5 0 1 4 5 6 (by decide) h h145 h456)
        have h567 := of_nt (fun h => cup5 1 4 5 6 7 (by decide) h145 h456 h)
        have h013 := of_nt (fun h => sig_101 0 1 3 4 (by decide) h h014 h034)
        have h136 := of_nf (fun h => cap4 0 1 3 6 (by decide) h013 h)
        have h137 := of_nf (fun h => cap4 0 1 3 7 (by decide) h013 h)
        have h056 := of_nf (fun h => cap4 0 5 6 7 (by decide) h h567)
        have h256 := of_nf (fun h => cap4 2 5 6 7 (by decide) h h567)
        have h356 := of_nf (fun h => cap4 3 5 6 7 (by decide) h h567)
        have h235 := of_nt (fun h => cup5 1 2 3 5 6 (by decide) h123 h h356)
        have h023 := of_nf (fun h => cap4 0 2 3 5 (by decide) h h235)
        have h357 := of_nf (fun h => cap4 2 3 5 7 (by decide) h235 h)
        exact no_mf5 0 1 2 3 4 (by decide) false true true h012 h013 h014 h023 h024 h123 h124 h034 h134 h234
  ·
    cases h123 : o 1 2 3
    ·
      have h234 := of_nf (fun h => cap4 1 2 3 4 (by decide) h123 h)
      have h235 := of_nf (fun h => cap4 1 2 3 5 (by decide) h123 h)
      have h236 := of_nf (fun h => cap4 1 2 3 6 (by decide) h123 h)
      have h237 := of_nf (fun h => cap4 1 2 3 7 (by decide) h123 h)
      cases h023 : o 0 2 3
      ·
        cases h124 : o 1 2 4
        ·
          have h245 := of_nf (fun h => cap4 1 2 4 5 (by decide) h124 h)
          have h246 := of_nf (fun h => cap4 1 2 4 6 (by decide) h124 h)
          have h247 := of_nf (fun h => cap4 1 2 4 7 (by decide) h124 h)
          cases h024 : o 0 2 4
          ·
            cases h134 : o 1 3 4
            ·
              have h013 := of_nf (fun h => cap4 0 1 3 4 (by decide) h h134)
              have h345 := of_nf (fun h => cap4 1 3 4 5 (by decide) h134 h)
              have h346 := of_nf (fun h => cap4 1 3 4 6 (by decide) h134 h)
              have h347 := of_nf (fun h => cap4 1 3 4 7 (by decide) h134 h)
              have h456 := of_nt (fun h => cup5 2 3 4 5 6 (by decide) h234 h345 h)
              have h457 := of_nt (fun h => cup5 2 3 4 5 7 (by decide) h234 h345 h)
              have h467 := of_nt (fun h => cup5 2 3 4 6 7 (by decide) h234 h346 h)
              have h045 := of_nf (fun h => cap4 0 4 5 6 (by decide) h h456)
              have h046 := of_nf (fun h => cap4 0 4 6 7 (by decide) h h467)
              have h145 := of_nf (fun h => cap4 1 4 5 6 (by decide) h h456)
              have h146 := of_nf (fun h => cap4 1 4 6 7 (by decide) h h467)
              have h567 := of_nf (fun h => cap4 4 5 6 7 (by decide) h456 h)
              have h356 := of_nt (fun h => cup5 2 3 5 6 7 (by decide) h235 h h567)
              have h035 := of_nf (fun h => cap4 0 3 5 6 (by decide) h h356)
              have h135 := of_nf (fun h => cap4 1 3 5 6 (by decide) h h356)
              have h357 := of_nt (fun h => cup5 0 1 3 5 7 (by decide) h013 h135 h)
              have h015 := of_nf (fun h => sig_101 0 1 3 5 (by decide) h013 h h035)
              have h156 := of_nt (fun h => cup5 0 1 5 6 7 (by decide) h015 h h567)
              cases h256 : o 2 5 6
              ·
                have h025 := of_nf (fun h => cap4 0 2 5 6 (by decide) h h256)
                have h125 := of_nf (fun h => cap4 1 2 5 6 (by decide) h h256)
                have h257 := of_nt (fun h => cup5 0 1 2 5 7 (by decide) h012 h125 h)
                exact no_mf5 2 3 4 5 6 (by decide) true true false h234 h235 h236 h245 h246 h345 h346 h256 h356 h456
              ·
                have h126 := of_nt (fun h => sig_101r 1 2 5 6 (by decide) h h156 h256)
                have h125 := of_nt (fun h => sig_11_abd 1 2 5 6 (by decide) h h126 h256)
                have h257 := of_nf (fun h => cap4 1 2 5 7 (by decide) h125 h)
                have h267 := of_nf (fun h => cap4 1 2 6 7 (by decide) h126 h)
                have h025 := of_nt (fun h => cup5 0 2 5 6 7 (by decide) h h256 h567)
                exact no_mf5 0 1 2 3 5 (by decide) true false true h012 h013 h015 h023 h025 h123 h125 h035 h135 h235
            ·
              cases h034 : o 0 3 4
              ·
                have h014 := of_nt (fun h => sig_101r 0 1 3 4 (by decide) h h034 h134)
                have h013 := of_nt (fun h => sig_11_abd 0 1 3 4 (by decide) h h014 h134)
                have h135 := of_nf (fun h => cap4 0 1 3 5 (by decide) h013 h)
                have h136 := of_nf (fun h => cap4 0 1 3 6 (by decide) h013 h)
                have h137 := of_nf (fun h => cap4 0 1 3 7 (by decide) h013 h)
                have h145 := of_nf (fun h => cap4 0 1 4 5 (by decide) h014 h)
                have h146 := of_nf (fun h => cap4 0 1 4 6 (by decide) h014 h)
                have h147 := of_nf (fun h => cap4 0 1 4 7 (by decide) h014 h)
                have h345 := of_nf (fun h => cap4 0 3 4 5 (by decide) h034 h)
                have h346 := of_nf (fun h => cap4 0 3 4 6 (by decide) h034 h)
                have h347 := of_nf (fun h => cap4 0 3 4 7 (by decide) h034 h)
                have h456 := of_nt (fun h => cup5 1 3 4 5 6 (by decide) h134 h345 h)
                have h457 := of_nt (fun h => cup5 1 3 4 5 7 (by decide) h134 h345 h)
                have h467 := of_nt (fun h => cup5 1 3 4 6 7 (by decide) h134 h346 h)
                have h045 := of_nf (fun h => cap4 0 4 5 6 (by decide) h h456)
                have h046 := of_nf (fun h => cap4 0 4 6 7 (by decide) h h467)
                have h567 := of_nf (fun h => cap4 4 5 6 7 (by decide) h456 h)
                have h356 := of_nt (fun h => cup5 1 3 5 6 7 (by decide) h135 h h567)
                have h035 := of_nf (fun h => cap4 0 3 5 6 (by decide) h h356)
                cases h256 : o 2 5 6
                ·
                  have h025 := of_nf (fun h => cap4 0 2 5 6 (by decide) h h256)
                  have h125 := of_nf (fun h => cap4 1 2 5 6 (by decide) h h256)
                  have h257 := of_nt (fun h => cup5 0 1 2 5 7 (by decide) h012 h125 h)
                  exact no_mf5 2 3 4 5 6 (by decide) true true false h234 h235 h236 h245 h246 h345 h346 h256 h356 h456
                ·
                  have h257 := of_nf (fun h => sig_11_abd 2 5 6 7 (by decide) h256 h h567)
                  have h267 := of_nf (fun h => sig_11_acd 2 5 6 7 (by decide) h256 h h567)
                  have h125 := of_nt (fun h => cup5 0 1 2 5 6 (by decide) h012 h h256)
                  have h126 := of_nt (fun h => cup5 0 1 2 6 7 (by decide) h012 h h267)
                  have h025 := of_nt (fun h => cup5 0 2 5 6 7 (by decide) h h256 h567)
                  exact no_mf5 1 2 3 4 5 (by decide) false true true h123 h124 h125 h134 h135 h234 h235 h145 h245 h345
              ·
                cases h013 : o 0 1 3
                ·
                  have h135 := of_nf (fun h => cap4 0 1 3 5 (by decide) h013 h)
                  have h136 := of_nf (fun h => cap4 0 1 3 6 (by decide) h013 h)
                  have h137 := of_nf (fun h => cap4 0 1 3 7 (by decide) h013 h)
                  cases h345 : o 3 4 5
                  ·
                    have h456 := of_nf (fun h => cap4 3 4 5 6 (by decide) h345 h)
                    have h457 := of_nf (fun h => cap4 3 4 5 7 (by decide) h345 h)
                    have h567 := of_nt (fun h => cup5 2 4 5 6 7 (by decide) h245 h456 h)
                    have h056 := of_nf (fun h => cap4 0 5 6 7 (by decide) h h567)
                    have h156 := of_nf (fun h => cap4 1 5 6 7 (by decide) h h567)
                    have h256 := of_nf (fun h => sig_101r 2 4 5 6 (by decide) h246 h h456)
                    have h257 := of_nf (fun h => sig_101r 2 4 5 7 (by decide) h247 h h457)
                    have h356 := of_nf (fun h => cap4 3 5 6 7 (by decide) h h567)
                    have h125 := of_nt (fun h => cup5 0 1 2 5 6 (by decide) h012 h h256)
                    cases h126 : o 1 2 6
                    ·
                      have h267 := of_nf (fun h => cap4 1 2 6 7 (by decide) h126 h)
                      exact no_mf5 1 2 3 5 6 (by decide) false true true h123 h125 h126 h135 h136 h235 h236 h156 h256 h356
                    ·
                      have h016 := of_nf (fun h => sig_11_abd 0 1 2 6 (by decide) h012 h h126)
                      have h026 := of_nf (fun h => sig_11_acd 0 1 2 6 (by decide) h012 h h126)
                      have h036 := of_nf (fun h => sig_010 0 1 3 6 (by decide) h013 h016 h)
                      have h046 := of_nf (fun h => sig_010 0 2 4 6 (by decide) h024 h026 h)
                      have h146 := of_nf (fun h => sig_010 1 2 4 6 (by decide) h124 h126 h)
                      have h267 := of_nt (fun h => cup5 0 1 2 6 7 (by decide) h012 h126 h)
                      have h367 := of_nt (fun h => sig_101r 2 3 6 7 (by decide) h237 h267 h)
                      have h467 := of_nt (fun h => sig_101r 2 4 6 7 (by decide) h247 h267 h)
                      have h346 := of_nf (fun h => cap4 3 4 6 7 (by decide) h h467)
                      exact no_mf5 2 4 5 6 7 (by decide) true true false h245 h246 h247 h256 h257 h456 h457 h267 h467 h567
                  ·
                    have h035 := of_nf (fun h => sig_11_abd 0 3 4 5 (by decide) h034 h h345)
                    have h045 := of_nf (fun h => sig_11_acd 0 3 4 5 (by decide) h034 h h345)
                    have h145 := of_nf (fun h => sig_101r 1 3 4 5 (by decide) h135 h h345)
                    have h456 := of_nt (fun h => cup5 0 3 4 5 6 (by decide) h034 h345 h)
                    have h457 := of_nt (fun h => cup5 0 3 4 5 7 (by decide) h034 h345 h)
                    have h567 := of_nf (fun h => cap4 4 5 6 7 (by decide) h456 h)
                    have h356 := of_nt (fun h => cup5 0 3 5 6 7 (by decide) h035 h h567)
                    cases h125 : o 1 2 5
                    ·
                      have h256 := of_nf (fun h => cap4 1 2 5 6 (by decide) h125 h)
                      have h257 := of_nf (fun h => cap4 1 2 5 7 (by decide) h125 h)
                      have h267 := of_nf (fun h => sig_101r 2 5 6 7 (by decide) h257 h h567)
                      have h126 := of_nt (fun h => cup5 0 1 2 6 7 (by decide) h012 h h267)
                      have h025 := of_nt (fun h => cup5 0 2 5 6 7 (by decide) h h256 h567)
                      exact no_mf5 0 2 3 4 5 (by decide) false true true h023 h024 h025 h034 h035 h234 h235 h045 h245 h345
                    ·
                      have h015 := of_nf (fun h => sig_11_abd 0 1 2 5 (by decide) h012 h h125)
                      have h025 := of_nf (fun h => sig_11_acd 0 1 2 5 (by decide) h012 h h125)
                      have h256 := of_nt (fun h => cup5 0 1 2 5 6 (by decide) h012 h125 h)
                      have h257 := of_nt (fun h => cup5 0 1 2 5 7 (by decide) h012 h125 h)
                      have h156 := of_nt (fun h => cup5 0 1 5 6 7 (by decide) h015 h h567)
                      have h357 := of_nt (fun h => sig_101r 2 3 5 7 (by decide) h237 h257 h)
                      cases h346 : o 3 4 6
                      ·
                        have h467 := of_nf (fun h => cap4 3 4 6 7 (by decide) h346 h)
                        have h267 := of_nf (fun h => sig_101r 2 4 6 7 (by decide) h247 h h467)
                        have h126 := of_nt (fun h => cup5 0 1 2 6 7 (by decide) h012 h h267)
                        exact no_mf5 2 4 5 6 7 (by decide) true false true h245 h246 h247 h256 h257 h456 h457 h267 h467 h567
                      ·
                        have h036 := of_nf (fun h => sig_11_abd 0 3 4 6 (by decide) h034 h h346)
                        have h046 := of_nf (fun h => sig_11_acd 0 3 4 6 (by decide) h034 h h346)
                        have h146 := of_nf (fun h => sig_101r 1 3 4 6 (by decide) h136 h h346)
                        have h467 := of_nt (fun h => cup5 0 3 4 6 7 (by decide) h034 h346 h)
                        exact no_mf5 1 3 4 5 6 (by decide) true true false h134 h135 h136 h145 h146 h345 h346 h156 h356 h456
                ·
                  have h014 := of_nf (fun h => sig_101 0 1 3 4 (by decide) h013 h h034)
                  have h345 := of_nt (fun h => cup5 0 1 3 4 5 (by decide) h013 h134 h)
                  have h346 := of_nt (fun h => cup5 0 1 3 4 6 (by decide) h013 h134 h)
                  have h347 := of_nt (fun h => cup5 0 1 3 4 7 (by decide) h013 h134 h)
                  exact no_mf5 0 1 2 3 4 (by decide) true false true h012 h013 h014 h023 h024 h123 h124 h034 h134 h234
          ·
            have h014 := of_nf (fun h => sig_101 0 1 2 4 (by decide) h012 h h024)
            have h034 := of_nf (fun h => sig_010 0 2 3 4 (by decide) h023 h024 h)
            have h025 := of_nf (fun h => sig_11_abd 0 2 4 5 (by decide) h024 h h245)
            have h045 := of_nf (fun h => sig_11_acd 0 2 4 5 (by decide) h024 h h245)
            have h026 := of_nf (fun h => sig_11_abd 0 2 4 6 (by decide) h024 h h246)
            have h046 := of_nf (fun h => sig_11_acd 0 2 4 6 (by decide) h024 h h246)
            have h027 := of_nf (fun h => sig_11_abd 0 2 4 7 (by decide) h024 h h247)
            have h047 := of_nf (fun h => sig_11_acd 0 2 4 7 (by decide) h024 h h247)
            have h035 := of_nf (fun h => sig_101 0 3 4 5 (by decide) h034 h h045)
            have h036 := of_nf (fun h => sig_101 0 3 4 6 (by decide) h034 h h046)
            have h037 := of_nf (fun h => sig_101 0 3 4 7 (by decide) h034 h h047)
            have h456 := of_nt (fun h => cup5 0 2 4 5 6 (by decide) h024 h245 h)
            have h457 := of_nt (fun h => cup5 0 2 4 5 7 (by decide) h024 h245 h)
            have h467 := of_nt (fun h => cup5 0 2 4 6 7 (by decide) h024 h246 h)
            have h015 := of_nf (fun h => sig_101 0 1 2 5 (by decide) h012 h h025)
            have h016 := of_nf (fun h => sig_101 0 1 2 6 (by decide) h012 h h026)
            have h017 := of_nf (fun h => sig_101 0 1 2 7 (by decide) h012 h h027)
            have h145 := of_nf (fun h => cap4 1 4 5 6 (by decide) h h456)
            have h146 := of_nf (fun h => cap4 1 4 6 7 (by decide) h h467)
            have h345 := of_nf (fun h => cap4 3 4 5 6 (by decide) h h456)
            have h346 := of_nf (fun h => cap4 3 4 6 7 (by decide) h h467)
            have h567 := of_nf (fun h => cap4 4 5 6 7 (by decide) h456 h)
            have h156 := of_nt (fun h => cup5 0 1 5 6 7 (by decide) h015 h h567)
            have h256 := of_nt (fun h => cup5 0 2 5 6 7 (by decide) h025 h h567)
            have h356 := of_nt (fun h => cup5 0 3 5 6 7 (by decide) h035 h h567)
            exact no_mf5 2 3 4 5 6 (by decide) true true false h234 h235 h236 h245 h246 h345 h346 h256 h356 h456
        ·
          have h014 := of_nf (fun h => sig_11_abd 0 1 2 4 (by decide) h012 h h124)
          have h024 := of_nf (fun h => sig_11_acd 0 1 2 4 (by decide) h012 h h124)
          have h034 := of_nf (fun h => sig_010 0 2 3 4 (by decide) h023 h024 h)
          have h134 := of_nf (fun h => sig_010 1 2 3 4 (by decide) h123 h124 h)
          have h245 := of_nt (fun h => cup5 0 1 2 4 5 (by decide) h012 h124 h)
          have h246 := of_nt (fun h => cup5 0 1 2 4 6 (by decide) h012 h124 h)
          have h247 := of_nt (fun h => cup5 0 1 2 4 7 (by decide) h012 h124 h)
          have h345 := of_nt (fun h => sig_101r 2 3 4 5 (by decide) h235 h245 h)
          have h346 := of_nt (fun h => sig_101r 2 3 4 6 (by decide) h236 h246 h)
          have h347 := of_nt (fun h => sig_101r 2 3 4 7 (by decide) h237 h247 h)
          have h456 := of_nf (fun h => cap4 2 4 5 6 (by decide) h245 h)
          have h457 := of_nf (fun h => cap4 2 4 5 7 (by decide) h245 h)
          have h467 := of_nf (fun h => cap4 2 4 6 7 (by decide) h246 h)
          have h145 := of_nt (fun h => cup5 0 1 4 5 6 (by decide) h014 h h456)
          have h146 := of_nt (fun h => cup5 0 1 4 6 7 (by decide) h014 h h467)
          cases h356 : o 3 5 6
          ·
            have h035 := of_nf (fun h => cap4 0 3 5 6 (by decide) h h356)
            have h135 := of_nf (fun h => cap4 1 3 5 6 (by decide) h h356)
            have h567 := of_nf (fun h => cap4 3 5 6 7 (by decide) h356 h)
            have h045 := of_nt (fun h => cup5 0 4 5 6 7 (by decide) h h456 h567)
            cases h257 : o 2 5 7
            ·
              have h025 := of_nf (fun h => cap4 0 2 5 7 (by decide) h h257)
              have h125 := of_nf (fun h => cap4 1 2 5 7 (by decide) h h257)
              have h357 := of_nt (fun h => sig_101r 2 3 5 7 (by decide) h237 h257 h)
              have h256 := of_nt (fun h => sig_11_abd 2 5 6 7 (by decide) h h257 h567)
              have h015 := of_nf (fun h => sig_101 0 1 2 5 (by decide) h012 h h025)
              have h156 := of_nt (fun h => cup5 0 1 5 6 7 (by decide) h015 h h567)
              exact no_mf5 0 1 2 4 5 (by decide) true true false h012 h014 h015 h024 h025 h124 h125 h045 h145 h245
            ·
              have h267 := of_nf (fun h => sig_101r 2 5 6 7 (by decide) h257 h h567)
              have h125 := of_nt (fun h => cup5 0 1 2 5 7 (by decide) h012 h h257)
              have h126 := of_nt (fun h => cup5 0 1 2 6 7 (by decide) h012 h h267)
              have h256 := of_nf (fun h => cap4 1 2 5 6 (by decide) h125 h)
              have h025 := of_nt (fun h => cup5 0 2 5 6 7 (by decide) h h256 h567)
              exact no_mf5 2 4 5 6 7 (by decide) false true true h245 h246 h247 h256 h257 h456 h457 h267 h467 h567
          ·
            have h256 := of_nf (fun h => sig_101r 2 3 5 6 (by decide) h236 h h356)
            have h125 := of_nt (fun h => cup5 0 1 2 5 6 (by decide) h012 h h256)
            have h567 := of_nt (fun h => cup5 2 3 5 6 7 (by decide) h235 h356 h)
            exact no_mf5 2 3 4 5 6 (by decide) true false true h234 h235 h236 h245 h246 h345 h346 h256 h356 h456
      ·
        have h013 := of_nf (fun h => sig_101 0 1 2 3 (by decide) h012 h h023)
        have h024 := of_nf (fun h => sig_11_abd 0 2 3 4 (by decide) h023 h h234)
        have h034 := of_nf (fun h => sig_11_acd 0 2 3 4 (by decide) h023 h h234)
        have h025 := of_nf (fun h => sig_11_abd 0 2 3 5 (by decide) h023 h h235)
        have h035 := of_nf (fun h => sig_11_acd 0 2 3 5 (by decide) h023 h h235)
        have h026 := of_nf (fun h => sig_11_abd 0 2 3 6 (by decide) h023 h h236)
        have h036 := of_nf (fun h => sig_11_acd 0 2 3 6 (by decide) h023 h h236)
        have h027 := of_nf (fun h => sig_11_abd 0 2 3 7 (by decide) h023 h h237)
        have h037 := of_nf (fun h => sig_11_acd 0 2 3 7 (by decide) h023 h h237)
        have h345 := of_nt (fun h => cup5 0 2 3 4 5 (by decide) h023 h234 h)
        have h346 := of_nt (fun h => cup5 0 2 3 4 6 (by decide) h023 h234 h)
        have h347 := of_nt (fun h => cup5 0 2 3 4 7 (by decide) h023 h234 h)
        have h356 := of_nt (fun h => cup5 0 2 3 5 6 (by decide) h023 h235 h)
        have h357 := of_nt (fun h => cup5 0 2 3 5 7 (by decide) h023 h235 h)
        have h367 := of_nt (fun h => cup5 0 2 3 6 7 (by decide) h023 h236 h)
        have h014 := of_nf (fun h => sig_101 0 1 2 4 (by decide) h012 h h024)
        have h015 := of_nf (fun h => sig_101 0 1 2 5 (by decide) h012 h h025)
        have h016 := of_nf (fun h => sig_101 0 1 2 6 (by decide) h012 h h026)
        have h017 := of_nf (fun h => sig_101 0 1 2 7 (by decide) h012 h h027)
        have h134 := of_nf (fun h => cap4 1 3 4 5 (by decide) h h345)
        have h135 := of_nf (fun h => cap4 1 3 5 6 (by decide) h h356)
        have h136 := of_nf (fun h => cap4 1 3 6 7 (by decide) h h367)
        have h456 := of_nf (fun h => cap4 3 4 5 6 (by decide) h345 h)
        have h457 := of_nf (fun h => cap4 3 4 5 7 (by decide) h345 h)
        have h467 := of_nf (fun h => cap4 3 4 6 7 (by decide) h346 h)
        have h567 := of_nf (fun h => cap4 3 5 6 7 (by decide) h356 h)
        have h145 := of_nt (fun h => cup5 0 1 4 5 6 (by decide) h014 h h456)
        have h146 := of_nt (fun h => cup5 0 1 4 6 7 (by decide) h014 h h467)
        have h156 := of_nt (fun h => cup5 0 1 5 6 7 (by decide) h015 h h567)
        have h245 := of_nt (fun h => cup5 0 2 4 5 6 (by decide) h024 h h456)
        have h246 := of_nt (fun h => cup5 0 2 4 6 7 (by decide) h024 h h467)
        have h256 := of_nt (fun h => cup5 0 2 5 6 7 (by decide) h025 h h567)
        have h045 := of_nt (fun h => cup5 0 4 5 6 7 (by decide) h h456 h567)
        exact no_mf5 0 1 3 4 5 (by decide) true true false h013 h014 h015 h034 h035 h134 h135 h045 h145 h345
    ·
      have h013 := of_nf (fun h => sig_11_abd 0 1 2 3 (by decide) h012 h h123)
      have h023 := of_nf (fun h => sig_11_acd 0 1 2 3 (by decide) h012 h h123)
      have h234 := of_nt (fun h => cup5 0 1 2 3 4 (by decide) h012 h123 h)
      have h235 := of_nt (fun h => cup5 0 1 2 3 5 (by decide) h012 h123 h)
      have h236 := of_nt (fun h => cup5 0 1 2 3 6 (by decide) h012 h123 h)
      have h237 := of_nt (fun h => cup5 0 1 2 3 7 (by decide) h012 h123 h)
      have h345 := of_nf (fun h => cap4 2 3 4 5 (by decide) h234 h)
      have h346 := of_nf (fun h => cap4 2 3 4 6 (by decide) h234 h)
      have h347 := of_nf (fun h => cap4 2 3 4 7 (by decide) h234 h)
      have h356 := of_nf (fun h => cap4 2 3 5 6 (by decide) h235 h)
      have h357 := of_nf (fun h => cap4 2 3 5 7 (by decide) h235 h)
      have h367 := of_nf (fun h => cap4 2 3 6 7 (by decide) h236 h)
      have h134 := of_nt (fun h => cup5 0 1 3 4 5 (by decide) h013 h h345)
      have h135 := of_nt (fun h => cup5 0 1 3 5 6 (by decide) h013 h h356)
      have h136 := of_nt (fun h => cup5 0 1 3 6 7 (by decide) h013 h h367)
      cases h137 : o 1 3 7
      ·
        cases h124 : o 1 2 4
        ·
          have h245 := of_nf (fun h => cap4 1 2 4 5 (by decide) h124 h)
          have h246 := of_nf (fun h => cap4 1 2 4 6 (by decide) h124 h)
          have h247 := of_nf (fun h => cap4 1 2 4 7 (by decide) h124 h)
          cases h456 : o 4 5 6
          ·
            have h045 := of_nf (fun h => cap4 0 4 5 6 (by decide) h h456)
            have h145 := of_nf (fun h => cap4 1 4 5 6 (by decide) h h456)
            have h567 := of_nf (fun h => cap4 4 5 6 7 (by decide) h456 h)
            have h035 := of_nt (fun h => cup5 0 3 5 6 7 (by decide) h h356 h567)
            have h034 := of_nt (fun h => sig_101 0 3 4 5 (by decide) h h035 h045)
            cases h257 : o 2 5 7
            ·
              have h025 := of_nf (fun h => cap4 0 2 5 7 (by decide) h h257)
              have h125 := of_nf (fun h => cap4 1 2 5 7 (by decide) h h257)
              have h457 := of_nt (fun h => sig_101r 2 4 5 7 (by decide) h247 h257 h)
              have h256 := of_nt (fun h => sig_11_abd 2 5 6 7 (by decide) h h257 h567)
              have h015 := of_nf (fun h => sig_101 0 1 2 5 (by decide) h012 h h025)
              have h156 := of_nt (fun h => cup5 0 1 5 6 7 (by decide) h015 h h567)
              exact no_mf5 0 1 2 3 5 (by decide) true true false h012 h013 h015 h023 h025 h123 h125 h035 h135 h235
            ·
              have h267 := of_nf (fun h => sig_101r 2 5 6 7 (by decide) h257 h h567)
              have h125 := of_nt (fun h => cup5 0 1 2 5 7 (by decide) h012 h h257)
              have h126 := of_nt (fun h => cup5 0 1 2 6 7 (by decide) h012 h h267)
              have h256 := of_nf (fun h => cap4 1 2 5 6 (by decide) h125 h)
              have h025 := of_nt (fun h => cup5 0 2 5 6 7 (by decide) h h256 h567)
              exact no_mf5 2 3 5 6 7 (by decide) false true true h235 h236 h237 h256 h257 h356 h357 h267 h367 h567
          ·
            have h256 := of_nf (fun h => sig_101r 2 4 5 6 (by decide) h246 h h456)
            have h125 := of_nt (fun h => cup5 0 1 2 5 6 (by decide) h012 h h256)
            have h024 := of_nt (fun h => cup5 0 2 4 5 6 (by decide) h h245 h456)
            have h034 := of_nt (fun h => cup5 0 3 4 5 6 (by decide) h h345 h456)
            have h567 := of_nt (fun h => cup5 2 4 5 6 7 (by decide) h245 h456 h)
            exact no_mf5 2 3 4 5 6 (by decide) false true true h234 h235 h236 h245 h246 h345 h346 h256 h356 h456
        ·
          have h014 := of_nf (fun h => sig_11_abd 0 1 2 4 (by decide) h012 h h124)
          have h024 := of_nf (fun h => sig_11_acd 0 1 2 4 (by decide) h012 h h124)
          have h245 := of_nt (fun h => cup5 0 1 2 4 5 (by decide) h012 h124 h)
          have h246 := of_nt (fun h => cup5 0 1 2 4 6 (by decide) h012 h124 h)
          have h247 := of_nt (fun h => cup5 0 1 2 4 7 (by decide) h012 h124 h)
          have h456 := of_nf (fun h => cap4 2 4 5 6 (by decide) h245 h)
          have h457 := of_nf (fun h => cap4 2 4 5 7 (by decide) h245 h)
          have h467 := of_nf (fun h => cap4 2 4 6 7 (by decide) h246 h)
          have h145 := of_nt (fun h => cup5 0 1 4 5 6 (by decide) h014 h h456)
          have h146 := of_nt (fun h => cup5 0 1 4 6 7 (by decide) h014 h h467)
          have h034 := of_nt (fun h => cup5 0 3 4 5 6 (by decide) h h345 h456)
          have h567 := of_nt (fun h => cup5 3 4 5 6 7 (by decide) h345 h456 h)
          exact no_mf5 0 1 2 3 4 (by decide) true true false h012 h013 h014 h023 h024 h123 h124 h034 h134 h234
      ·
        have h017 := of_nf (fun h => sig_11_abd 0 1 3 7 (by decide) h013 h h137)
        have h037 := of_nf (fun h => sig_11_acd 0 1 3 7 (by decide) h013 h h137)
        have h027 := of_nf (fun h => sig_101 0 2 3 7 (by decide) h023 h h037)
        have h047 := of_nf (fun h => sig_101r 0 3 4 7 (by decide) h037 h h347)
        have h057 := of_nf (fun h => sig_101r 0 3 5 7 (by decide) h037 h h357)
        have h067 := of_nf (fun h => sig_101r 0 3 6 7 (by decide) h037 h h367)
        have h127 := of_nf (fun h => sig_101 1 2 3 7 (by decide) h123 h h137)
        have h147 := of_nf (fun h => sig_010 1 3 4 7 (by decide) h134 h137 h)
        have h157 := of_nf (fun h => sig_010 1 3 5 7 (by decide) h135 h137 h)
        have h167 := of_nf (fun h => sig_010 1 3 6 7 (by decide) h136 h137 h)
        cases h124 : o 1 2 4
        ·
          have h245 := of_nf (fun h => cap4 1 2 4 5 (by decide) h124 h)
          have h246 := of_nf (fun h => cap4 1 2 4 6 (by decide) h124 h)
          have h247 := of_nf (fun h => cap4 1 2 4 7 (by decide) h124 h)
          cases h457 : o 4 5 7
          ·
            have h045 := of_nf (fun h => cap4 0 4 5 7 (by decide) h h457)
            have h145 := of_nf (fun h => cap4 1 4 5 7 (by decide) h h457)
            cases h456 : o 4 5 6
            ·
              have h567 := of_nf (fun h => cap4 4 5 6 7 (by decide) h456 h)
              have h035 := of_nt (fun h => cup5 0 3 5 6 7 (by decide) h h356 h567)
              have h034 := of_nt (fun h => sig_101 0 3 4 5 (by decide) h h035 h045)
              cases h015 : o 0 1 5
              ·
                have h025 := of_nt (fun h => sig_101 0 1 2 5 (by decide) h012 h015 h)
                have h125 := of_nt (fun h => sig_11_abd 0 1 2 5 (by decide) h012 h015 h)
                have h014 := of_nt (fun h => sig_101 0 1 4 5 (by decide) h h015 h045)
                have h146 := of_nf (fun h => cap4 0 1 4 6 (by decide) h014 h)
                have h156 := of_nf (fun h => cap4 0 1 5 6 (by decide) h015 h)
                have h024 := of_nt (fun h => sig_101 0 2 4 5 (by decide) h h025 h045)
                have h256 := of_nf (fun h => cap4 0 2 5 6 (by decide) h025 h)
                have h257 := of_nf (fun h => cap4 0 2 5 7 (by decide) h025 h)
                have h267 := of_nf (fun h => sig_101r 2 5 6 7 (by decide) h257 h h567)
                have h126 := of_nt (fun h => cup5 0 1 2 6 7 (by decide) h012 h h267)
                exact no_mf5 2 3 5 6 7 (by decide) false true true h235 h236 h237 h256 h257 h356 h357 h267 h367 h567
              ·
                have h156 := of_nt (fun h => cup5 0 1 5 6 7 (by decide) h015 h h567)
                cases h025 : o 0 2 5
                ·
                  have h125 := of_nt (fun h => sig_101r 0 1 2 5 (by decide) h015 h025 h)
                  have h024 := of_nt (fun h => sig_101 0 2 4 5 (by decide) h h025 h045)
                  have h256 := of_nf (fun h => cap4 0 2 5 6 (by decide) h025 h)
                  have h257 := of_nf (fun h => cap4 0 2 5 7 (by decide) h025 h)
                  have h126 := of_nt (fun h => sig_010 1 2 5 6 (by decide) h125 h h156)
                  have h267 := of_nf (fun h => cap4 1 2 6 7 (by decide) h126 h)
                  exact no_mf5 2 3 5 6 7 (by decide) false true true h235 h236 h237 h256 h257 h356 h357 h267 h367 h567
                ·
                  have h256 := of_nt (fun h => cup5 0 2 5 6 7 (by decide) h025 h h567)
                  have h125 := of_nf (fun h => cap4 1 2 5 6 (by decide) h h256)
                  have h257 := of_nt (fun h => cup5 0 1 2 5 7 (by decide) h012 h125 h)
                  exact no_mf5 0 1 2 3 5 (by decide) true true false h012 h013 h015 h023 h025 h123 h125 h035 h135 h235
            ·
              have h046 := of_nf (fun h => sig_11_abd 0 4 5 6 (by decide) h045 h h456)
              have h056 := of_nf (fun h => sig_11_acd 0 4 5 6 (by decide) h045 h h456)
              have h146 := of_nf (fun h => sig_11_abd 1 4 5 6 (by decide) h145 h h456)
              have h156 := of_nf (fun h => sig_11_acd 1 4 5 6 (by decide) h145 h h456)
              have h256 := of_nf (fun h => sig_101r 2 4 5 6 (by decide) h246 h h456)
              have h467 := of_nt (fun h => sig_101 4 5 6 7 (by decide) h456 h457 h)
              have h567 := of_nt (fun h => sig_11_abd 4 5 6 7 (by decide) h456 h457 h)
              have h125 := of_nt (fun h => cup5 0 1 2 5 6 (by decide) h012 h h256)
              have h014 := of_nt (fun h => cup5 0 1 4 5 6 (by decide) h h145 h456)
              have h024 := of_nt (fun h => cup5 0 2 4 5 6 (by decide) h h245 h456)
              have h034 := of_nt (fun h => cup5 0 3 4 5 6 (by decide) h h345 h456)
              exact no_mf5 1 3 4 5 6 (by decide) false true true h134 h135 h136 h145 h146 h345 h346 h156 h356 h456
          ·
            have h257 := of_nf (fun h => sig_101r 2 4 5 7 (by decide) h247 h h457)
            have h125 := of_nt (fun h => cup5 0 1 2 5 7 (by decide) h012 h h257)
            have h024 := of_nt (fun h => cup5 0 2 4 5 7 (by decide) h h245 h457)
            have h034 := of_nt (fun h => cup5 0 3 4 5 7 (by decide) h h345 h457)
            exact no_mf5 2 3 4 5 7 (by decide) false true true h234 h235 h237 h245 h247 h345 h347 h257 h357 h457
        ·
          have h014 := of_nf (fun h => sig_11_abd 0 1 2 4 (by decide) h012 h h124)
          have h024 := of_nf (fun h => sig_11_acd 0 1 2 4 (by decide) h012 h h124)
          have h245 := of_nt (fun h => cup5 0 1 2 4 5 (by decide) h012 h124 h)
          have h246 := of_nt (fun h => cup5 0 1 2 4 6 (by decide) h012 h124 h)
          have h247 := of_nt (fun h => cup5 0 1 2 4 7 (by decide) h012 h124 h)
          have h456 := of_nf (fun h => cap4 2 4 5 6 (by decide) h245 h)
          have h457 := of_nf (fun h => cap4 2 4 5 7 (by decide) h245 h)
          have h467 := of_nf (fun h => cap4 2 4 6 7 (by decide) h246 h)
          have h145 := of_nt (fun h => cup5 0 1 4 5 6 (by decide) h014 h h456)
          have h146 := of_nt (fun h => cup5 0 1 4 6 7 (by decide) h014 h h467)
          have h034 := of_nt (fun h => cup5 0 3 4 5 6 (by decide) h h345 h456)
          have h567 := of_nt (fun h => cup5 3 4 5 6 7 (by decide) h345 h456 h)
          exact no_mf5 0 1 2 3 4 (by decide) true true false h012 h013 h014 h023 h024 h123 h124 h034 h134 h234

private lemma exists_sorted_fin8 (Q : Finset (ℝ × ℝ)) (hcard : Q.card = 8)
    (hinj : Set.InjOn Prod.fst (Q : Set (ℝ × ℝ))) :
    ∃ p : Fin 8 → ℝ × ℝ, (∀ i, p i ∈ Q) ∧ StrictMono (fun i => (p i).1) := by
  let Xs : Finset ℝ := Q.image Prod.fst
  have hXcard : Xs.card = 8 := by
    rw [Finset.card_image_of_injOn hinj, hcard]
  let e : Fin 8 ≃o Xs := Xs.orderIsoOfFin hXcard
  have hmem : ∀ i : Fin 8, (e i : ℝ) ∈ Q.image Prod.fst := fun i => (e i).2
  choose p hpQ hpfst using fun i => Finset.mem_image.mp (hmem i)
  refine ⟨p, hpQ, ?_⟩
  intro i j hij
  dsimp only
  rw [hpfst i, hpfst j]
  exact e.strictMono hij

private theorem prove_h1 : OMA.R_Erdos107_erdos_107_R1_H1_R2_H2_R1.H1 := by
  intro Q hcard hinj hgp hnocap
  obtain ⟨p, hpQ, hmono⟩ := exists_sorted_fin8 Q hcard hinj
  have hp_inj : Function.Injective p := fun i j hij =>
    hmono.injective (congrArg Prod.fst hij)
  let o : Fin 8 → Fin 8 → Fin 8 → Bool :=
    fun i j k => decide (0 < orient (p i) (p j) (p k))
  have ho_pos : ∀ {i j k : Fin 8}, i < j → j < k →
      o i j k = true → 0 < orient (p i) (p j) (p k) := by
    intro i j k _ _ h
    exact of_decide_eq_true h
  have ho_neg : ∀ {i j k : Fin 8}, i < j → j < k →
      o i j k = false → orient (p i) (p j) (p k) < 0 := by
    intro i j k hij hjk h
    have hle : ¬ 0 < orient (p i) (p j) (p k) := of_decide_eq_false h
    have hne : orient (p i) (p j) (p k) ≠ 0 :=
      hgp (p i) (hpQ i) (p j) (hpQ j) (p k) (hpQ k) (hmono hij) (hmono hjk)
    exact lt_of_le_of_ne (not_lt.mp hle) hne
  by_contra hno5
  apply signotope_core o
  · intro a b c d ⟨hab, hbc, hcd⟩ h1 h2 h3
    have hlt := neg_of_neg_neg
      (sub_pos.mpr (hmono (hab.trans hbc)))
      (sub_pos.mpr (hmono (hab.trans (hbc.trans hcd))))
      (sub_pos.mpr (hmono hab))
      (id_abd_from_abc_acd (p a) (p b) (p c) (p d))
      (ho_neg hab hbc h1) (ho_neg (hab.trans hbc) hcd h3)
    linarith [ho_pos hab (hbc.trans hcd) h2]
  · intro a b c d ⟨hab, hbc, hcd⟩ h1 h2 h3
    have hgt := pos_of_pos_pos
      (sub_pos.mpr (hmono (hab.trans hbc)))
      (sub_pos.mpr (hmono (hab.trans (hbc.trans hcd))))
      (sub_pos.mpr (hmono hab))
      (id_abd_from_abc_acd (p a) (p b) (p c) (p d))
      (ho_pos hab hbc h1) (ho_pos (hab.trans hbc) hcd h3)
    linarith [ho_neg hab (hbc.trans hcd) h2]
  · intro a b c d ⟨hab, hbc, hcd⟩ h1 h2 h3
    have hgt := pos_of_pos_pos
      (sub_pos.mpr (hmono (hbc.trans hcd)))
      (sub_pos.mpr (hmono hcd))
      (sub_pos.mpr (hmono (hab.trans (hbc.trans hcd))))
      (id_acd_from_abd_bcd (p a) (p b) (p c) (p d))
      (ho_pos hab (hbc.trans hcd) h1) (ho_pos hbc hcd h3)
    linarith [ho_neg (hab.trans hbc) hcd h2]
  · intro a b c d ⟨hab, hbc, hcd⟩ h1 h2 h3
    have hgt := pos_of_pos_pos
      (sub_pos.mpr (hmono hbc))
      (sub_pos.mpr (hmono (hbc.trans hcd)))
      (sub_pos.mpr (hmono hab))
      (id_abd (p a) (p b) (p c) (p d))
      (ho_pos hab hbc h1) (ho_pos hbc hcd h3)
    linarith [ho_neg hab (hbc.trans hcd) h2]
  · intro a b c d ⟨hab, hbc, hcd⟩ h1 h2 h3
    have hgt := pos_of_pos_pos
      (sub_pos.mpr (hmono hbc))
      (sub_pos.mpr (hmono (hab.trans hbc)))
      (sub_pos.mpr (hmono hcd))
      (id_acd (p a) (p b) (p c) (p d))
      (ho_pos hbc hcd h3) (ho_pos hab hbc h1)
    linarith [ho_neg (hab.trans hbc) hcd h2]
  · intro a b c d ⟨hab, hbc, hcd⟩ h1 h2
    have h_abc : orient (p a) (p b) (p c) < 0 := ho_neg hab hbc h1
    have h_bcd : orient (p b) (p c) (p d) < 0 := ho_neg hbc hcd h2
    have h_abd : orient (p a) (p b) (p d) < 0 :=
      neg_of_neg_neg (sub_pos.mpr (hmono hbc)) (sub_pos.mpr (hmono (hbc.trans hcd)))
        (sub_pos.mpr (hmono hab)) (id_abd (p a) (p b) (p c) (p d)) h_abc h_bcd
    have h_acd : orient (p a) (p c) (p d) < 0 :=
      neg_of_neg_neg (sub_pos.mpr (hmono hbc)) (sub_pos.mpr (hmono (hab.trans hbc)))
        (sub_pos.mpr (hmono hcd)) (id_acd (p a) (p b) (p c) (p d)) h_bcd h_abc
    apply hnocap
    let idx : Finset (Fin 8) := {a, b, c, d}
    refine ⟨idx.image p, ?_, ?_, ?_⟩
    · intro x hx
      rcases Finset.mem_image.mp hx with ⟨i, _, rfl⟩
      exact hpQ i
    · rw [Finset.card_image_of_injective _ hp_inj]
      have hne_ab : a ≠ b := hab.ne
      have hne_ac : a ≠ c := (hab.trans hbc).ne
      have hne_ad : a ≠ d := (hab.trans (hbc.trans hcd)).ne
      have hne_bc : b ≠ c := hbc.ne
      have hne_bd : b ≠ d := (hbc.trans hcd).ne
      have hne_cd : c ≠ d := hcd.ne
      simp [idx, hne_ab, hne_ac, hne_ad, hne_bc, hne_bd, hne_cd]
    · intro x hx y hy z hz hxy hyz
      rcases Finset.mem_image.mp hx with ⟨i, hi, rfl⟩
      rcases Finset.mem_image.mp hy with ⟨j, hj, rfl⟩
      rcases Finset.mem_image.mp hz with ⟨k, hk, rfl⟩
      have hij : i < j := hmono.lt_iff_lt.mp hxy
      have hjk : j < k := hmono.lt_iff_lt.mp hyz
      simp only [idx, Finset.mem_insert, Finset.mem_singleton] at hi hj hk
      rcases hi with rfl | rfl | rfl | rfl <;>
        rcases hj with rfl | rfl | rfl | rfl <;>
        rcases hk with rfl | rfl | rfl | rfl <;>
        first | exact h_abc | exact h_abd | exact h_acd | exact h_bcd | omega
  · intro a b c d e ⟨hab, hbc, hcd, hde⟩ h1 h2 h3
    have h_abc : 0 < orient (p a) (p b) (p c) := ho_pos hab hbc h1
    have h_bcd : 0 < orient (p b) (p c) (p d) := ho_pos hbc hcd h2
    have h_cde : 0 < orient (p c) (p d) (p e) := ho_pos hcd hde h3
    have h_abd : 0 < orient (p a) (p b) (p d) :=
      pos_of_pos_pos (sub_pos.mpr (hmono hbc)) (sub_pos.mpr (hmono (hbc.trans hcd)))
        (sub_pos.mpr (hmono hab)) (id_abd (p a) (p b) (p c) (p d)) h_abc h_bcd
    have h_acd : 0 < orient (p a) (p c) (p d) :=
      pos_of_pos_pos (sub_pos.mpr (hmono hbc)) (sub_pos.mpr (hmono (hab.trans hbc)))
        (sub_pos.mpr (hmono hcd)) (id_acd (p a) (p b) (p c) (p d)) h_bcd h_abc
    have h_bce : 0 < orient (p b) (p c) (p e) :=
      pos_of_pos_pos (sub_pos.mpr (hmono hcd)) (sub_pos.mpr (hmono (hcd.trans hde)))
        (sub_pos.mpr (hmono hbc)) (id_abd (p b) (p c) (p d) (p e)) h_bcd h_cde
    have h_bde : 0 < orient (p b) (p d) (p e) :=
      pos_of_pos_pos (sub_pos.mpr (hmono hcd)) (sub_pos.mpr (hmono (hbc.trans hcd)))
        (sub_pos.mpr (hmono hde)) (id_acd (p b) (p c) (p d) (p e)) h_cde h_bcd
    have h_abe : 0 < orient (p a) (p b) (p e) :=
      pos_of_pos_pos (sub_pos.mpr (hmono hbc)) (sub_pos.mpr (hmono (hbc.trans (hcd.trans hde))))
        (sub_pos.mpr (hmono hab)) (id_abd (p a) (p b) (p c) (p e)) h_abc h_bce
    have h_ace : 0 < orient (p a) (p c) (p e) :=
      pos_of_pos_pos (sub_pos.mpr (hmono hbc)) (sub_pos.mpr (hmono (hab.trans hbc)))
        (sub_pos.mpr (hmono (hcd.trans hde))) (id_acd (p a) (p b) (p c) (p e)) h_bce h_abc
    have h_ade : 0 < orient (p a) (p d) (p e) :=
      pos_of_pos_pos (sub_pos.mpr (hmono hcd)) (sub_pos.mpr (hmono (hab.trans (hbc.trans hcd))))
        (sub_pos.mpr (hmono hde)) (id_acd (p a) (p c) (p d) (p e)) h_cde h_acd
    apply hno5
    let idx : Finset (Fin 8) := {a, b, c, d, e}
    refine ⟨idx.image p, ?_, ?_, ?_⟩
    · intro x hx
      rcases Finset.mem_image.mp hx with ⟨i, _, rfl⟩
      exact hpQ i
    · rw [Finset.card_image_of_injective _ hp_inj]
      have h12 : a ≠ b := hab.ne
      have h13 : a ≠ c := (hab.trans hbc).ne
      have h14 : a ≠ d := (hab.trans (hbc.trans hcd)).ne
      have h15 : a ≠ e := (hab.trans (hbc.trans (hcd.trans hde))).ne
      have h23 : b ≠ c := hbc.ne
      have h24 : b ≠ d := (hbc.trans hcd).ne
      have h25 : b ≠ e := (hbc.trans (hcd.trans hde)).ne
      have h34 : c ≠ d := hcd.ne
      have h35 : c ≠ e := (hcd.trans hde).ne
      have h45 : d ≠ e := hde.ne
      simp [idx, h12, h13, h14, h15, h23, h24, h25, h34, h35, h45]
    · intro y hy ⟨⟨x, hx, z, hz, hxy, hyz, hneg⟩, _⟩
      rcases Finset.mem_image.mp hx with ⟨i, hi, rfl⟩
      rcases Finset.mem_image.mp hy with ⟨j, hj, rfl⟩
      rcases Finset.mem_image.mp hz with ⟨k, hk, rfl⟩
      have hij : i < j := hmono.lt_iff_lt.mp hxy
      have hjk : j < k := hmono.lt_iff_lt.mp hyz
      simp only [idx, Finset.mem_insert, Finset.mem_singleton] at hi hj hk
      have hpos : 0 < orient (p i) (p j) (p k) := by
        rcases hi with rfl | rfl | rfl | rfl | rfl <;>
          rcases hj with rfl | rfl | rfl | rfl | rfl <;>
          rcases hk with rfl | rfl | rfl | rfl | rfl <;>
          first | exact h_abc | exact h_abd | exact h_abe | exact h_acd | exact h_ace |
                  exact h_ade | exact h_bcd | exact h_bce | exact h_bde | exact h_cde | omega
      exact not_lt_of_ge hpos.le hneg
  · intro a b c d e ⟨hab, hbc, hcd, hde⟩ s1 s2 s3
      h_abc h_abd h_abe h_acd h_ace h_bcd h_bce h_ade h_bde h_cde
    apply hno5
    let idx : Finset (Fin 8) := {a, b, c, d, e}
    refine ⟨idx.image p, ?_, ?_, ?_⟩
    · intro x hx
      rcases Finset.mem_image.mp hx with ⟨i, _, rfl⟩
      exact hpQ i
    · rw [Finset.card_image_of_injective _ hp_inj]
      have h12 : a ≠ b := hab.ne
      have h13 : a ≠ c := (hab.trans hbc).ne
      have h14 : a ≠ d := (hab.trans (hbc.trans hcd)).ne
      have h15 : a ≠ e := (hab.trans (hbc.trans (hcd.trans hde))).ne
      have h23 : b ≠ c := hbc.ne
      have h24 : b ≠ d := (hbc.trans hcd).ne
      have h25 : b ≠ e := (hbc.trans (hcd.trans hde)).ne
      have h34 : c ≠ d := hcd.ne
      have h35 : c ≠ e := (hcd.trans hde).ne
      have h45 : d ≠ e := hde.ne
      simp [idx, h12, h13, h14, h15, h23, h24, h25, h34, h35, h45]
    · intro y hy ⟨⟨x1, hx1, z1, hz1, hx1y, hyz1, hneg⟩, ⟨x2, hx2, z2, hz2, hx2y, hyz2, hpos⟩⟩
      rcases Finset.mem_image.mp hy with ⟨j, hj, rfl⟩
      rcases Finset.mem_image.mp hx1 with ⟨i1, hi1, rfl⟩
      rcases Finset.mem_image.mp hz1 with ⟨k1, hk1, rfl⟩
      rcases Finset.mem_image.mp hx2 with ⟨i2, hi2, rfl⟩
      rcases Finset.mem_image.mp hz2 with ⟨k2, hk2, rfl⟩
      have hi1j : i1 < j := hmono.lt_iff_lt.mp hx1y
      have hjk1 : j < k1 := hmono.lt_iff_lt.mp hyz1
      have hi2j : i2 < j := hmono.lt_iff_lt.mp hx2y
      have hjk2 : j < k2 := hmono.lt_iff_lt.mp hyz2
      have ho1 : o i1 j k1 = false := decide_eq_false (not_lt.mpr hneg.le)
      have ho2 : o i2 j k2 = true := decide_eq_true hpos
      simp only [idx, Finset.mem_insert, Finset.mem_singleton] at hj hi1 hk1 hi2 hk2
      rcases hj with rfl | rfl | rfl | rfl | rfl
      · rcases hi1 with rfl | rfl | rfl | rfl | rfl <;> omega
      · have hs1_1 : o i1 j k1 = s1 := by
          rcases hi1 with rfl | rfl | rfl | rfl | rfl <;>
            rcases hk1 with rfl | rfl | rfl | rfl | rfl <;>
            first | exact h_abc | exact h_abd | exact h_abe | omega
        have hs1_2 : o i2 j k2 = s1 := by
          rcases hi2 with rfl | rfl | rfl | rfl | rfl <;>
            rcases hk2 with rfl | rfl | rfl | rfl | rfl <;>
            first | exact h_abc | exact h_abd | exact h_abe | omega
        rw [ho1] at hs1_1; rw [ho2] at hs1_2; exact Bool.false_ne_true (hs1_1.trans hs1_2.symm)
      · have hs2_1 : o i1 j k1 = s2 := by
          rcases hi1 with rfl | rfl | rfl | rfl | rfl <;>
            rcases hk1 with rfl | rfl | rfl | rfl | rfl <;>
            first | exact h_acd | exact h_ace | exact h_bcd | exact h_bce | omega
        have hs2_2 : o i2 j k2 = s2 := by
          rcases hi2 with rfl | rfl | rfl | rfl | rfl <;>
            rcases hk2 with rfl | rfl | rfl | rfl | rfl <;>
            first | exact h_acd | exact h_ace | exact h_bcd | exact h_bce | omega
        rw [ho1] at hs2_1; rw [ho2] at hs2_2; exact Bool.false_ne_true (hs2_1.trans hs2_2.symm)
      · have hs3_1 : o i1 j k1 = s3 := by
          rcases hi1 with rfl | rfl | rfl | rfl | rfl <;>
            rcases hk1 with rfl | rfl | rfl | rfl | rfl <;>
            first | exact h_ade | exact h_bde | exact h_cde | omega
        have hs3_2 : o i2 j k2 = s3 := by
          rcases hi2 with rfl | rfl | rfl | rfl | rfl <;>
            rcases hk2 with rfl | rfl | rfl | rfl | rfl <;>
            first | exact h_ade | exact h_bde | exact h_cde | omega
        rw [ho1] at hs3_1; rw [ho2] at hs3_2; exact Bool.false_ne_true (hs3_1.trans hs3_2.symm)
      · rcases hk1 with rfl | rfl | rfl | rfl | rfl <;> omega

end OMA.P_Erdos107_R1_H1_R2_H2_R1_H1

theorem OMA.solution : OMA.R_Erdos107_erdos_107_R1_H1_R2_H2_R1.H1 :=
  OMA.P_Erdos107_R1_H1_R2_H2_R1_H1.prove_h1
