import OMAReductions.R_ERH_extended_riemann_hypothesis_R2_H3_R1_H2_R1_H1_R1_H3_R1_H3_R1
import Mathlib.NumberTheory.Harmonic.Bounds

/-!
# Proof of `ERH.extended_riemann_hypothesis.R2.H3.R1.H2.R1.H1.R1.H3.R1.H3.R1.H1`

Proves the unconditional crude bound `m * |rem| ≤ b^2 * x^98` for all orders `a ∈ [b, b^2]`
by bounding each ask via the harmonic sum `harmonic_le_one_add_log`, bounding `|log (W σ)| ≤ 3 x`,
and bounding `m ≤ 2 x`, `q = A * 2^s ≤ 7776 * x^33`, and `#tops ≤ M * q`.
-/

namespace OMA.ERHCrudeRemainderH1

open ArithmeticFunction.vonMangoldt DirichletCharacter Filter Finset Real
open scoped Classical

private lemma ask_bounds {a : ℕ} (ha : 1 ≤ a) (g c w : ℕ → ℝ) (hg0 : ∀ n, 0 ≤ g n)
    (hg : ∀ n ∈ Icc 1 a, g n ≤ log a) (hc0 : ∀ n, 0 ≤ c n) (hc : ∀ n, c n ≤ 2)
    (hw : ∀ n, 0 ≤ w n) :
    0 ≤ ∑ n ∈ Icc 1 a, g n * c n * ((a : ℝ) / n - w n)⁺ ∧
      ∑ n ∈ Icc 1 a, g n * c n * ((a : ℝ) / n - w n)⁺ ≤ 2 * a * log a * (1 + log a) := by
  have ha1 : (1 : ℝ) ≤ a := by exact_mod_cast ha
  have hlog0 : 0 ≤ log (a : ℝ) := Real.log_nonneg ha1
  refine ⟨sum_nonneg fun n _ => mul_nonneg (mul_nonneg (hg0 n) (hc0 n)) (posPart_nonneg _), ?_⟩
  calc ∑ n ∈ Icc 1 a, g n * c n * ((a : ℝ) / n - w n)⁺
      ≤ ∑ n ∈ Icc 1 a, 2 * a * log a * (n : ℝ)⁻¹ := by
        refine sum_le_sum fun n hn => ?_
        have hpos : ((a : ℝ) / n - w n)⁺ ≤ a / n := by
          rw [posPart_def]
          exact sup_le (by linarith [hw n]) (by positivity)
        calc g n * c n * ((a : ℝ) / n - w n)⁺
            ≤ log a * 2 * (a / n) :=
              mul_le_mul (mul_le_mul (hg n hn) (hc n) (hc0 n) hlog0) hpos (posPart_nonneg _)
                (by positivity)
          _ = 2 * a * log a * (n : ℝ)⁻¹ := by ring
    _ = 2 * a * log a * ∑ n ∈ Icc 1 a, (n : ℝ)⁻¹ := by rw [mul_sum]
    _ ≤ 2 * a * log a * (1 + log a) := by
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        have h := harmonic_le_one_add_log a
        rw [harmonic_eq_sum_Icc] at h
        push_cast at h
        exact h

private lemma two_pow_le_rpow32 {x : ℝ} {s : ℕ} (hx : 0 < x) (hs : (s : ℝ) ≤ 32 * log x) :
    (2 : ℝ) ^ s ≤ x ^ 32 := by
  have h2e : (2 : ℝ) ≤ exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
  calc (2 : ℝ) ^ s
      ≤ (exp 1) ^ s := pow_le_pow_left₀ (by norm_num) h2e s
    _ = exp (s : ℝ) := by rw [← Real.exp_nat_mul]; ring_nf
    _ ≤ exp (32 * log x) := Real.exp_le_exp.mpr hs
    _ = x ^ 32 := by
        rw [show (32 : ℝ) * log x = ((32 : ℕ) : ℝ) * log x by norm_num, Real.exp_nat_mul,
          Real.exp_log hx]

private lemma three_pow_log_le (s : ℕ) (hs : s ≠ 0) : 3 ^ (Nat.log 3 s + 5) ≤ 243 * s := by
  rw [pow_add]
  have h := Nat.pow_log_le_self 3 hs
  norm_num
  omega

private lemma per_top_quad {x K M : ℝ} (hx : 1 ≤ x) (hK : 0 ≤ K) (hM : 0 ≤ M) :
    2 * (2 * x) * (1 + 2 * x) + (2 * x + K + 3 * M * x) ≤ x ^ 2 * (14 + K + 3 * M) := by
  have h1 : 0 ≤ x ^ 2 - 1 := by nlinarith
  have h2 : 0 ≤ x ^ 2 - x := by nlinarith
  nlinarith [mul_nonneg hK h1, mul_nonneg hM h2]

private lemma ask_quad {a L x : ℝ} (ha : 0 ≤ a) (hL0 : 0 ≤ L) (hL : L ≤ 2 * x) :
    2 * a * L * (1 + L) ≤ a * (2 * (2 * x) * (1 + 2 * x)) := by
  have h := mul_le_mul hL (by linarith : 1 + L ≤ 1 + 2 * x) (by linarith) (by linarith)
  nlinarith [mul_le_mul_of_nonneg_left h ha]

end OMA.ERHCrudeRemainderH1

open ArithmeticFunction.vonMangoldt DirichletCharacter Filter Finset Real OMA.ERHCrudeRemainderH1 in
open scoped Classical in
theorem OMA.solution :
    OMA.R_ERH_extended_riemann_hypothesis_R2_H3_R1_H2_R1_H1_R1_H3_R1_H3_R1.H1 := by
  intro M d _ _ ε hε hsmall
  filter_upwards [eventually_ge_atTop (max 1 (15552 * (M : ℝ) * (14 + |(logDeriv
    (DirichletCharacter.LFunction ((quadraticChar (ZMod d)).ringHomComp (Int.castRingHom ℂ))) 1).re -
      eulerMascheroniConstant - 1| + 3 * (M : ℝ))))] with x hx
  intro e m s A q B b hm hs T u hu hub a hba hab χ κ Q tops place W ask avg rem
  have hx' : max 1 (15552 * (M : ℝ) * (14 + |κ| + 3 * (M : ℝ))) ≤ x := hx
  have hx1 : 1 ≤ x := (le_max_left _ _).trans hx'
  have hxC : 15552 * (M : ℝ) * (14 + |κ| + 3 * (M : ℝ)) ≤ x := (le_max_right _ _).trans hx'
  clear hx hx'
  have hx0 : 0 < x := by linarith
  have hlogx0 : 0 ≤ log x := Real.log_nonneg hx1
  have hlogx : log x ≤ x := by linarith [Real.log_le_sub_one_of_pos hx0]
  have hBdef : B = x ^ ε := rfl
  have hbdef : b = exp B := rfl
  have hB1 : 1 ≤ B := by rw [hBdef]; exact Real.one_le_rpow hx1 hε.le
  have hBx : B ≤ x := by
    rw [hBdef]
    calc x ^ ε ≤ x ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hx1 (by linarith)
      _ = x := Real.rpow_one x
  have hb1 : 1 ≤ b := by rw [hbdef]; exact Real.one_le_exp (by linarith)
  have ha1 : (1 : ℝ) ≤ a := hb1.trans hba
  have ha0 : (0 : ℝ) < a := by linarith
  have ha1n : 1 ≤ a := by exact_mod_cast ha1
  have hloga0 : 0 ≤ log (a : ℝ) := Real.log_nonneg ha1
  have hloga : log (a : ℝ) ≤ 2 * x := by
    have h := Real.log_le_log ha0 hab
    rw [Real.log_pow, hbdef, Real.log_exp] at h
    push_cast at h
    linarith
  have hu0 : 0 ≤ u := by linarith
  have hux : u ≤ x := by linarith
  have hW : ∀ σ, W σ = (a : ℝ) / (if σ ∈ T then x else exp u) := fun _ => rfl
  have hW0 : ∀ σ, 0 ≤ W σ := by
    intro σ
    rw [hW]
    split_ifs <;> positivity
  have hlogW : ∀ σ, |log (W σ)| ≤ 3 * x := by
    intro σ
    rw [hW]
    split_ifs
    · rw [Real.log_div ha0.ne' hx0.ne', abs_le]
      constructor <;> linarith
    · rw [Real.log_div ha0.ne' (exp_pos u).ne', Real.log_exp, abs_le]
      constructor <;> linarith
  have hχ : ∀ n : ℕ, 0 ≤ 1 - (χ n : ℝ) ∧ 1 - (χ n : ℝ) ≤ 2 := by
    intro n
    rcases quadraticChar_isQuadratic (ZMod d) (n : ZMod d) with h | h | h <;>
      · change quadraticChar (ZMod d) (n : ZMod d) = _ at h
        simp only [χ, h]
        norm_num
  have hask : ∀ τ, 0 ≤ ask τ ∧ ask τ ≤ 2 * a * log a * (1 + log a) := fun τ =>
    ask_bounds ha1n (residueClass (1 : ZMod 1)) (fun n => 1 - (χ n : ℝ))
      (fun n => W (place n * τ)) (residueClass_nonneg 1)
      (fun n hn => by
        have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast (mem_Icc.mp hn).1
        have hna : (n : ℝ) ≤ a := by exact_mod_cast (mem_Icc.mp hn).2
        calc residueClass (1 : ZMod 1) n ≤ Λ n := residueClass_le 1 n
          _ ≤ log n := ArithmeticFunction.vonMangoldt_le_log
          _ ≤ log a := Real.log_le_log (by linarith) hna)
      (fun n => (hχ n).1) (fun n => (hχ n).2) (fun _ => hW0 _)
  have hq0 : (0 : ℝ) < q := by dsimp [q, A]; positivity
  have hQ : (Q : ℝ) = M * q := by
    change ((M * A * 2 ^ s : ℕ) : ℝ) = M * ((A * 2 ^ s : ℕ) : ℝ)
    push_cast
    ring
  have hcard : (Fintype.card (ZMod Q)ˣ : ℝ) ≤ M * q := by
    rw [ZMod.card_units_eq_totient, ← hQ]
    exact_mod_cast Nat.totient_le Q
  have htops : (#tops : ℝ) ≤ M * q := by
    refine le_trans ?_ hcard
    exact_mod_cast (card_filter_le _ _).trans (card_univ (α := (ZMod Q)ˣ)).le
  have hφ : (1 : ℝ) ≤ M.totient := by exact_mod_cast Nat.totient_pos.mpr (NeZero.pos M)
  have hφq0 : (0 : ℝ) < M.totient * (q : ℝ) := mul_pos (by linarith) hq0
  have hS : |∑ σ, log (W σ)| / (M.totient * (q : ℝ)) ≤ 3 * M * x := by
    rw [div_le_iff₀ hφq0]
    calc |∑ σ, log (W σ)|
        ≤ ∑ σ, |log (W σ)| := abs_sum_le_sum_abs _ _
      _ ≤ ∑ _σ : (ZMod Q)ˣ, 3 * x := sum_le_sum fun σ _ => hlogW σ
      _ = (Fintype.card (ZMod Q)ˣ : ℝ) * (3 * x) := by rw [sum_const, card_univ, nsmul_eq_mul]
      _ ≤ (M * q) * (3 * x) := mul_le_mul_of_nonneg_right hcard (by positivity)
      _ = 3 * M * x * (1 * q) := by ring
      _ ≤ 3 * M * x * (M.totient * q) := by gcongr
  have havg : |avg| ≤ a * (2 * x + |κ| + 3 * M * x) := by
    have hdef : avg = a * (log a + κ - (∑ σ, log (W σ)) / (M.totient * (q : ℝ))) := rfl
    rw [hdef, abs_mul, abs_of_pos ha0]
    refine mul_le_mul_of_nonneg_left ?_ ha0.le
    have h1 : |(∑ σ, log (W σ)) / (M.totient * (q : ℝ))| ≤ 3 * M * x := by
      rw [abs_div, abs_of_pos hφq0]
      exact hS
    have h2 := abs_sub (log (a : ℝ) + κ) ((∑ σ, log (W σ)) / (M.totient * (q : ℝ)))
    have h3 := abs_add_le (log (a : ℝ)) κ
    rw [abs_of_nonneg hloga0] at h3
    linarith
  have hrem : |rem| ≤ (M * q) * (a * (x ^ 2 * (14 + |κ| + 3 * M))) := by
    have hdef : rem = ∑ τ ∈ tops, (ask τ - avg) := rfl
    have hper : ∀ τ ∈ tops, |ask τ - avg| ≤ a * (x ^ 2 * (14 + |κ| + 3 * M)) := by
      intro τ _
      have h1 := abs_sub (ask τ) avg
      rw [abs_of_nonneg (hask τ).1] at h1
      have h2 : 2 * a * log a * (1 + log a) ≤ (a : ℝ) * (2 * (2 * x) * (1 + 2 * x)) :=
        ask_quad ha0.le hloga0 hloga
      have h3 : 2 * (2 * x) * (1 + 2 * x) + (2 * x + |κ| + 3 * M * x) ≤
          x ^ 2 * (14 + |κ| + 3 * M) := per_top_quad hx1 (abs_nonneg κ) (Nat.cast_nonneg M)
      calc |ask τ - avg|
          ≤ ask τ + |avg| := h1
        _ ≤ (a : ℝ) * (2 * (2 * x) * (1 + 2 * x)) + a * (2 * x + |κ| + 3 * M * x) := by
            linarith [(hask τ).2]
        _ = a * (2 * (2 * x) * (1 + 2 * x) + (2 * x + |κ| + 3 * M * x)) := by ring
        _ ≤ a * (x ^ 2 * (14 + |κ| + 3 * M)) := mul_le_mul_of_nonneg_left h3 ha0.le
    rw [hdef]
    calc |∑ τ ∈ tops, (ask τ - avg)|
        ≤ ∑ τ ∈ tops, |ask τ - avg| := abs_sum_le_sum_abs _ _
      _ ≤ ∑ _τ ∈ tops, (a : ℝ) * (x ^ 2 * (14 + |κ| + 3 * M)) := sum_le_sum hper
      _ = (#tops : ℝ) * (a * (x ^ 2 * (14 + |κ| + 3 * M))) := by rw [sum_const, nsmul_eq_mul]
      _ ≤ (M * q) * (a * (x ^ 2 * (14 + |κ| + 3 * M))) :=
          mul_le_mul_of_nonneg_right htops (by positivity)
  have hm2 : (m : ℝ) ≤ 2 * x := by
    have : √x ≤ x := (Real.sqrt_le_left hx0.le).mpr (by nlinarith)
    linarith
  have hq : (q : ℝ) ≤ 7776 * x ^ 33 := by
    have hs0 : s ≠ 0 := by positivity
    have hA : (A : ℝ) ≤ 243 * s := by exact_mod_cast three_pow_log_le s hs0
    have h2 : (2 : ℝ) ^ s ≤ x ^ 32 := two_pow_le_rpow32 hx0 hs
    have hsx : (s : ℝ) ≤ 32 * x := by linarith
    change ((A * 2 ^ s : ℕ) : ℝ) ≤ _
    push_cast
    calc (A : ℝ) * 2 ^ s
        ≤ (243 * (32 * x)) * x ^ 32 :=
          mul_le_mul (hA.trans (by linarith)) h2 (by positivity) (by positivity)
      _ = 7776 * x ^ 33 := by ring
  calc (m : ℝ) * |rem|
      ≤ (2 * x) * ((M * q) * (a * (x ^ 2 * (14 + |κ| + 3 * M)))) :=
        mul_le_mul hm2 hrem (abs_nonneg _) (by positivity)
    _ ≤ (2 * x) * ((M * (7776 * x ^ 33)) * (b ^ 2 * (x ^ 2 * (14 + |κ| + 3 * M)))) := by
        gcongr
    _ = (15552 * M * (14 + |κ| + 3 * M)) * x ^ 36 * b ^ 2 := by ring
    _ ≤ x * x ^ 36 * b ^ 2 := by gcongr
    _ = x ^ 37 * b ^ 2 := by ring
    _ ≤ x ^ 98 * b ^ 2 :=
        mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hx1 (by norm_num)) (by positivity)
    _ = b ^ 2 * x ^ 98 := by ring
