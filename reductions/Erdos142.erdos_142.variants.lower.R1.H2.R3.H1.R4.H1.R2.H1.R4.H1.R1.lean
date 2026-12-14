import OMAReductions.R_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R4_H1_R2_H1_R4
import Mathlib
/-! Any dense full third or step-three segment already witnesses the increment. -/

-- Source: reductions/Erdos142.erdos_142.variants.lower.R1.H2.R3.H1.R4.H1.R2.H1.R4.lean
-- For N ≥ 16, every full third interval and each step-three segment below
-- has length at least N/4. A third with the target density is already a witness.

namespace OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R4_H1_R2_H1_R4_H1_R1

noncomputable section

private def density (N : ℕ) (S : Finset ℕ) : ℝ := (S.card : ℝ) / (N : ℝ)

private def scale (A B : ℝ) (N : ℕ) (S : Finset ℕ) : ℝ :=
  Real.exp (A * Real.log (4 * (N : ℝ) / (S.card : ℝ)) ^ B)

private def hits (S : Finset ℕ) (a d M : ℕ) : ℝ :=
  ((Finset.Icc 1 M).filter (fun j => a + d * j ∈ S)).card

private def targetDensity (c : ℝ) (N : ℕ) (S : Finset ℕ) (M : ℕ) : ℝ :=
  (1 + c) * density N S * (M : ℝ)

private def balanced (c : ℝ) (N : ℕ) (S : Finset ℕ) (a d M : ℕ) : Prop :=
  hits S a d M < targetDensity c N S M

private def balancedHalves (c : ℝ) (N : ℕ) (S : Finset ℕ) : Prop :=
  balanced c N S 0 1 (N / 2) ∧ balanced c N S (N / 2) 1 (N / 2) ∧
  balanced c N S 0 2 (N / 2) ∧ balanced c N S 1 2 ((N - 1) / 2)

private def balancedThirds (c : ℝ) (N : ℕ) (S : Finset ℕ) : Prop :=
  (∀ i : ℕ, i < 3 → balanced c N S (i * (N / 3)) 1 (N / 3)) ∧
  (∀ i : ℕ, i < 3 → balanced c N S i 3 ((N - i) / 3))

private def increment (A B c : ℝ) (N : ℕ) (S : Finset ℕ) : Prop :=
  ∃ a d M : ℕ, 0 < d ∧ 1 ≤ M ∧
    (∀ j ∈ Finset.Icc 1 M, a + d * j ∈ Finset.Icc 1 N) ∧
    (N : ℝ) / scale A B N S ≤ (M : ℝ) ∧ targetDensity c N S M ≤ hits S a d M

private lemma density_mono {c c' : ℝ} (hc : c ≤ c') (N : ℕ) (S : Finset ℕ) (M : ℕ) :
    targetDensity c N S M ≤ targetDensity c' N S M := by
  unfold targetDensity
  have hd : 0 ≤ density N S := by unfold density; positivity
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (by linarith) hd) (by positivity)

private lemma balanced_mono {c c' : ℝ} {N : ℕ} {S : Finset ℕ} {a d M : ℕ}
    (hc : c ≤ c') (hb : balanced c N S a d M) : balanced c' N S a d M :=
  lt_of_lt_of_le hb (density_mono hc N S M)

private lemma scale_mono {A A' B B' : ℝ} {N : ℕ} {S : Finset ℕ}
    (hlog : 1 < Real.log (4 * (N : ℝ) / (S.card : ℝ))) (hA : 0 ≤ A')
    (ha : A ≤ A') (hb : B ≤ B') : scale A B N S ≤ scale A' B' N S := by
  unfold scale
  apply Real.exp_le_exp.mpr
  exact mul_le_mul ha (Real.rpow_le_rpow_of_exponent_le hlog.le hb)
    (Real.rpow_nonneg (zero_le_one.trans hlog.le) _) hA

private lemma scale_ge_four {A B : ℝ} {N : ℕ} {S : Finset ℕ}
    (hlog : 1 < Real.log (4 * (N : ℝ) / (S.card : ℝ))) (hA : 3 ≤ A) (hB : 1 ≤ B) :
    4 ≤ scale A B N S := by
  have hp : 1 ≤ Real.log (4 * (N : ℝ) / (S.card : ℝ)) ^ B := by
    refine hlog.le.trans ?_
    simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le hlog.le hB
  have hm : 3 ≤ A * Real.log (4 * (N : ℝ) / (S.card : ℝ)) ^ B := by
    calc
      (3 : ℝ) ≤ A := hA
      _ = A * 1 := (mul_one _).symm
      _ ≤ _ := mul_le_mul_of_nonneg_left hp (by linarith)
  unfold scale
  exact (show (4 : ℝ) ≤ Real.exp 3 by linarith [Real.add_one_le_exp (3 : ℝ)]).trans
    (Real.exp_le_exp.mpr hm)

private lemma fromHeavy {A B c : ℝ} {N : ℕ} {S : Finset ℕ}
    {a d M : ℕ} (hscale : 4 ≤ scale A B N S)
    (hd : 0 < d) (hM : 1 ≤ M) (hlong : N ≤ 4 * M) (htag : a + d * M ≤ N)
    (hheavy : ¬ balanced c N S a d M) : increment A B c N S := by
  have hscalePos : 0 < scale A B N S := by linarith
  have hreal : (N : ℝ) ≤ 4 * (M : ℝ) := by exact_mod_cast hlong
  refine ⟨a, d, M, hd, hM, ?_, ?_, le_of_not_gt hheavy⟩
  · intro j hj
    have ⟨hjlo, hjhi⟩ := Finset.mem_Icc.mp hj
    have hjpos : 0 < j := by omega
    have hprod : 0 < d * j := Nat.mul_pos hd hjpos
    apply Finset.mem_Icc.mpr
    exact ⟨by omega, (Nat.add_le_add_left (Nat.mul_le_mul_left d hjhi) a).trans htag⟩
  · apply (div_le_iff₀ hscalePos).mpr
    exact hreal.trans (by
      simpa only [mul_comm] using mul_le_mul_of_nonneg_right hscale (show 0 ≤ (M : ℝ) by positivity))

private lemma strengthenBalance {A B c : ℝ} {N : ℕ} {S : Finset ℕ}
    (hN : 16 ≤ N) (hscale : 4 ≤ scale A B N S) :
    increment A B c N S ∨ balancedThirds c N S := by
  by_cases inc : increment A B c N S
  · exact Or.inl inc
  right
  constructor
  · intro i hi
    by_contra hheavy
    apply inc
    apply fromHeavy hscale (by decide : 0 < (1 : ℕ)) (by omega : 1 ≤ N / 3)
      (by omega : N ≤ 4 * (N / 3)) ?_ hheavy
    have hblock : i * (N / 3) ≤ 2 * (N / 3) :=
      Nat.mul_le_mul_right (N / 3) (by omega)
    omega
  · intro i hi
    by_contra hheavy
    exact inc (fromHeavy hscale (by decide : 0 < (3 : ℕ)) (by omega : 1 ≤ (N - i) / 3)
      (by omega : N ≤ 4 * ((N - i) / 3)) (by omega) hheavy)

private lemma weakenIncrement {A B c A' B' c' : ℝ} {N : ℕ} {S : Finset ℕ}
    (hs : scale A B N S ≤ scale A' B' N S) (hc : c' ≤ c)
    (hinc : increment A B c N S) : increment A' B' c' N S := by
  obtain ⟨a, d, M, hd, hM, hsubset, hlength, hcount⟩ := hinc
  have hpos : 0 < scale A B N S := Real.exp_pos _
  refine ⟨a, d, M, hd, hM, hsubset, ?_, (density_mono hc N S M).trans hcount⟩
  exact (div_le_div_of_nonneg_left (by positivity) hpos hs).trans hlength

private def balancedCase (C : ℕ → Finset ℕ → Prop) : Prop :=
  ∃ A B c : ℝ, 3 ≤ A ∧ 1 ≤ B ∧ 0 < c ∧
    ∀ (N : ℕ) (S : Finset ℕ), 16 ≤ N → S ⊆ Finset.Icc 1 N →
      (S : Set ℕ).IsAPOfLengthFree 4 → 0 < S.card → N ≤ S.card ^ 2 →
      scale A B N S ≤ (N : ℝ) → balancedHalves c N S → balancedThirds c N S →
      C N S → increment A B c N S

def H1 : Prop := balancedCase (fun N S => (1 / 4 : ℝ) ≤ density N S)

def H2 : Prop := balancedCase (fun N S => density N S < (1 / 4 : ℝ))

theorem main : H1 → H2 → OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R4_H1_R2_H1_R4.H1 := by
  intro h1 h2 hlog
  obtain ⟨A₁, B₁, c₁, hA₁, hB₁, hc₁, hstep₁⟩ := h1
  obtain ⟨A₂, B₂, c₂, hA₂, hB₂, hc₂, hstep₂⟩ := h2
  refine ⟨max A₁ A₂, max B₁ B₂, min c₁ c₂, hA₁.trans (le_max_left _ _),
    hB₁.trans (le_max_left _ _), lt_min hc₁ hc₂, ?_⟩
  intro N S hN hsub hAP hcard hsquare hs hhalf₁ hhalf₂ hpar₁ hpar₂
  have hlog' := hlog N S hsub hcard
  have hA : 3 ≤ max A₁ A₂ := hA₁.trans (le_max_left _ _)
  have hB : 1 ≤ max B₁ B₂ := hB₁.trans (le_max_left _ _)
  have hApos : 0 ≤ max A₁ A₂ := (by norm_num : (0 : ℝ) ≤ 3).trans hA
  have hs4 : 4 ≤ scale (max A₁ A₂) (max B₁ B₂) N S := scale_ge_four hlog' hA hB
  change increment (max A₁ A₂) (max B₁ B₂) (min c₁ c₂) N S
  rcases strengthenBalance (c := min c₁ c₂) hN hs4 with hinc | hthird
  · exact hinc
  by_cases hdense : (1 / 4 : ℝ) ≤ density N S
  · have hscale : scale A₁ B₁ N S ≤ scale (max A₁ A₂) (max B₁ B₂) N S :=
      scale_mono hlog' hApos (le_max_left _ _) (le_max_left _ _)
    have hc : min c₁ c₂ ≤ c₁ := min_le_left _ _
    have hh : balancedHalves c₁ N S :=
      ⟨balanced_mono hc hhalf₁, balanced_mono hc hhalf₂,
        balanced_mono hc hpar₁, balanced_mono hc hpar₂⟩
    have ht : balancedThirds c₁ N S :=
      ⟨fun i hi => balanced_mono hc (hthird.1 i hi), fun i hi => balanced_mono hc (hthird.2 i hi)⟩
    exact weakenIncrement hscale hc
      (hstep₁ N S hN hsub hAP hcard hsquare (hscale.trans hs) hh ht hdense)
  · have hscale : scale A₂ B₂ N S ≤ scale (max A₁ A₂) (max B₁ B₂) N S :=
      scale_mono hlog' hApos (le_max_right _ _) (le_max_right _ _)
    have hc : min c₁ c₂ ≤ c₂ := min_le_right _ _
    have hh : balancedHalves c₂ N S :=
      ⟨balanced_mono hc hhalf₁, balanced_mono hc hhalf₂,
        balanced_mono hc hpar₁, balanced_mono hc hpar₂⟩
    have ht : balancedThirds c₂ N S :=
      ⟨fun i hi => balanced_mono hc (hthird.1 i hi), fun i hi => balanced_mono hc (hthird.2 i hi)⟩
    exact weakenIncrement hscale hc
      (hstep₂ N S hN hsub hAP hcard hsquare (hscale.trans hs) hh ht (lt_of_not_ge hdense))

end

end OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R4_H1_R2_H1_R4_H1_R1
