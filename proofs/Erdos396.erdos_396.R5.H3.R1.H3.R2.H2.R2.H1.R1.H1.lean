import OMAReductions.R_Erdos396_erdos_396_R5_H3_R1_H3_R2_H2_R2_H1_R1
import Mathlib

/-! Positive lower density for central-binomial divisibility at a single site.
Adapted the dyadic large-prime stabilization proof below to the registered
positive-density H-step. The quantitative margin uses certified rational
bounds, partial overlaps, finite logarithmic bands and a log-weighted tail.
The positive-square count (square_step, square_telescope, square_sites) comes
from @Rexarrior’s merged Apache-2.0 proof of
Erdos396.erdos_396.R3.H2.R3.H2.R3.H3.R1.H2.R1.H2.R1.H2.R1.H2 at OMA
62c215751efddd291fbd8daf3a1a5ea24f354f03, crediting @artemmaksov #52639.
-/

/-!
Complete one-site stabilization proof for the H1 statement introduced by
@strantalis in PR #69988. MathResearch, Jared Whalen (@CodeWhale44), using OpenAI Codex.

Ford and Konyagin, Trans. Amer. Math. Soc. 374 (2021), 923–953, Proposition 3,
equation (4.2), already establish the underlying single-integer joint carry
law for distinct large prime divisors. Here an elementary cofactor-frequency
argument proves the marked pair limit for this exact registered frequency.
The paper's result is not an axiom or an imported theorem in this file.
The reduction and its organizer notes credit @strantalis for the two-witness
observation, and @proxical, @usjpin, and @dongbei-vb for related work.

The proof first evaluates the one-prime moment using full arithmetic periods.
For the pair term write n = p q r, average the two modular digit tests over r,
then discard small neighborhoods of the exponent boundaries by Mertens.
The two moments imply stabilization by inclusion-exclusion. This result is a
single-site statement. The simultaneous short-gap assertion is separate.

Complete first-moment proof. Uses the PrimeNumberTheoremAnd project’s Apache-2.0
Mertens proofs, revision 55270df807213fc3584523d09e0311d7dc073ff5,
with blueprint markup and unneeded material removed. Original path:
PrimeNumberTheoremAnd/IEANTN/Mertens.lean.
Credit: the PrimeNumberTheoremAnd contributors for those analytic theorems,
@strantalis for the registered dyadic reduction, and @CodeWhale44 for this application.
The Apache 2.0 license for the incorporated source is reproduced below.
-/

section
/-
                                 Apache License
                           Version 2.0, January 2004
                        http://www.apache.org/licenses/

   TERMS AND CONDITIONS FOR USE, REPRODUCTION, AND DISTRIBUTION

   1. Definitions.

      "License" shall mean the terms and conditions for use, reproduction,
      and distribution as defined by Sections 1 through 9 of this document.

      "Licensor" shall mean the copyright owner or entity authorized by
      the copyright owner that is granting the License.

      "Legal Entity" shall mean the union of the acting entity and all
      other entities that control, are controlled by, or are under common
      control with that entity. For the purposes of this definition,
      "control" means (i) the power, direct or indirect, to cause the
      direction or management of such entity, whether by contract or
      otherwise, or (ii) ownership of fifty percent (50%) or more of the
      outstanding shares, or (iii) beneficial ownership of such entity.

      "You" (or "Your") shall mean an individual or Legal Entity
      exercising permissions granted by this License.

      "Source" form shall mean the preferred form for making modifications,
      including but not limited to software source code, documentation
      source, and configuration files.

      "Object" form shall mean any form resulting from mechanical
      transformation or translation of a Source form, including but
      not limited to compiled object code, generated documentation,
      and conversions to other media types.

      "Work" shall mean the work of authorship, whether in Source or
      Object form, made available under the License, as indicated by a
      copyright notice that is included in or attached to the work
      (an example is provided in the Appendix below).

      "Derivative Works" shall mean any work, whether in Source or Object
      form, that is based on (or derived from) the Work and for which the
      editorial revisions, annotations, elaborations, or other modifications
      represent, as a whole, an original work of authorship. For the purposes
      of this License, Derivative Works shall not include works that remain
      separable from, or merely link (or bind by name) to the interfaces of,
      the Work and Derivative Works thereof.

      "Contribution" shall mean any work of authorship, including
      the original version of the Work and any modifications or additions
      to that Work or Derivative Works thereof, that is intentionally
      submitted to Licensor for inclusion in the Work by the copyright owner
      or by an individual or Legal Entity authorized to submit on behalf of
      the copyright owner. For the purposes of this definition, "submitted"
      means any form of electronic, verbal, or written communication sent
      to the Licensor or its representatives, including but not limited to
      communication on electronic mailing lists, source code control systems,
      and issue tracking systems that are managed by, or on behalf of, the
      Licensor for the purpose of discussing and improving the Work, but
      excluding communication that is conspicuously marked or otherwise
      designated in writing by the copyright owner as "Not a Contribution."

      "Contributor" shall mean Licensor and any individual or Legal Entity
      on behalf of whom a Contribution has been received by Licensor and
      subsequently incorporated within the Work.

   2. Grant of Copyright License. Subject to the terms and conditions of
      this License, each Contributor hereby grants to You a perpetual,
      worldwide, non-exclusive, no-charge, royalty-free, irrevocable
      copyright license to reproduce, prepare Derivative Works of,
      publicly display, publicly perform, sublicense, and distribute the
      Work and such Derivative Works in Source or Object form.

   3. Grant of Patent License. Subject to the terms and conditions of
      this License, each Contributor hereby grants to You a perpetual,
      worldwide, non-exclusive, no-charge, royalty-free, irrevocable
      (except as stated in this section) patent license to make, have made,
      use, offer to sell, sell, import, and otherwise transfer the Work,
      where such license applies only to those patent claims licensable
      by such Contributor that are necessarily infringed by their
      Contribution(s) alone or by combination of their Contribution(s)
      with the Work to which such Contribution(s) was submitted. If You
      institute patent litigation against any entity (including a
      cross-claim or counterclaim in a lawsuit) alleging that the Work
      or a Contribution incorporated within the Work constitutes direct
      or contributory patent infringement, then any patent licenses
      granted to You under this License for that Work shall terminate
      as of the date such litigation is filed.

   4. Redistribution. You may reproduce and distribute copies of the
      Work or Derivative Works thereof in any medium, with or without
      modifications, and in Source or Object form, provided that You
      meet the following conditions:

      (a) You must give any other recipients of the Work or
          Derivative Works a copy of this License; and

      (b) You must cause any modified files to carry prominent notices
          stating that You changed the files; and

      (c) You must retain, in the Source form of any Derivative Works
          that You distribute, all copyright, patent, trademark, and
          attribution notices from the Source form of the Work,
          excluding those notices that do not pertain to any part of
          the Derivative Works; and

      (d) If the Work includes a "NOTICE" text file as part of its
          distribution, then any Derivative Works that You distribute must
          include a readable copy of the attribution notices contained
          within such NOTICE file, excluding those notices that do not
          pertain to any part of the Derivative Works, in at least one
          of the following places: within a NOTICE text file distributed
          as part of the Derivative Works; within the Source form or
          documentation, if provided along with the Derivative Works; or,
          within a display generated by the Derivative Works, if and
          wherever such third-party notices normally appear. The contents
          of the NOTICE file are for informational purposes only and
          do not modify the License. You may add Your own attribution
          notices within Derivative Works that You distribute, alongside
          or as an addendum to the NOTICE text from the Work, provided
          that such additional attribution notices cannot be construed
          as modifying the License.

      You may add Your own copyright statement to Your modifications and
      may provide additional or different license terms and conditions
      for use, reproduction, or distribution of Your modifications, or
      for any such Derivative Works as a whole, provided Your use,
      reproduction, and distribution of the Work otherwise complies with
      the conditions stated in this License.

   5. Submission of Contributions. Unless You explicitly state otherwise,
      any Contribution intentionally submitted for inclusion in the Work
      by You to the Licensor shall be under the terms and conditions of
      this License, without any additional terms or conditions.
      Notwithstanding the above, nothing herein shall supersede or modify
      the terms of any separate license agreement you may have executed
      with Licensor regarding such Contributions.

   6. Trademarks. This License does not grant permission to use the trade
      names, trademarks, service marks, or product names of the Licensor,
      except as required for reasonable and customary use in describing the
      origin of the Work and reproducing the content of the NOTICE file.

   7. Disclaimer of Warranty. Unless required by applicable law or
      agreed to in writing, Licensor provides the Work (and each
      Contributor provides its Contributions) on an "AS IS" BASIS,
      WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or
      implied, including, without limitation, any warranties or conditions
      of TITLE, NON-INFRINGEMENT, MERCHANTABILITY, or FITNESS FOR A
      PARTICULAR PURPOSE. You are solely responsible for determining the
      appropriateness of using or redistributing the Work and assume any
      risks associated with Your exercise of permissions under this License.

   8. Limitation of Liability. In no event and under no legal theory,
      whether in tort (including negligence), contract, or otherwise,
      unless required by applicable law (such as deliberate and grossly
      negligent acts) or agreed to in writing, shall any Contributor be
      liable to You for damages, including any direct, indirect, special,
      incidental, or consequential damages of any character arising as a
      result of this License or out of the use or inability to use the
      Work (including but not limited to damages for loss of goodwill,
      work stoppage, computer failure or malfunction, or any and all
      other commercial damages or losses), even if such Contributor
      has been advised of the possibility of such damages.

   9. Accepting Warranty or Additional Liability. While redistributing
      the Work or Derivative Works thereof, You may choose to offer,
      and charge a fee for, acceptance of support, warranty, indemnity,
      or other liability obligations and/or rights consistent with this
      License. However, in accepting such obligations, You may act only
      on Your own behalf and on Your sole responsibility, not on behalf
      of any other Contributor, and only if You agree to indemnify,
      defend, and hold each Contributor harmless for any liability
      incurred by, or claims asserted against, such Contributor by reason
      of your accepting any such warranty or additional liability.

   END OF TERMS AND CONDITIONS

   APPENDIX: How to apply the Apache License to your work.

      To apply the Apache License to your work, attach the following
      boilerplate notice, with the fields enclosed by brackets "[]"
      replaced with your own identifying information. (Don't include
      the brackets!)  The text should be enclosed in the appropriate
      comment syntax for the file format. We also recommend that a
      file or class name and description of purpose be included on the
      same "printed page" as the copyright notice for easier
      identification within third-party archives.

   Copyright [yyyy] [name of copyright owner]

   Licensed under the Apache License, Version 2.0 (the "License");
   you may not use this file except in compliance with the License.
   You may obtain a copy of the License at

       http://www.apache.org/licenses/LICENSE-2.0

   Unless required by applicable law or agreed to in writing, software
   distributed under the License is distributed on an "AS IS" BASIS,
   WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied.
   See the License for the specific language governing permissions and
   limitations under the License.

-/

namespace Real

open Filter Asymptotics

theorem inv_log_eq_o_one : (fun x ↦ 1 / log x) =o[atTop] (fun _ ↦ (1:ℝ)) := by
    rw [isLittleO_one_iff]
    convert tendsto_log_atTop.inv_tendsto_atTop using 1
    ext; simp

end Real

namespace Mertens

open Real Finset Filter Asymptotics Topology
open ArithmeticFunction hiding log

lemma sum_Ioc_one_eq_sum_Ioc_zero {f : ℕ → ℝ} {x : ℕ} (hx : 1 ≤ x) (hf : f 1 = 0) :
    ∑ n ∈ Ioc 1 x, f n = ∑ n ∈ Ioc 0 x, f n := by
  rw [(by rfl : Ioc 0 x = Icc 1 x), ← add_sum_Ioc_eq_sum_Icc hx]
  simpa

theorem sum_log_le {x : ℝ} (hx : 1 ≤ x) :
    ∑ n ∈ Ioc 0 ⌊ x ⌋₊, log n ≤ x * log x := by
  calc
  _ ≤ ∑ n ∈ Ioc 0 ⌊ x ⌋₊, log x := by
    refine sum_le_sum fun n hn ↦ ?_
    simp only [mem_Ioc] at hn
    exact log_le_log (by exact_mod_cast hn.1) (Nat.le_floor_iff (by linarith)|>.mp hn.2)
  _ = ⌊x⌋₊ * log x := by simp
  _ ≤ _ := by
    gcongr
    · exact log_nonneg hx
    · exact Nat.floor_le (by linarith)

lemma integral_log_le {a b : ℝ} (ha : 1 ≤ a) (hab : a ≤ b) :
    ∫ t in a..b, log t ≤ log b * (b - a) := by
  apply le_of_abs_le
  have : ∀ t ∈ Set.uIoc a b, ‖log t‖ ≤ log b := by
    intro t ht
    rw [Set.uIoc_of_le hab, Set.mem_Ioc] at ht
    rw [norm_of_nonneg <| log_nonneg (by linarith)]
    gcongr <;> linarith
  grw [← norm_eq_abs, intervalIntegral.norm_integral_le_of_norm_le_const this,
    abs_of_nonneg (by linarith)]

theorem sum_log_ge {x : ℝ} (hx : 1 ≤ x) :
    ∑ n ∈ Ioc 0 ⌊ x ⌋₊, log n ≥ x * log x - 2 * x := by
  have one_le_floor : 1 ≤ ⌊x⌋₊ := by simpa
  calc
  _ = ∑ n ∈ Icc 1 ⌊ x ⌋₊, log n := by rfl
  _ = ∑ n ∈ Ico (1 + 1) (⌊ x ⌋₊ + 1), log n := by
    rw [← add_sum_Ioc_eq_sum_Icc one_le_floor]
    simp
    rfl
  _ = ∑ n ∈ Ico 1 ⌊ x ⌋₊, log ((n + 1 : ℕ)) := by
    rw [← Finset.sum_Ico_add']
  _ ≥ ∫ t in 1..⌊x⌋₊, log t := by
    convert MonotoneOn.integral_le_sum_Ico one_le_floor ?_|>.ge
    · norm_cast
    · exact StrictMonoOn.monotoneOn (strictMonoOn_log.mono fun y hy ↦ (by simp_all; linarith))
  _ = (∫ t in 1..x, log t) - ∫ t in ⌊x⌋₊..x, log t := by
    nth_rw 3 [intervalIntegral.integral_symm]
    rw [sub_neg_eq_add, intervalIntegral.integral_add_adjacent_intervals] <;> exact intervalIntegral.intervalIntegrable_log'
  _ ≥ (∫ t in 1..x, log t) - log x := by
    gcongr
    grw [integral_log_le (by simpa) (Nat.floor_le (by linarith))]
    nth_rw 2 [← mul_one (log x)]
    gcongr
    · exact log_nonneg hx
    · linarith [Nat.lt_floor_add_one x]
  _ ≥ x * log x - x - log x := by simp only [integral_log, log_one, mul_zero, sub_zero, ge_iff_le,
    tsub_le_iff_right, sub_add_cancel, le_add_iff_nonneg_right, zero_le_one]
  _ ≥ _ := by linarith [log_le_self (by linarith : 0 ≤ x)]

theorem sum_log_eq_sum_mangoldt {x : ℝ} :
    ∑ n ∈ Ioc 0 ⌊x⌋₊, log n = ∑ d ∈ Ioc 0 ⌊x⌋₊, Λ d * ⌊x / d⌋₊ := by
  have : ∀ n : ℕ, log n = (Λ * zeta) n := by simp [vonMangoldt_mul_zeta]
  simp_rw [this, sum_Ioc_mul_zeta_eq_sum, ← Nat.floor_div_natCast]

noncomputable abbrev E₁Λ (x : ℝ) : ℝ := ∑ d ∈ Ioc 0 ⌊ x ⌋₊, (Λ d) / d - log x

theorem E₁Λ.ge {x : ℝ} (hx : 1 ≤ x) :
    E₁Λ x  ≥ -2 := by
  unfold E₁Λ
  suffices x * ∑ d ∈ Ioc 0 ⌊x⌋₊, Λ d / d  ≥ x * (log x - 2) by
    linarith [le_of_mul_le_mul_left this (by linarith)]
  calc
  _ = ∑ d ∈ Ioc 0 ⌊x⌋₊, Λ d * (x / d) := by
    rw [Finset.mul_sum]
    ring_nf
  _ ≥ ∑ d ∈ Ioc 0 ⌊x⌋₊, Λ d * ⌊x / d⌋₊ := by
    gcongr
    exact Nat.floor_le <| div_nonneg (by linarith) (by linarith)
  _ ≥ x * log x - 2 * x :=
    sum_log_eq_sum_mangoldt ▸ sum_log_ge hx
  _ = _ := by ring

theorem E₁Λ.le {x : ℝ} (hx : 1 ≤ x) :
    E₁Λ x ≤ log 4 + 4 := by
  unfold E₁Λ
  suffices x * ∑ d ∈ Ioc 0 ⌊x⌋₊, Λ d / d ≤ x * (log x + log 4 + 4) by
    linarith [le_of_mul_le_mul_left this (by linarith)]
  calc
  _ = ∑ d ∈ Ioc 0 ⌊x⌋₊, Λ d * (x / d) := by
    rw [Finset.mul_sum]
    ring_nf
  _ ≤ ∑ d ∈ Ioc 0 ⌊x⌋₊, Λ d * (⌊x / d⌋₊ + 1) := by
    gcongr
    exact Nat.lt_floor_add_one _|>.le
  _ = (∑ d ∈ Ioc 0 ⌊x⌋₊, log d) + ∑ d ∈ Ioc 0 ⌊x⌋₊, Λ d := by
    simp_rw [mul_add, mul_one]
    rw [Finset.sum_add_distrib, sum_log_eq_sum_mangoldt]
  _ ≤ x * log x + (log 4 + 4) * x := by
    gcongr
    · exact sum_log_le hx
    · exact Chebyshev.psi_le_const_mul_self (by linarith)
  _ = _ := by ring

theorem sum_mangoldt_div_eq_log {x : ℝ} (hx : 1 ≤ x) :
    |∑ d ∈ Ioc 0 ⌊ x ⌋₊, (Λ d) / d - log x| ≤ log 4 + 4 := by
  grind [E₁Λ.le hx, E₁Λ.ge hx, log_nonneg]

theorem E₁Λ.bounded : E₁Λ =O[atTop] (fun _ ↦ (1:ℝ)) := by
  simp only [isBigO_iff, norm_eq_abs, norm_one, mul_one,
    eventually_atTop]
  exact ⟨log 4 + 4, 1, fun _ hx ↦ sum_mangoldt_div_eq_log hx⟩

noncomputable abbrev E₁p (x : ℝ) : ℝ := ∑ p ∈ Ioc 0 ⌊ x ⌋₊ with p.Prime, (log p) / p - log x

theorem sum_log_prime_div_eq (x : ℝ) : ∑ p ∈ Ioc 0 ⌊ x ⌋₊ with p.Prime, (log p) / p = log x + E₁p x := by
    grind

theorem E₁p.le_E₁Λ (x : ℝ) :
    E₁p x ≤ E₁Λ x := by
    unfold E₁p E₁Λ; rw [sum_filter]
    gcongr with p _
    split_ifs with hp
    · simp [vonMangoldt_apply_prime hp]
    have : 0 ≤ Λ p := vonMangoldt_nonneg
    positivity

theorem E₁p.le {x : ℝ} (hx : 1 ≤ x) :
    E₁p x ≤ log 4 + 4 := by
    linarith [E₁Λ.le hx, E₁p.le_E₁Λ x]

noncomputable abbrev E₁ : ℝ := ∑' p : ℕ, if p.Prime then (log p) / (p*(p-1)) else 0

lemma E₁.summand_nonneg (p : ℕ) : 0 ≤ if p.Prime then (log p) / (p*(p-1)) else 0 := by
  split_ifs with h
  · refine div_nonneg (log_natCast_nonneg _) (mul_nonneg (Nat.cast_nonneg _) ?_)
    suffices 1 ≤ (p : ℝ) by linarith
    exact_mod_cast h.one_le
  · rfl

theorem E₁.summable : Summable (fun p : ℕ ↦ if p.Prime then (log p) / (p*(p-1)) else 0) := by
  refine (Real.summable_one_div_nat_rpow.mpr (by norm_num: 1 < (3 : ℝ) / 2)|>.const_div
    4).of_nonneg_of_le E₁.summand_nonneg fun n ↦ ?_
  split_ifs with h
  · grw [Real.log_le_rpow_div (Nat.cast_nonneg _) (by norm_num : 0 < (1 : ℝ) / 2)]
    · have denom : (n : ℝ) * ((n : ℝ) - 1) ≥ n ^ 2/ 2 := by
        rw [sq, mul_div_assoc]
        gcongr
        suffices (n : ℝ) ≥ 2 by linarith
        exact_mod_cast h.two_le
      grw [denom]
      · apply le_of_eq
        rw [← Real.rpow_natCast]
        field_simp
        rw [mul_div_assoc, ← Real.rpow_sub (mod_cast h.pos)]
        norm_num
        rw [Real.rpow_neg (Nat.cast_nonneg _)]
        field
      · exact div_pos (pow_pos (mod_cast h.pos) _) (by norm_num)
    · apply mul_nonneg (Nat.cast_nonneg _)
      suffices 1 ≤ (n : ℝ) by linarith
      exact_mod_cast h.one_le
  · positivity

private lemma antitoneOn_log_div_sq :
    AntitoneOn (fun t ↦ log (t + 2) / (t + 2) ^ 2) (Set.Ici 0) := by
  apply antitoneOn_of_deriv_nonpos (convex_Ici 0)
  · refine fun t ht ↦ ContinuousAt.continuousWithinAt ?_
    simp at ht
    have : (t + 2) ≠ 0 := by simp; linarith
    fun_prop (disch := grind)
  · refine fun t ht ↦ DifferentiableAt.differentiableWithinAt ?_
    simp at ht
    have : (t + 2) ^ 2 ≠ 0 := by simp; grind
    fun_prop (disch := grind)
  · intro t ht
    simp at ht
    rw [deriv_fun_div (by fun_prop (disch := grind)) (by fun_prop) (by simp; grind), deriv_comp_add_const, deriv_log]
    simp
    field_simp
    simp only [mul_zero, tsub_le_iff_right, zero_add]
    rw [← log_rpow (by linarith), ← log_exp 1, rpow_ofNat]
    gcongr
    nlinarith [exp_one_lt_three]

private lemma log_div_sq_nonneg :
    ∀ t ∈ Set.Ioi 0, 0 ≤ log (t + 2) / (t + 2) ^ 2 := by
  exact fun t ht ↦  div_nonneg (log_nonneg (by simp_all; linarith)) (by positivity)

private lemma log_div_sq_is_deriv :
    ∀ x ∈ Set.Ici 0, HasDerivAt (fun t ↦ (-log (t + 2) - 1) / (t + 2)) (log (x + 2) / (x + 2) ^ 2) x := by
  intro t ht
  simp at ht
  apply HasDerivAt.comp_add_const (f := (fun t ↦ (-log t - 1)/ t)) t 2
  convert! HasDerivAt.fun_div (c' := -1 / (t + 2)) (d' := (1 : ℝ)) _ _  _ using 1
  · field
  · apply HasDerivAt.sub_const
    convert! (hasDerivAt_log (by linarith : t + 2 ≠ 0)).neg using 1
    ring_nf
  · exact hasDerivAt_id _
  · linarith

private lemma tendsto_antideriv_log_div_sq :
    Tendsto (fun t ↦ (-log (t + 2) - 1) / (t + 2)) atTop (nhds 0) := by
  have : Tendsto (fun (t : ℝ) ↦ t + 2) atTop atTop := by exact tendsto_atTop_add_const_right atTop 2 tendsto_id
  apply Tendsto.comp (g := (fun t ↦ (-log t - 1) / t)) _ this
  convert! Tendsto.sub (f := (fun t ↦ -log t / t)) (a := 0) _ tendsto_inv_atTop_zero using 1
  · ring_nf
  · ring_nf
  · convert! (Real.tendsto_pow_log_div_mul_add_atTop 1 0 1 (by linarith)).neg using 1
    · ext; ring
    · simp

private lemma integrableOn_log_div_sq :
    MeasureTheory.IntegrableOn (fun t ↦ log (t + 2) / (t + 2) ^ 2) (Set.Ioi 0) := by
  exact MeasureTheory.integrableOn_Ioi_deriv_of_nonneg' log_div_sq_is_deriv log_div_sq_nonneg tendsto_antideriv_log_div_sq

private lemma integral_log_div_sq :
    ∫ t in Set.Ioi 0, log (t + 2) / (t + 2) ^ 2 = (log 2 + 1) / 2 := by
  rw [MeasureTheory.integral_Ioi_of_hasDerivAt_of_nonneg' log_div_sq_is_deriv log_div_sq_nonneg tendsto_antideriv_log_div_sq]
  ring_nf

private lemma summable_log_div_sq :
    Summable (fun (n : ℕ)↦ log (n + 3) / (n + 3) ^ 2) := by
  let g : ℝ → ℝ := (fun n ↦ log (n + 2) / (n + 2) ^ 2)
  suffices Summable (fun (n : ℕ) ↦ g n ) by
    convert! summable_nat_add_iff 1|>.mpr this using 2
    unfold g
    push_cast
    ring_nf
  exact antitoneOn_log_div_sq.summable_of_integrableOn_Ioi_zero integrableOn_log_div_sq log_div_sq_nonneg

private lemma sum_log_div_sq_le :
    ∑' (n : ℕ), log (n + 3) / (n + 3) ^2 ≤ (log 2 + 1) / 2 := by
  let g : ℝ → ℝ := (fun n ↦ log (n + 2) / (n + 2) ^ 2)
  calc
  _ = ∑' (n : ℕ), g (n + 1 : ℕ):= by
    unfold g
    congr
    push_cast
    ring_nf
  _ ≤ ∫ x in Set.Ioi 0, g x := by
    exact antitoneOn_log_div_sq.tsum_add_one_le_integral integrableOn_log_div_sq log_div_sq_nonneg
  _ = _ := by
    exact integral_log_div_sq

theorem E₁.le : E₁ ≤ (5 * log 2 + 3) / 4 := by
  unfold E₁
  calc
  _ = log 2 / 2 + ∑' (n : ℕ), if (n + 3).Prime then log (n + 3) / ((n + 3) * (n + 2)) else 0 := by
    rw [← E₁.summable.sum_add_tsum_nat_add 3, (by rfl : range 3 = {0, 1, 2})]
    simp [Nat.prime_two]
    ring_nf
  _ ≤ log 2 / 2 + ∑' (n : ℕ), (3 / 2) * (log (n + 3) / (n + 3) ^ 2) := by
    gcongr with n
    · convert! summable_nat_add_iff 3|>.mpr E₁.summable using 4
      · norm_cast
      · push_cast; ring
    · exact summable_log_div_sq.mul_left _
    · split_ifs with h
      · grw [(by linarith : (n + 2 : ℝ) ≥ 2 * (n + 3) / 3)]
        · field_simp
          rfl
        · exact log_nonneg (by grind)
      · exact mul_nonneg (by norm_num) (div_nonneg (log_nonneg (by grind)) (by positivity))
  _ = log 2 / 2 + (3 / 2) * ∑' (n : ℕ), log (n + 3) / (n + 3) ^ 2 := by
    rw [tsum_mul_left]
  _ ≤ _ := by
    grw [sum_log_div_sq_le]
    ring_nf
    rfl

theorem E₁Λ.le_E₁p_add_E₁ {x : ℝ} (hx : 1 ≤ x) :
    E₁Λ x ≤ E₁p x + E₁ := by
  unfold E₁Λ E₁p
  suffices ∑ d ∈ Ioc 0 ⌊x⌋₊, Λ d / d ≤ ∑ p ∈ Ioc 0 ⌊x⌋₊ with Nat.Prime p, log p / p + E₁ by linarith
  simp_rw [vonMangoldt_apply, ite_div, zero_div, ← sum_filter, Chebyshev.sum_PrimePow_eq_sum_sum _ (by linarith)]
  calc
  _ = ∑ k ∈ Icc 1 ⌊log x / log 2⌋₊, ∑ p ∈ Ioc 0 ⌊x ^ (1 / (k : ℝ))⌋₊ with Nat.Prime p, log p / (p ^ k : ℕ) := by
    refine sum_congr rfl fun k hk ↦ sum_congr rfl fun p hp ↦ ?_
    rw [Nat.Prime.pow_minFac (by simp_all) (by simp_all; linarith)]
  _ ≤ ∑ k ∈ Icc 1 ⌊log x / log 2⌋₊, ∑ p ∈ Ioc 0 ⌊x⌋₊ with Nat.Prime p, log p / (p ^ k : ℕ) := by
    gcongr with k hk
    apply rpow_le_self_of_one_le hx
    simp only [mem_Icc] at hk
    exact div_le_one₀ (by norm_cast; linarith)|>.mpr (mod_cast hk.1)
  _ ≤ ∑ k ∈ Icc 1 (max 1 ⌊log x / log 2⌋₊), ∑ p ∈ Ioc 0 ⌊x⌋₊ with Nat.Prime p, log p / (p ^ k : ℕ) := by
    apply sum_le_sum_of_subset_of_nonneg
    · gcongr
      exact le_max_right ..
    · exact fun _ _ _ ↦ sum_nonneg fun _ _ ↦ (by positivity)
  _ = ∑ p ∈ Ioc 0 ⌊x⌋₊ with Nat.Prime p, (log p / p) + ∑ k ∈ Ioc 1 (max 1 ⌊log x / log 2⌋₊), ∑ p ∈ Ioc 0 ⌊x⌋₊ with Nat.Prime p, log p / (p ^ k : ℕ) := by
    rw [← add_sum_Ioc_eq_sum_Icc (le_max_left ..)]
    simp
  _ ≤ _ := by
    gcongr
    rw [sum_comm]
    conv => lhs; arg 2; ext p; arg 2; ext k; rw [← mul_one_div, Nat.cast_pow, ← one_div_pow]
    simp_rw [← mul_sum]
    calc
    _ ≤ ∑ p ∈ Ioc 0 ⌊x⌋₊ with Nat.Prime p, log p / (p * (p - 1)) := by
      gcongr with p hp
      simp only [mem_filter, mem_Ioc] at hp
      conv => rhs; rw [← mul_one_div]
      gcongr
      rw [(by rfl : Ioc 1 (max 1 ⌊log x / log 2⌋₊) = Ico 2 (max 1 ⌊log x / log 2⌋₊  + 1))]
      grw [geom_sum_Ico_le_of_lt_one (by simp)]
      · apply le_of_eq
        have : (p : ℝ) ≠ 0 := by exact_mod_cast hp.1.1.ne.symm
        field
      · simpa using inv_lt_one_of_one_lt₀ (mod_cast hp.2.one_lt)
    _ ≤ _ := by
      rw [sum_filter]
      exact E₁.summable.sum_le_tsum _ fun p hp ↦ E₁.summand_nonneg p

theorem E₁p.ge {x : ℝ} (hx : 1 ≤ x) :
    E₁p x ≥ -2 - E₁ := by
    linarith [E₁Λ.le_E₁p_add_E₁ hx, E₁Λ.ge hx]

theorem sum_log_prime_div_eq_log {x : ℝ} (hx : 1 ≤ x) :
    |∑ p ∈ Ioc 0 ⌊ x ⌋₊ with p.Prime, (log p) / p - log x| ≤ log 4 + 4 := by
    rw [abs_le']
    refine ⟨ E₁p.le hx, ?_ ⟩
    have : log 2 > 0 := by apply log_pos; norm_num
    have : log 4 = 2 * log 2 := by rw [←Real.log_rpow (by norm_num)]; norm_num
    grind [E₁p.ge hx, E₁.le]

theorem E₁p.bounded : ∃ c > 0, ∀ x ≥ 1, |E₁p x| ≤ c := by
  exact ⟨log 4 + 4, (by positivity), fun _ hx ↦ sum_log_prime_div_eq_log  hx⟩

lemma sum_Ioc_one_eq_sum_Icc_zero {f : ℕ → ℝ} {x : ℕ} (hx : 1 ≤ x) (hf1 : f 1 = 0) (hf0 : f 0 = 0) :
    ∑ n ∈ Ioc 1 x, f n = ∑ n ∈ Icc 0 x, f n := by
  rw [sum_Ioc_one_eq_sum_Ioc_zero hx hf1, ← add_sum_Ioc_eq_sum_Icc (by linarith)]
  simpa

private theorem sum_div_log_eq {x : ℝ} (hx : 2 ≤ x) (f : ℕ → ℝ) :
    ∑ n ∈ Ioc 1 ⌊ x ⌋₊, f n / log n =
      (∑ n ∈ Ioc 1 ⌊ x ⌋₊, f n) / log x + ∫ t in 2..x, (∑ n ∈ Ioc 1 ⌊ t ⌋₊, f n) / (t * log t^2) := by
  let g : ℕ → ℝ := (fun n ↦ if n < 2 then 0 else f n)
  trans ∑ n ∈ Icc 0 ⌊ x ⌋₊, (log n)⁻¹ * g n
  · rw [← sum_Ioc_one_eq_sum_Icc_zero (Nat.le_floor (by grind)) (by simp) (by simp)]
    refine sum_congr rfl fun n hn ↦ ?_
    have : ¬(n ≤ 1) := by simp_all
    simp [g, this]
    field
  rw [sum_mul_eq_sub_integral_mul₁ g (f := (fun n ↦ (log n)⁻¹)) (by simp [g]) (by simp [g])]
  · rw [intervalIntegral.integral_of_le hx, mul_comm, ← div_eq_mul_inv, ← sub_neg_eq_add]
    simp_rw [deriv_inv_log]
    congr 1
    · rw [← sum_Ioc_one_eq_sum_Icc_zero (Nat.le_floor (by grind)) (by simp [g]) (by simp [g])]
      congr 1
      refine sum_congr rfl fun n hn ↦ ?_
      simp only [mem_Ioc] at hn
      have : ¬(n ≤ 1) := by linarith
      simp [g, this]
    · rw [← MeasureTheory.integral_neg]
      refine  MeasureTheory.setIntegral_congr_fun (by measurability) fun t ht ↦ ?_
      simp only [Set.mem_Ioc] at ht
      rw [← sum_Ioc_one_eq_sum_Icc_zero (Nat.le_floor (by grind)) (by simp [g]) (by simp [g])]
      field_simp
      congr 2
      refine sum_congr rfl fun n hn ↦ ?_
      simp only [mem_Ioc] at hn
      have : ¬(n ≤ 1) := by linarith
      simp [g, this]
  · intro t ht
    simp only [Set.mem_Icc] at ht
    have : log t ≠ 0 := by simp; grind
    fun_prop (disch := grind)
  · refine ContinuousOn.integrableOn_Icc fun t ht ↦ ContinuousAt.continuousWithinAt ?_
    simp only [Set.mem_Icc] at ht
    conv => arg 1; ext x; rw [deriv_inv_log]
    have : log t ^2 ≠ 0 := by simp; grind
    fun_prop (disch := grind)

private theorem integrable_const_div_mul_log_sq {x : ℝ} (c : ℝ) (hx : 2 ≤ x) :
    MeasureTheory.IntegrableOn (fun x ↦ c / (x * log x ^ 2)) (Set.Ioi x) MeasureTheory.volume := by
  conv => arg 1; ext t; rw [← mul_one_div]
  apply MeasureTheory.Integrable.const_mul
  refine MeasureTheory.integrableOn_Ioi_deriv_of_nonneg' ?_ ?_ tendsto_log_atTop.inv_tendsto_atTop.neg
  · intro t ht
    simp only [Set.mem_Ici] at ht
    have : log t ≠ 0 := by simp; grind
    have : DifferentiableAt ℝ (fun t ↦ -(log t)⁻¹) t := by
      fun_prop (disch := grind)
    convert! this.hasDerivAt using 1
    simp [deriv_inv_log]
    field
  · intro t ht
    simp only [Set.mem_Ioi] at ht
    exact one_div_nonneg.mpr <| mul_nonneg (by linarith) (sq_nonneg _)

private theorem integrable_E₁p_div_mul_log_sq {x : ℝ} (hx : 2 ≤ x) :
    MeasureTheory.IntegrableOn (fun x ↦ E₁p x / (x * log x ^ 2)) (Set.Ioi x) MeasureTheory.volume := by
  obtain ⟨c, hc1, hc2⟩ := E₁p.bounded
  apply MeasureTheory.Integrable.mono (integrable_const_div_mul_log_sq c hx)
  · have hm : Measurable (fun n : ℕ => ∑ p ∈ Ioc 0 n with p.Prime, log p / p) := measurable_from_top
    have hf : Measurable E₁p := (hm.comp Nat.measurable_floor).sub Real.measurable_log
    exact Measurable.aestronglyMeasurable (by fun_prop)
  · filter_upwards [MeasureTheory.ae_restrict_mem (by measurability)] with t ht
    simp only [Set.mem_Ioi] at ht
    simp only [norm_div, norm_eq_abs, norm_mul, norm_pow, sq_abs, abs_of_pos hc1]
    gcongr
    exact hc2 t (by linarith)

lemma deriv_log_log {x : ℝ} (hx : 1 < x) :
    deriv (fun t ↦ log (log t)) x = 1 / (x * log x) := by
  rw [deriv.log (differentiableAt_log (by linarith)) (by simp; grind), deriv_log]
  field

lemma integral_one_div_mul_log {x : ℝ} (hx : 2 ≤ x) :
    ∫ t in 2..x, 1 / (t * log t) = log (log x) - log (log 2) := by
  rw [← intervalIntegral.integral_deriv_eq_sub (f := fun t ↦ log (log t))]
  · refine intervalIntegral.integral_congr fun t ht ↦ ?_
    rw [deriv_log_log]
    rw [Set.uIcc_of_le hx, Set.mem_Icc] at ht
    linarith
  · intro t ht
    rw [Set.uIcc_of_le hx, Set.mem_Icc] at ht
    have : log t ≠ 0 := by simp; grind
    fun_prop (disch := grind)
  · refine ContinuousOn.intervalIntegrable ?_
    apply ContinuousOn.congr (f := (fun t ↦ 1 / (t * log t)))
    · refine fun t ht ↦ ContinuousAt.continuousWithinAt ?_
      rw [Set.uIcc_of_le hx, Set.mem_Icc] at ht
      have : log t ≠ 0 := by simp; grind
      fun_prop (disch := grind)
    · intro t ht
      rw [Set.uIcc_of_le hx, Set.mem_Icc] at ht
      exact deriv_log_log (by linarith)

lemma intervalIntegrable_one_div_mul_log {x : ℝ} (hx : 2 ≤ x) :
    IntervalIntegrable (fun t ↦ 1 / (t * log t)) MeasureTheory.volume 2 x := by
  refine ContinuousOn.intervalIntegrable fun t ht ↦ ContinuousAt.continuousWithinAt ?_
  rw [Set.uIcc_of_le hx, Set.mem_Icc] at ht
  have : log t ≠ 0 := by simp; grind
  fun_prop (disch := grind)

private theorem integ_div_mul_log_sq {x : ℝ} (c : ℝ) (hx : 2 ≤ x) :
    ∫ t in Set.Ioi x, c / (t * log t^2) = c / log x := by
    convert! MeasureTheory.integral_Ioi_of_hasDerivAt_of_tendsto' (m := 0) (f := fun x ↦ - c / log x) ?_
      (integrable_const_div_mul_log_sq c hx) ?_ using 1
    · grind
    · intro t ht; simp at ht
      convert! HasDerivAt.fun_div (hasDerivAt_const _ (-c)) (hasDerivAt_log (by linarith)) ?_ using 1
      · grind
      simp; grind
    convert! tendsto_log_atTop.inv_tendsto_atTop.const_mul (-c) using 1
    simp

noncomputable def M : ℝ := (∫ t in Set.Ioi 2, E₁p t / (t * log t^2)) + 1 - log (log 2)

theorem M.le : M ≤ (log 4 + 4) / log 2 + 1 - log (log 2) := calc
    _ ≤ (∫ t in Set.Ioi 2, (log 4 + 4) / (t * log t^2)) + 1 - log (log 2) := by
      unfold M; gcongr with x hx
      · exact integrable_E₁p_div_mul_log_sq (by norm_num)
      · exact integrable_const_div_mul_log_sq _ (by norm_num)
      · measurability
      · simp at hx; positivity
      simp at hx; exact E₁p.le (by linarith)
    _ = _ := by rw [integ_div_mul_log_sq _ (by norm_num)]

theorem M.ge : M ≥ (-2 - E₁) / log 2 + 1 - log (log 2) := calc
    _ ≥ (∫ t in Set.Ioi 2, (-2 - E₁) / (t * log t^2)) + 1 - log (log 2) := by
      unfold M; gcongr with x hx
      · exact integrable_const_div_mul_log_sq _ (by norm_num)
      · exact integrable_E₁p_div_mul_log_sq (by norm_num)
      · measurability
      · simp at hx; positivity
      simp at hx; exact E₁p.ge (by linarith)
    _ = _ := by rw [integ_div_mul_log_sq _ (by norm_num)]

noncomputable abbrev E₂p (x : ℝ) : ℝ := ∑ p ∈ Ioc 0 ⌊ x ⌋₊ with p.Prime, (1:ℝ) / p - log (log x) - M

theorem sum_prime_div_eq (x : ℝ) : ∑ p ∈ Ioc 0 ⌊ x ⌋₊ with p.Prime, (1:ℝ) / p = log (log x) + M + E₂p x := by
    ring

theorem E₂p.eq {x : ℝ} (hx : 2 ≤ x) :
    E₂p x = E₁p x / log x - ∫ t in Set.Ioi x, E₁p t / (t * log t^2) := by
  unfold E₂p
  rw [sum_filter, ← sum_Ioc_one_eq_sum_Ioc_zero (Nat.le_floor (by grind)) (by simp [Nat.not_prime_one])]
  have (n : ℕ) : (if Nat.Prime n then (1 : ℝ) / n else 0) = (if Nat.Prime n then log n / n else 0) / log n := by
    split_ifs with h
    · have : log n ≠ 0 := by simp; grind [h.two_le]
      field
    · simp
  simp_rw [this]
  rw [sum_div_log_eq hx, sum_Ioc_one_eq_sum_Ioc_zero (Nat.le_floor (by grind)) (by simp), ← sum_filter]
  rw [sum_log_prime_div_eq]
  have : ∫ t in 2..x, (∑ n ∈ Ioc 1 ⌊t⌋₊, if Nat.Prime n then log ↑n / ↑n else 0) / (t * log t ^ 2) = ∫ t in 2..x, (1 / (t * log t) + E₁p t / (t * log t ^2)) := by
    refine intervalIntegral.integral_congr fun t ht ↦ ?_
    rw [Set.uIcc_of_le hx, Set.mem_Icc] at ht
    rw [sum_Ioc_one_eq_sum_Ioc_zero (Nat.le_floor (by grind)) (by simp), ← sum_filter, sum_log_prime_div_eq]
    field
  rw [this, intervalIntegral.integral_add]
  · rw [integral_one_div_mul_log hx, add_div, div_self (by simp; grind)]
    unfold M
    calc
    _ = E₁p x / log x + (∫ (x : ℝ) in 2..x, E₁p x / (x * log x ^ 2)) -
      ((∫ (t : ℝ) in Set.Ioi 2, E₁p t / (t * log t ^ 2))) := by ring
    _ = _ := by
      rw [← intervalIntegral.integral_interval_add_Ioi (integrable_E₁p_div_mul_log_sq (by rfl)) (integrable_E₁p_div_mul_log_sq hx)]
      ring
  · exact intervalIntegrable_one_div_mul_log hx
  · rw [intervalIntegrable_iff, Set.uIoc_of_le hx]
    exact integrable_E₁p_div_mul_log_sq (x := 2) (by rfl)|>.mono (by grind) (by rfl)

theorem E₂p.abs_le {x : ℝ} (hx : 2 ≤ x) :
    |E₂p x| ≤ (log 4 + 6 + E₁) / log x := by
    have : 0 < log x := by apply log_pos; linarith
    rw [E₂p.eq hx, abs_le']
    constructor
    · grw [E₁p.le (by linarith)]
      have : ∫ t in Set.Ioi x, E₁p t / (t * log t^2) ≥ (- 2 - E₁) / log x := calc
        _ ≥ ∫ t in Set.Ioi x, (-2 - E₁) / (t * log t^2) := by
          apply MeasureTheory.setIntegral_mono_on (integrable_const_div_mul_log_sq (-2 - E₁) hx)
            (integrable_E₁p_div_mul_log_sq hx) (by measurability)
          intro y hy; simp at hy
          have : 1 < y := by linarith
          have : 0 < log y := log_pos this
          gcongr; exact E₁p.ge (by linarith)
        _ = _ := integ_div_mul_log_sq (-2 - E₁) hx
      grw [this]
      grind
    grw [E₁p.ge (by linarith)]
    have : ∫ t in Set.Ioi x, E₁p t / (t * log t^2) ≤ (log 4 + 4) / log x := calc
        _ ≤ ∫ t in Set.Ioi x, (log 4 + 4) / (t * log t^2) := by
          apply MeasureTheory.setIntegral_mono_on (integrable_E₁p_div_mul_log_sq hx)
            (integrable_const_div_mul_log_sq (log 4 + 4) hx) (by measurability)
          intro y hy; simp at hy
          have : 1 < y := by linarith
          have : 0 < log y := log_pos this
          gcongr; exact E₁p.le (by linarith)
        _ = _ := integ_div_mul_log_sq (log 4 + 4) hx
    grw [this]
    grind

theorem E₂p.bound : E₂p =O[atTop] (fun x ↦ 1 / log x) := by
    simp only [one_div, isBigO_iff, norm_eq_abs, norm_inv, eventually_atTop]
    use log 4 + 6 + E₁, 2
    intro x hx
    convert E₂p.abs_le hx using 1
    have : 0 < log x := by apply log_pos; linarith
    grind [abs_of_pos this]

theorem E₂p.bound' : E₂p =o[atTop] (fun _ ↦ (1:ℝ)) := E₂p.bound.trans_isLittleO inv_log_eq_o_one

end Mertens

namespace CodeWhale44.Dyadic396
open Finset Nat

def obstructions (m : ℕ) : Finset ℕ := m.primeFactors.filter
  (fun p => 34<p ∧ 2*m<p^3 ∧ 2*((m/p)%p)<p)

theorem at_most_two (m : ℕ) : (obstructions m).card≤2 := by
  by_contra! large
  let F:=obstructions m
  have nonempty : F.Nonempty := card_pos.mp (by change 0<(obstructions m).card; omega)
  let q:=F.min' nonempty
  have mem : q∈F := min'_mem F nonempty
  have spec:=mem_filter.mp (show q∈obstructions m from mem)
  have pos : 0 < m := Nat.pos_of_ne_zero (Nat.mem_primeFactors.mp spec.1).2.2
  have prod_dvd : (∏p∈F,p)∣m :=
    (prod_dvd_prod_of_subset F m.primeFactors id (filter_subset _ _)).trans m.prod_primeFactors_dvd
  have lower : q^F.card ≤ ∏p∈F,p := by
    simpa using prod_le_prod (f:=fun _ : ℕ => q) (s:=F) (fun _ _=> Nat.zero_le _) (fun p hp=> min'_le F p hp)
  have qq : 0<q := by have := spec.2.1; omega
  have scale : q^3 ≤ q^F.card := Nat.pow_le_pow_right qq (show 3≤F.card by exact large)
  have infeas := (scale.trans lower).trans (Nat.le_of_dvd pos prod_dvd)
  have :=spec.2.2.1
  omega

def block (k : ℕ) : Finset ℕ := Ico (2^k-17) (2*2^k)

def first (k : ℕ) : ℕ := ∑m∈block k,(obstructions m).card

end CodeWhale44.Dyadic396

namespace CodeWhale44.Dyadic396
open Finset Real Filter Topology

noncomputable def primeSum (x : ℝ) : ℝ := ∑ p∈Ioc 0 ⌊x⌋₊ with p.Prime, (1:ℝ)/p

theorem prime_band {a b : ℝ} (ha : 0<a) (hb : 0<b) :
    Tendsto (fun x : ℝ => primeSum (x^b)-primeSum (x^a)) atTop (nhds (Real.log (b/a))) := by
  have err : Tendsto Mertens.E₂p atTop (nhds 0) :=
    (Asymptotics.isLittleO_one_iff ℝ).1 Mertens.E₂p.bound'
  have ea := err.comp (tendsto_rpow_atTop ha)
  have eb := err.comp (tendsto_rpow_atTop hb)
  have limit : Tendsto (fun x : ℝ => Real.log (b/a)+
      (Mertens.E₂p (x^b)-Mertens.E₂p (x^a))) atTop (nhds (Real.log (b/a))) := by
    simpa using (tendsto_const_nhds (x:=Real.log (b/a)) |>.add (eb.sub ea))
  apply limit.congr'
  filter_upwards [eventually_gt_atTop (1:ℝ)] with x hx
  have px : 0<x := by linarith
  have poslog := Real.log_pos hx
  simp only [primeSum,Mertens.sum_prime_div_eq,Real.log_rpow px,Real.log_mul ha.ne' poslog.ne',
    Real.log_mul hb.ne' poslog.ne',Real.log_div hb.ne' ha.ne']
  ring

end CodeWhale44.Dyadic396

namespace CodeWhale44.Dyadic396
open Nat Finset

def lowDigits (p Y : ℕ) := ((range Y).filter (fun u => 2*(u%p)<p)).card

theorem lowDigits_prefix {p h : ℕ} (shape : p=2*h+1) (Y : ℕ) :
    lowDigits p Y = (Y/p)*(h+1)+min (Y%p) (h+1) := by
  have pos : 0<p := by omega
  let f (i : ℕ) : ℕ := if 2*(i%p)<p then 1 else 0
  have cnt (r : ℕ) (hr : r≤p) : (∑i∈range r,f i)=min r (h+1) := by
    have sets : (range r).filter (fun i => 2*(i%p)<p) = range (min r (h+1)) := by
      ext i
      simp only [mem_filter,mem_range,lt_min_iff]
      by_cases small : i<r
      · rw [Nat.mod_eq_of_lt (small.trans_le hr)]
        omega
      · simp [small]
    have hh:=congrArg Finset.card sets
    simpa only [Finset.card_filter,card_range,f] using hh
  have addblock (q r : ℕ) :
      (∑i∈range r, f (p*q+i)) = ∑i∈range r,f i := by
    apply sum_congr rfl
    intro i _
    simp [f,Nat.mul_add_mod_self_left]
  have full (q : ℕ) : (∑i∈range (p*q),f i)=q*(h+1) := by
    induction q with
    | zero => simp
    | succ q ih =>
      rw [mul_succ,Finset.sum_range_add,ih,addblock,cnt p le_rfl,min_eq_right (by omega),succ_mul]
  unfold lowDigits
  rw [Finset.card_filter]
  change (∑i∈range Y,f i)=_
  conv_lhs => rw [←Nat.div_add_mod Y p]
  rw [sum_range_add,full,addblock,cnt _ (Nat.mod_lt _ pos).le]

def countLow (p X : ℕ) := lowDigits p (2*X/p+1) - lowDigits p (X/p+1)
def countAll (p X : ℕ) := (2*X)/p-X/p

theorem lowDigits_mono (p : ℕ) {Y Z : ℕ} (h : Y≤Z) : lowDigits p Y≤lowDigits p Z :=
  card_le_card (Finset.filter_subset_filter _ (range_mono h))

theorem prefix_error {p h : ℕ} (shape : p=2*h+1) (Y : ℕ) :
    |(lowDigits p Y:ℝ) - (Y:ℝ)*(h+1)/p| ≤ p := by
  rw [lowDigits_prefix shape]
  have pos : 0<p := by omega
  have rsmall:=Nat.mod_lt Y pos
  have dec : (p:ℝ)*(Y/p : ℕ)+(Y%p : ℕ)=(Y:ℝ) := by exact_mod_cast Nat.div_add_mod Y p
  have b : (h:ℝ)+1≤p := by exact_mod_cast (show h+1≤p by omega)
  have posR : 0<(p:ℝ) := by exact_mod_cast pos
  have rle : (Y%p:ℕ)≤p := by omega
  have mx : min (Y%p) (h+1)≤p := (min_le_left ..).trans rle
  have ru : 0≤(Y%p:ℕ) := Nat.zero_le _
  have mean : ((Y%p:ℕ):ℝ)*((h:ℝ)+1)/p≤p := by
    apply (div_le_iff₀ posR).2
    exact mul_le_mul (by exact_mod_cast rle) b (by positivity) posR.le
  push_cast
  have extract : (Y:ℝ)*((h:ℝ)+1)/p=(Y/p:ℕ)*((h:ℝ)+1)+(Y%p:ℕ)*((h:ℝ)+1)/p := by
    field_simp
    nlinarith only [congrArg (fun s : ℝ=>s*(h+1)) dec]
  rw [extract,abs_le]
  constructor
  · have nn : (0:ℝ) ≤ min ((Y%p:ℕ):ℝ) ((h:ℝ)+1) := by positivity
    linarith
  · have nn : (0:ℝ)≤(Y%p:ℕ)*((h:ℝ)+1)/p := by positivity
    have mm : min ((Y%p:ℕ):ℝ) ((h:ℝ)+1) ≤ (p:ℝ) := by exact_mod_cast mx
    linarith

end CodeWhale44.Dyadic396

namespace CodeWhale44.Dyadic396
open Nat Finset

private theorem quotient_bounds {p : ℕ} (hp : 0<p) (Y : ℕ) :
    (((Y/p:ℕ):ℝ) ≤ (Y:ℝ)/p) ∧ (Y:ℝ)/p≤(Y/p:ℕ)+1 := by
  have rem:=Nat.mod_lt Y hp
  have dec : (p:ℝ)*(Y/p:ℕ)+(Y%p:ℕ)=(Y:ℝ) := by exact_mod_cast Nat.div_add_mod Y p
  have pos : 0<(p:ℝ) := by exact_mod_cast hp
  have maxR : ((Y%p:ℕ):ℝ)≤p := by exact_mod_cast rem.le
  have minR : (0:ℝ)≤(Y%p:ℕ) := by positivity
  constructor
  · rw [le_div_iff₀ pos]
    linarith
  · rw [div_le_iff₀ pos]
    nlinarith only [dec,maxR]

private theorem prefix_approx {p h : ℕ} (shape : p=2*h+1) (Y : ℕ) :
    |(lowDigits p (Y/p+1):ℝ) - (Y:ℝ)*((h:ℝ)+1)/(p:ℝ)^2| ≤ (p:ℝ)+1 := by
  have hp : 0<p := by omega
  have hp' : 0<(p:ℝ) := by exact_mod_cast hp
  have weight : ((h:ℝ)+1)/p≤1 := by
    rw [div_le_one hp']
    exact_mod_cast (show h+1≤p by omega)
  have wp : 0≤((h:ℝ)+1)/p := by positivity
  obtain ⟨lo,hi⟩:=quotient_bounds hp Y
  have calc₁ : ((Y/p:ℕ)+1-(Y:ℝ)/p)*(((h:ℝ)+1)/p)≤1 :=
    (mul_le_mul (show (Y/p:ℕ)+1-(Y:ℝ)/p≤1 by linarith) weight wp (by norm_num)).trans_eq (one_mul 1)
  have calc₂ : 0≤((Y/p:ℕ)+1-(Y:ℝ)/p)*(((h:ℝ)+1)/p) := mul_nonneg (by linarith) wp
  have e:=abs_le.mp (prefix_error shape (Y/p+1))
  push_cast at e
  rw [abs_le]
  have id : ((Y/p:ℕ)+1-(Y:ℝ)/p)*(((h:ℝ)+1)/p) =
      ((Y/p:ℕ)+1)*((h:ℝ)+1)/p-(Y:ℝ)*((h:ℝ)+1)/(p:ℝ)^2 := by ring
  rw [id] at calc₁ calc₂
  constructor <;> linarith

theorem low_approx {p h X : ℕ} (shape : p=2*h+1) (cube : X<p^3) :
    |(countLow p X:ℝ)-(X:ℝ)/(2*p)| ≤ 5*p := by
  have hp : 0<p := by omega
  have hp' : 0<(p:ℝ) := by exact_mod_cast hp
  have low:=abs_le.mp (prefix_approx shape X)
  have high:=abs_le.mp (prefix_approx shape (2*X))
  have mono : lowDigits p (X/p+1)≤lowDigits p (2*X/p+1) :=
    lowDigits_mono p (Nat.add_le_add_right (Nat.div_le_div_right (show X≤2*X by omega)) 1)
  have ew : (X:ℝ)*((h:ℝ)+1)/(p:ℝ)^2-(X:ℝ)/(2*p)=(X:ℝ)/(2*p^2) := by
    have id : (p:ℝ)=2*h+1 := by exact_mod_cast shape
    field_simp
    nlinarith only [congrArg (fun t : ℝ=> t*X) id]
  have shift : (X:ℝ)/(2*p^2)≤p := by
    rw [div_le_iff₀ (by positivity)]
    have c : (X:ℝ)<(p:ℝ)^3 := by exact_mod_cast cube
    nlinarith [show 0≤(p:ℝ)^3 by positivity]
  have non : 0≤(X:ℝ)/(2*p^2) := by positivity
  have one : 1≤(p:ℝ) := by exact_mod_cast hp
  dsimp [countLow]
  rw [Nat.cast_sub mono,abs_le]
  push_cast at low high
  constructor <;> linarith [show (2*(X:ℝ))*((h:ℝ)+1)/(p:ℝ)^2=2*((X:ℝ)*((h:ℝ)+1)/(p:ℝ)^2) by ring]

theorem all_approx {p : ℕ} (hp : 0<p) (X : ℕ) :
    |(countAll p X:ℝ)-(X:ℝ)/p|≤2 := by
  have low:=quotient_bounds hp X
  have high:=quotient_bounds hp (2*X)
  unfold countAll
  rw [Nat.cast_sub (Nat.div_le_div_right (show X≤2*X by omega)),abs_le]
  push_cast at high
  constructor <;> linarith [show 2*(X:ℝ)/p=2*((X:ℝ)/p) by ring]

end CodeWhale44.Dyadic396

namespace CodeWhale44.Dyadic396
open Nat Finset

def between (X : ℕ) := Ioc X (2*X)
def primesThrough (Y : ℕ) := (Ioc 0 Y).filter Nat.Prime
def hits (p X : ℕ) := ((between X).filter fun m=>p∈obstructions m).card
def standardFirst (X : ℕ) := ∑m∈between X,(obstructions m).card

theorem standard_swap (X : ℕ) : standardFirst X = ∑p∈primesThrough (2*X), hits p X := by
  unfold standardFirst hits
  simp only [card_filter]
  rw [sum_comm]
  apply sum_congr rfl
  intro m hm
  have box:=mem_Ioc.mp (show m∈Ioc X (2*X) from hm)
  have same : (primesThrough (2*X)).filter (·∈obstructions m) = obstructions m := by
    ext p
    simp only [mem_filter,and_iff_right_iff_imp]
    intro hit
    obtain ⟨prime,divides,nz⟩:=Nat.mem_primeFactors.mp (mem_filter.mp hit).1
    exact mem_filter.mpr ⟨mem_Ioc.mpr ⟨prime.pos,(Nat.le_of_dvd (Nat.pos_of_ne_zero nz) divides).trans box.2⟩,prime⟩
  rw [←card_filter,same]

theorem quot_count {p : ℕ} (hp : 0<p) (X : ℕ) (f : ℕ → Prop) [DecidablePred f] :
    ((between X).filter (fun m=>p∣m ∧ f (m/p))).card =
      ((Ioc (X/p) (2*X/p)).filter f).card := by
  apply card_bij (fun n _ => n/p)
  · intro n hn
    obtain ⟨mem,hd,good⟩:=mem_filter.mp hn
    obtain ⟨q,rfl⟩:=hd
    have box:=mem_Ioc.mp (show _∈Ioc X (2*X) from mem)
    rw [Nat.mul_div_cancel_left _ hp] at good ⊢
    exact mem_filter.mpr ⟨mem_Ioc.mpr ⟨(Nat.div_lt_iff_lt_mul hp).2 (by simpa [mul_comm] using box.1),
      (Nat.le_div_iff_mul_le hp).2 (by simpa [mul_comm] using box.2)⟩,good⟩
  · intro n hn m hm eq
    have nh:=Nat.mul_div_cancel' (mem_filter.mp hn).2.1
    have mh:=Nat.mul_div_cancel' (mem_filter.mp hm).2.1
    rw [eq] at nh
    exact nh.symm.trans mh
  · intro q hq
    obtain ⟨mem,good⟩:=mem_filter.mp hq
    obtain ⟨lo,hi⟩:=mem_Ioc.mp mem
    have eq:=Nat.mul_div_cancel_left q hp
    refine ⟨p*q,mem_filter.mpr ⟨mem_Ioc.mpr ⟨?_,?_⟩,dvd_mul_right _ _,by simpa [eq] using good⟩,eq⟩
    · simpa [mul_comm] using (Nat.div_lt_iff_lt_mul hp).1 lo
    · simpa [mul_comm] using (Nat.le_div_iff_mul_le hp).1 hi

theorem interval_low_digits (p X : ℕ) :
    ((Ioc (X/p) (2*X/p)).filter (fun u=>2*(u%p)<p)).card = countLow p X := by
  let lo:=X/p
  let hi:=2*X/p
  have le : lo≤hi := Nat.div_le_div_right (by omega)
  let f (u : ℕ):Prop := 2*(u%p)<p
  have cut : range (hi+1) = range (lo+1) ∪ Ioc lo hi := by ext n; simp; omega
  have dis : Disjoint (range (lo+1)) (Ioc lo hi) := by
    rw [Finset.disjoint_left]
    intro i h h'
    have := mem_range.mp h; have := (mem_Ioc.mp h').1
    omega
  have id : lowDigits p (hi+1)=lowDigits p (lo+1)+((Ioc lo hi).filter f).card := by
    unfold lowDigits
    rw [cut,filter_union,card_union_of_disjoint (dis.mono (filter_subset ..) (filter_subset ..))]
  change ((Ioc lo hi).filter f).card = lowDigits p (hi+1) - lowDigits p (lo+1)
  omega

theorem hits_middle {p X : ℕ} (hp : p.Prime) (cut : 34<p) (cube : 4*X<p^3) :
    hits p X = countLow p X := by
  rw [←interval_low_digits,←quot_count hp.pos X]
  unfold hits
  congr 1
  apply filter_congr
  intro n mem
  have h:=mem_Ioc.mp (show n∈Ioc X (2*X) from mem)
  simp [obstructions,Nat.mem_primeFactors,hp,cut,show n≠0 by omega,show 2*n<p^3 by omega]

theorem hits_upper {p X : ℕ} (hp : p.Prime) (cut : 34<p) (square : 4*X<p^2) :
    hits p X = countAll p X := by
  have same : (between X).filter (fun m=>p∈obstructions m) =
      (between X).filter (fun m=>p∣m ∧ True) := by
    apply filter_congr
    intro n mem
    have h:=mem_Ioc.mp (show n∈Ioc X (2*X) from mem)
    have cube : 2*n<p^3 := by
      have := Nat.pow_le_pow_right hp.pos (show 2≤3 by decide)
      omega
    simp only [obstructions,mem_filter,Nat.mem_primeFactors,hp,cut,cube,and_true,true_and]
    constructor
    · exact fun h => h.1.1
    intro div
    refine ⟨⟨div, by omega⟩,?_⟩
    obtain ⟨q,rfl⟩:=div
    rw [Nat.mul_div_cancel_left _ hp.pos]
    have tiny : 2*q < p := by nlinarith [h.2]
    rw [Nat.mod_eq_of_lt (by omega)]
    exact tiny
  unfold hits countAll
  rw [same,quot_count hp.pos X (fun _=>True)]
  simp

theorem hits_le_low {p : ℕ} (hp : p.Prime) (X : ℕ) : hits p X≤countLow p X := by
  rw [←interval_low_digits,←quot_count hp.pos X]
  apply card_le_card
  intro m hm
  obtain ⟨mem,hit⟩ := mem_filter.mp hm
  obtain ⟨prime,_,_,digit⟩:=mem_filter.mp hit
  exact mem_filter.mpr ⟨mem,(Nat.mem_primeFactors.mp prime).2.1,digit⟩

theorem hits_le_all {p : ℕ} (hp : p.Prime) (X : ℕ) : hits p X≤countAll p X := by
  calc
    _ ≤ ((between X).filter fun n=>p∣n ∧ True).card := by
      apply card_le_card
      intro n hn
      obtain ⟨mem,hit⟩:=mem_filter.mp hn
      have prime:=(mem_filter.mp hit).1
      exact mem_filter.mpr ⟨mem,(Nat.mem_primeFactors.mp prime).2.1,trivial⟩
    _ = _ := by rw [quot_count hp.pos X (fun _=>True)]; simp [countAll]

theorem hits_zero {p X : ℕ} (cube : p^3≤X) : hits p X=0 := by
  apply Finset.card_eq_zero.mpr
  apply Finset.eq_empty_iff_forall_notMem.mpr
  intro n hn
  obtain ⟨mem,hit⟩:=mem_filter.mp hn
  obtain ⟨_,_,large,_⟩:=mem_filter.mp hit
  have := (mem_Ioc.mp (show n∈Ioc X (2*X) from mem)).1
  omega

end CodeWhale44.Dyadic396

namespace CodeWhale44.Dyadic396
open Finset Real Filter Topology

theorem varied_band {a b C D : ℝ} (ha : 0<a) (hb : 0<b) (hC : 0<C) (hD : 0<D) :
    Tendsto (fun x : ℝ => primeSum ((C*x)^b)-primeSum ((D*x)^a)) atTop (nhds (log (b/a))) := by
  have err : Tendsto Mertens.E₂p atTop (nhds 0) :=
    (Asymptotics.isLittleO_one_iff ℝ).1 Mertens.E₂p.bound'
  have tc : Tendsto (fun x : ℝ => C*x) atTop atTop := tendsto_id.const_mul_atTop hC
  have td : Tendsto (fun x : ℝ => D*x) atTop atTop := tendsto_id.const_mul_atTop hD
  have eb := err.comp ((tendsto_rpow_atTop hb).comp tc)
  have ea := err.comp ((tendsto_rpow_atTop ha).comp td)
  have factor (c : ℝ) : Tendsto (fun x : ℝ => 1+log c/log x) atTop (nhds 1) := by
    simpa using (tendsto_const_nhds (x:=(1:ℝ))).add (tendsto_const_nhds (x:=log c) |>.div_atTop tendsto_log_atTop)
  have ratio : Tendsto (fun x : ℝ => (b*(1+log C/log x))/(a*(1+log D/log x))) atTop (nhds (b/a)) := by
    simpa only [Pi.div_def,mul_one] using ((factor C).const_mul b).div ((factor D).const_mul a) (by simpa using ha.ne')
  have lim := (ratio.log (div_ne_zero hb.ne' ha.ne')).add (eb.sub ea)
  simp only [sub_zero,add_zero] at lim
  apply lim.congr'
  filter_upwards [eventually_gt_atTop (1:ℝ), tc.eventually (eventually_gt_atTop 1),
    td.eventually (eventually_gt_atTop 1)] with x hx cx dx
  have posx : 0<x := by linarith
  have xx := (Real.log_pos hx).ne'
  have cq : 0<log (C*x) := Real.log_pos cx
  have dq : 0<log (D*x) := Real.log_pos dx
  have id : (b*(1+log C/log x))/(a*(1+log D/log x))=(b*log (C*x))/(a*log (D*x)) := by
    rw [log_mul hC.ne' posx.ne',log_mul hD.ne' posx.ne']
    have id' (c : ℝ) : 1+log c/log x=(log c+log x)/log x := by field_simp; ring
    rw [id' C,id' D,←mul_div_assoc,←mul_div_assoc,div_div_div_cancel_right₀ xx]
  simp only [Function.comp_apply,primeSum,Mertens.sum_prime_div_eq,
    log_rpow (mul_pos hC posx),log_rpow (mul_pos hD posx)]
  rw [id,log_div (mul_pos hb cq).ne' (mul_pos ha dq).ne']
  ring

theorem root_floor (n X : ℕ) (hn : n≠0) :
    Nat.nthRoot n X=⌊(X:ℝ)^((n:ℝ)⁻¹)⌋₊ := by
  apply eq_of_forall_le_iff
  intro v
  rw [Nat.le_nthRoot_iff hn,Nat.le_floor_iff (by positivity),
    Real.le_rpow_inv_iff_of_pos (by positivity) (by positivity) (by exact_mod_cast Nat.pos_of_ne_zero hn), Real.rpow_natCast]
  exact_mod_cast Iff.rfl

theorem prime_count_small :
    Tendsto (fun x : ℝ => (Nat.primeCounting ⌊x⌋₊:ℝ)/x) atTop (nhds 0) := by
  have h := Chebyshev.eventually_primeCounting_le (show (0:ℝ)<1 by norm_num)
  apply squeeze_zero'
  · filter_upwards [eventually_gt_atTop (1:ℝ)] with x hx
    exact div_nonneg (by positivity) (by linarith)
  · filter_upwards [h,eventually_gt_atTop (1:ℝ)] with x big hx
    have posx : 0<x := by linarith
    calc _ ≤ ((log 4+1)*x/log x)/x := div_le_div_of_nonneg_right big posx.le
         _ = (log 4+1)/log x := by field_simp
  · exact tendsto_const_nhds.div_atTop tendsto_log_atTop

end CodeWhale44.Dyadic396

namespace CodeWhale44.Dyadic396
open Finset Nat

def band (a b : ℕ) := (Ioc a b).filter Nat.Prime
noncomputable def harmonicThrough (n : ℕ) := ∑p∈band 0 n,(1:ℝ)/p
noncomputable def model (X a b c U : ℕ) : ℝ :=
    (X:ℝ)/2 * (harmonicThrough b-harmonicThrough a) + X*(harmonicThrough U-harmonicThrough c)
noncomputable def roundCost (B U : ℕ) : ℝ :=
    5*(B:ℝ)*(Nat.primeCounting B)+2*(Nat.primeCounting U)

private theorem sum_join (f : ℕ→ℝ) {a b c : ℕ} (ab : a≤b) (bc : b≤c) :
    (∑p∈band a b,f p) + (∑p∈band b c,f p) = ∑p∈band a c,f p := by
  simp only [band,sum_filter]
  exact sum_Ioc_consecutive _ ab bc

private theorem harm_band {a b : ℕ} (hab : a≤b) :
    (∑p∈band a b,(1:ℝ)/p) = harmonicThrough b-harmonicThrough a := by
  have h:=sum_join (fun p=>(1:ℝ)/p) (Nat.zero_le a) hab
  unfold harmonicThrough
  linarith

private theorem band_card (a b : ℕ) : (band a b).card≤Nat.primeCounting b := by
  rw [←Nat.primesLE_card_eq_primeCounting]
  apply card_le_card
  intro p hp
  obtain ⟨iv,pp⟩ := mem_filter.mp hp
  exact Nat.mem_primesLE.mpr ⟨(mem_Ioc.mp iv).2,pp⟩

private theorem sum_half {a b X : ℕ} (ab : a≤b) :
    (∑p∈band a b, (X:ℝ)/(2*p))=(X:ℝ)/2*(harmonicThrough b-harmonicThrough a) := by
  rw [←harm_band ab,mul_sum]
  apply sum_congr rfl
  intro p _
  ring

private theorem sum_full {a b X : ℕ} (ab : a≤b) :
    (∑p∈band a b,(X:ℝ)/p)=(X:ℝ)*(harmonicThrough b-harmonicThrough a) := by
  rw [←harm_band ab,mul_sum]
  apply sum_congr rfl
  intro p _
  ring

private theorem low_sum {X a b : ℕ} {f : ℕ→ℝ} (ab : a≤b)
    (upper : ∀p∈band a b,f p≤(X:ℝ)/(2*p)+5*b) :
    (∑p∈band a b,f p) ≤ (X:ℝ)/2*(harmonicThrough b-harmonicThrough a)+5*b*(Nat.primeCounting b) := by
  have t:=sum_le_sum upper
  rw [sum_add_distrib,sum_half ab,sum_const,nsmul_eq_mul] at t
  have card : ((band a b).card:ℝ)≤Nat.primeCounting b := by exact_mod_cast band_card a b
  nlinarith only [t,mul_le_mul_of_nonneg_right card (show (0:ℝ)≤5*b by positivity)]

private theorem high_sum {X a b : ℕ} {f : ℕ→ℝ} (ab : a≤b)
    (upper : ∀p∈band a b,f p≤(X:ℝ)/p+2) :
    (∑p∈band a b,f p) ≤ (X:ℝ)*(harmonicThrough b-harmonicThrough a)+2*(Nat.primeCounting b) := by
  have t:=sum_le_sum upper
  rw [sum_add_distrib,sum_full ab,sum_const,nsmul_eq_mul] at t
  have card : ((band a b).card:ℝ)≤Nat.primeCounting b := by exact_mod_cast band_card a b
  linarith

private theorem sum_from_start (X : ℕ) :
    (standardFirst X:ℝ)=∑p∈band 0 (2*X),(hits p X:ℝ) := by
  rw [standard_swap,Nat.cast_sum]
  rfl

private theorem low_error {p X : ℕ} (hp : p.Prime) (big : 2<p) (cube : X<p^3) :
    |(countLow p X:ℝ)-(X:ℝ)/(2*p)|≤5*p := by
  obtain ⟨h,shape⟩:=hp.odd_of_ne_two big.ne'
  exact low_approx shape cube

/-- For arbitrary thresholds above which p³>X or p²>X, majorize each prime incidence. -/
theorem upper_model {X a b : ℕ} (ab : a≤b) (bU : b≤2*X) (two : 2≤a)
    (cut : ∀p≤a,p^3≤X) (cube : ∀p>a,X<p^3) :
    (standardFirst X:ℝ) ≤ model X a b b (2*X)+roundCost b (2*X) := by
  let f (p : ℕ) := (hits p X:ℝ)
  have first_half : (∑p∈band a b,f p) ≤ _ := low_sum (X:=X) ab (by
    intro p hp
    obtain ⟨hb,pp⟩:=mem_filter.mp hp
    obtain ⟨pa,pb⟩:=mem_Ioc.mp hb
    have one := (abs_le.mp (low_error pp (two.trans_lt pa) (cube p pa))).2
    have hit : (hits p X:ℝ)≤countLow p X := by exact_mod_cast hits_le_low pp X
    have sz : (p:ℝ)≤b := by exact_mod_cast pb
    dsimp [f]; linarith)
  have second : (∑p∈band b (2*X),f p) ≤ _ := high_sum (X:=X) bU (by
    intro p hp
    have pp:=(mem_filter.mp hp).2
    have bound:=(abs_le.mp (all_approx pp.pos X)).2
    have hit : (hits p X:ℝ)≤countAll p X := by exact_mod_cast hits_le_all pp X
    dsimp [f]; linarith)
  have empty : (∑p∈band 0 a,f p)=0 := sum_eq_zero fun p hp=>by
    dsimp [f]
    rw [hits_zero (cut p (mem_Ioc.mp (mem_filter.mp hp).1).2),Nat.cast_zero]
  rw [sum_from_start]
  change (∑p∈band 0 (2*X),f p)≤_
  rw [←sum_join f (Nat.zero_le b) bU,←sum_join f (Nat.zero_le a) ab,empty]
  unfold model roundCost
  linarith

/-- A lower bracket keeps the complete middle-prime periods and the guaranteed large-prime factors. -/
theorem lower_model {X a b c : ℕ} (ab : a≤b) (bc : b≤c) (cU : c≤2*X) (cut : 34≤a)
    (cube : ∀p>a,4*X<p^3) (square : ∀p>c,4*X<p^2) :
    model X a b c (2*X)-roundCost b (2*X) ≤ (standardFirst X:ℝ) := by
  let f (p : ℕ):ℝ:=hits p X
  have first_each (p) (hp : p∈band a b) : (X:ℝ)/(2*p)-5*b ≤ f p := by
    obtain ⟨mem,pp⟩:=mem_filter.mp hp
    obtain ⟨pa,pb⟩:=mem_Ioc.mp mem
    have cub:=cube p pa
    have big:=cut.trans_lt pa
    have er:=(abs_le.mp (low_error pp (by omega) (by omega : X<p^3))).1
    have sz : (p:ℝ)≤b := by exact_mod_cast pb
    dsimp [f]; rw [hits_middle pp big cub]; linarith
  have second_each (p) (hp : p∈band c (2*X)) : (X:ℝ)/p-2≤f p := by
    obtain ⟨mem,pp⟩:=mem_filter.mp hp
    have pc:=(mem_Ioc.mp mem).1
    have er:=(abs_le.mp (all_approx pp.pos X)).1
    dsimp [f]; rw [hits_upper pp ((cut.trans (ab.trans bc)).trans_lt pc) (square p pc)]; linarith
  have one:=sum_le_sum first_each
  have two:=sum_le_sum second_each
  rw [sum_sub_distrib,sum_half ab,sum_const,nsmul_eq_mul] at one
  rw [sum_sub_distrib,sum_full cU,sum_const,nsmul_eq_mul] at two
  have onecard : ((band a b).card:ℝ)≤Nat.primeCounting b := by exact_mod_cast band_card a b
  have twocard : ((band c (2*X)).card:ℝ)≤Nat.primeCounting (2*X) := by exact_mod_cast band_card c (2*X)
  have non (s t : ℕ) : 0≤∑p∈band s t,f p := sum_nonneg fun p _ => Nat.cast_nonneg _
  rw [sum_from_start]
  change _ ≤ ∑p∈band 0 (2*X),f p
  rw [←sum_join f (Nat.zero_le c) cU,←sum_join f (Nat.zero_le b) bc,←sum_join f (Nat.zero_le a) ab]
  unfold model roundCost
  nlinarith only [one,two,mul_le_mul_of_nonneg_right onecard (show (0:ℝ)≤5*b by positivity),
    twocard,non 0 a,non b c]

end CodeWhale44.Dyadic396

namespace CodeWhale44.Dyadic396
open Finset Filter Topology Real

private theorem through_root (n A X : ℕ) (hn : n≠0) :
    harmonicThrough (Nat.nthRoot n (A*X))=primeSum (((A:ℝ)*(X:ℝ))^((n:ℝ)⁻¹)) := by
  unfold harmonicThrough band primeSum
  rw [root_floor n (A*X) hn]
  push_cast
  rfl

noncomputable def modelAt (A C X : ℕ) :=
  model X (Nat.nthRoot 3 (A*X)) (Nat.nthRoot 2 X) (Nat.nthRoot 2 (C*X)) (2*X)

theorem model_limit {A C : ℕ} (pa : 0<A) (pc : 0<C) :
    Tendsto (fun X : ℕ => modelAt A C X / X) atTop
      (nhds (log (3/2)/2+log 2)) := by
  have l:= (varied_band (a:=((3:ℝ)⁻¹)) (b:=((2:ℝ)⁻¹)) (C:=1) (D:=(A:ℝ))
    (by norm_num) (by norm_num) (by norm_num) (by exact_mod_cast pa)).comp tendsto_natCast_atTop_atTop
  have r:= (varied_band (a:=((2:ℝ)⁻¹)) (b:=1) (C:=2) (D:=(C:ℝ))
    (by norm_num) (by norm_num) (by norm_num) (by exact_mod_cast pc)).comp tendsto_natCast_atTop_atTop
  have comb:=(l.div_const 2).add r
  norm_num [Function.comp_def] at comb
  apply comb.congr'
  filter_upwards [eventually_gt_atTop (0:ℕ)] with X hx
  unfold modelAt model
  rw [through_root 3 A _ (by decide), through_root 2 C _ (by decide),
    show harmonicThrough (Nat.nthRoot 2 X)=primeSum ((X:ℝ)^((2:ℝ)⁻¹)) by simpa using through_root 2 1 X (by decide),
    show harmonicThrough (2*X)=primeSum (2*(X:ℝ)) by simpa using through_root 1 2 X (by decide)]
  field_simp
  norm_num

private theorem sqrt_floor (X : ℕ) : Nat.nthRoot 2 X=⌊√(X:ℝ)⌋₊ := by
  rw [root_floor 2 X (by decide),sqrt_eq_rpow]
  norm_num

theorem cost_limit :
    Tendsto (fun X : ℕ => roundCost (Nat.nthRoot 2 X) (2*X) / X) atTop (nhds 0) := by
  let z (X : ℕ) := (X:ℝ)
  have tz : Tendsto z atTop atTop := tendsto_natCast_atTop_atTop
  have small := prime_count_small.comp (Real.tendsto_sqrt_atTop.comp tz)
  have large := prime_count_small.comp (tz.const_mul_atTop (show (0:ℝ)<2 by norm_num))
  have lim:=(small.const_mul 5).add (large.const_mul 4)
  simp only [mul_zero,add_zero,Function.comp_def] at lim
  apply squeeze_zero' _ _ lim
  · filter_upwards with X
    unfold roundCost
    positivity
  · filter_upwards [eventually_gt_atTop (0:ℕ)] with X hx
    have xp : 0 < (X:ℝ) := by exact_mod_cast hx
    have sp:=sqrt_pos.mpr xp
    have sq:=Real.sq_sqrt xp.le
    have floor : (⌊√(X:ℝ)⌋₊:ℝ)≤√(X:ℝ) := Nat.floor_le sp.le
    dsimp [z]
    rw [show ⌊2*(X:ℝ)⌋₊=2*X by exact_mod_cast Nat.floor_natCast (2*X)]
    unfold roundCost
    rw [sqrt_floor]
    apply (div_le_iff₀ xp).2
    calc _ ≤ 5*√(X:ℝ)*(Nat.primeCounting ⌊√(X:ℝ)⌋₊)+2*(Nat.primeCounting (2*X)) := by gcongr
         _ = _ := by field_simp; nlinarith

private theorem root_order (X : ℕ) (large : 34^3≤X) :
    34≤Nat.nthRoot 3 X ∧ 34≤Nat.nthRoot 3 (4*X) ∧ Nat.nthRoot 3 X≤Nat.nthRoot 2 X ∧
    Nat.nthRoot 3 (4*X)≤Nat.nthRoot 2 X ∧ Nat.nthRoot 2 X≤Nat.nthRoot 2 (4*X) ∧ Nat.nthRoot 2 (4*X)≤2*X := by
  have low : 34≤Nat.nthRoot 3 X := (Nat.le_nthRoot_iff (by decide)).2 large
  have low4 : 34≤Nat.nthRoot 3 (4*X) := (Nat.le_nthRoot_iff (by decide)).2 (by omega)
  have cmp : Nat.nthRoot 3 X≤Nat.nthRoot 3 (4*X) := (Nat.le_nthRoot_iff (by decide)).2
    ((Nat.pow_nthRoot_le (n:=3) (a:=X) (Or.inl (by decide))).trans (by omega))
  have mid : Nat.nthRoot 3 (4*X)≤Nat.nthRoot 2 X := by
    rw [Nat.le_nthRoot_iff (by decide)]
    let t:=Nat.nthRoot 3 (4*X)
    have cub : t^3≤4*X := Nat.pow_nthRoot_le (Or.inl (by decide))
    have tlo : 4≤t := by dsimp [t]; omega
    change t^2≤X
    nlinarith only [Nat.mul_le_mul_right (t^2) tlo,cub]
  have high : Nat.nthRoot 2 X≤Nat.nthRoot 2 (4*X) := (Nat.le_nthRoot_iff (by decide)).2
    ((Nat.pow_nthRoot_le (n:=2) (a:=X) (Or.inl (by decide))).trans (by omega))
  refine ⟨low,low4,cmp.trans mid,mid,high,?_⟩
  by_contra! too
  have sz : 4*X < (2*X+1)^2 := by nlinarith
  have sq:=Nat.pow_nthRoot_le (n:=2) (a:=4*X) (Or.inl (by decide))
  have := Nat.pow_le_pow_left (show 2*X+1≤Nat.nthRoot 2 (4*X) by omega) 2
  omega

theorem standard_first_limit :
    Tendsto (fun X : ℕ => (standardFirst X:ℝ)/X) atTop (nhds (log (3/2)/2+log 2)) := by
  have upper:=(model_limit (A:=1) (C:=1) (by decide) (by decide)).add cost_limit
  have lower:=(model_limit (A:=4) (C:=4) (by decide) (by decide)).sub cost_limit
  simp only [add_zero,sub_zero] at upper lower
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' lower upper
  · filter_upwards [eventually_ge_atTop (34^3:ℕ)] with X hx
    obtain ⟨_,cut,_,ab,bc,cU⟩:=root_order X hx
    have l:=lower_model ab bc cU cut (fun p hp => (Nat.nthRoot_lt_iff (by decide)).1 hp)
      (fun p hp => (Nat.nthRoot_lt_iff (by decide)).1 hp)
    dsimp [modelAt]
    rw [←sub_div]
    exact div_le_div_of_nonneg_right l (by positivity)
  · filter_upwards [eventually_ge_atTop (34^3:ℕ)] with X hx
    obtain ⟨cut,_,ab,_,bc,cU⟩:=root_order X hx
    have u:=upper_model ab (bc.trans cU) (by omega) (fun p hp => (Nat.le_nthRoot_iff (by decide)).1 hp)
      (fun p hp => (Nat.nthRoot_lt_iff (by decide)).1 hp)
    dsimp [modelAt]
    simp only [one_mul,←add_div]
    exact div_le_div_of_nonneg_right u (by positivity)

end CodeWhale44.Dyadic396

namespace CodeWhale44.Dyadic396
open Finset Real Filter Topology

end CodeWhale44.Dyadic396
end

section
namespace CodeWhale44.Dyadic396
open Finset Nat
/-- In an ordered prime pair n=pqr, the two conditions are linear rotations in the free cofactor r. -/
theorem pair_cofactor {p q r : ℕ} (hp : p.Prime) (hq : q.Prime) (hr : 0 < r)
    (lp : 34 < p) (lq : 34 < q) (cp : 2*(p*q*r) < p^3) (cq : 2*(p*q*r) < q^3) :
    p∈obstructions (p*q*r) ∧ q∈obstructions (p*q*r) ↔
      2*((r*q)%p)<p ∧ 2*((r*p)%q)<q := by
  have nz : p*q*r ≠ 0 := (Nat.mul_pos (Nat.mul_pos hp.pos hq.pos) hr).ne'
  have pd : p∣p*q*r := (dvd_mul_right p q).trans (dvd_mul_right _ _)
  have qd : q∣p*q*r := (dvd_mul_left q p).trans (dvd_mul_right _ _)
  have v₁ : p*q*r/p=r*q := by rw [mul_assoc,Nat.mul_div_cancel_left _ hp.pos,mul_comm]
  have v₂ : p*q*r/q=r*p := by rw [mul_comm p q,mul_assoc,Nat.mul_div_cancel_left _ hq.pos,mul_comm]
  simp [obstructions, Nat.mem_primeFactors, hp, hq, nz, pd, qd, lp,lq,cp,cq,v₁,v₂]

end CodeWhale44.Dyadic396
end

section
/- Moving prime-pair rows in a dyadic interval. The finite floor errors are negligible
even on nonrectangular windows cut out by p*q ≤ 2X. -/
namespace CodeWhale44.Dyadic396
open Finset Real Filter Topology

private theorem row_card {T : Finset ℕ} {Y : ℝ}
    (h : ∀q∈T, q.Prime ∧ (q:ℝ)≤Y) : T.card ≤ Nat.primeCounting ⌊Y⌋₊ := by
  rw [←Nat.primesLE_card_eq_primeCounting]
  apply card_le_card
  intro q hq
  obtain ⟨pp,ub⟩:=h q hq
  exact Nat.mem_primesLE.mpr ⟨Nat.le_floor ub,pp⟩

theorem pair_rows_small (P : ℕ → Finset ℕ) (Q : ℕ → ℕ → Finset ℕ) (R : ℕ → ℝ) {A : ℝ}
    (hA : 0<A) (limR : Tendsto R atTop atTop)
    (mass : ∀ᶠ X in atTop, (∑p∈P X, (1:ℝ)/p) ≤ A)
    (scale : ∀ᶠ X in atTop, ∀p∈P X, 0<p ∧ R X≤2*(X:ℝ)/p)
    (prime : ∀ᶠ X in atTop, ∀p∈P X, ∀q∈Q X p, q.Prime ∧ (q:ℝ)≤2*(X:ℝ)/p) :
    Tendsto (fun X : ℕ => (∑p∈P X, ((Q X p).card:ℝ))/(X:ℝ)) atTop (nhds 0) := by
  rw [Metric.tendsto_nhds]
  intro ε pos
  have small := (Metric.tendsto_nhds.mp prime_count_small) (ε/(4*A)) (by positivity)
  obtain ⟨M,hM⟩:=eventually_atTop.1 small
  filter_upwards [mass,scale,prime,limR.eventually (eventually_ge_atTop M),eventually_gt_atTop (0:ℕ)]
    with X hmass hscale hprime hR hX
  have xp : 0<(X:ℝ) := by exact_mod_cast hX
  have each (p) (hp : p∈P X) : ((Q X p).card:ℝ) ≤ (ε/(4*A)*(2*(X:ℝ)))*(1/p) := by
    obtain ⟨pp,ub⟩:=hscale p hp
    have ppos : 0<(p:ℝ) := by exact_mod_cast pp
    let Y : ℝ := 2*(X:ℝ)/p
    have yp : 0<Y := by dsimp [Y]; positivity
    have h := hM Y (hR.trans ub)
    rw [Real.dist_eq,sub_zero,abs_of_nonneg (div_nonneg (by positivity) yp.le),div_lt_iff₀ yp] at h
    have c₀ : (Q X p).card ≤ Nat.primeCounting ⌊Y⌋₊ := row_card (Y:=Y) (hprime p hp)
    have c : ((Q X p).card:ℝ) ≤ Nat.primeCounting ⌊Y⌋₊ := by exact_mod_cast c₀
    calc _ ≤ (ε/(4*A))*Y := c.trans h.le
         _ = _ := by dsimp [Y]; ring
  have approx := sum_le_sum each
  rw [←mul_sum] at approx
  rw [Real.dist_eq,sub_zero,abs_of_nonneg (div_nonneg (sum_nonneg fun p _=>by positivity) xp.le),div_lt_iff₀ xp]
  calc _ ≤ _ := approx
       _ ≤ (ε/(4*A)*(2*(X:ℝ)))*A := by gcongr
       _ < _ := by field_simp; nlinarith [mul_pos pos xp, mul_pos (mul_pos pos xp) hA]

/-- For any window of prime divisors, every pair contributes one floor error at each endpoint. -/
theorem pair_floor_bound (X : ℕ) (P : Finset ℕ) (Q : ℕ → Finset ℕ)
    (hp : ∀p∈P, 0<p) (hq : ∀p∈P, ∀q∈Q p,0<q) :
    |(∑p∈P, ∑q∈Q p, (countAll (p*q) X:ℝ)) -
      (X:ℝ)*(∑p∈P, ∑q∈Q p, (1:ℝ)/(p*q))| ≤
      2*(∑p∈P, ((Q p).card:ℝ)) := by
  rw [mul_sum,←sum_sub_distrib,mul_sum]
  calc _ ≤ ∑p∈P, |(∑q∈Q p, (countAll (p*q) X:ℝ)) - (X:ℝ)*(∑q∈Q p, (1:ℝ)/(p*q))| :=
          abs_sum_le_sum_abs _ _
       _ ≤ _ := sum_le_sum (fun p mp=>by
         rw [mul_sum,←sum_sub_distrib]
         calc _ ≤ ∑q∈Q p, |(countAll (p*q) X:ℝ)-(X:ℝ)*(1/(p*q))| := abs_sum_le_sum_abs _ _
              _ ≤ ∑_q∈Q p,2 := sum_le_sum (fun q mq=>by
                simpa only [Nat.cast_mul,mul_one_div] using all_approx (Nat.mul_pos (hp p mp) (hq p mp q mq)) X)
              _ = _ := by simp [mul_comm])

end CodeWhale44.Dyadic396
end

section
/- Macroscopic prime-exponent rectangles for the unmarked two-prime measure. -/
namespace CodeWhale44.Dyadic396
open Finset Filter Topology Real

noncomputable def powerBand (a b : ℝ) (X : ℕ) :=
  band ⌊(X:ℝ)^a⌋₊ ⌊(X:ℝ)^b⌋₊

noncomputable def bandMass (a b : ℝ) (X : ℕ) :=
  ∑p∈powerBand a b X,(1:ℝ)/p

theorem bandMass_limit {a b : ℝ} (ha : 0<a) (hab : a≤b) :
    Tendsto (bandMass a b) atTop (nhds (log (b/a))) := by
  apply ((prime_band ha (ha.trans_le hab)).comp tendsto_natCast_atTop_atTop).congr'
  filter_upwards [eventually_ge_atTop (1:ℕ)] with X hx
  have x1 : 1≤(X:ℝ) := by exact_mod_cast hx
  have le : ⌊(X:ℝ)^a⌋₊ ≤ ⌊(X:ℝ)^b⌋₊ := Nat.floor_mono (Real.rpow_le_rpow_of_exponent_le x1 hab)
  simp only [Function.comp_apply,primeSum,bandMass,powerBand,band,sum_filter]
  have id := sum_Ioc_consecutive (fun p:ℕ=>if p.Prime then (1:ℝ)/p else 0) (Nat.zero_le _) le
  linarith

theorem powerBand_floor_negligible {a b : ℝ} (ha : 0<a) (hab : a≤b) (hb : b<1)
    (Q : ℕ→ℕ→Finset ℕ)
    (hQ : ∀ᶠ X in atTop, ∀p∈powerBand a b X, ∀q∈Q X p, q.Prime ∧ (q:ℝ)≤2*(X:ℝ)/p) :
    Tendsto (fun X:ℕ => (∑p∈powerBand a b X, ∑q∈Q X p, (countAll (p*q) X:ℝ)) / X -
      (∑p∈powerBand a b X, ∑q∈Q X p, (1:ℝ)/(p*q))) atTop (nhds 0) := by
  let A:=max (log (b/a)+1) 1
  have bound := (bandMass_limit ha hab).eventually (eventually_lt_nhds (show log (b/a)<A by
    exact (lt_add_one _).trans_le (le_max_left _ _)))
  have scale : ∀ᶠ X : ℕ in atTop, ∀p∈powerBand a b X, 0<p ∧ (X:ℝ)^(1-b)≤2*(X:ℝ)/p := by
    filter_upwards [eventually_ge_atTop (1:ℕ)] with X hx
    have x1 : 1≤(X:ℝ) := by exact_mod_cast hx
    have xp : 0<(X:ℝ) := by linarith
    intro p hp
    obtain ⟨iv,pp⟩:=mem_filter.mp hp
    have ub : (p:ℝ)≤(X:ℝ)^b := (Nat.le_floor_iff (Real.rpow_nonneg xp.le _)).1 (mem_Ioc.mp iv).2
    refine ⟨pp.pos,(le_div_iff₀ (by exact_mod_cast pp.pos)).2 ?_⟩
    calc (X:ℝ)^(1-b)*p ≤ (X:ℝ)^(1-b)*(X:ℝ)^b := by gcongr
         _ = X := by rw [←Real.rpow_add xp]; norm_num
         _ ≤ _ := by linarith
  have num := pair_rows_small (powerBand a b) Q (fun X=>(X:ℝ)^(1-b))
    (lt_of_lt_of_le zero_lt_one (le_max_right _ _))
    ((tendsto_rpow_atTop (by linarith : 0<1-b)).comp tendsto_natCast_atTop_atTop)
    (bound.mono fun _ h=>h.le) scale hQ
  rw [tendsto_zero_iff_abs_tendsto_zero]
  have two := num.const_mul 2
  rw [mul_zero] at two
  apply squeeze_zero' (Eventually.of_forall fun _=>abs_nonneg _) _ two
  filter_upwards [hQ,scale,eventually_gt_atTop (0:ℕ)] with X qs ps hx
  have xp : 0<(X:ℝ) := by exact_mod_cast hx
  have floor:=pair_floor_bound X _ (Q X) (fun p hp => (ps p hp).1) (fun p hp q hq => (qs p hp q hq).1.pos)
  have eq (U V : ℝ) : |U/X - V| = |U-X*V|/X := by
    rw [←show |(U-X*V)/(X:ℝ)|=|U-X*V|/X by rw [abs_div,abs_of_pos xp]]
    congr 1
    field_simp
  rw [eq]
  calc _ ≤ _ := div_le_div_of_nonneg_right floor xp.le
       _ = _ := by ring

noncomputable def rawRectangle (a b c d : ℝ) (X : ℕ) : ℝ :=
  ∑p∈powerBand a b X, ∑q∈powerBand c d X, (countAll (p*q) X:ℝ)

theorem rawRectangle_limit {a b c d : ℝ} (ha : 0<a) (ab : a≤b) (hc : 0<c) (cd : c≤d) (ceiling : b+d≤1) :
    Tendsto (fun X:ℕ=>rawRectangle a b c d X / X) atTop (nhds (log (b/a)*log (d/c))) := by
  have Q : ∀ᶠ X : ℕ in atTop, ∀p∈powerBand a b X, ∀q∈powerBand c d X, q.Prime ∧ (q:ℝ)≤2*(X:ℝ)/p := by
    filter_upwards [eventually_ge_atTop (1:ℕ)] with X hx
    have x1 : 1≤(X:ℝ) := by exact_mod_cast hx
    have xp : 0<(X:ℝ) := by linarith
    intro p mp q mq
    obtain ⟨ipc,pc⟩:=mem_filter.mp mp
    obtain ⟨iqc,qc⟩:=mem_filter.mp mq
    have pu : (p:ℝ)≤(X:ℝ)^b := (Nat.le_floor_iff (Real.rpow_nonneg xp.le _)).1 (mem_Ioc.mp ipc).2
    have qu : (q:ℝ)≤(X:ℝ)^d := (Nat.le_floor_iff (Real.rpow_nonneg xp.le _)).1 (mem_Ioc.mp iqc).2
    refine ⟨qc,(le_div_iff₀ (by exact_mod_cast pc.pos)).2 ?_⟩
    calc (q:ℝ)*p ≤ (X:ℝ)^d*(X:ℝ)^b := by gcongr
         _ = (X:ℝ)^(b+d) := by rw [add_comm,Real.rpow_add xp]
         _ ≤ (X:ℝ)^((1:ℝ)) := Real.rpow_le_rpow_of_exponent_le x1 ceiling
         _ ≤ _ := by rw [Real.rpow_one]; linarith
  have err:=powerBand_floor_negligible ha ab (by linarith) (fun X _ => powerBand c d X) Q
  have harm:=(bandMass_limit ha ab).mul (bandMass_limit hc cd)
  have lim:=err.add harm
  rw [zero_add] at lim
  apply lim.congr
  intro X
  dsimp [rawRectangle,bandMass]
  rw [sum_mul]
  simp only [mul_sum,div_mul_div_comm,one_mul,sub_add_cancel]

end CodeWhale44.Dyadic396
end

section
/- Uniform control of harmonic prime mass in thin, moving exponent windows. -/
namespace CodeWhale44.Dyadic396
open Finset Filter Topology Real

end CodeWhale44.Dyadic396
end

section
/- Finite rectangle approximations for convergence of the unordered pair count. -/
namespace CodeWhale44.Dyadic396
open Finset Filter Topology Real

end CodeWhale44.Dyadic396
end

section
/- Ordered pairs of distinct witness primes in the registered padding convention. -/
namespace CodeWhale44.Dyadic396
open Finset Filter Topology Real

def pairWeight (m : ℕ) := (obstructions m).card.choose 2
def standardPairs (X : ℕ) := ∑m∈between X,pairWeight m
def pairHits (p q X : ℕ) :=
  ((between X).filter fun m => p<q ∧ p∈obstructions m ∧ q∈obstructions m).card

private theorem choose_order (S : Finset ℕ) :
    (∑p∈S,∑q∈S, if p<q then 1 else 0) = S.card.choose 2 := by
  induction S using Finset.induction_on_max with
  | empty => simp
  | insert a S top ih =>
    have fresh : a∉S := fun ha => (lt_irrefl a) (top a ha)
    have none : (∑q∈S, if a<q then (1:ℕ) else 0) = 0 :=
      sum_eq_zero (fun q mq => if_neg (not_lt.mpr (top q mq).le))
    have addOne (p : ℕ) (hp : p∈S) :
        (∑q∈insert a S, if p<q then (1:ℕ) else 0) =
          1 + ∑q∈S, if p<q then 1 else 0 := by rw [sum_insert fresh,if_pos (top p hp)]
    rw [sum_insert fresh, sum_insert fresh, if_neg (lt_irrefl a), none, zero_add, zero_add,
      sum_congr rfl addOne, sum_add_distrib, ih, card_insert_of_notMem fresh]
    simp [Nat.choose_succ_succ]

theorem standard_pairs_sum (X : ℕ) :
    standardPairs X = ∑p∈primesThrough (2*X),∑q∈primesThrough (2*X),pairHits p q X := by
  classical
  let T := primesThrough (2*X)
  unfold standardPairs pairHits
  simp only [Finset.card_filter]
  rw [show (∑p∈T,∑q∈T,∑m∈between X,
      if p<q ∧ p∈obstructions m ∧ q∈obstructions m then (1:ℕ) else 0) =
      ∑m∈between X,∑p∈T,∑q∈T,if p<q ∧ p∈obstructions m ∧ q∈obstructions m then 1 else 0 by
    rw [sum_comm (s:=between X) (t:=T)]
    apply sum_congr rfl
    intro p _
    rw [sum_comm]]
  apply sum_congr rfl
  intro m hm
  have sub : obstructions m ⊆ T := by
    intro p hp
    obtain ⟨prime,divides,nz⟩ := Nat.mem_primeFactors.mp (mem_filter.mp hp).1
    exact mem_filter.mpr ⟨mem_Ioc.mpr ⟨prime.pos,(Nat.le_of_dvd (Nat.pos_of_ne_zero nz) divides).trans
      (mem_Ioc.mp (show m∈Ioc X (2*X) from hm)).2⟩,prime⟩
  let S := obstructions m
  have same : T.filter (·∈S) = S := by ext p; simp only [mem_filter,and_iff_right_iff_imp]; exact fun h=>sub h
  change S.card.choose 2 = ∑p∈T,∑q∈T,if p<q ∧ p∈S ∧ q∈S then 1 else 0
  rw [←choose_order S]
  calc (∑p∈S,∑q∈S, if p<q then (1:ℕ) else 0) =
       ∑p∈T.filter (·∈S),∑q∈T.filter (·∈S), if p<q then 1 else 0 := by rw [same]
       _ = _ := by
         simp only [sum_filter]
         apply sum_congr rfl
         intro p _
         by_cases hp : p∈S
         · simp only [hp,if_true,true_and]
           apply sum_congr rfl
           intro q _
           split_ifs <;> simp_all
         · simp [hp]

end CodeWhale44.Dyadic396
end

section
/- Compact exponent support for the marked prime pairs and exact cofactor rows. -/
namespace CodeWhale44.Dyadic396
open Finset Filter Topology Real

private theorem product_dvd_of_hits {m p q : ℕ} (pq : p<q)
    (hp : p∈obstructions m) (hq : q∈obstructions m) : p*q ∣ m := by
  obtain ⟨pp,dp,_⟩ := Nat.mem_primeFactors.mp (mem_filter.mp hp).1
  obtain ⟨qp,dq,_⟩ := Nat.mem_primeFactors.mp (mem_filter.mp hq).1
  exact ((Nat.coprime_primes pp qp).2 pq.ne).mul_dvd_of_dvd_of_dvd dp dq

theorem pairHits_cofactors {p q X : ℕ} (hp : p.Prime) (hq : q.Prime)
    (pq : p<q) (cut : 34<p) (cp : 4*X<p^3) (cq : 4*X<q^3) :
    pairHits p q X = ((Ioc (X/(p*q)) (2*X/(p*q))).filter
      fun r => 2*((r*q)%p)<p ∧ 2*((r*p)%q)<q).card := by
  let f := fun r : ℕ => 2*((r*q)%p)<p ∧ 2*((r*p)%q)<q
  have hpos := Nat.mul_pos hp.pos hq.pos
  have eq : ((between X).filter fun m=> p<q ∧ p∈obstructions m ∧ q∈obstructions m) =
      (between X).filter (fun m => p*q∣m ∧ f (m/(p*q))) := by
    apply filter_congr
    intro m mem
    have mbox := mem_Ioc.mp (show m∈between X from mem)
    by_cases hd : p*q∣m
    · obtain ⟨r,rfl⟩ := hd
      have rp : 0<r := by by_contra! bad; simp [Nat.eq_zero_of_le_zero bad] at mbox
      have rem := pair_cofactor (r:=r) hp hq rp cut (cut.trans pq) (by omega) (by omega)
      simp only [pq,true_and,dvd_mul_right,Nat.mul_div_cancel_left _ hpos]
      exact rem
    · simp only [hd,false_and,iff_false]
      rintro ⟨_,op,oq⟩
      exact hd (product_dvd_of_hits pq op oq)
  unfold pairHits
  rw [eq,quot_count hpos X f]

end CodeWhale44.Dyadic396
end

section
/- Positive marked rows can be trimmed to interior grid rectangles at cost O(mesh). -/
namespace CodeWhale44.Dyadic396
open Finset Filter Topology Real

end CodeWhale44.Dyadic396
end

section
/- Passing from separated marked rectangles to the exact registered pair limit. -/
namespace CodeWhale44.Dyadic396
open Finset Filter Topology Real
open scoped Classical

end CodeWhale44.Dyadic396
end

section
/- Away from a coefficient-dependent bounded interval the cofactor phase has a uniform slope. -/
namespace CodeWhale44.Dyadic396
open Finset

theorem slope_gap {h k j a b δ : ℝ} (pa : 0<a) (ab : a≤b) (hh : 1≤|h|)
    (small : 2*|k|≤a*b) (ra : |h*a+k/a-j|≤δ) (rb : |h*b+k/b-j|≤δ) :
    b-a≤4*δ := by
  have pb:=pa.trans_le ab
  have m : |k/(a*b)|≤1/2 := by
    rw [abs_div, abs_of_pos (mul_pos pa pb),div_le_iff₀ (mul_pos pa pb)]
    linarith
  have slope : 1/2≤|h-k/(a*b)| := by
    have id : h=(h-k/(a*b)) + k/(a*b) := by ring
    have tr := abs_add_le (h-k/(a*b)) (k/(a*b))
    rw [←id] at tr
    linarith
  have ident : (b-a)*(h-k/(a*b))=(h*b+k/b-j)-(h*a+k/a-j) := by
    field_simp
    ring
  have upper : |(b-a)*(h-k/(a*b))|≤2*δ := by
    rw [ident]
    exact (abs_sub _ _).trans (by linarith)
  rw [abs_mul,abs_of_nonneg (sub_nonneg.mpr ab)] at upper
  nlinarith [mul_nonneg (sub_nonneg.mpr ab) (sub_nonneg.mpr slope)]

/-- For one integer level, a well-separated frequency puts the integer q in a single short interval. -/
theorem slope_count (S : Finset ℕ) {P Z h k j δ : ℝ} (pP : 0<P) (pZ : 0<Z) (L : ℕ)
    (hh : 1≤|h|) (far : 2*|k|≤Z^2) (threshold : 4*δ*P < (L:ℝ))
    (in_box : ∀ q∈S, Z≤(q:ℝ)/P ∧ |h*((q:ℝ)/P)+k/((q:ℝ)/P)-j|≤δ) :
    S.card≤L := by
  by_cases yes : S.Nonempty
  · let a:=S.min' yes
    have ma : a∈S:=min'_mem S yes
    obtain ⟨za,ra⟩:=in_box a ma
    suffices S ⊆ Ico a (a+L) by simpa using card_le_card this
    intro b mb
    obtain ⟨zb,rb⟩:=in_box b mb
    have ab:=min'_le S b mb
    have scale : (a:ℝ)/P≤(b:ℝ)/P := by gcongr
    have sm : 2*|k|≤((a:ℝ)/P)*((b:ℝ)/P) := by
      apply far.trans
      rw [pow_two]; gcongr
    have width:=slope_gap (pZ.trans_le za) scale hh sm ra rb
    rw [←sub_div,div_le_iff₀ pP] at width
    have endp : (b:ℝ)<(a:ℝ)+(L:ℝ) := by linarith
    exact mem_Ico.mpr ⟨ab,by exact_mod_cast endp⟩
  · simp [Finset.not_nonempty_iff_eq_empty.mp yes]

end CodeWhale44.Dyadic396
end

section
/- Cofactor character sums for a finite interval. Jordan's inequality gives an
explicit bound in terms of the distance to the closest integer. -/
namespace CodeWhale44.Dyadic396
open Finset Real

noncomputable def unitPhase (t : ℝ) : ℂ := Complex.exp ((t:ℂ)*(2*π*Complex.I))

theorem unitPhase_norm (t : ℝ) : ‖unitPhase t‖ = 1 := by
  simp [unitPhase,Complex.norm_exp,Complex.mul_re,Complex.mul_im]

theorem unitPhase_shift (t : ℝ) (j : ℤ) : unitPhase (t-j) = unitPhase t := by
  unfold unitPhase
  push_cast
  rw [sub_mul,Complex.exp_sub,Complex.exp_int_mul_two_pi_mul_I,div_one]

theorem unitPhase_chord (t : ℝ) : 4*|t-round t| ≤ ‖unitPhase t-1‖ := by
  let u : ℝ := t-round t
  have ua : |u|≤1/2 := abs_sub_round t
  have bound : |π*u|≤π/2 := by rw [abs_mul,abs_of_pos pi_pos]; nlinarith [mul_le_mul_of_nonneg_left ua pi_pos.le]
  have jordan:=Real.mul_abs_le_abs_sin bound
  rw [abs_mul,abs_of_pos pi_pos] at jordan
  have simpl : 2/π*(π*|u|)=2*|u| := by field_simp
  rw [simpl] at jordan
  have arg : (u:ℂ)*(2*π*Complex.I)=Complex.I*((2*π*u:ℝ):ℂ) := by push_cast; ring
  rw [←unitPhase_shift t (round t)]
  change 4*|u|≤‖unitPhase u-1‖
  rw [unitPhase,arg,Complex.norm_exp_I_mul_ofReal_sub_one,Real.norm_eq_abs,abs_mul]
  rw [show (2*π*u)/2=π*u by ring]
  norm_num
  linarith

theorem cofactor_sum_bound {t δ : ℝ} (hδ : 0<δ) (apart : δ≤|t-round t|) {a b : ℕ} (ab : a≤b) :
    ‖∑r∈Ico a b,(unitPhase t)^r‖≤1/(2*δ) := by
  have chord:=unitPhase_chord t
  have nz : unitPhase t≠1 := by intro eq; rw [eq,sub_self,norm_zero] at chord; linarith
  have den : 0<‖unitPhase t-1‖ := norm_pos_iff.mpr (sub_ne_zero.mpr nz)
  rw [geom_sum_Ico nz ab,norm_div,div_le_div_iff₀ den (by positivity)]
  have num:=norm_sub_le ((unitPhase t)^b) ((unitPhase t)^a)
  simp only [norm_pow,unitPhase_norm,one_pow] at num
  calc _ ≤ (1+1)*(2*δ) := by gcongr
       _ ≤ _ := by linarith

end CodeWhale44.Dyadic396
end

section
/- All near-integer levels in a dyadic cofactor-frequency row.
The estimate holds on arbitrary subsets of the integers, so primality of the numerator
is unnecessary for bounding the exceptional pairs. -/
namespace CodeWhale44.Dyadic396
open Finset

theorem dyadic_resonance_row (S : Finset ℕ) {P Q Z h k H δ : ℝ}
    (pP : 0<P) (pq : P≤Q) (z : 1≤Z) (far : 2*|k|≤Z^2)
    (lh : 1≤|h|) (uh : |h|≤H) (uk : |k|≤H) (d : 0≤δ)
    (bounds : ∀q∈S, Z≤(q:ℝ)/P ∧ (q:ℝ)≤2*Q)
    (bad : ∀q∈S, let t:=h*((q:ℝ)/P)+k/((q:ℝ)/P); |t-round t|≤δ) :
    (S.card:ℝ) ≤ (6*H+5)*(4*δ*Q+Q/P) := by
  classical
  let U:=Q/P
  have u : 1≤U := (one_le_div pP).2 pq
  have posH : 0≤H := (abs_nonneg _).trans uh
  let w:=2*H*U+H+1
  have posw : 0≤w := by dsimp [w]; positivity
  let M:=⌈w⌉₊
  let L:=⌊4*δ*P⌋₊+1
  let J:=Icc (-(M:ℤ)) (M:ℤ)
  let t (q : ℕ) := h*((q:ℝ)/P)+k/((q:ℝ)/P)
  have maps : (S:Set ℕ).MapsTo (fun q=>round (t q)) J := by
    intro q hq
    obtain ⟨lo,hi⟩:=bounds q hq
    have ge1:=z.trans lo
    have ps : 0<(q:ℝ)/P := lt_of_lt_of_le zero_lt_one ge1
    have upper : (q:ℝ)/P≤2*U := by dsimp [U]; rw [←mul_div_assoc]; exact div_le_div_of_nonneg_right hi pP.le
    have kk : |k|/((q:ℝ)/P)≤H := by
      apply (div_le_iff₀ ps).2
      exact uk.trans (le_mul_of_one_le_right posH ge1)
    have tt : |t q|≤2*H*U+H := by
      calc _ ≤ |h*((q:ℝ)/P)|+|k/((q:ℝ)/P)| := abs_add_le _ _
           _ ≤ H*(2*U)+H := by
             rw [abs_mul,abs_div k,abs_of_pos ps]
             exact add_le_add (mul_le_mul uh upper ps.le posH) kk
           _ = _ := by ring
    have near := abs_sub_round (t q)
    have rr : |((round (t q):ℤ):ℝ)|≤w := by
      have lower:=(abs_le.mp tt).1
      have higher:=(abs_le.mp tt).2
      obtain ⟨left,right⟩:=abs_le.mp near
      apply abs_le.mpr; dsimp [w]; constructor <;> linarith
    have cut: |((round (t q):ℤ):ℝ)|≤(M:ℝ) := rr.trans (Nat.le_ceil w)
    obtain ⟨lower,higher⟩:=abs_le.mp cut
    exact mem_Icc.mpr ⟨by exact_mod_cast lower,by exact_mod_cast higher⟩
  have each (j : ℤ) : (S.filter fun q=>round (t q)=j).card≤L := by
    apply slope_count (j:=(j:ℝ)) _ pP (by linarith : 0<Z) L lh far
    · simpa [L] using Nat.lt_floor_add_one (4*δ*P)
    · intro q mq
      obtain ⟨m,lvl⟩:=mem_filter.mp mq
      exact ⟨(bounds q m).1,by simpa only [←lvl,t] using bad q m⟩
  have nbound : S.card≤(2*M+1)*L := by
    calc _ = _ := card_eq_sum_card_fiberwise maps
         _ ≤ ∑_j∈J,L := sum_le_sum fun j _=>each j
         _ = _ := by simp [J,Int.card_Icc]; omega
  have rb : (S.card:ℝ)≤(2*(M:ℝ)+1)*(L:ℝ) := by exact_mod_cast nbound
  have maxM : (M:ℝ)≤w+1 := (Nat.ceil_lt_add_one posw).le
  have maxL : (L:ℝ)≤4*δ*P+1 := by
    dsimp [L]; push_cast; gcongr; exact Nat.floor_le (by positivity)
  have width : 2*(M:ℝ)+1≤(6*H+5)*U := by
    dsimp [w] at maxM
    nlinarith only [maxM,u,mul_nonneg posH (sub_nonneg.mpr u)]
  have prod : U*(4*δ*P+1)=4*δ*Q+Q/P := by dsimp [U]; field_simp
  calc _ ≤ _ := rb
       _ ≤ ((6*H+5)*U)*(4*δ*P+1) := by gcongr
       _ = _ := by rw [mul_assoc,prod]

end CodeWhale44.Dyadic396
end

section
/- Character sums over a fixed box of two prime divisors, averaging over the free cofactor. -/
namespace CodeWhale44.Dyadic396
open Finset Real Filter Topology

noncomputable def pairPhase (h k : ℝ) (p q : ℕ) : ℝ :=
  h*((q:ℝ)/p)+k/((q:ℝ)/p)

noncomputable def cofactorChar (h k : ℝ) (X p q : ℕ) : ℂ :=
  ∑r∈Ico (X/(p*q)+1) (2*X/(p*q)+1),(unitPhase (pairPhase h k p q))^r

noncomputable def packet (h k : ℝ) (X : ℕ) (P Q : Finset ℕ) : ℂ :=
  ∑p∈P, ∑q∈Q, cofactorChar h k X p q

theorem cofactor_char_trivial (h k : ℝ) (X p q : ℕ) (pp : 0<p) (pq : 0<q) :
    ‖cofactorChar h k X p q‖≤2*(X:ℝ)/((p:ℝ)*q) := by
  unfold cofactorChar
  calc _ ≤ ∑r∈Ico (X/(p*q)+1) (2*X/(p*q)+1),‖(unitPhase (pairPhase h k p q))^r‖ := norm_sum_le _ _
       _ ≤ ((2*X/(p*q):ℕ):ℝ) := by
         simp only [norm_pow,unitPhase_norm,one_pow,sum_const,nsmul_eq_mul,mul_one,Nat.card_Ico]
         have aux (u v : ℕ) : u+1-(v+1)≤u := by omega
         exact_mod_cast aux (2*X/(p*q)) (X/(p*q))
       _ ≤ _ := by
         apply (le_div_iff₀ (by positivity)).2
         exact_mod_cast Nat.div_mul_le_self (2*X) (p*q)

theorem cofactor_char_apart {h k δ : ℝ} {X p q : ℕ} (d : 0<δ)
    (apart : δ≤|pairPhase h k p q-round (pairPhase h k p q)|) :
    ‖cofactorChar h k X p q‖≤1/(2*δ) :=
  cofactor_sum_bound d apart (Nat.add_le_add_right (Nat.div_le_div_right (show X≤2*X by omega)) 1)

theorem packet_finite_bound (X : ℕ) (P Q : Finset ℕ) {A B F Z h k H δ : ℝ}
    (pa : 0<A) (pb : 0<B) (pz : 1≤Z) (far : 2*|k|≤Z^2)
    (lh : 1≤|h|) (uh : |h|≤H) (uk : |k|≤H) (d : 0<δ)
    (pRange : ∀p∈P,A≤(p:ℝ) ∧ (p:ℝ)≤F)
    (qRange : ∀q∈Q,B≤(q:ℝ) ∧ (q:ℝ)≤2*F)
    (separate : ∀p∈P,∀q∈Q,Z≤(q:ℝ)/p) :
    ‖packet h k X P Q‖ ≤ (P.card:ℝ)*((Q.card:ℝ)/(2*δ) +
        (6*H+5)*(4*δ*F+F/A)*(2*(X:ℝ)/(A*B))) := by
  classical
  have Hpos : 0≤H := (abs_nonneg _).trans uh
  have weight := div_nonneg (show 0≤2*(X:ℝ) by positivity) (mul_pos pa pb).le
  unfold packet
  calc _ ≤ ∑p∈P, ‖∑q∈Q, cofactorChar h k X p q‖ := norm_sum_le _ _
       _ ≤ ∑_p∈P, ((Q.card:ℝ)/(2*δ)+(6*H+5)*(4*δ*F+F/A)*(2*(X:ℝ)/(A*B))) := by
         apply sum_le_sum
         intro p pm
         obtain ⟨lower,upper⟩:=pRange p pm
         have pp:=pa.trans_le lower
         have ppN : 0<p := by exact_mod_cast pp
         let S:=Q.filter fun q => |pairPhase h k p q-round (pairPhase h k p q)|≤δ
         have sQ:S⊆Q:=filter_subset _ _
         have Sbound := dyadic_resonance_row S pp upper pz far lh uh uk d.le
           (fun q mq=>⟨separate p pm q (sQ mq),(qRange q (sQ mq)).2⟩)
           (fun q mq=>(mem_filter.mp mq).2)
         have Fpos:=pp.trans_le upper
         have sBound : (S.card:ℝ)≤(6*H+5)*(4*δ*F+F/A) := by
           apply Sbound.trans
           gcongr
         have eachGood (q) (mq : q∈Q\S) : ‖cofactorChar h k X p q‖≤1/(2*δ) := by
           apply cofactor_char_apart d
           obtain ⟨inQ,out⟩:=mem_sdiff.mp mq
           exact (lt_of_not_ge (fun bad=>out (mem_filter.mpr ⟨inQ,bad⟩))).le
         have eachBad (q) (mq : q∈S) : ‖cofactorChar h k X p q‖≤2*(X:ℝ)/(A*B) := by
           have qLow:=(qRange q (sQ mq)).1
           apply (cofactor_char_trivial h k X p q ppN (by exact_mod_cast pb.trans_le qLow)).trans
           gcongr
         have good := sum_le_sum eachGood
         have bad := sum_le_sum eachBad
         simp only [sum_const,nsmul_eq_mul] at good bad
         have size : ((Q\S).card:ℝ)≤Q.card := by exact_mod_cast card_le_card (show Q\S⊆Q from sdiff_subset)
         calc _ ≤ ∑q∈Q, ‖cofactorChar h k X p q‖ := norm_sum_le _ _
              _ = (∑q∈Q\S, ‖cofactorChar h k X p q‖)+(∑q∈S, ‖cofactorChar h k X p q‖) := (sum_sdiff sQ).symm
              _ ≤ _ := add_le_add (good.trans (by rw [mul_one_div]; gcongr)) (bad.trans (mul_le_mul_of_nonneg_right sBound weight))
       _ = _ := by simp only [sum_const,nsmul_eq_mul]

end CodeWhale44.Dyadic396
end

section
/- Fixed exponent rectangles with q separated from p and pq separated from X.
All exponents can be chosen on one fixed fine mesh before the limit X → ∞. -/
namespace CodeWhale44.Dyadic396
open Finset Filter Real Topology

theorem packet_band_bounds {a b : ℝ} {X p : ℕ} (m : p∈powerBand a b X) :
    (X:ℝ)^a<(p:ℝ) ∧ (p:ℝ)≤(X:ℝ)^b :=
  ⟨Nat.lt_of_floor_lt (mem_Ioc.mp (mem_filter.mp m).1).1,
   (Nat.le_floor_iff (Real.rpow_nonneg (by positivity) _)).1 (mem_Ioc.mp (mem_filter.mp m).1).2⟩

theorem packet_band_size (a b : ℝ) (X : ℕ) : ((powerBand a b X).card:ℝ)≤(X:ℝ)^b := by
  have cap := card_le_card (filter_subset Nat.Prime (Ioc ⌊(X:ℝ)^a⌋₊ ⌊(X:ℝ)^b⌋₊))
  rw [Nat.card_Ioc] at cap
  have := cap.trans (Nat.sub_le _ _)
  exact (show ((powerBand a b X).card:ℝ)≤(⌊(X:ℝ)^b⌋₊:ℝ) by exact_mod_cast this).trans
    (Nat.floor_le (Real.rpow_nonneg (by positivity) _))

theorem packet_separation {a b c d Z : ℝ} (bc : b<c) :
    ∀ᶠ X : ℕ in atTop, ∀p∈powerBand a b X, ∀q∈powerBand c d X, Z≤(q:ℝ)/p := by
  have grow := (tendsto_rpow_atTop (sub_pos.mpr bc)).comp tendsto_natCast_atTop_atTop
  filter_upwards [grow.eventually (eventually_ge_atTop Z),eventually_gt_atTop (0:ℕ)] with X hz hx
  have xp : 0<(X:ℝ) := by exact_mod_cast hx
  intro p mp q mq
  have pp:=packet_band_bounds mp
  have qq:=packet_band_bounds mq
  apply (show Z≤(X:ℝ)^(c-b) from hz).trans
  rw [Real.rpow_sub xp]
  gcongr
  · exact lt_of_lt_of_le (Real.rpow_pos_of_pos xp _) pp.1.le
  · exact qq.1.le
  · exact pp.2

private theorem neg_power_limit {e : ℝ} (he : e<0) :
    Tendsto (fun X:ℕ=>(X:ℝ)^e) atTop (nhds 0) := by
  simpa [Function.comp_def] using (tendsto_rpow_neg_atTop (neg_pos.mpr he)).comp
    (tendsto_natCast_atTop_atTop (R:=ℝ))

private theorem exponent_model {x : ℝ} (xp : 0<x) (a b c d t H : ℝ) :
    x^b*(x^d/(2*x^(-t))+(6*H+5)*(4*x^(-t)*x^d+x^d/x^a)*(2*x/(x^a*x^c)))/x =
    1/2*x^(b+d+t-1)+8*(6*H+5)*x^((b-a)+(d-c)-t)+2*(6*H+5)*x^((b-a)+(d-c)-a) := by
  simp only [Real.rpow_add xp,Real.rpow_sub xp,Real.rpow_neg xp.le,Real.rpow_one]
  field_simp [ne_of_gt (Real.rpow_pos_of_pos xp _)]
  ring

/-- Every joint character whose first frequency is nonzero averages to zero on a
sufficiently fine exponent rectangle in the interior of the product region. -/
theorem packet_limit_first_frequency {a b c d t h k : ℝ}
    (bc : b<c) (cd : c≤d) (lh : 1≤|h|)
    (gap : b+d+t<1) (fine : (b-a)+(d-c)<t) (large : (b-a)+(d-c)<a) :
    Tendsto (fun X:ℕ=> ‖packet h k X (powerBand a b X) (powerBand c d X)‖ / X) atTop (nhds 0) := by
  let H:=max |h| |k|
  let Z:=2*H+2
  have Hpos : 0≤H := (abs_nonneg _).trans (le_max_left _ _)
  have hk : |k|≤H := le_max_right _ _
  have z : 1≤Z := by dsimp [Z]; linarith
  have far : 2*|k|≤Z^2 := by dsimp [Z]; nlinarith [sq_nonneg H]
  have er := ((neg_power_limit (e:=b+d+t-1) (by linarith)).const_mul (1/2)).add
    ((neg_power_limit (e:=(b-a)+(d-c)-t) (by linarith)).const_mul (8*(6*H+5))) |>.add
    ((neg_power_limit (e:=(b-a)+(d-c)-a) (by linarith)).const_mul (2*(6*H+5)))
  simp only [mul_zero,add_zero] at er
  apply squeeze_zero' (Eventually.of_forall fun X=>div_nonneg (norm_nonneg _) (by positivity)) _ er
  filter_upwards [packet_separation (a:=a) (d:=d) (Z:=Z) bc,eventually_ge_atTop (1:ℕ)] with X sep hx
  have x1 : 1≤(X:ℝ) := by exact_mod_cast hx
  have xp : 0<(X:ℝ) := by linarith
  have p (e:ℝ) := Real.rpow_pos_of_pos xp e
  have bd := bc.le.trans cd
  have f:=packet_finite_bound X _ _ (p a) (p c) z far lh (le_max_left _ _) hk (p (-t))
    (fun p' mp=>⟨(packet_band_bounds mp).1.le,(packet_band_bounds mp).2.trans (Real.rpow_le_rpow_of_exponent_le x1 bd)⟩)
    (fun q mq=>⟨(packet_band_bounds mq).1.le,(packet_band_bounds mq).2.trans (show (X:ℝ)^d≤2*(X:ℝ)^d by linarith [p d])⟩) sep
  rw [←exponent_model xp]
  apply div_le_div_of_nonneg_right _ xp.le
  apply f.trans
  gcongr
  · exact packet_band_size a b X
  · exact packet_band_size c d X

/-- The remaining character when only the large-prime coordinate appears. Its
rate is controlled by q²/X; this coordinate is used only below the square root. -/
theorem packet_limit_second_frequency {a b c d k : ℝ}
    (bc : b<c) (lk : 1≤|k|) (small : b+2*d-a<1) :
    Tendsto (fun X:ℕ=> ‖packet 0 k X (powerBand a b X) (powerBand c d X)‖ / X) atTop (nhds 0) := by
  have lim:=neg_power_limit (e:=b+2*d-a-1) (by linarith)
  apply squeeze_zero' (Eventually.of_forall fun _=>div_nonneg (norm_nonneg _) (by positivity)) _ lim
  filter_upwards [packet_separation (a:=a) (d:=d) (Z:=2*|k|+1) bc,eventually_gt_atTop (0:ℕ)] with X sep hx
  have xp : 0<(X:ℝ) := by exact_mod_cast hx
  have pw (e : ℝ):=Real.rpow_pos_of_pos xp e
  have localBound (p) (pm : p∈powerBand a b X) (q) (qm : q∈powerBand c d X) :
      ‖cofactorChar 0 k X p q‖≤(X:ℝ)^d/(X:ℝ)^a := by
    have pp:=packet_band_bounds pm
    have qq:=packet_band_bounds qm
    have ppos:=(pw a).trans pp.1
    have qpos:=(pw c).trans qq.1
    let z:=(q:ℝ)/p
    have zp : 0<z:=div_pos qpos ppos
    have far:=sep p pm q qm
    change 2*|k|+1≤z at far
    have eq : pairPhase 0 k p q=k/z := by simp [pairPhase,z]
    have sm : |k/z|<1/2 := by rw [abs_div,abs_of_pos zp,div_lt_iff₀ zp]; linarith
    have rnd : round (k/z)=0 := round_eq_zero_iff.2 ⟨(abs_lt.mp sm).1.le,(abs_lt.mp sm).2⟩
    have ap : (1/z)≤|pairPhase 0 k p q-round (pairPhase 0 k p q)| := by
      rw [eq,rnd,Int.cast_zero,sub_zero,abs_div,abs_of_pos zp]
      exact div_le_div_of_nonneg_right lk zp.le
    have v:=cofactor_char_apart (X:=X) (one_div_pos.mpr zp) ap
    apply v.trans
    calc 1/(2*(1/z))=z/2 := by field_simp
         _ ≤ z := by linarith
         _ ≤ _ := by dsimp [z]; exact div_le_div₀ (pw d).le qq.2 (pw a) pp.1.le
  have count : ‖packet 0 k X (powerBand a b X) (powerBand c d X)‖ ≤
      ((X:ℝ)^b)*((X:ℝ)^d)*((X:ℝ)^d/(X:ℝ)^a) := by
    calc _ ≤ ∑p∈powerBand a b X, ‖∑q∈powerBand c d X,cofactorChar 0 k X p q‖ := norm_sum_le _ _
         _ ≤ ∑_p∈powerBand a b X, ∑_q∈powerBand c d X,(X:ℝ)^d/(X:ℝ)^a := by
           exact sum_le_sum fun p mp=>(norm_sum_le _ _).trans (sum_le_sum fun q mq=>localBound p mp q mq)
         _ ≤ _ := by
           simp only [sum_const,nsmul_eq_mul]
           rw [←mul_assoc]
           gcongr <;> apply packet_band_size
  apply (div_le_div_of_nonneg_right count xp.le).trans_eq
  rw [show b+2*d-a-1=b+(d+d)-a-1 by ring]
  simp only [Real.rpow_sub xp,Real.rpow_add xp,Real.rpow_one]
  ring

end CodeWhale44.Dyadic396
end

section
/- A joint Fourier test for finite-sample probability laws on the unit torus. -/
namespace CodeWhale44.Dyadic396
open Filter Topology MeasureTheory Set

variable {D : Type*} [Fintype D]

private noncomputable def torusIntegral (μ : ProbabilityMeasure (UnitAddTorus D))
    (f : C(UnitAddTorus D, ℂ)) := ∫ t, f t ∂(μ:Measure _)

private theorem f_integrable (μ : ProbabilityMeasure (UnitAddTorus D)) (f : C(UnitAddTorus D, ℂ)) :
    Integrable f (μ:Measure _) :=
  f.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

private theorem torus_lipschitz (μ : ProbabilityMeasure (UnitAddTorus D)) :
    LipschitzWith 1 (torusIntegral μ) := by
  rw [lipschitzWith_iff_dist_le_mul]
  intro f g
  simp only [NNReal.coe_one,one_mul,dist_eq_norm,torusIntegral,←integral_sub (f_integrable μ f) (f_integrable μ g)]
  simpa [Measure.real] using (norm_integral_le_of_norm_le_const
    (μ:=(μ:Measure _)) (C:=‖f-g‖) (f:=fun x=>f x-g x)
    (Eventually.of_forall fun x=>(f-g).norm_coe_le_norm x))

/-- Character convergence on all integer frequencies implies weak convergence of the
joint law. This includes empirical laws with repeated sample points. -/
theorem torus_weyl {I : Type*} {l : Filter I} (μ : I → ProbabilityMeasure (UnitAddTorus D))
    (ν : ProbabilityMeasure (UnitAddTorus D))
    (moments : ∀ h : D → ℤ, Tendsto (fun i => ∫x, UnitAddTorus.mFourier h x ∂(μ i:Measure _))
      l (nhds (∫x, UnitAddTorus.mFourier h x ∂(ν:Measure _)))) : Tendsto μ l (nhds ν) := by
  let W:=Submodule.span ℂ (range (UnitAddTorus.mFourier (d:=D)))
  have spanLim : ∀ f∈W, Tendsto (fun i=>torusIntegral (μ i) f) l (nhds (torusIntegral ν f)) := by
    intro f hf
    induction hf using Submodule.span_induction with
    | mem g hg => obtain ⟨h,rfl⟩:=hg; exact moments h
    | zero => simpa [torusIntegral] using (tendsto_const_nhds (f:=l) (x:=(0:ℂ)))
    | add g h _ _ ig ih =>
      simpa only [torusIntegral,ContinuousMap.add_apply,integral_add (f_integrable _ _) (f_integrable _ _)] using ig.add ih
    | smul c g _ ih =>
      simpa only [torusIntegral,ContinuousMap.smul_apply,smul_eq_mul,integral_const_mul] using ih.const_mul c
  have eqc := (LipschitzWith.uniformEquicontinuous (fun i=>torusIntegral (μ i)) 1 (fun _=>torus_lipschitz _)).equicontinuous
  rw [ProbabilityMeasure.tendsto_iff_forall_integral_rclike_tendsto ℂ]
  intro f
  have full : f.toContinuousMap ∈ closure (W:Set C(UnitAddTorus D,ℂ)) := by
    rw [←Submodule.topologicalClosure_coe]
    change f.toContinuousMap ∈ (Submodule.span ℂ (range (UnitAddTorus.mFourier (d:=D)))).topologicalClosure
    rw [UnitAddTorus.span_mFourier_closure_eq_top]
    exact Submodule.mem_top
  exact (eqc f.toContinuousMap).tendsto_of_mem_closure
    ((torus_lipschitz ν).continuous.continuousAt.mono_left nhdsWithin_le_nhds) spanLim full

end CodeWhale44.Dyadic396
end

section
/- Half-open carry arcs on the unit torus. The convention includes residue zero.
The probability and null boundary statements hold in every finite dimension. -/
namespace CodeWhale44.Dyadic396
open Set MeasureTheory Filter Topology

noncomputable def halfArc : Set UnitAddCircle := ((↑) : ℝ→UnitAddCircle) '' Ico 0 (1/2)

private def innerArc : Set UnitAddCircle := ((↑) : ℝ→UnitAddCircle) '' Ioo 0 (1/2)
private def outerArc : Set UnitAddCircle := ((↑) : ℝ→UnitAddCircle) '' Icc 0 (1/2)

private theorem inner_open : IsOpen innerArc := QuotientAddGroup.isOpenMap_coe _ isOpen_Ioo
private theorem outer_closed : IsClosed outerArc := (isCompact_Icc.image (AddCircle.continuous_mk' 1)).isClosed
private theorem inner_half : innerArc⊆halfArc := image_mono Ioo_subset_Ico_self
private theorem half_outer : halfArc⊆outerArc := image_mono Ico_subset_Icc_self

theorem halfArc_measurable : MeasurableSet halfArc := by
  unfold halfArc
  rw [←Ioo_union_left (by norm_num : (0:ℝ)<1/2),image_union,image_singleton]
  exact inner_open.measurableSet.union (measurableSet_singleton _)

private theorem half_chart {x : ℝ} (hx : x∈Ioc (-1/4:ℝ) (-1/4+1)) :
    ((x:UnitAddCircle)∈halfArc) ↔ x∈Ico 0 (1/2) := by
  constructor
  · rintro ⟨y,hy,eq⟩
    have hy' : y∈Ioc (-1/4:ℝ) (-1/4+1) := ⟨by linarith [hy.1],by linarith [hy.2]⟩
    exact (AddCircle.coe_eq_coe_iff_of_mem_Ioc hy' hx).1 eq ▸ hy
  · intro incl; exact ⟨x,incl,rfl⟩

theorem halfArc_volume : volume halfArc=ENNReal.ofReal (1/2) := by
  rw [AddCircle.add_projection_respects_measure 1 (-1/4) halfArc_measurable]
  have setEq : QuotientAddGroup.mk ⁻¹' halfArc ∩ Ioc (-1/4:ℝ) (-1/4+1) = Ico 0 (1/2) := by
    ext x
    constructor
    · rintro ⟨incl,chart⟩
      exact (half_chart chart).1 incl
    · intro incl
      have chart : x∈Ioc (-1/4:ℝ) (-1/4+1) := ⟨by linarith [incl.1],by linarith [incl.2]⟩
      exact ⟨(half_chart chart).2 incl,chart⟩
  rw [setEq,Real.volume_Ico,sub_zero]

theorem quotient_mem_half {n p : ℕ} (pp : 0<p) :
    (((n:ℝ)/p:ℝ):UnitAddCircle)∈halfArc ↔ 2*(n%p)<p := by
  have pp' : 0<(p:ℝ):=by exact_mod_cast pp
  let r:ℝ:=((n%p:ℕ):ℝ)/p
  have rem := Nat.mod_lt n pp
  have rpos : 0≤r:=by dsimp [r]; positivity
  have rlt : r<1 := (div_lt_one pp').2 (by exact_mod_cast rem)
  have id : (n:ℝ)/p=(n/p:ℕ)+r := by
    dsimp [r]
    have h : (p:ℝ)*(n/p:ℕ)+(n%p:ℕ)=n := by exact_mod_cast Nat.div_add_mod n p
    field_simp
    linarith
  have zn : (((n/p:ℕ):ℝ):UnitAddCircle)=0 := (AddCircle.coe_eq_zero_iff 1).2
    ⟨Int.ofNat (n/p),by rw [zsmul_eq_mul,mul_one]; exact Int.cast_natCast (n/p)⟩
  have basic : ((r:UnitAddCircle)∈halfArc) ↔ r<(1/2) := by
    constructor
    · rintro ⟨y,hy,eq⟩
      have hy' : y∈Ico (0:ℝ) (0+1) := ⟨hy.1,by linarith [hy.2]⟩
      have hr' : r∈Ico (0:ℝ) (0+1) := ⟨rpos,by linarith⟩
      exact (AddCircle.coe_eq_coe_iff_of_mem_Ico hy' hr').1 eq ▸ hy.2
    · intro lt; exact ⟨r,⟨rpos,lt⟩,rfl⟩
  rw [id,AddCircle.coe_add,zn,zero_add,basic]
  dsimp [r]
  rw [div_lt_iff₀ pp']
  constructor <;> intro h
  · exact_mod_cast (show 2*((n%p:ℕ):ℝ)<(p:ℝ) by linarith)
  · have hh : 2*((n%p:ℕ):ℝ)<(p:ℝ) := by exact_mod_cast h
    linarith

private theorem arc_difference (x : UnitAddCircle) (hout : x∈outerArc) (hin : x∉innerArc) :
    x=0 ∨ x=((1/2:ℝ):UnitAddCircle) := by
  obtain ⟨y,hy,rfl⟩:=hout
  have gap : ¬(0<y ∧ y<1/2) := fun inO=>hin ⟨y,inO,rfl⟩
  rcases eq_or_lt_of_le hy.1 with yz|lz
  · simp [←yz]
  · right; rw [le_antisymm hy.2 (le_of_not_gt fun lt=>gap ⟨lz,lt⟩)]

local instance : IsProbabilityMeasure (volume : Measure UnitAddCircle) := ⟨UnitAddCircle.measure_univ⟩

local instance : NullSingletonClass (volume : Measure UnitAddCircle) := ⟨fun x=>by
  rw [←Metric.closedBall_zero (x:=x),AddCircle.volume_closedBall]
  norm_num⟩

noncomputable def torusHaar (D : Type*) [Fintype D] : ProbabilityMeasure (UnitAddTorus D) :=
  ⟨Measure.pi fun _ : D=> (volume : Measure UnitAddCircle),inferInstance⟩

def halfBox (D : Type*) : Set (UnitAddTorus D) := univ.pi fun _=>halfArc

theorem halfBox_mass (D : Type*) [Fintype D] :
    (torusHaar D:Measure _) (halfBox D) = ENNReal.ofReal (1/2)^Fintype.card D := by
  simp [torusHaar,halfBox,Measure.pi_pi,halfArc_volume]

theorem halfBox_null (D : Type*) [Fintype D] :
    (torusHaar D:Measure _) (frontier (halfBox D))=0 := by
  classical
  let low:=univ.pi (fun _ : D=>innerArc)
  let up:=univ.pi (fun _ : D=>outerArc)
  have lo : IsOpen low:=isOpen_set_pi finite_univ fun _ _=>inner_open
  have hi : IsClosed up:=isClosed_set_pi fun _ _=>outer_closed
  have lsub : low⊆halfBox D := fun _ h i hi=>inner_half (h i hi)
  have usub : halfBox D⊆up := fun _ h i hi=>half_outer (h i hi)
  have bound : frontier (halfBox D)⊆⋃i:D, {x : UnitAddTorus D | x i=0} ∪ {x : UnitAddTorus D | x i=((1/2:ℝ):UnitAddCircle)} := by
    intro x hx
    obtain ⟨inCl,outI⟩:=hx
    have inUp : x∈up:=closure_minimal usub hi inCl
    have outLow : x∉low:=fun hl=>outI ((interior_maximal lsub lo) hl)
    change ¬(∀i∈(univ:Set D),x i∈innerArc) at outLow
    push Not at outLow
    obtain ⟨i,ui,hl⟩:=outLow
    exact mem_iUnion.2 ⟨i,arc_difference _ (inUp i ui) hl⟩
  apply measure_mono_null bound (measure_iUnion_null fun i=>?_)
  apply measure_union_null
  · exact Measure.pi_hyperplane (fun _ : D=>(volume:Measure UnitAddCircle)) i (0:UnitAddCircle)
  · exact Measure.pi_hyperplane (fun _ : D=>(volume:Measure UnitAddCircle)) i ((1/2:ℝ):UnitAddCircle)

theorem torusHaar_nonzero {D : Type*} [Fintype D] {h : D→ℤ} (nz : h≠0) :
    ∫x, UnitAddTorus.mFourier h x ∂(torusHaar D:Measure _)=0 := by
  obtain ⟨i,hi⟩:=Function.ne_iff.mp nz
  change (∫x:(D→UnitAddCircle), ∏j, fourier (h j) (x j) ∂(Measure.pi fun _=>(volume:Measure UnitAddCircle)))=0
  rw [integral_fintype_prod_eq_prod]
  exact Finset.prod_eq_zero (Finset.mem_univ i) (integral_eq_zero_of_add_right_eq_neg (μ:=volume)
    (fourier_add_half_inv_index (show h i≠0 from hi) (by norm_num : (0:ℝ)<1)))

end CodeWhale44.Dyadic396
end

section
/- Weyl's criterion for finite pools indexed by arbitrary repeated samples, with
an external normalization X. The limiting marked fraction factors per active digit. -/
namespace CodeWhale44.Dyadic396
open Filter Topology MeasureTheory Finset
open scoped ENNReal

noncomputable def empiricalMass {A D : Type*} [Fintype D] (S : Finset A) (v : A→UnitAddTorus D) :
    Measure (UnitAddTorus D) :=
  if S.Nonempty then ((S.card:ℝ≥0∞)⁻¹) • ∑i∈S, Measure.dirac (v i) else Measure.dirac 0

noncomputable def empirical {A D : Type*} [Fintype D] (S : Finset A) (v : A→UnitAddTorus D) :
    ProbabilityMeasure (UnitAddTorus D) := ⟨empiricalMass S v,⟨by
    unfold empiricalMass
    split_ifs with h
    ·
      rw [Measure.smul_apply,Measure.finsetSum_apply]
      simp
      exact ENNReal.inv_mul_cancel (by exact_mod_cast h.card_ne_zero) (by simp)
    · simp⟩⟩

theorem empirical_integral {A D : Type*} [Fintype D] (S : Finset A) (v : A→UnitAddTorus D)
    (s : S.Nonempty) (f : C(UnitAddTorus D, ℂ)) :
    (∫ x, f x ∂(empirical S v:Measure _))=(∑i∈S,f (v i))/(S.card:ℂ) := by
  change (∫x, f x ∂(empiricalMass S v))=_
  rw [empiricalMass,if_pos s]
  rw [integral_smul_measure,integral_finsetSum_measure (fun _ _=>integrable_dirac (by simp))]
  simp [integral_dirac,div_eq_inv_mul,Complex.real_smul]

theorem empirical_count {A D : Type*} [Fintype D] (S : Finset A) (v : A→UnitAddTorus D)
    (s : S.Nonempty) (E : Set (UnitAddTorus D)) [DecidablePred (fun i=>v i∈E)] :
    (empirical S v:Measure _).real E = ((S.filter fun i=>v i∈E).card:ℝ)/(S.card:ℝ) := by
  change ((empiricalMass S v) E).toReal=_
  rw [empiricalMass,if_pos s]
  rw [Measure.smul_apply,Measure.finsetSum_apply]
  simp only [Measure.dirac_apply,Set.indicator_apply,Pi.one_apply,smul_eq_mul]
  rw [←Finset.sum_boole]
  simp [div_eq_inv_mul]

noncomputable def markedFraction {A D : Type*} [Fintype D] (X : ℕ) (S : Finset A) (v : A→UnitAddTorus D) : ℝ := by
  classical
  exact ((S.filter fun i=>v i∈halfBox D).card:ℝ)/X

theorem marked_fraction_limit {A D : Type*} [Fintype D] (S : ℕ→Finset A) (v : A→UnitAddTorus D)
    {M : ℝ} (pos : 0<M) (mass : Tendsto (fun X:ℕ=>((S X).card:ℝ)/X) atTop (nhds M))
    (chars : ∀h:D→ℤ, h≠0 → Tendsto (fun X:ℕ=>(∑i∈S X,UnitAddTorus.mFourier h (v i))/(X:ℂ))
      atTop (nhds 0)) :
    Tendsto (fun X:ℕ=>markedFraction X (S X) v) atTop (nhds ((1/2:ℝ)^Fintype.card D*M)) := by
  classical
  have nonempty : ∀ᶠ X in atTop,(S X).Nonempty := by
    filter_upwards [mass.eventually (eventually_gt_nhds pos)] with X h
    apply card_pos.1
    by_contra! zero
    have zero' : (S X).card=0:=by omega
    simp [zero'] at h
  have cm : Tendsto (fun X:ℕ=>((S X).card:ℂ)/X) atTop (nhds (M:ℂ)) := by
    simpa [Function.comp_def] using (Complex.continuous_ofReal.tendsto M).comp mass
  have weak : Tendsto (fun X=>empirical (S X) v) atTop (nhds (torusHaar D)) := by
    apply torus_weyl
    intro h
    by_cases zero : h=0
    · subst h
      simp only [UnitAddTorus.mFourier_zero,ContinuousMap.one_apply,integral_const,probReal_univ,one_smul]
      exact tendsto_const_nhds
    · rw [torusHaar_nonzero zero]
      have q:=(chars h zero).div cm (by exact_mod_cast pos.ne')
      rw [zero_div] at q
      apply q.congr'
      filter_upwards [nonempty,eventually_gt_atTop (0:ℕ)] with X yes xp
      rw [empirical_integral _ _ yes,Pi.div_apply,div_div_div_cancel_right₀ (show (X:ℂ)≠0 by exact_mod_cast xp.ne')]
  have raw:=ProbabilityMeasure.tendsto_measure_of_null_frontier_of_tendsto' weak (halfBox_null D)
  have realMass:=(ENNReal.tendsto_toReal (measure_ne_top _ _)).comp raw
  rw [halfBox_mass] at realMass
  simp only [ENNReal.toReal_pow,ENNReal.toReal_ofReal (by norm_num : (0:ℝ)≤1/2)] at realMass
  apply (realMass.mul mass).congr'
  filter_upwards [nonempty] with X yes
  change (empirical (S X) v:Measure _).real (halfBox D) * (((S X).card:ℝ)/X)=_
  rw [empirical_count _ _ yes]
  unfold markedFraction
  field_simp [yes.card_ne_zero]

end CodeWhale44.Dyadic396
end

section
/- Integer prime/cofactor triples realizing the empirical character sums. -/
namespace CodeWhale44.Dyadic396
open Finset Filter Topology Real
noncomputable section

abbrev Triple := Σ _p:ℕ, Σ _q:ℕ, ℕ

def boxTriples (X : ℕ) (P Q : Finset ℕ) : Finset Triple :=
  P.sigma (fun p=>Q.sigma fun q=>Ico (X/(p*q)+1) (2*X/(p*q)+1))

theorem triples_card (a b c d : ℝ) (X : ℕ) :
    ((boxTriples X (powerBand a b X) (powerBand c d X)).card:ℝ)=rawRectangle a b c d X := by
  simp only [boxTriples,rawRectangle,card_sigma,Nat.card_Ico,Nat.add_sub_add_right,Nat.cast_sum,countAll]

def cofactorCoord (r q p : ℕ) : UnitAddCircle := (((r*q:ℕ):ℝ)/p:ℝ)
def observe1 (t : Triple) : UnitAddTorus (Fin 1) := fun _=>cofactorCoord t.2.2 t.2.1 t.1
def observe2 (t : Triple) : UnitAddTorus (Fin 2) := ![cofactorCoord t.2.2 t.2.1 t.1,cofactorCoord t.2.2 t.1 t.2.1]

theorem one_character (h : Fin 1→ℤ) (p q r : ℕ) :
    UnitAddTorus.mFourier h (observe1 ⟨p,q,r⟩)=(unitPhase (pairPhase (h 0) 0 p q))^r := by
  simp only [UnitAddTorus.mFourier,ContinuousMap.coe_mk,Fin.prod_univ_one,observe1,cofactorCoord,
    fourier_coe_apply,unitPhase,pairPhase,zero_div,add_zero,Complex.ofReal_one,div_one]
  rw [←Complex.exp_nat_mul]
  congr 1
  push_cast
  ring

theorem two_character (h : Fin 2→ℤ) (p q r : ℕ) :
    UnitAddTorus.mFourier h (observe2 ⟨p,q,r⟩)=(unitPhase (pairPhase (h 0) (h 1) p q))^r := by
  simp only [UnitAddTorus.mFourier,ContinuousMap.coe_mk,Fin.prod_univ_two,observe2,Matrix.cons_val_zero,
    Matrix.cons_val_one,Matrix.cons_val_fin_one,cofactorCoord,fourier_coe_apply,unitPhase,pairPhase,Complex.ofReal_one,div_one]
  rw [←Complex.exp_nat_mul,←Complex.exp_add]
  congr 1
  push_cast
  simp [div_eq_mul_inv]
  ring

private theorem norm_to_complex {z : ℕ→ℂ} (h : Tendsto (fun X:ℕ=>‖z X‖/X) atTop (nhds 0)) :
    Tendsto (fun X:ℕ=>z X/(X:ℂ)) atTop (nhds 0) := by
  rw [tendsto_zero_iff_norm_tendsto_zero]
  simpa [norm_div] using h

theorem single_pool_chars {a b c d t : ℝ} (bc : b<c) (cd : c≤d)
    (gap : b+d+t<1) (fine : (b-a)+(d-c)<t) (large : (b-a)+(d-c)<a)
    (h : Fin 1→ℤ) (nz : h≠0) :
    Tendsto (fun X:ℕ=>(∑i∈boxTriples X (powerBand a b X) (powerBand c d X),
      UnitAddTorus.mFourier h (observe1 i))/(X:ℂ)) atTop (nhds 0) := by
  have hn : h 0≠0 := fun hz=>nz (by ext i; fin_cases i; exact hz)
  have lh : (1:ℝ)≤|(h 0:ℝ)| := by exact_mod_cast Int.one_le_abs hn
  simpa only [boxTriples,sum_sigma,one_character,packet,cofactorChar] using
    norm_to_complex (packet_limit_first_frequency (k:=0) bc cd lh gap fine large)

theorem joint_pool_chars {a b c d t : ℝ} (bc : b<c) (cd : c≤d)
    (gap : b+d+t<1) (fine : (b-a)+(d-c)<t) (large : (b-a)+(d-c)<a) (slow : b+2*d-a<1)
    (h : Fin 2→ℤ) (nz : h≠0) :
    Tendsto (fun X:ℕ=>(∑i∈boxTriples X (powerBand a b X) (powerBand c d X),
      UnitAddTorus.mFourier h (observe2 i))/(X:ℂ)) atTop (nhds 0) := by
  simp only [boxTriples,sum_sigma,two_character]
  by_cases hz : h 0=0
  · have hn : h 1≠0 := fun hw=>nz (by ext i; fin_cases i <;> assumption)
    have lk : (1:ℝ)≤|(h 1:ℝ)| := by exact_mod_cast Int.one_le_abs hn
    simpa only [hz,Int.cast_zero,packet,cofactorChar] using
      norm_to_complex (packet_limit_second_frequency bc lk slow)
  · have lh : (1:ℝ)≤|(h 0:ℝ)| := by exact_mod_cast Int.one_le_abs hz
    exact norm_to_complex (packet_limit_first_frequency bc cd lh gap fine large)

end
end CodeWhale44.Dyadic396
end

section
/- Exact marked-cell convergence for the ordered pair term in the registered one-site reduction. -/
namespace CodeWhale44.Dyadic396
open Finset Filter Topology Real
open scoped Classical

private theorem scaled_threshold (e : ℝ) (j : ℕ) (pe : 1<e*(j:ℝ)) :
    ∀ᶠ X : ℕ in atTop, 4*(X:ℝ)<((X:ℝ)^e)^j := by
  have grow := (tendsto_rpow_atTop (sub_pos.mpr pe)).comp (tendsto_natCast_atTop_atTop (R:=ℝ))
  filter_upwards [grow.eventually (eventually_gt_atTop 4),eventually_gt_atTop (0:ℕ)] with X h xp
  have p : 0<(X:ℝ) := by exact_mod_cast xp
  change 4<(X:ℝ)^(e*(j:ℝ)-1) at h
  rwa [Real.rpow_sub p,Real.rpow_one,lt_div_iff₀ p,Real.rpow_mul p.le,Real.rpow_natCast] at h

private theorem hit_parameters {a b c d : ℝ} (a3 : 1/3<a) (bc : b<c) :
    ∀ᶠ X : ℕ in atTop, ∀p∈powerBand a b X, ∀q∈powerBand c d X,
      p<q ∧ 34<p ∧ 4*X<p^3 ∧ 4*X<q^3 := by
  have grows:=(tendsto_rpow_atTop (by linarith : 0<a)).comp (tendsto_natCast_atTop_atTop (R:=ℝ))
  filter_upwards [grows.eventually (eventually_gt_atTop 34),scaled_threshold a 3 (by norm_num; linarith),
    packet_separation (a:=a) (d:=d) (Z:=2) bc] with X p34 pc sep
  intro p mp q mq
  have hp:=(mem_filter.mp mp).2.pos
  have hr : (0:ℝ)<p := by exact_mod_cast hp
  have pp:=packet_band_bounds mp
  have pq:=sep p mp q mq
  rw [le_div_iff₀ hr] at pq
  have lt : p<q := by exact_mod_cast (show (p:ℝ)<q by linarith)
  have h34 : 34<(p:ℝ) := (show (34:ℝ)<(X:ℝ)^a from p34).trans pp.1
  have cb : 4*X<p^3 := by
    exact_mod_cast (pc.trans_le (pow_le_pow_left₀ (Real.rpow_nonneg (by positivity) _) pp.1.le 3))
  exact ⟨lt,by exact_mod_cast h34,cb,cb.trans_le (Nat.pow_le_pow_left lt.le 3)⟩

private theorem high_automatic {p q r X : ℕ} (qpos : 0<q) (qs : 4*X<q^2) (rhi : r≤2*X/(p*q))
    (pp : 0<p) : 2*((r*p)%q)<q := by
  have m := (Nat.le_div_iff_mul_le (Nat.mul_pos pp qpos)).1 rhi
  have lt : 2*(r*p)*q<q*q := by nlinarith only [m,qs]
  have h := Nat.lt_of_mul_lt_mul_right lt
  have sm : r*p<q := by omega
  rwa [Nat.mod_eq_of_lt sm]

private theorem observed_single {p q r : ℕ} (hp : 0<p) :
    observe1 ⟨p,q,r⟩∈halfBox (Fin 1) ↔ 2*((r*q)%p)<p := by
  simp only [observe1,halfBox,Set.mem_univ_pi]
  exact ⟨fun all=>(quotient_mem_half hp).1 (all 0), fun h _=>(quotient_mem_half hp).2 h⟩

private theorem observed_joint {p q r : ℕ} (hp : 0<p) (hq : 0<q) :
    observe2 ⟨p,q,r⟩∈halfBox (Fin 2) ↔ 2*((r*q)%p)<p ∧ 2*((r*p)%q)<q := by
  simp only [observe2,halfBox,Set.mem_univ_pi,Fin.forall_fin_two,Matrix.cons_val_zero,Matrix.cons_val_one,
    Matrix.cons_val_fin_one,cofactorCoord,quotient_mem_half hp,quotient_mem_half hq]

private theorem observe_count {D : Type*} [Fintype D] (v : Triple→UnitAddTorus D)
    {a b c d : ℝ} {X : ℕ} (localHit : ∀p∈powerBand a b X,∀q∈powerBand c d X,
      pairHits p q X = ((Ico (X/(p*q)+1) (2*X/(p*q)+1)).filter
          fun r=> v ⟨p,q,r⟩∈halfBox D).card) :
    markedFraction X (boxTriples X (powerBand a b X) (powerBand c d X)) v =
    (∑p∈powerBand a b X,∑q∈powerBand c d X,(pairHits p q X:ℝ))/(X:ℝ) := by
  classical
  unfold markedFraction boxTriples
  congr 1
  rw [card_filter,sum_sigma]
  simp only [sum_sigma,Nat.cast_sum]
  apply sum_congr rfl
  intro p mp
  apply sum_congr rfl
  intro q mq
  rw [localHit p mp q mq,card_filter,Nat.cast_sum]

private theorem rangeEq (u v : ℕ) : Ioc u v=Ico (u+1) (v+1) := by
  ext r; simp

/-- A separated exponent rectangle entirely inside one of the two active-digit
regions has a limit for the actual ordered prime-pair obstruction count. -/
theorem pairHits_rectangle_value {a b c d : ℝ} (ha : 1/3<a) (ab : a<b) (bc : b<c) (cd : c<d)
    (st : ∃t:ℝ, (b-a)+(d-c)<t ∧ t<a ∧ t<1-(b+d)) (mode : 2*d+(b-a)<1 ∨ 1/2<c) :
    Tendsto (fun X:ℕ=>(∑p∈powerBand a b X,∑q∈powerBand c d X,(pairHits p q X:ℝ))/(X:ℝ))
      atTop (nhds ((if 1/2<c then 1/2 else (1/4:ℝ)) * log (b/a) * log (d/c))) := by
  classical
  obtain ⟨t,fine,part,gap⟩:=st
  have ap : 0<a:=by linarith
  have cp : 0<c:=by linarith
  have massP : 0<log (b/a)*log (d/c) := mul_pos (log_pos ((one_lt_div ap).2 ab)) (log_pos ((one_lt_div cp).2 cd))
  let S (X : ℕ):=boxTriples X (powerBand a b X) (powerBand c d X)
  have mass : Tendsto (fun X:ℕ=>((S X).card:ℝ)/X) atTop (nhds (log (b/a)*log (d/c))) := by
    simpa [S,triples_card] using (rawRectangle_limit ap ab.le cp cd.le (by linarith))
  rcases mode with small | big
  · have f:=marked_fraction_limit S observe2 massP mass
      (joint_pool_chars bc cd.le (by linarith) fine (by linarith) (by linarith))
    rw [if_neg (by linarith : ¬ (1/2 : ℝ)<c)]
    have ff : Tendsto (fun X => markedFraction X (S X) observe2) atTop
        (nhds ((1/4:ℝ) * log (b/a) * log (d/c))) := by
      simpa only [Fintype.card_fin, show (1/2:ℝ)^2=1/4 by norm_num, mul_assoc] using f
    apply ff.congr'
    filter_upwards [hit_parameters (d:=d) ha bc] with X ready
    apply observe_count
    intro p mp q mq
    obtain ⟨lt,cut,pc,qc⟩:=ready p mp q mq
    have hp:=(mem_filter.mp mp).2
    have hq:=(mem_filter.mp mq).2
    rw [pairHits_cofactors hp hq lt cut pc qc,rangeEq]
    congr 1
    apply filter_congr
    intro r _
    exact (observed_joint hp.pos hq.pos).symm
  · have f:=marked_fraction_limit S observe1 massP mass
      (single_pool_chars bc cd.le (by linarith) fine (by linarith))
    rw [if_pos big]
    have ff : Tendsto (fun X => markedFraction X (S X) observe1) atTop
        (nhds ((1/2:ℝ) * log (b/a) * log (d/c))) := by
      simpa only [Fintype.card_fin,pow_one,mul_assoc] using f
    apply ff.congr'
    filter_upwards [hit_parameters (d:=d) ha bc,scaled_threshold c 2 (by norm_num; linarith)] with X ready sq
    apply observe_count
    intro p mp q mq
    obtain ⟨lt,cut,pc,qc⟩:=ready p mp q mq
    have hp:=(mem_filter.mp mp).2
    have hq:=(mem_filter.mp mq).2
    have qq:=packet_band_bounds mq
    have qs : 4*X<q^2 := by
      exact_mod_cast (sq.trans_le (pow_le_pow_left₀ (Real.rpow_nonneg (by positivity) _) qq.1.le 2))
    rw [pairHits_cofactors hp hq lt cut pc qc,rangeEq]
    congr 1
    apply filter_congr
    intro r mr
    have hi:= (mem_Ico.mp mr).2
    rw [observed_single hp.pos,and_iff_left (high_automatic hq.pos qs (by omega) hp.pos)]

end CodeWhale44.Dyadic396
end

open Finset
namespace RareWindows

private noncomputable def residues (p i s : ℕ) : Finset ℕ := by
  classical
  exact (range (p ^ (s+1))).filter fun x => x % p = i ∧ ∀ j ∈ Icc 1 (s+1), 2 * (x % p^j) < p^j

private lemma mem_residues {p i s x : ℕ} :
    x ∈ residues p i s ↔ x < p^(s+1) ∧ x % p = i ∧ ∀ j ∈ Icc 1 (s+1), 2*(x % p^j) < p^j := by
  classical
  simp only [residues, mem_filter, mem_range]

private lemma digitBound (p i s : ℕ) (hp : 0 < p) :
    (residues p i s).card ≤ (p/2+1)^s := by
  induction s with
  | zero =>
    simp only [pow_zero]
    have h : residues p i 0 ⊆ {i} := by
      intro x hx
      obtain ⟨hx0, hxi, _⟩ := mem_residues.mp hx
      rw [pow_one] at hx0
      rw [Nat.mod_eq_of_lt hx0] at hxi
      simpa using hxi
    simpa using card_le_card h
  | succ s ih =>
    let q := p^(s+1)
    have qpos : 0 < q := pow_pos hp _
    have hq : p^(s+1+1) = q*p := pow_succ _ _
    have hcard : (residues p i (s+1)).card ≤ ((residues p i s) ×ˢ range (p/2+1)).card := by
      apply card_le_card_of_injOn (fun x => (x % q, x / q))
      · intro x hx
        obtain ⟨hxu, hxi, hall⟩ := mem_residues.mp hx
        apply mem_product.mpr
        constructor
        · apply mem_residues.mpr
          refine ⟨Nat.mod_lt x qpos, ?_, ?_⟩
          · have hdiv : p ∣ q := by
              dsimp only [q]
              rw [pow_succ]
              exact dvd_mul_left _ _
            rw [Nat.mod_mod_of_dvd _ hdiv, hxi]
          · intro j hj
            have hj' := mem_Icc.mp hj
            have hd : p^j ∣ q := pow_dvd_pow _ hj'.2
            rw [Nat.mod_mod_of_dvd _ hd]
            exact hall j (mem_Icc.mpr ⟨hj'.1, by omega⟩)
        · have hb := hall (s+1+1) (mem_Icc.mpr ⟨by omega, le_rfl⟩)
          rw [Nat.mod_eq_of_lt hxu, hq] at hb
          have hl := Nat.mul_div_le x q
          have hmul : q * (2 * (x/q)) < q * p := by
            calc
              _ = 2 * (q * (x/q)) := by ring
              _ ≤ 2*x := Nat.mul_le_mul_left 2 hl
              _ < _ := hb
          have hh := Nat.lt_of_mul_lt_mul_left hmul
          apply mem_range.mpr
          change x/q < p/2+1
          omega
      · intro x _ y _ h
        have ha := congrArg Prod.fst h
        have hb := congrArg Prod.snd h
        change x%q = y%q at ha
        change x/q = y/q at hb
        calc
          x = q*(x/q) + x%q := (Nat.div_add_mod _ _).symm
          _ = q*(y/q) + y%q := by rw [ha,hb]
          _ = y := Nat.div_add_mod _ _
    rw [card_product, card_range] at hcard
    rw [pow_succ]
    exact hcard.trans (Nat.mul_le_mul_right _ ih)

private noncomputable def blockBad (X p s : ℕ) : Finset ℕ := by
  classical
  exact (Ioc X (2*X)).filter fun n => p ∣ n ∧ ∀ j ∈ Icc 1 (s+1), 2*(n % p^j) < p^j

private lemma mem_blockBad {X p s n : ℕ} : n ∈ blockBad X p s ↔
    n ∈ Ioc X (2*X) ∧ p ∣ n ∧ ∀ j ∈ Icc 1 (s+1), 2*(n % p^j) < p^j := by
  classical
  simp only [blockBad, mem_filter]

private lemma blockBad_count (X p s : ℕ) (hp : 0 < p) :
    (blockBad X p s).card ≤ (X/p^(s+1)+1) * (p/2+1)^s := by
  let q := p^(s+1)
  have qp : 0 < q := pow_pos hp _
  have hcard : (blockBad X p s).card ≤ ((range (X/q+1)) ×ˢ residues p 0 s).card := by
    apply card_le_card_of_injOn (fun n => ((n-X)/q, n%q))
    · intro n hn
      obtain ⟨hb,hd,hc⟩ := mem_blockBad.mp hn
      obtain ⟨_,hhi⟩ := mem_Ioc.mp hb
      apply mem_product.mpr
      refine ⟨mem_range.mpr (Nat.lt_succ_of_le (Nat.div_le_div_right (show n-X ≤ X by omega))), ?_⟩
      apply mem_residues.mpr
      refine ⟨Nat.mod_lt n qp, ?_, ?_⟩
      · rw [Nat.mod_mod_of_dvd _ (show p ∣ q by dsimp [q]; rw [pow_succ]; exact dvd_mul_left _ _),
          Nat.mod_eq_zero_of_dvd hd]
      · intro j hj
        rw [Nat.mod_mod_of_dvd _ (pow_dvd_pow _ (mem_Icc.mp hj).2 : p^j ∣ q)]
        exact hc j hj
    · intro n hn m hm he
      have hs : (n-X)/q = (m-X)/q := congrArg Prod.fst he
      have hr : n ≡ m [MOD q] := congrArg Prod.snd he
      have hnx : n-X+X=n := Nat.sub_add_cancel (mem_Ioc.mp (mem_blockBad.mp hn).1).1.le
      have hmx : m-X+X=m := Nat.sub_add_cancel (mem_Ioc.mp (mem_blockBad.mp hm).1).1.le
      rw [← hnx, ← hmx] at hr
      have ht : (n-X)%q = (m-X)%q := Nat.ModEq.add_right_cancel' X hr
      have hnm : n-X = m-X := by
        calc
          n-X = q*((n-X)/q)+(n-X)%q := (Nat.div_add_mod _ _).symm
          _ = q*((m-X)/q)+(m-X)%q := by rw [hs,ht]
          _ = m-X := Nat.div_add_mod _ _
      omega
  rw [card_product, card_range] at hcard
  exact hcard.trans (Nat.mul_le_mul_left _ (digitBound p 0 s hp))

private lemma blockBad_real (X p s : ℕ) (hp : 0 < p) :
    ((blockBad X p s).card : ℝ) ≤
      (X / (p : ℝ)) * (1/2 + 1/(p : ℝ))^s + (((p/2+1 : ℕ) : ℝ))^s := by
  have h := (show ((blockBad X p s).card : ℝ) ≤
    (((X/p^(s+1)+1 : ℕ) : ℝ)) * (((p/2+1 : ℕ) : ℝ))^s by
      exact_mod_cast blockBad_count X p s hp)
  push_cast only [Nat.cast_add, Nat.cast_one] at h
  rw [add_mul, one_mul] at h
  apply h.trans
  push_cast only [Nat.cast_add, Nat.cast_one]
  apply add_le_add_left
  have hpf : (0 : ℝ) < p := by exact_mod_cast hp
  have hpd : ((p/2+1 : ℕ) : ℝ) ≤ (1/2 + 1/(p : ℝ)) * p := by
    have hb : (((2 * (p/2) : ℕ) : ℝ)) ≤ p := by exact_mod_cast Nat.mul_div_le p 2
    push_cast at hb
    rw [add_mul, div_mul_cancel₀ 1 hpf.ne']
    push_cast
    linarith
  have hfloor : ((X/p^(s+1) : ℕ) : ℝ) ≤ (X : ℝ)/(p : ℝ)^(s+1) := by
    apply (le_div_iff₀ (pow_pos hpf _)).2
    exact_mod_cast Nat.div_mul_le_self X (p^(s+1))
  calc
    _ ≤ ((X : ℝ)/(p : ℝ)^(s+1)) * ((1/2 + 1/(p : ℝ))*p)^s :=
      mul_le_mul hfloor (pow_le_pow_left₀ (by positivity) (by push_cast at hpd; exact hpd) s) (by positivity) (by positivity)
    _ = _ := by
      rw [mul_pow, pow_succ]
      field_simp [hpf.ne']

end RareWindows

open Finset Filter Real
open scoped Topology
namespace RareWindows

private lemma primeLogBudget (T : ℕ) (hT : 1 < T) :
    ∑ p ∈ (range (T+1)).filter Nat.Prime, Real.log (p : ℝ) / p ≤ 2 * Real.log (T : ℝ) := by
  let S := (range (T+1)).filter Nat.Prime
  let n := T.factorial
  have hn : n ≠ 0 := Nat.factorial_ne_zero _
  have tpos : (0 : ℝ) < T := by exact_mod_cast (show 0 < T by omega)
  have hs : ∀ p ∈ S, p.Prime ∧ p ≤ T := by
    intro p hp
    have hh := mem_filter.mp hp
    exact ⟨hh.2, Nat.lt_succ_iff.mp (mem_range.mp hh.1)⟩
  have subset : S ⊆ n.primeFactors := by
    intro p hp
    obtain ⟨hp0, hpT⟩ := hs p hp
    exact Nat.mem_primeFactors.mpr ⟨hp0, Nat.dvd_factorial hp0.pos hpT, hn⟩
  have budget : ∑ p ∈ S, (n.factorization p : ℝ) * Real.log (p : ℝ) ≤ Real.log (n : ℝ) := by
    have e : (∏ p ∈ n.primeFactors, p ^ n.factorization p) = n :=
      Nat.prod_factorization_pow_eq_self hn
    have e' : (∏ p ∈ n.primeFactors, (p : ℝ) ^ n.factorization p) = (n : ℝ) := by exact_mod_cast e
    rw [← e', Real.log_prod (fun p hp => pow_ne_zero _ (by exact_mod_cast (Nat.mem_primeFactors.mp hp).1.ne_zero))]
    simp_rw [Real.log_pow]
    refine sum_le_sum_of_subset_of_nonneg subset ?_
    intro p hp _
    have hp1 : (1 : ℝ) ≤ p := by exact_mod_cast (Nat.mem_primeFactors.mp hp).1.one_lt.le
    exact mul_nonneg (Nat.cast_nonneg _) (Real.log_nonneg hp1)
  have hfac : Real.log (n : ℝ) ≤ T * Real.log (T : ℝ) := by
    rw [← Real.log_pow]
    exact Real.log_le_log (by exact_mod_cast Nat.factorial_pos T) (by exact_mod_cast Nat.factorial_le_pow T)
  have term : ∀ p ∈ S, Real.log (p : ℝ) / p * ((T : ℝ) / 2) ≤
      (n.factorization p : ℝ) * Real.log (p : ℝ) := by
    intro p hp
    obtain ⟨hp0, hpT⟩ := hs p hp
    have qpos : 1 ≤ T / p := Nat.div_pos hpT hp0.pos
    have hm := Nat.div_add_mod T p
    have hr := Nat.mod_lt T hp0.pos
    have hq : T ≤ 2 * p * (T / p) := by
      nlinarith [Nat.mul_le_mul_left p qpos]
    have hpR : (0 : ℝ) < p := by exact_mod_cast hp0.pos
    have hp1 : (1 : ℝ) ≤ p := by exact_mod_cast hp0.one_lt.le
    have hf : T / p ≤ n.factorization p := by
      have hl := Nat.factorization_factorial hp0 (Nat.lt_succ_self (Nat.log p T))
      change _ ≤ T.factorial.factorization p
      rw [hl]
      have hm1 : 1 ∈ Ico 1 ((Nat.log p T).succ) := by
        have : 1 ≤ Nat.log p T := (Nat.le_log_iff_pow_le hp0.one_lt (by omega)).2 (by simpa using hpT)
        exact mem_Ico.mpr ⟨le_rfl, by omega⟩
      simpa only [pow_one] using (single_le_sum (f := fun i : ℕ => T / p ^ i) (fun _ _ => Nat.zero_le _) hm1)
    have hqR : (T : ℝ) / 2 / p ≤ (↑(T / p) : ℝ) := by
      apply (div_le_iff₀ hpR).2
      apply (div_le_iff₀ (by norm_num : (0 : ℝ) < 2)).2
      have h := (show (T : ℝ) ≤ 2 * p * (↑(T / p) : ℝ) by exact_mod_cast hq)
      nlinarith
    have hfR : (↑(T / p) : ℝ) ≤ (n.factorization p : ℝ) := by exact_mod_cast hf
    have h' := mul_le_mul_of_nonneg_right (hqR.trans hfR) (Real.log_nonneg hp1)
    calc
      _ = ((T : ℝ) / 2 / p) * Real.log (p : ℝ) := by ring
      _ ≤ _ := h'
  have hsum := sum_le_sum term
  rw [← sum_mul] at hsum
  apply le_of_mul_le_mul_right _ (by positivity : 0 < (T : ℝ) / 2)
  calc
    _ ≤ Real.log (n : ℝ) := hsum.trans budget
    _ ≤ T * Real.log (T : ℝ) := hfac
    _ = 2 * Real.log (T : ℝ) * ((T : ℝ) / 2) := by ring

end RareWindows
namespace OneSite396
open Finset Filter Real CodeWhale44.Dyadic396
open scoped Topology

private noncomputable def decay : ℝ := 501/1000
private noncomputable def bandLo (k : ℕ) : ℝ := ((k:ℝ)+1)⁻¹
private noncomputable def bandHi (k : ℕ) : ℝ := (k:ℝ)⁻¹
private noncomputable def digitBand (k X : ℕ) : Finset ℕ := powerBand (bandLo k) (bandHi k) (4*X)

private lemma bandLog {X p k : ℕ} (_hX : 0 < X) (hk : 0 < k) :
    p ∈ digitBand k X ↔ p.Prime ∧ Nat.log p (4*X) = k := by
  have hk0 : k ≠ 0 := hk.ne'
  have hk1 : k+1 ≠ 0 := by omega
  have foldHi : ⌊((4*X:ℕ):ℝ)^bandHi k⌋₊ = Nat.nthRoot k (4*X) := (root_floor k (4*X) hk0).symm
  have foldLo : ⌊((4*X:ℕ):ℝ)^bandLo k⌋₊ = Nat.nthRoot (k+1) (4*X) := by
    rw [root_floor _ _ hk1]; simp [bandLo]
  rw [digitBand,powerBand,band,mem_filter,mem_Ioc,foldHi,foldLo,Nat.le_nthRoot_iff hk0,
    Nat.nthRoot_lt_iff hk1]
  constructor
  · rintro ⟨⟨hlo,hhi⟩,hp⟩
    exact ⟨hp,Nat.log_eq_of_pow_le_of_lt_pow hhi hlo⟩
  · rintro ⟨hp,he⟩
    have he' := (Nat.log_eq_iff (Or.inl hk0)).mp he
    exact ⟨⟨he'.2,he'.1⟩,hp⟩

private lemma decayDigits {p : ℕ} (hp : 1000 ≤ p) :
    ((↑(p/2+1 : ℕ) : ℝ)) ≤ decay * (p:ℝ) := by
  have hp0 : (1000:ℝ) ≤ p := by exact_mod_cast hp
  have hd : (↑(2*(p/2) : ℕ) : ℝ) ≤ p := by exact_mod_cast Nat.mul_div_le p 2
  push_cast at hd ⊢
  unfold decay
  linarith

private noncomputable def bandMoment (k X : ℕ) : ℝ :=
    (∑ p ∈ (digitBand k X).filter (1000 ≤ ·), ((RareWindows.blockBad X p (k-1)).card : ℝ))/(X:ℝ)

private lemma bandMomentUpper {k X : ℕ} (hX : 0 < X) (hk : 0 < k) :
    bandMoment k X ≤ decay^(k-1) * bandMass (bandLo k) (bandHi k) (4*X) +
      4 * (Nat.primeCounting ⌊((4*X:ℕ):ℝ)^bandHi k⌋₊ : ℝ) / (((4*X:ℕ):ℝ)^bandHi k) := by
  classical
  let Y : ℝ := ((4*X:ℕ):ℝ)^bandHi k
  let B := (digitBand k X).filter (1000 ≤ ·)
  have hXr : (0:ℝ) < X := by exact_mod_cast hX
  have Ypos : 0<Y := Real.rpow_pos_of_pos (by positivity) _
  have hkr : k-1+1=k := Nat.sub_add_cancel hk
  have Ypow : Y^(k-1) * Y = 4*(X:ℝ) := by
    rw [←pow_succ,hkr]
    dsimp [Y,bandHi]
    rw [Real.rpow_inv_natCast_pow (by positivity) hk.ne']
    push_cast; ring
  have each (p : ℕ) (hp : p ∈ B) :
      ((RareWindows.blockBad X p (k-1)).card : ℝ) ≤
        (X/(p:ℝ))*decay^(k-1) + Y^(k-1) := by
    obtain ⟨hm,hbig⟩ := mem_filter.mp hp
    have hl := RareWindows.blockBad_real X p (k-1) (by omega)
    have hp0 : (1000:ℝ) ≤ p := by exact_mod_cast hbig
    have hpr : (0:ℝ)<p := by linarith
    have hr : 1/2+1/(p:ℝ) ≤ decay := by
      have hd : 1/(p:ℝ) ≤ 1/1000 := one_div_le_one_div_of_le (by norm_num) hp0
      unfold decay; linarith
    have hD : ((↑(p/2+1 : ℕ) : ℝ)) ≤ (p:ℝ) := by
      have hd := decayDigits hbig
      have hdecay : decay ≤ 1 := by norm_num [decay]
      nlinarith
    have hY : (p:ℝ) ≤ Y := (packet_band_bounds hm).2
    exact hl.trans (add_le_add (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hr _) (by positivity))
      (pow_le_pow_left₀ (by positivity) (hD.trans hY) _))
  have hcard : B.card ≤ Nat.primeCounting ⌊Y⌋₊ :=
    (card_le_card (filter_subset _ _)).trans (band_card _ _)
  have hharm : ∑ p ∈ B, (1:ℝ)/p ≤ bandMass (bandLo k) (bandHi k) (4*X) :=
    sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun _ _ _ => by positivity)
  have hsub := sum_le_sum each
  have hco : ∑ p ∈ B, (X/(p:ℝ))*decay^(k-1) = ((X:ℝ)*decay^(k-1))*(∑ p ∈ B, (1:ℝ)/p) := by
    rw [mul_sum]
    apply sum_congr rfl
    intro p _; ring
  rw [sum_add_distrib,hco,sum_const,nsmul_eq_mul] at hsub
  unfold bandMoment
  apply (div_le_div_of_nonneg_right hsub hXr.le).trans
  have hrw : ((B.card:ℝ) * Y^(k-1)) / (X:ℝ) = 4*(B.card:ℝ)/Y := by
    apply (div_eq_div_iff hXr.ne' Ypos.ne').2
    calc (B.card:ℝ) * Y^(k-1)*Y = (B.card:ℝ)*(Y^(k-1)*Y) := by ring
      _ = (4*(B.card:ℝ))*(X:ℝ) := by rw [Ypow]; ring
  rw [add_div,hrw]
  apply add_le_add
  · apply (div_le_iff₀ hXr).2
    have h' := mul_le_mul_of_nonneg_left hharm (show 0 ≤ (X:ℝ)*decay^(k-1) by unfold decay; positivity)
    convert h' using 1 <;> ring
  · exact div_le_div_of_nonneg_right (by gcongr) Ypos.le

private lemma bandUpperLimit {k : ℕ} (hk : 0 < k) :
    Tendsto (fun X : ℕ => decay^(k-1) * bandMass (bandLo k) (bandHi k) (4*X) +
      4 * (Nat.primeCounting ⌊((4*X:ℕ):ℝ)^bandHi k⌋₊ : ℝ) / (((4*X:ℕ):ℝ)^bandHi k))
      atTop (𝓝 (decay^(k-1)*Real.log (((k:ℝ)+1)/k))) := by
  have hk' : (0:ℝ) < k := by exact_mod_cast hk
  have hlo : 0 < bandLo k := by unfold bandLo; positivity
  have hhi : 0 < bandHi k := by unfold bandHi; positivity
  have hle : bandLo k ≤ bandHi k := by
    unfold bandLo bandHi; exact inv_anti₀ hk' (by linarith)
  have scale : Tendsto (fun X : ℕ => 4*X) atTop atTop := by
    apply tendsto_atTop_mono (f := fun X : ℕ => X) (fun X => by omega) tendsto_id
  have hm := (bandMass_limit hlo hle).comp scale
  have growth := (tendsto_rpow_atTop hhi).comp (tendsto_natCast_atTop_atTop.comp scale)
  have hcnt := prime_count_small.comp growth
  have hrat : bandHi k / bandLo k = ((k:ℝ)+1)/k := by
    unfold bandHi bandLo; rw [inv_div_inv]
  have hh := (hm.const_mul (decay^(k-1))).add (hcnt.const_mul 4)
  simpa only [Function.comp_def,hrat,mul_zero,add_zero,← mul_div_assoc] using hh

end OneSite396
namespace OneSite396
open Finset Filter Real CodeWhale44.Dyadic396
open scoped Topology

private noncomputable def tailBand (X : ℕ) : Finset ℕ :=
  (primesThrough (4*X)).filter fun p => 1000 ≤ p ∧ 21 ≤ Nat.log p (4*X)

private noncomputable def tailMoment (X : ℕ) : ℝ :=
  (∑ p ∈ tailBand X, ((RareWindows.blockBad X p (Nat.log p (4*X)-1)).card : ℝ))/(X:ℝ)

private lemma weightedDecay (k : ℕ) (hk : 21 ≤ k) :
    ((k:ℝ)+1) * decay^(k-1) ≤ 22 * decay^20 := by
  obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le hk
  have d0 : 0 ≤ decay := by norm_num [decay]
  induction j with
  | zero => norm_num
  | succ j ih =>
    have he : 21+(j+1)-1 = (21+j-1)+1 := by omega
    push_cast
    rw [he,pow_succ]
    have h : (21+(j:ℝ)+1+1)*decay ≤ (21+(j:ℝ)+1) := by
      unfold decay
      nlinarith [Nat.cast_nonneg (α:=ℝ) j]
    calc
      _ = ((21+(j:ℝ)+1+1)*decay) * decay^(21+j-1) := by norm_num; ring
      _ ≤ ((21+(j:ℝ)+1)) * decay^(21+j-1) := mul_le_mul_of_nonneg_right h (pow_nonneg d0 _)
      _ ≤ _ := by push_cast at ih; norm_num at ih ⊢; exact ih

private lemma tailMomentUpper {X : ℕ} (hX : 0 < X) : tailMoment X ≤ 220*decay^20 := by
  classical
  let T := 4*X
  have T1 : 1 < T := by dsimp [T]; omega
  have T0 : (0:ℝ) < T := by positivity
  have lpos : 0 < log (T:ℝ) := log_pos (by exact_mod_cast T1)
  have d0 : 0 ≤ decay := by norm_num [decay]
  have X0 : (0:ℝ)<X := by exact_mod_cast hX
  have each (p : ℕ) (hp : p ∈ tailBand X) :
      ((RareWindows.blockBad X p (Nat.log p (4*X)-1)).card : ℝ) ≤
        ((110*(X:ℝ)*decay^20)/log (T:ℝ)) * (log (p:ℝ)/p) := by
    obtain ⟨hprime,hbig,hk⟩ := mem_filter.mp hp
    let k := Nat.log p T
    have hb : (1000:ℝ) ≤ p := by exact_mod_cast hbig
    have P0 : (0:ℝ) < p := by linarith
    have hpl : 1 < p := by omega
    have hpl0 : 0 < log (p:ℝ) := log_pos (by exact_mod_cast hpl)
    have k1 : k-1+1=k := Nat.sub_add_cancel (show 1 ≤ k from (show 21 ≤ k from hk).trans' (by decide))
    have hd : 1/2+1/(p:ℝ) ≤ decay := by
      have hd' : 1/(p:ℝ) ≤ 1/1000 := one_div_le_one_div_of_le (by norm_num) hb
      unfold decay; linarith
    have hTpow : (p:ℝ)^k ≤ (T:ℝ) := by exact_mod_cast Nat.pow_log_le_self p (by omega)
    have hpow : (p:ℝ)^(k-1) ≤ (T:ℝ)/p := by
      apply (le_div_iff₀ P0).2
      rwa [←pow_succ,k1]
    have u := RareWindows.blockBad_real X p (k-1) (by omega)
    have first : ((X:ℝ)/(p:ℝ))*(1/2+1/(p:ℝ))^(k-1) ≤ ((X:ℝ)/p)*decay^(k-1) :=
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hd _) (by positivity)
    have second : ((↑(p/2+1 : ℕ) : ℝ))^(k-1) ≤ decay^(k-1) * ((T:ℝ)/p) := by
      refine (pow_le_pow_left₀ (Nat.cast_nonneg _) (decayDigits hbig) _).trans ?_
      rw [mul_pow]
      exact mul_le_mul_of_nonneg_left hpow (pow_nonneg d0 _)
    have ll : log (T:ℝ) ≤ ((k:ℝ)+1)*log (p:ℝ) := by
      have h := Real.log_le_log T0 (show (T:ℝ) ≤ (p:ℝ)^(k+1) by
        exact_mod_cast (Nat.lt_pow_succ_log_self hpl T).le)
      rwa [Real.log_pow,Nat.cast_succ] at h
    have wt : (decay^(k-1))*log (T:ℝ) ≤ 22 * decay^20 * log (p:ℝ) := by
      calc
        _ ≤ decay^(k-1) * (((k:ℝ)+1)*log (p:ℝ)) := mul_le_mul_of_nonneg_left ll (pow_nonneg d0 _)
        _ = (((k:ℝ)+1)*decay^(k-1))*log (p:ℝ) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_right (weightedDecay k hk) hpl0.le
    have ratio : decay^(k-1) ≤ (22 * decay^20 * log (p:ℝ))/log (T:ℝ) := (le_div_iff₀ lpos).2 wt
    calc
      _ ≤ ((X:ℝ)/p) * decay^(k-1) + decay^(k-1) * ((T:ℝ)/p) := u.trans (add_le_add first second)
      _ = (5*(X:ℝ)/p)*decay^(k-1) := by dsimp [T]; push_cast; ring
      _ ≤ (5*(X:ℝ)/p)*((22*decay^20*log (p:ℝ))/log (T:ℝ)) :=
        mul_le_mul_of_nonneg_left ratio (by positivity)
      _ = _ := by ring
  have hsum := sum_le_sum each
  rw [←mul_sum] at hsum
  have ps : tailBand X ⊆ (range (T+1)).filter Nat.Prime := by
    intro p hp
    obtain ⟨hb,hp⟩ := mem_filter.mp (mem_filter.mp hp).1
    exact mem_filter.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le (mem_Ioc.mp hb).2),hp⟩
  have budget := (sum_le_sum_of_subset_of_nonneg ps (f := fun p : ℕ => log (p:ℝ)/p) (by
    intro p hp _
    have h := (mem_filter.mp hp).2.one_lt.le
    exact div_nonneg (log_nonneg (by exact_mod_cast h)) (by positivity))).trans (RareWindows.primeLogBudget T T1)
  have sc : 0 ≤ (110*(X:ℝ)*decay^20)/log (T:ℝ) := by positivity
  unfold tailMoment
  apply (div_le_iff₀ X0).2
  calc
    _ ≤ _ := hsum.trans (mul_le_mul_of_nonneg_left budget sc)
    _ = _ := by field_simp [lpos.ne']; ring

end OneSite396

open Finset Real
namespace OneSite396

private def decayQ : ℚ := 501/1000
private def logUp (k : ℕ) : ℚ :=
  let z : ℚ := 1 / (2*(k : ℚ)+1)
  2*z + 2*z^3/(1-z^2)

private lemma logRatioUpper (k : ℕ) (hk : 1 ≤ k) :
    Real.log (((k : ℝ)+1)/k) ≤ (logUp k : ℝ) := by
  have kp : (0 : ℝ) < k := by exact_mod_cast (show 0 < k by omega)
  let z : ℝ := 1/(2*(k:ℝ)+1)
  have z0 : 0 ≤ z := by dsimp [z]; positivity
  have z1 : z < 1 := by
    dsimp [z]
    apply (div_lt_iff₀ (by positivity)).2
    linarith
  have he : (1+z)/(1-z) = ((k:ℝ)+1)/k := by
    dsimp [z]
    have h2 : (2*(k:ℝ)+1) ≠ 0 := by positivity
    have h3 : 1-1/(2*(k:ℝ)+1) ≠ 0 := sub_ne_zero.mpr (ne_of_gt z1)
    field_simp [kp.ne',h2,h3]
    ring
  have h := Real.log_div_le_sum_range_add z0 z1 1
  rw [sum_range_one, he] at h
  norm_num at h
  unfold logUp
  push_cast
  dsimp only [z] at h
  linear_combination 2 * h

private lemma firstMass :
    Real.log 2 + Real.log (3/2)/2 +
      ∑ k ∈ Icc (3 : ℕ) 20, (501/1000 : ℝ)^(k-1) * Real.log (((k:ℝ)+1)/k) +
        220 * (501/1000 : ℝ)^20 < 1018/1000 := by
  have ha : Real.log 2 + Real.log (3/2)/2 ≤ (89588/100000 : ℝ) := by
    rw [Real.log_div (by norm_num) (by norm_num)]
    linarith [Real.log_two_lt_d9,Real.log_three_lt_d9]
  have hb : ∑ k ∈ Icc (3 : ℕ) 20, (501/1000 : ℝ)^(k-1) * Real.log (((k:ℝ)+1)/k) ≤
      (((∑ k ∈ Icc (3 : ℕ) 20, decayQ^(k-1)*logUp k) : ℚ) : ℝ) := by
    push_cast
    apply sum_le_sum
    intro k hk
    rw [show (decayQ : ℝ) = 501/1000 by norm_num [decayQ]]
    exact mul_le_mul_of_nonneg_left (logRatioUpper k (by have := (mem_Icc.mp hk).1; omega)) (pow_nonneg (by norm_num) _)
  have hc : (89588/100000 : ℚ) + (∑ k ∈ Icc (3 : ℕ) 20, decayQ^(k-1)*logUp k) + 220*decayQ^20 < 1018/1000 := by
    decide +kernel
  have hc' := (Rat.cast_lt (K := ℝ)).mpr hc
  calc
    _ ≤ (89588/100000 : ℝ) + (((∑ k ∈ Icc (3 : ℕ) 20, decayQ^(k-1)*logUp k) : ℚ) : ℝ) +
          220*(501/1000 : ℝ)^20 := add_le_add_left (add_le_add ha hb) _
    _ < _ := by
      push_cast at hc' ⊢
      norm_num [decayQ] at hc' ⊢
      exact hc'

private def mesh : Finset (ℕ × ℕ) :=
  ((Ico 29 42) ×ˢ (Ico 31 84)).filter
    fun (i,j) => i+2 ≤ j ∧ i+j+4 < 84 ∧ (84 < 2*j ∨ 2*j+3 < 84)

private def massQ (i j : ℕ) : ℚ :=
  (1 : ℚ)/((if 84 < 2*j then 2 else 4) * ((i:ℚ)+1) * ((j:ℚ)+1))

private lemma ratioLower (k : ℕ) (hk : 1 ≤ k) :
    1/((k:ℝ)+1) ≤ Real.log (((k:ℝ)+1)/k) := by
  have hp : (0 : ℝ) < k := by exact_mod_cast (show 0 < k by omega)
  have h := Real.one_sub_inv_le_log_of_pos (div_pos (by positivity : 0 < (k:ℝ)+1) hp)
  have hf : 1-(((k:ℝ)+1)/k)⁻¹ = 1/((k:ℝ)+1) := by
    rw [inv_div]
    field_simp
    ring
  rwa [hf] at h

private lemma pairMass : (23/1000 : ℝ) <
    ∑ ij ∈ mesh, (if 84 < 2*ij.2 then 1/2 else (1/4 : ℝ)) *
      Real.log (((ij.1:ℝ)+1)/ij.1) * Real.log (((ij.2:ℝ)+1)/ij.2) := by
  have h : (23/1000 : ℚ) < ∑ ij ∈ mesh, massQ ij.1 ij.2 := by decide +kernel
  have h' : (↑(23/1000 : ℚ) : ℝ) < ↑(∑ ij ∈ mesh, massQ ij.1 ij.2) := by exact_mod_cast h
  push_cast at h'
  apply h'.trans_le
  apply sum_le_sum
  rintro ⟨i,j⟩ hij
  have hi := (mem_Ico.mp (mem_product.mp (mem_filter.mp hij).1).1).1
  have hj := (mem_Ico.mp (mem_product.mp (mem_filter.mp hij).1).2).1
  have h1 := ratioLower i (by omega)
  have h2 := ratioLower j (by omega)
  have h3 : 0 ≤ Real.log (((i:ℝ)+1)/i) := (by positivity : 0 ≤ (1:ℝ)/((i:ℝ)+1)).trans h1
  have hh := mul_le_mul h1 h2 (by positivity : 0 ≤ (1:ℝ)/((j:ℝ)+1)) h3
  dsimp [massQ]
  split_ifs with hc <;> push_cast <;> norm_num
  · calc
      _ = (1/2 : ℝ) * (1/((i:ℝ)+1) * (1/((j:ℝ)+1))) := by
        simp only [one_div]; ring
      _ ≤ _ := by
        rw [mul_assoc]
        exact mul_le_mul_of_nonneg_left hh (by norm_num)
  · calc
      _ = (1/4 : ℝ) * (1/((i:ℝ)+1) * (1/((j:ℝ)+1))) := by
        simp only [one_div]; ring
      _ ≤ _ := by
        rw [mul_assoc]
        exact mul_le_mul_of_nonneg_left hh (by norm_num)

end OneSite396
namespace OneSite396
open Finset Filter Real CodeWhale44.Dyadic396
open scoped Topology

private noncomputable def lo (i : ℕ) : ℝ := (i:ℝ)/84
private noncomputable def hi (i : ℕ) : ℝ := ((i:ℝ)+1)/84

private lemma meshFacts {i j : ℕ} (h : (i,j) ∈ mesh) :
    29 ≤ i ∧ i < 42 ∧ 31 ≤ j ∧ j < 84 ∧ i+2 ≤ j ∧ i+j+4 < 84 ∧
      (84 < 2*j ∨ 2*j+3 < 84) := by
  simpa only [mesh,mem_filter,mem_product,mem_Ico,and_assoc] using h

private lemma meshLimit (i j : ℕ) (h : (i,j) ∈ mesh) :
    Tendsto (fun X : ℕ => (∑ p ∈ powerBand (lo i) (hi i) X,
      ∑ q ∈ powerBand (lo j) (hi j) X, (pairHits p q X : ℝ))/(X:ℝ)) atTop
      (𝓝 ((if 84 < 2*j then 1/2 else (1/4:ℝ)) * log (((i:ℝ)+1)/i) * log (((j:ℝ)+1)/j))) := by
  obtain ⟨h1,h2,h3,h4,h5,h6,h7⟩ := meshFacts h
  have h1' : (29:ℝ) ≤ i := by exact_mod_cast h1
  have h5' : (i:ℝ)+2 ≤ j := by exact_mod_cast h5
  have h6' : (i:ℝ)+j+5 ≤ 84 := by exact_mod_cast (show i+j+5 ≤ 84 by omega)
  have modes : 2*hi j+(hi i-lo i)<1 ∨ 1/2<lo j := by
    rcases h7 with hb | hs
    · have h' : (84:ℝ)<2*j := by exact_mod_cast hb
      right; dsimp [lo]; linarith
    · have h' : 2*(j:ℝ)+3<84 := by exact_mod_cast hs
      left; dsimp [hi,lo]; linarith
  have hC : (1/2:ℝ)<lo j ↔ 84 < 2*j := by
    dsimp [lo]
    rw [lt_div_iff₀ (by norm_num : (0:ℝ)<84)]
    norm_num
    exact_mod_cast (show (42:ℝ)<(j:ℝ) ↔ 84 < 2*j by
      constructor
      · intro hh
        exact_mod_cast (show (84:ℝ)<2*(j:ℝ) by linarith)
      · intro hh
        have hh' : (84:ℝ)<2*(j:ℝ) := by exact_mod_cast hh
        linarith)
  have ratios (k : ℕ) : hi k / lo k = ((k:ℝ)+1)/k := by
    unfold hi lo
    exact div_div_div_cancel_right₀ (by norm_num : (84:ℝ) ≠ 0) _ _
  have f := pairHits_rectangle_value (a:=lo i) (b:=hi i) (c:=lo j) (d:=hi j)
    (by dsimp [lo]; linarith) (by dsimp [hi,lo]; linarith)
    (by dsimp [hi,lo]; linarith) (by dsimp [hi,lo]; linarith)
    ⟨5/168, by dsimp [lo,hi]; linarith, by dsimp [lo]; linarith,
      by dsimp [hi]; linarith⟩ modes
  simpa only [hC,ratios] using f

private noncomputable def rectangle (X : ℕ) (ij : ℕ × ℕ) : Finset (ℕ × ℕ) :=
  (powerBand (lo ij.1) (hi ij.1) X) ×ˢ (powerBand (lo ij.2) (hi ij.2) X)

private lemma bandInj {X i j p : ℕ} (hX : 1 ≤ X) (hi' : p ∈ powerBand (lo i) (hi i) X)
    (hj' : p ∈ powerBand (lo j) (hi j) X) : i = j := by
  have hX' : (1:ℝ) ≤ X := by exact_mod_cast hX
  have aux {a b : ℕ} (hab : a<b) : (X:ℝ)^hi a ≤ (X:ℝ)^lo b := by
    apply rpow_le_rpow_of_exponent_le hX'
    have hab' : (a:ℝ)+1 ≤ b := by exact_mod_cast hab
    dsimp [hi,lo]; linarith
  have I := packet_band_bounds hi'
  have J := packet_band_bounds hj'
  rcases lt_trichotomy i j with hij | e | hji
  · exact False.elim (not_lt_of_ge (I.2.trans (aux hij)) J.1)
  · exact e
  · exact False.elim (not_lt_of_ge (J.2.trans (aux hji)) I.1)

private lemma rectangleSub {X : ℕ} (hX : 1 ≤ X) {ij : ℕ × ℕ} (hm : ij ∈ mesh) :
    rectangle X ij ⊆ (primesThrough (2*X)) ×ˢ (primesThrough (2*X)) := by
  obtain ⟨i,j⟩ := ij
  obtain ⟨_,hp,_,hq,_,_,_⟩ := meshFacts hm
  have phys (k : ℕ) (hk : k<84) : powerBand (lo k) (hi k) X ⊆ primesThrough (2*X) := by
    intro p h
    have Xp : (1:ℝ) ≤ X := by exact_mod_cast hX
    have floorHi : hi k ≤ 1 := by
      have hks : (k:ℝ)+1 ≤ 84 := by exact_mod_cast hk
      dsimp [hi]
      linarith
    have up := (packet_band_bounds h).2.trans (rpow_le_rpow_of_exponent_le Xp floorHi)
    rw [rpow_one] at up
    have pr := (mem_filter.mp h).2
    have hup : p≤X := by exact_mod_cast up
    exact mem_filter.mpr ⟨mem_Ioc.mpr ⟨pr.pos,by omega⟩,pr⟩
  intro pq h
  obtain ⟨p,q⟩ := mem_product.mp h
  exact mem_product.mpr ⟨phys i (by omega) p,phys j hq q⟩

private lemma rectanglePairCount (X : ℕ) (hX : 1 ≤ X) :
    (∑ ij ∈ mesh, ∑ p ∈ powerBand (lo ij.1) (hi ij.1) X,
       ∑ q ∈ powerBand (lo ij.2) (hi ij.2) X, pairHits p q X) ≤ standardPairs X := by
  classical
  let f : ℕ × ℕ → ℕ := fun pq => pairHits pq.1 pq.2 X
  have dj : (mesh : Set (ℕ × ℕ)).PairwiseDisjoint (rectangle X) := by
    intro ij _ kl _ diff
    change Disjoint (rectangle X ij) (rectangle X kl)
    rw [Finset.disjoint_left]
    intro pq h1 h2
    have a := mem_product.mp h1
    have b := mem_product.mp h2
    exact diff (Prod.ext (bandInj hX a.1 b.1) (bandInj hX a.2 b.2))
  calc
    _ = ∑ pq ∈ mesh.biUnion (rectangle X), f pq := by
      rw [sum_biUnion dj]
      apply sum_congr rfl
      intro ij _
      rw [rectangle,sum_product]
    _ ≤ ∑ pq ∈ (primesThrough (2*X)) ×ˢ (primesThrough (2*X)), f pq :=
      sum_le_sum_of_subset_of_nonneg
        (by intro pq h; obtain ⟨ij,hi',hj'⟩ := mem_biUnion.mp h; exact rectangleSub hX hi' hj')
        (fun _ _ _ => Nat.zero_le _)
    _ = _ := by rw [sum_product,standard_pairs_sum]

private lemma eventualPairLower : ∀ᶠ X : ℕ in atTop,
    (23/1000 : ℝ) < (standardPairs X : ℝ)/(X:ℝ) := by
  have hm := tendsto_finsetSum mesh (fun ij hij => meshLimit ij.1 ij.2 hij)
  filter_upwards [hm.eventually (eventually_gt_nhds pairMass),eventually_ge_atTop (1:ℕ)] with X hh hX
  apply hh.trans_le
  simp only [← sum_div,← Nat.cast_sum]
  exact div_le_div_of_nonneg_right (by exact_mod_cast rectanglePairCount X hX) (by positivity)

end OneSite396

open Finset
open scoped Classical
namespace StrexpWindows

private def smallDigits (p b : ℕ) : Finset ℕ :=
  (range (p^b)).filter fun x => ∀ j ∈ range b, 2 * (x / p^j % p) < p

private lemma mem_smallDigits {p b x : ℕ} : x ∈ smallDigits p b ↔
    x < p^b ∧ ∀ j ∈ range b, 2 * (x / p^j % p) < p := by
  simp [smallDigits]

private lemma digits_card (p b : ℕ) (hp : 0 < p) :
    (smallDigits p b).card ≤ ((p+1)/2)^b := by
  induction b with
  | zero => simp [smallDigits]
  | succ b ih =>
    let q := p^b
    have hq : 0 < q := pow_pos hp b
    have hb : (smallDigits p (b+1)).card ≤ ((smallDigits p b) ×ˢ range ((p+1)/2)).card := by
      apply card_le_card_of_injOn (fun x => (x % q, x / q))
      · intro x hx
        obtain ⟨hl, hh⟩ := mem_smallDigits.mp hx
        apply mem_product.mpr
        constructor
        · apply mem_smallDigits.mpr
          refine ⟨Nat.mod_lt _ hq, ?_⟩
          intro j hj
          have hj' : j < b := mem_range.mp hj
          have hd : p^(j+1) ∣ q := pow_dvd_pow _ (by omega)
          have hmod (y : ℕ) : y % (p^(j+1)) / p^j = y / p^j % p := by
            rw [pow_succ, Nat.mod_mul_right_div_self]
          rw [← hmod, Nat.mod_mod_of_dvd _ hd, hmod]
          exact hh j (mem_range.mpr (by omega))
        · have hb := hh b (mem_range.mpr (Nat.lt_succ_self _))
          change 2 * (x / q % p) < p at hb
          have hlt : x / q < p := (Nat.div_lt_iff_lt_mul hq).2 (by simpa [q, pow_succ, mul_comm] using hl)
          rw [Nat.mod_eq_of_lt hlt] at hb
          change x / q ∈ range ((p+1)/2)
          exact mem_range.mpr (by omega)
      · intro x _ y _ h
        have hl : x%q = y%q := congrArg Prod.fst h
        have hh : x/q = y/q := congrArg Prod.snd h
        calc
          x = q*(x/q) + x%q := (Nat.div_add_mod _ _).symm
          _ = q*(y/q) + y%q := by rw [hl,hh]
          _ = y := Nat.div_add_mod _ _
    rw [card_product, card_range] at hb
    rw [pow_succ]
    exact hb.trans (Nat.mul_le_mul_right _ ih)

private lemma gain (p r : ℕ) (hp : 2 ≤ p) :
    2^(4*r) * (smallDigits p (16*r)).card ≤ p^(16*r) := by
  have hd : 4*((p+1)/2) ≤ 3*p := by omega
  have h4 : 2 * ((p+1)/2)^4 ≤ p^4 := by
    have h := Nat.pow_le_pow_left hd 4
    rw [mul_pow,mul_pow] at h
    norm_num at h
    omega
  have hb : 2^4 * ((p+1)/2)^16 ≤ p^16 := by
    have hh := Nat.pow_le_pow_left h4 4
    rw [mul_pow, ← pow_mul, ← pow_mul] at hh
    exact hh
  calc
    _ ≤ 2^(4*r) * ((p+1)/2)^(16*r) := Nat.mul_le_mul_left _ (digits_card p _ (by omega))
    _ = (2^4 * ((p+1)/2)^16)^r := by rw [mul_pow, pow_mul, pow_mul]
    _ ≤ (p^16)^r := Nat.pow_le_pow_left hb _
    _ = _ := by rw [pow_mul]

private def noHigh (p b c x : ℕ) : Prop := ∀ j ∈ range b, 2 * (x / p^(c+j) % p) < p

private noncomputable def blockBad (p b c X : ℕ) : Finset ℕ := (range (2*X)).filter (noHigh p b c)

private lemma block_bound {p r c X : ℕ} (hp : 2 ≤ p) (hqX : p^(c+16*r) ≤ X) :
    2^(4*r) * (blockBad p (16*r) c X).card ≤ 3*X := by
  let b := 16*r
  change 2^(4*r) * (blockBad p b c X).card ≤ 3*X
  let q := p^c
  let v := p^b
  let w := q*v
  have hw : w ≤ X := by simpa [w,q,v,pow_add] using hqX
  have hq : 0 < q := pow_pos (by omega) _
  have hv : 0 < v := pow_pos (by omega) _
  have hh : (blockBad p b c X).card ≤
      (range (2*X/w+1) ×ˢ (range q ×ˢ smallDigits p b)).card := by
    apply card_le_card_of_injOn (fun x => (x/w, (x%q, (x/q)%v)))
    · intro x hx
      obtain ⟨hx0, hlow⟩ := mem_filter.mp hx
      have hx' : x < 2*X := mem_range.mp hx0
      apply mem_product.mpr
      refine ⟨mem_range.mpr (Nat.lt_succ_of_le (Nat.div_le_div_right hx'.le)), ?_⟩
      refine mem_product.mpr ⟨mem_range.mpr (Nat.mod_lt _ hq), mem_smallDigits.mpr ⟨Nat.mod_lt _ hv, ?_⟩⟩
      intro j hj
      have hj' : j < b := mem_range.mp hj
      have hd : p^(j+1) ∣ v := pow_dvd_pow _ (by omega)
      have hm (y : ℕ) : y % (p^(j+1)) / p^j = y / p^j % p := by
        rw [pow_succ, Nat.mod_mul_right_div_self]
      rw [← hm, Nat.mod_mod_of_dvd _ hd, hm, Nat.div_div_eq_div_mul, ← pow_add]
      exact hlow j hj
    · intro x _ y _ h
      have he : x/w = y/w := congrArg Prod.fst h
      have hm : x%q = y%q := congrArg (fun z : ℕ × ℕ × ℕ => z.2.1) h
      have hvv : (x/q)%v = (y/q)%v := congrArg (fun z : ℕ × ℕ × ℕ => z.2.2) h
      have hxy : x/q = y/q := by
        calc
          _ = v*(x/q/v) + (x/q)%v := (Nat.div_add_mod _ _).symm
          _ = v*(y/q/v) + (y/q)%v := by rw [Nat.div_div_eq_div_mul, Nat.div_div_eq_div_mul, he,hvv]
          _ = _ := Nat.div_add_mod _ _
      calc
        x = q*(x/q) + x%q := (Nat.div_add_mod _ _).symm
        _ = q*(y/q) + y%q := by rw [hm,hxy]
        _ = y := Nat.div_add_mod _ _
  simp only [card_range,card_product] at hh
  calc
    _ ≤ 2^(4*r) * ((2*X/w+1)*(q*(smallDigits p b).card)) := Nat.mul_le_mul_left _ hh
    _ = (2*X/w+1)*q*(2^(4*r)*(smallDigits p b).card) := by ring
    _ ≤ (2*X/w+1)*q*v := Nat.mul_le_mul_left _ (gain p r hp)
    _ = (2*X/w+1)*w := by rw [Nat.mul_assoc]
    _ ≤ 3*X := by
      rw [Nat.add_mul, one_mul]
      have h := Nat.div_mul_le_self (2*X) w
      omega

private lemma high_carry {n p j : ℕ} (hp : p.Prime) (h : p ≤ 2*(n / p^j % p)) :
    j+1 ∈ (Ico 1 (Nat.log p (n+n)+1)).filter (fun a => p^a ≤ n%p^a+n%p^a) := by
  have hd : n % p^(j+1) / p^j = n / p^j % p := by rw [pow_succ, Nat.mod_mul_right_div_self]
  have hh : p^(j+1) ≤ n % p^(j+1) + n % p^(j+1) := by
    have hv := Nat.mul_le_mul_left (p^j) h
    rw [← hd] at hv
    rw [pow_succ] at hv ⊢
    have hb := Nat.mul_div_le (n%(p^j*p)) (p^j)
    nlinarith only [hv,hb]
  have hle : p^(j+1) ≤ n+n := hh.trans (Nat.add_le_add (Nat.mod_le _ _) (Nat.mod_le _ _))
  have hpos : n+n ≠ 0 := (lt_of_lt_of_le (pow_pos hp.pos _) hle).ne'
  have hj : j+1 ≤ Nat.log p (n+n) := (Nat.le_log_iff_pow_le hp.one_lt hpos).2 hle
  exact mem_filter.mpr ⟨mem_Ico.mpr ⟨by omega,by omega⟩,hh⟩

private lemma covers_low {p n e b X : ℕ} (hp : p.Prime) (_hb : 0 < b) (hx : n < 2*X)
    (hval : n.centralBinom.factorization p < e) :
    n ∈ (range e).biUnion (fun j => blockBad p b (b*j) X) := by
  by_contra hn
  have h (j : ℕ) (hj : j < e) : ∃ t ∈ range b, p ≤ 2*(n / p^(b*j+t) % p) := by
    by_contra! h
    apply hn
    exact mem_biUnion.mpr ⟨j,mem_range.mpr hj,mem_filter.mpr ⟨mem_range.mpr hx,h⟩⟩
  have ht (j : ℕ) (hj : j < e) := (h j hj).choose_spec
  let u (j : ℕ) := if hj : j < e then b*j+(h j hj).choose+1 else 0
  have hcard : e ≤ ((Ico 1 (Nat.log p (n+n)+1)).filter
      (fun a => p^a ≤ n%p^a+n%p^a)).card := by
    rw [← card_range e]
    apply card_le_card_of_injOn u
    · intro j hj
      have h' := mem_range.mp hj
      change u j ∈ (Ico 1 (Nat.log p (n+n)+1)).filter (fun a => p^a ≤ n%p^a+n%p^a)
      simpa only [u,dif_pos h'] using high_carry hp (ht j h').2
    · intro i hi j hj hij
      have hil := mem_range.mp hi
      have hjl := mem_range.mp hj
      have hi' := mem_range.mp (ht i hil).1
      have hj' := mem_range.mp (ht j hjl).1
      simp only [u,dif_pos hil,dif_pos hjl] at hij
      by_contra hne
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · have hb' := Nat.mul_le_mul_left b (show i+1 ≤ j by omega)
        rw [Nat.mul_add, mul_one] at hb'
        omega
      · have hb' := Nat.mul_le_mul_left b (show j+1 ≤ i by omega)
        rw [Nat.mul_add, mul_one] at hb'
        omega
  have hpos : n.centralBinom.factorization p = ((Ico 1 (Nat.log p (n+n)+1)).filter
      (fun a => p^a ≤ n%p^a+n%p^a)).card := by
    rw [Nat.centralBinom_eq_two_mul_choose,two_mul,Nat.factorization_choose' hp (Nat.lt_succ_self _)]
  exact (not_lt_of_ge hcard) (hpos ▸ hval)

end StrexpWindows

namespace StrexpWindows
private theorem square_step (N j : ℕ) (hj : 0 < j) :
    N/(j+1) + N/(j+1)^2 ≤ N/j := by
  apply (Nat.le_div_iff_mul_le hj).mpr
  have h:=Nat.div_mul_le_self (N/(j+1)) (j+1)
  rw [Nat.div_div_eq_div_mul, ←pow_two] at h
  have h' := Nat.div_mul_le_self N (j+1)
  nlinarith only [h,h',Nat.zero_le (N/(j+1)^2)]

private theorem square_telescope (N T l : ℕ) (hT : 0 < T) :
    (∑ j ∈ range l, N/(T+j+1)^2) + N/(T+l) ≤ N/T := by
  induction l with
  | zero => simp
  | succ l ih =>
    rw [sum_range_succ]
    have step:=square_step N (T+l) (by omega)
    rw [show T+(l+1)=T+l+1 by omega]
    omega

/-- Specialized to a single positive site: the large-square tail costs at most X/T. -/
private theorem square_sites (X T : ℕ) (hT : 0 < T) :
    ∃ E : Finset ℕ, E.card ≤ X/T ∧ ∀ x < X, 0 < x → ∀ p > T, p^2 ∣ x → x ∈ E := by
  let line := fun j : ℕ => (Icc 1 (X/(T+j+1)^2)).image ((T+j+1)^2 * ·)
  refine ⟨(range X).biUnion line, ?_, ?_⟩
  · calc
      _ ≤ ∑ j ∈ range X, (line j).card := card_biUnion_le
      _ ≤ ∑ j ∈ range X, X/(T+j+1)^2 := sum_le_sum fun j _ => by
        simpa [line, Nat.card_Icc] using
          (card_image_le (s := Icc 1 (X/(T+j+1)^2)) (f := ((T+j+1)^2 * ·)))
      _ ≤ X/T := (Nat.le_add_right _ _).trans (square_telescope X T X hT)
  · intro x hx hpos p hp hd
    have pp := Nat.le_of_dvd hpos ((dvd_pow_self p (by decide : 2 ≠ 0)).trans hd)
    let j := p-(T+1)
    have ej : T+j+1 = p := by dsimp [j]; omega
    apply mem_biUnion.mpr
    refine ⟨j, mem_range.mpr (by dsimp [j]; omega), ?_⟩
    dsimp [line]; rw [ej]
    exact mem_image.mpr ⟨x/p^2, mem_Icc.mpr ⟨Nat.div_pos (Nat.le_of_dvd hpos hd) (pow_pos (by omega : 0 < p) 2),
      Nat.div_le_div_right hx.le⟩, (Nat.mul_comm ..).trans (Nat.div_mul_cancel hd)⟩

end StrexpWindows
namespace StrexpWindows

private def exactMultiples (d X : ℕ) : Finset ℕ := (Icc 1 (2*X/d)).image (fun a => a*d)

private lemma mem_exactMultiples {d X n : ℕ} (hd : 0 < d) (hn : 0 < n) (hX : n < 2*X)
    (hdiv : d ∣ n) : n ∈ exactMultiples d X := by
  refine mem_image.mpr ⟨n/d,mem_Icc.mpr ⟨?_,Nat.div_le_div_right hX.le⟩,Nat.div_mul_cancel hdiv⟩
  exact Nat.div_pos (Nat.le_of_dvd hn hdiv) hd

private lemma multiples_bound {d X D : ℕ} (h : D ≤ d) : D * (exactMultiples d X).card ≤ 2*X := by
  have hcard : (exactMultiples d X).card ≤ 2*X/d := by
    simpa [exactMultiples,Nat.card_Icc] using
      (card_image_le (s := Icc 1 (2*X/d)) (f := fun a => a*d))
  calc
    _ ≤ d*(2*X/d) := Nat.mul_le_mul h hcard
    _ ≤ _ := Nat.mul_div_le _ _

private lemma sum_cover {a b : ℕ} (s : Finset ℕ) (g : ℕ → Finset ℕ)
    (h : ∀ i ∈ s, a*(g i).card ≤ b) : a*(s.biUnion g).card ≤ s.card*b := by
  classical
  calc
    _ ≤ a*∑ i ∈ s, (g i).card := Nat.mul_le_mul_left _ card_biUnion_le
    _ = ∑ i ∈ s, a*(g i).card := mul_sum ..
    _ ≤ ∑ _i ∈ s, b := sum_le_sum h
    _ = _ := by simp

end StrexpWindows
namespace OneSite396
open Finset Filter Real CodeWhale44.Dyadic396
open scoped Classical Topology

private def digitCut : ℕ := 1000^5120

private lemma smallInto {U : Finset ℕ} {Y n p : ℕ} (hpu : p ∈ U) (hp : p.Prime)
    (hn0 : 0 < n) (hny : n < 2*Y) (hbad : n.centralBinom.factorization p < n.factorization p) :
    n ∈ (U.biUnion (fun q => StrexpWindows.exactMultiples (q^32) Y)) ∪
      (U.biUnion fun q => (range 32).biUnion fun j => StrexpWindows.blockBad q 160 (160*j) Y) := by
  by_cases h : 32 ≤ n.factorization p
  · have hdiv : p^32 ∣ n := (hp.pow_dvd_iff_le_factorization hn0.ne').2 h
    apply mem_union_left
    exact mem_biUnion.mpr ⟨p,hpu,StrexpWindows.mem_exactMultiples (d := p^32) (pow_pos hp.pos _) hn0 hny hdiv⟩
  · have hb : n.centralBinom.factorization p < 32 := hbad.trans (Nat.lt_of_not_ge h)
    apply mem_union_right
    exact mem_biUnion.mpr ⟨p,hpu,StrexpWindows.covers_low hp (by decide : 0 < 160) hny hb⟩

private lemma smallCoverAux {X : ℕ} (hX : digitCut ≤ X) (hX1 : 1 ≤ X)
    (U : Finset ℕ) (hU : U.card ≤ 1000)
    (hpr : ∀ p ∈ U, p.Prime ∧ p < 1000)
    (hmem : ∀ p : ℕ, p.Prime → p < 1000 → p ∈ U) :
    ∃ E : Finset ℕ, 1000*E.card ≤ X ∧ ∀ n ∈ between X,
      ∀ p : ℕ, p.Prime → p < 1000 → n.centralBinom.factorization p < n.factorization p → n ∈ E := by
  let Y := X+1
  let V := U.biUnion fun p => StrexpWindows.exactMultiples (p^32) Y
  let C := U.biUnion fun p => (range 32).biUnion fun j => StrexpWindows.blockBad p 160 (160*j) Y
  let E := V ∪ C
  have hY : Y ≤ 2*X := by dsimp [Y]; omega
  have vbound : 2^32 * V.card ≤ 4000*X := calc
    _ ≤ U.card*(2*Y) := StrexpWindows.sum_cover _ _ (by
      intro p hp
      exact StrexpWindows.multiples_bound (Nat.pow_le_pow_left (hpr p hp).1.two_le _))
    _ ≤ 1000*(2*(2*X)) := Nat.mul_le_mul hU (Nat.mul_le_mul_left 2 hY)
    _ = _ := by ring
  have cbound : 2^32 * C.card ≤ 192000*X := calc
    _ ≤ U.card*(32*(3*Y)) := StrexpWindows.sum_cover _ _ (by
      intro p hp
      obtain ⟨hp',hp0⟩ := hpr p hp
      simpa only [card_range] using (StrexpWindows.sum_cover (a := 2^32) (b := 3*Y)
        (range 32) (fun j => StrexpWindows.blockBad p 160 (160*j) Y) (by
        intro j hj
        have hs : p^(160*j+16*10) ≤ Y := calc
          _ ≤ 1000^(160*j+16*10) := Nat.pow_le_pow_left hp0.le _
          _ ≤ digitCut := by
            have hj' : j < 32 := mem_range.mp hj
            have hpow : 160*j+16*10 ≤ 5120 := by omega
            exact Nat.pow_le_pow_right (by decide : 0 < 1000) hpow
          _ ≤ Y := hX.trans (Nat.le_succ _)
        have hh := StrexpWindows.block_bound hp'.two_le hs
        refine (Nat.mul_le_mul_right _ (show (2:ℕ)^32 ≤ 2^(4*10) by decide)).trans ?_
        exact hh)))
    _ ≤ 1000*(32*(3*(2*X))) := Nat.mul_le_mul hU (Nat.mul_le_mul_left 32 (Nat.mul_le_mul_left 3 hY))
    _ = _ := by ring
  refine ⟨E,?_,?_⟩
  · have h : 2^32*E.card ≤ 196000*X := calc
      _ ≤ 2^32*(V.card+C.card) := Nat.mul_le_mul_left _ (card_union_le V C)
      _ = 2^32*V.card+2^32*C.card := Nat.mul_add ..
      _ ≤ 4000*X+192000*X := Nat.add_le_add vbound cbound
      _ = _ := by ring
    have bound : 196000*(1000*E.card) ≤ 196000*X := calc
      _ = (196000*1000)*E.card := by ring
      _ ≤ 2^32*E.card := Nat.mul_le_mul_right _ (by decide)
      _ ≤ _ := h
    exact Nat.le_of_mul_le_mul_left bound (by decide)
  · clear hX hU hY vbound cbound hpr
    intro n hn p hp hpl hbad
    have hxy : X < n ∧ n ≤ 2*X := Finset.mem_Ioc.mp (show n ∈ Ioc X (2*X) from hn)
    have hlo := hxy.1
    have hhi := hxy.2
    have hn0 : 0 < n := by omega
    have hny : n < 2*Y := by dsimp [Y]; omega
    have hpu : p ∈ U := hmem p hp hpl
    exact smallInto (U := U) (Y := Y) hpu hp hn0 hny hbad

private lemma smallCover {X : ℕ} (hX : digitCut ≤ X) (hX1 : 1 ≤ X) :
    ∃ E : Finset ℕ, 1000*E.card ≤ X ∧ ∀ n ∈ between X,
      ∀ p : ℕ, p.Prime → p < 1000 → n.centralBinom.factorization p < n.factorization p → n ∈ E := by
  refine smallCoverAux hX hX1 ((range 1000).filter Nat.Prime) ?_ ?_ ?_
  · exact (card_filter_le _ _).trans_eq (card_range _)
  · intro p hp
    exact ⟨(mem_filter.mp hp).2,mem_range.mp (mem_filter.mp hp).1⟩
  · intro p hp hlt
    exact mem_filter.mpr ⟨mem_range.mpr hlt,hp⟩

private lemma repeatCover {X : ℕ} (hX : 2 ≤ X) :
    ∃ E : Finset ℕ, 1000*E.card ≤ 3*X ∧ ∀ n ∈ between X,
      ∀ p : ℕ, p.Prime → 1000 ≤ p → 2 ≤ n.factorization p → n ∈ E := by
  obtain ⟨E,hE,hcov⟩ := StrexpWindows.square_sites (2*X+1) 999 (by decide)
  have hb : 999*E.card ≤ 2*X+1 := (Nat.mul_le_mul_left 999 hE).trans (Nat.mul_div_le _ _)
  refine ⟨E, by omega, ?_⟩
  intro n hn p hp hbig hval
  obtain ⟨hlo,hhi⟩ := mem_Ioc.mp (show n ∈ Ioc X (2*X) from hn)
  have hpos : 0 < n := by omega
  exact hcov _ (by omega) hpos _ (by omega) ((hp.pow_dvd_iff_le_factorization hpos.ne').2 hval)

end OneSite396
namespace OneSite396
open Finset Filter Real CodeWhale44.Dyadic396
open scoped Classical Topology

private noncomputable def largeBad (X : ℕ) := (between X).filter fun n => (obstructions n).Nonempty
private noncomputable def midBad (k X : ℕ) :=
  ((digitBand k X).filter (1000 ≤ ·)).biUnion fun p => RareWindows.blockBad X p (k-1)
private noncomputable def mediumBad (X : ℕ) := (Icc 3 20).biUnion fun k => midBad k X
private noncomputable def tailBad (X : ℕ) := (tailBand X).biUnion fun p =>
  RareWindows.blockBad X p (Nat.log p (4*X)-1)

private lemma simplePrimeCover {X n p : ℕ} (hX : 0 < X) (hn : n ∈ between X)
    (hp : p.Prime) (hbig : 1000 ≤ p) (hdiv : p ∣ n) (hv : n.centralBinom.factorization p = 0) :
    n ∈ largeBad X ∨ n ∈ mediumBad X ∨ n ∈ tailBad X := by
  obtain ⟨hl,hu⟩ := mem_Ioc.mp hn
  have hn0 : 0 < n := by omega
  have hno (j : ℕ) (hj : 1 ≤ j) : 2*(n%p^j) < p^j := by
    by_contra! h
    have hlp : p^j ≤ n+n := by have hm := Nat.mod_le n (p^j); omega
    have hlj := (Nat.le_log_iff_pow_le hp.one_lt (by omega : n+n ≠ 0)).2 hlp
    have hcard : ((Ico 1 (Nat.log p (n+n)+1)).filter
        (fun a => p^a ≤ n%p^a+n%p^a)).card = 0 := by
      rw [← hv, Nat.centralBinom_eq_two_mul_choose,two_mul,Nat.factorization_choose' hp (Nat.lt_succ_self _)]
    have hjm : j ∈ (Ico 1 (Nat.log p (n+n)+1)).filter
        (fun a => p^a ≤ n%p^a+n%p^a) := mem_filter.mpr ⟨mem_Ico.mpr ⟨hj,by omega⟩,by omega⟩
    have hpos := card_pos.mpr ⟨j,hjm⟩
    omega
  let k := Nat.log p (4*X)
  by_cases hk : k < 3
  · left
    refine mem_filter.mpr ⟨hn,p,mem_filter.mpr ⟨Nat.mem_primeFactors.mpr ⟨hp,hdiv,hn0.ne'⟩,?_,?_,?_⟩⟩
    · omega
    · have h := (Nat.log_lt_iff_lt_pow hp.one_lt (by omega : 4*X ≠ 0)).1 hk
      omega
    · have hno2 := hno 2 (by decide)
      have hn2 : n % p^2 / p = (n/p)%p := by rw [pow_two,Nat.mod_mul_right_div_self]
      have h := Nat.mul_div_le (n%p^2) p
      rw [hn2] at h
      by_contra! hle
      have hm := Nat.mul_le_mul_left p hle
      rw [pow_two] at hno2 h
      nlinarith only [h,hm,hno2]
  · have hk3 : 3 ≤ k := Nat.le_of_not_gt hk
    have hb : n ∈ RareWindows.blockBad X p (k-1) := RareWindows.mem_blockBad.mpr ⟨hn,hdiv,fun j hj => hno j (mem_Icc.mp hj).1⟩
    by_cases h : k ≤ 20
    · exact Or.inr (Or.inl (mem_biUnion.mpr ⟨k,mem_Icc.mpr ⟨hk3,h⟩,mem_biUnion.mpr
        ⟨p,mem_filter.mpr ⟨(bandLog hX (by omega)).2 ⟨hp,rfl⟩,hbig⟩,hb⟩⟩))
    · have ptop := Nat.le_of_dvd hn0 hdiv
      have hmem : p ∈ tailBand X := mem_filter.mpr ⟨mem_filter.mpr ⟨mem_Ioc.mpr ⟨hp.pos,by omega⟩,hp⟩,hbig,by change 21 ≤ k; omega⟩
      exact Or.inr (Or.inr (mem_biUnion.mpr ⟨p,hmem,hb⟩))

private lemma basicCover {X : ℕ} (hX : 0 < X) (S R : Finset ℕ)
    (hs : ∀ n ∈ between X, ∀ p : ℕ, p.Prime → p < 1000 → n.centralBinom.factorization p < n.factorization p → n ∈ S)
    (hr : ∀ n ∈ between X, ∀ p : ℕ, p.Prime → 1000 ≤ p → 2 ≤ n.factorization p → n ∈ R) :
    ((between X).filter fun n => ¬n ∣ n.centralBinom) ⊆
      (((largeBad X ∪ mediumBad X) ∪ tailBad X) ∪ S) ∪ R := by
  intro n hn
  obtain ⟨hm,hbad⟩ := mem_filter.mp hn
  have hn0 : n ≠ 0 := by have h := (mem_Ioc.mp hm).1; omega
  have hex : ∃ p : ℕ, n.centralBinom.factorization p < n.factorization p := by
    by_contra! hnexp
    apply hbad
    exact (Nat.factorization_le_iff_dvd hn0 (Nat.centralBinom_ne_zero _)).mp (fun p => hnexp p)
  obtain ⟨p,hp⟩ := hex
  have pos : 0 < n.factorization p := by omega
  have pn : p.Prime := by
    by_contra! h
    have hzero := Nat.factorization_eq_zero_of_not_prime n h
    omega
  by_cases hps : p < 1000
  · exact mem_union_left _ (mem_union_right _ (hs n hm p pn hps hp))
  have big : 1000 ≤ p := Nat.le_of_not_gt hps
  by_cases hv : 2 ≤ n.factorization p
  · exact mem_union_right _ (hr n hm p pn big hv)
  have hc : n.centralBinom.factorization p = 0 := by omega
  have hd : p ∣ n := (pn.dvd_iff_one_le_factorization hn0).2 pos
  apply mem_union_left
  apply mem_union_left
  obtain hh | hh | hh := simplePrimeCover hX hm pn big hd hc
  · exact mem_union_left _ (mem_union_left _ hh)
  · exact mem_union_left _ (mem_union_right _ hh)
  · exact mem_union_right _ hh

private lemma large_count (X : ℕ) : (largeBad X).card + standardPairs X = standardFirst X := by
  unfold largeBad standardPairs standardFirst
  rw [card_filter,← sum_add_distrib]
  apply sum_congr rfl
  intro m _
  have h := at_most_two m
  have hI : ((if (obstructions m).Nonempty then 1 else 0) : ℕ) + pairWeight m = (obstructions m).card := by
    unfold pairWeight
    have cases : (obstructions m).card = 0 ∨ (obstructions m).card = 1 ∨ (obstructions m).card = 2 := by omega
    rcases cases with hc | hc | hc
    · have hnot : ¬(obstructions m).Nonempty := fun hne => (Nat.not_lt_zero 0) (hc ▸ card_pos.mpr hne)
      rw [if_neg hnot,hc]; decide
    · have hne : (obstructions m).Nonempty := card_pos.mp (by omega)
      rw [if_pos hne,hc]; decide
    · have hne : (obstructions m).Nonempty := card_pos.mp (by omega)
      rw [if_pos hne,hc]; decide
  exact hI

private lemma medium_count {X : ℕ} (hp : 0 < (X:ℝ)) :
    ((mediumBad X).card : ℝ) / X ≤ ∑ k ∈ Icc 3 20, bandMoment k X := by
  have h : (mediumBad X).card ≤ ∑ k ∈ Icc 3 20,
      ∑ p ∈ (digitBand k X).filter (1000 ≤ ·), (RareWindows.blockBad X p (k-1)).card :=
    (card_biUnion_le).trans (sum_le_sum fun _ _ => card_biUnion_le)
  unfold bandMoment
  rw [← sum_div]
  exact div_le_div_of_nonneg_right (by exact_mod_cast h) hp.le

private lemma tail_count {X : ℕ} (hp : 0 < (X:ℝ)) :
    ((tailBad X).card : ℝ) / X ≤ tailMoment X := by
  have h : (tailBad X).card ≤ ∑ p ∈ tailBand X,
      (RareWindows.blockBad X p (Nat.log p (4*X)-1)).card := card_biUnion_le
  unfold tailMoment
  exact div_le_div_of_nonneg_right (by exact_mod_cast h) hp.le

end OneSite396
namespace OneSite396
open Finset Filter Real CodeWhale44.Dyadic396
open scoped Classical Topology

private noncomputable def bandMajor (k X : ℕ) : ℝ :=
  decay^(k-1) * bandMass (bandLo k) (bandHi k) (4*X) +
  4 * (Nat.primeCounting ⌊((4*X:ℕ):ℝ)^bandHi k⌋₊ : ℝ) / (((4*X:ℕ):ℝ)^bandHi k)

private lemma eventualMajor : ∀ᶠ X : ℕ in atTop,
    (standardFirst X : ℝ)/X + (∑ k ∈ Icc 3 20, bandMajor k X) + 220*decay^20 < 1018/1000 := by
  have hm := tendsto_finsetSum (Icc 3 20) (fun k hk => bandUpperLimit (k:=k) (by have h := (mem_Icc.mp hk).1; omega))
  have hs := (standard_first_limit.add hm).add_const (220*decay^20)
  have hlt : log (3/2)/2 + log 2 +
      (∑ k ∈ Icc (3 : ℕ) 20, decay^(k-1)*log (((k:ℝ)+1)/k)) + 220*decay^20 < 1018/1000 := by
    rw [add_comm (log (3/2)/2) (log 2)]
    exact firstMass
  exact hs.eventually (eventually_lt_nhds hlt)

private noncomputable def goodBetween (X : ℕ) := (between X).filter fun n => n ∣ n.centralBinom

private lemma eventualDensity : ∀ᶠ X : ℕ in atTop, X ≤ 1000*(goodBetween X).card := by
  filter_upwards [eventualMajor,eventualPairLower,eventually_ge_atTop digitCut,eventually_ge_atTop (2:ℕ)]
    with X hmaj hpairs hcut hX
  have hx : 0 < X := by omega
  have hxR : (0:ℝ) < X := by exact_mod_cast hx
  obtain ⟨S,hS,hs⟩ := smallCover hcut (by omega)
  obtain ⟨R,hR,hr⟩ := repeatCover hX
  let B := (between X).filter fun n => ¬n ∣ n.centralBinom
  have cov : B ⊆ (((largeBad X ∪ mediumBad X) ∪ tailBad X) ∪ S) ∪ R := basicCover hx S R hs hr
  have hc : B.card ≤ (largeBad X).card + (mediumBad X).card + (tailBad X).card + S.card + R.card := by
    refine (card_le_card cov).trans ((card_union_le _ _).trans (Nat.add_le_add_right ?_ _))
    refine (card_union_le _ _).trans (Nat.add_le_add_right ?_ _)
    refine (card_union_le _ _).trans (Nat.add_le_add_right ?_ _)
    exact card_union_le _ _
  have hcR : (B.card : ℝ)/X ≤ (↑(largeBad X).card:ℝ)/X + (↑(mediumBad X).card:ℝ)/X +
      (↑(tailBad X).card:ℝ)/X + (S.card:ℝ)/X + (R.card:ℝ)/X := by
    simp only [←add_div]
    exact div_le_div_of_nonneg_right (by exact_mod_cast hc) hxR.le
  have hL : (↑(largeBad X).card:ℝ)/X + (standardPairs X:ℝ)/X = (standardFirst X:ℝ)/X := by
    rw [←add_div]
    congr 1
    exact_mod_cast large_count X
  have hM : (↑(mediumBad X).card:ℝ)/X ≤ ∑ k ∈ Icc 3 20, bandMajor k X :=
    (medium_count hxR).trans (sum_le_sum fun k hk => bandMomentUpper hx (by have h := (mem_Icc.mp hk).1; omega))
  have hT := (tail_count hxR).trans (tailMomentUpper hx)
  have hSr : (S.card:ℝ)/X ≤ 1/1000 := by
    apply (div_le_iff₀ hxR).2
    have h : (1000:ℝ)*(S.card:ℝ) ≤ X := by exact_mod_cast hS
    linarith
  have hRr : (R.card:ℝ)/X ≤ 3/1000 := by
    apply (div_le_iff₀ hxR).2
    have h : (1000:ℝ)*(R.card:ℝ) ≤ 3*(X:ℝ) := by exact_mod_cast hR
    linarith
  have hnorm : (B.card:ℝ)/X ≤ 999/1000 := by linarith only [hcR,hL,hM,hT,hSr,hRr,hmaj,hpairs]
  have hB := (div_le_iff₀ hxR).mp hnorm
  have hsum : (goodBetween X).card + B.card = X := by
    have hi : (between X).card = X := by rw [between,Nat.card_Ioc]; omega
    exact (card_filter_add_card_filter_not (s := between X) (fun n => n ∣ n.centralBinom)).trans hi
  have hsumR : ((goodBetween X).card:ℝ)+(B.card:ℝ)=X := by exact_mod_cast hsum
  have hG : (X:ℝ) ≤ 1000*((goodBetween X).card:ℝ) := by linarith only [hB,hsumR]
  exact_mod_cast hG

private lemma oneSiteDensity : ∃ C : ℕ, 0 < C ∧ ∃ M : ℕ, ∀ N ≥ M,
    N ≤ C*((range N).filter fun n => n ∣ n.centralBinom).card := by
  obtain ⟨M,hM⟩ := eventually_atTop.mp eventualDensity
  refine ⟨4000,by decide,3*M+6,?_⟩
  intro N hN
  let X := N/3
  have hX : M ≤ X := by dsimp [X]; omega
  have hX2 : 2 ≤ X := by dsimp [X]; omega
  have h2 : 2*X < N := by dsimp [X]; omega
  have h4 : N ≤ 4*X := by dsimp [X]; omega
  have hsub : goodBetween X ⊆ ((range N).filter fun n => n ∣ n.centralBinom) := by
    intro n hn
    obtain ⟨hb,hd⟩ := mem_filter.mp hn
    exact mem_filter.mpr ⟨mem_range.mpr ((mem_Ioc.mp hb).2.trans_lt h2),hd⟩
  calc
    N ≤ 4*X := h4
    _ ≤ 4*(1000*(goodBetween X).card) := Nat.mul_le_mul_left _ (hM X hX)
    _ ≤ 4*(1000*((range N).filter fun n => n ∣ n.centralBinom).card) :=
       Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (card_le_card hsub))
    _ = _ := by ring

end OneSite396

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R5_H3_R1_H3_R2_H2_R2_H1_R1.H1 :=
  OneSite396.oneSiteDensity
