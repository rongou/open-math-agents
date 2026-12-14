import OMAReductions.R_wp_regularity_of_solutions_of_vlasov_maxwell_equations_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1

-- Source: reductions/wp-regularity-of-solutions-of-vlasov-maxwell-equations.R1.H1.R1.H1.R1.H2.R1.H1.R1.H1.R1.H1.R1.H1.R1.H1.R1.H2.R1.lean
-- Modified to use exact interval lengths and estimate the dominant term separately.
/- Physical finite-prefix adaptation of OpenAI, openai/math@3344da59991ed94f9ba711217b29c1d760badfa6. Modified for SI units and finitely many species.
Credit: @my-other-github-account
Apache License
                           Version 2.0, January 2004
                        http://www.apache.org/licenses/

   TERMS AND CONDITIONS FOR USE, REPRODUCTION, AND DISTRIBUTION

   1. Definitions.

      'License' shall mean the terms and conditions for use, reproduction,
      and distribution as defined by Sections 1 through 9 of this document.

      'Licensor' shall mean the copyright owner or entity authorized by
      the copyright owner that is granting the License.

      'Legal Entity' shall mean the union of the acting entity and all
      other entities that control, are controlled by, or are under common
      control with that entity. For the purposes of this definition,
      'control' means (i) the power, direct or indirect, to cause the
      direction or management of such entity, whether by contract or
      otherwise, or (ii) ownership of fifty percent (50%) or more of the
      outstanding shares, or (iii) beneficial ownership of such entity.

      'You' (or 'Your') shall mean an individual or Legal Entity
      exercising permissions granted by this License.

      'Source' form shall mean the preferred form for making modifications,
      including but not limited to software source code, documentation
      source, and configuration files.

      'Object' form shall mean any form resulting from mechanical
      transformation or translation of a Source form, including but
      not limited to compiled object code, generated documentation,
      and conversions to other media types.

      'Work' shall mean the work of authorship, whether in Source or
      Object form, made available under the License, as indicated by a
      copyright notice that is included in or attached to the work
      (an example is provided in the Appendix below).

      'Derivative Works' shall mean any work, whether in Source or Object
      form, that is based on (or derived from) the Work and for which the
      editorial revisions, annotations, elaborations, or other modifications
      represent, as a whole, an original work of authorship. For the purposes
      of this License, Derivative Works shall not include works that remain
      separable from, or merely link (or bind by name) to the interfaces of,
      the Work and Derivative Works thereof.

      'Contribution' shall mean any work of authorship, including
      the original version of the Work and any modifications or additions
      to that Work or Derivative Works thereof, that is intentionally
      submitted to Licensor for inclusion in the Work by the copyright owner
      or by an individual or Legal Entity authorized to submit on behalf of
      the copyright owner. For the purposes of this definition, 'submitted'
      means any form of electronic, verbal, or written communication sent
      to the Licensor or its representatives, including but not limited to
      communication on electronic mailing lists, source code control systems,
      and issue tracking systems that are managed by, or on behalf of, the
      Licensor for the purpose of discussing and improving the Work, but
      excluding communication that is conspicuously marked or otherwise
      designated in writing by the copyright owner as 'Not a Contribution.'

      'Contributor' shall mean Licensor and any individual or Legal Entity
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

      (d) If the Work includes a 'NOTICE' text file as part of its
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
      Contributor provides its Contributions) on an 'AS IS' BASIS,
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
      boilerplate notice, with the fields enclosed by brackets '[]'
      replaced with your own identifying information. (Don't include
      the brackets!)  The text should be enclosed in the appropriate
      comment syntax for the file format. We also recommend that a
      file or class name and description of purpose be included on the
      same 'printed page' as the copyright notice for easier
      identification within third-party archives.

   Copyright [yyyy] [name of copyright owner]

   Licensed under the Apache License, Version 2.0 (the 'License');
   you may not use this file except in compliance with the License.
   You may obtain a copy of the License at

       http://www.apache.org/licenses/LICENSE-2.0

   Unless required by applicable law or agreed to in writing, software
   distributed under the License is distributed on an 'AS IS' BASIS,
   WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied.
   See the License for the specific language governing permissions and
   limitations under the License.
-/

namespace OMA.R_wp_regularity_of_solutions_of_vlasov_maxwell_equations_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1
open OMA.S_wp_regularity_of_solutions_of_vlasov_maxwell_equations MeasureTheory Set Filter
open scoped ContDiff ENNReal
noncomputable section

private def Band (test : ℝ → ℝ → Prop) (size : ℝ → ℝ → ℝ) : Prop := ∀(f₀:Phase→ℝ)(E₀ H:ℝ),ContDiff ℝ ∞ f₀→ HasCompactSupport f₀→(∀ z,0≤f₀ z)→0≤E₀→
let q:=fun p:Vec=>Real.sqrt (1+‖p‖^2);let v:=fun p=>(q p)⁻¹ • p
let dot:=fun (g h:Vec)=>∑ m,g m*h m;let μ:=(volume:Measure Vec).toSphere;let e:=ENNReal.ofReal
∃ C≥(0:ℝ),∀ M A P:ℝ,1≤M→1≤A→1≤P→1≤Real.log (2+P)→
∀(f:Density)(E B:Field)(T:ℝ)(G:Phase→ℝ→Phase)(Z:ℝ→Phase),0<T→T≤H→
let J:=Icc 0 T;let L:=Real.log (2+P)
let ib:=(fun (u:ℝ→Vec)=>∀(n:ℕ) a b,0≤a→a≤b→b≤T→(∀ t∈Icc a b,q (u t)∈Icc (2^n/8) (8*2^n))→‖u b-u a‖≤M*P*Real.sqrt (b-a)+A*(b-a)*(P^2*L/2^n))
(∀ y,G y 0=y)→(∀ y,∀ t∈J,HasDerivWithinAt (G y) (v (G y t).2,E (t,(G y t).1)+cross (v (G y t).2) (B (t,(G y t).1))) J t)→
(∀ t∈J,Function.Surjective (G · t))→(∀ y,∀ t∈J,f (t,G y t)=f₀ y)→
ContDiffOn ℝ ∞ f (densitySlab T)→(∃ K:Set Phase,IsCompact K∧∀ t∈J,tsupport (fun z=>f (t,z))⊆K)→
ContDiffOn ℝ ∞ E (fieldSlab T)→ ContDiffOn ℝ ∞ B (fieldSlab T)→
(∀ t∈J,(∫⁻z:Phase,e (q z.2*f (t,z)))≤e E₀)→
(∀ t∈J,∀ x:Vec,(∫⁻r in Icc 0 t,∫⁻n,e ((t-r)^2*(‖E (r,x-(t-r) • n.1)+cross n.1 (B (r,x-(t-r) • n.1))‖+|dot n.1 (B (r,x-(t-r) • n.1))|)^2) ∂μ)≤e (4*E₀))→
(∀ t∈J,(∫⁻x:Vec,e (‖B (t,x)‖^2))≤e (2*E₀))→
ContinuousOn Z J→(∀ t∈J,HasDerivWithinAt (fun r=>(Z r).1) (v (Z t).2) J t)→
(∀ t∈J,∀ y:Phase,0≤f (t,y))→
∀ a b w:ℝ,0≤a→b≤T→a<b→1≤w→w≤P→b-a≤(w/P)^2→
(∀ t∈J,∀ y:Phase,f (t,y)≠0→1024*q y.2≤P)→(∀ t∈Icc a b,q (Z t).2∈Icc (w/8) (8*w))→
ib (fun t=>(Z t).2)→(∀ y∈tsupport f₀,ib (fun t=>(G y t).2))→
let X:=P*Real.sqrt (b-a)
let Y:=(M+Real.sqrt A)*(b-a)*P^2*L/w
test X Y→
(∫⁻t in Icc a b,∫⁻u in Ioo 0 t,∫⁻n,∫⁻p:Vec,(let l:=v (Z t).2;let y:=(Z t).1-(t-u) • n.1;let d:=1-dot n.1 (v p);let D:=1-dot n.1 l;if 4096*d≤D then e (|f (u,y,p)| *((t-u)*Real.sqrt D/q p)*((‖E (u,y)+cross n.1 (B (u,y))‖+|dot n.1 (B (u,y))|)/d)) else 0) ∂volume ∂μ)≤e (C*Real.sqrt w*size X Y)

/-- The two terms at the actual interval length each fit the budget
at any larger admissible length. -/
private theorem budget {M A P L w t I : ℝ}
    (hm : 1 ≤ M) (hp : 1 ≤ P) (hl : 1 ≤ L) (hw : 1 ≤ w) (ht : t ≤ I) (hi : 0 < I) :
    let X := P * Real.sqrt t
    let Y := (M + Real.sqrt A) * t * P^2 * L / w
    let B := P * Real.sqrt I + (M + Real.sqrt A) * I * P^2 * L / w
    0 ≤ B ∧ X ≤ B ∧ Y ≤ B := by
  have hm' : 0 ≤ M := zero_le_one.trans hm
  have hp' : 0 ≤ P := zero_le_one.trans hp
  have hl' : 0 ≤ L := zero_le_one.trans hl
  have hw' : 0 < w := zero_lt_one.trans_le hw
  have hx : 0 ≤ P * Real.sqrt I := by positivity
  have hy : 0 ≤ (M + Real.sqrt A) * I * P^2 * L / w := by positivity
  refine ⟨add_nonneg hx hy, ?_, ?_⟩
  · exact (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt ht) hp').trans (le_add_of_nonneg_right hy)
  · apply le_trans _ (le_add_of_nonneg_left hx)
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ht
        (add_nonneg hm' (Real.sqrt_nonneg A))) (sq_nonneg P)) hl') hw'.le

/-- On short intervals it suffices to bound the square-root contribution. -/
def H1 : Prop := Band (fun X Y => Y ≤ X) (fun X _ => X)

/-- On the complementary intervals only the linear contribution is needed. -/
def H2 : Prop := Band (fun X Y => X < Y) (fun _ Y => Y)

set_option maxHeartbeats 1500000 in
theorem main : H1 → H2 → OMA.R_wp_regularity_of_solutions_of_vlasov_maxwell_equations_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.H1 := by
  intro short long f₀ E₀ H smooth supp nn energy q v dot μ e
  obtain ⟨C,hC,lo⟩ := short f₀ E₀ H smooth supp nn energy
  obtain ⟨D,hD,hi⟩ := long f₀ E₀ H smooth supp nn energy
  refine ⟨max C D, hC.trans (le_max_left _ _), ?_⟩
  intro M A P hm hA hp hl f E B T G Z ht hth J L ib init ode sur tr hf hc he hb
    mass flux mag cont vel a b I w ha hbt hab hI hI1 len hw hwp hip cap band path boot W
  rcases hab.eq_or_lt with eq | pos
  · subst b
    rw [Icc_self, Measure.restrict_singleton', lintegral_zero_measure]
    exact bot_le
  have nonneg : ∀ t ∈ J, ∀ y : Phase, 0 ≤ f (t,y) := by
    intro t h y
    obtain ⟨x,rfl⟩ := sur t h y
    rw [tr x t h]
    exact nn x
  have ht' : 0 < T := (ha.trans_lt pos).trans_le hbt
  let X := P * Real.sqrt (b-a)
  let Y := (M + Real.sqrt A) * (b-a) * P^2 * L / w
  obtain ⟨hW,hx,hy⟩ := budget (A := A) (L := L) hm hp hl hw len hI
  rcases le_or_gt Y X with small | large
  · have h := lo M A P hm hA hp hl f E B T G Z ht' hth init ode sur tr hf hc he hb
      mass flux mag cont vel nonneg a b w ha hbt pos hw hwp (len.trans hip) cap band path boot small
    exact h.trans (ENNReal.ofReal_le_ofReal
      ((mul_le_mul_of_nonneg_left hx (mul_nonneg hC (Real.sqrt_nonneg w))).trans
        (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right (le_max_left C D) (Real.sqrt_nonneg w)) hW)))
  · have h := hi M A P hm hA hp hl f E B T G Z ht' hth init ode sur tr hf hc he hb
      mass flux mag cont vel nonneg a b w ha hbt pos hw hwp (len.trans hip) cap band path boot large
    exact h.trans (ENNReal.ofReal_le_ofReal
      ((mul_le_mul_of_nonneg_left hy (mul_nonneg hD (Real.sqrt_nonneg w))).trans
        (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right (le_max_right C D) (Real.sqrt_nonneg w)) hW)))

end
end OMA.R_wp_regularity_of_solutions_of_vlasov_maxwell_equations_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1
