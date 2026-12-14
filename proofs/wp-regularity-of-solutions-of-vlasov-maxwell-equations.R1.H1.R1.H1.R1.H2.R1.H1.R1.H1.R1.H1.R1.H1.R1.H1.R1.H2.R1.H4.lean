import OMAReductions.R_wp_regularity_of_solutions_of_vlasov_maxwell_equations_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1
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
noncomputable section
open _root_ renaming NormedAddCommGroup → NormGroup, DifferentiableAt → DiffAt, continuous_const → cConst, mul_le_mul_of_nonneg_left → mulLeft, mul_le_mul_of_nonneg_right → mulRight, ContinuousLinearMap → CLMap, continuous_fst → cFst, continuous_snd → cSnd, norm_nonneg → norm0, contDiff_const → cdConst, differentiableAt_const → daConst, ContinuousOn → ContOn, ContDiffAt → CDAt, ContDiffOn → CDOn, ContDiff → CD, iteratedFDeriv → iterD, continuous_subtype_val → cVal, HasCompactSupport → CptSupp, hasFDerivAt_const → fdConst, continuous_id → cId, norm_smul → normSmul, contDiff_fst → cdFst, contDiff_snd → cdSnd, differentiableAt_id → daId, contDiffAt_const → cdaConst, hasDerivAt_const → dConst, hasFDerivAt_id → fdId, mul_nonneg → mul0, Continuous → Cont, NormedSpace → NSpace, abs_nonneg → abs0, sub_zero → subZero, smul_eq_mul → smulMul
open Filter Set Metric ODE MeasureTheory
open scoped Topology ContDiff NNReal ENNReal RealInnerProductSpace Pointwise
section
namespace OAI
section
namespace RVMS
abbrev Vec:= EuclideanSpace ℝ (Fin 3)
abbrev Phase:= Vec×Vec
abbrev Particle:= ℝ×Phase→ ℝ
abbrev Field:= ℝ×Vec→ Vec
def q (v:Vec):ℝ:= Real.sqrt (1 + ‖v‖ ^ 2)
def velocity (v:Vec):Vec:= (q v)⁻¹•v
def basis (i:Fin 3):Vec:= WithLp.toLp 2 (Pi.single i (1:ℝ))
def cross (a b:Vec):Vec:= WithLp.toLp 2
  ![a 1 * b 2 - a 2 * b 1,a 2 * b 0 - a 0 * b 2,
    a 0 * b 1 - a 1 * b 0]
def spPartial (g:Vec→ ℝ) (x:Vec) (i:Fin 3):ℝ :=
  fderiv ℝ g x (basis i)
def divergence (F:Vec→ Vec) (x:Vec):ℝ :=
  ∑ i:Fin 3,spPartial (fun y=>F y i) x i
def curl (F:Vec→ Vec) (x:Vec):Vec:= WithLp.toLp 2
  ![spPartial (fun y=>F y 2) x 1 - spPartial (fun y=>F y 1) x 2,
    spPartial (fun y=>F y 0) x 2 - spPartial (fun y=>F y 2) x 0,
    spPartial (fun y=>F y 1) x 0 - spPartial (fun y=>F y 0) x 1]
structure Species (ι:Type) [Fintype ι] where
  kappa:ι→ ℝ
  weight:ι→ ℝ
  kappa_ne:∀ a,kappa a≠0
  weight_ne:∀ a,weight a≠0
  ratio_pos:∀ a,0 < weight a / kappa a
variable {ι:Type} [Fintype ι]
def rho (σ:Species ι) (g:ι→ Phase→ ℝ) (x:Vec):ℝ :=
  ∑ a,σ.weight a * ∫ v:Vec,g a (x,v)
def current (σ:Species ι) (g:ι→ Phase→ ℝ) (x:Vec):Vec :=
  ∑ a,σ.weight a•∫ v:Vec,g a (x,v)•velocity v
structure Datum (ι:Type) where
  f₀:ι→ Phase→ ℝ
  E₀:Vec→ Vec
  B₀:Vec→ Vec
def BoundedSmth (F:Vec→ Vec):Prop :=
  CD ℝ ∞ F ∧ ∀ n:ℕ,∃ C:ℝ,∀ x:Vec,
    ‖iterD ℝ n F x‖≤ C
def Admissible (σ:Species ι) (d:Datum ι):Prop :=
  (∀ a,CD ℝ ∞ (d.f₀ a)) ∧ (∀ a,CptSupp (d.f₀ a)) ∧ (∀ a z,0≤ d.f₀ a z) ∧
  BoundedSmth d.E₀ ∧ BoundedSmth d.B₀ ∧
  MemLp d.E₀ 2 volume ∧ MemLp d.B₀ 2 volume ∧
  (∀ x,divergence d.E₀ x = rho σ d.f₀ x) ∧
  (∀ x,divergence d.B₀ x = 0)
structure Solution (ι:Type) where
  f:ι→ Particle
  E:Field
  B:Field
def partHalfSpace:Set (ℝ×Phase):= {z | 0≤ z.1}
def fieldHalfSpace:Set (ℝ×Vec):= {z | 0≤ z.1}
def partSlab (T:ℝ):Set (ℝ×Phase):= {z | z.1∈Icc 0 T}
def fieldSlab (T:ℝ):Set (ℝ×Vec):= {z | z.1∈Icc 0 T}
def CptOnFinHors (s:Solution ι):Prop :=
  ∀ T:ℝ,0≤ T→ ∃ K:Set Phase,IsCompact K ∧
    ∀ a,∀ t∈Icc 0 T,tsupport (fun z=>s.f a (t,z)) ⊆ K
def SmthOnFinHors (s:Solution ι):Prop:= ∀ T:ℝ,0≤ T →
  (∀ a,CDOn ℝ ∞ (s.f a) (partSlab T)) ∧
  CDOn ℝ ∞ s.E (fieldSlab T) ∧ CDOn ℝ ∞ s.B (fieldSlab T)
end RVMS
end
end OAI
end
section
namespace OAI
section
namespace RVM
abbrev Vec:= EuclideanSpace ℝ (Fin 3)
abbrev Phase:= Vec×Vec
abbrev Particle:= ℝ×Phase→ ℝ
abbrev Field:= ℝ×Vec→ Vec
def q (v:Vec):ℝ:= Real.sqrt (1 + ‖v‖ ^ 2)
def velocity (v:Vec):Vec:= (q v)⁻¹•v
def basis (i:Fin 3):Vec:= WithLp.toLp 2 (Pi.single i (1:ℝ))
def dot (a b:Vec):ℝ:= ∑ i:Fin 3,a i * b i
def cross (a b:Vec):Vec:= WithLp.toLp 2
  ![a 1 * b 2 - a 2 * b 1,a 2 * b 0 - a 0 * b 2,
    a 0 * b 1 - a 1 * b 0]
def spPartial (g:Vec→ ℝ) (x:Vec) (i:Fin 3):ℝ :=
  fderiv ℝ g x (basis i)
def divergence (F:Vec→ Vec) (x:Vec):ℝ :=
  ∑ i:Fin 3,spPartial (fun y=>F y i) x i
def curl (F:Vec→ Vec) (x:Vec):Vec:= WithLp.toLp 2
  ![spPartial (fun y=>F y 2) x 1 - spPartial (fun y=>F y 1) x 2,
    spPartial (fun y=>F y 0) x 2 - spPartial (fun y=>F y 2) x 0,
    spPartial (fun y=>F y 1) x 0 - spPartial (fun y=>F y 0) x 1]
def rho (g:Phase→ ℝ) (x:Vec):ℝ:= ∫ v:Vec,g (x,v)
def current (g:Phase→ ℝ) (x:Vec):Vec :=
  ∫ v:Vec,g (x,v)•velocity v
structure Datum where
  f₀:Phase→ ℝ
  E₀:Vec→ Vec
  B₀:Vec→ Vec
def BoundedSmth (F:Vec→ Vec):Prop :=
  CD ℝ ∞ F ∧ ∀ n:ℕ,∃ C:ℝ,∀ x:Vec,
    ‖iterD ℝ n F x‖≤ C
structure Solution where
  f:Particle
  E:Field
  B:Field
def partHalfSpace:Set (ℝ×Phase):= {z | 0≤ z.1}
def fieldHalfSpace:Set (ℝ×Vec):= {z | 0≤ z.1}
def partSlab (T:ℝ):Set (ℝ×Phase):= {z | z.1∈Icc 0 T}
def fieldSlab (T:ℝ):Set (ℝ×Vec):= {z | z.1∈Icc 0 T}
def CptOnFinHors (s:Solution):Prop :=
  ∀ T:ℝ,0≤ T→ ∃ K:Set Phase,IsCompact K ∧
    ∀ t∈Icc 0 T,tsupport (fun z=>s.f (t,z)) ⊆ K
def SmthOnFinHors (s:Solution):Prop:= ∀ T:ℝ,0≤ T →
  CDOn ℝ ∞ s.f (partSlab T) ∧
  CDOn ℝ ∞ s.E (fieldSlab T) ∧ CDOn ℝ ∞ s.B (fieldSlab T)
end RVM
end
end OAI
end
section
namespace OAI
section
namespace RVM
lemma q_pos (v:Vec):0 < q v:=by
  exact Real.sqrt_pos.2 (by positivity)
lemma q_sq (v:Vec):q v ^ 2 = 1 + ‖v‖ ^ 2:=by
  exact Real.sq_sqrt (by positivity)
lemma norm_lt_q (v:Vec):‖v‖ < q v:=by
  have hp:= q_pos v
  have hs:= q_sq v
  nlinarith [sq_nonneg ‖v‖,norm0 v]
lemma norm_vel_lt_one (v:Vec):‖velocity v‖ < 1:=by
  rw [velocity,normSmul,Real.norm_eq_abs,abs_of_pos (inv_pos.2 (q_pos v))]
  rw [← div_eq_inv_mul]
  exact (div_lt_one (q_pos v)).2 (norm_lt_q v)
lemma dot_comm (a b:Vec):dot a b = dot b a:=by
  simp only [dot,mul_comm]
lemma dot_add_left (a b c:Vec):dot (a + b) c = dot a c + dot b c:=by
  simp [dot,add_mul,Finset.sum_add_distrib]
lemma dot_sub_left (a b c:Vec):dot (a - b) c = dot a c - dot b c:=by
  simp [dot,sub_mul,Finset.sum_sub_distrib]
lemma dot_smul_left (r:ℝ) (a b:Vec):dot (r•a) b = r * dot a b:=by
  simp [dot,mul_assoc,Finset.mul_sum]
lemma dot_add_right (a b c:Vec):dot a (b + c) = dot a b + dot a c:=by
  rw [dot_comm,dot_add_left,dot_comm b a,dot_comm c a]
lemma dot_smul_right (r:ℝ) (a b:Vec):dot a (r•b) = r * dot a b:=by
  rw [dot_comm,dot_smul_left,dot_comm b a]
lemma dot_eq_inner (a b:Vec):dot a b = inner ℝ a b:=by
  simp [dot,EuclideanSpace.inner_eq_star_dotProduct,dotProduct,mul_comm]
lemma dot_self (a:Vec):dot a a = ‖a‖ ^ 2:=by
  rw [dot_eq_inner,real_inner_self_eq_norm_sq]
lemma dot_le_norm (a b:Vec):dot a b≤ ‖a‖ * ‖b‖:=by
  rw [dot_eq_inner]
  exact real_inner_le_norm a b
lemma cone_denom_pos (v n:Vec) (hn:‖n‖ = 1) :
    0 < 1 - dot n (velocity v):=by
  have h:= dot_le_norm n (velocity v)
  rw [hn,one_mul] at h
  linarith [norm_vel_lt_one v]
lemma hasDerivAt_dot {f g:ℝ→ Vec} {f' g':Vec} {s:ℝ}
    (hf:HasDerivAt f f' s) (hg:HasDerivAt g g' s) :
    HasDerivAt (fun t=>dot (f t) (g t))
      (dot (f s) g' + dot f' (g s)) s:=by
  simpa only [dot_eq_inner] using hf.inner ℝ hg
end RVM
end
end OAI
end
section
namespace OAI
section
namespace RVM
lemma hasDerivAt_part_energy {V:ℝ→ Vec} {K:Vec} {s:ℝ}
    (hV:HasDerivAt V K s) :
    HasDerivAt (fun t=>q (V t)) (dot (velocity (V s)) K) s:=by
  have hp:1+‖V s‖^2≠0:= ne_of_gt (by positivity)
  have h:= ((hV.norm_sq).const_add 1).sqrt hp
  convert h using 1 <;> try rfl
  rw [velocity,dot_smul_left,dot_eq_inner]
  dsimp [q]
  have hq:Real.sqrt (1+‖V s‖^2)≠0:= ne_of_gt (q_pos (V s))
  field_simp
lemma hasDerivAt_part_vel {V:ℝ→ Vec} {K:Vec} {s:ℝ}
    (hV:HasDerivAt V K s) :
    HasDerivAt (fun t=>velocity (V t))
      ((q (V s))⁻¹•(K-dot (velocity (V s)) K•velocity (V s))) s:=by
  have hq:= hasDerivAt_part_energy hV
  have h:= (hq.inv (ne_of_gt (q_pos (V s)))).smul hV
  convert h using 1 <;> try rfl
  ext i
  simp only [Pi.inv_apply,velocity,PiLp.sub_apply,PiLp.add_apply,PiLp.smul_apply,smulMul]
  ring
lemma contDiff_q {k:ℕ∞ω}:CD ℝ k q:=by
  exact ((cdConst:CD ℝ k (fun _:Vec=>(1:ℝ))).add
    (contDiff_id.norm_sq ℝ)).sqrt (fun v=>by positivity)
lemma contDiff_vel {k:ℕ∞ω}:CD ℝ k velocity:=by
  exact (contDiff_q.inv (fun v=>ne_of_gt (q_pos v))).smul contDiff_id
lemma contDiff_cross {k:ℕ∞ω}:CD ℝ k (fun z:Vec×Vec=>cross z.1 z.2):=by
  apply contDiff_euclidean.mpr
  intro i
  fin_cases i
  · change CD ℝ k (fun z:Vec×Vec=>z.1 1 * z.2 2 - z.1 2 * z.2 1)
    fun_prop
  · change CD ℝ k (fun z:Vec×Vec=>z.1 2 * z.2 0 - z.1 0 * z.2 2)
    fun_prop
  · change CD ℝ k (fun z:Vec×Vec=>z.1 0 * z.2 1 - z.1 1 * z.2 0)
    fun_prop
lemma sum_basis (v:Vec):∑ i:Fin 3,v i•basis i = v:=by
  ext j
  simp [basis,Pi.single_apply]
lemma clm_sum_basis (L:Vec →L[ℝ] ℝ) (v:Vec) :
    L v = ∑ i:Fin 3,v i * L (basis i):=by
  conv_lhs=>rw [← sum_basis v]
  simp only [map_sum,map_smul,smulMul]
lemma full_diral_der {f:Particle} {t:ℝ} {x v u K:Vec}
    (hf:DiffAt ℝ f (t,x,v)) :
    fderiv ℝ f (t,x,v) (1,u,K) =
      deriv (fun t'=>f (t',x,v)) t +
      (∑ i:Fin 3,u i * spPartial (fun y=>f (t,y,v)) x i) +
      (∑ i:Fin 3,K i * spPartial (fun v'=>f (t,x,v')) v i):=by
  let L:= fderiv ℝ f (t,x,v)
  have hT:= hf.hasFDerivAt.comp_hasDerivAt t
    ((hasDerivAt_id t).prodMk (dConst t (x,v)))
  have hιX:HasFDerivAt (fun y:Vec=>(t,y,v))
      ((0:Vec →L[ℝ] ℝ).prod ((ContinuousLinearMap.id ℝ Vec).prod 0)) x:=by
    exact (fdConst t x).prodMk
      ((fdId x).prodMk (fdConst v x))
  have hιV:HasFDerivAt (fun y:Vec=>(t,x,y))
      ((0:Vec →L[ℝ] ℝ).prod ((0:Vec →L[ℝ] Vec).prod (ContinuousLinearMap.id ℝ Vec))) v:=by
    exact (fdConst t v).prodMk
      ((fdConst x v).prodMk (fdId v))
  have hX:= hf.hasFDerivAt.comp x hιX
  have hV:= hf.hasFDerivAt.comp v hιV
  have ht:deriv (fun t'=>f (t',x,v)) t = L (1,0,0):=by
    have h:= hT.deriv
    exact h
  have hx:fderiv ℝ (fun y=>f (t,y,v)) x u = L (0,u,0):=by
    have h:= congrArg (fun F:Vec →L[ℝ] ℝ=>F u) hX.fderiv
    convert h using 1 <;> rfl
  have hv:fderiv ℝ (fun v'=>f (t,x,v')) v K = L (0,0,K):=by
    have h:= congrArg (fun F:Vec →L[ℝ] ℝ=>F K) hV.fderiv
    convert h using 1 <;> rfl
  change L (1,u,K) = deriv (fun t'=>f (t',x,v)) t +
    (∑ i:Fin 3,u i * fderiv ℝ (fun y=>f (t,y,v)) x (basis i)) +
    (∑ i:Fin 3,K i * fderiv ℝ (fun v'=>f (t,x,v')) v (basis i))
  rw [← clm_sum_basis,← clm_sum_basis,ht,hx,hv]
  rw [← map_add,← map_add]
  congr 1
  ext <;> simp
lemma hasDerivAt_part_along_curve {f:Particle} {X V:ℝ→ Vec}
    {t:ℝ} {u K:Vec} (hf:DiffAt ℝ f (t,X t,V t))
    (hX:HasDerivAt X u t) (hV:HasDerivAt V K t) :
    HasDerivAt (fun s=>f (s,X s,V s))
      (deriv (fun s=>f (s,X t,V t)) t +
      (∑ i:Fin 3,u i * spPartial (fun y=>f (t,y,V t)) (X t) i) +
      (∑ i:Fin 3,K i * spPartial (fun v'=>f (t,X t,v')) (V t) i)) t:=by
  have h:= hf.hasFDerivAt.comp_hasDerivAt t ((hasDerivAt_id t).prodMk (hX.prodMk hV))
  rw [full_diral_der hf] at h
  exact h
lemma part_diffAt_pos {s:Solution}
    (hreg:CDOn ℝ 1 s.f partHalfSpace) {t:ℝ} (ht:0 < t) (x v:Vec) :
    DiffAt ℝ s.f (t,x,v):=by
  have hnhds:partHalfSpace∈nhds (t,x,v):=by
    have hopen:IsOpen {z:ℝ×Phase | 0 < z.1} :=
      isOpen_lt cConst cFst
    apply Filter.mem_of_superset (hopen.mem_nhds ht)
    intro z hz
    change 0≤ z.1
    exact le_of_lt hz
  exact ((hreg (t,x,v) ht.le).contDiffAt hnhds).differentiableAt (by norm_num)
lemma cross_dot_square (a b:Vec) :
    dot (cross a b) (cross a b) = dot a a * dot b b - (dot a b)^2:=by
  simp [dot,cross,Fin.sum_univ_succ]
  ring
lemma norm_cross_le (a b:Vec):‖cross a b‖≤ ‖a‖*‖b‖:=by
  have h:= cross_dot_square a b
  simp only [dot_self] at h
  nlinarith [norm0 (cross a b),norm0 a,norm0 b,
    mul0 (norm0 a) (norm0 b),sq_nonneg (dot a b)]
lemma fderiv_vel_apply (v h:Vec) :
    fderiv ℝ velocity v h = (q v)⁻¹•(h-dot (velocity v) h•velocity v):=by
  have hc:HasDerivAt (fun r:ℝ=>v+r•h) h 0:=by
    have hh:= (dConst (0:ℝ) v).add
      ((hasDerivAt_id (0:ℝ)).smul_const h)
    change HasDerivAt (fun r:ℝ=>v+r•h) (0+(1:ℝ)•h) 0 at hh
    simpa only [zero_add,one_smul] using hh
  have hv:HasFDerivAt velocity (fderiv ℝ velocity v) (v+(0:ℝ)•h):=by
    simpa only [zero_smul,add_zero] using
      (contDiff_vel.differentiable (by simp:(1:ℕ∞ω)≠0) v).hasFDerivAt
  have h₁:= hv.comp_hasDerivAt 0 hc
  have h₂:= hasDerivAt_part_vel hc
  have he:= h₁.unique h₂
  simpa using he
lemma spPartial_vel (v:Vec) (i j:Fin 3) :
    spPartial (fun w=>velocity w j) v i =
      (q v)⁻¹ * ((if i=j then 1 else 0)-velocity v i*velocity v j):=by
  have hv:DiffAt ℝ velocity v:= contDiff_vel.differentiable (by simp:(1:ℕ∞ω)≠0) v
  have hj:= (PiLp.proj 2 (𝕜:= ℝ) (fun _:Fin 3=>ℝ) j).hasFDerivAt.comp v hv.hasFDerivAt
  have hp:= congrArg (fun L:Vec →L[ℝ] ℝ=>L (basis i)) hj.fderiv
  have h:spPartial (fun w=>velocity w j) v i =
      (fderiv ℝ velocity v (basis i)) j:=by
    convert hp using 1 <;> rfl
  rw [h,fderiv_vel_apply]
  simp [basis,dot,eq_comm]
lemma spPartial_mul {f g:Vec→ ℝ} {x:Vec}
    (hf:DiffAt ℝ f x) (hg:DiffAt ℝ g x) (i:Fin 3) :
    spPartial (fun y=>f y*g y) x i =
      f x*spPartial g x i+g x*spPartial f x i:=by
  change fderiv ℝ (f*g) x (basis i) = _
  rw [fderiv_mul hf hg]
  rfl
lemma spPartial_sub {f g:Vec→ ℝ} {x:Vec}
    (hf:DiffAt ℝ f x) (hg:DiffAt ℝ g x) (i:Fin 3) :
    spPartial (fun y=>f y-g y) x i =
      spPartial f x i-spPartial g x i:=by
  change fderiv ℝ (f-g) x (basis i) = _
  rw [fderiv_sub hf hg]
  rfl
lemma divg_mag_force (v B:Vec) :
    divergence (fun w=>cross (velocity w) B) v = 0:=by
  have hd (j:Fin 3):DiffAt ℝ (fun w:Vec=>velocity w j) v :=
    (PiLp.proj 2 (𝕜:= ℝ) (fun _:Fin 3=>ℝ) j).differentiableAt.comp v
      (contDiff_vel.differentiable (by simp:(1:ℕ∞ω)≠0) v)
  simp only [divergence,Fin.sum_univ_succ]
  change spPartial (fun w=>velocity w 1 * B 2 - velocity w 2 * B 1) v 0 +
    (spPartial (fun w=>velocity w 2 * B 0 - velocity w 0 * B 2) v 1 +
    (spPartial (fun w=>velocity w 0 * B 1 - velocity w 1 * B 0) v 2 + 0)) = 0
  simp only [spPartial_sub ((hd _).mul_const _) ((hd _).mul_const _),
    spPartial_mul (hd _) (daConst _),spPartial_vel]
  simp [spPartial]
  ring
end RVM
end
end OAI
end
section
namespace OAI
section
namespace RVM
lemma intg_diral_der_zero {g:Vec→ ℝ}
    (hg:CD ℝ 1 g) (hc:CptSupp g) (v:Vec) :
    (∫ x,fderiv ℝ g x v) = 0:=by
  have hid:Integrable (fun x=>fderiv ℝ g x v) :=
    ((hg.continuous_fderiv (by simp)).clm_apply cConst).integrable_of_hasCompactSupport
      (hc.fderiv_apply ℝ v)
  have h:= integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable
    (μ:= (volume:Measure Vec)) (f:= fun _=>(1:ℝ)) (g:= g) (v:= v)
    (by simp)
    (by simpa using hid)
    (by simpa using hg.continuous.integrable_of_hasCompactSupport hc)
    (fun _ _=>daConst 1)
    (fun x _=>hg.differentiable (by simp) x)
  simpa using h
lemma intg_divg_zero {F:Vec→ Vec}
    (hF:CD ℝ 1 F) (hc:CptSupp F) :
    (∫ x,divergence F x) = 0:=by
  have hfi (i:Fin 3):CD ℝ 1 (fun x=>F x i) :=
    (PiLp.proj 2 (𝕜:= ℝ) (fun _:Fin 3=>ℝ) i).contDiff.comp hF
  have hci (i:Fin 3):CptSupp (fun x=>F x i):=by
    exact hc.comp_left (g:= fun v:Vec=>v i) (by simp)
  have hi (i:Fin 3):Integrable (fun x=>spPartial (fun y=>F y i) x i) :=
    (((hfi i).continuous_fderiv (by simp)).clm_apply cConst).integrable_of_hasCompactSupport
      ((hci i).fderiv_apply ℝ (basis i))
  rw [show (fun x=>divergence F x) =
    (fun x=>∑ i:Fin 3,spPartial (fun y=>F y i) x i) from rfl,
    integral_finsetSum _ (fun i _=>hi i)]
  simp only [spPartial,intg_diral_der_zero (hfi _) (hci _),
    Finset.sum_const_zero]
lemma intg_mul_spPartial {F g:Vec→ ℝ}
    (hF:CD ℝ 1 F) (hg:CD ℝ 1 g) (hc:CptSupp g)
    (i:Fin 3) :
    (∫ v,F v * spPartial g v i) =
      -(∫ v,spPartial F v i * g v):=by
  apply integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable
  · exact (((hF.continuous_fderiv (by simp)).clm_apply cConst).mul hg.continuous).integrable_of_hasCompactSupport hc.mul_left
  · exact (hF.continuous.mul
      ((hg.continuous_fderiv (by simp)).clm_apply cConst)).integrable_of_hasCompactSupport (hc.fderiv_apply ℝ (basis i)).mul_left
  · exact (hF.continuous.mul hg.continuous).integrable_of_hasCompactSupport hc.mul_left
  · exact fun x _=>hF.differentiable (by simp) x
  · exact fun x _=>hg.differentiable (by simp) x
lemma contDiff_lorentz (E B:Vec) {k:ℕ∞ω} :
    CD ℝ k (fun v=>E+cross (velocity v) B):=by
  exact contDiff_const.add (contDiff_cross.comp (contDiff_vel.prodMk cdConst))
lemma divg_lorentz (v E B:Vec) :
    divergence (fun w=>E+cross (velocity w) B) v = 0:=by
  have hh (i:Fin 3):spPartial (fun w=>(E+cross (velocity w) B) i) v i =
      spPartial (fun w=>cross (velocity w) B i) v i:=by
    simp only [PiLp.add_apply,spPartial]
    rw [fderiv_const_add]
  simpa only [divergence,hh] using divg_mag_force v B
lemma hasFDerivAt_intg_unif_supp
    {H W:Type*} [NormGroup H] [NSpace ℝ H]
    [NormGroup W] [NSpace ℝ W] [CompleteSpace W]
    {U:Set H} {K:Set Vec} {F:H×Vec→ W} {p:H}
    (hU:IsOpen U) (hK:IsCompact K) (hp:p∈U)
    (hF:CDOn ℝ 1 F (U ×ˢ univ))
    (hzero:∀ x∈U,∀ v ∉ K,F (x,v) = 0) :
    HasFDerivAt (fun x=>∫ v:Vec,F (x,v))
      ((∫ v:Vec,fderiv ℝ F (p,v)).comp (ContinuousLinearMap.inl ℝ H Vec)) p:=by
  have h:= hasFDerivAt_convolution_right_with_param
    (μ:= (volume:Measure Vec)) (ContinuousLinearMap.lsmul ℝ ℝ:ℝ →L[ℝ] W →L[ℝ] W)
    (g:= fun x v=>F (x,v)) hU hK (fun x v hx hv=>hzero x hx v hv)
    (locallyIntegrable_const (1:ℝ)) hF (p,0) hp
  have hi:HasFDerivAt (fun x:H=>(x,(0:Vec)))
      (ContinuousLinearMap.inl ℝ H Vec) p:=by
    convert (fdId p).prodMk (fdConst (0:Vec) p) using 1 <;> rfl
  have hc:= h.comp p hi
  have hls:(ContinuousLinearMap.lsmul ℝ ℝ:ℝ →L[ℝ] W →L[ℝ] W) 1 =
      ContinuousLinearMap.id ℝ W:=by ext w; simp
  change HasFDerivAt (fun x=>convolution (fun _=>(1:ℝ)) (fun v=>F (x,v))
    (ContinuousLinearMap.lsmul ℝ ℝ) volume 0)
    ((convolution (fun _=>(1:ℝ)) (fun v=>fderiv ℝ F (p,v))
      (ContinuousLinearMap.precompR (H×Vec) (ContinuousLinearMap.lsmul ℝ ℝ)) volume 0).comp
      (ContinuousLinearMap.inl ℝ H Vec)) p at hc
  simp only [convolution_def,zero_sub,ContinuousLinearMap.id_apply,
    ContinuousLinearMap.precompR_apply,ContinuousLinearMap.compL_apply,hls,
    ContinuousLinearMap.id_comp] at hc
  have hn (x:H):(∫ v:Vec,F (x,-v)) = ∫ v:Vec,F (x,v) :=
    integral_neg_eq_self (fun v:Vec=>F (x,v)) volume
  have hn':(∫ v:Vec,fderiv ℝ F (p,-v)) = ∫ v:Vec,fderiv ℝ F (p,v) :=
    integral_neg_eq_self (fun v:Vec=>fderiv ℝ F (p,v)) volume
  simpa only [hn,hn'] using hc
lemma cptSupp_of_zero_off {W:Type*} [Zero W]
    {K:Set Vec} {g:Vec→ W} (hK:IsCompact K)
    (hz:∀ v ∉ K,g v = 0):CptSupp g:=by
  apply hK.of_isClosed_subset (isClosed_tsupport _)
  apply closure_minimal _ hK.isClosed
  intro v hv
  by_contra hn
  exact hv (hz v hn)
lemma cptSupp_param_fderiv
    {H W:Type*} [NormGroup H] [NSpace ℝ H]
    [NormGroup W] [NSpace ℝ W]
    {U:Set H} {K:Set Vec} {F:H×Vec→ W} {p:H}
    (hU:IsOpen U) (hK:IsCompact K) (hp:p∈U)
    (hzero:∀ x∈U,∀ v ∉ K,F (x,v) = 0) :
    CptSupp (fun v:Vec=>fderiv ℝ F (p,v)):=by
  apply cptSupp_of_zero_off hK
  intro v hv
  have hn:U ×ˢ Kᶜ∈𝓝 (p,v) :=
    (hU.prod hK.isClosed.isOpen_compl).mem_nhds ⟨hp,hv⟩
  have hz:F =ᶠ[𝓝 (p,v)] (fun _=>0):=by
    filter_upwards [hn] with y hy
    exact hzero y.1 hy.1 y.2 hy.2
  simpa only [fderiv_const_apply] using hz.fderiv_eq (𝕜:= ℝ)
lemma integ_param_fderiv
    {H W:Type*} [NormGroup H] [NSpace ℝ H]
    [NormGroup W] [NSpace ℝ W]
    {U:Set H} {K:Set Vec} {F:H×Vec→ W} {p:H}
    (hU:IsOpen U) (hK:IsCompact K) (hp:p∈U)
    (hF:CDOn ℝ 1 F (U ×ˢ univ))
    (hzero:∀ x∈U,∀ v ∉ K,F (x,v) = 0) :
    Integrable (fun v:Vec=>fderiv ℝ F (p,v)):=by
  have hc:Cont (fun v:Vec=>fderiv ℝ F (p,v)) :=
    (hF.continuousOn_fderiv_of_isOpen (hU.prod isOpen_univ) le_rfl).comp_continuous
      (continuous_const.prodMk cId) (fun _=>⟨hp,mem_univ _⟩)
  exact hc.integrable_of_hasCompactSupport (cptSupp_param_fderiv hU hK hp hzero)
lemma fderiv_intg_unif_supp_apply
    {H W:Type*} [NormGroup H] [NSpace ℝ H]
    [NormGroup W] [NSpace ℝ W] [CompleteSpace W]
    {U:Set H} {K:Set Vec} {F:H×Vec→ W} {p:H}
    (hU:IsOpen U) (hK:IsCompact K) (hp:p∈U)
    (hF:CDOn ℝ 1 F (U ×ˢ univ))
    (hzero:∀ x∈U,∀ v ∉ K,F (x,v) = 0) (b:H) :
    fderiv ℝ (fun x=>∫ v:Vec,F (x,v)) p b =
      ∫ v:Vec,fderiv ℝ F (p,v) (b,0):=by
  rw [(hasFDerivAt_intg_unif_supp hU hK hp hF hzero).fderiv]
  simpa only [ContinuousLinearMap.comp_apply,ContinuousLinearMap.inl_apply] using
    (ContinuousLinearMap.integral_apply (integ_param_fderiv hU hK hp hF hzero) (b,0))
lemma fderiv_wt_param {H:Type*} [NormGroup H] [NSpace ℝ H]
    {F:H×Vec→ ℝ} {w:Vec→ ℝ} {p:H} {v:Vec}
    (hF:DiffAt ℝ F (p,v)) (hw:DiffAt ℝ w v) (b:H) :
    fderiv ℝ (fun z:H×Vec=>w z.2 * F z) (p,v) (b,0) =
      w v * fderiv ℝ F (p,v) (b,0):=by
  have hdw:= hw.hasFDerivAt.comp (p,v) (hasFDerivAt_snd (𝕜:= ℝ) (p:= (p,v)))
  have he:= congrArg (fun L:(H×Vec) →L[ℝ] ℝ=>L (b,0)) (hdw.mul hF.hasFDerivAt).fderiv
  change fderiv ℝ (fun z:H×Vec=>w z.2 * F z) (p,v) (b,0) =
    w v * fderiv ℝ F (p,v) (b,0) + F (p,v) * fderiv ℝ w v 0 at he
  simpa only [map_zero,mul_zero,add_zero] using he
lemma fderiv_wt_intg_unif_supp_apply
    {H:Type*} [NormGroup H] [NSpace ℝ H]
    {U:Set H} {K:Set Vec} {F:H×Vec→ ℝ} {p:H} {w:Vec→ ℝ}
    (hU:IsOpen U) (hK:IsCompact K) (hp:p∈U)
    (hF:CDOn ℝ 1 F (U ×ˢ univ)) (hw:CD ℝ 1 w)
    (hzero:∀ x∈U,∀ v ∉ K,F (x,v) = 0) (b:H) :
    fderiv ℝ (fun x=>∫ v:Vec,w v * F (x,v)) p b =
      ∫ v:Vec,w v * fderiv ℝ F (p,v) (b,0):=by
  have hG:CDOn ℝ 1 (fun z:H×Vec=>w z.2 * F z) (U ×ˢ univ) :=
    (hw.comp cdSnd).contDiffOn.mul hF
  rw [fderiv_intg_unif_supp_apply hU hK hp hG
    (fun x hx v hv=>by simp only [hzero x hx v hv,mul_zero])]
  apply integral_congr_ae
  filter_upwards [] with v
  exact fderiv_wt_param
    (((hF (p,v) ⟨hp,mem_univ _⟩).contDiffAt
      ((hU.prod isOpen_univ).mem_nhds ⟨hp,mem_univ _⟩)).differentiableAt (by simp))
    (hw.differentiable (by simp) v) b
lemma integ_param_fderiv_apply_weight
    {H:Type*} [NormGroup H] [NSpace ℝ H]
    {U:Set H} {K:Set Vec} {F:H×Vec→ ℝ} {p:H} {w:Vec→ ℝ}
    (hU:IsOpen U) (hK:IsCompact K) (hp:p∈U)
    (hF:CDOn ℝ 1 F (U ×ˢ univ)) (hw:Cont w)
    (hzero:∀ x∈U,∀ v ∉ K,F (x,v) = 0) (b:H×Vec) :
    Integrable (fun v=>w v * fderiv ℝ F (p,v) b):=by
  have hc:Cont (fun v:Vec=>fderiv ℝ F (p,v)) :=
    (hF.continuousOn_fderiv_of_isOpen (hU.prod isOpen_univ) le_rfl).comp_continuous
      (continuous_const.prodMk cId) (fun _=>⟨hp,mem_univ _⟩)
  apply (hw.mul (hc.clm_apply cConst)).integrable_of_hasCompactSupport
  apply (cptSupp_param_fderiv hU hK hp hzero).comp_left
    (g:= fun L:(H×Vec) →L[ℝ] ℝ=>L b) (by simp) |>.mul_left
def partBySpacetime (f:Particle):(ℝ×Vec)×Vec→ ℝ :=
  fun z=>f (z.1.1,z.1.2,z.2)
lemma contDiff_reassociate {k:ℕ∞ω} :
    CD ℝ k (fun z:(ℝ×Vec)×Vec=>(z.1.1,z.1.2,z.2)) :=
  contDiff_fst.fst.prodMk (contDiff_fst.snd.prodMk cdSnd)
lemma part_spacetime_local_data {s:Solution} {t:ℝ} (x:Vec)
    (hf:CDOn ℝ 1 s.f partHalfSpace)
    (hc:CptOnFinHors s) (ht:0 < t) :
    ∃ (U:Set (ℝ×Vec)) (K:Set Vec),
      IsOpen U ∧ IsCompact K ∧ (t,x)∈U ∧
      CDOn ℝ 1 (partBySpacetime s.f) (U ×ˢ univ) ∧
      ∀ p∈U,∀ v ∉ K,partBySpacetime s.f (p,v) = 0:=by
  obtain ⟨K₀,hK₀,hzero⟩:= hc (t+1) (by linarith)
  let U:Set (ℝ×Vec):= {p | p.1∈Ioo 0 (t+1)}
  refine ⟨U,Prod.snd '' K₀,isOpen_Ioo.preimage cFst,
    hK₀.image cSnd,⟨ht,by linarith⟩,?_,?_⟩
  · exact hf.comp contDiff_reassociate.contDiffOn (fun z hz=>le_of_lt hz.1.1)
  · intro p hp v hv
    change s.f (p.1,p.2,v) = 0
    by_contra hn
    have hh:(p.2,v)∈tsupport (fun z=>s.f (p.1,z)):= subset_tsupport _ hn
    have hm:= hzero p.1 ⟨le_of_lt hp.1,le_of_lt hp.2⟩ hh
    exact hv ⟨(p.2,v),hm,rfl⟩
lemma fderiv_partBySpacetime {f:Particle} {t:ℝ} {x v u K:Vec}
    (hf:DiffAt ℝ f (t,x,v)) :
    fderiv ℝ (partBySpacetime f) ((t,x),v) ((1,u),K) =
      fderiv ℝ f (t,x,v) (1,u,K):=by
  let A:((ℝ×Vec)×Vec) →L[ℝ] (ℝ×Phase) :=
    ((ContinuousLinearMap.fst ℝ ℝ Vec).comp
      (ContinuousLinearMap.fst ℝ (ℝ×Vec) Vec)).prod
      (((ContinuousLinearMap.snd ℝ ℝ Vec).comp
        (ContinuousLinearMap.fst ℝ (ℝ×Vec) Vec)).prod
          (ContinuousLinearMap.snd ℝ (ℝ×Vec) Vec))
  have hA:HasFDerivAt (fun z:(ℝ×Vec)×Vec=>(z.1.1,z.1.2,z.2)) A
      ((t,x),v) :=
    hasFDerivAt_fst.fst.prodMk (hasFDerivAt_fst.snd.prodMk hasFDerivAt_snd)
  have he:= congrArg (fun L:((ℝ×Vec)×Vec) →L[ℝ] ℝ=>L ((1,u),K))
    (hf.hasFDerivAt.comp ((t,x),v) hA).fderiv
  exact he
lemma contDiffOn_intg_unif_supp
    {H W:Type*} [NormGroup H] [NSpace ℝ H]
    [NormGroup W] [NSpace ℝ W] [CompleteSpace W]
    {n:ℕ∞} {U:Set H} {K:Set Vec} {F:H×Vec→ W}
    (hU:IsOpen U) (hK:IsCompact K)
    (hF:CDOn ℝ n F (U ×ˢ univ))
    (hzero:∀ x∈U,∀ v ∉ K,F (x,v) = 0) :
    CDOn ℝ n (fun x=>∫ v:Vec,F (x,v)) U:=by
  have h:= contDiffOn_convolution_right_with_param_comp
    (μ:= (volume:Measure Vec)) (ContinuousLinearMap.lsmul ℝ ℝ:ℝ →L[ℝ] W →L[ℝ] W)
    (v:= fun _:H=>(0:Vec)) contDiffOn_const (g:= fun x v=>F (x,v))
    hU hK (fun x v hx hv=>hzero x hx v hv) (locallyIntegrable_const (1:ℝ)) hF
  have hn (x:H):convolution (fun _:Vec=>(1:ℝ)) (fun v=>F (x,v))
      (ContinuousLinearMap.lsmul ℝ ℝ) volume 0 = ∫ v:Vec,F (x,v):=by
    simp only [convolution_def,zero_sub,ContinuousLinearMap.lsmul_apply,one_smul]
    exact integral_neg_eq_self (fun v:Vec=>F (x,v)) volume
  simpa only [hn] using h
lemma intg_vec_apply {g:Vec→ Vec} (hg:Integrable g) (i:Fin 3) :
    (∫ v:Vec,g v) i = ∫ v:Vec,g v i:=by
  exact ((PiLp.proj 2 (𝕜:= ℝ) (fun _:Fin 3=>ℝ) i).integral_comp_comm hg).symm
def partEnergy (s:Solution) (p:ℝ×Vec):ℝ :=
  ∫ v:Vec,q v * s.f (p.1,p.2,v)
def partFlux (s:Solution) (p:ℝ×Vec):Vec :=
  ∫ v:Vec,s.f (p.1,p.2,v)•v
end RVM
end
end OAI
end
section
namespace OAI
section
section
namespace RVM
lemma deriv_time_slice {W:Type*} [NormGroup W] [NSpace ℝ W]
    {G:ℝ×Vec→ W} {t:ℝ} {x:Vec} (hG:DiffAt ℝ G (t,x)) :
    deriv (fun r=>G (r,x)) t = fderiv ℝ G (t,x) (1,0) :=
  (hG.hasFDerivAt.comp_hasDerivAt t
    ((hasDerivAt_id t).prodMk (dConst t x))).deriv
lemma spPartial_time_slice {G:ℝ×Vec→ ℝ} {t:ℝ} {x:Vec}
    (hG:DiffAt ℝ G (t,x)) (i:Fin 3) :
    spPartial (fun y=>G (t,y)) x i = fderiv ℝ G (t,x) (0,basis i):=by
  exact congrArg (fun L:Vec →L[ℝ] ℝ=>L (basis i))
    (hG.hasFDerivAt.comp x ((fdConst t x).prodMk (fdId x))).fderiv
lemma field_diffAt_pos {F:Field}
    (hF:CDOn ℝ 1 F fieldHalfSpace) {t:ℝ} (ht:0 < t) (x:Vec) :
    DiffAt ℝ F (t,x):=by
  apply (hF.contDiffAt _).differentiableAt (by simp)
  apply Filter.mem_of_superset
    ((isOpen_lt cConst cFst).mem_nhds ht)
  intro z hz
  change 0≤ z.1
  exact le_of_lt hz
lemma contOn_intg_unif_supp
    {H W:Type*} [TopologicalSpace H]
    [NormGroup W] [NSpace ℝ W] [CompleteSpace W]
    {U:Set H} {K:Set Vec} {F:H×Vec→ W}
    (hK:IsCompact K) (hF:ContOn F (U ×ˢ univ))
    (hzero:∀ x∈U,∀ v ∉ K,F (x,v) = 0) :
    ContOn (fun x=>∫ v:Vec,F (x,v)) U:=by
  have h:= continuousOn_convolution_right_with_param_comp
    (μ:= (volume:Measure Vec)) (ContinuousLinearMap.lsmul ℝ ℝ:ℝ →L[ℝ] W →L[ℝ] W)
    (v:= fun _:H=>(0:Vec)) continuousOn_const (g:= fun x v=>F (x,v))
    hK (fun x v hx hv=>hzero x hx v hv) (locallyIntegrable_const (1:ℝ)) hF
  have hn (x:H):convolution (fun _:Vec=>(1:ℝ)) (fun v=>F (x,v))
      (ContinuousLinearMap.lsmul ℝ ℝ) volume 0 = ∫ v:Vec,F (x,v):=by
    simp only [convolution_def,zero_sub,ContinuousLinearMap.lsmul_apply,one_smul]
    exact integral_neg_eq_self (fun v:Vec=>F (x,v)) volume
  simpa only [hn] using h
lemma intg_mul_divg {F:Vec→ Vec} {g:Vec→ ℝ}
    (hF:CD ℝ 1 F) (hg:CD ℝ 1 g) (hc:CptSupp g) :
    (∫ x,g x * divergence F x) = -(∫ x,fderiv ℝ g x (F x)):=by
  have hFi (i:Fin 3):CD ℝ 1 (fun x=>F x i) :=
    (PiLp.proj 2 (𝕜:= ℝ) (fun _:Fin 3=>ℝ) i).contDiff.comp hF
  have hI (i:Fin 3):Integrable (fun x=>g x * spPartial (fun y=>F y i) x i) :=
    (hg.continuous.mul (((hFi i).continuous_fderiv (by simp)).clm_apply cConst)).integrable_of_hasCompactSupport hc.mul_right
  have hJ (i:Fin 3):Integrable (fun x=>F x i * spPartial g x i) :=
    ((hFi i).continuous.mul ((hg.continuous_fderiv (by simp)).clm_apply cConst)).integrable_of_hasCompactSupport
      (hc.fderiv_apply ℝ (basis i)).mul_left
  simp only [divergence,Finset.mul_sum]
  conv_rhs=>enter [1,2,x]; rw [clm_sum_basis]
  change (∫ x,∑ i:Fin 3,g x * spPartial (fun y=>F y i) x i) =
    -(∫ x,∑ i:Fin 3,F x i * spPartial g x i)
  rw [integral_finsetSum _ (fun i _=>hI i),integral_finsetSum _ (fun i _=>hJ i)]
  simp_rw [mul_comm (g _) (spPartial _ _ _)]
  have he (i:Fin 3):(∫ x,spPartial (fun y=>F y i) x i * g x) =
      -(∫ x,F x i * spPartial g x i):=by
    have hh:= intg_mul_spPartial (hFi i) hg hc i
    linarith
  simp only [he,Finset.sum_neg_distrib]
end RVM
end
namespace RVM
lemma cont_divg {F:Vec→ Vec} (hF:CD ℝ 1 F) :
    Cont (divergence F):=by
  unfold divergence spPartial
  apply continuous_finsetSum
  intro i _
  have hi:CD ℝ 1 (fun x=>F x i) :=
    (PiLp.proj 2 (𝕜:= ℝ) (fun _:Fin 3=>ℝ) i).contDiff.comp hF
  exact (hi.continuous_fderiv (by simp)).clm_apply cConst
def RegPart (f:Particle):Prop :=
  CDOn ℝ 1 f partHalfSpace ∧
    CptOnFinHors ⟨f,0,0⟩
lemma RegPart.local_data {f:Particle} (hf:RegPart f)
    {t:ℝ} (ht:0 < t) (x:Vec) :
    ∃ (U:Set (ℝ×Vec)) (K:Set Vec),
      IsOpen U ∧ IsCompact K ∧ (t,x)∈U ∧
      CDOn ℝ 1 (partBySpacetime f) (U ×ˢ univ) ∧
      ∀ p∈U,∀ v ∉ K,partBySpacetime f (p,v) = 0 :=
  part_spacetime_local_data (s:= ⟨f,0,0⟩) x hf.1 hf.2 ht
lemma RegPart.slice {f:Particle} (hf:RegPart f)
    {t:ℝ} (ht:0≤ t) (x:Vec) :
    CD ℝ 1 (fun v:Vec=>f (t,x,v)) ∧ CptSupp (fun v:Vec=>f (t,x,v)):=by
  constructor
  · apply contDiffOn_univ.mp
    exact hf.1.comp (contDiff_const.prodMk (contDiff_const.prodMk contDiff_id)).contDiffOn
      (fun _ _=>ht)
  · obtain ⟨K,hK,hz⟩:= hf.2 t ht
    apply cptSupp_of_zero_off (hK.image cSnd)
    intro v hv
    by_contra hn
    exact hv ⟨(x,v),hz t ⟨ht,le_rfl⟩ (subset_tsupport _ hn),rfl⟩
def partMom {W:Type*} [NormGroup W] [NSpace ℝ W]
    (f:Particle) (w:Vec→ W) (p:ℝ×Vec):W :=
  ∫ v:Vec,f (p.1,p.2,v)•w v
lemma RegPart.mom_integ {W:Type*} [NormGroup W] [NSpace ℝ W]
    {f:Particle} (hf:RegPart f) {w:Vec→ W} (hw:Cont w)
    {t:ℝ} (ht:0≤ t) (x:Vec) :
    Integrable (fun v:Vec=>f (t,x,v)•w v):=by
  obtain ⟨hs,hc⟩:= hf.slice ht x
  exact (hs.continuous.smul hw).integrable_of_hasCompactSupport hc.smul_right
lemma RegPart.mom_cont_slab {W:Type*}
    [NormGroup W] [NSpace ℝ W] [CompleteSpace W]
    {f:Particle} (hf:RegPart f) {w:Vec→ W} (hw:Cont w)
    {T:ℝ} (hT:0≤ T) :
    ContOn (partMom f w) (Icc 0 T ×ˢ (univ:Set Vec)):=by
  obtain ⟨K,hK,hzero⟩:= hf.2 T hT
  change ContOn (fun p:ℝ×Vec=>∫ v:Vec,f (p.1,p.2,v)•w v) _
  apply contOn_intg_unif_supp
    (F:= fun z:(ℝ×Vec)×Vec=>f (z.1.1,z.1.2,z.2)•w z.2) (hK.image cSnd)
  · apply ContinuousOn.smul ?_ (hw.comp cSnd).continuousOn
    exact hf.1.continuousOn.comp (contDiff_reassociate (k:= 1)).continuous.continuousOn
      (fun z hz=>hz.1.1.1)
  · intro p hp v hv
    have hz:f (p.1,p.2,v) = 0:=by
      by_contra hn
      exact hv ⟨(p.2,v),hzero p.1 hp.1 (subset_tsupport _ hn),rfl⟩
    simp only [hz,zero_smul]
end RVM
end
end OAI
end
section
namespace OAI
section
namespace RVM
abbrev Sphere:= sphere (0:Vec) 1
abbrev surfμ:Measure Sphere:= (volume:Measure Vec).toSphere
lemma intg_radial_measure {W:Type*} [NormGroup W] [NSpace ℝ W]
    (f:ℝ→ W) :
    (∫ r:Ioi (0:ℝ),f r ∂Measure.volumeIoiPow 2) = ∫ r in Ioi (0:ℝ),r^2•f r:=by
  simp only [Measure.volumeIoiPow,ENNReal.ofReal]
  rw [integral_withDensity_eq_integral_smul,
    integral_subtype_comap measurableSet_Ioi (fun r=>Real.toNNReal (r^2)•f r)]
  · apply setIntegral_congr_fun measurableSet_Ioi
    intro r hr
    change (r^2).toNNReal•f r = r^2•f r
    rw [NNReal.smul_def,Real.coe_toNNReal _ (sq_nonneg r)]
  · exact (measurable_subtype_coe.pow_const _).real_toNNReal
lemma integ_polar {W:Type*} [NormGroup W] [NSpace ℝ W]
    {f:Vec→ W} (hf:Integrable f) :
    Integrable (fun p:Sphere×Ioi (0:ℝ)=>f (p.2.1•p.1.1))
      (surfμ.prod (Measure.volumeIoiPow 2)):=by
  have h:= (volume:Measure Vec).measurePreserving_homeomorphUnitSphereProd.integrable_comp_emb
    (Homeomorph.measurableEmbedding _)
    (g:= fun p=>f (((homeomorphUnitSphereProd Vec).symm p).1))
  simp only [Function.comp_def,Homeomorph.symm_apply_apply] at h
  have hi:Integrable (fun z:({0}ᶜ:Set Vec)=>f z.1) (volume.comap Subtype.val):=by
    exact (integrableOn_iff_comap_subtypeVal (measurableSet_singleton _).compl).mp hf.integrableOn
  have:= h.mp hi
  simpa only [homeomorphUnitSphereProd_symm_apply_coe,finrank_euclideanSpace_fin,
    Nat.reduceSub] using this
lemma intg_polar {W:Type*} [NormGroup W] [NSpace ℝ W]
    {f:Vec→ W} (hf:Integrable f) :
    (∫ y:Vec,f y) = ∫ n:Sphere,∫ r in Ioi (0:ℝ),r^2•f (r•n.1) ∂volume ∂surfμ:=by
  calc
    _ = ∫ z:({0}ᶜ:Set Vec),f z.1 ∂volume.comap Subtype.val:=by
      rw [integral_subtype_comap (measurableSet_singleton _).compl f,restrict_compl_singleton]
    _ = ∫ p:Sphere×Ioi (0:ℝ),f (p.2.1•p.1.1)
        ∂surfμ.prod (Measure.volumeIoiPow 2):=by
      have h:= (volume:Measure Vec).measurePreserving_homeomorphUnitSphereProd.integral_comp
        (Homeomorph.measurableEmbedding _)
        (fun p=>f (((homeomorphUnitSphereProd Vec).symm p).1))
      simpa only [Homeomorph.symm_apply_apply,homeomorphUnitSphereProd_symm_apply_coe,
        finrank_euclideanSpace_fin,Nat.reduceSub] using h
    _ = ∫ n:Sphere,∫ r:Ioi (0:ℝ),f (r.1•n.1) ∂Measure.volumeIoiPow 2
        ∂surfμ:= integral_prod _ (integ_polar hf)
    _ = _:=by
      apply integral_congr_ae
      exact ae_of_all _ (fun n=>intg_radial_measure (fun r=>f (r•n.1)))
end RVM
end
end OAI
end
section
namespace OAI
section
namespace RVM
def coneArgument (T ε:ℝ) (x₀:Vec) (p:ℝ×Vec):ℝ :=
  ((T-p.1)^2 - ‖p.2-x₀‖^2)/ε
def coneCutoff (T ε:ℝ) (x₀:Vec) (p:ℝ×Vec):ℝ :=
  Real.smoothTransition (coneArgument T ε x₀ p)
lemma deriv_transition_nonneg (u:ℝ):0≤ deriv Real.smoothTransition u :=
  Real.smoothTransition.monotone.deriv_nonneg
lemma deriv_transition_zero_neg {u:ℝ} (hu:u < 0) :
    deriv Real.smoothTransition u = 0:=by
  have he:Real.smoothTransition =ᶠ[𝓝 u] fun _=>(0:ℝ):=by
    filter_upwards [gt_mem_nhds hu] with v hv
    exact Real.smoothTransition.zero_of_nonpos hv.le
  rw [he.deriv_eq,deriv_const]
lemma coneArgument_neg_outside {T ε t:ℝ} (hε:0 < ε) (ht:t∈Icc 0 T)
    {x x₀:Vec} (hx:x ∉ closedBall x₀ T):coneArgument T ε x₀ (t,x) < 0:=by
  have hr:T < ‖x-x₀‖:=by simpa [mem_closedBall,dist_eq_norm] using hx
  dsimp [coneArgument]
  apply div_neg_of_neg_of_pos _ hε
  have hR:0≤ T-t:= sub_nonneg.mpr ht.2
  have he:T-t < ‖x-x₀‖:= lt_of_le_of_lt (sub_le_self _ ht.1) hr
  nlinarith [sq_lt_sq₀ hR (norm0 (x-x₀)) |>.mpr he]
lemma coneCutoff_zero_outside {T ε t:ℝ} (hε:0 < ε) (ht:t∈Icc 0 T)
    {x x₀:Vec} (hx:x ∉ closedBall x₀ T):coneCutoff T ε x₀ (t,x) = 0 :=
  Real.smoothTransition.zero_of_nonpos (coneArgument_neg_outside hε ht hx).le
lemma deriv_transition_zero_gt_one {u:ℝ} (hu:1 < u) :
    deriv Real.smoothTransition u = 0:=by
  have he:Real.smoothTransition =ᶠ[𝓝 u] fun _=>(1:ℝ):=by
    filter_upwards [lt_mem_nhds hu] with v hv
    exact Real.smoothTransition.one_of_one_le hv.le
  rw [he.deriv_eq,deriv_const]
def radialConeWeight (R ε r:ℝ):ℝ :=
  (2*r/ε)*deriv Real.smoothTransition ((R^2-r^2)/ε)
lemma cont_radialConeWeight (R ε:ℝ):Cont (radialConeWeight R ε):=by
  have hθ:= (Real.smoothTransition.contDiff (n:= 2)).continuous_deriv (by simp)
  exact ((continuous_const.mul cId).div_const ε).mul
    (hθ.comp ((continuous_const.sub (continuous_id.pow 2)).div_const ε))
lemma radialConeWeight_nonneg {ε r:ℝ} (hε:0 < ε) (hr:0≤ r) (R:ℝ) :
    0≤ radialConeWeight R ε r :=
  mul0 (by positivity) (deriv_transition_nonneg _)
lemma deriv_radial_cone (R ε r:ℝ) :
    HasDerivAt (fun z=>Real.smoothTransition ((R^2-z^2)/ε))
      (-radialConeWeight R ε r) r:=by
  have hθ:= (Real.smoothTransition.contDiff (n:= 1)).differentiable (by simp)
  have hh:= (hθ _).hasDerivAt.comp r
    (((dConst r (R^2)).sub ((hasDerivAt_id r).pow 2)).div_const ε)
  convert! hh using 1
  simp only [radialConeWeight,Pi.sub_apply,id_eq,Pi.pow_apply,
    Nat.cast_ofNat,Nat.reduceSub,pow_one,mul_one,zero_sub]
  ring
lemma radialConeWeight_mass {R:ℝ} (hR:0≤ R) (ε:ℝ) :
    (∫ r in 0..R,radialConeWeight R ε r) = Real.smoothTransition (R^2/ε):=by
  have hf:= intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hR
    (Real.smoothTransition.continuous.comp ((continuous_const.sub (continuous_id.pow 2)).div_const ε)).continuousOn
    (fun r _=>deriv_radial_cone R ε r)
    ((cont_radialConeWeight R ε).neg.intervalIntegrable 0 R)
  rw [intervalIntegral.integral_neg] at hf
  simp only [Function.comp_def,Pi.sub_apply,Pi.pow_apply,id_eq,sub_self,zero_div,Real.smoothTransition.zero,zero_sub,zero_pow (by norm_num:2≠0),subZero] at hf
  linarith
lemma radialConeWeight_local {R ε δ r:ℝ} (hR:0 < R) (hε:0 < ε)
    (hεδ:ε < R*δ) (hr:r∈Icc 0 R) (hfar:δ≤ R-r) :
    radialConeWeight R ε r = 0:=by
  have ha:1 < (R^2-r^2)/ε:=by
    apply (lt_div_iff₀ hε).mpr
    have hh:ε < R*(R-r):= hεδ.trans_le (mulLeft hfar hR.le)
    nlinarith [mul0 hr.1 (sub_nonneg.mpr hr.2)]
  simp [radialConeWeight,deriv_transition_zero_gt_one ha]
lemma radialConeWeight_tendsto {R:ℝ} (hR:0 < R) {F:ℝ→ ℝ}
    (hF:ContOn F (Icc 0 R)) :
    Filter.Tendsto (fun ε=>∫ r in 0..R,radialConeWeight R ε r * F r)
      (𝓝[>] (0:ℝ)) (𝓝 (F R)):=by
  rw [Metric.tendsto_nhds]
  intro η hη
  obtain ⟨δ,hδ,hclose⟩:= (Metric.continuousWithinAt_iff.mp (hF R ⟨hR.le,le_rfl⟩))
    (η/2) (by positivity)
  have hev:∀ᶠ ε:ℝ in 𝓝[>] (0:ℝ),0 < ε ∧ ε < min (R^2) (R*δ):=by
    apply Filter.eventually_of_mem (Ioo_mem_nhdsGT (by positivity:0 < min (R^2) (R*δ)))
    intro ε hε
    exact hε
  filter_upwards [hev] with ε hε
  have hw:ContOn (radialConeWeight R ε) (Icc 0 R):= (cont_radialConeWeight R ε).continuousOn
  have hwI:= (cont_radialConeWeight R ε).intervalIntegrable (μ:= volume) 0 R
  have hFI:IntervalIntegrable (fun r=>radialConeWeight R ε r * F r) volume 0 R :=
    (hw.mul hF).intervalIntegrable_of_Icc (μ:= volume) hR.le
  have hm:(∫ r in 0..R,radialConeWeight R ε r) = 1:=by
    rw [radialConeWeight_mass hR.le]
    apply Real.smoothTransition.one_of_one_le
    exact (le_div_iff₀ hε.1).mpr (by simpa using (lt_of_lt_of_le hε.2 (min_le_left _ _)).le)
  have heq:(∫ r in 0..R,radialConeWeight R ε r * F r) - F R =
      ∫ r in 0..R,radialConeWeight R ε r * (F r-F R):=by
    simp_rw [mul_sub]
    rw [intervalIntegral.integral_sub hFI (hwI.mul_const _),intervalIntegral.integral_mul_const,hm,one_mul]
  have hb:‖∫ r in 0..R,radialConeWeight R ε r * (F r-F R)‖≤ η/2:=by
    have hh:= intervalIntegral.norm_integral_le_of_norm_le hR.le
      (g:= fun r=>radialConeWeight R ε r * (η/2)) (μ:= volume)
      (ae_of_all _ (fun r hr=>show ‖radialConeWeight R ε r * (F r-F R)‖ ≤
          radialConeWeight R ε r * (η/2) from by
        have hr':r∈Icc 0 R:= ⟨hr.1.le,hr.2⟩
        have hp:= radialConeWeight_nonneg hε.1 hr'.1 R
        by_cases hd:δ≤ R-r
        · rw [radialConeWeight_local hR hε.1 (lt_of_lt_of_le hε.2 (min_le_right _ _)) hr' hd]
          simp
        · have hd':dist r R < δ:=by
            rw [Real.dist_eq,abs_of_nonpos (sub_nonpos.mpr hr.2)]
            linarith
          have hc:= hclose hr' hd'
          rw [Real.dist_eq] at hc
          simp only [norm_mul,Real.norm_eq_abs,abs_of_nonneg hp]
          exact mulLeft hc.le hp)) (hwI.mul_const _)
    simpa only [intervalIntegral.integral_mul_const,hm,one_mul] using hh
  rw [dist_eq_norm,heq]
  exact hb.trans_lt (by linarith)
lemma sph_norm (n:Sphere):‖n.1‖ = 1:=by
  simpa only [mem_sphere,dist_zero_right] using n.2
lemma radialConeWeight_zero_above {R ε r:ℝ} (hR:0≤ R) (hε:0 < ε) (hr:R < r) :
    radialConeWeight R ε r = 0:=by
  have ha:(R^2-r^2)/ε < 0:=by
    apply div_neg_of_neg_of_pos _ hε
    nlinarith [sq_lt_sq₀ hR (hR.trans hr.le) |>.mpr hr]
  simp [radialConeWeight,deriv_transition_zero_neg ha]
lemma radialConeWeight_intg_Ioi {R ε:ℝ} (hR:0≤ R) (hε:0 < ε)
    (F:ℝ→ ℝ) :
    (∫ r in Ioi 0,radialConeWeight R ε r * F r) =
      ∫ r in 0..R,radialConeWeight R ε r * F r:=by
  rw [intervalIntegral.integral_of_le hR]
  apply setIntegral_eq_of_subset_of_forall_sdiff_eq_zero measurableSet_Ioi Ioc_subset_Ioi_self
  intro r hr
  have hrr:R < r:=by
    by_contra hn
    exact hr.2 ⟨hr.1,not_lt.mp hn⟩
  rw [radialConeWeight_zero_above hR hε hrr,zero_mul]
end RVM
end
end OAI
end
section
namespace OAI
section
section
namespace RVM
lemma cont_dot:Cont (fun p:Vec×Vec=>dot p.1 p.2):=by
  simp only [dot_eq_inner]
  exact continuous_fst.inner cSnd
def ballCutoff (R ε:ℝ) (x:Vec):ℝ :=
  Real.smoothTransition ((R^2-‖x‖^2)/ε)
lemma contDiff_ballCutoff (R ε:ℝ) {k:ℕ∞} :
    CD ℝ k (ballCutoff R ε):=by
  exact Real.smoothTransition.contDiff.comp
    ((contDiff_const.sub (contDiff_id.norm_sq ℝ)).div_const ε)
lemma ballCutoff_fderiv (R ε:ℝ) (x h:Vec) :
    fderiv ℝ (ballCutoff R ε) x h =
      -(2/ε)*deriv Real.smoothTransition ((R^2-‖x‖^2)/ε)*dot x h:=by
  have hθ:= (Real.smoothTransition.contDiff (n:=1)).differentiable (by simp)
  have hi:= ((fdConst (R^2) x).sub ((fdId x).norm_sq)).const_smul ε⁻¹
  have harg:(fun y:Vec=>ε⁻¹•(R^2-‖y‖^2)) =
      (fun y:Vec=>(R^2-‖y‖^2)/ε):=by
    ext y
    simp [smulMul,div_eq_mul_inv,mul_comm]
  change HasFDerivAt (fun y:Vec=>ε⁻¹•(R^2-‖y‖^2)) _ x at hi
  rw [harg] at hi
  have hh:= (hθ _).hasDerivAt.comp_hasFDerivAt x hi
  change HasFDerivAt (ballCutoff R ε) _ x at hh
  rw [hh.fderiv]
  simp [smulMul,div_eq_mul_inv,← dot_eq_inner]
  ring
lemma ballCutoff_zero {R ε:ℝ} (hR:0≤R) (hε:0<ε) {x:Vec}
    (hx:x ∉ closedBall (0:Vec) R):ballCutoff R ε x=0:=by
  have hh:= coneCutoff_zero_outside hε (show (0:ℝ)∈Icc 0 R from ⟨le_rfl,hR⟩) hx
  simpa only [coneCutoff,coneArgument,ballCutoff,subZero] using hh
lemma ballCutoff_cpt {R ε:ℝ} (hR:0≤R) (hε:0<ε) :
    CptSupp (ballCutoff R ε) :=
  cptSupp_of_zero_off (isCompact_closedBall (0:Vec) R) (fun _ hx=>ballCutoff_zero hR hε hx)
lemma ballCutoff_tendsto {R:ℝ} {x:Vec} (hR:0<R) :
    Tendsto (fun ε=>ballCutoff R ε x) (𝓝[>] (0:ℝ))
      (𝓝 ((ball (0:Vec) R).indicator (fun _=>(1:ℝ)) x)):=by
  by_cases hxr:‖x‖<R
  · rw [indicator_of_mem (by simpa only [mem_ball_zero_iff] using hxr)]
    have hsq:0<R^2-‖x‖^2:=by nlinarith [norm0 x]
    apply tendsto_const_nhds.congr'
    filter_upwards [Ioo_mem_nhdsGT hsq] with ε hε
    symm
    apply Real.smoothTransition.one_of_one_le
    exact (le_div_iff₀ hε.1).mpr (by simpa using hε.2.le)
  · have hrx:R≤‖x‖:= le_of_not_gt hxr
    rw [indicator_of_notMem (by simpa only [mem_ball_zero_iff] using hxr)]
    apply tendsto_const_nhds.congr'
    filter_upwards [self_mem_nhdsWithin] with ε hε
    symm
    apply Real.smoothTransition.zero_of_nonpos
    apply div_nonpos_of_nonpos_of_nonneg _ hε.le
    nlinarith [norm0 x]
lemma ballCutoff_intg_tendsto {R:ℝ} (hR:0<R) {F:Vec→ ℝ}
    (hF:Cont F) :
    Tendsto (fun ε=>∫ x,ballCutoff R ε x * F x) (𝓝[>] (0:ℝ))
      (𝓝 (∫ x in ball (0:Vec) R,F x)):=by
  have hh:Tendsto (fun ε=>∫ x,ballCutoff R ε x * F x)
      (𝓝[>] (0:ℝ)) (𝓝 (∫ x,(ball (0:Vec) R).indicator F x)):=by
    apply tendsto_integral_filter_of_dominated_convergence
      ((closedBall (0:Vec) R).indicator (fun x=>‖F x‖))
    · exact Eventually.of_forall (fun ε=>((contDiff_ballCutoff R ε (k:=1)).continuous.mul hF).aestronglyMeasurable)
    · filter_upwards [self_mem_nhdsWithin] with ε hε
      filter_upwards [] with x
      by_cases hx:x∈closedBall (0:Vec) R
      · rw [indicator_of_mem hx,norm_mul,ballCutoff,Real.norm_of_nonneg (Real.smoothTransition.nonneg _)]
        exact mul_le_of_le_one_left (norm0 _) (Real.smoothTransition.le_one _)
      · rw [indicator_of_notMem hx,ballCutoff_zero hR.le hε hx,zero_mul,norm_zero]
    · exact (integrable_indicator_iff measurableSet_closedBall).mpr
        (hF.norm.continuousOn.integrableOn_compact (isCompact_closedBall (0:Vec) R))
    · filter_upwards [] with x
      have ht:= (ballCutoff_tendsto (x:=x) hR).mul_const (F x)
      convert ht using 1
      by_cases hx:x∈ball (0:Vec) R <;> simp [hx]
  simpa only [integral_indicator measurableSet_ball] using hh
lemma ballCutoff_divg {R ε:ℝ} (hR:0≤R) (hε:0<ε)
    {F:Vec→ Vec} (hF:CD ℝ 1 F) :
    (∫ x,ballCutoff R ε x * divergence F x) =
      ∫ x,(2/ε)*deriv Real.smoothTransition ((R^2-‖x‖^2)/ε)*dot x (F x):=by
  rw [intg_mul_divg hF (contDiff_ballCutoff R ε) (ballCutoff_cpt hR hε),← integral_neg]
  apply integral_congr_ae
  filter_upwards [] with x
  rw [ballCutoff_fderiv]
  ring
lemma ballShell_polar {R ε:ℝ} (hR:0≤R) (hε:0<ε)
    {F:Vec→ Vec} (hF:CD ℝ 1 F) :
    (∫ x:Vec,(2/ε)*deriv Real.smoothTransition ((R^2-‖x‖^2)/ε)*dot x (F x)) =
      ∫ r in 0..R,radialConeWeight R ε r *
        (∫ n:Sphere,r^2*dot n.1 (F (r•n.1)) ∂surfμ):=by
  let G:Vec→ ℝ:= fun x=>(2/ε)*deriv Real.smoothTransition ((R^2-‖x‖^2)/ε)*dot x (F x)
  have hG:Cont G:=by
    exact (continuous_const.mul (((Real.smoothTransition.contDiff (n:=2)).continuous_deriv
      (by simp)).comp ((continuous_const.sub (continuous_id.norm.pow 2)).div_const ε))).mul
      (cont_dot.comp (continuous_id.prodMk hF.continuous))
  have hK:CptSupp G:=by
    apply cptSupp_of_zero_off (isCompact_closedBall (0:Vec) R)
    intro x hx
    have hr:R<‖x‖:=by simpa only [mem_closedBall_zero_iff,not_le] using hx
    have harg:(R^2-‖x‖^2)/ε<0:=by
      apply div_neg_of_neg_of_pos _ hε
      nlinarith [norm0 x]
    simp [G,deriv_transition_zero_neg harg]
  have he (r:ℝ) (n:Sphere):r^2•G (r•n.1) =
      radialConeWeight R ε r * (r^2*dot n.1 (F (r•n.1))):=by
    have hn:‖r•n.1‖^2=r^2:=by simp [normSmul,Real.norm_eq_abs,sq_abs]
    simp only [G,hn,radialConeWeight,dot_smul_left,smulMul]
    ring
  change (∫ x:Vec,G x) = _
  rw [intg_polar (hG.integrable_of_hasCompactSupport hK)]
  simp_rw [he,radialConeWeight_intg_Ioi hR hε]
  have hc:Cont (fun p:ℝ×Sphere=>radialConeWeight R ε p.1 *
      (p.1^2*dot p.2.1 (F (p.1•p.2.1)))) :=
    ((cont_radialConeWeight R ε).comp cFst).mul
      ((continuous_fst.pow 2).mul (cont_dot.comp
        ((continuous_subtype_val.comp cSnd).prodMk
          (hF.continuous.comp (continuous_fst.smul (continuous_subtype_val.comp cSnd))))))
  have hi:Integrable (fun p:ℝ×Sphere=>radialConeWeight R ε p.1 *
      (p.1^2*dot p.2.1 (F (p.1•p.2.1))))
      ((volume.restrict (uIoc 0 R)).prod surfμ):=by
    let:IsFiniteMeasure surfμ:= inferInstance
    let:IsFiniteMeasureOnCompacts ((volume:Measure ℝ).prod surfμ) :=
      Measure.prod.instIsFiniteMeasureOnCompacts _ _
    rw [uIoc_of_le hR,Measure.restrict_prod_eq_prod_univ]
    exact (hc.continuousOn.integrableOn_compact
      (μ:= (volume:Measure ℝ).prod surfμ)
      (isCompact_Icc.prod isCompact_univ)).mono_set
      (prod_mono_left Ioc_subset_Icc_self)
  rw [← intervalIntegral_integral_swap hi]
  apply intervalIntegral.integral_congr
  intro r _
  exact integral_const_mul _ _
lemma divg_ball {R:ℝ} (hR:0<R) {F:Vec→ Vec} (hF:CD ℝ 1 F) :
    (∫ x in ball (0:Vec) R,divergence F x) =
      ∫ n:Sphere,R^2*dot n.1 (F (R•n.1)) ∂surfμ:=by
  have hc:Cont (fun p:ℝ×Sphere=>p.1^2*dot p.2.1 (F (p.1•p.2.1))) :=
    (continuous_fst.pow 2).mul (cont_dot.comp
      ((continuous_subtype_val.comp cSnd).prodMk
        (hF.continuous.comp (continuous_fst.smul (continuous_subtype_val.comp cSnd)))))
  have hh:Cont (fun r=>∫ n:Sphere,r^2*dot n.1 (F (r•n.1)) ∂surfμ):=by
    apply continuousOn_univ.mp
    apply continuousOn_integral_of_compact_support (k:=univ) isCompact_univ hc.continuousOn
    intro r n _ hn
    exact (hn (mem_univ n)).elim
  have hleft:= ballCutoff_intg_tendsto hR (cont_divg hF)
  have hright:= radialConeWeight_tendsto hR hh.continuousOn
  apply tendsto_nhds_unique hleft
  apply hright.congr'
  filter_upwards [self_mem_nhdsWithin] with ε hε
  rw [ballCutoff_divg hR.le hε hF,ballShell_polar hR.le hε hF]
end RVM
end
namespace RVM
lemma hasFDerivAt_intg_sph
    {H W:Type*} [NormGroup H] [NSpace ℝ H] [ProperSpace H]
    [NormGroup W] [NSpace ℝ W] [CompleteSpace W]
    {F:H×Vec→ W} (hF:CD ℝ 1 F) (p:H) :
    HasFDerivAt (fun x=>∫ n:Sphere,F (x,n.1) ∂surfμ)
      (∫ n:Sphere,(fderiv ℝ F (p,n.1)).comp (ContinuousLinearMap.inl ℝ H Vec)
        ∂surfμ) p:=by
  let D:H×Sphere→ H →L[ℝ] W:= fun z=>
    (fderiv ℝ F (z.1,z.2.1)).comp (ContinuousLinearMap.inl ℝ H Vec)
  have hD:Cont D:=by
    exact ((hF.continuous_fderiv (by simp)).comp
      (continuous_fst.prodMk (continuous_subtype_val.comp cSnd))).clm_comp cConst
  obtain ⟨C,hC⟩:= ((isCompact_closedBall p 1).prod isCompact_univ).image hD |>.isBounded |>.exists_norm_le
  apply hasFDerivAt_integral_of_dominated_of_fderiv_le
    (s:=closedBall p 1) (bound:=fun _=>C) (F':=fun x n=>D (x,n))
    (closedBall_mem_nhds p (by norm_num))
  · exact Eventually.of_forall (fun x=>(hF.continuous.comp
      (continuous_const.prodMk cVal)).aestronglyMeasurable)
  · exact (hF.continuous.comp (continuous_const.prodMk cVal)).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  · exact (hD.comp (continuous_const.prodMk cId)).aestronglyMeasurable
  · exact ae_of_all _ (fun n x hx=>hC _ ⟨(x,n),⟨hx,mem_univ n⟩,rfl⟩)
  · exact integrable_const _
  · exact ae_of_all _ (fun n x _=>(hF.differentiable (by simp) (x,n.1)).hasFDerivAt.comp x
      (by convert (fdId x).prodMk (fdConst n.1 x) using 1 <;> rfl))
lemma cont_intg_sph
    {H W:Type*} [TopologicalSpace H] [NormGroup W] [NSpace ℝ W]
    {F:H×Vec→ W} (hF:Cont F) :
    Cont (fun x=>∫ n:Sphere,F (x,n.1) ∂surfμ):=by
  have hc:Cont (fun p:H×Sphere=>F (p.1,p.2.1)) :=
    hF.comp (continuous_fst.prodMk (continuous_subtype_val.comp cSnd))
  apply continuousOn_univ.mp
  apply continuousOn_integral_of_compact_support (k:=univ) isCompact_univ hc.continuousOn
  intro x n _ hn
  exact (hn (mem_univ n)).elim
lemma contDiff_intg_sph_nat
    {H:Type} [NormGroup H] [NSpace ℝ H] [ProperSpace H]
    (k:ℕ):∀ {W:Type*} [NormGroup W] [NSpace ℝ W] [CompleteSpace W]
    {F:H×Vec→ W},CD ℝ k F →
      CD ℝ k (fun x=>∫ n:Sphere,F (x,n.1) ∂surfμ):=by
  induction k with
  | zero=>
    intro W _ _ _ F hF
    exact contDiff_zero.mpr (cont_intg_sph hF.continuous)
  | succ k ih=>
    intro W _ _ _ F hF
    have hF1:CD ℝ 1 F:= hF.of_le (by exact_mod_cast Nat.succ_pos k)
    let D:H×Vec→ H →L[ℝ] W:= fun z=>
      (fderiv ℝ F z).comp (ContinuousLinearMap.inl ℝ H Vec)
    have hD:CD ℝ k D :=
      ((contDiff_succ_iff_fderiv.mp hF).2.2).clm_comp cdConst
    have he:fderiv ℝ (fun x=>∫ n:Sphere,F (x,n.1) ∂surfμ) =
        (fun x=>∫ n:Sphere,D (x,n.1) ∂surfμ):=by
      funext x
      exact (hasFDerivAt_intg_sph hF1 x).fderiv
    rw [show (↑(k+1):ℕ∞ω) = ↑k+1 by simp,contDiff_succ_iff_fderiv]
    refine ⟨fun x=>(hasFDerivAt_intg_sph hF1 x).differentiableAt,?_,?_⟩
    · simp
    · rw [he]
      exact ih hD
lemma contDiff_intg_sph
    {H:Type} {W:Type*} [NormGroup H] [NSpace ℝ H] [ProperSpace H]
    [NormGroup W] [NSpace ℝ W] [CompleteSpace W]
    {F:H×Vec→ W} (hF:CD ℝ ∞ F) :
    CD ℝ ∞ (fun x=>∫ n:Sphere,F (x,n.1) ∂surfμ):=by
  rw [contDiff_infty]
  intro k
  exact contDiff_intg_sph_nat k (contDiff_infty.mp hF k)
def sphereSum (g:Vec→ ℝ) (p:ℝ×Vec):ℝ :=
  ∫ n:Sphere,g (p.2+p.1•n.1) ∂surfμ
lemma contDiff_sphSum {g:Vec→ ℝ} (hg:CD ℝ ∞ g) :
    CD ℝ ∞ (sphereSum g):=by
  apply contDiff_intg_sph (F:=fun p:(ℝ×Vec)×Vec=>g (p.1.2+p.1.1•p.2))
  exact hg.comp ((contDiff_snd.comp cdFst).add
    ((contDiff_fst.comp cdFst).smul cdSnd))
lemma sphSum_radial_deriv {g:Vec→ ℝ} (hg:CD ℝ 1 g) (x:Vec) (r:ℝ) :
    HasDerivAt (fun t=>sphereSum g (t,x))
      (∫ n:Sphere,fderiv ℝ g (x+r•n.1) n.1 ∂surfμ) r:=by
  let F:ℝ×Vec→ ℝ:= fun p=>g (x+p.1•p.2)
  have hF:CD ℝ 1 F:= hg.comp (contDiff_const.add (contDiff_fst.smul cdSnd))
  have hd:= (hasFDerivAt_intg_sph hF r).hasDerivAt
  have hDa (n:Sphere):((fderiv ℝ F (r,n.1)).comp
      (ContinuousLinearMap.inl ℝ ℝ Vec)) 1 = fderiv ℝ g (x+r•n.1) n.1:=by
    have hfst:HasFDerivAt (fun p:ℝ×Vec=>p.1)
        (ContinuousLinearMap.fst ℝ ℝ Vec) (r,n.1):= hasFDerivAt_fst
    have hsnd:HasFDerivAt (fun p:ℝ×Vec=>p.2)
        (ContinuousLinearMap.snd ℝ ℝ Vec) (r,n.1):= hasFDerivAt_snd
    have hi:= (fdConst x (r,n.1)).add (hfst.smul hsnd)
    have he:= ((hg.differentiable (by simp)) (x+r•n.1)).hasFDerivAt.comp (r,n.1) hi
    change HasFDerivAt F _ (r,n.1) at he
    rw [he.fderiv]
    simp
  have hc:Cont (fun n:Sphere=>(fderiv ℝ F (r,n.1)).comp
      (ContinuousLinearMap.inl ℝ ℝ Vec)) :=
    ((hF.continuous_fderiv (by simp)).comp (continuous_const.prodMk cVal)).clm_comp cConst
  rw [ContinuousLinearMap.integral_apply (hc.integrable_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace _)) 1] at hd
  simp_rw [hDa] at hd
  exact hd
lemma intg_ball_polar {g:Vec→ ℝ} (hg:Cont g) {R:ℝ} (hR:0≤R) :
    (∫ x in ball (0:Vec) R,g x) =
      ∫ r in 0..R,r^2*sphereSum g (r,0):=by
  have hi:Integrable ((ball (0:Vec) R).indicator g) :=
    (integrable_indicator_iff measurableSet_ball).mpr
      ((hg.continuousOn.integrableOn_compact (isCompact_closedBall (0:Vec) R)).mono_set ball_subset_closedBall)
  rw [← integral_indicator measurableSet_ball,intg_polar hi]
  have he (n:Sphere):(∫ r in Ioi (0:ℝ),r^2•(ball (0:Vec) R).indicator g (r•n.1)) =
      ∫ r in 0..R,r^2*g (r•n.1):=by
    have hf:∀ r∈Ioi (0:ℝ),r^2•(ball (0:Vec) R).indicator g (r•n.1) =
        (Ioo (0:ℝ) R).indicator (fun r=>r^2*g (r•n.1)) r:=by
      intro r hr
      change 0 < r at hr
      have hn:‖r•n.1‖=r:=by simp [normSmul,abs_of_pos hr]
      by_cases hh:r<R
      · rw [indicator_of_mem (show r•n.1∈ball (0:Vec) R by simpa [mem_ball_zero_iff,hn] using hh),
          indicator_of_mem (show r∈Ioo (0:ℝ) R from ⟨hr,hh⟩),smulMul]
      · rw [indicator_of_notMem (show r•n.1 ∉ ball (0:Vec) R by simpa [mem_ball_zero_iff,hn] using hh),
          indicator_of_notMem (show r ∉ Ioo (0:ℝ) R from fun h=>hh h.2),smul_zero]
    rw [setIntegral_congr_fun measurableSet_Ioi hf,setIntegral_indicator measurableSet_Ioo,
      inter_eq_right.mpr Ioo_subset_Ioi_self,← integral_Ioc_eq_integral_Ioo,
      intervalIntegral.integral_of_le hR]
  simp_rw [he]
  have hc:Cont (fun p:ℝ×Sphere=>p.1^2*g (p.1•p.2.1)) :=
    (continuous_fst.pow 2).mul (hg.comp (continuous_fst.smul
      (continuous_subtype_val.comp cSnd)))
  have hi2:Integrable (fun p:ℝ×Sphere=>p.1^2*g (p.1•p.2.1))
      ((volume.restrict (uIoc 0 R)).prod surfμ):=by
    let:IsFiniteMeasure surfμ:= inferInstance
    let:IsFiniteMeasureOnCompacts ((volume:Measure ℝ).prod surfμ) :=
      Measure.prod.instIsFiniteMeasureOnCompacts _ _
    rw [uIoc_of_le hR,Measure.restrict_prod_eq_prod_univ]
    exact (hc.continuousOn.integrableOn_compact
      (μ:= (volume:Measure ℝ).prod surfμ)
      (isCompact_Icc.prod isCompact_univ)).mono_set
      (prod_mono_left Ioc_subset_Icc_self)
  rw [← intervalIntegral_integral_swap hi2]
  apply intervalIntegral.integral_congr
  intro r _
  simp only [sphereSum,zero_add]
  exact integral_const_mul _ _
def laplace (g:Vec→ ℝ):Vec→ ℝ:= divergence (gradient g)
lemma contDiff_grad {g:Vec→ ℝ} (hg:CD ℝ ∞ g) :
    CD ℝ ∞ (gradient g):=by
  exact (InnerProductSpace.toDual ℝ Vec).symm.contDiff.comp
    (contDiff_infty_iff_fderiv.mp hg).2
lemma cont_laplace {g:Vec→ ℝ} (hg:CD ℝ ∞ g):Cont (laplace g) :=
  cont_divg ((contDiff_grad hg).of_le (by simp))
lemma sphSum_flux {g:Vec→ ℝ} (hg:CD ℝ ∞ g) {R:ℝ} (hR:0<R) :
    R^2 * deriv (fun r=>sphereSum g (r,0)) R =
      ∫ r in 0..R,r^2*sphereSum (laplace g) (r,0):=by
  rw [(sphSum_radial_deriv (hg.of_le (by simp)) 0 R).deriv]
  have hdiv:= divg_ball hR ((contDiff_grad hg).of_le (by simp))
  change (∫ x in ball (0:Vec) R,laplace g x) = _ at hdiv
  rw [intg_ball_polar (cont_laplace hg) hR.le] at hdiv
  rw [hdiv,← integral_const_mul]
  apply integral_congr_ae
  filter_upwards [] with n
  simp only [zero_add,dot_eq_inner,inner_gradient_right,conj_trivial]
end RVM
end
end OAI
end
section
namespace OAI
section
namespace RVM
lemma cont_sphSum {g:Vec→ ℝ} (hg:Cont g):Cont (sphereSum g):=by
  apply cont_intg_sph (F:=fun p:(ℝ×Vec)×Vec=>g (p.1.2+p.1.1•p.2))
  exact hg.comp ((continuous_snd.comp cFst).add
    ((continuous_fst.comp cFst).smul cSnd))
lemma sphSum_radial_darboux_zero {g:Vec→ ℝ} (hg:CD ℝ ∞ g)
    {R:ℝ} (hR:0<R) :
    2*deriv (fun r=>sphereSum g (r,0)) R +
      R*deriv (deriv (fun r=>sphereSum g (r,0))) R =
      R*sphereSum (laplace g) (R,0):=by
  let F:ℝ→ ℝ:= fun r=>sphereSum g (r,0)
  have hF:CD ℝ ∞ F:= (contDiff_sphSum hg).comp (contDiff_id.prodMk cdConst)
  have hFd:CD ℝ ∞ (deriv F):= (contDiff_infty_iff_deriv.mp hF).2
  let H:ℝ→ ℝ:= fun r=>r^2*sphereSum (laplace g) (r,0)
  have hh:Cont H:= (continuous_id.pow 2).mul
    ((cont_sphSum (cont_laplace hg)).comp (continuous_id.prodMk cConst))
  have he:(fun r=>r^2*deriv F r) =ᶠ[𝓝 R] (fun r=>∫ s in 0..r,H s):=by
    filter_upwards [Ioi_mem_nhds hR] with r hr
    exact sphSum_flux hg hr
  have hl:= ((hasDerivAt_id R).pow 2).mul
    (hFd.differentiable (by simp) R).hasDerivAt
  have hr:= intervalIntegral.integral_hasDerivAt_right (hh.intervalIntegrable 0 R)
    hh.stronglyMeasurable.stronglyMeasurableAtFilter hh.continuousAt
  have h:= hl.unique (hr.congr_of_eventuallyEq he)
  dsimp only [H] at h
  norm_num at h
  change 2*deriv F R+R*deriv (deriv F) R=R*sphereSum (laplace g) (R,0)
  nlinarith
lemma sphSum_radial_wave_zero {g:Vec→ ℝ} (hg:CD ℝ ∞ g)
    {R:ℝ} (hR:0<R) :
    deriv (deriv (fun r=>r*sphereSum g (r,0))) R =
      R*sphereSum (laplace g) (R,0):=by
  let F:ℝ→ ℝ:= fun r=>sphereSum g (r,0)
  have hF:CD ℝ ∞ F:= (contDiff_sphSum hg).comp (contDiff_id.prodMk cdConst)
  have hFd:CD ℝ ∞ (deriv F):= (contDiff_infty_iff_deriv.mp hF).2
  have hd:deriv (fun r=>r*F r) = fun r=>F r+r*deriv F r:=by
    funext r
    change deriv (id * F) r = _
    convert ((hasDerivAt_id r).mul (hF.differentiable (by simp) r).hasDerivAt).deriv using 1; simp
  change deriv (deriv (fun r=>r*F r)) R = _
  rw [hd]
  change deriv (F + id * deriv F) R = _
  rw [((hF.differentiable (by simp) R).hasDerivAt.add
    ((hasDerivAt_id R).mul (hFd.differentiable (by simp) R).hasDerivAt)).deriv]
  have h:= sphSum_radial_darboux_zero hg hR
  change 2*deriv F R+R*deriv (deriv F) R = _ at h
  dsimp only [id]
  nlinarith
lemma contDiff_spPartial {g:Vec→ ℝ} (hg:CD ℝ ∞ g) (i:Fin 3) :
    CD ℝ ∞ (fun x=>spPartial g x i) :=
  ((contDiff_infty_iff_fderiv.mp hg).2).clm_apply cdConst
lemma grad_apply (g:Vec→ ℝ) (x:Vec) (i:Fin 3) :
    gradient g x i = spPartial g x i:=by
  have h:= inner_gradient_left (𝕜:=ℝ) (f:=g) (x:=x) (y:=basis i)
  rw [← dot_eq_inner] at h
  simpa [dot,basis,spPartial] using h
lemma laplace_eq_sum (g:Vec→ ℝ) (x:Vec) :
    laplace g x = ∑ i:Fin 3,spPartial (fun y=>spPartial g y i) x i:=by
  simp only [laplace,divergence,grad_apply]
lemma spPartial_translate {g:Vec→ ℝ} (hg:Differentiable ℝ g)
    (c x:Vec) (i:Fin 3) :
    spPartial (fun y=>g (c+y)) x i = spPartial g (c+x) i:=by
  have h:= (hg (c+x)).hasFDerivAt.comp x
    ((fdConst c x).add (fdId x))
  change HasFDerivAt (fun y=>g (c+y)) _ x at h
  unfold spPartial
  rw [h.fderiv]
  simp
lemma laplace_translate {g:Vec→ ℝ} (hg:CD ℝ ∞ g) (c x:Vec) :
    laplace (fun y=>g (c+y)) x = laplace g (c+x):=by
  rw [laplace_eq_sum,laplace_eq_sum]
  apply Finset.sum_congr rfl
  intro i _
  have he:(fun y=>spPartial (fun z=>g (c+z)) y i) =
      fun y=>spPartial g (c+y) i:=by
    funext y
    exact spPartial_translate (hg.differentiable (by simp)) c y i
  rw [he]
  exact spPartial_translate ((contDiff_spPartial hg i).differentiable (by simp)) c x i
lemma sphSum_radial_wave {g:Vec→ ℝ} (hg:CD ℝ ∞ g)
    (x:Vec) {R:ℝ} (hR:0<R) :
    deriv (deriv (fun r=>r*sphereSum g (r,x))) R =
      R*sphereSum (laplace g) (R,x):=by
  have hs (r:ℝ):sphereSum (fun y=>g (x+y)) (r,0) = sphereSum g (r,x):=by
    simp only [sphereSum,zero_add]
  have hl (r:ℝ):sphereSum (laplace (fun y=>g (x+y))) (r,0) =
      sphereSum (laplace g) (r,x):=by
    simp only [sphereSum,laplace_translate hg,zero_add]
  have hx:CD ℝ ∞ (fun y=>g (x+y)):= hg.comp (contDiff_const.add contDiff_id)
  convert sphSum_radial_wave_zero hx hR using 1
  · congr 2
    funext r
    rw [hs]
  · rw [hl]
lemma contDiff_laplace {g:Vec→ ℝ} (hg:CD ℝ ∞ g):CD ℝ ∞ (laplace g):=by
  have he:laplace g = fun x=>∑ i:Fin 3,spPartial (fun y=>spPartial g y i) x i :=
    funext (laplace_eq_sum g)
  rw [he]
  exact ContDiff.sum (fun i _=>contDiff_spPartial (contDiff_spPartial hg i) i)
lemma sph_area:surfμ.real univ = 4*Real.pi:=by
  rw [surfμ,Measure.toSphere_real_apply_univ]
  simp only [Vec,finrank_euclideanSpace,Measure.real,EuclideanSpace.volume_ball_fin_three,
    ENNReal.ofReal_one,one_pow,one_mul,ENNReal.toReal_ofReal (by positivity:0≤Real.pi*4/3)]
  norm_num
  ring
def waveK (g:Vec→ ℝ) (p:ℝ×Vec):ℝ :=
  (4*Real.pi)⁻¹ * (p.1*sphereSum g p)
lemma contDiff_waveK {g:Vec→ ℝ} (hg:CD ℝ ∞ g):CD ℝ ∞ (waveK g) :=
  contDiff_const.mul (contDiff_fst.mul (contDiff_sphSum hg))
lemma waveK_zero (g:Vec→ ℝ) (x:Vec):waveK g (0,x)=0:=by simp [waveK]
lemma waveK_init_vel {g:Vec→ ℝ} (hg:CD ℝ ∞ g) (x:Vec) :
    deriv (fun t=>waveK g (t,x)) 0 = g x:=by
  have hd:= ((hasDerivAt_id (0:ℝ)).mul
    (sphSum_radial_deriv (hg.of_le (by simp)) x 0)).const_mul ((4*Real.pi)⁻¹)
  change HasDerivAt (fun t=>waveK g (t,x)) _ 0 at hd
  rw [hd.deriv]
  simp only [id_eq,one_mul,zero_mul,add_zero,sphereSum,zero_smul,add_zero,integral_const,
    smulMul,sph_area]
  field_simp
end RVM
end
end OAI
end
section
namespace OAI
section
namespace RVM
def dirD {H W:Type*} [NormGroup H] [NSpace ℝ H]
    [NormGroup W] [NSpace ℝ W] (F:H→ W) (e x:H):W :=
  fderiv ℝ F x e
lemma contDiff_dirD {H W:Type*} [NormGroup H] [NSpace ℝ H]
    [NormGroup W] [NSpace ℝ W] {F:H→ W}
    (hF:CD ℝ ∞ F) (e:H):CD ℝ ∞ (dirD F e) :=
  (contDiff_infty_iff_fderiv.mp hF).2.clm_apply cdConst
lemma dirD_dirD {H W:Type*} [NormGroup H] [NSpace ℝ H]
    [NormGroup W] [NSpace ℝ W] {F:H→ W}
    (hF:CD ℝ ∞ F) (e v x:H) :
    dirD (dirD F e) v x = fderiv ℝ (fderiv ℝ F) x v e:=by
  unfold dirD
  rw [fderiv_clm_apply ((contDiff_infty_iff_fderiv.mp hF).2.differentiable (by simp) x)
    (daConst e)]
  simp
lemma dirD_comm {H W:Type*} [NormGroup H] [NSpace ℝ H]
    [NormGroup W] [NSpace ℝ W] {F:H→ W}
    (hF:CD ℝ ∞ F) (e v x:H) :
    dirD (dirD F e) v x = dirD (dirD F v) e x:=by
  rw [dirD_dirD hF,dirD_dirD hF]
  exact (hF.contDiffAt.isSymmSndFDerivAt (by simp only [minSmoothness_of_isRCLikeNormedField]; exact ENat.LEInfty.out)).eq v e
lemma deriv_slice_eq_dirD {H W:Type*} [NormGroup H] [NSpace ℝ H]
    [NormGroup W] [NSpace ℝ W] {F:ℝ×H→ W}
    (hF:Differentiable ℝ F) (t:ℝ) (x:H) :
    deriv (fun r=>F (r,x)) t = dirD F (1,0) (t,x):=by
  exact ((hF (t,x)).hasFDerivAt.comp t
    ((fdId (𝕜:=ℝ) t).prodMk (fdConst (𝕜:=ℝ) x t))).hasDerivAt.deriv
lemma deriv_deriv_slice_eq_dirD {H W:Type*} [NormGroup H] [NSpace ℝ H]
    [NormGroup W] [NSpace ℝ W] {F:ℝ×H→ W}
    (hF:CD ℝ ∞ F) (t:ℝ) (x:H) :
    deriv (deriv (fun r=>F (r,x))) t = dirD (dirD F (1,0)) (1,0) (t,x):=by
  have he:deriv (fun r=>F (r,x)) = fun r=>dirD F (1,0) (r,x):=by
    funext r
    exact deriv_slice_eq_dirD (hF.differentiable (by simp)) r x
  rw [he]
  exact deriv_slice_eq_dirD ((contDiff_dirD hF (1,0)).differentiable (by simp)) t x
def volterra {H:Type*} (F:(ℝ×H)×ℝ→ ℝ) (p:ℝ×H):ℝ :=
  ∫ s in 0..p.1,F (p,s)
lemma laplace_slice_eq_dirD {F:ℝ×Vec→ ℝ} (hF:CD ℝ ∞ F) (t:ℝ) (x:Vec) :
    laplace (fun y=>F (t,y)) x =
      ∑ i:Fin 3,dirD (dirD F (0,basis i)) (0,basis i) (t,x):=by
  rw [laplace_eq_sum]
  apply Finset.sum_congr rfl
  intro i _
  have he:(fun y=>spPartial (fun z=>F (t,z)) y i) =
      fun y=>dirD F (0,basis i) (t,y):=by
    funext y
    exact spPartial_time_slice (hF.differentiable (by simp) (t,y)) i
  rw [he]
  exact spPartial_time_slice ((contDiff_dirD hF (0,basis i)).differentiable (by simp) (t,x)) i
def sourceWaveKer (ρ:ℝ×Vec→ ℝ) (z:(ℝ×Vec)×ℝ):ℝ :=
  waveK (fun y=>ρ (z.2,y)) (z.1.1-z.2,z.1.2)
def sourceWave (ρ:ℝ×Vec→ ℝ):ℝ×Vec→ ℝ:= volterra (sourceWaveKer ρ)
lemma contDiff_sourceWaveKer {ρ:ℝ×Vec→ ℝ} (hρ:CD ℝ ∞ ρ) :
    CD ℝ ∞ (sourceWaveKer ρ):=by
  have hF:CD ℝ ∞ (fun z:((ℝ×Vec)×ℝ)×Vec=>
      ρ (z.1.2,z.1.1.2+(z.1.1.1-z.1.2)•z.2)):=by
    apply hρ.comp
    apply (contDiff_snd.comp cdFst).prodMk
    apply (contDiff_snd.comp (contDiff_fst.comp cdFst)).add
    exact ((contDiff_fst.comp (contDiff_fst.comp cdFst)).sub
      (contDiff_snd.comp cdFst)).smul cdSnd
  exact contDiff_const.mul (((contDiff_fst.comp cdFst).sub cdSnd).mul
    (contDiff_intg_sph hF))
lemma contDiff_comp {H:Type*} [NormGroup H] [NSpace ℝ H]
    {F:H→ Vec} (hF:CD ℝ ∞ F) (i:Fin 3):CD ℝ ∞ (fun x=>F x i) :=
  (PiLp.proj 2 (𝕜:=ℝ) (fun _:Fin 3=>ℝ) i).contDiff.comp hF
lemma contDiff_curl {F:Vec→ Vec} (hF:CD ℝ ∞ F):CD ℝ ∞ (curl F):=by
  apply contDiff_euclidean.mpr
  intro i
  fin_cases i <;> exact (contDiff_spPartial (contDiff_comp hF _) _).sub
    (contDiff_spPartial (contDiff_comp hF _) _)
lemma spPartial_sum {ι:Type*} (s:Finset ι) {f:ι→ Vec→ ℝ}
    (hf:∀ i∈s,Differentiable ℝ (f i)) (x:Vec) (j:Fin 3) :
    spPartial (fun y=>∑ i∈s,f i y) x j = ∑ i∈s,spPartial (f i) x j:=by
  unfold spPartial
  rw [fderiv_fun_sum (fun i hi=>hf i hi x)]
  simp
lemma spPartial_comm {g:Vec→ ℝ} (hg:CD ℝ ∞ g) (x:Vec) (i j:Fin 3) :
    spPartial (fun y=>spPartial g y i) x j =
      spPartial (fun y=>spPartial g y j) x i :=
  dirD_comm hg (basis i) (basis j) x
lemma curl_curl_comp {F:Vec→ Vec} (hF:CD ℝ ∞ F) (x:Vec) (i:Fin 3) :
    curl (curl F) x i = spPartial (divergence F) x i-laplace (fun y=>F y i) x:=by
  have hc (i j:Fin 3):DiffAt ℝ (fun y=>spPartial (fun z=>F z i) y j) x :=
    (contDiff_spPartial (contDiff_comp hF i) j).differentiable (by simp) x
  have hsum:spPartial (divergence F) x i =
      ∑ j:Fin 3,spPartial (fun y=>spPartial (fun z=>F z j) y j) x i:=by
    apply spPartial_sum
    intro j _
    exact (contDiff_spPartial (contDiff_comp hF j) j).differentiable (by simp)
  rw [hsum,laplace_eq_sum]
  fin_cases i <;> simp [curl,Fin.sum_univ_succ]
  all_goals simp only [spPartial_sub (hc _ _) (hc _ _)]
  · rw [spPartial_comm (contDiff_comp hF 1) x 0 1,
      spPartial_comm (contDiff_comp hF 2) x 0 2]
    ring
  · rw [spPartial_comm (contDiff_comp hF 2) x 1 2,
      spPartial_comm (contDiff_comp hF 0) x 1 0]
    ring
  · rw [spPartial_comm (contDiff_comp hF 0) x 2 0,
      spPartial_comm (contDiff_comp hF 1) x 2 1]
    ring
section CompactParameter
variable {α:Type*} [TopologicalSpace α] [MeasurableSpace α] [BorelSpace α]
  [CompactSpace α] [SecondCountableTopology α] (μ:Measure α) [IsFiniteMeasure μ]
  {ι:α→ Vec} (hι:Cont ι)
include hι
end CompactParameter
lemma integ_conePot {ρ:ℝ×Vec→ ℝ} (hρ:Cont ρ)
    {t:ℝ} (_ht:0≤t) (x:Vec) :
    IntegrableOn (fun z:Vec=>ρ (t-‖z‖,x+z)/‖z‖) (ball 0 t):=by
  have hc:Cont (fun z:Vec=>ρ (t-‖z‖,x+z)) :=
    hρ.comp ((continuous_const.sub continuous_norm).prodMk (continuous_const.add cId))
  obtain ⟨C,hC⟩:= ((isCompact_closedBall (0:Vec) t).image hc).isBounded.exists_norm_le
  apply integrableOn_ball_of_norm_le_rpow (by simp)
    (α:=1) (C:=C) (by simp)
  · apply ae_restrict_of_forall_mem measurableSet_ball
    intro z hz
    have hh:= hC _ ⟨z,ball_subset_closedBall hz,rfl⟩
    rw [norm_div,norm_norm,Real.rpow_neg_one,div_eq_mul_inv]
    exact mulRight hh (inv_nonneg.mpr (norm0 z))
  · exact (hc.measurable.div continuous_norm.measurable).aestronglyMeasurable
lemma sourceWave_ball {ρ:ℝ×Vec→ ℝ} (hρ:Cont ρ)
    {t:ℝ} (ht:0≤t) (x:Vec) :
    sourceWave ρ (t,x) = (4*Real.pi)⁻¹ *
      ∫ z in ball (0:Vec) t,ρ (t-‖z‖,x+z)/‖z‖:=by
  have hi:= (integ_conePot hρ ht x).integrable_indicator measurableSet_ball
  rw [← integral_indicator measurableSet_ball,intg_polar hi]
  have he (n:Sphere) :
      (∫ r in Ioi (0:ℝ),r^2•(ball (0:Vec) t).indicator
        (fun z=>ρ (t-‖z‖,x+z)/‖z‖) (r•n.1)) =
      ∫ r in 0..t,r*ρ (t-r,x+r•n.1):=by
    have hf:∀ r∈Ioi (0:ℝ),r^2•(ball (0:Vec) t).indicator
        (fun z=>ρ (t-‖z‖,x+z)/‖z‖) (r•n.1) =
        (Ioo (0:ℝ) t).indicator (fun r=>r*ρ (t-r,x+r•n.1)) r:=by
      intro r hr
      change 0<r at hr
      have hn:‖r•n.1‖=r:=by simp [normSmul,abs_of_pos hr]
      by_cases hh:r<t
      · rw [indicator_of_mem (show r•n.1∈ball (0:Vec) t by simpa [mem_ball_zero_iff,hn] using hh),
          indicator_of_mem (show r∈Ioo (0:ℝ) t from ⟨hr,hh⟩),smulMul,hn]
        field_simp
      · rw [indicator_of_notMem (show r•n.1 ∉ ball (0:Vec) t by simpa [mem_ball_zero_iff,hn] using hh),
          indicator_of_notMem (show r ∉ Ioo (0:ℝ) t from fun h=>hh h.2),smul_zero]
    rw [setIntegral_congr_fun measurableSet_Ioi hf,setIntegral_indicator measurableSet_Ioo,
      inter_eq_right.mpr Ioo_subset_Ioi_self,← integral_Ioc_eq_integral_Ioo,
      intervalIntegral.integral_of_le ht]
  simp_rw [he]
  have hc:Cont (fun p:ℝ×Sphere=>p.1*ρ (t-p.1,x+p.1•p.2.1)) :=
    continuous_fst.mul (hρ.comp ((continuous_const.sub cFst).prodMk
      (continuous_const.add (continuous_fst.smul (continuous_subtype_val.comp cSnd)))))
  have hi2:Integrable (fun p:ℝ×Sphere=>p.1*ρ (t-p.1,x+p.1•p.2.1))
      ((volume.restrict (uIoc 0 t)).prod surfμ):=by
    let:IsFiniteMeasure surfμ:= inferInstance
    let:IsFiniteMeasureOnCompacts ((volume:Measure ℝ).prod surfμ) :=
      Measure.prod.instIsFiniteMeasureOnCompacts _ _
    rw [uIoc_of_le ht,Measure.restrict_prod_eq_prod_univ]
    exact (hc.continuousOn.integrableOn_compact
      (μ:= (volume:Measure ℝ).prod surfμ)
      (isCompact_Icc.prod isCompact_univ)).mono_set
      (prod_mono_left Ioc_subset_Icc_self)
  rw [← intervalIntegral_integral_swap hi2]
  have hs:sourceWave ρ (t,x) = (4*Real.pi)⁻¹ *
      ∫ s in 0..t,(t-s)*(∫ n:Sphere,ρ (s,x+(t-s)•n.1) ∂surfμ):=by
    simp only [sourceWave,volterra,sourceWaveKer,waveK,sphereSum]
    exact intervalIntegral.integral_const_mul _ _
  rw [hs]
  congr 1
  calc
    _ = ∫ r in 0..t,r*(∫ n:Sphere,ρ (t-r,x+r•n.1) ∂surfμ):=by
      have hh:= intervalIntegral.integral_comp_sub_left
        (fun r=>r*(∫ n:Sphere,ρ (t-r,x+r•n.1) ∂surfμ)) (a:=0) (b:=t) t
      simpa only [sub_self,subZero,sub_sub_cancel] using hh
    _ = _:= intervalIntegral.integral_congr (fun r _=>(integral_const_mul _ _).symm)
end RVM
end
end OAI
end
section
namespace OAI
section
section
namespace RVM
lemma dirD_comp {H:Type*} [NormGroup H] [NSpace ℝ H]
    {F:H→ Vec} (hF:Differentiable ℝ F) (p e:H) (i:Fin 3) :
    dirD (fun z=>F z i) e p = dirD F e p i:=by
  have h:= (PiLp.proj 2 (𝕜:=ℝ) (fun _:Fin 3=>ℝ) i).hasFDerivAt.comp p (hF p).hasFDerivAt
  change HasFDerivAt (fun z=>F z i) _ p at h
  unfold dirD
  rw [h.fderiv]
  rfl
lemma divg_smul {g:Vec→ ℝ} {F:Vec→ Vec} {x:Vec}
    (hg:DiffAt ℝ g x) (hF:DiffAt ℝ F x) :
    divergence (fun y=>g y•F y) x =
      dot (gradient g x) (F x) + g x * divergence F x:=by
  have hc (i:Fin 3):DiffAt ℝ (fun y=>F y i) x :=
    (PiLp.proj 2 (𝕜:=ℝ) (fun _:Fin 3=>ℝ) i).differentiableAt.comp x hF
  have hm (i:Fin 3):spPartial (fun y=>g y * F y i) x i =
      g x * spPartial (fun y=>F y i) x i + F x i * spPartial g x i :=
    spPartial_mul hg (hc i) i
  simp only [divergence,PiLp.smul_apply,smulMul,hm,dot,
    grad_apply,Finset.sum_add_distrib,Finset.mul_sum]
  rw [add_comm]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  ring
lemma dirD_sub {H W:Type*} [NormGroup H] [NSpace ℝ H]
    [NormGroup W] [NSpace ℝ W] {F G:H→ W}
    (hF:Differentiable ℝ F) (hG:Differentiable ℝ G) (e:H) :
    dirD (fun p=>F p-G p) e = fun p=>dirD F e p-dirD G e p:=by
  funext p
  simp only [dirD,fderiv_fun_sub (hF p) (hG p),sub_apply]
def waveBox (u:ℝ×Vec→ ℝ) (p:ℝ×Vec):ℝ :=
  dirD (dirD u (1,0)) (1,0) p -
    ∑ i:Fin 3,dirD (dirD u (0,basis i)) (0,basis i) p
lemma waveBox_eq {u:ℝ×Vec→ ℝ} (hu:CD ℝ ∞ u) (t:ℝ) (x:Vec) :
    waveBox u (t,x) = deriv (deriv (fun r=>u (r,x))) t -laplace (fun y=>u (t,y)) x:=by
  rw [deriv_deriv_slice_eq_dirD hu,laplace_slice_eq_dirD hu]
  rfl
lemma contDiff_waveBox {u:ℝ×Vec→ ℝ} (hu:CD ℝ ∞ u):CD ℝ ∞ (waveBox u) :=
  (contDiff_dirD (contDiff_dirD hu (1,0)) (1,0)).sub
    (ContDiff.sum (fun i _=>contDiff_dirD (contDiff_dirD hu (0,basis i)) (0,basis i)))
def freeWave (g h:Vec→ ℝ) (p:ℝ×Vec):ℝ :=
  dirD (waveK g) (1,0) p + waveK h p
lemma contDiff_freeWave {g h:Vec→ ℝ} (hg:CD ℝ ∞ g) (hh:CD ℝ ∞ h) :
    CD ℝ ∞ (freeWave g h) :=
  (contDiff_dirD (contDiff_waveK hg) (1,0)).add (contDiff_waveK hh)
def curlA:Fin 3→ Fin 3:= ![1,2,0]
def curlB:Fin 3→ Fin 3:= ![2,0,1]
def spaceCurl (F:Field) (p:ℝ×Vec):Vec :=
  WithLp.toLp 2 (fun i=>dirD F (0,basis (curlA i)) p (curlB i) -
    dirD F (0,basis (curlB i)) p (curlA i))
lemma spaceCurl_apply (F:Field) (p:ℝ×Vec) (i:Fin 3) :
    spaceCurl F p i = dirD F (0,basis (curlA i)) p (curlB i) -
      dirD F (0,basis (curlB i)) p (curlA i):= rfl
lemma contDiff_spaceCurl {F:Field} (hF:CD ℝ ∞ F):CD ℝ ∞ (spaceCurl F):=by
  apply contDiff_euclidean.mpr
  intro i
  exact (contDiff_comp (contDiff_dirD hF _) _).sub
    (contDiff_comp (contDiff_dirD hF _) _)
lemma spaceCurl_slice {F:Field} (hF:Differentiable ℝ F) (t:ℝ) (x:Vec) :
    spaceCurl F (t,x) = curl (fun y=>F (t,y)) x:=by
  have hc (i:Fin 3):Differentiable ℝ (fun p=>F p i) :=
    (PiLp.proj 2 (𝕜:=ℝ) (fun _:Fin 3=>ℝ) i).differentiable.comp hF
  have hh (i j:Fin 3):spPartial (fun y=>F (t,y) i) x j =
      dirD F (0,basis j) (t,x) i:=by
    rw [spPartial_time_slice (hc i (t,x))]
    exact dirD_comp hF (t,x) (0,basis j) i
  ext i
  fin_cases i <;> simp [spaceCurl_apply,curl,curlA,curlB,hh]
lemma dirD_spaceCurl {F:Field} (hF:CD ℝ ∞ F) (e p:ℝ×Vec) :
    dirD (spaceCurl F) e p = spaceCurl (dirD F e) p:=by
  ext i
  rw [← dirD_comp ((contDiff_spaceCurl hF).differentiable (by simp))]
  change dirD (fun q=>dirD F (0,basis (curlA i)) q (curlB i) -
    dirD F (0,basis (curlB i)) q (curlA i)) e p = _
  rw [dirD_sub ((contDiff_comp (contDiff_dirD hF _) _).differentiable (by simp))
    ((contDiff_comp (contDiff_dirD hF _) _).differentiable (by simp))]
  dsimp only
  rw [dirD_comp ((contDiff_dirD hF _).differentiable (by simp)),
    dirD_comp ((contDiff_dirD hF _).differentiable (by simp)),
    dirD_comm hF (0,basis (curlA i)) e,dirD_comm hF (0,basis (curlB i)) e]
  rfl
lemma spaceCurl_sub {F G:Field} (hF:Differentiable ℝ F) (hG:Differentiable ℝ G) :
    spaceCurl (fun p=>F p-G p) = fun p=>spaceCurl F p-spaceCurl G p:=by
  funext p
  ext i
  simp only [spaceCurl_apply,dirD_sub hF hG,PiLp.sub_apply]
  ring
lemma spaceCurl_neg (F:Field):spaceCurl (fun p=>-F p) = fun p=>-spaceCurl F p:=by
  funext p
  ext i
  simp [spaceCurl_apply,dirD,fderiv_fun_neg,PiLp.neg_apply]
  ring
lemma contDiff_field_slice {F:Field} (hF:CD ℝ ∞ F) (t:ℝ) :
    CD ℝ ∞ (fun x=>F (t,x)):= hF.comp (contDiff_const.prodMk contDiff_id)
lemma spaceCurl_spaceCurl_comp {F:Field} (hF:CD ℝ ∞ F)
    (t:ℝ) (x:Vec) (i:Fin 3) :
    spaceCurl (spaceCurl F) (t,x) i =
      spPartial (divergence (fun y=>F (t,y))) x i-laplace (fun y=>F (t,y) i) x:=by
  rw [spaceCurl_slice ((contDiff_spaceCurl hF).differentiable (by simp))]
  have he:(fun y=>spaceCurl F (t,y)) = curl (fun y=>F (t,y)) :=
    funext (spaceCurl_slice (hF.differentiable (by simp)) t)
  rw [he,curl_curl_comp (contDiff_field_slice hF t)]
lemma dirD_eq_of_eventuallyEq {H W:Type*} [NormGroup H] [NSpace ℝ H]
    [NormGroup W] [NSpace ℝ W] {F G:H→ W} {p:H}
    (h:F =ᶠ[𝓝 p] G) (e:H):dirD F e p = dirD G e p:=by
  unfold dirD
  rw [h.fderiv_eq]
lemma spaceCurl_eq_of_eventuallyEq {F G:Field} {p:ℝ×Vec}
    (h:F =ᶠ[𝓝 p] G):spaceCurl F p=spaceCurl G p:=by
  ext i
  simp only [spaceCurl_apply,dirD_eq_of_eventuallyEq h]
lemma interval_time_eventuallyEq {W:Type*} {F G:ℝ×Vec→ W} {a b t:ℝ}
    (h:∀ r∈Ioo a b,∀ x,F (r,x)=G (r,x)) (ht:t∈Ioo a b) (x:Vec) :
    F =ᶠ[𝓝 (t,x)] G:=by
  filter_upwards [(isOpen_Ioo.preimage cFst).mem_nhds ht] with p hp
  exact h p.1 hp p.2
lemma dirD_dirD_comp {H:Type*} [NormGroup H] [NSpace ℝ H]
    {F:H→ Vec} (hF:CD ℝ ∞ F) (e v p:H) (i:Fin 3) :
    dirD (dirD (fun q=>F q i) e) v p = dirD (dirD F e) v p i:=by
  have hh:dirD (fun q=>F q i) e = fun q=>dirD F e q i :=
    funext (fun q=>dirD_comp (hF.differentiable (by simp)) q e i)
  rw [hh,dirD_comp ((contDiff_dirD hF e).differentiable (by simp))]
lemma waveBox_comp_eq {F:Field} (hF:CD ℝ ∞ F) (t:ℝ) (x:Vec) (i:Fin 3) :
    waveBox (fun p=>F p i) (t,x) = dirD (dirD F (1,0)) (1,0) (t,x) i -
      laplace (fun y=>F (t,y) i) x:=by
  rw [waveBox_eq (contDiff_comp hF i),
    deriv_deriv_slice_eq_dirD (contDiff_comp hF i),dirD_dirD_comp hF]
lemma maxwell_elec_wave {E B j:Field} {ρ:ℝ×Vec→ ℝ} {a b t:ℝ}
    (hE:CD ℝ ∞ E) (hB:CD ℝ ∞ B) (hj:CD ℝ ∞ j)
    (hEt:∀ r∈Ioo a b,∀ x,dirD E (1,0) (r,x)=spaceCurl B (r,x)-j (r,x))
    (hBt:∀ r∈Ioo a b,∀ x,dirD B (1,0) (r,x) = -spaceCurl E (r,x))
    (hDiv:∀ r∈Ioo a b,∀ x,divergence (fun y=>E (r,y)) x=ρ (r,x))
    (ht:t∈Ioo a b) (x:Vec) (i:Fin 3) :
    waveBox (fun p=>E p i) (t,x) = -spPartial (fun y=>ρ (t,y)) x i-
      dirD j (1,0) (t,x) i:=by
  have hdd:= dirD_eq_of_eventuallyEq (interval_time_eventuallyEq (F:=dirD E (1,0)) (G:=fun p=>spaceCurl B p-j p) hEt ht x) (1,0)
  rw [dirD_sub ((contDiff_spaceCurl hB).differentiable (by simp))
    (hj.differentiable (by simp))] at hdd
  dsimp only at hdd
  rw [dirD_spaceCurl hB] at hdd
  have hc:= spaceCurl_eq_of_eventuallyEq (interval_time_eventuallyEq (F:=dirD B (1,0)) (G:=fun p=>-spaceCurl E p) hBt ht x)
  rw [spaceCurl_neg] at hc
  rw [hc] at hdd
  rw [waveBox_comp_eq hE,hdd,PiLp.sub_apply,PiLp.neg_apply,
    spaceCurl_spaceCurl_comp hE]
  have hd:divergence (fun y=>E (t,y)) = fun y=>ρ (t,y):= funext (hDiv t ht)
  rw [hd]
  ring
lemma maxwell_mag_wave {E B j:Field} {a b t:ℝ}
    (hE:CD ℝ ∞ E) (hB:CD ℝ ∞ B) (hj:CD ℝ ∞ j)
    (hEt:∀ r∈Ioo a b,∀ x,dirD E (1,0) (r,x)=spaceCurl B (r,x)-j (r,x))
    (hBt:∀ r∈Ioo a b,∀ x,dirD B (1,0) (r,x) = -spaceCurl E (r,x))
    (hDiv:∀ r∈Ioo a b,∀ x,divergence (fun y=>B (r,y)) x=0)
    (ht:t∈Ioo a b) (x:Vec) (i:Fin 3) :
    waveBox (fun p=>B p i) (t,x) = spaceCurl j (t,x) i:=by
  have hdd:= dirD_eq_of_eventuallyEq (interval_time_eventuallyEq (F:=dirD B (1,0)) (G:=fun p=>-spaceCurl E p) hBt ht x) (1,0)
  have hn:dirD (fun p=>-spaceCurl E p) (1,0) (t,x) = -dirD (spaceCurl E) (1,0) (t,x):=by
    simp [dirD,fderiv_fun_neg]
  rw [hn,dirD_spaceCurl hE] at hdd
  have hc:= spaceCurl_eq_of_eventuallyEq (interval_time_eventuallyEq (F:=dirD E (1,0)) (G:=fun p=>spaceCurl B p-j p) hEt ht x)
  rw [spaceCurl_sub ((contDiff_spaceCurl hB).differentiable (by simp))
    (hj.differentiable (by simp))] at hc
  dsimp only at hc
  rw [hc] at hdd
  rw [waveBox_comp_eq hB,hdd,PiLp.neg_apply,PiLp.sub_apply,
    spaceCurl_spaceCurl_comp hB]
  have hd:divergence (fun y=>B (t,y)) = fun _=>(0:ℝ):= funext (hDiv t ht)
  rw [hd]
  simp [spPartial]
end RVM
end
namespace RVM
lemma dirD_sp_slice {F:ℝ×Vec→ ℝ} (hF:Differentiable ℝ F)
    (t:ℝ) (x:Vec) (i:Fin 3) :
    dirD F (0,basis i) (t,x)=spPartial (fun y=>F (t,y)) x i :=
  (spPartial_time_slice (hF (t,x)) i).symm
def elecPotComp (ρ:ℝ×Vec→ ℝ) (j:Field) (i:Fin 3):ℝ×Vec→ ℝ :=
  fun p=>-sourceWave (dirD ρ (0,basis i)) p - (waveK (fun y=>j (0,y) i) p + sourceWave (dirD (fun z=>j z i) (1,0)) p)
def magPotComp (j:Field) (i:Fin 3):ℝ×Vec→ ℝ :=
  fun p=>sourceWave (dirD (fun z=>j z (curlB i)) (0,basis (curlA i))) p - sourceWave (dirD (fun z=>j z (curlA i)) (0,basis (curlB i))) p
end RVM
end
end OAI
end
section
namespace OAI
section
namespace RVM
section PositiveExtension
variable {H W:Type*} [NormGroup H] [NSpace ℝ H]
  [NormGroup W] [NSpace ℝ W]
def posTimeCut (a t:ℝ):ℝ:= Real.smoothTransition ((t-a/4)/(a/4))
def posTimeExtend (a:ℝ) (F:ℝ×H→ W) (p:ℝ×H):W :=
  posTimeCut a p.1•F p
def posTimeShift (a:ℝ) (F:ℝ×H→ W) (p:ℝ×H):W :=
  posTimeExtend a F (a+p.1,p.2)
lemma contDiff_posTimeCut (a:ℝ):CD ℝ ∞ (posTimeCut a) :=
  Real.smoothTransition.contDiff.comp ((contDiff_id.sub cdConst).div_const (a/4))
lemma posTimeCut_zero {a t:ℝ} (ha:0<a) (ht:t≤a/4):posTimeCut a t=0 :=
  Real.smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr ht) (by positivity))
lemma posTimeCut_one {a t:ℝ} (ha:0<a) (ht:a/2≤t):posTimeCut a t=1:=by
  apply Real.smoothTransition.one_of_one_le
  apply (le_div_iff₀ (by positivity:0<a/4)).mpr
  linarith
lemma contDiff_posTimeExtend {a:ℝ} (ha:0<a) {F:ℝ×H→ W}
    (hF:∀ p,0<p.1→ CDAt ℝ ∞ F p):CD ℝ ∞ (posTimeExtend a F):=by
  rw [contDiff_iff_contDiffAt]
  intro p
  by_cases hp:0<p.1
  · exact ((contDiff_posTimeCut a).comp cdFst).contDiffAt.smul (hF p hp)
  · have he:posTimeExtend a F =ᶠ[𝓝 p] (fun _=>0):=by
      have hnh:{q:ℝ×H | q.1<a/4}∈𝓝 p :=
        (isOpen_lt cFst cConst).mem_nhds (show p.1<a/4 by linarith)
      filter_upwards [hnh] with q hq
      simp only [posTimeExtend,posTimeCut_zero ha hq.le,zero_smul]
    exact contDiffAt_const.congr_of_eventuallyEq he
omit [NSpace ℝ H] in
lemma posTimeExtend_eventually_eq {a:ℝ} (ha:0<a) (F:ℝ×H→ W)
    {p:ℝ×H} (hp:a/2<p.1):posTimeExtend a F =ᶠ[𝓝 p] F:=by
  filter_upwards [(isOpen_lt cConst cFst).mem_nhds hp] with q hq
  simp only [posTimeExtend,posTimeCut_one ha hq.le,one_smul]
lemma contDiff_posTimeShift {a:ℝ} (ha:0<a) {F:ℝ×H→ W}
    (hF:∀ p,0<p.1→ CDAt ℝ ∞ F p):CD ℝ ∞ (posTimeShift a F) :=
  (contDiff_posTimeExtend ha hF).comp ((contDiff_const.add cdFst).prodMk cdSnd)
omit [NormGroup H] [NSpace ℝ H] in
lemma posTimeShift_eq {a t:ℝ} (ha:0<a) (ht:0≤t) (F:ℝ×H→ W) (x:H) :
    posTimeShift a F (t,x)=F (a+t,x):=by
  change posTimeCut a (a+t)•F (a+t,x)=_
  rw [posTimeCut_one ha (by linarith),one_smul]
lemma fderiv_posTimeShift {a t:ℝ} (ha:0<a) (ht:0≤t) {F:ℝ×H→ W} (x:H)
    (hF:DiffAt ℝ F (a+t,x)) :
    fderiv ℝ (posTimeShift a F) (t,x)=fderiv ℝ F (a+t,x):=by
  have he:= posTimeExtend_eventually_eq ha F (show a/2<(a+t,x).1 by dsimp; linarith)
  have hD:HasFDerivAt (fun p:ℝ×H=>(a+p.1,p.2)) (ContinuousLinearMap.id ℝ (ℝ×H)) (t,x):=by
    simpa only [Prod.add_def,zero_add,id_eq] using
      (fdId (𝕜:=ℝ) (t,x)).const_add (a,0)
  have hP:DiffAt ℝ (posTimeExtend a F) (a+t,x):= hF.congr_of_eventuallyEq he
  have h:= hP.hasFDerivAt.comp (t,x) hD
  change HasFDerivAt (posTimeShift a F) _ (t,x) at h
  rw [h.fderiv,he.fderiv_eq]
  simp
end PositiveExtension
lemma SmthOnFinHors.field_pos {s:Solution} (hs:SmthOnFinHors s)
    {p:ℝ×Vec} (hp:0<p.1):CDAt ℝ ∞ s.E p ∧ CDAt ℝ ∞ s.B p:=by
  have hT:0≤p.1+1:=by linarith
  have hn:fieldSlab (p.1+1)∈𝓝 p:=by
    have hnh:{q:ℝ×Vec | q.1∈Ioo 0 (p.1+1)}∈𝓝 p :=
      (isOpen_Ioo.preimage cFst).mem_nhds ⟨hp,by linarith⟩
    exact mem_of_superset hnh (fun q hq=>⟨hq.1.le,hq.2.le⟩)
  exact ⟨(hs _ hT).2.1.contDiffAt hn,(hs _ hT).2.2.contDiffAt hn⟩
lemma SmthOnFinHors.part_pos {s:Solution} (hs:SmthOnFinHors s)
    {p:ℝ×Phase} (hp:0<p.1):CDAt ℝ ∞ s.f p:=by
  have hT:0≤p.1+1:=by linarith
  apply (hs _ hT).1.contDiffAt
  exact mem_of_superset ((isOpen_Ioo.preimage (cFst:Cont (Prod.fst:ℝ×Phase→ ℝ))).mem_nhds
    (show p.1∈Ioo 0 (p.1+1) from ⟨hp,by linarith⟩)) (fun q hq=>⟨hq.1.le,hq.2.le⟩)
lemma SmthOnFinHors.moms_pos {s:Solution} (hs:SmthOnFinHors s)
    (hc:CptOnFinHors s) {p:ℝ×Vec} (hp:0<p.1) :
    CDAt ℝ ∞ (fun q:ℝ×Vec=>rho (fun z=>s.f (q.1,z)) q.2) p ∧
    CDAt ℝ ∞ (fun q:ℝ×Vec=>current (fun z=>s.f (q.1,z)) q.2) p:=by
  let U:Set (ℝ×Vec):= {q | q.1∈Ioo 0 (p.1+1)}
  have hU:IsOpen U:= isOpen_Ioo.preimage cFst
  have hpU:p∈U:= ⟨hp,by linarith⟩
  have hT:0≤p.1+1:=by linarith
  obtain ⟨K,hK,hz⟩:= hc _ hT
  have hF:CDOn ℝ ∞ (partBySpacetime s.f) (U ×ˢ (univ:Set Vec)):=by
    intro z hz'
    apply (hs.part_pos hz'.1.1).comp (f:=fun w:(ℝ×Vec)×Vec=>(w.1.1,w.1.2,w.2)) z
      ((contDiff_reassociate).contDiffAt) |>.contDiffWithinAt
  have hzero:∀ q∈U,∀ v ∉ Prod.snd '' K,partBySpacetime s.f (q,v)=0:=by
    intro q hq v hv
    by_contra hne
    exact hv ⟨(q.2,v),hz q.1 ⟨hq.1.le,hq.2.le⟩ (subset_tsupport _ hne),rfl⟩
  have hr:= contDiffOn_intg_unif_supp hU (hK.image cSnd) hF hzero
  have hJ:CDOn ℝ ∞ (fun z:(ℝ×Vec)×Vec=>partBySpacetime s.f z•velocity z.2)
      (U ×ˢ univ):= hF.smul ((contDiff_vel.comp cdSnd).contDiffOn)
  have hzeroJ:∀ q∈U,∀ v ∉ Prod.snd '' K,partBySpacetime s.f (q,v)•velocity v=0:=by
    intro q hq v hv
    rw [hzero q hq v hv,zero_smul]
  have hj:= contDiffOn_intg_unif_supp hU (hK.image cSnd) hJ hzeroJ
  exact ⟨hr.contDiffAt (hU.mem_nhds hpU),hj.contDiffAt (hU.mem_nhds hpU)⟩
lemma spaceCurl_posTimeShift {a t:ℝ} (ha:0<a) (ht:0≤t) {F:Field}
    (hF:∀ p,0<p.1→ CDAt ℝ ∞ F p) (x:Vec) :
    spaceCurl (posTimeShift a F) (t,x)=curl (fun y=>F (a+t,y)) x:=by
  rw [spaceCurl_slice ((contDiff_posTimeShift ha hF).differentiable (by simp))]
  congr 1
  funext y
  exact posTimeShift_eq ha ht F y
end RVM
end
end OAI
end
section
namespace OAI
section
namespace RVM
lemma norm_relativistic_proj_le (u h:Vec) (hu:‖u‖≤ 1) :
    ‖h-dot u h•u‖≤ ‖h‖:=by
  have hsq:‖h-dot u h•u‖^2 = ‖h‖^2-2*(dot u h)^2+(dot u h)^2*‖u‖^2:=by
    rw [norm_sub_sq_real,normSmul,Real.norm_eq_abs,mul_pow,sq_abs,← dot_eq_inner,
      dot_smul_right,dot_comm h u]
    ring
  have hu2:‖u‖^2≤ 1:=by nlinarith [norm0 u]
  have hh:= mulLeft hu2 (sq_nonneg (dot u h))
  nlinarith [norm0 (h-dot u h•u),norm0 h,sq_nonneg (dot u h)]
end RVM
end
end OAI
end
section
namespace OAI
section
namespace RVM
def physElecKer (r:ℝ) (n u b:Vec):Vec :=
  ((1-dot u u)/(r^2*(1-dot n u)^3))•(n-u) +
    (r*(1-dot n u)^3)⁻¹•((dot n b)•(n-u)-(1-dot n u)•b)
end RVM
end
end OAI
end
section
namespace OAI
section
namespace RVM
lemma intOn_norm_rpow_neg {α R:ℝ} (hα:α<3) :
    IntegrableOn (fun z:Vec=>‖z‖ ^ (-α)) (ball (0:Vec) R):=by
  apply integrableOn_ball_of_norm_le_rpow (by simp) (C:=1) (α:=α) (by simpa using hα)
  · exact ae_of_all _ (fun z=>by rw [Real.norm_eq_abs,abs_of_nonneg (Real.rpow_nonneg (norm0 z) _)]; simp)
  · exact (continuous_norm.measurable.pow measurable_const).aestronglyMeasurable
lemma dot_zero_right_rvm (a:Vec):dot a 0=0:=by simp [dot]
lemma dot_zero_left_rvm (a:Vec):dot 0 a=0:=by simp [dot]
lemma hasDerivAt_norm_nonzero {Y:ℝ→ Vec} {u:Vec} {s:ℝ}
    (hY:HasDerivAt Y u s) (h0:Y s≠0) :
    HasDerivAt (fun t=>‖Y t‖) (dot (Y s) u / ‖Y s‖) s:=by
  have hn:= (hY.differentiableAt.norm ℝ h0).hasDerivAt
  have he:= (hn.pow 2).unique hY.norm_sq
  simp only [Nat.cast_ofNat,Nat.reduceSub,pow_one,← dot_eq_inner] at he
  have hr:‖Y s‖≠0:= norm_ne_zero_iff.mpr h0
  have he':deriv (fun t=>‖Y t‖) s = dot (Y s) u / ‖Y s‖:=by
    apply (eq_div_iff hr).mpr
    linarith
  rwa [he'] at hn
def coneRadius (x y:Vec):ℝ:= ‖x-y‖
def coneDir (x y:Vec):Vec:= (coneRadius x y)⁻¹•(x-y)
lemma coneDir_norm {x y:Vec} (h:x≠y):‖coneDir x y‖=1:=by
  have hr:0<‖x-y‖:= norm_pos_iff.mpr (sub_ne_zero.mpr h)
  simp [coneDir,coneRadius,normSmul,hr.ne']
lemma hasDerivAt_crad {Y:ℝ→ Vec} {u x:Vec} {s:ℝ}
    (hY:HasDerivAt Y u s) (h:x≠Y s) :
    HasDerivAt (coneRadius x ∘ Y) (-dot (coneDir x (Y s)) u) s:=by
  have hh:= hasDerivAt_norm_nonzero ((dConst s x).sub hY)
    (sub_ne_zero.mpr h)
  convert hh using 1
  · rfl
  · simp only [coneDir,coneRadius,dot_smul_left,zero_sub,Pi.sub_apply]
    simp only [dot,PiLp.neg_apply,mul_neg,Finset.sum_neg_distrib]
    ring
lemma hasDerivAt_eulerian_dir {Y:ℝ→ Vec} {u x:Vec} {s:ℝ}
    (hY:HasDerivAt Y u s) (h:x≠Y s) :
    HasDerivAt (coneDir x ∘ Y)
      ((coneRadius x (Y s))⁻¹ •
        (dot (coneDir x (Y s)) u•coneDir x (Y s)-u)) s:=by
  have hr:= hasDerivAt_crad hY h
  have hr0:coneRadius x (Y s)≠0:= norm_ne_zero_iff.mpr (sub_ne_zero.mpr h)
  have hh:= (hr.inv hr0).smul ((dConst s x).sub hY)
  convert hh using 1 <;> try rfl
  ext i
  simp only [coneDir,coneRadius,Function.comp_apply,Pi.inv_apply,Pi.sub_apply,PiLp.neg_apply,PiLp.add_apply,
      PiLp.sub_apply,PiLp.smul_apply,smulMul,zero_sub,dot_smul_left]
  ring
def eulerianG (r:ℝ) (n u:Vec):Vec:= (r*(1-dot n u))⁻¹•(n-u)
lemma hasDerivAt_eulerianG_space {r:ℝ→ ℝ} {n:ℝ→ Vec} {u:Vec} {s:ℝ}
    (hr:HasDerivAt r (-dot (n s) u) s)
    (hn:HasDerivAt n ((r s)⁻¹•(dot (n s) u•n s-u)) s)
    (hr0:r s≠0) (hd:1-dot (n s) u≠0) :
    HasDerivAt (fun t=>eulerianG (r t) (n t) u)
      (((1-dot u u)/((r s)^2*(1-dot (n s) u)^2))•(n s-u) -
        ((r s)^2)⁻¹•n s) s:=by
  have hd':= (dConst s (1:ℝ)).sub (hasDerivAt_dot hn (dConst s u))
  have hh:= ((hr.mul hd').inv (mul_ne_zero hr0 hd)).smul
    (hn.sub (dConst s u))
  convert hh using 1 <;> try rfl
  ext i
  simp only [Pi.inv_apply,Pi.mul_apply,Pi.sub_apply,PiLp.add_apply,PiLp.sub_apply,
      PiLp.smul_apply,smulMul,dot_smul_left,dot_sub_left,
      dot_zero_right_rvm,zero_add,subZero,zero_sub]
  field_simp
  ring
lemma hasDerivAt_eulerianG_vel {u:ℝ→ Vec} {b n:Vec} {r s:ℝ}
    (hu:HasDerivAt u b s) (hr:r≠0) (hd:1-dot n (u s)≠0) :
    HasDerivAt (fun t=>eulerianG r n (u t))
      ((r*(1-dot n (u s))^2)⁻¹ •
        ((dot n b)•(n-u s)-(1-dot n (u s))•b)) s:=by
  have hd':= (dConst s (1:ℝ)).sub (hasDerivAt_dot (dConst s n) hu)
  have hh:= (((dConst s r).mul hd').inv (mul_ne_zero hr hd)).smul
    ((dConst s n).sub hu)
  convert hh using 1 <;> try rfl
  ext i
  simp only [Pi.inv_apply,Pi.mul_apply,Pi.sub_apply,PiLp.neg_apply,PiLp.add_apply,PiLp.sub_apply,
      PiLp.smul_apply,smulMul,dot_zero_left_rvm,zero_add,zero_mul,zero_sub]
  field_simp
  ring
lemma eulerian_ker_decomposition (r:ℝ) (n u b:Vec)
    (hr:r≠0) (hd:1-dot n u≠0) :
    (r^2)⁻¹•n +
      (((1-dot u u)/(r^2*(1-dot n u)^2))•(n-u)-(r^2)⁻¹•n) +
      (r*(1-dot n u)^2)⁻¹•((dot n b)•(n-u)-(1-dot n u)•b) =
      (1-dot n u)•physElecKer r n u b:=by
  ext i
  simp only [physElecKer,PiLp.add_apply,PiLp.sub_apply,PiLp.smul_apply,smulMul]
  field_simp
  ring
lemma ret_tr_chain {f:Particle} {x y v u K:Vec} {t:ℝ}
    (hf:DiffAt ℝ f (t-coneRadius x y,y,v)) (hxy:x≠y) :
    fderiv ℝ (fun z:Phase=>f (t-coneRadius x z.1,z)) (y,v) (u,K) =
      fderiv ℝ f (t-coneRadius x y,y,v) (dot (coneDir x y) u,u,K):=by
  let Y:ℝ→ Vec:= fun s=>y+s•u
  let V:ℝ→ Vec:= fun s=>v+s•K
  have hY:HasDerivAt Y u 0:=by
    have hh:= (dConst (0:ℝ) y).add ((hasDerivAt_id (0:ℝ)).smul_const u)
    change HasDerivAt Y (0+(1:ℝ)•u) 0 at hh
    simpa only [zero_add,one_smul] using hh
  have hV:HasDerivAt V K 0:=by
    have hh:= (dConst (0:ℝ) v).add ((hasDerivAt_id (0:ℝ)).smul_const K)
    change HasDerivAt V (0+(1:ℝ)•K) 0 at hh
    simpa only [zero_add,one_smul] using hh
  have hr:= hasDerivAt_crad hY (by simpa [Y] using hxy)
  have hc:= ((dConst (0:ℝ) t).sub hr).prodMk (hY.prodMk hV)
  have hf':HasFDerivAt f (fderiv ℝ f (t-coneRadius x y,y,v))
      (t-coneRadius x (Y 0),Y 0,V 0):=by simpa only [Y,V,zero_smul,add_zero] using hf.hasFDerivAt
  have hh:= hf'.comp_hasDerivAt (0:ℝ) hc
  have hinner:DiffAt ℝ (fun z:Phase=>(t-coneRadius x z.1,z)) (y,v):=by
    refine ((daConst t).sub ?_).prodMk daId
    exact ((daConst x).sub differentiableAt_fst).norm ℝ (sub_ne_zero.mpr hxy)
  have houter:= hf.comp (f:= fun z:Phase=>(t-coneRadius x z.1,z)) (y,v) hinner
  have ho':HasFDerivAt (fun z:Phase=>f (t-coneRadius x z.1,z))
      (fderiv ℝ (fun z:Phase=>f (t-coneRadius x z.1,z)) (y,v)) (Y 0,V 0):=by
    convert houter.hasFDerivAt using 1 <;> try rfl
    simp only [Y,V,zero_smul,add_zero]
  have hh':= ho'.comp_hasDerivAt (0:ℝ) (hY.prodMk hV)
  have he:= hh'.unique hh
  simpa only [Y,V,zero_smul,add_zero,zero_sub,neg_neg] using he
lemma ret_tr_ident {f:Particle} {x y v u K:Vec} {t:ℝ}
    (hf:DiffAt ℝ f (t-coneRadius x y,y,v)) (hxy:x≠y)
    (heq:fderiv ℝ f (t-coneRadius x y,y,v) (1,u,K)=0) :
    fderiv ℝ (fun z:Phase=>f (t-coneRadius x z.1,z)) (y,v) (u,K) =
      -(1-dot (coneDir x y) u)*fderiv ℝ f (t-coneRadius x y,y,v) (1,0,0):=by
  rw [ret_tr_chain hf hxy]
  have hv:(dot (coneDir x y) u,u,K) =
      (1,u,K)-(1-dot (coneDir x y) u)•((1:ℝ),(0:Vec),(0:Vec)):=by
    ext <;> simp
  rw [hv,map_sub,map_smul,heq]
  simp only [smulMul,zero_sub,neg_mul]
lemma dot_grad_dir (g:Vec→ ℝ) (y w:Vec) :
    dot (gradient g y) w=fderiv ℝ g y w:=by
  rw [dot_comm,clm_sum_basis]
  simp only [dot,grad_apply,spPartial]
lemma divg_const_rvm (w y:Vec):divergence (fun _:Vec=>w) y=0:=by
  simp [divergence,spPartial]
lemma fderiv_phase_split {H:Type*} [NormGroup H] [NSpace ℝ H]
    {g:Phase→ H} {y v u K:Vec} (hg:DiffAt ℝ g (y,v)) :
    fderiv ℝ (fun z=>g (z,v)) y u+fderiv ℝ (fun w=>g (y,w)) v K =
      fderiv ℝ g (y,v) (u,K):=by
  have hiy:HasFDerivAt (fun z:Vec=>(z,v))
      ((ContinuousLinearMap.id ℝ Vec).prod (0:Vec →L[ℝ] Vec)) y :=
    (fdId y).prodMk (fdConst v y)
  have hiv:HasFDerivAt (fun w:Vec=>(y,w))
      ((0:Vec →L[ℝ] Vec).prod (ContinuousLinearMap.id ℝ Vec)) v :=
    (fdConst y v).prodMk (fdId v)
  have hy:= hg.hasFDerivAt.comp y hiy
  have hv:= hg.hasFDerivAt.comp v hiv
  have hy':fderiv ℝ (fun z=>g (z,v)) y u=fderiv ℝ g (y,v) (u,0):=by
    convert congrArg (fun L:Vec →L[ℝ] H=>L u) hy.fderiv using 1 <;> rfl
  have hv':fderiv ℝ (fun w=>g (y,w)) v K=fderiv ℝ g (y,v) (0,K):=by
    convert congrArg (fun L:Vec →L[ℝ] H=>L K) hv.fderiv using 1 <;> rfl
  rw [hy',hv']
  rw [← map_add]
  congr 1
  ext <;> simp
lemma phase_divg_tr {g:Phase→ ℝ} {K:Vec→ Vec} {y v u:Vec}
    (hg:DiffAt ℝ g (y,v)) (hK:DiffAt ℝ K v) :
    divergence (fun z=>g (z,v)•u) y+divergence (fun w=>g (y,w)•K w) v =
      fderiv ℝ g (y,v) (u,K v)+g (y,v)*divergence K v:=by
  have hy:DiffAt ℝ (fun z=>g (z,v)) y :=
    hg.comp (f:= fun z=>(z,v)) y (differentiableAt_id.prodMk (daConst v))
  have hv:DiffAt ℝ (fun w=>g (y,w)) v :=
    hg.comp (f:= fun w=>(y,w)) v ((daConst y).prodMk daId)
  rw [divg_smul hy (daConst u),divg_smul hv hK,
    divg_const_rvm,mul_zero,add_zero,dot_grad_dir,dot_grad_dir,
    ← add_assoc,fderiv_phase_split hg]
lemma hasDerivAt_line_rvm (y u:Vec) :
    HasDerivAt (fun s:ℝ=>y+s•u) u 0:=by
  have hh:= (dConst (0:ℝ) y).add ((hasDerivAt_id (0:ℝ)).smul_const u)
  change HasDerivAt (fun s:ℝ=>y+s•u) (0+(1:ℝ)•u) 0 at hh
  simpa only [zero_add,one_smul] using hh
lemma fderiv_of_line_rvm {H:Type*} [NormGroup H] [NSpace ℝ H]
    {g:Vec→ H} {y u:Vec} {w:H} (hg:DiffAt ℝ g y)
    (hc:HasDerivAt (fun s:ℝ=>g (y+s•u)) w 0):fderiv ℝ g y u=w:=by
  have h:HasFDerivAt g (fderiv ℝ g y) (y+(0:ℝ)•u):=by
    simpa only [zero_smul,add_zero] using hg.hasFDerivAt
  exact (h.comp_hasDerivAt 0 (hasDerivAt_line_rvm y u)).unique hc
lemma diffAt_crad {x y:Vec} (h:x≠y) :
    DiffAt ℝ (coneRadius x) y :=
  ((daConst x).sub daId).norm ℝ (sub_ne_zero.mpr h)
lemma diffAt_coneDir {x y:Vec} (h:x≠y) :
    DiffAt ℝ (coneDir x) y :=
  ((diffAt_crad h).inv (norm_ne_zero_iff.mpr (sub_ne_zero.mpr h))).smul
    ((daConst x).sub daId)
lemma diffAt_eulerianG {H:Type*} [NormGroup H] [NSpace ℝ H]
    {r:H→ ℝ} {n u:H→ Vec} {s:H}
    (hr:DiffAt ℝ r s) (hn:DiffAt ℝ n s)
    (hu:DiffAt ℝ u s) (hr0:r s≠0) (hd:1-dot (n s) (u s)≠0) :
    DiffAt ℝ (fun z=>eulerianG (r z) (n z) (u z)) s:=by
  have hdot:DiffAt ℝ (fun z=>dot (n z) (u z)) s:=by
    simpa only [dot_eq_inner] using hn.inner ℝ hu
  exact ((hr.mul ((daConst (1:ℝ)).sub hdot)).inv
    (mul_ne_zero hr0 hd)).smul (hn.sub hu)
lemma fderiv_eulerianG_space {x y u:Vec} (hxy:x≠y)
    (hd:1-dot (coneDir x y) u≠0) :
    fderiv ℝ (fun z=>eulerianG (coneRadius x z) (coneDir x z) u) y u =
      ((1-dot u u)/((coneRadius x y)^2*(1-dot (coneDir x y) u)^2)) •
        (coneDir x y-u) - ((coneRadius x y)^2)⁻¹•coneDir x y:=by
  have hr0:coneRadius x y≠0:= norm_ne_zero_iff.mpr (sub_ne_zero.mpr hxy)
  have hg:= diffAt_eulerianG (diffAt_crad hxy)
    (diffAt_coneDir hxy) (daConst u) hr0 hd
  apply fderiv_of_line_rvm hg
  have hc:= hasDerivAt_line_rvm y u
  have hxy':x≠y+(0:ℝ)•u:=by simpa only [zero_smul,add_zero] using hxy
  have hh:= hasDerivAt_eulerianG_space
    (r:= fun s=>coneRadius x (y+s•u)) (n:= fun s=>coneDir x (y+s•u))
    (u:= u) (s:= 0) (hasDerivAt_crad hc hxy')
    (hasDerivAt_eulerian_dir hc hxy')
    (by simpa only [zero_smul,add_zero] using hr0)
    (by simpa only [zero_smul,add_zero] using hd)
  simpa only [Function.comp_apply,zero_smul,add_zero] using hh
lemma fderiv_eulerianG_vel {r:ℝ} {n v K:Vec} (hr:r≠0)
    (hd:1-dot n (velocity v)≠0) :
    fderiv ℝ (fun w=>eulerianG r n (velocity w)) v K =
      (r*(1-dot n (velocity v))^2)⁻¹ •
        ((dot n (fderiv ℝ velocity v K))•(n-velocity v)-
          (1-dot n (velocity v))•(fderiv ℝ velocity v K)):=by
  have hv:= (contDiff_vel.differentiable (by simp:(1:ℕ∞ω)≠0)) v
  apply fderiv_of_line_rvm (diffAt_eulerianG
    (daConst r) (daConst n) hv hr hd)
  have hvel:= hasDerivAt_part_vel (hasDerivAt_line_rvm v K)
  have hh:= hasDerivAt_eulerianG_vel hvel hr
    (by simpa only [zero_smul,add_zero] using hd)
  simpa only [zero_smul,add_zero,fderiv_vel_apply] using hh
def retardedG (x:Vec) (z:Phase):Vec :=
  eulerianG (coneRadius x z.1) (coneDir x z.1) (velocity z.2)
lemma diffAt_retG {x y v:Vec} (hxy:x≠y) :
    DiffAt ℝ (retardedG x) (y,v):=by
  apply diffAt_eulerianG (r:= fun z:Phase=>coneRadius x z.1)
    (n:= fun z:Phase=>coneDir x z.1) (u:= fun z:Phase=>velocity z.2)
  · exact (diffAt_crad hxy).comp (f:=Prod.fst) (y,v) differentiableAt_fst
  · exact (diffAt_coneDir hxy).comp (f:=Prod.fst) (y,v) differentiableAt_fst
  · exact ((contDiff_vel.differentiable (by simp:(1:ℕ∞ω)≠0)) v).comp
      (f:=Prod.snd) (y,v) differentiableAt_snd
  · exact norm_ne_zero_iff.mpr (sub_ne_zero.mpr hxy)
  · exact (cone_denom_pos v (coneDir x y) (coneDir_norm hxy)).ne'
lemma fderiv_retG {x y v K:Vec} (hxy:x≠y) :
    fderiv ℝ (retardedG x) (y,v) (velocity v,K) =
      (1-dot (coneDir x y) (velocity v)) •
        physElecKer (coneRadius x y) (coneDir x y) (velocity v)
          (fderiv ℝ velocity v K) - ((coneRadius x y)^2)⁻¹•coneDir x y:=by
  have hd:= (cone_denom_pos v (coneDir x y) (coneDir_norm hxy)).ne'
  have hr:coneRadius x y≠0:= norm_ne_zero_iff.mpr (sub_ne_zero.mpr hxy)
  rw [← fderiv_phase_split (diffAt_retG hxy)]
  change fderiv ℝ (fun z=>eulerianG (coneRadius x z) (coneDir x z) (velocity v)) y
    (velocity v)+fderiv ℝ (fun w=>eulerianG (coneRadius x y) (coneDir x y) (velocity w)) v K = _
  rw [fderiv_eulerianG_space hxy hd,fderiv_eulerianG_vel hr hd]
  have he:= eulerian_ker_decomposition (coneRadius x y) (coneDir x y)
    (velocity v) (fderiv ℝ velocity v K) hr hd
  exact eq_sub_of_add_eq (by simpa only [add_assoc,add_left_comm,add_comm] using he)
def retDens (f:Particle) (t:ℝ) (x:Vec) (z:Phase):ℝ :=
  f (t-coneRadius x z.1,z)
lemma diffAt_retDens {f:Particle} {x y v:Vec} {t:ℝ}
    (hf:DiffAt ℝ f (t-coneRadius x y,y,v)) (hxy:x≠y) :
    DiffAt ℝ (retDens f t x) (y,v):=by
  have hi:DiffAt ℝ (fun z:Phase=>(t-coneRadius x z.1,z)) (y,v) :=
    ((daConst t).sub ((diffAt_crad hxy).comp
      (f:=Prod.fst) (y,v) differentiableAt_fst)).prodMk daId
  exact hf.comp (f:= fun z:Phase=>(t-coneRadius x z.1,z)) (y,v) hi
lemma fderiv_vec_comp_at {H:Type*} [NormGroup H] [NSpace ℝ H]
    {g:H→ Vec} {z e:H} (hg:DiffAt ℝ g z) (i:Fin 3) :
    fderiv ℝ (fun w=>g w i) z e=(fderiv ℝ g z e) i:=by
  have h:= (PiLp.proj 2 (𝕜:=ℝ) (fun _:Fin 3=>ℝ) i).hasFDerivAt.comp z hg.hasFDerivAt
  convert congrArg (fun L:H →L[ℝ] ℝ=>L e) h.fderiv using 1 <;> rfl
lemma retG_deficit_comp {x y v:Vec} (hxy:x≠y) (i:Fin 3) :
    (1-dot (coneDir x y) (velocity v))*retardedG x (y,v) i =
      (coneDir x y i-velocity v i)/coneRadius x y:=by
  have hr:coneRadius x y≠0:= norm_ne_zero_iff.mpr (sub_ne_zero.mpr hxy)
  have hd:= (cone_denom_pos v (coneDir x y) (coneDir_norm hxy)).ne'
  simp only [retardedG,eulerianG,PiLp.smul_apply,PiLp.sub_apply,smulMul]
  field_simp
lemma ret_elec_dens_ident {f:Particle} {x y v E B:Vec} {t:ℝ}
    (hf:DiffAt ℝ f (t-coneRadius x y,y,v)) (hxy:x≠y)
    (heq:fderiv ℝ f (t-coneRadius x y,y,v)
      (1,velocity v,E+cross (velocity v) B)=0) (i:Fin 3) :
    ((coneRadius x y)^2)⁻¹*coneDir x y i*f (t-coneRadius x y,y,v) +
      (coneDir x y i-velocity v i)/coneRadius x y *
        fderiv ℝ f (t-coneRadius x y,y,v) (1,0,0) =
      f (t-coneRadius x y,y,v)*(1-dot (coneDir x y) (velocity v))*
        physElecKer (coneRadius x y) (coneDir x y) (velocity v)
          (fderiv ℝ velocity v (E+cross (velocity v) B)) i -
      divergence (fun z=>(retDens f t x (z,v)*retardedG x (z,v) i)•velocity v) y -
      divergence (fun w=>(retDens f t x (y,w)*retardedG x (y,w) i) •
        (E+cross (velocity w) B)) v:=by
  have hR:= diffAt_retDens hf hxy
  have hG:= diffAt_retG (v:=v) hxy
  have hGi:DiffAt ℝ (fun z:Phase=>retardedG x z i) (y,v) :=
    (PiLp.proj 2 (𝕜:=ℝ) (fun _:Fin 3=>ℝ) i).differentiableAt.comp (y,v) hG
  have hK:= (contDiff_lorentz (k:=1) E B).differentiable (by simp) v
  have hdiv:= phase_divg_tr (u:=velocity v) (hR.mul hGi) hK
  rw [divg_lorentz,mul_zero,add_zero,fderiv_mul hR hGi] at hdiv
  simp only [add_apply,smul_apply,smulMul] at hdiv
  rw [fderiv_vec_comp_at hG i,fderiv_retG hxy] at hdiv
  have htr:fderiv ℝ (retDens f t x) (y,v) (velocity v,E+cross (velocity v) B) =
      -(1-dot (coneDir x y) (velocity v))*fderiv ℝ f (t-coneRadius x y,y,v) (1,0,0) :=
    ret_tr_ident hf hxy heq
  rw [htr] at hdiv
  simp only [retDens,PiLp.sub_apply,PiLp.smul_apply,smulMul] at hdiv
  have hgd:= retG_deficit_comp (v:=v) hxy i
  linear_combination hdiv - (fderiv ℝ f (t-coneRadius x y,y,v) (1,0,0))*hgd
lemma fderiv_cross_apply {H:Type*} [NormGroup H] [NSpace ℝ H]
    {F G:H→ Vec} {z e:H} (hF:DiffAt ℝ F z)
    (hG:DiffAt ℝ G z) :
    fderiv ℝ (fun w=>cross (F w) (G w)) z e =
      cross (fderiv ℝ F z e) (G z)+cross (F z) (fderiv ℝ G z e):=by
  have hi (A:H→ Vec) (hA:DiffAt ℝ A z) (i:Fin 3) :
      DiffAt ℝ (fun w=>A w i) z :=
    (PiLp.proj 2 (𝕜:=ℝ) (fun _:Fin 3=>ℝ) i).differentiableAt.comp z hA
  have hcross:DiffAt ℝ (fun w=>cross (F w) (G w)) z :=
    (contDiff_cross (k:=1)).differentiable (by simp) _ |>.comp z (hF.prodMk hG)
  have hmul (i j:Fin 3):DiffAt ℝ (fun w=>F w i*G w j) z :=
    (hi F hF i).mul (hi G hG j)
  have hp (i j:Fin 3):fderiv ℝ (fun w=>F w i*G w j-F w j*G w i) z e =
      (fderiv ℝ F z e) i*G z j-(fderiv ℝ F z e) j*G z i +
      (F z i*(fderiv ℝ G z e) j-F z j*(fderiv ℝ G z e) i):=by
    rw [fderiv_fun_sub (hmul i j) (hmul j i),
      fderiv_fun_mul (hi F hF i) (hi G hG j),fderiv_fun_mul (hi F hF j) (hi G hG i)]
    simp only [sub_apply,add_apply,smul_apply,smulMul,fderiv_vec_comp_at hF,
      fderiv_vec_comp_at hG]
    ring
  ext i
  rw [← fderiv_vec_comp_at hcross i]
  fin_cases i
  · exact hp 1 2
  · exact hp 2 0
  · exact hp 0 1
lemma fderiv_coneDir_apply {x y u:Vec} (hxy:x≠y) :
    fderiv ℝ (coneDir x) y u = (coneRadius x y)⁻¹ •
      (dot (coneDir x y) u•coneDir x y-u):=by
  apply fderiv_of_line_rvm (diffAt_coneDir hxy)
  have hh:= hasDerivAt_eulerian_dir (hasDerivAt_line_rvm y u)
    (by simpa only [zero_smul,add_zero] using hxy)
  convert hh using 1 <;> first | rfl | simp only [zero_smul,add_zero]
lemma eulerian_cross_dir {r:ℝ} {n u:Vec} (hr:r≠0)
    (hd:1-dot n u≠0) :
    cross (r⁻¹•(dot n u•n-u)) (eulerianG r n u) = (r^2)⁻¹•cross n u:=by
  ext i
  fin_cases i <;> dsimp [cross,eulerianG] <;> field_simp <;> ring
def retardedH (x:Vec) (z:Phase):Vec:= cross (coneDir x z.1) (retardedG x z)
lemma diffAt_retH {x y v:Vec} (hxy:x≠y) :
    DiffAt ℝ (retardedH x) (y,v):=by
  exact (contDiff_cross (k:=1)).differentiable (by simp) _ |>.comp
    (f:=fun z:Phase=>(coneDir x z.1,retardedG x z)) (y,v)
    (((diffAt_coneDir hxy).comp (f:=Prod.fst) (y,v)
      differentiableAt_fst).prodMk (diffAt_retG hxy))
lemma fderiv_retH {x y v K:Vec} (hxy:x≠y) :
    fderiv ℝ (retardedH x) (y,v) (velocity v,K) =
      (1-dot (coneDir x y) (velocity v))•cross (coneDir x y)
        (physElecKer (coneRadius x y) (coneDir x y) (velocity v)
          (fderiv ℝ velocity v K)) +
      ((coneRadius x y)^2)⁻¹•cross (coneDir x y) (velocity v):=by
  have hn:DiffAt ℝ (fun z:Phase=>coneDir x z.1) (y,v) :=
    (diffAt_coneDir hxy).comp (f:=Prod.fst) (y,v) differentiableAt_fst
  have he:fderiv ℝ (fun z:Phase=>coneDir x z.1) (y,v) (velocity v,K) =
      (coneRadius x y)⁻¹•(dot (coneDir x y) (velocity v)•coneDir x y-velocity v):=by
    have hfst:HasFDerivAt (Prod.fst:Phase→ Vec) (ContinuousLinearMap.fst ℝ Vec Vec) (y,v) :=
      hasFDerivAt_fst
    have hd:= (diffAt_coneDir hxy).hasFDerivAt.comp (y,v) hfst
    have hh:fderiv ℝ (fun z:Phase=>coneDir x z.1) (y,v) (velocity v,K) =
        fderiv ℝ (coneDir x) y (velocity v):=by
      convert congrArg (fun L:Phase →L[ℝ] Vec=>L (velocity v,K)) hd.fderiv using 1 <;> rfl
    rw [hh,fderiv_coneDir_apply hxy]
  change fderiv ℝ (fun z:Phase=>cross (coneDir x z.1) (retardedG x z)) (y,v) _ = _
  rw [fderiv_cross_apply hn (diffAt_retG hxy),he,
    fderiv_retG hxy]
  have hc:= eulerian_cross_dir
    (norm_ne_zero_iff.mpr (sub_ne_zero.mpr hxy))
    (cone_denom_pos v (coneDir x y) (coneDir_norm hxy)).ne'
  change cross _ (eulerianG _ _ _)+_=_
  change cross _ (eulerianG (coneRadius x y) (coneDir x y) (velocity v))+_=_
  change cross ((coneRadius x y)⁻¹•_) (eulerianG (coneRadius x y) _ _) = _ at hc
  rw [hc]
  ext i
  fin_cases i <;> dsimp [cross,coneRadius] <;> ring
lemma retH_deficit_comp {x y v:Vec} (hxy:x≠y) (i:Fin 3) :
    (1-dot (coneDir x y) (velocity v))*retardedH x (y,v) i =
      -(cross (coneDir x y) (velocity v)) i/coneRadius x y:=by
  have hr:coneRadius x y≠0:= norm_ne_zero_iff.mpr (sub_ne_zero.mpr hxy)
  have hd:= (cone_denom_pos v (coneDir x y) (coneDir_norm hxy)).ne'
  fin_cases i <;> dsimp [retardedH,retardedG,eulerianG,cross] <;> field_simp <;> ring
lemma ret_mag_dens_ident {f:Particle} {x y v E B:Vec} {t:ℝ}
    (hf:DiffAt ℝ f (t-coneRadius x y,y,v)) (hxy:x≠y)
    (heq:fderiv ℝ f (t-coneRadius x y,y,v)
      (1,velocity v,E+cross (velocity v) B)=0) (i:Fin 3) :
    -((coneRadius x y)^2)⁻¹*cross (coneDir x y) (velocity v) i*f (t-coneRadius x y,y,v) -
      cross (coneDir x y) (velocity v) i/coneRadius x y *
        fderiv ℝ f (t-coneRadius x y,y,v) (1,0,0) =
      f (t-coneRadius x y,y,v)*(1-dot (coneDir x y) (velocity v))*
        cross (coneDir x y)
          (physElecKer (coneRadius x y) (coneDir x y) (velocity v)
            (fderiv ℝ velocity v (E+cross (velocity v) B))) i -
      divergence (fun z=>(retDens f t x (z,v)*retardedH x (z,v) i)•velocity v) y -
      divergence (fun w=>(retDens f t x (y,w)*retardedH x (y,w) i) •
        (E+cross (velocity w) B)) v:=by
  have hR:= diffAt_retDens hf hxy
  have hH:= diffAt_retH (v:=v) hxy
  have hHi:DiffAt ℝ (fun z:Phase=>retardedH x z i) (y,v) :=
    (PiLp.proj 2 (𝕜:=ℝ) (fun _:Fin 3=>ℝ) i).differentiableAt.comp (y,v) hH
  have hK:= (contDiff_lorentz (k:=1) E B).differentiable (by simp) v
  have hdiv:= phase_divg_tr (u:=velocity v) (hR.mul hHi) hK
  rw [divg_lorentz,mul_zero,add_zero,fderiv_mul hR hHi] at hdiv
  simp only [add_apply,smul_apply,smulMul] at hdiv
  rw [fderiv_vec_comp_at hH i,fderiv_retH hxy] at hdiv
  have htr:fderiv ℝ (retDens f t x) (y,v) (velocity v,E+cross (velocity v) B) =
      -(1-dot (coneDir x y) (velocity v))*fderiv ℝ f (t-coneRadius x y,y,v) (1,0,0) :=
    ret_tr_ident hf hxy heq
  rw [htr] at hdiv
  simp only [retDens,PiLp.add_apply,PiLp.smul_apply,smulMul] at hdiv
  have hhd:= retH_deficit_comp (v:=v) hxy i
  linear_combination hdiv - (fderiv ℝ f (t-coneRadius x y,y,v) (1,0,0))*hhd
def holeCutoff (ε:ℝ) (x:Vec):ℝ:= 1-ballCutoff (ε/2) (ε^2/8) x
lemma contDiff_holeCutoff (ε:ℝ) {k:ℕ∞}:CD ℝ k (holeCutoff ε) :=
  contDiff_const.sub (contDiff_ballCutoff _ _)
lemma holeCutoff_zero {ε:ℝ} (hε:0<ε) {x:Vec} (hx:‖x‖<ε/4) :
    holeCutoff ε x=0:=by
  rw [holeCutoff,ballCutoff,Real.smoothTransition.one_of_one_le,sub_self]
  apply (le_div_iff₀ (by positivity:0<ε^2/8)).mpr
  nlinarith [sq_nonneg (ε/4-‖x‖),norm0 x]
lemma holeCutoff_one {ε:ℝ} (hε:0<ε) {x:Vec} (hx:ε/2≤‖x‖) :
    holeCutoff ε x=1:=by
  rw [holeCutoff,ballCutoff,Real.smoothTransition.zero_of_nonpos,subZero]
  apply div_nonpos_of_nonpos_of_nonneg _ (by positivity)
  nlinarith [sq_nonneg (‖x‖-ε/2)]
lemma holeCutoff_eventually_one {ε:ℝ} (hε:0<ε) {x:Vec} (hx:ε/2<‖x‖) :
    holeCutoff ε =ᶠ[𝓝 x] (fun _=>1):=by
  have hn:{y:Vec | ε/2<‖y‖}∈𝓝 x :=
    (isOpen_lt cConst continuous_norm).mem_nhds hx
  filter_upwards [hn] with y hy
  exact holeCutoff_one hε hy.le
lemma contDiff_holeCutoff_smul {ε:ℝ} {F:Vec→ Vec} (hε:0<ε)
    (hF:∀ x≠0,CDAt ℝ 1 F x) :
    CD ℝ 1 (fun x=>holeCutoff ε x•F x):=by
  apply contDiff_iff_contDiffAt.mpr
  intro x
  by_cases hx:x=0
  · subst x
    have he:(fun x=>holeCutoff ε x•F x) =ᶠ[𝓝 (0:Vec)] (fun _=>0):=by
      filter_upwards [ball_mem_nhds (0:Vec) (by positivity:0<ε/4)] with y hy
      rw [holeCutoff_zero hε (by simpa only [mem_ball_zero_iff] using hy),zero_smul]
    exact contDiffAt_const.congr_of_eventuallyEq he
  · exact (contDiff_holeCutoff ε).contDiffAt.smul (hF x hx)
lemma divg_congr_eventually {F G:Vec→ Vec} {x:Vec} (h:F =ᶠ[𝓝 x] G) :
    divergence F x=divergence G x:=by
  apply Finset.sum_congr rfl
  intro i _
  exact congrArg (fun L:Vec →L[ℝ] ℝ=>L (basis i))
    ((h.fun_comp (fun w:Vec=>w i)).fderiv_eq (𝕜:=ℝ))
lemma divg_holeCutoff {ε:ℝ} {F:Vec→ Vec} {x:Vec} (hε:0<ε)
    (hx:ε/2<‖x‖) :
    divergence (fun z=>holeCutoff ε z•F z) x = divergence F x:=by
  apply divg_congr_eventually
  filter_upwards [holeCutoff_eventually_one hε hx] with y hy
  rw [hy,one_smul]
lemma divg_annulus {ε R:ℝ} (hε:0<ε) (hεR:ε≤R) {F:Vec→ Vec}
    (hF:∀ x≠0,CDAt ℝ 1 F x) :
    (∫ x in ball (0:Vec) R \ ball (0:Vec) ε,divergence F x) =
      (∫ n:Sphere,R^2*dot n.1 (F (R•n.1)) ∂surfμ) -
      (∫ n:Sphere,ε^2*dot n.1 (F (ε•n.1)) ∂surfμ):=by
  let G:Vec→ Vec:= fun x=>holeCutoff ε x•F x
  have hG:= contDiff_holeCutoff_smul hε hF
  have hD:Cont (divergence G):= cont_divg hG
  have hi:IntegrableOn (divergence G) (ball (0:Vec) R) :=
    (hD.continuousOn.integrableOn_compact (isCompact_closedBall (0:Vec) R)).mono_set ball_subset_closedBall
  have hd:(∫ x in ball (0:Vec) R \ ball (0:Vec) ε,divergence F x) =
      (∫ x in ball (0:Vec) R,divergence G x) - (∫ x in ball (0:Vec) ε,divergence G x):=by
    rw [← setIntegral_sdiff measurableSet_ball hi (ball_subset_ball hεR)]
    apply setIntegral_congr_fun (measurableSet_ball.diff measurableSet_ball)
    intro x hx
    apply (divg_holeCutoff hε _).symm
    have hh:ε≤‖x‖:=by simpa only [mem_ball_zero_iff,not_lt] using hx.2
    linarith
  rw [hd,divg_ball (hε.trans_le hεR) hG,divg_ball hε hG]
  have hval (c:ℝ) (hc:ε≤c) (n:Sphere):G (c•n.1)=F (c•n.1):=by
    dsimp [G]
    rw [holeCutoff_one hε,one_smul]
    have hn:‖n.1‖=1:= sph_norm n
    rw [normSmul,Real.norm_of_nonneg (hε.le.trans hc),hn,mul_one]
    linarith
  congr 1 <;> apply integral_congr_ae <;> filter_upwards [] with n
  · change R^2*dot n.1 (G (R•n.1)) = _
    rw [hval R hεR]
  · change ε^2*dot n.1 (G (ε•n.1)) = _
    rw [hval ε le_rfl]
section
lemma contDiff_dot_pair {k:ℕ∞ω} :
    CD ℝ k (fun z:Vec×Vec=>dot z.1 z.2):=by
  unfold dot
  fun_prop
lemma contDiff_part_vel_profile {s:Solution} {t:ℝ} (ht:0≤t) (x:Vec)
    (hf:CDOn ℝ 1 s.f partHalfSpace) :
    CD ℝ 1 (fun v=>s.f (t,x,v)):=by
  apply contDiffOn_univ.mp
  exact hf.comp (contDiff_const.prodMk (contDiff_const.prodMk contDiff_id)).contDiffOn
    (fun _ _=>ht)
lemma cptSupp_part_vel_profile {s:Solution} {t:ℝ} (ht:0≤t) (x:Vec)
    (hc:CptOnFinHors s) :
    CptSupp (fun v=>s.f (t,x,v)):=by
  obtain ⟨K,hK,hz⟩:= hc t ht
  apply cptSupp_of_zero_off (hK.image cSnd)
  intro v hv
  by_contra hne
  exact hv ⟨(x,v),hz t ⟨ht,le_rfl⟩ (subset_tsupport _ hne),rfl⟩
lemma integ_divg_cpt {F:Vec→ Vec}
    (hF:CD ℝ 1 F) (hc:CptSupp F):Integrable (divergence F):=by
  apply (cont_divg hF).integrable_of_hasCompactSupport
  change CptSupp (∑ i:Fin 3,fun x=>spPartial (fun y=>F y i) x i)
  apply HasCompactSupport.finset_sum
  intro i _
  exact (hc.comp_left (g:=fun v:Vec=>v i) (by simp)).fderiv_apply ℝ (basis i)
lemma divg_intg_unif_supp
    {U:Set Vec} {K:Set Vec} {F:Phase→ Vec} {y:Vec}
    (hU:IsOpen U) (hK:IsCompact K) (hy:y∈U)
    (hF:CDOn ℝ 1 F (U ×ˢ univ))
    (hz:∀ x∈U,∀ v ∉ K,F (x,v)=0) :
    Integrable (fun v:Vec=>divergence (fun z=>F (z,v)) y) ∧
    divergence (fun z=>∫ v:Vec,F (z,v)) y =
      ∫ v:Vec,divergence (fun z=>F (z,v)) y:=by
  have hdiff (v:Vec):DiffAt ℝ F (y,v) :=
    (hF.contDiffAt ((hU.prod isOpen_univ).mem_nhds ⟨hy,mem_univ _⟩)).differentiableAt (by simp)
  have hi:= (hasFDerivAt_intg_unif_supp hU hK hy hF hz).differentiableAt
  have hc:Cont (fun v:Vec=>fderiv ℝ F (y,v)) :=
    (hF.continuousOn_fderiv_of_isOpen (hU.prod isOpen_univ) le_rfl).comp_continuous
      (continuous_const.prodMk cId) (fun _=>⟨hy,mem_univ _⟩)
  have hcs:= cptSupp_param_fderiv hU hK hy hz
  have hint (i:Fin 3):Integrable (fun v:Vec=>fderiv ℝ F (y,v) (basis i,0)) :=
    (hc.clm_apply cConst).integrable_of_hasCompactSupport
      (hcs.comp_left (g:=fun L:Phase →L[ℝ] Vec=>L (basis i,0)) (by simp))
  have hinti (i:Fin 3):Integrable (fun v:Vec=>(fderiv ℝ F (y,v) (basis i,0)) i) :=
    (PiLp.proj 2 (𝕜:=ℝ) (fun _:Fin 3=>ℝ) i).integrable_comp (hint i)
  have hslice (v e:Vec):fderiv ℝ (fun z=>F (z,v)) y e = fderiv ℝ F (y,v) (e,0):=by
    have hm:HasFDerivAt (fun z:Vec=>(z,v))
        ((ContinuousLinearMap.id ℝ Vec).prod 0) y :=
      (fdId y).prodMk (fdConst v y)
    have hh:= (hdiff v).hasFDerivAt.comp (f:=fun z:Vec=>(z,v)) y hm
    convert congrArg (fun L:Vec →L[ℝ] Vec=>L e) hh.fderiv using 1 <;> rfl
  have he (v:Vec):divergence (fun z=>F (z,v)) y = ∑ i:Fin 3,(fderiv ℝ F (y,v) (basis i,0)) i:=by
    unfold divergence spPartial
    have hd:DiffAt ℝ (fun z=>F (z,v)) y:= (hdiff v).comp y (differentiableAt_id.prodMk (daConst v))
    simp_rw [fderiv_vec_comp_at (show DiffAt ℝ (fun z=>F (z,v)) y from hd),hslice]
  simp_rw [he]
  refine ⟨integrable_finsetSum _ (fun i _=>hinti i),?_⟩
  unfold divergence spPartial
  simp_rw [fderiv_vec_comp_at hi,fderiv_intg_unif_supp_apply hU hK hy hF hz,intg_vec_apply (hint _)]
  rw [integral_finsetSum _ (fun i _=>hinti i)]
lemma contDiffAt_crad {k:ℕ∞ω} {x y:Vec} (hxy:x≠y) :
    CDAt ℝ k (coneRadius x) y :=
  (contDiffAt_const.sub contDiffAt_id).norm ℝ (sub_ne_zero.mpr hxy)
lemma contDiffAt_coneDir {k:ℕ∞ω} {x y:Vec} (hxy:x≠y) :
    CDAt ℝ k (coneDir x) y :=
  ((contDiffAt_crad hxy).inv (norm_ne_zero_iff.mpr (sub_ne_zero.mpr hxy))).smul
    (contDiffAt_const.sub contDiffAt_id)
lemma contDiffAt_retG {k:ℕ∞ω} {x y v:Vec} (hxy:x≠y) :
    CDAt ℝ k (retardedG x) (y,v):=by
  have hr:CDAt ℝ k (fun z:Phase=>coneRadius x z.1) (y,v) :=
    (contDiffAt_crad (k:=k) hxy).comp (f:=Prod.fst) (y,v) contDiffAt_fst
  have hn:CDAt ℝ k (fun z:Phase=>coneDir x z.1) (y,v) :=
    (contDiffAt_coneDir (k:=k) hxy).comp (f:=Prod.fst) (y,v) contDiffAt_fst
  have hu:CDAt ℝ k (fun z:Phase=>velocity z.2) (y,v) :=
    contDiff_vel.contDiffAt.comp (y,v) contDiffAt_snd
  have hd:CDAt ℝ k (fun z:Phase=>1-dot (coneDir x z.1) (velocity z.2)) (y,v) :=
    contDiffAt_const.sub (contDiff_dot_pair.contDiffAt.comp (y,v) (hn.prodMk hu))
  exact ((hr.mul hd).inv (mul_ne_zero (norm_ne_zero_iff.mpr (sub_ne_zero.mpr hxy))
    (cone_denom_pos v (coneDir x y) (coneDir_norm hxy)).ne')).smul (hn.sub hu)
lemma contDiffAt_retH {k:ℕ∞ω} {x y v:Vec} (hxy:x≠y) :
    CDAt ℝ k (retardedH x) (y,v) :=
  contDiff_cross.contDiffAt.comp (y,v)
    (((contDiffAt_coneDir (k:=k) hxy).comp (f:=Prod.fst) (y,v) contDiffAt_fst).prodMk
      (contDiffAt_retG hxy))
lemma contDiffAt_retDens {k:ℕ∞ω} {f:Particle} {x y v:Vec} {t:ℝ}
    (hf:CDAt ℝ k f (t-coneRadius x y,y,v)) (hxy:x≠y) :
    CDAt ℝ k (retDens f t x) (y,v):=by
  have hr:CDAt ℝ k (fun z:Phase=>coneRadius x z.1) (y,v) :=
    (contDiffAt_crad (k:=k) hxy).comp (f:=Prod.fst) (y,v) contDiffAt_fst
  have hm:CDAt ℝ k (fun z:Phase=>(t-coneRadius x z.1,z)) (y,v) :=
    ((cdaConst (c:=t)).sub hr).prodMk contDiffAt_id
  exact hf.comp (f:=fun z:Phase=>(t-coneRadius x z.1,z)) (y,v) hm
lemma part_contDiffAt_pos {k:ℕ∞ω} {f:Particle}
    (hf:CDOn ℝ k f partHalfSpace) {t:ℝ} (ht:0<t) (x v:Vec) :
    CDAt ℝ k f (t,x,v):=by
  have hn:partHalfSpace∈𝓝 (t,x,v) :=
    mem_of_superset ((isOpen_lt cConst
      (cFst:Cont (Prod.fst:ℝ×Phase→ ℝ))).mem_nhds ht)
      (fun z hz=>show 0≤z.1 from hz.le)
  exact (hf _ ht.le).contDiffAt hn
def retSpaceDomain (t:ℝ) (x:Vec):Set Vec :=
  {y | x≠y ∧ 0<t-coneRadius x y}
lemma isOpen_retSpaceDomain (t:ℝ) (x:Vec):IsOpen (retSpaceDomain t x):=by
  have h₁:IsOpen {y:Vec | y≠x}:= isOpen_ne
  have h₂:IsOpen {y:Vec | 0<t-coneRadius x y} :=
    isOpen_lt cConst (continuous_const.sub ((continuous_const.sub cId).norm))
  convert h₁.inter h₂ using 1
  ext y
  simp only [retSpaceDomain,mem_ofPred_eq,mem_inter_iff,ne_comm]
lemma ret_local_data {s:Solution} (hf:CDOn ℝ 1 s.f partHalfSpace)
    (hc:CptOnFinHors s) {t:ℝ} (ht:0≤t) (x:Vec) :
    ∃ K:Set Vec,IsCompact K ∧
      CDOn ℝ 1 (retDens s.f t x) (retSpaceDomain t x ×ˢ univ) ∧
      ∀ y∈retSpaceDomain t x,∀ v ∉ K,retDens s.f t x (y,v)=0:=by
  obtain ⟨K,hK,hz⟩:= hc t ht
  refine ⟨Prod.snd '' K,hK.image cSnd,?_,?_⟩
  · intro z hz
    exact (contDiffAt_retDens
      (part_contDiffAt_pos hf hz.1.2 z.1 z.2) hz.1.1).contDiffWithinAt
  · intro y hy v hv
    by_contra hne
    have htime:t-coneRadius x y∈Icc 0 t :=
      ⟨hy.2.le,sub_le_self _ (norm0 _)⟩
    exact hv ⟨(y,v),hz _ htime (subset_tsupport _ hne),rfl⟩
lemma cls_ret_flux_calculus {s:Solution}
    (hf:CDOn ℝ 1 s.f partHalfSpace) (hc:CptOnFinHors s)
    {x y:Vec} {t:ℝ} (hxy:x≠y) (ht:0<t-coneRadius x y)
    {G:Phase→ ℝ}
    (hG:∀ z∈retSpaceDomain t x,∀ v,CDAt ℝ 1 G (z,v)) :
    Integrable (fun v:Vec=>divergence
      (fun z=>(retDens s.f t x (z,v)*G (z,v))•velocity v) y) ∧
    divergence (fun z=>∫ v:Vec,(retDens s.f t x (z,v)*G (z,v))•velocity v) y =
      ∫ v:Vec,divergence (fun z=>(retDens s.f t x (z,v)*G (z,v))•velocity v) y:=by
  have ht0:0≤t:=by have hr:= norm0 (x-y); change 0<t-‖x-y‖ at ht; linarith
  obtain ⟨K,hK,hF,hz⟩:= ret_local_data hf hc ht0 x
  have hG':CDOn ℝ 1 G (retSpaceDomain t x ×ˢ univ) :=
    fun z hz=>(hG z.1 hz.1 z.2).contDiffWithinAt
  have hcF:CDOn ℝ 1
      (fun z:Phase=>(retDens s.f t x z*G z)•velocity z.2)
      (retSpaceDomain t x ×ˢ univ) :=
    (hF.mul hG').smul ((contDiff_vel.comp cdSnd).contDiffOn)
  have hzero:∀ z∈retSpaceDomain t x,∀ v ∉ K,
      (retDens s.f t x (z,v)*G (z,v))•velocity v=0:=by
    intro z hz' v hv
    rw [hz z hz' v hv,zero_mul,zero_smul]
  have hU:= isOpen_retSpaceDomain t x
  have hy:y∈retSpaceDomain t x:= ⟨hxy,ht⟩
  exact divg_intg_unif_supp
    (F:= fun z:Phase=>(retDens s.f t x z*G z)•velocity z.2)
    hU hK hy hcF hzero
lemma cont_physElecKer_vel {r:ℝ} {n:Vec}
    (hr:r≠0) (hn:‖n‖=1) (E B:Vec) :
    Cont (fun v=>physElecKer r n (velocity v)
      (fderiv ℝ velocity v (E+cross (velocity v) B))):=by
  have hu:Cont velocity:= (contDiff_vel (k:=1)).continuous
  have hb:Cont (fun v=>fderiv ℝ velocity v (E+cross (velocity v) B)) :=
    ((contDiff_vel (k:=1)).continuous_fderiv (by simp)).clm_apply
      (contDiff_lorentz (k:=1) E B).continuous
  have hd:Cont (fun v=>1-dot n (velocity v)) :=
    continuous_const.sub ((contDiff_dot_pair (k:=1)).continuous.comp (continuous_const.prodMk hu))
  have hd0 (v:Vec):1-dot n (velocity v)≠0:= (cone_denom_pos v n hn).ne'
  have hnum:Cont (fun v=>1-dot (velocity v) (velocity v)) :=
    continuous_const.sub ((contDiff_dot_pair (k:=1)).continuous.comp (hu.prodMk hu))
  have hnb:Cont (fun v=>dot n (fderiv ℝ velocity v (E+cross (velocity v) B))) :=
    (contDiff_dot_pair (k:=1)).continuous.comp (continuous_const.prodMk hb)
  exact ((hnum.div (continuous_const.mul (hd.pow 3)) (fun v=>mul_ne_zero (pow_ne_zero 2 hr)
      (pow_ne_zero 3 (hd0 v)))).smul (continuous_const.sub hu)).add
    (((continuous_const.mul (hd.pow 3)).inv₀ (fun v=>mul_ne_zero hr (pow_ne_zero 3 (hd0 v)))).smul
      ((hnb.smul (continuous_const.sub hu)).sub (hd.smul hb)))
lemma cls_ret_intg_ident {s:Solution}
    (hf:CDOn ℝ 1 s.f partHalfSpace) (hc:CptOnFinHors s)
    {x y:Vec} {t:ℝ} (hxy:x≠y) (ht:0<t-coneRadius x y)
    {G:Phase→ ℝ} {C L:Vec→ ℝ}
    (hG:∀ z∈retSpaceDomain t x,∀ v,CDAt ℝ 1 G (z,v))
    (hC:Cont C)
    (heq:∀ v,L v = retDens s.f t x (y,v)*C v -
      divergence (fun z=>(retDens s.f t x (z,v)*G (z,v))•velocity v) y -
      divergence (fun w=>(retDens s.f t x (y,w)*G (y,w)) •
        (s.E (t-coneRadius x y,y)+cross (velocity w) (s.B (t-coneRadius x y,y)))) v) :
    (∫ v:Vec,L v) = (∫ v:Vec,retDens s.f t x (y,v)*C v) -
      divergence (fun z=>∫ v:Vec,(retDens s.f t x (z,v)*G (z,v))•velocity v) y:=by
  have hfp:= contDiff_part_vel_profile ht.le y hf
  have hfcp:= cptSupp_part_vel_profile ht.le y hc
  have hGp:CD ℝ 1 (fun v=>G (y,v)):=by
    rw [contDiff_iff_contDiffAt]
    intro v
    exact (hG y ⟨hxy,ht⟩ v).comp (f:=fun w:Vec=>(y,w)) v
      (contDiffAt_const.prodMk contDiffAt_id)
  have hcv:Integrable (fun v:Vec=>retDens s.f t x (y,v)*C v) :=
    (hfp.continuous.mul hC).integrable_of_hasCompactSupport hfcp.mul_right
  obtain ⟨hsi,hse⟩:= cls_ret_flux_calculus hf hc hxy ht hG
  have hvg:CD ℝ 1 (fun w=>(retDens s.f t x (y,w)*G (y,w)) •
      (s.E (t-coneRadius x y,y)+cross (velocity w) (s.B (t-coneRadius x y,y)))) :=
    (hfp.mul hGp).smul (contDiff_lorentz _ _)
  have hvcp:CptSupp (fun w=>(retDens s.f t x (y,w)*G (y,w)) •
      (s.E (t-coneRadius x y,y)+cross (velocity w) (s.B (t-coneRadius x y,y)))) :=
    hfcp.mul_right.smul_right
  have hsub:= integral_sub (hcv.sub hsi) (integ_divg_cpt hvg hvcp)
  have hsub':= integral_sub hcv hsi
  simp only [Pi.sub_apply] at hsub hsub'
  simp_rw [heq]
  rw [hsub,hsub',intg_divg_zero hvg hvcp,subZero,hse]
lemma ballCutoff_one {R ε:ℝ} (hε:0<ε) {x:Vec}
    (hx:ε≤R^2-‖x‖^2):ballCutoff R ε x=1:=by
  apply Real.smoothTransition.one_of_one_le
  exact (le_div_iff₀ hε).mpr (by simpa using hx)
lemma ballCutoff_eventually_one {R ε:ℝ} (hε:0<ε) {x:Vec}
    (hx:ε<R^2-‖x‖^2):ballCutoff R ε =ᶠ[𝓝 x] (fun _=>1):=by
  filter_upwards [(isOpen_lt cConst (continuous_const.sub (continuous_norm.pow 2))).mem_nhds hx]
    with y hy
  exact ballCutoff_one hε hy.le
lemma divg_annulus_local {ε R T:ℝ} (hε:0<ε) (hεR:ε≤R) (hRT:R<T)
    {F:Vec→ Vec} (hF:∀ x,0<‖x‖→ ‖x‖<T→ CDAt ℝ 1 F x) :
    (∫ x in ball (0:Vec) R \ ball (0:Vec) ε,divergence F x) =
      (∫ n:Sphere,R^2*dot n.1 (F (R•n.1)) ∂surfμ) -
      (∫ n:Sphere,ε^2*dot n.1 (F (ε•n.1)) ∂surfμ):=by
  let C:= (R+T)/2
  let δ:= C^2-R^2
  have hR:0<R:= hε.trans_le hεR
  have hRC:R<C:=by dsimp [C]; linarith
  have hCT:C<T:=by dsimp [C]; linarith
  have hC:0<C:= hR.trans hRC
  have hδ:0<δ:=by dsimp [δ]; nlinarith
  let G:Vec→ Vec:= fun x=>ballCutoff C δ x•F x
  have hG:∀ x≠0,CDAt ℝ 1 G x:=by
    intro x hx
    by_cases hxt:‖x‖<T
    · exact (contDiff_ballCutoff C δ).contDiffAt.smul (hF x (norm_pos_iff.mpr hx) hxt)
    · have hcx:C<‖x‖:= hCT.trans_le (not_lt.mp hxt)
      have he:G =ᶠ[𝓝 x] (fun _=>0):=by
        filter_upwards [(isOpen_lt cConst continuous_norm).mem_nhds hcx] with y hy
        dsimp [G]
        rw [ballCutoff_zero hC.le hδ (by simpa only [mem_closedBall_zero_iff,not_le] using hy),zero_smul]
      exact contDiffAt_const.congr_of_eventuallyEq he
  have hD:∀ x∈ball (0:Vec) R,divergence G x=divergence F x:=by
    intro x hx
    have hxR:‖x‖<R:=by simpa only [mem_ball_zero_iff] using hx
    apply divg_congr_eventually
    filter_upwards [ballCutoff_eventually_one hδ (show δ<C^2-‖x‖^2 by
      dsimp [δ]; nlinarith [norm0 x])] with y hy
    dsimp [G]
    rw [hy,one_smul]
  have hV (c:ℝ) (hc:0≤c) (hcR:c≤R) (n:Sphere):G (c•n.1)=F (c•n.1):=by
    have hn:‖c•n.1‖=c:=by rw [normSmul,Real.norm_of_nonneg hc,sph_norm,mul_one]
    dsimp [G]
    rw [ballCutoff_one hδ (by rw [hn]; dsimp [δ]; nlinarith),one_smul]
  rw [setIntegral_congr_fun (g:=divergence G) (measurableSet_ball.diff measurableSet_ball)
    (fun x hx=>(hD x hx.1).symm),divg_annulus hε hεR hG]
  congr 1 <;> apply integral_congr_ae <;> filter_upwards [] with n
  · rw [hV R hR.le le_rfl]
  · rw [hV ε hε.le hεR]
lemma intg_annulus_tendsto {W:Type*} [NormGroup W] [NSpace ℝ W]
    {F:Vec→ W} {R:ℝ} (hF:IntegrableOn F (ball (0:Vec) R)) :
    Tendsto (fun ε:ℝ=>∫ x in ball (0:Vec) R \ ball (0:Vec) ε,F x)
      (𝓝[>] (0:ℝ)) (𝓝 (∫ x in ball (0:Vec) R,F x)):=by
  have ht:Tendsto (fun ε:ℝ=>∫ x in ball (0:Vec) R,
      (ball (0:Vec) ε)ᶜ.indicator F x) (𝓝[>] (0:ℝ))
      (𝓝 (∫ x in ball (0:Vec) R,F x)):=by
    apply tendsto_integral_filter_of_dominated_convergence (fun x=>‖F x‖)
    · exact Eventually.of_forall (fun ε=>hF.aestronglyMeasurable.indicator measurableSet_ball.compl)
    · exact Eventually.of_forall (fun ε=>ae_of_all _ (fun x=>norm_indicator_le_norm_self _ _))
    · exact hF.norm
    · filter_upwards [ae_restrict_of_ae (volume.ae_ne (0:Vec))] with x hx
      apply tendsto_const_nhds.congr'
      filter_upwards [Ioo_mem_nhdsGT (norm_pos_iff.mpr hx)] with ε hε
      symm
      exact indicator_of_mem (show x∈(ball (0:Vec) ε)ᶜ by
        simp only [mem_compl_iff,mem_ball_zero_iff]; exact not_lt_of_ge hε.2.le) F
  simpa only [setIntegral_indicator measurableSet_ball.compl,sdiff_eq_compl_inter,inter_comm] using ht
lemma divg_ball_singular {R T:ℝ} (hR:0<R) (hRT:R<T)
    {F:Vec→ Vec} (hF:∀ x,0<‖x‖→ ‖x‖<T→ CDAt ℝ 1 F x)
    (hi:IntegrableOn (divergence F) (ball (0:Vec) R))
    (hzero:Tendsto (fun ε:ℝ=>∫ n:Sphere,
      ε^2*dot n.1 (F (ε•n.1)) ∂surfμ) (𝓝[>] (0:ℝ)) (𝓝 0)) :
    (∫ x in ball (0:Vec) R,divergence F x) =
      ∫ n:Sphere,R^2*dot n.1 (F (R•n.1)) ∂surfμ:=by
  have he:(fun ε:ℝ=>∫ x in ball (0:Vec) R \ ball (0:Vec) ε,divergence F x) =ᶠ[𝓝[>] 0]
      (fun ε=>(∫ n:Sphere,R^2*dot n.1 (F (R•n.1)) ∂surfμ) -
        (∫ n:Sphere,ε^2*dot n.1 (F (ε•n.1)) ∂surfμ)):=by
    filter_upwards [Ioo_mem_nhdsGT hR] with ε hε
    exact divg_annulus_local hε.1 hε.2.le hRT hF
  apply tendsto_nhds_unique (intg_annulus_tendsto hi)
  simpa only [subZero] using (tendsto_const_nhds.sub hzero).congr' he.symm
end
end RVM
end
end OAI
end
section
namespace OAI
section
namespace RVM
lemma sph_flux_norm_le {F:Vec→ Vec} {ε C:ℝ} (hε:0<ε)
    (hF:∀ z:Vec,‖z‖=ε→ ‖F z‖≤C/ε) :
    ‖∫ n:Sphere,ε^2*dot n.1 (F (ε•n.1)) ∂surfμ‖≤ C*ε*(4*Real.pi):=by
  have hb (n:Sphere):‖ε^2*dot n.1 (F (ε•n.1))‖≤C*ε:=by
    have hn:‖ε•n.1‖=ε:=by rw [normSmul,Real.norm_of_nonneg hε.le,sph_norm,mul_one]
    have hd:‖dot n.1 (F (ε•n.1))‖≤C/ε:=by
      calc
        _≤ ‖n.1‖*‖F (ε•n.1)‖:=by
          simpa only [dot_eq_inner,Real.norm_eq_abs] using abs_real_inner_le_norm (n.1:Vec) (F (ε•n.1))
        _≤ C/ε:=by rw [sph_norm,one_mul]; exact hF _ hn
    rw [norm_mul,Real.norm_of_nonneg (sq_nonneg ε)]
    calc
      ε^2*‖dot n.1 (F (ε•n.1))‖≤ε^2*(C/ε):= mulLeft hd (sq_nonneg ε)
      _ = C*ε:=by field_simp [hε.ne']
  simpa only [sph_area] using (norm_integral_le_of_norm_le_const (μ:= surfμ) (ae_of_all _ hb))
lemma sph_flux_tendsto_zero {F:Vec→ Vec} {R C:ℝ} (hR:0<R)
    (hF:∀ z:Vec,0<‖z‖→ ‖z‖<R→ ‖F z‖≤C/‖z‖) :
    Tendsto (fun ε:ℝ=>∫ n:Sphere,ε^2*dot n.1 (F (ε•n.1)) ∂surfμ)
      (𝓝[>] (0:ℝ)) (𝓝 0):=by
  apply squeeze_zero_norm' (a:=fun ε=>C*ε*(4*Real.pi))
  · filter_upwards [Ioo_mem_nhdsGT hR] with ε hε
    apply sph_flux_norm_le hε.1
    intro z hz
    simpa only [hz] using hF z (by rw [hz]; exact hε.1) (by rw [hz]; exact hε.2)
  · simpa using ((tendsto_const_nhds.mul (tendsto_id.mono_left nhdsWithin_le_nhds)).mul_const (4*Real.pi) :
      Tendsto (fun ε:ℝ=>C*ε*(4*Real.pi)) (𝓝[>] (0:ℝ)) (𝓝 (C*0*(4*Real.pi))))
lemma fderiv_norm_apply_rvm {z:Vec} (hz:z≠0) (w:Vec) :
    fderiv ℝ (fun y:Vec=>‖y‖) z w=dot z w/‖z‖:=by
  have hc:HasDerivAt (fun r:ℝ=>z+r•w) w 0:=by
    have hh:= (dConst (0:ℝ) z).add ((hasDerivAt_id (0:ℝ)).smul_const w)
    change HasDerivAt (fun r:ℝ=>z+r•w) (0+(1:ℝ)•w) 0 at hh
    simpa only [zero_add,one_smul] using hh
  have hd:HasFDerivAt (fun y:Vec=>‖y‖) (fderiv ℝ (fun y:Vec=>‖y‖) z) (z+(0:ℝ)•w):=by
    simpa using (differentiableAt_id.norm ℝ hz).hasFDerivAt
  have hn:= hd.comp_hasDerivAt (0:ℝ) hc
  have hm:= hasDerivAt_norm_nonzero hc (by simpa using hz)
  simpa using hn.unique hm
lemma fderiv_conePot_apply {ρ:ℝ×Vec→ ℝ} {t:ℝ} {x z:Vec}
    (hρ:DiffAt ℝ ρ (t-‖z‖,x+z)) (hz:z≠0) (w:Vec) :
    fderiv ℝ (fun y:Vec=>ρ (t-‖y‖,x+y)/‖y‖) z w =
      fderiv ℝ ρ (t-‖z‖,x+z) (0,w)/‖z‖ -
      dot z w/‖z‖^2 * dirD ρ (1,0) (t-‖z‖,x+z) -
      dot z w/‖z‖^3 * ρ (t-‖z‖,x+z):=by
  have hn:DiffAt ℝ (fun y:Vec=>‖y‖) z:= differentiableAt_id.norm ℝ hz
  have hi:= ((fdConst t z).sub hn.hasFDerivAt).prodMk
    ((fdConst x z).add (fdId z))
  have hp:= hρ.hasFDerivAt.comp z hi
  have hh:= hp.mul ((hasFDerivAt_inv (norm_ne_zero_iff.mpr hz)).comp z hn.hasFDerivAt)
  change HasFDerivAt (fun y:Vec=>ρ (t-‖y‖,x+y)*‖y‖⁻¹) _ z at hh
  simp_rw [div_eq_mul_inv] at ⊢
  rw [hh.fderiv]
  simp only [smul_apply,ContinuousLinearMap.comp_apply,ContinuousLinearMap.prod_apply,
    add_apply,ContinuousLinearMap.id_apply,
    smulMul,zero_sub,zero_add,neg_apply,fderiv_norm_apply_rvm hz,ContinuousLinearMap.toSpanSingleton_apply]
  have he:(- (dot z w/‖z‖),w) = ((0:ℝ),w)-(dot z w/‖z‖)•((1:ℝ),(0:Vec)):=by ext <;> simp
  rw [he,map_sub,map_smul]
  unfold dirD
  simp only [smulMul,Function.comp_apply,Pi.add_apply,Pi.sub_apply,id_eq]
  field_simp [norm_ne_zero_iff.mpr hz]
  ring
lemma divg_conePot {ρ:ℝ×Vec→ ℝ} {t:ℝ} {x z:Vec}
    (hρ:DiffAt ℝ ρ (t-‖z‖,x+z)) (hz:z≠0) (i:Fin 3) :
    divergence (fun y:Vec=>(ρ (t-‖y‖,x+y)/‖y‖)•basis i) z =
      dirD ρ (0,basis i) (t-‖z‖,x+z)/‖z‖ -
      z i/‖z‖^2 * dirD ρ (1,0) (t-‖z‖,x+z) -
      z i/‖z‖^3 * ρ (t-‖z‖,x+z):=by
  have hn:DiffAt ℝ (fun y:Vec=>‖y‖) z:= differentiableAt_id.norm ℝ hz
  have harg:DiffAt ℝ (fun y:Vec=>(t-‖y‖,x+y)) z :=
    ((daConst t).sub hn).prodMk ((daConst x).add daId)
  have hg:DiffAt ℝ (fun y:Vec=>ρ (t-‖y‖,x+y)/‖y‖) z :=
    by
      have hp:DiffAt ℝ (fun y:Vec=>ρ (t-‖y‖,x+y)) z:= hρ.comp z harg
      exact (hp.hasFDerivAt.mul ((hasFDerivAt_inv (norm_ne_zero_iff.mpr hz)).comp z hn.hasFDerivAt)).differentiableAt
  rw [divg_smul hg (daConst _),divg_const_rvm,mul_zero,add_zero,
    dot_grad_dir,fderiv_conePot_apply hρ hz]
  simp [dot,basis,dirD]
lemma intOn_ball_div_norm_pow {g:Vec→ ℝ} (hg:Cont g)
    (k:ℕ) (hk:k<3) (R:ℝ) :
    IntegrableOn (fun z:Vec=>g z/‖z‖^k) (ball (0:Vec) R):=by
  obtain ⟨C,hC⟩:= ((isCompact_closedBall (0:Vec) R).image hg).isBounded.exists_norm_le
  apply integrableOn_ball_of_norm_le_rpow (by simp) (α:=(k:ℝ)) (C:=C) (by simpa using hk)
  · apply ae_restrict_of_forall_mem measurableSet_ball
    intro z hz
    have hh:= hC _ ⟨z,ball_subset_closedBall hz,rfl⟩
    rw [norm_div,norm_pow,norm_norm,Real.rpow_neg (norm0 z),Real.rpow_natCast,div_eq_mul_inv]
    exact mulRight hh (inv_nonneg.mpr (pow_nonneg (norm0 z) k))
  · exact (hg.measurable.div (continuous_norm.pow k).measurable).aestronglyMeasurable
lemma norm_dir_coord_le (z:Vec) (i:Fin 3):‖z i/‖z‖‖≤1:=by
  by_cases hz:z=0
  · simp [hz]
  rw [norm_div,norm_norm,div_le_one (norm_pos_iff.mpr hz)]
  exact PiLp.norm_apply_le z i
lemma intOn_ball_dir_div_norm_pow {g:Vec→ ℝ} (hg:Cont g)
    (k:ℕ) (hk:k<3) (R:ℝ) (i:Fin 3) :
    IntegrableOn (fun z:Vec=>z i/‖z‖^(k+1)*g z) (ball (0:Vec) R):=by
  have hm:Measurable (fun z:Vec=>z i/‖z‖):= (PiLp.continuous_apply 2 _ i).measurable.div continuous_norm.measurable
  have hi:= (intOn_ball_div_norm_pow hg k hk R).bdd_mul
    hm.aestronglyMeasurable (ae_of_all _ (fun z=>norm_dir_coord_le z i))
  apply hi.congr
  filter_upwards [] with z
  simp only [pow_succ,div_eq_mul_inv,mul_inv_rev]
  ring
lemma contDiffAt_conePot {ρ:ℝ×Vec→ ℝ} (hρ:CD ℝ ∞ ρ)
    (t:ℝ) (x:Vec) {z:Vec} (hz:z≠0) :
    CDAt ℝ ∞ (fun y:Vec=>ρ (t-‖y‖,x+y)/‖y‖) z:=by
  have hn:CDAt ℝ ∞ (fun y:Vec=>‖y‖) z:= contDiffAt_id.norm ℝ hz
  have hp:CDAt ℝ ∞ (fun y:Vec=>ρ (t-‖y‖,x+y)) z :=
    hρ.contDiffAt.comp z ((contDiffAt_const.sub hn).prodMk (contDiffAt_const.add contDiffAt_id))
  exact hp.div hn (norm_ne_zero_iff.mpr hz)
lemma cone_balance {T R:ℝ} (ht:0<T) (hr:T<R) {M D:Vec→ ℝ} {F:Vec→ Vec}
    (hm:IntegrableOn M (ball 0 T)) (hd:IntegrableOn D (ball 0 T))
    (he:∀ z≠0,‖z‖<T→ divergence F z = D z-M z)
    (hf:∀ z,0<‖z‖→ ‖z‖<R→ CDAt ℝ 1 F z)
    (hz:Tendsto (fun r:ℝ=>∫ n:Sphere,r^2*dot n.1 (F (r•n.1)) ∂surfμ) (𝓝[>] 0) (𝓝 0)) :
    (∫ z in ball 0 T,D z) = (∫ z in ball 0 T,M z) + ∫ n:Sphere,T^2*dot n.1 (F (T•n.1)) ∂surfμ:=by
  have e:divergence F =ᵐ[volume.restrict (ball 0 T)] (fun z=>D z-M z):=by
    filter_upwards [ae_restrict_mem measurableSet_ball,ae_restrict_of_ae (volume.ae_ne (0:Vec))] with z h h0
    exact he z h0 (mem_ball_zero_iff.mp h)
  have v:= divg_ball_singular ht hr hf ((hd.sub hm).congr e.symm) hz
  rw [integral_congr_ae e,integral_sub hd hm] at v; linarith
lemma conePot_tip_flux {ρ:ℝ×Vec→ ℝ} (hρ:Cont ρ)
    {t:ℝ} (ht:0<t) (x:Vec) (i:Fin 3) :
    Tendsto (fun ε:ℝ=>∫ n:Sphere,ε^2*dot n.1
      ((ρ (t-‖ε•n.1‖,x+ε•n.1)/‖ε•n.1‖)•basis i) ∂surfμ)
      (𝓝[>] (0:ℝ)) (𝓝 0):=by
  have hc:Cont (fun z:Vec=>ρ (t-‖z‖,x+z)) :=
    hρ.comp ((continuous_const.sub continuous_norm).prodMk (continuous_const.add cId))
  obtain ⟨C,hC⟩:= ((isCompact_closedBall (0:Vec) t).image hc).isBounded.exists_norm_le
  apply sph_flux_tendsto_zero (F:=fun z:Vec=>(ρ (t-‖z‖,x+z)/‖z‖)•basis i)
    (C:=C*‖basis i‖) ht
  intro z hz hzt
  have hh:= hC _ ⟨z,(by simpa only [mem_closedBall_zero_iff] using hzt.le),rfl⟩
  rw [normSmul,norm_div,norm_norm]
  calc
    ‖ρ (t-‖z‖,x+z)‖/‖z‖*‖basis i‖≤ C/‖z‖*‖basis i‖ :=
      mulRight (div_le_div_of_nonneg_right hh hz.le) (norm0 _)
    _ = C*‖basis i‖/‖z‖:=by ring
lemma conePot_sp_ibp {ρ:ℝ×Vec→ ℝ} (hρ:CD ℝ ∞ ρ)
    {t:ℝ} (ht:0<t) (x:Vec) (i:Fin 3) :
    (∫ z in ball (0:Vec) t,dirD ρ (0,basis i) (t-‖z‖,x+z)/‖z‖) =
      (∫ z in ball (0:Vec) t,
        z i/‖z‖^2*dirD ρ (1,0) (t-‖z‖,x+z) + z i/‖z‖^3*ρ (t-‖z‖,x+z)) +
      ∫ n:Sphere,t*n.1 i*ρ (0,x+t•n.1) ∂surfμ:=by
  have harg:Cont (fun z:Vec=>(t-‖z‖,x+z)) :=
    (continuous_const.sub continuous_norm).prodMk (continuous_const.add cId)
  have hi₁:= intOn_ball_div_norm_pow ((contDiff_dirD hρ (0,basis i)).continuous.comp harg)
    1 (by norm_num) t
  have hi₂:= intOn_ball_dir_div_norm_pow ((contDiff_dirD hρ (1,0)).continuous.comp harg)
    1 (by norm_num) t i
  have hi₃:= intOn_ball_dir_div_norm_pow (hρ.continuous.comp harg) 2 (by norm_num) t i
  have hg:= cone_balance ht (show t<t+1 by linarith) (F:=fun z:Vec=>(ρ (t-‖z‖,x+z)/‖z‖)•basis i)
    (hi₂.add hi₃) hi₁ (fun z hz _=>by simpa only [Pi.add_apply,Function.comp_apply,pow_one,← sub_sub] using divg_conePot (hρ.differentiable (by simp) _) hz i)
    (fun z hz _=>((contDiffAt_conePot hρ t x (norm_ne_zero_iff.mp hz.ne')).of_le (by simp)).smul cdaConst)
    (conePot_tip_flux hρ.continuous ht x i)
  have hb:(∫ n:Sphere,t^2*dot n.1 ((ρ (t-‖t•n.1‖,x+t•n.1)/‖t•n.1‖)•basis i) ∂surfμ) =
      ∫ n:Sphere,t*n.1 i*ρ (0,x+t•n.1) ∂surfμ:=by
    apply integral_congr_ae
    filter_upwards [] with n
    have hn:‖t•n.1‖=t:=by rw [normSmul,Real.norm_of_nonneg ht.le,sph_norm,mul_one]
    rw [hn,sub_self,dot_smul_right]
    have hd:dot n.1 (basis i)=n.1 i:=by simp [dot,basis]
    rw [hd]
    field_simp
  rw [hb] at hg; simpa only [Pi.add_apply,Function.comp_apply,pow_one] using hg
end RVM
end
end OAI
end
section
namespace OAI
section
section
namespace RVM
lemma sourceWave_sp_ibp {ρ:ℝ×Vec→ ℝ} (hρ:CD ℝ ∞ ρ)
    {t:ℝ} (ht:0<t) (x:Vec) (i:Fin 3) :
    sourceWave (dirD ρ (0,basis i)) (t,x) = (4*Real.pi)⁻¹ *
      ((∫ z in ball (0:Vec) t,
        z i/‖z‖^2*dirD ρ (1,0) (t-‖z‖,x+z) + z i/‖z‖^3*ρ (t-‖z‖,x+z)) +
      ∫ n:Sphere,t*n.1 i*ρ (0,x+t•n.1) ∂surfμ):=by
  rw [sourceWave_ball (contDiff_dirD hρ _).continuous ht.le x,conePot_sp_ibp hρ ht]
lemma elecPotComp_ball {ρ:ℝ×Vec→ ℝ} {j:Field}
    (hρ:CD ℝ ∞ ρ) (hj:CD ℝ ∞ j)
    {t:ℝ} (ht:0<t) (x:Vec) (i:Fin 3) :
    elecPotComp ρ j i (t,x) =
      (4*Real.pi)⁻¹ * (∫ z in ball (0:Vec) t,
        -(z i/‖z‖^3*ρ (t-‖z‖,x+z)) - z i/‖z‖^2*dirD ρ (1,0) (t-‖z‖,x+z) -
          dirD (fun p=>j p i) (1,0) (t-‖z‖,x+z)/‖z‖) -
      (4*Real.pi)⁻¹ * (∫ n:Sphere,t*n.1 i*ρ (0,x+t•n.1) ∂surfμ) -
      waveK (fun y=>j (0,y) i) (t,x):=by
  rw [elecPotComp,sourceWave_sp_ibp hρ ht,
    sourceWave_ball (contDiff_dirD (contDiff_comp hj i) _).continuous ht.le x]
  have harg:Cont (fun z:Vec=>(t-‖z‖,x+z)) :=
    (continuous_const.sub continuous_norm).prodMk (continuous_const.add cId)
  have h₁:IntegrableOn (fun z:Vec=>z i/‖z‖^3*ρ (t-‖z‖,x+z)) (ball (0:Vec) t) :=
    intOn_ball_dir_div_norm_pow (hρ.continuous.comp harg) 2 (by norm_num) t i
  have h₂:IntegrableOn (fun z:Vec=>z i/‖z‖^2*dirD ρ (1,0) (t-‖z‖,x+z)) (ball (0:Vec) t) :=
    intOn_ball_dir_div_norm_pow ((contDiff_dirD hρ _).continuous.comp harg) 1 (by norm_num) t i
  have h₃:= integ_conePot (contDiff_dirD (contDiff_comp hj i) (1,0)).continuous ht.le x
  have hneg:IntegrableOn (fun z:Vec=>-(z i/‖z‖^3*ρ (t-‖z‖,x+z))) (ball (0:Vec) t):= h₁.neg
  rw [integral_add h₂ h₁,integral_sub (Integrable.sub' hneg h₂) h₃,
    integral_sub hneg h₂,integral_neg]
  ring
lemma magPotComp_ball {j:Field} (hj:CD ℝ ∞ j)
    {t:ℝ} (ht:0<t) (x:Vec) (i:Fin 3) :
    magPotComp j i (t,x) =
      (4*Real.pi)⁻¹ * (∫ z in ball (0:Vec) t,
        z (curlA i)/‖z‖^2*dirD (fun p=>j p (curlB i)) (1,0) (t-‖z‖,x+z) +
        z (curlA i)/‖z‖^3*j (t-‖z‖,x+z) (curlB i) -
        (z (curlB i)/‖z‖^2*dirD (fun p=>j p (curlA i)) (1,0) (t-‖z‖,x+z) +
        z (curlB i)/‖z‖^3*j (t-‖z‖,x+z) (curlA i))) +
      (4*Real.pi)⁻¹ * (∫ n:Sphere,
        t*n.1 (curlA i)*j (0,x+t•n.1) (curlB i) -
        t*n.1 (curlB i)*j (0,x+t•n.1) (curlA i) ∂surfμ):=by
  rw [magPotComp,
    sourceWave_sp_ibp (contDiff_comp hj _) ht,
    sourceWave_sp_ibp (contDiff_comp hj _) ht]
  have harg:Cont (fun z:Vec=>(t-‖z‖,x+z)) :=
    (continuous_const.sub continuous_norm).prodMk (continuous_const.add cId)
  have hi (a b:Fin 3):IntegrableOn (fun z:Vec=>
      z a/‖z‖^2*dirD (fun p=>j p b) (1,0) (t-‖z‖,x+z) +
      z a/‖z‖^3*j (t-‖z‖,x+z) b) (ball (0:Vec) t) :=
    Integrable.add (intOn_ball_dir_div_norm_pow
      ((contDiff_dirD (contDiff_comp hj b) _).continuous.comp harg) 1 (by norm_num) t a)
      (intOn_ball_dir_div_norm_pow
        ((contDiff_comp hj b).continuous.comp harg) 2 (by norm_num) t a)
  have hb (a b:Fin 3):Integrable (fun n:Sphere=>t*n.1 a*j (0,x+t•n.1) b) surfμ:=by
    apply Continuous.integrable_of_hasCompactSupport
    · exact (continuous_const.mul ((PiLp.continuous_apply 2 _ a).comp cVal)).mul
        ((contDiff_comp hj b).continuous.comp
          ((cConst:Cont (fun _:Sphere=>(0:ℝ))).prodMk
            (continuous_const.add ((cConst:Cont (fun _:Sphere=>t)).smul
              (cVal:Cont (fun n:Sphere=>(n.1:Vec)))))))
    · exact HasCompactSupport.of_compactSpace _
  rw [integral_sub (hi _ _) (hi _ _),integral_sub (hb _ _) (hb _ _)]
  ring
lemma unif_intg_bound_cpt {H W:Type*}
    [TopologicalSpace H] [NormGroup W] [NSpace ℝ W] [CompleteSpace W]
    {P:Set H} {K:Set Vec} {F:H×Vec→ W}
    (hP:IsCompact P) (hK:IsCompact K)
    (hF:ContOn F (P ×ˢ univ)) (hz:∀ p∈P,∀ v ∉ K,F (p,v)=0) :
    ∃ C:ℝ,0≤C ∧ ∀ p∈P,‖∫ v:Vec,F (p,v)‖≤C:=by
  obtain ⟨C,hC⟩:= ((hP.prod hK).image_of_continuousOn (hF.mono (by intro z hz; exact ⟨hz.1,mem_univ _⟩))).isBounded.exists_norm_le
  refine ⟨max C 0*volume.real K,mul0 (le_max_right _ _) (measureReal_nonneg),?_⟩
  intro p hp
  have hc:Cont (fun v:Vec=>F (p,v)) :=
    hF.comp_continuous (continuous_const.prodMk cId) (fun v=>⟨hp,mem_univ _⟩)
  have hi:Integrable (fun v:Vec=>F (p,v)) :=
    hc.integrable_of_hasCompactSupport (cptSupp_of_zero_off hK (hz p hp))
  have hfi:(∫ v:Vec,F (p,v))=∫ v in K,F (p,v):=by
    symm
    exact setIntegral_eq_integral_of_forall_compl_eq_zero (hz p hp)
  rw [hfi]
  apply le_trans (norm_integral_le_integral_norm _)
  calc
    (∫ v in K,‖F (p,v)‖)≤ ∫ v in K,max C 0:=by
      apply integral_mono_ae hi.norm.integrableOn
        (integrableOn_const (hK.measure_lt_top.ne))
      filter_upwards [ae_restrict_mem hK.measurableSet] with v hv
      exact le_trans (hC _ ⟨(p,v),⟨hp,hv⟩,rfl⟩) (le_max_left _ _)
    _ = max C 0*volume.real K:=by simp [mul_comm]
lemma contDiffOn_ret_flux {s:Solution}
    (hf:CDOn ℝ 1 s.f partHalfSpace) (hc:CptOnFinHors s)
    {t:ℝ} (ht:0≤t) (x:Vec) (i:Fin 3) :
    CDOn ℝ 1 (fun y=>∫ v:Vec,
      (retDens s.f t x (y,v)*retardedG x (y,v) i)•velocity v)
      (retSpaceDomain t x):=by
  obtain ⟨K,hK,hF,hz⟩:= ret_local_data hf hc ht x
  have hG:CDOn ℝ 1 (fun z=>retardedG x z i) (retSpaceDomain t x ×ˢ univ):=by
    intro z hz
    exact ((PiLp.proj 2 (𝕜:=ℝ) (fun _:Fin 3=>ℝ) i).contDiff.contDiffAt.comp z
      (contDiffAt_retG hz.1.1)).contDiffWithinAt
  apply contDiffOn_intg_unif_supp (isOpen_retSpaceDomain t x) hK
    ((hF.mul hG).smul (contDiff_vel.comp cdSnd).contDiffOn)
  intro y hy v hv
  change (retDens s.f t x (y,v)*retardedG x (y,v) i)•velocity v=0
  rw [hz y hy v hv,zero_mul,zero_smul]
lemma divg_add_right {F:Vec→ Vec} (x z:Vec) :
    divergence (fun y=>F (x+y)) z=divergence F (x+z):=by
  unfold divergence spPartial
  congr 1
  funext i
  exact congrArg (fun L:Vec →L[ℝ] ℝ=>L (basis i)) (fderiv_comp_add_left (f:=fun y=>F y i) (x:=z) x)
lemma crad_add (x z:Vec):coneRadius x (x+z)=‖z‖:=by
  unfold coneRadius
  rw [show x-(x+z) = -z by abel,norm_neg]
lemma ret_wt_intg_bound_le {W:Type*}
    [NormGroup W] [NSpace ℝ W] [CompleteSpace W]
    {s:Solution} (hf:CDOn ℝ 1 s.f partHalfSpace)
    (hc:CptOnFinHors s) {t R:ℝ} (hR:0≤R) (hRt:R≤t) (x:Vec)
    {A:(Vec×Vec)×Vec→ W}
    (hA:ContOn A ((closedBall (0:Vec) R ×ˢ sphere (0:Vec) 1) ×ˢ univ)) :
    ∃ C:ℝ,0≤C ∧ ∀ z:Vec,‖z‖≤R→ ∀ n:Vec,‖n‖=1 →
      ‖∫ v:Vec,s.f (t-‖z‖,x+z,v)•A ((z,n),v)‖≤C:=by
  have ht:0≤t:= le_trans hR hRt
  obtain ⟨K,hK,hz⟩:= hc t ht
  let P:Set (Vec×Vec):= closedBall (0:Vec) R ×ˢ sphere (0:Vec) 1
  have hP:IsCompact P:= (isCompact_closedBall (0:Vec) R).prod (isCompact_sphere (0:Vec) 1)
  have harg:Cont (fun p:(Vec×Vec)×Vec=>(t-‖p.1.1‖,x+p.1.1,p.2)) :=
    (continuous_const.sub (continuous_fst.fst.norm)).prodMk
      ((continuous_const.add continuous_fst.fst).prodMk cSnd)
  have htime (z:Vec) (hz':z∈closedBall (0:Vec) R):t-‖z‖∈Icc 0 t:=by
    have hn:‖z‖≤R:=by simpa only [mem_closedBall_zero_iff] using hz'
    exact ⟨by linarith,sub_le_self _ (norm0 _)⟩
  have hcf:ContOn (fun p:(Vec×Vec)×Vec=>s.f (t-‖p.1.1‖,x+p.1.1,p.2)) (P ×ˢ univ) :=
    hf.continuousOn.comp harg.continuousOn (fun p hp=>(htime p.1.1 hp.1.1).1)
  have hzero:∀ p∈P,∀ v ∉ Prod.snd '' K,s.f (t-‖p.1‖,x+p.1,v)•A (p,v)=0:=by
    intro p hp v hv
    have hsf:s.f (t-‖p.1‖,x+p.1,v)=0:=by
      by_contra hne
      exact hv ⟨(x+p.1,v),hz _ (htime p.1 hp.1) (subset_tsupport _ hne),rfl⟩
    rw [hsf,zero_smul]
  obtain ⟨C,hC,hb⟩:= unif_intg_bound_cpt hP (hK.image cSnd) (hcf.smul hA) hzero
  refine ⟨C,hC,?_⟩
  intro z hz n hn
  exact hb (z,n) ⟨by simpa only [mem_closedBall_zero_iff] using hz,
    by simpa only [mem_sphere,dist_zero_right] using hn⟩
lemma cone_mom_tip {s:Solution} (hf:CDOn ℝ 1 s.f partHalfSpace) (hc:CptOnFinHors s)
    {t:ℝ} (ht:0<t) (x:Vec) {q:Phase→ ℝ} {J:Phase→ ℝ}
    (hj:∀ p:Phase,‖p.1‖=1→ ContinuousAt J p)
    (hq:∀ z v:Vec,z≠0→ q (x+z,v) = ‖z‖⁻¹ * J (coneDir x (x+z),v)) :
    Tendsto (fun r:ℝ=>∫ n:Sphere,r^2*dot n.1
      (∫ v:Vec,(retDens s.f t x (x+r•n.1,v)*q (x+r•n.1,v))•velocity v) ∂surfμ) (𝓝[>] 0) (𝓝 0):=by
  let A:(Vec×Vec)×Vec→ Vec:= fun p=>J (p.1.2,p.2)•velocity p.2
  have hA:ContOn A ((closedBall (0:Vec) t ×ˢ sphere (0:Vec) 1) ×ˢ univ):=by
    intro p hp
    exact (((hj (p.1.2,p.2) (by simpa only [mem_sphere,dist_zero_right] using hp.1.2)).comp (f:=fun p:(Vec×Vec)×Vec=>(p.1.2,p.2))
      (continuous_fst.snd.prodMk cSnd).continuousAt).smul
      ((contDiff_vel (k:=1)).continuous.comp cSnd).continuousAt).continuousWithinAt
  obtain ⟨C,_,hb⟩:= ret_wt_intg_bound_le hf hc ht.le le_rfl x hA
  apply sph_flux_tendsto_zero (R:=t) (C:=C) (F:=fun z=>∫ v:Vec,(retDens s.f t x (x+z,v)*q (x+z,v))•velocity v) ht
  intro z hz hzt
  have hxy:x≠x+z:=by simpa using (norm_pos_iff.mp hz)
  have h:= hb z hzt.le _ (coneDir_norm hxy)
  have he:(∫ v:Vec,(retDens s.f t x (x+z,v)*q (x+z,v))•velocity v) =
      ‖z‖⁻¹•∫ v:Vec,s.f (t-‖z‖,x+z,v)•A ((z,coneDir x (x+z)),v):=by
    rw [← integral_smul]; apply integral_congr_ae; filter_upwards [] with v
    simp only [hq z v (norm_pos_iff.mp hz),retDens,crad_add,A,smul_smul]; congr 1; ring
  rw [he,normSmul,Real.norm_of_nonneg (inv_nonneg.mpr hz.le),div_eq_mul_inv,mul_comm C]
  exact mulLeft h (inv_nonneg.mpr hz.le)
lemma unitG_cont {p:Phase} (h:‖p.1‖=1):ContinuousAt (fun q:Phase=>eulerianG 1 q.1 (velocity q.2)) p :=
  (diffAt_eulerianG (daConst (1:ℝ)) differentiableAt_fst
    ((contDiff_vel (k:=1)).differentiable (by simp) _ |>.comp p differentiableAt_snd) one_ne_zero (cone_denom_pos _ _ h).ne').continuousAt
lemma ret_flux_tip {s:Solution}
    (hf:CDOn ℝ 1 s.f partHalfSpace) (hc:CptOnFinHors s)
    {t:ℝ} (ht:0<t) (x:Vec) (i:Fin 3) :
    Tendsto (fun ε:ℝ=>∫ n:Sphere,ε^2*dot n.1
      (∫ v:Vec,(retDens s.f t x (x+ε•n.1,v)*
        retardedG x (x+ε•n.1,v) i)•velocity v) ∂surfμ)
      (𝓝[>] (0:ℝ)) (𝓝 0):=by
  apply cone_mom_tip hf hc ht x (q:=fun z=>retardedG x z i) (J:=fun p=>eulerianG 1 p.1 (velocity p.2) i)
  · exact fun _ h=>(PiLp.continuous_apply 2 _ i).continuousAt.comp (unitG_cont h)
  · intro z v _; simp [retardedG,eulerianG,crad_add,PiLp.smul_apply,mul_inv_rev]; ring
end RVM
end
namespace RVM
def normlisedElecKer (r:ℝ) (n u b:Vec):Vec :=
  ((1-dot u u)/(1-dot n u)^3)•(n-u) +
    (r/(1-dot n u)^3)•((dot n b)•(n-u)-(1-dot n u)•b)
lemma normlisedElecKer_eq {r:ℝ} (hr:r≠0) (n u b:Vec) :
    normlisedElecKer r n u b=r^2•physElecKer r n u b:=by
  ext i
  simp only [normlisedElecKer,physElecKer,PiLp.add_apply,PiLp.smul_apply,
    PiLp.sub_apply,smulMul]
  field_simp
lemma contOn_normlisedElecKer {H:Type*} [TopologicalSpace H]
    {r:H→ ℝ} {n u b:H→ Vec} {S:Set H}
    (hr:ContOn r S) (hn:ContOn n S) (hu:ContOn u S)
    (hb:ContOn b S) (hd:∀ z∈S,1-dot (n z) (u z)≠0) :
    ContOn (fun z=>normlisedElecKer (r z) (n z) (u z) (b z)) S:=by
  have hdot (f g:H→ Vec) (hf:ContOn f S) (hg:ContOn g S) :
      ContOn (fun z=>dot (f z) (g z)) S :=
    (contDiff_dot_pair (k:=1)).continuous.comp_continuousOn (hf.prodMk hg)
  have hD:ContOn (fun z=>1-dot (n z) (u z)) S :=
    continuousOn_const.sub (hdot n u hn hu)
  have hp:∀ z∈S,(1-dot (n z) (u z))^3≠0:= fun z hz=>pow_ne_zero 3 (hd z hz)
  exact (((continuousOn_const.sub (hdot u u hu hu)).div (hD.pow 3) hp).smul (hn.sub hu)).add
    ((hr.div (hD.pow 3) hp).smul (((hdot n b hn hb).smul (hn.sub hu)).sub (hD.smul hb)))
def retElecDens (s:Solution) (t:ℝ) (x y:Vec):Vec :=
  ∫ v:Vec,(s.f (t-coneRadius x y,y,v)*(1-dot (coneDir x y) (velocity v))) •
    physElecKer (coneRadius x y) (coneDir x y) (velocity v)
      (fderiv ℝ velocity v (s.E (t-coneRadius x y,y)+cross (velocity v) (s.B (t-coneRadius x y,y))))
def retElecFlux (s:Solution) (t:ℝ) (x:Vec) (i:Fin 3) (y:Vec):Vec :=
  ∫ v:Vec,(retDens s.f t x (y,v)*retardedG x (y,v) i)•velocity v
lemma field_contDiffAt_pos {k:ℕ∞ω} {F:Field}
    (hF:CDOn ℝ k F fieldHalfSpace) {t:ℝ} (ht:0<t) (x:Vec) :
    CDAt ℝ k F (t,x):=by
  have hn:fieldHalfSpace∈𝓝 (t,x) :=
    mem_of_superset ((isOpen_lt cConst
      (cFst:Cont (Prod.fst:ℝ×Vec→ ℝ))).mem_nhds ht)
      (fun p hp=>show 0≤p.1 from hp.le)
  exact (hF _ ht.le).contDiffAt hn
lemma contDiffAt_physElecKer {H:Type*} [NormGroup H] [NSpace ℝ H]
    {k:ℕ∞ω} {r:H→ ℝ} {n u b:H→ Vec} {z:H}
    (hr:CDAt ℝ k r z) (hn:CDAt ℝ k n z) (hu:CDAt ℝ k u z)
    (hb:CDAt ℝ k b z) (hr0:r z≠0) (hd0:1-dot (n z) (u z)≠0) :
    CDAt ℝ k (fun p=>physElecKer (r p) (n p) (u p) (b p)) z:=by
  have hdot (f g:H→ Vec) (hf:CDAt ℝ k f z) (hg:CDAt ℝ k g z) :
      CDAt ℝ k (fun p=>dot (f p) (g p)) z :=
    contDiff_dot_pair.contDiffAt.comp z (hf.prodMk hg)
  have hD:CDAt ℝ k (fun p=>1-dot (n p) (u p)) z :=
    contDiffAt_const.sub (hdot n u hn hu)
  exact (((contDiffAt_const.sub (hdot u u hu hu)).div ((hr.pow 2).mul (hD.pow 3))
      (mul_ne_zero (pow_ne_zero 2 hr0) (pow_ne_zero 3 hd0))).smul (hn.sub hu)).add
    (((hr.mul (hD.pow 3)).inv (mul_ne_zero hr0 (pow_ne_zero 3 hd0))).smul
      (((hdot n b hn hb).smul (hn.sub hu)).sub (hD.smul hb)))
lemma contDiffAt_retElecIntegrand {s:Solution}
    (hf:CDOn ℝ 1 s.f partHalfSpace)
    (hE:CDOn ℝ 1 s.E fieldHalfSpace) (hB:CDOn ℝ 1 s.B fieldHalfSpace)
    {t:ℝ} {x y v:Vec} (hxy:x≠y) (ht:0<t-coneRadius x y) :
    CDAt ℝ 1 (fun z:Phase=>
      (s.f (t-coneRadius x z.1,z.1,z.2)*(1-dot (coneDir x z.1) (velocity z.2))) •
        physElecKer (coneRadius x z.1) (coneDir x z.1) (velocity z.2)
          (fderiv ℝ velocity z.2 (s.E (t-coneRadius x z.1,z.1)+
            cross (velocity z.2) (s.B (t-coneRadius x z.1,z.1))))) (y,v):=by
  have hr:CDAt ℝ 1 (fun z:Phase=>coneRadius x z.1) (y,v) :=
    (contDiffAt_crad (k:=1) hxy).comp (f:=Prod.fst) (y,v) contDiffAt_fst
  have hn:CDAt ℝ 1 (fun z:Phase=>coneDir x z.1) (y,v) :=
    (contDiffAt_coneDir (k:=1) hxy).comp (f:=Prod.fst) (y,v) contDiffAt_fst
  have hu:CDAt ℝ 1 (fun z:Phase=>velocity z.2) (y,v) :=
    contDiff_vel.contDiffAt.comp (y,v) contDiffAt_snd
  have harg:CDAt ℝ 1 (fun z:Phase=>(t-coneRadius x z.1,z.1)) (y,v) :=
    (contDiffAt_const.sub hr).prodMk contDiffAt_fst
  have he:= (field_contDiffAt_pos hE ht y).comp (y,v) harg
  have hm:= (field_contDiffAt_pos hB ht y).comp (y,v) harg
  have hcross:CDAt ℝ 1 (fun z:Phase=>
      cross (velocity z.2) (s.B (t-coneRadius x z.1,z.1))) (y,v) :=
    contDiff_cross.contDiffAt.comp (y,v) (hu.prodMk hm)
  have hdf:CD ℝ 1 (fderiv ℝ velocity) :=
    (contDiff_vel (k:=2)).fderiv_right (by norm_num)
  have hb:CDAt ℝ 1 (fun z:Phase=>fderiv ℝ velocity z.2
      (s.E (t-coneRadius x z.1,z.1)+cross (velocity z.2) (s.B (t-coneRadius x z.1,z.1)))) (y,v) :=
    (hdf.contDiffAt.comp (y,v) contDiffAt_snd).clm_apply (he.add hcross)
  have hd0:1-dot (coneDir x y) (velocity v)≠0 :=
    (cone_denom_pos v _ (coneDir_norm hxy)).ne'
  have hk:= contDiffAt_physElecKer hr hn hu hb
    (norm_ne_zero_iff.mpr (sub_ne_zero.mpr hxy)) hd0
  exact ((contDiffAt_retDens (part_contDiffAt_pos hf ht y v) hxy).mul
    (contDiffAt_const.sub (contDiff_dot_pair.contDiffAt.comp (y,v) (hn.prodMk hu)))).smul hk
lemma contDiffOn_retElecDens {s:Solution}
    (hf:CDOn ℝ 1 s.f partHalfSpace)
    (hE:CDOn ℝ 1 s.E fieldHalfSpace) (hB:CDOn ℝ 1 s.B fieldHalfSpace)
    (hc:CptOnFinHors s) {t:ℝ} (ht:0≤t) (x:Vec) :
    CDOn ℝ 1 (retElecDens s t x) (retSpaceDomain t x):=by
  obtain ⟨K,hK,_,hz⟩:= ret_local_data hf hc ht x
  unfold retElecDens
  apply contDiffOn_intg_unif_supp (n:=1)
    (F:=fun z:Phase=>(s.f (t-coneRadius x z.1,z.1,z.2)*(1-dot (coneDir x z.1) (velocity z.2))) •
      physElecKer (coneRadius x z.1) (coneDir x z.1) (velocity z.2)
        (fderiv ℝ velocity z.2 (s.E (t-coneRadius x z.1,z.1)+cross (velocity z.2) (s.B (t-coneRadius x z.1,z.1)))))
    (isOpen_retSpaceDomain t x) hK
  · intro z hz
    exact (contDiffAt_retElecIntegrand hf hE hB hz.1.1 hz.1.2).contDiffWithinAt
  · intro y hy v hv
    change (retDens s.f t x (y,v)*_)•_=0
    rw [hz y hy v hv,zero_mul,zero_smul]
lemma intOn_ball_of_punctured_bound {W:Type*} [NormGroup W] [NSpace ℝ W]
    {F:Vec→ W} {R C α:ℝ} (hα:α<3)
    (hF:ContOn F (ball (0:Vec) R \ {0}))
    (hb:∀ z:Vec,0<‖z‖→ ‖z‖<R→ ‖F z‖≤C*‖z‖^(-α)) :
    IntegrableOn F (ball (0:Vec) R):=by
  have hae:(ball (0:Vec) R \ ({0}:Set Vec):Set Vec) =ᵐ[volume] (ball (0:Vec) R:Set Vec):=by
    filter_upwards [volume.ae_ne (0:Vec)] with z hz
    change (z∈ball (0:Vec) R ∧ z ∉ ({0}:Set Vec)) = (z∈ball (0:Vec) R)
    simp [hz]
  have hmeas:AEStronglyMeasurable F (volume.restrict (ball (0:Vec) R)):=by
    rw [← Measure.restrict_congr_set hae]
    exact hF.aestronglyMeasurable (measurableSet_ball.diff (measurableSet_singleton _))
  apply ((intOn_norm_rpow_neg hα).const_mul C).mono' hmeas
  filter_upwards [ae_restrict_mem measurableSet_ball,
    ae_restrict_of_ae (volume.ae_ne (0:Vec))] with z hz hz0
  exact hb z (norm_pos_iff.mpr hz0) (by simpa only [mem_ball_zero_iff] using hz)
end RVM
end
end OAI
end
section
namespace OAI
section
namespace RVM
lemma RegPart.time_mom_der {f:Particle} (hf:RegPart f)
    {w:Vec→ ℝ} (hw:CD ℝ 1 w) {t:ℝ} (ht:0<t) (x:Vec) :
    dirD (fun p:ℝ×Vec=>∫ v:Vec,w v*f (p.1,p.2,v)) (1,0) (t,x) =
      ∫ v:Vec,w v*fderiv ℝ f (t,x,v) (1,0,0):=by
  obtain ⟨U,K,hU,hK,hp,hF,hzero⟩:= hf.local_data ht x
  change fderiv ℝ (fun p=>∫ v:Vec,w v*partBySpacetime f (p,v)) (t,x) (1,0)=_
  rw [fderiv_wt_intg_unif_supp_apply hU hK hp hF hw hzero]
  apply integral_congr_ae
  filter_upwards [] with v
  rw [fderiv_partBySpacetime (part_diffAt_pos (s:=⟨f,0,0⟩) hf.1 ht x v)]
lemma RegPart.time_mom_integ {f:Particle} (hf:RegPart f)
    {w:Vec→ ℝ} (hw:Cont w) {t:ℝ} (ht:0<t) (x:Vec) :
    Integrable (fun v:Vec=>w v*fderiv ℝ f (t,x,v) (1,0,0)):=by
  obtain ⟨U,K,hU,hK,hp,hF,hzero⟩:= hf.local_data ht x
  have hi:= integ_param_fderiv_apply_weight hU hK hp hF hw hzero (((1:ℝ),(0:Vec)),(0:Vec))
  simpa only [fderiv_partBySpacetime (part_diffAt_pos (s:=⟨f,0,0⟩) hf.1 ht x _)] using hi
lemma RegPart.scalar_mom_integ {f:Particle} (hf:RegPart f)
    {w:Vec→ ℝ} (hw:Cont w) {t:ℝ} (ht:0≤t) (x:Vec) :
    Integrable (fun v:Vec=>w v*f (t,x,v)):=by
  simpa only [smulMul,mul_comm] using hf.mom_integ hw ht x
lemma curr_eq_intg_comp {f:Particle} (hf:RegPart f)
    {t:ℝ} (ht:0≤t) (x:Vec) (i:Fin 3) :
    current (fun z=>f (t,z)) x i = ∫ v:Vec,velocity v i*f (t,x,v):=by
  have hi:= hf.mom_integ (contDiff_vel (k:=1)).continuous ht x
  have he:= (PiLp.proj 2 (𝕜:=ℝ) (fun _:Fin 3=>ℝ) i).integral_comp_comm hi
  simpa only [current,PiLp.proj_apply,PiLp.smul_apply,smulMul,mul_comm] using he.symm
lemma dirD_rho {f:Particle} (hf:RegPart f) {t:ℝ} (ht:0<t) (x:Vec) :
    dirD (fun p:ℝ×Vec=>rho (fun z=>f (p.1,z)) p.2) (1,0) (t,x) =
      ∫ v:Vec,fderiv ℝ f (t,x,v) (1,0,0):=by
  simpa only [one_mul,rho] using hf.time_mom_der (cdConst (c:=(1:ℝ))) ht x
lemma dirD_curr_comp {f:Particle} (hf:RegPart f)
    {t:ℝ} (ht:0<t) (x:Vec) (i:Fin 3) :
    dirD (fun p:ℝ×Vec=>current (fun z=>f (p.1,z)) p.2 i) (1,0) (t,x) =
      ∫ v:Vec,velocity v i*fderiv ℝ f (t,x,v) (1,0,0):=by
  have he:(fun p:ℝ×Vec=>current (fun z=>f (p.1,z)) p.2 i) =ᶠ[𝓝 (t,x)]
      (fun p:ℝ×Vec=>∫ v:Vec,velocity v i*f (p.1,p.2,v)):=by
    filter_upwards [((isOpen_lt cConst (cFst:Cont (Prod.fst:ℝ×Vec→ ℝ))).mem_nhds ht)] with p hp
    exact curr_eq_intg_comp hf hp.le p.2 i
  unfold dirD
  rw [he.fderiv_eq]
  exact hf.time_mom_der ((PiLp.proj 2 (𝕜:=ℝ) (fun _:Fin 3=>ℝ) i).contDiff.comp contDiff_vel) ht x
def shiftedRho (s:Solution) (a:ℝ):ℝ×Vec→ ℝ :=
  posTimeShift a (fun p:ℝ×Vec=>rho (fun z=>s.f (p.1,z)) p.2)
def shCurr (s:Solution) (a:ℝ):Field :=
  posTimeShift a (fun p:ℝ×Vec=>current (fun z=>s.f (p.1,z)) p.2)
def elecMomDens (ρ:ℝ×Vec→ ℝ) (j:Field)
    (t:ℝ) (x:Vec) (i:Fin 3) (z:Vec):ℝ :=
  -(z i/‖z‖^3*ρ (t-‖z‖,x+z)) - z i/‖z‖^2*dirD ρ (1,0) (t-‖z‖,x+z) -
    dirD (fun p=>j p i) (1,0) (t-‖z‖,x+z)/‖z‖
lemma intOn_elecMomDens {ρ:ℝ×Vec→ ℝ} {j:Field}
    (hρ:CD ℝ ∞ ρ) (hj:CD ℝ ∞ j) {t:ℝ} (ht:0≤t) (x:Vec) (i:Fin 3) :
    IntegrableOn (elecMomDens ρ j t x i) (ball (0:Vec) t):=by
  have harg:Cont (fun z:Vec=>(t-‖z‖,x+z)) :=
    (continuous_const.sub continuous_norm).prodMk (continuous_const.add cId)
  exact ((intOn_ball_dir_div_norm_pow (hρ.continuous.comp harg) 2 (by norm_num) t i).neg.sub
    (intOn_ball_dir_div_norm_pow ((contDiff_dirD hρ _).continuous.comp harg) 1 (by norm_num) t i)).sub
    (integ_conePot (contDiff_dirD (contDiff_comp hj i) (1,0)).continuous ht x)
lemma retElecDens_comp {s:Solution}
    (hf:CDOn ℝ 1 s.f partHalfSpace) (hc:CptOnFinHors s)
    {x y:Vec} {t:ℝ} (hxy:x≠y) (ht:0≤t-coneRadius x y) (i:Fin 3) :
    retElecDens s t x y i =
    ∫ v:Vec,s.f (t-coneRadius x y,y,v)*(1-dot (coneDir x y) (velocity v))*
      physElecKer (coneRadius x y) (coneDir x y) (velocity v)
        (fderiv ℝ velocity v (s.E (t-coneRadius x y,y)+cross (velocity v) (s.B (t-coneRadius x y,y)))) i:=by
  have hr:RegPart s.f:= ⟨hf,hc⟩
  obtain ⟨hreg,hcomp⟩:= hr.slice ht y
  have hd:Cont (fun v=>1-dot (coneDir x y) (velocity v)) :=
    continuous_const.sub ((contDiff_dot_pair (k:=1)).continuous.comp
      (continuous_const.prodMk (contDiff_vel (k:=1)).continuous))
  have hk:= cont_physElecKer_vel
    (norm_ne_zero_iff.mpr (sub_ne_zero.mpr hxy)) (coneDir_norm hxy)
    (s.E (t-coneRadius x y,y)) (s.B (t-coneRadius x y,y))
  have hi:Integrable (fun v:Vec=>(s.f (t-coneRadius x y,y,v)*(1-dot (coneDir x y) (velocity v))) •
      physElecKer (coneRadius x y) (coneDir x y) (velocity v)
        (fderiv ℝ velocity v (s.E (t-coneRadius x y,y)+cross (velocity v) (s.B (t-coneRadius x y,y))))) :=
    ((hreg.continuous.mul hd).smul hk).integrable_of_hasCompactSupport (hcomp.mul_right.smul_right)
  have he:= (PiLp.proj 2 (𝕜:=ℝ) (fun _:Fin 3=>ℝ) i).integral_comp_comm hi
  simpa only [retElecDens,PiLp.proj_apply,PiLp.smul_apply,smulMul] using he.symm
lemma coneDir_add (x z:Vec):coneDir x (x+z)=-(‖z‖⁻¹•z):=by
  unfold coneDir
  rw [crad_add,show x-(x+z) = -z by abel,smul_neg]
end RVM
end
end OAI
end
section
namespace OAI
section
namespace RVM
end RVM
namespace RVM
end RVM
end
end OAI
end
section
namespace OAI
section
namespace RVM
end RVM
end
end OAI
end
section
namespace OAI
section
namespace RVM
lemma cross_smul_right (a b:Vec) (c:ℝ):cross a (c•b) = c•cross a b:=by
  ext i
  fin_cases i <;> simp [cross] <;> ring
end RVM
end
end OAI
end
section
namespace OAI
section
namespace RVM
lemma cross_apply_cyclic (n v:Vec) (i:Fin 3) :
    cross n v i=n (curlA i)*v (curlB i)-n (curlB i)*v (curlA i):=by
  fin_cases i <;> simp [cross,curlA,curlB]
def crossCLM (n:Vec):Vec →L[ℝ] Vec :=
  LinearMap.mkContinuous
    { toFun:= cross n
      map_add':=by intro a b; ext i; fin_cases i <;> simp [cross] <;> ring
      map_smul':=by intro a b; exact cross_smul_right n b a }
    ‖n‖ (fun v=>norm_cross_le n v)
lemma crossCLM_apply (n v:Vec):crossCLM n v=cross n v:= rfl
lemma intg_cross_left {F:Vec→ Vec} (hF:Integrable F) (n:Vec) :
    (∫ v:Vec,cross n (F v))=cross n (∫ v:Vec,F v) :=
  (crossCLM n).integral_comp_comm hF
def retMagDens (s:Solution) (t:ℝ) (x y:Vec):Vec :=
  cross (coneDir x y) (retElecDens s t x y)
def retMagFlux (s:Solution) (t:ℝ) (x:Vec) (i:Fin 3) (y:Vec):Vec :=
  ∫ v:Vec,(retDens s.f t x (y,v)*retardedH x (y,v) i)•velocity v
lemma integ_retElecDens_integrand {s:Solution}
    (hf:CDOn ℝ 1 s.f partHalfSpace) (hc:CptOnFinHors s)
    {x y:Vec} {t:ℝ} (hxy:x≠y) (ht:0≤t-coneRadius x y) :
    Integrable (fun v:Vec=>
      (s.f (t-coneRadius x y,y,v)*(1-dot (coneDir x y) (velocity v))) •
        physElecKer (coneRadius x y) (coneDir x y) (velocity v)
          (fderiv ℝ velocity v (s.E (t-coneRadius x y,y)+cross (velocity v) (s.B (t-coneRadius x y,y))))):=by
  obtain ⟨hreg,hcomp⟩:= (show RegPart s.f from ⟨hf,hc⟩).slice ht y
  have hd:Cont (fun v=>1-dot (coneDir x y) (velocity v)) :=
    continuous_const.sub ((contDiff_dot_pair (k:=1)).continuous.comp
      (continuous_const.prodMk (contDiff_vel (k:=1)).continuous))
  have hk:= cont_physElecKer_vel
    (norm_ne_zero_iff.mpr (sub_ne_zero.mpr hxy)) (coneDir_norm hxy)
    (s.E (t-coneRadius x y,y)) (s.B (t-coneRadius x y,y))
  exact ((hreg.continuous.mul hd).smul hk).integrable_of_hasCompactSupport (hcomp.mul_right.smul_right)
lemma retMagDens_comp {s:Solution}
    (hf:CDOn ℝ 1 s.f partHalfSpace) (hc:CptOnFinHors s)
    {x y:Vec} {t:ℝ} (hxy:x≠y) (ht:0≤t-coneRadius x y) (i:Fin 3) :
    retMagDens s t x y i =
    ∫ v:Vec,s.f (t-coneRadius x y,y,v)*(1-dot (coneDir x y) (velocity v))*
      cross (coneDir x y) (physElecKer (coneRadius x y) (coneDir x y) (velocity v)
        (fderiv ℝ velocity v (s.E (t-coneRadius x y,y)+cross (velocity v) (s.B (t-coneRadius x y,y))))) i:=by
  have hi:= integ_retElecDens_integrand hf hc hxy ht
  have hcross:= (crossCLM (coneDir x y)).integrable_comp hi
  unfold retMagDens retElecDens
  rw [← intg_cross_left hi]
  have he:= (PiLp.proj 2 (𝕜:=ℝ) (fun _:Fin 3=>ℝ) i).integral_comp_comm hcross
  simpa only [crossCLM_apply,PiLp.proj_apply,cross_smul_right,PiLp.smul_apply,smulMul] using he.symm
lemma contDiffOn_retMag_flux {s:Solution}
    (hf:CDOn ℝ 1 s.f partHalfSpace) (hc:CptOnFinHors s)
    {t:ℝ} (ht:0≤t) (x:Vec) (i:Fin 3) :
    CDOn ℝ 1 (retMagFlux s t x i) (retSpaceDomain t x):=by
  obtain ⟨K,hK,hF,hz⟩:= ret_local_data hf hc ht x
  have hG:CDOn ℝ 1 (fun z=>retardedH x z i) (retSpaceDomain t x ×ˢ univ):=by
    intro z hz
    exact ((PiLp.proj 2 (𝕜:=ℝ) (fun _:Fin 3=>ℝ) i).contDiff.contDiffAt.comp z
      (contDiffAt_retH hz.1.1)).contDiffWithinAt
  apply contDiffOn_intg_unif_supp (isOpen_retSpaceDomain t x) hK
    ((hF.mul hG).smul (contDiff_vel.comp cdSnd).contDiffOn)
  intro y hy v hv
  change (retDens s.f t x (y,v)*retardedH x (y,v) i)•velocity v=0
  rw [hz y hy v hv,zero_mul,zero_smul]
lemma ret_mag_flux_tip {s:Solution}
    (hf:CDOn ℝ 1 s.f partHalfSpace) (hc:CptOnFinHors s)
    {t:ℝ} (ht:0<t) (x:Vec) (i:Fin 3) :
    Tendsto (fun ε:ℝ=>∫ n:Sphere,ε^2*dot n.1
      (retMagFlux s t x i (x+ε•n.1)) ∂surfμ)
      (𝓝[>] (0:ℝ)) (𝓝 0):=by
  apply cone_mom_tip hf hc ht x (q:=fun z=>retardedH x z i) (J:=fun p=>cross p.1 (eulerianG 1 p.1 (velocity p.2)) i)
  · exact fun _ h=>(PiLp.continuous_apply 2 _ i).continuousAt.comp ((contDiff_cross (k:=1)).continuous.continuousAt.comp (continuousAt_fst.prodMk (unitG_cont h)))
  · intro z v _; simp [retardedH,retardedG,eulerianG,crad_add,cross_smul_right,PiLp.smul_apply,mul_inv_rev]; ring
end RVM
end
end OAI
end
section
namespace OAI
section
namespace RVM
lemma contDiffOn_retMagDens {s:Solution}
    (hf:CDOn ℝ 1 s.f partHalfSpace)
    (hE:CDOn ℝ 1 s.E fieldHalfSpace) (hB:CDOn ℝ 1 s.B fieldHalfSpace)
    (hc:CptOnFinHors s) {t:ℝ} (ht:0≤t) (x:Vec) :
    CDOn ℝ 1 (retMagDens s t x) (retSpaceDomain t x):=by
  intro y hy
  have hn:CDAt ℝ 1 (coneDir x) y:= contDiffAt_coneDir hy.1
  exact (contDiff_cross.contDiffAt.comp y (hn.prodMk
    ((contDiffOn_retElecDens hf hE hB hc ht x).contDiffAt
      ((isOpen_retSpaceDomain t x).mem_nhds hy)))).contDiffWithinAt
def magMomDens (j:Field) (t:ℝ) (x:Vec) (i:Fin 3) (z:Vec):ℝ :=
  z (curlA i)/‖z‖^2*dirD (fun p=>j p (curlB i)) (1,0) (t-‖z‖,x+z) +
    z (curlA i)/‖z‖^3*j (t-‖z‖,x+z) (curlB i) -
    (z (curlB i)/‖z‖^2*dirD (fun p=>j p (curlA i)) (1,0) (t-‖z‖,x+z) +
    z (curlB i)/‖z‖^3*j (t-‖z‖,x+z) (curlA i))
lemma intOn_magMomDens {j:Field} (hj:CD ℝ ∞ j)
    (t:ℝ) (x:Vec) (i:Fin 3) :
    IntegrableOn (magMomDens j t x i) (ball (0:Vec) t):=by
  have harg:Cont (fun z:Vec=>(t-‖z‖,x+z)) :=
    (continuous_const.sub continuous_norm).prodMk (continuous_const.add cId)
  have hi (a b:Fin 3):IntegrableOn (fun z:Vec=>
      z a/‖z‖^2*dirD (fun p=>j p b) (1,0) (t-‖z‖,x+z) +
      z a/‖z‖^3*j (t-‖z‖,x+z) b) (ball (0:Vec) t) :=
    Integrable.add (intOn_ball_dir_div_norm_pow
      ((contDiff_dirD (contDiff_comp hj b) _).continuous.comp harg) 1 (by norm_num) t a)
      (intOn_ball_dir_div_norm_pow
        ((contDiff_comp hj b).continuous.comp harg) 2 (by norm_num) t a)
  exact (hi _ _).sub (hi _ _)
end RVM
end
end OAI
end
section
namespace OAI
section
namespace RVM
lemma ret_elec_ker_norm_bound_le {s:Solution}
    (hf:CDOn ℝ 1 s.f partHalfSpace)
    (hE:ContOn s.E fieldHalfSpace) (hB:ContOn s.B fieldHalfSpace)
    (hc:CptOnFinHors s) {t R:ℝ} (hR:0≤R) (hRt:R≤t) (x:Vec) :
    ∃ C:ℝ,0≤C ∧ ∀ z:Vec,0<‖z‖→ ‖z‖≤R →
      ‖∫ v:Vec,(s.f (t-coneRadius x (x+z),x+z,v)*
        (1-dot (coneDir x (x+z)) (velocity v))) •
        physElecKer (coneRadius x (x+z)) (coneDir x (x+z)) (velocity v)
          (fderiv ℝ velocity v (s.E (t-coneRadius x (x+z),x+z)+
            cross (velocity v) (s.B (t-coneRadius x (x+z),x+z))))‖≤C/‖z‖^2:=by
  let S:Set ((Vec×Vec)×Vec):= (closedBall (0:Vec) R ×ˢ sphere (0:Vec) 1) ×ˢ univ
  let u:(Vec×Vec)×Vec→ Vec:= fun p=>velocity p.2
  let n:(Vec×Vec)×Vec→ Vec:= fun p=>p.1.2
  let b:(Vec×Vec)×Vec→ Vec:= fun p=>fderiv ℝ velocity p.2
    (s.E (t-‖p.1.1‖,x+p.1.1)+cross (velocity p.2) (s.B (t-‖p.1.1‖,x+p.1.1)))
  have hu:Cont u:= (contDiff_vel (k:=1)).continuous.comp cSnd
  have hn:Cont n:= continuous_fst.snd
  have harg:Cont (fun p:(Vec×Vec)×Vec=>(t-‖p.1.1‖,x+p.1.1)) :=
    (continuous_const.sub (continuous_fst.fst.norm)).prodMk (continuous_const.add continuous_fst.fst)
  have hmap:MapsTo (fun p:(Vec×Vec)×Vec=>(t-‖p.1.1‖,x+p.1.1)) S fieldHalfSpace:=by
    intro p hp
    have hnz:‖p.1.1‖≤R:=by simpa only [mem_closedBall_zero_iff] using hp.1.1
    change 0≤t-‖p.1.1‖
    linarith
  have he:= hE.comp harg.continuousOn hmap
  have hm:= hB.comp harg.continuousOn hmap
  have hcross:ContOn (fun p:(Vec×Vec)×Vec=>
      cross (velocity p.2) (s.B (t-‖p.1.1‖,x+p.1.1))) S :=
    (contDiff_cross (k:=1)).continuous.comp_continuousOn (hu.continuousOn.prodMk hm)
  have hb:ContOn b S :=
    (((contDiff_vel (k:=1)).continuous_fderiv (by simp)).comp cSnd).continuousOn.clm_apply (he.add hcross)
  have hD:Cont (fun p:(Vec×Vec)×Vec=>1-dot (n p) (u p)) :=
    continuous_const.sub ((contDiff_dot_pair (k:=1)).continuous.comp (hn.prodMk hu))
  have hD0 (p:(Vec×Vec)×Vec) (hp:p∈S):1-dot (n p) (u p)≠0:=by
    apply (cone_denom_pos _ _ ?_).ne'
    simpa only [n,mem_sphere,dist_zero_right] using hp.1.2
  have hN:= contOn_normlisedElecKer (S:=S)
    continuous_fst.fst.norm.continuousOn hn.continuousOn hu.continuousOn hb hD0
  obtain ⟨C,hC,hbound⟩:= ret_wt_intg_bound_le hf hc hR hRt x (hD.continuousOn.smul hN)
  refine ⟨C,hC,?_⟩
  intro z hz0 hzR
  have hxy:x≠x+z:=by
    intro h
    apply (norm_pos_iff.mp hz0)
    exact add_left_cancel (show x+z=x+0 by simpa using h.symm)
  have hh:= hbound z hzR (coneDir x (x+z)) (coneDir_norm hxy)
  have heq:(∫ v:Vec,s.f (t-‖z‖,x+z,v) •
      ((1-dot (coneDir x (x+z)) (velocity v)) •
        normlisedElecKer ‖z‖ (coneDir x (x+z)) (velocity v)
          (fderiv ℝ velocity v (s.E (t-‖z‖,x+z)+cross (velocity v) (s.B (t-‖z‖,x+z)))))) =
      ‖z‖^2•∫ v:Vec,(s.f (t-‖z‖,x+z,v)*(1-dot (coneDir x (x+z)) (velocity v))) •
        physElecKer ‖z‖ (coneDir x (x+z)) (velocity v)
          (fderiv ℝ velocity v (s.E (t-‖z‖,x+z)+cross (velocity v) (s.B (t-‖z‖,x+z)))):=by
    rw [← integral_smul]
    apply integral_congr_ae
    filter_upwards [] with v
    rw [normlisedElecKer_eq hz0.ne']
    simp only [smul_smul]
    congr 1
    ring
  change ‖∫ v:Vec,s.f (t-‖z‖,x+z,v) •
      ((1-dot (coneDir x (x+z)) (velocity v)) •
        normlisedElecKer ‖z‖ (coneDir x (x+z)) (velocity v)
          (fderiv ℝ velocity v (s.E (t-‖z‖,x+z)+cross (velocity v) (s.B (t-‖z‖,x+z)))))‖≤C at hh
  rw [heq,normSmul,Real.norm_of_nonneg (sq_nonneg _)] at hh
  simp only [crad_add]
  apply (le_div_iff₀ (sq_pos_of_pos hz0)).mpr
  simpa only [mul_comm] using hh
lemma intOn_retElecDens_le {s:Solution}
    (hf:CDOn ℝ 1 s.f partHalfSpace)
    (hE:CDOn ℝ 1 s.E fieldHalfSpace) (hB:CDOn ℝ 1 s.B fieldHalfSpace)
    (hc:CptOnFinHors s) {t R:ℝ} (hR:0≤R) (hRt:R≤t) (x:Vec) :
    IntegrableOn (fun z=>retElecDens s t x (x+z)) (ball (0:Vec) R):=by
  have ht:0≤t:= le_trans hR hRt
  have hcont:= (contDiffOn_retElecDens hf hE hB hc ht x).continuousOn
  have hm:MapsTo (fun z:Vec=>x+z) (ball (0:Vec) R \ {0}) (retSpaceDomain t x):=by
    intro z hz
    have hn:‖z‖<R:=by simpa only [mem_ball_zero_iff] using hz.1
    have hzero:z≠0:=by simpa only [mem_singleton_iff] using hz.2
    refine ⟨?_,?_⟩
    · intro h
      apply hzero
      exact add_left_cancel (show x+z=x+0 by simpa using h.symm)
    · rw [crad_add]
      linarith
  have hcont':= hcont.comp (continuous_const.add cId).continuousOn hm
  obtain ⟨C,_,hbound⟩:= ret_elec_ker_norm_bound_le hf hE.continuousOn hB.continuousOn hc hR hRt x
  apply intOn_ball_of_punctured_bound (C:=C) (α:=2) (by norm_num) hcont'
  intro z hz hzR
  have hh:= hbound z hz hzR.le
  change ‖retElecDens s t x (x+z)‖≤C*‖z‖^(-(2:ℝ))
  rw [Real.rpow_neg (norm0 z),Real.rpow_two]
  exact hh
lemma intOn_retMagDens_le {s:Solution}
    (hf:CDOn ℝ 1 s.f partHalfSpace)
    (hE:CDOn ℝ 1 s.E fieldHalfSpace) (hB:CDOn ℝ 1 s.B fieldHalfSpace)
    (hc:CptOnFinHors s) {t R:ℝ} (hR:0≤R) (hRt:R≤t) (x:Vec) :
    IntegrableOn (fun z=>retMagDens s t x (x+z)) (ball (0:Vec) R):=by
  have ht:0≤t:= le_trans hR hRt
  have hm:MapsTo (fun z:Vec=>x+z) (ball (0:Vec) R \ {0}) (retSpaceDomain t x):=by
    intro z hz
    have hn:‖z‖<R:=by simpa only [mem_ball_zero_iff] using hz.1
    have hzero:z≠0:=by simpa only [mem_singleton_iff] using hz.2
    refine ⟨?_,?_⟩
    · intro h
      apply hzero
      exact add_left_cancel (show x+z=x+0 by simpa using h.symm)
    · rw [crad_add]
      linarith
  have hcont:= (contDiffOn_retMagDens hf hE hB hc ht x).continuousOn.comp
    (continuous_const.add cId).continuousOn hm
  obtain ⟨C,_,hbound⟩:= ret_elec_ker_norm_bound_le hf hE.continuousOn hB.continuousOn hc hR hRt x
  apply intOn_ball_of_punctured_bound (α:=2) (C:=C) (by norm_num) hcont
  intro z hz hzR
  have hxy:x≠x+z:= (hm ⟨by simpa only [mem_ball_zero_iff] using hzR,by simpa only [mem_singleton_iff] using norm_pos_iff.mp hz⟩).1
  calc
    ‖retMagDens s t x (x+z)‖≤ ‖coneDir x (x+z)‖*‖retElecDens s t x (x+z)‖:= norm_cross_le _ _
    _ = ‖retElecDens s t x (x+z)‖:=by rw [coneDir_norm hxy,one_mul]
    _≤ C/‖z‖^2:= hbound z hz hzR.le
    _ = C*‖z‖^(-(2:ℝ)):=by rw [Real.rpow_neg (norm0 z),Real.rpow_two]; rfl
end RVM
end
end OAI
end
section
namespace OAI
section
namespace RVM
lemma contOn_intg_sph {H W:Type*} [TopologicalSpace H]
    [NormGroup W] [NSpace ℝ W] {S:Set H} {F:H×Vec→ W}
    (hF:ContOn F (S ×ˢ sphere (0:Vec) 1)) :
    ContOn (fun p=>∫ n:Sphere,F (p,n.1) ∂surfμ) S:=by
  have hc:ContOn (fun p:H×Sphere=>F (p.1,p.2.1)) (S ×ˢ univ) :=
    hF.comp (continuous_fst.prodMk (continuous_subtype_val.comp cSnd)).continuousOn
      (fun p hp=>⟨hp.1,p.2.2⟩)
  apply continuousOn_integral_of_compact_support (k:=univ) isCompact_univ hc
  intro p n _ hn
  exact (hn (mem_univ n)).elim
lemma intg_ball_rad_tendsto {W:Type*} [NormGroup W] [NSpace ℝ W]
    {F:Vec→ W} {t:ℝ} (ht:0<t) (hF:IntegrableOn F (ball (0:Vec) t)) :
    Tendsto (fun a:ℝ=>∫ z in ball (0:Vec) (t-a),F z) (𝓝[>] (0:ℝ))
      (𝓝 (∫ z in ball (0:Vec) t,F z)):=by
  have hh:Tendsto (fun a:ℝ=>∫ z in ball (0:Vec) t,
      (ball (0:Vec) (t-a)).indicator F z) (𝓝[>] (0:ℝ))
      (𝓝 (∫ z in ball (0:Vec) t,F z)):=by
    apply tendsto_integral_filter_of_dominated_convergence (fun z=>‖F z‖)
    · exact Eventually.of_forall (fun a=>hF.aestronglyMeasurable.indicator measurableSet_ball)
    · exact Eventually.of_forall (fun a=>ae_of_all _ (fun z=>norm_indicator_le_norm_self _ _))
    · exact hF.norm
    · filter_upwards [ae_restrict_mem measurableSet_ball] with z hz
      have hn:‖z‖<t:=by simpa only [mem_ball_zero_iff] using hz
      apply tendsto_const_nhds.congr'
      filter_upwards [Ioo_mem_nhdsGT (show 0<t-‖z‖ by linarith)] with a ha
      symm
      apply indicator_of_mem
      simpa only [mem_ball_zero_iff] using (show ‖z‖<t-a by linarith [ha.2])
  apply hh.congr'
  filter_upwards [Ioo_mem_nhdsGT ht] with a ha
  rw [setIntegral_indicator measurableSet_ball,inter_eq_right.mpr (ball_subset_ball (by linarith [ha.1]))]
lemma freeWave_sph {g h:Vec→ ℝ} (hg:CD ℝ ∞ g) (r:ℝ) (x:Vec) :
    freeWave g h (r,x) = (4*Real.pi)⁻¹ *
      ((∫ n:Sphere,g (x+r•n.1) ∂surfμ) +
        r*(∫ n:Sphere,fderiv ℝ g (x+r•n.1) n.1 ∂surfμ)) +
      (4*Real.pi)⁻¹ * (r*∫ n:Sphere,h (x+r•n.1) ∂surfμ):=by
  rw [freeWave,← deriv_slice_eq_dirD ((contDiff_waveK hg).differentiable (by simp))]
  have hd:= ((hasDerivAt_id r).mul (sphSum_radial_deriv (hg.of_le (by simp)) x r)).const_mul ((4*Real.pi)⁻¹)
  change HasDerivAt (fun t=>waveK g (t,x)) _ r at hd
  rw [hd.deriv]
  simp only [id_eq,one_mul,waveK,sphereSum]
lemma contDiff_slab_slice {W:Type*} [NormGroup W] [NSpace ℝ W]
    {F:ℝ×Vec→ W} {k:ℕ∞ω} {T a:ℝ}
    (hF:CDOn ℝ k F (Icc 0 T ×ˢ (univ:Set Vec))) (ha:a∈Icc 0 T) :
    CD ℝ k (fun y=>F (a,y)):=by
  apply contDiffOn_univ.mp
  exact hF.comp (contDiff_const.prodMk contDiff_id).contDiffOn (fun y _=>⟨ha,mem_univ y⟩)
def spaceDer (f:ℝ×Vec→ Vec) (z:ℝ×Vec):Vec →L[ℝ] Vec :=
  fderiv ℝ (fun x=>f (z.1,x)) z.2
lemma hasFDerivAt_time_slice {f:ℝ×Vec→ Vec} {T:ℝ}
    (hf:CDOn ℝ 1 f (Icc 0 T ×ˢ (univ:Set Vec))) {t:ℝ} (ht:t∈Icc 0 T) (x:Vec) :
    HasFDerivAt (fun y=>f (t,y))
      ((fderivWithin ℝ f (Icc 0 T ×ˢ (univ:Set Vec)) (t,x)).comp (ContinuousLinearMap.inr ℝ ℝ Vec)) x:=by
  have hh:= (hf.differentiableOn (by norm_num) (t,x) ⟨ht,mem_univ x⟩).hasFDerivWithinAt
  exact hh.comp_hasFDerivAt x ((fdConst t x).prodMk (fdId x))
    (Filter.Eventually.of_forall (fun _=>⟨ht,mem_univ _⟩))
lemma contDiffOn_spaceDer {f:ℝ×Vec→ Vec} {T:ℝ} (hT:0 < T)
    (hf:CDOn ℝ 2 f (Icc 0 T ×ˢ (univ:Set Vec))) :
    CDOn ℝ 1 (spaceDer f) (Icc 0 T ×ˢ (univ:Set Vec)):=by
  have hu:UniqueDiffOn ℝ (Icc 0 T ×ˢ (univ:Set Vec)) :=
    (uniqueDiffOn_Icc hT).prod uniqueDiffOn_univ
  have hh:= (hf.fderivWithin hu (m:= 1) (by norm_num)).clm_comp
    (contDiffOn_const (c:= ContinuousLinearMap.inr ℝ ℝ Vec))
  apply hh.congr
  intro z hz
  exact (hasFDerivAt_time_slice (hf.of_le (by norm_num)) hz.1 z.2).fderiv
lemma spPartial_spaceDer {F:Field} {T a:ℝ}
    (hF:CDOn ℝ 1 F (Icc 0 T ×ˢ (univ:Set Vec))) (ha:a∈Icc 0 T)
    (y:Vec) (i j:Fin 3) :
    spPartial (fun z=>F (a,z) i) y j = spaceDer F (a,y) (basis j) i:=by
  have h:= hasFDerivAt_time_slice hF ha y
  have hi:= (PiLp.proj 2 (𝕜:=ℝ) (fun _:Fin 3=>ℝ) i).hasFDerivAt.comp y h
  change HasFDerivAt (fun z=>F (a,z) i) _ y at hi
  rw [spPartial,hi.fderiv,spaceDer,h.fderiv]
  rfl
lemma contOn_slab_curl {F:Field} {T:ℝ} (hT:0<T)
    (hF:CDOn ℝ 2 F (Icc 0 T ×ˢ (univ:Set Vec))) :
    ContOn (fun p:ℝ×Vec=>curl (fun y=>F (p.1,y)) p.2)
      (Icc 0 T ×ˢ (univ:Set Vec)):=by
  have hc:= (contDiffOn_spaceDer hT hF).continuousOn
  have hh (i j:Fin 3):ContOn
      (fun p:ℝ×Vec=>spPartial (fun y=>F (p.1,y) i) p.2 j)
      (Icc 0 T ×ˢ (univ:Set Vec)):=by
    have ht:= (PiLp.proj 2 (𝕜:=ℝ) (fun _:Fin 3=>ℝ) i).continuous.comp_continuousOn
      (hc.clm_apply (continuousOn_const (c:=basis j)))
    apply ht.congr
    intro p hp
    exact spPartial_spaceDer (hF.of_le (by decide)) hp.1 p.2 i j
  apply (PiLp.continuous_toLp 2 _).comp_continuousOn
  apply continuousOn_pi.mpr
  intro i
  fin_cases i <;> exact (hh _ _).sub (hh _ _)
lemma contOn_freeWave_slab {F:Field} {H:ℝ×Vec→ ℝ} {T:ℝ} (hT:0<T)
    (hF:CDOn ℝ ∞ F (Icc 0 T ×ˢ (univ:Set Vec)))
    (hH:ContOn H (Icc 0 T ×ˢ (univ:Set Vec))) (x:Vec) (i:Fin 3) :
    ContOn (fun a:ℝ=>freeWave (fun y=>F (a,y) i) (fun y=>H (a,y)) (T-a,x))
      (Icc 0 T):=by
  let S:Set (ℝ×Vec):= Icc 0 T ×ˢ sphere (0:Vec) 1
  let A:ℝ×Vec→ ℝ×Vec:= fun p=>(p.1,x+(T-p.1)•p.2)
  have hA:Cont A:= continuous_fst.prodMk
    (continuous_const.add ((continuous_const.sub cFst).smul cSnd))
  have hmap:MapsTo A S (Icc 0 T ×ˢ (univ:Set Vec)):= fun p hp=>⟨hp.1,mem_univ _⟩
  have hval:ContOn (fun p:ℝ×Vec=>F (p.1,x+(T-p.1)•p.2) i) S :=
    (PiLp.proj 2 (𝕜:=ℝ) (fun _:Fin 3=>ℝ) i).continuous.comp_continuousOn
      (hF.continuousOn.comp hA.continuousOn hmap)
  have hder:ContOn (fun p:ℝ×Vec=>spaceDer F (p.1,x+(T-p.1)•p.2) p.2 i) S :=
    (PiLp.proj 2 (𝕜:=ℝ) (fun _:Fin 3=>ℝ) i).continuous.comp_continuousOn
      (((contDiffOn_spaceDer hT (hF.of_le (by decide))).continuousOn.comp hA.continuousOn hmap).clm_apply
        continuous_snd.continuousOn)
  have hH':= hH.comp hA.continuousOn hmap
  have hv:= contOn_intg_sph hval
  have hd:= contOn_intg_sph hder
  have hh:= contOn_intg_sph hH'
  have he:= (hv.add (((continuousOn_const (c:=T)).sub continuousOn_id).mul hd)).const_mul ((4*Real.pi)⁻¹)
  have he':= he.add ((((continuousOn_const (c:=T)).sub continuousOn_id).mul hh).const_mul ((4*Real.pi)⁻¹))
  apply he'.congr
  intro a ha
  have hf:= contDiff_comp (contDiff_slab_slice hF ha) i
  dsimp only [A,Pi.add_apply,Pi.mul_apply,Pi.sub_apply,id_eq,Function.comp_apply]
  rw [freeWave_sph hf]
  congr 2
  congr 1
  congr 1
  apply integral_congr_ae
  filter_upwards [] with n
  have h:= hasFDerivAt_time_slice (hF.of_le (by decide)) ha (x+(T-a)•n.1)
  have hi:= (PiLp.proj 2 (𝕜:=ℝ) (fun _:Fin 3=>ℝ) i).hasFDerivAt.comp _ h
  change HasFDerivAt (fun y=>F (a,y) i) _ (x+(T-a)•n.1) at hi
  rw [hi.fderiv,spaceDer,h.fderiv]
  rfl
lemma coneBdry_rad {T a:ℝ} (hT:0<T) (ha:a∈Icc 0 (T/2)) {n:Vec}
    (hn:n∈sphere (0:Vec) 1) (x:Vec):coneRadius x (x+(T-a)•n)=T-a:=by
  rw [crad_add,normSmul,Real.norm_of_nonneg (by linarith [ha.2]),
    show ‖n‖=1 by simpa only [mem_sphere,dist_zero_right] using hn,mul_one]
lemma coneBdry_ne {T a:ℝ} (hT:0<T) (ha:a∈Icc 0 (T/2)) {n:Vec}
    (hn:n∈sphere (0:Vec) 1) (x:Vec):x≠x+(T-a)•n:=by
  intro he
  have hh:= coneBdry_rad hT ha hn x
  rw [← he,coneRadius,sub_self,norm_zero] at hh
  linarith [ha.2]
lemma contOn_wt_cone_bdry {W:Type*}
    [NormGroup W] [NSpace ℝ W] [CompleteSpace W]
    {s:Solution} (hf:CDOn ℝ 1 s.f partHalfSpace) (hc:CptOnFinHors s)
    {T:ℝ} (hT:0<T) (x:Vec) {w:Phase→ W}
    (hw:∀ z:Phase,x≠z.1→ ContinuousAt w z) :
    ContOn (fun p:ℝ×Vec=>∫ v:Vec,s.f (p.1,x+(T-p.1)•p.2,v) •
      w (x+(T-p.1)•p.2,v)) (Icc 0 (T/2) ×ˢ sphere (0:Vec) 1):=by
  obtain ⟨K,hK,hz⟩:= hc T hT.le
  let S:Set (ℝ×Vec):= Icc 0 (T/2) ×ˢ sphere (0:Vec) 1
  have harg:Cont (fun p:(ℝ×Vec)×Vec=>(p.1.1,x+(T-p.1.1)•p.1.2,p.2)) :=
    continuous_fst.fst.prodMk ((continuous_const.add
      ((continuous_const.sub continuous_fst.fst).smul continuous_fst.snd)).prodMk cSnd)
  have hcf:= hf.continuousOn.comp harg.continuousOn (show MapsTo _ (S ×ˢ univ) partHalfSpace from
    fun p hp=>hp.1.1.1)
  have hwc:ContOn (fun p:(ℝ×Vec)×Vec=>w (x+(T-p.1.1)•p.1.2,p.2)) (S ×ˢ univ):=by
    intro p hp
    exact ((hw _ (coneBdry_ne hT hp.1.1 hp.1.2 x)).comp
      (harg.snd.continuousAt)).continuousWithinAt
  apply contOn_intg_unif_supp (hK.image cSnd) (hcf.smul hwc)
  intro p hp v hv
  have ht:p.1∈Icc 0 T:= ⟨hp.1.1,by linarith [hp.1.2]⟩
  have hfz:s.f (p.1,x+(T-p.1)•p.2,v)=0:=by
    by_contra hne
    exact hv ⟨(x+(T-p.1)•p.2,v),hz _ ht (subset_tsupport _ hne),rfl⟩
  change s.f (p.1,x+(T-p.1)•p.2,v)•w (x+(T-p.1)•p.2,v)=0
  rw [hfz,zero_smul]
lemma contOn_elec_flux_bdry {s:Solution}
    (hf:CDOn ℝ 1 s.f partHalfSpace) (hc:CptOnFinHors s)
    {T:ℝ} (hT:0<T) (x:Vec) (i:Fin 3) :
    ContOn (fun p:ℝ×Vec=>retElecFlux s T x i (x+(T-p.1)•p.2))
      (Icc 0 (T/2) ×ˢ sphere (0:Vec) 1):=by
  have hw (z:Phase) (hz:x≠z.1):ContinuousAt (fun z:Phase=>retardedG x z i•velocity z.2) z :=
    ((PiLp.proj 2 (𝕜:=ℝ) (fun _:Fin 3=>ℝ) i).continuous.continuousAt.comp
      (contDiffAt_retG (k:=1) hz).continuousAt).smul
      ((contDiff_vel (k:=1)).continuous.comp cSnd).continuousAt
  apply (contOn_wt_cone_bdry hf hc hT x hw).congr
  intro p hp
  unfold retElecFlux retDens
  dsimp only
  rw [coneBdry_rad hT hp.1 hp.2 x,sub_sub_cancel]
  congr 1
  funext v
  simp only [smul_smul]
lemma contOn_mag_flux_bdry {s:Solution}
    (hf:CDOn ℝ 1 s.f partHalfSpace) (hc:CptOnFinHors s)
    {T:ℝ} (hT:0<T) (x:Vec) (i:Fin 3) :
    ContOn (fun p:ℝ×Vec=>retMagFlux s T x i (x+(T-p.1)•p.2))
      (Icc 0 (T/2) ×ˢ sphere (0:Vec) 1):=by
  have hw (z:Phase) (hz:x≠z.1):ContinuousAt (fun z:Phase=>retardedH x z i•velocity z.2) z :=
    ((PiLp.proj 2 (𝕜:=ℝ) (fun _:Fin 3=>ℝ) i).continuous.continuousAt.comp
      (contDiffAt_retH (k:=1) hz).continuousAt).smul
      ((contDiff_vel (k:=1)).continuous.comp cSnd).continuousAt
  apply (contOn_wt_cone_bdry hf hc hT x hw).congr
  intro p hp
  unfold retMagFlux retDens
  dsimp only
  rw [coneBdry_rad hT hp.1 hp.2 x,sub_sub_cancel]
  congr 1
  funext v
  simp only [smul_smul]
end RVM
end
end OAI
end
section
namespace OAI
section
section
namespace RVM
def VlasovOn (f:Particle) (E B:Field) (T:ℝ):Prop :=
  ∀ t∈Ioo 0 T,∀ x v,
    deriv (fun r=>f (r,x,v)) t +
      (∑ i:Fin 3,velocity v i * spPartial (fun y=>f (t,y,v)) x i) +
      (∑ i:Fin 3,(E (t,x)+cross (velocity v) (B (t,x))) i *
        spPartial (fun w=>f (t,x,w)) v i) = 0
end RVM
end
end
end OAI
end
section
namespace OAI
section
section
namespace RVM
lemma tendsto_right_of_contOn_Icc {W:Type*} [TopologicalSpace W]
    {F:ℝ→ W} {R:ℝ} (hR:0<R) (hF:ContOn F (Icc 0 R)) :
    Tendsto F (𝓝[>] (0:ℝ)) (𝓝 (F 0)):=by
  apply (hF 0 ⟨le_rfl,hR.le⟩).mono_left
  apply le_inf nhdsWithin_le_nhds
  apply Filter.le_principal_iff.mpr
  filter_upwards [Ioo_mem_nhdsGT hR] with a ha
  exact ⟨ha.1.le,ha.2.le⟩
lemma RegPart.rho_cont_slab {f:Particle} (hf:RegPart f)
    {T:ℝ} (hT:0≤T):ContOn (fun p:ℝ×Vec=>rho (fun z=>f (p.1,z)) p.2)
      (Icc 0 T ×ˢ (univ:Set Vec)):=by
  have h:= hf.mom_cont_slab (w:=fun _=>(1:ℝ)) cConst hT
  change ContOn (fun p:ℝ×Vec=>∫ v,f (p.1,p.2,v)•(1:ℝ)) _ at h
  simpa only [rho,smulMul,mul_one] using h
lemma RegPart.curr_cont_slab {f:Particle} (hf:RegPart f)
    {T:ℝ} (hT:0≤T):ContOn (fun p:ℝ×Vec=>current (fun z=>f (p.1,z)) p.2)
      (Icc 0 T ×ˢ (univ:Set Vec)) :=
  hf.mom_cont_slab (contDiff_vel (k:=1)).continuous hT
lemma contOn_cone_bdry_comp {W:Type*} [TopologicalSpace W] {H:ℝ×Vec→ W}
    {T:ℝ} (hT:0<T) (hH:ContOn H (Icc 0 T ×ˢ (univ:Set Vec))) (x:Vec) :
    ContOn (fun p:ℝ×Vec=>H (p.1,x+(T-p.1)•p.2))
      (Icc 0 (T/2) ×ˢ sphere (0:Vec) 1):=by
  apply hH.comp (continuous_fst.prodMk
    (continuous_const.add ((continuous_const.sub cFst).smul cSnd))).continuousOn
  intro p hp
  exact ⟨⟨hp.1.1,by linarith [hp.1.2]⟩,mem_univ _⟩
end RVM
end
end
end OAI
end
section
namespace OAI
section
namespace RVM
lemma cross_sub_left (a b c:Vec):cross (a-b) c = cross a c-cross b c:=by
  ext i
  fin_cases i <;> simp [cross] <;> ring
end RVM
end
end OAI
end
section
namespace OAI
section
namespace RVM
lemma cross_add_right (a b c:Vec):cross a (b+c)=cross a b+cross a c :=
  (crossCLM a).map_add b c
def datumBdrySol (d:Datum):Solution :=
  ⟨fun p=>d.f₀ p.2,fun p=>d.E₀ p.2,fun p=>d.B₀ p.2⟩
end RVM
end
end OAI
end
section
namespace OAI
section
namespace RVM
def upperTimeCut (τ H t:ℝ):ℝ:= posTimeCut (2*(H-τ)) (H-t)
lemma contDiff_upperTimeCut (τ H:ℝ):CD ℝ ∞ (upperTimeCut τ H) :=
  (contDiff_posTimeCut _).comp (contDiff_const.sub contDiff_id)
lemma upperTimeCut_one {τ H t:ℝ} (hτ:τ < H) (ht:t≤ τ) :
    upperTimeCut τ H t = 1:=by
  apply posTimeCut_one (by linarith)
  linarith
lemma upperTimeCut_zero {τ H t:ℝ} (hτ:τ < H) (ht:(τ+H)/2≤ t) :
    upperTimeCut τ H t = 0:=by
  apply posTimeCut_zero (by linarith)
  linarith
section Generic
variable {X W:Type*} [NormGroup X] [NSpace ℝ X]
  [NormGroup W] [NSpace ℝ W]
def upperTimeExtend (τ H:ℝ) (F:ℝ×X→ W) (p:ℝ×X):W :=
  upperTimeCut τ H p.1•F p
omit [NormGroup X] [NSpace ℝ X] in
lemma upperTimeExtend_eq {τ H t:ℝ} (hτ:τ < H) (ht:t≤ τ)
    (F:ℝ×X→ W) (x:X):upperTimeExtend τ H F (t,x)=F (t,x):=by
  simp only [upperTimeExtend,upperTimeCut_one hτ ht,one_smul]
omit [NSpace ℝ X] in
lemma upperTimeExtend_eventually_zero {τ H:ℝ} (hτ:τ < H)
    (F:ℝ×X→ W) {p:ℝ×X} (hp:(τ+H)/2 < p.1) :
    upperTimeExtend τ H F =ᶠ[𝓝 p] (fun _=>0):=by
  filter_upwards [(isOpen_lt cConst cFst).mem_nhds hp] with q hq
  simp only [upperTimeExtend,upperTimeCut_zero hτ hq.le,zero_smul]
lemma contDiffOn_upperTimeExtend {τ H:ℝ} (hτ:τ < H) {F:ℝ×X→ W}
    (hF:CDOn ℝ ∞ F {p | p.1∈Icc 0 H}) :
    CDOn ℝ ∞ (upperTimeExtend τ H F) {p | 0≤ p.1}:=by
  intro p hp
  by_cases hpt:p.1 < H
  · have hlocal:{q:ℝ×X | q.1∈Icc 0 H}∈𝓝[{q | 0≤ q.1}] p:=by
      filter_upwards [mem_nhdsWithin_of_mem_nhds
        ((isOpen_lt cFst cConst).mem_nhds hpt),
        self_mem_nhdsWithin] with q hq hq0
      exact ⟨hq0,hq.le⟩
    exact (((contDiff_upperTimeCut τ H).comp cdFst).contDiffAt.contDiffWithinAt).smul
      ((hF p ⟨hp,hpt.le⟩).mono_of_mem_nhdsWithin hlocal)
  · exact (contDiffAt_const.congr_of_eventuallyEq
      (upperTimeExtend_eventually_zero hτ F (show (τ+H)/2 < p.1 by linarith))).contDiffWithinAt
omit [NormGroup X] [NSpace ℝ X] in
lemma derivWithin_upperTimeExtend {τ H t:ℝ} (hτ:τ < H) (ht:t < τ)
    (F:ℝ×X→ W) (x:X) (S:Set ℝ) :
    derivWithin (fun r=>upperTimeExtend τ H F (r,x)) S t =
      derivWithin (fun r=>F (r,x)) S t:=by
  have he:(fun r=>upperTimeExtend τ H F (r,x)) =ᶠ[𝓝 t] (fun r=>F (r,x)):=by
    filter_upwards [Iio_mem_nhds ht] with r hr
    exact upperTimeExtend_eq hτ hr.le F x
  exact he.filter_mono nhdsWithin_le_nhds |>.derivWithin_eq (upperTimeExtend_eq hτ ht.le F x)
end Generic
end RVM
end
end OAI
end
section
namespace OAI
section
namespace RVM
lemma intg_ball_polar_flip {W:Type*} [NormGroup W] [NSpace ℝ W]
    {g:Vec→W} {R:ℝ} (hg:IntegrableOn g (ball (0:Vec) R)) :
    (∫z in ball (0:Vec) R,g z)=
      ∫n:Sphere,∫r in Ioo (0:ℝ) R,r^2•g (-(r•n.1)) ∂volume ∂surfμ:=by
  classical
  let H:= (ball (0:Vec) R).indicator g
  have hi:Integrable H:= (integrable_indicator_iff measurableSet_ball).mpr hg
  rw [←integral_indicator measurableSet_ball]
  change (∫z,H z)=_
  rw [←integral_neg_eq_self H volume,intg_polar hi.comp_neg]
  apply integral_congr_ae
  exact ae_of_all _ (fun n=>by
    dsimp only
    have he:∀r∈Ioi (0:ℝ),r^2•H (-(r•n.1))=
        (Iio R).indicator (fun r=>r^2•g (-(r•n.1))) r:=by
      intro r hr
      have hnorm:‖-(r•n.1)‖=r:=by
        rw [norm_neg,normSmul,Real.norm_eq_abs,abs_of_pos hr,sph_norm,mul_one]
      by_cases h:r<R
      · rw [show H (-(r•n.1))=g (-(r•n.1)) from indicator_of_mem
          (show -(r•n.1)∈ball (0:Vec) R by simpa only [mem_ball_zero_iff,hnorm] using h) g,
          indicator_of_mem (show r∈Iio R from h)]
      · rw [show H (-(r•n.1))=0 from indicator_of_notMem
          (show -(r•n.1)∉ball (0:Vec) R by simpa only [mem_ball_zero_iff,hnorm] using h) g,
          smul_zero,indicator_of_notMem (show r∉Iio R from h)]
    rw [setIntegral_congr_fun measurableSet_Ioi he,setIntegral_indicator measurableSet_Iio]
    rfl)
end RVM
end
end OAI
end
section
namespace OAI
section
namespace RVM
variable {U V W Z:Type*} [NormGroup U] [NSpace ℝ U]
  [NormGroup V] [NSpace ℝ V] [NormGroup W] [NSpace ℝ W]
  [NormGroup Z] [NSpace ℝ Z]
lemma norm_iteratedFDeriv_precomp_contraction (f:V→ W) (hf:CD ℝ ∞ f)
    (L:U →L[ℝ] V) (hL:‖L‖≤ 1) (n:ℕ) (x:U) :
    ‖iterD ℝ n (f ∘ L) x‖≤ ‖iterD ℝ n f (L x)‖:=by
  rw [L.iteratedFDeriv_comp_right hf x (by exact_mod_cast le_top)]
  exact ((iterD ℝ n f (L x)).norm_compContinuousLinearMap_le _).trans (by
    simp only [Finset.prod_const,Finset.card_univ,Fintype.card_fin]
    exact (mulLeft (pow_le_one₀ (norm0 _) hL) (norm0 _)).trans_eq (mul_one _))
end RVM
end
end OAI
end
section
namespace OAI
section
namespace RVM
universe u v
section SpatialDerivatives
variable {A E W:Type*} [NormGroup A] [NSpace ℝ A]
  [NormGroup E] [NSpace ℝ E] [NormGroup W] [NSpace ℝ W]
lemma contDiff_iteratedFDeriv_slice {F:A×E→ W} (hF:CD ℝ ∞ F) (n:ℕ) :
    CD ℝ ∞ (fun p:A×E=>iterD ℝ n (fun x=>F (p.1,x)) p.2):=by
  induction n with
  | zero=>
    exact (continuousMultilinearCurryFin0 ℝ E W).symm.contDiff.comp hF
  | succ n ih=>
    let G:A×E→ (E [×n]→L[ℝ] W):= fun p=>iterD ℝ n (fun x=>F (p.1,x)) p.2
    change CD ℝ ∞ G at ih
    have he (p:A×E):fderiv ℝ (fun x=>G (p.1,x)) p.2 =
        (fderiv ℝ G p).comp (ContinuousLinearMap.inr ℝ A E):=by
      have hin:HasFDerivAt (fun x:E=>(p.1,x)) (ContinuousLinearMap.inr ℝ A E) p.2:=by
        convert (fdConst p.1 p.2).prodMk (fdId p.2) using 1 <;> rfl
      exact ((ih.differentiable (by simp) p).hasFDerivAt.comp p.2 hin).fderiv
    simp only [iteratedFDeriv_succ_eq_comp_left,Function.comp_apply]
    change CD ℝ ∞ (fun p:A×E=>
      (continuousMultilinearCurryLeftEquiv ℝ (fun _:Fin (n+1)=>E) W).symm (fderiv ℝ (fun x=>G (p.1,x)) p.2))
    simp_rw [he]
    exact (continuousMultilinearCurryLeftEquiv ℝ (fun _:Fin (n+1)=>E) W).symm.contDiff.comp
      ((ih.fderiv_right (m:=∞) (by simp)).clm_comp cdConst)
end SpatialDerivatives
section CompactFamily
variable {α:Type v} {E:Type u} [TopologicalSpace α]
  [NormGroup E] [NSpace ℝ E]
variable {W:Type u} [NormGroup W] [NSpace ℝ W]
def SmthCptFam (F:α→ E→ W):Prop :=
  (∀ a,CD ℝ ∞ (F a)) ∧ ∀ n:ℕ,
    Cont (fun p:E×α=>iterD ℝ n (F p.2) p.1)
lemma SmthCptFam.ofJoint {A:Type*} [NormGroup A] [NSpace ℝ A]
    {G:A×E→ W} (hG:CD ℝ ∞ G) {ι:α→ A} (hι:Cont ι) :
    SmthCptFam (fun a x=>G (ι a,x)):=by
  refine ⟨fun a=>hG.comp (contDiff_const.prodMk contDiff_id),fun n=>?_⟩
  exact (contDiff_iteratedFDeriv_slice hG n).continuous.comp
    ((hι.comp cSnd).prodMk cFst)
lemma SmthCptFam.continuous {F:α→ E→ W} (hF:SmthCptFam F) :
    Cont (fun p:E×α=>F p.2 p.1):=by
  have h:= (continuousMultilinearCurryFin0 ℝ E W).continuous.comp (hF.2 0)
  simpa only [iteratedFDeriv_zero_eq_comp,Function.comp_def,LinearIsometryEquiv.apply_symm_apply] using h
lemma SmthCptFam.derivFam {F:α→ E→ W} (hF:SmthCptFam F) :
    SmthCptFam (fun a=>fderiv ℝ (F a)):=by
  refine ⟨fun a=>(hF.1 a).fderiv_right (m:=∞) (by simp),fun n=>?_⟩
  have he (p:E×α):iterD ℝ n (fderiv ℝ (F p.2)) p.1 =
      continuousMultilinearCurryRightEquiv' ℝ n E W (iterD ℝ (n+1) (F p.2) p.1):=by
    rw [iteratedFDeriv_succ_eq_comp_right,Function.comp_apply,LinearIsometryEquiv.apply_symm_apply]
  simp_rw [he]
  exact (continuousMultilinearCurryRightEquiv' ℝ n E W).continuous.comp (hF.2 (n+1))
variable [MeasurableSpace α] [BorelSpace α] [CompactSpace α] [SecondCountableTopology α]
  [ProperSpace E] [CompleteSpace W]
omit [CompleteSpace W] in
lemma hasFDerivAt_intg_smthFam (μ:Measure α) [IsFiniteMeasure μ]
    {F:α→ E→ W} (hF:SmthCptFam F) (x:E) :
    HasFDerivAt (fun y=>∫ a,F a y ∂μ) (∫ a,fderiv ℝ (F a) x ∂μ) x:=by
  have hD:= hF.derivFam.continuous
  obtain ⟨C,hC⟩:= ((isCompact_closedBall x 1).prod isCompact_univ).image hD |>.isBounded |>.exists_norm_le
  apply hasFDerivAt_integral_of_dominated_of_fderiv_le
    (s:=closedBall x 1) (bound:=fun _=>C) (F':=fun y a=>fderiv ℝ (F a) y)
    (closedBall_mem_nhds x (by norm_num))
  · exact Eventually.of_forall (fun y=>(hF.continuous.comp
      (continuous_const.prodMk cId)).aestronglyMeasurable)
  · exact (hF.continuous.comp (continuous_const.prodMk cId)).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  · exact (hD.comp (continuous_const.prodMk cId)).aestronglyMeasurable
  · exact ae_of_all _ (fun a y hy=>hC _ ⟨(y,a),⟨hy,mem_univ a⟩,rfl⟩)
  · exact integrable_const _
  · exact ae_of_all _ (fun a y _=>((hF.1 a).differentiable (by simp) y).hasFDerivAt)
lemma contDiff_intg_smthFam_nat (μ:Measure α) [IsFiniteMeasure μ] (n:ℕ) :
    ∀ {W:Type u} [NormGroup W] [NSpace ℝ W] [CompleteSpace W]
      {F:α→ E→ W},SmthCptFam F→ CD ℝ n (fun x=>∫ a,F a x ∂μ):=by
  induction n with
  | zero=>
    intro W _ _ _ F hF
    apply contDiff_zero.mpr
    apply continuousOn_univ.mp
    apply continuousOn_integral_of_compact_support (k:=univ) isCompact_univ hF.continuous.continuousOn
    intro x a _ ha
    exact (ha (mem_univ a)).elim
  | succ n ih=>
    intro W _ _ _ F hF
    rw [show (↑(n+1):ℕ∞ω) = ↑n+1 by simp,contDiff_succ_iff_fderiv]
    refine ⟨fun x=>(hasFDerivAt_intg_smthFam μ hF x).differentiableAt,by simp,?_⟩
    have he:fderiv ℝ (fun x=>∫ a,F a x ∂μ) = (fun x=>∫ a,fderiv ℝ (F a) x ∂μ):=by
      funext x
      exact (hasFDerivAt_intg_smthFam μ hF x).fderiv
    rw [he]
    exact ih hF.derivFam
lemma contDiff_intg_smthFam (μ:Measure α) [IsFiniteMeasure μ]
    {F:α→ E→ W} (hF:SmthCptFam F):CD ℝ ∞ (fun x=>∫ a,F a x ∂μ):=by
  rw [contDiff_infty]
  exact fun n=>contDiff_intg_smthFam_nat μ n hF
lemma norm_iteratedFDeriv_intg_le (μ:Measure α) [IsFiniteMeasure μ] (n:ℕ) :
    ∀ {W:Type u} [NormGroup W] [NSpace ℝ W] [CompleteSpace W]
      {F:α→ E→ W},SmthCptFam F→ ∀ x,
      ‖iterD ℝ n (fun y=>∫ a,F a y ∂μ) x‖ ≤
        ∫ a,‖iterD ℝ n (F a) x‖ ∂μ:=by
  induction n with
  | zero=>
    intro W _ _ _ F hF x
    simpa only [norm_iteratedFDeriv_zero] using norm_integral_le_integral_norm (fun a=>F a x)
  | succ n ih=>
    intro W _ _ _ F hF x
    rw [← norm_iteratedFDeriv_fderiv]
    have he:fderiv ℝ (fun y=>∫ a,F a y ∂μ) = (fun y=>∫ a,fderiv ℝ (F a) y ∂μ):=by
      funext y
      exact (hasFDerivAt_intg_smthFam μ hF y).fderiv
    rw [he]
    simpa only [norm_iteratedFDeriv_fderiv] using ih hF.derivFam x
end CompactFamily
variable {E W:Type u} [NormGroup E] [NSpace ℝ E] [ProperSpace E]
  [NormGroup W] [NSpace ℝ W] [CompleteSpace W]
end RVM
end
end OAI
end
section
namespace OAI
section
namespace RVM
lemma datum_vel_supp {f:Phase→ ℝ} (hc:CptSupp f) :
    ∃ K:Set Vec,IsCompact K ∧ ∀ y v,v∉K→ f (y,v)=0:=by
  refine ⟨Prod.snd '' tsupport f,hc.image cSnd,?_⟩
  intro y v hv
  by_contra h
  exact hv ⟨(y,v),subset_tsupport _ h,rfl⟩
def datumElecFluxKer (i:Fin 3) (p:Vec×Vec):Vec :=
  ((1-dot p.1 (velocity p.2))⁻¹*(p.1 i-velocity p.2 i))•velocity p.2
def datumMagFluxKer (i:Fin 3) (p:Vec×Vec):Vec :=
  ((1-dot p.1 (velocity p.2))⁻¹*cross p.1 (p.1-velocity p.2) i)•velocity p.2
lemma contOn_datumElecFluxKer (i:Fin 3) :
    ContOn (datumElecFluxKer i) (sphere (0:Vec) 1 ×ˢ univ):=by
  have hu:Cont (fun p:Vec×Vec=>velocity p.2) :=
    (contDiff_vel (k:=1)).continuous.comp cSnd
  have hd:Cont (fun p:Vec×Vec=>1-dot p.1 (velocity p.2)):= continuous_const.sub ((contDiff_dot_pair (k:=1)).continuous.comp
    (continuous_fst.prodMk hu))
  have hdi:ContOn (fun p:Vec×Vec=>(1-dot p.1 (velocity p.2))⁻¹)
      (sphere (0:Vec) 1 ×ˢ univ):= hd.continuousOn.inv₀ (by
    intro p hp
    exact (cone_denom_pos p.2 p.1 (by simpa only [mem_sphere,dist_zero_right] using hp.1)).ne')
  exact (hdi.mul (((PiLp.proj 2 (𝕜:=ℝ) (fun _:Fin 3=>ℝ) i).continuous.comp cFst).sub
    ((PiLp.proj 2 (𝕜:=ℝ) (fun _:Fin 3=>ℝ) i).continuous.comp hu)).continuousOn).smul hu.continuousOn
lemma contOn_datumMagFluxKer (i:Fin 3) :
    ContOn (datumMagFluxKer i) (sphere (0:Vec) 1 ×ˢ univ):=by
  have hu:Cont (fun p:Vec×Vec=>velocity p.2) :=
    (contDiff_vel (k:=1)).continuous.comp cSnd
  have hd:Cont (fun p:Vec×Vec=>1-dot p.1 (velocity p.2)):= continuous_const.sub ((contDiff_dot_pair (k:=1)).continuous.comp
    (continuous_fst.prodMk hu))
  have hdi:ContOn (fun p:Vec×Vec=>(1-dot p.1 (velocity p.2))⁻¹)
      (sphere (0:Vec) 1 ×ˢ univ):= hd.continuousOn.inv₀ (by
    intro p hp
    exact (cone_denom_pos p.2 p.1 (by simpa only [mem_sphere,dist_zero_right] using hp.1)).ne')
  have hc:= (contDiff_cross (k:=1)).continuous.comp
    (continuous_fst.prodMk (continuous_fst.sub hu))
  exact (hdi.mul ((PiLp.proj 2 (𝕜:=ℝ) (fun _:Fin 3=>ℝ) i).continuous.comp hc).continuousOn).smul hu.continuousOn
lemma datumElecFlux_eq (d:Datum) (t:ℝ) (x y:Vec) (i:Fin 3) :
    retElecFlux (datumBdrySol d) t x i y =
      (coneRadius x y)⁻¹•∫ v:Vec,d.f₀ (y,v)•datumElecFluxKer i (coneDir x y,v):=by
  unfold retElecFlux
  rw [← integral_smul]
  apply integral_congr_ae
  filter_upwards [] with v
  simp only [retDens,datumBdrySol,retardedG,eulerianG,
    PiLp.smul_apply,PiLp.sub_apply,smulMul,datumElecFluxKer,mul_inv_rev,smul_smul]
  congr 1
  ring
lemma datumMagFlux_eq (d:Datum) (t:ℝ) (x y:Vec) (i:Fin 3) :
    retMagFlux (datumBdrySol d) t x i y =
      (coneRadius x y)⁻¹•∫ v:Vec,d.f₀ (y,v)•datumMagFluxKer i (coneDir x y,v):=by
  unfold retMagFlux
  rw [← integral_smul]
  apply integral_congr_ae
  filter_upwards [] with v
  simp only [retDens,datumBdrySol,retardedH,retardedG,eulerianG,
    cross_smul_right,PiLp.smul_apply,smulMul,datumMagFluxKer,mul_inv_rev,smul_smul]
  congr 1
  ring
end RVM
end
end OAI
end
section
namespace OAI
section
namespace RVM
lemma norm_coordinate_le (v:Vec) (i:Fin 3):|v i|≤‖v‖:=by
  exact (PiLp.norm_apply_le v i)
lemma norm_le_three_of_coordinate_bound {v:Vec} {C:ℝ} (hC:0≤C)
    (h:∀ i:Fin 3,|v i|≤C):‖v‖≤3*C:=by
  have hsq (i:Fin 3):(v i)^2≤C^2:= sq_le_sq.mpr (by simpa only [abs_of_nonneg hC] using h i)
  have hnorm:= dot_self v
  simp only [dot,Fin.sum_univ_succ,Fin.sum_univ_zero,add_zero] at hnorm
  change v 0*v 0+(v 1*v 1+v 2*v 2)=‖v‖^2 at hnorm
  nlinarith [hsq 0,hsq 1,hsq 2,norm0 v]
end RVM
end
end OAI
end
section
namespace OAI
section
namespace RVM
lemma coordinate_fderiv_apply {F:Vec→ Vec} (hF:Differentiable ℝ F)
    (x v:Vec) (i:Fin 3):fderiv ℝ (fun y=>F y i) x v = (fderiv ℝ F x v) i:=by
  exact congrArg (fun L:Vec →L[ℝ] ℝ=>L v)
    (((PiLp.proj 2 (𝕜:=ℝ) (fun _:Fin 3=>ℝ) i).hasFDerivAt.comp x (hF x).hasFDerivAt).fderiv)
lemma datum_init_elec_flux_normlised (d:Datum) (i:Fin 3)
    {t:ℝ} (ht:0<t) (x:Vec) (n:Sphere) :
    t^2*dot n.1 (retElecFlux (datumBdrySol d) t x i (x+t•n.1))=
      t*dot n.1 (∫ v,d.f₀ (x+t•n.1,v)•datumElecFluxKer i (-n.1,v)):=by
  have hn:‖t•n.1‖=t:=by simp only [normSmul,Real.norm_of_nonneg ht.le,mem_sphere_zero_iff_norm.mp n.2,mul_one]
  rw [datumElecFlux_eq,crad_add,coneDir_add,hn,inv_smul_smul₀ ht.ne',dot_smul_right]
  field_simp
lemma datum_init_mag_flux_normlised (d:Datum) (i:Fin 3)
    {t:ℝ} (ht:0<t) (x:Vec) (n:Sphere) :
    t^2*dot n.1 (retMagFlux (datumBdrySol d) t x i (x+t•n.1))=
      t*dot n.1 (∫ v,d.f₀ (x+t•n.1,v)•datumMagFluxKer i (-n.1,v)):=by
  have hn:‖t•n.1‖=t:=by simp only [normSmul,Real.norm_of_nonneg ht.le,mem_sphere_zero_iff_norm.mp n.2,mul_one]
  rw [datumMagFlux_eq,crad_add,coneDir_add,hn,inv_smul_smul₀ ht.ne',dot_smul_right]
  field_simp
end RVM
end
end OAI
end
section
namespace OAI
section
section
namespace RVM
end RVM
end
end
end OAI
end
section
namespace OAI
section
namespace RVM
section
universe u
variable {E:Type u} [NormGroup E] [NSpace ℝ E] [CompleteSpace E]
end
section
universe u
variable {E:Type u} [NormGroup E] [NSpace ℝ E] [CompleteSpace E]
end
end RVM
end
end OAI
end
section
namespace OAI
section
namespace RVM
lemma smth_cpt_jets_bound {U W:Type*} [NormGroup U] [NSpace ℝ U]
    [NormGroup W] [NSpace ℝ W] {f:U→ W}
    (hf:CD ℝ ∞ f) (hc:CptSupp f) (n:ℕ) :
    ∃ C:ℝ,0≤ C ∧ ∀ i:ℕ,i≤ n→ ∀ x,‖iterD ℝ i f x‖≤ C:=by
  have hb (i:Fin (n+1)):∃ C:ℝ,0≤ C ∧ ∀ x,‖iterD ℝ i f x‖≤ C:=by
    obtain ⟨C,hC⟩:= (hf.continuous_iteratedFDeriv (by exact_mod_cast le_top)).bounded_above_of_compact_support
      (hc.iteratedFDeriv (i:ℕ))
    exact ⟨max C 0,le_max_right _ _,fun x=>(hC x).trans (le_max_left _ _)⟩
  choose C hC hbound using hb
  refine ⟨∑ i,C i,Finset.sum_nonneg (fun i _=>hC i),?_⟩
  intro i hi x
  exact (hbound ⟨i,by omega⟩ x).trans (Finset.single_le_sum (fun j _=>hC j) (Finset.mem_univ _))
lemma norm_iteratedFDeriv_phase_slice {f:Phase→ ℝ} (hf:CD ℝ ∞ f)
    (n:ℕ) (x v:Vec) :
    ‖iterD ℝ n (fun y=>f (y,v)) x‖≤ ‖iterD ℝ n f (x,v)‖:=by
  let g:Phase→ ℝ:= fun z=>f (z+(0,v))
  have hg:CD ℝ ∞ g:= hf.comp (contDiff_id.add cdConst)
  have hh:= norm_iteratedFDeriv_precomp_contraction g hg (ContinuousLinearMap.inl ℝ Vec Vec)
    (by
      apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
      intro w
      simp only [ContinuousLinearMap.inl_apply,Prod.norm_mk,norm_zero,max_eq_left (norm0 w),one_mul]
      exact le_rfl) n x
  simpa only [g,Function.comp_def,ContinuousLinearMap.inl_apply,iteratedFDeriv_comp_add_right,
    Prod.mk_add_mk,add_zero,zero_add] using hh
end RVM
end
end OAI
end
section
namespace OAI
section
namespace RVM
end RVM
end
end OAI
end
section
namespace OAI
section
section
namespace RVM
section
universe u v
lemma SmthCptFam.const_smul {α:Type v} {E W:Type u} [TopologicalSpace α]
    [NormGroup E] [NSpace ℝ E] [NormGroup W] [NSpace ℝ W]
    {F:α→ E→ W} (hF:SmthCptFam F) {c:α→ ℝ} (hc:Cont c) :
    SmthCptFam (fun a x=>c a•F a x):=by
  refine ⟨fun a=>(hF.1 a).const_smul _,fun n=>?_⟩
  have he (p:E×α):iterD ℝ n (fun x=>c p.2•F p.2 x) p.1 =
      c p.2•iterD ℝ n (F p.2) p.1 :=
    iteratedFDeriv_const_smul_apply' ((hF.1 p.2).of_le (by exact_mod_cast le_top)).contDiffAt
  simp_rw [he]
  exact (hc.comp cSnd).smul (hF.2 n)
lemma norm_iteratedFDeriv_add_le {U W:Type*} [NormGroup U] [NSpace ℝ U]
    [NormGroup W] [NSpace ℝ W] {f g:U→ W}
    (hf:CD ℝ ∞ f) (hg:CD ℝ ∞ g) (n:ℕ) (x:U) :
    ‖iterD ℝ n (fun y=>f y+g y) x‖ ≤
      ‖iterD ℝ n f x‖+‖iterD ℝ n g x‖:=by
  change ‖iterD ℝ n (f+g) x‖≤ _
  rw [iteratedFDeriv_add_apply (i:=n) (x:=x) ((hf.of_le (by exact_mod_cast le_top)).contDiffAt)
    ((hg.of_le (by exact_mod_cast le_top)).contDiffAt)]
  exact norm_add_le _ _
lemma norm_iteratedFDeriv_sub_le {U W:Type*} [NormGroup U] [NSpace ℝ U]
    [NormGroup W] [NSpace ℝ W] {f g:U→ W}
    (hf:CD ℝ ∞ f) (hg:CD ℝ ∞ g) (n:ℕ) (x:U) :
    ‖iterD ℝ n (fun y=>f y-g y) x‖ ≤
      ‖iterD ℝ n f x‖+‖iterD ℝ n g x‖:=by
  change ‖iterD ℝ n (f-g) x‖≤ _
  rw [iteratedFDeriv_sub_apply (i:=n) (x:=x) ((hf.of_le (by exact_mod_cast le_top)).contDiffAt)
    ((hg.of_le (by exact_mod_cast le_top)).contDiffAt)]
  exact norm_sub_le _ _
local instance:CompactSpace Sphere:= isCompact_iff_compactSpace.mp (isCompact_sphere _ _)
lemma sph_average_der_bound {W:Type} [NormGroup W] [NSpace ℝ W]
    [CompleteSpace W] {F:Sphere→ Vec→ W} (hF:SmthCptFam F) (n:ℕ) {C:ℝ}
    (hC:∀ a x,‖iterD ℝ n (F a) x‖≤C) (x:Vec) :
    ‖iterD ℝ n (fun y=>(4*Real.pi)⁻¹•∫ a,F a y ∂surfμ) x‖≤ C:=by
  have hI:= contDiff_intg_smthFam surfμ hF
  rw [iteratedFDeriv_const_smul_apply' ((hI.of_le (by exact_mod_cast le_top)).contDiffAt),normSmul,
    Real.norm_of_nonneg (by positivity:0≤(4*Real.pi)⁻¹)]
  have hi:= norm_iteratedFDeriv_intg_le surfμ n hF x
  have hint:Integrable (fun a=>‖iterD ℝ n (F a) x‖) surfμ :=
    ((hF.2 n).comp (continuous_const.prodMk cId)).norm.integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hb:= integral_mono hint (integrable_const C) (fun a=>hC a x)
  simp only [integral_const,smulMul,sph_area] at hb
  exact (mulLeft (hi.trans hb) (by positivity)).trans_eq (by field_simp)
end
section
local instance {α:Type*} [MeasureSpace α] {p:α→ Prop}:MeasureSpace (Subtype p):= Measure.Subtype.measureSpace
def datumWtSph (f:Phase→ ℝ) (H:Vec×Vec→ ℝ) (p:ℝ×Vec):ℝ :=
  (4*Real.pi)⁻¹*(∫ a:Sphere,p.1*(∫ v:Vec,f (p.2+p.1•a.1,v)*H (a.1,v)) ∂surfμ)
end
lemma norm_iteratedFDeriv_coordinate {U:Type*} [NormGroup U] [NSpace ℝ U]
    {F:U→ Vec} (hF:CD ℝ ∞ F) (n:ℕ) (x:U) (i:Fin 3) :
    ‖iterD ℝ n (fun y=>F y i) x‖≤‖iterD ℝ n F x‖:=by
  let L:= PiLp.proj 2 (𝕜:=ℝ) (fun _:Fin 3=>ℝ) i
  have hL:‖L‖≤1:=by
    apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
    intro v
    simpa only [L,PiLp.proj_apply,one_mul,Real.norm_eq_abs] using norm_coordinate_le v i
  have hh:= L.norm_iteratedFDeriv_comp_left (x:=x) hF.contDiffAt (by exact_mod_cast le_top:(n:ℕ∞ω)≤ ↑(⊤:ℕ∞))
  exact hh.trans ((mulRight hL (norm0 _)).trans_eq (one_mul _))
lemma norm_iteratedFDeriv_curl_coordinate {F:Vec→ Vec} (hF:CD ℝ ∞ F)
    (n:ℕ) (x:Vec) (i:Fin 3) :
    ‖iterD ℝ n (fun y=>curl F y i) x‖≤2*‖iterD ℝ (n+1) F x‖:=by
  have he:(fun y=>curl F y i)=(fun y=>(fderiv ℝ F y (basis (curlA i))) (curlB i)-
      (fderiv ℝ F y (basis (curlB i))) (curlA i)):=by
    funext y
    fin_cases i <;> simp [curl,curlA,curlB,spPartial,coordinate_fderiv_apply (hF.differentiable (by simp))]
  have hd:= hF.fderiv_right (m:=∞) (by simp)
  have ha (a b:Fin 3):‖iterD ℝ n (fun y=>fderiv ℝ F y (basis a) b) x‖≤
      ‖iterD ℝ (n+1) F x‖:=by
    have hb:= norm_iteratedFDeriv_clm_apply_const hd.contDiffAt
      (by exact_mod_cast le_top:(n:ℕ∞ω)≤ ↑(⊤:ℕ∞)) (x:=x) (c:=basis a)
    have hba:‖basis a‖=1:=by
      change ‖(PiLp.single 2 a (1:ℝ):Vec)‖=1
      simp
    rw [hba,one_mul,norm_iteratedFDeriv_fderiv] at hb
    exact (norm_iteratedFDeriv_coordinate (hd.clm_apply cdConst) n x b).trans hb
  rw [he]
  have haS:= (PiLp.proj 2 (𝕜:=ℝ) (fun _:Fin 3=>ℝ) (curlB i)).contDiff.comp (hd.clm_apply (cdConst (c:=basis (curlA i))))
  have hbS:= (PiLp.proj 2 (𝕜:=ℝ) (fun _:Fin 3=>ℝ) (curlA i)).contDiff.comp (hd.clm_apply (cdConst (c:=basis (curlB i))))
  exact (norm_iteratedFDeriv_sub_le haS hbS n x).trans ((add_le_add (ha _ _) (ha _ _)).trans_eq (by ring))
end RVM
end
namespace RVM
lemma datum_vel_integ {W:Type*} [NormGroup W] [NSpace ℝ W]
    [CompleteSpace W] {f:Phase→ ℝ} (hf:Cont f) (hc:CptSupp f)
    {H:Vec×Vec→ W} (hH:ContOn H (sphere (0:Vec) 1 ×ˢ univ))
    (x n:Vec) (hn:‖n‖=1):Integrable (fun v=>f (x,v)•H (n,v)):=by
  obtain ⟨K,hK,hz⟩:= datum_vel_supp hc
  apply Continuous.integrable_of_hasCompactSupport
  · exact (hf.comp (continuous_const.prodMk cId)).smul
      (hH.comp_continuous (continuous_const.prodMk cId)
        (fun v=>⟨mem_sphere_zero_iff_norm.mpr hn,mem_univ v⟩))
  · exact HasCompactSupport.intro hK (fun v hv=>by rw [hz x v hv,zero_smul])
lemma datumWtSph_flux {f:Phase→ ℝ} (hf:Cont f) (hc:CptSupp f)
    {H:Vec×Vec→ Vec} (hH:ContOn H (sphere (0:Vec) 1 ×ˢ univ)) (t:ℝ) (x:Vec) :
    datumWtSph f (fun p=>dot p.1 (H (-p.1,p.2))) (t,x)=
      (4*Real.pi)⁻¹*(∫ a:Sphere,t*dot a.1 (∫ v,f (x+t•a.1,v)•H (-a.1,v)) ∂surfμ):=by
  unfold datumWtSph
  congr 1
  apply integral_congr_ae
  filter_upwards [] with a
  have hi:= datum_vel_integ hf hc hH (x+t•a.1) (-a.1) (by rw [norm_neg,sph_norm a])
  have he:= (innerSL ℝ a.1).integral_comp_comm hi
  simp only [innerSL_apply_apply,←dot_eq_inner,dot_smul_right] at he
  rw [←he]
lemma contOn_fluxWeight {H:Vec×Vec→ Vec}
    (hH:ContOn H (sphere (0:Vec) 1 ×ˢ univ)) :
    ContOn (fun p:Vec×Vec=>dot p.1 (H (-p.1,p.2))) (sphere (0:Vec) 1 ×ˢ univ):=by
  exact (contDiff_dot_pair (k:=1)).continuous.comp_continuousOn
    (continuous_fst.continuousOn.prodMk (hH.comp
    (continuous_fst.neg.prodMk cSnd).continuousOn (by
      intro p hp
      exact ⟨by simpa only [mem_sphere_zero_iff_norm,Pi.neg_apply,norm_neg] using hp.1,mem_univ _⟩)))
lemma datumWtSph_rho (d:Datum) (t:ℝ) (x:Vec) (i:Fin 3) :
    datumWtSph d.f₀ (fun p=>p.1 i) (t,x)=
      (4*Real.pi)⁻¹*(∫ a:Sphere,t*a.1 i*rho d.f₀ (x+t•a.1) ∂surfμ):=by
  unfold datumWtSph rho
  congr 1
  apply integral_congr_ae
  filter_upwards [] with a
  rw [integral_mul_const]
  ring
end RVM
end
end OAI
end
section
namespace OAI
section
namespace RVM
lemma cont_datumMagMom (i:Fin 3) :
    Cont (fun p:Vec×Vec=>p.1 (curlA i)*velocity p.2 (curlB i)-
      p.1 (curlB i)*velocity p.2 (curlA i)):=by
  have hp (j:Fin 3):Cont (fun v:Vec=>v j) :=
    (PiLp.proj 2 (𝕜:=ℝ) (fun _:Fin 3=>ℝ) j).continuous
  exact ((hp _).comp cFst |>.mul ((hp _).comp ((contDiff_vel (k:=1)).continuous.comp cSnd))).sub
    ((hp _).comp cFst |>.mul ((hp _).comp ((contDiff_vel (k:=1)).continuous.comp cSnd)))
lemma norm_iteratedFDeriv_vec_le {U:Type*} [NormGroup U] [NSpace ℝ U]
    {F:U→ Vec} (hF:CD ℝ ∞ F) (n:ℕ) {C:ℝ} (hC:0≤C)
    (h:∀ i:Fin 3,∀ x,‖iterD ℝ n (fun y=>F y i) x‖≤C) (x:U) :
    ‖iterD ℝ n F x‖≤3*C:=by
  apply ContinuousMultilinearMap.opNorm_le_bound (by positivity)
  intro v
  have hb (i:Fin 3):|(iterD ℝ n F x v) i|≤C*(∏ j,‖v j‖):=by
    have he:= (PiLp.proj 2 (𝕜:=ℝ) (fun _:Fin 3=>ℝ) i).iteratedFDeriv_comp_left (x:=x)
      hF.contDiffAt (by exact_mod_cast le_top:(n:ℕ∞ω)≤ ↑(⊤:ℕ∞))
    have ha:= ((iterD ℝ n (fun y=>F y i) x).le_opNorm v).trans
      (mulRight (h i x) (Finset.prod_nonneg (fun _ _=>norm0 _)))
    change ‖iterD ℝ n ((PiLp.proj 2 (𝕜:=ℝ) (fun _:Fin 3=>ℝ) i) ∘ F) x v‖≤_ at ha
    rw [he] at ha
    exact ha
  exact (norm_le_three_of_coordinate_bound (mul0 hC (Finset.prod_nonneg (fun _ _=>norm0 _))) hb).trans_eq (by ring)
end RVM
end
end OAI
end
section
namespace OAI
section
namespace RVM
lemma norm_iteratedFDeriv_const_smul {U W:Type*} [NormGroup U] [NSpace ℝ U]
    [NormGroup W] [NSpace ℝ W] {f:U→ W}
    (hf:CD ℝ ∞ f) (n:ℕ) (c:ℝ) (x:U) :
    ‖iterD ℝ n (fun y=>c•f y) x‖=‖c‖*‖iterD ℝ n f x‖:=by
  rw [iteratedFDeriv_const_smul_apply' ((hf.of_le (by exact_mod_cast le_top)).contDiffAt),normSmul]
end RVM
end
end OAI
end
section
namespace OAI
section
namespace RVM
lemma derivWithin_Ici_eq_Icc_of_lt {W:Type*} [NormGroup W] [NSpace ℝ W]
    (f:ℝ→ W) {t T:ℝ} (ht:t<T) :
    derivWithin f (Ici 0) t=derivWithin f (Icc 0 T) t:=by
  apply derivWithin_congr_set
  filter_upwards [Iio_mem_nhds ht] with r hr
  change (0≤r) = (0≤r ∧ r≤T)
  exact propext ⟨fun h=>⟨h,hr.le⟩,fun h=>h.1⟩
end RVM
end
end OAI
end
section
namespace OAI
section
namespace RVM
section
section
universe u
variable {U V W Z:Type u} [NormGroup U] [NSpace ℝ U]
  [NormGroup V] [NSpace ℝ V] [NormGroup W] [NSpace ℝ W]
  [NormGroup Z] [NSpace ℝ Z] {n:ℕ∞} {J:Set ℝ}
end
section
universe u
variable {U:Type u} [NormGroup U] [NSpace ℝ U] {n:ℕ∞} {J:Set ℝ}
end
universe u
variable {U V W Z:Type u} [NormGroup U] [NSpace ℝ U]
  [NormGroup V] [NSpace ℝ V] [NormGroup W] [NSpace ℝ W]
  [NormGroup Z] [NSpace ℝ Z] {n:ℕ∞} {J:Set ℝ}
end
section
section
universe u
variable {H V A:Type u} [NormGroup H] [NSpace ℝ H] [ProperSpace H]
  [NormGroup V] [NSpace ℝ V]
  [TopologicalSpace A] [CompactSpace A] [MeasurableSpace A] [BorelSpace A]
  {μ:Measure A} [IsFiniteMeasure μ] {v:A→ V} (hv:Cont v)
  {S:Set H} (hSc:IsClosed S) (hSv:Convex ℝ S) (hSu:UniqueDiffOn ℝ S)
end
universe u
variable {U V A:Type u} [NormGroup U] [NSpace ℝ U] [ProperSpace U]
  [NormGroup V] [NSpace ℝ V]
  [TopologicalSpace A] [CompactSpace A] [SecondCountableTopology A] [MeasurableSpace A] [BorelSpace A]
  {μ:Measure A} [IsFiniteMeasure μ] {v:A→ V} (hv:Cont v)
  {T:ℝ} (hT:0<T) (n:ℕ)
end
universe u
variable {U W:Type u} [NormGroup U] [NSpace ℝ U] [ProperSpace U]
  [NormGroup W] [NSpace ℝ W] [CompleteSpace W]
  {J:Set ℝ} {F G:ℝ×U→ W}
end RVM
end
end OAI
end
section
namespace OAI
section
section
namespace RVM
end RVM
end
namespace RVM
end RVM
end
end OAI
end
section
namespace OAI
section
section
namespace RVM
end RVM
end
namespace RVM
end RVM
end
end OAI
end
section
namespace OAI
section
namespace RVM
end RVM
end
end OAI
end
section
namespace OAI.RVMS
section
variable {ι:Type} [Fintype ι]
def sourceSlice (s:Solution ι) (b:ι):RVM.Solution:= ⟨s.f b,s.E,s.B⟩
omit [Fintype ι] in
lemma sourceSlice_cpt {s:Solution ι} (hc:CptOnFinHors s) (b:ι) :
    RVM.CptOnFinHors (sourceSlice s b):=by
  intro T ht
  obtain ⟨K,hK,h⟩:= hc T ht
  exact ⟨K,hK,h b⟩
end
end OAI.RVMS
end
section
namespace OAI.RVMS
section
variable {ι:Type} [Fintype ι] {σ:Species ι} {s:Solution ι} {d:Datum ι}
def kerSlice (σ:Species ι) (s:Solution ι) (b:ι):RVM.Solution :=
  ⟨s.f b,fun p=>σ.kappa b•s.E p,fun p=>σ.kappa b•s.B p⟩
end
end OAI.RVMS
end
section
namespace OAI.RVMS.MomentDivision
open OAI.RVM
section
lemma cls_ret_elec_intg_ident_bef {s:RVM.Solution} {H:ℝ}
    (hf:CDOn ℝ 1 s.f RVM.partHalfSpace) (hc:RVM.CptOnFinHors s)
    (heq:∀ {r:ℝ},0 < r→ r < H→ ∀ x v:RVM.Vec,fderiv ℝ s.f (r,x,v) (1,RVM.velocity v,s.E (r,x) + RVM.cross (RVM.velocity v) (s.B (r,x))) = 0) {x y:RVM.Vec} {t:ℝ}
    (hxy:x≠y) (ht:0<t-coneRadius x y) (hth:t < H) (i:Fin 3) :
    (∫ v:RVM.Vec,((coneRadius x y)^2)⁻¹*coneDir x y i*s.f (t-coneRadius x y,y,v) +
      (coneDir x y i-RVM.velocity v i)/coneRadius x y *
        fderiv ℝ s.f (t-coneRadius x y,y,v) (1,0,0)) =
      (∫ v:RVM.Vec,s.f (t-coneRadius x y,y,v)*(1-RVM.dot (coneDir x y) (RVM.velocity v))*
        physElecKer (coneRadius x y) (coneDir x y) (RVM.velocity v)
          (fderiv ℝ RVM.velocity v (s.E (t-coneRadius x y,y)+
            RVM.cross (RVM.velocity v) (s.B (t-coneRadius x y,y)))) i) -
      RVM.divergence (fun z=>∫ v:RVM.Vec,
        (retDens s.f t x (z,v)*retardedG x (z,v) i)•RVM.velocity v) y:=by
  have hG:∀ z∈retSpaceDomain t x,∀ v,
      CDAt ℝ 1 (fun z=>retardedG x z i) (z,v):=by
    intro z hz v
    exact (PiLp.proj 2 (𝕜:=ℝ) (fun _:Fin 3=>ℝ) i).contDiff.contDiffAt.comp (z,v)
      (contDiffAt_retG hz.1)
  have hu:Cont RVM.velocity:= (contDiff_vel (k:=1)).continuous
  have hd:Cont (fun v=>1-RVM.dot (coneDir x y) (RVM.velocity v)) :=
    continuous_const.sub ((contDiff_dot_pair (k:=1)).continuous.comp (continuous_const.prodMk hu))
  have hk:= cont_physElecKer_vel
    (norm_ne_zero_iff.mpr (sub_ne_zero.mpr hxy)) (coneDir_norm hxy)
    (s.E (t-coneRadius x y,y)) (s.B (t-coneRadius x y,y))
  have hki:Cont (fun v=>physElecKer (coneRadius x y) (coneDir x y)
      (RVM.velocity v) (fderiv ℝ RVM.velocity v (s.E (t-coneRadius x y,y)+
        RVM.cross (RVM.velocity v) (s.B (t-coneRadius x y,y)))) i) :=
    (PiLp.proj 2 (𝕜:=ℝ) (fun _:Fin 3=>ℝ) i).continuous.comp hk
  have hid:= cls_ret_intg_ident
    (L:= fun v=>((coneRadius x y)^2)⁻¹*coneDir x y i*s.f (t-coneRadius x y,y,v) +
      (coneDir x y i-RVM.velocity v i)/coneRadius x y *
        fderiv ℝ s.f (t-coneRadius x y,y,v) (1,0,0)) hf hc hxy ht hG (hd.mul hki)
  simp only [retDens,mul_assoc,Pi.mul_apply] at hid ⊢
  apply hid
  intro v
  have hf':= part_diffAt_pos hf ht y v
  have hv:fderiv ℝ s.f (t-coneRadius x y,y,v)
      (1,RVM.velocity v,s.E (t-coneRadius x y,y)+RVM.cross (RVM.velocity v) (s.B (t-coneRadius x y,y)))=0:=by
    exact heq ht
      ((sub_le_self t (norm0 (x-y))).trans_lt hth) y v
  simpa only [retDens,mul_assoc] using ret_elec_dens_ident hf' hxy hv i
lemma cls_ret_mag_intg_ident_bef {s:RVM.Solution} {H:ℝ}
    (hf:CDOn ℝ 1 s.f RVM.partHalfSpace) (hc:RVM.CptOnFinHors s)
    (heq:∀ {r:ℝ},0 < r→ r < H→ ∀ x v:RVM.Vec,fderiv ℝ s.f (r,x,v) (1,RVM.velocity v,s.E (r,x) + RVM.cross (RVM.velocity v) (s.B (r,x))) = 0) {x y:RVM.Vec} {t:ℝ}
    (hxy:x≠y) (ht:0<t-coneRadius x y) (hth:t < H) (i:Fin 3) :
    (∫ v:RVM.Vec,-((coneRadius x y)^2)⁻¹*RVM.cross (coneDir x y) (RVM.velocity v) i*s.f (t-coneRadius x y,y,v) -
      RVM.cross (coneDir x y) (RVM.velocity v) i/coneRadius x y *
        fderiv ℝ s.f (t-coneRadius x y,y,v) (1,0,0)) =
      (∫ v:RVM.Vec,s.f (t-coneRadius x y,y,v)*(1-RVM.dot (coneDir x y) (RVM.velocity v))*
        RVM.cross (coneDir x y) (physElecKer (coneRadius x y) (coneDir x y) (RVM.velocity v)
          (fderiv ℝ RVM.velocity v (s.E (t-coneRadius x y,y)+
            RVM.cross (RVM.velocity v) (s.B (t-coneRadius x y,y))))) i) -
      RVM.divergence (fun z=>∫ v:RVM.Vec,
        (retDens s.f t x (z,v)*retardedH x (z,v) i)•RVM.velocity v) y:=by
  have hG:∀ z∈retSpaceDomain t x,∀ v,
      CDAt ℝ 1 (fun z=>retardedH x z i) (z,v):=by
    intro z hz v
    exact (PiLp.proj 2 (𝕜:=ℝ) (fun _:Fin 3=>ℝ) i).contDiff.contDiffAt.comp (z,v)
      (contDiffAt_retH hz.1)
  have hu:Cont RVM.velocity:= (contDiff_vel (k:=1)).continuous
  have hd:Cont (fun v=>1-RVM.dot (coneDir x y) (RVM.velocity v)) :=
    continuous_const.sub ((contDiff_dot_pair (k:=1)).continuous.comp (continuous_const.prodMk hu))
  have hk:= cont_physElecKer_vel
    (norm_ne_zero_iff.mpr (sub_ne_zero.mpr hxy)) (coneDir_norm hxy)
    (s.E (t-coneRadius x y,y)) (s.B (t-coneRadius x y,y))
  have hkc:Cont (fun v=>RVM.cross (coneDir x y)
      (physElecKer (coneRadius x y) (coneDir x y) (RVM.velocity v)
        (fderiv ℝ RVM.velocity v (s.E (t-coneRadius x y,y)+
          RVM.cross (RVM.velocity v) (s.B (t-coneRadius x y,y)))))) :=
    (contDiff_cross (k:=1)).continuous.comp (continuous_const.prodMk hk)
  have hki:Cont (fun v=>RVM.cross (coneDir x y)
      (physElecKer (coneRadius x y) (coneDir x y) (RVM.velocity v)
        (fderiv ℝ RVM.velocity v (s.E (t-coneRadius x y,y)+
          RVM.cross (RVM.velocity v) (s.B (t-coneRadius x y,y))))) i) :=
    (PiLp.proj 2 (𝕜:=ℝ) (fun _:Fin 3=>ℝ) i).continuous.comp hkc
  have hid:= cls_ret_intg_ident
    (L:= fun v=>-((coneRadius x y)^2)⁻¹*RVM.cross (coneDir x y) (RVM.velocity v) i*s.f (t-coneRadius x y,y,v) -
      RVM.cross (coneDir x y) (RVM.velocity v) i/coneRadius x y *
        fderiv ℝ s.f (t-coneRadius x y,y,v) (1,0,0)) hf hc hxy ht hG (hd.mul hki)
  simp only [retDens,mul_assoc,Pi.mul_apply] at hid ⊢
  apply hid
  intro v
  have hf':= part_diffAt_pos hf ht y v
  have hv:fderiv ℝ s.f (t-coneRadius x y,y,v)
      (1,RVM.velocity v,s.E (t-coneRadius x y,y)+RVM.cross (RVM.velocity v) (s.B (t-coneRadius x y,y)))=0:=by
    exact heq ht
      ((sub_le_self t (norm0 (x-y))).trans_lt hth) y v
  simpa only [retDens,mul_assoc] using ret_mag_dens_ident hf' hxy hv i
lemma cls_ret_elec_mom_ident_bef {s:RVM.Solution} {H:ℝ}
    (hf:CDOn ℝ 1 s.f RVM.partHalfSpace) (hc:RVM.CptOnFinHors s)
    (heq:∀ {r:ℝ},0 < r→ r < H→ ∀ x v:RVM.Vec,fderiv ℝ s.f (r,x,v) (1,RVM.velocity v,s.E (r,x) + RVM.cross (RVM.velocity v) (s.B (r,x))) = 0) {x y:RVM.Vec} {t:ℝ}
    (hxy:x≠y) (ht:0<t-coneRadius x y) (hth:t < H) (i:Fin 3) :
    ((coneRadius x y)^2)⁻¹*coneDir x y i*RVM.rho (fun z=>s.f (t-coneRadius x y,z)) y +
      (coneDir x y i/coneRadius x y)*
        dirD (fun p:ℝ×RVM.Vec=>RVM.rho (fun z=>s.f (p.1,z)) p.2) (1,0) (t-coneRadius x y,y) -
      (coneRadius x y)⁻¹*
        dirD (fun p:ℝ×RVM.Vec=>RVM.current (fun z=>s.f (p.1,z)) p.2 i) (1,0) (t-coneRadius x y,y) =
    (∫ v:RVM.Vec,s.f (t-coneRadius x y,y,v)*(1-RVM.dot (coneDir x y) (RVM.velocity v))*
      physElecKer (coneRadius x y) (coneDir x y) (RVM.velocity v)
        (fderiv ℝ RVM.velocity v (s.E (t-coneRadius x y,y)+RVM.cross (RVM.velocity v) (s.B (t-coneRadius x y,y)))) i) -
    RVM.divergence (fun z=>∫ v:RVM.Vec,
      (retDens s.f t x (z,v)*retardedG x (z,v) i)•RVM.velocity v) y:=by
  have hr:RegPart s.f:= ⟨hf,hc⟩
  have hvel:CD ℝ 1 (fun v=>RVM.velocity v i) :=
    (PiLp.proj 2 (𝕜:=ℝ) (fun _:Fin 3=>ℝ) i).contDiff.comp contDiff_vel
  have hfI:Integrable (fun v:RVM.Vec=>s.f (t-coneRadius x y,y,v)):=by
    simpa only [one_mul] using hr.scalar_mom_integ (cConst (y:=(1:ℝ))) ht.le y
  have htI:Integrable (fun v:RVM.Vec=>fderiv ℝ s.f (t-coneRadius x y,y,v) (1,0,0)):=by
    simpa only [one_mul] using hr.time_mom_integ (cConst (y:=(1:ℝ))) ht y
  have hjI:= hr.time_mom_integ hvel.continuous ht y
  have hsum:Integrable (fun v:RVM.Vec=>
      ((coneRadius x y)^2)⁻¹*coneDir x y i*s.f (t-coneRadius x y,y,v) +
      (coneDir x y i/coneRadius x y)*fderiv ℝ s.f (t-coneRadius x y,y,v) (1,0,0)) :=
    (hfI.const_mul _).add (htI.const_mul _)
  rw [dirD_rho hr ht y,dirD_curr_comp hr ht y i,RVM.rho]
  rw [← integral_const_mul,← integral_const_mul,← integral_const_mul,
    ← integral_add (hfI.const_mul _) (htI.const_mul _),
    ← integral_sub hsum (hjI.const_mul _)]
  convert cls_ret_elec_intg_ident_bef hf hc heq hxy ht hth i using 1
  congr 1
  funext v
  dsimp only
  ring
lemma cls_ret_mag_mom_ident_bef {s:RVM.Solution} {H:ℝ}
    (hf:CDOn ℝ 1 s.f RVM.partHalfSpace) (hc:RVM.CptOnFinHors s)
    (heq:∀ {r:ℝ},0 < r→ r < H→ ∀ x v:RVM.Vec,fderiv ℝ s.f (r,x,v) (1,RVM.velocity v,s.E (r,x) + RVM.cross (RVM.velocity v) (s.B (r,x))) = 0) {x y:RVM.Vec} {t:ℝ}
    (hxy:x≠y) (ht:0<t-coneRadius x y) (hth:t < H) (i:Fin 3) :
    -((coneRadius x y)^2)⁻¹*RVM.cross (coneDir x y) (RVM.current (fun z=>s.f (t-coneRadius x y,z)) y) i -
      (coneRadius x y)⁻¹*(coneDir x y (curlA i)*
        dirD (fun p:ℝ×RVM.Vec=>RVM.current (fun z=>s.f (p.1,z)) p.2 (curlB i)) (1,0) (t-coneRadius x y,y) -
        coneDir x y (curlB i)*
        dirD (fun p:ℝ×RVM.Vec=>RVM.current (fun z=>s.f (p.1,z)) p.2 (curlA i)) (1,0) (t-coneRadius x y,y)) =
      retMagDens s t x y i - RVM.divergence (retMagFlux s t x i) y:=by
  have hr:RegPart s.f:= ⟨hf,hc⟩
  have hcv:CD ℝ 1 (fun v:RVM.Vec=>RVM.cross (coneDir x y) (RVM.velocity v) i) :=
    (PiLp.proj 2 (𝕜:=ℝ) (fun _:Fin 3=>ℝ) i).contDiff.comp
      (contDiff_cross.comp (contDiff_const.prodMk contDiff_vel))
  have hi:= hr.mom_integ (contDiff_vel (k:=1)).continuous ht.le y
  have hcross:RVM.cross (coneDir x y) (RVM.current (fun z=>s.f (t-coneRadius x y,z)) y) i =
      ∫ v:RVM.Vec,RVM.cross (coneDir x y) (RVM.velocity v) i*s.f (t-coneRadius x y,y,v):=by
    have hi':= (crossCLM (coneDir x y)).integrable_comp hi
    have he:= (PiLp.proj 2 (𝕜:=ℝ) (fun _:Fin 3=>ℝ) i).integral_comp_comm hi'
    unfold RVM.current
    rw [← intg_cross_left hi]
    simpa only [crossCLM_apply,PiLp.proj_apply,cross_smul_right,PiLp.smul_apply,smulMul,mul_comm] using he.symm
  have hdt:coneDir x y (curlA i)*
        dirD (fun p:ℝ×RVM.Vec=>RVM.current (fun z=>s.f (p.1,z)) p.2 (curlB i)) (1,0) (t-coneRadius x y,y) -
        coneDir x y (curlB i)*
        dirD (fun p:ℝ×RVM.Vec=>RVM.current (fun z=>s.f (p.1,z)) p.2 (curlA i)) (1,0) (t-coneRadius x y,y) =
      ∫ v:RVM.Vec,RVM.cross (coneDir x y) (RVM.velocity v) i*fderiv ℝ s.f (t-coneRadius x y,y,v) (1,0,0):=by
    have hInt (k:Fin 3):Integrable (fun v:RVM.Vec=>RVM.velocity v k*fderiv ℝ s.f (t-coneRadius x y,y,v) (1,0,0)):= hr.time_mom_integ
      ((PiLp.proj 2 (𝕜:=ℝ) (fun _:Fin 3=>ℝ) k).continuous.comp (contDiff_vel (k:=1)).continuous) ht y
    rw [dirD_curr_comp hr ht y,dirD_curr_comp hr ht y,
      ← integral_const_mul,← integral_const_mul,← integral_sub ((hInt _).const_mul _) ((hInt _).const_mul _)]
    apply integral_congr_ae
    filter_upwards [] with v
    rw [cross_apply_cyclic]
    ring
  rw [hcross,hdt,retMagDens_comp hf hc hxy ht.le i,
    ← integral_const_mul,← integral_const_mul,
    ← integral_sub ((hr.scalar_mom_integ hcv.continuous ht.le y).const_mul _)
      ((hr.time_mom_integ hcv.continuous ht y).const_mul _)]
  unfold retMagFlux
  convert cls_ret_mag_intg_ident_bef hf hc heq hxy ht hth i using 1
  congr 1
  funext v
  dsimp only
  ring
def VB (s:RVM.Solution) (H:ℝ):Prop :=
  CDOn ℝ 1 s.f RVM.partHalfSpace ∧ CDOn ℝ 1 s.E RVM.fieldHalfSpace ∧
  CDOn ℝ 1 s.B RVM.fieldHalfSpace ∧ True ∧ True ∧ True ∧ RVM.CptOnFinHors s ∧
  (∀ {r:ℝ},0 < r→ r < H→ ∀ x v:RVM.Vec,
    fderiv ℝ s.f (r,x,v) (1,RVM.velocity v,s.E (r,x) + RVM.cross (RVM.velocity v) (s.B (r,x))) = 0) ∧ True
lemma contDiff_sh_moms_bef {s:RVM.Solution} {H:ℝ} (hs:VB s H)
    (hm:RVM.SmthOnFinHors s) {a:ℝ} (ha:0<a) :
    CD ℝ ∞ (shiftedRho s a) ∧ CD ℝ ∞ (shCurr s a) :=
  ⟨contDiff_posTimeShift ha (fun _p hp=>(hm.moms_pos hs.2.2.2.2.2.2.1 hp).1),
   contDiff_posTimeShift ha (fun _p hp=>(hm.moms_pos hs.2.2.2.2.2.2.1 hp).2)⟩
lemma VB.regPart {s:RVM.Solution} {H:ℝ}
    (hs:VB s H):RegPart s.f:= ⟨hs.1,hs.2.2.2.2.2.2.1⟩
lemma elecMomDens_actual_bef {s:RVM.Solution} {H:ℝ}
    (hs:VB s H) (hm:RVM.SmthOnFinHors s) {a T:ℝ} (ha:0<a) (hH:a+T < H)
    (x:RVM.Vec) (i:Fin 3) {z:RVM.Vec} (hz:z≠0) (hzt:‖z‖<T) :
    elecMomDens (shiftedRho s a) (shCurr s a) T x i z =
      retElecDens s (a+T) x (x+z) i -
      RVM.divergence (retElecFlux s (a+T) x i) (x+z):=by
  have hc:= hs.2.2.2.2.2.2.1
  have hxy:x≠x+z:=by
    intro h
    apply hz
    exact add_left_cancel (show x+z=x+0 by simpa using h.symm)
  have ht:0<a+T-coneRadius x (x+z):=by rw [crad_add]; linarith
  have hp:0<a+(T-‖z‖):=by linarith
  have hρ:= (hm.moms_pos hc (p:=(a+(T-‖z‖),x+z)) hp).1
  have hj:= (hm.moms_pos hc (p:=(a+(T-‖z‖),x+z)) hp).2
  have hji:DiffAt ℝ (fun p:ℝ×RVM.Vec=>RVM.current (fun q=>s.f (p.1,q)) p.2 i)
      (a+(T-‖z‖),x+z) :=
    ((PiLp.proj 2 (𝕜:=ℝ) (fun _:Fin 3=>ℝ) i).contDiff.contDiffAt.comp _ hj).differentiableAt (by simp)
  have herr:(fun p=>shCurr s a p i)=
      posTimeShift a (fun p:ℝ×RVM.Vec=>RVM.current (fun q=>s.f (p.1,q)) p.2 i):=by
    funext p
    simp only [shCurr,posTimeShift,posTimeExtend,PiLp.smul_apply,smulMul]
  unfold elecMomDens
  rw [herr]
  have hρeq:shiftedRho s a (T-‖z‖,x+z)=RVM.rho (fun q=>s.f (a+(T-‖z‖),q)) (x+z) :=
    posTimeShift_eq ha (sub_nonneg.mpr hzt.le) _ _
  rw [hρeq]
  unfold dirD shiftedRho
  rw [fderiv_posTimeShift ha (sub_nonneg.mpr hzt.le) _ (hρ.differentiableAt (by simp)),
    fderiv_posTimeShift ha (sub_nonneg.mpr hzt.le) _ hji]
  have he:= cls_ret_elec_mom_ident_bef hs.1 hc hs.2.2.2.2.2.2.2.1 hxy ht hH i
  rw [← retElecDens_comp hs.1 hc hxy ht.le i] at he
  change _ = _ - RVM.divergence (retElecFlux s (a+T) x i) (x+z) at he
  rw [← he]
  simp only [crad_add,coneDir_add,PiLp.neg_apply,PiLp.smul_apply,smulMul,
    dirD,show a+T-‖z‖=a+(T-‖z‖) by ring]
  field_simp [norm_ne_zero_iff.mpr hz]
  ring
private lemma phys_flux_intg {x:RVM.Vec} {a T:ℝ} (ha:0<a) (hT:0<T)
    {M D:RVM.Vec→ ℝ} {F:RVM.Vec→ RVM.Vec}
    (hm:IntegrableOn M (ball 0 T)) (hd:IntegrableOn D (ball 0 T))
    (he:∀ z≠0,‖z‖<T→ M z = D z - RVM.divergence F (x+z))
    (hF:CDOn ℝ 1 F (retSpaceDomain (a+T) x))
    (hz:Tendsto (fun r:ℝ=>∫ n:Sphere,r^2*RVM.dot n.1 (F (x+r•n.1)) ∂surfμ) (𝓝[>] 0) (𝓝 0)) :
    (∫ z in ball 0 T,M z) = (∫ z in ball 0 T,D z) - ∫ n:Sphere,T^2*RVM.dot n.1 (F (x+T•n.1)) ∂surfμ:=by
  let G:= fun z=>F (x+z)
  have hG (z:RVM.Vec) (h:0<‖z‖) (ht:‖z‖<a+T):CDAt ℝ 1 G z:=by
    have hm':x+z∈retSpaceDomain (a+T) x:= ⟨by simpa using (norm_pos_iff.mp h),by rw [crad_add]; linarith⟩
    exact (hF.contDiffAt ((isOpen_retSpaceDomain _ _).mem_nhds hm')).comp z (contDiffAt_const.add contDiffAt_id)
  have v:= cone_balance hT (show T<a+T by linarith) hm hd (F:=G) (fun z h₀ h=>by
    change RVM.divergence (fun z=>F (x+z)) z = _
    rw [divg_add_right,he z h₀ h]; ring) hG hz
  dsimp only [G] at v; linarith
lemma magMomDens_actual_bef {s:RVM.Solution} {H:ℝ}
    (hs:VB s H) (hm:RVM.SmthOnFinHors s) {a T:ℝ} (ha:0<a) (hH:a+T < H)
    (x:RVM.Vec) (i:Fin 3) {z:RVM.Vec} (hz:z≠0) (hzt:‖z‖<T) :
    magMomDens (shCurr s a) T x i z =
      retMagDens s (a+T) x (x+z) i -
      RVM.divergence (retMagFlux s (a+T) x i) (x+z):=by
  have hc:= hs.2.2.2.2.2.2.1
  have hxy:x≠x+z:=by
    intro h
    apply hz
    exact add_left_cancel (show x+z=x+0 by simpa using h.symm)
  have ht:0<a+T-coneRadius x (x+z):=by rw [crad_add]; linarith
  have hp:0<a+(T-‖z‖):=by linarith
  have hj:= (hm.moms_pos hc (p:=(a+(T-‖z‖),x+z)) hp).2
  have hji (k:Fin 3):DiffAt ℝ
      (fun p:ℝ×RVM.Vec=>RVM.current (fun q=>s.f (p.1,q)) p.2 k) (a+(T-‖z‖),x+z) :=
    ((PiLp.proj 2 (𝕜:=ℝ) (fun _:Fin 3=>ℝ) k).contDiff.contDiffAt.comp _ hj).differentiableAt (by simp)
  have herr (k:Fin 3):(fun p=>shCurr s a p k)=
      posTimeShift a (fun p:ℝ×RVM.Vec=>RVM.current (fun q=>s.f (p.1,q)) p.2 k):=by
    funext p
    simp only [shCurr,posTimeShift,posTimeExtend,PiLp.smul_apply,smulMul]
  have hjder (k:Fin 3):dirD (fun p=>shCurr s a p k) (1,0) (T-‖z‖,x+z) =
      dirD (fun p:ℝ×RVM.Vec=>RVM.current (fun q=>s.f (p.1,q)) p.2 k) (1,0) (a+(T-‖z‖),x+z):=by
    rw [herr]
    unfold dirD
    rw [fderiv_posTimeShift ha (sub_nonneg.mpr hzt.le) _ (hji k)]
  have hjval:shCurr s a (T-‖z‖,x+z)=RVM.current (fun q=>s.f (a+(T-‖z‖),q)) (x+z) :=
    posTimeShift_eq ha (sub_nonneg.mpr hzt.le) _ _
  unfold magMomDens
  rw [hjder,hjder,hjval]
  have he:= cls_ret_mag_mom_ident_bef hs.1 hc hs.2.2.2.2.2.2.2.1 hxy ht hH i
  rw [← he,cross_apply_cyclic]
  simp only [crad_add,coneDir_add,PiLp.neg_apply,PiLp.smul_apply,smulMul,
    show a+T-‖z‖=a+(T-‖z‖) by ring]
  field_simp [norm_ne_zero_iff.mpr hz]
  ring
end
end OAI.RVMS.MomentDivision
end
section
namespace OAI.RVMS
section
variable {ι:Type} [Fintype ι] {σ:Species ι} {s:Solution ι} {d:Datum ι}
lemma dirD_finsum {F:ι→ ℝ×Vec→ ℝ} (c:ι→ ℝ) (hF:∀ b,Differentiable ℝ (F b))
    (e p:ℝ×Vec) :
    RVM.dirD (fun q=>∑ b,c b * F b q) e p = ∑ b,c b * RVM.dirD (F b) e p:=by
  have h:HasFDerivAt (fun q=>∑ b,c b * F b q) (∑ b,c b•fderiv ℝ (F b) p) p :=
    HasFDerivAt.fun_sum (fun b _=>((hF b p).hasFDerivAt.const_mul (c b)))
  simp only [RVM.dirD,h.fderiv,FunLike.coe_sum,Finset.sum_apply,FunLike.coe_smul,Pi.smul_apply,
    smulMul]
lemma vec_finsum_apply (c:ι→ ℝ) (j:ι→ Vec) (k:Fin 3) :
    (∑ b,c b•j b) k = ∑ b,c b * j b k:=by
  simp
def totalRho (σ:Species ι) (s:Solution ι):ℝ×Vec→ ℝ :=
  fun p=>∑ b,σ.weight b * RVM.rho (fun z=>s.f b (p.1,z)) p.2
def totalCurr (σ:Species ι) (s:Solution ι):RVM.Field :=
  fun p=>∑ b,σ.weight b•RVM.current (fun z=>s.f b (p.1,z)) p.2
lemma shift_totalRho (a:ℝ):RVM.posTimeShift a (totalRho σ s) =
    fun p=>∑ b,σ.weight b * RVM.shiftedRho (kerSlice σ s b) a p:=by
  funext p
  simp only [RVM.posTimeShift,RVM.posTimeExtend,RVM.shiftedRho,totalRho,smulMul,
    Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro b _
  simp only [kerSlice]
  ring
lemma shift_totalCurr (a:ℝ):RVM.posTimeShift a (totalCurr σ s) =
    fun p=>∑ b,σ.weight b•RVM.shCurr (kerSlice σ s b) a p:=by
  funext p
  simp only [RVM.posTimeShift,RVM.posTimeExtend,RVM.shCurr,totalCurr,
    Finset.smul_sum]
  apply Finset.sum_congr rfl
  intro b _
  simp only [kerSlice]
  exact smul_comm _ _ _
def fieldOnly (s:Solution ι):RVM.Solution:= ⟨fun _=>0,s.E,s.B⟩
omit [Fintype ι] in
lemma fieldOnly_smth (hm:SmthOnFinHors s):RVM.SmthOnFinHors (fieldOnly s) :=
  fun T hT=>⟨contDiffOn_const,(hm T hT).2.1,(hm T hT).2.2⟩
lemma kerSlice_smth (hm:SmthOnFinHors s) (b:ι) :
    RVM.SmthOnFinHors (kerSlice σ s b) :=
  fun T hT=>⟨(hm T hT).1 b,(contDiffOn_const (c:=σ.kappa b)).smul (hm T hT).2.1,
    (contDiffOn_const (c:=σ.kappa b)).smul (hm T hT).2.2⟩
lemma elecMomDens_finsum {ρ:ι→ ℝ×Vec→ ℝ} {j:ι→ RVM.Field} (c:ι→ ℝ)
    (hρ:∀ b,CD ℝ ∞ (ρ b)) (hj:∀ b,CD ℝ ∞ (j b)) (T:ℝ) (x:Vec) (i:Fin 3) (z:Vec) :
    RVM.elecMomDens (fun p=>∑ b,c b * ρ b p) (fun p=>∑ b,c b•j b p) T x i z =
      ∑ b,c b * RVM.elecMomDens (ρ b) (j b) T x i z:=by
  unfold RVM.elecMomDens
  have hji:(fun p=>(∑ b,c b•j b p) i) = fun p=>∑ b,c b * j b p i:=by
    funext p; exact vec_finsum_apply c (fun b=>j b p) i
  rw [hji,dirD_finsum c (fun b=>(hρ b).differentiable (by simp)),
    dirD_finsum c (fun b=>(RVM.contDiff_comp (hj b) i).differentiable (by simp))]
  rw [Finset.mul_sum,Finset.mul_sum,Finset.sum_div,← Finset.sum_neg_distrib,
    ← Finset.sum_sub_distrib,← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro b _
  ring
lemma magMomDens_finsum {j:ι→ RVM.Field} (c:ι→ ℝ)
    (hj:∀ b,CD ℝ ∞ (j b)) (T:ℝ) (x:Vec) (i:Fin 3) (z:Vec) :
    RVM.magMomDens (fun p=>∑ b,c b•j b p) T x i z =
      ∑ b,c b * RVM.magMomDens (j b) T x i z:=by
  unfold RVM.magMomDens
  have hji:∀ k:Fin 3,(fun p=>(∑ b,c b•j b p) k) = fun p=>∑ b,c b * j b p k:=by
    intro k; funext p; exact vec_finsum_apply c (fun b=>j b p) k
  rw [hji,hji,dirD_finsum c (fun b=>(RVM.contDiff_comp (hj b) _).differentiable (by simp)),
    dirD_finsum c (fun b=>(RVM.contDiff_comp (hj b) _).differentiable (by simp))]
  simp only [vec_finsum_apply,Finset.mul_sum,← Finset.sum_add_distrib,← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro b _
  ring
def msElecBdry (σ:Species ι) (s:Solution ι) (T:ℝ) (x:Vec) (i:Fin 3) (a:ℝ):ℝ :=
  RVM.freeWave (fun y=>s.E (a,y) i) (fun y=>RVM.curl (fun z=>s.B (a,z)) y i) (T-a,x) -
    (4*Real.pi)⁻¹ * ∑ b,σ.weight b * (∫ n:RVM.Sphere,(T-a)^2*RVM.dot n.1
      (RVM.retElecFlux (kerSlice σ s b) T x i (x+(T-a)•n.1)) ∂(RVM.surfμ)) -
    (4*Real.pi)⁻¹ * (∫ n:RVM.Sphere,(T-a)*n.1 i*totalRho σ s (a,x+(T-a)•n.1) ∂(RVM.surfμ)) -
    RVM.waveK (fun y=>totalCurr σ s (a,y) i) (T-a,x)
def msMagBdry (σ:Species ι) (s:Solution ι) (T:ℝ) (x:Vec) (i:Fin 3) (a:ℝ):ℝ :=
  RVM.freeWave (fun y=>s.B (a,y) i) (fun y=>-RVM.curl (fun z=>s.E (a,z)) y i) (T-a,x) -
    (4*Real.pi)⁻¹ * ∑ b,σ.weight b * (∫ n:RVM.Sphere,(T-a)^2*RVM.dot n.1
      (RVM.retMagFlux (kerSlice σ s b) T x i (x+(T-a)•n.1)) ∂(RVM.surfμ)) +
    (4*Real.pi)⁻¹ * (∫ n:RVM.Sphere,
      (T-a)*n.1 (RVM.curlA i)*totalCurr σ s (a,x+(T-a)•n.1) (RVM.curlB i) -
      (T-a)*n.1 (RVM.curlB i)*totalCurr σ s (a,x+(T-a)•n.1) (RVM.curlA i) ∂(RVM.surfμ))
def msElecBdryField (σ:Species ι) (s:Solution ι) (t:ℝ) (x:Vec):Vec :=
  WithLp.toLp 2 (fun i=>msElecBdry σ s t x i 0)
def msMagBdryField (σ:Species ι) (s:Solution ι) (t:ℝ) (x:Vec):Vec :=
  WithLp.toLp 2 (fun i=>msMagBdry σ s t x i 0)
lemma msElecBdry_init_congr {s s':Solution ι}
    (hf:∀ b z,s.f b (0,z)=s'.f b (0,z)) (hE:∀ x,s.E (0,x)=s'.E (0,x))
    (hB:∀ x,s.B (0,x)=s'.B (0,x)) {t:ℝ} (ht:0<t) (x:Vec) (i:Fin 3) :
    msElecBdry σ s t x i 0 = msElecBdry σ s' t x i 0:=by
  have hflux (b:ι) (n:RVM.Sphere):RVM.retElecFlux (kerSlice σ s b) t x i (x+t•n.1)=
      RVM.retElecFlux (kerSlice σ s' b) t x i (x+t•n.1):=by
    have hr:RVM.coneRadius x (x+t•n.1)=t:=by
      simpa only [subZero] using RVM.coneBdry_rad ht
        (show (0:ℝ)∈Icc 0 (t/2) from ⟨le_rfl,by linarith⟩) n.2 x
    unfold RVM.retElecFlux RVM.retDens
    dsimp only
    rw [hr,sub_self]
    simp only [kerSlice]
    simp_rw [hf b]
  unfold msElecBdry
  simp only [subZero]
  simp_rw [hE,hB,hflux]
  simp only [totalRho,totalCurr,RVM.rho,RVM.current,hf]
lemma msMagBdry_init_congr {s s':Solution ι}
    (hf:∀ b z,s.f b (0,z)=s'.f b (0,z)) (hE:∀ x,s.E (0,x)=s'.E (0,x))
    (hB:∀ x,s.B (0,x)=s'.B (0,x)) {t:ℝ} (ht:0<t) (x:Vec) (i:Fin 3) :
    msMagBdry σ s t x i 0 = msMagBdry σ s' t x i 0:=by
  have hflux (b:ι) (n:RVM.Sphere):RVM.retMagFlux (kerSlice σ s b) t x i (x+t•n.1)=
      RVM.retMagFlux (kerSlice σ s' b) t x i (x+t•n.1):=by
    have hr:RVM.coneRadius x (x+t•n.1)=t:=by
      simpa only [subZero] using RVM.coneBdry_rad ht
        (show (0:ℝ)∈Icc 0 (t/2) from ⟨le_rfl,by linarith⟩) n.2 x
    unfold RVM.retMagFlux RVM.retDens
    dsimp only
    rw [hr,sub_self]
    simp only [kerSlice]
    simp_rw [hf b]
  unfold msMagBdry
  simp only [subZero]
  simp_rw [hE,hB,hflux]
  simp only [totalCurr,RVM.current,hf]
def msDatumBdrySol (d:Datum ι):Solution ι :=
  ⟨fun b p=>d.f₀ b p.2,fun p=>d.E₀ p.2,fun p=>d.B₀ p.2⟩
end
end OAI.RVMS
end
section
namespace OAI
section
section
namespace RVM
end RVM
end
end
end OAI
end
section
namespace OAI.RVMS
section
variable {ι:Type} [Fintype ι]
def EquationsBef (σ:Species ι) (s:Solution ι) (H:ℝ):Prop:= ∀ t,0≤ t→ t < H →
  (∀ a x v,
    derivWithin (fun t'=>s.f a (t',x,v)) (Ici 0) t +
    (∑ i:Fin 3,velocity v i * spPartial (fun y=>s.f a (t,y,v)) x i) +
    (∑ i:Fin 3,(σ.kappa a•(s.E (t,x) + cross (velocity v) (s.B (t,x)))) i *
      spPartial (fun v'=>s.f a (t,x,v')) v i) = 0) ∧
  (∀ x,derivWithin (fun t'=>s.E (t',x)) (Ici 0) t -
    curl (fun y=>s.B (t,y)) x = -current σ (fun a z=>s.f a (t,z)) x) ∧
  (∀ x,derivWithin (fun t'=>s.B (t',x)) (Ici 0) t +
    curl (fun y=>s.E (t,y)) x = 0) ∧
  (∀ x,divergence (fun y=>s.E (t,y)) x = rho σ (fun a z=>s.f a (t,z)) x) ∧
  (∀ x,divergence (fun y=>s.B (t,y)) x = 0)
structure SmthClsPrefix (σ:Species ι) (d:Datum ι) (s:Solution ι) (H:ℝ):Prop where
  f_smooth:∀ b,CDOn ℝ ∞ (s.f b) (partSlab H)
  E_smooth:CDOn ℝ ∞ s.E (fieldSlab H)
  B_smooth:CDOn ℝ ∞ s.B (fieldSlab H)
  nonnegative:∀ t∈Icc 0 H,∀ b z,0≤ s.f b (t,z)
  E_L2:∃ F₂:ℝ→ Lp Vec 2 (volume:Measure Vec),ContOn F₂ (Icc 0 H) ∧
    ∀ t∈Icc 0 H,(F₂ t:Vec→ Vec) =ᵐ[volume] (fun x=>s.E (t,x))
  B_L2:∃ F₂:ℝ→ Lp Vec 2 (volume:Measure Vec),ContOn F₂ (Icc 0 H) ∧
    ∀ t∈Icc 0 H,(F₂ t:Vec→ Vec) =ᵐ[volume] (fun x=>s.B (t,x))
  compact:∃ K:Set Phase,IsCompact K ∧ ∀ b,∀ t∈Icc 0 H,tsupport (fun z=>s.f b (t,z)) ⊆ K
  equations:EquationsBef σ s H
  initial_f:∀ b z,s.f b (0,z)=d.f₀ b z
  initial_E:∀ x,s.E (0,x)=d.E₀ x
  initial_B:∀ x,s.B (0,x)=d.B₀ x
end
end OAI.RVMS
end
namespace OAI.RVM
section
private def fan (u:ℝ×Vec→ ℝ) (x:Vec) (p:ℝ×ℝ):= waveK (fun y=>u (p.2,y)) (p.1,x)
private lemma fan_eq (u:ℝ×Vec→ ℝ) (x:Vec) (r s:ℝ):fan u x (r,s) = waveK (fun y=>u (s,y)) (r,x):= rfl
private lemma fan_smth {u:ℝ×Vec→ ℝ} (hu:CD ℝ ∞ u) (x:Vec):CD ℝ ∞ (fan u x):=by
  apply contDiff_const.mul (contDiff_fst.mul (contDiff_intg_sph (F:=fun p:(ℝ×ℝ)×Vec=>u (p.1.2,x+p.1.1•p.2)) ?_))
  exact hu.comp ((contDiff_snd.comp cdFst).prodMk (contDiff_const.add ((contDiff_fst.comp cdFst).smul cdSnd)))
private lemma fan_time {u:ℝ×Vec→ ℝ} (hu:CD ℝ ∞ u) (x:Vec):dirD (fan u x) (0,1) = fan (dirD u (1,0)) x:=by
  funext ⟨r,s⟩
  let F:ℝ×Vec→ ℝ:= fun p=>u (p.1,x+r•p.2)
  have hF:CD ℝ 1 F:= (hu.of_le (by simp)).comp (contDiff_fst.prodMk (contDiff_const.add (contDiff_snd.const_smul r)))
  have hw:= (((hasFDerivAt_intg_sph hF s).hasDerivAt.const_mul r).const_mul ((4*Real.pi)⁻¹))
  have h:= ((fan_smth hu x).differentiable (by simp) (r,s)).hasFDerivAt.comp_hasDerivAt s ((dConst s r).prodMk (hasDerivAt_id s))
  have he:= h.unique hw
  change dirD (fan u x) (0,1) (r,s) = _ at he
  rw [he]; unfold fan waveK sphereSum
  congr 1; congr 1
  rw [ContinuousLinearMap.integral_apply]
  · apply integral_congr_ae; filter_upwards [] with n
    have hh:= (hu.differentiable (by simp) (s,x+r•n.1)).hasFDerivAt.comp (f:=fun p:ℝ×Vec=>(p.1,x+r•p.2)) (s,n.1)
      ((hasFDerivAt_fst (𝕜:=ℝ)).prodMk (((hasFDerivAt_snd (𝕜:=ℝ)).const_smul r).const_add x))
    change HasFDerivAt F _ (s,n.1) at hh
    simp [hh.fderiv,dirD]
  · exact (((hF.continuous_fderiv (by simp)).comp (continuous_const.prodMk cVal)).clm_comp cConst).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
private lemma fan_rad {u:ℝ×Vec→ ℝ} (hu:CD ℝ ∞ u) (x:Vec) {r:ℝ} (hr:0<r) (s:ℝ) :
    dirD (dirD (fan u x) (1,0)) (1,0) (r,s) = waveK (laplace (fun y=>u (s,y))) (r,x):=by
  let g:= fun y=>u (s,y)
  have hg:CD ℝ ∞ g:= hu.comp (contDiff_const.prodMk contDiff_id)
  rw [← deriv_deriv_slice_eq_dirD (fan_smth hu x)]
  simp_rw [fan_eq]
  change deriv (deriv (fun z=>waveK g (z,x))) r = _
  have hf:CD ℝ ∞ (fun a=>a*sphereSum g (a,x)):= contDiff_id.mul ((contDiff_sphSum hg).comp (contDiff_id.prodMk cdConst))
  have e:deriv (fun a=>waveK g (a,x)) = fun a=>(4*Real.pi)⁻¹ * deriv (fun z=>z*sphereSum g (z,x)) a:= funext fun a=>((hf.differentiable (by simp) a).hasDerivAt.const_mul _).deriv
  rw [e,(((contDiff_infty_iff_deriv.mp hf).2.differentiable (by simp) r).hasDerivAt.const_mul _).deriv,sphSum_radial_wave hg x hr]; rfl
private lemma fan_line {F:ℝ×ℝ→ ℝ} (h:CD ℝ ∞ F) (T s:ℝ) :
    HasDerivAt (fun a=>F (T-a,a)) (dirD F (0,1) (T-s,s)-dirD F (1,0) (T-s,s)) s:=by
  have hh:= (h.differentiable (by simp) (T-s,s)).hasFDerivAt.comp_hasDerivAt (f:=fun a:ℝ=>(T-a,a)) s
    (((dConst s T).sub (hasDerivAt_id s)).prodMk (hasDerivAt_id s))
  apply hh.congr_deriv
  unfold dirD
  rw [← map_sub]; congr 1; ext <;> simp
private lemma fan_trace {F:ℝ×ℝ→ ℝ} (h:CD ℝ ∞ F) (T s:ℝ) :
    HasDerivAt (fun a=>dirD F (1,0) (T-a,a)+dirD F (0,1) (T-a,a))
    (dirD (dirD F (0,1)) (0,1) (T-s,s)-dirD (dirD F (1,0)) (1,0) (T-s,s)) s:=by
  apply HasDerivAt.congr_deriv ((fan_line (contDiff_dirD h (1,0)) T s).add (fan_line (contDiff_dirD h (0,1)) T s))
  rw [dirD_comm h (1,0) (0,1)]; ring
private lemma fan_box {u:ℝ×Vec→ ℝ} (hu:CD ℝ ∞ u) (x:Vec) {r:ℝ} (hr:0<r) (s:ℝ) :
    dirD (dirD (fan u x) (0,1)) (0,1) (r,s) - dirD (dirD (fan u x) (1,0)) (1,0) (r,s) = waveK (fun y=>waveBox u (s,y)) (r,x):=by
  rw [fan_time hu,fan_time (contDiff_dirD hu _),fan_eq,fan_rad hu x hr]
  have h (n:Sphere):dirD (dirD u (1,0)) (1,0) (s,x+r•n.1) - laplace (fun y=>u (s,y)) (x+r•n.1) = waveBox u (s,x+r•n.1):=by rw [waveBox_eq hu,deriv_deriv_slice_eq_dirD hu]
  simp only [waveK,sphereSum,← mul_sub]
  have mapC:Cont (fun n:Sphere=>x + r•n.1):= continuous_const.add (continuous_subtype_val.const_smul r)
  have c₁:Cont (fun n:Sphere=>dirD (dirD u (1,0)) (1,0) (s,x+r•n.1)):= (contDiff_dirD (contDiff_dirD hu _) _).continuous.comp (continuous_const.prodMk mapC)
  have hg:CD ℝ ∞ (fun y=>u (s,y)):= hu.comp (contDiff_const.prodMk contDiff_id)
  have c₂:Cont (fun n:Sphere=>laplace (fun y=>u (s,y)) (x+r•n.1)):= (contDiff_laplace hg).continuous.comp mapC
  rw [← integral_sub (c₁.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)) (c₂.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))]
  · simp only [h]
theorem wave_mean_rep {u:ℝ×Vec→ ℝ} (hu:CD ℝ ∞ u) (x:Vec) {T:ℝ} (hT:0≤T) :
  u (T,x) = freeWave (fun y=>u (0,y)) (fun y=>dirD u (1,0) (0,y)) (T,x) + sourceWave (waveBox u) (T,x):=by
  let F:= fan u x
  let G:= fun a=>dirD F (1,0) (T-a,a)+dirD F (0,1) (T-a,a)
  let f:= fun a=>waveK (fun y=>waveBox u (a,y)) (T-a,x)
  have hF:= fan_smth hu x
  have hd (s:ℝ) (hs:s∈Ioo 0 T):HasDerivAt G (f s) s:=by rw [show f s = _ from (fan_box hu x (sub_pos.mpr hs.2) s).symm]; exact fan_trace hF T s
  have hc:Cont G:= ((contDiff_dirD hF _).continuous.comp ((continuous_const.sub cId).prodMk cId)).add ((contDiff_dirD hF _).continuous.comp ((continuous_const.sub cId).prodMk cId))
  have hf:Cont f:= (contDiff_sourceWaveKer (contDiff_waveBox hu)).continuous.comp (f:=fun a:ℝ=>((T,x),a)) (continuous_const.prodMk cId)
  have hi:= intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hT hc.continuousOn hd (hf.intervalIntegrable _ _)
  have hs (s r:ℝ):dirD F (1,0) (r,s) = deriv (fun a=>waveK (fun y=>u (s,y)) (a,x)) r:=by rw [← deriv_slice_eq_dirD (hF.differentiable (by simp))]; simp only [fan_eq]
  have he:G T = u (T,x):=by simp only [G,sub_self,hs,F,fan_time hu,fan_eq,waveK_zero,add_zero]; exact waveK_init_vel (hu.comp (contDiff_const.prodMk contDiff_id)) x
  have hb:G 0 = freeWave (fun y=>u (0,y)) (fun y=>dirD u (1,0) (0,y)) (T,x):=by simp only [G,subZero,hs,F,fan_time hu,fan_eq,freeWave]; congr 1; apply deriv_slice_eq_dirD; exact (contDiff_waveK (hu.comp (contDiff_const.prodMk contDiff_id))).differentiable (by simp)
  change sourceWave (waveBox u) (T,x) = G T - G 0 at hi
  linarith [he,hb]
end
end OAI.RVM
namespace OAI.RVM
section
private lemma k_sub {g h:Vec→ ℝ} (hg:Cont g) (hh:Cont h) (r:ℝ) (x:Vec):waveK (fun y=>g y-h y) (r,x) = waveK g (r,x)-waveK h (r,x):=by
  have hc:Cont (fun n:Sphere=>x+r•n.1):= continuous_const.add (continuous_subtype_val.const_smul r)
  have cg:Cont (fun n:Sphere=>g (x+r•n.1)):= hg.comp hc
  have ch:Cont (fun n:Sphere=>h (x+r•n.1)):= hh.comp hc
  simp only [waveK,sphereSum,integral_sub (cg.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)) (ch.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)),mul_sub]
private lemma sw_split {u g h:ℝ×Vec→ ℝ} (hg:CD ℝ ∞ g) (hh:CD ℝ ∞ h) {T:ℝ} (hT:0≤T) (x:Vec) (he:∀ a∈Ioo 0 T,∀ y,u (a,y)=g (a,y)-h (a,y)):sourceWave u (T,x) = sourceWave g (T,x)-sourceWave h (T,x):=by
  have hi (v:ℝ×Vec→ ℝ) (hv:CD ℝ ∞ v):IntervalIntegrable (fun s=>sourceWaveKer v ((T,x),s)) volume 0 T:= ((contDiff_sourceWaveKer hv).continuous.comp (f:=fun a:ℝ=>((T,x),a)) (continuous_const.prodMk cId)).intervalIntegrable (μ:=volume) 0 T
  unfold sourceWave volterra
  rw [← intervalIntegral.integral_sub (hi g hg) (hi h hh)]
  apply intervalIntegral.integral_congr_uIoo
  intro s hs
  change waveK (fun y=>u (s,y)) (T-s,x) = _
  rw [funext (he s (by simpa only [uIoo_of_le hT] using hs))]
  exact k_sub (hg.continuous.comp (continuous_const.prodMk cId)) (hh.continuous.comp (continuous_const.prodMk cId)) _ _
private lemma sw_neg (g:ℝ×Vec→ ℝ) (T:ℝ) (x:Vec):sourceWave (fun p=>-g p) (T,x) = -sourceWave g (T,x):=by simp [sourceWave,volterra,sourceWaveKer,waveK,sphereSum,integral_neg]
lemma maxwell_elec_pot_representation {E B j:Field} {ρ:ℝ×Vec→ ℝ} {T:ℝ}
    (hE:CD ℝ ∞ E) (hB:CD ℝ ∞ B) (hj:CD ℝ ∞ j)
    (hρ:CD ℝ ∞ ρ) (hT:0≤T)
    (hEt:∀ r∈Icc 0 T,∀ x,dirD E (1,0) (r,x)=spaceCurl B (r,x)-j (r,x))
    (hBt:∀ r∈Ioo 0 T,∀ x,dirD B (1,0) (r,x) = -spaceCurl E (r,x))
    (hDiv:∀ r∈Ioo 0 T,∀ x,divergence (fun y=>E (r,y)) x=ρ (r,x))
    (x:Vec) (i:Fin 3) :
    E (T,x) i = freeWave (fun y=>E (0,y) i) (fun y=>spaceCurl B (0,y) i) (T,x) +
      elecPotComp ρ j i (T,x):=by
  have hρ':= contDiff_dirD hρ (0,basis i)
  have hj':= contDiff_dirD (contDiff_comp hj i) (1,0)
  have he:= wave_mean_rep (contDiff_comp hE i) x hT
  have hsrc:= sw_split (u:=waveBox (fun p=>E p i)) hρ'.neg hj' hT x (fun s hs y=>by
    rw [maxwell_elec_wave hE hB hj (fun s hs=>hEt s ⟨hs.1.le,hs.2.le⟩) hBt hDiv hs,dirD_comp (hj.differentiable (by simp))]; simp [dirD_sp_slice (hρ.differentiable (by simp))])
  rw [hsrc,sw_neg] at he
  simp only [freeWave,dirD_comp (hE.differentiable (by simp)),hEt 0 ⟨le_rfl,hT⟩,PiLp.sub_apply] at he
  rw [k_sub (contDiff_comp (contDiff_field_slice (contDiff_spaceCurl hB) 0) i).continuous (contDiff_comp (contDiff_field_slice hj 0) i).continuous] at he
  rw [elecPotComp]; unfold freeWave; linarith
lemma maxwell_mag_pot_representation {E B j:Field} {T:ℝ}
    (hE:CD ℝ ∞ E) (hB:CD ℝ ∞ B) (hj:CD ℝ ∞ j) (hT:0≤T)
    (hEt:∀ r∈Ioo 0 T,∀ x,dirD E (1,0) (r,x)=spaceCurl B (r,x)-j (r,x))
    (hBt:∀ r∈Icc 0 T,∀ x,dirD B (1,0) (r,x) = -spaceCurl E (r,x))
    (hDiv:∀ r∈Ioo 0 T,∀ x,divergence (fun y=>B (r,y)) x=0)
    (x:Vec) (i:Fin 3) :
    B (T,x) i = freeWave (fun y=>B (0,y) i) (fun y=>-spaceCurl E (0,y) i) (T,x) +
      magPotComp j i (T,x):=by
  have hsrc:= sw_split (u:=waveBox (fun p=>B p i)) (contDiff_dirD (contDiff_comp hj (curlB i)) (0,basis (curlA i))) (contDiff_dirD (contDiff_comp hj (curlA i)) (0,basis (curlB i))) hT x (fun s hs y=>by
    rw [maxwell_mag_wave hE hB hj hEt (fun s hs=>hBt s ⟨hs.1.le,hs.2.le⟩) hDiv hs]; simp only [dirD_comp (hj.differentiable (by simp))]; rfl)
  have he:= wave_mean_rep (contDiff_comp hB i) x hT
  rw [hsrc] at he
  simp only [dirD_comp (hB.differentiable (by simp)),hBt 0 ⟨le_rfl,hT⟩,PiLp.neg_apply] at he
  rwa [magPotComp]
end
end OAI.RVM
section
namespace OAI.RVMS
section
variable {ι:Type} [Fintype ι] {σ:Species ι} {s:Solution ι} {d:Datum ι} {H:ℝ}
structure ClsUpTo (σ:Species ι) (s:Solution ι) (H:ℝ):Prop where
  f1:∀ b,CDOn ℝ 1 (s.f b) partHalfSpace
  E1:CDOn ℝ 1 s.E fieldHalfSpace
  B1:CDOn ℝ 1 s.B fieldHalfSpace
  compact:CptOnFinHors s
  eq:EquationsBef σ s H
lemma kerSlice_VB_bef (hs:ClsUpTo σ s H) (b:ι) :
    MomentDivision.VB (kerSlice σ s b) H:=by
  refine ⟨hs.f1 b,(contDiffOn_const (c:=σ.kappa b)).smul hs.E1,
    (contDiffOn_const (c:=σ.kappa b)).smul hs.B1,trivial,trivial,
    trivial,sourceSlice_cpt hs.compact b,?_,trivial⟩
  intro r hr hrH z v
  simp only [kerSlice,RVM.cross_smul_right,← smul_add]
  have hd:DiffAt ℝ (s.f b) (r,z,v) :=
    RVM.part_diffAt_pos (s:=sourceSlice s b) (hs.f1 b) hr z v
  rw [RVM.full_diral_der hd]
  have h:= (hs.eq r hr.le hrH).1 b z v
  rwa [derivWithin_of_mem_nhds (Ici_mem_nhds hr)] at h
lemma totalMoms_pos_bef (hs:ClsUpTo σ s H) (hm:SmthOnFinHors s)
    {p:ℝ×Vec} (hp:0 < p.1) :
    CDAt ℝ ∞ (totalRho σ s) p ∧ CDAt ℝ ∞ (totalCurr σ s) p:=by
  have h:= fun b=>RVM.SmthOnFinHors.moms_pos (kerSlice_smth (σ:=σ) hm b)
    (sourceSlice_cpt hs.compact b) hp
  constructor
  · exact ContDiffAt.sum (fun b _=>(cdaConst (c:=σ.weight b)).mul (h b).1)
  · exact ContDiffAt.sum (fun b _=>(cdaConst (c:=σ.weight b)).smul (h b).2)
lemma shift_maxwell_bef (hs:ClsUpTo σ s H) (hm:SmthOnFinHors s) {a t:ℝ}
    (ha:0<a) (ht:0≤t) (htH:a+t<H) (x:Vec) :
    RVM.dirD (RVM.posTimeShift a s.E) (1,0) (t,x) =
      RVM.spaceCurl (RVM.posTimeShift a s.B) (t,x) - RVM.posTimeShift a (totalCurr σ s) (t,x) ∧
    RVM.dirD (RVM.posTimeShift a s.B) (1,0) (t,x) = -RVM.spaceCurl (RVM.posTimeShift a s.E) (t,x) ∧
    RVM.divergence (fun y=>RVM.posTimeShift a s.E (t,y)) x =
      RVM.posTimeShift a (totalRho σ s) (t,x) ∧
    RVM.divergence (fun y=>RVM.posTimeShift a s.B (t,y)) x = 0:=by
  have hat:0<a+t:=by linarith
  have hm':= fieldOnly_smth hm
  have heq:= hs.eq (a+t) hat.le htH
  have hE:= RVM.field_diffAt_pos hs.E1 hat x
  have hB:= RVM.field_diffAt_pos hs.B1 hat x
  have he:= heq.2.1 x
  have hb:= heq.2.2.1 x
  rw [derivWithin_of_mem_nhds (Ici_mem_nhds hat),RVM.deriv_time_slice hE] at he
  rw [derivWithin_of_mem_nhds (Ici_mem_nhds hat),RVM.deriv_time_slice hB] at hb
  have hcE:= RVM.spaceCurl_posTimeShift ha ht (F:=s.E) (fun p hp=>(hm'.field_pos hp).1) x
  have hcB:= RVM.spaceCurl_posTimeShift ha ht (F:=s.B) (fun p hp=>(hm'.field_pos hp).2) x
  have hsE:(fun y=>RVM.posTimeShift a s.E (t,y))=(fun y=>s.E (a+t,y)) :=
    funext (RVM.posTimeShift_eq ha ht s.E)
  have hsB:(fun y=>RVM.posTimeShift a s.B (t,y))=(fun y=>s.B (a+t,y)) :=
    funext (RVM.posTimeShift_eq ha ht s.B)
  change fderiv ℝ s.E (a+t,x) (1,0) - curl (fun y=>s.B (a+t,y)) x = -totalCurr σ s (a+t,x) at he
  change fderiv ℝ s.B (a+t,x) (1,0) + curl (fun y=>s.E (a+t,y)) x = 0 at hb
  refine ⟨?_,?_,?_,?_⟩
  · unfold RVM.dirD
    rw [RVM.fderiv_posTimeShift ha ht x hE,hcB,RVM.posTimeShift_eq ha ht]
    change _ = curl (fun y=>s.B (a+t,y)) x - _
    exact (sub_eq_iff_eq_add.mp he).trans (by abel)
  · unfold RVM.dirD
    rw [RVM.fderiv_posTimeShift ha ht x hB,hcE]
    change _ = -curl (fun y=>s.E (a+t,y)) x
    exact eq_neg_of_add_eq_zero_left hb
  · rw [hsE,RVM.posTimeShift_eq ha ht]
    exact heq.2.2.2.1 x
  · rw [hsB]
    exact heq.2.2.2.2 x
private lemma species_pot {a T:ℝ} {x:Vec} (ha:0<a) (hT:0<T)
    (c:ι→ ℝ) {M D:ι→ Vec→ ℝ} {F:ι→ Vec→ Vec}
    (hm:∀ b,IntegrableOn (M b) (ball 0 T)) (hd:∀ b,IntegrableOn (D b) (ball 0 T))
    (he:∀ b z,z≠0→ ‖z‖<T→ M b z = D b z - RVM.divergence (F b) (x+z))
    (hf:∀ b,CDOn ℝ 1 (F b) (RVM.retSpaceDomain (a+T) x))
    (hz:∀ b,Tendsto (fun r:ℝ=>∫ n:RVM.Sphere,r^2*RVM.dot n.1 (F b (x+r•n.1)) ∂(RVM.surfμ)) (𝓝[>] 0) (𝓝 0)) :
    (∫ z in ball (0:Vec) T,∑ b,c b * M b z) = ∑ b,c b * ((∫ z in ball (0:Vec) T,D b z) -
      ∫ n:RVM.Sphere,T^2*RVM.dot n.1 (F b (x+T•n.1)) ∂(RVM.surfμ)):=by
  rw [integral_finsetSum _ (fun b _=>(hm b).const_mul _)]
  apply Finset.sum_congr rfl; intro b _; rw [integral_const_mul]; exact congrArg _
    (MomentDivision.phys_flux_intg ha hT (hm b) (hd b) (he b) (hf b) (hz b))
theorem species_sh_elec_representation_bef (hs:ClsUpTo σ s H) (hm:SmthOnFinHors s)    {a T:ℝ} (ha:0<a) (hT:0<T) (hH:a+T<H) (x:Vec) (i:Fin 3) :
    s.E (a+T,x) i =
      RVM.freeWave (fun y=>s.E (a,y) i) (fun y=>RVM.curl (fun z=>s.B (a,z)) y i) (T,x) +
      (4*Real.pi)⁻¹ * ∑ b,σ.weight b *
        ((∫ z in ball (0:Vec) T,RVM.retElecDens (kerSlice σ s b) (a+T) x (x+z) i) -
          ∫ n:RVM.Sphere,T^2*RVM.dot n.1
            (RVM.retElecFlux (kerSlice σ s b) (a+T) x i (x+T•n.1)) ∂(RVM.surfμ)) -
      (4*Real.pi)⁻¹ * (∫ n:RVM.Sphere,T*n.1 i*totalRho σ s (a,x+T•n.1) ∂(RVM.surfμ)) -
      RVM.waveK (fun y=>totalCurr σ s (a,y) i) (T,x):=by
  have hm':= fieldOnly_smth hm
  have hρ:= RVM.contDiff_posTimeShift ha (fun p hp=>(totalMoms_pos_bef hs hm hp).1)
  have hj:= RVM.contDiff_posTimeShift ha (fun p hp=>(totalMoms_pos_bef hs hm hp).2)
  have hE:= RVM.contDiff_posTimeShift ha (fun p hp=>(hm'.field_pos hp).1)
  have hB:= RVM.contDiff_posTimeShift ha (fun p hp=>(hm'.field_pos hp).2)
  have hh:= RVM.maxwell_elec_pot_representation hE hB hj hρ hT.le
    (fun r hr y=>(shift_maxwell_bef hs hm ha hr.1 (by linarith [hr.2]) y).1)
    (fun r hr y=>(shift_maxwell_bef hs hm ha hr.1.le (by linarith [hr.2]) y).2.1)
    (fun r hr y=>(shift_maxwell_bef hs hm ha hr.1.le (by linarith [hr.2]) y).2.2.1) x i
  rw [RVM.posTimeShift_eq ha hT.le,RVM.elecPotComp_ball hρ hj hT] at hh
  change _ = _ + ((4*Real.pi)⁻¹ * (∫ z in ball (0:Vec) T,
      RVM.elecMomDens (RVM.posTimeShift a (totalRho σ s))
        (RVM.posTimeShift a (totalCurr σ s)) T x i z) - _ - _) at hh
  have hVB:= fun b=>kerSlice_VB_bef hs b
  have hsm:= fun b=>kerSlice_smth (σ:=σ) hm b
  have hmom:= fun b=>MomentDivision.contDiff_sh_moms_bef (hVB b) (hsm b) ha
  rw [shift_totalRho,shift_totalCurr] at hh
  simp_rw [elecMomDens_finsum σ.weight (fun b=>(hmom b).1) (fun b=>(hmom b).2)] at hh
  rw [species_pot ha hT σ.weight (F:=fun b=>RVM.retElecFlux (kerSlice σ s b) (a+T) x i)
    (D:=fun b z=>RVM.retElecDens (kerSlice σ s b) (a+T) x (x+z) i)
    (fun b=>RVM.intOn_elecMomDens (hmom b).1 (hmom b).2 hT.le x i)
    (fun b=>(PiLp.proj 2 (𝕜:=ℝ) (fun _:Fin 3=>ℝ) i).integrable_comp
      (RVM.intOn_retElecDens_le (hVB b).1 (hVB b).2.1 (hVB b).2.2.1 (hVB b).2.2.2.2.2.2.1 hT.le (by linarith) x))
    (fun b _ h₀ hz=>MomentDivision.elecMomDens_actual_bef (hVB b) (hsm b) ha hH x i h₀ hz)
    (fun b=>RVM.contDiffOn_ret_flux (hVB b).1 (hVB b).2.2.2.2.2.2.1 (by linarith) x i)
    (fun b=>RVM.ret_flux_tip (hVB b).1 (hVB b).2.2.2.2.2.2.1 (by linarith) x i)] at hh
  have h0:∀ (F:ℝ×Vec→ ℝ) (y:Vec),RVM.posTimeShift a F (0,y) = F (a,y):= fun F y=>by
    rw [RVM.posTimeShift_eq ha le_rfl,add_zero]
  have h0v:∀ (F:RVM.Field) (y:Vec),RVM.posTimeShift a F (0,y) = F (a,y):= fun F y=>by
    rw [RVM.posTimeShift_eq ha le_rfl,add_zero]
  have hc:= fun y=>RVM.spaceCurl_posTimeShift ha le_rfl (F:=s.B)
    (fun p hp=>(hm'.field_pos hp).2) y
  simp only [add_zero] at hc
  simp only [fieldOnly,hc,h0v,RVM.shiftedRho,RVM.shCurr,h0] at hh
  rw [hh]
  simp only [totalRho,totalCurr,kerSlice]
  ring
theorem species_sh_mag_representation_bef (hs:ClsUpTo σ s H) (hm:SmthOnFinHors s)
    {a T:ℝ} (ha:0<a) (hT:0<T) (hH:a+T<H) (x:Vec) (i:Fin 3) :
    s.B (a+T,x) i =
      RVM.freeWave (fun y=>s.B (a,y) i) (fun y=>-RVM.curl (fun z=>s.E (a,z)) y i) (T,x) +
      (4*Real.pi)⁻¹ * ∑ b,σ.weight b *
        ((∫ z in ball (0:Vec) T,RVM.retMagDens (kerSlice σ s b) (a+T) x (x+z) i) -
          ∫ n:RVM.Sphere,T^2*RVM.dot n.1
            (RVM.retMagFlux (kerSlice σ s b) (a+T) x i (x+T•n.1)) ∂(RVM.surfμ)) +
      (4*Real.pi)⁻¹ * (∫ n:RVM.Sphere,
        T*n.1 (RVM.curlA i)*totalCurr σ s (a,x+T•n.1) (RVM.curlB i) -
        T*n.1 (RVM.curlB i)*totalCurr σ s (a,x+T•n.1) (RVM.curlA i) ∂(RVM.surfμ)):=by
  have hm':= fieldOnly_smth hm
  have hj:= RVM.contDiff_posTimeShift ha (fun p hp=>(totalMoms_pos_bef hs hm hp).2)
  have hE:= RVM.contDiff_posTimeShift ha (fun p hp=>(hm'.field_pos hp).1)
  have hB:= RVM.contDiff_posTimeShift ha (fun p hp=>(hm'.field_pos hp).2)
  have hh:= RVM.maxwell_mag_pot_representation hE hB hj hT.le
    (fun r hr y=>(shift_maxwell_bef hs hm ha hr.1.le (by linarith [hr.2]) y).1)
    (fun r hr y=>(shift_maxwell_bef hs hm ha hr.1 (by linarith [hr.2]) y).2.1)
    (fun r hr y=>(shift_maxwell_bef hs hm ha hr.1.le (by linarith [hr.2]) y).2.2.2) x i
  rw [RVM.posTimeShift_eq ha hT.le,RVM.magPotComp_ball hj hT] at hh
  change _ = _ + ((4*Real.pi)⁻¹ * (∫ z in ball (0:Vec) T,
      RVM.magMomDens (RVM.posTimeShift a (totalCurr σ s)) T x i z) + _) at hh
  have hVB:= fun b=>kerSlice_VB_bef hs b
  have hsm:= fun b=>kerSlice_smth (σ:=σ) hm b
  have hmom:= fun b=>MomentDivision.contDiff_sh_moms_bef (hVB b) (hsm b) ha
  rw [shift_totalCurr] at hh
  simp_rw [magMomDens_finsum σ.weight (fun b=>(hmom b).2)] at hh
  rw [species_pot ha hT σ.weight (F:=fun b=>RVM.retMagFlux (kerSlice σ s b) (a+T) x i)
    (D:=fun b z=>RVM.retMagDens (kerSlice σ s b) (a+T) x (x+z) i)
    (fun b=>RVM.intOn_magMomDens (hmom b).2 T x i)
    (fun b=>(PiLp.proj 2 (𝕜:=ℝ) (fun _:Fin 3=>ℝ) i).integrable_comp
      (RVM.intOn_retMagDens_le (hVB b).1 (hVB b).2.1 (hVB b).2.2.1 (hVB b).2.2.2.2.2.2.1 hT.le (by linarith) x))
    (fun b _ h₀ hz=>MomentDivision.magMomDens_actual_bef (hVB b) (hsm b) ha hH x i h₀ hz)
    (fun b=>RVM.contDiffOn_retMag_flux (hVB b).1 (hVB b).2.2.2.2.2.2.1 (by linarith) x i)
    (fun b=>RVM.ret_mag_flux_tip (hVB b).1 (hVB b).2.2.2.2.2.2.1 (by linarith) x i)] at hh
  have h0v:∀ (F:RVM.Field) (y:Vec),RVM.posTimeShift a F (0,y) = F (a,y):= fun F y=>by
    rw [RVM.posTimeShift_eq ha le_rfl,add_zero]
  have hc:= fun y=>RVM.spaceCurl_posTimeShift ha le_rfl (F:=s.E)
    (fun p hp=>(hm'.field_pos hp).1) y
  simp only [add_zero] at hc
  simp only [fieldOnly,hc,h0v,RVM.shCurr] at hh
  rw [hh]
  simp only [totalCurr,kerSlice]
  ring
lemma totalRho_cont_slab_bef (hs:ClsUpTo σ s H) {T:ℝ} (hT:0≤ T) :
    ContOn (totalRho σ s) (Icc 0 T ×ˢ (univ:Set Vec)):=by
  have h:= fun b=>(MomentDivision.VB.regPart (kerSlice_VB_bef hs b)).rho_cont_slab hT
  exact continuousOn_finsetSum _ (fun b _=>(h b).const_smul (σ.weight b))
lemma totalCurr_cont_slab_bef (hs:ClsUpTo σ s H) {T:ℝ} (hT:0≤ T) :
    ContOn (totalCurr σ s) (Icc 0 T ×ˢ (univ:Set Vec)):=by
  have h:= fun b=>(MomentDivision.VB.regPart (kerSlice_VB_bef hs b)).curr_cont_slab hT
  exact continuousOn_finsetSum _ (fun b _=>(h b).const_smul (σ.weight b))
lemma contOn_msElecBdry_bef (hs:ClsUpTo σ s H) (hm:SmthOnFinHors s)
    {T:ℝ} (hT:0<T) (x:Vec) (i:Fin 3) :
    ContOn (msElecBdry σ s T x i) (Icc 0 (T/2)):=by
  have hc:= hs.compact
  have hE:CDOn ℝ ∞ s.E (Icc 0 T ×ˢ (univ:Set Vec)):= (hm T hT.le).2.1.mono (fun p hp=>hp.1)
  have hB:CDOn ℝ ∞ s.B (Icc 0 T ×ˢ (univ:Set Vec)):= (hm T hT.le).2.2.mono (fun p hp=>hp.1)
  have hcurl:= (PiLp.proj 2 (𝕜:=ℝ) (fun _:Fin 3=>ℝ) i).continuous.comp_continuousOn
    (RVM.contOn_slab_curl hT (hB.of_le (by decide)))
  have hfree:= (RVM.contOn_freeWave_slab hT hE hcurl x i).mono
    (show Icc 0 (T/2) ⊆ Icc 0 T from fun a ha=>⟨ha.1,by linarith [ha.2]⟩)
  have hflux:∀ b,ContOn (fun a:ℝ=>∫ n:RVM.Sphere,(T-a)^2*RVM.dot n.1
      (RVM.retElecFlux (kerSlice σ s b) T x i (x+(T-a)•n.1)) ∂(RVM.surfμ)) (Icc 0 (T/2)):=by
    intro b
    have hfl:= RVM.contOn_elec_flux_bdry (s:=kerSlice σ s b) (hs.f1 b)
      (sourceSlice_cpt hc b) hT x i
    have hdot:= (RVM.contDiff_dot_pair (k:=1)).continuous.comp_continuousOn
      (continuous_snd.continuousOn.prodMk hfl)
    exact RVM.contOn_intg_sph
      ((((continuousOn_const (c:=T)).sub continuous_fst.continuousOn).pow 2).mul hdot)
  have hfl':= continuousOn_finsetSum Finset.univ (fun b _=>(hflux b).const_smul (σ.weight b))
  have hrho:= RVM.contOn_cone_bdry_comp hT (totalRho_cont_slab_bef hs hT.le) x
  have hni:Cont (fun p:ℝ×Vec=>p.2 i) :=
    (PiLp.proj 2 (𝕜:=ℝ) (fun _:Fin 3=>ℝ) i).continuous.comp cSnd
  have hrho':= RVM.contOn_intg_sph
    ((((continuousOn_const (c:=T)).sub continuous_fst.continuousOn).mul hni.continuousOn).mul hrho)
  have hj:= RVM.contOn_cone_bdry_comp hT (totalCurr_cont_slab_bef hs hT.le) x
  have hji:= (PiLp.proj 2 (𝕜:=ℝ) (fun _:Fin 3=>ℝ) i).continuous.comp_continuousOn hj
  have hj':= RVM.contOn_intg_sph hji
  have hall:= ((hfree.sub (hfl'.const_smul ((4*Real.pi)⁻¹))).sub
    (hrho'.const_smul ((4*Real.pi)⁻¹))).sub
      ((((continuousOn_const (c:=T)).sub continuousOn_id).mul hj').const_smul ((4*Real.pi)⁻¹))
  refine hall.congr (fun a _=>?_)
  simp only [msElecBdry,RVM.waveK,RVM.sphereSum,Pi.smul_apply,smulMul,
    Pi.sub_apply,Pi.mul_apply,id]
  rfl
theorem species_elec_phys_representation_bef (hs:ClsUpTo σ s H) (hm:SmthOnFinHors s)
    {T:ℝ} (hT:0<T) (hTH:T<H) (x:Vec) (i:Fin 3) :
    s.E (T,x) i = msElecBdry σ s T x i 0 +
      (4*Real.pi)⁻¹ * ∑ b,σ.weight b *
        (∫ z in ball (0:Vec) T,RVM.retElecDens (kerSlice σ s b) T x (x+z) i):=by
  have hc:= hs.compact
  have hD:∀ b,IntegrableOn (fun z=>RVM.retElecDens (kerSlice σ s b) T x (x+z) i)
      (ball (0:Vec) T):= fun b=>
    (PiLp.proj 2 (𝕜:=ℝ) (fun _:Fin 3=>ℝ) i).integrable_comp
      (RVM.intOn_retElecDens_le (s:=kerSlice σ s b) (hs.f1 b) ((contDiffOn_const (c:=σ.kappa b)).smul hs.E1)
        ((contDiffOn_const (c:=σ.kappa b)).smul hs.B1) (sourceSlice_cpt hc b) hT.le le_rfl x)
  have hsum:= tendsto_finsetSum Finset.univ (fun b _=>
    (RVM.intg_ball_rad_tendsto hT (hD b)).const_mul (σ.weight b))
  have hlim:= (RVM.tendsto_right_of_contOn_Icc (show 0<T/2 by linarith)
    (contOn_msElecBdry_bef hs hm hT x i)).add (hsum.const_mul ((4*Real.pi)⁻¹))
  have heq:(fun a:ℝ=>msElecBdry σ s T x i a + (4*Real.pi)⁻¹ * ∑ b,σ.weight b *
      (∫ z in ball (0:Vec) (T-a),RVM.retElecDens (kerSlice σ s b) T x (x+z) i)) =ᶠ[𝓝[>] (0:ℝ)]
      (fun _=>s.E (T,x) i):=by
    filter_upwards [Ioo_mem_nhdsGT hT] with a ha
    have he:= species_sh_elec_representation_bef hs hm ha.1 (show 0<T-a by linarith [ha.2]) (by linarith) x i
    rw [show a+(T-a)=T by ring] at he
    rw [he]
    simp only [msElecBdry,mul_sub,Finset.sum_sub_distrib]
    ring
  exact tendsto_nhds_unique (hlim.congr' heq) tendsto_const_nhds |>.symm
lemma contOn_msMagBdry_bef (hs:ClsUpTo σ s H) (hm:SmthOnFinHors s)
    {T:ℝ} (hT:0<T) (x:Vec) (i:Fin 3) :
    ContOn (msMagBdry σ s T x i) (Icc 0 (T/2)):=by
  have hc:= hs.compact
  have hE:CDOn ℝ ∞ s.E (Icc 0 T ×ˢ (univ:Set Vec)):= (hm T hT.le).2.1.mono (fun p hp=>hp.1)
  have hB:CDOn ℝ ∞ s.B (Icc 0 T ×ˢ (univ:Set Vec)):= (hm T hT.le).2.2.mono (fun p hp=>hp.1)
  have hcurl:= ((PiLp.proj 2 (𝕜:=ℝ) (fun _:Fin 3=>ℝ) i).continuous.comp_continuousOn
    (RVM.contOn_slab_curl hT (hE.of_le (by decide)))).neg
  have hfree:= (RVM.contOn_freeWave_slab hT hB hcurl x i).mono
    (show Icc 0 (T/2) ⊆ Icc 0 T from fun a ha=>⟨ha.1,by linarith [ha.2]⟩)
  have hflux:∀ b,ContOn (fun a:ℝ=>∫ n:RVM.Sphere,(T-a)^2*RVM.dot n.1
      (RVM.retMagFlux (kerSlice σ s b) T x i (x+(T-a)•n.1)) ∂(RVM.surfμ)) (Icc 0 (T/2)):=by
    intro b
    have hfl:= RVM.contOn_mag_flux_bdry (s:=kerSlice σ s b) (hs.f1 b)
      (sourceSlice_cpt hc b) hT x i
    have hdot:= (RVM.contDiff_dot_pair (k:=1)).continuous.comp_continuousOn
      (continuous_snd.continuousOn.prodMk hfl)
    exact RVM.contOn_intg_sph
      ((((continuousOn_const (c:=T)).sub continuous_fst.continuousOn).pow 2).mul hdot)
  have hfl':= continuousOn_finsetSum Finset.univ (fun b _=>(hflux b).const_smul (σ.weight b))
  have hj:= RVM.contOn_cone_bdry_comp hT (totalCurr_cont_slab_bef hs hT.le) x
  have hterm (j k:Fin 3):= (((continuousOn_const (c:=T)).sub continuous_fst.continuousOn).mul
    (((PiLp.proj 2 (𝕜:=ℝ) (fun _:Fin 3=>ℝ) j).continuous.comp cSnd).continuousOn)).mul
      ((PiLp.proj 2 (𝕜:=ℝ) (fun _:Fin 3=>ℝ) k).continuous.comp_continuousOn hj)
  have hj':= RVM.contOn_intg_sph ((hterm (RVM.curlA i) (RVM.curlB i)).sub (hterm (RVM.curlB i) (RVM.curlA i)))
  have hall:= (hfree.sub (hfl'.const_smul ((4*Real.pi)⁻¹))).add (hj'.const_smul ((4*Real.pi)⁻¹))
  refine hall.congr (fun a _=>?_)
  simp only [msMagBdry,Pi.smul_apply,smulMul]
  rfl
theorem species_mag_phys_representation_bef (hs:ClsUpTo σ s H) (hm:SmthOnFinHors s)
    {T:ℝ} (hT:0<T) (hTH:T<H) (x:Vec) (i:Fin 3) :
    s.B (T,x) i = msMagBdry σ s T x i 0 +
      (4*Real.pi)⁻¹ * ∑ b,σ.weight b *
        (∫ z in ball (0:Vec) T,RVM.retMagDens (kerSlice σ s b) T x (x+z) i):=by
  have hc:= hs.compact
  have hD:∀ b,IntegrableOn (fun z=>RVM.retMagDens (kerSlice σ s b) T x (x+z) i)
      (ball (0:Vec) T):= fun b=>
    (PiLp.proj 2 (𝕜:=ℝ) (fun _:Fin 3=>ℝ) i).integrable_comp
      (RVM.intOn_retMagDens_le (s:=kerSlice σ s b) (hs.f1 b)
        ((contDiffOn_const (c:=σ.kappa b)).smul hs.E1)
        ((contDiffOn_const (c:=σ.kappa b)).smul hs.B1) (sourceSlice_cpt hc b) hT.le le_rfl x)
  have hsum:= tendsto_finsetSum Finset.univ (fun b _=>
    (RVM.intg_ball_rad_tendsto hT (hD b)).const_mul (σ.weight b))
  have hlim:= (RVM.tendsto_right_of_contOn_Icc (show 0<T/2 by linarith)
    (contOn_msMagBdry_bef hs hm hT x i)).add (hsum.const_mul ((4*Real.pi)⁻¹))
  have heq:(fun a:ℝ=>msMagBdry σ s T x i a + (4*Real.pi)⁻¹ * ∑ b,σ.weight b *
      (∫ z in ball (0:Vec) (T-a),RVM.retMagDens (kerSlice σ s b) T x (x+z) i)) =ᶠ[𝓝[>] (0:ℝ)]
      (fun _=>s.B (T,x) i):=by
    filter_upwards [Ioo_mem_nhdsGT hT] with a ha
    have he:= species_sh_mag_representation_bef hs hm ha.1 (show 0<T-a by linarith [ha.2]) (by linarith) x i
    rw [show a+(T-a)=T by ring] at he
    rw [he]
    simp only [msMagBdry,mul_sub,Finset.sum_sub_distrib]
    ring
  exact tendsto_nhds_unique (hlim.congr' heq) tendsto_const_nhds |>.symm
def msCutoff (τ H:ℝ) (s:Solution ι):Solution ι :=
  ⟨fun b=>RVM.upperTimeExtend τ H (s.f b),RVM.upperTimeExtend τ H s.E,RVM.upperTimeExtend τ H s.B⟩
omit [Fintype ι] in
lemma msCutoff_eq {τ t:ℝ} (hτH:τ < H) (ht:t≤ τ) (s:Solution ι) :
    (∀ b z,(msCutoff τ H s).f b (t,z)=s.f b (t,z)) ∧
    (∀ x,(msCutoff τ H s).E (t,x)=s.E (t,x)) ∧
    (∀ x,(msCutoff τ H s).B (t,x)=s.B (t,x)) :=
  ⟨fun b=>RVM.upperTimeExtend_eq hτH ht (s.f b),RVM.upperTimeExtend_eq hτH ht s.E,
    RVM.upperTimeExtend_eq hτH ht s.B⟩
lemma SmthClsPrefix.msCutoff_smth (hs:SmthClsPrefix σ d s H) {τ:ℝ} (hτH:τ < H) :
    SmthOnFinHors (msCutoff τ H s):=by
  intro T _hT
  exact ⟨fun b=>(RVM.contDiffOn_upperTimeExtend hτH (hs.f_smooth b)).mono (fun _ hp=>hp.1),
    (RVM.contDiffOn_upperTimeExtend hτH hs.E_smooth).mono (fun _ hp=>hp.1),
    (RVM.contDiffOn_upperTimeExtend hτH hs.B_smooth).mono (fun _ hp=>hp.1)⟩
lemma msCutoff_equations {τ:ℝ} (hτH:τ < H) (hs:EquationsBef σ s H) :
    EquationsBef σ (msCutoff τ H s) τ:=by
  intro t ht htτ
  have hh:= hs t ht (htτ.trans hτH)
  have hf (b:ι) (x v:Vec):= RVM.derivWithin_upperTimeExtend hτH htτ (s.f b) (x,v) (Ici 0)
  have hE (x:Vec):= RVM.derivWithin_upperTimeExtend hτH htτ s.E x (Ici 0)
  have hB (x:Vec):= RVM.derivWithin_upperTimeExtend hτH htτ s.B x (Ici 0)
  simp only [msCutoff]
  simp only [hf,hE,hB]
  simpa only [RVM.upperTimeExtend,RVM.upperTimeCut_one hτH htτ.le,one_smul] using hh
lemma SmthClsPrefix.msCutoff_clsUpTo (hs:SmthClsPrefix σ d s H) {τ:ℝ}
    (hτH:τ < H):ClsUpTo σ (msCutoff τ H s) τ:=by
  refine ⟨fun b=>(RVM.contDiffOn_upperTimeExtend hτH (hs.f_smooth b)).of_le (by decide),
    (RVM.contDiffOn_upperTimeExtend hτH hs.E_smooth).of_le (by decide),
    (RVM.contDiffOn_upperTimeExtend hτH hs.B_smooth).of_le (by decide),?_,
    msCutoff_equations hτH hs.equations⟩
  obtain ⟨K,hK,hk⟩:= hs.compact
  intro T _hT
  refine ⟨K,hK,?_⟩
  intro b t ht
  by_cases htH:t≤ H
  · exact (tsupport_smul_subset_right (fun _:Phase=>RVM.upperTimeCut τ H t)
      (fun z=>s.f b (t,z))).trans (hk b t ⟨ht.1,htH⟩)
  · simp only [msCutoff,RVM.upperTimeExtend,
      RVM.upperTimeCut_zero hτH (show (τ+H)/2≤ t by linarith),zero_smul]
    change tsupport (0:Phase→ ℝ) ⊆ K
    simp only [tsupport_zero,empty_subset]
lemma vec_of_comps {F U:Vec} {g:ι→ Vec} {c:ι→ ℝ}
    (he:∀ i:Fin 3,F i = U i + (4*Real.pi)⁻¹ * ∑ b,c b * g b i) :
    F = U + ∑ b,c b•((4*Real.pi)⁻¹•g b):=by
  ext i
  rw [he,PiLp.add_apply,vec_finsum_apply,Finset.mul_sum]
  congr 1; apply Finset.sum_congr rfl; intro b _
  simp only [PiLp.smul_apply,smulMul]; ring
theorem SmthClsPrefix.ms_phys_vectors (hs:SmthClsPrefix σ d s H) {t:ℝ}
    (ht:0<t) (htH:t<H) (x:Vec) :
    (s.E (t,x)=msElecBdryField σ (msDatumBdrySol d) t x + ∑ b,σ.weight b •
      ((4*Real.pi)⁻¹•∫ z in ball (0:Vec) t,RVM.retElecDens (kerSlice σ s b) t x (x+z))) ∧
    (s.B (t,x)=msMagBdryField σ (msDatumBdrySol d) t x + ∑ b,σ.weight b •
      ((4*Real.pi)⁻¹•∫ z in ball (0:Vec) t,RVM.retMagDens (kerSlice σ s b) t x (x+z))) ∧
    (∀ b,IntegrableOn (fun z=>RVM.retElecDens (kerSlice σ s b) t x (x+z)) (ball (0:Vec) t)) ∧
    (∀ b,IntegrableOn (fun z=>RVM.retMagDens (kerSlice σ s b) t x (x+z)) (ball (0:Vec) t)):=by
  let τ:= (t+H)/2
  have htτ:t<τ:=by dsimp [τ]; linarith
  have hτH:τ<H:=by dsimp [τ]; linarith
  have hτ0:0≤τ:= ht.le.trans htτ.le
  let a:= msCutoff τ H s
  have ha:ClsUpTo σ a τ:= hs.msCutoff_clsUpTo hτH
  have ham:SmthOnFinHors a:= hs.msCutoff_smth hτH
  have h0:= msCutoff_eq hτH hτ0 s
  have hf0:∀ b z,a.f b (0,z)=(msDatumBdrySol d).f b (0,z):= fun b z=>
    (h0.1 b z).trans (hs.initial_f b z)
  have hE0:∀ x,a.E (0,x)=(msDatumBdrySol d).E (0,x):= fun x=>(h0.2.1 x).trans (hs.initial_E x)
  have hB0:∀ x,a.B (0,x)=(msDatumBdrySol d).B (0,x):= fun x=>(h0.2.2 x).trans (hs.initial_B x)
  have hdens (b:ι) (z:Vec) :
      RVM.retElecDens (kerSlice σ a b) t x (x+z)=RVM.retElecDens (kerSlice σ s b) t x (x+z):=by
    have hh:= msCutoff_eq hτH ((sub_le_self t (norm0 (x-(x+z)))).trans htτ.le) s
    unfold RVM.retElecDens
    simp only [RVM.coneRadius,kerSlice,hh.1,hh.2.1,hh.2.2,a]
  have hmdens (b:ι) (z:Vec) :
      RVM.retMagDens (kerSlice σ a b) t x (x+z)=RVM.retMagDens (kerSlice σ s b) t x (x+z):=by
    simp only [RVM.retMagDens,hdens]
  have hie (b:ι):= RVM.intOn_retElecDens_le (s:=kerSlice σ a b) (ha.f1 b)
    ((contDiffOn_const (c:=σ.kappa b)).smul ha.E1) ((contDiffOn_const (c:=σ.kappa b)).smul ha.B1)
    (sourceSlice_cpt ha.compact b) ht.le le_rfl x
  have hib (b:ι):= RVM.intOn_retMagDens_le (s:=kerSlice σ a b) (ha.f1 b)
    ((contDiffOn_const (c:=σ.kappa b)).smul ha.E1) ((contDiffOn_const (c:=σ.kappa b)).smul ha.B1)
    (sourceSlice_cpt ha.compact b) ht.le le_rfl x
  have hproj:∀ (F:Vec→ Vec) (hF:IntegrableOn F (ball (0:Vec) t)) (k:Fin 3),
      (∫ z in ball (0:Vec) t,F z) k = ∫ z in ball (0:Vec) t,F z k:= fun F hF k=>
    ((PiLp.proj 2 (𝕜:=ℝ) (fun _:Fin 3=>ℝ) k).integral_comp_comm hF).symm
  have hEa:= vec_of_comps (F:=a.E (t,x)) (U:=msElecBdryField σ (msDatumBdrySol d) t x)
    (g:=fun b=>∫ z in ball (0:Vec) t,RVM.retElecDens (kerSlice σ a b) t x (x+z)) (c:=σ.weight)
    (fun i=>by
      rw [species_elec_phys_representation_bef ha ham ht htτ x i,
        msElecBdry_init_congr hf0 hE0 hB0 ht x i]
      simp only [msElecBdryField,hproj _ (hie _)])
  have hBa:= vec_of_comps (F:=a.B (t,x)) (U:=msMagBdryField σ (msDatumBdrySol d) t x)
    (g:=fun b=>∫ z in ball (0:Vec) t,RVM.retMagDens (kerSlice σ a b) t x (x+z)) (c:=σ.weight)
    (fun i=>by
      rw [species_mag_phys_representation_bef ha ham ht htτ x i,
        msMagBdry_init_congr hf0 hE0 hB0 ht x i]
      simp only [msMagBdryField,hproj _ (hib _)])
  have hte:= msCutoff_eq hτH htτ.le s
  rw [hte.2.1 x] at hEa
  rw [hte.2.2 x] at hBa
  simp only [hdens] at hEa hie
  simp only [hmdens] at hBa hib
  exact ⟨hEa,hBa,hie,hib⟩
end
end OAI.RVMS
end
section
namespace OAI.RVMS
section
variable {ι:Type} [Fintype ι] {σ:Species ι} {d:Datum ι}
omit [Fintype ι] in
lemma norm_iteratedFDeriv_wsum {U:Type*} [NormGroup U] [NSpace ℝ U] [Fintype ι]
    (w:ι→ ℝ) {g:ι→ U→ ℝ} (hg:∀ b,CD ℝ ∞ (g b)) (k:ℕ) (x:U) :
    ‖iterD ℝ k (fun y=>∑ b,w b * g b y) x‖≤ ∑ b,|w b| * ‖iterD ℝ k (g b) x‖:=by
  have h:∀ b∈(Finset.univ:Finset ι),CD ℝ k (fun y=>w b * g b y) :=
    fun b _=>(contDiff_const.mul (hg b)).of_le (by exact_mod_cast le_top)
  rw [iteratedFDeriv_sum h,Finset.sum_apply]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun b _=>?_)
  have hh:= RVM.norm_iteratedFDeriv_const_smul (hg b) k (w b) x
  simp only [smulMul,Real.norm_eq_abs] at hh
  rw [hh]
def signedDens (σ:Species ι) (d:Datum ι):Phase→ ℝ:= fun z=>∑ b,σ.weight b * d.f₀ b z
lemma signedDens_smth (hd:Admissible σ d):CD ℝ ∞ (signedDens σ d) :=
  ContDiff.sum fun b _=>contDiff_const.mul (hd.1 b)
lemma signedDens_cpt (hd:Admissible σ d):CptSupp (signedDens σ d):=by
  refine HasCompactSupport.intro (isCompact_iUnion fun b=>hd.2.1 b) ?_
  intro z hz
  simp only [mem_iUnion,not_exists] at hz
  exact Finset.sum_eq_zero fun b _=>by
    rw [image_eq_zero_of_notMem_tsupport (hz b),mul_zero]
lemma slice_integ (hd:Admissible σ d) (b:ι) (y:Vec) {W:Type*} [NormGroup W]
    [NSpace ℝ W] [CompleteSpace W] {w:Vec→ W} (hw:Cont w) :
    Integrable (fun v=>d.f₀ b (y,v)•w v) :=
  RVM.datum_vel_integ (hd.1 b).continuous (hd.2.1 b) (H:=fun p=>w p.2)
    (hw.comp cSnd).continuousOn y (RVM.basis 0)
    (by change ‖(PiLp.single 2 0 (1:ℝ):Vec)‖=1; simp)
lemma totalRho_datum (hd:Admissible σ d) (y:Vec) :
    totalRho σ (msDatumBdrySol d) (0,y) = RVM.rho (signedDens σ d) y:=by
  have hi (b:ι):Integrable (fun v=>σ.weight b * d.f₀ b (y,v)):=by
    simpa only [smulMul,mul_one] using (slice_integ hd b y (w:=fun _=>(1:ℝ)) cConst).const_mul (σ.weight b)
  simp only [totalRho,msDatumBdrySol,RVM.rho,signedDens]
  rw [integral_finsetSum _ (fun b _=>hi b)]
  exact Finset.sum_congr rfl fun b _=>(integral_const_mul _ _).symm
lemma totalCurr_datum (hd:Admissible σ d) (y:Vec) :
    totalCurr σ (msDatumBdrySol d) (0,y) = RVM.current (signedDens σ d) y:=by
  have hi (b:ι):Integrable (fun v=>(σ.weight b * d.f₀ b (y,v))•RVM.velocity v):=by
    refine ((slice_integ hd b y (RVM.contDiff_vel (k:=1)).continuous).smul (σ.weight b)).congr (Eventually.of_forall fun v=>?_)
    simp [smul_smul]
  simp only [totalCurr,msDatumBdrySol,RVM.current,signedDens,Finset.sum_smul]
  rw [integral_finsetSum _ (fun b _=>hi b)]
  refine Finset.sum_congr rfl fun b _=>?_
  rw [← integral_smul]; congr 1; funext v; rw [smul_smul]
lemma signed_curr_eq_intg (hd:Admissible σ d) (x:Vec) (j:Fin 3) :
    RVM.current (signedDens σ d) x j = ∫ v,signedDens σ d (x,v) * velocity v j:=by
  have hi:= RVM.datum_vel_integ (signedDens_smth hd).continuous (signedDens_cpt hd)
    (((RVM.contDiff_vel (k:=1)).continuous.comp cSnd).continuousOn)
    x (RVM.basis 0) (by change ‖(PiLp.single 2 0 (1:ℝ):Vec)‖=1; simp)
  exact RVM.intg_vec_apply hi j
lemma signed_waveCurr (hd:Admissible σ d) (t:ℝ) (x:Vec) (i:Fin 3) :
    RVM.datumWtSph (signedDens σ d) (fun p=>velocity p.2 i) (t,x) =
      RVM.waveK (fun y=>RVM.current (signedDens σ d) y i) (t,x):=by
  simp only [RVM.datumWtSph,RVM.waveK,RVM.sphereSum,integral_const_mul,
    signed_curr_eq_intg hd]
lemma signed_magMom (hd:Admissible σ d) (t:ℝ) (x:Vec) (i:Fin 3) :
    RVM.datumWtSph (signedDens σ d) (fun p=>p.1 (RVM.curlA i)*velocity p.2 (RVM.curlB i)-
      p.1 (RVM.curlB i)*velocity p.2 (RVM.curlA i)) (t,x)=
      (4*Real.pi)⁻¹*(∫ a:RVM.Sphere,
        t*a.1 (RVM.curlA i)*RVM.current (signedDens σ d) (x+t•a.1) (RVM.curlB i)-
        t*a.1 (RVM.curlB i)*RVM.current (signedDens σ d) (x+t•a.1) (RVM.curlA i) ∂(RVM.surfμ)):=by
  unfold RVM.datumWtSph
  congr 1
  apply integral_congr_ae
  filter_upwards [] with a
  have hi (j:Fin 3):Integrable (fun v=>signedDens σ d (x+t•a.1,v)*velocity v j):=by
    exact RVM.datum_vel_integ (signedDens_smth hd).continuous (signedDens_cpt hd)
      (((PiLp.proj 2 (𝕜:=ℝ) (fun _:Fin 3=>ℝ) j).continuous.comp
        ((RVM.contDiff_vel (k:=1)).continuous.comp cSnd)).continuousOn)
      (x+t•a.1) a.1 (RVM.sph_norm a)
  simp_rw [mul_sub,show ∀ j k:Fin 3,∀ v:Vec,signedDens σ d (x+t•a.1,v)*(a.1 j*velocity v k)=
    a.1 j*(signedDens σ d (x+t•a.1,v)*velocity v k) by intros; ring]
  rw [integral_sub ((hi _).const_mul _) ((hi _).const_mul _),integral_const_mul,integral_const_mul,
    signed_curr_eq_intg hd,signed_curr_eq_intg hd]
  ring
lemma elec_flux_sum (hd:Admissible σ d) (t:ℝ) (ht:0<t) (x:Vec) (i:Fin 3) :
    (4*Real.pi)⁻¹ * ∑ b,σ.weight b * (∫ n:RVM.Sphere,t^2*RVM.dot n.1
      (RVM.retElecFlux (kerSlice σ (msDatumBdrySol d) b) t x i (x+t•n.1)) ∂(RVM.surfμ)) =
    ∑ b,σ.weight b * RVM.datumWtSph (d.f₀ b)
      (fun p=>RVM.dot p.1 (RVM.datumElecFluxKer i (-p.1,p.2))) (t,x):=by
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun b _=>?_
  let ds:RVM.Datum:= ⟨d.f₀ b,d.E₀,d.B₀⟩
  have hb:(4*Real.pi)⁻¹ * (∫ n:RVM.Sphere,t^2*RVM.dot n.1
      (RVM.retElecFlux (kerSlice σ (msDatumBdrySol d) b) t x i (x+t•n.1)) ∂(RVM.surfμ)) =
      RVM.datumWtSph (d.f₀ b) (fun p=>RVM.dot p.1 (RVM.datumElecFluxKer i (-p.1,p.2))) (t,x):=by
    change (4*Real.pi)⁻¹ * (∫ n:RVM.Sphere,t^2*RVM.dot n.1
      (RVM.retElecFlux (RVM.datumBdrySol ds) t x i (x+t•n.1)) ∂(RVM.surfμ)) = _
    simp_rw [RVM.datum_init_elec_flux_normlised ds i ht]
    rw [RVM.datumWtSph_flux (hd.1 b).continuous (hd.2.1 b) (RVM.contOn_datumElecFluxKer i)]
  rw [← hb]; ring
lemma mag_flux_sum (hd:Admissible σ d) (t:ℝ) (ht:0<t) (x:Vec) (i:Fin 3) :
    (4*Real.pi)⁻¹ * ∑ b,σ.weight b * (∫ n:RVM.Sphere,t^2*RVM.dot n.1
      (RVM.retMagFlux (kerSlice σ (msDatumBdrySol d) b) t x i (x+t•n.1)) ∂(RVM.surfμ)) =
    ∑ b,σ.weight b * RVM.datumWtSph (d.f₀ b)
      (fun p=>RVM.dot p.1 (RVM.datumMagFluxKer i (-p.1,p.2))) (t,x):=by
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun b _=>?_
  let ds:RVM.Datum:= ⟨d.f₀ b,d.E₀,d.B₀⟩
  have hb:(4*Real.pi)⁻¹ * (∫ n:RVM.Sphere,t^2*RVM.dot n.1
      (RVM.retMagFlux (kerSlice σ (msDatumBdrySol d) b) t x i (x+t•n.1)) ∂(RVM.surfμ)) =
      RVM.datumWtSph (d.f₀ b) (fun p=>RVM.dot p.1 (RVM.datumMagFluxKer i (-p.1,p.2))) (t,x):=by
    change (4*Real.pi)⁻¹ * (∫ n:RVM.Sphere,t^2*RVM.dot n.1
      (RVM.retMagFlux (RVM.datumBdrySol ds) t x i (x+t•n.1)) ∂(RVM.surfμ)) = _
    simp_rw [RVM.datum_init_mag_flux_normlised ds i ht]
    rw [RVM.datumWtSph_flux (hd.1 b).continuous (hd.2.1 b) (RVM.contOn_datumMagFluxKer i)]
  rw [← hb]; ring
end
end OAI.RVMS
end
section
namespace OAI.RVMS
section
variable {ι:Type} [Fintype ι] {σ:Species ι} {d:Datum ι}
end
end OAI.RVMS
end
section
namespace OAI.RVMS
section
variable {ι:Type} [Fintype ι]
end
end OAI.RVMS
end
section
namespace OAI.RVMS
section
variable {ι:Type} [Fintype ι] {σ:Species ι}
end
end OAI.RVMS
end
section
namespace OAI
section
namespace RVM
end RVM
end
end OAI
end
section
namespace OAI
section
namespace RVM
local instance {α:Type*} [MeasureSpace α] {p:α→ Prop}:MeasureSpace (Subtype p):= Measure.Subtype.measureSpace
section SphereJets
local instance:CompactSpace Sphere:= isCompact_iff_compactSpace.mp (isCompact_sphere _ _)
lemma freeWave_der_bound_hor {g h:Vec→ ℝ} (hg:CD ℝ ∞ g) (hh:CD ℝ ∞ h)
    (n:ℕ) (H:ℝ) {C:ℝ} (hC:0≤C)
    (hg0:∀ x,‖iterD ℝ n g x‖≤C)
    (hg1:∀ x,‖iterD ℝ (n+1) g x‖≤C)
    (hh0:∀ x,‖iterD ℝ n h x‖≤C)
    {t:ℝ} (ht:t∈Icc (0:ℝ) H) (x:Vec) :
    ‖iterD ℝ n (fun y=>freeWave g h (t,y)) x‖≤(1+2*H)*C:=by
  let A:Sphere→ Vec→ ℝ:= fun a y=>g (y+t•a.1)
  let B:Sphere→ Vec→ ℝ:= fun a y=>fderiv ℝ g (y+t•a.1) a.1
  let D:Sphere→ Vec→ ℝ:= fun a y=>h (y+t•a.1)
  have hA:SmthCptFam A:= SmthCptFam.ofJoint
    (hg.comp (contDiff_snd.add ((cdConst (c:=t)).smul cdFst))) cVal
  have hB:SmthCptFam B:= SmthCptFam.ofJoint
    (((hg.fderiv_right (m:=∞) (by simp)).comp (contDiff_snd.add ((cdConst (c:=t)).smul cdFst))).clm_apply
      cdFst) cVal
  have hD:SmthCptFam D:= SmthCptFam.ofJoint
    (hh.comp (contDiff_snd.add ((cdConst (c:=t)).smul cdFst))) cVal
  have ha:= sph_average_der_bound hA n (fun a y=>by
    dsimp only [A]; rw [iteratedFDeriv_comp_add_right]; exact hg0 _) x
  have hd:= sph_average_der_bound hD n (fun a y=>by
    dsimp only [D]; rw [iteratedFDeriv_comp_add_right]; exact hh0 _) x
  have hb:= sph_average_der_bound hB n (fun a y=>by
    change ‖iterD ℝ n (fun z=>(fun w=>fderiv ℝ g w a.1) (z+t•a.1)) y‖≤C
    rw [iteratedFDeriv_comp_add_right (f:=fun w=>fderiv ℝ g w a.1) n (t•a.1) y]
    have hh':= norm_iteratedFDeriv_clm_apply_const (x:=y+t•a.1)
      (hg.fderiv_right (m:=∞) (by simp)).contDiffAt (by exact_mod_cast le_top:(n:ℕ∞ω)≤ ↑(⊤:ℕ∞))
      (c:=a.1)
    rw [sph_norm a,one_mul,norm_iteratedFDeriv_fderiv] at hh'
    exact hh'.trans (hg1 _)) x
  let a:Vec→ ℝ:= fun y=>(4*Real.pi)⁻¹•∫ u,A u y ∂surfμ
  let b:Vec→ ℝ:= fun y=>(4*Real.pi)⁻¹•∫ u,B u y ∂surfμ
  let c:Vec→ ℝ:= fun y=>(4*Real.pi)⁻¹•∫ u,D u y ∂surfμ
  have has:CD ℝ ∞ a:= (contDiff_intg_smthFam surfμ hA).const_smul _
  have hbs:CD ℝ ∞ b:= (contDiff_intg_smthFam surfμ hB).const_smul _
  have hcs:CD ℝ ∞ c:= (contDiff_intg_smthFam surfμ hD).const_smul _
  have he:(fun y=>freeWave g h (t,y))=(fun y=>a y+t•b y+t•c y):=by
    funext y
    rw [freeWave_sph hg]
    simp only [a,b,c,A,B,D,smulMul]
    ring
  rw [he]
  have hb':‖iterD ℝ n (fun y=>t•b y) x‖≤t*C:=by
    rw [iteratedFDeriv_const_smul_apply' ((hbs.of_le (by exact_mod_cast le_top)).contDiffAt),normSmul,
      Real.norm_of_nonneg ht.1]
    exact mulLeft hb ht.1
  have hc':‖iterD ℝ n (fun y=>t•c y) x‖≤t*C:=by
    rw [iteratedFDeriv_const_smul_apply' ((hcs.of_le (by exact_mod_cast le_top)).contDiffAt),normSmul,
      Real.norm_of_nonneg ht.1]
    exact mulLeft hd ht.1
  exact (norm_iteratedFDeriv_add_le (has.add (hbs.const_smul t)) (hcs.const_smul t) n x).trans
    ((add_le_add ((norm_iteratedFDeriv_add_le has (hbs.const_smul t) n x).trans
      (add_le_add ha hb')) hc').trans (by nlinarith [ht.2]))
end SphereJets
lemma BoundedSmth.freeWave_coordinate_jets_hor {E B:Vec→ Vec}
    (hE:BoundedSmth E) (hB:BoundedSmth B) (H:ℝ) (hH:0≤H) (n:ℕ) (i:Fin 3) :
    ∃ C:ℝ,0≤C ∧ ∀ t∈Icc (0:ℝ) H,∀ x,
      ‖iterD ℝ n (fun y=>freeWave (fun z=>E z i) (fun z=>curl B z i) (t,y)) x‖≤C ∧
      ‖iterD ℝ n (fun y=>freeWave (fun z=>B z i) (fun z=>-curl E z i) (t,y)) x‖≤C:=by
  obtain ⟨A,hA⟩:= hE.2 n
  obtain ⟨D,hD⟩:= hE.2 (n+1)
  obtain ⟨K,hK⟩:= hB.2 n
  obtain ⟨L,hL⟩:= hB.2 (n+1)
  let C:= max A 0+2*max D 0+max K 0+2*max L 0
  have hC:0≤C:=by dsimp [C]; positivity
  have hAC:A≤C:=by dsimp [C]; linarith [le_max_left A 0,le_max_right D 0,le_max_right K 0,le_max_right L 0]
  have hDC:2*D≤C:=by dsimp [C]; linarith [le_max_left D 0,le_max_right A 0,le_max_right K 0,le_max_right L 0]
  have hKC:K≤C:=by dsimp [C]; linarith [le_max_left K 0,le_max_right D 0,le_max_right A 0,le_max_right L 0]
  have hLC:2*L≤C:=by dsimp [C]; linarith [le_max_left L 0,le_max_right D 0,le_max_right K 0,le_max_right A 0]
  have hD0:0≤D:= (norm0 _).trans (hD 0)
  have hL0:0≤L:= (norm0 _).trans (hL 0)
  have hp:CD ℝ ∞ (PiLp.proj 2 (𝕜:=ℝ) (fun _:Fin 3=>ℝ) i) :=
    (PiLp.proj 2 (𝕜:=ℝ) (fun _:Fin 3=>ℝ) i).contDiff
  refine ⟨(1+2*H)*C,by positivity,?_⟩
  intro t ht x
  constructor
  · apply freeWave_der_bound_hor (hp.comp hE.1) (hp.comp (contDiff_curl hB.1)) n H hC
      (fun y=>(norm_iteratedFDeriv_coordinate hE.1 n y i).trans ((hA y).trans hAC))
      (fun y=>(norm_iteratedFDeriv_coordinate hE.1 (n+1) y i).trans ((hD y).trans (by linarith)))
      (fun y=>(norm_iteratedFDeriv_curl_coordinate hB.1 n y i).trans
        ((mulLeft (hL y) (by norm_num)).trans hLC)) ht x
  · apply freeWave_der_bound_hor (hp.comp hB.1) (hp.comp (contDiff_curl hE.1) |>.neg) n H hC
      (fun y=>(norm_iteratedFDeriv_coordinate hB.1 n y i).trans ((hK y).trans hKC))
      (fun y=>(norm_iteratedFDeriv_coordinate hB.1 (n+1) y i).trans ((hL y).trans (by linarith))) _ ht x
    intro y
    change ‖iterD ℝ n (-(fun z=>curl E z i)) y‖≤C
    rw [iteratedFDeriv_neg_apply,norm_neg]
    exact (norm_iteratedFDeriv_curl_coordinate hE.1 n y i).trans
      ((mulLeft (hD y) (by norm_num)).trans hDC)
lemma datumWtSph_smth_bound_hor {f:Phase→ ℝ} (hf:CD ℝ ∞ f)
    (hc:CptSupp f) {H:Vec×Vec→ ℝ}
    (hH:ContOn H (sphere (0:Vec) 1 ×ˢ univ)) (n:ℕ) (T:ℝ) (hT:0≤T) :
    CD ℝ ∞ (datumWtSph f H) ∧ ∃ C:ℝ,0≤C ∧ ∀ t∈Icc (0:ℝ) T,∀ x,
      ‖iterD ℝ n (fun y=>datumWtSph f H (t,y)) x‖≤C:=by
  obtain ⟨P,hP⟩:= (hc.image cSnd).isBounded.exists_norm_le
  have hzero (x v:Vec) (hv:v∉closedBall (0:Vec) P):f (x,v)=0:=by
    by_contra hne
    exact hv (mem_closedBall_zero_iff.mpr (hP v ⟨(x,v),subset_tsupport _ hne,rfl⟩))
  let:CompactSpace Sphere:= isCompact_iff_compactSpace.mp (isCompact_sphere _ _)
  let:CompactSpace (closedBall (0:Vec) P):= isCompact_iff_compactSpace.mp (isCompact_closedBall _ _)
  let:IsFiniteMeasure (volume:Measure (closedBall (0:Vec) P)):= ⟨by
    rw [Measure.Subtype.volume_univ measurableSet_closedBall.nullMeasurableSet]
    exact (isCompact_closedBall _ _).measure_lt_top⟩
  let α:= Sphere×closedBall (0:Vec) P
  let μ:Measure α:= surfμ.prod volume
  let c:α→ ℝ:= fun a=>H (a.1.1,a.2.1)
  let F:α→ (ℝ×Vec)→ ℝ:= fun a p=>f (p.2+p.1•a.1.1,a.2.1)
  have hcc:Cont c:= hH.comp_continuous
    ((continuous_subtype_val.comp cFst).prodMk (continuous_subtype_val.comp cSnd))
    (fun a=>⟨a.1.2,mem_univ _⟩)
  have hF:SmthCptFam F:= SmthCptFam.ofJoint
    (hf.comp ((contDiff_snd.snd.add (contDiff_snd.fst.smul contDiff_fst.fst)).prodMk contDiff_fst.snd))
    ((continuous_subtype_val.comp cFst).prodMk (continuous_subtype_val.comp cSnd))
  have hG:= hF.const_smul hcc
  have he:datumWtSph f H=(fun p:ℝ×Vec=>(4*Real.pi)⁻¹*p.1*(∫ a,c a*F a p ∂μ)):=by
    funext p
    have hint:Integrable (fun a:α=>c a*F a p) μ :=
      (hcc.mul (hF.continuous.comp (continuous_const.prodMk cId))).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
    have hi:(∫ a:α,c a*F a p ∂μ)=
        ∫ a:Sphere,∫ v:Vec,f (p.2+p.1•a.1,v)*H (a.1,v) ∂volume ∂surfμ:=by
      rw [show μ=surfμ.prod volume from rfl,integral_prod _ hint]
      apply integral_congr_ae
      exact ae_of_all _ (fun a=>by
        dsimp only [c,F]
        rw [integral_subtype measurableSet_closedBall (fun v=>H (a.1,v)*f (p.2+p.1•a.1,v))]
        have hz:(∫ v in closedBall (0:Vec) P,H (a.1,v)*f (p.2+p.1•a.1,v))=
            ∫ v:Vec,H (a.1,v)*f (p.2+p.1•a.1,v):=by
          apply setIntegral_eq_integral_of_forall_compl_eq_zero
          intro v hv
          rw [hzero _ _ hv,mul_zero]
        rw [hz]
        apply integral_congr_ae
        exact ae_of_all _ (fun v=>mul_comm _ _))
    rw [hi]
    simp only [datumWtSph,integral_const_mul]
    ring
  have hs:CD ℝ ∞ (datumWtSph f H):=by
    rw [he]
    exact (contDiff_const.mul cdFst).mul (contDiff_intg_smthFam μ hG)
  refine ⟨hs,?_⟩
  obtain ⟨D,hD,hd⟩:= smth_cpt_jets_bound hf hc n
  obtain ⟨L,hL⟩:= hcc.bounded_above_of_compact_support (HasCompactSupport.of_compactSpace _)
  let C:= max L 0
  have hC:0≤C:= le_max_right _ _
  have hcB (a:α):|c a|≤C:= (hL a).trans (le_max_left _ _)
  refine ⟨(4*Real.pi)⁻¹*(T*(μ.real univ*(C*D))),by positivity,?_⟩
  intro t ht x
  have hFt:SmthCptFam (fun a:α=>fun y:Vec=>f (y+t•a.1.1,a.2.1)) :=
    SmthCptFam.ofJoint
      (hf.comp ((contDiff_snd.add ((cdConst (c:=t)).smul contDiff_fst.fst)).prodMk contDiff_fst.snd))
      ((continuous_subtype_val.comp cFst).prodMk (continuous_subtype_val.comp cSnd))
  have hGt:= hFt.const_smul hcc
  have hj:= norm_iteratedFDeriv_intg_le μ n hGt x
  have hb (a:α):‖iterD ℝ n (fun y=>c a*f (y+t•a.1.1,a.2.1)) x‖≤C*D:=by
    rw [show (fun y=>c a*f (y+t•a.1.1,a.2.1))=(fun y=>c a•(fun z=>f (z,a.2.1)) (y+t•a.1.1)) from rfl,
      iteratedFDeriv_const_smul_apply' (((hFt.1 a).of_le (by exact_mod_cast le_top)).contDiffAt),normSmul,
      Real.norm_eq_abs,iteratedFDeriv_comp_add_right (f:=fun z=>f (z,a.2.1)) n (t•a.1.1) x]
    exact mul_le_mul (hcB a) ((norm_iteratedFDeriv_phase_slice hf n _ _).trans (hd n le_rfl _))
      (norm0 _) hC
  have hint:Integrable (fun a=>‖iterD ℝ n (fun y=>c a•f (y+t•a.1.1,a.2.1)) x‖) μ :=
    ((hGt.2 n).comp (continuous_const.prodMk cId)).norm.integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hij:= hj.trans (integral_mono hint (integrable_const (C*D)) hb)
  simp only [integral_const,smulMul] at hij
  have hej:(fun y=>datumWtSph f H (t,y))=
      (fun y=>((4*Real.pi)⁻¹*t)•(∫ a,c a•f (y+t•a.1.1,a.2.1) ∂μ)):=by
    funext y
    rw [he]
    rfl
  rw [hej,iteratedFDeriv_const_smul_apply' (((contDiff_intg_smthFam μ hGt).of_le
    (by exact_mod_cast le_top)).contDiffAt),normSmul,Real.norm_of_nonneg (mul0 (by positivity) ht.1:0≤(4*Real.pi)⁻¹*t)]
  exact (mulLeft hij (mul0 (by positivity) ht.1)).trans (by
    have hn:0≤μ.real univ*(C*D):=by positivity
    calc
      _ = (4*Real.pi)⁻¹*(t*(μ.real univ*(C*D))):=by ring
      _≤ (4*Real.pi)⁻¹*(T*(μ.real univ*(C*D))) :=
        mulLeft (mulRight ht.2 hn) (by positivity))
end RVM
end
end OAI
end
section
namespace OAI.RVMS
section
variable {ι:Type} [Fintype ι] {σ:Species ι} {d:Datum ι}
lemma elecConeBdry_datum_jets_hor (hd:Admissible σ d) (T:ℝ) (hT:0≤T) (k:ℕ) (i:Fin 3) :
    ∃ C:ℝ,0≤C ∧ ∀ t∈Ioc (0:ℝ) T,
      CD ℝ ∞ (fun x=>msElecBdry σ (msDatumBdrySol d) t x i 0) ∧
      ∀ x,‖iterD ℝ k (fun y=>msElecBdry σ (msDatumBdrySol d) t y i 0) x‖≤C:=by
  have hp (j:Fin 3):CD ℝ ∞ (fun v:Vec=>v j) :=
    (PiLp.proj 2 (𝕜:=ℝ) (fun _:Fin 3=>ℝ) j).contDiff
  obtain ⟨A,hA,hfree⟩:= RVM.BoundedSmth.freeWave_coordinate_jets_hor hd.2.2.2.1 hd.2.2.2.2.1 T hT k i
  choose hFs B hB hflux using fun b=>RVM.datumWtSph_smth_bound_hor (hd.1 b) (hd.2.1 b)
    (RVM.contOn_fluxWeight (RVM.contOn_datumElecFluxKer i)) k T hT
  obtain ⟨hRs,D,hD,hrho⟩:= RVM.datumWtSph_smth_bound_hor (signedDens_smth hd) (signedDens_cpt hd)
    (((hp i).continuous.comp cFst).continuousOn) k T hT
  obtain ⟨hJs,L,hL,hcurrent⟩:= RVM.datumWtSph_smth_bound_hor (signedDens_smth hd) (signedDens_cpt hd)
    (((hp i).continuous.comp ((RVM.contDiff_vel (k:=1)).continuous.comp cSnd)).continuousOn) k T hT
  let a:= RVM.freeWave (fun y=>d.E₀ y i) (fun y=>RVM.curl d.B₀ y i)
  let F:= fun b=>RVM.datumWtSph (d.f₀ b) (fun p=>RVM.dot p.1 (RVM.datumElecFluxKer i (-p.1,p.2)))
  let c:= RVM.datumWtSph (signedDens σ d) (fun p=>p.1 i)
  let e:= RVM.datumWtSph (signedDens σ d) (fun p=>velocity p.2 i)
  let ds:RVM.Datum:= ⟨signedDens σ d,d.E₀,d.B₀⟩
  have has:CD ℝ ∞ a:= RVM.contDiff_freeWave ((hp i).comp hd.2.2.2.1.1)
    ((hp i).comp (RVM.contDiff_curl hd.2.2.2.2.1.1))
  refine ⟨A+∑ b,|σ.weight b| * B b+D+L,by have:= Finset.sum_nonneg fun b (_:b∈Finset.univ)=>mul0 (abs0 (σ.weight b)) (hB b); positivity,?_⟩
  intro t ht
  have heq:(fun x=>msElecBdry σ (msDatumBdrySol d) t x i 0)=
      (fun x=>a (t,x)-(∑ b,σ.weight b * F b (t,x))-c (t,x)-e (t,x)):=by
    funext x
    simp only [msElecBdry,subZero]
    rw [elec_flux_sum hd t ht.1 x i]
    simp_rw [totalRho_datum hd,totalCurr_datum hd]
    rw [← RVM.datumWtSph_rho ds,← signed_waveCurr hd]
    rfl
  rw [heq]
  have ha:= has.comp ((cdConst (c:=t)).prodMk contDiff_id)
  have hb (b:ι):= (hFs b).comp ((cdConst (c:=t)).prodMk contDiff_id)
  have hs:CD ℝ ∞ (fun y=>∑ b,σ.weight b * F b (t,y)):= ContDiff.sum fun b _=>contDiff_const.mul (hb b)
  have hc:= hRs.comp ((cdConst (c:=t)).prodMk contDiff_id)
  have he:= hJs.comp ((cdConst (c:=t)).prodMk contDiff_id)
  refine ⟨((ha.sub hs).sub hc).sub he,?_⟩
  intro x
  have hsum:= (norm_iteratedFDeriv_wsum σ.weight hb k x).trans
    (Finset.sum_le_sum fun b _=>mulLeft (hflux b t ⟨ht.1.le,ht.2⟩ x) (abs0 _))
  exact (RVM.norm_iteratedFDeriv_sub_le ((ha.sub hs).sub hc) he k x).trans (add_le_add
    ((RVM.norm_iteratedFDeriv_sub_le (ha.sub hs) hc k x).trans (add_le_add
      ((RVM.norm_iteratedFDeriv_sub_le ha hs k x).trans (add_le_add (hfree t ⟨ht.1.le,ht.2⟩ x).1 hsum))
        (hrho t ⟨ht.1.le,ht.2⟩ x))) (hcurrent t ⟨ht.1.le,ht.2⟩ x))
lemma magConeBdry_datum_jets_hor (hd:Admissible σ d) (T:ℝ) (hT:0≤T) (k:ℕ) (i:Fin 3) :
    ∃ C:ℝ,0≤C ∧ ∀ t∈Ioc (0:ℝ) T,
      CD ℝ ∞ (fun x=>msMagBdry σ (msDatumBdrySol d) t x i 0) ∧
      ∀ x,‖iterD ℝ k (fun y=>msMagBdry σ (msDatumBdrySol d) t y i 0) x‖≤C:=by
  have hp (j:Fin 3):CD ℝ ∞ (fun v:Vec=>v j) :=
    (PiLp.proj 2 (𝕜:=ℝ) (fun _:Fin 3=>ℝ) j).contDiff
  obtain ⟨A,hA,hfree⟩:= RVM.BoundedSmth.freeWave_coordinate_jets_hor hd.2.2.2.1 hd.2.2.2.2.1 T hT k i
  choose hFs B hB hflux using fun b=>RVM.datumWtSph_smth_bound_hor (hd.1 b) (hd.2.1 b)
    (RVM.contOn_fluxWeight (RVM.contOn_datumMagFluxKer i)) k T hT
  obtain ⟨hRs,D,hD,hmoment⟩:= RVM.datumWtSph_smth_bound_hor (signedDens_smth hd) (signedDens_cpt hd)
    ((RVM.cont_datumMagMom i).continuousOn) k T hT
  let a:= RVM.freeWave (fun y=>d.B₀ y i) (fun y=>-RVM.curl d.E₀ y i)
  let F:= fun b=>RVM.datumWtSph (d.f₀ b) (fun p=>RVM.dot p.1 (RVM.datumMagFluxKer i (-p.1,p.2)))
  let c:= RVM.datumWtSph (signedDens σ d) (fun p=>p.1 (RVM.curlA i)*velocity p.2 (RVM.curlB i)-
    p.1 (RVM.curlB i)*velocity p.2 (RVM.curlA i))
  have has:CD ℝ ∞ a:= RVM.contDiff_freeWave ((hp i).comp hd.2.2.2.2.1.1)
    (((hp i).comp (RVM.contDiff_curl hd.2.2.2.1.1)).neg)
  refine ⟨A+∑ b,|σ.weight b| * B b+D,by have:= Finset.sum_nonneg fun b (_:b∈Finset.univ)=>mul0 (abs0 (σ.weight b)) (hB b); positivity,?_⟩
  intro t ht
  have heq:(fun x=>msMagBdry σ (msDatumBdrySol d) t x i 0)=
      (fun x=>a (t,x)-(∑ b,σ.weight b * F b (t,x))+c (t,x)):=by
    funext x
    simp only [msMagBdry,subZero]
    rw [mag_flux_sum hd t ht.1 x i]
    simp_rw [totalCurr_datum hd]
    rw [← signed_magMom hd]
    rfl
  rw [heq]
  have ha:= has.comp ((cdConst (c:=t)).prodMk contDiff_id)
  have hb (b:ι):= (hFs b).comp ((cdConst (c:=t)).prodMk contDiff_id)
  have hs:CD ℝ ∞ (fun y=>∑ b,σ.weight b * F b (t,y)):= ContDiff.sum fun b _=>contDiff_const.mul (hb b)
  have hc:= hRs.comp ((cdConst (c:=t)).prodMk contDiff_id)
  refine ⟨(ha.sub hs).add hc,?_⟩
  intro x
  have hsum:= (norm_iteratedFDeriv_wsum σ.weight hb k x).trans
    (Finset.sum_le_sum fun b _=>mulLeft (hflux b t ⟨ht.1.le,ht.2⟩ x) (abs0 _))
  exact (RVM.norm_iteratedFDeriv_add_le (ha.sub hs) hc k x).trans (add_le_add
    ((RVM.norm_iteratedFDeriv_sub_le ha hs k x).trans (add_le_add (hfree t ⟨ht.1.le,ht.2⟩ x).2 hsum))
    (hmoment t ⟨ht.1.le,ht.2⟩ x))
lemma datum_bdry_global_jets_hor (hd:Admissible σ d) (T:ℝ) (hT:0≤T) (k:ℕ) :
    ∃ C:ℝ,0≤C ∧
      (∀ x,‖iterD ℝ k d.E₀ x‖≤C ∧ ‖iterD ℝ k d.B₀ x‖≤C) ∧
      ∀ t∈Ioc (0:ℝ) T,
        (CD ℝ ∞ (msElecBdryField σ (msDatumBdrySol d) t) ∧
          CD ℝ ∞ (msMagBdryField σ (msDatumBdrySol d) t)) ∧
        ∀ x,‖iterD ℝ k (msElecBdryField σ (msDatumBdrySol d) t) x‖≤C ∧
          ‖iterD ℝ k (msMagBdryField σ (msDatumBdrySol d) t) x‖≤C:=by
  choose CE hCE he using elecConeBdry_datum_jets_hor hd T hT k
  choose CB hCB hb using magConeBdry_datum_jets_hor hd T hT k
  obtain ⟨D,hD⟩:= hd.2.2.2.1.2 k
  obtain ⟨L,hL⟩:= hd.2.2.2.2.1.2 k
  let C:= max D 0+max L 0+∑ i,(CE i+CB i)
  have hC:0≤C:= add_nonneg (add_nonneg (le_max_right _ _) (le_max_right _ _))
    (Finset.sum_nonneg (fun i _=>add_nonneg (hCE i) (hCB i)))
  have hEC (i):CE i≤C:=by
    have hh:= Finset.single_le_sum (fun j (_:j∈Finset.univ)=>add_nonneg (hCE j) (hCB j)) (Finset.mem_univ i)
    dsimp [C]; linarith [le_max_right D 0,le_max_right L 0,hCB i]
  have hBC (i):CB i≤C:=by
    have hh:= Finset.single_le_sum (fun j (_:j∈Finset.univ)=>add_nonneg (hCE j) (hCB j)) (Finset.mem_univ i)
    dsimp [C]; linarith [le_max_right D 0,le_max_right L 0,hCE i]
  refine ⟨3*C,by positivity,?_,?_⟩
  · intro x
    have hS:0≤∑ i,(CE i+CB i):= Finset.sum_nonneg (fun i _=>add_nonneg (hCE i) (hCB i))
    constructor
    · exact (hD x).trans (by dsimp [C]; linarith [le_max_left D 0,le_max_right L 0])
    · exact (hL x).trans (by dsimp [C]; linarith [le_max_left L 0,le_max_right D 0])
  · intro t ht
    have hes:CD ℝ ∞ (msElecBdryField σ (msDatumBdrySol d) t) :=
      contDiff_euclidean.mpr (fun i=>(he i t ht).1)
    have hbs:CD ℝ ∞ (msMagBdryField σ (msDatumBdrySol d) t) :=
      contDiff_euclidean.mpr (fun i=>(hb i t ht).1)
    refine ⟨⟨hes,hbs⟩,fun x=>⟨?_,?_⟩⟩
    · exact RVM.norm_iteratedFDeriv_vec_le hes k hC (fun i y=>((he i t ht).2 y).trans (hEC i)) x
    · exact RVM.norm_iteratedFDeriv_vec_le hbs k hC (fun i y=>((hb i t ht).2 y).trans (hBC i)) x
end
end OAI.RVMS
end
end
namespace OAI.RVM
noncomputable section
open MeasureTheory Set Filter Metric
open scoped Topology ContDiff ENNReal RealInnerProductSpace Pointwise
lemma dot_sub_right (a b c : Vec) : dot a (b - c) = dot a b - dot a c := by
  rw [dot_comm, dot_sub_left, dot_comm b a, dot_comm c a]
lemma dot_cross_self_left (a b : Vec) : dot a (cross a b) = 0 := by
  simp [dot, cross, Fin.sum_univ_succ]
  ring
lemma dot_cross_cycle (a b c : Vec) : dot a (cross b c) = dot b (cross c a) := by
  simp [dot, cross, Fin.sum_univ_succ]
  ring
lemma cross_antisymm (a b : Vec) : cross a b = -cross b a := by
  ext i
  fin_cases i <;> simp [cross] <;> ring
lemma poynting_norm_le_energy (E B : Vec) : ‖cross E B‖ ≤ (‖E‖ ^ 2 + ‖B‖ ^ 2) / 2 := by
  have h := norm_cross_le E B
  nlinarith [sq_nonneg (‖E‖ - ‖B‖)]
lemma field_cone_energy_identity (E B n : Vec) (hn : ‖n‖ = 1) :
    (‖E‖ ^ 2 + ‖B‖ ^ 2) / 2 - dot n (cross E B) =
      (‖E + cross n B‖ ^ 2 + (dot n B) ^ 2) / 2 := by
  have hcross := cross_dot_square n B
  rw [dot_self, dot_self, dot_self, hn] at hcross
  rw [norm_add_sq_real, ← dot_eq_inner]
  have he : dot E (cross n B) = -dot n (cross E B) := by
    rw [dot_cross_cycle, cross_antisymm B E]
    simp [dot, Finset.sum_neg_distrib]
  rw [he]
  nlinarith
lemma good_field_square_le_flux (E B n : Vec) (hn : ‖n‖ = 1) :
    (‖E + cross n B‖ + |dot n B|) ^ 2 ≤
      4 * ((‖E‖ ^ 2 + ‖B‖ ^ 2) / 2 - dot n (cross E B)) := by
  rw [field_cone_energy_identity E B n hn]
  nlinarith [sq_abs (dot n B), sq_nonneg (‖E + cross n B‖ - |dot n B|)]
lemma divergence_add {F G : Vec → Vec} {x : Vec}
    (hF : DifferentiableAt ℝ F x) (hG : DifferentiableAt ℝ G x) :
    divergence (fun y => F y + G y) x = divergence F x + divergence G x := by
  have hf (i : Fin 3) : DifferentiableAt ℝ (fun y => F y i) x :=
    (PiLp.proj 2 (𝕜 := ℝ) (fun _ : Fin 3 => ℝ) i).differentiableAt.comp x hF
  have hg (i : Fin 3) : DifferentiableAt ℝ (fun y => G y i) x :=
    (PiLp.proj 2 (𝕜 := ℝ) (fun _ : Fin 3 => ℝ) i).differentiableAt.comp x hG
  have ha (i : Fin 3) := congrArg (fun L : Vec →L[ℝ] ℝ => L (basis i))
    (fderiv_add (hf i) (hg i))
  change ∀ i : Fin 3, fderiv ℝ (fun y => F y i + G y i) x (basis i) =
    fderiv ℝ (fun y => F y i) x (basis i) + fderiv ℝ (fun y => G y i) x (basis i) at ha
  simp only [divergence, PiLp.add_apply, spPartial, ha, Finset.sum_add_distrib]
lemma divergence_sub {F G : Vec → Vec} {x : Vec}
    (hF : DifferentiableAt ℝ F x) (hG : DifferentiableAt ℝ G x) :
    divergence (fun y => F y - G y) x = divergence F x - divergence G x := by
  have hf (i : Fin 3) : DifferentiableAt ℝ (fun y => F y i) x :=
    (PiLp.proj 2 (𝕜 := ℝ) (fun _ : Fin 3 => ℝ) i).differentiableAt.comp x hF
  have hg (i : Fin 3) : DifferentiableAt ℝ (fun y => G y i) x :=
    (PiLp.proj 2 (𝕜 := ℝ) (fun _ : Fin 3 => ℝ) i).differentiableAt.comp x hG
  have ha (i : Fin 3) := spPartial_sub (hf i) (hg i) i
  simp only [divergence, PiLp.sub_apply, ha, Finset.sum_sub_distrib]
lemma divergence_neg (F : Vec → Vec) (x : Vec) :
    divergence (fun y => -F y) x = -divergence F x := by
  simp only [divergence, spPartial, PiLp.neg_apply, fderiv_fun_neg, neg_apply,
    Finset.sum_neg_distrib]
lemma divergence_curl {F : Vec → Vec} (hF : ContDiff ℝ ∞ F) (x : Vec) :
    divergence (curl F) x = 0 := by
  have hc (i j : Fin 3) : DifferentiableAt ℝ (fun y => spPartial (fun z => F z i) y j) x :=
    (contDiff_spPartial (contDiff_comp hF i) j).differentiable (by simp) x
  simp only [divergence, Fin.sum_univ_succ, curl]
  change spPartial (fun y => spPartial (fun z => F z 2) y 1 - spPartial (fun z => F z 1) y 2) x 0 +
    (spPartial (fun y => spPartial (fun z => F z 0) y 2 - spPartial (fun z => F z 2) y 0) x 1 +
    (spPartial (fun y => spPartial (fun z => F z 1) y 0 - spPartial (fun z => F z 0) y 1) x 2 + 0)) = 0
  simp only [spPartial_sub (hc _ _) (hc _ _)]
  rw [spPartial_comm (contDiff_comp hF 2) x 1 0,
    spPartial_comm (contDiff_comp hF 1) x 2 0,
    spPartial_comm (contDiff_comp hF 0) x 2 1]
  ring
lemma divergence_cross {F G : Vec → Vec} {x : Vec}
    (hF : DifferentiableAt ℝ F x) (hG : DifferentiableAt ℝ G x) :
    divergence (fun y => cross (F y) (G y)) x = dot (G x) (curl F x) - dot (F x) (curl G x) := by
  have hf (i : Fin 3) : DifferentiableAt ℝ (fun y => F y i) x :=
    (PiLp.proj 2 (𝕜 := ℝ) (fun _ : Fin 3 => ℝ) i).differentiableAt.comp x hF
  have hg (i : Fin 3) : DifferentiableAt ℝ (fun y => G y i) x :=
    (PiLp.proj 2 (𝕜 := ℝ) (fun _ : Fin 3 => ℝ) i).differentiableAt.comp x hG
  simp only [divergence, Fin.sum_univ_succ]
  change spPartial (fun y => F y 1 * G y 2 - F y 2 * G y 1) x 0 +
    (spPartial (fun y => F y 2 * G y 0 - F y 0 * G y 2) x 1 +
    (spPartial (fun y => F y 0 * G y 1 - F y 1 * G y 0) x 2 + 0)) = _
  have hm (i j k : Fin 3) :
      spPartial ((fun y => F y i) * (fun y => G y j)) x k =
        F x i * spPartial (fun y => G y j) x k +
        G x j * spPartial (fun y => F y i) x k :=
    spPartial_mul (hf i) (hg j) k
  have hs (i j k l r : Fin 3) := spPartial_sub ((hf i).mul (hg j)) ((hf k).mul (hg l)) r
  simp only [Pi.mul_apply] at hs
  simp only [hs, hm]
  simp [dot, curl, Fin.sum_univ_succ]
  ring
lemma hasDerivAt_field_energy {E B : ℝ → Vec} {e b : Vec} {t : ℝ}
    (he : HasDerivAt E e t) (hb : HasDerivAt B b t) :
    HasDerivAt (fun s => (‖E s‖ ^ 2 + ‖B s‖ ^ 2) / 2) (dot (E t) e + dot (B t) b) t := by
  have h := (he.norm_sq.add hb.norm_sq).div_const 2
  have h2 : (2 * inner ℝ (E t) e + 2 * inner ℝ (B t) b) / 2 = dot (E t) e + dot (B t) b := by
    rw [← dot_eq_inner, ← dot_eq_inner]; ring
  rwa [h2] at h
lemma maxwell_energy_balance {E B : Field} {j : Vec} {t : ℝ} {x : Vec}
    (hE : DifferentiableAt ℝ E (t, x)) (hB : DifferentiableAt ℝ B (t, x))
    (he : deriv (fun s => E (s, x)) t - curl (fun y => B (t, y)) x = -j)
    (hb : deriv (fun s => B (s, x)) t + curl (fun y => E (t, y)) x = 0) :
    deriv (fun s => (‖E (s, x)‖ ^ 2 + ‖B (s, x)‖ ^ 2) / 2) t +
      divergence (fun y => cross (E (t, y)) (B (t, y))) x = -dot (E (t, x)) j := by
  have heT : DifferentiableAt ℝ (fun s => E (s, x)) t :=
    hE.comp t (differentiableAt_id.prodMk (differentiableAt_const x))
  have hbT : DifferentiableAt ℝ (fun s => B (s, x)) t :=
    hB.comp t (differentiableAt_id.prodMk (differentiableAt_const x))
  have heX : DifferentiableAt ℝ (fun y => E (t, y)) x :=
    hE.comp x ((differentiableAt_const t).prodMk differentiableAt_id)
  have hbX : DifferentiableAt ℝ (fun y => B (t, y)) x :=
    hB.comp x ((differentiableAt_const t).prodMk differentiableAt_id)
  rw [(hasDerivAt_field_energy heT.hasDerivAt hbT.hasDerivAt).deriv, divergence_cross heX hbX]
  have he' : deriv (fun s => E (s, x)) t = curl (fun y => B (t, y)) x - j := by
    apply sub_eq_iff_eq_add.mp at he
    simpa only [sub_eq_add_neg, add_comm] using he
  have hb' : deriv (fun s => B (s, x)) t = -curl (fun y => E (t, y)) x :=
    eq_neg_of_add_eq_zero_left hb
  rw [he', hb']
  simp only [dot, PiLp.sub_apply, PiLp.neg_apply, mul_sub, mul_neg,
    Finset.sum_sub_distrib, Finset.sum_neg_distrib]
  ring
lemma fderiv_q_apply (v h : Vec) : fderiv ℝ q v h = dot (velocity v) h := by
  have hc : HasDerivAt (fun r : ℝ => v + r • h) h 0 := by
    have hh := (hasDerivAt_const (0 : ℝ) v).add ((hasDerivAt_id (0 : ℝ)).smul_const h)
    change HasDerivAt (fun r : ℝ => v + r • h) (0 + (1 : ℝ) • h) 0 at hh
    simpa only [zero_add, one_smul] using hh
  have hv : HasFDerivAt q (fderiv ℝ q v) (v + (0 : ℝ) • h) := by
    simpa only [zero_smul, add_zero] using
      (contDiff_q.differentiable (by simp : (1 : ℕ∞ω) ≠ 0) v).hasFDerivAt
  have h₁ := hv.comp_hasDerivAt 0 hc
  have h₂ := hasDerivAt_part_energy hc
  simpa using h₁.unique h₂
lemma spPartial_q (v : Vec) (i : Fin 3) : spPartial q v i = velocity v i := by
  simp [spPartial, fderiv_q_apply, dot, basis]
lemma divergence_energy_lorentz (v E B : Vec) :
    divergence (fun w => q w • (E + cross (velocity w) B)) v = dot (velocity v) E := by
  let F : Vec → Vec := fun w => E + cross (velocity w) B
  have hd (i : Fin 3) : DifferentiableAt ℝ (fun w => F w i) v :=
    (PiLp.proj 2 (𝕜 := ℝ) (fun _ : Fin 3 => ℝ) i).differentiableAt.comp v
      ((contDiff_lorentz E B).differentiable (by simp : (1 : ℕ∞ω) ≠ 0) v)
  have hh (i : Fin 3) : spPartial (fun w => (q w • F w) i) v i =
      q v * spPartial (fun w => F w i) v i + F v i * velocity v i := by
    simp only [PiLp.smul_apply, smul_eq_mul]
    rw [spPartial_mul (contDiff_q.differentiable (by simp : (1 : ℕ∞ω) ≠ 0) v) (hd i), spPartial_q]
  change (∑ i : Fin 3, spPartial (fun w => (q w • F w) i) v i) = _
  simp only [hh, Finset.sum_add_distrib, ← Finset.mul_sum]
  rw [show (∑ i : Fin 3, spPartial (fun w => F w i) v i) = 0 from divg_lorentz v E B,
    mul_zero, zero_add]
  change dot (F v) (velocity v) = _
  rw [dot_comm, show F v = E + cross (velocity v) B from rfl,
    dot_add_right, dot_cross_self_left, add_zero]
lemma integral_momentum_work {g : Vec → ℝ} (hg : ContDiff ℝ 1 g) (hc : HasCompactSupport g) (E B : Vec) :
    (∫ v, q v * ∑ i : Fin 3, (E + cross (velocity v) B) i * spPartial g v i) =
      -dot E (∫ v, g v • velocity v) := by
  let F : Vec → Vec := fun v => q v • (E + cross (velocity v) B)
  have hF : ContDiff ℝ 1 F := contDiff_q.smul (contDiff_lorentz E B)
  have hfi (i : Fin 3) : ContDiff ℝ 1 (fun v => F v i) :=
    (PiLp.proj 2 (𝕜 := ℝ) (fun _ : Fin 3 => ℝ) i).contDiff.comp hF
  have hi (i : Fin 3) : Integrable (fun v => F v i * spPartial g v i) :=
    ((hfi i).continuous.mul
      ((hg.continuous_fderiv (by simp)).clm_apply continuous_const)).integrable_of_hasCompactSupport
        (hc.fderiv_apply ℝ (basis i)).mul_left
  have hi' (i : Fin 3) : Integrable (fun v => spPartial (fun w => F w i) v i * g v) :=
    ((((hfi i).continuous_fderiv (by simp)).clm_apply continuous_const).mul hg.continuous).integrable_of_hasCompactSupport
      hc.mul_left
  have hv : Integrable (fun v => g v • velocity v) :=
    (hg.continuous.smul (contDiff_vel (k := 1)).continuous).integrable_of_hasCompactSupport hc.smul_right
  calc
    _ = ∫ v, ∑ i : Fin 3, F v i * spPartial g v i := by
      congr 1; funext v; simp only [F, PiLp.smul_apply, smul_eq_mul, Finset.mul_sum, mul_assoc]
    _ = ∑ i : Fin 3, ∫ v, F v i * spPartial g v i := integral_finsetSum _ (fun i _ => hi i)
    _ = ∑ i : Fin 3, -(∫ v, spPartial (fun w => F w i) v i * g v) := by
      congr 1; funext i; exact intg_mul_spPartial (hfi i) hg hc i
    _ = -(∫ v, divergence F v * g v) := by
      rw [Finset.sum_neg_distrib, ← integral_finsetSum _ (fun i _ => hi' i)]
      congr 2; funext v; simp only [divergence, Finset.sum_mul]
    _ = -(∫ v, dot E (g v • velocity v)) := by
      congr 1; apply integral_congr_ae; filter_upwards [] with v
      rw [show divergence F v = dot (velocity v) E from divergence_energy_lorentz v E B,
        dot_smul_right, dot_comm]; ring
    _ = _ := by simp only [dot_eq_inner]; rw [integral_inner hv E]
lemma clm_spacetime_velocity_split (L : ((ℝ × Vec) × Vec) →L[ℝ] ℝ) (u K : Vec) :
    L ((1, u), K) = L ((1, 0), 0) + ∑ i : Fin 3, u i * L ((0, basis i), 0) +
      ∑ i : Fin 3, K i * L ((0, 0), basis i) := by
  let A : Vec →L[ℝ] ((ℝ × Vec) × Vec) :=
    ((0 : Vec →L[ℝ] ℝ).prod (ContinuousLinearMap.id ℝ Vec)).prod 0
  let B : Vec →L[ℝ] ((ℝ × Vec) × Vec) :=
    (0 : Vec →L[ℝ] (ℝ × Vec)).prod (ContinuousLinearMap.id ℝ Vec)
  have hu := clm_sum_basis (L.comp A) u
  have hK := clm_sum_basis (L.comp B) K
  change L ((0, u), 0) = ∑ i : Fin 3, u i * L ((0, basis i), 0) at hu
  change L ((0, 0), K) = ∑ i : Fin 3, K i * L ((0, 0), basis i) at hK
  rw [← hu, ← hK, ← map_add, ← map_add]
  congr 1
  ext <;> simp
lemma fderiv_velocity_slice {F : (ℝ × Vec) × Vec → ℝ} {p : ℝ × Vec} {v : Vec}
    (hF : DifferentiableAt ℝ F (p, v)) (b : Vec) :
    fderiv ℝ (fun w => F (p, w)) v b = fderiv ℝ F (p, v) ((0, 0), b) := by
  have he := hF.hasFDerivAt.comp v ((hasFDerivAt_const p v).prodMk (hasFDerivAt_id v))
  exact congrArg (fun L : Vec →L[ℝ] ℝ => L b) he.fderiv
lemma q_mul_velocity (v : Vec) (i : Fin 3) : q v * velocity v i = v i := by
  simp only [velocity, PiLp.smul_apply, smul_eq_mul]
  rw [← mul_assoc, mul_inv_cancel₀ (ne_of_gt (q_pos v)), one_mul]
lemma particle_energy_balance_param {U : Set (ℝ × Vec)} {K : Set Vec}
    {F : (ℝ × Vec) × Vec → ℝ} {p : ℝ × Vec} (E B : Vec)
    (hU : IsOpen U) (hK : IsCompact K) (hp : p ∈ U)
    (hF : ContDiffOn ℝ 1 F (U ×ˢ univ))
    (hzero : ∀ x ∈ U, ∀ v ∉ K, F (x, v) = 0)
    (hV : ∀ v, fderiv ℝ F (p, v) ((1, velocity v), E + cross (velocity v) B) = 0) :
    fderiv ℝ (fun y => ∫ v : Vec, q v * F (y, v)) p (1, 0) +
      ∑ i : Fin 3, fderiv ℝ (fun y => ∫ v : Vec, v i * F (y, v)) p (0, basis i) =
      dot E (∫ v : Vec, F (p, v) • velocity v) := by
  have hdiff (v : Vec) : DifferentiableAt ℝ F (p, v) :=
    (hF.contDiffAt ((hU.prod isOpen_univ).mem_nhds ⟨hp, mem_univ _⟩)).differentiableAt (by simp)
  have hs : ContDiff ℝ 1 (fun v : Vec => F (p, v)) := by
    apply contDiffOn_univ.mp
    exact hF.comp ((contDiff_const.prodMk contDiff_id).contDiffOn) (fun v _ => ⟨hp, mem_univ v⟩)
  have hc : HasCompactSupport (fun v : Vec => F (p, v)) := cptSupp_of_zero_off hK (hzero p hp)
  have hv (v : Vec) :
      q v * fderiv ℝ F (p, v) ((1, 0), 0) +
        ∑ i : Fin 3, v i * fderiv ℝ F (p, v) ((0, basis i), 0) =
      -(q v * ∑ i : Fin 3, (E + cross (velocity v) B) i * spPartial (fun w => F (p, w)) v i) := by
    have he := congrArg (fun r : ℝ => q v * r) (hV v)
    rw [clm_spacetime_velocity_split] at he
    simp only [mul_add, Finset.mul_sum, ← mul_assoc, q_mul_velocity, mul_zero] at he
    simpa only [spPartial, fderiv_velocity_slice (hdiff v), Finset.mul_sum, ← mul_assoc] using
      (eq_neg_of_add_eq_zero_left he)
  have hproj (i : Fin 3) : ContDiff ℝ 1 (fun v : Vec => v i) :=
    (PiLp.proj 2 (𝕜 := ℝ) (fun _ : Fin 3 => ℝ) i).contDiff
  have hint := integ_param_fderiv_apply_weight hU hK hp hF
    (contDiff_q (k := 1)).continuous hzero (((1 : ℝ), (0 : Vec)), (0 : Vec))
  have hint' (i : Fin 3) := integ_param_fderiv_apply_weight hU hK hp hF
    (hproj i).continuous hzero (((0 : ℝ), basis i), (0 : Vec))
  rw [fderiv_wt_intg_unif_supp_apply hU hK hp hF contDiff_q hzero]
  simp_rw [fderiv_wt_intg_unif_supp_apply hU hK hp hF (hproj _) hzero]
  rw [← integral_finsetSum _ (fun i _ => hint' i),
    ← integral_add hint (integrable_finsetSum _ (fun i _ => hint' i))]
  calc
    _ = ∫ v : Vec, -(q v * ∑ i : Fin 3, (E + cross (velocity v) B) i *
        spPartial (fun w => F (p, w)) v i) := by
      apply integral_congr_ae; filter_upwards [] with v; exact hv v
    _ = _ := by rw [integral_neg, integral_momentum_work hs hc]; ring
lemma integral_lorentz_derivative_zero {g : Vec → ℝ}
    (hg : ContDiff ℝ 1 g) (hc : HasCompactSupport g) (E B : Vec) :
    (∫ v : Vec, fderiv ℝ g v (E + cross (velocity v) B)) = 0 := by
  have h := intg_mul_divg (contDiff_lorentz E B) hg hc
  simp only [divg_lorentz, mul_zero, integral_zero] at h
  linarith
lemma particle_number_balance_param {U : Set (ℝ × Vec)} {K : Set Vec}
    {F : (ℝ × Vec) × Vec → ℝ} {p : ℝ × Vec} (E B : Vec)
    (hU : IsOpen U) (hK : IsCompact K) (hp : p ∈ U)
    (hF : ContDiffOn ℝ 1 F (U ×ˢ univ))
    (hzero : ∀ x ∈ U, ∀ v ∉ K, F (x, v) = 0)
    (hV : ∀ v, fderiv ℝ F (p, v) ((1, velocity v), E + cross (velocity v) B) = 0) :
    fderiv ℝ (fun y => ∫ v : Vec, F (y, v)) p (1, 0) +
      ∑ i : Fin 3, fderiv ℝ (fun y => ∫ v : Vec, velocity v i * F (y, v)) p (0, basis i) = 0 := by
  have hdiff (v : Vec) : DifferentiableAt ℝ F (p, v) :=
    (hF.contDiffAt ((hU.prod isOpen_univ).mem_nhds ⟨hp, mem_univ _⟩)).differentiableAt (by simp)
  have hs : ContDiff ℝ 1 (fun v : Vec => F (p, v)) := by
    apply contDiffOn_univ.mp
    exact hF.comp ((contDiff_const.prodMk contDiff_id).contDiffOn) (fun v _ => ⟨hp, mem_univ v⟩)
  have hc : HasCompactSupport (fun v : Vec => F (p, v)) := cptSupp_of_zero_off hK (hzero p hp)
  have hvel (i : Fin 3) : ContDiff ℝ 1 (fun v => velocity v i) :=
    (PiLp.proj 2 (𝕜 := ℝ) (fun _ : Fin 3 => ℝ) i).contDiff.comp contDiff_vel
  have hint : Integrable (fun v : Vec => fderiv ℝ F (p, v) ((1, 0), 0)) := by
    simpa only [one_mul] using integ_param_fderiv_apply_weight hU hK hp hF
      (continuous_const (y := (1 : ℝ))) hzero (((1 : ℝ), (0 : Vec)), (0 : Vec))
  have hint' (i : Fin 3) := integ_param_fderiv_apply_weight hU hK hp hF
    (hvel i).continuous hzero (((0 : ℝ), basis i), (0 : Vec))
  have hv (v : Vec) :
      fderiv ℝ F (p, v) ((1, 0), 0) +
        ∑ i : Fin 3, velocity v i * fderiv ℝ F (p, v) ((0, basis i), 0) =
      -fderiv ℝ (fun w => F (p, w)) v (E + cross (velocity v) B) := by
    have he := hV v
    rw [clm_spacetime_velocity_split] at he
    have hK_eq : ∑ i : Fin 3, (E + cross (velocity v) B) i * fderiv ℝ F (p, v) ((0, 0), basis i) =
        fderiv ℝ (fun w => F (p, w)) v (E + cross (velocity v) B) := by
      rw [clm_sum_basis (fderiv ℝ (fun w => F (p, w)) v)]
      exact Finset.sum_congr rfl fun i _ => by rw [fderiv_velocity_slice (hdiff v)]
    rw [hK_eq] at he
    exact eq_neg_of_add_eq_zero_left he
  rw [fderiv_intg_unif_supp_apply hU hK hp hF hzero]
  simp_rw [fderiv_wt_intg_unif_supp_apply hU hK hp hF (hvel _) hzero]
  rw [← integral_finsetSum _ (fun i _ => hint' i),
    ← integral_add hint (integrable_finsetSum _ (fun i _ => hint' i))]
  calc
    _ = ∫ v : Vec, -fderiv ℝ (fun w => F (p, w)) v (E + cross (velocity v) B) := by
      apply integral_congr_ae; filter_upwards [] with v; exact hv v
    _ = 0 := by rw [integral_neg, integral_lorentz_derivative_zero hs hc E B, neg_zero]
lemma param_moment_component {U : Set (ℝ × Vec)} {K : Set Vec}
    {F : (ℝ × Vec) × Vec → ℝ} {p : ℝ × Vec} {g : Vec → Vec}
    (hg : Continuous g) (hK : IsCompact K) (hp : p ∈ U) (hF : ContinuousOn F (U ×ˢ univ))
    (hzero : ∀ x ∈ U, ∀ v ∉ K, F (x, v) = 0) (i : Fin 3) :
    (∫ v : Vec, F (p, v) • g v) i = ∫ v : Vec, g v i * F (p, v) := by
  have hc := hF.comp_continuous (continuous_const.prodMk continuous_id)
    (fun v : Vec => show (p, v) ∈ U ×ˢ univ from ⟨hp, mem_univ _⟩)
  have hi : Integrable (fun v : Vec => F (p, v) • g v) :=
    (hc.smul hg).integrable_of_hasCompactSupport (cptSupp_of_zero_off hK (hzero p hp)).smul_right
  rw [intg_vec_apply hi]
  simp only [PiLp.smul_apply, smul_eq_mul, mul_comm]
def energyBump : ContDiffBump (0 : Vec) := ⟨1, 2, by norm_num, by norm_num⟩
def energyCutoff (n : ℕ) (x : Vec) : ℝ := energyBump (((n : ℝ) + 1)⁻¹ • x)
lemma energyCutoff_smooth (n : ℕ) : ContDiff ℝ 1 (energyCutoff n) :=
  energyBump.contDiff.comp ((contDiff_const : ContDiff ℝ 1 (fun _ : Vec => ((n : ℝ) + 1)⁻¹)).smul
    (contDiff_id : ContDiff ℝ 1 (fun x : Vec => x)))
lemma energyCutoff_compact (n : ℕ) : HasCompactSupport (energyCutoff n) := by
  apply cptSupp_of_zero_off (isCompact_closedBall (0 : Vec) (2 * ((n : ℝ) + 1)))
  intro x hx
  have hn : 0 < (n : ℝ) + 1 := by positivity
  have hnX : 2 * ((n : ℝ) + 1) < ‖x‖ := by simpa only [Metric.mem_closedBall, dist_zero_right, not_le] using hx
  have hnx : (((n : ℝ) + 1)⁻¹ • x) ∉ Function.support energyBump := by
    rw [energyBump.support_eq]
    simp only [Metric.mem_ball, dist_zero_right, norm_smul, Real.norm_eq_abs,
      abs_of_pos (inv_pos.mpr hn), energyBump]
    have hh : 2 < ((n : ℝ) + 1)⁻¹ * ‖x‖ := by
      rw [← div_eq_inv_mul, lt_div_iff₀ hn]; exact hnX
    exact not_lt.mpr hh.le
  exact Function.notMem_support.mp hnx
lemma energyCutoff_bounds (n : ℕ) (x : Vec) : 0 ≤ energyCutoff n x ∧ energyCutoff n x ≤ 1 :=
  ⟨energyBump.nonneg, energyBump.le_one⟩
lemma energyCutoff_deriv_bound :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ n : ℕ, ∀ x : Vec, ‖fderiv ℝ (energyCutoff n) x‖ ≤ C / ((n : ℝ) + 1) := by
  have hd : ContDiff ℝ 1 (energyBump : Vec → ℝ) := energyBump.contDiff
  obtain ⟨C, hC⟩ := (hd.continuous_fderiv (by simp)).bounded_above_of_compact_support
    (energyBump.hasCompactSupport.fderiv ℝ)
  have hCp : 0 ≤ C := (norm_nonneg _).trans (hC 0)
  refine ⟨C, hCp, ?_⟩
  intro n x
  have hn : 0 < (n : ℝ) + 1 := by positivity
  have hh := (hd.differentiable (by simp) (((n : ℝ) + 1)⁻¹ • x)).hasFDerivAt.comp x
    ((hasFDerivAt_id (𝕜 := ℝ) x).const_smul (((n : ℝ) + 1)⁻¹))
  have heq := hh.fderiv
  change fderiv ℝ (energyCutoff n) x = _ at heq
  rw [heq]
  calc
    _ ≤ ‖fderiv ℝ (energyBump : Vec → ℝ) (((n : ℝ) + 1)⁻¹ • x)‖ *
        ‖((n : ℝ) + 1)⁻¹ • ContinuousLinearMap.id ℝ Vec‖ := ContinuousLinearMap.opNorm_comp_le _ _
    _ = ‖fderiv ℝ (energyBump : Vec → ℝ) (((n : ℝ) + 1)⁻¹ • x)‖ * ((n : ℝ) + 1)⁻¹ := by
      simp [norm_smul, abs_of_pos hn]
    _ ≤ C * ((n : ℝ) + 1)⁻¹ := mul_le_mul_of_nonneg_right (hC _) (inv_pos.mpr hn).le
    _ = _ := (div_eq_mul_inv _ _).symm
lemma energyCutoff_tendsto (x : Vec) :
    Filter.Tendsto (fun n => energyCutoff n x) Filter.atTop (𝓝 1) := by
  have hi : Filter.Tendsto (fun n : ℕ => ((n : ℝ) + 1)⁻¹) Filter.atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (Filter.tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop)
  have hzero : energyBump (0 : Vec) = 1 := energyBump.one_of_mem_closedBall (by simp [energyBump])
  simpa only [energyCutoff, zero_smul, hzero, Function.comp_def] using!
    energyBump.continuous.continuousAt.tendsto.comp (hi.smul_const x)
lemma energyCutoff_integral_tendsto {F : Vec → ℝ} (hF : Integrable F) :
    Filter.Tendsto (fun n => ∫ x : Vec, energyCutoff n x * F x) Filter.atTop (𝓝 (∫ x : Vec, F x)) := by
  apply tendsto_integral_of_dominated_convergence (fun x => ‖F x‖)
  · exact fun n => (energyCutoff_smooth n).continuous.aestronglyMeasurable.mul hF.aestronglyMeasurable
  · exact hF.norm
  · intro n; filter_upwards [] with x
    rw [norm_mul, Real.norm_of_nonneg (energyCutoff_bounds n x).1]
    exact mul_le_of_le_one_left (norm_nonneg _) (energyCutoff_bounds n x).2
  · filter_upwards [] with x
    simpa only [one_mul] using (energyCutoff_tendsto x).mul_const (F x)
structure TransportPrefix (s : Solution) (T : ℝ) : Prop where
  f_smooth : ContDiffOn ℝ 1 s.f (Icc 0 T ×ˢ (univ : Set Phase))
  E_smooth : ContDiffOn ℝ 1 s.E (Icc 0 T ×ˢ (univ : Set Vec))
  B_smooth : ContDiffOn ℝ 1 s.B (Icc 0 T ×ˢ (univ : Set Vec))
  nonnegative : ∀ t ∈ Icc 0 T, ∀ z, 0 ≤ s.f (t, z)
  compact : ∃ K : Set Phase, IsCompact K ∧ ∀ t ∈ Icc 0 T, tsupport (fun z => s.f (t, z)) ⊆ K
  vlasov : VlasovOn s.f s.E s.B T
namespace TransportPrefix
variable {s : Solution} {T : ℝ}
lemma differentiable_particle (hs : TransportPrefix s T) {t : ℝ} (ht : t ∈ Ioo 0 T) (z : Phase) :
    DifferentiableAt ℝ s.f (t, z) :=
  (hs.f_smooth.contDiffAt (prod_mem_nhds (Icc_mem_nhds ht.1 ht.2) univ_mem)).differentiableAt (by simp)
lemma local_data (hs : TransportPrefix s T) {t : ℝ} (ht : t ∈ Ioo 0 T) (x : Vec) :
    ∃ (U : Set (ℝ × Vec)) (K : Set Vec), IsOpen U ∧ IsCompact K ∧ (t, x) ∈ U ∧
      ContDiffOn ℝ 1 (partBySpacetime s.f) (U ×ˢ univ) ∧
      ∀ p ∈ U, ∀ v ∉ K, partBySpacetime s.f (p, v) = 0 := by
  obtain ⟨K, hK, hzero⟩ := hs.compact
  let U : Set (ℝ × Vec) := {p | p.1 ∈ Ioo 0 T}
  refine ⟨U, Prod.snd '' K, isOpen_Ioo.preimage continuous_fst, hK.image continuous_snd, ht, ?_, ?_⟩
  · exact hs.f_smooth.comp contDiff_reassociate.contDiffOn
      (fun p hp => ⟨Ioo_subset_Icc_self hp.1, mem_univ _⟩)
  · intro p hp v hv
    by_contra hn
    exact hv ⟨(p.2, v), hzero p.1 (Ioo_subset_Icc_self hp) (subset_tsupport _ hn), rfl⟩
lemma spacetime_vlasov (hs : TransportPrefix s T) {t : ℝ} (ht : t ∈ Ioo 0 T) (x v : Vec) :
    fderiv ℝ (partBySpacetime s.f) ((t, x), v) ((1, velocity v), s.E (t, x) + cross (velocity v) (s.B (t, x))) = 0 := by
  rw [fderiv_partBySpacetime (hs.differentiable_particle ht (x, v)),
    full_diral_der (hs.differentiable_particle ht (x, v))]
  exact hs.vlasov t ht x v
lemma particle_energy_balance (hs : TransportPrefix s T) {t : ℝ} (ht : t ∈ Ioo 0 T) (x : Vec) :
    fderiv ℝ (fun p : ℝ × Vec => ∫ v : Vec, q v * s.f (p.1, p.2, v)) (t, x) (1, 0) +
      ∑ i : Fin 3, fderiv ℝ (fun p : ℝ × Vec => ∫ v : Vec, v i * s.f (p.1, p.2, v)) (t, x) (0, basis i) =
      dot (s.E (t, x)) (current (fun z => s.f (t, z)) x) := by
  obtain ⟨U, K, hU, hK, hp, hF, hzero⟩ := hs.local_data ht x
  exact particle_energy_balance_param (s.E (t, x)) (s.B (t, x)) hU hK hp hF hzero (hs.spacetime_vlasov ht x)
lemma particle_energy_flux_regular (hs : TransportPrefix s T) {t : ℝ} (ht : t ∈ Ioo 0 T) (x : Vec) :
    ContDiffAt ℝ 1 (partEnergy s) (t, x) ∧ ContDiffAt ℝ 1 (partFlux s) (t, x) := by
  obtain ⟨U, K, hU, hK, hp, hF, hzero⟩ := hs.local_data ht x
  constructor
  · exact (contDiffOn_intg_unif_supp (n := 1) hU hK
      ((contDiff_q.comp contDiff_snd).contDiffOn.mul hF)
      (fun p hp v hv => by simp only [hzero p hp v hv, mul_zero])).contDiffAt (hU.mem_nhds hp)
  · exact (contDiffOn_intg_unif_supp (n := 1) hU hK
      (hF.smul contDiff_snd.contDiffOn)
      (fun p hp v hv => by
        change partBySpacetime s.f (p, v) • v = 0
        rw [hzero p hp v hv, zero_smul])).contDiffAt (hU.mem_nhds hp)
lemma particle_rho_current_regular (hs : TransportPrefix s T) {t : ℝ} (ht : t ∈ Ioo 0 T) (x : Vec) :
    ContDiffAt ℝ 1 (fun p : ℝ × Vec => rho (fun z => s.f (p.1, z)) p.2) (t, x) ∧
      ContDiffAt ℝ 1 (fun p : ℝ × Vec => current (fun z => s.f (p.1, z)) p.2) (t, x) := by
  obtain ⟨U, K, hU, hK, hp, hF, hzero⟩ := hs.local_data ht x
  constructor
  · exact (contDiffOn_intg_unif_supp (n := 1) hU hK hF hzero).contDiffAt (hU.mem_nhds hp)
  · exact (contDiffOn_intg_unif_supp (n := 1) hU hK
      (hF.smul (contDiff_vel.comp contDiff_snd).contDiffOn)
      (fun p hp v hv => by
        change partBySpacetime s.f (p, v) • velocity v = 0
        rw [hzero p hp v hv, zero_smul])).contDiffAt (hU.mem_nhds hp)
lemma partFlux_component (hs : TransportPrefix s T) {t : ℝ} (ht : t ∈ Ioo 0 T) (x : Vec) (i : Fin 3) :
    partFlux s (t, x) i = ∫ v : Vec, v i * s.f (t, x, v) := by
  obtain ⟨U, K, hU, hK, hp, hF, hzero⟩ := hs.local_data ht x
  exact param_moment_component continuous_id hK hp hF.continuousOn hzero i
lemma current_component (hs : TransportPrefix s T) {t : ℝ} (ht : t ∈ Ioo 0 T) (x : Vec) (i : Fin 3) :
    current (fun z => s.f (t, z)) x i = ∫ v : Vec, velocity v i * s.f (t, x, v) := by
  obtain ⟨U, K, hU, hK, hp, hF, hzero⟩ := hs.local_data ht x
  exact param_moment_component (contDiff_vel (k := 1)).continuous hK hp hF.continuousOn hzero i
lemma particle_energy_local (hs : TransportPrefix s T) {t : ℝ} (ht : t ∈ Ioo 0 T) (x : Vec) :
    deriv (fun r => partEnergy s (r, x)) t + divergence (fun y => partFlux s (t, y)) x =
      dot (s.E (t, x)) (current (fun z => s.f (t, z)) x) := by
  obtain ⟨henergy, hflux⟩ := particle_energy_flux_regular hs ht x
  rw [deriv_time_slice (henergy.differentiableAt (by simp))]
  apply Eq.trans _ (particle_energy_balance hs ht x)
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  have hcomp : DifferentiableAt ℝ (fun p => partFlux s p i) (t, x) :=
    (PiLp.proj 2 (𝕜 := ℝ) (fun _ : Fin 3 => ℝ) i).differentiableAt.comp (t, x)
      (hflux.differentiableAt (by simp))
  rw [spPartial_time_slice hcomp]
  have he : (fun p : ℝ × Vec => partFlux s p i) =ᶠ[𝓝 (t, x)]
      (fun p => ∫ v : Vec, v i * s.f (p.1, p.2, v)) := by
    filter_upwards [(isOpen_Ioo.preimage continuous_fst).mem_nhds ht] with p hp
    exact partFlux_component hs hp p.2 i
  rw [he.fderiv_eq (𝕜 := ℝ)]
lemma particle_continuity_local (hs : TransportPrefix s T) {t : ℝ} (ht : t ∈ Ioo 0 T) (x : Vec) :
    deriv (fun r => rho (fun z => s.f (r, z)) x) t +
      divergence (fun y => current (fun z => s.f (t, z)) y) x = 0 := by
  obtain ⟨hrho, hcurr⟩ := particle_rho_current_regular hs ht x
  obtain ⟨U, K, hU, hK, hp, hF, hzero⟩ := hs.local_data ht x
  have hbal := particle_number_balance_param (s.E (t, x)) (s.B (t, x)) hU hK hp hF hzero
    (hs.spacetime_vlasov ht x)
  rw [deriv_time_slice (hrho.differentiableAt (by simp))]
  apply Eq.trans _ hbal
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  have hcomp : DifferentiableAt ℝ (fun p : ℝ × Vec => current (fun z => s.f (p.1, z)) p.2 i) (t, x) :=
    (PiLp.proj 2 (𝕜 := ℝ) (fun _ : Fin 3 => ℝ) i).differentiableAt.comp (t, x)
      (hcurr.differentiableAt (by simp))
  rw [spPartial_time_slice hcomp]
  have he : (fun p : ℝ × Vec => current (fun z => s.f (p.1, z)) p.2 i) =ᶠ[𝓝 (t, x)]
      (fun p => ∫ v : Vec, velocity v i * s.f (p.1, p.2, v)) := by
    filter_upwards [(isOpen_Ioo.preimage continuous_fst).mem_nhds ht] with p hp
    exact current_component hs hp p.2 i
  rw [he.fderiv_eq (𝕜 := ℝ)]
  rfl
lemma velocity_slice (hs : TransportPrefix s T) {t : ℝ} (ht : t ∈ Icc 0 T) (x : Vec) :
    ContDiff ℝ 1 (fun v : Vec => s.f (t, x, v)) ∧ HasCompactSupport (fun v : Vec => s.f (t, x, v)) := by
  constructor
  · apply contDiffOn_univ.mp
    exact hs.f_smooth.comp (contDiff_const.prodMk (contDiff_const.prodMk contDiff_id)).contDiffOn
      (fun _ _ => ⟨ht, mem_univ _⟩)
  · obtain ⟨K, hK, hzero⟩ := hs.compact
    apply cptSupp_of_zero_off (hK.image continuous_snd)
    intro v hv; by_contra hn
    exact hv ⟨(x, v), hzero t ht (subset_tsupport _ hn), rfl⟩
lemma particle_energy_nonneg (hs : TransportPrefix s T) {t : ℝ} (ht : t ∈ Icc 0 T) (x : Vec) :
    0 ≤ partEnergy s (t, x) :=
  integral_nonneg fun v => mul_nonneg (q_pos v).le (hs.nonnegative t ht (x, v))
lemma particle_flux_bound (hs : TransportPrefix s T) {t : ℝ} (ht : t ∈ Icc 0 T) (x : Vec) :
    ‖partFlux s (t, x)‖ ≤ partEnergy s (t, x) := by
  obtain ⟨hf, hc⟩ := velocity_slice hs ht x
  have hi : Integrable (fun v : Vec => s.f (t, x, v) • v) :=
    (hf.continuous.smul continuous_id).integrable_of_hasCompactSupport hc.smul_right
  have hqi : Integrable (fun v : Vec => q v * s.f (t, x, v)) :=
    ((contDiff_q (k := 1)).continuous.mul hf.continuous).integrable_of_hasCompactSupport hc.mul_left
  calc
    _ ≤ ∫ v : Vec, ‖s.f (t, x, v) • v‖ := norm_integral_le_integral_norm _
    _ ≤ _ := by
      apply integral_mono hi.norm hqi
      intro v
      have hp := hs.nonnegative t ht (x, v)
      simp only [norm_smul, Real.norm_eq_abs, abs_of_nonneg hp]
      nlinarith [norm_lt_q v]
lemma prefix_memLp {F : Field}
    (hF : ∃ F₂ : ℝ → Lp Vec 2 (volume : Measure Vec), ContinuousOn F₂ (Icc 0 T) ∧
      ∀ t ∈ Icc 0 T, (F₂ t : Vec → Vec) =ᵐ[volume] fun x => F (t, x))
    {t : ℝ} (ht : t ∈ Icc 0 T) : MemLp (fun x => F (t, x)) 2 volume := by
  obtain ⟨F₂, _, heq⟩ := hF
  exact (Lp.memLp (F₂ t)).ae_eq (heq t ht)
lemma prefix_integrable_norm_sq {F : Field}
    (hF : ∃ F₂ : ℝ → Lp Vec 2 (volume : Measure Vec), ContinuousOn F₂ (Icc 0 T) ∧
      ∀ t ∈ Icc 0 T, (F₂ t : Vec → Vec) =ᵐ[volume] fun x => F (t, x))
    {t : ℝ} (ht : t ∈ Icc 0 T) : Integrable (fun x => ‖F (t, x)‖ ^ 2) := by
  have hm := prefix_memLp hF ht
  exact (memLp_two_iff_integrable_sq_norm hm.aestronglyMeasurable).mp hm
lemma prefix_continuous_integral_norm_sq {F : Field}
    (hF : ∃ F₂ : ℝ → Lp Vec 2 (volume : Measure Vec), ContinuousOn F₂ (Icc 0 T) ∧
      ∀ t ∈ Icc 0 T, (F₂ t : Vec → Vec) =ᵐ[volume] fun x => F (t, x)) :
    ContinuousOn (fun t => ∫ x : Vec, ‖F (t, x)‖ ^ 2) (Icc 0 T) := by
  obtain ⟨F₂, hc, heq⟩ := hF
  have hh : ∀ t ∈ Icc (0 : ℝ) T, (∫ x : Vec, ‖F (t, x)‖ ^ 2) = ‖F₂ t‖ ^ 2 := by
    intro t ht
    rw [← real_inner_self_eq_norm_sq, L2.inner_def]
    apply integral_congr_ae
    filter_upwards [heq t ht] with x hx
    rw [hx, real_inner_self_eq_norm_sq]
  exact (hc.norm.pow 2).congr fun t ht => hh t ht
lemma particle_energy_continuous_slab (hs : TransportPrefix s T) :
    ContinuousOn (partEnergy s) (Icc 0 T ×ˢ (univ : Set Vec)) := by
  obtain ⟨K, hK, hzero⟩ := hs.compact
  change ContinuousOn (fun p : ℝ × Vec => ∫ v : Vec, q v * s.f (p.1, p.2, v)) _
  apply contOn_intg_unif_supp (F := fun z : (ℝ × Vec) × Vec => q z.2 * s.f (z.1.1, z.1.2, z.2))
    (hK.image continuous_snd)
  · apply ((contDiff_q (k := 1)).continuous.comp continuous_snd).continuousOn.mul
    exact hs.f_smooth.continuousOn.comp (contDiff_reassociate (k := 1)).continuous.continuousOn
      fun z hz => ⟨hz.1.1, mem_univ _⟩
  · intro p hp v hv
    have hf : s.f (p.1, p.2, v) = 0 := by
      by_contra hn; exact hv ⟨(p.2, v), hzero p.1 hp.1 (subset_tsupport _ hn), rfl⟩
    simp only [hf, mul_zero]
lemma particle_flux_continuous_slab (hs : TransportPrefix s T) :
    ContinuousOn (partFlux s) (Icc 0 T ×ˢ (univ : Set Vec)) := by
  obtain ⟨K, hK, hzero⟩ := hs.compact
  change ContinuousOn (fun p : ℝ × Vec => ∫ v : Vec, s.f (p.1, p.2, v) • v) _
  apply contOn_intg_unif_supp (F := fun z : (ℝ × Vec) × Vec => s.f (z.1.1, z.1.2, z.2) • z.2)
    (hK.image continuous_snd)
  · exact (hs.f_smooth.continuousOn.comp (contDiff_reassociate (k := 1)).continuous.continuousOn
      fun z hz => ⟨hz.1.1, mem_univ _⟩).smul continuous_snd.continuousOn
  · intro p hp v hv
    have hf : s.f (p.1, p.2, v) = 0 := by
      by_contra hn; exact hv ⟨(p.2, v), hzero p.1 hp.1 (subset_tsupport _ hn), rfl⟩
    simp only [hf, zero_smul]
lemma rho_continuous_slab (hs : TransportPrefix s T) :
    ContinuousOn (fun p : ℝ × Vec => rho (fun z => s.f (p.1, z)) p.2) (Icc 0 T ×ˢ (univ : Set Vec)) := by
  obtain ⟨K, hK, hzero⟩ := hs.compact
  change ContinuousOn (fun p : ℝ × Vec => ∫ v : Vec, s.f (p.1, p.2, v)) _
  apply contOn_intg_unif_supp (F := fun z : (ℝ × Vec) × Vec => s.f (z.1.1, z.1.2, z.2))
    (hK.image continuous_snd)
  · exact hs.f_smooth.continuousOn.comp (contDiff_reassociate (k := 1)).continuous.continuousOn
      fun z hz => ⟨hz.1.1, mem_univ _⟩
  · intro p hp v hv
    by_contra hn; exact hv ⟨(p.2, v), hzero p.1 hp.1 (subset_tsupport _ hn), rfl⟩
lemma particle_energy_compact (hs : TransportPrefix s T) :
    ∃ K : Set Vec, IsCompact K ∧ ∀ t ∈ Icc 0 T, ∀ x ∉ K, partEnergy s (t, x) = 0 := by
  obtain ⟨K, hK, hzero⟩ := hs.compact
  refine ⟨Prod.fst '' K, hK.image continuous_fst, ?_⟩
  intro t ht x hx
  apply integral_eq_zero_of_ae; filter_upwards [] with v
  have hf : s.f (t, x, v) = 0 := by
    by_contra hn; exact hx ⟨(x, v), hzero t ht (subset_tsupport _ hn), rfl⟩
  simp only [hf, mul_zero, Pi.zero_apply]
lemma particle_energy_integrable (hs : TransportPrefix s T) {t : ℝ} (ht : t ∈ Icc 0 T) :
    Integrable (fun x : Vec => partEnergy s (t, x)) := by
  obtain ⟨K, hK, hz⟩ := particle_energy_compact hs
  have hc := (particle_energy_continuous_slab hs).comp_continuous
    (continuous_const.prodMk continuous_id) (fun x : Vec => ⟨ht, mem_univ _⟩)
  exact hc.integrable_of_hasCompactSupport (cptSupp_of_zero_off hK (hz t ht))
lemma weighted_phase_integrable (hs : TransportPrefix s T) {t : ℝ} (ht : t ∈ Icc 0 T) :
    Integrable (fun z : Phase => q z.2 * s.f (t, z)) := by
  have hfc : Continuous (fun z : Phase => s.f (t, z)) :=
    hs.f_smooth.continuousOn.comp_continuous (continuous_const.prodMk continuous_id)
      (fun _ => ⟨ht, mem_univ _⟩)
  have hc : Continuous (fun z : Phase => q z.2 * s.f (t, z)) :=
    ((contDiff_q (k := 1)).continuous.comp continuous_snd).mul hfc
  obtain ⟨K, hK, hKs⟩ := hs.compact
  apply hc.integrable_of_hasCompactSupport
  apply hK.of_isClosed_subset (isClosed_tsupport _)
  apply closure_minimal _ hK.isClosed
  intro z hz; by_contra hnot; apply hz
  have hf : s.f (t, z) = 0 := by
    by_contra hn; exact hnot (hKs t ht (subset_tsupport _ hn))
  change q z.2 * s.f (t, z) = 0
  rw [hf, mul_zero]
lemma phase_energy_lintegral (hs : TransportPrefix s T) {t : ℝ} (ht : t ∈ Icc 0 T) :
    (∫⁻ z : Phase, ENNReal.ofReal (q z.2 * s.f (t, z))) =
      ENNReal.ofReal (∫ x : Vec, partEnergy s (t, x)) := by
  have hi := hs.weighted_phase_integrable ht
  rw [← ofReal_integral_eq_lintegral_ofReal hi
    (ae_of_all _ fun z => mul_nonneg (q_pos z.2).le (hs.nonnegative t ht z))]
  congr 1
  exact integral_prod _ hi
end TransportPrefix
section GeneralConeFlux
lemma contDiff_coneArgument (T ε : ℝ) (x₀ : Vec) {k : ℕ∞} :
    ContDiff ℝ k (coneArgument T ε x₀) :=
  ((contDiff_const.sub contDiff_fst).pow 2 |>.sub
    ((contDiff_snd.sub contDiff_const).norm_sq ℝ)).div_const ε
lemma contDiff_coneCutoff (T ε : ℝ) (x₀ : Vec) {k : ℕ∞} :
    ContDiff ℝ k (coneCutoff T ε x₀) :=
  Real.smoothTransition.contDiff.comp (contDiff_coneArgument T ε x₀)
lemma coneArgument_fderiv (T ε : ℝ) (x₀ : Vec) (p v : ℝ × Vec) :
    fderiv ℝ (coneArgument T ε x₀) p v = (-2 * (T - p.1) * v.1 - 2 * ⟪p.2 - x₀, v.2⟫) / ε := by
  have hd := (((hasFDerivAt_const T p).sub (hasFDerivAt_fst (𝕜 := ℝ) (p := p))).pow 2).sub
    (((hasFDerivAt_snd (𝕜 := ℝ) (p := p)).sub (hasFDerivAt_const x₀ p)).norm_sq)
  have hh := hd.const_smul ε⁻¹
  have he : (fun y : ℝ × Vec => ε⁻¹ • ((T - y.1) ^ 2 - ‖y.2 - x₀‖ ^ 2)) = coneArgument T ε x₀ := by
    ext y; simp [coneArgument, div_eq_mul_inv, mul_comm]
  change HasFDerivAt (fun y => ε⁻¹ • ((T - y.1) ^ 2 - ‖y.2 - x₀‖ ^ 2)) _ p at hh
  rw [he] at hh
  rw [hh.fderiv]
  simp [smul_eq_mul, div_eq_mul_inv, inner_sub_left]
  ring
lemma coneCutoff_fderiv (T ε : ℝ) (x₀ : Vec) (p v : ℝ × Vec) :
    fderiv ℝ (coneCutoff T ε x₀) p v =
      deriv Real.smoothTransition (coneArgument T ε x₀ p) *
        ((-2 * (T - p.1) * v.1 - 2 * ⟪p.2 - x₀, v.2⟫) / ε) := by
  have hθ := (Real.smoothTransition.contDiff (n := 1)).differentiable (by simp)
  have hg := (contDiff_coneArgument T ε x₀ (k := 1)).differentiable (by simp)
  have hh := (hθ (coneArgument T ε x₀ p)).hasDerivAt.comp_hasFDerivAt p (hg p).hasFDerivAt
  change HasFDerivAt (coneCutoff T ε x₀) _ p at hh
  rw [hh.fderiv]
  simpa [smul_eq_mul] using congrArg
    (fun c : ℝ => deriv Real.smoothTransition (coneArgument T ε x₀ p) * c)
    (coneArgument_fderiv T ε x₀ p v)
def genConeShellFlux (U : ℝ × Vec → ℝ) (S_fl : Field) (R ε : ℝ) (x₀ : Vec) (p : ℝ × Vec) : ℝ :=
  (2 / ε) * deriv Real.smoothTransition (coneArgument R ε x₀ p) *
    ((R - p.1) * U p + ⟪p.2 - x₀, S_fl p⟫)
def genRadialProfile (U : ℝ × Vec → ℝ) (S_fl : Field) (t R : ℝ) (x₀ : Vec) (r : ℝ) (n : Sphere) : ℝ :=
  r * (R * U (t, x₀ + r • n.1) + r * ⟪n.1, S_fl (t, x₀ + r • n.1)⟫)
def genNullFlux (U : ℝ × Vec → ℝ) (S_fl : Field) (R : ℝ) (x₀ : Vec) (t : ℝ) (n : Sphere) : ℝ :=
  (R - t) ^ 2 * (U (t, x₀ - (R - t) • n.1) - dot n.1 (S_fl (t, x₀ - (R - t) • n.1)))
lemma sphere_neg_preserving : MeasurePreserving (Neg.neg : Sphere → Sphere) surfμ surfμ := by
  refine ⟨continuous_neg.measurable, ?_⟩
  ext A hA
  rw [Measure.map_apply continuous_neg.measurable hA,
    Measure.toSphere_apply' _ (continuous_neg.measurable hA),
    Measure.toSphere_apply' _ hA]
  have he : (Subtype.val '' ((Neg.neg : Sphere → Sphere) ⁻¹' A) : Set Vec) = -(Subtype.val '' A) := by
    ext x; constructor
    · rintro ⟨n, hn, rfl⟩; exact ⟨-n, hn, rfl⟩
    · rintro ⟨n, hn, hnx⟩; exact ⟨-n, by simpa using hn, by simpa using congrArg Neg.neg hnx⟩
  rw [he, Set.smul_neg, Measure.measure_neg]
lemma integral_sphere_neg {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W] (f : Sphere → W) :
    (∫ n : Sphere, f (-n) ∂surfμ) = ∫ n : Sphere, f n ∂surfμ :=
  sphere_neg_preserving.integral_comp (MeasurableEquiv.neg Sphere).measurableEmbedding f
lemma genNullFlux_spherical_eq (U : ℝ × Vec → ℝ) (S_fl : Field) (R t : ℝ) (x₀ : Vec) :
    (∫ n : Sphere, genNullFlux U S_fl R x₀ t n ∂surfμ) =
      ∫ n : Sphere, genRadialProfile U S_fl t (R - t) x₀ (R - t) n ∂surfμ := by
  rw [← integral_sphere_neg (fun n => genNullFlux U S_fl R x₀ t n)]
  apply integral_congr_ae; apply ae_of_all; intro n
  simp only [genNullFlux, genRadialProfile, coe_neg_sphere, smul_neg, sub_neg_eq_add,
    dot_eq_inner, inner_neg_left]
  ring
lemma genConeShellFlux_polar_kernel (U : ℝ × Vec → ℝ) (S_fl : Field)
    (R ε t r : ℝ) (x₀ : Vec) (n : Sphere) :
    r ^ 2 • genConeShellFlux U S_fl R ε x₀ (t, x₀ + r • n.1) =
      radialConeWeight (R - t) ε r * genRadialProfile U S_fl t (R - t) x₀ r n := by
  have hn : ‖r • n.1‖ ^ 2 = r ^ 2 := by
    rw [norm_smul, Real.norm_eq_abs, sph_norm, mul_one, sq_abs]
  simp only [genConeShellFlux, coneArgument, radialConeWeight, genRadialProfile,
    add_sub_cancel_left, hn, inner_smul_left, smul_eq_mul, starRingEnd_apply, star_trivial]
  ring
lemma integral_limit_nonneg_le {μ : Measure ℝ} {G : ℕ → ℝ → ℝ} {F : ℝ → ℝ}
    {C : ℝ} (hC : 0 ≤ C) (hGi : ∀ n, Integrable (G n) μ)
    (hGn : ∀ n, ∀ᵐ t ∂μ, 0 ≤ G n t)
    (hconv : ∀ᵐ t ∂μ, Filter.Tendsto (fun n => G n t) Filter.atTop (𝓝 (F t)))
    (hbound : ∀ n, (∫ t, G n t ∂μ) ≤ C) :
    Integrable F μ ∧ (∫ t, F t ∂μ) ≤ C := by
  have hFn : ∀ᵐ t ∂μ, 0 ≤ F t := by
    filter_upwards [hconv, ae_all_iff.mpr hGn] with t ht hp
    exact ge_of_tendsto' ht hp
  have hnormG (n : ℕ) : (∫ t, ‖G n t‖ ∂μ) = ∫ t, G n t ∂μ := by
    apply integral_congr_ae; filter_upwards [hGn n] with t ht; exact Real.norm_of_nonneg ht
  have hb : Filter.liminf (fun n => ∫⁻ t, ‖G n t‖ₑ ∂μ) Filter.atTop ≤ ENNReal.ofReal C := by
    apply Filter.liminf_le_of_frequently_le'
    apply Filter.Frequently.of_forall; intro n
    rw [← ofReal_integral_norm_eq_lintegral_enorm (hGi n), hnormG]
    exact ENNReal.ofReal_le_ofReal (hbound n)
  have hi := integrable_of_tendsto hconv (fun n => (hGi n).aestronglyMeasurable)
    (lt_of_le_of_lt hb ENNReal.ofReal_lt_top).ne
  refine ⟨hi, ?_⟩
  have hh := (lintegral_enorm_le_liminf_of_tendsto hconv
    (fun n => (hGi n).aestronglyMeasurable.aemeasurable.enorm)).trans hb
  rw [← ofReal_integral_norm_eq_lintegral_enorm hi, ENNReal.ofReal_le_ofReal_iff hC] at hh
  convert! hh using 1
  apply integral_congr_ae; filter_upwards [hFn] with t ht; exact (Real.norm_of_nonneg ht).symm
lemma gen_deriv_moving_energy {U : ℝ × Vec → ℝ} {S_fl : Field} {R : ℝ}
    (hU_reg : ContDiffOn ℝ 1 U (Ioo 0 R ×ˢ (univ : Set Vec)))
    (hS_reg : ContDiffOn ℝ 1 S_fl (Ioo 0 R ×ˢ (univ : Set Vec)))
    (hcons : ∀ t ∈ Ioo 0 R, ∀ x, deriv (fun r => U (r, x)) t + divergence (fun y => S_fl (t, y)) x = 0)
    {g : ℝ × Vec → ℝ} {K : Set Vec} (hK : IsCompact K)
    (hg : ContDiffOn ℝ 1 g (Ioo 0 R ×ˢ (univ : Set Vec)))
    (hz : ∀ r ∈ Ioo 0 R, ∀ x ∉ K, g (r, x) = 0)
    {t : ℝ} (ht : t ∈ Ioo 0 R) :
    HasDerivAt (fun r => ∫ x : Vec, g (r, x) * U (r, x))
      (∫ x : Vec, fderiv ℝ g (t, x) (1, 0) * U (t, x) + fderiv ℝ g (t, x) (0, S_fl (t, x))) t := by
  have hF : ContDiffOn ℝ 1 (fun p => g p * U p) (Ioo 0 R ×ˢ (univ : Set Vec)) := hg.mul hU_reg
  have hzF : ∀ r ∈ Ioo 0 R, ∀ x ∉ K, g (r, x) * U (r, x) = 0 := fun r hr x hx => by
    rw [hz r hr x hx, zero_mul]
  have hd := hasFDerivAt_intg_unif_supp isOpen_Ioo hK ht hF hzF
  have hi := fderiv_intg_unif_supp_apply isOpen_Ioo hK ht hF hzF (1 : ℝ)
  have hgg : ContDiff ℝ 1 (fun x => g (t, x)) :=
    hg.comp_contDiff (contDiff_const.prodMk contDiff_id) (fun x => ⟨ht, mem_univ x⟩)
  have hS : ContDiff ℝ 1 (fun x => S_fl (t, x)) :=
    hS_reg.comp_contDiff (contDiff_const.prodMk contDiff_id) (fun x => ⟨ht, mem_univ x⟩)
  have hEc : Continuous (fun x => U (t, x)) :=
    hU_reg.continuousOn.comp_continuous (continuous_const.prodMk continuous_id) (fun x => ⟨ht, mem_univ x⟩)
  have hgD : Continuous (fun x => fderiv ℝ g (t, x)) :=
    (hg.continuousOn_fderiv_of_isOpen (isOpen_Ioo.prod isOpen_univ) (by simp)).comp_continuous
      (continuous_const.prodMk continuous_id) (fun x => ⟨ht, mem_univ x⟩)
  have hDc : HasCompactSupport (fun x => fderiv ℝ g (t, x)) :=
    cptSupp_param_fderiv isOpen_Ioo hK ht hz
  have hgC : HasCompactSupport (fun x => g (t, x)) := cptSupp_of_zero_off hK (hz t ht)
  have hgDapply (v : ℝ × Vec) : HasCompactSupport (fun x => fderiv ℝ g (t, x) v) :=
    cptSupp_of_zero_off hDc fun x hx => by rw [image_eq_zero_of_notMem_tsupport hx, zero_apply]
  have hIt : Integrable (fun x => fderiv ℝ g (t, x) (1, 0) * U (t, x)) :=
    ((hgD.clm_apply continuous_const).mul hEc).integrable_of_hasCompactSupport (hgDapply (1, 0)).mul_right
  have hIa : Integrable (fun x => g (t, x) * divergence (fun y => S_fl (t, y)) x) :=
    (hgg.continuous.mul (cont_divg hS)).integrable_of_hasCompactSupport hgC.mul_right
  have hIs : Integrable (fun x => fderiv ℝ (fun y => g (t, y)) x (S_fl (t, x))) :=
    ((hgg.continuous_fderiv (by simp)).clm_apply hS.continuous).integrable_of_hasCompactSupport
      (cptSupp_of_zero_off (hgC.fderiv ℝ) fun x hx => by
        rw [image_eq_zero_of_notMem_tsupport hx, zero_apply])
  have heq : ∀ x : Vec, fderiv ℝ (fun p => g p * U p) (t, x) (1, 0) =
      fderiv ℝ g (t, x) (1, 0) * U (t, x) - g (t, x) * divergence (fun y => S_fl (t, y)) x := by
    intro x
    have hn : Ioo 0 R ×ˢ (univ : Set Vec) ∈ 𝓝 (t, x) :=
      (isOpen_Ioo.prod isOpen_univ).mem_nhds ⟨ht, mem_univ x⟩
    have hg' := (hg.contDiffAt hn).differentiableAt (by simp)
    have hE' := (hU_reg.contDiffAt hn).differentiableAt (by simp)
    change fderiv ℝ (g * U) (t, x) (1, 0) = _
    rw [fderiv_mul hg' hE', add_apply, smul_apply, smul_apply, smul_eq_mul, smul_eq_mul,
      ← deriv_time_slice hE']
    have hl := hcons t ht x
    rw [show deriv (fun r => U (r, x)) t = -divergence (fun y => S_fl (t, y)) x by linarith]
    ring
  have hxder (x v : Vec) : fderiv ℝ (fun y => g (t, y)) x v = fderiv ℝ g (t, x) (0, v) := by
    have hn : Ioo 0 R ×ˢ (univ : Set Vec) ∈ 𝓝 (t, x) :=
      (isOpen_Ioo.prod isOpen_univ).mem_nhds ⟨ht, mem_univ x⟩
    have hh := ((hg.contDiffAt hn).differentiableAt (by simp)).hasFDerivAt.comp x
      ((hasFDerivAt_const t x).prodMk (hasFDerivAt_id x))
    change HasFDerivAt (fun y => g (t, y)) _ x at hh
    rw [hh.fderiv]; simp
  have hh : deriv (fun r => ∫ x : Vec, g (r, x) * U (r, x)) t =
      ∫ x : Vec, fderiv ℝ g (t, x) (1, 0) * U (t, x) + fderiv ℝ g (t, x) (0, S_fl (t, x)) := by
    change fderiv ℝ (fun r => ∫ x : Vec, g (r, x) * U (r, x)) t 1 = _
    rw [hi]; simp only [heq]
    rw [integral_sub hIt hIa, intg_mul_divg hS hgg hgC, sub_neg_eq_add]
    simp_rw [← hxder]
    exact (integral_add hIt hIs).symm
  exact hh ▸ hd.differentiableAt.hasDerivAt
lemma general_null_cone_flux {U : ℝ × Vec → ℝ} {S_fl : Field} {R : ℝ} (hR : 0 ≤ R)
    (hU_reg : ContDiffOn ℝ 1 U (Ioo 0 R ×ˢ (univ : Set Vec)))
    (hS_reg : ContDiffOn ℝ 1 S_fl (Ioo 0 R ×ˢ (univ : Set Vec)))
    (hU_cont : ContinuousOn U (Icc 0 R ×ˢ (univ : Set Vec)))
    (hS_cont : ContinuousOn S_fl (Icc 0 R ×ˢ (univ : Set Vec)))
    (hU_nn : ∀ t ∈ Icc 0 R, ∀ x, 0 ≤ U (t, x))
    (hU0_int : Integrable (fun x : Vec => U (0, x)))
    (hflux : ∀ t ∈ Icc 0 R, ∀ x, ‖S_fl (t, x)‖ ≤ U (t, x))
    (hcons : ∀ t ∈ Ioo 0 R, ∀ x, deriv (fun r => U (r, x)) t + divergence (fun y => S_fl (t, y)) x = 0)
    (x₀ : Vec) :
    IntegrableOn (fun t => ∫ n : Sphere, genNullFlux U S_fl R x₀ t n ∂surfμ) (Ioo 0 R) ∧
      (∫ t in 0..R, ∫ n : Sphere, genNullFlux U S_fl R x₀ t n ∂surfμ) ≤
        ∫ x : Vec, U (0, x) := by
  simp_rw [genNullFlux_spherical_eq]
  have hshell_zero : ∀ {ε t : ℝ}, 0 < ε → t ∈ Icc 0 R → ∀ {x : Vec}, x ∉ closedBall x₀ R →
      genConeShellFlux U S_fl R ε x₀ (t, x) = 0 := by
    intro ε t hε ht x hx
    simp [genConeShellFlux, deriv_transition_zero_neg (coneArgument_neg_outside hε ht hx)]
  have hshell_nn : ∀ {ε t : ℝ}, 0 < ε → t ∈ Icc 0 R → ∀ x, 0 ≤ genConeShellFlux U S_fl R ε x₀ (t, x) := by
    intro ε t hε ht x
    by_cases hr : ‖x - x₀‖ ≤ R - t
    · apply mul_nonneg (mul_nonneg (by positivity) (deriv_transition_nonneg _))
      have hb := hflux t ht x
      have he := hU_nn t ht x
      have hc := real_inner_le_norm (-(x - x₀)) (S_fl (t, x))
      simp only [inner_neg_left, norm_neg] at hc
      nlinarith [mul_le_mul_of_nonneg_left hb (norm_nonneg (x - x₀)),
        mul_le_mul_of_nonneg_right hr he]
    · have hn : coneArgument R ε x₀ (t, x) < 0 := by
        dsimp [coneArgument]; apply div_neg_of_neg_of_pos _ hε
        push Not at hr
        nlinarith [sq_lt_sq₀ (sub_nonneg.mpr ht.2) (norm_nonneg (x - x₀)) |>.mpr hr]
      simp [genConeShellFlux, deriv_transition_zero_neg hn]
  have hshell_cont : ∀ ε : ℝ, ContinuousOn (genConeShellFlux U S_fl R ε x₀) (Icc 0 R ×ˢ (univ : Set Vec)) := by
    intro ε
    have hθ : Continuous (deriv Real.smoothTransition) :=
      (Real.smoothTransition.contDiff (n := 2)).continuous_deriv (by simp)
    exact ((continuous_const.mul (hθ.comp (contDiff_coneArgument R ε x₀ (k := 1)).continuous)).continuousOn).mul
      (((continuous_const.sub continuous_fst).continuousOn.mul hU_cont).add
        ((continuous_snd.sub continuous_const).continuousOn.inner hS_cont))
  have hshell_int_cont : ∀ {ε : ℝ}, 0 < ε →
      ContinuousOn (fun t => ∫ x : Vec, genConeShellFlux U S_fl R ε x₀ (t, x)) (Icc 0 R) := by
    intro ε hε
    exact contOn_intg_unif_supp (isCompact_closedBall x₀ R) (hshell_cont ε)
      fun t ht x hx => hshell_zero hε ht hx
  have hcone_cont : ∀ {ε : ℝ}, 0 < ε →
      ContinuousOn (fun t => ∫ x : Vec, coneCutoff R ε x₀ (t, x) * U (t, x)) (Icc 0 R) := by
    intro ε hε
    refine contOn_intg_unif_supp (isCompact_closedBall x₀ R)
      ((contDiff_coneCutoff R ε x₀ (k := 1)).continuous.continuousOn.mul hU_cont) ?_
    intro t ht x hx
    change coneCutoff R ε x₀ (t, x) * U (t, x) = 0
    rw [coneCutoff_zero_outside hε ht hx, zero_mul]
  have hcone_deriv : ∀ {ε t : ℝ}, 0 < ε → t ∈ Ioo 0 R →
      HasDerivAt (fun r => ∫ x : Vec, coneCutoff R ε x₀ (r, x) * U (r, x))
        (-(∫ x : Vec, genConeShellFlux U S_fl R ε x₀ (t, x))) t := by
    intro ε t hε ht
    have hh := gen_deriv_moving_energy hU_reg hS_reg hcons (isCompact_closedBall x₀ R)
      (contDiff_coneCutoff R ε x₀ (k := 1)).contDiffOn
      (fun r hr x hx => coneCutoff_zero_outside hε ⟨hr.1.le, hr.2.le⟩ hx) ht
    convert hh using 1
    rw [← integral_neg]; apply integral_congr_ae; apply ae_of_all; intro x
    dsimp only; rw [coneCutoff_fderiv, coneCutoff_fderiv]
    simp only [inner_zero_right, mul_zero, mul_one, sub_zero, zero_sub]
    dsimp [genConeShellFlux]; ring
  have hshell_bound : ∀ {ε : ℝ}, 0 < ε →
      (∫ t in 0..R, ∫ x : Vec, genConeShellFlux U S_fl R ε x₀ (t, x)) ≤ ∫ x : Vec, U (0, x) := by
    intro ε hε
    have hc := hcone_cont hε
    have hi := (hshell_int_cont hε).intervalIntegrable_of_Icc (μ := volume) hR
    have hf := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hR hc
      (fun t ht => hcone_deriv hε ht) hi.neg
    rw [intervalIntegral.integral_neg] at hf
    have hbpos : 0 ≤ ∫ x : Vec, coneCutoff R ε x₀ (R, x) * U (R, x) :=
      integral_nonneg fun x => mul_nonneg (Real.smoothTransition.nonneg _) (hU_nn R ⟨hR, le_rfl⟩ x)
    have hzero : (∫ x : Vec, coneCutoff R ε x₀ (0, x) * U (0, x)) ≤ ∫ x : Vec, U (0, x) := by
      refine integral_mono ?_ hU0_int fun x =>
        mul_le_of_le_one_left (hU_nn 0 ⟨le_rfl, hR⟩ x) (Real.smoothTransition.le_one _)
      apply Continuous.integrable_of_hasCompactSupport
      · exact ((contDiff_coneCutoff R ε x₀ (k := 1)).continuous.comp
          (continuous_const.prodMk continuous_id)).mul
          (hU_cont.comp_continuous (continuous_const.prodMk continuous_id) fun x => ⟨⟨le_rfl, hR⟩, mem_univ x⟩)
      · exact (cptSupp_of_zero_off (isCompact_closedBall x₀ R)
          fun x hx => coneCutoff_zero_outside hε ⟨le_rfl, hR⟩ hx).mul_right
    linarith
  have hprof_cont : ∀ {t : ℝ}, t ∈ Icc 0 R → ∀ r₀ : ℝ,
      Continuous (fun p : ℝ × Sphere => genRadialProfile U S_fl t r₀ x₀ p.1 p.2) := by
    intro t ht r₀
    have hcU := hU_cont.comp_continuous (continuous_const.prodMk continuous_id) fun x => ⟨ht, mem_univ x⟩
    have hcS := hS_cont.comp_continuous (continuous_const.prodMk continuous_id) fun x => ⟨ht, mem_univ x⟩
    have hx : Continuous (fun p : ℝ × Sphere => x₀ + p.1 • p.2.1) := by fun_prop
    exact continuous_fst.mul ((continuous_const.mul (hcU.comp hx)).add
      (continuous_fst.mul ((continuous_subtype_val.comp continuous_snd).inner (hcS.comp hx))))
  have hsph_cont : ∀ {t : ℝ}, t ∈ Icc 0 R → ∀ r₀ : ℝ,
      Continuous (fun r => ∫ n : Sphere, genRadialProfile U S_fl t r₀ x₀ r n ∂surfμ) := by
    intro t ht r₀
    apply continuousOn_univ.mp
    exact continuousOn_integral_of_compact_support (k := univ) isCompact_univ
      (hprof_cont ht r₀).continuousOn (fun _ n _ hn => (hn (mem_univ n)).elim)
  have hpolar : ∀ {ε t : ℝ}, t ∈ Icc 0 R → 0 < ε →
      (∫ x : Vec, genConeShellFlux U S_fl R ε x₀ (t, x)) =
        ∫ r in 0..(R - t), radialConeWeight (R - t) ε r *
          (∫ n : Sphere, genRadialProfile U S_fl t (R - t) x₀ r n ∂surfμ) := by
    intro ε t ht hε
    have hRt : 0 ≤ R - t := sub_nonneg.mpr ht.2
    have hC : Continuous (fun x => genConeShellFlux U S_fl R ε x₀ (t, x₀ + x)) :=
      (hshell_cont ε).comp_continuous (continuous_const.prodMk (continuous_const.add continuous_id))
        fun _ => ⟨ht, mem_univ _⟩
    have hK : HasCompactSupport (fun x => genConeShellFlux U S_fl R ε x₀ (t, x₀ + x)) :=
      cptSupp_of_zero_off (isCompact_closedBall (0 : Vec) R) fun x hx =>
        hshell_zero hε ht (by simpa only [mem_closedBall, dist_eq_norm, add_sub_cancel_left, sub_zero] using hx)
    have htrans := integral_add_left_eq_self (μ := (volume : Measure Vec))
      (fun x => genConeShellFlux U S_fl R ε x₀ (t, x)) x₀
    rw [← htrans, intg_polar (hC.integrable_of_hasCompactSupport hK)]
    simp_rw [genConeShellFlux_polar_kernel, radialConeWeight_intg_Ioi hRt hε]
    have hcont : Continuous (fun p : ℝ × Sphere =>
        radialConeWeight (R - t) ε p.1 * genRadialProfile U S_fl t (R - t) x₀ p.1 p.2) :=
      ((cont_radialConeWeight (R - t) ε).comp continuous_fst).mul (hprof_cont ht (R - t))
    have hi : Integrable (fun p : ℝ × Sphere =>
        radialConeWeight (R - t) ε p.1 * genRadialProfile U S_fl t (R - t) x₀ p.1 p.2)
          ((volume.restrict (uIoc 0 (R - t))).prod surfμ) := by
      let : IsFiniteMeasure surfμ := inferInstance
      let : IsFiniteMeasureOnCompacts ((volume : Measure ℝ).prod surfμ) :=
        Measure.prod.instIsFiniteMeasureOnCompacts _ _
      rw [uIoc_of_le hRt, Measure.restrict_prod_eq_prod_univ]
      exact (hcont.continuousOn.integrableOn_compact
        (μ := (volume : Measure ℝ).prod surfμ) (isCompact_Icc.prod isCompact_univ)).mono_set
        (prod_mono_left Ioc_subset_Icc_self)
    rw [← intervalIntegral_integral_swap hi]
    exact intervalIntegral.integral_congr fun r _ => integral_const_mul _ _
  let ε : ℕ → ℝ := fun n => 1 / ((n : ℝ) + 1)
  have hε (n : ℕ) : 0 < ε n := by dsimp [ε]; positivity
  have heps : Filter.Tendsto ε Filter.atTop (𝓝[>] (0 : ℝ)) :=
    tendsto_nhdsWithin_iff.mpr ⟨tendsto_one_div_add_atTop_nhds_zero_nat, Filter.Eventually.of_forall hε⟩
  let G : ℕ → ℝ → ℝ := fun n t => ∫ x : Vec, genConeShellFlux U S_fl R (ε n) x₀ (t, x)
  have hGi (n : ℕ) : Integrable (G n) (volume.restrict (Ioo 0 R)) :=
    ((hshell_int_cont (hε n)).integrableOn_compact isCompact_Icc).mono_set Ioo_subset_Icc_self
  have hGn (n : ℕ) : ∀ᵐ t ∂volume.restrict (Ioo 0 R), 0 ≤ G n t :=
    ae_restrict_of_forall_mem measurableSet_Ioo fun t ht =>
      integral_nonneg fun x => hshell_nn (hε n) ⟨ht.1.le, ht.2.le⟩ x
  have hconv : ∀ᵐ t ∂volume.restrict (Ioo 0 R), Filter.Tendsto (fun n => G n t) Filter.atTop
      (𝓝 (∫ n : Sphere, genRadialProfile U S_fl t (R - t) x₀ (R - t) n ∂surfμ)) := by
    apply ae_restrict_of_forall_mem measurableSet_Ioo; intro t ht
    have hh := radialConeWeight_tendsto (sub_pos.mpr ht.2)
      (hsph_cont (Ioo_subset_Icc_self ht) (R - t)).continuousOn
    have hh' : Filter.Tendsto (fun δ => ∫ x : Vec, genConeShellFlux U S_fl R δ x₀ (t, x))
        (𝓝[>] (0 : ℝ)) (𝓝 (∫ n : Sphere, genRadialProfile U S_fl t (R - t) x₀ (R - t) n ∂surfμ)) := by
      refine hh.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with δ hδ
      exact (hpolar (Ioo_subset_Icc_self ht) hδ).symm
    exact hh'.comp heps
  have hb (n : ℕ) : (∫ t in Ioo 0 R, G n t) ≤ ∫ x : Vec, U (0, x) := by
    rw [restrict_Ioo_eq_restrict_Ioc, ← intervalIntegral.integral_of_le hR]
    exact hshell_bound (hε n)
  obtain ⟨hi, hlim⟩ := integral_limit_nonneg_le
    (integral_nonneg (hU_nn 0 ⟨le_rfl, hR⟩)) hGi hGn hconv hb
  refine ⟨hi, ?_⟩
  rwa [restrict_Ioo_eq_restrict_Ioc, ← intervalIntegral.integral_of_le hR] at hlim
end GeneralConeFlux
end
end OAI.RVM
namespace OMA.H4Bridge
noncomputable section
open OMA.S_wp_regularity_of_solutions_of_vlasov_maxwell_equations MeasureTheory Set Filter
open scoped ContDiff ENNReal Topology
section
variable {ι : Type} [Fintype ι]
def kappa (S : Plasma ι) (j : ι) : ℝ := S.charge j / (S.mass j * S.c ^ 2)
def energyWeight (S : Plasma ι) (j : ι) : ℝ := S.mass j * S.c ^ 2 / S.ε₀
lemma energyWeight_pos (S : Plasma ι) (j : ι) : 0 < energyWeight S j :=
  div_pos (mul_pos (S.mass_pos j) (sq_pos_of_pos S.c_pos)) S.ε₀_pos
lemma energyWeight_mul_kappa (S : Plasma ι) (j : ι) :
    energyWeight S j * kappa S j = S.charge j / S.ε₀ := by
  unfold energyWeight kappa
  have hm := (S.mass_pos j).ne'
  have hc := S.c_pos.ne'
  field_simp
def rescaledInit (S : Plasma ι) (d : Datum ι) (j : ι) (z : Phase) : ℝ :=
  (S.mass j * S.c) ^ 3 * d.f₀ j (z.1, (S.mass j * S.c) • z.2)
lemma rescaledInit_nonneg (S : Plasma ι) (d : Datum ι) (hd : Admissible S d) (j : ι) (z : Phase) :
    0 ≤ rescaledInit S d j z :=
  mul_nonneg (pow_nonneg (mul_pos (S.mass_pos j) S.c_pos).le 3) ((hd.1 j).2.2 _)
def totalInitialEnergy (S : Plasma ι) (d : Datum ι) : ℝ :=
  ∫ x : Vec, ((‖d.E₀ x‖ ^ 2 + ‖S.c • d.B₀ x‖ ^ 2) / 2 +
    ∑ j : ι, energyWeight S j * ∫ p : Vec, OAI.RVM.q p * rescaledInit S d j (x, p))
lemma totalInitialEnergy_nonneg (S : Plasma ι) (d : Datum ι) (hd : Admissible S d) :
    0 ≤ totalInitialEnergy S d := by
  apply integral_nonneg; intro x
  refine add_nonneg (by positivity) (Finset.sum_nonneg fun j _ => ?_)
  refine mul_nonneg (energyWeight_pos S j).le (integral_nonneg fun p => ?_)
  exact mul_nonneg (OAI.RVM.q_pos p).le (rescaledInit_nonneg S d hd j (x, p))
def spSol (S : Plasma ι) (s : Solution ι) (j : ι) : OAI.RVM.Solution :=
  ⟨s.f j, fun p => kappa S j • s.E p, fun p => kappa S j • s.B p⟩
lemma divergence_smul {F : Vec → Vec} {x : Vec} (c : ℝ) (hF : DifferentiableAt ℝ F x) :
    OAI.RVM.divergence (fun y => c • F y) x = c * OAI.RVM.divergence F x := by
  unfold OAI.RVM.divergence OAI.RVM.spPartial
  rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro m _
  have hm : DifferentiableAt ℝ (fun y => F y m) x :=
    (PiLp.proj 2 (𝕜 := ℝ) (fun _ : Fin 3 => ℝ) m).differentiableAt.comp x hF
  change fderiv ℝ (fun y => c * F y m) x (OAI.RVM.basis m) = _
  rw [fderiv_const_mul hm, smul_apply, smul_eq_mul]
lemma divergence_sum {α : Type*} (A : Finset α) {F : α → Vec → Vec} {x : Vec}
    (hF : ∀ a ∈ A, DifferentiableAt ℝ (F a) x) :
    OAI.RVM.divergence (fun y => ∑ a ∈ A, F a y) x = ∑ a ∈ A, OAI.RVM.divergence (F a) x := by
  classical
  induction A using Finset.induction_on with
  | empty => simp [OAI.RVM.divergence, OAI.RVM.spPartial]
  | @insert a B ha ih =>
    have hFa : DifferentiableAt ℝ (F a) x := hF a (Finset.mem_insert_self a B)
    have hFB : DifferentiableAt ℝ (fun y => ∑ b ∈ B, F b y) x :=
      DifferentiableAt.fun_sum fun b hb => hF b (Finset.mem_insert_of_mem hb)
    have heq : (fun y => ∑ b ∈ insert a B, F b y) = fun y => F a y + ∑ b ∈ B, F b y := by
      ext y m; simp [Finset.sum_insert ha]
    rw [heq, OAI.RVM.divergence_add hFa hFB,
      ih (fun b hb => hF b (Finset.mem_insert_of_mem hb)), Finset.sum_insert ha]
lemma spSol_transportPrefix (S : Plasma ι) (d : Datum ι) (hd : Admissible S d)
    (s : Solution ι) (T : ℝ) (G : ι → Phase → ℝ → Phase)
    (hode : ∀ j z, ∀ t ∈ Icc 0 T,
      HasDerivWithinAt (G j z)
        (OAI.RVM.velocity (G j z t).2,
          kappa S j • (s.E (t, (G j z t).1) + cross (OAI.RVM.velocity (G j z t).2) (s.B (t, (G j z t).1))))
        (Icc 0 T) t)
    (sur : ∀ j, ∀ t ∈ Icc 0 T, Function.Surjective (G j · t))
    (tr : ∀ j z, ∀ t ∈ Icc 0 T, s.f j (t, G j z t) = rescaledInit S d j z)
    (hf : ∀ j, ContDiffOn ℝ ∞ (s.f j) (densitySlab T))
    (hc : ∃ K : Set Phase, IsCompact K ∧ ∀ j, ∀ t ∈ Icc 0 T, tsupport (fun z => s.f j (t, z)) ⊆ K)
    (hE : ContDiffOn ℝ ∞ s.E (fieldSlab T))
    (hB : ContDiffOn ℝ ∞ s.B (fieldSlab T))
    (j : ι) :
    OAI.RVM.TransportPrefix (spSol S s j) T := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact ((hf j).of_le (by simp)).mono fun p hp => hp.1
  · exact ((hE.of_le (by simp)).const_smul (kappa S j)).mono fun p hp => hp.1
  · exact ((hB.of_le (by simp)).const_smul (kappa S j)).mono fun p hp => hp.1
  · intro t ht y
    obtain ⟨z, rfl⟩ := sur j t ht y
    change 0 ≤ s.f j (t, G j z t)
    rw [tr j z t ht]; exact rescaledInit_nonneg S d hd j z
  · obtain ⟨K, hK, hKs⟩ := hc; exact ⟨K, hK, hKs j⟩
  · intro t ht x v
    have htJ : t ∈ Icc 0 T := ⟨ht.1.le, ht.2.le⟩
    obtain ⟨z, hz⟩ := sur j t htJ (x, v)
    have hzx : (G j z t).1 = x := congrArg Prod.fst hz
    have hzv : (G j z t).2 = v := congrArg Prod.snd hz
    have hev : (fun r => s.f j (r, (G j z r).1, (G j z r).2)) =ᶠ[𝓝 t] fun _ => rescaledInit S d j z := by
      filter_upwards [Icc_mem_nhds ht.1 ht.2] with r hr; exact tr j z r hr
    have hconst : HasDerivAt (fun r => s.f j (r, (G j z r).1, (G j z r).2)) 0 t :=
      (hasDerivAt_const t (rescaledInit S d j z)).congr_of_eventuallyEq hev
    have hf_diff : DifferentiableAt ℝ (s.f j) (t, (G j z t).1, (G j z t).2) := by
      have hmem : densitySlab T ∈ 𝓝 (t, (G j z t).1, (G j z t).2) :=
        continuous_fst.continuousAt.preimage_mem_nhds (Icc_mem_nhds ht.1 ht.2)
      exact ((hf j).contDiffAt hmem).differentiableAt (by simp)
    have hG := (hode j z t htJ).hasDerivAt (Icc_mem_nhds ht.1 ht.2)
    have hchain := OAI.RVM.hasDerivAt_part_along_curve
      (X := fun r => (G j z r).1) (V := fun r => (G j z r).2) hf_diff hG.fst hG.snd
    have hu := hchain.unique hconst
    rw [hzx, hzv] at hu
    have hsmul : kappa S j • (s.E (t, x) + cross (OAI.RVM.velocity v) (s.B (t, x))) =
        kappa S j • s.E (t, x) + OAI.RVM.cross (OAI.RVM.velocity v) (kappa S j • s.B (t, x)) := by
      change kappa S j • (s.E (t, x) + OAI.RVM.cross (OAI.RVM.velocity v) (s.B (t, x))) = _
      rw [smul_add, ← OAI.RVM.cross_smul_right]
    simpa only [spSol, hsmul] using hu
def multiEnergy (S : Plasma ι) (s : Solution ι) (p : ℝ × Vec) : ℝ :=
  (‖s.E p‖ ^ 2 + ‖s.B p‖ ^ 2) / 2 +
    ∑ j : ι, energyWeight S j * OAI.RVM.partEnergy (spSol S s j) p
def multiFlux (S : Plasma ι) (s : Solution ι) (p : ℝ × Vec) : Vec :=
  OAI.RVM.cross (s.E p) (s.B p) +
    ∑ j : ι, energyWeight S j • OAI.RVM.partFlux (spSol S s j) p
lemma multiEnergy_nonneg (S : Plasma ι) (s : Solution ι) {T : ℝ}
    (htrans : ∀ j, OAI.RVM.TransportPrefix (spSol S s j) T)
    {t : ℝ} (ht : t ∈ Icc 0 T) (x : Vec) :
    0 ≤ multiEnergy S s (t, x) := by
  refine add_nonneg (by positivity) (Finset.sum_nonneg fun j _ => ?_)
  exact mul_nonneg (energyWeight_pos S j).le
    (OAI.RVM.TransportPrefix.particle_energy_nonneg (htrans j) ht x)
lemma multi_local_energy (S : Plasma ι) (s : Solution ι) {T : ℝ}
    (htrans : ∀ j, OAI.RVM.TransportPrefix (spSol S s j) T)
    (hE : ContDiffOn ℝ 1 s.E (Icc 0 T ×ˢ (univ : Set Vec)))
    (hB : ContDiffOn ℝ 1 s.B (Icc 0 T ×ˢ (univ : Set Vec)))
    (hm : ∀ t ∈ Ico 0 T, ∀ x,
      derivWithin (fun r => s.E (r, x)) (Ici 0) t - curl (fun y => s.B (t, y)) x =
        -(∑ j, (S.charge j / S.ε₀) • ∫ p : Vec, s.f j (t, x, p) • OAI.RVM.velocity p) ∧
      derivWithin (fun r => s.B (r, x)) (Ici 0) t + curl (fun y => s.E (t, y)) x = 0)
    {t : ℝ} (ht : t ∈ Ioo 0 T) (x : Vec) :
    deriv (fun r => multiEnergy S s (r, x)) t +
      OAI.RVM.divergence (fun y => multiFlux S s (t, y)) x = 0 := by
  have hdE : DifferentiableAt ℝ s.E (t, x) :=
    (hE.contDiffAt (prod_mem_nhds (Icc_mem_nhds ht.1 ht.2) univ_mem)).differentiableAt (by simp)
  have hdB : DifferentiableAt ℝ s.B (t, x) :=
    (hB.contDiffAt (prod_mem_nhds (Icc_mem_nhds ht.1 ht.2) univ_mem)).differentiableAt (by simp)
  obtain ⟨hme, hmb⟩ := hm t ⟨ht.1.le, ht.2⟩ x
  rw [derivWithin_of_mem_nhds (Ici_mem_nhds ht.1)] at hme hmb
  have hmax := OAI.RVM.maxwell_energy_balance hdE hdB hme hmb
  have heT : DifferentiableAt ℝ (fun r => s.E (r, x)) t :=
    hdE.comp t (differentiableAt_id.prodMk (differentiableAt_const x))
  have hbT : DifferentiableAt ℝ (fun r => s.B (r, x)) t :=
    hdB.comp t (differentiableAt_id.prodMk (differentiableAt_const x))
  have hfT : DifferentiableAt ℝ (fun r => (‖s.E (r, x)‖ ^ 2 + ‖s.B (r, x)‖ ^ 2) / 2) t :=
    ((heT.norm_sq (𝕜 := ℝ)).add (hbT.norm_sq (𝕜 := ℝ))).div_const 2
  have hp_reg (j : ι) := OAI.RVM.TransportPrefix.particle_energy_flux_regular (htrans j) ht x
  have hpT (j : ι) : DifferentiableAt ℝ (fun r => OAI.RVM.partEnergy (spSol S s j) (r, x)) t :=
    DifferentiableAt.comp t (f := fun r : ℝ => (r, x)) (g := OAI.RVM.partEnergy (spSol S s j))
      ((hp_reg j).1.differentiableAt (by simp)) (differentiableAt_id.prodMk (differentiableAt_const x))
  have hsumT : DifferentiableAt ℝ
      (fun r => ∑ j : ι, energyWeight S j * OAI.RVM.partEnergy (spSol S s j) (r, x)) t :=
    DifferentiableAt.fun_sum fun j _ => (hpT j).const_mul (energyWeight S j)
  have hd_energy : deriv (fun r => multiEnergy S s (r, x)) t =
      deriv (fun r => (‖s.E (r, x)‖ ^ 2 + ‖s.B (r, x)‖ ^ 2) / 2) t +
        ∑ j : ι, energyWeight S j * deriv (fun r => OAI.RVM.partEnergy (spSol S s j) (r, x)) t := by
    unfold multiEnergy
    have h1 := deriv_add hfT hsumT
    have h2 : deriv (fun r => ∑ j : ι, energyWeight S j * OAI.RVM.partEnergy (spSol S s j) (r, x)) t =
        ∑ j : ι, energyWeight S j * deriv (fun r => OAI.RVM.partEnergy (spSol S s j) (r, x)) t := by
      rw [deriv_fun_sum fun j _ => (hpT j).const_mul (energyWeight S j)]
      exact Finset.sum_congr rfl fun j _ => deriv_const_mul (energyWeight S j) (hpT j)
    exact h1.trans (congrArg _ h2)
  have hcrossX : DifferentiableAt ℝ (fun y => OAI.RVM.cross (s.E (t, y)) (s.B (t, y))) x :=
    ((OAI.RVM.contDiff_cross (k := 1)).differentiable (by simp) _).comp x
      ((hdE.comp x ((differentiableAt_const t).prodMk differentiableAt_id)).prodMk
        (hdB.comp x ((differentiableAt_const t).prodMk differentiableAt_id)))
  have hfluxX (j : ι) : DifferentiableAt ℝ (fun y => OAI.RVM.partFlux (spSol S s j) (t, y)) x :=
    DifferentiableAt.comp x (f := fun y : Vec => (t, y)) (g := OAI.RVM.partFlux (spSol S s j))
      ((hp_reg j).2.differentiableAt (by simp)) ((differentiableAt_const t).prodMk differentiableAt_id)
  have hsumX : DifferentiableAt ℝ
      (fun y => ∑ j : ι, energyWeight S j • OAI.RVM.partFlux (spSol S s j) (t, y)) x :=
    DifferentiableAt.fun_sum fun j _ => (hfluxX j).const_smul (energyWeight S j)
  have hd_flux : OAI.RVM.divergence (fun y => multiFlux S s (t, y)) x =
      OAI.RVM.divergence (fun y => OAI.RVM.cross (s.E (t, y)) (s.B (t, y))) x +
        ∑ j : ι, energyWeight S j * OAI.RVM.divergence (fun y => OAI.RVM.partFlux (spSol S s j) (t, y)) x := by
    unfold multiFlux
    rw [OAI.RVM.divergence_add hcrossX hsumX,
      divergence_sum Finset.univ (F := fun j y => energyWeight S j • OAI.RVM.partFlux (spSol S s j) (t, y))
        (fun j _ => (hfluxX j).const_smul (energyWeight S j))]
    congr 1
    exact Finset.sum_congr rfl fun j _ => divergence_smul (energyWeight S j) (hfluxX j)
  have hpart : ∑ j : ι, energyWeight S j *
      (deriv (fun r => OAI.RVM.partEnergy (spSol S s j) (r, x)) t +
        OAI.RVM.divergence (fun y => OAI.RVM.partFlux (spSol S s j) (t, y)) x) =
      OAI.RVM.dot (s.E (t, x))
        (∑ j : ι, (S.charge j / S.ε₀) • ∫ p : Vec, s.f j (t, x, p) • OAI.RVM.velocity p) := by
    rw [OAI.RVM.dot_eq_inner, inner_sum]
    apply Finset.sum_congr rfl; intro j _
    rw [OAI.RVM.TransportPrefix.particle_energy_local (htrans j) ht x]
    change energyWeight S j * OAI.RVM.dot (kappa S j • s.E (t, x)) (OAI.RVM.current (fun z => s.f j (t, z)) x) = _
    rw [OAI.RVM.dot_smul_left, ← mul_assoc, energyWeight_mul_kappa, inner_smul_right,
      ← OAI.RVM.dot_eq_inner, OAI.RVM.current]
  have hsplit : (∑ j : ι, energyWeight S j * deriv (fun r => OAI.RVM.partEnergy (spSol S s j) (r, x)) t) +
      (∑ j : ι, energyWeight S j * OAI.RVM.divergence (fun y => OAI.RVM.partFlux (spSol S s j) (t, y)) x) =
      ∑ j : ι, energyWeight S j *
        (deriv (fun r => OAI.RVM.partEnergy (spSol S s j) (r, x)) t +
          OAI.RVM.divergence (fun y => OAI.RVM.partFlux (spSol S s j) (t, y)) x) := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun j _ => (mul_add _ _ _).symm
  rw [hd_energy, hd_flux]
  linarith [hmax, hpart, hsplit]
lemma multi_flux_bound (S : Plasma ι) (s : Solution ι) {T : ℝ}
    (htrans : ∀ j, OAI.RVM.TransportPrefix (spSol S s j) T)
    {t : ℝ} (ht : t ∈ Icc 0 T) (x : Vec) :
    ‖multiFlux S s (t, x)‖ ≤ multiEnergy S s (t, x) := by
  refine (norm_add_le _ _).trans (add_le_add (OAI.RVM.poynting_norm_le_energy _ _) ?_)
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ => ?_)
  rw [norm_smul, Real.norm_eq_abs, abs_of_pos (energyWeight_pos S j)]
  exact mul_le_mul_of_nonneg_left
    (OAI.RVM.TransportPrefix.particle_flux_bound (htrans j) ht x) (energyWeight_pos S j).le
lemma multiEnergy_regular (S : Plasma ι) (s : Solution ι) {T : ℝ}
    (htrans : ∀ j, OAI.RVM.TransportPrefix (spSol S s j) T)
    (hE : ContDiffOn ℝ 1 s.E (Icc 0 T ×ˢ (univ : Set Vec)))
    (hB : ContDiffOn ℝ 1 s.B (Icc 0 T ×ˢ (univ : Set Vec))) :
    ContDiffOn ℝ 1 (multiEnergy S s) (Ioo 0 T ×ˢ (univ : Set Vec)) ∧
      ContDiffOn ℝ 1 (multiFlux S s) (Ioo 0 T ×ˢ (univ : Set Vec)) ∧
      ContinuousOn (multiEnergy S s) (Icc 0 T ×ˢ (univ : Set Vec)) ∧
      ContinuousOn (multiFlux S s) (Icc 0 T ×ˢ (univ : Set Vec)) := by
  have hEo := hE.mono (Set.prod_mono Ioo_subset_Icc_self Subset.rfl)
  have hBo := hB.mono (Set.prod_mono Ioo_subset_Icc_self Subset.rfl)
  refine ⟨?_, ?_, ?_, ?_⟩
  · refine (((hEo.norm_sq ℝ).add (hBo.norm_sq ℝ)).div_const 2).add ?_
    refine ContDiffOn.sum fun j _ => contDiffOn_const.mul fun p hp => ?_
    exact (OAI.RVM.TransportPrefix.particle_energy_flux_regular (htrans j) hp.1 p.2).1.contDiffWithinAt
  · refine ((OAI.RVM.contDiff_cross (k := 1)).contDiffOn.comp (hEo.prodMk hBo) fun _ _ => mem_univ _).add ?_
    refine ContDiffOn.sum fun j _ => ?_
    have hfj : ContDiffOn ℝ 1 (OAI.RVM.partFlux (spSol S s j)) (Ioo 0 T ×ˢ (univ : Set Vec)) :=
      fun p hp => (OAI.RVM.TransportPrefix.particle_energy_flux_regular (htrans j) hp.1 p.2).2.contDiffWithinAt
    exact hfj.const_smul (energyWeight S j)
  · refine (((hE.continuousOn.norm.pow 2).add (hB.continuousOn.norm.pow 2)).div_const 2).add ?_
    exact continuousOn_finsetSum _ fun j _ =>
      continuousOn_const.mul (OAI.RVM.TransportPrefix.particle_energy_continuous_slab (htrans j))
  · refine ((OAI.RVM.contDiff_cross (k := 1)).continuous.comp_continuousOn
      (hE.continuousOn.prodMk hB.continuousOn)).add ?_
    exact continuousOn_finsetSum _ fun j _ =>
      (OAI.RVM.TransportPrefix.particle_flux_continuous_slab (htrans j)).const_smul (energyWeight S j)
lemma multiEnergy_integrable (S : Plasma ι) (s : Solution ι) {T : ℝ}
    (htrans : ∀ j, OAI.RVM.TransportPrefix (spSol S s j) T)
    (hEL2 : ∃ h : ℝ → Lp Vec 2 (volume : Measure Vec), ContinuousOn h (Icc 0 T) ∧
      ∀ t ∈ Icc 0 T, (h t : Vec → Vec) =ᵐ[volume] fun x => s.E (t, x))
    (hBL2 : ∃ h : ℝ → Lp Vec 2 (volume : Measure Vec), ContinuousOn h (Icc 0 T) ∧
      ∀ t ∈ Icc 0 T, (h t : Vec → Vec) =ᵐ[volume] fun x => s.B (t, x))
    {t : ℝ} (ht : t ∈ Icc 0 T) :
    Integrable (fun x : Vec => multiEnergy S s (t, x)) := by
  refine (((OAI.RVM.TransportPrefix.prefix_integrable_norm_sq hEL2 ht).add
    (OAI.RVM.TransportPrefix.prefix_integrable_norm_sq hBL2 ht)).div_const 2).add ?_
  exact integrable_finsetSum _ fun j _ =>
    (OAI.RVM.TransportPrefix.particle_energy_integrable (htrans j) ht).const_mul (energyWeight S j)
lemma multi_energy_conserved (S : Plasma ι) (s : Solution ι) {T : ℝ}
    (htrans : ∀ j, OAI.RVM.TransportPrefix (spSol S s j) T)
    (hE : ContDiffOn ℝ 1 s.E (Icc 0 T ×ˢ (univ : Set Vec)))
    (hB : ContDiffOn ℝ 1 s.B (Icc 0 T ×ˢ (univ : Set Vec)))
    (hEL2 : ∃ h : ℝ → Lp Vec 2 (volume : Measure Vec), ContinuousOn h (Icc 0 T) ∧
      ∀ t ∈ Icc 0 T, (h t : Vec → Vec) =ᵐ[volume] fun x => s.E (t, x))
    (hBL2 : ∃ h : ℝ → Lp Vec 2 (volume : Measure Vec), ContinuousOn h (Icc 0 T) ∧
      ∀ t ∈ Icc 0 T, (h t : Vec → Vec) =ᵐ[volume] fun x => s.B (t, x))
    (hm : ∀ t ∈ Ico 0 T, ∀ x,
      derivWithin (fun r => s.E (r, x)) (Ici 0) t - curl (fun y => s.B (t, y)) x =
        -(∑ j, (S.charge j / S.ε₀) • ∫ p : Vec, s.f j (t, x, p) • OAI.RVM.velocity p) ∧
      derivWithin (fun r => s.B (r, x)) (Ici 0) t + curl (fun y => s.E (t, y)) x = 0)
    {t₁ : ℝ} (ht₁ : t₁ ∈ Icc 0 T) :
    (∫ x : Vec, multiEnergy S s (t₁, x)) = ∫ x : Vec, multiEnergy S s (0, x) := by
  rcases eq_or_lt_of_le ht₁.1 with rfl | ht₁pos
  · rfl
  have hint : ∀ t ∈ Icc 0 T, Integrable (fun x : Vec => multiEnergy S s (t, x)) :=
    fun _ ht => multiEnergy_integrable S s htrans hEL2 hBL2 ht
  obtain ⟨hE_reg, hF_reg, hE_slab, _⟩ := multiEnergy_regular S s htrans hE hB
  have hInt_cont : ContinuousOn (fun t => ∫ x : Vec, multiEnergy S s (t, x)) (Icc 0 T) := by
    have he := OAI.RVM.TransportPrefix.prefix_continuous_integral_norm_sq hEL2
    have hb := OAI.RVM.TransportPrefix.prefix_continuous_integral_norm_sq hBL2
    have hp (j : ι) : ContinuousOn (fun t => ∫ x : Vec, OAI.RVM.partEnergy (spSol S s j) (t, x)) (Icc 0 T) := by
      obtain ⟨K, hK, hz⟩ := OAI.RVM.TransportPrefix.particle_energy_compact (htrans j)
      exact OAI.RVM.contOn_intg_unif_supp hK
        (OAI.RVM.TransportPrefix.particle_energy_continuous_slab (htrans j)) hz
    have hsum : ContinuousOn
        (fun t => ((∫ x : Vec, ‖s.E (t, x)‖ ^ 2) + ∫ x : Vec, ‖s.B (t, x)‖ ^ 2) / 2 +
          ∑ j : ι, energyWeight S j * ∫ x : Vec, OAI.RVM.partEnergy (spSol S s j) (t, x)) (Icc 0 T) :=
      (((he.add hb).div_const 2).add (continuousOn_finsetSum _ fun j _ => continuousOn_const.mul (hp j)))
    refine hsum.congr fun t ht => ?_
    dsimp only; unfold multiEnergy
    have hi1 : Integrable (fun x : Vec => (‖s.E (t, x)‖ ^ 2 + ‖s.B (t, x)‖ ^ 2) / 2) :=
      ((OAI.RVM.TransportPrefix.prefix_integrable_norm_sq hEL2 ht).add
        (OAI.RVM.TransportPrefix.prefix_integrable_norm_sq hBL2 ht)).div_const 2
    have hi2 : Integrable (fun x : Vec => ∑ j : ι, energyWeight S j * OAI.RVM.partEnergy (spSol S s j) (t, x)) :=
      integrable_finsetSum _ fun j _ =>
        (OAI.RVM.TransportPrefix.particle_energy_integrable (htrans j) ht).const_mul (energyWeight S j)
    rw [integral_add hi1 hi2, integral_div,
      integral_add (OAI.RVM.TransportPrefix.prefix_integrable_norm_sq hEL2 ht)
        (OAI.RVM.TransportPrefix.prefix_integrable_norm_sq hBL2 ht),
      integral_finsetSum _ fun j _ =>
        (OAI.RVM.TransportPrefix.particle_energy_integrable (htrans j) ht).const_mul (energyWeight S j)]
    congr 1; exact Finset.sum_congr rfl fun j _ => integral_const_mul _ _
  obtain ⟨B_sup, hB_sup⟩ := isCompact_Icc.bddAbove_image hInt_cont
  have hB' : ∀ t ∈ Icc 0 T, (∫ x : Vec, multiEnergy S s (t, x)) ≤ B_sup := fun t ht => hB_sup ⟨t, ht, rfl⟩
  obtain ⟨C_cut, hC_cut, hb_cut⟩ := OAI.RVM.energyCutoff_deriv_bound
  have hinc (n : ℕ) :
      ‖(∫ x : Vec, OAI.RVM.energyCutoff n x * multiEnergy S s (t₁, x)) -
        (∫ x : Vec, OAI.RVM.energyCutoff n x * multiEnergy S s (0, x))‖ ≤
        (C_cut / ((n : ℝ) + 1)) * B_sup * t₁ := by
    have hg := OAI.RVM.energyCutoff_smooth n
    have hc := OAI.RVM.energyCutoff_compact n
    let Φ : ℝ → ℝ := fun r => ∫ x : Vec, OAI.RVM.energyCutoff n x * multiEnergy S s (r, x)
    have hsub : Icc 0 t₁ ⊆ Icc 0 T := Icc_subset_Icc le_rfl ht₁.2
    have hΦ_cont : ContinuousOn Φ (Icc 0 t₁) := by
      refine (OAI.RVM.contOn_intg_unif_supp hc
        ((hg.continuous.comp continuous_snd).continuousOn.mul hE_slab) ?_).mono hsub
      intro r _ x hx
      change OAI.RVM.energyCutoff n x * multiEnergy S s (r, x) = 0
      rw [image_eq_zero_of_notMem_tsupport hx, zero_mul]
    have hΦ_deriv : ∀ r ∈ Ioo 0 t₁,
        HasDerivAt Φ (∫ x : Vec, fderiv ℝ (OAI.RVM.energyCutoff n) x (multiFlux S s (r, x))) r := by
      intro r hr
      have hrT : r ∈ Ioo 0 T := ⟨hr.1, hr.2.trans_le ht₁.2⟩
      have hG : ContDiffOn ℝ 1 (fun p : ℝ × Vec => OAI.RVM.energyCutoff n p.2 * multiEnergy S s p)
          (Ioo 0 T ×ˢ (univ : Set Vec)) :=
        (hg.comp contDiff_snd).contDiffOn.mul hE_reg
      have hz : ∀ τ ∈ Ioo (0 : ℝ) T, ∀ x ∉ tsupport (OAI.RVM.energyCutoff n),
          OAI.RVM.energyCutoff n x * multiEnergy S s (τ, x) = 0 := by
        intro τ _ x hx; rw [image_eq_zero_of_notMem_tsupport hx, zero_mul]
      have hd := OAI.RVM.hasFDerivAt_intg_unif_supp isOpen_Ioo hc hrT hG hz
      have hi := OAI.RVM.fderiv_intg_unif_supp_apply isOpen_Ioo hc hrT hG hz (1 : ℝ)
      have heq : ∀ x : Vec,
          fderiv ℝ (fun p : ℝ × Vec => OAI.RVM.energyCutoff n p.2 * multiEnergy S s p) (r, x) (1, 0) =
            -OAI.RVM.energyCutoff n x * OAI.RVM.divergence (fun y => multiFlux S s (r, y)) x := by
        intro x
        have he := hE_reg.contDiffAt (x := (r, x)) (IsOpen.mem_nhds (isOpen_Ioo.prod isOpen_univ) ⟨hrT, mem_univ x⟩)
        have heT : DifferentiableAt ℝ (fun τ => multiEnergy S s (τ, x)) r :=
          DifferentiableAt.comp r (f := fun τ : ℝ => (τ, x)) (g := multiEnergy S s)
            (he.differentiableAt (by simp)) (differentiableAt_id.prodMk (differentiableAt_const x))
        have hgT : HasDerivAt (fun τ => OAI.RVM.energyCutoff n x * multiEnergy S s (τ, x))
            (OAI.RVM.energyCutoff n x * deriv (fun τ => multiEnergy S s (τ, x)) r) r :=
          heT.hasDerivAt.const_mul (OAI.RVM.energyCutoff n x)
        have hf := hG.contDiffAt (x := (r, x)) (IsOpen.mem_nhds (isOpen_Ioo.prod isOpen_univ) ⟨hrT, mem_univ x⟩)
        rw [← OAI.RVM.deriv_time_slice (hf.differentiableAt (by simp)), hgT.deriv]
        have hl := multi_local_energy S s htrans hE hB hm hrT x
        rw [show deriv (fun τ => multiEnergy S s (τ, x)) r =
          -OAI.RVM.divergence (fun y => multiFlux S s (r, y)) x by linarith]
        ring
      have hS : ContDiff ℝ 1 (fun x => multiFlux S s (r, x)) :=
        contDiffOn_univ.mp (hF_reg.comp (contDiff_const.prodMk contDiff_id).contDiffOn fun x _ => ⟨hrT, mem_univ x⟩)
      have hh : deriv Φ r = ∫ x : Vec, fderiv ℝ (OAI.RVM.energyCutoff n) x (multiFlux S s (r, x)) := by
        change fderiv ℝ Φ r 1 = _
        rw [hi]; simp only [heq, neg_mul, integral_neg]
        rw [OAI.RVM.intg_mul_divg hS hg hc, neg_neg]
      exact hh ▸ hd.differentiableAt.hasDerivAt
    obtain ⟨c, hc₁, hslope⟩ := exists_deriv_eq_slope Φ ht₁pos hΦ_cont
      (fun r hr => (hΦ_deriv r hr).differentiableAt.differentiableWithinAt)
    have hcT : c ∈ Ioo 0 T := ⟨hc₁.1, hc₁.2.trans_le ht₁.2⟩
    have hcJ : c ∈ Icc 0 T := ⟨hcT.1.le, hcT.2.le⟩
    have hC_n : 0 ≤ C_cut / ((n : ℝ) + 1) := div_nonneg hC_cut (by positivity)
    have hSc : Continuous (fun x : Vec => multiFlux S s (c, x)) :=
      hF_reg.continuousOn.comp_continuous (continuous_const.prodMk continuous_id) fun x => ⟨hcT, mem_univ x⟩
    have hgi : Integrable (fun x => fderiv ℝ (OAI.RVM.energyCutoff n) x (multiFlux S s (c, x))) :=
      ((hg.continuous_fderiv (by simp)).clm_apply hSc).integrable_of_hasCompactSupport
        (OAI.RVM.cptSupp_of_zero_off (hc.fderiv ℝ) fun x hx => by
          rw [image_eq_zero_of_notMem_tsupport hx, zero_apply])
    have hder : ‖deriv Φ c‖ ≤ (C_cut / ((n : ℝ) + 1)) * B_sup := by
      rw [(hΦ_deriv c hc₁).deriv]
      calc ‖∫ x : Vec, fderiv ℝ (OAI.RVM.energyCutoff n) x (multiFlux S s (c, x))‖
        _ ≤ ∫ x : Vec, ‖fderiv ℝ (OAI.RVM.energyCutoff n) x (multiFlux S s (c, x))‖ := norm_integral_le_integral_norm _
        _ ≤ ∫ x : Vec, (C_cut / ((n : ℝ) + 1)) * multiEnergy S s (c, x) := by
          refine integral_mono hgi.norm ((hint c hcJ).const_mul _) fun x => ?_
          exact (ContinuousLinearMap.le_opNorm _ _).trans
            (mul_le_mul (hb_cut n x) (multi_flux_bound S s htrans hcJ x) (norm_nonneg _) hC_n)
        _ = (C_cut / ((n : ℝ) + 1)) * ∫ x : Vec, multiEnergy S s (c, x) := integral_const_mul _ _
        _ ≤ (C_cut / ((n : ℝ) + 1)) * B_sup := mul_le_mul_of_nonneg_left (hB' c hcJ) hC_n
    rw [hslope, sub_zero, norm_div, Real.norm_of_nonneg ht₁.1] at hder
    exact (div_le_iff₀ ht₁pos).mp hder
  have hl := ((OAI.RVM.energyCutoff_integral_tendsto (hint t₁ ht₁)).sub
    (OAI.RVM.energyCutoff_integral_tendsto (hint 0 ⟨le_rfl, ht₁.1.trans ht₁.2⟩))).norm
  have hr : Filter.Tendsto (fun n : ℕ => (C_cut / ((n : ℝ) + 1)) * B_sup * t₁) Filter.atTop (𝓝 0) := by
    have hi : Filter.Tendsto (fun n : ℕ => ((n : ℝ) + 1)⁻¹) Filter.atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp (Filter.tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop)
    simpa only [div_eq_mul_inv, mul_zero, zero_mul] using ((hi.const_mul C_cut).mul_const B_sup).mul_const t₁
  exact sub_eq_zero.mp (norm_eq_zero.mp (le_antisymm (le_of_tendsto_of_tendsto' hl hr hinc) (norm_nonneg _)))
lemma multiEnergy_initial_eq (S : Plasma ι) (d : Datum ι) (s : Solution ι) {T : ℝ}
    (hT : 0 ≤ T) (G : ι → Phase → ℝ → Phase)
    (h₀ : ∀ j z, G j z 0 = z)
    (tr : ∀ j z, ∀ t ∈ Icc 0 T, s.f j (t, G j z t) = rescaledInit S d j z)
    (hi : ∀ x, s.E (0, x) = d.E₀ x ∧ s.B (0, x) = S.c • d.B₀ x) :
    (∫ x : Vec, multiEnergy S s (0, x)) = totalInitialEnergy S d := by
  have hinit_f : ∀ j z, s.f j (0, z) = rescaledInit S d j z := by
    intro j z; have h := tr j z 0 ⟨le_rfl, hT⟩; rwa [h₀ j z] at h
  unfold multiEnergy totalInitialEnergy
  congr 1; ext x
  rw [(hi x).1, (hi x).2]
  congr 1; apply Finset.sum_congr rfl; intro j _
  congr 1; unfold OAI.RVM.partEnergy spSol
  congr 1; ext p; dsimp only; rw [hinit_f j (x, p)]
lemma multi_energy_bounds (S : Plasma ι) (d : Datum ι) (s : Solution ι) {T : ℝ}
    (hT : 0 ≤ T) (G : ι → Phase → ℝ → Phase)
    (h₀ : ∀ j z, G j z 0 = z)
    (tr : ∀ j z, ∀ t ∈ Icc 0 T, s.f j (t, G j z t) = rescaledInit S d j z)
    (hi : ∀ x, s.E (0, x) = d.E₀ x ∧ s.B (0, x) = S.c • d.B₀ x)
    (htrans : ∀ j, OAI.RVM.TransportPrefix (spSol S s j) T)
    (hE : ContDiffOn ℝ 1 s.E (Icc 0 T ×ˢ (univ : Set Vec)))
    (hB : ContDiffOn ℝ 1 s.B (Icc 0 T ×ˢ (univ : Set Vec)))
    (hEL2 : ∃ h : ℝ → Lp Vec 2 (volume : Measure Vec), ContinuousOn h (Icc 0 T) ∧
      ∀ t ∈ Icc 0 T, (h t : Vec → Vec) =ᵐ[volume] fun x => s.E (t, x))
    (hBL2 : ∃ h : ℝ → Lp Vec 2 (volume : Measure Vec), ContinuousOn h (Icc 0 T) ∧
      ∀ t ∈ Icc 0 T, (h t : Vec → Vec) =ᵐ[volume] fun x => s.B (t, x))
    (hm : ∀ t ∈ Ico 0 T, ∀ x,
      derivWithin (fun r => s.E (r, x)) (Ici 0) t - curl (fun y => s.B (t, y)) x =
        -(∑ j, (S.charge j / S.ε₀) • ∫ p : Vec, s.f j (t, x, p) • OAI.RVM.velocity p) ∧
      derivWithin (fun r => s.B (r, x)) (Ici 0) t + curl (fun y => s.E (t, y)) x = 0)
    (j : ι) {t : ℝ} (ht : t ∈ Icc 0 T) :
    (∫⁻ z : Phase, ENNReal.ofReal (OAI.RVM.q z.2 * s.f j (t, z))) ≤
      ENNReal.ofReal (totalInitialEnergy S d / energyWeight S j) ∧
    (∫⁻ x : Vec, ENNReal.ofReal (‖kappa S j • s.B (t, x)‖ ^ 2)) ≤
      ENNReal.ofReal (2 * ((kappa S j) ^ 2 * totalInitialEnergy S d)) ∧
    ∀ x₀ : Vec,
      (∫⁻ r in Icc 0 t, ∫⁻ n : OAI.RVM.Sphere,
        ENNReal.ofReal ((t - r) ^ 2 *
          (‖kappa S j • s.E (r, x₀ - (t - r) • n.1) +
            cross n.1 (kappa S j • s.B (r, x₀ - (t - r) • n.1))‖ +
            |OAI.RVM.dot n.1 (kappa S j • s.B (r, x₀ - (t - r) • n.1))|) ^ 2)
        ∂OAI.RVM.surfμ) ≤
      ENNReal.ofReal (4 * ((kappa S j) ^ 2 * totalInitialEnergy S d)) := by
  have hinit_E := multiEnergy_initial_eq S d s hT G h₀ tr hi
  have hcons_E := multi_energy_conserved S s htrans hE hB hEL2 hBL2 hm ht
  have hint_m := multiEnergy_integrable S s htrans hEL2 hBL2 ht
  refine ⟨?_, ?_, ?_⟩
  · change (∫⁻ z : OAI.RVM.Phase, ENNReal.ofReal (OAI.RVM.q z.2 * (spSol S s j).f (t, z))) ≤ _
    rw [OAI.RVM.TransportPrefix.phase_energy_lintegral (htrans j) ht]
    apply ENNReal.ofReal_le_ofReal
    rw [le_div_iff₀ (energyWeight_pos S j), mul_comm, ← integral_const_mul,
      ← hinit_E, ← hcons_E]
    refine integral_mono
      ((OAI.RVM.TransportPrefix.particle_energy_integrable (htrans j) ht).const_mul (energyWeight S j))
      hint_m fun x => ?_
    unfold multiEnergy
    have hsingle : energyWeight S j * OAI.RVM.partEnergy (spSol S s j) (t, x) ≤
        ∑ i : ι, energyWeight S i * OAI.RVM.partEnergy (spSol S s i) (t, x) :=
      Finset.single_le_sum (fun i _ => mul_nonneg (energyWeight_pos S i).le
        (OAI.RVM.TransportPrefix.particle_energy_nonneg (htrans i) ht x)) (Finset.mem_univ j)
    have hf_nn : 0 ≤ (‖s.E (t, x)‖ ^ 2 + ‖s.B (t, x)‖ ^ 2) / 2 := by positivity
    linarith
  · have hB_int := OAI.RVM.TransportPrefix.prefix_integrable_norm_sq hBL2 ht
    have hBj_eq : ∀ x : Vec, ‖kappa S j • s.B (t, x)‖ ^ 2 = (kappa S j) ^ 2 * ‖s.B (t, x)‖ ^ 2 := fun x => by
      rw [norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
    simp_rw [hBj_eq]
    rw [← ofReal_integral_eq_lintegral_ofReal (hB_int.const_mul ((kappa S j) ^ 2))
      (ae_of_all _ fun x => by positivity)]
    apply ENNReal.ofReal_le_ofReal
    rw [integral_const_mul]
    have hB_le : (∫ x : Vec, ‖s.B (t, x)‖ ^ 2) ≤ 2 * totalInitialEnergy S d := by
      rw [← hinit_E, ← hcons_E, ← integral_const_mul]
      refine integral_mono hB_int (hint_m.const_mul 2) fun x => ?_
      unfold multiEnergy
      have hp_nn : 0 ≤ ∑ i : ι, energyWeight S i * OAI.RVM.partEnergy (spSol S s i) (t, x) :=
        Finset.sum_nonneg fun i _ => mul_nonneg (energyWeight_pos S i).le
          (OAI.RVM.TransportPrefix.particle_energy_nonneg (htrans i) ht x)
      nlinarith [sq_nonneg ‖s.E (t, x)‖]
    nlinarith [sq_nonneg (kappa S j)]
  · intro x₀
    have hsub : Icc 0 t ⊆ Icc 0 T := Icc_subset_Icc le_rfl ht.2
    have hsub_oo : Ioo 0 t ⊆ Ioo 0 T := Ioo_subset_Ioo le_rfl ht.2
    obtain ⟨hE_reg, hF_reg, hE_slab, hF_slab⟩ := multiEnergy_regular S s htrans hE hB
    have hnull := OAI.RVM.general_null_cone_flux ht.1
      (hE_reg.mono (Set.prod_mono hsub_oo Subset.rfl))
      (hF_reg.mono (Set.prod_mono hsub_oo Subset.rfl))
      (hE_slab.mono (Set.prod_mono hsub Subset.rfl))
      (hF_slab.mono (Set.prod_mono hsub Subset.rfl))
      (fun r hr x => multiEnergy_nonneg S s htrans (hsub hr) x)
      (multiEnergy_integrable S s htrans hEL2 hBL2 ⟨le_rfl, hT⟩)
      (fun r hr x => multi_flux_bound S s htrans (hsub hr) x)
      (fun r hr x => multi_local_energy S s htrans hE hB hm (hsub_oo hr) x)
      x₀
    let g_un : ℝ × OAI.RVM.Sphere → ℝ := fun p =>
      (t - p.1) ^ 2 * (‖s.E (p.1, x₀ - (t - p.1) • p.2.1) +
        OAI.RVM.cross p.2.1 (s.B (p.1, x₀ - (t - p.1) • p.2.1))‖ +
        |OAI.RVM.dot p.2.1 (s.B (p.1, x₀ - (t - p.1) • p.2.1))|) ^ 2
    have hmap : Continuous (fun p : ℝ × OAI.RVM.Sphere => (p.1, x₀ - (t - p.1) • p.2.1)) :=
      continuous_fst.prodMk (continuous_const.sub ((continuous_const.sub continuous_fst).smul
        (continuous_subtype_val.comp continuous_snd)))
    have hEc : ContinuousOn (fun p : ℝ × OAI.RVM.Sphere => s.E (p.1, x₀ - (t - p.1) • p.2.1))
        (Icc 0 t ×ˢ univ) :=
      hE.continuousOn.comp hmap.continuousOn fun p hp => ⟨hsub hp.1, mem_univ _⟩
    have hBc : ContinuousOn (fun p : ℝ × OAI.RVM.Sphere => s.B (p.1, x₀ - (t - p.1) • p.2.1))
        (Icc 0 t ×ˢ univ) :=
      hB.continuousOn.comp hmap.continuousOn fun p hp => ⟨hsub hp.1, mem_univ _⟩
    have hn_c : ContinuousOn (fun p : ℝ × OAI.RVM.Sphere => p.2.1) (Icc 0 t ×ˢ univ) :=
      (continuous_subtype_val.comp continuous_snd).continuousOn
    have hg_cont : ContinuousOn g_un (Icc 0 t ×ˢ univ) := by
      have hcr := (OAI.RVM.contDiff_cross (k := 1)).continuous.comp_continuousOn (hn_c.prodMk hBc)
      have hdt : ContinuousOn (fun p : ℝ × OAI.RVM.Sphere =>
          OAI.RVM.dot p.2.1 (s.B (p.1, x₀ - (t - p.1) • p.2.1))) (Icc 0 t ×ˢ univ) := by
        simp_rw [OAI.RVM.dot_eq_inner]; exact hn_c.inner hBc
      exact ((continuous_const.sub continuous_fst).pow 2).continuousOn.mul
        (((hEc.add hcr).norm.add hdt.abs).pow 2)
    have hscale : ∀ r : ℝ, ∀ n : OAI.RVM.Sphere,
        (t - r) ^ 2 *
          (‖kappa S j • s.E (r, x₀ - (t - r) • n.1) +
            cross n.1 (kappa S j • s.B (r, x₀ - (t - r) • n.1))‖ +
            |OAI.RVM.dot n.1 (kappa S j • s.B (r, x₀ - (t - r) • n.1))|) ^ 2 =
          (kappa S j) ^ 2 * g_un (r, n) := by
      intro r n
      change (t - r) ^ 2 *
        (‖kappa S j • s.E (r, x₀ - (t - r) • n.1) +
          OAI.RVM.cross n.1 (kappa S j • s.B (r, x₀ - (t - r) • n.1))‖ +
          |OAI.RVM.dot n.1 (kappa S j • s.B (r, x₀ - (t - r) • n.1))|) ^ 2 = _
      rw [OAI.RVM.cross_smul_right, ← smul_add, norm_smul, Real.norm_eq_abs,
        OAI.RVM.dot_smul_right, abs_mul, ← mul_add, mul_pow, sq_abs]
      dsimp only [g_un]; ring
    simp_rw [hscale]
    let H_sph : ℝ → ℝ := fun r => ∫ n : OAI.RVM.Sphere, (kappa S j) ^ 2 * g_un (r, n) ∂OAI.RVM.surfμ
    have hinner_eq : ∀ r ∈ Icc 0 t,
        (∫⁻ n : OAI.RVM.Sphere, ENNReal.ofReal ((kappa S j) ^ 2 * g_un (r, n)) ∂OAI.RVM.surfμ) =
          ENNReal.ofReal (H_sph r) := by
      intro r hr
      have hrc : Continuous (fun n : OAI.RVM.Sphere => (kappa S j) ^ 2 * g_un (r, n)) :=
        continuous_const.mul (hg_cont.comp_continuous (continuous_const.prodMk continuous_id)
          fun n => ⟨hr, mem_univ n⟩)
      have hri : Integrable (fun n : OAI.RVM.Sphere => (kappa S j) ^ 2 * g_un (r, n)) OAI.RVM.surfμ :=
        integrableOn_univ.mp (hrc.continuousOn.integrableOn_compact isCompact_univ)
      exact (ofReal_integral_eq_lintegral_ofReal hri
        (ae_of_all _ fun n => mul_nonneg (sq_nonneg _) (by dsimp [g_un]; positivity))).symm
    rw [setLIntegral_congr_fun measurableSet_Icc hinner_eq]
    have hH_cont : ContinuousOn H_sph (Icc 0 t) :=
      continuousOn_integral_of_compact_support (k := univ) isCompact_univ
        (continuousOn_const.mul hg_cont) (fun _ n _ hn => (hn (mem_univ n)).elim)
    have hH_int : IntegrableOn H_sph (Icc 0 t) := hH_cont.integrableOn_compact isCompact_Icc
    rw [← ofReal_integral_eq_lintegral_ofReal hH_int
      (ae_restrict_of_forall_mem measurableSet_Icc fun r _ =>
        integral_nonneg fun n => mul_nonneg (sq_nonneg _) (by dsimp [g_un]; positivity))]
    apply ENNReal.ofReal_le_ofReal
    have hg_pt : ∀ r ∈ Icc 0 t, ∀ n : OAI.RVM.Sphere,
        g_un (r, n) ≤ 4 * OAI.RVM.genNullFlux (multiEnergy S s) (multiFlux S s) t x₀ r n := by
      intro r hr n
      have hgf := OAI.RVM.good_field_square_le_flux
        (s.E (r, x₀ - (t - r) • n.1)) (s.B (r, x₀ - (t - r) • n.1)) n.1 (OAI.RVM.sph_norm n)
      have hp_nn : 0 ≤ ∑ i : ι, energyWeight S i *
          (OAI.RVM.partEnergy (spSol S s i) (r, x₀ - (t - r) • n.1) -
            OAI.RVM.dot n.1 (OAI.RVM.partFlux (spSol S s i) (r, x₀ - (t - r) • n.1))) := by
        refine Finset.sum_nonneg fun i _ => mul_nonneg (energyWeight_pos S i).le ?_
        have hd := OAI.RVM.dot_le_norm n.1 (OAI.RVM.partFlux (spSol S s i) (r, x₀ - (t - r) • n.1))
        rw [OAI.RVM.sph_norm n, one_mul] at hd
        linarith [OAI.RVM.TransportPrefix.particle_flux_bound (htrans i) (hsub hr) (x₀ - (t - r) • n.1)]
      have hflux_eq : OAI.RVM.dot n.1 (multiFlux S s (r, x₀ - (t - r) • n.1)) =
          OAI.RVM.dot n.1 (OAI.RVM.cross (s.E (r, x₀ - (t - r) • n.1)) (s.B (r, x₀ - (t - r) • n.1))) +
            ∑ i : ι, energyWeight S i *
              OAI.RVM.dot n.1 (OAI.RVM.partFlux (spSol S s i) (r, x₀ - (t - r) • n.1)) := by
        unfold multiFlux
        rw [OAI.RVM.dot_add_right, OAI.RVM.dot_eq_inner (a := n.1) (b := ∑ i : ι, _), inner_sum]
        congr 1; apply Finset.sum_congr rfl; intro i _
        rw [inner_smul_right, ← OAI.RVM.dot_eq_inner]
      have htot : (‖s.E (r, x₀ - (t - r) • n.1)‖ ^ 2 + ‖s.B (r, x₀ - (t - r) • n.1)‖ ^ 2) / 2 -
          OAI.RVM.dot n.1 (OAI.RVM.cross (s.E (r, x₀ - (t - r) • n.1)) (s.B (r, x₀ - (t - r) • n.1))) ≤
          multiEnergy S s (r, x₀ - (t - r) • n.1) -
            OAI.RVM.dot n.1 (multiFlux S s (r, x₀ - (t - r) • n.1)) := by
        rw [hflux_eq]; unfold multiEnergy
        have hsum_sub : (∑ i : ι, energyWeight S i * OAI.RVM.partEnergy (spSol S s i) (r, x₀ - (t - r) • n.1)) -
            (∑ i : ι, energyWeight S i * OAI.RVM.dot n.1 (OAI.RVM.partFlux (spSol S s i) (r, x₀ - (t - r) • n.1))) =
            ∑ i : ι, energyWeight S i *
              (OAI.RVM.partEnergy (spSol S s i) (r, x₀ - (t - r) • n.1) -
                OAI.RVM.dot n.1 (OAI.RVM.partFlux (spSol S s i) (r, x₀ - (t - r) • n.1))) := by
          rw [← Finset.sum_sub_distrib]
          exact Finset.sum_congr rfl fun i _ => (mul_sub _ _ _).symm
        linarith
      dsimp only [g_un, OAI.RVM.genNullFlux]
      nlinarith [sq_nonneg (t - r), mul_le_mul_of_nonneg_left hgf (sq_nonneg (t - r)),
        mul_le_mul_of_nonneg_left htot (sq_nonneg (t - r))]
    have hgun_cont : ContinuousOn (fun r => ∫ n : OAI.RVM.Sphere, g_un (r, n) ∂OAI.RVM.surfμ) (Icc 0 t) :=
      continuousOn_integral_of_compact_support (k := univ) isCompact_univ hg_cont
        (fun _ n _ hn => (hn (mem_univ n)).elim)
    have hgun_int : IntegrableOn (fun r => ∫ n : OAI.RVM.Sphere, g_un (r, n) ∂OAI.RVM.surfμ) (Ioo 0 t) :=
      (hgun_cont.integrableOn_compact isCompact_Icc).mono_set Ioo_subset_Icc_self
    have hgun_le : (∫ r in Ioo 0 t, ∫ n : OAI.RVM.Sphere, g_un (r, n) ∂OAI.RVM.surfμ) ≤
        4 * totalInitialEnergy S d := by
      have h1 : (∫ r in Ioo 0 t, ∫ n : OAI.RVM.Sphere, g_un (r, n) ∂OAI.RVM.surfμ) ≤
          ∫ r in Ioo 0 t, 4 * ∫ n : OAI.RVM.Sphere,
            OAI.RVM.genNullFlux (multiEnergy S s) (multiFlux S s) t x₀ r n ∂OAI.RVM.surfμ := by
        apply integral_mono_ae hgun_int (hnull.1.const_mul 4)
        apply ae_restrict_of_forall_mem measurableSet_Ioo; intro r hr
        dsimp only
        rw [← integral_const_mul]
        have hr_c : Continuous (fun n : OAI.RVM.Sphere => g_un (r, n)) :=
          hg_cont.comp_continuous (continuous_const.prodMk continuous_id) fun n => ⟨⟨hr.1.le, hr.2.le⟩, mem_univ n⟩
        have hn_c2 : Continuous (fun n : OAI.RVM.Sphere =>
            OAI.RVM.genNullFlux (multiEnergy S s) (multiFlux S s) t x₀ r n) := by
          have hcU := hE_slab.comp_continuous (continuous_const.prodMk continuous_id)
            fun x => ⟨hsub ⟨hr.1.le, hr.2.le⟩, mem_univ x⟩
          have hcS := hF_slab.comp_continuous (continuous_const.prodMk continuous_id)
            fun x => ⟨hsub ⟨hr.1.le, hr.2.le⟩, mem_univ x⟩
          have hx_c : Continuous (fun n : OAI.RVM.Sphere => x₀ - (t - r) • n.1) :=
            continuous_const.sub (continuous_subtype_val.const_smul (t - r))
          simp only [OAI.RVM.genNullFlux, OAI.RVM.dot_eq_inner]
          exact continuous_const.mul ((hcU.comp hx_c).sub (continuous_subtype_val.inner (hcS.comp hx_c)))
        exact integral_mono
          (integrableOn_univ.mp (hr_c.continuousOn.integrableOn_compact isCompact_univ))
          (integrableOn_univ.mp ((hn_c2.const_mul 4).continuousOn.integrableOn_compact isCompact_univ))
          (hg_pt r ⟨hr.1.le, hr.2.le⟩)
      rw [integral_const_mul] at h1
      have h2 := hnull.2
      rw [intervalIntegral.integral_of_le ht.1, ← MeasureTheory.restrict_Ioo_eq_restrict_Ioc] at h2
      have hinit_E' : (∫ x : OAI.RVM.Vec, multiEnergy S s (0, x)) = totalInitialEnergy S d := hinit_E
      linarith
    have hH_eq : (∫ r in Icc 0 t, H_sph r) =
        (kappa S j) ^ 2 * ∫ r in Ioo 0 t, ∫ n : OAI.RVM.Sphere, g_un (r, n) ∂OAI.RVM.surfμ := by
      rw [MeasureTheory.integral_Icc_eq_integral_Ioo]
      dsimp only [H_sph]
      simp_rw [integral_const_mul]
    rw [hH_eq]
    nlinarith [sq_nonneg (kappa S j)]
def rvmsSpecies (S : Plasma ι) : OAI.RVMS.Species ι where
  kappa i := S.charge i / (S.mass i * S.c ^ 2)
  weight j := S.charge j / S.ε₀
  kappa_ne i := div_ne_zero (S.charge_ne i) (mul_ne_zero (S.mass_pos i).ne' (pow_ne_zero _ S.c_pos.ne'))
  weight_ne j := div_ne_zero (S.charge_ne j) S.ε₀_pos.ne'
  ratio_pos i := by
    rw [div_div_div_comm, div_self (S.charge_ne i), one_div]
    exact inv_pos.mpr (div_pos S.ε₀_pos (mul_pos (S.mass_pos i) (sq_pos_of_pos S.c_pos)))
def rvmsDatum (S : Plasma ι) (d : Datum ι) : OAI.RVMS.Datum ι :=
  ⟨rescaledInit S d, d.E₀, fun x => S.c • d.B₀ x⟩
lemma jac_smul_vec (r : ℝ) (hr : 0 < r) (g : Vec → ℝ) :
    r ^ 3 * (∫ p : Vec, g (r • p)) = ∫ p : Vec, g p := by
  change (r ^ 3) • (∫ p : Vec, g (r • p)) = ∫ p : Vec, g p
  rw [Measure.integral_comp_smul_of_nonneg (volume : Measure Vec) g r (hR := hr.le)]
  simp [Vec, hr.ne']
lemma rvmsDatum_admissible (S : Plasma ι) (d : Datum ι) (hd : Admissible S d) :
    OAI.RVMS.Admissible (rvmsSpecies S) (rvmsDatum S d) := by
  obtain ⟨hf, hE, hB, heLp, hbLp, hde, hdb⟩ := hd
  refine ⟨?_, ?_, fun j z => rescaledInit_nonneg S d ⟨hf, hE, hB, heLp, hbLp, hde, hdb⟩ j z,
    hE, ?_, heLp, hbLp.const_smul S.c, ?_, ?_⟩
  · intro j
    exact contDiff_const.mul ((hf j).1.comp (contDiff_fst.prodMk (contDiff_snd.const_smul (S.mass j * S.c))))
  · intro j
    let m := S.mass j * S.c
    have hm : m ≠ 0 := mul_ne_zero (S.mass_pos j).ne' S.c_pos.ne'
    let e_hom : Phase ≃ₜ Phase := (Homeomorph.refl Vec).prodCongr (Homeomorph.smul (Units.mk0 m hm))
    exact (((hf j).2.1.comp_homeomorph e_hom).smul_left (f := fun _ => m ^ 3))
  · refine ⟨hB.1.const_smul S.c, fun n => ?_⟩
    obtain ⟨C, hC⟩ := hB.2 n
    refine ⟨‖S.c‖ * C, fun x => ?_⟩
    change ‖iteratedFDeriv ℝ n (fun y => S.c • d.B₀ y) x‖ ≤ _
    rw [iteratedFDeriv_const_smul_apply' ((contDiff_infty.mp hB.1 n).contDiffAt), norm_smul]
    exact mul_le_mul_of_nonneg_left (hC x) (norm_nonneg _)
  · intro x
    change divergence d.E₀ x = _
    rw [hde x, chargeDensity, Finset.sum_div, OAI.RVMS.rho]
    apply Finset.sum_congr rfl; intro j _
    dsimp [rvmsSpecies, rvmsDatum, rescaledInit]
    rw [integral_const_mul,
      show (S.mass j * S.c) ^ 3 * ∫ a : OAI.RVMS.Vec, d.f₀ j (x, (S.mass j * S.c) • a) =
        ∫ p : Vec, d.f₀ j (x, p) from jac_smul_vec (S.mass j * S.c) (mul_pos (S.mass_pos j) S.c_pos) (fun p => d.f₀ j (x, p))]
    ring
  · intro x
    change OAI.RVM.divergence (fun y => S.c • d.B₀ y) x = 0
    rw [divergence_smul S.c (hB.1.differentiable (by simp) x)]
    change S.c * divergence d.B₀ x = 0
    rw [hdb x, mul_zero]
lemma hasDerivAt_divergence_slab {F : Field} {T : ℝ}
    (hF : ContDiffOn ℝ ∞ F (fieldSlab T)) {t : ℝ} (ht : t ∈ Ioo 0 T) (x : Vec) :
    HasDerivAt (fun r => OAI.RVM.divergence (fun y => F (r, y)) x)
      (OAI.RVM.divergence (fun y => deriv (fun r => F (r, y)) t) x) t := by
  let a₀ : ℝ := t / 2
  let τ₀ : ℝ := (t + T) / 2
  have ha₀ : 0 < a₀ := by dsimp [a₀]; linarith [ht.1]
  have hτ₀T : τ₀ < T := by dsimp [τ₀]; linarith [ht.2]
  have htτ₀ : t < τ₀ := by dsimp [τ₀]; linarith [ht.2]
  let U_ext := OAI.RVM.upperTimeExtend τ₀ T F
  have hU_cd : ContDiffOn ℝ ∞ U_ext {p | 0 ≤ p.1} := OAI.RVM.contDiffOn_upperTimeExtend hτ₀T hF
  let G := OAI.RVM.posTimeExtend a₀ U_ext
  have hG : ContDiff ℝ ∞ G := by
    refine OAI.RVM.contDiff_posTimeExtend ha₀ fun p hp => hU_cd.contDiffAt ?_
    exact mem_of_superset ((isOpen_lt continuous_const continuous_fst).mem_nhds hp)
      fun q (hq : 0 < q.1) => le_of_lt hq
  have hGF_eq : ∀ r ∈ Ioo a₀ τ₀, ∀ y : Vec, G (r, y) = F (r, y) := by
    intro r hr y
    have hr1 : t / 2 < r := hr.1
    dsimp only [G, OAI.RVM.posTimeExtend, U_ext]
    rw [OAI.RVM.posTimeCut_one ha₀ (by dsimp [a₀]; linarith [ht.1]), one_smul,
      OAI.RVM.upperTimeExtend_eq hτ₀T hr.2.le F y]
  have hmem_t : Ioo a₀ τ₀ ∈ 𝓝 t := Ioo_mem_nhds (by dsimp [a₀]; linarith [ht.1]) htτ₀
  have hder_y : ∀ y : Vec, deriv (fun r => G (r, y)) t = deriv (fun r => F (r, y)) t := by
    intro y
    refine Filter.EventuallyEq.deriv_eq ?_
    filter_upwards [hmem_t] with r hr using hGF_eq r hr y
  have hdiv_G : ∀ r : ℝ, OAI.RVM.divergence (fun y => G (r, y)) x =
      ∑ i : Fin 3, OAI.RVM.dirD G (0, OAI.RVM.basis i) (r, x) i := by
    intro r
    unfold OAI.RVM.divergence
    apply Finset.sum_congr rfl; intro i _
    rw [← OAI.RVM.dirD_sp_slice ((OAI.RVM.contDiff_comp hG i).differentiable (by simp)) r x i]
    exact OAI.RVM.dirD_comp (hG.differentiable (by simp)) (r, x) (0, OAI.RVM.basis i) i
  have hG_has : HasDerivAt (fun r => OAI.RVM.divergence (fun y => G (r, y)) x)
      (OAI.RVM.divergence (fun y => deriv (fun r => G (r, y)) t) x) t := by
    simp_rw [hdiv_G]
    have hterm (i : Fin 3) : HasDerivAt (fun r => OAI.RVM.dirD G (0, OAI.RVM.basis i) (r, x) i)
        (OAI.RVM.dirD (OAI.RVM.dirD G (0, OAI.RVM.basis i)) (1, 0) (t, x) i) t := by
      have hdiff : DifferentiableAt ℝ (fun z : ℝ × Vec => OAI.RVM.dirD G (0, OAI.RVM.basis i) z i) (t, x) :=
        ((OAI.RVM.contDiff_comp (OAI.RVM.contDiff_dirD hG (0, OAI.RVM.basis i)) i).differentiable (by simp)) (t, x)
      have hd := hdiff.hasFDerivAt.comp_hasDerivAt t ((hasDerivAt_id t).prodMk (hasDerivAt_const t x))
      exact hd.congr_deriv (OAI.RVM.dirD_comp
        ((OAI.RVM.contDiff_dirD hG (0, OAI.RVM.basis i)).differentiable (by simp))
        (t, x) (1, 0) i)
    have hsum_has := HasDerivAt.fun_sum fun i (_ : i ∈ Finset.univ) => hterm i
    refine hsum_has.congr_deriv ?_
    simp_rw [OAI.RVM.deriv_slice_eq_dirD (hG.differentiable (by simp))]
    unfold OAI.RVM.divergence
    apply Finset.sum_congr rfl; intro i _
    rw [← OAI.RVM.dirD_sp_slice ((OAI.RVM.contDiff_comp (OAI.RVM.contDiff_dirD hG (1, 0)) i).differentiable (by simp)) t x i,
      OAI.RVM.dirD_comp ((OAI.RVM.contDiff_dirD hG (1, 0)).differentiable (by simp)) (t, x) (0, OAI.RVM.basis i) i,
      OAI.RVM.dirD_comm hG (0, OAI.RVM.basis i) (1, 0) (t, x)]
  have hG_has' : HasDerivAt (fun r => OAI.RVM.divergence (fun y => G (r, y)) x)
      (OAI.RVM.divergence (fun y => deriv (fun r => F (r, y)) t) x) t :=
    hG_has.congr_deriv (by simp_rw [hder_y])
  refine hG_has'.congr_of_eventuallyEq ?_
  filter_upwards [hmem_t] with r hr
  simp_rw [hGF_eq r hr]
lemma zero_of_contOn_hasDerivAt_zero {φ : ℝ → ℝ} {T : ℝ}
    (hcont : ContinuousOn φ (Icc 0 T)) (h0 : φ 0 = 0)
    (hder : ∀ r ∈ Ioo 0 T, HasDerivAt φ 0 r) :
    ∀ t ∈ Icc 0 T, φ t = 0 := by
  intro t ht
  rcases eq_or_lt_of_le ht.1 with rfl | htpos
  · exact h0
  · obtain ⟨c, _, hslope⟩ := exists_hasDerivAt_eq_slope φ (fun _ => 0) htpos
      (hcont.mono (Icc_subset_Icc_right ht.2)) (fun r hr => hder r ⟨hr.1, hr.2.trans_le ht.2⟩)
    have hsub := sub_eq_zero.mp ((div_eq_zero_iff.mp hslope.symm).resolve_right (sub_ne_zero.mpr htpos.ne'))
    rw [hsub, h0]
lemma build_smthClsPrefix (S : Plasma ι) (d : Datum ι) (hd : Admissible S d)
    (s : Solution ι) {T : ℝ} (hTpos : 0 < T) (G : ι → Phase → ℝ → Phase)
    (h₀ : ∀ j z, G j z 0 = z)
    (hode : ∀ j z, ∀ t ∈ Icc 0 T,
      HasDerivWithinAt (G j z)
        (OAI.RVM.velocity (G j z t).2,
          kappa S j • (s.E (t, (G j z t).1) + cross (OAI.RVM.velocity (G j z t).2) (s.B (t, (G j z t).1))))
        (Icc 0 T) t)
    (sur : ∀ j, ∀ t ∈ Icc 0 T, Function.Surjective (G j · t))
    (tr : ∀ j z, ∀ t ∈ Icc 0 T, s.f j (t, G j z t) = rescaledInit S d j z)
    (hf : ∀ j, ContDiffOn ℝ ∞ (s.f j) (densitySlab T))
    (hc : ∃ K : Set Phase, IsCompact K ∧ ∀ j, ∀ t ∈ Icc 0 T, tsupport (fun z => s.f j (t, z)) ⊆ K)
    (hE_inf : ContDiffOn ℝ ∞ s.E (fieldSlab T))
    (hB_inf : ContDiffOn ℝ ∞ s.B (fieldSlab T))
    (hEL2 : ∃ h : ℝ → Lp Vec 2 (volume : Measure Vec), ContinuousOn h (Icc 0 T) ∧
      ∀ t ∈ Icc 0 T, (h t : Vec → Vec) =ᵐ[volume] fun x => s.E (t, x))
    (hBL2 : ∃ h : ℝ → Lp Vec 2 (volume : Measure Vec), ContinuousOn h (Icc 0 T) ∧
      ∀ t ∈ Icc 0 T, (h t : Vec → Vec) =ᵐ[volume] fun x => s.B (t, x))
    (hi : ∀ x, s.E (0, x) = d.E₀ x ∧ s.B (0, x) = S.c • d.B₀ x)
    (hm : ∀ t ∈ Ico 0 T, ∀ x,
      derivWithin (fun r => s.E (r, x)) (Ici 0) t - curl (fun y => s.B (t, y)) x =
        -(∑ j, (S.charge j / S.ε₀) • ∫ p : Vec, s.f j (t, x, p) • OAI.RVM.velocity p) ∧
      derivWithin (fun r => s.B (r, x)) (Ici 0) t + curl (fun y => s.E (t, y)) x = 0) :
    OAI.RVMS.SmthClsPrefix (rvmsSpecies S) (rvmsDatum S d) ⟨s.f, s.E, s.B⟩ T := by
  have hd' := rvmsDatum_admissible S d hd
  have htrans := spSol_transportPrefix S d hd s T G hode sur tr hf hc hE_inf hB_inf
  have hinit_f : ∀ j z, s.f j (0, z) = rescaledInit S d j z := by
    intro j z; have h := tr j z 0 ⟨le_rfl, hTpos.le⟩; rwa [h₀ j z] at h
  have hdiv_cont : ∀ {F : Field}, ContDiffOn ℝ ∞ F (fieldSlab T) → ∀ x : Vec,
      ContinuousOn (fun r => OAI.RVM.divergence (fun y => F (r, y)) x) (Icc 0 T) := by
    intro F hF x
    have hF2 : ContDiffOn ℝ 2 F (Icc 0 T ×ˢ (univ : Set Vec)) := (hF.of_le (by decide)).mono fun p hp => hp.1
    have hsd := (OAI.RVM.contDiffOn_spaceDer hTpos hF2).continuousOn
    have hsum : ContinuousOn
        (fun r => ∑ i : Fin 3, OAI.RVM.spaceDer F (r, x) (OAI.RVM.basis i) i) (Icc 0 T) := by
      refine continuousOn_finsetSum _ fun i _ => ?_
      exact (PiLp.proj 2 (𝕜 := ℝ) (fun _ : Fin 3 => ℝ) i).continuous.comp_continuousOn
        ((hsd.comp (continuous_id.prodMk continuous_const).continuousOn fun r hr => ⟨hr, mem_univ x⟩).clm_apply
          continuousOn_const)
    refine hsum.congr fun r hr => ?_
    unfold OAI.RVM.divergence
    exact Finset.sum_congr rfl fun i _ => OAI.RVM.spPartial_spaceDer (hF2.of_le (by decide)) hr x i i
  have hgauss_B : ∀ t ∈ Icc 0 T, ∀ x : Vec, OAI.RVM.divergence (fun y => s.B (t, y)) x = 0 := by
    intro t ht x
    refine zero_of_contOn_hasDerivAt_zero (hdiv_cont hB_inf x) ?_ ?_ t ht
    · simp_rw [(hi _).2]; exact hd'.2.2.2.2.2.2.2.2 x
    · intro r hr
      have hd_div := hasDerivAt_divergence_slab hB_inf hr x
      have hBt : ∀ y, deriv (fun τ => s.B (τ, y)) r = -OAI.RVM.curl (fun z => s.E (r, z)) y := by
        intro y
        have hmb := (hm r ⟨hr.1.le, hr.2⟩ y).2
        rw [derivWithin_of_mem_nhds (Ici_mem_nhds hr.1)] at hmb
        exact eq_neg_of_add_eq_zero_left hmb
      have hEs : ContDiff ℝ ∞ (fun z => s.E (r, z)) :=
        OAI.RVM.contDiff_slab_slice (hE_inf.mono fun p hp => hp.1) ⟨hr.1.le, hr.2.le⟩
      simp_rw [hBt] at hd_div
      rwa [OAI.RVM.divergence_neg, OAI.RVM.divergence_curl hEs x, neg_zero] at hd_div
  have hgauss_E : ∀ t ∈ Icc 0 T, ∀ x : Vec,
      OAI.RVM.divergence (fun y => s.E (t, y)) x =
        OAI.RVMS.rho (rvmsSpecies S) (fun a z => s.f a (t, z)) x := by
    intro t ht x
    let φ : ℝ → ℝ := fun r =>
      OAI.RVM.divergence (fun y => s.E (r, y)) x -
        OAI.RVMS.rho (rvmsSpecies S) (fun a z => s.f a (r, z)) x
    have hρ_cont : ContinuousOn (fun r => OAI.RVMS.rho (rvmsSpecies S) (fun a z => s.f a (r, z)) x) (Icc 0 T) := by
      unfold OAI.RVMS.rho
      refine continuousOn_finsetSum _ fun a _ => continuousOn_const.mul ?_
      exact (OAI.RVM.TransportPrefix.rho_continuous_slab (htrans a)).comp
        (continuous_id.prodMk continuous_const).continuousOn fun r hr => ⟨hr, mem_univ x⟩
    have hφ0 : φ (0 : ℝ) = 0 := by
      dsimp only [φ]
      simp_rw [(hi _).1, hinit_f]
      exact sub_eq_zero.mpr (hd'.2.2.2.2.2.2.2.1 x)
    have hφ_der : ∀ r ∈ Ioo 0 T, HasDerivAt φ 0 r := by
      intro r hr
      have hd_div := hasDerivAt_divergence_slab hE_inf hr x
      have hEt : ∀ y, deriv (fun τ => s.E (τ, y)) r =
          OAI.RVM.curl (fun z => s.B (r, z)) y -
            ∑ a, (rvmsSpecies S).weight a • OAI.RVM.current (fun z => s.f a (r, z)) y := by
        intro y
        have hme := (hm r ⟨hr.1.le, hr.2⟩ y).1
        rw [derivWithin_of_mem_nhds (Ici_mem_nhds hr.1)] at hme
        change deriv (fun τ => s.E (τ, y)) r - OAI.RVM.curl (fun z => s.B (r, z)) y =
          -(∑ a, (rvmsSpecies S).weight a • OAI.RVM.current (fun z => s.f a (r, z)) y) at hme
        exact (sub_eq_iff_eq_add.mp hme).trans (by abel)
      have hBs : ContDiff ℝ ∞ (fun z => s.B (r, z)) :=
        OAI.RVM.contDiff_slab_slice (hB_inf.mono fun p hp => hp.1) ⟨hr.1.le, hr.2.le⟩
      have hcurr_diff (a : ι) : DifferentiableAt ℝ (fun y => OAI.RVM.current (fun z => s.f a (r, z)) y) x :=
        DifferentiableAt.comp x (f := fun y : Vec => (r, y))
          (g := fun p : ℝ × Vec => OAI.RVM.current (fun z => s.f a (p.1, z)) p.2)
          ((OAI.RVM.TransportPrefix.particle_rho_current_regular (htrans a) hr x).2.differentiableAt (by simp))
          ((differentiableAt_const r).prodMk differentiableAt_id)
      have hcurr_smul (a : ι) : DifferentiableAt ℝ
          (fun y => (rvmsSpecies S).weight a • OAI.RVM.current (fun z => s.f a (r, z)) y) x :=
        (hcurr_diff a).const_smul ((rvmsSpecies S).weight a)
      have hsum_diff : DifferentiableAt ℝ
          (fun y => ∑ a, (rvmsSpecies S).weight a • OAI.RVM.current (fun z => s.f a (r, z)) y) x :=
        DifferentiableAt.fun_sum fun a _ => hcurr_smul a
      have hdiv_rhs : OAI.RVM.divergence (fun y => deriv (fun τ => s.E (τ, y)) r) x =
          -∑ a, (rvmsSpecies S).weight a * OAI.RVM.divergence (fun y => OAI.RVM.current (fun z => s.f a (r, z)) y) x := by
        simp_rw [hEt]
        rw [OAI.RVM.divergence_sub ((OAI.RVM.contDiff_curl hBs).differentiable (by simp) x) hsum_diff,
          OAI.RVM.divergence_curl hBs x, zero_sub,
          divergence_sum Finset.univ
            (F := fun a y => (rvmsSpecies S).weight a • OAI.RVM.current (fun z => s.f a (r, z)) y)
            (fun a _ => hcurr_smul a)]
        congr 1; exact Finset.sum_congr rfl fun a _ => divergence_smul _ (hcurr_diff a)
      rw [hdiv_rhs] at hd_div
      have hρ_der : HasDerivAt (fun τ => OAI.RVMS.rho (rvmsSpecies S) (fun a z => s.f a (τ, z)) x)
          (-∑ a, (rvmsSpecies S).weight a * OAI.RVM.divergence (fun y => OAI.RVM.current (fun z => s.f a (r, z)) y) x) r := by
        have ha_der (a : ι) : HasDerivAt (fun τ => (rvmsSpecies S).weight a * ∫ v : Vec, s.f a (τ, x, v))
            ((rvmsSpecies S).weight a * (-OAI.RVM.divergence (fun y => OAI.RVM.current (fun z => s.f a (r, z)) y) x)) r := by
          have hr_reg := (OAI.RVM.TransportPrefix.particle_rho_current_regular (htrans a) hr x).1
          have hr_d : DifferentiableAt ℝ (fun τ => OAI.RVM.rho (fun z => s.f a (τ, z)) x) r :=
            DifferentiableAt.comp r (f := fun τ : ℝ => (τ, x))
              (g := fun p : ℝ × Vec => OAI.RVM.rho (fun z => s.f a (p.1, z)) p.2)
              (hr_reg.differentiableAt (by simp)) (differentiableAt_id.prodMk (differentiableAt_const x))
          have hloc := OAI.RVM.TransportPrefix.particle_continuity_local (htrans a) hr x
          dsimp only [spSol] at hloc
          have hder_eq : deriv (fun τ => OAI.RVM.rho (fun z => s.f a (τ, z)) x) r =
              -OAI.RVM.divergence (fun y => OAI.RVM.current (fun z => s.f a (r, z)) y) x := by linarith
          have hm1 := hr_d.hasDerivAt.const_mul ((rvmsSpecies S).weight a)
          rw [hder_eq] at hm1
          exact hm1
        refine (HasDerivAt.fun_sum fun a (_ : a ∈ Finset.univ) => ha_der a).congr_deriv ?_
        rw [← Finset.sum_neg_distrib]
        exact Finset.sum_congr rfl fun a _ => mul_neg _ _
      exact (hd_div.sub hρ_der).congr_deriv (sub_self _)
    exact sub_eq_zero.mp (zero_of_contOn_hasDerivAt_zero ((hdiv_cont hE_inf x).sub hρ_cont) hφ0 hφ_der t ht)
  refine ⟨hf, hE_inf, hB_inf, fun t ht b z => (htrans b).nonnegative t ht z, hEL2, hBL2, hc,
    ?_, hinit_f, fun x => (hi x).1, fun x => (hi x).2⟩
  intro t ht0 htT
  have htJ : t ∈ Icc 0 T := ⟨ht0, htT.le⟩
  refine ⟨?_, fun x => (hm t ⟨ht0, htT⟩ x).1, fun x => (hm t ⟨ht0, htT⟩ x).2,
    hgauss_E t htJ, hgauss_B t htJ⟩
  intro a x p
  have hf_slab : ContDiffOn ℝ 1 (s.f a) (Icc 0 T ×ˢ (univ : Set Phase)) :=
    ((hf a).of_le (by simp)).mono fun q hq => hq.1
  have hdiff : DifferentiableWithinAt ℝ (s.f a) (Icc 0 T ×ˢ (univ : Set Phase)) (t, x, p) :=
    hf_slab.differentiableOn (by simp) (t, x, p) ⟨htJ, mem_univ _⟩
  let L := fderivWithin ℝ (s.f a) (Icc 0 T ×ˢ (univ : Set Phase)) (t, x, p)
  have hfd : HasFDerivWithinAt (s.f a) L (Icc 0 T ×ˢ (univ : Set Phase)) (t, x, p) :=
    hdiff.hasFDerivWithinAt
  have hu_Icc := uniqueDiffOn_Icc hTpos t htJ
  have hT_der : HasDerivWithinAt (fun r => s.f a (r, x, p)) (L (1, 0, 0)) (Icc 0 T) t :=
    hfd.comp_hasDerivWithinAt t ((hasDerivWithinAt_id t (Icc 0 T)).prodMk
      (hasDerivWithinAt_const t (Icc 0 T) (x, p)))
      (fun r (hr : r ∈ Icc 0 T) => show (r, x, p) ∈ Icc 0 T ×ˢ (univ : Set Phase) from ⟨hr, mem_univ _⟩)
  have ht_eq : derivWithin (fun r => s.f a (r, x, p)) (Ici 0) t = L (1, 0, 0) := by
    rw [OAI.RVM.derivWithin_Ici_eq_Icc_of_lt _ htT, hT_der.derivWithin hu_Icc]
  let u_vel := OAI.RVM.velocity p
  let K_force := (rvmsSpecies S).kappa a • (s.E (t, x) + OAI.RVMS.cross u_vel (s.B (t, x)))
  have hX_fd : HasFDerivAt (fun y : Vec => s.f a (t, y, p))
      (L.comp ((0 : Vec →L[ℝ] ℝ).prod ((ContinuousLinearMap.id ℝ Vec).prod 0))) x :=
    hfd.comp_hasFDerivAt x ((hasFDerivAt_const t x).prodMk ((hasFDerivAt_id x).prodMk (hasFDerivAt_const p x)))
      (Filter.Eventually.of_forall fun y =>
        show (t, y, p) ∈ Icc 0 T ×ˢ (univ : Set Phase) from ⟨htJ, mem_univ _⟩)
  have hx_eq : (∑ m : Fin 3, u_vel m * OAI.RVMS.spPartial (fun y => s.f a (t, y, p)) x m) = L (0, u_vel, 0) := by
    change (∑ m : Fin 3, u_vel m * fderiv ℝ (fun y => s.f a (t, y, p)) x (OAI.RVM.basis m)) = _
    rw [← OAI.RVM.clm_sum_basis, hX_fd.fderiv]; rfl
  have hV_fd : HasFDerivAt (fun w : Vec => s.f a (t, x, w))
      (L.comp ((0 : Vec →L[ℝ] ℝ).prod ((0 : Vec →L[ℝ] Vec).prod (ContinuousLinearMap.id ℝ Vec)))) p :=
    hfd.comp_hasFDerivAt p ((hasFDerivAt_const t p).prodMk ((hasFDerivAt_const x p).prodMk (hasFDerivAt_id p)))
      (Filter.Eventually.of_forall fun w =>
        show (t, x, w) ∈ Icc 0 T ×ˢ (univ : Set Phase) from ⟨htJ, mem_univ _⟩)
  have hv_eq : (∑ m : Fin 3, K_force m * OAI.RVMS.spPartial (fun w => s.f a (t, x, w)) p m) = L (0, 0, K_force) := by
    change (∑ m : Fin 3, K_force m * fderiv ℝ (fun w => s.f a (t, x, w)) p (OAI.RVM.basis m)) = _
    rw [← OAI.RVM.clm_sum_basis, hV_fd.fderiv]; rfl
  obtain ⟨z, hz⟩ := sur a t htJ (x, p)
  dsimp only at hz
  have hG_ode : HasDerivWithinAt (G a z) (u_vel, K_force) (Icc 0 T) t := by
    have ho := hode a z t htJ
    rw [hz] at ho
    exact ho
  have hfd' : HasFDerivWithinAt (s.f a) L (Icc 0 T ×ˢ (univ : Set Phase)) (t, G a z t) := by
    rw [hz]; exact hfd
  have hcurve_der : HasDerivWithinAt (fun r => s.f a (r, G a z r)) (L (1, u_vel, K_force)) (Icc 0 T) t :=
    hfd'.comp_hasDerivWithinAt t ((hasDerivWithinAt_id t (Icc 0 T)).prodMk hG_ode)
      (fun r (hr : r ∈ Icc 0 T) =>
        show (r, G a z r) ∈ Icc 0 T ×ˢ (univ : Set Phase) from ⟨hr, mem_univ _⟩)
  have hcurve_zero : HasDerivWithinAt (fun r => s.f a (r, G a z r)) 0 (Icc 0 T) t :=
    (hasDerivWithinAt_const t (Icc 0 T) (rescaledInit S d a z)).congr
      (fun r hr => tr a z r hr) (tr a z t htJ)
  have hL0 : L (1, u_vel, K_force) = 0 :=
    (hcurve_der.derivWithin hu_Icc).symm.trans (hcurve_zero.derivWithin hu_Icc)
  change derivWithin (fun r => s.f a (r, x, p)) (Ici 0) t +
    (∑ m : Fin 3, u_vel m * OAI.RVMS.spPartial (fun y => s.f a (t, y, p)) x m) +
    (∑ m : Fin 3, K_force m * OAI.RVMS.spPartial (fun w => s.f a (t, x, w)) p m) = 0
  rw [ht_eq, hx_eq, hv_eq, ← map_add, ← map_add]
  convert hL0 using 2
  ext <;> simp
end
end
end OMA.H4Bridge
namespace OAI.RVM
noncomputable section
open MeasureTheory Set Filter Metric
open scoped Topology ContDiff ENNReal RealInnerProductSpace Pointwise
lemma velocity_self (v : Vec) : dot (velocity v) (velocity v) = 1 - (q v)⁻¹ ^ 2 := by
  rw [velocity, dot_smul_left, dot_smul_right, dot_self]
  have hq := q_sq v
  have hn := ne_of_gt (q_pos v)
  field_simp
  nlinarith
lemma cone_angle_identity (v n : Vec) (hn : ‖n‖ = 1) :
    2 * (1 - dot n (velocity v)) = ‖n - velocity v‖ ^ 2 + (q v)⁻¹ ^ 2 := by
  rw [norm_sub_sq_real, ← dot_eq_inner, hn, ← dot_self (velocity v), velocity_self]
  ring
def velocityProjection (u b : Vec) : Vec := b - dot u b • u
def goodField (E B n : Vec) : ℝ := ‖E + cross n B‖ + |dot n B|
lemma velocityProjection_add (u b c : Vec) :
    velocityProjection u (b + c) = velocityProjection u b + velocityProjection u c := by
  simp only [velocityProjection, dot_add_right, add_smul]
  module
lemma velocityProjection_norm (u b : Vec) (hu : ‖u‖ ≤ 1) :
    ‖velocityProjection u b‖ ≤ ‖b‖ :=
  norm_relativistic_proj_le u b hu
lemma velocityProjection_dot_symm (u b n : Vec) :
    dot n (velocityProjection u b) = dot (velocityProjection u n) b := by
  simp only [velocityProjection, dot_sub_right, dot_sub_left, dot_smul_left, dot_smul_right]
  rw [dot_comm n u]
  ring
lemma norm_velocityProjection_normal (u n : Vec) (hu : ‖u‖ ≤ 1) (hn : ‖n‖ = 1) :
    ‖velocityProjection u n‖ ≤ Real.sqrt (2 * (1 - dot n u)) := by
  have hs : ‖u‖ ^ 2 ≤ 1 := by nlinarith [norm_nonneg u]
  have hdot := dot_le_norm n u
  rw [hn, one_mul] at hdot
  have hd : 0 ≤ 2 * (1 - dot n u) := by linarith
  have he : ‖velocityProjection u n‖ ^ 2 = 1 - 2 * (dot n u) ^ 2 + (dot n u) ^ 2 * ‖u‖ ^ 2 := by
    rw [velocityProjection, norm_sub_sq_real, norm_smul, Real.norm_eq_abs,
      mul_pow, sq_abs, inner_smul_right, ← dot_eq_inner, dot_comm u n, hn]
    ring
  have hh := mul_le_mul_of_nonneg_left hs (sq_nonneg (dot n u))
  have hsq := Real.sq_sqrt hd
  nlinarith [Real.sqrt_nonneg (2 * (1 - dot n u)), sq_nonneg (1 - dot n u)]
lemma cross_normal_decomposition (u n B : Vec) :
    dot n n • cross u B = dot n u • cross n B +
      dot n (cross u B) • n + dot n B • cross u n := by
  ext i
  fin_cases i <;> simp [cross, dot, Fin.sum_univ_succ] <;> ring
lemma magnetic_projection_identity (u n B : Vec) (hn : ‖n‖ = 1) :
    velocityProjection u (cross (u - n) B) =
      -(1 - dot n u) • cross n B - dot n (cross (u - n) B) • (u - n) +
        dot n B • cross u n := by
  have hn' : dot n n = 1 := by rw [dot_self, hn]; norm_num
  have hd := cross_normal_decomposition u n B
  rw [hn', one_smul] at hd
  have hc : dot u (cross (u - n) B) = dot n (cross (u - n) B) := by
    have hh := dot_cross_self_left (u - n) B
    rw [dot_sub_left] at hh
    linarith
  unfold velocityProjection
  rw [hc, cross_sub_left]
  have he : dot n (cross u B - cross n B) = dot n (cross u B) := by
    rw [dot_sub_right, dot_cross_self_left, sub_zero]
  rw [he]
  ext i
  have hi := congrArg (fun w : Vec => w i) hd
  simp only [PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] at hi ⊢
  linear_combination hi
lemma magnetic_projection_normal_identity (u n B : Vec) :
    dot n (velocityProjection u (cross (u - n) B)) =
      (1 - dot n u) * dot n (cross (u - n) B) := by
  have hc : dot u (cross (u - n) B) = dot n (cross (u - n) B) := by
    have hh := dot_cross_self_left (u - n) B
    rw [dot_sub_left] at hh
    linarith
  simp only [velocityProjection, dot_sub_right, dot_smul_right, hc]
  ring
lemma abs_dot_le (a b : Vec) : |dot a b| ≤ ‖a‖ * ‖b‖ := by
  rw [dot_eq_inner]
  exact abs_real_inner_le_norm a b
lemma velocity_normal_distance_bound (v n : Vec) (hn : ‖n‖ = 1) :
    ‖velocity v - n‖ ≤ Real.sqrt (2 * (1 - dot n (velocity v))) := by
  have hi := cone_angle_identity v n hn
  rw [norm_sub_rev] at hi
  have hd := (cone_denom_pos v n hn).le
  have hh := Real.sq_sqrt (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) hd)
  nlinarith [sq_nonneg ((q v)⁻¹), Real.sqrt_nonneg (2 * (1 - dot n (velocity v))),
    norm_nonneg (velocity v - n)]
lemma magnetic_projection_bound (v n B : Vec) (hn : ‖n‖ = 1) :
    ‖velocityProjection (velocity v) (cross (velocity v - n) B)‖ ≤
      3 * (1 - dot n (velocity v)) * ‖B‖ + |dot n B| := by
  let u := velocity v
  let d := 1 - dot n u
  let θ := Real.sqrt (2 * d)
  have hd : 0 ≤ d := (cone_denom_pos v n hn).le
  have ht : 0 ≤ θ := Real.sqrt_nonneg _
  have ht2 : θ ^ 2 = 2 * d := Real.sq_sqrt (by positivity)
  have hk : ‖u - n‖ ≤ θ := velocity_normal_distance_bound v n hn
  have hb : ‖cross n B‖ ≤ ‖B‖ := by simpa only [hn, one_mul] using norm_cross_le n B
  have hcn : ‖cross u n‖ ≤ 1 := by
    have hh := norm_cross_le u n
    rw [hn, mul_one] at hh
    exact hh.trans (norm_vel_lt_one v).le
  have hc : |dot n (cross (u - n) B)| ≤ θ * ‖B‖ := by
    have hh := abs_dot_le n (cross (u - n) B)
    rw [hn, one_mul] at hh
    exact hh.trans ((norm_cross_le (u - n) B).trans
      (mul_le_mul_of_nonneg_right hk (norm_nonneg B)))
  have hmul := mul_le_mul hc hk (norm_nonneg _) (mul_nonneg ht (norm_nonneg B))
  have hmul' : |dot n (cross (u - n) B)| * ‖u - n‖ ≤ 2 * d * ‖B‖ := by
    calc
      _ ≤ θ * ‖B‖ * θ := hmul
      _ = θ ^ 2 * ‖B‖ := by ring
      _ = 2 * d * ‖B‖ := by rw [ht2]
  have htri := norm_add_le (-(1 - dot n u) • cross n B -
      dot n (cross (u - n) B) • (u - n)) (dot n B • cross u n)
  rw [magnetic_projection_identity _ _ _ hn]
  have hsub := norm_sub_le (-(1 - dot n u) • cross n B)
    (dot n (cross (u - n) B) • (u - n))
  simp only [norm_smul, Real.norm_eq_abs, abs_neg] at htri hsub
  rw [abs_of_nonneg hd] at hsub
  have hh₁ := mul_le_mul_of_nonneg_left hb hd
  have hh₂ := mul_le_mul_of_nonneg_left hcn (abs_nonneg (dot n B))
  dsimp only [u, d] at *
  linarith
lemma lorentz_source_acceleration_bound (v E B n : Vec) (hn : ‖n‖ = 1) :
    ‖fderiv ℝ velocity v (E + cross (velocity v) B)‖ ≤
      (q v)⁻¹ * (goodField E B n + 3 * (1 - dot n (velocity v)) * ‖B‖) := by
  rw [fderiv_vel_apply, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr (q_pos v))]
  apply mul_le_mul_of_nonneg_left _ (inv_nonneg.mpr (q_pos v).le)
  have he : E + cross (velocity v) B = (E + cross n B) + cross (velocity v - n) B := by
    rw [cross_sub_left]; module
  change ‖velocityProjection (velocity v) (E + cross (velocity v) B)‖ ≤ _
  rw [he, velocityProjection_add]
  have ht := norm_add_le (velocityProjection (velocity v) (E + cross n B))
      (velocityProjection (velocity v) (cross (velocity v - n) B))
  have hg := velocityProjection_norm (velocity v) (E + cross n B) (norm_vel_lt_one v).le
  have hb := magnetic_projection_bound v n B hn
  dsimp only [goodField]
  linarith
lemma lorentz_source_normal_acceleration_bound (v E B n : Vec) (hn : ‖n‖ = 1) :
    |dot n (fderiv ℝ velocity v (E + cross (velocity v) B))| ≤
      (q v)⁻¹ * Real.sqrt (2 * (1 - dot n (velocity v))) *
        (goodField E B n + (1 - dot n (velocity v)) * ‖B‖) := by
  let u := velocity v
  let d := 1 - dot n u
  let θ := Real.sqrt (2 * d)
  have hd : 0 ≤ d := (cone_denom_pos v n hn).le
  have ht : 0 ≤ θ := Real.sqrt_nonneg _
  have he : E + cross u B = (E + cross n B) + cross (u - n) B := by
    rw [cross_sub_left]; module
  have hg : |dot n (velocityProjection u (E + cross n B))| ≤ θ * ‖E + cross n B‖ := by
    rw [velocityProjection_dot_symm]
    exact (abs_dot_le _ _).trans (mul_le_mul_of_nonneg_right
      (norm_velocityProjection_normal u n (norm_vel_lt_one v).le hn) (norm_nonneg _))
  have hb : |dot n (velocityProjection u (cross (u - n) B))| ≤ d * θ * ‖B‖ := by
    rw [magnetic_projection_normal_identity, abs_mul, abs_of_nonneg hd]
    have hc : |dot n (cross (u - n) B)| ≤ θ * ‖B‖ := by
      have hh := abs_dot_le n (cross (u - n) B)
      rw [hn, one_mul] at hh
      exact hh.trans ((norm_cross_le _ _).trans (mul_le_mul_of_nonneg_right
        (velocity_normal_distance_bound v n hn) (norm_nonneg _)))
    nlinarith [mul_le_mul_of_nonneg_left hc hd]
  have hsum : |dot n (velocityProjection u (E + cross u B))| ≤ θ * (goodField E B n + d * ‖B‖) := by
    rw [he, velocityProjection_add, dot_add_right]
    have hh := abs_add_le (dot n (velocityProjection u (E + cross n B)))
      (dot n (velocityProjection u (cross (u - n) B)))
    dsimp only [goodField]
    nlinarith [mul_nonneg ht (abs_nonneg (dot n B))]
  rw [fderiv_vel_apply, dot_smul_right, abs_mul, abs_of_pos (inv_pos.mpr (q_pos v))]
  have h := mul_le_mul_of_nonneg_left hsum (inv_nonneg.mpr (q_pos v).le)
  convert! h using 1; ring
def receiverQ (a n h : Vec) : Vec := (1 - dot n a) • h + dot a h • n
lemma receiverQ_force (a n h : Vec) : receiverQ a n h = h + cross a (cross n h) := by
  ext i
  fin_cases i <;> simp [receiverQ, cross, dot, Fin.sum_univ_succ] <;> ring
lemma receiverQ_add (a n h k : Vec) : receiverQ a n (h + k) = receiverQ a n h + receiverQ a n k := by
  simp only [receiverQ, dot_add_right, smul_add, add_smul]
  module
lemma receiverQ_smul (a n h : Vec) (c : ℝ) : receiverQ a n (c • h) = c • receiverQ a n h := by
  simp only [receiverQ, dot_smul_right, smul_add, smul_smul]
  module
def receiverQCLM (a n : Vec) : Vec →L[ℝ] Vec :=
  ContinuousLinearMap.id ℝ Vec + (crossCLM a).comp (crossCLM n)
lemma receiverQCLM_apply (a n h : Vec) : receiverQCLM a n h = receiverQ a n h := by
  simp only [receiverQCLM, add_apply, ContinuousLinearMap.id_apply,
    ContinuousLinearMap.comp_apply, crossCLM_apply, receiverQ_force]
lemma integral_receiverQ {H : Vec → Vec} (hH : Integrable H) (a n : Vec) :
    (∫ v : Vec, receiverQ a n (H v)) = receiverQ a n (∫ v : Vec, H v) := by
  simpa only [receiverQCLM_apply] using (receiverQCLM a n).integral_comp_comm hH
lemma cone_denom_le_two (v n : Vec) (hn : ‖n‖ = 1) : 1 - dot n (velocity v) ≤ 2 := by
  have h := abs_dot_le n (velocity v)
  rw [hn, one_mul] at h
  have h' := (neg_le_abs (dot n (velocity v))).trans h
  linarith [norm_vel_lt_one v]
lemma receiverQ_tangent_bound (w n h : Vec) (hn : ‖n‖ = 1) (hh : dot n h = 0) :
    ‖receiverQ (velocity w) n h‖ ≤ 2 * Real.sqrt (2 * (1 - dot n (velocity w))) * ‖h‖ := by
  let D := 1 - dot n (velocity w)
  have hD : 0 ≤ D := (cone_denom_pos w n hn).le
  have hD2 : D ≤ 2 := cone_denom_le_two w n hn
  have hDs : D ≤ Real.sqrt (2 * D) := by
    nlinarith [Real.sq_sqrt (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) hD), Real.sqrt_nonneg (2 * D)]
  have ha : |dot (velocity w) h| ≤ Real.sqrt (2 * D) * ‖h‖ := by
    rw [show dot (velocity w) h = dot (velocity w - n) h by rw [dot_sub_left, hh, sub_zero]]
    exact (abs_dot_le _ _).trans (mul_le_mul_of_nonneg_right
      (velocity_normal_distance_bound w n hn) (norm_nonneg h))
  calc
    _ ≤ ‖D • h‖ + ‖dot (velocity w) h • n‖ := norm_add_le _ _
    _ = D * ‖h‖ + |dot (velocity w) h| := by
      rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg hD, hn, mul_one]
    _ ≤ 2 * Real.sqrt (2 * D) * ‖h‖ := by nlinarith [mul_le_mul_of_nonneg_right hDs (norm_nonneg h)]
def sourceNumerator (n u b : Vec) : Vec := (dot n b) • (n - u) - (1 - dot n u) • b
lemma sourceNumerator_tangent (n u b : Vec) (hn : ‖n‖ = 1) :
    dot n (sourceNumerator n u b) = 0 := by
  simp only [sourceNumerator, dot_sub_right, dot_smul_right, dot_self, hn, one_pow]
  ring
lemma sourceNumerator_bound (v E B n : Vec) (hn : ‖n‖ = 1) :
    ‖sourceNumerator n (velocity v) (fderiv ℝ velocity v (E + cross (velocity v) B))‖ ≤
      5 * (1 - dot n (velocity v)) * (q v)⁻¹ * (goodField E B n + (1 - dot n (velocity v)) * ‖B‖) := by
  let d := 1 - dot n (velocity v)
  let b := fderiv ℝ velocity v (E + cross (velocity v) B)
  have hd : 0 ≤ d := (cone_denom_pos v n hn).le
  have hq : 0 ≤ (q v)⁻¹ := (inv_pos.mpr (q_pos v)).le
  have hG : 0 ≤ goodField E B n := add_nonneg (norm_nonneg _) (abs_nonneg _)
  have hb := lorentz_source_acceleration_bound v E B n hn
  have hnb := lorentz_source_normal_acceleration_bound v E B n hn
  have hnu : ‖n - velocity v‖ ≤ Real.sqrt (2 * d) := by
    rw [norm_sub_rev]; exact velocity_normal_distance_bound v n hn
  have hprod : |dot n b| * ‖n - velocity v‖ ≤ (q v)⁻¹ * (2 * d) * (goodField E B n + d * ‖B‖) := by
    calc
      _ ≤ ((q v)⁻¹ * Real.sqrt (2 * d) * (goodField E B n + d * ‖B‖)) * Real.sqrt (2 * d) :=
        mul_le_mul hnb hnu (norm_nonneg _) (by positivity)
      _ = (q v)⁻¹ * (Real.sqrt (2 * d)) ^ 2 * (goodField E B n + d * ‖B‖) := by ring
      _ = _ := by rw [Real.sq_sqrt (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) hd)]
  have hdb := mul_le_mul_of_nonneg_left hb hd
  calc
    _ ≤ |dot n b| * ‖n - velocity v‖ + d * ‖b‖ :=
      (norm_sub_le _ _).trans (by rw [norm_smul, norm_smul, Real.norm_eq_abs,
        Real.norm_eq_abs, abs_of_nonneg hd])
    _ ≤ _ := by nlinarith [mul_nonneg (mul_nonneg hd hq) hG]
lemma receiverQ_source_bound (w v E B n : Vec) (hn : ‖n‖ = 1) :
    ‖receiverQ (velocity w) n
        (sourceNumerator n (velocity v) (fderiv ℝ velocity v (E + cross (velocity v) B)))‖ ≤
      10 * Real.sqrt (2 * (1 - dot n (velocity w))) * (1 - dot n (velocity v)) * (q v)⁻¹ *
        (goodField E B n + (1 - dot n (velocity v)) * ‖B‖) := by
  exact (receiverQ_tangent_bound _ _ _ hn (sourceNumerator_tangent _ _ _ hn)).trans
    (by convert mul_le_mul_of_nonneg_left (sourceNumerator_bound v E B n hn)
          (show 0 ≤ 2 * Real.sqrt (2 * (1 - dot n (velocity w))) by positivity) using 1; ring)
def forceTransportKernel (r : ℝ) (n a v : Vec) : Vec :=
  (r ^ 2 * (q v) ^ 2 * (1 - dot n (velocity v)) ^ 2)⁻¹ • receiverQ a n (n - velocity v)
def forceSourceKernel (r : ℝ) (n a v b : Vec) : Vec :=
  (r * (1 - dot n (velocity v)) ^ 2)⁻¹ • receiverQ a n (sourceNumerator n (velocity v) b)
lemma physical_force_kernel (r : ℝ) (n a v b : Vec) (hr : r ≠ 0) (hn : ‖n‖ = 1) :
    (1 - dot n (velocity v)) • receiverQ a n (physElecKer r n (velocity v) b) =
      forceTransportKernel r n a v + forceSourceKernel r n a v b := by
  have hd := (cone_denom_pos v n hn).ne'
  have hq := (q_pos v).ne'
  have h1 : (1 - dot n (velocity v)) * ((1 - dot (velocity v) (velocity v)) / (r ^ 2 * (1 - dot n (velocity v)) ^ 3)) =
      (r ^ 2 * (q v) ^ 2 * (1 - dot n (velocity v)) ^ 2)⁻¹ := by
    rw [velocity_self]; field_simp; ring
  have h2 : (1 - dot n (velocity v)) * (r * (1 - dot n (velocity v)) ^ 3)⁻¹ =
      (r * (1 - dot n (velocity v)) ^ 2)⁻¹ := by field_simp
  simp only [physElecKer, receiverQ_add, receiverQ_smul, smul_add, smul_smul, h1, h2,
    forceTransportKernel, forceSourceKernel, sourceNumerator]
lemma forceSourceKernel_bound (r : ℝ) (n w v E B : Vec) (hr : 0 < r) (hn : ‖n‖ = 1) :
    ‖forceSourceKernel r n (velocity w) v (fderiv ℝ velocity v (E + cross (velocity v) B))‖ ≤
      (10 * Real.sqrt (2 * (1 - dot n (velocity w)))) / (r * q v * (1 - dot n (velocity v))) *
        (goodField E B n + (1 - dot n (velocity v)) * ‖B‖) := by
  have hd := cone_denom_pos v n hn
  have hq := q_pos v
  unfold forceSourceKernel
  rw [norm_smul, Real.norm_of_nonneg (by positivity)]
  apply (mul_le_mul_of_nonneg_left (receiverQ_source_bound w v E B n hn) (by positivity)).trans_eq
  field_simp
lemma coneRadius_sub_smul (x : Vec) (n : Sphere) {r : ℝ} (hr : 0 < r) :
    coneRadius x (x - r • n.1) = r := by
  simp only [coneRadius, sub_sub_cancel, norm_smul, Real.norm_eq_abs, abs_of_pos hr, sph_norm, mul_one]
lemma coneDir_sub_smul (x : Vec) (n : Sphere) {r : ℝ} (hr : 0 < r) :
    coneDir x (x - r • n.1) = n.1 := by
  rw [coneDir, coneRadius_sub_smul x n hr, sub_sub_cancel, smul_smul, inv_mul_cancel₀ hr.ne', one_smul]
lemma physical_lorentz_density_slice (s : Solution) (t : ℝ) (x a : Vec) (n : Sphere) {r : ℝ}
    (hr : 0 < r)
    (hf_c : Continuous (fun p : Vec => s.f (t - r, x - r • n.1, p)))
    (hf_k : HasCompactSupport (fun p : Vec => s.f (t - r, x - r • n.1, p))) :
    retElecDens s t x (x - r • n.1) + cross a (retMagDens s t x (x - r • n.1)) =
      ∫ p : Vec, s.f (t - r, x - r • n.1, p) •
        (forceTransportKernel r n.1 a p +
          forceSourceKernel r n.1 a p
            (fderiv ℝ velocity p (s.E (t - r, x - r • n.1) +
              cross (velocity p) (s.B (t - r, x - r • n.1))))) := by
  let y := x - r • n.1
  have hxy : x ≠ y := by
    intro heq
    have h0 : ‖x - y‖ = 0 := by rw [heq, sub_self, norm_zero]
    have hcr : ‖x - y‖ = r := coneRadius_sub_smul x n hr
    linarith
  have hcr : coneRadius x y = r := coneRadius_sub_smul x n hr
  have hcd : coneDir x y = n.1 := coneDir_sub_smul x n hr
  have hd : Continuous (fun p : Vec => 1 - dot n.1 (velocity p)) :=
    continuous_const.sub ((contDiff_dot_pair (k := 1)).continuous.comp
      (continuous_const.prodMk (contDiff_vel (k := 1)).continuous))
  have hk := cont_physElecKer_vel hr.ne' (sph_norm n) (s.E (t - r, y)) (s.B (t - r, y))
  have hi : Integrable (fun p : Vec =>
      (s.f (t - r, y, p) * (1 - dot n.1 (velocity p))) •
        physElecKer r n.1 (velocity p)
          (fderiv ℝ velocity p (s.E (t - r, y) + cross (velocity p) (s.B (t - r, y))))) :=
    ((hf_c.mul hd).smul hk).integrable_of_hasCompactSupport (hf_k.mul_right.smul_right)
  change retElecDens s t x y + cross a (cross (coneDir x y) (retElecDens s t x y)) = _
  rw [← receiverQ_force, ← receiverQCLM_apply, retElecDens]
  simp only [hcr, hcd]
  rw [receiverQCLM_apply, ← integral_receiverQ hi]
  apply integral_congr_ae; filter_upwards [] with p
  rw [receiverQ_smul, mul_smul, physical_force_kernel r n.1 a p _ hr.ne' (sph_norm n)]
lemma integral_Ioo_reflect {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
    (g : ℝ → W) {t : ℝ} (ht : 0 ≤ t) :
    (∫ u in Ioo (0 : ℝ) t, g (t - u)) = ∫ r in Ioo (0 : ℝ) t, g r := by
  have he := intervalIntegral.integral_comp_sub_left (a := 0) (b := t) g t
  simpa only [sub_self, sub_zero, intervalIntegral.integral_of_le ht,
    integral_Ioc_eq_integral_Ioo] using he
lemma norm_integral_ENN_bound {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} (g : Ω → Vec) :
    ENNReal.ofReal ‖∫ p, g p ∂μ‖ ≤ ∫⁻ p, ENNReal.ofReal ‖g p‖ ∂μ := by
  simpa only [ofReal_norm] using enorm_integral_le_lintegral_enorm g
lemma restrict_inside_finite_prefix {T : ℝ} {J : Set ℝ} (hJT : J ⊆ Icc 0 T) :
    (volume : Measure ℝ).restrict J = volume.restrict (Ioo 0 T ∩ J) := by
  apply Measure.restrict_congr_set
  filter_upwards [Ioo_ae_eq_Icc (μ := (volume : Measure ℝ)) (a := 0) (b := T)] with t ht
  exact propext ⟨fun hj => ⟨ht.mpr (hJT hj), hj⟩, fun h => h.2⟩
end
end OAI.RVM
namespace OMA.H4Bridge
noncomputable section
open OMA.S_wp_regularity_of_solutions_of_vlasov_maxwell_equations MeasureTheory Set Filter Metric
open scoped ContDiff ENNReal Topology
lemma cross_sum_right {α : Type*} (s : Finset α) (a : Vec) (g : α → Vec) :
    OAI.RVM.cross a (∑ b ∈ s, g b) = ∑ b ∈ s, OAI.RVM.cross a (g b) := by
  simpa only [OAI.RVM.crossCLM_apply] using map_sum (OAI.RVM.crossCLM a) g s
lemma measurable_cone_lintegral {M : ((ℝ × ℝ) × OAI.RVM.Sphere) × Vec → ℝ≥0∞}
    (hM : Measurable M) :
    (∀ t : ℝ,
      (∫⁻ n : OAI.RVM.Sphere, ∫⁻ u in Ioo 0 t, ∫⁻ p : Vec, M (((t, u), n), p) ∂volume ∂volume ∂OAI.RVM.surfμ) =
        ∫⁻ u in Ioo 0 t, ∫⁻ n : OAI.RVM.Sphere, ∫⁻ p : Vec, M (((t, u), n), p) ∂volume ∂OAI.RVM.surfμ ∂volume) ∧
    Measurable (fun t : ℝ =>
      ∫⁻ u in Ioo 0 t, ∫⁻ n : OAI.RVM.Sphere, ∫⁻ p : Vec, M (((t, u), n), p) ∂volume ∂OAI.RVM.surfμ ∂volume) := by
  let M₁ : (ℝ × ℝ) × OAI.RVM.Sphere → ℝ≥0∞ := fun q => ∫⁻ p : Vec, M (q, p)
  have hM₁ : Measurable M₁ := hM.lintegral_prod_right'
  constructor
  · intro t
    have hm_in : Measurable (fun q : OAI.RVM.Sphere × ℝ => M₁ ((t, q.2), q.1)) :=
      hM₁.comp ((measurable_const.prodMk measurable_snd).prodMk measurable_fst)
    exact lintegral_lintegral_swap hm_in.aemeasurable
  · let M₂ : ℝ × ℝ → ℝ≥0∞ := fun q => ∫⁻ n : OAI.RVM.Sphere, M₁ (q, n) ∂OAI.RVM.surfμ
    have hM₂ : Measurable M₂ := hM₁.lintegral_prod_right'
    let D_tri : Set (ℝ × ℝ) := {q | 0 < q.2 ∧ q.2 < q.1}
    have hD_meas : MeasurableSet D_tri :=
      ((isOpen_lt continuous_const continuous_snd).inter (isOpen_lt continuous_snd continuous_fst)).measurableSet
    have hM₂_ind : Measurable (D_tri.indicator M₂) := hM₂.indicator hD_meas
    have houter : Measurable (fun t : ℝ => ∫⁻ u : ℝ, D_tri.indicator M₂ (t, u)) :=
      hM₂_ind.lintegral_prod_right'
    have heq : (fun t : ℝ => ∫⁻ u in Ioo 0 t, M₂ (t, u)) =
        (fun t : ℝ => ∫⁻ u : ℝ, D_tri.indicator M₂ (t, u)) := by
      funext t
      rw [← lintegral_indicator measurableSet_Ioo]
      apply lintegral_congr; intro u
      by_cases hu : u ∈ Ioo 0 t
      · have hmem : (t, u) ∈ D_tri := hu
        rw [Set.indicator_of_mem hmem, Set.indicator_of_mem hu]
      · have hmem : (t, u) ∉ D_tri := hu
        rw [Set.indicator_of_notMem hmem, Set.indicator_of_notMem hu]
    change Measurable (fun t : ℝ => ∫⁻ u in Ioo 0 t, M₂ (t, u))
    rw [heq]
    exact houter
lemma kernel_pointwise_split (f_val r : ℝ) (hr : 0 < r)
    (n : OAI.RVM.Sphere) (w_rec p E_val B_val : Vec) :
    let l := OAI.RVM.velocity w_rec
    let v_p := OAI.RVM.velocity p
    let gf_val := ‖E_val + OAI.RVM.cross n.1 B_val‖ + |OAI.RVM.dot n.1 B_val|
    ENNReal.ofReal ‖r ^ 2 • (f_val •
      (OAI.RVM.forceTransportKernel r n.1 l p +
        OAI.RVM.forceSourceKernel r n.1 l p
          (fderiv ℝ OAI.RVM.velocity p (E_val + OAI.RVM.cross v_p B_val))))‖ ≤
    ENNReal.ofReal (|f_val| * ‖(1 - OAI.RVM.dot n.1 l) • (n.1 - v_p) +
      OAI.RVM.dot l (n.1 - v_p) • n.1‖ /
        ((OAI.RVM.q p) ^ 2 * (1 - OAI.RVM.dot n.1 v_p) ^ 2)) +
    ENNReal.ofReal 16 * ENNReal.ofReal (|f_val| * (r * Real.sqrt (1 - OAI.RVM.dot n.1 l) / OAI.RVM.q p) *
      (gf_val / (1 - OAI.RVM.dot n.1 v_p) + ‖B_val‖)) := by
  intro l v_p gf_val
  have hn := OAI.RVM.sph_norm n
  have hq := OAI.RVM.q_pos p
  have hd := OAI.RVM.cone_denom_pos p n.1 hn
  have hD := (OAI.RVM.cone_denom_pos w_rec n.1 hn).le
  have hZ_eq : r ^ 2 * (|f_val| * ‖OAI.RVM.forceTransportKernel r n.1 l p‖) =
      |f_val| * ‖(1 - OAI.RVM.dot n.1 l) • (n.1 - v_p) + OAI.RVM.dot l (n.1 - v_p) • n.1‖ /
        ((OAI.RVM.q p) ^ 2 * (1 - OAI.RVM.dot n.1 v_p) ^ 2) := by
    unfold OAI.RVM.forceTransportKernel OAI.RVM.receiverQ
    dsimp only [v_p, l] at *
    rw [norm_smul, Real.norm_of_nonneg (by positivity)]
    have hr0 := hr.ne'
    have hq0 := hq.ne'
    have hd0 := hd.ne'
    field_simp
  have hsrc := OAI.RVM.forceSourceKernel_bound r n.1 w_rec p E_val B_val hr hn
  have hsqrt2 : 10 * Real.sqrt 2 ≤ 16 := by
    have h1 : Real.sqrt 2 ≤ 8 / 5 := (Real.sqrt_le_iff).mpr ⟨by norm_num, by norm_num⟩
    linarith
  have hQ_le : r ^ 2 * (|f_val| * ‖OAI.RVM.forceSourceKernel r n.1 l p
      (fderiv ℝ OAI.RVM.velocity p (E_val + OAI.RVM.cross v_p B_val))‖) ≤
      16 * (|f_val| * (r * Real.sqrt (1 - OAI.RVM.dot n.1 l) / OAI.RVM.q p) *
        (gf_val / (1 - OAI.RVM.dot n.1 v_p) + ‖B_val‖)) := by
    calc r ^ 2 * (|f_val| * ‖OAI.RVM.forceSourceKernel r n.1 l p
          (fderiv ℝ OAI.RVM.velocity p (E_val + OAI.RVM.cross v_p B_val))‖)
      _ ≤ r ^ 2 * (|f_val| * ((10 * Real.sqrt (2 * (1 - OAI.RVM.dot n.1 l))) /
          (r * OAI.RVM.q p * (1 - OAI.RVM.dot n.1 v_p)) *
            (gf_val + (1 - OAI.RVM.dot n.1 v_p) * ‖B_val‖))) := by
        exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hsrc (abs_nonneg _)) (sq_nonneg _)
      _ = (10 * Real.sqrt 2) * (|f_val| * (r * Real.sqrt (1 - OAI.RVM.dot n.1 l) / OAI.RVM.q p) *
          (gf_val / (1 - OAI.RVM.dot n.1 v_p) + ‖B_val‖)) := by
        rw [Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2)]
        dsimp only [v_p, l, gf_val] at *
        have hdiv : (‖E_val + OAI.RVM.cross n.1 B_val‖ + |OAI.RVM.dot n.1 B_val|) /
            (1 - OAI.RVM.dot n.1 (OAI.RVM.velocity p)) + ‖B_val‖ =
            ((‖E_val + OAI.RVM.cross n.1 B_val‖ + |OAI.RVM.dot n.1 B_val|) +
              (1 - OAI.RVM.dot n.1 (OAI.RVM.velocity p)) * ‖B_val‖) /
            (1 - OAI.RVM.dot n.1 (OAI.RVM.velocity p)) := by
          symm
          rw [add_div (‖E_val + OAI.RVM.cross n.1 B_val‖ + |OAI.RVM.dot n.1 B_val|),
            mul_div_cancel_left₀ _ hd.ne']
        rw [hdiv]
        have hr0 := hr.ne'; have hq0 := hq.ne'; have hd0 := hd.ne'
        field_simp
      _ ≤ _ := mul_le_mul_of_nonneg_right hsqrt2 (by dsimp [gf_val]; positivity)
  have htri : ‖r ^ 2 • (f_val •
      (OAI.RVM.forceTransportKernel r n.1 l p +
        OAI.RVM.forceSourceKernel r n.1 l p
          (fderiv ℝ OAI.RVM.velocity p (E_val + OAI.RVM.cross v_p B_val))))‖ ≤
      (|f_val| * ‖(1 - OAI.RVM.dot n.1 l) • (n.1 - v_p) + OAI.RVM.dot l (n.1 - v_p) • n.1‖ /
        ((OAI.RVM.q p) ^ 2 * (1 - OAI.RVM.dot n.1 v_p) ^ 2)) +
      16 * (|f_val| * (r * Real.sqrt (1 - OAI.RVM.dot n.1 l) / OAI.RVM.q p) *
        (gf_val / (1 - OAI.RVM.dot n.1 v_p) + ‖B_val‖)) := by
    rw [norm_smul, Real.norm_of_nonneg (sq_nonneg r), norm_smul, Real.norm_eq_abs]
    calc r ^ 2 * (|f_val| * ‖OAI.RVM.forceTransportKernel r n.1 l p +
          OAI.RVM.forceSourceKernel r n.1 l p
            (fderiv ℝ OAI.RVM.velocity p (E_val + OAI.RVM.cross v_p B_val))‖)
      _ ≤ r ^ 2 * (|f_val| * (‖OAI.RVM.forceTransportKernel r n.1 l p‖ +
          ‖OAI.RVM.forceSourceKernel r n.1 l p
            (fderiv ℝ OAI.RVM.velocity p (E_val + OAI.RVM.cross v_p B_val))‖)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (norm_add_le _ _) (abs_nonneg _)) (sq_nonneg _)
      _ = r ^ 2 * (|f_val| * ‖OAI.RVM.forceTransportKernel r n.1 l p‖) +
          r ^ 2 * (|f_val| * ‖OAI.RVM.forceSourceKernel r n.1 l p
            (fderiv ℝ OAI.RVM.velocity p (E_val + OAI.RVM.cross v_p B_val))‖) := by ring
      _ ≤ _ := by rw [hZ_eq]; exact add_le_add le_rfl hQ_le
  refine (ENNReal.ofReal_le_ofReal htri).trans_eq ?_
  rw [ENNReal.ofReal_add (by positivity) (by dsimp [gf_val]; positivity),
    ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 16)]
theorem h4_proof :
    OMA.R_wp_regularity_of_solutions_of_vlasov_maxwell_equations_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.H4 := by
  classical
  intro ι _ S d hd q v k w f dot μ e H
  have hd' := rvmsDatum_admissible S d hd
  let H' : ℝ := max 0 H
  obtain ⟨C_bdry, hC_bdry, _, hDb⟩ := OAI.RVMS.datum_bdry_global_jets_hor hd' H' (le_max_left 0 H) 0
  let E_init : ℝ := totalInitialEnergy S d
  have hE_init_nn : 0 ≤ E_init := totalInitialEnergy_nonneg S d hd
  let C_energy : ℝ := ∑ j : ι, (E_init / energyWeight S j + (k j) ^ 2 * E_init)
  have hC_energy_nn : 0 ≤ C_energy :=
    Finset.sum_nonneg fun j _ => add_nonneg (div_nonneg hE_init_nn (energyWeight_pos S j).le)
      (mul_nonneg (sq_nonneg _) hE_init_nn)
  let C_dat : ℝ := ∑ i : ι, |k i| * (2 * C_bdry)
  have hC_dat_nn : 0 ≤ C_dat :=
    Finset.sum_nonneg fun i _ => mul_nonneg (abs_nonneg _) (by positivity)
  let C : ℝ := C_energy + C_dat
  have hC_nn : 0 ≤ C := add_nonneg hC_energy_nn hC_dat_nn
  refine ⟨C, hC_nn, ?_⟩
  intro s T G hT hTH J F B' gf h₀ hode sur tr hf hc he hi hm
  obtain ⟨hE_inf, hEL2⟩ := he s.E (by simp)
  obtain ⟨hB_inf, hBL2⟩ := he s.B (by simp)
  have hE1 : ContDiffOn ℝ 1 s.E (Icc 0 T ×ˢ (univ : Set Vec)) :=
    (hE_inf.of_le (by decide)).mono fun p hp => hp.1
  have hB1 : ContDiffOn ℝ 1 s.B (Icc 0 T ×ˢ (univ : Set Vec)) :=
    (hB_inf.of_le (by decide)).mono fun p hp => hp.1
  have htrans := spSol_transportPrefix S d hd s T G hode sur tr hf hc hE_inf hB_inf
  constructor
  · intro j t ht
    obtain ⟨h1, h2, h3⟩ := multi_energy_bounds S d s hT G h₀ tr hi htrans hE1 hB1 hEL2 hBL2 hm j ht
    have hj_le : E_init / energyWeight S j + (k j) ^ 2 * E_init ≤ C_energy :=
      Finset.single_le_sum (fun m _ => add_nonneg (div_nonneg hE_init_nn (energyWeight_pos S m).le)
        (mul_nonneg (sq_nonneg _) hE_init_nn)) (Finset.mem_univ j)
    have hpart_le : E_init / energyWeight S j ≤ C := by
      dsimp [C]; linarith [mul_nonneg (sq_nonneg (k j)) hE_init_nn]
    have hsq_le : (kappa S j) ^ 2 * totalInitialEnergy S d ≤ C := by
      change (k j) ^ 2 * E_init ≤ C
      dsimp [C]; linarith [div_nonneg hE_init_nn (energyWeight_pos S j).le]
    exact ⟨h1.trans (ENNReal.ofReal_le_ofReal hpart_le),
      h2.trans (ENNReal.ofReal_le_ofReal (by linarith [hsq_le])),
      fun x₀ => (h3 x₀).trans (ENNReal.ofReal_le_ofReal (by linarith [hsq_le]))⟩
  · intro i z a b ha hab hb I4 c Z Q
    rcases eq_or_lt_of_le hab with rfl | hab_lt
    · have hvol : (volume : Measure ℝ).restrict (Icc a a) = 0 := by
        rw [Measure.restrict_eq_zero, Icc_self, Real.volume_singleton]
      rw [hvol, lintegral_zero_measure]
      exact bot_le
    · have hTpos : 0 < T := lt_of_le_of_lt ha (lt_of_lt_of_le hab_lt hb)
      have hTH' : T ≤ H' := hTH.trans (le_max_right 0 H)
      have hs_cls := build_smthClsPrefix S d hd s hTpos G h₀ hode sur tr hf hc
        hE_inf hB_inf hEL2 hBL2 hi hm
      let clamp : ℝ → ℝ := fun r => max 0 (min T r)
      have hclamp_cont : Continuous clamp := continuous_const.max (continuous_const.min continuous_id)
      have hclamp_mem : ∀ r : ℝ, clamp r ∈ Icc 0 T :=
        fun r => ⟨le_max_left _ _, max_le hT (min_le_left _ _)⟩
      have hclamp_eq : ∀ {r : ℝ}, r ∈ Icc 0 T → clamp r = r :=
        fun hr => (congrArg (max 0) (min_eq_right hr.2)).trans (max_eq_right hr.1)
      have hG_cont : ContinuousOn (G i z) (Icc 0 T) := fun r hr => (hode i z r hr).continuousWithinAt
      let G_cl : ℝ → Phase := fun r => G i z (clamp r)
      have hG_cl_cont : Continuous G_cl := hG_cont.comp_continuous hclamp_cont hclamp_mem
      let f_cl : ι → ℝ × Phase → ℝ := fun j q_p => s.f j (clamp q_p.1, q_p.2)
      have hf_cl_cont (j : ι) : Continuous (f_cl j) :=
        (hf j).continuousOn.comp_continuous
          ((hclamp_cont.comp continuous_fst).prodMk continuous_snd) (fun q_p => hclamp_mem q_p.1)
      let E_cl : ℝ × Vec → Vec := fun q_p => s.E (clamp q_p.1, q_p.2)
      have hE_cl_cont : Continuous E_cl :=
        hE_inf.continuousOn.comp_continuous
          ((hclamp_cont.comp continuous_fst).prodMk continuous_snd) (fun q_p => hclamp_mem q_p.1)
      let B_cl : ℝ × Vec → Vec := fun q_p => s.B (clamp q_p.1, q_p.2)
      have hB_cl_cont : Continuous B_cl :=
        hB_inf.continuousOn.comp_continuous
          ((hclamp_cont.comp continuous_fst).prodMk continuous_snd) (fun q_p => hclamp_mem q_p.1)
      let MZ : ι → ((ℝ × ℝ) × OAI.RVM.Sphere) × Vec → ℝ≥0∞ := fun j w_p =>
        let t := w_p.1.1.1
        let u := w_p.1.1.2
        let n := w_p.1.2.1
        let p := w_p.2
        let l := v (G_cl t).2
        let y := (G_cl t).1 - (t - u) • n
        e (|f_cl j (u, y, p)| * ‖(1 - dot n l) • (n - v p) + dot l (n - v p) • n‖ /
          ((q p) ^ 2 * (1 - dot n (v p)) ^ 2))
      let MQ : ι → ((ℝ × ℝ) × OAI.RVM.Sphere) × Vec → ℝ≥0∞ := fun j w_p =>
        let t := w_p.1.1.1
        let u := w_p.1.1.2
        let n := w_p.1.2.1
        let p := w_p.2
        let l := v (G_cl t).2
        let y := (G_cl t).1 - (t - u) • n
        let r := t - u
        let gf_cl := ‖k j • E_cl (u, y) + cross n (k j • B_cl (u, y))‖ + |dot n (k j • B_cl (u, y))|
        e (|f_cl j (u, y, p)| * (r * Real.sqrt (1 - dot n l) / q p) *
          (gf_cl / (1 - dot n (v p)) + ‖k j • B_cl (u, y)‖))
      have hMZ_meas (j : ι) : Measurable (MZ j) := by
        let W := ((ℝ × ℝ) × OAI.RVM.Sphere) × Vec
        have ht : Continuous (fun w_p : W => w_p.1.1.1) := continuous_fst.fst.fst
        have hu : Continuous (fun w_p : W => w_p.1.1.2) := continuous_fst.fst.snd
        have hn : Continuous (fun w_p : W => w_p.1.2.1) := continuous_subtype_val.comp continuous_fst.snd
        have hp : Continuous (fun w_p : W => w_p.2) := continuous_snd
        have hl : Continuous (fun w_p : W => OAI.RVM.velocity (G_cl w_p.1.1.1).2) :=
          (OAI.RVM.contDiff_vel (k := 1)).continuous.comp ((hG_cl_cont.comp ht).snd)
        have hvp : Continuous (fun w_p : W => OAI.RVM.velocity w_p.2) :=
          (OAI.RVM.contDiff_vel (k := 1)).continuous.comp hp
        have hy : Continuous (fun w_p : W => (G_cl w_p.1.1.1).1 - (w_p.1.1.1 - w_p.1.1.2) • w_p.1.2.1) :=
          (hG_cl_cont.comp ht).fst.sub ((ht.sub hu).smul hn)
        have hf_w : Continuous (fun w_p : W => |f_cl j (w_p.1.1.2, (G_cl w_p.1.1.1).1 - (w_p.1.1.1 - w_p.1.1.2) • w_p.1.2.1, w_p.2)|) :=
          ((hf_cl_cont j).comp (hu.prodMk (hy.prodMk hp))).abs
        have hdot_nl : Continuous (fun w_p : W => OAI.RVM.dot w_p.1.2.1 (OAI.RVM.velocity (G_cl w_p.1.1.1).2)) :=
          (OAI.RVM.contDiff_dot_pair (k := 1)).continuous.comp (hn.prodMk hl)
        have hdot_lnv : Continuous (fun w_p : W => OAI.RVM.dot (OAI.RVM.velocity (G_cl w_p.1.1.1).2) (w_p.1.2.1 - OAI.RVM.velocity w_p.2)) :=
          (OAI.RVM.contDiff_dot_pair (k := 1)).continuous.comp (hl.prodMk (hn.sub hvp))
        have hnum : Continuous (fun w_p : W =>
            ‖(1 - OAI.RVM.dot w_p.1.2.1 (OAI.RVM.velocity (G_cl w_p.1.1.1).2)) • (w_p.1.2.1 - OAI.RVM.velocity w_p.2) +
              OAI.RVM.dot (OAI.RVM.velocity (G_cl w_p.1.1.1).2) (w_p.1.2.1 - OAI.RVM.velocity w_p.2) • w_p.1.2.1‖) :=
          (((continuous_const.sub hdot_nl).smul (hn.sub hvp)).add (hdot_lnv.smul hn)).norm
        have hden : Continuous (fun w_p : W =>
            (OAI.RVM.q w_p.2) ^ 2 * (1 - OAI.RVM.dot w_p.1.2.1 (OAI.RVM.velocity w_p.2)) ^ 2) :=
          (((OAI.RVM.contDiff_q (k := 1)).continuous.comp hp).pow 2).mul
            ((continuous_const.sub ((OAI.RVM.contDiff_dot_pair (k := 1)).continuous.comp (hn.prodMk hvp))).pow 2)
        exact ENNReal.measurable_ofReal.comp ((hf_w.mul hnum).measurable.div hden.measurable)
      have hMQ_meas (j : ι) : Measurable (MQ j) := by
        let W := ((ℝ × ℝ) × OAI.RVM.Sphere) × Vec
        have ht : Continuous (fun w_p : W => w_p.1.1.1) := continuous_fst.fst.fst
        have hu : Continuous (fun w_p : W => w_p.1.1.2) := continuous_fst.fst.snd
        have hn : Continuous (fun w_p : W => w_p.1.2.1) := continuous_subtype_val.comp continuous_fst.snd
        have hp : Continuous (fun w_p : W => w_p.2) := continuous_snd
        have hl : Continuous (fun w_p : W => OAI.RVM.velocity (G_cl w_p.1.1.1).2) :=
          (OAI.RVM.contDiff_vel (k := 1)).continuous.comp ((hG_cl_cont.comp ht).snd)
        have hvp : Continuous (fun w_p : W => OAI.RVM.velocity w_p.2) :=
          (OAI.RVM.contDiff_vel (k := 1)).continuous.comp hp
        have hy : Continuous (fun w_p : W => (G_cl w_p.1.1.1).1 - (w_p.1.1.1 - w_p.1.1.2) • w_p.1.2.1) :=
          (hG_cl_cont.comp ht).fst.sub ((ht.sub hu).smul hn)
        have hf_w : Continuous (fun w_p : W => |f_cl j (w_p.1.1.2, (G_cl w_p.1.1.1).1 - (w_p.1.1.1 - w_p.1.1.2) • w_p.1.2.1, w_p.2)|) :=
          ((hf_cl_cont j).comp (hu.prodMk (hy.prodMk hp))).abs
        have hE_w : Continuous (fun w_p : W => k j • E_cl (w_p.1.1.2, (G_cl w_p.1.1.1).1 - (w_p.1.1.1 - w_p.1.1.2) • w_p.1.2.1)) :=
          (hE_cl_cont.comp (hu.prodMk hy)).const_smul (k j)
        have hB_w : Continuous (fun w_p : W => k j • B_cl (w_p.1.1.2, (G_cl w_p.1.1.1).1 - (w_p.1.1.1 - w_p.1.1.2) • w_p.1.2.1)) :=
          (hB_cl_cont.comp (hu.prodMk hy)).const_smul (k j)
        have hgf_w : Continuous (fun w_p : W =>
            ‖k j • E_cl (w_p.1.1.2, (G_cl w_p.1.1.1).1 - (w_p.1.1.1 - w_p.1.1.2) • w_p.1.2.1) +
              OAI.RVM.cross w_p.1.2.1 (k j • B_cl (w_p.1.1.2, (G_cl w_p.1.1.1).1 - (w_p.1.1.1 - w_p.1.1.2) • w_p.1.2.1))‖ +
            |OAI.RVM.dot w_p.1.2.1 (k j • B_cl (w_p.1.1.2, (G_cl w_p.1.1.1).1 - (w_p.1.1.1 - w_p.1.1.2) • w_p.1.2.1))|) :=
          ((hE_w.add ((OAI.RVM.contDiff_cross (k := 1)).continuous.comp (hn.prodMk hB_w))).norm).add
            (((OAI.RVM.contDiff_dot_pair (k := 1)).continuous.comp (hn.prodMk hB_w)).abs)
        have hfac1 : Measurable (fun w_p : W =>
            (w_p.1.1.1 - w_p.1.1.2) * Real.sqrt (1 - OAI.RVM.dot w_p.1.2.1 (OAI.RVM.velocity (G_cl w_p.1.1.1).2)) /
              OAI.RVM.q w_p.2) :=
          (((ht.sub hu).mul (Real.continuous_sqrt.comp (continuous_const.sub
            ((OAI.RVM.contDiff_dot_pair (k := 1)).continuous.comp (hn.prodMk hl))))).measurable).div
            ((OAI.RVM.contDiff_q (k := 1)).continuous.comp hp).measurable
        have hfac2 : Measurable (fun w_p : W =>
            (‖k j • E_cl (w_p.1.1.2, (G_cl w_p.1.1.1).1 - (w_p.1.1.1 - w_p.1.1.2) • w_p.1.2.1) +
              OAI.RVM.cross w_p.1.2.1 (k j • B_cl (w_p.1.1.2, (G_cl w_p.1.1.1).1 - (w_p.1.1.1 - w_p.1.1.2) • w_p.1.2.1))‖ +
            |OAI.RVM.dot w_p.1.2.1 (k j • B_cl (w_p.1.1.2, (G_cl w_p.1.1.1).1 - (w_p.1.1.1 - w_p.1.1.2) • w_p.1.2.1))|) /
              (1 - OAI.RVM.dot w_p.1.2.1 (OAI.RVM.velocity w_p.2)) +
            ‖k j • B_cl (w_p.1.1.2, (G_cl w_p.1.1.1).1 - (w_p.1.1.1 - w_p.1.1.2) • w_p.1.2.1)‖) :=
          (hgf_w.measurable.div (continuous_const.sub
            ((OAI.RVM.contDiff_dot_pair (k := 1)).continuous.comp (hn.prodMk hvp))).measurable).add
            hB_w.norm.measurable
        exact ENNReal.measurable_ofReal.comp ((hf_w.measurable.mul hfac1).mul hfac2)
      let IZ_t : ι → ℝ → ℝ≥0∞ := fun j t =>
        ∫⁻ u in Ioo 0 t, ∫⁻ n : OAI.RVM.Sphere, ∫⁻ p : Vec, MZ j (((t, u), n), p) ∂volume ∂μ
      let IQ_t : ι → ℝ → ℝ≥0∞ := fun j t =>
        ∫⁻ u in Ioo 0 t, ∫⁻ n : OAI.RVM.Sphere, ∫⁻ p : Vec, MQ j (((t, u), n), p) ∂volume ∂μ
      have hMZ_cone (j : ι) := measurable_cone_lintegral (hMZ_meas j)
      have hMQ_cone (j : ι) := measurable_cone_lintegral (hMQ_meas j)
      have hJ_sub : Icc a b ⊆ Icc 0 T := Icc_subset_Icc ha hb
      have hpt_bound : ∀ t ∈ Ioo 0 T ∩ Icc a b,
          e ‖k i • F t (G i z t)‖ ≤
            (∑ j : ι, c j * IZ_t j t) + (∑ j : ι, (c j * e 16) * IQ_t j t) + e C := by
        intro t ht
        have ht0 : 0 < t := ht.1.1
        have htT : t < T := ht.1.2
        have htIcc : t ∈ Icc 0 T := ⟨ht0.le, htT.le⟩
        let x := (G i z t).1
        let w_rec := (G i z t).2
        let l := v w_rec
        obtain ⟨hE_rep, hB_rep, hie, hib⟩ := hs_cls.ms_phys_vectors ht0 htT x
        dsimp only at hE_rep hB_rep
        let E_bd := OAI.RVMS.msElecBdryField (rvmsSpecies S) (OAI.RVMS.msDatumBdrySol (rvmsDatum S d)) t x
        let B_bd := OAI.RVMS.msMagBdryField (rvmsSpecies S) (OAI.RVMS.msDatumBdrySol (rvmsDatum S d)) t x
        let sj : ι → OAI.RVM.Solution := fun j => OAI.RVMS.kerSlice (rvmsSpecies S) ⟨s.f, s.E, s.B⟩ j
        have hF_rep : k i • F t (G i z t) =
            k i • (E_bd + cross l B_bd) +
              ∑ j : ι, (k i * w j / (4 * Real.pi)) •
                ∫ y in ball (0 : Vec) t,
                  (OAI.RVM.retElecDens (sj j) t x (x + y) +
                    OAI.RVM.cross l (OAI.RVM.retMagDens (sj j) t x (x + y))) := by
          change k i • (s.E (t, x) + OAI.RVM.cross l (s.B (t, x))) = _
          rw [hE_rep, hB_rep, OAI.RVM.cross_add_right, cross_sum_right]
          have hsum_combine :
              (E_bd + ∑ j : ι, (rvmsSpecies S).weight j • ((4 * Real.pi)⁻¹ •
                ∫ y in ball (0 : Vec) t, OAI.RVM.retElecDens (sj j) t x (x + y))) +
              (OAI.RVM.cross l B_bd + ∑ j : ι, OAI.RVM.cross l ((rvmsSpecies S).weight j • ((4 * Real.pi)⁻¹ •
                ∫ y in ball (0 : Vec) t, OAI.RVM.retMagDens (sj j) t x (x + y)))) =
              (E_bd + OAI.RVM.cross l B_bd) +
                ∑ j : ι, ((rvmsSpecies S).weight j * (4 * Real.pi)⁻¹) •
                  ∫ y in ball (0 : Vec) t,
                    (OAI.RVM.retElecDens (sj j) t x (x + y) +
                      OAI.RVM.cross l (OAI.RVM.retMagDens (sj j) t x (x + y))) := by
            rw [add_add_add_comm, ← Finset.sum_add_distrib]
            congr 1; apply Finset.sum_congr rfl; intro j _
            have hcr_int : OAI.RVM.cross l (∫ y in ball (0 : Vec) t, OAI.RVM.retMagDens (sj j) t x (x + y)) =
                ∫ y in ball (0 : Vec) t, OAI.RVM.cross l (OAI.RVM.retMagDens (sj j) t x (x + y)) := by
              simpa only [OAI.RVM.crossCLM_apply] using ((OAI.RVM.crossCLM l).integral_comp_comm (hib j)).symm
            have hie_j : IntegrableOn (fun y => OAI.RVM.retElecDens (sj j) t x (x + y)) (ball (0 : Vec) t) := hie j
            have hcr_ig : IntegrableOn (fun y => OAI.RVM.cross l (OAI.RVM.retMagDens (sj j) t x (x + y))) (ball (0 : Vec) t) := by
              simpa only [IntegrableOn, OAI.RVM.crossCLM_apply] using (OAI.RVM.crossCLM l).integrable_comp (hib j)
            rw [OAI.RVM.cross_smul_right, OAI.RVM.cross_smul_right, hcr_int,
              smul_smul, smul_smul, ← smul_add, ← integral_add hie_j hcr_ig]
          change k i • ((E_bd + _) + (OAI.RVM.cross l B_bd + _)) = _
          rw [hsum_combine, smul_add, Finset.smul_sum]
          congr 1; apply Finset.sum_congr rfl; intro j _
          rw [smul_smul]; congr 1; dsimp [rvmsSpecies, w]; ring
        have hbd_le : e ‖k i • (E_bd + cross l B_bd)‖ ≤ e C := by
          apply ENNReal.ofReal_le_ofReal
          have hbd_pair := (hDb t ⟨ht0, htT.le.trans hTH'⟩).2 x
          simp only [norm_iteratedFDeriv_zero] at hbd_pair
          have hl1 : ‖l‖ ≤ 1 := (OAI.RVM.norm_vel_lt_one w_rec).le
          have hcr_le : ‖cross l B_bd‖ ≤ C_bdry := by
            calc ‖OAI.RVM.cross l B_bd‖ ≤ ‖l‖ * ‖B_bd‖ := OAI.RVM.norm_cross_le l B_bd
              _ ≤ 1 * C_bdry := mul_le_mul hl1 hbd_pair.2 (norm_nonneg _) zero_le_one
              _ = C_bdry := one_mul _
          have hi_le : |k i| * (2 * C_bdry) ≤ C_dat :=
            Finset.single_le_sum (fun m _ => mul_nonneg (abs_nonneg (k m)) (by positivity)) (Finset.mem_univ i)
          rw [norm_smul, Real.norm_eq_abs]
          calc |k i| * ‖E_bd + cross l B_bd‖
            _ ≤ |k i| * (‖E_bd‖ + ‖cross l B_bd‖) :=
              mul_le_mul_of_nonneg_left (norm_add_le _ _) (abs_nonneg _)
            _ ≤ |k i| * (C_bdry + C_bdry) :=
              mul_le_mul_of_nonneg_left (add_le_add hbd_pair.1 hcr_le) (abs_nonneg _)
            _ = |k i| * (2 * C_bdry) := by ring
            _ ≤ C_dat := hi_le
            _ ≤ C := le_add_of_nonneg_left hC_energy_nn
        have hj_le (j : ι) :
            e ‖(k i * w j / (4 * Real.pi)) •
              ∫ y in ball (0 : Vec) t,
                (OAI.RVM.retElecDens (sj j) t x (x + y) +
                  OAI.RVM.cross l (OAI.RVM.retMagDens (sj j) t x (x + y)))‖ ≤
            c j * IZ_t j t + (c j * e 16) * IQ_t j t := by
          have hcr_ig : IntegrableOn (fun y => OAI.RVM.cross l (OAI.RVM.retMagDens (sj j) t x (x + y))) (ball (0 : Vec) t) := by
            simpa only [IntegrableOn, OAI.RVM.crossCLM_apply] using (OAI.RVM.crossCLM l).integrable_comp (hib j)
          have hsum_ig : IntegrableOn (fun y =>
              OAI.RVM.retElecDens (sj j) t x (x + y) +
                OAI.RVM.cross l (OAI.RVM.retMagDens (sj j) t x (x + y))) (ball (0 : Vec) t) :=
            Integrable.add (hie j) hcr_ig
          have hpol : (∫ y in ball (0 : Vec) t,
              (OAI.RVM.retElecDens (sj j) t x (x + y) +
                OAI.RVM.cross l (OAI.RVM.retMagDens (sj j) t x (x + y)))) =
              ∫ n : OAI.RVM.Sphere, ∫ u in Ioo (0 : ℝ) t, ∫ p : Vec,
                (t - u) ^ 2 • ((sj j).f (u, x - (t - u) • n.1, p) •
                  (OAI.RVM.forceTransportKernel (t - u) n.1 l p +
                    OAI.RVM.forceSourceKernel (t - u) n.1 l p
                      (fderiv ℝ OAI.RVM.velocity p
                        ((sj j).E (u, x - (t - u) • n.1) +
                          OAI.RVM.cross (OAI.RVM.velocity p) ((sj j).B (u, x - (t - u) • n.1))))))
              ∂volume ∂volume ∂OAI.RVM.surfμ := by
            rw [OAI.RVM.intg_ball_polar_flip hsum_ig]
            apply integral_congr_ae; refine ae_of_all _ fun n => ?_
            dsimp only
            rw [← OAI.RVM.integral_Ioo_reflect (fun r => r ^ 2 •
              (OAI.RVM.retElecDens (sj j) t x (x + -(r • n.1)) +
                OAI.RVM.cross l (OAI.RVM.retMagDens (sj j) t x (x + -(r • n.1))))) ht0.le]
            apply setIntegral_congr_fun measurableSet_Ioo; intro u hu
            dsimp only
            have hr : 0 < t - u := sub_pos.mpr hu.2
            have huIcc : u ∈ Icc 0 T := ⟨hu.1.le, hu.2.le.trans htT.le⟩
            have hsub_eq : x + -((t - u) • n.1) = x - (t - u) • n.1 := (sub_eq_add_neg _ _).symm
            rw [hsub_eq]
            obtain ⟨hf_c0, hf_k0⟩ := OAI.RVM.TransportPrefix.velocity_slice (htrans j) huIcc (x - (t - u) • n.1)
            have hf_c : Continuous (fun p : Vec => (sj j).f (t - (t - u), x - (t - u) • n.1, p)) := by
              simpa only [sj, OAI.RVMS.kerSlice, spSol, sub_sub_cancel] using hf_c0.continuous
            have hf_k : HasCompactSupport (fun p : Vec => (sj j).f (t - (t - u), x - (t - u) • n.1, p)) := by
              simpa only [sj, OAI.RVMS.kerSlice, spSol, sub_sub_cancel] using hf_k0
            have hslice := OAI.RVM.physical_lorentz_density_slice (sj j) t x l n hr hf_c hf_k
            simp only [sub_sub_cancel] at hslice
            rw [hslice, ← integral_smul]
          rw [hpol, norm_smul, Real.norm_eq_abs]
          dsimp only [e, c]
          rw [ENNReal.ofReal_mul (abs_nonneg _)]
          have hchain :
              ENNReal.ofReal ‖∫ n : OAI.RVM.Sphere, ∫ u in Ioo (0 : ℝ) t, ∫ p : Vec,
                (t - u) ^ 2 • ((sj j).f (u, x - (t - u) • n.1, p) •
                  (OAI.RVM.forceTransportKernel (t - u) n.1 l p +
                    OAI.RVM.forceSourceKernel (t - u) n.1 l p
                      (fderiv ℝ OAI.RVM.velocity p
                        ((sj j).E (u, x - (t - u) • n.1) +
                          OAI.RVM.cross (OAI.RVM.velocity p) ((sj j).B (u, x - (t - u) • n.1))))))
              ∂volume ∂volume ∂OAI.RVM.surfμ‖ ≤
              IZ_t j t + e 16 * IQ_t j t := by
            have hstep1 :
                ENNReal.ofReal ‖∫ n : OAI.RVM.Sphere, ∫ u in Ioo (0 : ℝ) t, ∫ p : Vec,
                  (t - u) ^ 2 • ((sj j).f (u, x - (t - u) • n.1, p) •
                    (OAI.RVM.forceTransportKernel (t - u) n.1 l p +
                      OAI.RVM.forceSourceKernel (t - u) n.1 l p
                        (fderiv ℝ OAI.RVM.velocity p
                          ((sj j).E (u, x - (t - u) • n.1) +
                            OAI.RVM.cross (OAI.RVM.velocity p) ((sj j).B (u, x - (t - u) • n.1))))))
                ∂volume ∂volume ∂OAI.RVM.surfμ‖ ≤
                ∫⁻ n : OAI.RVM.Sphere, ∫⁻ u in Ioo (0 : ℝ) t, ∫⁻ p : Vec,
                  (MZ j (((t, u), n), p) + e 16 * MQ j (((t, u), n), p))
                ∂volume ∂volume ∂OAI.RVM.surfμ := by
              refine (OAI.RVM.norm_integral_ENN_bound _).trans (lintegral_mono fun n => ?_)
              refine (OAI.RVM.norm_integral_ENN_bound _).trans (lintegral_mono_ae ?_)
              refine ae_restrict_of_forall_mem measurableSet_Ioo fun u hu => ?_
              refine (OAI.RVM.norm_integral_ENN_bound _).trans (lintegral_mono fun p => ?_)
              have hr : 0 < t - u := sub_pos.mpr hu.2
              have huIcc : u ∈ Icc 0 T := ⟨hu.1.le, hu.2.le.trans htT.le⟩
              have hpt := kernel_pointwise_split (s.f j (u, x - (t - u) • n.1, p)) (t - u) hr
                n w_rec p (k j • s.E (u, x - (t - u) • n.1)) (k j • s.B (u, x - (t - u) • n.1))
              have hcl_t : G_cl t = G i z t := by dsimp [G_cl]; rw [hclamp_eq htIcc]
              have hcl_f : f_cl j (u, (G_cl t).1 - (t - u) • n.1, p) = s.f j (u, x - (t - u) • n.1, p) := by
                dsimp [f_cl, x]; rw [hcl_t, hclamp_eq huIcc]
              have hcl_E : E_cl (u, (G_cl t).1 - (t - u) • n.1) = s.E (u, x - (t - u) • n.1) := by
                dsimp [E_cl, x]; rw [hcl_t, hclamp_eq huIcc]
              have hcl_B : B_cl (u, (G_cl t).1 - (t - u) • n.1) = s.B (u, x - (t - u) • n.1) := by
                dsimp [B_cl, x]; rw [hcl_t, hclamp_eq huIcc]
              dsimp only [MZ, MQ]
              rw [hcl_f, hcl_E, hcl_B, hcl_t]
              exact hpt
            refine hstep1.trans_eq ?_
            have hmZ_p : ∀ n u, Measurable (fun p : Vec => MZ j (((t, u), n), p)) := fun n u =>
              (hMZ_meas j).comp (measurable_const.prodMk measurable_id)
            have hmQ_p : ∀ n u, Measurable (fun p : Vec => MQ j (((t, u), n), p)) := fun n u =>
              (hMQ_meas j).comp (measurable_const.prodMk measurable_id)
            have hadd_p : ∀ n : OAI.RVM.Sphere, ∀ u : ℝ,
                (∫⁻ p : Vec, (MZ j (((t, u), n), p) + e 16 * MQ j (((t, u), n), p))) =
                  (∫⁻ p : Vec, MZ j (((t, u), n), p)) + e 16 * ∫⁻ p : Vec, MQ j (((t, u), n), p) := by
              intro n u
              rw [lintegral_add_left (hmZ_p n u), lintegral_const_mul _ (hmQ_p n u)]
            simp_rw [hadd_p]
            have hmZ_u : ∀ n, Measurable (fun u : ℝ => ∫⁻ p : Vec, MZ j (((t, u), n), p)) := fun n =>
              (hMZ_meas j).lintegral_prod_right'.comp ((measurable_const.prodMk measurable_id).prodMk measurable_const)
            have hmQ_u : ∀ n, Measurable (fun u : ℝ => ∫⁻ p : Vec, MQ j (((t, u), n), p)) := fun n =>
              (hMQ_meas j).lintegral_prod_right'.comp ((measurable_const.prodMk measurable_id).prodMk measurable_const)
            have hadd_u : ∀ n : OAI.RVM.Sphere,
                (∫⁻ u in Ioo (0 : ℝ) t, ((∫⁻ p : Vec, MZ j (((t, u), n), p)) + e 16 * ∫⁻ p : Vec, MQ j (((t, u), n), p))) =
                  (∫⁻ u in Ioo (0 : ℝ) t, ∫⁻ p : Vec, MZ j (((t, u), n), p)) +
                    e 16 * ∫⁻ u in Ioo (0 : ℝ) t, ∫⁻ p : Vec, MQ j (((t, u), n), p) := by
              intro n
              rw [lintegral_add_left (hmZ_u n), lintegral_const_mul _ (hmQ_u n)]
            simp_rw [hadd_u]
            have hmZ_n : Measurable (fun n : OAI.RVM.Sphere => ∫⁻ u in Ioo (0 : ℝ) t, ∫⁻ p : Vec, MZ j (((t, u), n), p)) := by
              have hD_meas : MeasurableSet {u : ℝ | u ∈ Ioo (0 : ℝ) t} := measurableSet_Ioo
              have hind : Measurable (fun p_un : OAI.RVM.Sphere × ℝ =>
                  (Ioo (0 : ℝ) t).indicator (fun u => ∫⁻ p : Vec, MZ j (((t, u), p_un.1), p)) p_un.2) :=
                Measurable.indicator
                  ((hMZ_meas j).lintegral_prod_right'.comp ((measurable_const.prodMk measurable_snd).prodMk measurable_fst))
                  (hD_meas.preimage measurable_snd)
              have heq : (fun n : OAI.RVM.Sphere => ∫⁻ u in Ioo (0 : ℝ) t, ∫⁻ p : Vec, MZ j (((t, u), n), p)) =
                  (fun n : OAI.RVM.Sphere => ∫⁻ u : ℝ, (Ioo (0 : ℝ) t).indicator (fun u => ∫⁻ p : Vec, MZ j (((t, u), n), p)) u) :=
                funext fun n => (lintegral_indicator measurableSet_Ioo _).symm
              rw [heq]
              exact hind.lintegral_prod_right'
            have hmQ_n : Measurable (fun n : OAI.RVM.Sphere => ∫⁻ u in Ioo (0 : ℝ) t, ∫⁻ p : Vec, MQ j (((t, u), n), p)) := by
              have hD_meas : MeasurableSet {u : ℝ | u ∈ Ioo (0 : ℝ) t} := measurableSet_Ioo
              have hind : Measurable (fun p_un : OAI.RVM.Sphere × ℝ =>
                  (Ioo (0 : ℝ) t).indicator (fun u => ∫⁻ p : Vec, MQ j (((t, u), p_un.1), p)) p_un.2) :=
                Measurable.indicator
                  ((hMQ_meas j).lintegral_prod_right'.comp ((measurable_const.prodMk measurable_snd).prodMk measurable_fst))
                  (hD_meas.preimage measurable_snd)
              have heq : (fun n : OAI.RVM.Sphere => ∫⁻ u in Ioo (0 : ℝ) t, ∫⁻ p : Vec, MQ j (((t, u), n), p)) =
                  (fun n : OAI.RVM.Sphere => ∫⁻ u : ℝ, (Ioo (0 : ℝ) t).indicator (fun u => ∫⁻ p : Vec, MQ j (((t, u), n), p)) u) :=
                funext fun n => (lintegral_indicator measurableSet_Ioo _).symm
              rw [heq]
              exact hind.lintegral_prod_right'
            rw [lintegral_add_left hmZ_n, lintegral_const_mul _ hmQ_n,
              (hMZ_cone j).1 t, (hMQ_cone j).1 t]
          calc ENNReal.ofReal |k i * w j / (4 * Real.pi)| * _
            _ ≤ ENNReal.ofReal |k i * w j / (4 * Real.pi)| * (IZ_t j t + e 16 * IQ_t j t) :=
              mul_le_mul' le_rfl hchain
            _ = _ := by rw [mul_add, mul_assoc]
        have hnorm_tot : e ‖k i • F t (G i z t)‖ ≤
            e ‖k i • (E_bd + cross l B_bd)‖ +
              ∑ j : ι, e ‖(k i * w j / (4 * Real.pi)) •
                ∫ y in ball (0 : Vec) t,
                  (OAI.RVM.retElecDens (sj j) t x (x + y) +
                    OAI.RVM.cross l (OAI.RVM.retMagDens (sj j) t x (x + y)))‖ := by
          rw [hF_rep]
          have h1 : ‖k i • (E_bd + cross l B_bd) +
              ∑ j : ι, (k i * w j / (4 * Real.pi)) •
                ∫ y in ball (0 : Vec) t,
                  (OAI.RVM.retElecDens (sj j) t x (x + y) +
                    OAI.RVM.cross l (OAI.RVM.retMagDens (sj j) t x (x + y)))‖ ≤
              ‖k i • (E_bd + cross l B_bd)‖ +
                ∑ j : ι, ‖(k i * w j / (4 * Real.pi)) •
                  ∫ y in ball (0 : Vec) t,
                    (OAI.RVM.retElecDens (sj j) t x (x + y) +
                      OAI.RVM.cross l (OAI.RVM.retMagDens (sj j) t x (x + y)))‖ :=
            (norm_add_le _ _).trans (add_le_add le_rfl (norm_sum_le _ _))
          refine (ENNReal.ofReal_le_ofReal h1).trans_eq ?_
          dsimp only [e]
          rw [ENNReal.ofReal_add (norm_nonneg _) (Finset.sum_nonneg fun _ _ => norm_nonneg _),
            ENNReal.ofReal_sum_of_nonneg (fun _ _ => norm_nonneg _)]
        calc e ‖k i • F t (G i z t)‖
          _ ≤ e C + ∑ j : ι, (c j * IZ_t j t + (c j * e 16) * IQ_t j t) :=
            hnorm_tot.trans (add_le_add hbd_le (Finset.sum_le_sum fun j _ => hj_le j))
          _ = (∑ j : ι, c j * IZ_t j t) + (∑ j : ι, (c j * e 16) * IQ_t j t) + e C := by
            rw [Finset.sum_add_distrib]; ac_rfl
      have hmZ_t (j : ι) : Measurable (fun t : ℝ => c j * IZ_t j t) :=
        measurable_const.mul (hMZ_cone j).2
      have hmQ_t (j : ι) : Measurable (fun t : ℝ => (c j * e 16) * IQ_t j t) :=
        measurable_const.mul (hMQ_cone j).2
      have hInt_Z_meas : Measurable (fun t : ℝ => ∑ j : ι, c j * IZ_t j t) :=
        Finset.measurable_sum _ fun j _ => hmZ_t j
      have hInt_Q_meas : Measurable (fun t : ℝ => ∑ j : ι, (c j * e 16) * IQ_t j t) :=
        Finset.measurable_sum _ fun j _ => hmQ_t j
      have hInt_ZQ_meas : Measurable
          (fun t : ℝ => (∑ j : ι, c j * IZ_t j t) + (∑ j : ι, (c j * e 16) * IQ_t j t)) :=
        hInt_Z_meas.add hInt_Q_meas
      have hMZ_eq_Z : (∫⁻ t in Icc a b, ∑ j : ι, c j * IZ_t j t) = Z := by
        rw [lintegral_finsetSum _ fun j _ => hmZ_t j]
        dsimp only [Z, I4]
        apply Finset.sum_congr rfl; intro j _
        rw [lintegral_const_mul _ (hMZ_cone j).2]
        congr 1
        apply setLIntegral_congr_fun measurableSet_Icc; intro t ht
        have htIcc : t ∈ Icc 0 T := hJ_sub ht
        dsimp only [IZ_t]
        apply setLIntegral_congr_fun measurableSet_Ioo; intro u hu
        have huIcc : u ∈ Icc 0 T := ⟨hu.1.le, hu.2.le.trans htIcc.2⟩
        apply lintegral_congr; intro n; apply lintegral_congr; intro p
        dsimp only [MZ, G_cl, f_cl]
        rw [hclamp_eq htIcc, hclamp_eq huIcc]
      have hMQ_eq_Q : (∫⁻ t in Icc a b, ∑ j : ι, (c j * e 16) * IQ_t j t) = Q := by
        rw [lintegral_finsetSum _ fun j _ => hmQ_t j]
        dsimp only [Q, I4]
        apply Finset.sum_congr rfl; intro j _
        rw [lintegral_const_mul _ (hMQ_cone j).2]
        congr 1
        apply setLIntegral_congr_fun measurableSet_Icc; intro t ht
        have htIcc : t ∈ Icc 0 T := hJ_sub ht
        dsimp only [IQ_t]
        apply setLIntegral_congr_fun measurableSet_Ioo; intro u hu
        have huIcc : u ∈ Icc 0 T := ⟨hu.1.le, hu.2.le.trans htIcc.2⟩
        apply lintegral_congr; intro n; apply lintegral_congr; intro p
        dsimp only [MQ, G_cl, f_cl, E_cl, B_cl, gf, B']
        rw [hclamp_eq htIcc, hclamp_eq huIcc]
      have hC_int : (∫⁻ _ in Icc a b, e C) = e (C * (b - a)) := by
        dsimp only [e]
        rw [setLIntegral_const, Real.volume_Icc, ← ENNReal.ofReal_mul hC_nn]
      calc (∫⁻ t in Icc a b, e ‖k i • F t (G i z t)‖)
        _ = ∫⁻ t in Ioo 0 T ∩ Icc a b, e ‖k i • F t (G i z t)‖ := by
          rw [← OAI.RVM.restrict_inside_finite_prefix hJ_sub]
        _ ≤ ∫⁻ t in Ioo 0 T ∩ Icc a b,
            ((∑ j : ι, c j * IZ_t j t) + (∑ j : ι, (c j * e 16) * IQ_t j t) + e C) :=
          setLIntegral_mono' (measurableSet_Ioo.inter measurableSet_Icc) hpt_bound
        _ = ∫⁻ t in Icc a b,
            ((∑ j : ι, c j * IZ_t j t) + (∑ j : ι, (c j * e 16) * IQ_t j t) + e C) := by
          rw [← OAI.RVM.restrict_inside_finite_prefix hJ_sub]
        _ = (∫⁻ t in Icc a b, ∑ j : ι, c j * IZ_t j t) +
            (∫⁻ t in Icc a b, ∑ j : ι, (c j * e 16) * IQ_t j t) +
            (∫⁻ _ in Icc a b, e C) := by
          rw [lintegral_add_left hInt_ZQ_meas, lintegral_add_left hInt_Z_meas]
        _ = Z + Q + e (C * (b - a)) := by rw [hMZ_eq_Z, hMQ_eq_Q, hC_int]
end
end OMA.H4Bridge
theorem OMA.solution : OMA.R_wp_regularity_of_solutions_of_vlasov_maxwell_equations_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.H4 :=
  OMA.H4Bridge.h4_proof
