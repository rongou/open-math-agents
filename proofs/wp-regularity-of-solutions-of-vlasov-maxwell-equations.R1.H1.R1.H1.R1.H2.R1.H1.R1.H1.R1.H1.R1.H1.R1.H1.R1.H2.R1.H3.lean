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
namespace OAI.RVM
lemma ite_eq_left {α:Sort*} {P:Prop} [Decidable P] (h:P) {a b:α}:(if P then a else b)=a:=if_pos h
lemma ite_eq_right {α:Sort*} {P:Prop} [Decidable P] (h:¬P) {a b:α}:(if P then a else b)=b:=if_neg h
lemma dite_eq_left {α:Sort*} {P:Prop} [Decidable P] (h:P) {a:P → α} {b:¬P → α}:(if hp:P then a hp else b hp)=a h:=dif_pos h
end OAI.RVM
namespace OAI.RVM
noncomputable section
open Set Filter Metric MeasureTheory ODE
open scoped ENNReal Topology ContDiff NNReal RealInnerProductSpace Pointwise
abbrev Vec:=EuclideanSpace ℝ (Fin 3)
abbrev Phase:=Vec × Vec
abbrev Particle:=ℝ × Phase → ℝ
abbrev Field:=ℝ × Vec → Vec
def q (v:Vec):ℝ:=Real.sqrt (1+‖v‖^2)
def velocity (v:Vec):Vec:=(q v)⁻¹ • v
def basis (i:Fin 3):Vec:=WithLp.toLp 2 (Pi.single i (1:ℝ))
def dot (a b:Vec):ℝ:=∑ i:Fin 3,a i*b i
def cross (a b:Vec):Vec:=WithLp.toLp 2
 ![a 1*b 2-a 2*b 1,a 2*b 0-a 0*b 2,a 0*b 1-a 1*b 0]
def spatialPartial (g:Vec → ℝ) (x:Vec) (i:Fin 3):ℝ:=fderiv ℝ g x (basis i)
def divergence (F:Vec → Vec) (x:Vec):ℝ :=
 ∑ i:Fin 3,spatialPartial (fun y=>F y i) x i
structure Datum where
 f₀:Phase → ℝ
 E_cap:ℝ
def Admissible (d:Datum):Prop:=ContDiff ℝ ∞ d.f₀ ∧ HasCompactSupport d.f₀ ∧ (∀ z,0 ≤ d.f₀ z) ∧ 0 ≤ d.E_cap
structure Solution where
 f:Particle
 E:Field
 B:Field
 E_cap:ℝ
lemma q_pos (v:Vec):0 < q v:=by
 exact Real.sqrt_pos.2 (by positivity)
lemma q_sq (v:Vec):q v^2=1+‖v‖^2:=by
 exact Real.sq_sqrt (by positivity)
lemma norm_lt_q (v:Vec):‖v‖ < q v:=by
 have hp:=q_pos v;have hs:=q_sq v;nlinarith [sq_nonneg ‖v‖,norm_nonneg v]
lemma norm_velocity_lt_one (v:Vec):‖velocity v‖ < 1:=by
 rw [velocity,norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.2 (q_pos v))];rw [← div_eq_inv_mul];exact (div_lt_one (q_pos v)).2 (norm_lt_q v)
lemma dot_comm (a b:Vec):dot a b=dot b a:=by
 simp only [dot,mul_comm]
lemma dot_sub_left (a b c:Vec):dot (a-b) c=dot a c-dot b c:=by
 simp [dot,sub_mul,Finset.sum_sub_distrib]
lemma dot_smul_left (r:ℝ) (a b:Vec):dot (r • a) b=r*dot a b:=by
 simp [dot,mul_assoc,Finset.mul_sum]
lemma dot_sub_right (a b c:Vec):dot a (b-c)=dot a b-dot a c:=by
 rw [dot_comm,dot_sub_left,dot_comm b a,dot_comm c a]
lemma dot_smul_right (r:ℝ) (a b:Vec):dot a (r • b)=r*dot a b:=by
 rw [dot_comm,dot_smul_left,dot_comm b a]
lemma dot_eq_inner (a b:Vec):dot a b=inner ℝ a b:=by
 simp [dot,EuclideanSpace.inner_eq_star_dotProduct,dotProduct,mul_comm]
lemma dot_self (a:Vec):dot a a=‖a‖^2:=by
 rw [dot_eq_inner,real_inner_self_eq_norm_sq]
lemma dot_le_norm (a b:Vec):dot a b ≤ ‖a‖*‖b‖:=by
 rw [dot_eq_inner];exact real_inner_le_norm a b
lemma cone_denom_pos (v n:Vec) (hn:‖n‖=1):0 < 1-dot n (velocity v):=by
 have h:=dot_le_norm n (velocity v);rw [hn,one_mul] at h;linarith [norm_velocity_lt_one v]
lemma velocity_self (v:Vec):dot (velocity v) (velocity v)=1-(q v)⁻¹^2:=by
 rw [velocity,dot_smul_left,dot_smul_right,dot_self];have hq:=q_sq v;have hn:=ne_of_gt (q_pos v);field_simp;nlinarith
lemma cone_angle_identity (v n:Vec) (hn:‖n‖=1):2*(1-dot n (velocity v))=‖n-velocity v‖^2+(q v)⁻¹^2:=by
 rw [norm_sub_sq_real,← dot_eq_inner,hn,← dot_self (velocity v),velocity_self];ring
lemma hasDerivAt_dot {f g:ℝ → Vec} {f' g':Vec} {s:ℝ} (hf:HasDerivAt f f' s) (hg:HasDerivAt g g' s):HasDerivAt (fun t=>dot (f t) (g t)) (dot (f s) g'+dot f' (g s)) s:=by
 simpa only [dot_eq_inner] using hf.inner ℝ hg
lemma hit_duration_bound {F:Set ℝ} {g:ℝ → ℝ} {c R:ℝ} (hc:0 < c) (hgrowth:∀ x ∈ F,∀ y ∈ F,x ≤ y → c*(y-x) ≤ g y-g x) (hrange:∀ x ∈ F,|g x| ≤ R):volume F ≤ ENNReal.ofReal (2*R/c):=by
  apply (Real.volume_le_diam F).trans;apply Metric.ediam_le_of_forall_dist_le;intro x hx y hy;have hxg:=abs_le.mp (hrange x hx);have hyg:=abs_le.mp (hrange y hy)
  rcases le_total x y with hxy | hyx
  · rw [Real.dist_eq,abs_of_nonpos (sub_nonpos.2 hxy)]
    have h:=hgrowth x hx y hy hxy;apply (le_div_iff₀ hc).2;nlinarith
  · rw [Real.dist_eq,abs_of_nonneg (sub_nonneg.2 hyx)]
    have h:=hgrowth y hy x hx hyx;apply (le_div_iff₀ hc).2;nlinarith
lemma projected_hit_duration {X Y:ℝ → Vec} {a u:ℝ → Vec} {D F:Set ℝ} {e:Vec} {c R:ℝ} (hD:Convex ℝ D) (hFD:F ⊆ D) (hc:0 < c) (hXc:ContinuousOn X D) (hYc:ContinuousOn Y D) (hX:∀ s ∈ interior D,HasDerivAt X (a s) s) (hY:∀ s ∈ interior D,HasDerivAt Y (u s) s) (hvel:∀ s ∈ interior D,c ≤ dot e (u s-a s)) (hsep:∀ s ∈ F,|dot e (Y s-X s)| ≤ R):volume F ≤ ENNReal.ofReal (2*R/c):=by
 apply hit_duration_bound hc _ hsep
 have hd:∀ s ∈ interior D,HasDerivAt (fun t=>dot e (Y t-X t))
   (dot e (u s-a s)) s:=by
  intro s hs
  simpa [dot] using hasDerivAt_dot (hasDerivAt_const s e) ((hY s hs).sub (hX s hs))
 have hcont:ContinuousOn (fun t=>dot e (Y t-X t)) D:=by
  simp only [dot_eq_inner];exact continuousOn_const.inner (hYc.sub hXc)
 intro x hx y hy hxy
 apply hD.mul_sub_le_image_sub_of_le_deriv hcont
  (fun s hs=>(hd s hs).differentiableAt.differentiableWithinAt)
  (fun s hs=>by rw [(hd s hs).deriv];exact hvel s hs) x (hFD hx) y (hFD hy) hxy
lemma hasDerivAt_particle_energy {V:ℝ → Vec} {K:Vec} {s:ℝ} (hV:HasDerivAt V K s):HasDerivAt (fun t=>q (V t)) (dot (velocity (V s)) K) s:=by
 have hp:1+‖V s‖^2 ≠ 0:=ne_of_gt (by positivity)
 have h:=((hV.norm_sq).const_add 1).sqrt hp
 convert h using 1 <;> try rfl
 rw [velocity,dot_smul_left,dot_eq_inner];dsimp [q];have hq:Real.sqrt (1+‖V s‖^2) ≠ 0:=ne_of_gt (q_pos (V s));field_simp
lemma hasDerivAt_particle_velocity {V:ℝ → Vec} {K:Vec} {s:ℝ} (hV:HasDerivAt V K s):HasDerivAt (fun t=>velocity (V t)) ((q (V s))⁻¹ • (K-dot (velocity (V s)) K • velocity (V s))) s:=by
 have hq:=hasDerivAt_particle_energy hV;have h:=(hq.inv (ne_of_gt (q_pos (V s)))).smul hV
 convert h using 1 <;> try rfl
 ext i;simp only [Pi.inv_apply,velocity,PiLp.sub_apply,PiLp.add_apply,PiLp.smul_apply,smul_eq_mul];ring
lemma contDiff_q {k:ℕ∞ω}:ContDiff ℝ k q:=by
 exact ((contDiff_const:ContDiff ℝ k (fun _:Vec=>(1:ℝ))).add
  (contDiff_id.norm_sq ℝ)).sqrt (fun v=>by positivity)
lemma contDiff_velocity {k:ℕ∞ω}:ContDiff ℝ k velocity:=by
 exact (contDiff_q.inv (fun v=>ne_of_gt (q_pos v))).smul contDiff_id
lemma contDiff_cross {k:ℕ∞ω}:ContDiff ℝ k (fun z:Vec × Vec=>cross z.1 z.2):=by
 apply contDiff_euclidean.mpr;intro i
 fin_cases i
 ·change ContDiff ℝ k (fun z:Vec × Vec=>z.1 1*z.2 2-z.1 2*z.2 1)
  fun_prop
 ·change ContDiff ℝ k (fun z:Vec × Vec=>z.1 2*z.2 0-z.1 0*z.2 2)
  fun_prop
 ·change ContDiff ℝ k (fun z:Vec × Vec=>z.1 0*z.2 1-z.1 1*z.2 0)
  fun_prop
lemma sum_basis (v:Vec):∑ i:Fin 3,v i • basis i=v:=by
 ext j;simp [basis,Pi.single_apply]
lemma clm_sum_basis (L:Vec →L[ℝ] ℝ) (v:Vec):L v=∑ i:Fin 3,v i*L (basis i):=by
 conv_lhs=>rw [← sum_basis v]
 simp only [map_sum,map_smul,smul_eq_mul]
lemma full_directional_derivative {f:Particle} {t:ℝ} {x v u K:Vec} (hf:DifferentiableAt ℝ f (t,x,v)):fderiv ℝ f (t,x,v) (1,u,K)=deriv (fun t'=>f (t',x,v)) t+(∑ i:Fin 3,u i*spatialPartial (fun y=>f (t,y,v)) x i)+(∑ i:Fin 3,K i*spatialPartial (fun v'=>f (t,x,v')) v i):=by
 let L:=fderiv ℝ f (t,x,v)
 have hT:=hf.hasFDerivAt.comp_hasDerivAt t
  ((hasDerivAt_id t).prodMk (hasDerivAt_const t (x,v)))
 have hιX:HasFDerivAt (fun y:Vec=>(t,y,v))
   ((0:Vec →L[ℝ] ℝ).prod ((ContinuousLinearMap.id ℝ Vec).prod 0)) x:=by
  exact (hasFDerivAt_const t x).prodMk ((hasFDerivAt_id x).prodMk (hasFDerivAt_const v x))
 have hιV:HasFDerivAt (fun y:Vec=>(t,x,y))
   ((0:Vec →L[ℝ] ℝ).prod ((0:Vec →L[ℝ] Vec).prod (ContinuousLinearMap.id ℝ Vec))) v:=by
  exact (hasFDerivAt_const t v).prodMk ((hasFDerivAt_const x v).prodMk (hasFDerivAt_id v))
 have hX:=hf.hasFDerivAt.comp x hιX;have hV:=hf.hasFDerivAt.comp v hιV
 have ht:deriv (fun t'=>f (t',x,v)) t=L (1,0,0):=hT.deriv
 have hx:fderiv ℝ (fun y=>f (t,y,v)) x u=L (0,u,0):=by
  have h:=congrArg (fun F:Vec →L[ℝ] ℝ=>F u) hX.fderiv
  convert h using 1 <;> rfl
 have hv:fderiv ℝ (fun v'=>f (t,x,v')) v K=L (0,0,K):=by
  have h:=congrArg (fun F:Vec →L[ℝ] ℝ=>F K) hV.fderiv
  convert h using 1 <;> rfl
 change L (1,u,K)=deriv (fun t'=>f (t',x,v)) t +
  (∑ i:Fin 3,u i*fderiv ℝ (fun y=>f (t,y,v)) x (basis i)) +
  (∑ i:Fin 3,K i*fderiv ℝ (fun v'=>f (t,x,v')) v (basis i))
 rw [← clm_sum_basis,← clm_sum_basis,ht,hx,hv];rw [← map_add,← map_add];congr 1;ext <;> simp
lemma hasDerivAt_particle_along_curve {f:Particle} {X V:ℝ → Vec} {t:ℝ} {u K:Vec} (hf:DifferentiableAt ℝ f (t,X t,V t)) (hX:HasDerivAt X u t) (hV:HasDerivAt V K t):HasDerivAt (fun s=>f (s,X s,V s)) (deriv (fun s=>f (s,X t,V t)) t+(∑ i:Fin 3,u i*spatialPartial (fun y=>f (t,y,V t)) (X t) i)+(∑ i:Fin 3,K i*spatialPartial (fun v'=>f (t,X t,v')) (V t) i)) t:=by
 have h:=hf.hasFDerivAt.comp_hasDerivAt t ((hasDerivAt_id t).prodMk (hX.prodMk hV));rw [full_directional_derivative hf] at h;exact h
lemma cross_dot_square (a b:Vec):dot (cross a b) (cross a b)=dot a a*dot b b-(dot a b)^2:=by
 simp [dot,cross,Fin.sum_univ_succ];ring
lemma norm_cross_le (a b:Vec):‖cross a b‖ ≤ ‖a‖*‖b‖:=by
 have h:=cross_dot_square a b;simp only [dot_self] at h;nlinarith [norm_nonneg (cross a b),norm_nonneg a,norm_nonneg b,mul_nonneg (norm_nonneg a) (norm_nonneg b),sq_nonneg (dot a b)]
lemma fderiv_velocity_apply (v h:Vec):fderiv ℝ velocity v h=(q v)⁻¹ • (h-dot (velocity v) h • velocity v):=by
 have hc:HasDerivAt (fun r:ℝ=>v+r • h) h 0:=by
  have hh:=(hasDerivAt_const (0:ℝ) v).add
   ((hasDerivAt_id (0:ℝ)).smul_const h)
  change HasDerivAt (fun r:ℝ=>v+r • h) (0+(1:ℝ) • h) 0 at hh
  simpa only [zero_add,one_smul] using hh
 have hv:HasFDerivAt velocity (fderiv ℝ velocity v) (v+(0:ℝ) • h):=by
  simpa only [zero_smul,add_zero] using
   (contDiff_velocity.differentiable (by simp:(1:ℕ∞ω) ≠ 0) v).hasFDerivAt
 have h₁:=hv.comp_hasDerivAt 0 hc;have h₂:=hasDerivAt_particle_velocity hc;have he:=h₁.unique h₂
 simpa using he
lemma spatialPartial_velocity (v:Vec) (i j:Fin 3):spatialPartial (fun w=>velocity w j) v i=(q v)⁻¹*((if i=j then 1 else 0)-velocity v i*velocity v j):=by
 classical
 have hv:DifferentiableAt ℝ velocity v:=contDiff_velocity.differentiable (by simp:(1:ℕ∞ω) ≠ 0) v
 have hj:=(PiLp.proj 2 (𝕜:=ℝ) (fun _:Fin 3=>ℝ) j).hasFDerivAt.comp v hv.hasFDerivAt
 have hp:=congrArg (fun L:Vec →L[ℝ] ℝ=>L (basis i)) hj.fderiv
 have h:spatialPartial (fun w=>velocity w j) v i =
   (fderiv ℝ velocity v (basis i)) j:=by
  convert hp using 1 <;> rfl
 rw [h,fderiv_velocity_apply];simp [basis,dot,eq_comm]
lemma spatialPartial_mul {f g:Vec → ℝ} {x:Vec} (hf:DifferentiableAt ℝ f x) (hg:DifferentiableAt ℝ g x) (i:Fin 3):spatialPartial (fun y=>f y*g y) x i=f x*spatialPartial g x i+g x*spatialPartial f x i:=by
 change fderiv ℝ (f*g) x (basis i)=_;rw [fderiv_mul hf hg]
 rfl
lemma spatialPartial_sub {f g:Vec → ℝ} {x:Vec} (hf:DifferentiableAt ℝ f x) (hg:DifferentiableAt ℝ g x) (i:Fin 3):spatialPartial (fun y=>f y-g y) x i=spatialPartial f x i-spatialPartial g x i:=by
 change fderiv ℝ (f-g) x (basis i)=_;rw [fderiv_sub hf hg]
 rfl
lemma divergence_magnetic_force (v B:Vec):divergence (fun w=>cross (velocity w) B) v=0:=by
 have hd (j:Fin 3):DifferentiableAt ℝ (fun w:Vec=>velocity w j) v :=
  (PiLp.proj 2 (𝕜:=ℝ) (fun _:Fin 3=>ℝ) j).differentiableAt.comp v
   (contDiff_velocity.differentiable (by simp:(1:ℕ∞ω) ≠ 0) v)
 simp only [divergence,Fin.sum_univ_succ]
 change spatialPartial (fun w=>velocity w 1*B 2-velocity w 2*B 1) v 0 +
  (spatialPartial (fun w=>velocity w 2*B 0-velocity w 0*B 2) v 1 +
  (spatialPartial (fun w=>velocity w 0*B 1-velocity w 1*B 0) v 2+0))=0
 simp only [spatialPartial_sub ((hd _).mul_const _) ((hd _).mul_const _),spatialPartial_mul (hd _) (differentiableAt_const _),spatialPartial_velocity];simp [spatialPartial];ring
lemma fderiv_q_apply (v h:Vec):fderiv ℝ q v h=dot (velocity v) h:=by
 have hc:HasDerivAt (fun r:ℝ=>v+r • h) h 0:=by
  have hh:=(hasDerivAt_const (0:ℝ) v).add
   ((hasDerivAt_id (0:ℝ)).smul_const h)
  change HasDerivAt (fun r:ℝ=>v+r • h) (0+(1:ℝ) • h) 0 at hh
  simpa only [zero_add,one_smul] using hh
 have hv:HasFDerivAt q (fderiv ℝ q v) (v+(0:ℝ) • h):=by
  simpa only [zero_smul,add_zero] using
   (contDiff_q.differentiable (by simp:(1:ℕ∞ω) ≠ 0) v).hasFDerivAt
 have h₁:=hv.comp_hasDerivAt 0 hc;have h₂:=hasDerivAt_particle_energy hc;have he:=h₁.unique h₂
 simpa using he
lemma contDiff_lorentz (E B:Vec) {k:ℕ∞ω}:ContDiff ℝ k (fun v=>E+cross (velocity v) B):=by
 exact contDiff_const.add (contDiff_cross.comp (contDiff_velocity.prodMk contDiff_const))
lemma divergence_lorentz (v E B:Vec):divergence (fun w=>E+cross (velocity w) B) v=0:=by
 have hh (i:Fin 3):spatialPartial (fun w=>(E+cross (velocity w) B) i) v i =
   spatialPartial (fun w=>cross (velocity w) B i) v i:=by
  simp only [PiLp.add_apply,spatialPartial];rw [fderiv_const_add]
 simpa only [divergence,hh] using divergence_magnetic_force v B
abbrev Sphere:=sphere (0:Vec) 1
abbrev sphereMeasure:Measure Sphere:=(volume:Measure Vec).toSphere
lemma sphere_norm (n:Sphere):‖n.1‖=1:=by
 simpa only [mem_sphere,dist_zero_right] using n.2
lemma abs_dot_le (a b:Vec):|dot a b| ≤ ‖a‖*‖b‖:=by
 rw [dot_eq_inner];exact abs_real_inner_le_norm a b
lemma norm_fderiv_q_le (v:Vec):‖fderiv ℝ q v‖ ≤ 1:=by
  apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one;intro h;rw [fderiv_q_apply,Real.norm_eq_abs,one_mul]
  calc
    _ ≤ ‖velocity v‖*‖h‖:=by simpa only [dot_eq_inner] using abs_real_inner_le_norm (velocity v) h
    _ ≤ ‖h‖:=mul_le_of_le_one_left (norm_nonneg h) (norm_velocity_lt_one v).le
lemma q_lipschitz (v w:Vec):|q w-q v| ≤ ‖w-v‖:=by
 have h:=(convex_univ:Convex ℝ (univ:Set Vec)).norm_image_sub_le_of_norm_fderiv_le
  (fun x _=>contDiff_q.differentiable (by simp:(1:ℕ∞ω) ≠ 0) x)
  (fun x _=>norm_fderiv_q_le x) (mem_univ v) (mem_univ w)
 simpa only [Real.norm_eq_abs,one_mul] using h
lemma norm_relativistic_projection_le (u h:Vec) (hu:‖u‖ ≤ 1):‖h-dot u h • u‖ ≤ ‖h‖:=by
 have hsq:‖h-dot u h • u‖^2=‖h‖^2-2*(dot u h)^2+(dot u h)^2*‖u‖^2:=by
  rw [norm_sub_sq_real,norm_smul,Real.norm_eq_abs,mul_pow,sq_abs,← dot_eq_inner,dot_smul_right,dot_comm h u];ring
 have hu2:‖u‖^2 ≤ 1:=by nlinarith [norm_nonneg u]
 have hh:=mul_le_mul_of_nonneg_left hu2 (sq_nonneg (dot u h));nlinarith [norm_nonneg (h-dot u h • u),norm_nonneg h,sq_nonneg (dot u h)]
lemma norm_fderiv_velocity_le (v:Vec):‖fderiv ℝ velocity v‖ ≤ (q v)⁻¹:=by
 apply ContinuousLinearMap.opNorm_le_bound _ (inv_nonneg.mpr (q_pos v).le);intro h;rw [fderiv_velocity_apply,norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr (q_pos v))];exact mul_le_mul_of_nonneg_left (norm_relativistic_projection_le _ _ (norm_velocity_lt_one v).le) (inv_nonneg.mpr (q_pos v).le)
lemma velocity_local_lipschitz (v w:Vec) (hvw:‖w-v‖ ≤ q v/2):‖velocity w-velocity v‖ ≤ (2/q v)*‖w-v‖:=by
  apply (convex_closedBall v (q v/2)).norm_image_sub_le_of_norm_fderiv_le
    (fun x _=>contDiff_velocity.differentiable (by simp:(1:ℕ∞ω) ≠ 0) x)
    (fun x hx=>?_) (mem_closedBall_self (div_nonneg (q_pos v).le (by norm_num)))
    (by simpa only [mem_closedBall,dist_eq_norm] using hvw)
  have hb:q v/2 ≤ q x:=by
    have h:=q_lipschitz x v;rw [norm_sub_rev] at h;have hx':‖x-v‖ ≤ q v/2:=hx;have hh:=(le_abs_self (q v-q x)).trans h;linarith
  calc
    _ ≤ (q x)⁻¹:=norm_fderiv_velocity_le x
    _ ≤ (q v/2)⁻¹:=inv_anti₀ (half_pos (q_pos v)) hb
    _ = 2/q v:=by field_simp
lemma continuous_barrier {f:ℝ → ℝ} {a b R C:ℝ} (_hab:a ≤ b) (hf:ContinuousOn f (Icc a b)) (ha:f a < R) (hCR:C < R) (hstop:∀ t ∈ Icc a b,(∀ u ∈ Icc a t,f u ≤ R) → f t ≤ C):∀ t ∈ Icc a b,f t ≤ C:=by
 have hlt:∀ t ∈ Icc a b,f t < R:=by
  intro t ht
  by_contra ht'
  have hRt:R ≤ f t:=le_of_not_gt ht';obtain ⟨x,hx,hfx⟩:=intermediate_value_Icc ht.1 (hf.mono (Icc_subset_Icc_right ht.2)) ⟨ha.le,hRt⟩
  let S:Set ℝ:=Icc a b ∩ f ⁻¹' {R}
  have hS:IsCompact S:=isCompact_Icc.of_isClosed_subset
   (hf.preimage_isClosed_of_isClosed isClosed_Icc isClosed_singleton) inter_subset_left
  obtain ⟨m,hm,hmin⟩:=hS.exists_isMinOn ⟨x,⟨⟨hx.1,hx.2.trans ht.2⟩,hfx⟩⟩ continuousOn_id
  have hall:∀ u ∈ Icc a m,f u ≤ R:=by
   intro u hu
   by_contra hu'
   have hRu:R < f u:=lt_of_not_ge hu';obtain ⟨y,hy,hey⟩:=intermediate_value_Icc hu.1 (hf.mono (Icc_subset_Icc_right (hu.2.trans hm.1.2))) ⟨ha.le,hRu.le⟩;have hyS:y ∈ S:=⟨⟨hy.1,hy.2.trans (hu.2.trans hm.1.2)⟩,hey⟩;have hmu:m ≤ u:=(hmin hyS).trans hy.2;have he:u=m:=le_antisymm hu.2 hmu;have hfm:f m=R:=hm.2;rw [he,hfm] at hRu;exact (lt_irrefl _ hRu)
  have hb:=hstop m hm.1 hall;have hfm:f m=R:=hm.2;rw [hfm] at hb;exact (not_le_of_gt hCR) hb
 intro t ht
 exact hstop t ht (fun u hu=>(hlt u ⟨hu.1,hu.2.trans ht.2⟩).le)
lemma momentum_stopping {V:ℝ → Vec} {a b ε:ℝ} (hab:a ≤ b) (hV:ContinuousOn V (Icc a b)) (hε:ε < q (V a)/2) (hb:∀ t ∈ Icc a b,(∀ u ∈ Icc a t,q (V a)/2 ≤ q (V u) ∧ q (V u) ≤ 2*q (V a)) → ‖V t-V a‖ ≤ ε):∀ t ∈ Icc a b,‖V t-V a‖ ≤ ε ∧ q (V a)/2 ≤ q (V t) ∧ q (V t) ≤ 2*q (V a):=by
 have hband (u:ℝ) (hu:‖V u-V a‖ ≤ q (V a)/2) :
   q (V a)/2 ≤ q (V u) ∧ q (V u) ≤ 2*q (V a):=by
  have h:=(q_lipschitz (V a) (V u)).trans hu;rw [abs_le] at h;constructor <;> linarith [q_pos (V a)]
 have hbound:=continuous_barrier hab ((hV.sub continuousOn_const).norm)
  (by simpa only [Pi.sub_apply,sub_self,norm_zero] using (half_pos (q_pos (V a)))) hε
  (fun t ht hu=>hb t ht (fun u hu'=>hband u (hu u hu')))
 intro t ht;exact ⟨hbound t ht,hband t ((hbound t ht).trans hε.le)⟩
lemma one_le_q (v:Vec):1 ≤ q v:=by
 have:=q_sq v;have:=q_pos v;nlinarith [sq_nonneg ‖v‖]
def IncrementBootstrap (V:ℝ → Vec) (T M A P L:ℝ):Prop:=∀ (n:ℕ) (a b:ℝ),0 ≤ a → a ≤ b → b ≤ T →
  (∀ t ∈ Icc a b,(2:ℝ)^n/8 ≤ q (V t) ∧ q (V t) ≤ 8*(2:ℝ)^n) →
  ‖V b-V a‖ ≤ M*P*Real.sqrt (b-a)+A*(b-a)*(P^2*L/(2:ℝ)^n)
lemma IncrementBootstrap.stopped_forward {V:ℝ → Vec} {T M A P L a b ε:ℝ} (H:IncrementBootstrap V T M A P L) (ha:0 ≤ a) (hab:a ≤ b) (hb:b ≤ T) (hV:ContinuousOn V (Icc a b)) (hM:0 ≤ M) (hA:0 ≤ A) (hP:0 ≤ P) (hL:0 ≤ L) (hε:ε < q (V a)/2) (hstep:M*P*Real.sqrt (b-a)+2*A*(b-a)*P^2*L/q (V a) ≤ ε):∀ t ∈ Icc a b,‖V t-V a‖ ≤ ε ∧ q (V a)/2 ≤ q (V t) ∧ q (V t) ≤ 2*q (V a):=by
  obtain ⟨n,hnlo,hnhi⟩:=exists_nat_pow_near (one_le_q (V a)) (by norm_num:(1:ℝ)<2)
  have hn:0 < (2:ℝ)^n:=by positivity
  have hq:q (V a) ≤ 2*(2:ℝ)^n:=by
    rw [pow_succ] at hnhi;nlinarith
  apply momentum_stopping hab hV hε;intro t ht htband;have hta:=ht.1;have htb:=ht.2;have hqa:=q_pos (V a)
  have hband:∀ u ∈ Icc a t,(2:ℝ)^n/8 ≤ q (V u) ∧ q (V u) ≤ 8*(2:ℝ)^n:=by
    intro u hu;have hu':=htband u hu;constructor <;> nlinarith
  have Ht:=H n a t ha ht.1 (ht.2.trans hb) hband
  have hrat:1/(2:ℝ)^n ≤ 2/q (V a):=by
    apply (div_le_div_iff₀ hn (q_pos (V a))).mpr;nlinarith
  have hfirst:M*P*Real.sqrt (t-a) ≤ M*P*Real.sqrt (b-a) :=
    mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (by linarith)) (mul_nonneg hM hP)
  have hsecond:A*(t-a)*(P^2*L/(2:ℝ)^n) ≤ 2*A*(b-a)*P^2*L/q (V a):=by
    calc
      _ = (A*(t-a)*P^2*L)*(1/(2:ℝ)^n):=by ring
      _ ≤ (A*(t-a)*P^2*L)*(2/q (V a)) :=
        mul_le_mul_of_nonneg_left hrat (by positivity)
      _ ≤ (A*(b-a)*P^2*L)*(2/q (V a)):=by
        apply mul_le_mul_of_nonneg_right _ (by positivity)
        exact mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (by linarith) hA) (sq_nonneg P)) hL
      _ = _:=by ring
  exact (Ht.trans (add_le_add hfirst hsecond)).trans hstep
lemma IncrementBootstrap.velocity_stopped_forward {V:ℝ → Vec} {T M A P L a b ε:ℝ} (H:IncrementBootstrap V T M A P L) (ha:0 ≤ a) (hab:a ≤ b) (hb:b ≤ T) (hV:ContinuousOn V (Icc a b)) (hM:0 ≤ M) (hA:0 ≤ A) (hP:0 ≤ P) (hL:0 ≤ L) (hε:ε < q (V a)/2) (hstep:M*P*Real.sqrt (b-a)+2*A*(b-a)*P^2*L/q (V a) ≤ ε):∀ t ∈ Icc a b,‖V t-V a‖ ≤ ε ∧ ‖velocity (V t)-velocity (V a)‖ ≤ 2*ε/q (V a) ∧ q (V a)/2 ≤ q (V t) ∧ q (V t) ≤ 2*q (V a):=by
  intro t ht;have hqa:=q_pos (V a);have hs:=H.stopped_forward ha hab hb hV hM hA hP hL hε hstep t ht;refine ⟨hs.1,?_,hs.2⟩
  calc
    _ ≤ (2/q (V a))*‖V t-V a‖:=velocity_local_lipschitz _ _ (hs.1.trans hε.le)
    _ ≤ (2/q (V a))*ε:=mul_le_mul_of_nonneg_left hs.1 (by positivity)
    _ = _:=by ring
lemma IncrementBootstrap.reflect {V:ℝ → Vec} {T M A P L:ℝ} (H:IncrementBootstrap V T M A P L):IncrementBootstrap (fun t=>V (T-t)) T M A P L:=by
 intro n a b ha hab hb hband
 have h:=H n (T-b) (T-a) (by linarith) (by linarith) (by linarith)
  (by
   intro t ht
   have hh:=hband (T-t) ⟨by linarith [ht.2],by linarith [ht.1]⟩
   simpa only [sub_sub_cancel] using hh)
 have he:T-(T-a)=a:=by ring
 have he':T-(T-b)=b:=by ring
 have hd:(T-a)-(T-b)=b-a:=by ring
 simpa only [he,he',hd,norm_sub_rev] using h
lemma IncrementBootstrap.velocity_stopped_backward {V:ℝ → Vec} {T M A P L a b ε:ℝ} (H:IncrementBootstrap V T M A P L) (ha:0 ≤ a) (hab:a ≤ b) (hb:b ≤ T) (hV:ContinuousOn V (Icc a b)) (hM:0 ≤ M) (hA:0 ≤ A) (hP:0 ≤ P) (hL:0 ≤ L) (hε:ε < q (V b)/2) (hstep:M*P*Real.sqrt (b-a)+2*A*(b-a)*P^2*L/q (V b) ≤ ε):∀ t ∈ Icc a b,‖V t-V b‖ ≤ ε ∧ ‖velocity (V t)-velocity (V b)‖ ≤ 2*ε/q (V b) ∧ q (V b)/2 ≤ q (V t) ∧ q (V t) ≤ 2*q (V b):=by
 have he:T-(T-b)=b:=by ring
 have hd:(T-a)-(T-b)=b-a:=by ring
 have hcont:ContinuousOn (fun t=>V (T-t)) (Icc (T-b) (T-a)):=hV.comp (continuous_const.sub continuous_id).continuousOn
   (fun t ht=>⟨by linarith [ht.2],by linarith [ht.1]⟩)
 have hh:=H.reflect.velocity_stopped_forward (a:=T-b) (b:=T-a)
  (by linarith) (by linarith) (by linarith) hcont hM hA hP hL
  (by simpa only [he] using hε) (by simpa only [he,hd] using hstep)
 intro t ht
 have hht:=hh (T-t) ⟨by linarith [ht.2],by linarith [ht.1]⟩
 have het:T-(T-t)=t:=by ring
 simpa only [he,het] using hht
lemma stopping_modulus_mono {M A P L q l l':ℝ} (hM:0≤M) (hA:0≤A) (hP:0≤P) (hL:0≤L) (hq:0≤q) (hll:l≤l'):M*P*Real.sqrt l+2*A*l*P^2*L/q ≤ M*P*Real.sqrt l'+2*A*l'*P^2*L/q:=by
  apply add_le_add
  · exact mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hll) (mul_nonneg hM hP)
  · apply div_le_div_of_nonneg_right _ hq
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hll (by positivity))
        (sq_nonneg P)) hL
lemma IncrementBootstrap.velocity_stopped_about {V:ℝ → Vec} {T M A P L a b r ε:ℝ} (H:IncrementBootstrap V T M A P L) (ha:0 ≤ a) (hb:b ≤ T) (hr:r ∈ Icc a b) (hV:ContinuousOn V (Icc a b)) (hM:0 ≤ M) (hA:0 ≤ A) (hP:0 ≤ P) (hL:0 ≤ L) (hε:ε < q (V r)/2) (hstep:M*P*Real.sqrt (b-a)+2*A*(b-a)*P^2*L/q (V r) ≤ ε):∀ t ∈ Icc a b,‖V t-V r‖ ≤ ε ∧ ‖velocity (V t)-velocity (V r)‖ ≤ 2*ε/q (V r) ∧ q (V r)/2 ≤ q (V t) ∧ q (V t) ≤ 2*q (V r):=by
 intro t ht
 by_cases htr:r≤t
 ·apply H.velocity_stopped_forward (ha.trans hr.1) hr.2 hb (hV.mono (Icc_subset_Icc hr.1 le_rfl)) hM hA hP hL hε
   ((stopping_modulus_mono hM hA hP hL (q_pos (V r)).le (by linarith [hr.1])).trans hstep)
   t ⟨htr,ht.2⟩
 ·apply H.velocity_stopped_backward ha hr.1 (hr.2.trans hb) (hV.mono (Icc_subset_Icc le_rfl hr.2)) hM hA hP hL hε
   ((stopping_modulus_mono hM hA hP hL (q_pos (V r)).le (by linarith [hr.2])).trans hstep)
   t ⟨ht.1,le_of_not_ge htr⟩
end
end OAI.RVM
namespace OAI
noncomputable section
open MeasureTheory Set Filter Metric
open scoped ContDiff Topology RealInnerProductSpace Pointwise NNReal
namespace RVM
variable {E:Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
lemma taylor_bound_lipschitz_derivative {f:E → E} {s:Set E} {L:ℝ≥0} (hs:Convex ℝ s) (hf:∀ x ∈ s,DifferentiableAt ℝ f x) (hL:LipschitzOnWith L (fderiv ℝ f) s) {x y:E} (hx:x ∈ s) (hy:y ∈ s):‖f y-f x-fderiv ℝ f x (y-x)‖ ≤ L*‖y-x‖^2:=by
 have hsub:segment ℝ x y ⊆ s:=hs.segment_subset hx hy
 have hseg (z:E) (hz:z ∈ segment ℝ x y):‖z-x‖ ≤ ‖y-x‖:=by
  simpa only [Metric.mem_closedBall,dist_eq_norm] using ((convex_closedBall x ‖y-x‖).segment_subset (by simp:x ∈ Metric.closedBall x ‖y-x‖)
   (by simp [dist_eq_norm]:y ∈ Metric.closedBall x ‖y-x‖)) hz
 have h:=(convex_segment x y).norm_image_sub_le_of_norm_fderiv_le'
  (fun z hz=>hf z (hsub hz))
  (fun z hz=>(hL.norm_sub_le (hsub hz) hx).trans
   (mul_le_mul_of_nonneg_left (hseg z hz) L.2))
  (left_mem_segment ℝ x y) (right_mem_segment ℝ x y)
 simpa [pow_two,mul_assoc] using h
lemma variational_remainder_bound {f:ℝ → E → E} {x y:ℝ → E} {A D:ℝ → E →L[ℝ] E} {a b K ε:ℝ} {v:E} (hx:ContinuousOn x (Icc a b)) (hy:ContinuousOn y (Icc a b)) (hA:ContinuousOn A (Icc a b)) (hxd:∀ t ∈ Ico a b,HasDerivWithinAt x (f t (x t)) (Ici t) t) (hyd:∀ t ∈ Ico a b,HasDerivWithinAt y (f t (y t)) (Ici t) t) (hAd:∀ t ∈ Ico a b,HasDerivWithinAt A ((D t).comp (A t)) (Ici t) t) (hinit:y a-x a=A a v) (hK:∀ t ∈ Ico a b,‖D t‖ ≤ K) (hε:∀ t ∈ Ico a b,‖f t (y t)-f t (x t)-D t (y t-x t)‖ ≤ ε):∀ t ∈ Icc a b,‖y t-x t-A t v‖ ≤ gronwallBound 0 K ε (t-a):=by
  have hd:∀ t ∈ Ico a b,HasDerivWithinAt
      (fun s=>y s-x s-A s v)
      (f t (y t)-f t (x t)-D t (A t v)) (Ici t) t:=by
    intro t ht
    convert! ((hyd t ht).sub (hxd t ht)).sub ((hAd t ht).clm_apply (hasDerivWithinAt_const t (Ici t) v)) using 1;simp
  apply norm_le_gronwallBound_of_norm_deriv_right_le (δ:=0) ((hy.sub hx).sub (hA.clm_apply continuousOn_const)) hd
  · change ‖y a-x a-A a v‖ ≤ 0
    rw [hinit,sub_self,norm_zero]
  · intro t ht
    have heq:f t (y t)-f t (x t)-D t (A t v) =
        D t (y t-x t-A t v)+(f t (y t)-f t (x t)-D t (y t-x t)):=by
      simp only [map_sub]
      abel
    rw [heq]
    calc
      _ ≤ ‖D t (y t-x t-A t v)‖+‖f t (y t)-f t (x t)-D t (y t-x t)‖:=norm_add_le _ _
      _ ≤ K*‖y t-x t-A t v‖+ε:=add_le_add (((D t).le_opNorm _).trans (mul_le_mul_of_nonneg_right (hK t ht) (norm_nonneg _))) (hε t ht)
lemma hasFDerivAt_of_quadratic_bound {g:E → E} {x:E} {A:E →L[ℝ] E} {C:ℝ} (_hC:0 ≤ C) (h:∀ᶠ y in 𝓝 x,‖g y-g x-A (y-x)‖ ≤ C*‖y-x‖^2):HasFDerivAt g A x:=by
  rw [hasFDerivAt_iff_tendsto]
  apply squeeze_zero' (g:=fun y=>C*‖y-x‖) (Eventually.of_forall (fun y=>mul_nonneg (inv_nonneg.mpr (norm_nonneg _))
    (norm_nonneg _))) ?_ ?_
  · filter_upwards [h] with y hy
    calc
      ‖y-x‖⁻¹*‖g y-g x-A (y-x)‖ ≤ ‖y-x‖⁻¹*(C*‖y-x‖^2):=mul_le_mul_of_nonneg_left hy (inv_nonneg.mpr (norm_nonneg _))
      _ ≤ C*‖y-x‖:=by
        by_cases heq:y=x
        · simp [heq]
        · have hh:‖y-x‖ ≠ 0:=norm_ne_zero_iff.mpr (sub_ne_zero.mpr heq)
          exact le_of_eq (by field_simp)
  · have ht:Tendsto (fun y:E=>C*‖y-x‖) (𝓝 x) (𝓝 (C*‖x-x‖)):=by
      exact (continuous_const.mul (continuous_id.sub continuous_const).norm).tendsto x
    simpa using ht
end RVM
open Set MeasureTheory Metric ODE
open scoped Topology NNReal
namespace RVM
lemma picard_flow_with_range {E:Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] {f:ℝ → E → E} {tmin tmax:ℝ} {t₀:Icc tmin tmax} {x₀:E} {a r L K:ℝ≥0} (hf:IsPicardLindelof f t₀ x₀ a r L K):∃ α:E → ℝ → E,(∀ x ∈ closedBall x₀ r,α x t₀=x ∧ (∀ t ∈ Icc tmin tmax,HasDerivWithinAt (α x) (f t (α x t)) (Icc tmin tmax) t) ∧ ∀ t,α x t ∈ closedBall x₀ a) ∧ ∃ L':ℝ≥0,∀ t ∈ Icc tmin tmax,LipschitzOnWith L' (α · t) (closedBall x₀ r):=by
 classical
 have (x) (hx:x ∈ closedBall x₀ r):=FunSpace.exists_isFixedPt_next hf hx
 choose α hα using this
 set α':=fun (x:E) ↦ if hx:x ∈ closedBall x₀ r then
  α x hx |>.compProj else 0 with hα'
 refine ⟨α',fun x hx ↦ ⟨?_,fun t ht ↦ ?_,fun t=>?_⟩,?_⟩
 ·rw [hα']
  beta_reduce
  rw [dite_eq_left hx,FunSpace.compProj_val,← hα,FunSpace.next_apply₀]
 ·rw [hα']
  beta_reduce
  rw [dite_eq_left hx,FunSpace.compProj_apply]
  apply hasDerivWithinAt_picard_Icc t₀.2 hf.continuousOn_uncurry
   (α x hx |>.continuous_compProj.continuousOn)
   (fun _ ht' ↦ α x hx |>.compProj_mem_closedBall hf.mul_max_le)
   x ht |>.congr_of_mem _ ht
  intro t' ht'
  nth_rw 1 [← hα]
  rw [FunSpace.compProj_of_mem ht',FunSpace.next_apply]
 ·simp only [hα',dite_eq_left hx]
  exact (α x hx).compProj_mem_closedBall hf.mul_max_le
 ·obtain ⟨L',h⟩:=FunSpace.exists_forall_closedBall_funSpace_dist_le_mul hf
  refine ⟨L',fun t ht ↦ LipschitzOnWith.of_dist_le_mul fun x hx y hy ↦ ?_⟩
  simp_rw [hα']
  rw [dite_eq_left hx,dite_eq_left hy,FunSpace.compProj_apply,FunSpace.compProj_apply,← FunSpace.toContinuousMap_apply_eq_apply,← FunSpace.toContinuousMap_apply_eq_apply];have:Nonempty (Icc tmin tmax):=⟨t₀⟩;apply ContinuousMap.dist_le_iff_of_nonempty.mp;exact h x y hx hy (α x hx) (α y hy) (hα x hx) (hα y hy)
variable {E:Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
 [FiniteDimensional ℝ E]
end RVM
end
end OAI
namespace OAI
noncomputable section
section
open MeasureTheory Set Filter Metric ODE
open scoped ContDiff Topology RealInnerProductSpace Pointwise NNReal
namespace RVM
variable {E:Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
 [FiniteDimensional ℝ E]
end RVM
open Set MeasureTheory
namespace RVM
def determinantMultilinear (ι:Type*) [Fintype ι] [DecidableEq ι] :
  ContinuousMultilinearMap ℝ (fun _:ι=>ι → ℝ) ℝ where
 toMultilinearMap:=Matrix.detRowAlternating.toMultilinearMap
 cont:=continuous_id.matrix_det
lemma determinant_derivative {ι:Type*} [Fintype ι] [DecidableEq ι] {A:ℝ → Matrix ι ι ℝ} {A':Matrix ι ι ℝ} {t:ℝ} (hA:HasDerivAt A A' t):HasDerivAt (fun s=>(A s).det) (∑ i,((A t).updateRow i (A' i)).det) t:=by
 have h:=((determinantMultilinear ι).hasFDerivAt (A t)).comp_hasDerivAt t hA
 have hd:((determinantMultilinear ι).linearDeriv (A t)) A' =
   ∑ i,((A t).updateRow i (A' i)).det:=by
  erw [ContinuousMultilinearMap.linearDeriv_apply]
  rfl
 rw [hd] at h;exact h
lemma determinant_row_mul_derivative {ι:Type*} [Fintype ι] [DecidableEq ι] (A C:Matrix ι ι ℝ):(∑ i,(A.updateRow i ((C*A) i)).det)=C.trace*A.det:=by
 have hrow (i:ι):(C*A) i=∑ j,C i j • A j:=by
  ext k;simp [Matrix.mul_apply,Finset.sum_apply]
 simp_rw [hrow,Matrix.det_updateRow_sum,smul_eq_mul]
 rw [← Finset.sum_mul]
 rfl
lemma determinant_variational_derivative {ι:Type*} [Fintype ι] [DecidableEq ι] {A:ℝ → Matrix ι ι ℝ} {C:Matrix ι ι ℝ} {t:ℝ} (hA:HasDerivAt A (C*A t) t):HasDerivAt (fun s=>(A s).det) (C.trace*(A t).det) t:=by
 simpa only [determinant_row_mul_derivative] using determinant_derivative hA
lemma determinant_eq_one_of_trace_zero {ι:Type*} [Fintype ι] [DecidableEq ι] {A C:ℝ → Matrix ι ι ℝ} {a b:ℝ} (hab:a ≤ b) (hA:ContinuousOn A (Icc a b)) (hinit:A a=1) (hder:∀ t ∈ Ioo a b,HasDerivAt A (C t*A t) t) (htrace:∀ t ∈ Ioo a b,(C t).trace=0):∀ t ∈ Icc a b,(A t).det=1:=by
  have hcont:ContinuousOn (fun t=>(A t).det) (Icc a b):=continuous_id.matrix_det.comp_continuousOn hA
  have hz:∀ t ∈ Ioo a b,HasDerivAt (fun s=>(A s).det) 0 t:=by
    intro t ht
    simpa [htrace t ht] using determinant_variational_derivative (hder t ht)
  rcases hab.eq_or_lt with heq | hlt
  · subst b
    intro t ht;have:t=a:=le_antisymm ht.2 ht.1;simp [this,hinit]
  obtain ⟨c,hc⟩:=isOpen_Ioo.exists_is_const_of_deriv_eq_zero (convex_Ioo a b).isPreconnected
    (fun x hx=>(hz x hx).differentiableAt.differentiableWithinAt)
    (fun x hx=>(hz x hx).deriv)
  have heq:EqOn (fun t=>(A t).det) (fun _=>c) (Icc a b):=by
    rw [← closure_Ioo hlt.ne] at hcont ⊢;exact Set.EqOn.of_subset_closure hc hcont continuousOn_const subset_closure Subset.rfl
  have ha:=heq (left_mem_Icc.mpr hab)
  have hc1:c=1:=by simpa [hinit] using ha.symm
  intro t ht;exact (heq ht).trans hc1
end RVM
end
open MeasureTheory Set Filter Metric ODE
open scoped ContDiff Topology RealInnerProductSpace Pointwise NNReal
namespace RVM
variable {E:Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E]
def endomorphismMatrix {ι:Type*} [Fintype ι] [DecidableEq ι] (b:Module.Basis ι ℝ E):(E →L[ℝ] E) →L[ℝ] Matrix ι ι ℝ:=((LinearMap.toMatrix b b).toLinearMap.comp (ContinuousLinearMap.coeLM ℝ)).toContinuousLinearMap
lemma endomorphismMatrix_apply {ι:Type*} [Fintype ι] [DecidableEq ι] (b:Module.Basis ι ℝ E) (A:E →L[ℝ] E):endomorphismMatrix b A=LinearMap.toMatrix b b A.toLinearMap:=rfl
lemma endomorphismMatrix_comp {ι:Type*} [Fintype ι] [DecidableEq ι] (b:Module.Basis ι ℝ E) (A C:E →L[ℝ] E):endomorphismMatrix b (C.comp A)=endomorphismMatrix b C*endomorphismMatrix b A:=by
 exact LinearMap.toMatrix_comp b b b _ _
lemma hasDerivAt_endomorphismMatrix {ι:Type*} [Fintype ι] [DecidableEq ι] (b:Module.Basis ι ℝ E) {A:ℝ → E →L[ℝ] E} {D:E →L[ℝ] E} {t:ℝ} (hA:HasDerivAt A D t):HasDerivAt (fun s=>endomorphismMatrix b (A s)) (endomorphismMatrix b D) t:=by
 apply hasDerivAt_pi.mpr;intro i;apply hasDerivAt_pi.mpr;intro j
 have hd:HasDerivAt (fun s=>A s (b j)) (D (b j)) t:=by
  simpa using hA.clm_apply (hasDerivAt_const t (b j))
 have hh:=(b.coord i).toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt t hd
 simpa only [Function.comp_def,endomorphismMatrix_apply,LinearMap.toMatrix_apply,LinearMap.coe_toContinuousLinearMap',Module.Basis.coord_apply,ContinuousLinearMap.coe_coe] using hh
lemma determinant_clm_eq_one_of_trace_zero {A C:ℝ → E →L[ℝ] E} {a b:ℝ} (hab:a ≤ b) (hA:ContinuousOn A (Icc a b)) (hinit:A a=ContinuousLinearMap.id ℝ E) (hder:∀ t ∈ Ioo a b,HasDerivAt A ((C t).comp (A t)) t) (htrace:∀ t ∈ Ioo a b,LinearMap.trace ℝ E (C t).toLinearMap=0):∀ t ∈ Icc a b,(A t).det=1:=by
 let e:=Module.finBasis ℝ E
 have h:=determinant_eq_one_of_trace_zero hab
  ((endomorphismMatrix e).continuous.comp_continuousOn hA)
  (show endomorphismMatrix e (A a)=1 by
   rw [hinit,endomorphismMatrix_apply];exact LinearMap.toMatrix_id _)
  (A:=fun t=>endomorphismMatrix e (A t))
  (C:=fun t=>endomorphismMatrix e (C t))
  (fun t ht=>by
   have hh:=hasDerivAt_endomorphismMatrix e (hder t ht)
   simpa only [endomorphismMatrix_comp] using hh)
  (fun t ht=>by
   rw [endomorphismMatrix_apply,← LinearMap.trace_eq_matrix_trace ℝ e];exact htrace t ht)
 simpa only [endomorphismMatrix_apply,LinearMap.det_toMatrix] using h
end RVM
end
end OAI
namespace OAI.RVM
noncomputable section
open Set Filter Metric MeasureTheory ODE
open scoped ENNReal Topology ContDiff NNReal RealInnerProductSpace Pointwise
lemma trace_prod_diagonal {E F:Type*} [AddCommGroup E] [Module ℝ E] [AddCommGroup F] [Module ℝ F] [FiniteDimensional ℝ E] [FiniteDimensional ℝ F] (L:(E × F) →ₗ[ℝ] E × F):LinearMap.trace ℝ (E × F) L=LinearMap.trace ℝ E ((LinearMap.fst ℝ E F).comp (L.comp (LinearMap.inl ℝ E F)))+LinearMap.trace ℝ F ((LinearMap.snd ℝ E F).comp (L.comp (LinearMap.inr ℝ E F))):=by
  have heq:L=(LinearMap.inl ℝ E F).comp ((LinearMap.fst ℝ E F).comp L) +
      (LinearMap.inr ℝ E F).comp ((LinearMap.snd ℝ E F).comp L):=by
    ext z <;> simp
  calc
    _ = LinearMap.trace ℝ (E × F) ((LinearMap.inl ℝ E F).comp ((LinearMap.fst ℝ E F).comp L)) +
        LinearMap.trace ℝ (E × F) ((LinearMap.inr ℝ E F).comp ((LinearMap.snd ℝ E F).comp L)):=by
      conv_lhs=>rw [heq,map_add]
    _ = _:=congrArg₂ (·+·)
      (LinearMap.trace_comp_comm' (LinearMap.inl ℝ E F) ((LinearMap.fst ℝ E F).comp L)).symm
      (LinearMap.trace_comp_comm' (LinearMap.inr ℝ E F) ((LinearMap.snd ℝ E F).comp L)).symm
lemma trace_fderiv_eq_divergence {F:Vec → Vec} {x:Vec} (hF:DifferentiableAt ℝ F x):LinearMap.trace ℝ Vec (fderiv ℝ F x).toLinearMap=divergence F x:=by
 rw [LinearMap.trace_eq_matrix_trace ℝ (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis];unfold Matrix.trace divergence spatialPartial;apply Finset.sum_congr rfl;intro i _
 have hd:=(PiLp.proj 2 (𝕜:=ℝ) (fun _:Fin 3=>ℝ) i).hasFDerivAt.comp x hF.hasFDerivAt
 have hd':fderiv ℝ (fun y=>F y i) x=(PiLp.proj 2 (𝕜:=ℝ) (fun _:Fin 3=>ℝ) i).comp (fderiv ℝ F x):=hd.fderiv
 rw [hd'];simp only [Matrix.diag_apply,LinearMap.toMatrix_apply,OrthonormalBasis.coe_toBasis_repr_apply,OrthonormalBasis.coe_toBasis,EuclideanSpace.basisFun_repr,EuclideanSpace.basisFun_apply,ContinuousLinearMap.comp_apply,ContinuousLinearMap.coe_coe,PiLp.proj_apply]
 rfl
def lorentzPhase (E B:Vec → Vec) (z:Phase):Phase:=(velocity z.2,E z.1+cross (velocity z.2) (B z.1))
lemma trace_lorentzPhase {E B:Vec → Vec} (hE:Differentiable ℝ E) (hB:Differentiable ℝ B) (z:Phase):LinearMap.trace ℝ Phase (fderiv ℝ (lorentzPhase E B) z).toLinearMap=0:=by
 have hF:DifferentiableAt ℝ (lorentzPhase E B) z:=by
  exact (contDiff_velocity.differentiable (by simp:(1:ℕ∞ω) ≠ 0) z.2 |>.comp z differentiableAt_snd).prodMk
   (((hE z.1).comp z differentiableAt_fst).add
    ((contDiff_cross.differentiable (by simp:(1:ℕ∞ω) ≠ 0) _).comp z
     ((contDiff_velocity.differentiable (by simp:(1:ℕ∞ω) ≠ 0) z.2 |>.comp z differentiableAt_snd).prodMk
      ((hB z.1).comp z differentiableAt_fst))))
 let D:=fderiv ℝ (lorentzPhase E B) z
 have hleft:(LinearMap.fst ℝ Vec Vec).comp (D.toLinearMap.comp (LinearMap.inl ℝ Vec Vec))=0:=by
  have hd:=hF.hasFDerivAt.fst.comp (f:=fun x:Vec=>(x,z.2)) z.1
   ((hasFDerivAt_id z.1).prodMk (hasFDerivAt_const z.2 z.1))
  have hc:HasFDerivAt (fun _:Vec=>velocity z.2) (0:Vec →L[ℝ] Vec) z.1:=hasFDerivAt_const _ _
  have hh:=hd.unique hc;exact congrArg ContinuousLinearMap.toLinearMap hh
 have hright:(LinearMap.snd ℝ Vec Vec).comp (D.toLinearMap.comp (LinearMap.inr ℝ Vec Vec)) =
   (fderiv ℝ (fun v=>E z.1+cross (velocity v) (B z.1)) z.2).toLinearMap:=by
  have hd:=hF.hasFDerivAt.snd.comp (f:=fun v:Vec=>(z.1,v)) z.2
   ((hasFDerivAt_const z.1 z.2).prodMk (hasFDerivAt_id z.2))
  exact congrArg ContinuousLinearMap.toLinearMap hd.fderiv.symm
 rw [trace_prod_diagonal,hleft,hright,map_zero,zero_add,trace_fderiv_eq_divergence ((contDiff_lorentz (E z.1) (B z.1)).differentiable
   (by simp:(1:ℕ∞ω) ≠ 0) z.2)]
 exact divergence_lorentz z.2 (E z.1) (B z.1)
lemma exists_bounded_ode_on_Icc {H:Type*} [NormedAddCommGroup H] [NormedSpace ℝ H] [FiniteDimensional ℝ H] {f:ℝ × H → H} {a b t₀ L:ℝ} (hab:a ≤ b) (ht₀:t₀ ∈ Icc a b) (hL:0 ≤ L) (hf:ContDiffOn ℝ 1 f (Icc a b ×ˢ (univ:Set H))) (hb:∀ t ∈ Icc a b,∀ z,‖f (t,z)‖ ≤ L) (z₀:H):∃ α:ℝ → H,α t₀=z₀ ∧ ∀ t ∈ Icc a b,HasDerivWithinAt α (f (t,α t)) (Icc a b) t:=by
  let R:ℝ≥0:=⟨L*(b-a),mul_nonneg hL (sub_nonneg.mpr hab)⟩
  have hsub:Icc a b ×ˢ closedBall z₀ (R:ℝ) ⊆ Icc a b ×ˢ (univ:Set H):=prod_mono_right (subset_univ _)
  obtain ⟨K,hK⟩:=(hf.mono hsub).exists_lipschitzOnWith (by norm_num)
    ((convex_Icc a b).prod (convex_closedBall z₀ (R:ℝ)))
    (isCompact_Icc.prod (isCompact_closedBall z₀ (R:ℝ)))
  have hpic:IsPicardLindelof (fun t z=>f (t,z)) ⟨t₀,ht₀⟩ z₀ R 0 ⟨L,hL⟩ K:=by
    refine ⟨?_,?_,?_,?_⟩
    · intro t ht
      apply LipschitzOnWith.of_dist_le_mul;intro z hz w hw
      simpa using hK.dist_le_mul (t,z) (show (t,z) ∈ Icc a b ×ˢ closedBall z₀ (R:ℝ) from ⟨ht,hz⟩)
        (t,w) (show (t,w) ∈ Icc a b ×ˢ closedBall z₀ (R:ℝ) from ⟨ht,hw⟩)
    · intro z _
      exact hf.continuousOn.comp (continuousOn_id.prodMk continuousOn_const)
        (fun t ht=>⟨ht,mem_univ z⟩)
    · intro t ht z _
      exact hb t ht z
    · change L*max (b-t₀) (t₀-a) ≤ (R:ℝ)-0
      simp only [sub_zero]
      exact mul_le_mul_of_nonneg_left (max_le (by linarith [ht₀.1]) (by linarith [ht₀.2])) hL
  exact hpic.exists_eq_forall_mem_Icc_hasDerivWithinAt₀
def cutLorentz (E B:Field) (χ:Vec → ℝ) (p:ℝ × Phase):Phase:=(velocity p.2.2,χ p.2.1 • (E (p.1,p.2.1)+cross (velocity p.2.2) (B (p.1,p.2.1))))
end
end OAI.RVM
namespace OAI
noncomputable section
open MeasureTheory Set Filter Metric ODE
open scoped Topology ContDiff RealInnerProductSpace Pointwise NNReal
namespace RVM
end RVM
open Set MeasureTheory Filter
open scoped Topology ContDiff
namespace RVM
section TimeFlow
variable {E:Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
 [FiniteDimensional ℝ E]
lemma det_time_triangular (L:(ℝ × E) →ₗ[ℝ] (ℝ × E)) (hL:(LinearMap.fst ℝ ℝ E).comp L=LinearMap.fst ℝ ℝ E):L.det=((LinearMap.snd ℝ ℝ E).comp (L.comp (LinearMap.inr ℝ ℝ E))).det:=by
  classical
  let b:=Module.Basis.singleton Unit ℝ
  let c:=Module.finBasis ℝ E
  let C:=(LinearMap.snd ℝ ℝ E).comp (L.comp (LinearMap.inl ℝ ℝ E))
  let D:=(LinearMap.snd ℝ ℝ E).comp (L.comp (LinearMap.inr ℝ ℝ E))
  have hf (z:ℝ × E):(L z).1=z.1:=LinearMap.congr_fun hL z
  have hm:LinearMap.toMatrix (b.prod c) (b.prod c) L =
      Matrix.fromBlocks 1 0 (LinearMap.toMatrix b c C) (LinearMap.toMatrix c c D):=by
    ext (i | i) (j | j)
    · simp [LinearMap.toMatrix,b,hf]
    · simp [LinearMap.toMatrix,b,hf]
    · simp [LinearMap.toMatrix,C]
    · simp [LinearMap.toMatrix,D]
  rw [← LinearMap.det_toMatrix (b.prod c),hm,Matrix.det_fromBlocks_zero₁₂,Matrix.det_one,one_mul,LinearMap.det_toMatrix]
end TimeFlow
def lorentzField (E B:Field) (z:ℝ × Phase):Phase :=
 lorentzPhase (fun x=>E (z.1,x)) (fun x=>B (z.1,x)) z.2
end RVM
end
end OAI
namespace OAI
noncomputable section
open MeasureTheory Set Filter Metric ODE
open scoped Topology ContDiff RealInnerProductSpace Pointwise NNReal
namespace RVM
variable {E:Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
 [FiniteDimensional ℝ E]
lemma exists_bounded_picard_flow {f:ℝ × E → E} {T L:ℝ} (hT:0 ≤ T) (hL:0 ≤ L) (hf:ContDiffOn ℝ 1 f (Icc 0 T ×ˢ (univ:Set E))) (hb:∀ t ∈ Icc 0 T,∀ z,‖f (t,z)‖ ≤ L) (x₀:E):∃ α:E → ℝ → E,∃ K:ℝ≥0,(∀ x ∈ closedBall x₀ (1/2:ℝ),α x 0=x ∧ ∀ t ∈ Icc 0 T,HasDerivWithinAt (α x) (f (t,α x t)) (Icc 0 T) t) ∧ ∀ t ∈ Icc 0 T,LipschitzOnWith K (α · t) (closedBall x₀ (1/2:ℝ)):=by
  let R:ℝ≥0:=⟨L*T+1/2,by positivity⟩
  have hsub:Icc 0 T ×ˢ closedBall x₀ (R:ℝ) ⊆ Icc 0 T ×ˢ (univ:Set E):=prod_mono_right (subset_univ _)
  obtain ⟨K,hK⟩:=(hf.mono hsub).exists_lipschitzOnWith (by norm_num)
    ((convex_Icc 0 T).prod (convex_closedBall x₀ (R:ℝ)))
    (isCompact_Icc.prod (isCompact_closedBall x₀ (R:ℝ)))
  have hpic:IsPicardLindelof (fun t z=>f (t,z)) ⟨0,⟨le_rfl,hT⟩⟩
      x₀ R (1/2) ⟨L,hL⟩ K:=by
    refine ⟨?_,?_,?_,?_⟩
    · intro t ht
      apply LipschitzOnWith.of_dist_le_mul;intro z hz w hw
      simpa using hK.dist_le_mul (t,z) (show (t,z) ∈ Icc 0 T ×ˢ closedBall x₀ (R:ℝ) from ⟨ht,hz⟩)
        (t,w) (show (t,w) ∈ Icc 0 T ×ˢ closedBall x₀ (R:ℝ) from ⟨ht,hw⟩)
    · intro z _
      exact hf.continuousOn.comp (continuousOn_id.prodMk continuousOn_const)
        (fun t ht=>⟨ht,mem_univ z⟩)
    · intro t ht z _
      exact hb t ht z
    · change L*max (T-0) (0-0) ≤ (R:ℝ)-(1/2:ℝ≥0)
      simp only [NNReal.coe_div,NNReal.coe_one,NNReal.coe_ofNat,sub_zero,max_eq_left hT];change L*T ≤ L*T+1/2-1/2;linarith
  obtain ⟨α,hα,K',hK'⟩:=picard_flow_with_range hpic;refine ⟨α,K',?_,?_⟩
  · intro x hx
    exact ⟨(hα x (by simpa using hx)).1,(hα x (by simpa using hx)).2.1⟩
  · simpa using hK'
end RVM
end
end OAI
namespace OAI
noncomputable section
namespace RVM
open MeasureTheory Set Filter Metric ODE
open scoped Topology ContDiff RealInnerProductSpace Pointwise NNReal
section WithinFlow
variable {E:Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
def spaceDerivative (f:ℝ × E → E) (z:ℝ × E):E →L[ℝ] E :=
 fderiv ℝ (fun x=>f (z.1,x)) z.2
lemma hasFDerivAt_time_slice {f:ℝ × E → E} {T:ℝ} (hf:ContDiffOn ℝ 1 f (Icc 0 T ×ˢ (univ:Set E))) {t:ℝ} (ht:t ∈ Icc 0 T) (x:E):HasFDerivAt (fun y=>f (t,y)) ((fderivWithin ℝ f (Icc 0 T ×ˢ (univ:Set E)) (t,x)).comp (ContinuousLinearMap.inr ℝ ℝ E)) x:=by
 have hh:=(hf.differentiableOn (by norm_num) (t,x) ⟨ht,mem_univ x⟩).hasFDerivWithinAt
 exact hh.comp_hasFDerivAt x ((hasFDerivAt_const t x).prodMk (hasFDerivAt_id x))
  (Filter.Eventually.of_forall (fun _=>⟨ht,mem_univ _⟩))
lemma contDiffOn_spaceDerivative {f:ℝ × E → E} {T:ℝ} (hT:0 < T) (hf:ContDiffOn ℝ 2 f (Icc 0 T ×ˢ (univ:Set E))):ContDiffOn ℝ 1 (spaceDerivative f) (Icc 0 T ×ˢ (univ:Set E)):=by
 have hu:UniqueDiffOn ℝ (Icc 0 T ×ˢ (univ:Set E)):=(uniqueDiffOn_Icc hT).prod uniqueDiffOn_univ
 have hh:=(hf.fderivWithin hu (m:=1) (by norm_num)).clm_comp
  (contDiffOn_const (c:=ContinuousLinearMap.inr ℝ ℝ E))
 apply hh.congr;intro z hz
 exact (hasFDerivAt_time_slice (hf.of_le (by norm_num)) hz.1 z.2).fderiv
def withinVariationalField (f:ℝ × E → E) (χ:(E →L[ℝ] E) → ℝ) (z:ℝ × (E × (E →L[ℝ] E))):E × (E →L[ℝ] E):=(f (z.1,z.2.1),χ z.2.2 • (spaceDerivative f (z.1,z.2.1)).comp z.2.2)
lemma contDiffOn_withinVariationalField {f:ℝ × E → E} {χ:(E →L[ℝ] E) → ℝ} {T:ℝ} (hT:0 < T) (hf:ContDiffOn ℝ 2 f (Icc 0 T ×ˢ (univ:Set E))) (hχ:ContDiff ℝ 1 χ):ContDiffOn ℝ 1 (withinVariationalField f χ) (Icc 0 T ×ˢ (univ:Set (E × (E →L[ℝ] E)))):=by
 have hp:ContDiff ℝ 1 (fun z:ℝ × (E × (E →L[ℝ] E))=>(z.1,z.2.1)):=contDiff_fst.prodMk (contDiff_fst.comp contDiff_snd)
 have hm:MapsTo (fun z:ℝ × (E × (E →L[ℝ] E))=>(z.1,z.2.1))
   (Icc 0 T ×ˢ (univ:Set (E × (E →L[ℝ] E)))) (Icc 0 T ×ˢ (univ:Set E)) :=
  fun _ h=>⟨h.1,mem_univ _⟩
 exact ((hf.of_le (by norm_num)).comp hp.contDiffOn hm).prodMk
  (((hχ.comp (contDiff_snd.comp contDiff_snd)).contDiffOn).smul (((contDiffOn_spaceDerivative hT hf).comp hp.contDiffOn hm).clm_comp (contDiff_snd.comp contDiff_snd).contDiffOn))
omit [NormedSpace ℝ E] in
lemma continuousOn_time_label_of_lipschitz {F:Type*} [PseudoMetricSpace F] {α:E → ℝ → F} {J:Set ℝ} {S:Set E} {L:ℝ≥0} (hc:∀ x ∈ S,ContinuousOn (α x) J) (hl:∀ t ∈ J,LipschitzOnWith L (α · t) S):ContinuousOn (fun z:ℝ × E=>α z.2 z.1) (J ×ˢ S):=by
 intro z hz;rw [Metric.continuousWithinAt_iff];intro ε hε
 obtain ⟨δ,hδ,htime⟩:=Metric.continuousWithinAt_iff.mp (hc z.2 hz.2 z.1 hz.1) (ε/2) (by positivity)
 refine ⟨min δ (ε/(2*((L:ℝ)+1))),lt_min hδ (by positivity),?_⟩
 intro y hy hdist
 have hd₁:dist y.1 z.1 < δ :=
  (le_max_left _ _).trans_lt ((show max (dist y.1 z.1) (dist y.2 z.2) < _ from hdist).trans_le (min_le_left _ _))
 have hd₂:dist y.2 z.2 < ε/(2*((L:ℝ)+1)) :=
  (le_max_right _ _).trans_lt ((show max (dist y.1 z.1) (dist y.2 z.2) < _ from hdist).trans_le (min_le_right _ _))
 have hx:(L:ℝ)*dist y.2 z.2 < ε/2:=by
  have hh:=(lt_div_iff₀ (show 0 < 2*((L:ℝ)+1) by positivity)).mp hd₂
  nlinarith [dist_nonneg (x:=y.2) (y:=z.2)]
 exact (dist_triangle _ (α z.2 y.1) _).trans_lt (add_lt_add_of_le_of_lt ((hl y.1 hy.1).dist_le_mul y.2 hy.2 z.2 hz.2)
   (htime hy.1 hd₁) |>.trans_le (by linarith))
lemma hasStrictFDerivAt_time_flow {f:ℝ × E → E} {α:E → ℝ → E} {A:E → ℝ → (E →L[ℝ] E)} {T r:ℝ} {x₀ x:E} {t:ℝ} (hf:ContinuousOn f (Icc 0 T ×ˢ (univ:Set E))) (hαc:ContinuousOn (fun z:ℝ × E=>α z.2 z.1) (Icc 0 T ×ˢ ball x₀ r)) (hAc:ContinuousOn (fun z:ℝ × E=>A z.2 z.1) (Icc 0 T ×ˢ ball x₀ r)) (hαd:∀ y ∈ ball x₀ r,∀ s ∈ Icc 0 T,HasDerivWithinAt (α y) (f (s,α y s)) (Icc 0 T) s) (hAd:∀ s ∈ Icc 0 T,∀ y ∈ ball x₀ r,HasFDerivAt (α · s) (A y s) y) (ht:t ∈ Ioo 0 T) (hx:x ∈ ball x₀ r):HasStrictFDerivAt (fun z:ℝ × E=>α z.2 z.1) ((ContinuousLinearMap.toSpanSingleton ℝ (f (t,α x t))).coprod (A x t)) (t,x):=by
 have hn:Icc 0 T ×ˢ ball x₀ r ∈ 𝓝 (t,x):=prod_mem_nhds (Icc_mem_nhds ht.1 ht.2) (isOpen_ball.mem_nhds hx);have hni:Ioo 0 T ×ˢ ball x₀ r ∈ 𝓝 (t,x):=(isOpen_Ioo.prod isOpen_ball).mem_nhds ⟨ht,hx⟩
 have hfc:ContinuousAt (fun z:ℝ × E=>f (z.1,α z.2 z.1)) (t,x):=by
  apply (hf.comp (continuousOn_fst.prodMk hαc) (fun z hz=>⟨hz.1,mem_univ _⟩)).continuousAt hn
 apply hasStrictFDerivAt_uncurry_coprod (f:=fun s y=>α y s) (u:=(t,x))
  (f₁:=fun s y=>ContinuousLinearMap.toSpanSingleton ℝ (f (s,α y s)))
  (f₂:=fun s y=>A y s)
 ·filter_upwards [hni] with z hz
  exact ((hαd z.2 hz.2 z.1 (Ioo_subset_Icc_self hz.1)).hasDerivAt (Icc_mem_nhds hz.1.1 hz.1.2)).hasFDerivAt
 ·filter_upwards [hn] with z hz
  exact hAd z.1 hz.1 z.2 hz.2
 ·exact (ContinuousLinearMap.toSpanSingletonCLE (𝕜:=ℝ) (E:=E)).continuous.continuousAt.comp hfc
 ·exact hAc.continuousAt hn
variable [FiniteDimensional ℝ E]
lemma withinVariationalField_bounded {f:ℝ × E → E} {T L K:ℝ} (hL:0 ≤ L) (hK:0 ≤ K) (hb:∀ t ∈ Icc 0 T,∀ x,‖f (t,x)‖ ≤ L) (hd:∀ t ∈ Icc 0 T,∀ x,‖spaceDerivative f (t,x)‖ ≤ K) (χ:ContDiffBump (0:E →L[ℝ] E)) {t:ℝ} (ht:t ∈ Icc 0 T) (z:E × (E →L[ℝ] E)):‖withinVariationalField f χ (t,z)‖ ≤ max L (K*χ.rOut):=by
  change max ‖f (t,z.1)‖ ‖χ z.2 • (spaceDerivative f (t,z.1)).comp z.2‖ ≤ _;refine max_le ((hb t ht _).trans (le_max_left _ _)) ?_
  by_cases hz:χ z.2=0
  · simp only [hz,zero_smul,norm_zero]
    exact hL.trans (le_max_left _ _)
  have hnorm:‖z.2‖ ≤ χ.rOut:=by
    have hh:z.2 ∈ Metric.ball 0 χ.rOut:=by rwa [← χ.support_eq]
    exact (show ‖z.2‖ < χ.rOut by simpa only [Metric.mem_ball,dist_zero_right] using hh).le
  calc
    _ = χ z.2*‖(spaceDerivative f (t,z.1)).comp z.2‖:=by rw [norm_smul,Real.norm_of_nonneg χ.nonneg]
    _ ≤ ‖(spaceDerivative f (t,z.1)).comp z.2‖:=mul_le_of_le_one_left (norm_nonneg _) χ.le_one
    _ ≤ ‖spaceDerivative f (t,z.1)‖*‖z.2‖:=ContinuousLinearMap.opNorm_comp_le _ _
    _ ≤ K*χ.rOut:=mul_le_mul (hd t ht _) hnorm (norm_nonneg _) hK
    _ ≤ _:=le_max_right _ _
lemma exists_within_variational_flow {f:ℝ × E → E} {T L K:ℝ} (hT:0 < T) (hL:0 ≤ L) (hK:0 ≤ K) (hf:ContDiffOn ℝ 2 f (Icc 0 T ×ˢ (univ:Set E))) (hb:∀ t ∈ Icc 0 T,∀ x,‖f (t,x)‖ ≤ L) (hd:∀ t ∈ Icc 0 T,∀ x,‖spaceDerivative f (t,x)‖ ≤ K) (x₀:E):∃ α:E → ℝ → E,∃ A:E → ℝ → (E →L[ℝ] E),∃ L':ℝ≥0,(∀ x ∈ closedBall x₀ (1/2:ℝ),α x 0=x ∧ A x 0=ContinuousLinearMap.id ℝ E ∧ (∀ t ∈ Icc 0 T,HasDerivWithinAt (α x) (f (t,α x t)) (Icc 0 T) t) ∧ (∀ t ∈ Icc 0 T,HasDerivWithinAt (A x) ((spaceDerivative f (t,α x t)).comp (A x t)) (Icc 0 T) t) ∧ ∀ t ∈ Icc 0 T,α x t ∈ closedBall x₀ (L*T+1/2)) ∧ ∀ t ∈ Icc 0 T,LipschitzOnWith L' (α · t) (closedBall x₀ (1/2:ℝ)) ∧ LipschitzOnWith L' (A · t) (closedBall x₀ (1/2:ℝ)):=by
  let χ:ContDiffBump (0:E →L[ℝ] E) :=
    ⟨Real.exp (K*T)+1,Real.exp (K*T)+2,by positivity,by linarith⟩
  let M:=max L (K*χ.rOut)
  let z₀:E × (E →L[ℝ] E):=(x₀,ContinuousLinearMap.id ℝ E)
  obtain ⟨β,L',hβ,hLip⟩:=exists_bounded_picard_flow hT.le (hL.trans (le_max_left L (K*χ.rOut))) (contDiffOn_withinVariationalField hT hf χ.contDiff)
    (fun _ ht z=>withinVariationalField_bounded hL hK hb hd χ ht z) z₀
  let α:E → ℝ → E:=fun x t=>(β (x,ContinuousLinearMap.id ℝ E) t).1
  let A:E → ℝ → (E →L[ℝ] E):=fun x t=>(β (x,ContinuousLinearMap.id ℝ E) t).2
  have hmem {x:E} (hx:x ∈ closedBall x₀ (1/2:ℝ)) :
      (x,ContinuousLinearMap.id ℝ E) ∈ closedBall z₀ (1/2:ℝ):=by
    simpa only [z₀,Metric.mem_closedBall,Prod.dist_eq,dist_self,max_eq_left (dist_nonneg:0 ≤ dist x x₀)] using hx
  have hα₀ {x:E} (hx:x ∈ closedBall x₀ (1/2:ℝ)):α x 0=x:=congrArg Prod.fst (hβ _ (hmem hx)).1;have hA₀ {x:E} (hx:x ∈ closedBall x₀ (1/2:ℝ)):A x 0=ContinuousLinearMap.id ℝ E:=congrArg Prod.snd (hβ _ (hmem hx)).1
  have hαd {x:E} (hx:x ∈ closedBall x₀ (1/2:ℝ)) {t:ℝ} (ht:t ∈ Icc 0 T) :
      HasDerivWithinAt (α x) (f (t,α x t)) (Icc 0 T) t :=
    ((hβ _ (hmem hx)).2 t ht).fst
  have hAd {x:E} (hx:x ∈ closedBall x₀ (1/2:ℝ)) {t:ℝ} (ht:t ∈ Icc 0 T) :
      HasDerivWithinAt (A x) (χ (A x t) • (spaceDerivative f (t,α x t)).comp (A x t)) (Icc 0 T) t :=
    ((hβ _ (hmem hx)).2 t ht).snd
  have hAbound {x:E} (hx:x ∈ closedBall x₀ (1/2:ℝ)) {t:ℝ} (ht:t ∈ Icc 0 T) :
      ‖A x t‖ ≤ Real.exp (K*T):=by
    have hh:=norm_le_gronwallBound_of_norm_deriv_right_le
      (HasDerivWithinAt.continuousOn (fun t ht=>hAd hx ht))
      (fun t ht=>(hAd hx (Ico_subset_Icc_self ht)).mono_of_mem_nhdsWithin (Icc_mem_nhdsGE_of_mem ht))
      (δ:=1) (K:=K) (ε:=0)
      (by rw [hA₀ hx];exact ContinuousLinearMap.norm_id_le)
      (fun t ht=>by
        rw [norm_smul,Real.norm_of_nonneg χ.nonneg,add_zero]
        calc
          _ ≤ ‖(spaceDerivative f (t,α x t)).comp (A x t)‖:=mul_le_of_le_one_left (norm_nonneg _) χ.le_one
          _ ≤ ‖spaceDerivative f (t,α x t)‖*‖A x t‖:=ContinuousLinearMap.opNorm_comp_le _ _
          _ ≤ K*‖A x t‖:=mul_le_mul_of_nonneg_right (hd t (Ico_subset_Icc_self ht) _) (norm_nonneg _)) t ht
    rw [gronwallBound_ε0,one_mul,sub_zero] at hh;exact hh.trans (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left ht.2 hK))
  have hone {x:E} (hx:x ∈ closedBall x₀ (1/2:ℝ)) {t:ℝ} (ht:t ∈ Icc 0 T) :
      χ (A x t)=1:=by
    apply χ.one_of_mem_closedBall;simp only [Metric.mem_closedBall,dist_zero_right]
    exact (hAbound hx ht).trans (by dsimp [χ];linarith)
  refine ⟨α,A,L',?_,?_⟩
  · intro x hx
    refine ⟨hα₀ hx,hA₀ hx,(fun _ ht=>hαd hx ht),?_,?_⟩
    · intro t ht
      simpa only [hone hx ht,one_smul] using hAd hx ht
    · intro t ht
      have hl:LipschitzOnWith ⟨L,hL⟩ (α x) (Icc 0 T):=(convex_Icc 0 T).lipschitzOnWith_of_nnnorm_hasDerivWithin_le
          (fun s hs=>hαd hx hs) (fun s _=>by exact_mod_cast hb s (by assumption) (α x s))
      have hh:=hl.dist_le_mul t ht 0 (show 0 ∈ Icc 0 T from ⟨le_rfl,hT.le⟩)
      rw [hα₀ hx,Real.dist_eq,sub_zero,abs_of_nonneg ht.1] at hh;change dist (α x t) x₀ ≤ L*T+1/2;exact (dist_triangle _ x _).trans (add_le_add (hh.trans (mul_le_mul_of_nonneg_left ht.2 hL)) hx)
  · intro t ht
    constructor
    · apply LipschitzOnWith.of_dist_le_mul
      intro x hx y hy
      exact (le_max_left _ _).trans (by
        simpa [Prod.dist_eq] using (hLip t ht).dist_le_mul _ (hmem hx) _ (hmem hy))
    · apply LipschitzOnWith.of_dist_le_mul
      intro x hx y hy
      exact (le_max_right _ _).trans (by
        simpa [Prod.dist_eq] using (hLip t ht).dist_le_mul _ (hmem hx) _ (hmem hy))
lemma hasFDerivAt_within_variational_flow {f:ℝ × E → E} {x₀:E} {r R T:ℝ} (hT:0 < T) (hf:ContDiffOn ℝ 2 f (Icc 0 T ×ˢ (univ:Set E))) {α:E → ℝ → E} {A:E → ℝ → (E →L[ℝ] E)} {L:ℝ≥0} (hsol:∀ x ∈ closedBall x₀ r,α x 0=x ∧ A x 0=ContinuousLinearMap.id ℝ E ∧ (∀ t ∈ Icc 0 T,HasDerivWithinAt (α x) (f (t,α x t)) (Icc 0 T) t) ∧ (∀ t ∈ Icc 0 T,HasDerivWithinAt (A x) ((spaceDerivative f (t,α x t)).comp (A x t)) (Icc 0 T) t) ∧ ∀ t ∈ Icc 0 T,α x t ∈ closedBall x₀ R) (hLip:∀ t ∈ Icc 0 T,LipschitzOnWith L (α · t) (closedBall x₀ r)) {x:E} (hx:x ∈ ball x₀ r) {t:ℝ} (ht:t ∈ Icc 0 T):HasFDerivAt (fun y=>α y t) (A x t) x:=by
  have hx':=ball_subset_closedBall hx;have hdf:=contDiffOn_spaceDerivative hT hf;have hsub:Icc 0 T ×ˢ closedBall x₀ R ⊆ Icc 0 T ×ˢ (univ:Set E):=prod_mono Subset.rfl (subset_univ _)
  obtain ⟨LD,hLD⟩:=(hdf.mono hsub).exists_lipschitzOnWith (by norm_num)
    ((convex_Icc 0 T).prod (convex_closedBall x₀ R)) (isCompact_Icc.prod (isCompact_closedBall x₀ R))
  obtain ⟨M,hM⟩:=(isCompact_Icc.prod (isCompact_closedBall x₀ R)).bddAbove_image (hdf.continuousOn.mono hsub).norm
  have hLDslice (s:ℝ) (hs:s ∈ Icc 0 T) :
      LipschitzOnWith LD (spaceDerivative f ∘ (fun x=>(s,x))) (closedBall x₀ R):=by
    apply LipschitzOnWith.of_dist_le_mul;intro x hx y hy
    simpa only [Function.comp_apply,Prod.dist_eq,dist_self,max_eq_right (dist_nonneg:0 ≤ dist x y)] using hLD.dist_le_mul (s,x) ⟨hs,hx⟩ (s,y) ⟨hs,hy⟩
  let K:=max 1 M
  have hK:0 < K:=lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  let C:ℝ:=((LD:ℝ)*(L:ℝ)^2)/K*(Real.exp (K*t)-1)
  have hC:0 ≤ C:=by
    dsimp [C];exact mul_nonneg (div_nonneg (mul_nonneg LD.2 (sq_nonneg _)) hK.le) (sub_nonneg.mpr (Real.one_le_exp_iff.mpr (mul_nonneg hK.le ht.1)))
  apply hasFDerivAt_of_quadratic_bound hC
  filter_upwards [closedBall_mem_nhds_of_mem hx] with y hy
  have hxs:=hsol x hx';have hys:=hsol y hy
  have hdα (z:E) (hz:z ∈ closedBall x₀ r) (s:ℝ) (hs:s ∈ Ico 0 T) :
      HasDerivWithinAt (α z) (f (s,α z s)) (Ici s) s :=
    ((hsol z hz).2.2.1 s (Ico_subset_Icc_self hs)).mono_of_mem_nhdsWithin (Icc_mem_nhdsGE_of_mem hs)
  have hdA (s:ℝ) (hs:s ∈ Ico 0 T) :
      HasDerivWithinAt (A x) ((spaceDerivative f (s,α x s)).comp (A x s)) (Ici s) s :=
    (hxs.2.2.2.1 s (Ico_subset_Icc_self hs)).mono_of_mem_nhdsWithin (Icc_mem_nhdsGE_of_mem hs)
  have hb:=variational_remainder_bound (f:=fun t x=>f (t,x))
    (D:=fun s=>spaceDerivative f (s,α x s))
    (HasDerivWithinAt.continuousOn hxs.2.2.1)
    (HasDerivWithinAt.continuousOn hys.2.2.1)
    (HasDerivWithinAt.continuousOn hxs.2.2.2.1)
    (hdα x hx') (hdα y hy) hdA
    (v:=y-x) (K:=K) (ε:=(LD:ℝ)*(L:ℝ)^2*‖y-x‖^2)
    (by simp [hxs.1,hys.1,hxs.2.1])
    (fun s hs=>(hM ⟨(s,α x s),⟨Ico_subset_Icc_self hs,hxs.2.2.2.2 s (Ico_subset_Icc_self hs)⟩,rfl⟩).trans (le_max_right _ _))
    (fun s hs=>?_)
  · have hb':=hb t ht
    apply hb'.trans_eq;rw [gronwallBound_of_K_ne_0 hK.ne'];dsimp [C]
    ring_nf
  · have hTaylor:=taylor_bound_lipschitz_derivative
      (convex_closedBall x₀ R)
      (fun z _=>(hasFDerivAt_time_slice (hf.of_le (by norm_num)) (Ico_subset_Icc_self hs) z).differentiableAt)
      (hLDslice s (Ico_subset_Icc_self hs)) (hxs.2.2.2.2 s (Ico_subset_Icc_self hs)) (hys.2.2.2.2 s (Ico_subset_Icc_self hs))
    apply hTaylor.trans;have hn:=(hLip s (Ico_subset_Icc_self hs)).norm_sub_le hy hx'
    have hsq:‖α y s-α x s‖^2 ≤ ((L:ℝ)*‖y-x‖)^2 :=
      sq_le_sq₀ (norm_nonneg _) (mul_nonneg L.2 (norm_nonneg _)) |>.mpr hn
    calc
      _ ≤ (LD:ℝ)*((L:ℝ)*‖y-x‖)^2:=mul_le_mul_of_nonneg_left hsq LD.2
      _ = _:=by ring
lemma flow_injOn_of_within_ode {f:ℝ × E → E} {x₀:E} {r R T:ℝ} (hf:ContDiffOn ℝ 1 f (Icc 0 T ×ˢ (univ:Set E))) {α:E → ℝ → E} (hinit:∀ x ∈ closedBall x₀ r,α x 0=x) (hder:∀ x ∈ closedBall x₀ r,∀ t ∈ Icc 0 T,HasDerivWithinAt (α x) (f (t,α x t)) (Icc 0 T) t) (hrange:∀ x ∈ closedBall x₀ r,∀ t ∈ Icc 0 T,α x t ∈ closedBall x₀ R) {t:ℝ} (ht:t ∈ Icc 0 T):Set.InjOn (fun x=>α x t) (closedBall x₀ r):=by
 obtain ⟨K,hK⟩:=(hf.mono (prod_mono Subset.rfl (subset_univ (closedBall x₀ R)))).exists_lipschitzOnWith
  (by norm_num) ((convex_Icc 0 T).prod (convex_closedBall x₀ R))
  (isCompact_Icc.prod (isCompact_closedBall x₀ R))
 have hKslice (s:ℝ) (hs:s ∈ Icc 0 T) :
   LipschitzOnWith K (fun x=>f (s,x)) (closedBall x₀ R):=by
  apply LipschitzOnWith.of_dist_le_mul;intro x hx y hy
  simpa only [Prod.dist_eq,dist_self,max_eq_right (dist_nonneg:0 ≤ dist x y)] using hK.dist_le_mul (s,x) ⟨hs,hx⟩ (s,y) ⟨hs,hy⟩
 have hsub:Icc 0 t ⊆ Icc 0 T:=Icc_subset_Icc le_rfl ht.2
 have hd (x:E) (hx:x ∈ closedBall x₀ r) (s:ℝ) (hs:s ∈ Ioc 0 t) :
   HasDerivWithinAt (α x) (f (s,α x s)) (Iic s) s :=
  ((hder x hx s (hsub (Ioc_subset_Icc_self hs))).mono hsub).mono_of_mem_nhdsWithin (Icc_mem_nhdsLE_of_mem hs)
 intro x hx y hy heq
 have hu:=ODE_solution_unique_of_mem_Icc_left
  (v:=fun s x=>f (s,x)) (s:=fun _=>closedBall x₀ R)
  (fun s hs=>hKslice s (hsub (Ioc_subset_Icc_self hs)))
  ((HasDerivWithinAt.continuousOn (hder x hx)).mono hsub) (hd x hx)
  (fun s hs=>hrange x hx s (hsub (Ioc_subset_Icc_self hs)))
  ((HasDerivWithinAt.continuousOn (hder y hy)).mono hsub) (hd y hy)
  (fun s hs=>hrange y hy s (hsub (Ioc_subset_Icc_self hs))) heq (show 0 ∈ Icc 0 t from ⟨le_rfl,ht.1⟩)
 simpa [hinit x hx,hinit y hy] using hu
lemma exists_bounded_within_variational_flow {f:ℝ × E → E} {T L:ℝ} (hT:0 < T) (hL:0 ≤ L) (hf:ContDiffOn ℝ 2 f (Icc 0 T ×ˢ (univ:Set E))) (hb:∀ t ∈ Icc 0 T,∀ x,‖f (t,x)‖ ≤ L) (x₀:E):∃ α:E → ℝ → E,∃ A:E → ℝ → (E →L[ℝ] E),∃ L':ℝ≥0,(∀ x ∈ closedBall x₀ (1/2:ℝ),α x 0=x ∧ A x 0=ContinuousLinearMap.id ℝ E ∧ (∀ t ∈ Icc 0 T,HasDerivWithinAt (α x) (f (t,α x t)) (Icc 0 T) t) ∧ (∀ t ∈ Icc 0 T,HasDerivWithinAt (A x) ((spaceDerivative f (t,α x t)).comp (A x t)) (Icc 0 T) t) ∧ ∀ t ∈ Icc 0 T,α x t ∈ closedBall x₀ (L*T+1/2)) ∧ ∀ t ∈ Icc 0 T,LipschitzOnWith L' (α · t) (closedBall x₀ (1/2:ℝ)) ∧ LipschitzOnWith L' (A · t) (closedBall x₀ (1/2:ℝ)):=by
 let χ:ContDiffBump x₀:=⟨L*T+1,L*T+2,by positivity,by linarith⟩
 let g:ℝ × E → E:=fun z=>χ z.2 • f z
 have hg:ContDiffOn ℝ 2 g (Icc 0 T ×ˢ (univ:Set E)):=(χ.contDiff.comp contDiff_snd).contDiffOn.smul hf
 have hgb (t:ℝ) (ht:t ∈ Icc 0 T) (x:E):‖g (t,x)‖ ≤ L:=by
  change ‖χ x • f (t,x)‖ ≤ L;rw [norm_smul,Real.norm_of_nonneg χ.nonneg];exact (mul_le_of_le_one_left (norm_nonneg _) χ.le_one).trans (hb t ht x)
 obtain ⟨K,hK⟩:=(isCompact_Icc.prod (isCompact_closedBall x₀ χ.rOut)).bddAbove_image ((contDiffOn_spaceDerivative hT hg).continuousOn.mono (prod_mono Subset.rfl (subset_univ _))).norm
 have hd (t:ℝ) (ht:t ∈ Icc 0 T) (x:E):‖spaceDerivative g (t,x)‖ ≤ max 0 K:=by
  by_cases hx:x ∈ closedBall x₀ χ.rOut
  ·exact (hK ⟨(t,x),⟨ht,hx⟩,rfl⟩).trans (le_max_right _ _)
  have he:(fun y=>g (t,y)) =ᶠ[𝓝 x] 0:=by
   have hn:x ∉ tsupport (χ:E → ℝ):=by rwa [χ.tsupport_eq]
   filter_upwards [notMem_tsupport_iff_eventuallyEq.mp hn] with y hy
   change χ y • f (t,y)=0;simp only [hy,Pi.zero_apply,zero_smul]
  have hzero:spaceDerivative g (t,x)=0:=by
   change fderiv ℝ (fun y=>g (t,y)) x=0
   rw [he.fderiv_eq];simp
  rw [hzero,norm_zero];exact le_max_left _ _
 obtain ⟨α,A,L',hsol,hLip⟩:=exists_within_variational_flow hT hL (le_max_left 0 K) hg hgb hd x₀
 have hlocal {x:E} (hx:x ∈ closedBall x₀ (1/2:ℝ)) {t:ℝ} (ht:t ∈ Icc 0 T) :
   (fun y=>g (t,y)) =ᶠ[𝓝 (α x t)] (fun y=>f (t,y)):=by
  have hm:α x t ∈ ball x₀ χ.rIn:=by
   have hh:=(hsol x hx).2.2.2.2 t ht;change dist (α x t) x₀ < L*T+1;change dist (α x t) x₀ ≤ L*T+1/2 at hh;linarith
  filter_upwards [χ.eventuallyEq_one_of_mem_ball hm] with y hy
  change χ y • f (t,y)=f (t,y);rw [hy];exact one_smul ℝ (f (t,y))
 refine ⟨α,A,L',?_,hLip⟩
 intro x hx;have hh:=hsol x hx;refine ⟨hh.1,hh.2.1,?_,?_,hh.2.2.2.2⟩
 ·intro t ht
  simpa only [(hlocal hx ht).eq_of_nhds] using hh.2.2.1 t ht
 ·intro t ht
  have he:spaceDerivative g (t,α x t)=spaceDerivative f (t,α x t):=(hlocal hx ht).fderiv_eq
  simpa only [he] using hh.2.2.2.1 t ht
lemma exists_bounded_within_volume_flow_joint {f:ℝ × E → E} {T L:ℝ} (hT:0 < T) (hL:0 ≤ L) (hf:ContDiffOn ℝ 2 f (Icc 0 T ×ˢ (univ:Set E))) (hb:∀ t ∈ Icc 0 T,∀ x,‖f (t,x)‖ ≤ L) (hdiv:∀ t ∈ Icc 0 T,∀ x,LinearMap.trace ℝ E (spaceDerivative f (t,x)).toLinearMap=0) (x₀:E):∃ α:E → ℝ → E,∃ A:E → ℝ → (E →L[ℝ] E),(∀ x ∈ ball x₀ (1/2:ℝ),α x 0=x ∧ (∀ t ∈ Icc 0 T,HasDerivWithinAt (α x) (f (t,α x t)) (Icc 0 T) t) ∧ (∀ t ∈ Icc 0 T,HasFDerivAt (fun y=>α y t) (A x t) x) ∧ (∀ t ∈ Icc 0 T,(A x t).det=1) ∧ ∀ t ∈ Ioo 0 T,HasStrictFDerivAt (fun z:ℝ × E=>α z.2 z.1) ((ContinuousLinearMap.toSpanSingleton ℝ (f (t,α x t))).coprod (A x t)) (t,x)) ∧ ∀ t ∈ Icc 0 T,Set.InjOn (fun x=>α x t) (ball x₀ (1/2:ℝ)):=by
  obtain ⟨α,A,L',hsol,hLip⟩:=exists_bounded_within_variational_flow hT hL hf hb x₀
  have hαc:=continuousOn_time_label_of_lipschitz (fun x hx =>
    HasDerivWithinAt.continuousOn (hsol x hx).2.2.1) (fun t ht=>(hLip t ht).1)
  have hAc:=continuousOn_time_label_of_lipschitz (fun x hx =>
    HasDerivWithinAt.continuousOn (hsol x hx).2.2.2.1) (fun t ht=>(hLip t ht).2)
  have hAd:∀ t ∈ Icc 0 T,∀ x ∈ ball x₀ (1/2:ℝ),HasFDerivAt (α · t) (A x t) x :=
    fun _ ht _ hx=>hasFDerivAt_within_variational_flow hT hf hsol (fun t ht=>(hLip t ht).1) hx ht
  refine ⟨α,A,?_,?_⟩
  · intro x hx
    have hh:=hsol x (ball_subset_closedBall hx)
    refine ⟨hh.1,hh.2.2.1,(fun t ht=>hAd t ht x hx),?_,?_⟩
    · exact determinant_clm_eq_one_of_trace_zero hT.le (HasDerivWithinAt.continuousOn hh.2.2.2.1) hh.2.1
        (fun t ht=>(hh.2.2.2.1 t (Ioo_subset_Icc_self ht)).hasDerivAt (Icc_mem_nhds ht.1 ht.2))
        (fun t ht=>hdiv t (Ioo_subset_Icc_self ht) _)
    · intro t ht
      exact hasStrictFDerivAt_time_flow hf.continuousOn (hαc.mono (Set.prod_mono Subset.rfl ball_subset_closedBall)) (hAc.mono (Set.prod_mono Subset.rfl ball_subset_closedBall))
        (fun y hy=>(hsol y (ball_subset_closedBall hy)).2.2.1) hAd ht hx
  · intro t ht
    exact (flow_injOn_of_within_ode (hf.of_le (by norm_num))
      (fun x hx=>(hsol x hx).1) (fun x hx=>(hsol x hx).2.2.1)
      (fun x hx=>(hsol x hx).2.2.2.2) ht).mono ball_subset_closedBall
end WithinFlow
lemma cutLorentz_regular_slab {E B:Field} {χ:Vec → ℝ} {T:ℝ} (hE:ContDiffOn ℝ 2 E (Icc 0 T ×ˢ (univ:Set Vec))) (hB:ContDiffOn ℝ 2 B (Icc 0 T ×ˢ (univ:Set Vec))) (hχ:ContDiff ℝ 2 χ):ContDiffOn ℝ 2 (cutLorentz E B χ) (Icc 0 T ×ˢ (univ:Set Phase)):=by
 have hx:ContDiff ℝ 2 (fun p:ℝ × Phase=>(p.1,p.2.1)):=contDiff_fst.prodMk (contDiff_fst.comp contDiff_snd)
 have hm:MapsTo (fun p:ℝ × Phase=>(p.1,p.2.1))
   (Icc 0 T ×ˢ (univ:Set Phase)) (Icc 0 T ×ˢ (univ:Set Vec)):=fun _ hp=>⟨hp.1,mem_univ _⟩
 have hu:ContDiff ℝ 2 (fun p:ℝ × Phase=>velocity p.2.2):=contDiff_velocity.comp (contDiff_snd.comp contDiff_snd)
 exact hu.contDiffOn.prodMk ((hχ.comp (contDiff_fst.comp contDiff_snd)).contDiffOn.smul ((hE.comp hx.contDiffOn hm).add (contDiff_cross.contDiffOn.comp (hu.contDiffOn.prodMk (hB.comp hx.contDiffOn hm)) (mapsTo_univ _ _))))
lemma cutLorentz_bounded_slab {E B:Field} {T:ℝ} (_hT:0 ≤ T) {x₀:Vec} (hE:ContinuousOn E (Icc 0 T ×ˢ (univ:Set Vec))) (hB:ContinuousOn B (Icc 0 T ×ˢ (univ:Set Vec))) (χ:ContDiffBump x₀):∃ L:ℝ,0 ≤ L ∧ ∀ t ∈ Icc 0 T,∀ z,‖cutLorentz E B χ (t,z)‖ ≤ L:=by
  have hsub:Icc 0 T ×ˢ closedBall x₀ χ.rOut ⊆ (Icc 0 T ×ˢ (univ:Set Vec)):=fun _ hp=>⟨hp.1,mem_univ _⟩
  obtain ⟨M,hM⟩:=(isCompact_Icc.prod (isCompact_closedBall x₀ χ.rOut)).bddAbove_image ((hE.norm.add hB.norm).mono hsub);refine ⟨max 1 M,(zero_le_one.trans (le_max_left _ _)),?_⟩
  intro t ht z;rw [Prod.norm_def];apply max_le
  · exact (norm_velocity_lt_one z.2).le.trans (le_max_left _ _)
  change ‖χ z.1 • (E (t,z.1)+cross (velocity z.2) (B (t,z.1)))‖ ≤ max 1 M
  by_cases hχ:χ z.1=0
  · simp only [hχ,zero_smul,norm_zero]
    exact zero_le_one.trans (le_max_left _ _)
  have hz:z.1 ∈ closedBall x₀ χ.rOut:=ball_subset_closedBall (by
    rw [← χ.support_eq];exact hχ)
  calc
    _ = χ z.1*‖E (t,z.1)+cross (velocity z.2) (B (t,z.1))‖:=by
      rw [norm_smul,Real.norm_of_nonneg χ.nonneg]
    _ ≤ ‖E (t,z.1)+cross (velocity z.2) (B (t,z.1))‖ := mul_le_of_le_one_left (norm_nonneg _) χ.le_one
    _ ≤ ‖E (t,z.1)‖+‖B (t,z.1)‖:=by
      have hc:‖cross (velocity z.2) (B (t,z.1))‖ ≤ ‖B (t,z.1)‖:=(norm_cross_le (velocity z.2) (B (t,z.1))).trans
          (mul_le_of_le_one_left (norm_nonneg (B (t,z.1))) (norm_velocity_lt_one z.2).le)
      exact (norm_add_le (E (t,z.1)) (cross (velocity z.2) (B (t,z.1)))).trans (add_le_add le_rfl hc)
    _ ≤ M:=hM ⟨(t,z.1),⟨ht,hz⟩,rfl⟩
    _ ≤ _:=le_max_right _ _
lemma cross_smul_right (a b:Vec) (c:ℝ):cross a (c • b)=c • cross a b:=by
 ext i
 fin_cases i <;> simp [cross] <;> ring_nf
lemma cutLorentz_eq_lorentzPhase (E B:Field) (χ:Vec → ℝ) (t:ℝ):(fun z=>cutLorentz E B χ (t,z))=lorentzPhase (fun x=>χ x • E (t,x)) (fun x=>χ x • B (t,x)):=by
 ext z:1;simp only [cutLorentz,lorentzPhase,cross_smul_right,smul_add]
lemma trace_cutLorentz_slab {E B:Field} {χ:Vec → ℝ} {T:ℝ} (hE:ContDiffOn ℝ 1 E (Icc 0 T ×ˢ (univ:Set Vec))) (hB:ContDiffOn ℝ 1 B (Icc 0 T ×ˢ (univ:Set Vec))) (hχ:ContDiff ℝ 1 χ) {t:ℝ} (ht:t ∈ Icc 0 T) (z:Phase):LinearMap.trace ℝ Phase (spaceDerivative (cutLorentz E B χ) (t,z)).toLinearMap=0:=by
 rw [spaceDerivative,cutLorentz_eq_lorentzPhase]
 exact trace_lorentzPhase
  ((hχ.differentiable (by norm_num)).smul (fun x=>(hasFDerivAt_time_slice hE ht x).differentiableAt))
  ((hχ.differentiable (by norm_num)).smul (fun x=>(hasFDerivAt_time_slice hB ht x).differentiableAt)) z
lemma exists_finite_lorentz_within_volume_flow {E B:Field} {T:ℝ} (hT:0 < T) (hE:ContDiffOn ℝ 2 E (Icc 0 T ×ˢ (univ:Set Vec))) (hB:ContDiffOn ℝ 2 B (Icc 0 T ×ˢ (univ:Set Vec))) (z₀:Phase):∃ α:Phase → ℝ → Phase,∃ A:Phase → ℝ → (Phase →L[ℝ] Phase),(∀ z ∈ ball z₀ (1/2:ℝ),α z 0=z ∧ (∀ t ∈ Icc 0 T,HasDerivWithinAt (α z) (lorentzField E B (t,α z t)) (Icc 0 T) t) ∧ (∀ t ∈ Icc 0 T,HasFDerivAt (fun y=>α y t) (A z t) z) ∧ (∀ t ∈ Icc 0 T,(A z t).det=1) ∧ ∀ t ∈ Ioo 0 T,HasStrictFDerivAt (fun p:ℝ × Phase=>α p.2 p.1) ((ContinuousLinearMap.toSpanSingleton ℝ (lorentzField E B (t,α z t))).coprod (A z t)) (t,z)) ∧ ∀ t ∈ Icc 0 T,Set.InjOn (fun z=>α z t) (ball z₀ (1/2:ℝ)):=by
 let χ:ContDiffBump z₀.1:=⟨T+1,T+2,by linarith,by linarith⟩
 obtain ⟨L,hL,hbound⟩:=cutLorentz_bounded_slab hT.le hE.continuousOn hB.continuousOn χ
 obtain ⟨α,A,hsol,hinj⟩:=exists_bounded_within_volume_flow_joint hT hL (cutLorentz_regular_slab hE hB χ.contDiff) hbound
  (fun _ ht z=>trace_cutLorentz_slab (hE.of_le (by norm_num)) (hB.of_le (by norm_num)) χ.contDiff ht z) z₀
 have hX {z:Phase} (hz:z ∈ ball z₀ (1/2:ℝ)) :
   LipschitzOnWith 1 (fun t=>(α z t).1) (Icc 0 T):=by
  apply (convex_Icc 0 T).lipschitzOnWith_of_nnnorm_hasDerivWithin_le
   (fun t ht=>((hsol z hz).2.1 t ht).fst)
  intro t _
  exact_mod_cast (norm_velocity_lt_one (α z t).2).le
 have hone {z:Phase} (hz:z ∈ ball z₀ (1/2:ℝ)) {t:ℝ} (ht:t ∈ Icc 0 T) :
   χ (α z t).1=1:=by
  apply χ.one_of_mem_closedBall
  have hh:=(hX hz).dist_le_mul t ht 0 (show 0 ∈ Icc 0 T from ⟨le_rfl,hT.le⟩)
  simp only [(hsol z hz).1,NNReal.coe_one,one_mul,Real.dist_eq,sub_zero,abs_of_nonneg ht.1] at hh;have hz':dist z.1 z₀.1 < (1/2:ℝ):=(le_max_left _ _).trans_lt hz;change dist (α z t).1 z₀.1 ≤ T+1
  exact (dist_triangle _ z.1 _).trans (add_le_add hh hz'.le) |>.trans (by linarith [ht.2])
 have heq {z:Phase} (hz:z ∈ ball z₀ (1/2:ℝ)) {t:ℝ} (ht:t ∈ Icc 0 T) :
   cutLorentz E B χ (t,α z t)=lorentzField E B (t,α z t):=by
  simp only [cutLorentz,lorentzField,lorentzPhase,hone hz ht,one_smul]
 refine ⟨α,A,?_,hinj⟩
 intro z hz;refine ⟨(hsol z hz).1,?_,(hsol z hz).2.2.1,(hsol z hz).2.2.2.1,?_⟩
 ·intro t ht
  simpa only [heq hz ht] using (hsol z hz).2.1 t ht
 ·intro t ht
  simpa only [heq hz (Ioo_subset_Icc_self ht)] using (hsol z hz).2.2.2.2 t ht
open MeasureTheory Set Filter Metric ODE
open scoped Topology ContDiff RealInnerProductSpace Pointwise NNReal
section SlabUniqueness
variable {E:Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
lemma eqOn_of_within_ode {f:ℝ × E → E} {α β:ℝ → E} {T t₀:ℝ} (hf:ContDiffOn ℝ 1 f (Icc 0 T ×ˢ (univ:Set E))) (hα:∀ t ∈ Icc 0 T,HasDerivWithinAt α (f (t,α t)) (Icc 0 T) t) (hβ:∀ t ∈ Icc 0 T,HasDerivWithinAt β (f (t,β t)) (Icc 0 T) t) (ht₀:t₀ ∈ Icc 0 T) (hinit:α t₀=β t₀):EqOn α β (Icc 0 T):=by
  have hαc:=HasDerivWithinAt.continuousOn hα;have hβc:=HasDerivWithinAt.continuousOn hβ;obtain ⟨R,hR⟩:=isCompact_Icc.bddAbove_image (hαc.norm.add hβc.norm)
  have hαR (t:ℝ) (ht:t ∈ Icc 0 T):α t ∈ closedBall (0:E) R:=by
    simpa only [Metric.mem_closedBall,dist_zero_right] using (le_add_of_nonneg_right (norm_nonneg (β t))).trans (hR ⟨t,ht,rfl⟩)
  have hβR (t:ℝ) (ht:t ∈ Icc 0 T):β t ∈ closedBall (0:E) R:=by
    simpa only [Metric.mem_closedBall,dist_zero_right] using (le_add_of_nonneg_left (norm_nonneg (α t))).trans (hR ⟨t,ht,rfl⟩)
  obtain ⟨K,hK⟩:=(hf.mono (prod_mono Subset.rfl (subset_univ (closedBall (0:E) R)))).exists_lipschitzOnWith
    (by norm_num) ((convex_Icc 0 T).prod (convex_closedBall (0:E) R))
    (isCompact_Icc.prod (isCompact_closedBall (0:E) R))
  have hKslice (t:ℝ) (ht:t ∈ Icc 0 T) :
      LipschitzOnWith K (fun x=>f (t,x)) (closedBall (0:E) R):=by
    apply LipschitzOnWith.of_dist_le_mul;intro x hx y hy
    simpa only [Prod.dist_eq,dist_self,max_eq_right (dist_nonneg:0 ≤ dist x y)] using hK.dist_le_mul (t,x) ⟨ht,hx⟩ (t,y) ⟨ht,hy⟩
  have hl:Icc 0 t₀ ⊆ Icc 0 T:=Icc_subset_Icc le_rfl ht₀.2;have hr:Icc t₀ T ⊆ Icc 0 T:=Icc_subset_Icc ht₀.1 le_rfl
  have hleft:EqOn α β (Icc 0 t₀) :=
    ODE_solution_unique_of_mem_Icc_left (v:=fun t x=>f (t,x)) (s:=fun _=>closedBall (0:E) R)
      (fun t ht=>hKslice t (hl (Ioc_subset_Icc_self ht))) (hαc.mono hl)
      (fun t ht=>((hα t (hl (Ioc_subset_Icc_self ht))).mono hl).mono_of_mem_nhdsWithin (Icc_mem_nhdsLE_of_mem ht))
      (fun t ht=>hαR t (hl (Ioc_subset_Icc_self ht))) (hβc.mono hl)
      (fun t ht=>((hβ t (hl (Ioc_subset_Icc_self ht))).mono hl).mono_of_mem_nhdsWithin (Icc_mem_nhdsLE_of_mem ht))
      (fun t ht=>hβR t (hl (Ioc_subset_Icc_self ht))) hinit
  have hright:EqOn α β (Icc t₀ T) :=
    ODE_solution_unique_of_mem_Icc_right (v:=fun t x=>f (t,x)) (s:=fun _=>closedBall (0:E) R)
      (fun t ht=>hKslice t (hr (Ico_subset_Icc_self ht))) (hαc.mono hr)
      (fun t ht=>((hα t (hr (Ico_subset_Icc_self ht))).mono hr).mono_of_mem_nhdsWithin (Icc_mem_nhdsGE_of_mem ht))
      (fun t ht=>hαR t (hr (Ico_subset_Icc_self ht))) (hβc.mono hr)
      (fun t ht=>((hβ t (hr (Ico_subset_Icc_self ht))).mono hr).mono_of_mem_nhdsWithin (Icc_mem_nhdsGE_of_mem ht))
      (fun t ht=>hβR t (hr (Ico_subset_Icc_self ht))) hinit
  intro t ht
  rcases le_total t t₀ with h | h
  · exact hleft ⟨ht.1,h⟩
  · exact hright ⟨h,ht.2⟩
end SlabUniqueness
lemma contDiffOn_lorentzField_slab {E B:Field} {T:ℝ} {k:ℕ∞ω} (hE:ContDiffOn ℝ k E (Icc 0 T ×ˢ (univ:Set Vec))) (hB:ContDiffOn ℝ k B (Icc 0 T ×ˢ (univ:Set Vec))):ContDiffOn ℝ k (lorentzField E B) (Icc 0 T ×ˢ (univ:Set Phase)):=by
 have hx:ContDiff ℝ k (fun z:ℝ × Phase=>(z.1,z.2.1)):=contDiff_fst.prodMk (contDiff_fst.comp contDiff_snd)
 have hm:MapsTo (fun z:ℝ × Phase=>(z.1,z.2.1))
   (Icc 0 T ×ˢ (univ:Set Phase)) (Icc 0 T ×ˢ (univ:Set Vec)):=fun _ h=>⟨h.1,mem_univ _⟩
 have hu:ContDiff ℝ k (fun z:ℝ × Phase=>velocity z.2.2):=contDiff_velocity.comp (contDiff_snd.comp contDiff_snd)
 exact hu.contDiffOn.prodMk ((hE.comp hx.contDiffOn hm).add (contDiff_cross.contDiffOn.comp (hu.contDiffOn.prodMk (hB.comp hx.contDiffOn hm)) (mapsTo_univ _ _)))
lemma exists_lorentz_ode_on_slab {E B:Field} {T t₀:ℝ} (hT:0 ≤ T) (ht₀:t₀ ∈ Icc 0 T) (hE:ContDiffOn ℝ 2 E (Icc 0 T ×ˢ (univ:Set Vec))) (hB:ContDiffOn ℝ 2 B (Icc 0 T ×ˢ (univ:Set Vec))) (z₀:Phase):∃ α:ℝ → Phase,α t₀=z₀ ∧ ∀ t ∈ Icc 0 T,HasDerivWithinAt α (lorentzField E B (t,α t)) (Icc 0 T) t:=by
 let χ:ContDiffBump z₀.1:=⟨T+1,T+2,by linarith,by linarith⟩
 obtain ⟨L,hL,hbound⟩:=cutLorentz_bounded_slab hT hE.continuousOn hB.continuousOn χ
 obtain ⟨α,hα₀,hα⟩:=exists_bounded_ode_on_Icc hT ht₀ hL
  ((cutLorentz_regular_slab hE hB χ.contDiff).of_le (by norm_num)) hbound z₀
 have hX:∀ t ∈ Icc 0 T,HasDerivWithinAt (fun r=>(α r).1)
   (velocity (α t).2) (Icc 0 T) t:=fun t ht=>(hα t ht).fst
 have hLip:LipschitzOnWith 1 (fun r=>(α r).1) (Icc 0 T):=(convex_Icc 0 T).lipschitzOnWith_of_nnnorm_hasDerivWithin_le hX
   (fun t _=>by exact_mod_cast (norm_velocity_lt_one (α t).2).le)
 have hone:∀ t ∈ Icc 0 T,χ (α t).1=1:=by
  intro t ht;apply χ.one_of_mem_closedBall;have hdist:=hLip.dist_le_mul t ht t₀ ht₀;simp only [hα₀,NNReal.coe_one,one_mul] at hdist;change dist (α t).1 z₀.1 ≤ T+1
  have hd:dist t t₀ ≤ T:=by
   rw [Real.dist_eq,abs_le];constructor <;> linarith [ht.1,ht.2,ht₀.1,ht₀.2]
  linarith
 refine ⟨α,hα₀,?_⟩
 intro t ht
 simpa only [cutLorentz,lorentzField,lorentzPhase,hone t ht,one_smul] using hα t ht
lemma exists_global_lorentz_flow_on_slab {E B:Field} {T:ℝ} (hT:0 < T) (hE:ContDiffOn ℝ 2 E (Icc 0 T ×ˢ (univ:Set Vec))) (hB:ContDiffOn ℝ 2 B (Icc 0 T ×ˢ (univ:Set Vec))):∃ α:Phase → ℝ → Phase,∃ A:Phase → ℝ → (Phase →L[ℝ] Phase),(∀ z,α z 0=z ∧ (∀ t ∈ Icc 0 T,HasDerivWithinAt (α z) (lorentzField E B (t,α z t)) (Icc 0 T) t) ∧ (∀ t ∈ Icc 0 T,HasFDerivAt (α · t) (A z t) z) ∧ (∀ t ∈ Icc 0 T,(A z t).det=1) ∧ ∀ t ∈ Ioo 0 T,HasStrictFDerivAt (fun p:ℝ × Phase=>α p.2 p.1) ((ContinuousLinearMap.toSpanSingleton ℝ (lorentzField E B (t,α z t))).coprod (A z t)) (t,z)) ∧ ∀ t ∈ Icc 0 T,Function.Bijective (α · t):=by
 choose β D hβ _ using fun z₀=>exists_finite_lorentz_within_volume_flow hT hE hB z₀
 let α:Phase → ℝ → Phase:=fun z=>β z z
 let A:Phase → ℝ → (Phase →L[ℝ] Phase):=fun z=>D z z
 have hmem (z:Phase):z ∈ ball z (1/2:ℝ):=mem_ball_self (by norm_num)
 have hinit (z:Phase):α z 0=z:=(hβ z z (hmem z)).1
 have hder (z:Phase):∀ t ∈ Icc 0 T,
   HasDerivWithinAt (α z) (lorentzField E B (t,α z t)) (Icc 0 T) t:=(hβ z z (hmem z)).2.1
 have hf:ContDiffOn ℝ 1 (lorentzField E B) (Icc 0 T ×ˢ (univ:Set Phase)) :=
  contDiffOn_lorentzField_slab (hE.of_le (by norm_num)) (hB.of_le (by norm_num))
 have heq (x y:Phase) (hy:y ∈ ball x (1/2:ℝ)):EqOn (α y) (β x y) (Icc 0 T):=eqOn_of_within_ode hf (hder y) (hβ x y hy).2.1 ⟨le_rfl,hT.le⟩
   ((hinit y).trans (hβ x y hy).1.symm)
 refine ⟨α,A,?_,?_⟩
 ·intro z
  refine ⟨hinit z,hder z,?_,(hβ z z (hmem z)).2.2.2.1,?_⟩
  ·intro t ht
   apply ((hβ z z (hmem z)).2.2.1 t ht).congr_of_eventuallyEq
   filter_upwards [isOpen_ball.mem_nhds (hmem z)] with y hy
   exact heq z y hy ht
  ·intro t ht
   have hh:=(hβ z z (hmem z)).2.2.2.2 t ht
   change HasStrictFDerivAt (fun p:ℝ × Phase=>α p.2 p.1) _ (t,z)
   apply hh.congr_of_eventuallyEq
   filter_upwards [(isOpen_Ioo.prod isOpen_ball).mem_nhds ⟨ht,hmem z⟩] with p hp
   exact (heq z p.2 hp.2 (Ioo_subset_Icc_self hp.1)).symm
 ·intro t ht
  constructor
  ·intro x y he
   have hh:=eqOn_of_within_ode hf (hder x) (hder y) ht he ⟨le_rfl,hT.le⟩
   simpa only [hinit] using hh
  ·intro y
   obtain ⟨γ,hγ₀,hγ⟩:=exists_lorentz_ode_on_slab hT.le ht hE hB y;refine ⟨γ 0,?_⟩
   exact (eqOn_of_within_ode hf (hder (γ 0)) hγ ⟨le_rfl,hT.le⟩ (hinit (γ 0)) ht).trans hγ₀
open MeasureTheory Set Filter Metric ODE
open scoped Topology ContDiff RealInnerProductSpace Pointwise NNReal
section
variable {E:Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
def timeFlowDerivative (v:E) (A:E →L[ℝ] E):(ℝ × E) →L[ℝ] (ℝ × E):=(ContinuousLinearMap.fst ℝ ℝ E).prod
  ((ContinuousLinearMap.toSpanSingleton ℝ v).coprod A)
lemma timeFlowDerivative_det (v:E) (A:E →L[ℝ] E):(timeFlowDerivative v A).det=A.det:=by
 have hh:=det_time_triangular (timeFlowDerivative v A).toLinearMap (by apply LinearMap.ext;intro p;rfl)
 have he:(LinearMap.snd ℝ ℝ E).comp ((timeFlowDerivative v A).toLinearMap.comp (LinearMap.inr ℝ ℝ E))=A.toLinearMap:=by
  ext x;simp [timeFlowDerivative]
 rwa [he] at hh
lemma inverse_timeFlowDerivative {v:E} {A:E →L[ℝ] E} (hA:A.det=1):∃ e:(ℝ × E) ≃L[ℝ] (ℝ × E),∃ D:E →L[ℝ] E,(e:(ℝ × E) →L[ℝ] (ℝ × E))=timeFlowDerivative v A ∧ D.det=1 ∧ (ContinuousLinearMap.snd ℝ ℝ E).comp (e.symm:(ℝ × E) →L[ℝ] (ℝ × E))=(ContinuousLinearMap.toSpanSingleton ℝ (-D v)).coprod D:=by
  have hdet:(timeFlowDerivative v A).toLinearMap.det=1:=(timeFlowDerivative_det v A).trans hA;have hunit:IsUnit (timeFlowDerivative v A).toLinearMap.det:=hdet.symm ▸ isUnit_one
  let e:(ℝ × E) ≃L[ℝ] (ℝ × E):=(LinearMap.equivOfIsUnitDet hunit).toContinuousLinearEquiv
  have he:(e:(ℝ × E) →L[ℝ] (ℝ × E))=timeFlowDerivative v A:=by
    apply ContinuousLinearMap.ext;intro z;exact LinearMap.congr_fun (LinearMap.coe_equivOfIsUnitDet hunit) z
  have happ (z:ℝ × E):e z=(z.1,z.1 • v+A z.2):=by
    rw [← ContinuousLinearEquiv.coe_coe,he]
    rfl
  have hfst (z:ℝ × E):(e.symm z).1=z.1:=by
    have hh:=congrArg Prod.fst (e.apply_symm_apply z)
    simpa only [happ] using hh
  let D:E →L[ℝ] E:=(ContinuousLinearMap.snd ℝ ℝ E).comp
    ((e.symm:(ℝ × E) →L[ℝ] (ℝ × E)).comp (ContinuousLinearMap.inr ℝ ℝ E))
  have hD:D.det=1:=by
    have hh:=det_time_triangular (e.symm:(ℝ × E) →L[ℝ] (ℝ × E)).toLinearMap (by apply LinearMap.ext;intro z;exact hfst z)
    change (e.symm:(ℝ × E) →L[ℝ] (ℝ × E)).det=D.det at hh;rw [ContinuousLinearEquiv.det_coe_symm,he,timeFlowDerivative_det,hA,inv_one] at hh;exact hh.symm
  have hi:e.symm (1,v)=(1,0):=by
    apply e.injective;simp only [e.apply_symm_apply,happ,one_smul,map_zero,add_zero]
  refine ⟨e,D,he,hD,?_⟩
  apply ContinuousLinearMap.ext;intro p;change (e.symm p).2=p.1 • (-D v)+D p.2
  have hp:p=p.1 • (1,v)+(0,p.2-p.1 • v):=by
    ext <;> simp
  calc
    (e.symm p).2=(e.symm (p.1 • (1,v)+(0,p.2-p.1 • v))).2:=congrArg (fun z=>(e.symm z).2) hp
    _ = D (p.2-p.1 • v):=by
      rw [map_add,map_smul,hi];change p.1 • (0:E)+(e.symm (0,p.2-p.1 • v)).2=D (p.2-p.1 • v);rw [smul_zero,zero_add]
      rfl
    _ = p.1 • (-D v)+D p.2:=by simp only [map_sub,map_smul,smul_neg]; abel
omit [FiniteDimensional ℝ E] in
def inversePhase (α:E → ℝ → E) (z:ℝ × E):E:=Function.invFun (α · z.1) z.2
lemma hasStrictFDerivAt_inversePhase {α:E → ℝ → E} {v x:E} {A:E →L[ℝ] E} {T t:ℝ} (hbij:∀ s ∈ Ioo 0 T,Function.Bijective (α · s)) (ht:t ∈ Ioo 0 T) (hA:A.det=1) (hα:HasStrictFDerivAt (fun z:ℝ × E=>α z.2 z.1) ((ContinuousLinearMap.toSpanSingleton ℝ v).coprod A) (t,x)):∃ D:E →L[ℝ] E,D.det=1 ∧ HasStrictFDerivAt (inversePhase α) ((ContinuousLinearMap.toSpanSingleton ℝ (-D v)).coprod D) (t,α x t):=by
 obtain ⟨e,D,he,hD,hder⟩:=inverse_timeFlowDerivative hA
 let Φ:ℝ × E → ℝ × E:=fun z=>(z.1,α z.2 z.1)
 have hΦ:HasStrictFDerivAt Φ (e:(ℝ × E) →L[ℝ] (ℝ × E)) (t,x):=by
  rw [he];exact hasStrictFDerivAt_fst.prodMk hα
 let Z:=hΦ.localInverse Φ e (t,x)
 have hZ:HasStrictFDerivAt Z (e.symm:(ℝ × E) →L[ℝ] (ℝ × E)) (t,α x t):=hΦ.to_localInverse
 have hEq:(fun z=>(Z z).2) =ᶠ[𝓝 (t,α x t)] inversePhase α:=by
  have htime:∀ᶠ z:ℝ × E in 𝓝 (t,α x t),z.1 ∈ Ioo 0 T:=continuous_fst.continuousAt.eventually (isOpen_Ioo.mem_nhds ht)
  filter_upwards [hΦ.eventually_right_inverse,htime] with z hz hzt
  have hf:(Z z).1=z.1:=by
   have hh:=congrArg Prod.fst hz;exact hh
  have hy:α (Z z).2 z.1=z.2:=by
   have hh:=congrArg Prod.snd hz;change α (Z z).2 (Z z).1=z.2 at hh
   rwa [hf] at hh
  apply (hbij z.1 hzt).1;exact hy.trans (Function.invFun_eq ((hbij z.1 hzt).2 z.2)).symm
 refine ⟨D,hD,?_⟩
 rw [← hder];exact hZ.snd.congr_of_eventuallyEq hEq
lemma determinant_retarded_graph {D:E →L[ℝ] E} (hD:D.det=1) (v:E) (ℓ:E →L[ℝ] ℝ):(D.comp ((ContinuousLinearMap.id ℝ E)-(ContinuousLinearMap.toSpanSingleton ℝ v).comp ℓ)).det=1-ℓ v:=by
 have he:(((ContinuousLinearMap.id ℝ E)-(ContinuousLinearMap.toSpanSingleton ℝ v).comp ℓ):E →L[ℝ] E).toLinearMap =
   LinearMap.transvection ℓ.toLinearMap (-v):=by
  ext x;simp [LinearMap.transvection,sub_eq_add_neg]
 change LinearMap.det (D.toLinearMap.comp _)=_;rw [LinearMap.det_comp,he];change D.det*_=_;rw [hD,one_mul,LinearMap.transvection.det,map_neg]
 rfl
end
open Set MeasureTheory Filter
open scoped Topology ContDiff
lemma hasStrictFDerivAt_norm_nonzero {F:Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] {x:F} (hx:x ≠ 0):HasStrictFDerivAt (fun y:F=>‖y‖) (innerSL ℝ (‖x‖⁻¹ • x)) x:=by
 have hn:‖x‖ ≠ 0:=norm_ne_zero_iff.mpr hx
 have hh:=(Real.hasStrictDerivAt_sqrt (pow_ne_zero 2 hn)).comp_hasStrictFDerivAt x
  (hasStrictFDerivAt_norm_sq x)
 have hf:(Real.sqrt ∘ fun y:F=>‖y‖^2)=fun y:F=>‖y‖:=by
  funext y;exact Real.sqrt_sq (norm_nonneg y)
 rw [hf,Real.sqrt_sq (norm_nonneg x)] at hh
 convert! hh using 1
 apply ContinuousLinearMap.ext;intro y;simp only [smul_apply,innerSL_apply_apply,inner_smul_left,starRingEnd_apply,star_trivial,smul_eq_mul,two_smul,add_apply];ring
lemma norm_coneDirection {x y:Vec} (hxy:x ≠ y):‖‖x-y‖⁻¹ • (x-y)‖=1:=by
 rw [norm_smul,Real.norm_eq_abs,abs_inv,abs_of_nonneg (norm_nonneg _),inv_mul_cancel₀];exact norm_ne_zero_iff.mpr (sub_ne_zero.mpr hxy)
lemma cone_deficit_positive {x y:Vec} (hxy:x ≠ y) (v:Vec):0 < 1-dot (‖x-y‖⁻¹ • (x-y)) (velocity v):=by
 have hh:=real_inner_le_norm (‖x-y‖⁻¹ • (x-y)) (velocity v);rw [norm_coneDirection hxy,one_mul,← dot_eq_inner] at hh;linarith [norm_velocity_lt_one v]
open MeasureTheory Set Filter Metric ODE
open scoped Topology ContDiff RealInnerProductSpace Pointwise NNReal
section HaarFlow
variable {E:Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
 [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
end HaarFlow
structure PhaseFlowOn (E B:Field) (T:ℝ) where
  flow:Phase → ℝ → Phase
  differential:Phase → ℝ → (Phase →L[ℝ] Phase)
  initial:∀ z,flow z 0=z
  ode:∀ z t,t ∈ Icc 0 T → HasDerivWithinAt (flow z) (lorentzField E B (t,flow z t)) (Icc 0 T) t
  label:∀ z t,t ∈ Icc 0 T → HasFDerivAt (flow · t) (differential z t) z
  det_one:∀ z t,t ∈ Icc 0 T → (differential z t).det=1
  joint:∀ z t,t ∈ Ioo 0 T → HasStrictFDerivAt (fun p:ℝ × Phase=>flow p.2 p.1)
      ((ContinuousLinearMap.toSpanSingleton ℝ (lorentzField E B (t,flow z t))).coprod (differential z t)) (t,z)
  bijective:∀ t,t ∈ Icc 0 T → Function.Bijective (flow · t)
lemma exists_phaseFlowOn {E B:Field} {T:ℝ} (hT:0 < T) (hE:ContDiffOn ℝ 2 E (Icc 0 T ×ˢ (univ:Set Vec))) (hB:ContDiffOn ℝ 2 B (Icc 0 T ×ˢ (univ:Set Vec))):Nonempty (PhaseFlowOn E B T):=by
 obtain ⟨α,A,hα,hbij⟩:=exists_global_lorentz_flow_on_slab hT hE hB
 exact ⟨⟨α,A,fun z=>(hα z).1,fun z=>(hα z).2.1,fun z=>(hα z).2.2.1,
  fun z=>(hα z).2.2.2.1,fun z=>(hα z).2.2.2.2,hbij⟩⟩
instance phaseVolume_isAddHaarMeasure:(volume:Measure Phase).IsAddHaarMeasure:=by
 change (volume.prod volume:Measure Phase).IsAddHaarMeasure
 infer_instance
open Set Filter Metric MeasureTheory
open scoped Topology ContDiff NNReal
lemma PhaseFlowOn.continuousOn_time {E B:Field} {T:ℝ} (F:PhaseFlowOn E B T) (z:Phase):ContinuousOn (F.flow z) (Icc 0 T) :=
 fun t ht=>(F.ode z t ht).continuousWithinAt
lemma PhaseFlowOn.timelike {E B:Field} {T:ℝ} (F:PhaseFlowOn E B T) (hT:0 ≤ T) (z:Phase):∃ c:ℝ≥0,(c:ℝ) < 1 ∧ LipschitzOnWith c (fun t=>(F.flow z t).1) (Icc 0 T):=by
 have hc:ContinuousOn (fun t=>‖velocity (F.flow z t).2‖) (Icc 0 T):=((contDiff_velocity (k:=1)).continuous.comp_continuousOn (F.continuousOn_time z).snd).norm
 obtain ⟨t₀,ht₀,hmax⟩:=isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr hT) hc;refine ⟨⟨‖velocity (F.flow z t₀).2‖,norm_nonneg _⟩,norm_velocity_lt_one _,?_⟩
 apply (convex_Icc 0 T).lipschitzOnWith_of_nnnorm_hasDerivWithin_le
  (fun t ht=>(F.ode z t ht).fst)
 intro t ht
 exact_mod_cast hmax ht
lemma PhaseFlowOn.flow_inversePhase {E B:Field} {T s:ℝ} (F:PhaseFlowOn E B T) (hs:s ∈ Icc 0 T) (z:Phase):F.flow (inversePhase F.flow (s,z)) s=z:=Function.invFun_eq ((F.bijective s hs).2 z)
open Set MeasureTheory Filter
open scoped Topology ContDiff
lemma PhaseFlowOn.inverse_differential {E B:Field} {T s:ℝ} (F:PhaseFlowOn E B T) (hs:s ∈ Ioo 0 T) (z:Phase):∃ D:Phase →L[ℝ] Phase,D.det=1 ∧ HasStrictFDerivAt (inversePhase F.flow) ((ContinuousLinearMap.toSpanSingleton ℝ (-D (lorentzField E B (s,z)))).coprod D) (s,z):=by
 let y:=Function.invFun (F.flow · s) z
 have hy:F.flow y s=z:=Function.invFun_eq ((F.bijective s (Ioo_subset_Icc_self hs)).2 z)
 have hh:=hasStrictFDerivAt_inversePhase
  (fun r hr=>F.bijective r (Ioo_subset_Icc_self hr)) hs
  (F.det_one y s (Ioo_subset_Icc_self hs)) (F.joint y s hs)
 simpa only [hy] using hh
end RVM
end
end OAI
namespace OAI
noncomputable section
section
open MeasureTheory Set Filter Metric ODE
open scoped Topology ContDiff RealInnerProductSpace Pointwise NNReal
namespace RVM
def VlasovOn (f:Particle) (E B:Field) (T:ℝ):Prop:=∀ t ∈ Ioo 0 T,∀ x v,
  deriv (fun r=>f (r,x,v)) t +
   (∑ i:Fin 3,velocity v i*spatialPartial (fun y=>f (t,y,v)) x i) +
   (∑ i:Fin 3,(E (t,x)+cross (velocity v) (B (t,x))) i *
    spatialPartial (fun w=>f (t,x,w)) v i)=0
lemma PhaseFlowOn.transport {E B:Field} {T:ℝ} (F:PhaseFlowOn E B T) {f:Particle} (hf:ContDiffOn ℝ 1 f (Icc 0 T ×ˢ (univ:Set Phase))) (heq:VlasovOn f E B T) {t:ℝ} (ht:t ∈ Icc 0 T) (z:Phase):f (t,F.flow z t)=f (0,z):=by
  rcases ht.1.eq_or_lt with h | h
  · simp only [← h,F.initial]
  have hsub:Icc 0 t ⊆ Icc 0 T:=fun _ hs=>⟨hs.1,hs.2.trans ht.2⟩
  have hc:ContinuousOn (fun s=>f (s,F.flow z s)) (Icc 0 t):=hf.continuousOn.comp (continuousOn_id.prodMk ((F.continuousOn_time z).mono hsub))
      (fun _ hs=>⟨hsub hs,mem_univ _⟩)
  have hd:∀ s ∈ Ioo 0 t,HasDerivAt (fun r=>f (r,F.flow z r)) (0:ℝ) s:=by
    intro s hs;have hsT:s ∈ Ioo 0 T:=⟨hs.1,hs.2.trans_le ht.2⟩
    have hdiff:DifferentiableAt ℝ f (s,F.flow z s):=((hf (s,F.flow z s) ⟨Ioo_subset_Icc_self hsT,mem_univ _⟩).contDiffAt
        (prod_mem_nhds (Icc_mem_nhds hsT.1 hsT.2) univ_mem)).differentiableAt (by simp)
    have hode:=(F.ode z s (Ioo_subset_Icc_self hsT)).hasDerivAt (Icc_mem_nhds hsT.1 hsT.2)
    have hh:=hasDerivAt_particle_along_curve (X:=fun r=>(F.flow z r).1)
      (V:=fun r=>(F.flow z r).2) hdiff hode.fst hode.snd
    simpa only [lorentzField,lorentzPhase,heq s hsT] using hh
  obtain ⟨r,_,he⟩:=exists_hasDerivAt_eq_slope (fun s=>f (s,F.flow z s)) (fun _=>0) h hc hd
  have hnum:f (t,F.flow z t)-f (0,F.flow z 0)=0:=(div_eq_zero_iff.mp he.symm).resolve_right (sub_ne_zero.mpr (ne_of_gt h))
  simpa only [F.initial] using sub_eq_zero.mp hnum
lemma PhaseFlowOn.transport_inverse {E B:Field} {T:ℝ} (F:PhaseFlowOn E B T) {f:Particle} (hf:ContDiffOn ℝ 1 f (Icc 0 T ×ˢ (univ:Set Phase))) (heq:VlasovOn f E B T) {t:ℝ} (ht:t ∈ Icc 0 T) (z:Phase):f (t,z)=f (0,inversePhase F.flow (t,z)):=by
 have hh:=F.transport hf heq ht (inversePhase F.flow (t,z))
 simpa only [F.flow_inversePhase ht] using hh
end RVM
end
open MeasureTheory Set Filter Metric ODE
open scoped Topology ContDiff RealInnerProductSpace Pointwise NNReal
namespace RVM
structure TransportPrefix (s:Solution) (T:ℝ):Prop where
 f_smooth:ContDiffOn ℝ 1 s.f (Icc 0 T ×ˢ (univ:Set Phase))
 E_smooth:ContDiffOn ℝ 1 s.E (Icc 0 T ×ˢ (univ:Set Vec))
 B_smooth:ContDiffOn ℝ 1 s.B (Icc 0 T ×ˢ (univ:Set Vec))
 nonnegative:∀ t ∈ Icc 0 T,∀ z,0 ≤ s.f (t,z)
 compact:∃ K:Set Phase,IsCompact K ∧ ∀ t ∈ Icc 0 T,tsupport (fun z=>s.f (t,z)) ⊆ K
 vlasov:VlasovOn s.f s.E s.B T
def goodField (E B:Vec) (n:Vec):ℝ:=‖E+cross n B‖+|dot n B|
def goodFieldConeMass (s:Solution) (t:ℝ) (x:Vec):ENNReal:=∫⁻ r in Icc 0 t,∫⁻ n:Sphere,ENNReal.ofReal ((t-r)^2*goodField (s.E (r,x-(t-r) • n.1)) (s.B (r,x-(t-r) • n.1)) n.1^2) ∂sphereMeasure
structure EnergyPrefix (s:Solution) (T:ℝ):Prop extends TransportPrefix s T where
 energy_nonneg:0 ≤ s.E_cap
 phase_energy_bound:∀ {t:ℝ},t ∈ Icc 0 T → (∫⁻ z:Phase,ENNReal.ofReal (q z.2*s.f (t,z))) ≤ ENNReal.ofReal s.E_cap
 goodFieldConeMass_bound:∀ {t:ℝ},t ∈ Icc 0 T → ∀ x:Vec,goodFieldConeMass s t x ≤ ENNReal.ofReal (4*s.E_cap)
 magnetic_lintegral_bound:∀ {t:ℝ},t ∈ Icc 0 T → (∫⁻ x:Vec,ENNReal.ofReal (‖s.B (t,x)‖^2)) ≤ ENNReal.ofReal (2*s.E_cap)
def datumEnergyNumber (d:Datum):ℝ:=d.E_cap
lemma Admissible.datumEnergyNumber_nonneg {d:Datum} (hd:Admissible d):0 ≤ datumEnergyNumber d:=hd.2.2.2
structure SmoothClassicalPrefix (d:Datum) (s:Solution) (H:ℝ):Prop where
 energyPrefix:EnergyPrefix s H
 initial_f:∀ z,s.f (0,z)=d.f₀ z
 initial_energy_eq:s.E_cap=datumEnergyNumber d
namespace TransportPrefix
variable {s:Solution} {T:ℝ}
end TransportPrefix
end RVM
end
end OAI
namespace OAI.RVM
noncomputable section
open Set Filter Metric MeasureTheory ODE
open scoped ENNReal Topology ContDiff NNReal RealInnerProductSpace Pointwise
structure ReceiverCurve (T:ℝ) where
 atTime:ℝ → Phase
 ode:∀ t ∈ Icc 0 T,HasDerivWithinAt (fun r=>(atTime r).1) (velocity (atTime t).2) (Icc 0 T) t
 cont:ContinuousOn atTime (Icc 0 T)
instance {T:ℝ}:CoeFun (ReceiverCurve T) (fun _=>ℝ → Phase):=⟨ReceiverCurve.atTime⟩
lemma ReceiverCurve.timelike {T:ℝ} (z:ReceiverCurve T) (hT:0 ≤ T):∃ c:ℝ≥0,(c:ℝ) < 1 ∧ LipschitzOnWith c (fun t=>(z t).1) (Icc 0 T):=by
 have hc:ContinuousOn (fun t=>‖velocity (z t).2‖) (Icc 0 T):=((contDiff_velocity (k:=1)).continuous.comp_continuousOn z.cont.snd).norm
 obtain ⟨t₀,ht₀,hmax⟩:=isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr hT) hc;refine ⟨⟨‖velocity (z t₀).2‖,norm_nonneg _⟩,norm_velocity_lt_one _,?_⟩
 apply (convex_Icc 0 T).lipschitzOnWith_of_nnnorm_hasDerivWithin_le (fun t ht=>z.ode t ht)
 intro t ht
 exact_mod_cast hmax ht
lemma ReceiverCurve.position_contDiffOn {T:ℝ} (z:ReceiverCurve T):ContDiffOn ℝ 1 (fun t=>(z t).1) (Ioo 0 T):=by
 have hd (t:ℝ) (ht:t ∈ Ioo 0 T) :
   HasDerivWithinAt (fun t=>(z t).1) (velocity (z t).2) (Ioo 0 T) t :=
  (z.ode t (Ioo_subset_Icc_self ht)).mono Ioo_subset_Icc_self
 apply (contDiffOn_one_iff_derivWithin isOpen_Ioo.uniqueDiffOn).mpr
 refine ⟨fun t ht=>(hd t ht).differentiableWithinAt,?_⟩
 have hc:ContinuousOn (fun t=>velocity (z t).2) (Ioo 0 T):=(contDiff_velocity (k:=1)).continuous.comp_continuousOn (z.cont.snd.mono Ioo_subset_Icc_self)
 exact hc.congr (fun t ht=>(hd t ht).derivWithin (isOpen_Ioo.uniqueDiffWithinAt ht))
lemma ReceiverCurve.position_hasStrictDerivAt {T t:ℝ} (z:ReceiverCurve T) (ht:t ∈ Ioo 0 T):HasStrictDerivAt (fun r=>(z r).1) (velocity (z t).2) t:=by
 have hc:=(z.position_contDiffOn.contDiffAt (isOpen_Ioo.mem_nhds ht)).hasStrictDerivAt (by simp)
 have hd:=((z.ode t (Ioo_subset_Icc_self ht)).hasDerivAt (Icc_mem_nhds ht.1 ht.2)).deriv
 rwa [hd] at hc
lemma ReceiverCurve.arrival_strictMono {T:ℝ} (z:ReceiverCurve T) (hT:0 ≤ T) (y:Vec):StrictMonoOn (fun t=>t-‖(z t).1-y‖) (Icc 0 T):=by
  obtain ⟨c,hc,hLip⟩:=z.timelike hT;intro a ha b hb hab;have hbound:=hLip.dist_le_mul a ha b hb;rw [dist_eq_norm,Real.dist_eq,abs_of_neg (sub_neg.mpr hab)] at hbound
  have hn:‖(z b).1-y‖ ≤ ‖(z a).1-(z b).1‖+‖(z a).1-y‖:=by
    calc
      _ = ‖((z b).1-(z a).1)+((z a).1-y)‖:=by congr 1; abel
      _ ≤ ‖(z b).1-(z a).1‖+‖(z a).1-y‖:=norm_add_le _ _
      _ = _:=by rw [norm_sub_rev]
  have hp:=mul_pos (sub_pos.mpr hc) (sub_pos.mpr hab);nlinarith
def receiverRadialDomain (s T:ℝ):Set Vec:={w | 0 < ‖w‖ ∧ s+‖w‖ < T}
def receiverRadial (z:ℝ → Phase) (s:ℝ) (w:Vec):Vec:=(z (s+‖w‖)).1-w
lemma isOpen_receiverRadialDomain (s T:ℝ):IsOpen (receiverRadialDomain s T):=(isOpen_lt continuous_const continuous_norm).inter
  (isOpen_lt (continuous_const.add continuous_norm) continuous_const)
lemma receiver_time_mem {s T:ℝ} (hs:0 ≤ s) {w:Vec} (hw:w ∈ receiverRadialDomain s T):s+‖w‖ ∈ Ioo 0 T:=by
 constructor <;> linarith [hw.1,hw.2]
lemma ReceiverCurve.receiver_injective {T s:ℝ} (z:ReceiverCurve T) (hs:s ∈ Icc 0 T):InjOn (receiverRadial z s) (receiverRadialDomain s T):=by
 intro a ha b hb hab;have hta:=Ioo_subset_Icc_self (receiver_time_mem hs.1 ha);have htb:=Ioo_subset_Icc_self (receiver_time_mem hs.1 hb)
 let y:=receiverRadial z s a
 have hya:(z (s+‖a‖)).1-y=a:=by dsimp [y,receiverRadial];abel
 have hyb:(z (s+‖b‖)).1-y=b:=by
  change (z (s+‖b‖)).1-receiverRadial z s a=b;rw [hab];unfold receiverRadial;abel
 have he:s+‖a‖=s+‖b‖:=by
  apply (z.arrival_strictMono (hs.1.trans hs.2) y).injOn hta htb;dsimp only;rw [hya,hyb];ring
 rw [← hya,← hyb,he]
lemma ReceiverCurve.exists_arrival {T s:ℝ} (z:ReceiverCurve T) (hs:s ∈ Icc 0 T) {y:Vec} (hy:‖(z T).1-y‖ < T-s):∃! t:ℝ,t ∈ Icc s T ∧ t-‖(z t).1-y‖=s:=by
 have hsub:Icc s T ⊆ Icc 0 T:=fun _ ht=>⟨hs.1.trans ht.1,ht.2⟩
 have hc:ContinuousOn (fun t=>t-‖(z t).1-y‖) (Icc s T):=continuousOn_id.sub (((z.cont.mono hsub).fst.sub continuousOn_const).norm)
 have hstart:s-‖(z s).1-y‖ ≤ s:=sub_le_self _ (norm_nonneg _)
 have hend:s ≤ T-‖(z T).1-y‖:=by linarith
 obtain ⟨t,ht,he⟩:=intermediate_value_Icc hs.2 hc ⟨hstart,hend⟩;refine ⟨t,⟨ht,he⟩,?_⟩
 intro r hr;apply (z.arrival_strictMono (hs.1.trans hs.2) y).injOn (hsub hr.1) (hsub ht);exact hr.2.trans he.symm
lemma ReceiverCurve.receiver_image {T s:ℝ} (z:ReceiverCurve T) (hs:s ∈ Icc 0 T):receiverRadial z s '' receiverRadialDomain s T=ball (z T).1 (T-s) \ {(z s).1}:=by
 ext y;constructor
 ·rintro ⟨w,hw,rfl⟩
  let t:=s+‖w‖
  let y:=receiverRadial z s w
  have ht:t ∈ Ioo 0 T:=receiver_time_mem hs.1 hw
  have hst:s < t:=by dsimp [t];linarith [hw.1]
  have he:t-‖(z t).1-y‖=s:=by
   have hh:(z t).1-y=w:=by dsimp [y,receiverRadial,t];abel
   rw [hh];dsimp [t];ring
  have hm:=z.arrival_strictMono (hs.1.trans hs.2) y;constructor
  ·have hh:=hm (Ioo_subset_Icc_self ht) ⟨hs.1.trans hs.2,le_rfl⟩ ht.2
   dsimp only at hh;rw [he] at hh;rw [mem_ball,dist_eq_norm,norm_sub_rev];linarith
  ·intro hh
   change y=(z s).1 at hh;have hh':=hm hs (Ioo_subset_Icc_self ht) hst;dsimp only at hh';rw [he,hh,sub_self,norm_zero,sub_zero] at hh';exact (lt_irrefl s) hh'
 ·rintro ⟨hy,hn⟩
  have hy':‖(z T).1-y‖ < T-s:=by simpa only [mem_ball,dist_eq_norm,norm_sub_rev] using hy
  obtain ⟨t,⟨ht,he⟩,_⟩:=z.exists_arrival hs hy'
  have hst:s < t:=by
   by_contra h
   have ht':t=s:=le_antisymm (le_of_not_gt h) ht.1;rw [ht'] at he
   have hh:‖(z s).1-y‖=0:=by linarith
   exact hn (sub_eq_zero.mp (norm_eq_zero.mp hh)).symm
  have htT:t < T:=by
   by_contra h
   have ht':t=T:=le_antisymm ht.2 (le_of_not_gt h);rw [ht'] at he;linarith
  let w:=(z t).1-y
  have hw:s+‖w‖=t:=by dsimp [w];linarith
  refine ⟨w,⟨by dsimp [w];linarith,by rw [hw];exact htT⟩,?_⟩
  unfold receiverRadial;rw [hw];dsimp [w];abel
lemma ReceiverCurve.receiver_differential {T s:ℝ} (z:ReceiverCurve T) (hs:0 ≤ s) {w:Vec} (hw:w ∈ receiverRadialDomain s T):HasFDerivAt (receiverRadial z s) ((ContinuousLinearMap.toSpanSingleton ℝ (velocity (z (s+‖w‖)).2)).comp (innerSL ℝ (‖w‖⁻¹ • w))-ContinuousLinearMap.id ℝ Vec) w:=by
 have ht:=receiver_time_mem hs hw
 have hX:HasDerivAt (fun t=>(z t).1) (velocity (z (s+‖w‖)).2) (s+‖w‖):=(z.ode _ (Ioo_subset_Icc_self ht)).hasDerivAt (Icc_mem_nhds ht.1 ht.2)
 have hn:=(hasStrictFDerivAt_norm_nonzero (norm_ne_zero_iff.mp (ne_of_gt hw.1))).hasFDerivAt
 convert! (hX.hasFDerivAt.comp w (hn.const_add s)).sub (hasFDerivAt_id w) using 1
lemma ReceiverCurve.receiver_jacobian {T s:ℝ} (z:ReceiverCurve T) (hs:0 ≤ s) {w:Vec} (hw:w ∈ receiverRadialDomain s T):|(fderiv ℝ (receiverRadial z s) w).det|=1-dot (‖w‖⁻¹ • w) (velocity (z (s+‖w‖)).2):=by
 rw [(z.receiver_differential hs hw).fderiv]
 let v:=velocity (z (s+‖w‖)).2
 let ℓ:=innerSL ℝ (‖w‖⁻¹ • w)
 have hd:=determinant_retarded_graph (D:=ContinuousLinearMap.id ℝ Vec) (by exact LinearMap.det_id) v ℓ
 simp only [ContinuousLinearMap.id_comp] at hd
 have he:(ContinuousLinearMap.toSpanSingleton ℝ v).comp ℓ-ContinuousLinearMap.id ℝ Vec =
   -((ContinuousLinearMap.id ℝ Vec)-(ContinuousLinearMap.toSpanSingleton ℝ v).comp ℓ):=by abel
 have hneg (A:Vec →L[ℝ] Vec):|(-A).det|=|A.det|:=by
  change |LinearMap.det (-A.toLinearMap)|=|LinearMap.det A.toLinearMap|
  rw [← neg_one_smul ℝ A.toLinearMap,LinearMap.det_smul,abs_mul,abs_pow];norm_num
 change |((ContinuousLinearMap.toSpanSingleton ℝ v).comp ℓ-ContinuousLinearMap.id ℝ Vec).det|=_
 rw [he,hneg,hd]
 change |1-inner ℝ (‖w‖⁻¹ • w) v|=_
 rw [← dot_eq_inner,abs_of_pos];apply cone_denom_pos
 simpa only [sub_zero] using norm_coneDirection (x:=w) (y:=0) (norm_ne_zero_iff.mp (ne_of_gt hw.1))
def branchDomain (α:Phase → ℝ → Phase) (zX:ℝ → Phase) (zY:Phase) (T:ℝ):Set ℝ :=
 {s | s ∈ Ioo 0 T ∧ s+‖(zX T).1-(α zY s).1‖ < T}
def branchTime (α:Phase → ℝ → Phase) (zX:ℝ → Phase) (zY:Phase) (T s:ℝ):ℝ :=
 by
  classical
  exact if h:∃ t,t ∈ Icc s T ∧ t-s=‖(zX t).1-(α zY s).1‖ then h.choose else 0
lemma PhaseFlowOn.branch_spec {E B:Field} {T s:ℝ} (F:PhaseFlowOn E B T) (zX:ReceiverCurve T) (zY:Phase) (hs:s ∈ branchDomain F.flow zX zY T):branchTime F.flow zX zY T s ∈ Icc s T ∧ branchTime F.flow zX zY T s-s=‖(zX (branchTime F.flow zX zY T s)).1-(F.flow zY s).1‖:=by
 classical
 have hy:‖(zX T).1-(F.flow zY s).1‖ < T-s:=by linarith [hs.2]
 obtain ⟨t,⟨ht,he⟩,_⟩:=zX.exists_arrival (Ioo_subset_Icc_self hs.1) hy
 have hex:∃ t,t ∈ Icc s T ∧ t-s=‖(zX t).1-(F.flow zY s).1‖ :=
  ⟨t,ht,by linarith⟩
 simpa only [branchTime,dite_eq_left hex] using hex.choose_spec
lemma PhaseFlowOn.branch_unique {E B:Field} {T s t:ℝ} (F:PhaseFlowOn E B T) (zX:ReceiverCurve T) (zY:Phase) (hs:s ∈ branchDomain F.flow zX zY T) (ht:t ∈ Icc s T) (he:t-s=‖(zX t).1-(F.flow zY s).1‖):t=branchTime F.flow zX zY T s:=by
 obtain ⟨hσ,hcone⟩:=F.branch_spec zX zY hs;apply (zX.arrival_strictMono (hs.1.1.le.trans hs.1.2.le) (F.flow zY s).1).injOn ⟨hs.1.1.le.trans ht.1,ht.2⟩ ⟨hs.1.1.le.trans hσ.1,hσ.2⟩;dsimp only;linarith
lemma PhaseFlowOn.branch_time_mem {E B:Field} {T s:ℝ} (F:PhaseFlowOn E B T) (zX:ReceiverCurve T) (zY:Phase) (hs:s ∈ branchDomain F.flow zX zY T) (hne:(zX s).1 ≠ (F.flow zY s).1):s < branchTime F.flow zX zY T s ∧ branchTime F.flow zX zY T s < T:=by
 obtain ⟨ht,he⟩:=F.branch_spec zX zY hs;constructor
 ·by_contra h
  have hts:=le_antisymm (le_of_not_gt h) ht.1;rw [hts,sub_self] at he;exact hne (sub_eq_zero.mp (norm_eq_zero.mp he.symm))
 ·by_contra h
  have htT:=le_antisymm ht.2 (le_of_not_gt h);rw [htT] at he;linarith [hs.2]
lemma exists_continuous_scalar_root {W:Type*} [NormedAddCommGroup W] [NormedSpace ℝ W] [CompleteSpace W] {H:ℝ × W → ℝ} {L:(ℝ × W) →L[ℝ] ℝ} {t:ℝ} {p:W} (hH:HasStrictFDerivAt H L (t,p)) (hzero:H (t,p)=0) (hk:L (1,0) ≠ 0):∃ τ:W → ℝ,τ p=t ∧ ContinuousAt τ p ∧ ∀ᶠ q in 𝓝 p,H (τ q,q)=0:=by
 have hL (x:ℝ × W):L x=x.1*L (1,0)+L (0,x.2):=by
  have he:x=x.1 • (1,(0:W))+(0,x.2):=by ext <;> simp
  conv_lhs=>rw [he]
  rw [map_add,map_smul,smul_eq_mul]
 let A:(ℝ × W) →L[ℝ] (ℝ × W):=L.prod (ContinuousLinearMap.snd ℝ ℝ W)
 have hi:Function.Injective A:=by
  intro x y h;have hh:L x=L y:=congrArg Prod.fst h
  have he:x.2=y.2:=by
   have he:=congrArg Prod.snd h;exact he
  rw [hL x,hL y,he] at hh;have hf:x.1=y.1:=(mul_right_cancel₀ hk) (add_right_cancel hh);exact Prod.ext hf he
 have hs:Function.Surjective A:=by
  intro y;refine ⟨((y.1-L (0,y.2))/L (1,0),y.2),?_⟩
  apply Prod.ext
  ·change L ((y.1-L (0,y.2))/L (1,0),y.2)=y.1
   rw [hL];dsimp only;field_simp;ring
  ·rfl
 let e:(ℝ × W) ≃L[ℝ] (ℝ × W):=ContinuousLinearEquiv.ofBijective A
  (LinearMap.ker_eq_bot.mpr hi) (LinearMap.range_eq_top.mpr hs)
 let Φ:ℝ × W → ℝ × W:=fun z=>(H z,z.2)
 have hΦ:HasStrictFDerivAt Φ (e:(ℝ × W) →L[ℝ] (ℝ × W)) (t,p):=hH.prodMk hasStrictFDerivAt_snd
 let Z:=hΦ.localInverse Φ e (t,p)
 have hZ:HasStrictFDerivAt Z (e.symm:(ℝ × W) →L[ℝ] (ℝ × W)) (0,p):=by
  simpa only [Φ,hzero] using hΦ.to_localInverse
 have hZ₀:Z (0,p)=(t,p):=by
  simpa only [Φ,hzero] using hΦ.localInverse_apply_image
 let τ:W → ℝ:=fun q=>(Z (0,q)).1
 have hc:ContinuousAt (fun q:W=>((0:ℝ),q)) p:=continuousAt_const.prodMk continuousAt_id
 refine ⟨τ,congrArg Prod.fst hZ₀,hZ.continuousAt.fst.comp hc,?_⟩
 have hev:∀ᶠ z in 𝓝 (0,p),Φ (Z z)=z:=by
  simpa only [Φ,hzero] using hΦ.eventually_right_inverse
 filter_upwards [hc.eventually hev] with q hq
 have he:(Z (0,q)).2=q:=congrArg Prod.snd hq;have hh:H (Z (0,q))=0:=congrArg Prod.fst hq;have hz:Z (0,q)=(τ q,q):=Prod.ext rfl he
 rwa [hz] at hh
def jointBranchDomain (α:Phase → ℝ → Phase) (zX:ℝ → Phase) (T:ℝ):Set (ℝ × Phase) :=
 {p | p.1 ∈ branchDomain α zX p.2 T ∧ (zX p.1).1 ≠ (α p.2 p.1).1}
lemma PhaseFlowOn.joint_position_continuousAt {E B:Field} {T:ℝ} (F:PhaseFlowOn E B T) {p:ℝ × Phase} (hp:p.1 ∈ Ioo 0 T):ContinuousAt (fun q:ℝ × Phase=>(F.flow q.2 q.1).1) p:=(F.joint p.2 p.1 hp).continuousAt.fst
lemma PhaseFlowOn.isOpen_jointBranchDomain {E B:Field} {T:ℝ} (F:PhaseFlowOn E B T) (zX:ReceiverCurve T):IsOpen (jointBranchDomain F.flow zX T):=by
 apply isOpen_iff_mem_nhds.mpr;intro p hp;have hY:=F.joint_position_continuousAt hp.1.1
 have hX:ContinuousAt (fun q:ℝ × Phase=>(zX q.1).1) p:=((zX.cont.fst.continuousAt (Icc_mem_nhds hp.1.1.1 hp.1.1.2)).comp
   continuousAt_fst)
 have hd:ContinuousAt (fun q:ℝ × Phase=>q.1+‖(zX T).1-(F.flow q.2 q.1).1‖) p:=continuousAt_fst.add ((continuousAt_const.sub hY).norm)
 have ht:∀ᶠ q:ℝ × Phase in 𝓝 p,q.1 ∈ Ioo 0 T:=continuousAt_fst.eventually (isOpen_Ioo.mem_nhds hp.1.1);have hb:=hd.eventually (isOpen_Iio.mem_nhds hp.1.2);have hn:=(hX.sub hY).eventually (isOpen_compl_singleton.mem_nhds (sub_ne_zero.mpr hp.2))
 filter_upwards [ht,hb,hn] with q hq hqt hqn
 exact ⟨⟨hq,hqt⟩,sub_ne_zero.mp hqn⟩
lemma PhaseFlowOn.joint_branch_continuousAt {E B:Field} {T:ℝ} (F:PhaseFlowOn E B T) (zX:ReceiverCurve T) {p:ℝ × Phase} (hp:p ∈ jointBranchDomain F.flow zX T):ContinuousAt (fun q:ℝ × Phase=>branchTime F.flow zX q.2 T q.1) p:=by
 let t:=branchTime F.flow zX p.2 T p.1
 have ht:=F.branch_time_mem zX p.2 hp.1 hp.2;have hti:t ∈ Ioo 0 T:=⟨hp.1.1.1.trans ht.1,ht.2⟩;have hspec:=(F.branch_spec zX p.2 hp.1).2
 have hxy:(zX t).1 ≠ (F.flow p.2 p.1).1:=by
  intro he;rw [he,sub_self,norm_zero] at hspec;linarith [ht.1]
 let H:ℝ × (ℝ × Phase) → ℝ:=fun q=>q.1-q.2.1-‖(zX q.1).1-(F.flow q.2.2 q.2.1).1‖
 have hparam:HasStrictFDerivAt (fun q:ℝ × (ℝ × Phase)=>q.2)
   (ContinuousLinearMap.snd ℝ ℝ (ℝ × Phase)) (t,p):=hasStrictFDerivAt_snd
 have htproj:HasStrictFDerivAt (fun q:ℝ × (ℝ × Phase)=>q.1)
   (ContinuousLinearMap.fst ℝ ℝ (ℝ × Phase)) (t,p):=hasStrictFDerivAt_fst
 have hX:HasStrictFDerivAt (fun q:ℝ × (ℝ × Phase)=>(zX q.1).1)
   ((ContinuousLinearMap.toSpanSingleton ℝ (velocity (zX t).2)).comp (ContinuousLinearMap.fst ℝ ℝ (ℝ × Phase))) (t,p) :=
  (zX.position_hasStrictDerivAt hti).hasStrictFDerivAt.comp (t,p) htproj
 have hY:HasStrictFDerivAt (fun q:ℝ × (ℝ × Phase)=>(F.flow q.2.2 q.2.1).1)
   _ (t,p):=((F.joint p.2 p.1 hp.1.1).comp (t,p) hparam).fst
 have hN:=(hasStrictFDerivAt_norm_nonzero (sub_ne_zero.mpr hxy)).comp (t,p) (hX.sub hY)
 have hsproj:HasStrictFDerivAt (fun q:ℝ × (ℝ × Phase)=>q.2.1)
   ((ContinuousLinearMap.fst ℝ ℝ Phase).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × Phase))) (t,p) :=
  hasStrictFDerivAt_fst.comp (t,p) hparam
 have hH:=(htproj.sub hsproj).sub hN
 have hroot:∃ L:(ℝ × (ℝ × Phase)) →L[ℝ] ℝ,
   HasStrictFDerivAt H L (t,p) ∧ L (1,0) =
    1-dot (‖(zX t).1-(F.flow p.2 p.1).1‖⁻¹ • ((zX t).1-(F.flow p.2 p.1).1)) (velocity (zX t).2):=by
  refine ⟨_,hH,?_⟩
  change 1-(0:ℝ)-inner ℝ (‖(zX t).1-(F.flow p.2 p.1).1‖⁻¹ • ((zX t).1-(F.flow p.2 p.1).1)) ((1:ℝ) • velocity (zX t).2-(((0:ℝ) • lorentzField E B (p.1,F.flow p.2 p.1)+F.differential p.2 p.1 0).1))=_;simp only [map_zero,one_smul,zero_smul,add_zero,Prod.fst_zero,sub_zero,← dot_eq_inner]
 obtain ⟨L,hL,hk⟩:=hroot
 have hkne:L (1,0) ≠ 0:=by rw [hk];exact ne_of_gt (cone_deficit_positive hxy (zX t).2)
 obtain ⟨τ,hτ,hτc,hev⟩:=exists_continuous_scalar_root hL (by dsimp [H];linarith) hkne
 have hle:∀ᶠ q in 𝓝 p,q.1 < τ q ∧ τ q < T:=by
  have hpos:0 < τ p-p.1:=by rw [hτ];exact sub_pos.mpr ht.1
  have h1:∀ᶠ q in 𝓝 p,0 < τ q-q.1:=(hτc.sub continuousAt_fst).eventually (isOpen_Ioi.mem_nhds hpos)
  have hend:τ p < T:=by rw [hτ];exact ht.2
  have h2:=hτc.eventually (isOpen_Iio.mem_nhds hend)
  filter_upwards [h1,h2] with q hq hqT
  exact ⟨sub_pos.mp hq,hqT⟩
 apply hτc.congr_of_eventuallyEq
 filter_upwards [hev,hle,(F.isOpen_jointBranchDomain zX).mem_nhds hp] with q hq hqt hqd
 exact (F.branch_unique zX q.2 hqd.1 ⟨hqt.1.le,hqt.2.le⟩ (by change H (τ q,q)=0 at hq;dsimp [H] at hq;linarith)).symm
lemma PhaseFlowOn.measurable_joint_flow_zero {E B:Field} {T:ℝ} (F:PhaseFlowOn E B T):Measurable ((Ioo 0 T ×ˢ (univ:Set Phase)).indicator (fun p:ℝ × Phase=>F.flow p.2 p.1)):=by
 classical
 have hc:ContinuousOn (fun p:ℝ × Phase=>F.flow p.2 p.1)
   (Ioo 0 T ×ˢ (univ:Set Phase)) :=
  fun p hp=>(F.joint p.2 p.1 hp.1).continuousAt.continuousWithinAt
 have hh:=hc.measurable_piecewise
  (continuousOn_const (c:=(0:Phase))) (measurableSet_Ioo.prod MeasurableSet.univ)
 convert hh using 1
 funext p
 by_cases hp:p ∈ Ioo 0 T ×ˢ (univ:Set Phase) <;>
  simp [Set.indicator,Set.piecewise,hp]
def labelOccupation (f₀:Phase → ℝ) (H:Phase → Set ℝ):ENNReal:=∫⁻ z,ENNReal.ofReal (f₀ z)*volume (H z)
lemma lintegral_radial_measure {f:ℝ → ENNReal} (hf:Measurable f):(∫⁻ r:Ioi (0:ℝ),f r ∂Measure.volumeIoiPow 2)=∫⁻ r in Ioi (0:ℝ),ENNReal.ofReal (r^2)*f r:=by
  have hpow:Measurable (fun r:Ioi (0:ℝ)=>ENNReal.ofReal (r.1^2)):=(measurable_subtype_coe.pow_const 2).ennreal_ofReal
  calc
    _ = ∫⁻ r:Ioi (0:ℝ),ENNReal.ofReal (r.1^2)*f r.1 ∂volume.comap Subtype.val := lintegral_withDensity_eq_lintegral_mul _ hpow (hf.comp measurable_subtype_coe)
    _ = _:=lintegral_subtype_comap (μ:=volume) measurableSet_Ioi
      (fun r:ℝ=>ENNReal.ofReal (r^2)*f r)
lemma lintegral_polar {f:Vec → ENNReal} (hf:Measurable f):(∫⁻ y:Vec,f y)=∫⁻ n:Sphere,∫⁻ r in Ioi (0:ℝ),ENNReal.ofReal (r^2)*f (r • n.1) ∂volume ∂sphereMeasure:=by
  calc
    _ = ∫⁻ z:({0}ᶜ:Set Vec),f z.1 ∂volume.comap Subtype.val:=by
      rw [lintegral_subtype_comap (measurableSet_singleton _).compl f,restrict_compl_singleton]
    _ = ∫⁻ p:Sphere × Ioi (0:ℝ),f (p.2.1 • p.1.1)
        ∂sphereMeasure.prod (Measure.volumeIoiPow 2):=by
      have h:=(volume:Measure Vec).measurePreserving_homeomorphUnitSphereProd.lintegral_comp_emb
        (Homeomorph.measurableEmbedding _)
        (fun p=>f (((homeomorphUnitSphereProd Vec).symm p).1))
      simpa only [Homeomorph.symm_apply_apply,homeomorphUnitSphereProd_symm_apply_coe,finrank_euclideanSpace_fin,Nat.reduceSub] using h
    _ = ∫⁻ n:Sphere,∫⁻ r:Ioi (0:ℝ),f (r.1 • n.1) ∂Measure.volumeIoiPow 2
        ∂sphereMeasure:=by
      apply lintegral_prod;exact (hf.comp ((measurable_subtype_coe.comp measurable_snd).smul (measurable_subtype_coe.comp measurable_fst))).aemeasurable
    _ = _:=by
      apply lintegral_congr;intro n;exact lintegral_radial_measure (hf.comp (measurable_id.smul_const _))
lemma ReceiverCurve.receiver_lintegral {T s:ℝ} (z:ReceiverCurve T) (hs:s ∈ Icc 0 T) (g:Vec → ENNReal):∫⁻ y in ball (z T).1 (T-s),g y=∫⁻ w in receiverRadialDomain s T,ENNReal.ofReal (1-dot (‖w‖⁻¹ • w) (velocity (z (s+‖w‖)).2))*g (receiverRadial z s w):=by
  have hd:∀ w ∈ receiverRadialDomain s T,
      HasFDerivWithinAt (receiverRadial z s) (fderiv ℝ (receiverRadial z s) w) (receiverRadialDomain s T) w :=
    fun w hw=>(z.receiver_differential hs.1 hw).differentiableAt.hasFDerivAt.hasFDerivWithinAt
  calc
    _ = ∫⁻ y in receiverRadial z s '' receiverRadialDomain s T,g y:=by
      apply setLIntegral_congr;rw [z.receiver_image hs];exact (sdiff_null_ae_eq_self (measure_singleton (z s).1)).symm
    _ = ∫⁻ w in receiverRadialDomain s T,
        ENNReal.ofReal |(fderiv ℝ (receiverRadial z s) w).det| * g (receiverRadial z s w) :=
      lintegral_image_eq_lintegral_abs_det_fderiv_mul volume (isOpen_receiverRadialDomain s T).measurableSet hd (z.receiver_injective hs) g
    _ = _:=by
      apply setLIntegral_congr_fun (isOpen_receiverRadialDomain s T).measurableSet;intro w hw;dsimp only;rw [z.receiver_jacobian hs.1 hw]
lemma PhaseFlowOn.lintegral_comp {E B:Field} {T t:ℝ} (F:PhaseFlowOn E B T) (ht:t ∈ Icc 0 T) (g:Phase → ENNReal):∫⁻ z,g (F.flow z t)=∫⁻ z,g z:=by
 have hh:=lintegral_image_eq_lintegral_abs_det_fderiv_mul volume
  (s:=univ) MeasurableSet.univ
  (fun z _=>(F.label z t ht).hasFDerivWithinAt) (F.bijective t ht).1.injOn g
 simpa only [Set.image_univ,(F.bijective t ht).2.range_eq,setLIntegral_univ,F.det_one _ _ ht,abs_one,ENNReal.ofReal_one,one_mul] using hh.symm
lemma label_hit_tonelli {f₀:Phase → ℝ} (hf₀:Measurable f₀) {H:Set (ℝ × Phase)} (hH:MeasurableSet H):(∫⁻ s:ℝ,∫⁻ z:Phase,H.indicator (fun p:ℝ × Phase=>ENNReal.ofReal (f₀ p.2)) (s,z))=∫⁻ z:Phase,ENNReal.ofReal (f₀ z)*volume {s:ℝ | (s,z) ∈ H}:=by
  have hm:Measurable (H.indicator (fun p:ℝ × Phase=>ENNReal.ofReal (f₀ p.2))):=((hf₀.comp measurable_snd).ennreal_ofReal).indicator hH
  rw [lintegral_lintegral_swap (f:=fun s z=>H.indicator
    (fun p:ℝ × Phase=>ENNReal.ofReal (f₀ p.2)) (s,z)) hm.aemeasurable]
  apply lintegral_congr;intro z
  have hs:MeasurableSet {s:ℝ | (s,z) ∈ H}:=hH.preimage (measurable_id.prodMk measurable_const)
  calc
    _ = ∫⁻ s:ℝ,ENNReal.ofReal (f₀ z)*{s:ℝ | (s,z) ∈ H}.indicator 1 s:=by
      apply lintegral_congr;intro s
      by_cases h:(s,z) ∈ H <;> simp [Set.indicator,h]
    _ = _:=by
      rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,lintegral_indicator_one hs]
lemma PhaseFlowOn.transport_weight_lintegral {E B:Field} {T:ℝ} (F:PhaseFlowOn E B T) {f:Particle} (hf:ContDiffOn ℝ 1 f (Icc 0 T ×ˢ (univ:Set Phase))) (heq:VlasovOn f E B T) {t:ℝ} (ht:t ∈ Icc 0 T) (g:Phase → ENNReal):(∫⁻ z,ENNReal.ofReal (f (t,z))*g z)=∫⁻ z,ENNReal.ofReal (f (0,z))*g (F.flow z t):=by
 rw [← F.lintegral_comp ht (fun z=>ENNReal.ofReal (f (t,z))*g z)]
 apply lintegral_congr;intro z;rw [F.transport hf heq ht]
def phaseHits (α:Phase → ℝ → Phase) (T:ℝ) (H:Set (ℝ × Phase)):Set (ℝ × Phase) :=
 {p | p.1 ∈ Ioo 0 T ∧ (p.1,α p.2 p.1) ∈ H}
lemma PhaseFlowOn.measurable_phaseHits {E B:Field} {T:ℝ} (F:PhaseFlowOn E B T) {H:Set (ℝ × Phase)} (hH:MeasurableSet H):MeasurableSet (phaseHits F.flow T H):=by
 let α₀:=(Ioo 0 T ×ˢ (univ:Set Phase)).indicator (fun p:ℝ × Phase=>F.flow p.2 p.1)
 have hm:Measurable (fun p:ℝ × Phase=>(p.1,α₀ p)):=measurable_fst.prodMk F.measurable_joint_flow_zero
 have he:phaseHits F.flow T H=(Ioo 0 T ×ˢ (univ:Set Phase)) ∩
   (fun p:ℝ × Phase=>(p.1,α₀ p)) ⁻¹' H:=by
  ext p
  by_cases hp:p.1 ∈ Ioo 0 T
  ·simp only [phaseHits,mem_ofPred_eq,hp,true_and,mem_inter_iff,mem_prod,
    mem_univ,and_true,mem_preimage,α₀,Set.indicator_of_mem (show p ∈ Ioo 0 T ×ˢ (univ:Set Phase) from ⟨hp,mem_univ _⟩)]
  ·simp only [phaseHits,mem_ofPred_eq,hp,false_and,mem_inter_iff,mem_prod,mem_univ,and_true]
 rw [he];exact (measurableSet_Ioo.prod MeasurableSet.univ).inter (hH.preimage hm)
lemma PhaseFlowOn.phase_occupation_identity {E B:Field} {T:ℝ} (F:PhaseFlowOn E B T) (hT:0 ≤ T) {f:Particle} (hf:ContDiffOn ℝ 1 f (Icc 0 T ×ˢ (univ:Set Phase))) (heq:VlasovOn f E B T) {H:Set (ℝ × Phase)} (hH:MeasurableSet H):(∫⁻ t in Ioo 0 T,∫⁻ z:Phase,H.indicator (fun p=>ENNReal.ofReal (f p)) (t,z))=labelOccupation (fun z=>f (0,z)) (fun z=>{t | (t,z) ∈ phaseHits F.flow T H}):=by
  have hf₀:Measurable (fun z:Phase=>f (0,z)):=(hf.continuousOn.comp_continuous (continuous_const.prodMk continuous_id)
      (fun _=>⟨⟨le_rfl,hT⟩,mem_univ _⟩)).measurable
  have hfixed (t:ℝ) (ht:t ∈ Ioo 0 T) :
      (∫⁻ z:Phase,H.indicator (fun p=>ENNReal.ofReal (f p)) (t,z)) =
        ∫⁻ z:Phase,(phaseHits F.flow T H).indicator
          (fun p:ℝ × Phase=>ENNReal.ofReal (f (0,p.2))) (t,z):=by
    calc
      _ = ∫⁻ z:Phase,ENNReal.ofReal (f (t,z))*H.indicator 1 (t,z):=by
        apply lintegral_congr;intro z
        by_cases h:(t,z) ∈ H <;> simp [Set.indicator,h]
      _ = ∫⁻ z:Phase,ENNReal.ofReal (f (0,z))*H.indicator 1 (t,F.flow z t) := F.transport_weight_lintegral hf heq (Ioo_subset_Icc_self ht) _
      _ = _:=by
        apply lintegral_congr;intro z
        by_cases h:(t,F.flow z t) ∈ H
        · rw [Set.indicator_of_mem h,Set.indicator_of_mem
              (show (t,z) ∈ phaseHits F.flow T H from ⟨ht,h⟩)]
          simp
        · rw [Set.indicator_of_notMem h,Set.indicator_of_notMem
              (show (t,z) ∉ phaseHits F.flow T H from fun hh=>h hh.2)]
          simp
  calc
    _ = ∫⁻ t:ℝ,∫⁻ z:Phase,(phaseHits F.flow T H).indicator
        (fun p:ℝ × Phase=>ENNReal.ofReal (f (0,p.2))) (t,z):=by
      rw [← lintegral_indicator measurableSet_Ioo];apply lintegral_congr;intro t
      by_cases ht:t ∈ Ioo 0 T
      · rw [Set.indicator_of_mem ht]
        exact hfixed t ht
      · rw [Set.indicator_of_notMem ht]
        symm
        calc
          _ = ∫⁻ _z:Phase,(0:ENNReal):=by
            apply lintegral_congr;intro z
            exact Set.indicator_of_notMem (fun h=>ht h.1) _
          _ = _:=lintegral_zero
    _ = _:=label_hit_tonelli hf₀ (F.measurable_phaseHits hH)
lemma PhaseFlowOn.position_lipschitz {E B:Field} {T:ℝ} (F:PhaseFlowOn E B T) (z:Phase):LipschitzOnWith 1 (fun t=>(F.flow z t).1) (Icc 0 T):=by
 apply (convex_Icc 0 T).lipschitzOnWith_of_nnnorm_hasDerivWithin_le
  (fun t ht=>(F.ode z t ht).fst)
 intro t _
 exact_mod_cast (norm_velocity_lt_one (F.flow z t).2).le
lemma PhaseFlowOn.continuousOn_joint {E B:Field} {T:ℝ} (F:PhaseFlowOn E B T) (hT:0≤T) (hE:ContinuousOn E (Icc 0 T ×ˢ (univ:Set Vec))) (hB:ContinuousOn B (Icc 0 T ×ˢ (univ:Set Vec))):ContinuousOn (fun p:ℝ × Phase=>F.flow p.2 p.1) (Icc 0 T ×ˢ (univ:Set Phase)):=by
  intro p hp;obtain ⟨M,hM⟩:=(isCompact_Icc.prod (isCompact_closedBall p.2.1 (T+1))).bddAbove_image ((hE.norm.add hB.norm).mono (prod_mono Subset.rfl (subset_univ _)))
  let L:ℝ≥0:=⟨max 1 M,zero_le_one.trans (le_max_left _ _)⟩
  have hpos (z:Phase) (hz:z ∈ ball p.2 (1/2:ℝ)) (t:ℝ) (ht:t ∈ Icc 0 T) :
      (F.flow z t).1 ∈ closedBall p.2.1 (T+1):=by
    have hh:=(F.position_lipschitz z).dist_le_mul t ht 0 ⟨le_rfl,hT⟩;simp only [F.initial,NNReal.coe_one,one_mul,Real.dist_eq,sub_zero,abs_of_nonneg ht.1] at hh;have hz':dist z.1 p.2.1 < (1/2:ℝ):=(le_max_left _ _).trans_lt hz
    exact (dist_triangle _ z.1 _).trans (add_le_add hh hz'.le) |>.trans (by linarith [ht.2])
  have hLip (z:Phase) (hz:z ∈ ball p.2 (1/2:ℝ)) :
      LipschitzOnWith L (F.flow z) (Icc 0 T):=by
    apply (convex_Icc 0 T).lipschitzOnWith_of_nnnorm_hasDerivWithin_le (F.ode z);intro t ht;apply NNReal.coe_le_coe.mp;change ‖lorentzField E B (t,F.flow z t)‖ ≤ max 1 M;rw [lorentzField,lorentzPhase,Prod.norm_def];apply max_le
    · exact (norm_velocity_lt_one _).le.trans (le_max_left _ _)
    · calc
        _ ≤ ‖E (t,(F.flow z t).1)‖+‖B (t,(F.flow z t).1)‖:=by
          exact (norm_add_le _ _).trans (add_le_add le_rfl ((norm_cross_le _ _).trans (mul_le_of_le_one_left (norm_nonneg _) (norm_velocity_lt_one _).le)))
        _ ≤ M:=hM ⟨(t,(F.flow z t).1),⟨ht,hpos z hz t ht⟩,rfl⟩
        _ ≤ _:=le_max_right _ _
  have hc:ContinuousAt (fun z=>F.flow z p.1) p.2:=(F.label p.2 p.1 hp.1).continuousAt
  rw [Metric.continuousWithinAt_iff];intro ε hε
  obtain ⟨δ,hδ,hlabel⟩:=Metric.continuousAt_iff.mp hc (ε/2) (by positivity)
  refine ⟨min (1/2:ℝ) (min δ (ε/(2*((L:ℝ)+1)))),by positivity,?_⟩
  intro q hq hdist;have hd₁:dist q.1 p.1 < ε/(2*((L:ℝ)+1)):=(le_max_left _ _).trans_lt (hdist.trans_le ((min_le_right _ _).trans (min_le_right _ _)));have hd₂:dist q.2 p.2 < δ:=(le_max_right _ _).trans_lt (hdist.trans_le ((min_le_right _ _).trans (min_le_left _ _)));have hqball:q.2 ∈ ball p.2 (1/2:ℝ):=(le_max_right _ _).trans_lt (hdist.trans_le (min_le_left _ _))
  have hh:(L:ℝ)*dist q.1 p.1 < ε/2:=by
    have hh:=(lt_div_iff₀ (show 0<2*((L:ℝ)+1) by positivity)).mp hd₁
    nlinarith [dist_nonneg (x:=q.1) (y:=p.1)]
  exact (dist_triangle _ (F.flow q.2 p.1) _).trans_lt (add_lt_add_of_le_of_lt ((hLip q.2 hqball).dist_le_mul q.1 hq.1 p.1 hp.1)
      (hlabel hd₂) |>.trans_le (by linarith))
lemma ReceiverCurve.receiver_polar_lintegral {T s:ℝ} (z:ReceiverCurve T) (hs:s ∈ Icc 0 T) {g:Vec → ENNReal} (hg:Measurable g):(∫⁻ y in ball (z T).1 (T-s),g y)=∫⁻ n:Sphere,∫⁻ r in Ioo (0:ℝ) (T-s),ENNReal.ofReal (r^2*(1-dot n.1 (velocity (z (s+r)).2)))*g ((z (s+r)).1-r • n.1) ∂volume ∂sphereMeasure:=by
  classical
  let S:=receiverRadialDomain s T
  have hS:MeasurableSet S:=(isOpen_receiverRadialDomain s T).measurableSet
  let Ψ:Vec → Phase:=S.indicator (fun w=>z (s+‖w‖))
  have hcΨ:ContinuousOn (fun w:Vec=>z (s+‖w‖)) S :=
    z.cont.comp (continuousOn_const.add continuousOn_id.norm) (fun w hw=>⟨by linarith [hw.1,hs.1],hw.2.le⟩)
  have hmΨ:Measurable Ψ:=by
    have h:=hcΨ.measurable_piecewise (continuousOn_const (c:=(0:Phase))) hS
    convert h using 1;funext w;by_cases hw:w ∈ S <;> simp [Ψ,Set.piecewise,hw]
  let R:Vec → Vec:=S.indicator (receiverRadial z s)
  have hcR:ContinuousOn (receiverRadial z s) S :=
    fun w hw=>(z.receiver_differential hs.1 hw).continuousAt.continuousWithinAt
  have hmR:Measurable R:=by
    have h:=hcR.measurable_piecewise (continuousOn_const (c:=(0:Vec))) hS
    convert h using 1;funext w;by_cases hw:w ∈ S <;> simp [R,Set.piecewise,hw]
  have hmK:Measurable (fun w:Vec=>ENNReal.ofReal
      (1-dot (‖w‖⁻¹ • w) (velocity (Ψ w).2))*g (R w)):=by
    simp only [dot_eq_inner];exact ((measurable_const.sub ((measurable_id.norm.inv.smul measurable_id).inner ((contDiff_velocity (k:=1)).continuous.measurable.comp hmΨ.snd))).ennreal_ofReal).mul (hg.comp hmR)
  let H:Vec → ENNReal:=S.indicator
    (fun w=>ENNReal.ofReal (1-dot (‖w‖⁻¹ • w) (velocity (z (s+‖w‖)).2))*g (receiverRadial z s w))
  have hH:Measurable H:=by
    convert hmK.indicator hS using 1;funext w;by_cases hw:w ∈ S <;> simp [H,Ψ,R,Set.indicator,hw]
  rw [z.receiver_lintegral hs g,← lintegral_indicator hS];change (∫⁻ w,H w)=_;rw [lintegral_polar hH];apply lintegral_congr;intro n
  let k:ℝ → ENNReal:=fun r=>ENNReal.ofReal
    (r^2*(1-dot n.1 (velocity (z (s+r)).2)))*g ((z (s+r)).1-r • n.1)
  have hn:‖n.1‖=1:=mem_sphere_zero_iff_norm.mp n.2
  have he:∀ r ∈ Ioi (0:ℝ),ENNReal.ofReal (r^2)*H (r • n.1)=(Iio (T-s)).indicator k r:=by
    intro r hr
    have hnorm:‖r • n.1‖=r:=by rw [norm_smul,Real.norm_eq_abs,abs_of_pos hr,hn,mul_one]
    have hd:r • n.1 ∈ S ↔ r < T-s:=by
      change 0 < ‖r • n.1‖ ∧ s+‖r • n.1‖ < T ↔ _
      rw [hnorm];exact ⟨fun h=>by linarith [h.2],fun h=>⟨hr,by linarith⟩⟩
    by_cases h:r < T-s
    · rw [show H (r • n.1)=_ from Set.indicator_of_mem (hd.mpr h) _,
        Set.indicator_of_mem (show r ∈ Iio (T-s) from h)]
      dsimp only [k,receiverRadial]
      have hnsmul:r⁻¹ • (r • n.1)=n.1:=by rw [smul_smul,inv_mul_cancel₀ (ne_of_gt hr),one_smul]
      rw [hnorm,hnsmul,ENNReal.ofReal_mul (sq_nonneg r),mul_assoc]
    · rw [show H (r • n.1)=0 from Set.indicator_of_notMem (fun hh=>h (hd.mp hh)) _,mul_zero,
        Set.indicator_of_notMem (show r ∉ Iio (T-s) from h)]
  calc
    _ = ∫⁻ r in Ioi (0:ℝ),(Iio (T-s)).indicator k r:=setLIntegral_congr_fun measurableSet_Ioi he
    _ = ∫⁻ r in Ioi (0:ℝ) ∩ Iio (T-s),k r:=by
      simpa only [inter_comm] using (setLIntegral_indicator (μ:=(volume:Measure ℝ)) (t:=Ioi (0:ℝ)) measurableSet_Iio k)
    _ = _:=rfl
def spaceConeDomain (_α:Phase → ℝ → Phase) (zX:ℝ → Phase) (T:ℝ):Set (ℝ × Phase) :=
 {p | p.1 ∈ Ioo 0 T ∧ p.2.1 ∈ ball (zX T).1 (T-p.1)}
def coneOccupation (_α:Phase → ℝ → Phase) (zX:ℝ → Phase) (T:ℝ) (f:Particle) (H:Set (ℝ × Phase)):ENNReal:=∫⁻ s in Ioo (0:ℝ) T,∫⁻ n:Sphere,∫⁻ r in Ioo (0:ℝ) (T-s),
  ENNReal.ofReal (r^2*(1-dot n.1 (velocity (zX (s+r)).2))) *
   ∫⁻ v:Vec,H.indicator (fun p=>ENNReal.ofReal (f p))
    (s,((zX (s+r)).1-r • n.1,v)) ∂volume ∂volume ∂sphereMeasure
lemma PhaseFlowOn.cone_occupation_identity {E B:Field} {T:ℝ} (F:PhaseFlowOn E B T) (hT:0 ≤ T) (zX:ReceiverCurve T) {f:Particle} (hf:ContDiffOn ℝ 1 f (Icc 0 T ×ˢ (univ:Set Phase))) (heq:VlasovOn f E B T) {H:Set (ℝ × Phase)} (hH:MeasurableSet H) (hsub:H ⊆ spaceConeDomain F.flow zX T):coneOccupation F.flow zX T f H=labelOccupation (fun z=>f (0,z)) (fun z=>{t | (t,z) ∈ phaseHits F.flow T H}):=by
  rw [← F.phase_occupation_identity hT hf heq hH];unfold coneOccupation;symm;apply setLIntegral_congr_fun measurableSet_Ioo;intro s hs
  have hfs:Continuous (fun z:Phase=>f (s,z)):=hf.continuousOn.comp_continuous (continuous_const.prodMk continuous_id)
      (fun _=>⟨Ioo_subset_Icc_self hs,mem_univ _⟩)
  have hm:Measurable (fun z:Phase=>H.indicator (fun p=>ENNReal.ofReal (f p)) (s,z)):=by
    exact hfs.measurable.ennreal_ofReal.indicator (hH.preimage (measurable_const.prodMk measurable_id))
  let g:Vec → ENNReal:=fun y=>∫⁻ v:Vec,
    H.indicator (fun p=>ENNReal.ofReal (f p)) (s,(y,v))
  have hgm:Measurable g:=hm.lintegral_prod_right'
  calc
    _ = ∫⁻ y:Vec,g y:=lintegral_prod _ hm.aemeasurable
    _ = ∫⁻ y in ball (zX T).1 (T-s),g y:=by
      rw [← lintegral_indicator measurableSet_ball];apply lintegral_congr;intro y
      by_cases hy:y ∈ ball (zX T).1 (T-s)
      · exact (Set.indicator_of_mem hy g).symm
      · rw [Set.indicator_of_notMem hy]
        apply lintegral_eq_zero_of_ae_eq_zero;apply ae_of_all;intro v
        have hp:(s,(y,v)) ∉ H:=fun hp=>hy (hsub hp).2
        exact Set.indicator_of_notMem hp (fun p=>ENNReal.ofReal (f p))
    _ = _:=zX.receiver_polar_lintegral (Ioo_subset_Icc_self hs) hgm
end
end OAI.RVM
namespace OAI
noncomputable section
open MeasureTheory Set Filter Metric ODE
open scoped Topology ContDiff RealInnerProductSpace Pointwise NNReal
namespace RVM
namespace TransportPrefix
end TransportPrefix
lemma PhaseFlowOn.cone_occupation_energy_bound {s:Solution} {T p a b:ℝ} (F:PhaseFlowOn s.E s.B T) (hT:0 ≤ T) (hs:EnergyPrefix s T) (zX:ReceiverCurve T) {H:Set (ℝ × Phase)} (hH:MeasurableSet H) (hsub:H ⊆ spaceConeDomain F.flow zX T) (hp:0 ≤ p) (htime:∀ t z,(t,z) ∈ H → t ∈ Icc a b) (hmom:∀ t z,(t,z) ∈ H → p ≤ q z.2):ENNReal.ofReal p*coneOccupation F.flow zX T s.f H ≤ ENNReal.ofReal (b-a)*ENNReal.ofReal (s.E_cap):=by
  rw [F.cone_occupation_identity hT zX hs.f_smooth hs.vlasov hH hsub,← F.phase_occupation_identity hT hs.f_smooth hs.vlasov hH,← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  let C:=ENNReal.ofReal (s.E_cap)
  have hpoint (t:ℝ) (ht:t ∈ Ioo 0 T) :
      ENNReal.ofReal p*(∫⁻ z:Phase,H.indicator (fun x=>ENNReal.ofReal (s.f x)) (t,z)) ≤
        (Icc a b).indicator (fun _=>C) t:=by
    by_cases hti:t ∈ Icc a b
    · rw [Set.indicator_of_mem hti,← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      apply le_trans (lintegral_mono (fun z=>?_)) (hs.phase_energy_bound (Ioo_subset_Icc_self ht))
      by_cases hz:(t,z) ∈ H
      · rw [Set.indicator_of_mem hz,← ENNReal.ofReal_mul hp]
        exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right (hmom t z hz) (hs.nonnegative t (Ioo_subset_Icc_self ht) z))
      · rw [Set.indicator_of_notMem hz,mul_zero]
        exact bot_le
    · rw [Set.indicator_of_notMem hti]
      have hz:(∫⁻ z:Phase,H.indicator (fun x=>ENNReal.ofReal (s.f x)) (t,z))=0:=by
        apply lintegral_eq_zero_of_ae_eq_zero;apply ae_of_all;intro z
        exact Set.indicator_of_notMem (fun he=>hti (htime t z he)) _
      rw [hz,mul_zero]
  calc
    _ ≤ ∫⁻ t in Ioo (0:ℝ) T,(Icc a b).indicator (fun _=>C) t := lintegral_mono_ae (ae_restrict_of_forall_mem measurableSet_Ioo hpoint)
    _ ≤ ∫⁻ t:ℝ,(Icc a b).indicator (fun _=>C) t:=lintegral_mono' Measure.restrict_le_self (fun _=>le_rfl)
    _ = _:=by rw [lintegral_indicator measurableSet_Icc,lintegral_const,Measure.restrict_apply_univ,Real.volume_Icc]; exact mul_comm _ _
end RVM
open Set Filter Metric MeasureTheory
open scoped Topology ContDiff
namespace RVM
def arrivalDomain (_α:Phase → ℝ → Phase) (zX:ℝ → Phase) (T:ℝ):Set (ℝ × Vec) :=
 {p | p.1 ∈ Ioo 0 T ∧ p.1+‖(zX T).1-p.2‖<T ∧ (zX p.1).1≠p.2}
def arrivalLabel (α:Phase → ℝ → Phase) (p:ℝ × Vec):ℝ × Phase:=(p.1,inversePhase α (p.1,(p.2,0)))
def arrivalTime (α:Phase → ℝ → Phase) (zX:ℝ → Phase) (T:ℝ) (p:ℝ × Vec):ℝ:=branchTime α zX (arrivalLabel α p).2 T p.1
def arrivalRadius (α:Phase → ℝ → Phase) (zX:ℝ → Phase) (T:ℝ) (p:ℝ × Vec):ℝ:=arrivalTime α zX T p-p.1
def arrivalDirection (α:Phase → ℝ → Phase) (zX:ℝ → Phase) (T:ℝ) (p:ℝ × Vec):Vec:=(arrivalRadius α zX T p)⁻¹ • ((zX (arrivalTime α zX T p)).1-p.2)
def arrivalVelocity (α:Phase → ℝ → Phase) (zX:ℝ → Phase) (T:ℝ) (p:ℝ × Vec):Vec:=velocity (zX (arrivalTime α zX T p)).2
lemma PhaseFlowOn.arrivalLabel_mem {E B:Field} {T:ℝ} (F:PhaseFlowOn E B T) (zX:ReceiverCurve T) {p:ℝ × Vec} (hp:p ∈ arrivalDomain F.flow zX T):arrivalLabel F.flow p ∈ jointBranchDomain F.flow zX T:=by
 have h:=F.flow_inversePhase (Ioo_subset_Icc_self hp.1) (p.2,0);change (p.1 ∈ Ioo 0 T ∧ p.1+‖(zX T).1-(F.flow _ p.1).1‖<T) ∧ (zX p.1).1 ≠ (F.flow _ p.1).1;change (p.1 ∈ Ioo 0 T ∧ p.1+‖(zX T).1-(F.flow (inversePhase F.flow (p.1,(p.2,0))) p.1).1‖<T) ∧ (zX p.1).1 ≠ (F.flow (inversePhase F.flow (p.1,(p.2,0))) p.1).1;rw [h];exact ⟨⟨hp.1,hp.2.1⟩,hp.2.2⟩
lemma PhaseFlowOn.arrivalLabel_continuousAt {E B:Field} {T:ℝ} (F:PhaseFlowOn E B T) {p:ℝ × Vec} (hp:p.1 ∈ Ioo 0 T):ContinuousAt (arrivalLabel F.flow) p:=by
 obtain ⟨D,_,hD⟩:=F.inverse_differential hp (p.2,0)
 exact continuousAt_fst.prodMk (hD.continuousAt.comp
  (f:=fun q:ℝ × Vec=>(q.1,(q.2,0)))
  (continuousAt_fst.prodMk (continuousAt_snd.prodMk continuousAt_const)))
lemma PhaseFlowOn.isOpen_arrivalDomain {E B:Field} {T:ℝ} (F:PhaseFlowOn E B T) (zX:ReceiverCurve T):IsOpen (arrivalDomain F.flow zX T):=by
 apply isOpen_iff_mem_nhds.mpr;intro p hp
 have hX:ContinuousAt (fun q:ℝ × Vec=>(zX q.1).1) p:=((zX.cont.fst.continuousAt (Icc_mem_nhds hp.1.1 hp.1.2)).comp
   continuousAt_fst)
 have ht:∀ᶠ q:ℝ × Vec in 𝓝 p,q.1 ∈ Ioo 0 T:=continuousAt_fst.eventually (isOpen_Ioo.mem_nhds hp.1)
 have hd:ContinuousAt (fun q:ℝ × Vec=>q.1+‖(zX T).1-q.2‖) p:=continuousAt_fst.add (continuousAt_const.sub continuousAt_snd).norm
 have hb:=hd.eventually (isOpen_Iio.mem_nhds hp.2.1)
 have hn:=(hX.sub continuousAt_snd).eventually
  (isOpen_compl_singleton.mem_nhds (sub_ne_zero.mpr hp.2.2))
 filter_upwards [ht,hb,hn] with q hq hqt hqn
 exact ⟨hq,hqt,sub_ne_zero.mp hqn⟩
lemma PhaseFlowOn.arrival_time_spec {E B:Field} {T:ℝ} (F:PhaseFlowOn E B T) (zX:ReceiverCurve T) {p:ℝ × Vec} (hp:p ∈ arrivalDomain F.flow zX T):arrivalTime F.flow zX T p ∈ Ioo p.1 T ∧ arrivalTime F.flow zX T p-p.1=‖(zX (arrivalTime F.flow zX T p)).1-p.2‖:=by
 have h:=F.arrivalLabel_mem zX hp;have ht:=F.branch_time_mem zX (arrivalLabel F.flow p).2 h.1 h.2;have he:=(F.branch_spec zX (arrivalLabel F.flow p).2 h.1).2;have hh:=F.flow_inversePhase (Ioo_subset_Icc_self hp.1) (p.2,0);change _-p.1=‖_-(F.flow (inversePhase F.flow (p.1,(p.2,0))) p.1).1‖ at he;rw [hh] at he;exact ⟨ht,he⟩
lemma PhaseFlowOn.arrivalTime_continuousAt {E B:Field} {T:ℝ} (F:PhaseFlowOn E B T) (zX:ReceiverCurve T) {p:ℝ × Vec} (hp:p ∈ arrivalDomain F.flow zX T):ContinuousAt (arrivalTime F.flow zX T) p:=(F.joint_branch_continuousAt zX (F.arrivalLabel_mem zX hp)).comp
  (f:=arrivalLabel F.flow) (F.arrivalLabel_continuousAt hp.1)
lemma PhaseFlowOn.arrivalRadius_continuousAt {E B:Field} {T:ℝ} (F:PhaseFlowOn E B T) (zX:ReceiverCurve T) {p:ℝ × Vec} (hp:p ∈ arrivalDomain F.flow zX T):ContinuousAt (arrivalRadius F.flow zX T) p:=(F.arrivalTime_continuousAt zX hp).sub continuousAt_fst
lemma PhaseFlowOn.arrivalFlow_continuousAt {E B:Field} {T:ℝ} (F:PhaseFlowOn E B T) (zX:ReceiverCurve T) {p:ℝ × Vec} (hp:p ∈ arrivalDomain F.flow zX T):ContinuousAt (fun q=>zX (arrivalTime F.flow zX T q)) p:=by
 have ht:=(F.arrival_time_spec zX hp).1;have hti:arrivalTime F.flow zX T p ∈ Ioo 0 T:=⟨hp.1.1.trans ht.1,ht.2⟩;exact (zX.cont.continuousAt (Icc_mem_nhds hti.1 hti.2)).comp (F.arrivalTime_continuousAt zX hp)
lemma PhaseFlowOn.arrivalDirection_continuousAt {E B:Field} {T:ℝ} (F:PhaseFlowOn E B T) (zX:ReceiverCurve T) {p:ℝ × Vec} (hp:p ∈ arrivalDomain F.flow zX T):ContinuousAt (arrivalDirection F.flow zX T) p:=by
 have hn:arrivalRadius F.flow zX T p ≠ 0:=ne_of_gt (sub_pos.mpr (F.arrival_time_spec zX hp).1.1);exact ((F.arrivalRadius_continuousAt zX hp).inv₀ hn).smul ((F.arrivalFlow_continuousAt zX hp).fst.sub continuousAt_snd)
lemma PhaseFlowOn.arrivalVelocity_continuousAt {E B:Field} {T:ℝ} (F:PhaseFlowOn E B T) (zX:ReceiverCurve T) {p:ℝ × Vec} (hp:p ∈ arrivalDomain F.flow zX T):ContinuousAt (arrivalVelocity F.flow zX T) p:=(contDiff_velocity (k:=1)).continuous.continuousAt.comp
  (f:=fun q=>(zX (arrivalTime F.flow zX T q)).2)
  (F.arrivalFlow_continuousAt zX hp).snd
end RVM
end
end OAI
namespace OAI.RVM
noncomputable section
open Set Filter Metric MeasureTheory ODE
open scoped ENNReal Topology ContDiff NNReal RealInnerProductSpace Pointwise
lemma continuous_dot:Continuous (fun p:Vec × Vec=>dot p.1 p.2):=by
 simp only [dot_eq_inner];exact continuous_fst.inner continuous_snd
def DyadicWindow (k n:ℕ) (x:ℝ):Prop:=1/(2:ℝ)^k ≤ (2:ℝ)^n*x ∧ (2:ℝ)^n*x ≤ (2:ℝ)^k
lemma dyadicWindow_index_le {k n m:ℕ} {x:ℝ} (hn:DyadicWindow k n x) (hm:DyadicWindow k m x):m≤n+2*k:=by
  have hpk:0<(2:ℝ)^k:=by positivity
  have hx:0≤x:=by
    by_contra hh
    have he:=mul_neg_of_pos_of_neg (by positivity:0<(2:ℝ)^n) (lt_of_not_ge hh)
    have hp:0<1/(2:ℝ)^k:=by positivity
    linarith [hn.1]
  by_contra hnm
  have hi:n+(2*k+1) ≤ m:=by omega
  have he:=mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num:(1:ℝ)≤2) hi) hx
  have hlo:2*(2:ℝ)^k ≤ (2:ℝ)^(n+(2*k+1))*x:=by
    calc
      _ = (1/(2:ℝ)^k)*(2:ℝ)^(2*k+1):=by
        rw [pow_add,show 2*k=k*2 from Nat.mul_comm _ _,pow_mul];norm_num;field_simp
      _ ≤ ((2:ℝ)^n*x)*(2:ℝ)^(2*k+1) :=
        mul_le_mul_of_nonneg_right hn.1 (by positivity)
      _ = _:=by rw [pow_add]; ring
  have hh:=hlo.trans (he.trans hm.2);linarith
lemma dyadicWindow_card_le (k:ℕ) (S:Finset ℕ) {x:ℝ} (hS:∀ n∈S,DyadicWindow k n x):S.card≤4*k+1:=by
 classical
 by_cases hs:S.Nonempty
 ·obtain ⟨n,hn⟩:=hs
  have hsub:S⊆Finset.Icc (n-2*k) (n+2*k):=by
   intro m hm;have hlo:=dyadicWindow_index_le (hS m hm) (hS n hn);have hhi:=dyadicWindow_index_le (hS n hn) (hS m hm)
   exact Finset.mem_Icc.mpr ⟨by omega,hhi⟩
  have hh:=Finset.card_le_card hsub;rw [Nat.card_Icc] at hh
  omega
 ·simp [Finset.not_nonempty_iff_eq_empty.mp hs]
lemma measurableSet_dyadicWindow (k n:ℕ):MeasurableSet {x:ℝ | DyadicWindow k n x}:=((isClosed_le continuous_const (continuous_const.mul continuous_id)).inter
  (isClosed_le (continuous_const.mul continuous_id) continuous_const)).measurableSet
def arrivalFinalDomain (_α:Phase → ℝ → Phase) (zX:ℝ → Phase) (T:ℝ):Set (ℝ × Vec) :=
 {p | p.1∈Ioo 0 T ∧ p.1+‖(zX T).1-p.2‖=T}
lemma stopping_modulus_on_stability_scale {M A P L massScale ang C ℓ Q:ℝ} (hM:0 < M) (hA:0 ≤ A) (hP:0 < P) (hL:0 ≤ L) (hm:0 < massScale) (hom:0 < ang) (hC:0 < C) (hℓ:0 ≤ ℓ) (hQ:0 < Q) (hlen:ℓ ≤ (C*(P/massScale)*(M/ang+Real.sqrt (A*L/ang)))⁻¹^2):M*P*Real.sqrt ℓ+2*A*ℓ*P^2*L/Q ≤ massScale*ang/C+2*massScale^2*ang/(C^2*Q):=by
  let R:=C*(P/massScale)*(M/ang+Real.sqrt (A*L/ang))
  have hR:0 < R:=mul_pos (mul_pos hC (div_pos hP hm))
    (add_pos_of_pos_of_nonneg (div_pos hM hom) (Real.sqrt_nonneg _))
  have hsqrt:Real.sqrt ℓ ≤ R⁻¹:=by
    calc
      _ ≤ Real.sqrt (R⁻¹^2):=Real.sqrt_le_sqrt hlen
      _ = _:=Real.sqrt_sq (inv_nonneg.mpr hR.le)
  have hfirst:M*P*R⁻¹ ≤ massScale*ang/C:=by
    rw [← div_eq_mul_inv,div_le_div_iff₀ hR hC]
    have he:massScale*ang*R=M*P*C+massScale*ang*(C*(P/massScale))*Real.sqrt (A*L/ang):=by
      dsimp [R];field_simp
    rw [he]
    exact le_add_of_nonneg_right (by positivity)
  have hs0:0 ≤ A*L/ang:=by positivity
  have hs:C*(P/massScale)*Real.sqrt (A*L/ang) ≤ R:=by
    dsimp [R]
    exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_left (div_nonneg hM.le hom.le)) (by positivity)
  have hs2:=(sq_le_sq₀ (by positivity:0 ≤ C*(P/massScale)*Real.sqrt (A*L/ang)) hR.le).mpr hs
  rw [mul_pow,Real.sq_sqrt hs0] at hs2
  have hlen':ℓ*R^2 ≤ 1:=by
    change ℓ ≤ R⁻¹^2 at hlen;have hh:=mul_le_mul_of_nonneg_right hlen (sq_nonneg R)
    simpa only [← mul_pow,inv_mul_cancel₀ hR.ne',one_pow] using hh
  have hproduct:ℓ*(C*(P/massScale))^2*(A*L/ang) ≤ 1:=by
    calc
      _ = ℓ*((C*(P/massScale))^2*(A*L/ang)):=by ring
      _ ≤ ℓ*R^2:=mul_le_mul_of_nonneg_left hs2 hℓ
      _ ≤ 1:=hlen'
  have hbase:A*ℓ*P^2*L ≤ massScale^2*ang/C^2:=by
    rw [le_div_iff₀ (sq_pos_of_pos hC)]
    have hh:=mul_le_mul_of_nonneg_right hproduct (by positivity:0 ≤ massScale^2*ang)
    have he:(ℓ*(C*(P/massScale))^2*(A*L/ang))*(massScale^2*ang)=(A*ℓ*P^2*L)*C^2:=by
      field_simp
    simpa only [he,one_mul] using hh
  apply add_le_add ((mul_le_mul_of_nonneg_left hsqrt (mul_nonneg hM.le hP.le)).trans hfirst)
  have hh:=mul_le_mul_of_nonneg_left hbase (show 0 ≤ 2/Q by positivity)
  convert hh using 1 <;> ring
lemma IncrementBootstrap.velocity_stability_scale {V:ℝ → Vec} {T M A P L a b r massScale ang C:ℝ} (H:IncrementBootstrap V T M A P L) (ha:0 ≤ a) (hb:b ≤ T) (hr:r∈Icc a b) (hV:ContinuousOn V (Icc a b)) (hM:0 < M) (hA:0 ≤ A) (hP:0 < P) (hL:0 ≤ L) (hm:0 < massScale) (hom:0 < ang) (hom1:ang ≤ 1) (hC:128 ≤ C) (hmq:massScale ≤ q (V r)) (hlen:b-a ≤ (C*(P/massScale)*(M/ang+Real.sqrt (A*L/ang)))⁻¹^2):∀ t∈Icc a b,‖V t-V r‖ ≤ massScale*ang/64 ∧ ‖velocity (V t)-velocity (V r)‖ ≤ ang/32 ∧ q (V r)/2 ≤ q (V t) ∧ q (V t) ≤ 2*q (V r):=by
 have hC0:0 < C:=by linarith
 have hε:massScale*ang/64 < q (V r)/2:=by
  have hh:=mul_le_mul_of_nonneg_left hom1 hm.le;nlinarith [q_pos (V r)]
 have hst:=stopping_modulus_on_stability_scale hM hA hP hL hm hom hC0
  (sub_nonneg.mpr (hr.1.trans hr.2)) (q_pos (V r)) hlen
 have he₁:massScale*ang/C ≤ massScale*ang/128:=div_le_div_of_nonneg_left (by positivity) (by norm_num) hC
 have he₂:2*massScale^2*ang/(C^2*q (V r)) ≤ massScale*ang/128:=by
  rw [div_le_div_iff₀ (mul_pos (sq_pos_of_pos hC0) (q_pos _)) (by norm_num:(0:ℝ) < 128)]
  have hC2:(256:ℝ) ≤ C^2:=by nlinarith
  have hh:=mul_le_mul_of_nonneg_left hmq (sq_nonneg C);have hh':256*massScale ≤ C^2*q (V r):=(mul_le_mul_of_nonneg_right hC2 hm.le).trans hh
  have hfinal:=mul_le_mul_of_nonneg_left hh' (by positivity:0 ≤ massScale*ang)
  nlinarith
 have hstep:M*P*Real.sqrt (b-a)+2*A*(b-a)*P^2*L/q (V r) ≤ massScale*ang/64:=by
  linarith
 intro t ht;obtain ⟨hg,hu,hq⟩:=H.velocity_stopped_about ha hb hr hV hM.le hA hP.le hL hε hstep t ht;refine ⟨hg,hu.trans ?_,hq⟩
 rw [div_le_iff₀ (q_pos _)]
 have hh:=mul_le_mul_of_nonneg_right hmq (show 0 ≤ ang/32 by positivity)
 nlinarith
lemma stable_positive_projection {v w:Vec} {c:ℝ} (hc:0<c) (hv:c≤‖v‖) (hw:‖w-v‖≤c/2):c/2 ≤ dot (‖v‖⁻¹ • v) w:=by
 have hv0:0<‖v‖:=hc.trans_le hv
 have he:‖‖v‖⁻¹ • v‖=1:=by
  rw [norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hv0),inv_mul_cancel₀ hv0.ne']
 have hdot:dot (‖v‖⁻¹ • v) v=‖v‖:=by
  rw [dot_smul_left,dot_self];field_simp
 have hh:=dot_le_norm (‖v‖⁻¹ • v) (v-w);rw [he,one_mul,norm_sub_rev,dot_sub_right,hdot] at hh;linarith
lemma PhaseFlowOn.label_energy_bound {s:Solution} {T t:ℝ} (F:PhaseFlowOn s.E s.B T) (hs:EnergyPrefix s T) (ht:t ∈ Icc 0 T):(∫⁻ z:Phase,ENNReal.ofReal (q (F.flow z t).2)*ENNReal.ofReal (s.f (0,z))) ≤ ENNReal.ofReal (s.E_cap):=by
  calc
    _ = ∫⁻ z:Phase,ENNReal.ofReal (q (F.flow z t).2*s.f (t,F.flow z t)):=by
      apply lintegral_congr;intro z;rw [F.transport hs.f_smooth hs.vlasov ht,ENNReal.ofReal_mul (q_pos _).le]
    _ = ∫⁻ z:Phase,ENNReal.ofReal (q z.2*s.f (t,z)):=by
      exact F.lintegral_comp ht (fun z=>ENNReal.ofReal (q z.2*s.f (t,z)))
    _ ≤ _:=hs.phase_energy_bound ht
lemma PhaseFlowOn.label_occupation_cell_bound {s:Solution} {T t p D:ℝ} (F:PhaseFlowOn s.E s.B T) (hs:EnergyPrefix s T) (ht:t ∈ Icc 0 T) {H:Phase → Set ℝ} (hduration:∀ z,volume (H z) ≤ ENNReal.ofReal D) (hmom:∀ z,(H z).Nonempty → p≤q (F.flow z t).2):ENNReal.ofReal p*labelOccupation (fun z=>s.f (0,z)) H ≤ ENNReal.ofReal D*ENNReal.ofReal (s.E_cap):=by
  unfold labelOccupation;rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  calc
    _ ≤ ∫⁻ z:Phase,ENNReal.ofReal D *
        (ENNReal.ofReal (q (F.flow z t).2)*ENNReal.ofReal (s.f (0,z))):=by
      apply lintegral_mono;intro z
      by_cases hh:(H z).Nonempty
      · have hd:=mul_le_mul' (ENNReal.ofReal_le_ofReal (hmom z hh)) (hduration z)
        have hh:=mul_le_mul_right hd (ENNReal.ofReal (s.f (0,z)))
        simpa only [mul_assoc,mul_left_comm,mul_comm] using hh
      · have hz:H z=∅:=not_nonempty_iff_eq_empty.mp hh
        simp only [hz,measure_empty,mul_zero,zero_le]
    _ = ENNReal.ofReal D*∫⁻ z:Phase, ENNReal.ofReal (q (F.flow z t).2)*ENNReal.ofReal (s.f (0,z)) := lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
    _ ≤ _:=mul_le_mul_right (F.label_energy_bound hs ht) _
lemma stable_cell_duration {X Y a u:ℝ → Vec} {C H:Set ℝ} {v:Vec} {c R:ℝ} (hC:Convex ℝ C) (hHC:H ⊆ C) (hc:0<c) (hv:c≤‖v‖) (hXc:ContinuousOn X C) (hYc:ContinuousOn Y C) (hX:∀ r ∈ interior C,HasDerivAt X (a r) r) (hY:∀ r ∈ interior C,HasDerivAt Y (u r) r) (hvel:∀ r ∈ interior C,‖u r-a r-v‖≤c/2) (hsep:∀ r ∈ H,‖Y r-X r‖≤R):volume H ≤ ENNReal.ofReal (4*R/c):=by
 have he:‖‖v‖⁻¹ • v‖=1:=by
  rw [norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr (hc.trans_le hv)),inv_mul_cancel₀ (hc.trans_le hv).ne']
 have hh:=projected_hit_duration (e:=‖v‖⁻¹ • v) hC hHC (half_pos hc)
  hXc hYc hX hY (fun r hr=>stable_positive_projection hc hv (hvel r hr))
  (fun r hr=>by
   rw [dot_eq_inner]
   exact (abs_real_inner_le_norm (‖v‖⁻¹ • v) (Y r-X r)).trans (by
    simpa only [he,one_mul] using hsep r hr))
 have hid:2*R/(c/2)=4*R/c:=by ring
 simpa only [hid] using hh
def prefixClamp (T t:ℝ):ℝ:=max 0 (min T t)
lemma prefixClamp_mem {T:ℝ} (hT:0≤T) (t:ℝ):prefixClamp T t∈Icc 0 T:=⟨le_max_left _ _,max_le hT (min_le_left _ _)⟩
lemma prefixClamp_eq {T t:ℝ} (ht:t∈Icc 0 T):prefixClamp T t=t:=by
 simp [prefixClamp,min_eq_right ht.2,max_eq_right ht.1]
def prefixFlow (α:Phase → ℝ → Phase) (T:ℝ) (z:Phase) (t:ℝ):Phase:=α z (prefixClamp T t)
def prefixCurve (T:ℝ) (zX:ℝ → Phase) (t:ℝ):Phase:=zX (prefixClamp T t)
lemma ReceiverCurve.continuous_prefixCurve {T:ℝ} (zX:ReceiverCurve T) (hT:0 ≤ T):Continuous (prefixCurve T zX):=zX.cont.comp_continuous (continuous_const.max (continuous_const.min continuous_id)) (prefixClamp_mem hT)
lemma PhaseFlowOn.continuous_prefixFlow {s:Solution} {T:ℝ} (F:PhaseFlowOn s.E s.B T) (hs:EnergyPrefix s T) (hT:0≤T):Continuous (fun p:ℝ × Phase=>prefixFlow F.flow T p.2 p.1):=by
 apply (F.continuousOn_joint hT hs.E_smooth.continuousOn hs.B_smooth.continuousOn).comp_continuous ((continuous_const.max (continuous_const.min continuous_fst)).prodMk continuous_snd);intro p;exact ⟨prefixClamp_mem hT p.1,mem_univ _⟩
structure ClosedConeBin where
 (rmin rmax qmin qmax wmin wmax dmin dmax Dmin Dmax emin emax:ℝ)
def InClosedConeBin (α:Phase → ℝ → Phase) (zX:ℝ → Phase) (B:ClosedConeBin) (t r:ℝ) (z:Phase):Prop :=
 let R:=t-r
 let Δ:=(zX t).1-(α z r).1
 let u:=velocity (α z r).2
 let a:=velocity (zX t).2
 R=‖Δ‖ ∧ R∈Icc B.rmin B.rmax ∧ q (α z r).2∈Icc B.qmin B.qmax ∧ q (zX t).2∈Icc B.wmin B.wmax ∧ R-dot Δ u∈Icc (R*B.dmin) (R*B.dmax) ∧ R-dot Δ a∈Icc (R*B.Dmin) (R*B.Dmax) ∧ 1-dot a u∈Icc B.emin B.emax
lemma inClosedConeBin_iff {α:Phase → ℝ → Phase} {zX:ℝ → Phase} {z:Phase} {B:ClosedConeBin} {t r:ℝ} (hR:0<t-r):InClosedConeBin α zX B t r z ↔ t-r=‖(zX t).1-(α z r).1‖ ∧ t-r∈Icc B.rmin B.rmax ∧ q (α z r).2∈Icc B.qmin B.qmax ∧ q (zX t).2∈Icc B.wmin B.wmax ∧ 1-dot ((t-r)⁻¹ • ((zX t).1-(α z r).1)) (velocity (α z r).2)∈Icc B.dmin B.dmax ∧ 1-dot ((t-r)⁻¹ • ((zX t).1-(α z r).1)) (velocity (zX t).2)∈Icc B.Dmin B.Dmax ∧ 1-dot (velocity (zX t).2) (velocity (α z r).2)∈Icc B.emin B.emax:=by
 have he (v:Vec) :
   1-dot ((t-r)⁻¹ • ((zX t).1-(α z r).1)) v=
    ((t-r)-dot ((zX t).1-(α z r).1) v)/(t-r):=by
  rw [dot_smul_left];field_simp
 simp only [InClosedConeBin,he,mem_Icc];rw [le_div_iff₀ hR,div_le_iff₀ hR,le_div_iff₀ hR,div_le_iff₀ hR];simp only [mul_comm]
lemma isClosed_inClosedConeBin {α:Phase → ℝ → Phase} (hα:Continuous (fun p:ℝ × Phase=>α p.2 p.1)) {zX:ℝ → Phase} (hzX:Continuous zX) (B:ClosedConeBin):IsClosed {p:ℝ × ℝ × Phase | InClosedConeBin α zX B p.1 p.2.1 p.2.2}:=by
 have hX:Continuous (fun p:ℝ × ℝ × Phase=>zX p.1):=hzX.comp continuous_fst
 have hY:=hα.comp (continuous_snd.fst.prodMk continuous_snd.snd :
  Continuous (fun p:ℝ × ℝ × Phase=>(p.2.1,p.2.2)))
 have hR:Continuous (fun p:ℝ × ℝ × Phase=>p.1-p.2.1):=continuous_fst.sub continuous_snd.fst
 have hΔ:=hX.fst.sub hY.fst;have hu:=(contDiff_velocity (k:=1)).continuous.comp hY.snd;have ha:=(contDiff_velocity (k:=1)).continuous.comp hX.snd;have hd:=hR.sub (continuous_dot.comp (hΔ.prodMk hu));have hD:=hR.sub (continuous_dot.comp (hΔ.prodMk ha))
 have he:=continuous_const.sub (continuous_dot.comp (ha.prodMk hu)) (f:=fun _=>(1:ℝ))
 have hq:=(contDiff_q (k:=1)).continuous.comp hY.snd;have hw:=(contDiff_q (k:=1)).continuous.comp hX.snd;exact (isClosed_eq hR hΔ.norm).inter ((isClosed_Icc.preimage hR).inter ((isClosed_Icc.preimage hq).inter ((isClosed_Icc.preimage hw).inter (((isClosed_le (hR.mul continuous_const) hd).inter (isClosed_le hd (hR.mul continuous_const))).inter (((isClosed_le (hR.mul continuous_const) hD).inter (isClosed_le hD (hR.mul continuous_const))).inter (isClosed_Icc.preimage he))))))
lemma retarded_same_time_separation {X a:ℝ → Vec} {s t C:ℝ} {y n:Vec} (hst:s≤t) (hX:∀ r ∈ Icc s t,HasDerivWithinAt X (a r) (Icc s t) r) (hvel:∀ r ∈ Icc s t,‖a r-n‖≤C) (hgeom:X t-y=(t-s) • n):‖y-X s‖≤C*(t-s):=by
 have hd (r:ℝ) (hr:r ∈ Icc s t) :
   HasDerivWithinAt (fun r=>X r-r • n) (a r-n) (Icc s t) r:=by
  have hn:HasDerivWithinAt (fun r:ℝ=>r • n) n (Icc s t) r:=by
   convert ((hasDerivAt_id r).smul_const n).hasDerivWithinAt using 1 <;> try rfl
   exact (one_smul ℝ n).symm
  exact (hX r hr).sub hn
 have hh:=(convex_Icc s t).norm_image_sub_le_of_norm_hasDerivWithin_le
  hd hvel (left_mem_Icc.mpr hst) (right_mem_Icc.mpr hst)
 have hid:X t-t • n-(X s-s • n)=y-X s:=by
  have he:X t=y+(t-s) • n:=by rw [← hgeom];abel
  rw [he,sub_smul]
  module
 simpa only [hid,Real.norm_eq_abs,abs_of_nonneg (sub_nonneg.mpr hst)] using hh
lemma velocity_ref_triangle {v a A n:Vec} {η φ:ℝ} (hv:‖v-A‖≤η) (ha:‖a-A‖≤η) (han:‖a-n‖≤φ):‖v-n‖≤φ+2*η:=by
 have he:v-n=(v-A)-(a-A)+(a-n):=by abel
 rw [he]
 have hh:=(norm_add_le ((v-A)-(a-A)) (a-n)).trans
  (add_le_add ((norm_sub_le _ _).trans (add_le_add hv ha)) han)
 linarith
lemma relative_ref_triangle {u a U A:Vec} {η:ℝ} (hu:‖u-U‖≤η) (ha:‖a-A‖≤η):‖u-a-(U-A)‖≤2*η:=by
 have he:u-a-(U-A)=(u-U)-(a-A):=by abel
 rw [he]
 exact (norm_sub_le _ _).trans (by linarith)
lemma exists_axis_basis (a:Vec):∃ b:OrthonormalBasis (Fin 3) ℝ Vec,∀ i,i≠0 → dot (b i) a=0:=by
 classical
 by_cases ha:a=0
 ·exact ⟨EuclideanSpace.basisFun (Fin 3) ℝ,fun i _=>by simp [ha,dot]⟩
 have hpos:0<‖a‖:=norm_pos_iff.mpr ha
 let n:Vec:=‖a‖⁻¹ • a
 have hn:‖n‖=1:=by simp [n,norm_smul,hpos.ne']
 have horth:Orthonormal ℝ (({0}:Set (Fin 3)).domRestrict (fun _=>n)):=by
  rw [orthonormal_subsingleton_iff]
  exact fun _=>hn
 obtain ⟨b,hb⟩:=horth.exists_orthonormalBasis_extension_of_card_eq
  (show Module.finrank ℝ Vec=Fintype.card (Fin 3) by simp)
 refine ⟨b,fun i hi=>?_⟩
 have hzero:=b.orthonormal.inner_eq_zero hi;rw [hb 0 (mem_singleton _)] at hzero
 have he:a=‖a‖ • n:=by simp [n,smul_smul,hpos.ne']
 rw [dot_eq_inner,he,inner_smul_right,hzero,mul_zero]
lemma volume_axis_box (b:OrthonormalBasis (Fin 3) ℝ Vec) {R S:ℝ} (hR:0≤R) (hS:0≤S):volume {v:Vec | |dot (b 0) v|≤R ∧ |dot (b 1) v|≤S ∧ |dot (b 2) v|≤S}=ENNReal.ofReal (8*R*S^2):=by
 let F:Vec → Fin 3 → ℝ:=fun v=>WithLp.ofLp (b.repr v)
 have hp:MeasurePreserving F volume volume:=(PiLp.volume_preserving_ofLp (Fin 3)).comp b.measurePreserving_repr
 let A:Set (Fin 3 → ℝ):=Icc ![-R,-S,-S] ![R,S,S]
 have he:{v:Vec | |dot (b 0) v|≤R ∧ |dot (b 1) v|≤S ∧ |dot (b 2) v|≤S}=F ⁻¹' A:=by
  ext v;simp only [mem_ofPred_eq,mem_preimage,A,mem_Icc,Pi.le_def,F,OrthonormalBasis.repr_apply_apply,← dot_eq_inner,Fin.forall_fin_succ,Matrix.cons_val_zero,Matrix.cons_val_succ,Fin.forall_fin_zero,and_true];simp only [abs_le]
  tauto
 rw [he,hp.measure_preimage measurableSet_Icc.nullMeasurableSet,Real.volume_Icc_pi];simp only [Matrix.cons_val_zero,Matrix.cons_val_succ,Fin.prod_univ_succ,Fin.prod_univ_zero,mul_one,sub_neg_eq_add]
 rw [← ENNReal.ofReal_mul (by positivity),← ENNReal.ofReal_mul (by positivity)]
 congr 1;ring
lemma volume_velocity_cap {P δ:ℝ} (hP:0≤P) (hδ:0≤δ) (a:Vec):volume {v:Vec | q v≤P ∧ ‖velocity v-a‖≤δ} ≤ ENNReal.ofReal (8*P^3*δ^2):=by
 obtain ⟨b,hb⟩:=exists_axis_basis a
 have hsub:{v:Vec | q v≤P ∧ ‖velocity v-a‖≤δ} ⊆
   {v:Vec | |dot (b 0) v|≤P ∧ |dot (b 1) v|≤P*δ ∧ |dot (b 2) v|≤P*δ}:=by
  intro v hv;have hn:‖v‖≤P:=(norm_lt_q v).le.trans hv.1
  have hall (i:Fin 3):|dot (b i) v|≤P:=by
   rw [dot_eq_inner]
   exact (abs_real_inner_le_norm _ _).trans (by simpa only [b.orthonormal.norm_eq_one,one_mul] using hn)
  have hsmall (i:Fin 3) (hi:i≠0):|dot (b i) v|≤P*δ:=by
   have hd:|dot (b i) (velocity v-a)|≤δ:=by
    rw [dot_eq_inner]
    exact (abs_real_inner_le_norm _ _).trans (by simpa only [b.orthonormal.norm_eq_one,one_mul] using hv.2)
   rw [dot_sub_right,hb i hi,sub_zero,velocity,dot_smul_right,abs_mul,abs_of_pos (inv_pos.mpr (q_pos v))] at hd;have hh:=(mul_le_mul_of_nonneg_left hd (q_pos v).le);rw [← mul_assoc,mul_inv_cancel₀ (q_pos v).ne',one_mul] at hh;exact hh.trans (mul_le_mul_of_nonneg_right hv.1 hδ)
  exact ⟨hall 0,hsmall 1 (by decide),hsmall 2 (by decide)⟩
 have hh:=(measure_mono hsub).trans_eq (volume_axis_box b hP (mul_nonneg hP hδ))
 convert hh using 1
 congr 1;ring
lemma lintegral_velocity_cap_density {P δ C:ℝ} (hP:0≤P) (hδ:0≤δ) (hC:0≤C) (a:Vec) {g:Vec → ℝ} (hg:∀ v,g v≤C) {H:Set Vec} (hH:H⊆{v:Vec | q v≤P ∧ ‖velocity v-a‖≤δ}):(∫⁻ v in H,ENNReal.ofReal (g v))≤ENNReal.ofReal (8*C*P^3*δ^2):=by
  calc
    _ ≤ ∫⁻ _v in H,ENNReal.ofReal C:=lintegral_mono (fun v=>ENNReal.ofReal_le_ofReal (hg v))
    _ = ENNReal.ofReal C*volume H:=by rw [lintegral_const,Measure.restrict_apply_univ]
    _ ≤ ENNReal.ofReal C*ENNReal.ofReal (8*P^3*δ^2):=by
      gcongr;exact (measure_mono hH).trans (volume_velocity_cap hP hδ a)
    _ = _:=by rw [← ENNReal.ofReal_mul hC]; congr 1; ring
lemma sphere_cap_area {δ:ℝ} (hδ:0≤δ) (a:Vec):sphereMeasure {n:Sphere | ‖n.1-a‖≤δ}≤ENNReal.ofReal (24*δ^2):=by
  classical
  let A:Set Sphere:={n | ‖n.1-a‖≤δ}
  have hA:MeasurableSet A:=isClosed_le
    ((continuous_subtype_val.sub continuous_const).norm) continuous_const |>.measurableSet
  obtain ⟨b,hb⟩:=exists_axis_basis a
  let B:Set Vec:={v | |dot (b 0) v|≤1 ∧ |dot (b 1) v|≤δ ∧ |dot (b 2) v|≤δ}
  have hsub:Set.image2 (fun (r:ℝ) (n:Vec)=>r • n) (Ioo 0 1) (Subtype.val '' A)⊆B:=by
    rintro v ⟨r,hr,n,⟨N,hN,rfl⟩,rfl⟩
    have hh (i:Fin 3):|dot (b i) N.1|≤1:=by
      rw [dot_eq_inner]
      exact (abs_real_inner_le_norm _ _).trans_eq (by rw [b.orthonormal.norm_eq_one,sphere_norm,one_mul])
    have ht (i:Fin 3) (hi:i≠0):|dot (b i) N.1|≤δ:=by
      have hd:=abs_real_inner_le_norm (b i) (N.1-a);rw [← dot_eq_inner,dot_sub_right,hb i hi,sub_zero,b.orthonormal.norm_eq_one,one_mul] at hd;exact hd.trans hN
    have hm (i:Fin 3) (D:ℝ) (hD:0≤D) (hi:|dot (b i) N.1|≤D) :
        |dot (b i) (r • N.1)|≤D:=by
      rw [dot_smul_right,abs_mul,abs_of_pos hr.1]
      exact (mul_le_mul_of_nonneg_left hi hr.1.le).trans (by nlinarith [hr.2])
    exact ⟨hm 0 1 zero_le_one (hh 0),hm 1 δ hδ (ht 1 (by decide)),hm 2 δ hδ (ht 2 (by decide))⟩
  rw [show {n:Sphere | ‖n.1-a‖≤δ}=A from rfl,(volume:Measure Vec).toSphere_apply' hA]
  have hdim:Module.finrank ℝ Vec=3:=by simp
  rw [hdim]
  change (3:ENNReal)*volume (Set.image2 (fun (r:ℝ) (n:Vec)=>r • n) (Ioo 0 1) (Subtype.val '' A))≤_
  calc
    _ ≤ 3*volume B:=by gcongr
    _ = 3*ENNReal.ofReal (8*1*δ^2):=by rw [volume_axis_box b zero_le_one hδ]
    _ = _:=by rw [show (3:ENNReal)=ENNReal.ofReal 3 by norm_num,← ENNReal.ofReal_mul (by norm_num)]; congr 1; ring
lemma norm_sub_le_of_deficit {u a:Vec} {δ:ℝ} (hu:‖u‖≤1) (ha:‖a‖≤1) (hδ:0≤δ) (hd:1-dot u a≤δ^2/2):‖u-a‖≤δ:=by
 have he:‖u-a‖^2=‖u‖^2+‖a‖^2-2*dot u a:=by rw [norm_sub_sq_real,dot_eq_inner];ring
 have hu2:‖u‖^2≤1:=by nlinarith [norm_nonneg u]
 have ha2:‖a‖^2≤1:=by nlinarith [norm_nonneg a]
 nlinarith [norm_nonneg (u-a)]
def cBMS (B:ClosedConeBin) (n a:Vec):Set Vec :=
 {v | q v ∈ Icc B.qmin B.qmax ∧ 1-dot n (velocity v) ∈ Icc B.dmin B.dmax ∧
  1-dot a (velocity v) ∈ Icc B.emin B.emax}
lemma measurableSet_coneBinMomentumSet (B:ClosedConeBin) (n a:Vec):MeasurableSet (cBMS B n a):=by
 exact ((measurableSet_Icc.preimage (contDiff_q (k:=0)).continuous.measurable).inter ((measurableSet_Icc.preimage (continuous_const.sub (continuous_dot.comp (continuous_const.prodMk (contDiff_velocity (k:=0)).continuous))).measurable).inter (measurableSet_Icc.preimage (continuous_const.sub (continuous_dot.comp (continuous_const.prodMk (contDiff_velocity (k:=0)).continuous))).measurable)))
lemma coneBinMomentumSet_subset_cap {B:ClosedConeBin} {n a:Vec} {P θ σ:ℝ} (hn:‖n‖ ≤ 1) (ha:‖a‖ ≤ 1) (hθ:0 ≤ θ) (hσ:0 ≤ σ) (hq:B.qmax ≤ P) (hd:B.dmax ≤ 8*θ^2) (he:B.emax ≤ 8*σ^2):(cBMS B n a⊆{v | q v ≤ P ∧ ‖velocity v-n‖ ≤ 4*θ}) ∧ (cBMS B n a⊆{v | q v ≤ P ∧ ‖velocity v-a‖ ≤ 4*σ}):=by
  have hcap (v b:Vec) (hb:‖b‖ ≤ 1) (δ:ℝ) (hδ:0 ≤ δ)
      (hv:1-dot b (velocity v) ≤ 8*δ^2):‖velocity v-b‖ ≤ 4*δ:=by
    apply norm_sub_le_of_deficit (norm_velocity_lt_one v).le hb (by positivity)
    rw [dot_comm];nlinarith
  constructor
  · intro v hv
    exact ⟨hv.1.2.trans hq,hcap v n hn θ hθ (hv.2.1.2.trans hd)⟩
  · intro v hv
    exact ⟨hv.1.2.trans hq,hcap v a ha σ hσ (hv.2.2.2.trans he)⟩
lemma coneBin_density_bound {B:ClosedConeBin} {n a:Vec} {P θ σ C:ℝ} (hn:‖n‖ ≤ 1) (ha:‖a‖ ≤ 1) (hP:0 ≤ P) (hθ:0 ≤ θ) (hσ:0 ≤ σ) (hC:0 ≤ C) (hq:B.qmax ≤ P) (hd:B.dmax ≤ 8*θ^2) (he:B.emax ≤ 8*σ^2) {g:Vec → ℝ} (hg:∀ v,g v ≤ C):(∫⁻ v in cBMS B n a,ENNReal.ofReal (g v)) ≤ ENNReal.ofReal (128*C*P^3*(min θ σ)^2):=by
 have hh:=coneBinMomentumSet_subset_cap hn ha hθ hσ hq hd he
 rcases le_total θ σ with h|h
 ·rw [min_eq_left h]
  convert lintegral_velocity_cap_density hP (by positivity:0 ≤ 4*θ) hC n hg hh.1 using 1
  congr 1;ring
 ·rw [min_eq_right h]
  convert lintegral_velocity_cap_density hP (by positivity:0 ≤ 4*σ) hC a hg hh.2 using 1
  congr 1;ring
def pBD (s:Solution) (X V:ℝ → Vec) (B:ClosedConeBin) (t r:ℝ) (n:Sphere):ℝ≥0∞:=∫⁻ v in cBMS B n.1 (velocity (V t)),
  ENNReal.ofReal (s.f (r,(X t-(t-r) • n.1,v)))
abbrev ConeCoordinate:=ℝ × ℝ × Sphere
def physicalBinBase (V:ℝ → Vec) (B:ClosedConeBin) (J:Set ℝ):Set ConeCoordinate :=
 {z | z.1 ∈ J ∧ z.2.1 ∈ Icc 0 z.1 ∧ z.1-z.2.1 ∈ Icc B.rmin B.rmax ∧
  q (V z.1) ∈ Icc B.wmin B.wmax ∧
  1-dot z.2.2.1 (velocity (V z.1)) ∈ Icc B.Dmin B.Dmax}
def pBM (V:ℝ → Vec) (B:ClosedConeBin) (J:Set ℝ):Measure ConeCoordinate:=(volume.prod (volume.prod sphereMeasure)).restrict (physicalBinBase V B J)
lemma measurableSet_physicalBinBase {V:ℝ → Vec} (hV:Measurable V) (B:ClosedConeBin) {J:Set ℝ} (hJ:MeasurableSet J):MeasurableSet (physicalBinBase V B J):=by
 have htime:MeasurableSet {z:ConeCoordinate | z.2.1 ∈ Icc 0 z.1}:=(measurableSet_le measurable_const (measurable_fst.comp measurable_snd)).inter
   (measurableSet_le (measurable_fst.comp measurable_snd) measurable_fst)
 exact (hJ.preimage measurable_fst).inter (htime.inter ((measurableSet_Icc.preimage (measurable_fst.sub (measurable_fst.comp measurable_snd))).inter ((measurableSet_Icc.preimage ((contDiff_q (k:=0)).continuous.measurable.comp (hV.comp measurable_fst))).inter (measurableSet_Icc.preimage (measurable_const.sub (continuous_dot.measurable.comp ((measurable_subtype_coe.comp (measurable_snd.comp measurable_snd)).prodMk ((contDiff_velocity (k:=0)).continuous.measurable.comp (hV.comp measurable_fst)))))))))
lemma physicalBinMeasure_volume {V:ℝ → Vec} (hV:Measurable V) (B:ClosedConeBin) {J:Set ℝ} (hJ:MeasurableSet J) {φ:ℝ} (hφ:0 ≤ φ) (hD:B.Dmax ≤ 8*φ^2):pBM V B J univ ≤ volume J*ENNReal.ofReal (B.rmax-B.rmin)*ENNReal.ofReal (384*φ^2):=by
  let A:Set ConeCoordinate:={z | z.1 ∈ J ∧
    z.2.1 ∈ Icc (z.1-B.rmax) (z.1-B.rmin) ∧
    ‖z.2.2.1-velocity (V z.1)‖ ≤ 4*φ}
  have hA:MeasurableSet A:=by
    exact (hJ.preimage measurable_fst).inter (((measurableSet_le (measurable_fst.sub_const _) (measurable_fst.comp measurable_snd)).inter (measurableSet_le (measurable_fst.comp measurable_snd) (measurable_fst.sub_const _))).inter (measurableSet_le (((measurable_subtype_coe.comp (measurable_snd.comp measurable_snd)).sub ((contDiff_velocity (k:=0)).continuous.measurable.comp (hV.comp measurable_fst))).norm) measurable_const))
  have hsub:physicalBinBase V B J ⊆ A:=by
    intro z hz
    refine ⟨hz.1,⟨by linarith [hz.2.2.1.2],by linarith [hz.2.2.1.1]⟩,?_⟩
    apply norm_sub_le_of_deficit (sphere_norm z.2.2).le (norm_velocity_lt_one _).le (by positivity)
    nlinarith [hz.2.2.2.2.2]
  have hmass:(volume.prod (volume.prod sphereMeasure)) A=∫⁻ t in J,
      ENNReal.ofReal (B.rmax-B.rmin)*sphereMeasure {n:Sphere | ‖n.1-velocity (V t)‖ ≤ 4*φ}:=by
    rw [← lintegral_indicator_one hA,lintegral_prod _ (measurable_one.indicator hA).aemeasurable];rw [← lintegral_indicator hJ];apply lintegral_congr;intro t
    by_cases ht:t ∈ J
    · rw [indicator_of_mem ht]
      have he:(fun p:ℝ × Sphere=>A.indicator (fun _=>(1:ℝ≥0∞)) (t,p)) =
          ((Icc (t-B.rmax) (t-B.rmin)) ×ˢ {n:Sphere | ‖n.1-velocity (V t)‖ ≤ 4*φ}).indicator (fun _=>1):=by
        funext p;simp [A,ht,indicator]
      change (∫⁻ p:ℝ × Sphere,A.indicator (fun _=>(1:ℝ≥0∞)) (t,p) ∂(volume.prod sphereMeasure))=_
      rw [he]
      have hS:MeasurableSet ((Icc (t-B.rmax) (t-B.rmin)) ×ˢ
          {n:Sphere | ‖n.1-velocity (V t)‖ ≤ 4*φ}) :=
        measurableSet_Icc.prod (measurableSet_le ((continuous_subtype_val.sub continuous_const).norm.measurable) measurable_const)
      have hsi:=lintegral_indicator_one (μ:=volume.prod sphereMeasure) hS
      calc
        _ = (volume.prod sphereMeasure) ((Icc (t-B.rmax) (t-B.rmin)) ×ˢ
            {n:Sphere | ‖n.1-velocity (V t)‖ ≤ 4*φ}):=hsi
        _ = _:=by
          rw [Measure.prod_prod,Real.volume_Icc];congr 2;ring
    · rw [indicator_of_notMem ht]
      have he:(fun p:ℝ × Sphere=>A.indicator (fun _=>(1:ℝ≥0∞)) (t,p))=0:=by
        funext p;simp [A,ht,indicator]
      change (∫⁻ p:ℝ × Sphere,A.indicator (fun _=>(1:ℝ≥0∞)) (t,p) ∂(volume.prod sphereMeasure))=_
      rw [he];change (∫⁻ _:ℝ × Sphere,(0:ℝ≥0∞) ∂(volume.prod sphereMeasure))=0;exact lintegral_zero
  unfold pBM;rw [Measure.restrict_apply_univ]
  calc
    _ ≤ (volume.prod (volume.prod sphereMeasure)) A:=measure_mono hsub
    _ = _:=hmass
    _ ≤ ∫⁻ _t in J,ENNReal.ofReal (B.rmax-B.rmin)*ENNReal.ofReal (384*φ^2):=by
      apply lintegral_mono;intro t;apply mul_le_mul' le_rfl
      convert sphere_cap_area (by positivity:0 ≤ 4*φ) (velocity (V t)) using 1
      congr 1;ring
    _ = _:=by rw [lintegral_const,Measure.restrict_apply_univ]; ac_rfl
def sourceCellLast (T len:ℝ):ℕ:=⌊T/len⌋₊
def sourceCellLo (len:ℝ) (i:ℕ):ℝ:=i*len
def sourceCellHi (T len:ℝ) (i:ℕ):ℝ:=min T ((i+1:ℕ)*len)
def selectedSourceCells (T len a b r:ℝ):Finset ℕ:=by
 classical
 exact (Finset.range (sourceCellLast T len+1)).filter fun i =>
  sourceCellLo len i ≤ b ∧ a-r ≤ sourceCellHi T len i
lemma sourceCellLast_le {T len:ℝ} (hT:0 ≤ T) (hlen:0 < len):(sourceCellLast T len:ℝ)*len ≤ T:=by
 exact (le_div_iff₀ hlen).mp (Nat.floor_le (div_nonneg hT hlen.le))
lemma sourceCell_mem_prefix {T len:ℝ} (hT:0 ≤ T) (hlen:0 < len) {i:ℕ} (hi:i ≤ sourceCellLast T len):0 ≤ sourceCellLo len i ∧ sourceCellLo len i ≤ sourceCellHi T len i ∧ sourceCellHi T len i ≤ T ∧ sourceCellHi T len i-sourceCellLo len i ≤ len:=by
 have hil:(i:ℝ)*len ≤ T:=(mul_le_mul_of_nonneg_right (by exact_mod_cast hi) hlen.le).trans
  (sourceCellLast_le hT hlen)
 have his:(i:ℝ) ≤ (i+1:ℕ):=by exact_mod_cast Nat.le_succ i
 have hull:(i:ℝ)*len ≤ (i+1:ℕ)*len:=mul_le_mul_of_nonneg_right his hlen.le
 refine ⟨by dsimp [sourceCellLo];positivity,le_min hil hull,min_le_left _ _,?_⟩
 have hh:sourceCellHi T len i ≤ (i:ℝ)*len+len:=by
  unfold sourceCellHi
  simpa only [Nat.cast_add,Nat.cast_one,add_mul,one_mul] using (min_le_right T ((i+1:ℕ)*len))
 dsimp [sourceCellLo];linarith
lemma sourceCell_cover {T len t:ℝ} (hlen:0 < len) (ht:t ∈ Icc 0 T):∃ i ≤ sourceCellLast T len,t ∈ Icc (sourceCellLo len i) (sourceCellHi T len i):=by
 let i:=⌊t/len⌋₊
 have hi:i ≤ sourceCellLast T len:=Nat.floor_mono ((div_le_div_iff_of_pos_right hlen).mpr ht.2);refine ⟨i,hi,?_,le_min ht.2 ?_⟩
 ·exact (le_div_iff₀ hlen).mp (Nat.floor_le (div_nonneg ht.1 hlen.le))
 ·have hh:=Nat.lt_floor_add_one (t/len)
  apply le_of_lt;have hf:=(div_lt_iff₀ hlen).mp hh
  simpa only [Nat.cast_add,Nat.cast_one] using hf
lemma selectedSourceCells_cover {T len a b r:ℝ} (hlen:0 < len):Icc (max 0 (a-r)) (min T b) ⊆ ⋃ i ∈ selectedSourceCells T len a b r,Icc (sourceCellLo len i) (sourceCellHi T len i):=by
 intro t ht;obtain ⟨i,hi,htC⟩:=sourceCell_cover hlen ⟨(le_max_left _ _).trans ht.1,ht.2.trans (min_le_left _ _)⟩;refine mem_iUnion₂.mpr ⟨i,?_,htC⟩
 classical
 exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega),
  htC.1.trans (ht.2.trans (min_le_right _ _)),
  (le_max_right _ _).trans (ht.1.trans htC.2)⟩
lemma selectedSourceCells_subset_prefix {T len a b r:ℝ} (hT:0 ≤ T) (hlen:0 < len) {i:ℕ} (hi:i ∈ selectedSourceCells T len a b r):0 ≤ sourceCellLo len i ∧ sourceCellLo len i ≤ sourceCellHi T len i ∧ sourceCellHi T len i ≤ T ∧ sourceCellHi T len i-sourceCellLo len i ≤ len:=by
 classical
 exact sourceCell_mem_prefix hT hlen (by
  have hh:=Finset.mem_range.mp (Finset.mem_filter.mp hi).1
  omega)
lemma PhaseFlowOn.physical_hit_arrival {E B:Field} {T r t:ℝ} (F:PhaseFlowOn E B T) (zX:ReceiverCurve T) (y:Vec) (hr:r∈Ioo 0 T) (ht:t∈Icc 0 T) (hrt:r<t) (he:t-r=‖(zX t).1-y‖) (htT:t<T):(r,y)∈arrivalDomain F.flow zX T ∧ arrivalTime F.flow zX T (r,y)=t:=by
 have hT:0≤T:=hr.1.le.trans hr.2.le;have hmono:=zX.arrival_strictMono hT y
 have htip:(zX r).1≠y:=by
  intro h;have hm:=hmono (Ioo_subset_Icc_self hr) ht hrt;dsimp only at hm;rw [h,sub_self,norm_zero] at hm;linarith
 have hlast:r+‖(zX T).1-y‖<T:=by
  have hm:=hmono ht ⟨hT,le_rfl⟩ htT;dsimp only at hm;linarith
 have hp:(r,y)∈arrivalDomain F.flow zX T:=⟨hr,hlast,htip⟩;refine ⟨hp,?_⟩
 obtain ⟨hτ,hτe⟩:=F.arrival_time_spec zX hp;apply hmono.injOn ⟨hr.1.le.trans hτ.1.le,hτ.2.le⟩ ht;dsimp only;linarith
lemma dyadicWindow_one_sqrt {D:ℝ} (j:ℕ) (hlo:((2:ℝ)^j)⁻¹^2/2≤D) (hhi:D≤8*((2:ℝ)^j)⁻¹^2):DyadicWindow 1 j (Real.sqrt (D/2)):=by
 have hp:0<(2:ℝ)^j:=by positivity
 have hi:0<((2:ℝ)^j)⁻¹:=inv_pos.mpr hp
 have hD0:0≤D:=(by positivity:0≤((2:ℝ)^j)⁻¹^2/2).trans hlo
 have hD:0≤D/2:=by positivity
 have hsq:=Real.sq_sqrt hD
 have hlo':((2:ℝ)^j)⁻¹/2≤Real.sqrt (D/2):=by
  nlinarith [Real.sqrt_nonneg (D/2)]
 have hhi':Real.sqrt (D/2)≤2*((2:ℝ)^j)⁻¹:=by
  nlinarith [Real.sqrt_nonneg (D/2)]
 constructor
 ·have hh:=mul_le_mul_of_nonneg_left hlo' hp.le
  simpa only [pow_one,← mul_div_assoc,mul_inv_cancel₀ hp.ne'] using hh
 ·have hh:=mul_le_mul_of_nonneg_left hhi' hp.le
  simpa only [pow_one,mul_left_comm,mul_inv_cancel₀ hp.ne',mul_one] using hh
def prefixParticle (s:Solution) (T:ℝ) (p:ℝ × Phase):ℝ:=s.f (prefixClamp T p.1,p.2)
lemma EnergyPrefix.continuous_prefixParticle {s:Solution} {T:ℝ} (hs:EnergyPrefix s T) (hT:0 ≤ T):Continuous (prefixParticle s T):=hs.f_smooth.continuousOn.comp_continuous
  ((continuous_const.max (continuous_const.min continuous_fst)).prodMk continuous_snd)
  (fun p=>⟨prefixClamp_mem hT p.1,mem_univ _⟩)
lemma measurable_coneBinDensity {g:Particle} (hg:Measurable g) {X V:ℝ → Vec} (hX:Measurable X) (hV:Measurable V) (B:ClosedConeBin):Measurable (fun z:ConeCoordinate=>∫⁻ v in cBMS B z.2.2.1 (velocity (V z.1)),ENNReal.ofReal (g (z.2.1,(X z.1-(z.1-z.2.1) • z.2.2.1,v)))):=by
 let H:Set (ConeCoordinate × Vec) :=
  {p | p.2∈cBMS B p.1.2.2.1 (velocity (V p.1.1))}
 have hn:Measurable (fun p:ConeCoordinate × Vec=>p.1.2.2.1):=measurable_subtype_coe.comp (measurable_snd.comp (measurable_snd.comp measurable_fst))
 have hv:Measurable (fun p:ConeCoordinate × Vec=>velocity p.2):=(contDiff_velocity (k:=0)).continuous.measurable.comp measurable_snd
 have ha:Measurable (fun p:ConeCoordinate × Vec=>velocity (V p.1.1)):=(contDiff_velocity (k:=0)).continuous.measurable.comp (hV.comp (measurable_fst.comp measurable_fst))
 have hH:MeasurableSet H:=by
  exact (measurableSet_Icc.preimage ((contDiff_q (k:=0)).continuous.measurable.comp measurable_snd)).inter ((measurableSet_Icc.preimage (measurable_const.sub (continuous_dot.measurable.comp (hn.prodMk hv)))).inter (measurableSet_Icc.preimage (measurable_const.sub (continuous_dot.measurable.comp (ha.prodMk hv)))))
 have hf:Measurable (fun p:ConeCoordinate × Vec =>
   ENNReal.ofReal (g (p.1.2.1,(X p.1.1-(p.1.1-p.1.2.1) • p.1.2.2.1,p.2)))):=by
  exact (hg.comp ((measurable_fst.comp (measurable_snd.comp measurable_fst)).prodMk (((hX.comp (measurable_fst.comp measurable_fst)).sub (((measurable_fst.comp measurable_fst).sub (measurable_fst.comp (measurable_snd.comp measurable_fst))).smul hn)).prodMk measurable_snd))).ennreal_ofReal
 have hm:Measurable (fun z:ConeCoordinate =>
   ∫⁻ v:Vec,H.indicator (fun p=>ENNReal.ofReal (g (p.1.2.1,
    (X p.1.1-(p.1.1-p.1.2.1) • p.1.2.2.1,p.2)))) (z,v)) :=
  (hf.indicator hH).lintegral_prod_right'
 convert hm using 1
 ext z;rw [← lintegral_indicator (measurableSet_coneBinMomentumSet B _ _)];apply lintegral_congr;intro v
 rfl
def closedBinHits (α:Phase → ℝ → Phase) (zX:ℝ → Phase) (B:ClosedConeBin) (S:Set Phase) (a b c d:ℝ) (z:Phase):Set ℝ :=
 {r | z∈S ∧ r∈Icc c d ∧ ∃ t∈Icc a b,InClosedConeBin α zX B t r z}
lemma closedBinHits_clip_receiver (α:Phase → ℝ → Phase) (zX:ℝ → Phase) (B:ClosedConeBin) (S:Set Phase) (a b c d:ℝ):closedBinHits α zX B S a b c d=closedBinHits α zX B S (max a c) (min b (d+B.rmax)) c d:=by
 funext z;ext r;constructor
 ·rintro ⟨hz,hr,t,ht,hbin⟩
  have hrt:r ≤ t:=by
   have hh:=hbin.1;linarith [norm_nonneg ((zX t).1-(α z r).1)]
  exact ⟨hz,hr,t,⟨max_le ht.1 (hr.1.trans hrt),le_min ht.2 (by
   have hh:=hbin.2.1.2;linarith [hr.2])⟩,hbin⟩
 ·rintro ⟨hz,hr,t,ht,hbin⟩
  exact ⟨hz,hr,t,⟨(le_max_left a c).trans ht.1,ht.2.trans (min_le_left _ _)⟩,hbin⟩
lemma PhaseFlowOn.compact_closedBinHits_joint {s:Solution} {T a b c d:ℝ} (F:PhaseFlowOn s.E s.B T) (hs:EnergyPrefix s T) (hT:0 ≤ T) (zX:ReceiverCurve T) (B:ClosedConeBin) {S:Set Phase} (hS:IsCompact S) (hJ:Icc a b ⊆ Icc 0 T) (hC:Icc c d ⊆ Icc 0 T):IsCompact {p:ℝ × Phase | p.1∈closedBinHits F.flow zX B S a b c d p.2}:=by
  let K:Set (ℝ × ℝ × Phase):=(Icc a b ×ˢ (Icc c d ×ˢ S)) ∩
    {p | InClosedConeBin (prefixFlow F.flow T) (prefixCurve T zX) B p.1 p.2.1 p.2.2}
  have hK:IsCompact K:=(isCompact_Icc.prod (isCompact_Icc.prod hS)).inter_right
    (isClosed_inClosedConeBin (F.continuous_prefixFlow hs hT) (zX.continuous_prefixCurve hT) B)
  convert hK.image continuous_snd using 1
  ext p;constructor
  · rintro ⟨hz,hr,t,ht,hbin⟩
    refine ⟨(t,p),⟨⟨ht,hr,hz⟩,?_⟩,rfl⟩
    change InClosedConeBin (prefixFlow F.flow T) (prefixCurve T zX) B t p.1 p.2
    simpa only [InClosedConeBin,prefixFlow,prefixCurve,prefixClamp_eq (hJ ht),prefixClamp_eq (hC hr)] using hbin
  · rintro ⟨⟨t,r,z⟩,⟨⟨ht,hr,hz⟩,hbin⟩,rfl⟩
    refine ⟨hz,hr,t,ht,?_⟩
    change InClosedConeBin (prefixFlow F.flow T) (prefixCurve T zX) B t r z at hbin
    simpa only [InClosedConeBin,prefixFlow,prefixCurve,prefixClamp_eq (hJ ht),prefixClamp_eq (hC hr)] using hbin
lemma PhaseFlowOn.measurable_closedBinHits_duration {s:Solution} {T a b c d:ℝ} (F:PhaseFlowOn s.E s.B T) (hs:EnergyPrefix s T) (hT:0 ≤ T) (zX:ReceiverCurve T) (B:ClosedConeBin) {S:Set Phase} (hS:IsCompact S) (hJ:Icc a b ⊆ Icc 0 T) (hC:Icc c d ⊆ Icc 0 T):Measurable fun z=>volume (closedBinHits F.flow zX B S a b c d z):=measurable_measure_prodMk_right (F.compact_closedBinHits_joint hs hT zX B hS hJ hC).measurableSet
lemma PhaseFlowOn.closedBinHits_occupation_le_sum {s:Solution} {T a b c d:ℝ} (F:PhaseFlowOn s.E s.B T) (hs:EnergyPrefix s T) (hT:0 ≤ T) (zX:ReceiverCurve T) (B:ClosedConeBin) {S:Set Phase} (hS:IsCompact S) {ι:Type*} (N:Finset ι) (l u:ι → ℝ) (hJ:Icc a b ⊆ Icc 0 T) (hC:∀ i∈N,Icc (l i) (u i) ⊆ Icc 0 T) (hcover:Icc c d ⊆ ⋃ i∈N,Icc (l i) (u i)):labelOccupation (fun z=>s.f (0,z)) (closedBinHits F.flow zX B S a b c d) ≤ ∑ i∈N,labelOccupation (fun z=>s.f (0,z)) (closedBinHits F.flow zX B S a b (l i) (u i)):=by
  have hfm:Measurable (fun z:Phase=>ENNReal.ofReal (s.f (0,z))):=(hs.f_smooth.continuousOn.comp_continuous (continuous_const.prodMk continuous_id)
      (fun _=>⟨⟨le_rfl,hT⟩,mem_univ _⟩)).measurable.ennreal_ofReal
  have hsub (z:Phase):closedBinHits F.flow zX B S a b c d z ⊆
      ⋃ i∈N,closedBinHits F.flow zX B S a b (l i) (u i) z:=by
    rintro r ⟨hz,hr,t,ht,hbin⟩
    obtain ⟨i,hi,hrC⟩:=mem_iUnion₂.mp (hcover hr);exact mem_iUnion₂.mpr ⟨i,hi,hz,hrC,t,ht,hbin⟩
  unfold labelOccupation
  rw [← lintegral_finsetSum (f:=fun i z=>ENNReal.ofReal (s.f (0,z)) *
    volume (closedBinHits F.flow zX B S a b (l i) (u i) z)) N (fun i hi=>hfm.mul
    (F.measurable_closedBinHits_duration hs hT zX B hS hJ (hC i hi)))]
  apply lintegral_mono;intro z
  calc
    _ ≤ ENNReal.ofReal (s.f (0,z))*∑ i∈N, volume (closedBinHits F.flow zX B S a b (l i) (u i) z) := mul_le_mul' le_rfl ((measure_mono (hsub z)).trans (measure_biUnion_finset_le _ _))
    _ = _:=Finset.mul_sum _ _ _
lemma closedBinHits_clip_source (α:Phase → ℝ → Phase) (zX:ℝ → Phase) (B:ClosedConeBin) (S:Set Phase) (a b T:ℝ):closedBinHits α zX B S a b 0 T=closedBinHits α zX B S a b (max 0 (a-B.rmax)) (min T b):=by
 funext z;ext r;constructor
 ·rintro ⟨hz,hr,t,ht,hbin⟩
  have hrt:r ≤ t:=by
   have hh:=hbin.1;linarith [norm_nonneg ((zX t).1-(α z r).1)]
  refine ⟨hz,⟨max_le hr.1 ?_,le_min hr.2 (hrt.trans ht.2)⟩,t,ht,hbin⟩
  linarith [hbin.2.1.2,ht.1]
 ·rintro ⟨hz,hr,t,ht,hbin⟩
  exact ⟨hz,⟨(le_max_left _ _).trans hr.1,hr.2.trans (min_le_left _ _)⟩,t,ht,hbin⟩
def closedBinEulerian (α:Phase → ℝ → Phase) (zX:ℝ → Phase) (T:ℝ) (B:ClosedConeBin) (S:Set Phase) (a b c d:ℝ):Set (ℝ × Phase) :=
 (fun p:ℝ × Phase=>(p.1,prefixFlow α T p.2 p.1)) ''
  {p:ℝ × Phase | p.1∈closedBinHits α zX B S a b c d p.2}
   ∩ spaceConeDomain α zX T
lemma measurableSet_spaceConeDomain (α:Phase → ℝ → Phase) (zX:ℝ → Phase) (T:ℝ):MeasurableSet (spaceConeDomain α zX T):=by
 exact (measurable_fst measurableSet_Ioo).inter (measurableSet_lt (measurable_snd.fst.sub measurable_const).norm (measurable_const.sub measurable_fst))
lemma PhaseFlowOn.measurable_closedBinEulerian {s:Solution} {T a b c d:ℝ} (F:PhaseFlowOn s.E s.B T) (hs:EnergyPrefix s T) (hT:0 ≤ T) (zX:ReceiverCurve T) (B:ClosedConeBin) {S:Set Phase} (hS:IsCompact S) (hJ:Icc a b⊆Icc 0 T) (hC:Icc c d⊆Icc 0 T):MeasurableSet (closedBinEulerian F.flow zX T B S a b c d):=((F.compact_closedBinHits_joint hs hT zX B hS hJ hC).image
  (continuous_fst.prodMk (F.continuous_prefixFlow hs hT))).measurableSet.inter (measurableSet_spaceConeDomain _ _ _)
lemma PhaseFlowOn.mem_closedBinEulerian_iff {E B:Field} {T a b c d r:ℝ} (F:PhaseFlowOn E B T) (zX:ReceiverCurve T) (z:Phase) (C:ClosedConeBin) (S:Set Phase) (hC:Icc c d⊆Icc 0 T):(r,F.flow z r)∈closedBinEulerian F.flow zX T C S a b c d ↔ r∈closedBinHits F.flow zX C S a b c d z ∧ (r,F.flow z r)∈spaceConeDomain F.flow zX T:=by
 constructor
 ·rintro ⟨⟨⟨r',z'⟩,hh,he⟩,hd⟩
  have hr:r'=r:=congrArg Prod.fst he
  subst r'
  have heq:F.flow z' r=F.flow z r:=by
   have h:=congrArg Prod.snd he
   simpa only [prefixFlow,prefixClamp_eq (hC hh.2.1)] using h
  have hz:z'=z:=(F.bijective r (hC hh.2.1)).1 heq
  subst z'
  exact ⟨hh,hd⟩
 ·rintro ⟨hh,hd⟩
  refine ⟨⟨(r,z),hh,?_⟩,hd⟩
  simp only [prefixFlow,prefixClamp_eq (hC hh.2.1)]
lemma PhaseFlowOn.closedBinEulerian_occupation_le {s:Solution} {T a b c d:ℝ} (F:PhaseFlowOn s.E s.B T) (hs:EnergyPrefix s T) (hT:0 ≤ T) (zX:ReceiverCurve T) (B:ClosedConeBin) {S:Set Phase} (hS:IsCompact S) (hJ:Icc a b⊆Icc 0 T) (hC:Icc c d⊆Icc 0 T):coneOccupation F.flow zX T s.f (closedBinEulerian F.flow zX T B S a b c d) ≤ labelOccupation (fun z=>s.f (0,z)) (closedBinHits F.flow zX B S a b c d):=by
 rw [F.cone_occupation_identity hT zX hs.f_smooth hs.vlasov (F.measurable_closedBinEulerian hs hT zX B hS hJ hC) inter_subset_right];unfold labelOccupation;apply lintegral_mono;intro z;apply mul_le_mul' le_rfl;apply measure_mono;intro r hr;exact ((F.mem_closedBinEulerian_iff zX z B S hC).mp hr.2).1
lemma PhaseFlowOn.closedBinEulerian_properties {E B:Field} {T a b c d:ℝ} (F:PhaseFlowOn E B T) (zX:ReceiverCurve T) (C:ClosedConeBin) (S:Set Phase) (hC:Icc c d ⊆ Icc 0 T):∀ p ∈ closedBinEulerian F.flow zX T C S a b c d,p.1 ∈ Icc c d ∧ C.qmin ≤ q p.2.2 ∧ ∃ z,p.2=F.flow z p.1 ∧ ∃ t∈Icc a b,InClosedConeBin F.flow zX C t p.1 z:=by
 rintro p ⟨⟨⟨r,z⟩,⟨_,hr,t,ht,hbin⟩,he⟩,_⟩
 dsimp only at he
 have heq:(r,F.flow z r)=p:=by
  simpa only [prefixFlow,prefixClamp_eq (hC hr)] using he
 clear he
 subst p
 exact ⟨hr,hbin.2.2.1.1,z,rfl,t,ht,hbin⟩
lemma lintegral_add_left_Ioo (s T:ℝ) (f:ℝ → ℝ≥0∞):(∫⁻ r in Ioo (0:ℝ) (T-s),f (s+r))=∫⁻ t in Ioo s T,f t:=by
  rw [← lintegral_indicator measurableSet_Ioo,← lintegral_indicator measurableSet_Ioo]
  calc
    _ = ∫⁻ r:ℝ,(Ioo s T).indicator f (s+r):=by
      apply lintegral_congr;intro r
      have he:r∈Ioo 0 (T-s) ↔ s+r∈Ioo s T:=by
        simp only [mem_Ioo];constructor <;> intro h <;> constructor <;> linarith [h.1,h.2]
      by_cases hr:r∈Ioo 0 (T-s)
      · rw [indicator_of_mem hr,indicator_of_mem (he.mp hr)]
      · rw [indicator_of_notMem hr,indicator_of_notMem (mt he.mpr hr)]
    _ = _:=lintegral_add_left_eq_self _ _
lemma lintegral_retarded_triangle (T:ℝ) {f:ℝ × ℝ → ℝ≥0∞} (hf:Measurable f):(∫⁻ s in Ioo (0:ℝ) T,∫⁻ r in Ioo (0:ℝ) (T-s),f (s+r,s))=∫⁻ t in Ioo (0:ℝ) T,∫⁻ s in Ioo (0:ℝ) t,f (t,s):=by
  let H:Set (ℝ × ℝ):={p | 0<p.1 ∧ p.1<p.2 ∧ p.2<T}
  let g:ℝ × ℝ → ℝ≥0∞:=H.indicator (fun p=>f (p.2,p.1))
  have hH:MeasurableSet H:=(measurableSet_lt measurable_const measurable_fst).inter
      ((measurableSet_lt measurable_fst measurable_snd).inter (measurableSet_lt measurable_snd measurable_const))
  have hg:Measurable g:=(hf.comp (measurable_snd.prodMk measurable_fst)).indicator hH
  calc
    _ = ∫⁻ s:ℝ,∫⁻ t:ℝ,g (s,t):=by
      rw [← lintegral_indicator measurableSet_Ioo];apply lintegral_congr;intro s
      by_cases hs:s∈Ioo 0 T
      · rw [indicator_of_mem hs,lintegral_add_left_Ioo s T (fun t=>f (t,s)),← lintegral_indicator measurableSet_Ioo]
        apply lintegral_congr;intro t
        have he:(s,t)∈H ↔ t∈Ioo s T:=by simp only [H,mem_ofPred_eq,mem_Ioo,hs.1,true_and]
        by_cases ht:t∈Ioo s T
        · simp only [g,indicator_of_mem ht,indicator_of_mem (he.mpr ht)]
        · simp only [g,indicator_of_notMem ht,indicator_of_notMem (mt he.mp ht)]
      · rw [indicator_of_notMem hs]
        symm;apply lintegral_eq_zero_of_ae_eq_zero;apply ae_of_all;intro t
        exact indicator_of_notMem (fun hh=>hs ⟨hh.1,hh.2.1.trans hh.2.2⟩) _
    _ = ∫⁻ t:ℝ,∫⁻ s:ℝ,g (s,t):=lintegral_lintegral_swap hg.aemeasurable
    _ = _:=by
      rw [← lintegral_indicator measurableSet_Ioo];apply lintegral_congr;intro t
      by_cases ht:t∈Ioo 0 T
      · rw [indicator_of_mem ht,← lintegral_indicator measurableSet_Ioo]
        apply lintegral_congr;intro s
        have he:(s,t)∈H ↔ s∈Ioo 0 t:=by simp only [H,mem_ofPred_eq,mem_Ioo,ht.2,and_true]
        by_cases hs:s∈Ioo 0 t
        · simp only [g,indicator_of_mem hs,indicator_of_mem (he.mpr hs)]
        · simp only [g,indicator_of_notMem hs,indicator_of_notMem (mt he.mp hs)]
      · rw [indicator_of_notMem ht]
        apply lintegral_eq_zero_of_ae_eq_zero;apply ae_of_all;intro s
        exact indicator_of_notMem (fun hh=>ht ⟨hh.1.trans hh.2.1,hh.2.2⟩) _
lemma lintegral_retarded_triangle_parameter {Ω:Type*} [MeasurableSpace Ω] (μ:Measure Ω) [SFinite μ] (T:ℝ) {f:ℝ × ℝ × Ω → ℝ≥0∞} (hf:Measurable f):(∫⁻ s in Ioo (0:ℝ) T,∫⁻ n:Ω,∫⁻ r in Ioo (0:ℝ) (T-s),f (s+r,s,n) ∂volume ∂μ)=∫⁻ t in Ioo (0:ℝ) T,∫⁻ s in Ioo (0:ℝ) t,∫⁻ n:Ω,f (t,s,n) ∂μ:=by
  have hm:Measurable (fun p:(ℝ × ℝ) × Ω=>f (p.1.1,p.1.2,p.2)):=hf.comp ((measurable_fst.comp measurable_fst).prodMk
      ((measurable_snd.comp measurable_fst).prodMk measurable_snd))
  calc
    _ = ∫⁻ s in Ioo (0:ℝ) T,∫⁻ r in Ioo (0:ℝ) (T-s),∫⁻ n:Ω,f (s+r,s,n) ∂μ:=by
      apply setLIntegral_congr_fun measurableSet_Ioo;intro s _
      have hg:Measurable (fun p:Ω × ℝ=>f (s+p.2,s,p.1)):=hf.comp ((measurable_const.add measurable_snd).prodMk
          (measurable_const.prodMk measurable_fst))
      exact lintegral_lintegral_swap hg.aemeasurable
    _ = _:=lintegral_retarded_triangle T hm.lintegral_prod_right'
def dyadicCut (x:ℝ):ℝ:=1-Real.smoothTransition (x-1)
def dyadicBump (x:ℝ):ℝ:=dyadicCut x-dyadicCut (2*x)
def dyadicFactor (n:ℕ) (x:ℝ):ℝ:=dyadicBump ((2:ℝ)^n*x)
lemma dyadicCut_one {x:ℝ} (hx:x≤1):dyadicCut x=1:=by
 simp only [dyadicCut,Real.smoothTransition.zero_of_nonpos (sub_nonpos.mpr hx),sub_zero]
lemma dyadicCut_zero {x:ℝ} (hx:2≤x):dyadicCut x=0:=by
 rw [dyadicCut,Real.smoothTransition.one_of_one_le (by linarith),sub_self]
lemma dyadicCut_antitone:Antitone dyadicCut:=by
 intro x y hxy;exact sub_le_sub_left (Real.smoothTransition.monotone (sub_le_sub_right hxy 1)) 1
lemma dyadicBump_zero_left {x:ℝ} (hx:x≤1/2):dyadicBump x=0:=by
 rw [dyadicBump,dyadicCut_one (by linarith),dyadicCut_one (by linarith),sub_self]
lemma dyadicBump_zero_right {x:ℝ} (hx:2≤x):dyadicBump x=0:=by
 rw [dyadicBump,dyadicCut_zero hx,dyadicCut_zero (by linarith),sub_self]
lemma dyadicBump_nonneg (x:ℝ):0≤dyadicBump x:=by
 by_cases hx:x≤1/2
 ·rw [dyadicBump_zero_left hx]
 ·exact sub_nonneg.mpr (dyadicCut_antitone (by linarith:x≤2*x))
lemma dyadicFactor_nonneg (n:ℕ) (x:ℝ):0≤dyadicFactor n x:=dyadicBump_nonneg _
lemma dyadicFactor_eq (n:ℕ) (x:ℝ):dyadicFactor n x=dyadicCut ((2:ℝ)^n*x)-dyadicCut ((2:ℝ)^(n+1)*x):=by
 simp only [dyadicFactor,dyadicBump,pow_succ];congr 2;ring
lemma sum_dyadicFactor (N:ℕ) (x:ℝ):∑ n ∈ Finset.range N,dyadicFactor n x=dyadicCut x-dyadicCut ((2:ℝ)^N*x):=by
  induction N with
  | zero=>simp
  | succ N ih=>rw [Finset.sum_range_succ,ih,dyadicFactor_eq];ring
lemma dyadicFactor_zero_large {x:ℝ} {n:ℕ} (hn:2≤(2:ℝ)^n*x):dyadicFactor n x=0:=dyadicBump_zero_right hn
lemma dyadicFactor_eventually_zero {x:ℝ} (hx:0<x):∃ N:ℕ,∀ n,N≤n → ∀ y,x/2<y → dyadicFactor n y=0:=by
 obtain ⟨N,hN⟩:=pow_unbounded_of_one_lt (4/x) (by norm_num:(1:ℝ)<2)
 refine ⟨N,fun n hn y hy=>dyadicFactor_zero_large ?_⟩
 have hpow:=pow_le_pow_right₀ (by norm_num:(1:ℝ)≤2) hn
 have hN':4<(2:ℝ)^N*x:=(div_lt_iff₀ hx).mp hN
 have hp:0<(2:ℝ)^n:=by positivity
 nlinarith [mul_le_mul_of_nonneg_right hpow hx.le]
lemma tsum_dyadicFactor {x:ℝ} (hx:0<x) (hx1:x≤1):∑' n:ℕ,dyadicFactor n x=1:=by
 obtain ⟨N,hN⟩:=dyadicFactor_eventually_zero hx
 have hz (n:ℕ) (hn:n ∉ Finset.range N):dyadicFactor n x=0 :=
  hN n (Nat.le_of_not_gt (by simpa only [Finset.mem_range] using hn)) x (by linarith)
 rw [tsum_eq_sum (s:=Finset.range N) hz,sum_dyadicFactor,dyadicCut_one hx1]
 have hN':=hN N le_rfl (x/2+x/4) (by linarith)
 obtain ⟨M,hM⟩:=pow_unbounded_of_one_lt (2/x) (by norm_num:(1:ℝ)<2)
 have hm:2≤(2:ℝ)^(max N M)*x:=((div_lt_iff₀ hx).mp hM).le.trans
   (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) (le_max_right N M)) hx.le)
 have he:=sum_dyadicFactor (max N M) x
 have hs:∑ n ∈ Finset.range (max N M),dyadicFactor n x =
   ∑ n ∈ Finset.range N,dyadicFactor n x:=by
  symm;apply Finset.sum_subset (Finset.range_mono (le_max_left N M));intro n _ hn;exact hz n hn
 rw [hs,sum_dyadicFactor,dyadicCut_one hx1,dyadicCut_zero hm,sub_zero] at he;exact he
def DyadicBand (n:ℕ) (x:ℝ):Prop:=1/2≤(2:ℝ)^n*x ∧ (2:ℝ)^n*x≤2
lemma dyadicFactor_tsupport {n:ℕ} {x:ℝ} (hx:x ∈ tsupport (dyadicFactor n)):DyadicBand n x:=by
  have hcl:IsClosed {x:ℝ | DyadicBand n x}:=(isClosed_le continuous_const (continuous_const.mul continuous_id)).inter
      (isClosed_le (continuous_const.mul continuous_id) continuous_const)
  apply (closure_minimal (s:=(Function.support (dyadicFactor n))) ?_ hcl) hx
  intro y hy;constructor
  · by_contra hn
    exact hy (dyadicBump_zero_left (le_of_lt (lt_of_not_ge hn)))
  · by_contra hn
    exact hy (dyadicBump_zero_right (le_of_lt (lt_of_not_ge hn)))
def dyadicMultiFactor {ι:Type*} [Fintype ι] (n:ι → ℕ) (x:ι → ℝ):ℝ:=∏ i,dyadicFactor (n i) (x i)
lemma dyadicMultiFactor_nonneg {ι:Type*} [Fintype ι] (n:ι→ℕ) (x:ι→ℝ):0≤dyadicMultiFactor n x:=Finset.prod_nonneg (fun _i _=>dyadicFactor_nonneg _ _)
lemma dyadicMultiFactor_positive_bands {ι:Type*} [Fintype ι] {n:ι→ℕ} {x:ι→ℝ} (h:0<dyadicMultiFactor n x):∀ i,DyadicBand (n i) (x i):=by
 classical
 intro i;apply dyadicFactor_tsupport;apply subset_tsupport;intro he;have hz:dyadicMultiFactor n x=0:=Finset.prod_eq_zero (Finset.mem_univ i) he;linarith
def physicalCutoffCoordinates (T r:ℝ) (n v w:Vec):Fin 4 → ℝ:=![1/q v,Real.sqrt ((1-dot n (velocity v))/2),
  Real.sqrt ((1-dot n (velocity w))/2),r/max 1 T]
lemma physicalCutoffCoordinates_pos {T r:ℝ} {n v w:Vec} (hn:‖n‖=1) (hr:0<r):∀ i,0<physicalCutoffCoordinates T r n v w i:=by
 intro i
 fin_cases i <;> simp only [physicalCutoffCoordinates]
 ·exact one_div_pos.mpr (q_pos v)
 ·exact Real.sqrt_pos.mpr (div_pos (cone_denom_pos v n hn) (by norm_num))
 ·exact Real.sqrt_pos.mpr (div_pos (cone_denom_pos w n hn) (by norm_num))
 ·exact div_pos hr (lt_of_lt_of_le (by norm_num) (le_max_left _ _))
lemma real_deficit_le_two {n:Vec} (hn:‖n‖=1) (v:Vec):1-dot n (velocity v) ≤ 2:=by
 have h:=(abs_dot_le n (velocity v)).trans (by simpa only [hn,one_mul] using (norm_velocity_lt_one v).le)
 linarith [neg_abs_le (dot n (velocity v))]
lemma physicalCutoffCoordinates_le_one {T r:ℝ} {n v w:Vec} (hn:‖n‖=1) (hr:r ≤ max 1 T):∀ i,physicalCutoffCoordinates T r n v w i≤1:=by
 intro i
 fin_cases i <;> simp only [physicalCutoffCoordinates]
 ·apply (div_le_one (q_pos v)).mpr
  have hs:=q_sq v;nlinarith [q_pos v,sq_nonneg ‖v‖]
 ·apply (Real.sqrt_le_iff).mpr
  constructor
  ·norm_num
  ·nlinarith [real_deficit_le_two hn v]
 ·apply (Real.sqrt_le_iff).mpr
  constructor
  ·norm_num
  ·nlinarith [real_deficit_le_two hn w]
 ·exact (div_le_one (lt_of_lt_of_le (by norm_num) (le_max_left _ _))).mpr hr
def sRep (n:ℕ):ℝ:=64*(2:ℝ)^n
def cRep (n:ℕ):ℝ:=(2:ℝ)⁻¹^n
lemma dyadicBand_capped_range {n:ℕ} {x:ℝ} (h:DyadicBand n x):cRep n/2≤x ∧ x≤2*cRep n:=by
 have hp:0<(2:ℝ)^n:=by positivity
 have he:cRep n=((2:ℝ)^n)⁻¹:=by simp [cRep,inv_pow]
 rw [he];constructor
 ·rw [inv_eq_one_div,div_div]
  exact (div_le_iff₀ (mul_pos hp (by norm_num))).mpr (by nlinarith [h.1])
 ·rw [inv_eq_one_div,mul_one_div]
  exact (le_div_iff₀ hp).mpr (by nlinarith [h.2])
lemma dyadicBand_source_range {n:ℕ} {v:Vec} (h:DyadicBand n (1/q v)):sRep n/128≤q v ∧ q v≤ sRep n/32:=by
 have hlo:=h.1;have hhi:=h.2;rw [mul_one_div] at hlo hhi;have ha:=(le_div_iff₀ (q_pos v)).mp hlo;have hb:=(div_le_iff₀ (q_pos v)).mp hhi;dsimp [sRep];constructor <;> linarith
lemma sourceRepresentative_mem_range {n:ℕ} {v:Vec} {P:ℝ} (h:DyadicBand n (1/q v)) (hP:1024*q v≤P):sRep n∈Icc (64:ℝ) P:=by
 have hh:=dyadicBand_source_range h
 have hp:(1:ℝ)≤(2:ℝ)^n:=one_le_pow₀ (by norm_num)
 constructor
 ·dsimp [sRep];linarith
 ·nlinarith [q_pos v]
lemma dyadicBand_angular_range {n:ℕ} {d:ℝ} (hd:0≤d) (h:DyadicBand n (Real.sqrt (d/2))):(cRep n)^2/2≤d ∧ d≤8*(cRep n)^2:=by
 have hh:=dyadicBand_capped_range h
 have hp:0<cRep n:=by dsimp [cRep];positivity
 have hs:=Real.sq_sqrt (by positivity:0≤d/2)
 have hn:=Real.sqrt_nonneg (d/2)
 have hlo:=mul_self_le_mul_self (by positivity:0≤cRep n/2) hh.1
 have hhi:=mul_self_le_mul_self hn hh.2;constructor <;> nlinarith
lemma dyadicBand_radius_range {n:ℕ} {T r:ℝ} (h:DyadicBand n (r/max 1 T)):max 1 T*cRep n/2≤r ∧ r≤2*max 1 T*cRep n:=by
 have hm:0 < max (1:ℝ) T:=lt_of_lt_of_le (by norm_num) (le_max_left _ _)
 have hh:=dyadicBand_capped_range h;have ha:=(le_div_iff₀ hm).mp hh.1;have hb:=(div_le_iff₀ hm).mp hh.2;constructor <;> nlinarith
lemma sourceRepresentative_sum_bound {x:ℝ} (hx:0≤x) (S:Finset ℕ) (hS:∀n∈S,sRep n≤x):∑n∈S,sRep n≤2*x:=by
  classical
  have hgeom (N:ℕ):∑n∈Finset.range (N+1),sRep n≤2*sRep N:=by
    induction N with
    | zero=>norm_num [sRep]
    | succ N ih =>
      rw [Finset.sum_range_succ]
      have he:sRep (N+1)=2*sRep N:=by
        dsimp only [sRep];rw [pow_succ];ring
      rw [he];linarith
  by_cases hne:S.Nonempty
  · let N:=S.max' hne
    have hsub:S⊆Finset.range (N+1):=by
      intro n hn;apply Finset.mem_range.mpr;have hh:=S.le_max' n hn;change n≤N at hh
      omega
    have hs:(∑n∈S,sRep n)≤∑n∈Finset.range (N+1),sRep n :=
      Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _=>by dsimp only [sRep];positivity)
    exact hs.trans ((hgeom N).trans (mul_le_mul_of_nonneg_left (hS N (S.max'_mem hne)) (by norm_num)))
  · rw [Finset.not_nonempty_iff_eq_empty.mp hne,Finset.sum_empty]
    positivity
lemma geometric_min_summable_bound {A B x y:ℝ} (hA:0≤A) (hB:0≤B) (hx:1<x) (hy:1<y):Summable (fun k:ℤ=>min (A*x^k) (B*y^(-k))) ∧ (∑' k:ℤ,min (A*x^k) (B*y^(-k))) ≤ A/(1-x⁻¹)+B/(1-y⁻¹):=by
  let f:ℤ → ℝ:=fun k=>min (A*x^k) (B*y^(-k))
  have hx0:0<x:=zero_lt_one.trans hx;have hy0:0<y:=zero_lt_one.trans hy
  have hxi:|x⁻¹|<1:=by rw [abs_of_pos (inv_pos.mpr hx0)];exact inv_lt_one_of_one_lt₀ hx
  have hyi:|y⁻¹|<1:=by rw [abs_of_pos (inv_pos.mpr hy0)];exact inv_lt_one_of_one_lt₀ hy
  have hf0 (k:ℤ):0≤f k:=le_min (mul_nonneg hA (zpow_pos hx0 _).le) (mul_nonneg hB (zpow_pos hy0 _).le)
  have hp (n:ℕ):f n≤B*(y⁻¹)^n:=by
    calc
      _ ≤ B*y^(-(n:ℤ)):=min_le_right _ _
      _ = _:=by rw [zpow_neg,zpow_natCast,inv_pow]
  have hm (n:ℕ):f (-(n:ℤ))≤A*(x⁻¹)^n:=by
    calc
      _ ≤ A*x^(-(n:ℤ)):=min_le_left _ _
      _ = _:=by rw [zpow_neg,zpow_natCast,inv_pow]
  have hps:Summable (fun n:ℕ=>f n) :=
    .of_nonneg_of_le (fun n=>hf0 _) hp ((summable_geometric_of_abs_lt_one hyi).mul_left B)
  have hms:Summable (fun n:ℕ=>f (-(n:ℤ))) :=
    .of_nonneg_of_le (fun n=>hf0 _) hm ((summable_geometric_of_abs_lt_one hxi).mul_left A)
  have hs:Summable f:=hps.of_nat_of_neg hms;refine ⟨hs,?_⟩
  have hpb:=hps.tsum_le_tsum hp ((summable_geometric_of_abs_lt_one hyi).mul_left B);have hmb:=hms.tsum_le_tsum hm ((summable_geometric_of_abs_lt_one hxi).mul_left A);rw [tsum_mul_left,tsum_geometric_of_abs_lt_one hyi] at hpb;rw [tsum_mul_left,tsum_geometric_of_abs_lt_one hxi] at hmb;change (∑' k,f k)≤_;rw [hps.tsum_of_nat_of_neg hms];change (∑' n:ℕ,f n)+(∑' n:ℕ,f (-(n:ℤ)))-f 0≤_;simp only [div_eq_mul_inv];linarith [hf0 0]
lemma geometric_min_shift_bound {A B x y:ℝ} (hA:0≤A) (hB:0≤B) (hx:1<x) (hy:1<y) (n:ℤ):(∑' k:ℤ,min (A*x^k) (B*y^(-k))) ≤ A*x^n/(1-x⁻¹)+B*y^(-n)/(1-y⁻¹):=by
 have hn:=geometric_min_summable_bound
  (mul_nonneg hA (zpow_pos (zero_lt_one.trans hx) n).le)
  (mul_nonneg hB (zpow_pos (zero_lt_one.trans hy) (-n)).le) hx hy
 have he:(fun k:ℤ=>min (A*x^n*x^k) (B*y^(-n)*y^(-k))) =
   (fun k:ℤ=>min (A*x^(k+n)) (B*y^(-(k+n)))):=by
  funext k;rw [zpow_add₀ (ne_of_gt (zero_lt_one.trans hx)),neg_add,zpow_add₀ (ne_of_gt (zero_lt_one.trans hy))];congr 1 <;> ring_nf
 rw [he] at hn
 have ht:=(Equiv.addRight n).tsum_eq (fun k:ℤ=>min (A*x^k) (B*y^(-k)))
 simp only [Equiv.coe_addRight] at ht;rw [ht] at hn;exact hn.2
lemma dyadic_balance_at {a b α β R:ℝ} (ha:0≤a) (hb:0≤b) (hα:0<α) (hβ:0<β) (hR:0<R):(∑' k:ℤ,min (a*((2:ℝ)^k)^α) (b*((2:ℝ)^k)^(-β))) ≤ a*R^α/(1-(2^α)⁻¹)+2^β*(b*R^(-β))/(1-(2^β)⁻¹):=by
  obtain ⟨n,hn,hRn⟩:=exists_mem_Ico_zpow hR (by norm_num:(1:ℝ)<2)
  have hn0:0<(2:ℝ)^n:=zpow_pos (by norm_num) _
  have hnear:a*(2^α)^n≤a*R^α:=by
    rw [Real.rpow_zpow_comm (by norm_num:(0:ℝ)≤2)]
    exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hn0.le hn hα.le) ha
  have hlow:R/2≤(2:ℝ)^n:=by
    rw [zpow_add₀ (by norm_num:(2:ℝ)≠0),zpow_one] at hRn
    linarith
  have hfar:b*(2^β)^(-n)≤2^β*(b*R^(-β)):=by
    rw [Real.rpow_zpow_comm (by norm_num:(0:ℝ)≤2),zpow_neg,
      Real.inv_rpow hn0.le,← Real.rpow_neg hn0.le]
    have hh:=mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_nonpos (by positivity:0<R/2) hlow (by linarith:-β≤0)) hb
    calc
      _ ≤ b*(R/2)^(-β):=hh
      _ = _:=by
        rw [Real.div_rpow hR.le (by norm_num),Real.rpow_neg (by norm_num:(0:ℝ)≤2),
          div_inv_eq_mul]
        ring
  have hsum:=geometric_min_shift_bound ha hb
    (Real.one_lt_rpow (by norm_num:(1:ℝ)<2) hα) (Real.one_lt_rpow (by norm_num:(1:ℝ)<2) hβ) n
  have hfun:(fun k:ℤ=>min (a*(2^α)^k) (b*(2^β)^(-k))) =
      (fun k:ℤ=>min (a*((2:ℝ)^k)^α) (b*((2:ℝ)^k)^(-β))):=by
    funext k
    rw [Real.rpow_zpow_comm (by norm_num:(0:ℝ)≤2),
      Real.rpow_zpow_comm (by norm_num:(0:ℝ)≤2),zpow_neg,
      Real.inv_rpow (zpow_pos (by norm_num:(0:ℝ)<2) k).le,
      Real.rpow_neg (zpow_pos (by norm_num:(0:ℝ)<2) k).le]
  rw [hfun] at hsum
  have hx:0≤1-((2:ℝ)^α)⁻¹:=by
    have hh:=inv_lt_one_of_one_lt₀ (Real.one_lt_rpow (by norm_num:(1:ℝ)<2) hα)
    linarith
  have hy:0≤1-((2:ℝ)^β)⁻¹:=by
    have hh:=inv_lt_one_of_one_lt₀ (Real.one_lt_rpow (by norm_num:(1:ℝ)<2) hβ)
    linarith
  exact hsum.trans (add_le_add (div_le_div_of_nonneg_right hnear hx) (div_le_div_of_nonneg_right hfar hy))
lemma physicalBin_integral_eq_triangle {V:ℝ → Vec} (hV:Measurable V) (C:ClosedConeBin) {J:Set ℝ} (hJ:MeasurableSet J) {T:ℝ} (hJT:J⊆Icc 0 T) {g:ConeCoordinate → ℝ≥0∞} (hg:Measurable g):(∫⁻ z,g z ∂pBM V C J)=∫⁻ t in Ioo (0:ℝ) T,∫⁻ r in Ioo (0:ℝ) t,∫⁻ n:Sphere,(physicalBinBase V C J).indicator g (t,r,n) ∂sphereMeasure:=by
 have hbase:=measurableSet_physicalBinBase hV C hJ;unfold pBM;rw [← lintegral_indicator hbase,lintegral_prod _ (hg.indicator hbase).aemeasurable]
 simp_rw [restrict_Ioo_eq_restrict_Icc]
 rw [← lintegral_indicator measurableSet_Icc];apply lintegral_congr;intro t
 have hm:Measurable (fun p:ℝ × Sphere=>(physicalBinBase V C J).indicator g (t,p)):=(hg.indicator hbase).comp (measurable_const.prodMk measurable_id)
 by_cases ht:t∈Icc 0 T
 ·rw [indicator_of_mem ht,lintegral_prod _ hm.aemeasurable,← lintegral_indicator measurableSet_Icc]
  apply lintegral_congr;intro r
  by_cases hr:r∈Icc 0 t
  ·rw [indicator_of_mem hr]
  ·rw [indicator_of_notMem hr]
   apply lintegral_eq_zero_of_ae_eq_zero;apply ae_of_all;intro n
   exact indicator_of_notMem (fun hz=>hr hz.2.1) _
 ·rw [indicator_of_notMem ht]
  apply lintegral_eq_zero_of_ae_eq_zero;apply ae_of_all;intro p
  exact indicator_of_notMem (fun hz=>ht (hJT hz.1)) _
def coneEulerianIntegrand (s:Solution) (T:ℝ) (X V:ℝ → Vec) (H:Set (ℝ × Phase)) (z:ConeCoordinate):ℝ≥0∞:=ENNReal.ofReal ((z.1-z.2.1)^2*(1-dot z.2.2.1 (velocity (V z.1)))) *
  ∫⁻ v:Vec,H.indicator (fun p=>ENNReal.ofReal (prefixParticle s T p))
   (z.2.1,(X z.1-(z.1-z.2.1) • z.2.2.1,v))
lemma measurable_coneEulerianIntegrand {s:Solution} {T:ℝ} (hs:EnergyPrefix s T) (hT:0≤T) {X V:ℝ → Vec} (hX:Measurable X) (hV:Measurable V) {H:Set (ℝ × Phase)} (hH:MeasurableSet H):Measurable (coneEulerianIntegrand s T X V H):=by
 have hn:Measurable (fun z:ConeCoordinate=>z.2.2.1):=measurable_subtype_coe.comp (measurable_snd.comp measurable_snd)
 have hW:Measurable (fun z:ConeCoordinate =>
   ENNReal.ofReal ((z.1-z.2.1)^2*(1-dot z.2.2.1 (velocity (V z.1))))) :=
  (((measurable_fst.sub (measurable_fst.comp measurable_snd)).pow_const 2).mul (measurable_const.sub (continuous_dot.measurable.comp (hn.prodMk ((contDiff_velocity (k:=0)).continuous.measurable.comp (hV.comp measurable_fst)))))).ennreal_ofReal
 have hk:Measurable (fun p:ConeCoordinate × Vec =>
   H.indicator (fun p=>ENNReal.ofReal (prefixParticle s T p))
    (p.1.2.1,(X p.1.1-(p.1.1-p.1.2.1) • p.1.2.2.1,p.2))):=by
  apply ((hs.continuous_prefixParticle hT).measurable.ennreal_ofReal.indicator hH).comp;exact (measurable_fst.comp (measurable_snd.comp measurable_fst)).prodMk (((hX.comp (measurable_fst.comp measurable_fst)).sub (((measurable_fst.comp measurable_fst).sub (measurable_fst.comp (measurable_snd.comp measurable_fst))).smul (hn.comp measurable_fst))).prodMk measurable_snd)
 exact hW.mul hk.lintegral_prod_right'
lemma PhaseFlowOn.cone_occupation_eq_receiver_coordinates {s:Solution} {T:ℝ} (F:PhaseFlowOn s.E s.B T) (hs:EnergyPrefix s T) (hT:0≤T) (zX:ReceiverCurve T) {H:Set (ℝ × Phase)} (hH:MeasurableSet H):coneOccupation F.flow zX T s.f H=∫⁻ t in Ioo (0:ℝ) T,∫⁻ r in Ioo (0:ℝ) t,∫⁻ n:Sphere,coneEulerianIntegrand s T (fun t=>(prefixCurve T zX t).1) (fun t=>(prefixCurve T zX t).2) H (t,r,n) ∂sphereMeasure:=by
 have hα:Continuous (fun t=>prefixCurve T zX t):=(zX.continuous_prefixCurve hT)
 have hg:=measurable_coneEulerianIntegrand hs hT hα.fst.measurable hα.snd.measurable hH;rw [← lintegral_retarded_triangle_parameter sphereMeasure T hg];unfold coneOccupation;apply setLIntegral_congr_fun measurableSet_Ioo;intro r hr;apply lintegral_congr;intro n;apply setLIntegral_congr_fun measurableSet_Ioo;intro R hR
 have ht:r+R∈Icc 0 T:=⟨by linarith [hr.1,hR.1],by linarith [hR.2]⟩
 simp only [coneEulerianIntegrand,prefixCurve,prefixClamp_eq ht,add_sub_cancel_left];congr 1;apply lintegral_congr;intro v
 by_cases hp:(r,((zX (r+R)).1-R • n.1,v))∈H
 ·rw [indicator_of_mem hp,indicator_of_mem hp,prefixParticle,prefixClamp_eq (Ioo_subset_Icc_self hr)]
 ·rw [indicator_of_notMem hp,indicator_of_notMem hp]
lemma PhaseFlowOn.physical_bin_point_mem {E B:Field} {T a b c d t r:ℝ} (F:PhaseFlowOn E B T) (zX:ReceiverCurve T) (C:ClosedConeBin) (S:Set Phase) (n:Sphere) (v:Vec) (hJ:Icc a b⊆Icc 0 T) (hC:Icc c d⊆Icc 0 T) (hr:r∈Ioo 0 T) (hrC:r∈Icc c d) (hrt:r<t) (htT:t<T) (hb:(t,r,n)∈physicalBinBase (fun t=>(zX t).2) C (Icc a b)) (hv:v∈cBMS C n.1 (velocity (zX t).2)) (hz:inversePhase F.flow (r,((zX t).1-(t-r) • n.1,v))∈S):(r,((zX t).1-(t-r) • n.1,v))∈closedBinEulerian F.flow zX T C S a b c d:=by
 let z:=inversePhase F.flow (r,((zX t).1-(t-r) • n.1,v))
 have hflow:F.flow z r=((zX t).1-(t-r) • n.1,v):=F.flow_inversePhase (Ioo_subset_Icc_self hr) _;have hR:0<t-r:=sub_pos.mpr hrt
 have hΔ:(zX t).1-(F.flow z r).1=(t-r) • n.1:=by
  rw [hflow];dsimp only
  abel
 have hnorm:t-r=‖(zX t).1-(F.flow z r).1‖:=by
  rw [hΔ,norm_smul,Real.norm_eq_abs,abs_of_pos hR,sphere_norm,mul_one]
 have hn:(t-r)⁻¹ • ((zX t).1-(F.flow z r).1)=n.1:=by
  rw [hΔ,smul_smul,inv_mul_cancel₀ hR.ne',one_smul]
 have hbin:InClosedConeBin F.flow zX C t r z:=by
  apply (inClosedConeBin_iff hR).mpr;rw [hn,hflow];refine ⟨?_,hb.2.2.1,hv.1,hb.2.2.2.1,hv.2.1,hb.2.2.2.2,hv.2.2⟩
  simpa only [hflow] using hnorm
 have hh:r∈closedBinHits F.flow zX C S a b c d z:=⟨hz,hrC,t,hb.1,hbin⟩;have ha:=F.physical_hit_arrival zX ((F.flow z r).1) hr (hJ hb.1) hrt hnorm htT
 have hd:(r,F.flow z r)∈spaceConeDomain F.flow zX T:=by
  refine ⟨hr,?_⟩
  rw [mem_ball,dist_eq_norm'];linarith [ha.1.2.1]
 have he:=(F.mem_closedBinEulerian_iff zX z C S hC).mpr ⟨hh,hd⟩
 simpa only [hflow] using he
lemma PhaseFlowOn.physicalBinDensity_le_Eulerian {s:Solution} {T a b c d t r:ℝ} (F:PhaseFlowOn s.E s.B T) (hs:EnergyPrefix s T) (zX:ReceiverCurve T) (C:ClosedConeBin) {S:Set Phase} (hS:tsupport (fun z=>s.f (0,z))⊆S) (n:Sphere) (hJ:Icc a b⊆Icc 0 T) (hC:Icc c d⊆Icc 0 T) (hr:r∈Ioo 0 T) (hrC:r∈Icc c d) (hrt:r<t) (htT:t<T) (hb:(t,r,n)∈physicalBinBase (fun t=>(zX t).2) C (Icc a b)):pBD s (fun t=>(zX t).1) (fun t=>(zX t).2) C t r n ≤ ∫⁻ v:Vec,(closedBinEulerian F.flow zX T C S a b c d).indicator (fun p=>ENNReal.ofReal (s.f p)) (r,((zX t).1-(t-r) • n.1,v)):=by
 unfold pBD;rw [← lintegral_indicator (measurableSet_coneBinMomentumSet C _ _)];apply lintegral_mono;intro v;dsimp only
 by_cases hv:v∈cBMS C n.1 (velocity (zX t).2)
 ·rw [indicator_of_mem hv]
  by_cases hf:s.f (r,((zX t).1-(t-r) • n.1,v))=0
  ·rw [hf,ENNReal.ofReal_zero]
   exact bot_le
  ·have hf0:s.f (0,inversePhase F.flow (r,((zX t).1-(t-r) • n.1,v)))≠0:=by
    rwa [← F.transport_inverse hs.f_smooth hs.vlasov (Ioo_subset_Icc_self hr)]
   have hz:=hS (subset_tsupport _ hf0);rw [indicator_of_mem (F.physical_bin_point_mem zX C S n v hJ hC hr hrC hrt htT hb hv hz)]
 ·rw [indicator_of_notMem hv]
  exact bot_le
lemma physicalBinBase_prefix {T:ℝ} (zX:ℝ → Phase) (C:ClosedConeBin) {J:Set ℝ} (hJ:J⊆Icc 0 T):physicalBinBase (fun t=>(prefixCurve T zX t).2) C J=physicalBinBase (fun t=>(zX t).2) C J:=by
 ext z
 by_cases hz:z.1∈J
 ·simp only [physicalBinBase,mem_ofPred_eq,prefixCurve,prefixClamp_eq (hJ hz)]
 ·simp only [physicalBinBase,mem_ofPred_eq,hz,false_and]
lemma PhaseFlowOn.physicalBin_weighted_occupation {s:Solution} {T a b:ℝ} (F:PhaseFlowOn s.E s.B T) (hs:EnergyPrefix s T) (hT:0≤T) (zX:ReceiverCurve T) (C:ClosedConeBin) {S:Set Phase} (hS:IsCompact S) (hS0:tsupport (fun z=>s.f (0,z))⊆S) (hJ:Icc a b⊆Icc 0 T) (hR:0≤C.rmin) (hD:0≤C.Dmin):ENNReal.ofReal (C.rmin^2*C.Dmin)*(∫⁻ z:ConeCoordinate,pBD s (fun t=>(zX t).1) (fun t=>(zX t).2) C z.1 z.2.1 z.2.2 ∂pBM (fun t=>(zX t).2) C (Icc a b)) ≤ coneOccupation F.flow zX T s.f (closedBinEulerian F.flow zX T C S a b (max 0 (a-C.rmax)) (min T (b-C.rmin))):=by
 let c:=max 0 (a-C.rmax)
 let d:=min T (b-C.rmin)
 let H:=closedBinEulerian F.flow zX T C S a b c d
 let X:ℝ → Vec:=fun t=>(prefixCurve T zX t).1
 let V:ℝ → Vec:=fun t=>(prefixCurve T zX t).2
 let g:ConeCoordinate → ℝ≥0∞:=fun z =>
  pBD {s with f:=prefixParticle s T} X V C z.1 z.2.1 z.2.2
 have hC:Icc c d⊆Icc 0 T:=fun _ hr =>
  ⟨(le_max_left _ _).trans hr.1,hr.2.trans (min_le_left _ _)⟩
 have hH:MeasurableSet H:=F.measurable_closedBinEulerian hs hT zX C hS hJ hC
 have hα:Continuous (fun t=>prefixCurve T zX t):=(zX.continuous_prefixCurve hT)
 have hX:Measurable X:=hα.fst.measurable;have hV:Measurable V:=hα.snd.measurable
 have hg:Measurable g:=measurable_coneBinDensity
  (hs.continuous_prefixParticle hT).measurable hX hV C
 have hμ:pBM (fun t=>(zX t).2) C (Icc a b) =
   pBM V C (Icc a b):=by
  unfold pBM V;rw [physicalBinBase_prefix zX C hJ]
 have hgactual (t r:ℝ) (n:Sphere) (ht:t∈Icc 0 T) (hr:r∈Icc 0 T) :
   g (t,r,n)=pBD s (fun t=>(zX t).1)
    (fun t=>(zX t).2) C t r n:=by
  simp only [g,pBD,X,V,prefixCurve,prefixClamp_eq ht,prefixParticle,prefixClamp_eq hr]
 rw [hμ]
 have he:(∫⁻ z:ConeCoordinate,pBD s (fun t=>(zX t).1)
    (fun t=>(zX t).2) C z.1 z.2.1 z.2.2 ∂pBM V C (Icc a b)) =
   ∫⁻ z,g z ∂pBM V C (Icc a b):=by
  apply lintegral_congr_ae;apply ae_restrict_of_forall_mem (measurableSet_physicalBinBase hV C measurableSet_Icc);intro z hz;exact (hgactual z.1 z.2.1 z.2.2 (hJ hz.1) ⟨hz.2.1.1,hz.2.1.2.trans (hJ hz.1).2⟩).symm
 rw [he,physicalBin_integral_eq_triangle hV C measurableSet_Icc hJ hg,F.cone_occupation_eq_receiver_coordinates hs hT zX hH];rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top];apply lintegral_mono_ae;apply ae_restrict_of_forall_mem measurableSet_Ioo;intro t ht;rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top];apply lintegral_mono_ae;apply ae_restrict_of_forall_mem measurableSet_Ioo;intro r hr;rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top];apply lintegral_mono;intro n;dsimp only;have ht':=Ioo_subset_Icc_self ht;have hr':r∈Ioo 0 T:=⟨hr.1,hr.2.trans ht.2⟩
 by_cases hz:(t,r,n)∈physicalBinBase V C (Icc a b)
 ·rw [indicator_of_mem hz,hgactual t r n ht' (Ioo_subset_Icc_self hr')]
  have hz':(t,r,n)∈physicalBinBase (fun t=>(zX t).2) C (Icc a b):=by
   rwa [show V=(fun t=>(prefixCurve T zX t).2) from rfl,
    physicalBinBase_prefix zX C hJ] at hz
  have hrC:r∈Icc c d:=by
   constructor
   ·exact max_le hr.1.le (by linarith [hz'.1.1,hz'.2.2.1.2])
   ·exact le_min hr'.2.le (by linarith [hz'.1.2,hz'.2.2.1.1])
  have hden:=F.physicalBinDensity_le_Eulerian hs zX C hS0 n hJ hC hr' hrC hr.2 ht.2 hz'
  have hw:C.rmin^2*C.Dmin ≤ (t-r)^2*(1-dot n.1 (velocity (zX t).2)):=by
   exact mul_le_mul (sq_le_sq₀ hR (sub_pos.mpr hr.2).le |>.mpr hz'.2.2.1.1)
    hz'.2.2.2.2.1 hD (sq_nonneg _)
  change _ ≤ coneEulerianIntegrand s T X V H (t,r,n)
  have hprefix:coneEulerianIntegrand s T X V H (t,r,n) =
    ENNReal.ofReal ((t-r)^2*(1-dot n.1 (velocity (zX t).2))) *
     ∫⁻ v:Vec,H.indicator (fun p=>ENNReal.ofReal (s.f p))
      (r,((zX t).1-(t-r) • n.1,v)):=by
   simp only [coneEulerianIntegrand,X,V,prefixCurve,prefixClamp_eq ht'];congr 1;apply lintegral_congr;intro v
   by_cases hp:(r,((zX t).1-(t-r) • n.1,v))∈H
   ·simp only [indicator_of_mem hp,prefixParticle,prefixClamp_eq (Ioo_subset_Icc_self hr')]
   ·simp only [indicator_of_notMem hp]
  rw [hprefix];exact mul_le_mul' (ENNReal.ofReal_le_ofReal hw) hden
 ·rw [indicator_of_notMem hz,mul_zero]
  exact bot_le
lemma Admissible.uniform_particle_density_constant {d:Datum} (hd:Admissible d):∃ C:ℝ,0≤C ∧ ∀ (s:Solution) (T:ℝ) (_F:PhaseFlowOn s.E s.B T),EnergyPrefix s T → (∀ z,s.f (0,z)=d.f₀ z) → ∀ (t:ℝ),t ∈ Icc 0 T → ∀ (z:Phase),0 ≤ s.f (t,z) ∧ s.f (t,z) ≤ C:=by
 obtain ⟨C,hC⟩:=hd.1.continuous.bounded_above_of_compact_support hd.2.1;refine ⟨max 0 C,le_max_left _ _,?_⟩
 intro s T F hs h0 t ht z;refine ⟨hs.nonnegative t ht z,?_⟩
 rw [F.transport_inverse hs.f_smooth hs.vlasov ht,h0];exact (le_abs_self _).trans ((hC _).trans (le_max_right _ _))
lemma Admissible.uniform_physicalBinDensity_constant {d:Datum} (hd:Admissible d):∃ C:ℝ,0≤C ∧ ∀ (s:Solution) (T:ℝ) (_F:PhaseFlowOn s.E s.B T),EnergyPrefix s T → (∀ z,s.f (0,z)=d.f₀ z) → ∀ (X V:ℝ→Vec) (B:ClosedConeBin) (t r:ℝ) (n:Sphere) (P θ σ:ℝ),r∈Icc 0 T → 0≤P → 0≤θ → 0≤σ → B.qmax≤P → B.dmax≤8*θ^2 → B.emax≤8*σ^2 → pBD s X V B t r n≤ENNReal.ofReal (128*C*P^3*(min θ σ)^2):=by
 obtain ⟨C,hC,hb⟩:=Admissible.uniform_particle_density_constant hd;refine ⟨C,hC,?_⟩
 intro s T F hs h0 X V B t r n P θ σ hr hP hθ hσ hq hd he
 exact coneBin_density_bound (sphere_norm n).le (norm_velocity_lt_one _).le hP hθ hσ hC
  hq hd he (fun v=>(hb s T F hs h0 r hr _).2)
def stabilityRate (P C₁ M A p w φ:ℝ):ℝ:=C₁*(P/min p w)*(M/φ+Real.sqrt (A*Real.log (2+P)/φ))
def stabilityLength (P C₁ M A p w φ:ℝ):ℝ:=(stabilityRate P C₁ M A p w φ)⁻¹^2
lemma div_stabilityLength (P C₁ M A p w φ t:ℝ):t/stabilityLength P C₁ M A p w φ=t*(stabilityRate P C₁ M A p w φ)^2:=by
 simp [stabilityLength,div_eq_mul_inv,inv_pow]
def representativeClosedBin (T w:ℝ) (k:Fin 4→ℕ):ClosedConeBin where
 rmin:=max 1 T*cRep (k 3)/2
 rmax:=2*max 1 T*cRep (k 3)
 qmin:=sRep (k 0)/128
 qmax:=sRep (k 0)/32
 wmin:=w/8
 wmax:=8*w
 dmin:=cRep (k 1)^2/2
 dmax:=8*cRep (k 1)^2
 Dmin:=cRep (k 2)^2/2
 Dmax:=8*cRep (k 2)^2
 emin:=0
 emax:=2
lemma velocity_deficit_mem_unit2 (v w:Vec):1-dot (velocity w) (velocity v)∈Icc (0:ℝ) 2:=by
 have hd:=abs_real_inner_le_norm (velocity w) (velocity v);rw [←dot_eq_inner] at hd
 have hn:‖velocity w‖*‖velocity v‖≤1:=(mul_le_of_le_one_left (norm_nonneg _) (norm_velocity_lt_one w).le).trans
   (norm_velocity_lt_one v).le
 have ha:=(abs_le.mp (hd.trans hn));constructor <;> linarith
lemma physicalCutoff_positive_closedBin {T w t σ:ℝ} {V:ℝ→Vec} {J:Set ℝ} (ht:t∈J) (hσ:σ∈Icc 0 t) (hband:q (V t)∈Icc (w/8) (8*w)) {k:Fin 4→ℕ} {n:Sphere} {v:Vec} (hk:0<dyadicMultiFactor k (physicalCutoffCoordinates T (t-σ) n.1 v (V t))):(t,σ,n)∈physicalBinBase V (representativeClosedBin T w k) J ∧ v∈cBMS (representativeClosedBin T w k) n.1 (velocity (V t)):=by
 have hh:=dyadicMultiFactor_positive_bands hk
 have hq:=dyadicBand_source_range (show DyadicBand (k 0) (1/q v) from hh 0)
 have hd:=dyadicBand_angular_range (cone_denom_pos v n.1 (sphere_norm n)).le
  (show DyadicBand (k 1) (Real.sqrt ((1-dot n.1 (velocity v))/2)) from hh 1)
 have hD:=dyadicBand_angular_range (cone_denom_pos (V t) n.1 (sphere_norm n)).le
  (show DyadicBand (k 2) (Real.sqrt ((1-dot n.1 (velocity (V t)))/2)) from hh 2)
 have hr:=dyadicBand_radius_range
  (show DyadicBand (k 3) ((t-σ)/max 1 T) from hh 3)
 exact ⟨⟨ht,hσ,hr,hband,hD⟩,⟨hq,hd,velocity_deficit_mem_unit2 v (V t)⟩⟩
abbrev TrianglePhase:=ConeCoordinate×Vec
def trianglePhaseDomain (T:ℝ):Set TrianglePhase :=
 {p | p.1.1∈Ioo 0 T ∧ p.1.2.1∈Ioo 0 p.1.1}
def tPM:Measure TrianglePhase:=((volume:Measure ℝ).prod ((volume:Measure ℝ).prod sphereMeasure)).prod volume
lemma measurableSet_trianglePhaseDomain (T:ℝ):MeasurableSet (trianglePhaseDomain T):=((measurable_fst.fst measurableSet_Ioo).inter
  ((measurableSet_lt measurable_const measurable_fst.snd.fst).inter (measurableSet_lt measurable_fst.snd.fst measurable_fst.fst)))
lemma sqrt_div_stabilityLength {P C M A p w φ I:ℝ} (hP:0≤P) (hC:0≤C) (hM:0≤M) (hp:0≤p) (hw:0≤w) (hφ:0≤φ) (hI:0≤I):Real.sqrt (I/stabilityLength P C M A p w φ)= Real.sqrt I*stabilityRate P C M A p w φ:=by
 rw [div_stabilityLength,Real.sqrt_mul hI,Real.sqrt_sq];unfold stabilityRate;positivity
lemma stabilityLength_pos {P C M A p w φ:ℝ} (hP:0 < P) (hC:0 < C) (hM:0 < M) (hp:0 < p) (hw:0 < w) (hφ:0 < φ):0 < stabilityLength P C M A p w φ:=by
 unfold stabilityLength stabilityRate;have hm:0 < min p w:=lt_min hp hw;have hr:0 < M/φ+Real.sqrt (A*Real.log (2+P)/φ):=add_pos_of_pos_of_nonneg (div_pos hM hφ) (Real.sqrt_nonneg _);positivity
lemma dyadic_power_min_summable {a b α β:ℝ} (ha:0≤a) (hb:0≤b) (hα:0<α) (hβ:0<β):Summable (fun k:ℤ=>min (a*((2:ℝ)^k)^α) (b*((2:ℝ)^k)^(-β))):=by
 have hh:=(geometric_min_summable_bound ha hb
  (Real.one_lt_rpow (by norm_num:(1:ℝ)<2) hα)
  (Real.one_lt_rpow (by norm_num:(1:ℝ)<2) hβ)).1
 convert hh using 1
 funext k
 rw [Real.rpow_zpow_comm (by norm_num:(0:ℝ)≤2),
  Real.rpow_zpow_comm (by norm_num:(0:ℝ)≤2),zpow_neg,
  Real.inv_rpow (zpow_pos (by norm_num:(0:ℝ)<2) k).le,
  Real.rpow_neg (zpow_pos (by norm_num:(0:ℝ)<2) k).le]
lemma PhaseFlowOn.closedEulerian_crude_budget {s:Solution} {T a b I:ℝ} (F:PhaseFlowOn s.E s.B T) (hs:EnergyPrefix s T) (hT:0≤T) (zX:ReceiverCurve T) (B:ClosedConeBin) {S:Set Phase} (hS:IsCompact S) (hJ:Icc a b⊆Icc 0 T) (hI:b-a≤I) (hr:0≤B.rmin) (hq:0<B.qmin):coneOccupation F.flow zX T s.f (closedBinEulerian F.flow zX T B S a b (max 0 (a-B.rmax)) (min T (b-B.rmin))) ≤ ENNReal.ofReal (I+B.rmax)/ENNReal.ofReal B.qmin*ENNReal.ofReal (s.E_cap):=by
 let c:=max 0 (a-B.rmax)
 let d:=min T (b-B.rmin)
 have hC:Icc c d⊆Icc 0 T:=Icc_subset_Icc (le_max_left _ _) (min_le_left _ _)
 have hb:=F.cone_occupation_energy_bound (p:=B.qmin) (a:=c) (b:=d) hT hs zX
  (F.measurable_closedBinEulerian hs hT zX B hS hJ hC) inter_subset_right hq.le
  (fun r z hz=>(F.closedBinEulerian_properties zX B S hC (r,z) hz).1)
  (fun r z hz=>(F.closedBinEulerian_properties zX B S hC (r,z) hz).2.1)
 have hw:d-c≤I+B.rmax:=by
  dsimp [c,d];linarith [min_le_right T (b-B.rmin),le_max_right 0 (a-B.rmax)]
 have hb':=hb.trans (mul_le_mul' (ENNReal.ofReal_le_ofReal hw) le_rfl);have hh:=mul_le_mul' (le_refl ((ENNReal.ofReal B.qmin)⁻¹)) hb';rw [←mul_assoc,ENNReal.inv_mul_cancel (ENNReal.ofReal_pos.mpr hq).ne' ENNReal.ofReal_ne_top,one_mul] at hh
 exact hh.trans_eq (by rw [div_eq_mul_inv];ac_rfl)
lemma source_angle_coordinate_lower (v n:Vec) (hn:‖n‖=1):1/2≤q v*Real.sqrt ((1-dot n (velocity v))/2):=by
 have hq:=q_pos v;have hv:=norm_velocity_lt_one v;have hdot:=dot_le_norm n (velocity v);rw [hn,one_mul] at hdot;have hs:=velocity_self v;rw [dot_self] at hs
 have hinv:(q v)^2*((q v)⁻¹)^2=1:=by field_simp
 have hd:((q v)⁻¹)^2≤2*(1-dot n (velocity v)):=by
  nlinarith [sq_nonneg (1-‖velocity v‖)]
 have hdq:=mul_le_mul_of_nonneg_left hd (sq_nonneg (q v));rw [hinv] at hdq
 have hroot:=Real.sq_sqrt (div_nonneg (cone_denom_pos v n hn).le (by norm_num:(0:ℝ)≤2))
 have hp:0≤q v*Real.sqrt ((1-dot n (velocity v))/2):=by positivity
 have hsq:1≤4*(q v*Real.sqrt ((1-dot n (velocity v))/2))^2:=by
  nlinarith [sq_nonneg (q v)]
 nlinarith
lemma source_energy_index_lt {n N:ℕ} {v:Vec} (h:DyadicBand n (1/q v)) (hP:1024*q v≤(2:ℝ)^N):n<N:=by
 by_contra hc
 have hn:N≤n:=Nat.le_of_not_gt hc
 have hpow:(2:ℝ)^N≤(2:ℝ)^n:=pow_le_pow_right₀ (by norm_num) hn
 have hr:=(dyadicBand_source_range h).1;dsimp [sRep] at hr;nlinarith [q_pos v]
lemma source_angle_index_lt {n N:ℕ} {v nu:Vec} (hnu:‖nu‖=1) (h:DyadicBand n (Real.sqrt ((1-dot nu (velocity v))/2))) (hP:1024*q v≤(2:ℝ)^N):n<N:=by
 by_contra hc
 have hn:N≤n:=Nat.le_of_not_gt hc
 have hpow:(2:ℝ)^N≤(2:ℝ)^n:=pow_le_pow_right₀ (by norm_num) hn
 have hm:=mul_le_mul_of_nonneg_right (hP.trans hpow)
  (Real.sqrt_nonneg ((1-dot nu (velocity v))/2))
 have hl:=source_angle_coordinate_lower v nu hnu;nlinarith [h.2]
lemma physicalCutoff_positive_source_indices {T r:ℝ} {v w n:Vec} {k:Fin 4→ℕ} {N:ℕ} (hn:‖n‖=1) (hP:1024*q v≤(2:ℝ)^N) (hk:0<dyadicMultiFactor k (physicalCutoffCoordinates T r n v w)):k 0<N ∧ k 1<N:=by
 have hb:=dyadicMultiFactor_positive_bands hk;exact ⟨source_energy_index_lt (hb 0) hP,source_angle_index_lt hn (hb 1) hP⟩
def relativeAngleCoordinate (v w:Vec):ℝ:=Real.sqrt ((1-dot (velocity w) (velocity v))/2)
lemma relative_deficit_pos (v w:Vec):0<1-dot (velocity w) (velocity v):=by
 have hd:=dot_le_norm (velocity w) (velocity v);have hm:=mul_le_mul_of_nonneg_right (norm_velocity_lt_one w).le (norm_nonneg (velocity v));rw [one_mul] at hm;linarith [norm_velocity_lt_one v]
lemma relativeAngleCoordinate_pos (v w:Vec):0<relativeAngleCoordinate v w:=by
 exact Real.sqrt_pos.mpr (div_pos (relative_deficit_pos v w) (by norm_num))
lemma relativeAngleCoordinate_le_one (v w:Vec):relativeAngleCoordinate v w≤1:=by
 apply (Real.sqrt_le_iff).mpr;constructor
 ·norm_num
 ·linarith [(velocity_deficit_mem_unit2 v w).2]
lemma relativeAngleCoordinate_lower (v w:Vec):1/2≤q v*relativeAngleCoordinate v w:=by
  have hq:=q_pos v;have hv:=norm_velocity_lt_one v
  have hdot:dot (velocity w) (velocity v)≤‖velocity v‖:=by
    calc
      _ ≤ ‖velocity w‖*‖velocity v‖:=dot_le_norm _ _
      _ ≤ 1*‖velocity v‖:=mul_le_mul_of_nonneg_right (norm_velocity_lt_one w).le (norm_nonneg _)
      _ = _:=one_mul _
  have hs:=velocity_self v;rw [dot_self] at hs
  have hinv:(q v)^2*((q v)⁻¹)^2=1:=by field_simp
  have hd:((q v)⁻¹)^2≤2*(1-dot (velocity w) (velocity v)):=by
    nlinarith [sq_nonneg (1-‖velocity v‖)]
  have hdq:=mul_le_mul_of_nonneg_left hd (sq_nonneg (q v));rw [hinv] at hdq
  have hroot:=Real.sq_sqrt (div_nonneg (relative_deficit_pos v w).le (by norm_num:(0:ℝ)≤2))
  have hp:0≤q v*relativeAngleCoordinate v w:=mul_nonneg hq.le (relativeAngleCoordinate_pos _ _).le
  have hsq:1≤4*(q v*relativeAngleCoordinate v w)^2:=by
    dsimp [relativeAngleCoordinate];nlinarith [sq_nonneg (q v)]
  nlinarith
lemma relative_angle_index_lt {j N:ℕ} {v w:Vec} (h:DyadicBand j (relativeAngleCoordinate v w)) (hP:1024*q v≤(2:ℝ)^N):j<N:=by
 by_contra hc
 have hn:N≤j:=Nat.le_of_not_gt hc
 have hpow:(2:ℝ)^N≤(2:ℝ)^j:=pow_le_pow_right₀ (by norm_num) hn
 have hm:=mul_le_mul_of_nonneg_right (hP.trans hpow) (relativeAngleCoordinate_pos v w).le;have hl:=relativeAngleCoordinate_lower v w;nlinarith [h.2]
def relativePhysicalFactor (T r:ℝ) (n v w:Vec) (k:Fin 4→ℕ) (j:ℕ):ℝ:=dyadicMultiFactor k (physicalCutoffCoordinates T r n v w)*
  dyadicFactor j (relativeAngleCoordinate v w)
def rRCB (T w:ℝ) (k:Fin 4→ℕ) (j:ℕ):ClosedConeBin :=
 {representativeClosedBin T w k with
  emin:=cRep j^2/2
  emax:=8*cRep j^2}
lemma relativePhysicalFactor_positive_closedBin {T w t σ:ℝ} {V:ℝ→Vec} {J:Set ℝ} (ht:t∈J) (hσ:σ∈Icc 0 t) (hband:q (V t)∈Icc (w/8) (8*w)) {k:Fin 4→ℕ} {j:ℕ} {n:Sphere} {v:Vec} (hk:0<relativePhysicalFactor T (t-σ) n.1 v (V t) k j):(t,σ,n)∈physicalBinBase V (rRCB T w k j) J ∧ v∈cBMS (rRCB T w k j) n.1 (velocity (V t)):=by
 have h1:0<dyadicMultiFactor k (physicalCutoffCoordinates T (t-σ) n.1 v (V t)):=pos_of_mul_pos_left hk (dyadicFactor_nonneg _ _);have h2:0<dyadicFactor j (relativeAngleCoordinate v (V t)):=pos_of_mul_pos_right hk (dyadicMultiFactor_nonneg _ _);have hmem:=physicalCutoff_positive_closedBin ht hσ hband h1
 have hrelative:=dyadicBand_angular_range (relative_deficit_pos v (V t)).le
  (dyadicFactor_tsupport (subset_tsupport _ (ne_of_gt h2)))
 exact ⟨hmem.1,hmem.2.1,hmem.2.2.1,hrelative⟩
lemma relativePhysicalFactor_positive_indices {T r:ℝ} {v w n:Vec} {k:Fin 4→ℕ} {j N:ℕ} (hn:‖n‖=1) (hP:1024*q v≤(2:ℝ)^N) (hk:0<relativePhysicalFactor T r n v w k j):k 0<N ∧ k 1<N ∧ j<N:=by
 have h1:0<dyadicMultiFactor k (physicalCutoffCoordinates T r n v w):=pos_of_mul_pos_left hk (dyadicFactor_nonneg _ _);have h2:0<dyadicFactor j (relativeAngleCoordinate v w):=pos_of_mul_pos_right hk (dyadicMultiFactor_nonneg _ _);have hbase:=physicalCutoff_positive_source_indices hn hP h1;exact ⟨hbase.1,hbase.2,relative_angle_index_lt (dyadicFactor_tsupport (subset_tsupport _ (ne_of_gt h2))) hP⟩
lemma exists_relative_dyadic_positive (v w:Vec):∃j:ℕ,0<dyadicFactor j (relativeAngleCoordinate v w):=by
 by_contra hn
 push Not at hn
 have hz (j:ℕ):dyadicFactor j (relativeAngleCoordinate v w)=0:=le_antisymm (hn j) (dyadicFactor_nonneg _ _);have hh:=tsum_dyadicFactor (relativeAngleCoordinate_pos v w) (relativeAngleCoordinate_le_one v w)
 simp_rw [hz] at hh
 norm_num at hh
lemma cappedRepresentative_pos (n:ℕ):0 < cRep n:=by
 dsimp [cRep];positivity
lemma cappedRepresentative_le_one (n:ℕ):cRep n ≤ 1:=by
 exact pow_le_one₀ (by norm_num) (by norm_num)
lemma index_lt_of_two_pow_le {n N:ℕ} {B:ℝ} (hn:(2:ℝ)^n ≤ B) (hN:B < (2:ℝ)^N):n<N:=by
 by_contra hc
 have he:=pow_le_pow_right₀ (show (1:ℝ)≤2 by norm_num) (Nat.le_of_not_gt hc)
 exact (not_lt_of_ge (he.trans hn)) hN
lemma exists_dyadic_count_log {B:ℝ} (hB:1 ≤ B):∃N:ℕ,B < (2:ℝ)^N ∧ (N:ℝ) ≤ 2+Real.log B/Real.log 2:=by
  have h2:0 < Real.log 2:=Real.log_pos (by norm_num)
  have h0:0 ≤ Real.log B/Real.log 2:=div_nonneg (Real.log_nonneg hB) h2.le
  let n:=⌈Real.log B/Real.log 2⌉₊
  refine ⟨n+1,?_,?_⟩
  · apply (Real.log_lt_log_iff (zero_lt_one.trans_le hB) (by positivity)).mp
    rw [Real.log_pow,Nat.cast_add,Nat.cast_one]
    have hc:Real.log B/Real.log 2 < (n:ℝ)+1:=by
      have hh:=Nat.le_ceil (Real.log B/Real.log 2);dsimp [n];linarith only [hh]
    exact (div_lt_iff₀ h2).mp hc
  · have hh:(n:ℝ) < Real.log B/Real.log 2+1:=Nat.ceil_lt_add_one h0
    push_cast
    linarith only [hh]
lemma exists_far_dyadic_count (T:ℝ):∃C:ℝ,0 ≤ C ∧ ∀P:ℝ,0 < P → 1 ≤ Real.log (2+P) → ∃N:ℕ,2*P < (2:ℝ)^N ∧ 4096*P*Real.sqrt (max 1 T) < (2:ℝ)^N ∧ (4096*P)^2*max 1 T < (2:ℝ)^N ∧ (N:ℝ) ≤ C*Real.log (2+P):=by
  let H:=max 1 T
  let D:=16777216*H
  let C:=2+Real.log D/Real.log 2+2/Real.log 2
  have hH1:1 ≤ H:=le_max_left _ _;have hH:0 < H:=zero_lt_one.trans_le hH1
  have hD1:1 ≤ D:=by dsimp [D];linarith only [hH1]
  have hD:0 < D:=zero_lt_one.trans_le hD1
  have h2:0 < Real.log 2:=Real.log_pos (by norm_num)
  have hlogD:0 ≤ Real.log D:=Real.log_nonneg hD1
  have hC:0 ≤ C:=by dsimp [C];positivity
  refine ⟨C,hC,?_⟩
  intro P hP hL
  let B:=D*(2+P)^2
  have hB1:1 ≤ B:=by
    have hs:1 ≤ (2+P)^2:=by nlinarith only [hP,sq_nonneg P]
    simpa only [one_mul] using (mul_le_mul hD1 hs (by norm_num) hD.le:(1:ℝ)*1 ≤ D*(2+P)^2)
  obtain ⟨N,hN,hNc⟩:=exists_dyadic_count_log hB1;refine ⟨N,?_,?_,?_,?_⟩
  · have hh:2*P < D*(2+P)^2:=by
      have hd:(2:ℝ) ≤ D:=by dsimp [D];linarith only [hH1]
      have hx:2*(2+P)^2 ≤ D*(2+P)^2:=mul_le_mul_of_nonneg_right hd (sq_nonneg _);nlinarith only [hx,hP,sq_nonneg P]
    exact hh.trans hN
  · have hsH:1 ≤ Real.sqrt H:=by simpa only [Real.sqrt_one] using Real.sqrt_le_sqrt hH1
    have hsqH:(Real.sqrt H)^2=H:=Real.sq_sqrt hH.le
    have hterm:4096*P*Real.sqrt H < D*(2+P)^2:=by
      have hx:0 ≤ P*(Real.sqrt H)*(Real.sqrt H-1):=mul_nonneg (mul_nonneg hP.le (Real.sqrt_nonneg _)) (sub_nonneg.mpr hsH);have hy:0 ≤ H*P^2:=mul_nonneg hH.le (sq_nonneg _);dsimp [D];nlinarith only [hx,hy,hsqH,hH1,hP,mul_pos hP hH]
    exact hterm.trans hN
  · have hterm:(4096*P)^2*H < D*(2+P)^2:=by
      have hh:P^2 < (2+P)^2:=by nlinarith only [hP]
      have hm:=mul_lt_mul_of_pos_left hh (show 0 < 16777216*H by positivity)
      dsimp [D];nlinarith only [hm]
    exact hterm.trans hN
  · have hlog:Real.log B=Real.log D+2*Real.log (2+P):=by
      dsimp [B]
      rw [Real.log_mul (ne_of_gt hD) (ne_of_gt (sq_pos_of_pos (by linarith only [hP]))),Real.log_pow]
      norm_num
    rw [hlog] at hNc;apply hNc.trans
    have hcoeff:0 ≤ 2+Real.log D/Real.log 2:=by positivity
    have hh:=mul_le_mul_of_nonneg_left hL hcoeff;dsimp [C]
    calc
      _ = (2+Real.log D/Real.log 2)+(2/Real.log 2)*Real.log (2+P):=by ring
      _ ≤ (2+Real.log D/Real.log 2)*Real.log (2+P)+(2/Real.log 2)*Real.log (2+P):=by linarith only [hh]
      _ = _:=by ring
lemma measurableSet_coneMomentumFiber {V:ℝ→Vec} (hV:Measurable V) (B:ClosedConeBin):MeasurableSet {p:ConeCoordinate×Vec | p.2∈cBMS B p.1.2.2.1 (velocity (V p.1.1))}:=by
 have hn:Measurable (fun p:ConeCoordinate×Vec=>p.1.2.2.1):=measurable_subtype_coe.comp (measurable_snd.comp (measurable_snd.comp measurable_fst))
 have hv:Measurable (fun p:ConeCoordinate×Vec=>velocity p.2):=(contDiff_velocity (k:=0)).continuous.measurable.comp measurable_snd
 have ha:Measurable (fun p:ConeCoordinate×Vec=>velocity (V p.1.1)):=(contDiff_velocity (k:=0)).continuous.measurable.comp (hV.comp measurable_fst.fst)
 exact (measurableSet_Icc.preimage ((contDiff_q (k:=0)).continuous.measurable.comp measurable_snd)).inter ((measurableSet_Icc.preimage (measurable_const.sub (continuous_dot.measurable.comp (hn.prodMk hv)))).inter (measurableSet_Icc.preimage (measurable_const.sub (continuous_dot.measurable.comp (ha.prodMk hv)))))
def physicalBinPhaseSet (V:ℝ→Vec) (B:ClosedConeBin) (J:Set ℝ):Set TrianglePhase :=
 {p | p.1∈physicalBinBase V B J ∧ p.2∈cBMS B p.1.2.2.1 (velocity (V p.1.1))}
lemma measurableSet_physicalBinPhaseSet {V:ℝ→Vec} (hV:Measurable V) (B:ClosedConeBin) {J:Set ℝ} (hJ:MeasurableSet J):MeasurableSet (physicalBinPhaseSet V B J):=((measurableSet_physicalBinBase hV B hJ).preimage measurable_fst).inter
  (measurableSet_coneMomentumFiber hV B)
lemma physicalBinPhase_integral {V:ℝ→Vec} (hV:Measurable V) (B:ClosedConeBin) {J:Set ℝ} (hJ:MeasurableSet J) {g:TrianglePhase→ℝ≥0∞} (hg:Measurable g):(∫⁻p in physicalBinPhaseSet V B J,g p ∂tPM)= ∫⁻z:ConeCoordinate,∫⁻v in cBMS B z.2.2.1 (velocity (V z.1)),g (z,v) ∂volume ∂pBM V B J:=by
 classical
 rw [←lintegral_indicator (measurableSet_physicalBinPhaseSet hV B hJ)];rw [tPM,lintegral_prod _ (hg.indicator (measurableSet_physicalBinPhaseSet hV B hJ)).aemeasurable];rw [pBM,←lintegral_indicator (measurableSet_physicalBinBase hV B hJ)];apply lintegral_congr;intro z
 by_cases hz:z∈physicalBinBase V B J
 ·rw [indicator_of_mem hz,←lintegral_indicator (measurableSet_coneBinMomentumSet B _ _)]
  apply lintegral_congr;intro v
  by_cases hv:v∈cBMS B z.2.2.1 (velocity (V z.1))
  ·rw [indicator_of_mem (show (z,v)∈physicalBinPhaseSet V B J from ⟨hz,hv⟩),indicator_of_mem hv]
  ·rw [indicator_of_notMem (show (z,v)∉physicalBinPhaseSet V B J from fun h=>hv h.2),indicator_of_notMem hv]
 ·rw [indicator_of_notMem hz]
  apply lintegral_eq_zero_of_ae_eq_zero
  exact ae_of_all _ (fun v=>indicator_of_notMem (show (z,v)∉physicalBinPhaseSet V B J from fun h=>hz h.1) _)
lemma capped_positive_power_sum {x α:ℝ} (hx:0<x) (hα:0<α) (S:Finset ℕ) (hS:∀j∈S,cRep j≤x):∑j∈S,(cRep j/x)^α≤(1-((2:ℝ)⁻¹)^α)⁻¹:=by
  classical
  have hbase:0<((2:ℝ)⁻¹)^α:=Real.rpow_pos_of_pos (by norm_num) _
  have hbase1:((2:ℝ)⁻¹)^α<1:=Real.rpow_lt_one (by norm_num) (by norm_num) hα
  have hnorm:‖((2:ℝ)⁻¹)^α‖<1:=by rw [Real.norm_eq_abs,abs_of_pos hbase];exact hbase1
  by_cases hne:S.Nonempty
  · let j₀:=S.min' hne
    have hj₀:j₀∈S:=S.min'_mem hne;have hjmin (j:ℕ) (hj:j∈S):j₀≤j:=S.min'_le j hj
    have hp (j:ℕ) (hj:j∈S):cRep j/x≤((2:ℝ)⁻¹)^(j-j₀):=by
      have he:cRep j=cRep j₀*((2:ℝ)⁻¹)^(j-j₀):=by
        dsimp only [cRep];rw [←pow_add,Nat.add_sub_of_le (hjmin j hj)]
      rw [he];apply (div_le_iff₀ hx).mpr
      have hh:=mul_le_mul_of_nonneg_right (hS j₀ hj₀)
        (pow_nonneg (by norm_num:(0:ℝ)≤2⁻¹) (j-j₀))
      simpa only [mul_comm] using hh
    have hpoint (j:ℕ) (hj:j∈S):(cRep j/x)^α≤(((2:ℝ)⁻¹)^α)^(j-j₀):=by
      rw [Real.rpow_pow_comm (by norm_num:(0:ℝ)≤2⁻¹)]
      exact Real.rpow_le_rpow (div_nonneg (cappedRepresentative_pos j).le hx.le) (hp j hj) hα.le
    have hinj:Set.InjOn (fun j:ℕ=>j-j₀) S:=by
      intro i hi j hj hij;have hi':=hjmin i hi;have hj':=hjmin j hj;change i-j₀=j-j₀ at hij
      omega
    calc
      _ ≤ ∑j∈S,(((2:ℝ)⁻¹)^α)^(j-j₀):=Finset.sum_le_sum hpoint
      _ = ∑m∈S.image (fun j=>j-j₀),(((2:ℝ)⁻¹)^α)^m:=(Finset.sum_image hinj).symm
      _ ≤ ∑'m:ℕ,(((2:ℝ)⁻¹)^α)^m :=
        (summable_geometric_of_norm_lt_one hnorm).sum_le_tsum _ (fun _ _=>by positivity)
      _ = _:=tsum_geometric_of_norm_lt_one hnorm
  · have he:S=∅:=Finset.not_nonempty_iff_eq_empty.mp hne
    rw [he,Finset.sum_empty];exact inv_nonneg.mpr (sub_nonneg.mpr hbase1.le)
lemma capped_positive_power_sum_unscaled {x α:ℝ} (hx:0<x) (hα:0<α) (S:Finset ℕ) (hS:∀j∈S,cRep j≤x):∑j∈S,(cRep j)^α≤(1-((2:ℝ)⁻¹)^α)⁻¹*x^α:=by
 have hh:=capped_positive_power_sum hx hα S hS;have he (j:ℕ):(cRep j/x)^α=(cRep j)^α/x^α:=Real.div_rpow (cappedRepresentative_pos j).le hx.le α
 simp_rw [he] at hh
 rw [←Finset.sum_div] at hh;exact (div_le_iff₀ (Real.rpow_pos_of_pos hx α)).mp hh
lemma exists_dyadicFactor_positive {x:ℝ} (hx:0<x) (hx1:x≤1):∃n:ℕ,0<dyadicFactor n x:=by
 by_contra hn
 push Not at hn
 have hz (n:ℕ):dyadicFactor n x=0:=le_antisymm (hn n) (dyadicFactor_nonneg _ _);have hh:=tsum_dyadicFactor hx hx1
 simp_rw [hz] at hh
 simp at hh
lemma exists_dyadicMultiFactor_positive {ι:Type*} [Fintype ι] {x:ι→ℝ} (hx:∀i,0<x i) (hx1:∀i,x i≤1):∃k:ι→ℕ,0<dyadicMultiFactor k x:=by
 choose k hk using fun i=>exists_dyadicFactor_positive (hx i) (hx1 i)
 exact ⟨k,Finset.prod_pos (fun i _=>hk i)⟩
abbrev DirectOuterIndex (N:ℕ):=Fin 4→Fin N
def directOuterBin {N:ℕ} (T w:ℝ) (i:DirectOuterIndex N) (nr:ℕ):ClosedConeBin:=rRCB T w ![(i 0).val,(i 1).val,(i 2).val,nr] (i 3).val
lemma physicalBinFamily_cover_lintegral {ι:Type*} [Countable ι] {V:ℝ→Vec} (hV:Measurable V) {J:Set ℝ} (hJ:MeasurableSet J) (B:ι→ClosedConeBin) (R:Set ι) {g:TrianglePhase→ℝ≥0∞} (hg:Measurable g) (hcover:∀p,g p≠0→∃i∈R,p∈physicalBinPhaseSet V (B i) J):(∫⁻p,g p ∂tPM)≤ ∑'i:ι,R.indicator (fun i=> ∫⁻z:ConeCoordinate,∫⁻v in cBMS (B i) z.2.2.1 (velocity (V z.1)),g (z,v) ∂volume ∂pBM V (B i) J) i:=by
  classical
  let f:ι→TrianglePhase→ℝ≥0∞:=fun i=>
    if i∈R then (physicalBinPhaseSet V (B i) J).indicator g else 0
  have hm (i:ι):Measurable (f i):=by
    dsimp only [f]
    split_ifs
    · exact hg.indicator (measurableSet_physicalBinPhaseSet hV _ hJ)
    · exact measurable_const
  calc
    _ ≤ ∫⁻p,∑'i:ι,f i p ∂tPM:=by
      apply lintegral_mono;intro p
      by_cases hp:g p=0
      · rw [hp];exact bot_le
      · obtain ⟨i,hi,hpi⟩:=hcover p hp
        calc
          _ = f i p:=by simp only [f,ite_eq_left hi,indicator_of_mem hpi]
          _ ≤ _:=ENNReal.le_tsum (f:=fun index=>f index p) i
    _ = ∑'i:ι,∫⁻p,f i p ∂tPM:=lintegral_tsum (fun i=>(hm i).aemeasurable)
    _ = _:=by
      apply tsum_congr;intro i
      by_cases hi:i∈R
      · simp only [f,ite_eq_left hi,indicator_of_mem hi]
        rw [lintegral_indicator (measurableSet_physicalBinPhaseSet hV _ hJ),physicalBinPhase_integral hV _ hJ hg]
      · simp only [f,ite_eq_right hi,Pi.zero_apply,lintegral_zero,indicator_of_notMem hi]
def dTD (T:ℝ) (J:Set ℝ):Set TrianglePhase :=
 trianglePhaseDomain T ∩ {p | p.1.1∈J}
lemma measurableSet_directTriangleDomain (T:ℝ) {J:Set ℝ} (hJ:MeasurableSet J):MeasurableSet (dTD T J):=(measurableSet_trianglePhaseDomain T).inter (hJ.preimage measurable_fst.fst)
lemma exists_direct_dyadic_count:∃C:ℝ,0≤C ∧ ∀P:ℝ,1≤P → 1≤Real.log (2+P) → ∃N:ℕ,8192*P≤(2:ℝ)^N ∧ (N:ℝ)≤C*Real.log (2+P):=by
 obtain ⟨C,hC,hcount⟩:=exists_far_dyadic_count 0;refine ⟨C,hC,?_⟩
 intro P hP hL;obtain ⟨N,_,_,hN,hNc⟩:=hcount P (zero_lt_one.trans_le hP) hL;refine ⟨N,?_,hNc⟩
 norm_num at hN
 have hh:P≤P^2:=by nlinarith only [hP,sq_nonneg (P-1)]
 nlinarith only [hN,hP,hh]
lemma directTriangle_lintegral_polar {T:ℝ} {J:Set ℝ} (hJ:MeasurableSet J) {g:TrianglePhase → ℝ≥0∞} (hg:Measurable g) (hsupp:∀p,p∉dTD T J → g p=0):(∫⁻p,g p ∂tPM)= ∫⁻t in Ioo (0:ℝ) T∩J,∫⁻n:Sphere,∫⁻σ in Ioo (0:ℝ) t,∫⁻v:Vec,g ((t,σ,n),v) ∂volume ∂volume ∂sphereMeasure:=by
 have hm:Measurable (fun z:ConeCoordinate=>∫⁻v:Vec,g (z,v)):=hg.lintegral_prod_right'
 have he:(∫⁻p,g p ∂tPM)=
   ∫⁻t:ℝ,∫⁻σ:ℝ,∫⁻n:Sphere,∫⁻v:Vec,g ((t,σ,n),v) ∂volume ∂sphereMeasure:=by
  rw [tPM,lintegral_prod _ hg.aemeasurable,lintegral_prod _ hm.aemeasurable];apply lintegral_congr;intro t;exact lintegral_prod _ (hm.comp (measurable_const.prodMk measurable_id)).aemeasurable
 rw [he,←lintegral_indicator (measurableSet_Ioo.inter hJ)];apply lintegral_congr;intro t
 by_cases ht:t∈Ioo 0 T∩J
 ·rw [indicator_of_mem ht]
  have hh:(∫⁻σ:ℝ,∫⁻n:Sphere,∫⁻v:Vec,g ((t,σ,n),v) ∂volume ∂sphereMeasure)=
    ∫⁻σ in Ioo (0:ℝ) t,∫⁻n:Sphere,∫⁻v:Vec,g ((t,σ,n),v) ∂volume ∂sphereMeasure:=by
   rw [←lintegral_indicator measurableSet_Ioo];apply lintegral_congr;intro σ
   by_cases hσ:σ∈Ioo 0 t
   ·rw [indicator_of_mem hσ]
   ·rw [indicator_of_notMem hσ]
    have hz (n:Sphere) (v:Vec):g ((t,σ,n),v)=0 :=
     hsupp _ (fun hp=>hσ hp.1.2)
    simp only [hz,lintegral_zero]
  rw [hh];exact lintegral_lintegral_swap ((hm.comp (measurable_const.prodMk measurable_id)).aemeasurable)
 ·rw [indicator_of_notMem ht]
  have hz (σ:ℝ) (n:Sphere) (v:Vec):g ((t,σ,n),v)=0 :=
   hsupp _ (fun hp=>ht ⟨hp.1.1,hp.2⟩)
  simp only [hz,lintegral_zero]
lemma restrict_inside_finite_prefix {T:ℝ} {J:Set ℝ} (hJT:J⊆Icc 0 T):(volume:Measure ℝ).restrict J=volume.restrict (Ioo 0 T∩J):=by
 apply Measure.restrict_congr_set
 filter_upwards [Ioo_ae_eq_Icc (μ:=(volume:Measure ℝ)) (a:=0) (b:=T)] with t ht
 apply propext;constructor
 ·intro hj
  exact ⟨ht.mpr (hJT hj),hj⟩
 ·exact fun h=>h.2
def directOuterIndexEquiv (N:ℕ):DirectOuterIndex N ≃ Fin N×Fin N×Fin N×Fin N where
 toFun k:=(k 0,k 2,k 1,k 3)
 invFun k:=![k.1,k.2.2.1,k.2.1,k.2.2.2]
 left_inv k:=by funext i;fin_cases i <;> rfl
 right_inv k:=by rcases k with ⟨a,b,c,d⟩;rfl
lemma directOuter_remaining_sum {N:ℕ} (P:ℝ) (f:ℕ→ℕ→ℕ→ℕ→ℕ→ℝ≥0∞):(∑'i:DirectOuterIndex N×ℕ,({i:DirectOuterIndex N×ℕ | sRep (i.1 0).val≤128*P ∧ cRep (i.1 2).val≤16384*cRep (i.1 1).val}).indicator (fun i=>f (i.1 0).val (i.1 2).val (i.1 1).val (i.1 3).val i.2) i)= ∑np∈(Finset.range N).filter (fun np=>sRep np≤128*P),∑nf∈Finset.range N,∑nt∈(Finset.range N).filter (fun nt=>cRep nf≤16384*cRep nt),∑j∈Finset.range N,∑'nr:ℕ,f np nf nt j nr:=by
  classical
  rw [ENNReal.tsum_prod',←(directOuterIndexEquiv N).symm.tsum_eq];simp only [ENNReal.tsum_prod',directOuterIndexEquiv,Equiv.coe_fn_symm_mk];simp only [Set.indicator_apply,mem_ofPred_eq]
  change (∑'np:Fin N,∑'nf:Fin N,∑'nt:Fin N,∑'j:Fin N,∑'nr:ℕ,
    if sRep np.val≤128*P ∧ cRep nf.val≤16384*cRep nt.val
      then f np.val nf.val nt.val j.val nr else 0)=_
  simp only [tsum_fintype,Finset.sum_filter]
  simp_rw [Finset.sum_range]
  apply Finset.sum_congr rfl;intro np hnp
  by_cases hp:sRep np.val≤128*P
  · simp only [hp,true_and,ite_true]
    apply Finset.sum_congr rfl;intro nf hnf;apply Finset.sum_congr rfl;intro nt hnt
    by_cases ht:cRep nf.val≤16384*cRep nt.val
    · simp only [ht,ite_true]
    · simp only [ht,ite_false,tsum_zero,Finset.sum_const_zero]
  · simp only [hp,false_and,ite_false,tsum_zero,Finset.sum_const_zero]
end
end OAI.RVM
namespace OAI
noncomputable section
namespace RVM
section
open Set Filter Metric MeasureTheory
open scoped Topology ContDiff
section
universe u
def SpatialJetRegular {U W:Type u} [NormedAddCommGroup U] [NormedSpace ℝ U] [NormedAddCommGroup W] [NormedSpace ℝ W] (n:ℕ∞) (J:Set ℝ) (F:ℝ × U → W):Prop :=
 (∀ t∈J,ContDiff ℝ ∞ (fun x=>F (t,x))) ∧
  ∀ j:ℕ,ContDiffOn ℝ n (fun p:ℝ × U=>iteratedFDeriv ℝ j (fun x=>F (p.1,x)) p.2) {p | p.1∈J}
variable {U V W Z:Type u} [NormedAddCommGroup U] [NormedSpace ℝ U]
 [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedAddCommGroup W] [NormedSpace ℝ W]
 [NormedAddCommGroup Z] [NormedSpace ℝ Z] {n:ℕ∞} {J:Set ℝ}
lemma SpatialJetRegular.congr {F G:ℝ × U → W} (hF:SpatialJetRegular n J F) (he:∀ p:ℝ × U,p.1∈J → G p=F p):SpatialJetRegular n J G:=by
 have hs (t:ℝ) (ht:t∈J):(fun x=>G (t,x))=(fun x=>F (t,x)):=funext fun x=>he (t,x) ht
 refine ⟨fun t ht=>by rw [hs t ht];exact hF.1 t ht,fun j=>?_⟩
 apply (hF.2 j).congr;intro p hp;rw [hs p.1 hp]
end
universe u
variable {U V W Z:Type u} [NormedAddCommGroup U] [NormedSpace ℝ U]
 [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedAddCommGroup W] [NormedSpace ℝ W]
 [NormedAddCommGroup Z] [NormedSpace ℝ Z] {n:ℕ∞} {J:Set ℝ}
end
open Set Filter Metric MeasureTheory
open scoped Topology
section
open Set Filter Metric MeasureTheory
open scoped Topology ContDiff
section
universe u
section Differentiation
variable {H A W:Type u} [NormedAddCommGroup H] [NormedSpace ℝ H] [ProperSpace H]
 [TopologicalSpace A] [CompactSpace A] [MeasurableSpace A] [BorelSpace A]
 {μ:Measure A} [IsFiniteMeasure μ]
 [NormedAddCommGroup W] [NormedSpace ℝ W] [CompleteSpace W]
 {S:Set H} {F:H → A → W} {D:H → A → H →L[ℝ] W}
end Differentiation
variable {H V A:Type u} [NormedAddCommGroup H] [NormedSpace ℝ H] [ProperSpace H]
 [NormedAddCommGroup V] [NormedSpace ℝ V]
 [TopologicalSpace A] [CompactSpace A] [MeasurableSpace A] [BorelSpace A]
 {μ:Measure A} [IsFiniteMeasure μ] {v:A → V} (hv:Continuous v)
 {S:Set H} (hSc:IsClosed S) (hSv:Convex ℝ S) (hSu:UniqueDiffOn ℝ S)
end
universe u
variable {U V A:Type u} [NormedAddCommGroup U] [NormedSpace ℝ U] [ProperSpace U]
 [NormedAddCommGroup V] [NormedSpace ℝ V]
 [TopologicalSpace A] [CompactSpace A] [SecondCountableTopology A] [MeasurableSpace A] [BorelSpace A]
 {μ:Measure A} [IsFiniteMeasure μ] {v:A → V} (hv:Continuous v)
 {T:ℝ} (hT:0<T) (n:ℕ)
end
open Set Filter Metric MeasureTheory
open scoped Topology ContDiff
universe u
variable {U W:Type u} [NormedAddCommGroup U] [NormedSpace ℝ U] [ProperSpace U]
 [NormedAddCommGroup W] [NormedSpace ℝ W] [CompleteSpace W]
 {J:Set ℝ} {F G:ℝ × U → W}
end RVM
end
end OAI
namespace OAI.RVM
noncomputable section
open Set Filter Metric MeasureTheory ODE
open scoped ENNReal Topology ContDiff NNReal RealInnerProductSpace Pointwise
def pairCountConstant:ℝ:=2+1/Real.log 2
lemma capped_inverse_power_sum {x α:ℝ} (hx:0<x) (hα:0<α) (S:Finset ℕ) (hS:∀j∈S,x≤cRep j):∑j∈S,(x/cRep j)^α≤(1-((2:ℝ)⁻¹)^α)⁻¹:=by
  have hbase:0<((2:ℝ)⁻¹)^α:=Real.rpow_pos_of_pos (by norm_num) _
  have hbase1:((2:ℝ)⁻¹)^α<1:=Real.rpow_lt_one (by norm_num) (by norm_num) hα
  have hnorm:‖((2:ℝ)⁻¹)^α‖<1:=by rw [Real.norm_eq_abs,abs_of_pos hbase];exact hbase1
  by_cases hne:S.Nonempty
  · let j₀:=S.max' hne
    have hj₀:j₀∈S:=S.max'_mem hne;have hjmax (j:ℕ) (hj:j∈S):j≤j₀:=S.le_max' j hj
    have hp (j:ℕ) (hj:j∈S):x/cRep j≤((2:ℝ)⁻¹)^(j₀-j):=by
      have he:cRep j₀=cRep j*((2:ℝ)⁻¹)^(j₀-j):=by
        dsimp only [cRep];rw [←pow_add,Nat.add_sub_of_le (hjmax j hj)]
      apply (div_le_iff₀ (cappedRepresentative_pos j)).mpr;rw [mul_comm,←he];exact hS j₀ hj₀
    have hpoint (j:ℕ) (hj:j∈S):(x/cRep j)^α≤(((2:ℝ)⁻¹)^α)^(j₀-j):=by
      rw [Real.rpow_pow_comm (by norm_num:(0:ℝ)≤2⁻¹)]
      exact Real.rpow_le_rpow (div_nonneg hx.le (cappedRepresentative_pos j).le) (hp j hj) hα.le
    have hinj:Set.InjOn (fun j:ℕ=>j₀-j) S:=by
      intro i hi j hj hij;have hi':=hjmax i hi;have hj':=hjmax j hj;change j₀-i=j₀-j at hij
      omega
    calc
      _ ≤ ∑j∈S,(((2:ℝ)⁻¹)^α)^(j₀-j):=Finset.sum_le_sum hpoint
      _ = ∑m∈S.image (fun j=>j₀-j),(((2:ℝ)⁻¹)^α)^m:=(Finset.sum_image hinj).symm
      _ ≤ ∑'m:ℕ,(((2:ℝ)⁻¹)^α)^m :=
        (summable_geometric_of_norm_lt_one hnorm).sum_le_tsum _ (fun _ _=>by positivity)
      _ = _:=tsum_geometric_of_norm_lt_one hnorm
  · have he:S=∅:=Finset.not_nonempty_iff_eq_empty.mp hne
    rw [he,Finset.sum_empty];exact inv_nonneg.mpr (sub_nonneg.mpr hbase1.le)
lemma physical_remaining_active_finite_cover {T P w t σ:ℝ} {V:ℝ→Vec} {J:Set ℝ} {N:ℕ} {k:Fin 4→ℕ} (hP:0≤P) (hwP:w≤P) (hN:8192*P≤(2:ℝ)^N) (ht:t∈J) (hσ:σ∈Icc 0 t) (hb:q (V t)∈Icc (w/8) (8*w)) (n:Sphere) (v:Vec) (hv:1024*q v≤P) (hsource:sRep (k 0)≤P) (hpos:0<dyadicMultiFactor k (physicalCutoffCoordinates T (t-σ) n.1 v (V t))) (hrem:cRep (k 2)≤16384*cRep (k 1)):∃i:DirectOuterIndex N×ℕ,(sRep (i.1 0).val≤128*P ∧ cRep (i.1 2).val≤16384*cRep (i.1 1).val) ∧ ((t,σ,n),v)∈physicalBinPhaseSet V (directOuterBin T w i.1 i.2) J:=by
 obtain ⟨j,hj⟩:=exists_relative_dyadic_positive v (V t);have hrel:0<relativePhysicalFactor T (t-σ) n.1 v (V t) k j:=mul_pos hpos hj
 have hvN:1024*q v≤(2:ℝ)^N:=by linarith only [hv,hP,hN]
 have hidx:=relativePhysicalFactor_positive_indices (sphere_norm n) hvN hrel
 have hW:1024*q (V t)≤(2:ℝ)^N:=by linarith only [hb.2,hwP,hN]
 have hnf:k 2<N:=source_angle_index_lt (sphere_norm n)
  (show DyadicBand (k 2) (Real.sqrt ((1-dot n.1 (velocity (V t)))/2)) from
   dyadicMultiFactor_positive_bands hpos 2) hW
 let i:DirectOuterIndex N:=![⟨k 0,hidx.1⟩,⟨k 1,hidx.2.1⟩,⟨k 2,hnf⟩,⟨j,hidx.2.2⟩]
 have he:![(i 0).val,(i 1).val,(i 2).val,k 3]=k:=by
  funext l
  fin_cases l <;> rfl
 refine ⟨(i,k 3),⟨?_,hrem⟩,?_⟩
 ·change sRep (k 0)≤128*P
  linarith only [hsource,hP]
 ·have hm:=relativePhysicalFactor_positive_closedBin ht hσ hb hrel
  simpa only [physicalBinPhaseSet,mem_ofPred_eq,directOuterBin,he,show (i 3).val=j from rfl] using hm
end
end OAI.RVM
namespace OAI.RVM
noncomputable section
open Set Filter Metric MeasureTheory ODE
open scoped ENNReal Topology ContDiff NNReal RealInnerProductSpace Pointwise
lemma scalar_clm_invertible (L:ℝ →L[ℝ] ℝ) (h:L 1 ≠ 0):L.IsInvertible:=by
 let K:ℝ →L[ℝ] ℝ:=(L 1)⁻¹ • ContinuousLinearMap.id ℝ ℝ
 apply ContinuousLinearMap.IsInvertible.of_inverse (g:=K)
 ·apply ContinuousLinearMap.ext
  intro x;simp only [ContinuousLinearMap.comp_apply,ContinuousLinearMap.id_apply,K,smul_apply,smul_eq_mul];rw [← smul_eq_mul,L.map_smul]
  have hx:L x=x*L 1:=by simpa using L.map_smul x (1:ℝ)
  rw [smul_eq_mul,hx];field_simp
 ·apply ContinuousLinearMap.ext
  intro x;simp only [ContinuousLinearMap.comp_apply,ContinuousLinearMap.id_apply,K,smul_apply,smul_eq_mul]
  have hx:L x=x*L 1:=by simpa using L.map_smul x (1:ℝ)
  rw [hx];field_simp
def squaredCone (X Y:ℝ → Vec) (z:ℝ × ℝ):ℝ:=(z.2-z.1)^2-‖X z.2-Y z.1‖^2
lemma contDiffAt_squaredCone {X Y:ℝ → Vec} {s t:ℝ} (hX:ContDiffAt ℝ 1 X t) (hY:ContDiffAt ℝ 1 Y s):ContDiffAt ℝ 1 (squaredCone X Y) (s,t):=by
 exact (contDiffAt_snd.sub contDiffAt_fst).pow 2 |>.sub
  (((hX.comp (s,t) contDiffAt_snd).sub (hY.comp (s,t) contDiffAt_fst)).norm_sq ℝ)
lemma hasDerivAt_squaredCone_receiver {X Y:ℝ → Vec} {a:Vec} {s t:ℝ} (hX:HasDerivAt X a t):HasDerivAt (fun t'=>squaredCone X Y (s,t')) (2*(t-s)-2*dot (X t-Y s) a) t:=by
 have h:=((hasDerivAt_id t).sub_const s).pow 2 |>.sub
  ((hX.sub_const (Y s)).norm_sq)
 convert h using 1 <;> try rfl
 simp [dot_eq_inner]
lemma receiver_partial_squaredCone {X Y:ℝ → Vec} {a:Vec} {s t:ℝ} (hX:ContDiffAt ℝ 1 X t) (hY:ContDiffAt ℝ 1 Y s) (hXd:HasDerivAt X a t):(fderiv ℝ (squaredCone X Y) (s,t) ∘L ContinuousLinearMap.inr ℝ ℝ ℝ) 1=2*(t-s)-2*dot (X t-Y s) a:=by
 have hF:=(contDiffAt_squaredCone hX hY).differentiableAt one_ne_zero
 have hpair:HasFDerivAt (fun t':ℝ=>(s,t'))
   (ContinuousLinearMap.inr ℝ ℝ ℝ) t:=by
  convert (hasFDerivAt_const s t).prodMk (hasFDerivAt_id t) using 1 <;> try rfl
 exact ((hF.hasFDerivAt.comp t hpair).hasDerivAt.unique (hasDerivAt_squaredCone_receiver hXd))
lemma exists_local_retarded_branch {X Y:ℝ → Vec} {s t:ℝ} {a:Vec} (hst:s < t) (hcone:t-s=‖X t-Y s‖) (hX:ContDiffAt ℝ 1 X t) (hY:ContDiffAt ℝ 1 Y s) (hXd:HasDerivAt X a t) (ha:‖a‖ < 1):∃ τ:ℝ → ℝ,τ s=t ∧ ContDiffAt ℝ 1 τ s ∧ ∀ᶠ z in nhds s,z < τ z ∧ τ z-z=‖X (τ z)-Y z‖:=by
 have hF:=contDiffAt_squaredCone hX hY;have hbound:=dot_le_norm (X t-Y s) a;rw [← hcone] at hbound
 have hpos:0 < 2*(t-s)-2*dot (X t-Y s) a:=by
  have hgap:=mul_pos (sub_pos.mpr hst) (sub_pos.mpr ha);nlinarith
 have hinv:(fderiv ℝ (squaredCone X Y) (s,t) ∘L
   ContinuousLinearMap.inr ℝ ℝ ℝ).IsInvertible:=by
  apply scalar_clm_invertible;rw [receiver_partial_squaredCone hX hY hXd];exact ne_of_gt hpos
 let τ:=hF.implicitFunction one_ne_zero hinv
 have hτ:τ s=t:=hF.implicitFunction_apply_self one_ne_zero hinv;have hτc:ContDiffAt ℝ 1 τ s:=hF.contDiffAt_implicitFunction one_ne_zero hinv;refine ⟨τ,hτ,hτc,?_⟩
 have hsign:0 < τ s-s:=by rw [hτ];exact sub_pos.mpr hst
 have hevent:∀ᶠ z in nhds s,0 < τ z-z:=(hτc.continuousAt.sub continuousAt_id) (isOpen_Ioi.mem_nhds hsign)
 filter_upwards [hF.eventually_apply_implicitFunction one_ne_zero hinv,hevent]
  with z hz hzn
 refine ⟨by linarith,?_⟩
 dsimp [squaredCone] at hz;rw [hcone,sub_self] at hz;change (τ z-z)^2-‖X (τ z)-Y z‖^2=0 at hz;have hn:=norm_nonneg (X (τ z)-Y z);nlinarith
lemma derivative_retarded_branch {X Y:ℝ → Vec} {τ:ℝ → ℝ} {s t k:ℝ} {a u n:Vec} (hτ:τ s=t) (hst:s < t) (hgeom:X t-Y s=(t-s) • n) (hD:1-dot n a ≠ 0) (hXd:HasDerivAt X a t) (hYd:HasDerivAt Y u s) (hτd:HasDerivAt τ k s) (heq:∀ᶠ z in nhds s,(τ z-z)^2=‖X (τ z)-Y z‖^2):k=(1-dot n u)/(1-dot n a):=by
 have hXτ:HasDerivAt (fun z=>X (τ z)) (k • a) s:=by
  exact (hτ ▸ hXd).scomp s hτd
 have hleft:=(hτd.sub (hasDerivAt_id s)).pow 2;have hright:=((hXτ.sub hYd).norm_sq);have hsame:=(hleft.congr_of_eventuallyEq (Filter.EventuallyEq.symm heq)).unique hright;simp only [Pi.sub_apply,id_eq,hτ,Nat.cast_ofNat,Nat.reduceSub,pow_one,← dot_eq_inner,hgeom,dot_smul_left,dot_sub_right,dot_smul_right] at hsame;apply (eq_div_iff hD).mpr;have hr:t-s ≠ 0:=ne_of_gt (sub_pos.mpr hst);apply (mul_left_cancel₀ hr);nlinarith
lemma exists_local_retarded_branch_with_derivative {X Y:ℝ → Vec} {s t:ℝ} {a u n:Vec} (hst:s < t) (hgeom:X t-Y s=(t-s) • n) (hn:‖n‖=1) (hX:ContDiffAt ℝ 1 X t) (hY:ContDiffAt ℝ 1 Y s) (hXd:HasDerivAt X a t) (hYd:HasDerivAt Y u s) (ha:‖a‖ < 1):∃ τ:ℝ → ℝ,τ s=t ∧ ContDiffAt ℝ 1 τ s ∧ HasDerivAt τ ((1-dot n u)/(1-dot n a)) s ∧ ∀ᶠ z in nhds s,z < τ z ∧ τ z-z=‖X (τ z)-Y z‖:=by
 have hcone:t-s=‖X t-Y s‖:=by
  rw [hgeom,norm_smul,Real.norm_eq_abs,abs_of_pos (sub_pos.mpr hst),hn,mul_one]
 have hD:1-dot n a ≠ 0:=by
  have hb:=dot_le_norm n a;rw [hn,one_mul] at hb;linarith
 obtain ⟨τ,hτ,hτc,hevent⟩:=exists_local_retarded_branch hst hcone hX hY hXd ha;have hτd:=(hτc.differentiableAt one_ne_zero).hasDerivAt
 have heq:∀ᶠ z in nhds s,(τ z-z)^2=‖X (τ z)-Y z‖^2:=by
  filter_upwards [hevent] with z hz using congrArg (fun r:ℝ=>r^2) hz.2
 have hk:=derivative_retarded_branch hτ hst hgeom hD hXd hYd hτd heq;rw [hk] at hτd;exact ⟨τ,hτ,hτc,hτd,hevent⟩
lemma PhaseFlowOn.emission_strictMono {E B:Field} {T:ℝ} (F:PhaseFlowOn E B T) (hT:0 ≤ T) (z:Phase) (x:Vec):StrictMonoOn (fun s=>s+‖x-(F.flow z s).1‖) (Icc 0 T):=by
  obtain ⟨c,hc,hLip⟩:=F.timelike hT z;intro a ha b hb hab;have hbound:=hLip.dist_le_mul a ha b hb;rw [dist_eq_norm,Real.dist_eq,abs_of_neg (sub_neg.mpr hab)] at hbound
  have hn:‖x-(F.flow z a).1‖ ≤ ‖(F.flow z a).1-(F.flow z b).1‖+‖x-(F.flow z b).1‖:=by
    calc
      _ = ‖((F.flow z b).1-(F.flow z a).1)+(x-(F.flow z b).1)‖ := by congr 1; abel
      _ ≤ ‖(F.flow z b).1-(F.flow z a).1‖ + ‖x-(F.flow z b).1‖ := norm_add_le _ _
      _ = _ := by rw [norm_sub_rev]
  have hp:=mul_pos (sub_pos.mpr hc) (sub_pos.mpr hab);nlinarith
lemma PhaseFlowOn.inversePhase_flow {E B:Field} {T s:ℝ} (F:PhaseFlowOn E B T)
  (hs:s ∈ Icc 0 T) (z:Phase):inversePhase F.flow (s,F.flow z s)=z :=
 Function.leftInverse_invFun (F.bijective s hs).1 z
def collisionLabels (α:Phase → ℝ → Phase) (z:ℝ → Phase) (T:ℝ):Set Phase :=
  {y | ∃ t ∈ Ioo 0 T,(α y t).1=(z t).1}
def collisionChart (α:Phase → ℝ → Phase) (z:ℝ → Phase) (p:ℝ × Vec):Phase:=inversePhase α (p.1,(z p.1).1,p.2)
lemma PhaseFlowOn.collision_image {E B:Field} {T:ℝ} (F:PhaseFlowOn E B T) (z:ℝ → Phase):collisionLabels F.flow z T=collisionChart F.flow z '' (Ioo 0 T ×ˢ (univ:Set Vec)):=by
 ext y;constructor
 ·rintro ⟨t,ht,hy⟩
  refine ⟨(t,(F.flow y t).2),⟨ht,mem_univ _⟩,?_⟩
  change inversePhase F.flow (t,((z t).1,(F.flow y t).2))=y;rw [← hy,Prod.mk.eta,F.inversePhase_flow (Ioo_subset_Icc_self ht)]
 ·rintro ⟨⟨t,v⟩,ht,rfl⟩
  refine ⟨t,ht.1,?_⟩
  change (F.flow (inversePhase F.flow (t,(z t).1,v)) t).1=(z t).1;rw [F.flow_inversePhase (Ioo_subset_Icc_self ht.1)]
lemma PhaseFlowOn.collisionChart_strict {E B:Field} {T:ℝ} (F:PhaseFlowOn E B T) (z:ReceiverCurve T) {p:ℝ × Vec} (hp:p.1 ∈ Ioo 0 T):∃ D:(ℝ × Vec) →L[ℝ] Phase,HasStrictFDerivAt (collisionChart F.flow z) D p:=by
 have hX:=(z.position_hasStrictDerivAt hp).hasStrictFDerivAt.comp p hasStrictFDerivAt_fst;have hmap:=hasStrictFDerivAt_fst.prodMk (hX.prodMk hasStrictFDerivAt_snd);obtain ⟨D,_,hD⟩:=F.inverse_differential hp ((z p.1).1,p.2);have hh:=hD.comp p hmap;exact ⟨_,hh⟩
lemma dimH_strict_image_le {A C:Type*} [NormedAddCommGroup A] [NormedSpace ℝ A] [SecondCountableTopology A] [NormedAddCommGroup C] [NormedSpace ℝ C] {f:A → C} {s:Set A} (hf:∀ x ∈ s,∃ D:A →L[ℝ] C,HasStrictFDerivAt f D x):dimH (f '' s) ≤ dimH s:=by
 apply dimH_image_le_of_locally_lipschitzOn;intro x hx;obtain ⟨D,hD⟩:=hf x hx;obtain ⟨K,t,ht,hK⟩:=hD.exists_lipschitzOnWith;exact ⟨K,t,mem_nhdsWithin_of_mem_nhds ht,hK⟩
lemma PhaseFlowOn.collision_null {E B:Field} {T:ℝ} (F:PhaseFlowOn E B T) (z:ReceiverCurve T):volume (collisionLabels F.flow z T)=0:=by
  have hdim:dimH (collisionLabels F.flow z T) ≤ 4:=by
    rw [F.collision_image z]
    calc
      _ ≤ dimH (Ioo 0 T ×ˢ (univ : Set Vec)) :=
        dimH_strict_image_le (fun p hp=>F.collisionChart_strict z hp.1)
      _ ≤ dimH (univ : Set (ℝ × Vec)) := dimH_mono (subset_univ _)
      _ = 4 := by rw [Real.dimH_univ_eq_finrank]; simp [Vec,Module.finrank_prod]
  have hrank:Module.finrank ℝ Phase=6:=by simp [Phase,Vec,Module.finrank_prod]
  have hc:(volume:Measure Phase) ≪ Measure.hausdorffMeasure (6:ℝ):=by
    have hh:=Measure.absolutelyContinuous_isAddHaarMeasure (volume:Measure Phase)
      (Measure.hausdorffMeasure (Module.finrank ℝ Phase:ℝ))
    simpa only [hrank,Nat.cast_ofNat] using hh
  apply measure_zero_of_dimH_lt (d:=(6:ℝ≥0)) hc
  exact hdim.trans_lt (by norm_num)
lemma PhaseFlowOn.position_contDiffOn {E B:Field} {T:ℝ} (F:PhaseFlowOn E B T) (z:Phase):ContDiffOn ℝ 1 (fun t=>(F.flow z t).1) (Ioo 0 T):=by
 have hd (t:ℝ) (ht:t ∈ Ioo 0 T) :
   HasDerivWithinAt (fun t=>(F.flow z t).1) (velocity (F.flow z t).2) (Ioo 0 T) t :=
  by
   have hx:HasDerivWithinAt (fun t=>(F.flow z t).1)
     (velocity (F.flow z t).2) (Icc 0 T) t:=(F.ode z t (Ioo_subset_Icc_self ht)).fst
   exact hx.mono Ioo_subset_Icc_self
 apply (contDiffOn_one_iff_derivWithin isOpen_Ioo.uniqueDiffOn).mpr;constructor
 ·exact fun t ht=>(hd t ht).differentiableWithinAt
 ·have hc:ContinuousOn (fun t=>velocity (F.flow z t).2) (Ioo 0 T):=((contDiff_velocity (k:=1)).continuous).comp_continuousOn
    ((F.continuousOn_time z).snd.mono Ioo_subset_Icc_self)
  apply hc.congr;intro t ht;exact ((hd t ht).derivWithin (isOpen_Ioo.uniqueDiffWithinAt ht))
lemma PhaseFlowOn.isOpen_branchDomain {E B:Field} {T:ℝ} (F:PhaseFlowOn E B T) (zX:ℝ → Phase) (zY:Phase):IsOpen (branchDomain F.flow zX zY T):=by
 apply isOpen_iff_mem_nhds.mpr;intro s hs;have hY:=((F.continuousOn_time zY).fst.continuousAt (Icc_mem_nhds hs.1.1 hs.1.2))
 have hc:ContinuousAt (fun r=>r+‖(zX T).1-(F.flow zY r).1‖) s:=continuousAt_id.add ((continuousAt_const.sub hY).norm)
 exact inter_mem (isOpen_Ioo.mem_nhds hs.1) (hc (isOpen_Iio.mem_nhds hs.2))
lemma PhaseFlowOn.branch_differential {E B:Field} {T s:ℝ} (F:PhaseFlowOn E B T) (zX:ReceiverCurve T) (zY:Phase) (hs:s ∈ branchDomain F.flow zX zY T) (hne:(zX s).1 ≠ (F.flow zY s).1) :
  let τ:=branchTime F.flow zX zY T
  let n:=(τ s-s)⁻¹ • ((zX (τ s)).1-(F.flow zY s).1)
  ContDiffAt ℝ 1 τ s ∧ HasDerivAt τ
   ((1-dot n (velocity (F.flow zY s).2))/(1-dot n (velocity (zX (τ s)).2))) s:=by
 dsimp only
 let τ:=branchTime F.flow zX zY T
 let t:=τ s
 let n:=(t-s)⁻¹ • ((zX t).1-(F.flow zY s).1)
 have ht:=F.branch_time_mem zX zY hs hne;have hti:t ∈ Ioo 0 T:=⟨hs.1.1.trans ht.1,ht.2⟩;have hspec:=(F.branch_spec zX zY hs).2
 have hgeom:(zX t).1-(F.flow zY s).1=(t-s) • n:=by
  dsimp [n];rw [smul_smul,mul_inv_cancel₀ (sub_ne_zero.mpr (ne_of_gt ht.1)),one_smul]
 have hn:‖n‖=1:=by
  dsimp [n];rw [norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr (sub_pos.mpr ht.1)),← hspec];exact inv_mul_cancel₀ (sub_ne_zero.mpr (ne_of_gt ht.1))
 have hX:=(zX.position_contDiffOn t hti).contDiffAt (isOpen_Ioo.mem_nhds hti);have hY:=((F.position_contDiffOn zY) s hs.1).contDiffAt (isOpen_Ioo.mem_nhds hs.1)
 have hXd:HasDerivAt (fun r=>(zX r).1) (velocity (zX t).2) t:=(zX.ode t (Ioo_subset_Icc_self hti)).hasDerivAt (Icc_mem_nhds hti.1 hti.2)
 have hYd:HasDerivAt (fun r=>(F.flow zY r).1) (velocity (F.flow zY s).2) s:=((F.ode zY s (Ioo_subset_Icc_self hs.1)).hasDerivAt (Icc_mem_nhds hs.1.1 hs.1.2)).fst
 obtain ⟨σ,hσ,hσc,hσd,hev⟩:=exists_local_retarded_branch_with_derivative ht.1 hgeom hn hX hY hXd hYd (norm_velocity_lt_one (zX t).2);have hupper:∀ᶠ r in 𝓝 s,σ r < T:=hσc.continuousAt (isOpen_Iio.mem_nhds (hσ ▸ ht.2))
 have heq:σ =ᶠ[𝓝 s] τ:=by
  filter_upwards [hev,hupper,(F.isOpen_branchDomain zX zY).mem_nhds hs] with r hr hu hdom
  exact F.branch_unique zX zY hdom ⟨hr.1.le,hu.le⟩ hr.2
 exact ⟨hσc.congr_of_eventuallyEq heq.symm,hσd.congr_of_eventuallyEq heq.symm⟩
lemma PhaseFlowOn.branch_strictMono {E B:Field} {T:ℝ} (F:PhaseFlowOn E B T) (zX:ReceiverCurve T) (zY:Phase):StrictMonoOn (branchTime F.flow zX zY T) (branchDomain F.flow zX zY T):=by
 intro a ha b hb hab;obtain ⟨hta,hea⟩:=F.branch_spec zX zY ha;obtain ⟨htb,heb⟩:=F.branch_spec zX zY hb;have hT:0 ≤ T:=ha.1.1.le.trans ha.1.2.le
 have he:=F.emission_strictMono hT zY (zX (branchTime F.flow zX zY T a)).1
  (Ioo_subset_Icc_self ha.1) (Ioo_subset_Icc_self hb.1) hab
 have hat:branchTime F.flow zX zY T a ∈ Icc 0 T:=⟨ha.1.1.le.trans hta.1,hta.2⟩;have hbt:branchTime F.flow zX zY T b ∈ Icc 0 T:=⟨hb.1.1.le.trans htb.1,htb.2⟩;have hg:=zX.arrival_strictMono hT (F.flow zY b).1;apply (hg.lt_iff_lt hat hbt).mp;dsimp only at he ⊢;linarith
def branchRate (α:Phase → ℝ → Phase) (zX:ℝ → Phase) (zY:Phase) (T s:ℝ):ℝ :=
 let τ:=branchTime α zX zY T s
 let n:=(τ-s)⁻¹ • ((zX τ).1-(α zY s).1)
 (1-dot n (velocity (α zY s).2))/(1-dot n (velocity (zX τ).2))
lemma PhaseFlowOn.branch_volume_image {E B:Field} {T:ℝ} (F:PhaseFlowOn E B T) (zX:ReceiverCurve T) (zY:Phase) {H:Set ℝ} (hH:MeasurableSet H) (hsub:H ⊆ branchDomain F.flow zX zY T) (hne:∀ s ∈ H,(zX s).1 ≠ (F.flow zY s).1):(∫⁻ s in H,ENNReal.ofReal (branchRate F.flow zX zY T s))=volume (branchTime F.flow zX zY T '' H):=by
 apply lintegral_deriv_eq_volume_image_of_monotoneOn hH
 ·intro s hs
  exact (F.branch_differential zX zY (hsub hs) (hne s hs)).2.hasDerivWithinAt
 ·exact (F.branch_strictMono zX zY).monotoneOn.mono hsub
lemma PhaseFlowOn.branch_duration_bound {E B:Field} {T:ℝ} (F:PhaseFlowOn E B T) (zX:ReceiverCurve T) (zY:Phase) {H:Set ℝ} (hH:MeasurableSet H) (hsub:H ⊆ branchDomain F.flow zX zY T) (hne:∀ s ∈ H,(zX s).1 ≠ (F.flow zY s).1) {c a b:ℝ} (hder:∀ s ∈ H,c ≤ branchRate F.flow zX zY T s) (himage:branchTime F.flow zX zY T '' H ⊆ Icc a b):ENNReal.ofReal c*volume H ≤ ENNReal.ofReal (b-a):=by
  calc
    _ = ∫⁻ _s in H, ENNReal.ofReal c := by simp
    _ ≤ ∫⁻ s in H, ENNReal.ofReal (branchRate F.flow zX zY T s) := by
      apply lintegral_mono_ae
      filter_upwards [ae_restrict_mem hH] with s hs
      exact ENNReal.ofReal_le_ofReal (hder s hs)
    _ = volume (branchTime F.flow zX zY T '' H) := F.branch_volume_image zX zY hH hsub hne
    _ ≤ volume (Icc a b) := measure_mono himage
    _ = _ := Real.volume_Icc
def branchDirection (α:Phase → ℝ → Phase) (zX:ℝ → Phase) (zY:Phase) (T s:ℝ):Vec :=
 let t:=branchTime α zX zY T s
 (t-s)⁻¹ • ((zX t).1-(α zY s).1)
lemma PhaseFlowOn.branchDirection_norm {E B:Field} {T s:ℝ} (F:PhaseFlowOn E B T) (zX:ReceiverCurve T) (zY:Phase) (hs:s ∈ branchDomain F.flow zX zY T) (hne:(zX s).1 ≠ (F.flow zY s).1):‖branchDirection F.flow zX zY T s‖=1:=by
 have ht:=(F.branch_time_mem zX zY hs hne).1;have hr:=(F.branch_spec zX zY hs).2;dsimp only [branchDirection];rw [norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr (sub_pos.mpr ht)),← hr];exact inv_mul_cancel₀ (sub_ne_zero.mpr (ne_of_gt ht))
lemma PhaseFlowOn.branchRate_lower_bound {E B:Field} {T s δ Δ:ℝ} (F:PhaseFlowOn E B T) (zX:ReceiverCurve T) (zY:Phase) (hs:s ∈ branchDomain F.flow zX zY T) (hne:(zX s).1 ≠ (F.flow zY s).1) (hδ:0 ≤ δ) (hΔ:0 < Δ) (hsource:δ ≤ 1-dot (branchDirection F.flow zX zY T s) (velocity (F.flow zY s).2)) (hreceiver:1-dot (branchDirection F.flow zX zY T s) (velocity (zX (branchTime F.flow zX zY T s)).2) ≤ Δ):δ/Δ ≤ branchRate F.flow zX zY T s:=by
 have hn:=F.branchDirection_norm zX zY hs hne
 have hD:0 < 1-dot (branchDirection F.flow zX zY T s)
   (velocity (zX (branchTime F.flow zX zY T s)).2):=by
  have hd:=dot_le_norm (branchDirection F.flow zX zY T s)
   (velocity (zX (branchTime F.flow zX zY T s)).2)
  rw [hn,one_mul] at hd;linarith [norm_velocity_lt_one (zX (branchTime F.flow zX zY T s)).2]
 apply (div_le_div_iff₀ hΔ hD).mpr;change δ*(1-dot (branchDirection F.flow zX zY T s) (velocity (zX (branchTime F.flow zX zY T s)).2)) ≤ (1-dot (branchDirection F.flow zX zY T s) (velocity (F.flow zY s).2))*Δ;nlinarith
lemma PhaseFlowOn.label_occupation_angular_bound {E B:Field} {T δ Δ a b:ℝ} (F:PhaseFlowOn E B T) (zX:ReceiverCurve T) (f₀:Phase → ℝ) {H:Phase → Set ℝ} (hδ:0 ≤ δ) (hΔ:0 < Δ) (hH:∀ z,MeasurableSet (H z)) (hsub:∀ z,H z ⊆ branchDomain F.flow zX z T) (hsource:∀ z s,s ∈ H z → δ ≤ 1-dot (branchDirection F.flow zX z T s) (velocity (F.flow z s).2)) (hreceiver:∀ z s,s ∈ H z → 1-dot (branchDirection F.flow zX z T s) (velocity (zX (branchTime F.flow zX z T s)).2) ≤ Δ) (himage:∀ z,branchTime F.flow zX z T '' H z ⊆ Icc a b):ENNReal.ofReal (δ/Δ)*labelOccupation f₀ H ≤ ENNReal.ofReal (b-a) * ∫⁻ z,ENNReal.ofReal (f₀ z):=by
  have hnc:∀ᵐ z ∂(volume:Measure Phase),z ∉ collisionLabels F.flow zX T :=
    (ae_iff.mpr (by simpa using F.collision_null zX))
  calc
    _ = ∫⁻ z, ENNReal.ofReal (δ/Δ) * (ENNReal.ofReal (f₀ z) * volume (H z)) := by
      rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      rfl
    _ ≤ ∫⁻ z, ENNReal.ofReal (b-a) * ENNReal.ofReal (f₀ z) := by
      apply lintegral_mono_ae
      filter_upwards [hnc] with z hz
      have hne:∀ s ∈ H z,(zX s).1 ≠ (F.flow z s).1:=by
        intro s hs he;exact hz ⟨s,(hsub z hs).1,he.symm⟩
      have hb:=F.branch_duration_bound zX z (hH z) (hsub z) hne
        (fun s hs=>F.branchRate_lower_bound zX z (hsub z hs) (hne s hs) hδ hΔ
          (hsource z s hs) (hreceiver z s hs)) (himage z)
      calc
        _ = ENNReal.ofReal (f₀ z) * (ENNReal.ofReal (δ/Δ) * volume (H z)) := by ac_rfl
        _ ≤ ENNReal.ofReal (f₀ z) * ENNReal.ofReal (b-a) := by gcongr
        _ = _ := mul_comm _ _
    _ = _ := lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
lemma PhaseFlowOn.phaseHits_in_branch {E B:Field} {T:ℝ} (F:PhaseFlowOn E B T) (zX:ℝ → Phase) (z:Phase) {H:Set (ℝ × Phase)} (hsub:H ⊆ spaceConeDomain F.flow zX T):{s | (s,z) ∈ phaseHits F.flow T H} ⊆ branchDomain F.flow zX z T:=by
  intro s hs;have hh:=(hsub hs.2).2;rw [mem_ball,dist_eq_norm,norm_sub_rev] at hh
  exact ⟨hs.1,by linarith⟩
lemma PhaseFlowOn.cone_occupation_angular_bound {E B:Field} {T δ Δ a b:ℝ} (F:PhaseFlowOn E B T) (hT:0 ≤ T) (zX:ReceiverCurve T) {f:Particle} (hf:ContDiffOn ℝ 1 f (Icc 0 T ×ˢ (univ:Set Phase))) (heq:VlasovOn f E B T) {H:Set (ℝ × Phase)} (hH:MeasurableSet H) (hsub:H ⊆ spaceConeDomain F.flow zX T) (hδ:0 ≤ δ) (hΔ:0 < Δ) (hsource:∀ z s,(s,z) ∈ phaseHits F.flow T H → δ ≤ 1-dot (branchDirection F.flow zX z T s) (velocity (F.flow z s).2)) (hreceiver:∀ z s,(s,z) ∈ phaseHits F.flow T H → 1-dot (branchDirection F.flow zX z T s) (velocity (zX (branchTime F.flow zX z T s)).2) ≤ Δ) (himage:∀ z,branchTime F.flow zX z T '' {s | (s,z) ∈ phaseHits F.flow T H} ⊆ Icc a b):ENNReal.ofReal (δ/Δ)*coneOccupation F.flow zX T f H ≤ ENNReal.ofReal (b-a) * ∫⁻ z,ENNReal.ofReal (f (0,z)):=by
  rw [F.cone_occupation_identity hT zX hf heq hH hsub]
  apply F.label_occupation_angular_bound zX _ hδ hΔ
    (fun z=>(F.measurable_phaseHits hH).preimage (measurable_id.prodMk measurable_const))
    (fun z=>F.phaseHits_in_branch zX z hsub) hsource hreceiver himage
lemma relative_angle_identity (v w:Vec):2*(1-dot (velocity w) (velocity v))=‖velocity v-velocity w‖^2+(q v)⁻¹^2+(q w)⁻¹^2:=by
 rw [norm_sub_sq_real,← dot_eq_inner,← dot_self (velocity v),← dot_self (velocity w),velocity_self,velocity_self,dot_comm (velocity v)];ring
lemma actual_relative_separation {v w:Vec} {ang:ℝ} (_hom:0  ≤  ang) (hv:(q v)⁻¹ ≤ ang/4) (hw:(q w)⁻¹ ≤ ang/4) (he:ang^2/2 ≤ 1-dot (velocity w) (velocity v)):ang/2 ≤ ‖velocity v-velocity w‖:=by
 have hid:=relative_angle_identity v w;have hv0:0  ≤  (q v)⁻¹:=inv_nonneg.mpr (q_pos v).le;have hw0:0  ≤  (q w)⁻¹:=inv_nonneg.mpr (q_pos w).le;have hv2:=mul_self_le_mul_self hv0 hv;have hw2:=mul_self_le_mul_self hw0 hw;nlinarith [norm_nonneg (velocity v-velocity w)]
lemma dyadicWindow_single_sum_indicator {α:Type*} (k:ℕ) (S:Finset ℕ) (G:ℕ → Set α) (p:α) (e:ℝ≥0∞) {x:ℝ} (hG:∀ n∈S,p∈G n → DyadicWindow k n x):(∑ n∈S,(G n).indicator (fun _=>e) p) ≤ (4*k+1:ℕ)*e:=by
 classical
 have hc:(S.filter (fun n=>p∈G n)).card≤4*k+1:=by
  apply dyadicWindow_card_le;intro n hn;exact hG n (Finset.mem_filter.mp hn).1 (Finset.mem_filter.mp hn).2
 have heq:(∑ n∈S,(G n).indicator (fun _=>e) p)=
   (S.filter (fun n=>p∈G n)).card*e:=by
  simp only [Set.indicator];rw [← Finset.sum_filter];simp only [Finset.sum_const,nsmul_eq_mul]
 rw [heq]
 exact mul_le_mul' (by exact_mod_cast hc) le_rfl
lemma finset_sum_lintegral_le {α ι:Type*} [MeasurableSpace α] (μ:Measure α) (S:Finset ι) (f:ι → α → ℝ≥0∞):(∑ i∈S,∫⁻ x,f i x ∂μ) ≤ ∫⁻ x,∑ i∈S,f i x ∂μ:=by
  classical
  induction S using Finset.induction_on with
  | empty=>simp
  | @insert i S hi ih =>
    simp only [Finset.sum_insert hi];exact (add_le_add le_rfl ih).trans (le_lintegral_add _ _)
def receiverAngularSet (a:ℝ → Vec) (k j:ℕ) (t:ℝ):Set Sphere :=
  {n | DyadicWindow k j (Real.sqrt ((1-dot n.1 (a t))/2))}
def goodFieldBinConeMass (s:Solution) (X a:ℝ → Vec) (k j:ℕ) (t:ℝ):ℝ≥0∞:=∫⁻ r in Icc 0 t,∫⁻ n:Sphere,
  (receiverAngularSet a k j t).indicator (fun n =>
   ENNReal.ofReal ((t-r)^2*goodField (s.E (r,X t-(t-r) • n.1)) (s.B (r,X t-(t-r) • n.1)) n.1^2)) n ∂sphereMeasure
def gFB (s:Solution) (X a:ℝ → Vec) (k:ℕ) (lo hi I:ℝ) (j:ℕ):ℝ≥0∞:=(ENNReal.ofReal I)⁻¹ * ∫⁻ t in Icc lo hi,goodFieldBinConeMass s X a k j t
lemma goodFieldBinConeMass_sum_le (s:Solution) (X a:ℝ → Vec) (k:ℕ) (S:Finset ℕ) (t:ℝ):(∑ j∈S,goodFieldBinConeMass s X a k j t) ≤ (4*k+1:ℕ)*goodFieldConeMass s t (X t):=by
  classical
  unfold goodFieldBinConeMass
  calc
    _ ≤ ∫⁻ r in Icc 0 t, ∑ j∈S, ∫⁻ n : Sphere,
        (receiverAngularSet a k j t).indicator (fun n =>
          ENNReal.ofReal ((t-r)^2*goodField (s.E (r,X t-(t-r) • n.1)) (s.B (r,X t-(t-r) • n.1)) n.1^2)) n ∂sphereMeasure :=
      finset_sum_lintegral_le _ _ _
    _ ≤ ∫⁻ r in Icc 0 t, ∫⁻ n : Sphere, (4*k+1:ℕ)*ENNReal.ofReal ((t-r)^2 * goodField (s.E (r,X t-(t-r) • n.1))
          (s.B (r,X t-(t-r) • n.1)) n.1^2) ∂sphereMeasure:=by
      apply lintegral_mono;intro r
      refine (finset_sum_lintegral_le _ _ _).trans (lintegral_mono (fun n=>?_))
      exact dyadicWindow_single_sum_indicator k S (receiverAngularSet a k · t) n _
        (fun j _ hj=>hj)
    _ = _ := by
      simp only [goodFieldConeMass,lintegral_const_mul' _ _ (by finiteness:((4*k+1:ℕ):ℝ≥0∞)≠⊤)]
lemma EnergyPrefix.goodFieldBudget_sum_bound {s:Solution} {T lo hi I:ℝ} (hs:EnergyPrefix s T) (X a:ℝ → Vec) (k:ℕ) (hJ:Icc lo hi⊆Icc (0:ℝ) T) (S:Finset ℕ):(∑ j∈S,gFB s X a k lo hi I j) ≤ (ENNReal.ofReal I)⁻¹*(4*k+1:ℕ)*ENNReal.ofReal (hi-lo)*ENNReal.ofReal (4*s.E_cap):=by
  unfold gFB;rw [← Finset.mul_sum]
  calc
    _ ≤ (ENNReal.ofReal I)⁻¹ * ∫⁻ t in Icc lo hi,
        (4*k+1:ℕ)*ENNReal.ofReal (4*s.E_cap):=by
      apply mul_le_mul' le_rfl;refine (finset_sum_lintegral_le _ _ _).trans ?_
      apply setLIntegral_mono' measurableSet_Icc;intro t ht;exact (goodFieldBinConeMass_sum_le s X a k S t).trans (mul_le_mul' le_rfl (hs.goodFieldConeMass_bound (hJ ht) (X t)))
    _ = _ := by
      rw [lintegral_const,Measure.restrict_apply_univ,Real.volume_Icc]
      ac_rfl
lemma EnergyPrefix.goodFieldBudget_tsum_bound {s:Solution} {T lo hi I:ℝ} (hs:EnergyPrefix s T) (X a:ℝ → Vec) (k:ℕ) (hJ:Icc lo hi⊆Icc (0:ℝ) T):(∑' j:ℕ,gFB s X a k lo hi I j) ≤ (ENNReal.ofReal I)⁻¹*(4*k+1:ℕ)*ENNReal.ofReal (hi-lo)*ENNReal.ofReal (4*s.E_cap):=by
 rw [ENNReal.tsum_eq_iSup_sum];exact iSup_le (hs.goodFieldBudget_sum_bound X a k hJ)
lemma EnergyPrefix.goodFieldBudget_uniform {s:Solution} {T lo hi I:ℝ} (hs:EnergyPrefix s T) (X a:ℝ → Vec) (k:ℕ) (hJ:Icc lo hi⊆Icc (0:ℝ) T) (hI:0<I) (hlen:hi-lo≤I):(∑' j:ℕ,gFB s X a k lo hi I j) ≤ (4*k+1:ℕ)*ENNReal.ofReal (4*s.E_cap):=by
  have hnorm:(ENNReal.ofReal I)⁻¹*ENNReal.ofReal (hi-lo)≤1:=by
    calc
      _ ≤ (ENNReal.ofReal I)⁻¹*ENNReal.ofReal I := mul_le_mul' le_rfl (ENNReal.ofReal_le_ofReal hlen)
      _ = 1 := ENNReal.inv_mul_cancel (ENNReal.ofReal_pos.mpr hI).ne' ENNReal.ofReal_ne_top
  calc
    _ ≤ (ENNReal.ofReal I)⁻¹ * (4*k+1:ℕ) * ENNReal.ofReal (hi-lo) * ENNReal.ofReal (4*s.E_cap) := hs.goodFieldBudget_tsum_bound X a k hJ
    _ = (4*k+1:ℕ)*((ENNReal.ofReal I)⁻¹*ENNReal.ofReal (hi-lo))*
        ENNReal.ofReal (4*s.E_cap):=by ac_rfl
    _ ≤ _ := by
      simpa only [mul_one] using mul_le_mul' (mul_le_mul' le_rfl hnorm) (le_refl (ENNReal.ofReal (4*s.E_cap)))
lemma EnergyPrefix.goodFieldBudget_finite {s:Solution} {T lo hi I:ℝ} (hs:EnergyPrefix s T) (X a:ℝ → Vec) (k:ℕ) (hJ:Icc lo hi⊆Icc (0:ℝ) T) (hI:0<I):(∑' j:ℕ,gFB s X a k lo hi I j)≠⊤:=by
 apply ne_top_of_le_ne_top _ (hs.goodFieldBudget_tsum_bound X a k hJ);exact ENNReal.mul_ne_top (ENNReal.mul_ne_top (ENNReal.mul_ne_top (ENNReal.inv_ne_top.mpr (ENNReal.ofReal_pos.mpr hI).ne') (ENNReal.natCast_ne_top _)) ENNReal.ofReal_ne_top) ENNReal.ofReal_ne_top
def arrivalAngularSet (α:Phase → ℝ → Phase) (zX:ℝ → Phase) (T:ℝ)
    (k j:ℕ):Set (ℝ × Vec) :=
  {p | (p∈arrivalDomain α zX T ∧
      DyadicWindow k j (Real.sqrt ((1-dot (arrivalDirection α zX T p) (arrivalVelocity α zX T p))/2))) ∨
    (p∈arrivalFinalDomain α zX T ∧ DyadicWindow k j (Real.sqrt ((1-dot ((T-p.1)⁻¹ • ((zX T).1-p.2)) (velocity (zX T).2))/2)))}
lemma PhaseFlowOn.measurable_arrivalAngularSet {E B:Field} {T:ℝ} (F:PhaseFlowOn E B T) (zX:ReceiverCurve T) (k j:ℕ):MeasurableSet (arrivalAngularSet F.flow zX T k j):=by
  classical
  let U:=arrivalDomain F.flow zX T
  let b:ℝ × Vec → ℝ:=fun p=>Real.sqrt ((1-dot
    (arrivalDirection F.flow zX T p) (arrivalVelocity F.flow zX T p))/2)
  have hb:ContinuousOn b U:=by
    intro p hp;exact (((continuousAt_const.sub (continuous_dot.continuousAt.comp ((F.arrivalDirection_continuousAt zX hp).prodMk (F.arrivalVelocity_continuousAt zX hp)))).div_const 2).sqrt).continuousWithinAt
  have hm:Measurable (U.indicator b):=hb.measurable_piecewise continuousOn_const
    (F.isOpen_arrivalDomain zX).measurableSet
  have hopen:MeasurableSet {p | p∈U ∧ DyadicWindow k j (b p)}:=by
    convert (F.isOpen_arrivalDomain zX).measurableSet.inter ((measurableSet_dyadicWindow k j).preimage hm) using 1
    ext p;change (p∈U ∧ DyadicWindow k j (b p)) ↔ (p∈U ∧ DyadicWindow k j (U.indicator b p))
    by_cases hp:p∈U <;> simp [hp]
  have hfinal:MeasurableSet (arrivalFinalDomain F.flow zX T):=(measurable_fst (measurableSet_Ioo)).inter
      (measurableSet_eq_fun (measurable_fst.add (measurable_const.sub measurable_snd).norm) measurable_const)
  have hbfinal:Measurable (fun p:ℝ × Vec=>Real.sqrt ((1-dot
      ((T-p.1)⁻¹ • ((zX T).1-p.2)) (velocity (zX T).2))/2)):=by
    unfold dot
    fun_prop
  exact hopen.union (hfinal.inter ((measurableSet_dyadicWindow k j).preimage hbfinal))
lemma arrivalAngularSet_sum_indicator (α:Phase → ℝ → Phase) (zX:ℝ → Phase) (T:ℝ) (k:ℕ) (S:Finset ℕ) (p:ℝ × Vec) (e:ℝ≥0∞):(∑ j∈S,(arrivalAngularSet α zX T k j).indicator (fun _=>e) p) ≤ (2*(4*k+1):ℕ)*e:=by
  classical
  let G₁:ℕ → Set (ℝ × Vec):=fun j =>
    {r | r∈arrivalDomain α zX T ∧ DyadicWindow k j (Real.sqrt ((1-dot
      (arrivalDirection α zX T r) (arrivalVelocity α zX T r))/2))}
  let G₂:ℕ → Set (ℝ × Vec):=fun j =>
    {r | r∈arrivalFinalDomain α zX T ∧ DyadicWindow k j (Real.sqrt ((1-dot
      ((T-r.1)⁻¹ • ((zX T).1-r.2)) (velocity (zX T).2))/2))}
  have h₁:=dyadicWindow_single_sum_indicator k S G₁ p e (fun _ _ h=>h.2)
  have h₂:=dyadicWindow_single_sum_indicator k S G₂ p e (fun _ _ h=>h.2)
  have hpart (j:ℕ):(arrivalAngularSet α zX T k j).indicator (fun _=>e) p ≤
      (G₁ j).indicator (fun _=>e) p+(G₂ j).indicator (fun _=>e) p:=by
    by_cases hp:p∈arrivalAngularSet α zX T k j
    · rw [indicator_of_mem hp]
      rcases hp with h|h
      · rw [indicator_of_mem (show p∈G₁ j from h)]
        exact le_add_right le_rfl
      · rw [indicator_of_mem (show p∈G₂ j from h)]
        exact le_add_left le_rfl
    · rw [indicator_of_notMem hp];exact zero_le
  calc
    _ ≤ ∑ j∈S, ((G₁ j).indicator (fun _ => e) p+(G₂ j).indicator (fun _ => e) p) :=
      Finset.sum_le_sum (fun j _=>hpart j)
    _ ≤ (4*k+1:ℕ)*e+(4*k+1:ℕ)*e := by
      rw [Finset.sum_add_distrib];exact add_le_add h₁ h₂
    _ = _ := by push_cast; ring
def mFB (s:Solution) (α:Phase → ℝ → Phase) (zX:ℝ → Phase)
  (T:ℝ) (k:ℕ) (lo hi I:ℝ) (j:ℕ):ℝ≥0∞ :=
 (ENNReal.ofReal I)⁻¹ * ∫⁻ t in Icc lo hi,∫⁻ x:Vec,
  (arrivalAngularSet α zX T k j).indicator (fun p=>ENNReal.ofReal (‖s.B p‖^2)) (t,x)
lemma EnergyPrefix.magneticFieldBudget_sum_bound {s:Solution} {T lo hi I:ℝ} (hs:EnergyPrefix s T) (α:Phase → ℝ → Phase) (zX:ℝ → Phase) (k:ℕ) (hJ:Icc lo hi⊆Icc (0:ℝ) T) (S:Finset ℕ):(∑ j∈S,mFB s α zX T k lo hi I j) ≤ (ENNReal.ofReal I)⁻¹*(2*(4*k+1):ℕ)*ENNReal.ofReal (hi-lo)*ENNReal.ofReal (2*s.E_cap):=by
  unfold mFB;rw [← Finset.mul_sum]
  calc
    _ ≤ (ENNReal.ofReal I)⁻¹ * ∫⁻ t in Icc lo hi, ∫⁻ x : Vec,
        (2*(4*k+1):ℕ)*ENNReal.ofReal (‖s.B (t,x)‖^2):=by
      apply mul_le_mul' le_rfl;refine (finset_sum_lintegral_le _ _ _).trans ?_
      apply lintegral_mono;intro t
      exact (finset_sum_lintegral_le _ _ _).trans
        (lintegral_mono (fun x=>arrivalAngularSet_sum_indicator α zX T k S (t,x) _))
    _ ≤ (ENNReal.ofReal I)⁻¹ * ∫⁻ _t in Icc lo hi,
        (2*(4*k+1):ℕ)*ENNReal.ofReal (2*s.E_cap):=by
      apply mul_le_mul' le_rfl;apply setLIntegral_mono' measurableSet_Icc;intro t ht
      rw [lintegral_const_mul' _ _ (by finiteness:((2*(4*k+1):ℕ):ℝ≥0∞)≠⊤)]
      exact mul_le_mul' le_rfl (hs.magnetic_lintegral_bound (hJ ht))
    _ = _ := by
      rw [lintegral_const,Measure.restrict_apply_univ,Real.volume_Icc]
      ac_rfl
lemma EnergyPrefix.magneticFieldBudget_tsum_bound {s:Solution} {T lo hi I:ℝ} (hs:EnergyPrefix s T) (α:Phase → ℝ → Phase) (zX:ℝ → Phase) (k:ℕ) (hJ:Icc lo hi⊆Icc (0:ℝ) T):(∑' j:ℕ,mFB s α zX T k lo hi I j) ≤ (ENNReal.ofReal I)⁻¹*(2*(4*k+1):ℕ)*ENNReal.ofReal (hi-lo)*ENNReal.ofReal (2*s.E_cap):=by
 rw [ENNReal.tsum_eq_iSup_sum];exact iSup_le (hs.magneticFieldBudget_sum_bound α zX k hJ)
lemma EnergyPrefix.magneticFieldBudget_uniform {s:Solution} {T lo hi I C:ℝ} (hs:EnergyPrefix s T) (α:Phase → ℝ → Phase) (zX:ℝ → Phase) (k:ℕ) (hJ:Icc lo hi⊆Icc (0:ℝ) T) (hI:0<I) (hC:0≤C) (hlen:hi-lo≤C*I):(∑' j:ℕ,mFB s α zX T k lo hi I j) ≤ (2*(4*k+1):ℕ)*ENNReal.ofReal C*ENNReal.ofReal (2*s.E_cap):=by
  have hnorm:(ENNReal.ofReal I)⁻¹*ENNReal.ofReal (hi-lo)≤ENNReal.ofReal C:=by
    calc
      _ ≤ (ENNReal.ofReal I)⁻¹*ENNReal.ofReal (C*I) := mul_le_mul' le_rfl (ENNReal.ofReal_le_ofReal hlen)
      _ = _ := by
        rw [ENNReal.ofReal_mul hC,mul_left_comm,ENNReal.inv_mul_cancel (ENNReal.ofReal_pos.mpr hI).ne' ENNReal.ofReal_ne_top,mul_one]
  calc
    _ ≤ (ENNReal.ofReal I)⁻¹*(2*(4*k+1):ℕ)*ENNReal.ofReal (hi-lo)* ENNReal.ofReal (2*s.E_cap) := hs.magneticFieldBudget_tsum_bound α zX k hJ
    _ = (2*(4*k+1):ℕ)*((ENNReal.ofReal I)⁻¹*ENNReal.ofReal (hi-lo))*
        ENNReal.ofReal (2*s.E_cap):=by ac_rfl
    _ ≤ _ := mul_le_mul' (mul_le_mul' le_rfl hnorm) le_rfl
def prefixField (E:Field) (T:ℝ) (p:ℝ × Vec):Vec:=E (prefixClamp T p.1,p.2)
lemma continuous_prefixField {E:Field} {T:ℝ}
  (hE:ContinuousOn E (Icc 0 T ×ˢ (univ:Set Vec))) (hT:0 ≤ T) :
  Continuous (prefixField E T) :=
 hE.comp_continuous ((continuous_const.max (continuous_const.min continuous_fst)).prodMk continuous_snd)
  (fun p=>⟨prefixClamp_mem hT p.1,mem_univ _⟩)
lemma physicalBinDensity_aemeasurable {s:Solution} {T:ℝ} (hs:EnergyPrefix s T) (hT:0 ≤ T) {X V:ℝ → Vec} (hX:Measurable X) (hV:Measurable V) (B:ClosedConeBin) {J:Set ℝ} (hJ:MeasurableSet J) (hJT:J⊆Icc 0 T):AEMeasurable (fun z:ConeCoordinate=>pBD s X V B z.1 z.2.1 z.2.2) (pBM V B J):=by
 have hm:=(measurable_coneBinDensity (hs.continuous_prefixParticle hT).measurable hX hV B).aemeasurable
  (μ:=pBM V B J)
 apply hm.congr;apply ae_restrict_of_forall_mem (measurableSet_physicalBinBase hV B hJ);intro z hz;unfold pBD;apply lintegral_congr;intro v
 rw [prefixParticle,prefixClamp_eq (show z.2.1∈Icc 0 T from ⟨hz.2.1.1,hz.2.1.2.trans (hJT hz.1).2⟩)]
lemma physicalBin_integral_le_budget {V:ℝ → Vec} (hV:Measurable V) (B:ClosedConeBin) {J:Set ℝ} (hJ:MeasurableSet J) (k j:ℕ) (hangle:∀ D∈Icc B.Dmin B.Dmax,DyadicWindow k j (Real.sqrt (D/2))) {g:ConeCoordinate → ℝ≥0∞} (hg:Measurable g):(∫⁻ z,g z ∂pBM V B J) ≤ ∫⁻ t in J,∫⁻ r in Icc 0 t,∫⁻ n:Sphere,(receiverAngularSet (fun t=>velocity (V t)) k j t).indicator (fun n=>g (t,r,n)) n ∂sphereMeasure:=by
 classical
 have hbase:=measurableSet_physicalBinBase hV B hJ;unfold pBM;rw [← lintegral_indicator hbase,lintegral_prod _ (hg.indicator hbase).aemeasurable];rw [← lintegral_indicator hJ];apply lintegral_mono;intro t
 by_cases ht:t∈J
 ·rw [indicator_of_mem ht]
  have hm:Measurable (fun p:ℝ × Sphere=>(physicalBinBase V B J).indicator g (t,p)):=(hg.indicator hbase).comp (measurable_const.prodMk measurable_id)
  dsimp only;rw [lintegral_prod _ hm.aemeasurable,← lintegral_indicator measurableSet_Icc];apply lintegral_mono;intro r
  by_cases hr:r∈Icc 0 t
  ·rw [indicator_of_mem hr]
   apply lintegral_mono;intro n;dsimp only
   by_cases hz:(t,r,n)∈physicalBinBase V B J
   ·rw [indicator_of_mem hz,indicator_of_mem (show n∈receiverAngularSet
     (fun t=>velocity (V t)) k j t from hangle _ hz.2.2.2.2)]
   ·rw [indicator_of_notMem hz]
    exact bot_le
  ·rw [indicator_of_notMem hr]
   apply le_of_eq;apply lintegral_eq_zero_of_ae_eq_zero;apply ae_of_all;intro n
   exact indicator_of_notMem (fun hz=>hr hz.2.1) _
 ·rw [indicator_of_notMem ht]
  apply le_of_eq;apply lintegral_eq_zero_of_ae_eq_zero;apply ae_of_all;intro p
  exact indicator_of_notMem (fun hz=>ht hz.1) _
def pCG (s:Solution) (T:ℝ) (X:ℝ → Vec) (z:ConeCoordinate):ℝ:=goodField (prefixField s.E T (z.2.1,X z.1-(z.1-z.2.1) • z.2.2.1))
  (prefixField s.B T (z.2.1,X z.1-(z.1-z.2.1) • z.2.2.1)) z.2.2.1
lemma EnergyPrefix.measurable_prefixConeGood {s:Solution} {T:ℝ} (hs:EnergyPrefix s T) (hT:0 ≤ T) {X:ℝ → Vec} (hX:Measurable X):Measurable (pCG s T X):=by
 have hn:Measurable (fun z:ConeCoordinate=>z.2.2.1):=measurable_subtype_coe.comp (measurable_snd.comp measurable_snd)
 have hy:Measurable (fun z:ConeCoordinate =>
   (z.2.1,X z.1-(z.1-z.2.1) • z.2.2.1)) :=
  (measurable_fst.comp measurable_snd).prodMk ((hX.comp measurable_fst).sub ((measurable_fst.sub (measurable_fst.comp measurable_snd)).smul hn))
 have hE:=(continuous_prefixField hs.E_smooth.continuousOn hT).measurable.comp hy;have hB:=(continuous_prefixField hs.B_smooth.continuousOn hT).measurable.comp hy;exact (hE.add ((contDiff_cross (k:=0)).continuous.measurable.comp (hn.prodMk hB))).norm.add (continuous_dot.measurable.comp (hn.prodMk hB)).abs
lemma EnergyPrefix.physicalBin_goodField {s:Solution} {T lo hi I:ℝ} (hs:EnergyPrefix s T) (hT:0 ≤ T) {X V:ℝ → Vec} (hX:Measurable X) (hV:Measurable V) (B:ClosedConeBin) (k j:ℕ) (hJ:Icc lo hi⊆Icc 0 T) (hI:0<I) (hangle:∀ D∈Icc B.Dmin B.Dmax,DyadicWindow k j (Real.sqrt (D/2))):(∫⁻ z:ConeCoordinate,ENNReal.ofReal ((z.1-z.2.1)^2*pCG s T X z^2) ∂pBM V B (Icc lo hi)) ≤ ENNReal.ofReal I*gFB s X (fun t=>velocity (V t)) k lo hi I j:=by
 classical
 have hg:Measurable (fun z:ConeCoordinate =>
   ENNReal.ofReal ((z.1-z.2.1)^2*pCG s T X z^2)) :=
  ((measurable_fst.sub (measurable_fst.comp measurable_snd)).pow_const 2 |>.mul
   ((hs.measurable_prefixConeGood hT hX).pow_const 2)).ennreal_ofReal
 have hbound:=physicalBin_integral_le_budget hV B (J:=Icc lo hi) measurableSet_Icc k j hangle hg
 have heq:(∫⁻ t in Icc lo hi,∫⁻ r in Icc 0 t,∫⁻ n:Sphere,
   (receiverAngularSet (fun t=>velocity (V t)) k j t).indicator
    (fun n=>ENNReal.ofReal ((t-r)^2*pCG s T X (t,r,n)^2)) n ∂sphereMeasure) =
   ∫⁻ t in Icc lo hi,goodFieldBinConeMass s X (fun t=>velocity (V t)) k j t:=by
  apply setLIntegral_congr_fun measurableSet_Icc;intro t ht;apply setLIntegral_congr_fun measurableSet_Icc;intro r hr;apply lintegral_congr;intro n;have hrT:r∈Icc 0 T:=⟨hr.1,hr.2.trans (hJ ht).2⟩;simp only [pCG,prefixField,prefixClamp_eq hrT]
 rw [heq] at hbound;unfold gFB;rw [← mul_assoc,ENNReal.mul_inv_cancel (ENNReal.ofReal_pos.mpr hI).ne' ENNReal.ofReal_ne_top,one_mul];exact hbound
lemma PhaseFlowOn.arrival_polar_mem {E B:Field} {T s r:ℝ} (F:PhaseFlowOn E B T) (zX:ReceiverCurve T) (hs:s∈Ioo 0 T) (hr:r∈Ioo (0:ℝ) (T-s)) (n:Sphere):(s,(zX (s+r)).1-r • n.1)∈arrivalDomain F.flow zX T:=by
 have hn:=sphere_norm n
 have hw:r • n.1∈receiverRadialDomain s T:=by
  change 0<‖r • n.1‖ ∧ s+‖r • n.1‖<T;rw [norm_smul,Real.norm_eq_abs,abs_of_pos hr.1,hn,mul_one]
  exact ⟨hr.1,by linarith [hr.2]⟩
 have him:=zX.receiver_image (Ioo_subset_Icc_self hs)
 have hy:receiverRadial zX s (r • n.1) ∈
   ball (zX T).1 (T-s)\{(zX s).1}:=by
  rw [←him];exact mem_image_of_mem _ hw
 have he:receiverRadial zX s (r • n.1)=
   (zX (s+r)).1-r • n.1:=by
  simp only [receiverRadial,norm_smul,Real.norm_eq_abs,abs_of_pos hr.1,hn,mul_one]
 rw [he] at hy;refine ⟨hs,?_,?_⟩
 ·have hh:=hy.1
  rw [mem_ball,dist_eq_norm,norm_sub_rev] at hh;linarith
 ·exact fun hh=>hy.2 (mem_singleton_iff.mpr hh.symm)
lemma PhaseFlowOn.arrival_polar_time {E B:Field} {T s r:ℝ} (F:PhaseFlowOn E B T) (zX:ReceiverCurve T) (hs:s∈Ioo 0 T) (hr:r∈Ioo (0:ℝ) (T-s)) (n:Sphere):arrivalTime F.flow zX T (s,(zX (s+r)).1-r • n.1)=s+r:=by
 have hd:=F.arrival_polar_mem zX hs hr n;have hl:=F.arrivalLabel_mem zX hd
 have hh:F.flow (arrivalLabel F.flow (s,(zX (s+r)).1-r • n.1)).2 s =
   ((zX (s+r)).1-r • n.1,0) :=
  F.flow_inversePhase (Ioo_subset_Icc_self hs) _
 symm
 apply F.branch_unique (s:=s) zX _ hl.1 ⟨by linarith [hr.1],by linarith [hr.2]⟩
 rw [hh];simp only [sub_sub_cancel,norm_smul,Real.norm_eq_abs,abs_of_pos hr.1,sphere_norm,mul_one];ring
lemma PhaseFlowOn.arrival_polar_radius {E B:Field} {T s r:ℝ} (F:PhaseFlowOn E B T) (zX:ReceiverCurve T) (hs:s∈Ioo 0 T) (hr:r∈Ioo (0:ℝ) (T-s)) (n:Sphere):arrivalRadius F.flow zX T (s,(zX (s+r)).1-r • n.1)=r:=by
 rw [arrivalRadius,F.arrival_polar_time zX hs hr n];ring
lemma PhaseFlowOn.arrival_polar_direction {E B:Field} {T s r:ℝ} (F:PhaseFlowOn E B T) (zX:ReceiverCurve T) (hs:s∈Ioo 0 T) (hr:r∈Ioo (0:ℝ) (T-s)) (n:Sphere):arrivalDirection F.flow zX T (s,(zX (s+r)).1-r • n.1)=n.1:=by
 rw [arrivalDirection,F.arrival_polar_radius zX hs hr n,F.arrival_polar_time zX hs hr n];simp only [sub_sub_cancel,smul_smul,inv_mul_cancel₀ (ne_of_gt hr.1),one_smul]
lemma density_second_moment {α:Type*} [MeasurableSpace α] (μ:Measure α) {N:α → ℝ≥0∞} {D M V:ℝ≥0∞} (hN:AEMeasurable N μ) (hD:∀ᵐ z ∂μ,N z≤D) (hM:(∫⁻ z,N z ∂μ)≤M) (hV:μ univ≤V):(∫⁻ z,(N z)^2 ∂μ)≤ min (D^2*V) (D*M):=by
  apply le_min
  · calc
      _ ≤ ∫⁻ _z, D^2 ∂μ := lintegral_mono_ae (hD.mono (fun z hz => pow_le_pow_left₀ (zero_le : (0:ℝ≥0∞)≤N z) hz 2))
      _ = D^2*μ univ := lintegral_const _
      _ ≤ _ := mul_le_mul' le_rfl hV
  · calc
      _ ≤ ∫⁻ z, D*N z ∂μ := lintegral_mono_ae (hD.mono (fun z hz => by
        rw [pow_two];exact mul_le_mul' hz le_rfl))
      _ = D * ∫⁻ z, N z ∂μ := lintegral_const_mul'' _ hN
      _ ≤ _ := mul_le_mul' le_rfl hM
lemma lintegral_product_bound_two {α:Type*} [MeasurableSpace α] (μ:Measure α) {F N:α → ℝ≥0∞} (hF:AEMeasurable F μ) (hN:AEMeasurable N μ) {G D M V:ℝ≥0∞} (hG:(∫⁻ z,F z^2 ∂μ)≤G) (hD:∀ᵐ z ∂μ,N z≤D) (hM:(∫⁻ z,N z ∂μ)≤M) (hV:μ univ≤V):(∫⁻ z,F z*N z ∂μ) ≤ G^(1/2:ℝ)*(min (D^2*V) (D*M))^(1/2:ℝ):=by
  have hh:=ENNReal.lintegral_mul_le_Lp_mul_Lq μ (Real.HolderConjugate.two_two) hF hN;norm_num only [Pi.mul_apply,ENNReal.rpow_two] at hh
  exact hh.trans (mul_le_mul' (ENNReal.rpow_le_rpow hG (by norm_num))
    (ENNReal.rpow_le_rpow (density_second_moment μ hN hD hM hV) (by norm_num)))
lemma dyadic_balance {a b α β:ℝ} (ha:0<a) (hb:0<b) (hα:0<α) (hβ:0<β):(∑' k:ℤ,min (a*((2:ℝ)^k)^α) (b*((2:ℝ)^k)^(-β))) ≤ ((1-(2^α)⁻¹)⁻¹+2^β/(1-(2^β)⁻¹))*(a^(β/(α+β))*b^(α/(α+β))):=by
 let R:ℝ:=(b/a)^(1/(α+β))
 have hR:0<R:=Real.rpow_pos_of_pos (div_pos hb ha) _;have hab:α+β≠0:=ne_of_gt (add_pos hα hβ)
 have hpow₁:a*R^α=a^(β/(α+β))*b^(α/(α+β)):=by
  dsimp [R];rw [← Real.rpow_mul (div_pos hb ha).le]
  have he:1/(α+β)*α=α/(α+β):=by ring
  have he':β/(α+β)=1-α/(α+β):=by field_simp;ring
  rw [he,Real.div_rpow hb.le ha.le,he',Real.rpow_sub ha,Real.rpow_one];ring
 have hpow₂:b*R^(-β)=a^(β/(α+β))*b^(α/(α+β)):=by
  dsimp [R];rw [← Real.rpow_mul (div_pos hb ha).le]
  have he:1/(α+β)*(-β) = -(β/(α+β)):=by ring
  have he':α/(α+β)=1-β/(α+β):=by field_simp;ring
  rw [he,Real.rpow_neg (div_pos hb ha).le,Real.div_rpow hb.le ha.le,inv_div,he',Real.rpow_sub hb,Real.rpow_one];ring
 have hh:=dyadic_balance_at ha.le hb.le hα hβ hR;rw [hpow₁,hpow₂] at hh
 convert hh using 1;ring
lemma Admissible.uniform_actual_bin_Cauchy {d:Datum} (hd₀:Admissible d):∃ C₀:ℝ,0≤C₀ ∧ ∀ (s:Solution) (T:ℝ) (F:PhaseFlowOn s.E s.B T),EnergyPrefix s T → 0≤T → (∀ z,s.f (0,z)=d.f₀ z) → ∀ (zX:ReceiverCurve T) (C:ClosedConeBin) (S:Set Phase) (a b I P θ φ σ:ℝ) (k j:ℕ),IsCompact S → tsupport (fun z=>s.f (0,z))⊆S → Icc a b⊆Icc 0 T → 0<I → 0<P → 0≤θ → 0≤φ → 0≤σ → 0<C.rmin → 0<C.Dmin → C.qmax≤P → C.dmax≤8*θ^2 → C.Dmax≤8*φ^2 → C.emax≤8*σ^2 → (∀ D∈Icc C.Dmin C.Dmax,DyadicWindow k j (Real.sqrt (D/2))) →
   let X:ℝ → Vec:=fun t=>(prefixCurve T zX t).1
   let V:ℝ → Vec:=fun t=>(prefixCurve T zX t).2
   let N:ConeCoordinate → ℝ≥0∞:=fun z=>pBD s X V C z.1 z.2.1 z.2.2
   let D:=ENNReal.ofReal (128*C₀*P^3*(min θ σ)^2)
   let M:=coneOccupation F.flow zX T s.f
    (closedBinEulerian F.flow zX T C S a b (max 0 (a-C.rmax)) (min T (b-C.rmin)))/ENNReal.ofReal (C.rmin^2*C.Dmin)
   (∫⁻ z:ConeCoordinate,ENNReal.ofReal (z.1-z.2.1)*ENNReal.ofReal (pCG s T X z)*N z ∂pBM V C (Icc a b)) ≤
   (ENNReal.ofReal I*gFB s X (fun t=>velocity (V t)) k a b I j)^(1/2:ℝ) *
    (min (D^2*(volume (Icc a b)*ENNReal.ofReal (C.rmax-C.rmin)*ENNReal.ofReal (384*φ^2)))
     (D*M))^(1/2:ℝ):=by
 obtain ⟨C₀,hC₀,hbound⟩:=hd₀.uniform_physicalBinDensity_constant;refine ⟨C₀,hC₀,?_⟩
 intro s T F hs hT h0 zX C S a b I P θ φ σ k j hS hS0 hJ hI hP hθ hφ hσ hR hD hq hd hDmax he hangle;dsimp only
 let X:ℝ → Vec:=fun t=>(prefixCurve T zX t).1
 let V:ℝ → Vec:=fun t=>(prefixCurve T zX t).2
 let N:ConeCoordinate → ℝ≥0∞:=fun z=>pBD s X V C z.1 z.2.1 z.2.2
 let μ:=pBM V C (Icc a b)
 have hα:Continuous (fun t=>prefixCurve T zX t):=(zX.continuous_prefixCurve hT)
 have hX:Measurable X:=hα.fst.measurable;have hV:Measurable V:=hα.snd.measurable;have hN:AEMeasurable N μ:=physicalBinDensity_aemeasurable hs hT hX hV C measurableSet_Icc hJ;have hG:=hs.measurable_prefixConeGood hT hX
 have hW:AEMeasurable (fun z:ConeCoordinate=>ENNReal.ofReal (z.1-z.2.1)*
   ENNReal.ofReal (pCG s T X z)) μ :=
  ((measurable_fst.sub (measurable_fst.comp measurable_snd)).ennreal_ofReal.mul hG.ennreal_ofReal).aemeasurable
 apply lintegral_product_bound_two μ hW hN
 ·have hfield:=hs.physicalBin_goodField hT hX hV C k j hJ hI hangle
  apply le_trans _ hfield;apply le_of_eq;apply lintegral_congr_ae;apply ae_restrict_of_forall_mem (measurableSet_physicalBinBase hV C measurableSet_Icc);intro z hz;have hr:0≤z.1-z.2.1:=sub_nonneg.mpr hz.2.1.2;have hg:0≤pCG s T X z:=add_nonneg (norm_nonneg _) (abs_nonneg _);dsimp only;rw [mul_pow,← ENNReal.ofReal_pow hr,← ENNReal.ofReal_pow hg,← ENNReal.ofReal_mul (sq_nonneg _)]
 ·apply ae_restrict_of_forall_mem (measurableSet_physicalBinBase hV C measurableSet_Icc)
  intro z hz;exact hbound s T F hs h0 X V C z.1 z.2.1 z.2.2 P θ σ ⟨hz.2.1.1,hz.2.1.2.trans (hJ hz.1).2⟩ hP.le hθ hσ hq hd he
 ·have hmass:=F.physicalBin_weighted_occupation hs hT zX C hS hS0 hJ hR.le hD.le
  have hμ:pBM (fun t=>(zX t).2) C (Icc a b)=μ:=by
   unfold μ pBM V;rw [physicalBinBase_prefix zX C hJ]
  rw [hμ] at hmass
  have hne:ENNReal.ofReal (C.rmin^2*C.Dmin)≠0:=(ENNReal.ofReal_pos.mpr (by positivity)).ne'
  apply (ENNReal.le_div_iff_mul_le (Or.inl hne) (Or.inl ENNReal.ofReal_ne_top)).mpr;rw [mul_comm]
  convert hmass using 1
  congr 1;apply lintegral_congr_ae;apply ae_restrict_of_forall_mem (measurableSet_physicalBinBase hV C measurableSet_Icc);intro z hz;simp only [N,X,V,pBD,prefixCurve,prefixClamp_eq (hJ hz.1)]
 ·exact physicalBinMeasure_volume hV C measurableSet_Icc hφ hDmax
def coneReceiverJacobian (V:ℝ→Vec) (z:ConeCoordinate):ℝ:=(z.1-z.2.1)^2*(1-dot z.2.2.1 (velocity (V z.1)))
def coneFoot (X:ℝ→Vec) (z:ConeCoordinate):ℝ×Vec:=(z.2.1,X z.1-(z.1-z.2.1) • z.2.2.1)
lemma measurable_coneFoot {X:ℝ→Vec} (hX:Measurable X):Measurable (coneFoot X):=by
 exact (measurable_fst.comp measurable_snd).prodMk ((hX.comp measurable_fst).sub ((measurable_fst.sub (measurable_fst.comp measurable_snd)).smul (measurable_subtype_coe.comp (measurable_snd.comp measurable_snd))))
lemma measurable_coneReceiverJacobian {V:ℝ→Vec} (hV:Measurable V):Measurable (coneReceiverJacobian V):=by
 exact ((measurable_fst.sub (measurable_fst.comp measurable_snd)).pow_const 2).mul (measurable_const.sub (continuous_dot.measurable.comp ((measurable_subtype_coe.comp (measurable_snd.comp measurable_snd)).prodMk ((contDiff_velocity (k:=0)).continuous.measurable.comp (hV.comp measurable_fst)))))
lemma PhaseFlowOn.physicalBin_spatial_budget {s:Solution} {T a b:ℝ} (F:PhaseFlowOn s.E s.B T) (_hs:EnergyPrefix s T) (hT:0≤T) (zX:ReceiverCurve T) (C:ClosedConeBin) (k j:ℕ) (hJ:Icc a b⊆Icc 0 T) (hangle:∀D∈Icc C.Dmin C.Dmax,DyadicWindow k j (Real.sqrt (D/2))) {g:ℝ×Vec→ℝ≥0∞} (hg:Measurable g) :
    let X:=fun t=>(prefixCurve T zX t).1
    let V:=fun t=>(prefixCurve T zX t).2
    (∫⁻ z:ConeCoordinate,ENNReal.ofReal (coneReceiverJacobian V z)*g (coneFoot X z) ∂pBM V C (Icc a b)) ≤
    ∫⁻ σ in Icc (max 0 (a-C.rmax)) (min T (b-C.rmin)),∫⁻ y:Vec,
      (arrivalAngularSet F.flow zX T k j).indicator g (σ,y):=by
  classical
  let X:=fun t=>(prefixCurve T zX t).1
  let V:=fun t=>(prefixCurve T zX t).2
  let J':=Icc (max 0 (a-C.rmax)) (min T (b-C.rmin))
  let U:=arrivalAngularSet F.flow zX T k j
  let H:Set (ℝ×Vec):={p | p.1∈J'} ∩ U
  let G:=H.indicator g
  have hU:MeasurableSet U:=F.measurable_arrivalAngularSet zX k j;have hH:MeasurableSet H:=(measurableSet_Icc.preimage measurable_fst).inter hU;have hG:Measurable G:=hg.indicator hH
  have hα:Continuous (fun t=>prefixCurve T zX t):=(zX.continuous_prefixCurve hT)
  have hX:Measurable X:=hα.fst.measurable;have hV:Measurable V:=hα.snd.measurable
  let K:ConeCoordinate→ℝ≥0∞:=fun z=>ENNReal.ofReal (coneReceiverJacobian V z)*g (coneFoot X z)
  have hK:Measurable K:=(measurable_coneReceiverJacobian hV).ennreal_ofReal.mul
    (hg.comp (measurable_coneFoot hX))
  change (∫⁻z,K z ∂pBM V C (Icc a b))≤_;rw [physicalBin_integral_eq_triangle hV C measurableSet_Icc hJ hK,←lintegral_retarded_triangle_parameter sphereMeasure T (hK.indicator (measurableSet_physicalBinBase hV C measurableSet_Icc))]
  calc
    _ ≤ ∫⁻σ in Ioo (0:ℝ) T,∫⁻n : Sphere,∫⁻r in Ioo (0:ℝ) (T-σ), ENNReal.ofReal (r^2*(1-dot n.1 (velocity (zX (σ+r)).2)))*
          G (σ,(zX (σ+r)).1-r • n.1) ∂volume ∂sphereMeasure:=by
      apply setLIntegral_mono' measurableSet_Ioo;intro σ hσ;apply lintegral_mono;intro n;apply setLIntegral_mono' measurableSet_Ioo;intro r hr
      have ht:σ+r∈Icc 0 T:=⟨by linarith [hσ.1,hr.1],by linarith [hr.2]⟩
      by_cases hz:(σ+r,σ,n)∈physicalBinBase V C (Icc a b)
      · rw [indicator_of_mem hz]
        have hσJ:σ∈J':=by
          refine ⟨max_le hσ.1.le ?_,le_min hσ.2.le ?_⟩
          · linarith [hz.1.1,hz.2.2.1.2]
          · linarith [hz.1.2,hz.2.2.1.1]
        have hdom:=F.arrival_polar_mem zX hσ hr n;have htime:=F.arrival_polar_time zX hσ hr n;have hdir:=F.arrival_polar_direction zX hσ hr n
        have hmem:(σ,(zX (σ+r)).1-r • n.1)∈U:=by
          apply Or.inl;refine ⟨hdom,?_⟩
          rw [hdir,arrivalVelocity,htime];apply hangle
          simpa only [V,prefixCurve,prefixClamp_eq ht] using hz.2.2.2.2
        rw [show G (σ,(zX (σ+r)).1-r • n.1)=
          g (σ,(zX (σ+r)).1-r • n.1) from indicator_of_mem (show (σ,(zX (σ+r)).1-r • n.1)∈H from ⟨hσJ,hmem⟩) g]
        exact le_of_eq (by simp only [K,coneReceiverJacobian,coneFoot,X,V,prefixCurve,
          prefixClamp_eq ht,add_sub_cancel_left])
      · rw [indicator_of_notMem hz]
        exact zero_le
    _ = ∫⁻σ in Ioo (0:ℝ) T,∫⁻y in ball (zX T).1 (T-σ),G (σ,y) := by
      apply setLIntegral_congr_fun measurableSet_Ioo;intro σ hσ;exact (zX.receiver_polar_lintegral (Ioo_subset_Icc_self hσ) (hG.comp (measurable_const.prodMk measurable_id))).symm
    _ ≤ ∫⁻σ in Ioo (0:ℝ) T,∫⁻y : Vec,G (σ,y) := by
      apply lintegral_mono;intro σ;exact setLIntegral_le_lintegral _ _
    _ ≤ ∫⁻σ : ℝ,∫⁻y : Vec,G (σ,y) := setLIntegral_le_lintegral _ _
    _ = _ := by
      rw [←lintegral_indicator measurableSet_Icc];apply lintegral_congr;intro σ
      by_cases hσ:σ∈J'
      · rw [indicator_of_mem hσ]
        apply lintegral_congr;intro y;change G (σ,y)=U.indicator g (σ,y)
        by_cases hy:(σ,y)∈U
        · simp only [G,indicator_of_mem (show (σ,y)∈H from ⟨hσ,hy⟩),indicator_of_mem hy]
        · simp only [G,indicator_of_notMem (show (σ,y)∉H from fun h=>hy h.2),indicator_of_notMem hy]
      · rw [indicator_of_notMem hσ]
        apply lintegral_eq_zero_of_ae_eq_zero;apply ae_of_all;intro y
        exact indicator_of_notMem (show (σ,y)∉H from fun h=>hσ h.1) g
def pCM (s:Solution) (T:ℝ) (X:ℝ→Vec) (z:ConeCoordinate):ℝ:=‖prefixField s.B T (coneFoot X z)‖
lemma EnergyPrefix.measurable_prefixConeMagnetic {s:Solution} {T:ℝ}
  (hs:EnergyPrefix s T) (hT:0≤T) {X:ℝ→Vec} (hX:Measurable X) :
  Measurable (pCM s T X) :=
 ((continuous_prefixField hs.B_smooth.continuousOn hT).measurable.comp (measurable_coneFoot hX)).norm
lemma PhaseFlowOn.physicalBin_magneticField {s:Solution} {T a b I φ:ℝ} (F:PhaseFlowOn s.E s.B T) (hs:EnergyPrefix s T) (hT:0≤T) (zX:ReceiverCurve T) (C:ClosedConeBin) (k j:ℕ) (hJ:Icc a b⊆Icc 0 T) (hI:0<I) (hD:φ^2/2≤C.Dmin) (hangle:∀D∈Icc C.Dmin C.Dmax,DyadicWindow k j (Real.sqrt (D/2))) :
    let X:=fun t=>(prefixCurve T zX t).1
    let V:=fun t=>(prefixCurve T zX t).2
    (∫⁻z:ConeCoordinate,ENNReal.ofReal ((z.1-z.2.1)^2*φ^2*pCM s T X z^2) ∂pBM V C (Icc a b)) ≤
    ENNReal.ofReal (2*I)*mFB s F.flow zX T k
      (max 0 (a-C.rmax)) (min T (b-C.rmin)) I j:=by
  classical
  let X:=fun t=>(prefixCurve T zX t).1
  let V:=fun t=>(prefixCurve T zX t).2
  let J':=Icc (max 0 (a-C.rmax)) (min T (b-C.rmin))
  have hclip:J'⊆Icc 0 T:=fun _ h=>⟨(le_max_left _ _).trans h.1,h.2.trans (min_le_left _ _)⟩
  let g:ℝ×Vec→ℝ≥0∞:=fun p=>ENNReal.ofReal (‖prefixField s.B T p‖^2)
  have hg:Measurable g:=((continuous_prefixField hs.B_smooth.continuousOn hT).measurable.norm.pow_const 2).ennreal_ofReal;have ho:=F.physicalBin_spatial_budget hs hT zX C k j hJ hangle hg
  have hα:Continuous (fun t=>prefixCurve T zX t):=(zX.continuous_prefixCurve hT)
  have hsp:(∫⁻σ in J',∫⁻y:Vec,(arrivalAngularSet F.flow zX T k j).indicator g (σ,y))=
      ENNReal.ofReal I*mFB s F.flow zX T k
        (max 0 (a-C.rmax)) (min T (b-C.rmin)) I j:=by
    rw [mFB,←mul_assoc,ENNReal.mul_inv_cancel (ENNReal.ofReal_pos.mpr hI).ne' ENNReal.ofReal_ne_top,one_mul];apply setLIntegral_congr_fun measurableSet_Icc;intro σ hσ;apply lintegral_congr;intro y
    by_cases hy:(σ,y)∈arrivalAngularSet F.flow zX T k j
    · simp only [indicator_of_mem hy,g,prefixField,prefixClamp_eq (hclip hσ)]
    · simp only [indicator_of_notMem hy]
  change (∫⁻z:ConeCoordinate,ENNReal.ofReal ((z.1-z.2.1)^2*φ^2*pCM s T X z^2) ∂pBM V C (Icc a b))≤_
  calc
    _ ≤ ∫⁻z : ConeCoordinate,(2:ℝ≥0∞)*(ENNReal.ofReal (coneReceiverJacobian V z)*g (coneFoot X z))
        ∂pBM V C (Icc a b):=by
      apply lintegral_mono_ae
      filter_upwards [ae_restrict_mem (measurableSet_physicalBinBase hα.snd.measurable C measurableSet_Icc)] with z hz
      have hDz:φ^2≤2*(1-dot z.2.2.1 (velocity (V z.1))):=by
        linarith [hD.trans hz.2.2.2.2.1]
      have hpos:0≤coneReceiverJacobian V z:=mul_nonneg (sq_nonneg _) (cone_denom_pos _ _ (sphere_norm _)).le;rw [←ENNReal.ofReal_mul hpos]
      calc
        _ ≤ ENNReal.ofReal (2*(coneReceiverJacobian V z*‖prefixField s.B T (coneFoot X z)‖^2)) := by
          apply ENNReal.ofReal_le_ofReal;change (z.1-z.2.1)^2*φ^2*pCM s T X z^2≤ 2*((z.1-z.2.1)^2*(1-dot z.2.2.1 (velocity (V z.1)))*pCM s T X z^2);nlinarith [mul_le_mul_of_nonneg_left hDz (mul_nonneg (sq_nonneg (z.1-z.2.1)) (sq_nonneg (pCM s T X z)))]
        _ = _ := by rw [ENNReal.ofReal_mul (by norm_num : (0:ℝ)≤2)]; norm_num
    _ = (2:ℝ≥0∞)*(∫⁻z : ConeCoordinate,ENNReal.ofReal (coneReceiverJacobian V z)*g (coneFoot X z)
        ∂pBM V C (Icc a b)):=lintegral_const_mul' _ _ (by norm_num)
    _ ≤ (2:ℝ≥0∞)*(ENNReal.ofReal I*mFB s F.flow zX T k (max 0 (a-C.rmax)) (min T (b-C.rmin)) I j) := mul_le_mul' le_rfl (ho.trans_eq hsp)
    _ = _ := by rw [ENNReal.ofReal_mul (by norm_num : (0:ℝ)≤2)]; norm_num; ring
lemma Admissible.uniform_actual_magnetic_Cauchy {d:Datum} (hd₀:Admissible d):∃ C₀:ℝ,0≤C₀ ∧ ∀ (s:Solution) (T:ℝ) (F:PhaseFlowOn s.E s.B T),EnergyPrefix s T → 0≤T → (∀ z,s.f (0,z)=d.f₀ z) → ∀ (zX:ReceiverCurve T) (C:ClosedConeBin) (S:Set Phase) (a b I P θ φ σ:ℝ) (k j:ℕ),IsCompact S → tsupport (fun z=>s.f (0,z))⊆S → Icc a b⊆Icc 0 T → 0<I → 0<P → 0≤θ → 0≤φ → 0≤σ → 0<C.rmin → 0<C.Dmin → φ^2/2≤C.Dmin → C.qmax≤P → C.dmax≤8*θ^2 → C.Dmax≤8*φ^2 → C.emax≤8*σ^2 → (∀ D∈Icc C.Dmin C.Dmax,DyadicWindow k j (Real.sqrt (D/2))) →
   let X:ℝ → Vec:=fun t=>(prefixCurve T zX t).1
   let V:ℝ → Vec:=fun t=>(prefixCurve T zX t).2
   let N:ConeCoordinate → ℝ≥0∞:=fun z=>pBD s X V C z.1 z.2.1 z.2.2
   let D:=ENNReal.ofReal (128*C₀*P^3*(min θ σ)^2)
   let M:=coneOccupation F.flow zX T s.f
    (closedBinEulerian F.flow zX T C S a b (max 0 (a-C.rmax)) (min T (b-C.rmin)))/ENNReal.ofReal (C.rmin^2*C.Dmin)
   (∫⁻ z:ConeCoordinate,ENNReal.ofReal (z.1-z.2.1)*ENNReal.ofReal φ*ENNReal.ofReal (pCM s T X z)*N z ∂pBM V C (Icc a b)) ≤
   (ENNReal.ofReal (2*I)*mFB s F.flow zX T k (max 0 (a-C.rmax)) (min T (b-C.rmin)) I j)^(1/2:ℝ)*(min (D^2*(volume (Icc a b)*ENNReal.ofReal (C.rmax-C.rmin)*ENNReal.ofReal (384*φ^2)))
     (D*M))^(1/2:ℝ):=by
 obtain ⟨C₀,hC₀,hbound⟩:=hd₀.uniform_physicalBinDensity_constant;refine ⟨C₀,hC₀,?_⟩
 intro s T F hs hT h0 zX C S a b I P θ φ σ k j hS hS0 hJ hI hP hθ hφ hσ hR hD hDlow hq hd hDmax he hangle;dsimp only
 let X:ℝ → Vec:=fun t=>(prefixCurve T zX t).1
 let V:ℝ → Vec:=fun t=>(prefixCurve T zX t).2
 let N:ConeCoordinate → ℝ≥0∞:=fun z=>pBD s X V C z.1 z.2.1 z.2.2
 let μ:=pBM V C (Icc a b)
 have hα:Continuous (fun t=>prefixCurve T zX t):=(zX.continuous_prefixCurve hT)
 have hX:Measurable X:=hα.fst.measurable;have hV:Measurable V:=hα.snd.measurable;have hN:AEMeasurable N μ:=physicalBinDensity_aemeasurable hs hT hX hV C measurableSet_Icc hJ;have hG:=hs.measurable_prefixConeMagnetic hT hX
 have hW:AEMeasurable (fun z:ConeCoordinate=>ENNReal.ofReal (z.1-z.2.1)*ENNReal.ofReal φ*
   ENNReal.ofReal (pCM s T X z)) μ :=
  ((measurable_fst.sub (measurable_fst.comp measurable_snd)).ennreal_ofReal.mul_const (ENNReal.ofReal φ) |>.mul hG.ennreal_ofReal).aemeasurable
 apply lintegral_product_bound_two μ hW hN
 ·have hfield:=F.physicalBin_magneticField hs hT zX C k j hJ hI hDlow hangle
  apply le_trans _ hfield;apply le_of_eq;apply lintegral_congr_ae;apply ae_restrict_of_forall_mem (measurableSet_physicalBinBase hV C measurableSet_Icc);intro z hz;have hr:0≤z.1-z.2.1:=sub_nonneg.mpr hz.2.1.2;have hg:0≤pCM s T X z:=norm_nonneg _;dsimp only;rw [mul_pow,mul_pow,←ENNReal.ofReal_pow hr,←ENNReal.ofReal_pow hφ,←ENNReal.ofReal_pow hg,←ENNReal.ofReal_mul (sq_nonneg _),←ENNReal.ofReal_mul (mul_nonneg (sq_nonneg _) (sq_nonneg _))]
 ·apply ae_restrict_of_forall_mem (measurableSet_physicalBinBase hV C measurableSet_Icc)
  intro z hz;exact hbound s T F hs h0 X V C z.1 z.2.1 z.2.2 P θ σ ⟨hz.2.1.1,hz.2.1.2.trans (hJ hz.1).2⟩ hP.le hθ hσ hq hd he
 ·have hmass:=F.physicalBin_weighted_occupation hs hT zX C hS hS0 hJ hR.le hD.le
  have hμ:pBM (fun t=>(zX t).2) C (Icc a b)=μ:=by
   unfold μ pBM V;rw [physicalBinBase_prefix zX C hJ]
  rw [hμ] at hmass
  have hne:ENNReal.ofReal (C.rmin^2*C.Dmin)≠0:=(ENNReal.ofReal_pos.mpr (by positivity)).ne'
  apply (ENNReal.le_div_iff_mul_le (Or.inl hne) (Or.inl ENNReal.ofReal_ne_top)).mpr;rw [mul_comm]
  convert hmass using 1
  congr 1;apply lintegral_congr_ae;apply ae_restrict_of_forall_mem (measurableSet_physicalBinBase hV C measurableSet_Icc);intro z hz;simp only [N,X,V,pBD,prefixCurve,prefixClamp_eq (hJ hz.1)]
 ·exact physicalBinMeasure_volume hV C measurableSet_Icc hφ hDmax
lemma magneticFieldBudget_mono (s:Solution) (α:Phase→ℝ→Phase) (zX:ℝ → Phase) (T:ℝ) (k j:ℕ) (I:ℝ) {a b lo hi:ℝ} (hsub:Icc a b⊆Icc lo hi):mFB s α zX T k a b I j ≤ mFB s α zX T k lo hi I j:=by
 exact mul_le_mul' le_rfl (lintegral_mono_set hsub)
lemma radial_source_interval_common {T a b R:ℝ} {C:ClosedConeBin} (hmin:0≤C.rmin) (hmax:C.rmax≤R):Icc (max 0 (a-C.rmax)) (min T (b-C.rmin))⊆Icc (max 0 (a-R)) (min T b):=by
 intro σ hσ;constructor
 ·exact (max_le_max le_rfl (sub_le_sub_left hmax a)).trans hσ.1
 ·exact hσ.2.trans (min_le_min le_rfl (by linarith))
lemma EnergyPrefix.shared_magneticFieldBudget {s:Solution} {T a b I c:ℝ} (hs:EnergyPrefix s T) (α:Phase→ℝ→Phase) (zX:ReceiverCurve T) (k:ℕ) (hI:0<I) (hc:0≤c) (hlen:b-a≤I):(∑' j:ℕ,mFB s α zX T k (max 0 (a-c*I)) (min T b) I j)≤ (2*(4*k+1):ℕ)*ENNReal.ofReal (1+c)*ENNReal.ofReal (2*s.E_cap):=by
 apply hs.magneticFieldBudget_uniform α zX k (fun _ h=>⟨(le_max_left _ _).trans h.1,h.2.trans (min_le_left _ _)⟩)
  hI (by positivity)
 have hhi:min T b≤b:=min_le_right _ _;have hlo:a-c*I ≤ max 0 (a-c*I):=le_max_right _ _;nlinarith
lemma product_le_min_scale {P p w:ℝ} (hp:0≤p) (hw:0≤w) (hpP:p≤P) (hwP:w≤P):w*p≤P*min p w:=by
  rcases le_total p w with h|h
  · rw [min_eq_left h]
    exact mul_le_mul_of_nonneg_right hwP hp
  · rw [min_eq_right h]
    calc w*p≤w*P := mul_le_mul_of_nonneg_left hpP hw
         _ = P*w := by ring
lemma sqrt_baseline_clipped_length {I lam:ℝ} (hI:0 < I) (hlam:0 < lam):Real.sqrt (1+I/min I (lam/2))  ≤  2*(1+Real.sqrt (I/lam)):=by
 have hlen:0 < min I (lam/2):=lt_min hI (by positivity)
 have hq:0 ≤ I/lam:=by positivity
 have hR:0 ≤ Real.sqrt (I/lam):=Real.sqrt_nonneg _;have hRsq:=Real.sq_sqrt hq
 have hdiv:I/min I (lam/2)  ≤  1+2*(I/lam):=by
  rcases le_total I (lam/2) with h|h
  ·rw [min_eq_left h,div_self hI.ne']
   linarith
  ·rw [min_eq_right h]
   have he:I/(lam/2)=2*(I/lam):=by ring
   rw [he];linarith
 apply Real.sqrt_le_iff.mpr
 refine ⟨by positivity,?_⟩
 nlinarith
lemma stability_massScale_identity (P C M A p w φ:ℝ):(C*(P/(min p w/128))*(M/φ+Real.sqrt (A*Real.log (2+P)/φ)))⁻¹^2=stabilityLength P (128*C) M A p w φ:=by
 unfold stabilityLength stabilityRate;congr 2;ring
def dyadicBalanceConstant (α β:ℝ):ℝ:=(1-((2:ℝ)^α)⁻¹)⁻¹+2^β/(1-((2:ℝ)^β)⁻¹)
lemma dyadicBalanceConstant_pos {α β:ℝ} (hα:0<α) (hβ:0<β):0<dyadicBalanceConstant α β:=by
 have ha:0<1-((2:ℝ)^α)⁻¹:=sub_pos.mpr
  (inv_lt_one_of_one_lt₀ (Real.one_lt_rpow (by norm_num:(1:ℝ)<2) hα))
 have hb:0<1-((2:ℝ)^β)⁻¹:=sub_pos.mpr
  (inv_lt_one_of_one_lt₀ (Real.one_lt_rpow (by norm_num:(1:ℝ)<2) hβ))
 unfold dyadicBalanceConstant;positivity
lemma relative_closed_bin_hit_geometry {α:Phase → ℝ → Phase} {zX:ℝ → Phase} {z:Phase} {B:ClosedConeBin} {t r φ σ:ℝ} (hbin:InClosedConeBin α zX B t r z) (hr:0 < B.rmin) (hφ:0 < φ) (hσ:0 < σ) (hDhi:B.Dmax ≤ 8*φ^2) (helo:σ^2/2 ≤ B.emin) (hehi:B.emax ≤ 8*σ^2) (hq:4 ≤ σ*B.qmin) (hw:4 ≤ σ*B.wmin):∃ n:Vec,‖n‖=1 ∧ (zX t).1-(α z r).1=(t-r) • n ∧ ‖velocity (zX t).2-n‖ ≤ 4*φ ∧ σ/2 ≤ ‖velocity (α z r).2-velocity (zX t).2‖ ∧ ‖velocity (α z r).2-velocity (zX t).2‖ ≤ 4*σ:=by
 have hR:0 < t-r:=hr.trans_le hbin.2.1.1;have hb:=(inClosedConeBin_iff hR).mp hbin
 let n:Vec:=(t-r)⁻¹ • ((zX t).1-(α z r).1)
 have hn:‖n‖=1:=by
  dsimp only [n];rw [norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hR),← hb.1,inv_mul_cancel₀ hR.ne']
 have hgeom:(zX t).1-(α z r).1=(t-r) • n:=by
  dsimp only [n];rw [smul_smul,mul_inv_cancel₀ hR.ne',one_smul]
 have hhi:1-dot n (velocity (zX t).2) ≤ 8*φ^2:=hb.2.2.2.2.2.1.2.trans hDhi
 have hinv (z':Phase) (qlo:ℝ) (hlo:qlo ≤ q z'.2)
   (hsmall:4 ≤ σ*qlo):(q z'.2)⁻¹ ≤ σ/4:=by
  rw [inv_le_iff_one_le_mul₀ (q_pos _)];have hh:=mul_le_mul_of_nonneg_left hlo hσ.le;nlinarith
 have hsource:=hinv (α z r) B.qmin hb.2.2.1.1 hq;have hreceiver:=hinv (zX t) B.wmin hb.2.2.2.1.1 hw
 have hlower:=actual_relative_separation hσ.le hsource hreceiver
  (helo.trans hb.2.2.2.2.2.2.1)
 have hupper:‖velocity (α z r).2-velocity (zX t).2‖ ≤ 4*σ:=by
  have hid:=relative_angle_identity (α z r).2 (zX t).2;have hh:=hb.2.2.2.2.2.2.2.trans hehi;nlinarith [sq_nonneg ((q (α z r).2)⁻¹),sq_nonneg ((q (zX t).2)⁻¹),norm_nonneg (velocity (α z r).2-velocity (zX t).2)]
 have hrec:‖velocity (zX t).2-n‖ ≤ 4*φ:=by
  rw [norm_sub_rev];have hid:=cone_angle_identity (zX t).2 n hn;nlinarith [sq_nonneg ((q (zX t).2)⁻¹),norm_nonneg (n-velocity (zX t).2)]
 exact ⟨n,hn,hgeom,hrec,hlower,hupper⟩
lemma PhaseFlowOn.relative_closed_bin_cell_data {s:Solution} {T M A P L lo hi a b c d massScale φ σ C p:ℝ} (F:PhaseFlowOn s.E s.B T) (zX:ReceiverCurve T) (B:ClosedConeBin) {S:Set Phase} (hlo0:0 ≤ lo) (hhiT:hi ≤ T) (hJ:Icc a b ⊆ Icc lo hi) (hC:Icc c d ⊆ Icc lo hi) (hM:0 < M) (hA:0 ≤ A) (hP:0 < P) (hL:0 ≤ L) (hm:0 < massScale) (hφ:0 < φ) (hσ:0 < σ) (hσ1:σ ≤ 1) (hconst:128 ≤ C) (hlen:hi-lo ≤ (C*(P/massScale)*(M/σ+Real.sqrt (A*L/σ)))⁻¹^2) (hqmin:p/128 ≤ B.qmin) (hqmax:B.qmax ≤ p/32) (hmq:massScale ≤ B.qmin) (hmw:massScale ≤ B.wmin) (hr:0 < B.rmin) (hDhi:B.Dmax ≤ 8*φ^2) (helo:σ^2/2 ≤ B.emin) (hehi:B.emax ≤ 8*σ^2) (hq:4 ≤ σ*B.qmin) (hw:4 ≤ σ*B.wmin) (HX:IncrementBootstrap (fun t=>(zX t).2) T M A P L) (HZ:∀ z∈S,IncrementBootstrap (fun t=>(F.flow z t).2) T M A P L):∀ z,(closedBinHits F.flow zX B S a b c d z).Nonempty → volume (closedBinHits F.flow zX B S a b c d z) ≤ ENNReal.ofReal (40*B.rmax*(1+φ/σ)) ∧ ∀ t∈Icc c d,p/256 ≤ q (F.flow z t).2 ∧ q (F.flow z t).2 ≤ p/16 ∧ σ/4 ≤ ‖velocity (F.flow z t).2-velocity (zX t).2‖ ∧ ‖velocity (F.flow z t).2-velocity (zX t).2‖ ≤ 5*σ:=by
  let U:=Icc lo hi
  have hUT:U ⊆ Icc 0 T:=Icc_subset_Icc hlo0 hhiT;have hCT:Icc c d ⊆ Icc 0 T:=hC.trans hUT
  have hstable (z:Phase) (H:IncrementBootstrap (fun t=>(F.flow z t).2) T M A P L)
      (r:ℝ) (hr:r∈U) (hqm:massScale ≤ q (F.flow z r).2) :=
    H.velocity_stability_scale hlo0 hhiT hr ((F.continuousOn_time z).snd.mono hUT) hM hA hP hL hm hσ hσ1 hconst hqm hlen
  intro z hz;obtain ⟨r₀,hzS,hr₀,t₀,ht₀,hbin₀⟩:=hz;have hsource:=hstable z (HZ z hzS) r₀ (hC hr₀) (hmq.trans hbin₀.2.2.1.1);have hreceiver:=HX.velocity_stability_scale hlo0 hhiT (hJ ht₀) (zX.cont.snd.mono hUT) hM hA hP hL hm hσ hσ1 hconst (hmw.trans hbin₀.2.2.2.1.1) hlen;obtain ⟨n₀,_,_,_,hsep₀,hupper₀⟩:=relative_closed_bin_hit_geometry hbin₀ hr hφ hσ hDhi helo hehi hq hw
  have href (t:ℝ) (ht:t∈U) :
      ‖velocity (F.flow z t).2-velocity (zX t).2-
        (velocity (F.flow z r₀).2-velocity (zX t₀).2)‖ ≤ σ/16:=by
    have hh:=relative_ref_triangle (hsource t ht).2.1 (hreceiver t ht).2.1;linarith
  constructor
  · have hsep (r:ℝ) (hrH:r∈closedBinHits F.flow zX B S a b c d z) :
        ‖(F.flow z r).1-(zX r).1‖ ≤ 5*B.rmax*(φ+σ):=by
      obtain ⟨_,hrC,t,htJ,hbin⟩:=hrH;obtain ⟨n,_,hgeom,hangle,_,_⟩:=relative_closed_bin_hit_geometry hbin hr hφ hσ hDhi helo hehi hq hw
      have hrt:r ≤ t:=by linarith [hbin.2.1.1]
      have hsub:Icc r t ⊆ U:=Icc_subset_Icc (hC hrC).1 (hJ htJ).2
      have hh:=retarded_same_time_separation hrt
        (fun u hu=>((zX.ode u (hUT (hsub hu))).mono (hsub.trans hUT)))
        (fun u hu=>velocity_ref_triangle (hreceiver u (hsub hu)).2.1
          (hreceiver t (hJ htJ)).2.1 hangle) hgeom
      have hrad:0 ≤ B.rmax:=(sub_nonneg.mpr hrt).trans hbin.2.1.2
      calc
        _ ≤ (4*φ+2*(σ/32))*(t-r) := hh
        _ ≤ (5*(φ+σ))*B.rmax := mul_le_mul (by linarith) hbin.2.1.2
          (sub_nonneg.mpr hrt) (by positivity)
        _ = _ := by ring
    have hh:=stable_cell_duration (convex_Icc c d)
      (show closedBinHits F.flow zX B S a b c d z ⊆ Icc c d from fun _ h=>h.2.1)
      (half_pos hσ) hsep₀ (zX.cont.fst.mono hCT)
      ((F.continuousOn_time z).fst.mono hCT)
      (fun r hr=>((zX.ode r (hCT (interior_subset hr))).mono hCT).hasDerivAt (mem_interior_iff_mem_nhds.mp hr))
      (fun r hr=>((F.ode z r (hCT (interior_subset hr))).mono hCT).hasDerivAt
        (mem_interior_iff_mem_nhds.mp hr) |>.fst)
      (fun r hr=>(href r (hC (interior_subset hr))).trans (by linarith)) hsep
    convert hh using 1
    congr 1;field_simp;ring
  · intro t ht
    have hq:=(hsource t (hC ht)).2.2;have hqlo:=hqmin.trans hbin₀.2.2.1.1;have hqhi:=hbin₀.2.2.1.2.trans hqmax
    refine ⟨by linarith,by linarith,?_,?_⟩
    · have hn:=norm_sub_norm_le
        (velocity (F.flow z r₀).2-velocity (zX t₀).2)
        (velocity (F.flow z t).2-velocity (zX t).2)
      have hh:‖(velocity (F.flow z r₀).2-velocity (zX t₀).2)-
          (velocity (F.flow z t).2-velocity (zX t).2)‖ ≤ σ/16:=by
        rw [norm_sub_rev];exact href t (hC ht)
      linarith
    · have hn:=norm_sub_norm_le
        (velocity (F.flow z t).2-velocity (zX t).2)
        (velocity (F.flow z r₀).2-velocity (zX t₀).2)
      linarith [href t (hC ht)]
lemma PhaseFlowOn.relative_closed_bin_cell_crude {s:Solution} {T M A P L lo hi a b c d massScale φ σ C p:ℝ} (F:PhaseFlowOn s.E s.B T) (hs:EnergyPrefix s T) (t₀:ℝ) (ht₀:t₀∈Icc c d) (zX:ReceiverCurve T) (B:ClosedConeBin) {S:Set Phase} (hlo0:0 ≤ lo) (hhiT:hi ≤ T) (hJ:Icc a b ⊆ Icc lo hi) (hC:Icc c d ⊆ Icc lo hi) (hM:0 < M) (hA:0 ≤ A) (hP:0 < P) (hL:0 ≤ L) (hm:0 < massScale) (hφ:0 < φ) (hσ:0 < σ) (hσ1:σ ≤ 1) (hconst:128 ≤ C) (hlen:hi-lo ≤ (C*(P/massScale)*(M/σ+Real.sqrt (A*L/σ)))⁻¹^2) (hqmin:p/128 ≤ B.qmin) (hqmax:B.qmax ≤ p/32) (hmq:massScale ≤ B.qmin) (hmw:massScale ≤ B.wmin) (hr:0 < B.rmin) (hDhi:B.Dmax ≤ 8*φ^2) (helo:σ^2/2 ≤ B.emin) (hehi:B.emax ≤ 8*σ^2) (hq:4 ≤ σ*B.qmin) (hw:4 ≤ σ*B.wmin) (HX:IncrementBootstrap (fun t=>(zX t).2) T M A P L) (HZ:∀ z∈S,IncrementBootstrap (fun t=>(F.flow z t).2) T M A P L):ENNReal.ofReal (p/256)*labelOccupation (fun z=>s.f (0,z)) (closedBinHits F.flow zX B S a b c d) ≤ ENNReal.ofReal (40*B.rmax*(1+φ/σ))*ENNReal.ofReal s.E_cap:=by
 have hdata:=F.relative_closed_bin_cell_data zX B hlo0 hhiT hJ hC hM hA hP hL
  hm hφ hσ hσ1 hconst hlen hqmin hqmax hmq hmw hr hDhi helo hehi hq hw HX HZ
 apply F.label_occupation_cell_bound hs ((hC.trans (Icc_subset_Icc hlo0 hhiT)) ht₀)
 ·intro z
  by_cases hz:(closedBinHits F.flow zX B S a b c d z).Nonempty
  ·exact (hdata z hz).1
  ·simp only [not_nonempty_iff_eq_empty.mp hz,measure_empty,zero_le]
 ·exact fun z hz=>((hdata z hz).2 t₀ ht₀).1
lemma selectedSourceCells_card {T len a b r:ℝ} (hlen:0<len) (hab:a≤b) (hr:0≤r):((selectedSourceCells T len a b r).card:ℝ)≤2+(b-a+r)/len:=by
  classical
  let N:=selectedSourceCells T len a b r
  by_cases hN:N.Nonempty
  · let lo:=N.min' hN
    let hi:=N.max' hN
    have hlo:lo∈N:=Finset.min'_mem _ _;have hhi:hi∈N:=Finset.max'_mem _ _;have hlh:lo≤hi:=Finset.min'_le _ _ hhi
    have hsub:N⊆Finset.Icc lo hi:=by
      intro i hiN;exact Finset.mem_Icc.mpr ⟨Finset.min'_le _ _ hiN,Finset.le_max' _ _ hiN⟩
    have hc:N.card≤hi+1-lo:=by
      simpa only [Nat.card_Icc] using Finset.card_le_card hsub
    have hc':(N.card:ℝ)≤(hi:ℝ)+1-(lo:ℝ):=by
      have hh:(N.card:ℝ)≤((hi+1-lo:ℕ):ℝ):=Nat.cast_le.mpr hc
      simpa only [Nat.cast_sub (by omega:lo≤hi+1),Nat.cast_add,Nat.cast_one] using hh
    have hu:(hi:ℝ)*len≤b:=(Finset.mem_filter.mp hhi).2.1
    have hl:a-r≤((lo:ℝ)+1)*len:=by
      have hh:=(Finset.mem_filter.mp hlo).2.2
      exact hh.trans (by simpa only [sourceCellHi,Nat.cast_add,Nat.cast_one] using
        (min_le_right T (((lo+1:ℕ):ℝ)*len)))
    apply (mul_le_mul_iff_left₀ hlen).mp
    have he:(2+(b-a+r)/len)*len=2*len+(b-a+r):=by field_simp
    rw [he];nlinarith [mul_le_mul_of_nonneg_right hc' hlen.le]
  · have hz:N=∅:=Finset.not_nonempty_iff_eq_empty.mp hN
    change (N.card:ℝ)≤_;rw [hz,Finset.card_empty,Nat.cast_zero]
    have:0≤(b-a+r)/len:=div_nonneg (by linarith) hlen.le
    linarith
lemma PhaseFlowOn.relative_closed_bin_stable {s:Solution} {T M A P L a b massScale φ σ C p len:ℝ} (F:PhaseFlowOn s.E s.B T) (hs:EnergyPrefix s T) (hT:0≤T) (zX:ReceiverCurve T) (B:ClosedConeBin) {S:Set Phase} (hS:IsCompact S) (ha:0≤a) (hb:b≤T) (hab:a≤b) (hlen:0<len) (hM:0<M) (hA:0≤A) (hP:0<P) (hL:0≤L) (hm:0 < massScale) (hφ:0<φ) (hσ:0<σ) (hσ1:σ≤1) (hconst:128≤C) (hstable:2*len≤(C*(P/massScale)*(M/σ+Real.sqrt (A*L/σ)))⁻¹^2) (hqmin:p/128≤B.qmin) (hqmax:B.qmax≤p/32) (hmq:massScale≤B.qmin) (hmw:massScale≤B.wmin) (hr:0<B.rmin) (hrmax:0≤B.rmax) (hrad:B.rmax≤len) (hDhi:B.Dmax≤8*φ^2) (helo:σ^2/2≤B.emin) (hehi:B.emax≤8*σ^2) (hq:4≤σ*B.qmin) (hw:4≤σ*B.wmin) (HX:IncrementBootstrap (fun t=>(zX t).2) T M A P L) (HZ:∀z∈S,IncrementBootstrap (fun t=>(F.flow z t).2) T M A P L):ENNReal.ofReal (p/256)*labelOccupation (fun z=>s.f (0,z)) (closedBinHits F.flow zX B S a b 0 T)≤ ENNReal.ofReal (40*B.rmax*(1+φ/σ))*ENNReal.ofReal ((2+(b-a+B.rmax)/len)*s.E_cap):=by
  classical
  let l:=sourceCellLo len
  let u:=sourceCellHi T len
  let w:=fun i=>min T (u i+B.rmax)
  let N:=selectedSourceCells T len a b B.rmax
  let E:=s.E_cap
  let D:=40*B.rmax*(1+φ/σ)
  let O:=fun i=>labelOccupation (fun z=>s.f (0,z))
    (closedBinHits F.flow zX B S a b (l i) (u i))
  have hE:0≤E:=hs.energy_nonneg
  have hD:0≤D:=by dsimp [D];positivity
  have hgrid (i:ℕ) (hi:i∈N) :
      0≤l i ∧ l i≤u i ∧ u i≤T ∧ u i-l i≤len :=
    selectedSourceCells_subset_prefix hT hlen hi
  have hJC (i:ℕ):Icc (max a (l i)) (min b (u i+B.rmax))⊆Icc (l i) (w i):=by
    intro t ht;exact ⟨(le_max_right _ _).trans ht.1,le_min ((ht.2.trans (min_le_left _ _)).trans hb) (ht.2.trans (min_le_right _ _))⟩
  have hCC (i:ℕ) (hi:i∈N):Icc (l i) (u i)⊆Icc (l i) (w i):=by
    intro t ht
    exact ⟨ht.1,le_min (ht.2.trans (hgrid i hi).2.2.1) (by linarith [ht.2])⟩
  have hST (i:ℕ) (hi:i∈N) :
      w i-l i≤(C*(P/massScale)*(M/σ+Real.sqrt (A*L/σ)))⁻¹^2:=by
    have hg:=(hgrid i hi).2.2.2;have hw':w i≤u i+B.rmax:=min_le_right _ _;linarith
  have hsum:labelOccupation (fun z=>s.f (0,z)) (closedBinHits F.flow zX B S a b 0 T)≤
      ∑i∈N,O i:=by
    rw [closedBinHits_clip_source];apply F.closedBinHits_occupation_le_sum hs hT zX B hS N l u (Icc_subset_Icc ha hb)
    · intro i hi
      exact Icc_subset_Icc (hgrid i hi).1 (hgrid i hi).2.2.1
    · exact selectedSourceCells_cover hlen
  have hpay (i:ℕ) (hi:i∈N):ENNReal.ofReal (p/256)*O i≤ENNReal.ofReal D*ENNReal.ofReal E:=by
    dsimp only [O];rw [closedBinHits_clip_receiver];exact F.relative_closed_bin_cell_crude hs (l i) (left_mem_Icc.mpr (hgrid i hi).2.1) zX B (hgrid i hi).1 (min_le_left _ _) (hJC i) (hCC i hi) hM hA hP hL hm hφ hσ hσ1 hconst (hST i hi) hqmin hqmax hmq hmw hr hDhi helo hehi hq hw HX HZ
  have hcount:(N.card:ℝ≥0∞)≤ENNReal.ofReal (2+(b-a+B.rmax)/len):=by
    rw [←ENNReal.ofReal_natCast];exact ENNReal.ofReal_le_ofReal (selectedSourceCells_card hlen hab hrmax)
  calc
    _ ≤ ENNReal.ofReal (p/256)*(∑i∈N,O i) := mul_le_mul' le_rfl hsum
    _ = ∑i∈N,ENNReal.ofReal (p/256)*O i := Finset.mul_sum _ _ _
    _ ≤ ∑i∈N,ENNReal.ofReal D*ENNReal.ofReal E := Finset.sum_le_sum hpay
    _ = (N.card:ℝ≥0∞)*(ENNReal.ofReal D*ENNReal.ofReal E) := by simp
    _ ≤ ENNReal.ofReal (2+(b-a+B.rmax)/len)*(ENNReal.ofReal D*ENNReal.ofReal E) := mul_le_mul' hcount le_rfl
    _ = _ := by
      rw [ENNReal.ofReal_mul (by positivity:0≤2+(b-a+B.rmax)/len)]
      dsimp only [D,E]
      ac_rfl
lemma PhaseFlowOn.relative_closedEulerian_stable {s:Solution} {T M A P L a b massScale φ σ C p len:ℝ} (F:PhaseFlowOn s.E s.B T) (hs:EnergyPrefix s T) (hT:0≤T) (zX:ReceiverCurve T) (B:ClosedConeBin) {S:Set Phase} (hS:IsCompact S) (ha:0≤a) (hb:b≤T) (hab:a≤b) (hp:0<p) (hlen:0<len) (hM:0<M) (hA:0≤A) (hP:0<P) (hL:0≤L) (hm:0 < massScale) (hφ:0<φ) (hσ:0<σ) (hσ1:σ≤1) (hconst:128≤C) (hstable:2*len≤(C*(P/massScale)*(M/σ+Real.sqrt (A*L/σ)))⁻¹^2) (hqmin:p/128≤B.qmin) (hqmax:B.qmax≤p/32) (hmq:massScale≤B.qmin) (hmw:massScale≤B.wmin) (hr:0<B.rmin) (hrmax:0≤B.rmax) (hrad:B.rmax≤len) (hDhi:B.Dmax≤8*φ^2) (helo:σ^2/2≤B.emin) (hehi:B.emax≤8*σ^2) (hq:4≤σ*B.qmin) (hw:4≤σ*B.wmin) (HX:IncrementBootstrap (fun t=>(zX t).2) T M A P L) (HZ:∀z∈S,IncrementBootstrap (fun t=>(F.flow z t).2) T M A P L):coneOccupation F.flow zX T s.f (closedBinEulerian F.flow zX T B S a b (max 0 (a-B.rmax)) (min T (b-B.rmin)))≤ ENNReal.ofReal (40*B.rmax*(1+φ/σ))/ENNReal.ofReal (p/256)*ENNReal.ofReal ((2+(b-a+B.rmax)/len)*s.E_cap):=by
  have ho:=F.relative_closed_bin_stable hs hT zX B hS ha hb hab hlen hM hA hP hL
    hm hφ hσ hσ1 hconst hstable hqmin hqmax hmq hmw hr hrmax hrad hDhi helo hehi hq hw HX HZ
  have hbnd:=mul_le_mul' (le_refl ((ENNReal.ofReal (p/256))⁻¹)) ho
  rw [←mul_assoc,ENNReal.inv_mul_cancel (ENNReal.ofReal_pos.mpr (by positivity:0<p/256)).ne'
    ENNReal.ofReal_ne_top,one_mul] at hbnd
  have he:=F.closedBinEulerian_occupation_le (c:=max 0 (a-B.rmax)) (d:=min T (b-B.rmin))
    hs hT zX B hS (Icc_subset_Icc ha hb)
    (Icc_subset_Icc (le_max_left _ _) (min_le_left _ _))
  refine he.trans ((show labelOccupation (fun z=>s.f (0,z))
      (closedBinHits F.flow zX B S a b (max 0 (a-B.rmax)) (min T (b-B.rmin))) ≤
      labelOccupation (fun z=>s.f (0,z)) (closedBinHits F.flow zX B S a b 0 T) from ?_).trans ?_)
  · unfold labelOccupation
    apply lintegral_mono;intro z;apply mul_le_mul' le_rfl;apply measure_mono
    rintro u ⟨hz,hu,t,ht,hbin⟩
    exact ⟨hz,⟨(le_max_left _ _).trans hu.1,hu.2.trans (min_le_left _ _)⟩,t,ht,hbin⟩
  · exact hbnd.trans_eq (by simp only [div_eq_mul_inv];ac_rfl)
lemma PhaseFlowOn.relative_closedEulerian_baseline {s:Solution} {T M A P L a b massScale φ σ C p len I:ℝ} (F:PhaseFlowOn s.E s.B T) (hs:EnergyPrefix s T) (hT:0≤T) (zX:ReceiverCurve T) (B:ClosedConeBin) {S:Set Phase} (hS:IsCompact S) (ha:0≤a) (hb:b≤T) (hab:a≤b) (hp:0<p) (hlen:0<len) (hlenI:len≤I) (hJI:b-a≤I) (hM:0<M) (hA:0≤A) (hP:0<P) (hL:0≤L) (hm:0 < massScale) (hφ:0<φ) (hσ:0<σ) (hσ1:σ≤1) (hconst:128≤C) (hstable:2*len≤(C*(P/massScale)*(M/σ+Real.sqrt (A*L/σ)))⁻¹^2) (hqmin:p/128≤B.qmin) (hqmax:B.qmax≤p/32) (hmq:massScale≤B.qmin) (hmw:massScale≤B.wmin) (hr:0<B.rmin) (hrmax:0≤B.rmax) (hDhi:B.Dmax≤8*φ^2) (helo:σ^2/2≤B.emin) (hehi:B.emax≤8*σ^2) (hq:4≤σ*B.qmin) (hw:4≤σ*B.wmin) (HX:IncrementBootstrap (fun t=>(zX t).2) T M A P L) (HZ:∀z∈S,IncrementBootstrap (fun t=>(F.flow z t).2) T M A P L):coneOccupation F.flow zX T s.f (closedBinEulerian F.flow zX T B S a b (max 0 (a-B.rmax)) (min T (b-B.rmin)))≤ ENNReal.ofReal (30720*B.rmax/p*(1+φ/σ)*(1+I/len))*ENNReal.ofReal s.E_cap:=by
  have hI:0<I:=hlen.trans_le hlenI
  have hq0:0<B.qmin:=(div_pos hp (by norm_num)).trans_le hqmin
  by_cases hrad:B.rmax≤len
  · have ho:=F.relative_closedEulerian_stable hs hT zX B hS ha hb hab hp hlen
      hM hA hP hL hm hφ hσ hσ1 hconst hstable hqmin hqmax hmq hmw hr hrmax hrad
      hDhi helo hehi hq hw HX HZ
    have hcount:0≤2+(b-a+B.rmax)/len:=by
      have:0≤b-a+B.rmax:=by linarith
      positivity
    have hfactor:2+(b-a+B.rmax)/len≤3*(1+I/len):=by
      have hh:=(div_le_div_iff_of_pos_right hlen).mpr (show b-a+B.rmax≤I+len by linarith)
      have he:(I+len)/len=I/len+1:=by field_simp
      rw [he] at hh;nlinarith [div_nonneg hI.le hlen.le]
    rw [ENNReal.ofReal_mul hcount,←mul_assoc,←ENNReal.ofReal_div_of_pos (by positivity:0<p/256),
      ←ENNReal.ofReal_mul (by positivity:0≤(40*B.rmax*(1+φ/σ))/(p/256))] at ho
    apply ho.trans;apply mul_le_mul' _ le_rfl;apply ENNReal.ofReal_le_ofReal
    calc
      _ ≤ (40*B.rmax*(1+φ/σ))/(p/256)*(3*(1+I/len)) :=
        mul_le_mul_of_nonneg_left hfactor (by positivity)
      _ = _ := by ring
  · have ho:=F.closedEulerian_crude_budget hs hT zX B hS (Icc_subset_Icc ha hb) hJI hr.le hq0
    apply ho.trans;apply mul_le_mul' _ le_rfl;rw [←ENNReal.ofReal_div_of_pos hq0];apply ENNReal.ofReal_le_ofReal;have hlenr:len≤B.rmax:=(lt_of_not_ge hrad).le
    have hn:0≤I+B.rmax:=by positivity
    have hj:1≤1+φ/σ:=le_add_of_nonneg_right (div_nonneg hφ.le hσ.le)
    calc
      (I+B.rmax)/B.qmin≤(I+B.rmax)/(p/128) :=
        div_le_div_of_nonneg_left hn (by positivity) hqmin
      _ ≤ (B.rmax*(1+I/len))/(p/128) := by
        apply div_le_div_of_nonneg_right _ (by positivity)
        have hi:I≤B.rmax*(I/len):=by
          have hh:=mul_le_mul_of_nonneg_right hlenr (div_nonneg hI.le hlen.le)
          have he:len*(I/len)=I:=by field_simp
          rwa [he] at hh
        nlinarith
      _ ≤ 30720*B.rmax/p*(1+φ/σ)*(1+I/len) := by
        have he:(B.rmax*(1+I/len))/(p/128)=128*B.rmax/p*1*(1+I/len):=by ring
        rw [he];gcongr;norm_num
def sourceMajorantKernel (r:ℝ) (n W v E B:Vec):ℝ:=(10*Real.sqrt (2*(1-dot n (velocity W)))/(r*q v))*
  (goodField E B n/(1-dot n (velocity v))+‖B‖)
lemma sourceMajorantKernel_bin_bound {r p θ φ:ℝ} (n W v E B:Vec) (hr:0<r) (hp:0<p) (hθ:0<θ) (hφ:0≤φ) (hn:‖n‖=1) (hq:p≤q v) (hdlo:θ^2/2≤1-dot n (velocity v)) (hDhi:1-dot n (velocity W)≤8*φ^2):sourceMajorantKernel r n W v E B≤ (80*φ/(r*p))*(goodField E B n/θ^2+‖B‖):=by
  let d:=1-dot n (velocity v)
  let D:=1-dot n (velocity W)
  have hd:0<d:=cone_denom_pos v n hn;have hD:0<D:=cone_denom_pos W n hn;have hG:0≤goodField E B n:=add_nonneg (norm_nonneg _) (abs_nonneg _)
  have hsφ:Real.sqrt (2*D)≤4*φ:=by
    apply (Real.sqrt_le_iff).mpr
    exact ⟨by positivity,by nlinarith⟩
  have hc:10*Real.sqrt (2*D)/(r*q v)≤40*φ/(r*p):=by
    calc
      _ ≤ 10*(4*φ)/(r*p) := by gcongr
      _ = _ := by ring
  have hg:goodField E B n/d≤2*(goodField E B n/θ^2):=by
    calc
      _ ≤ goodField E B n/(θ^2/2) := by gcongr
      _ = _ := by ring
  calc
    _ = (10*Real.sqrt (2*D)/(r*q v))*(goodField E B n/d+‖B‖) := rfl
    _ ≤ (40*φ/(r*p))*(2*(goodField E B n/θ^2+‖B‖)) := by
      apply mul_le_mul hc _ (by positivity) (by positivity)
      linarith [norm_nonneg B]
    _ = _ := by ring
def pDSD (s:Solution) (X V:ℝ→Vec)
  (C:ClosedConeBin) (z:ConeCoordinate):ℝ≥0∞ :=
 ENNReal.ofReal ((z.1-z.2.1)^2) * ∫⁻v in cBMS C z.2.2.1 (velocity (V z.1)),
   let r:=z.1-z.2.1
   let n:=z.2.2.1
   let W:=V z.1
   let y:=X z.1-r • n
   ENNReal.ofReal (s.f (z.2.1,(y,v))*sourceMajorantKernel r n W v (s.E (z.2.1,y)) (s.B (z.2.1,y)))
lemma physicalDirectSourceDensity_bound {s:Solution} {X V:ℝ→Vec} {C:ClosedConeBin} {p θ φ:ℝ} {z:ConeCoordinate} (hr:0<z.1-z.2.1) (hp:0<p) (hθ:0<θ) (hφ:0≤φ) (hq:p≤C.qmin) (hd:θ^2/2≤C.dmin) (hD:1-dot z.2.2.1 (velocity (V z.1))≤8*φ^2) (hf:∀v,0 ≤ s.f (z.2.1,(X z.1-(z.1-z.2.1) • z.2.2.1,v))):pDSD s X V C z ≤ ENNReal.ofReal ((80*φ/p)*(z.1-z.2.1)*(goodField (s.E (z.2.1,X z.1-(z.1-z.2.1) • z.2.2.1)) (s.B (z.2.1,X z.1-(z.1-z.2.1) • z.2.2.1)) z.2.2.1/θ^2+‖s.B (z.2.1,X z.1-(z.1-z.2.1) • z.2.2.1)‖))*pBD s X V C z.1 z.2.1 z.2.2:=by
  let G:=goodField (s.E (z.2.1,X z.1-(z.1-z.2.1) • z.2.2.1))
    (s.B (z.2.1,X z.1-(z.1-z.2.1) • z.2.2.1)) z.2.2.1
  let b:=‖s.B (z.2.1,X z.1-(z.1-z.2.1) • z.2.2.1)‖
  have hG:0≤G:=add_nonneg (norm_nonneg _) (abs_nonneg _);have hb:0≤b:=norm_nonneg _;unfold pDSD
  calc
    _ ≤ ENNReal.ofReal ((z.1-z.2.1)^2) * ∫⁻v in cBMS C z.2.2.1 (velocity (V z.1)), ENNReal.ofReal ((80*φ/((z.1-z.2.1)*p))*(G/θ^2+b))*
            ENNReal.ofReal (s.f (z.2.1,(X z.1-(z.1-z.2.1) • z.2.2.1,v))):=by
      apply mul_le_mul' le_rfl;apply setLIntegral_mono' (measurableSet_coneBinMomentumSet _ _ _);intro v hv
      rw [←ENNReal.ofReal_mul (by positivity:0≤(80*φ/((z.1-z.2.1)*p))*(G/θ^2+b))]
      apply ENNReal.ofReal_le_ofReal
      calc
        _ ≤ s.f (z.2.1,(X z.1-(z.1-z.2.1) • z.2.2.1,v))* ((80*φ/((z.1-z.2.1)*p))*(G/θ^2+b)) := mul_le_mul_of_nonneg_left (sourceMajorantKernel_bin_bound _ _ _ _ _ hr hp hθ hφ (sphere_norm _) (hq.trans hv.1.1) (hd.trans hv.2.1.1) hD) (hf v)
        _ = _ := mul_comm _ _
    _ = _ := by
      rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,←mul_assoc,←ENNReal.ofReal_mul (sq_nonneg _)];congr 1;congr 1;field_simp [hr.ne']
      rfl
lemma physicalDirectSource_integral_bound {s:Solution} {T:ℝ} (hs:EnergyPrefix s T) (hT:0≤T) {X V:ℝ→Vec} (hX:Measurable X) (hV:Measurable V) (B:ClosedConeBin) {J:Set ℝ} (hJ:MeasurableSet J) (hJT:J⊆Icc 0 T) {p θ φ:ℝ} (hp:0<p) (hθ:0<θ) (hφ:0<φ) (hr:0<B.rmin) (hq:p≤B.qmin) (hdlo:θ^2/2≤B.dmin) (hDhi:B.Dmax≤8*φ^2):(∫⁻z:ConeCoordinate,pDSD s X V B z ∂pBM V B J)≤ ENNReal.ofReal (80*φ/(p*θ^2))*(∫⁻z:ConeCoordinate,ENNReal.ofReal (z.1-z.2.1)*ENNReal.ofReal (pCG s T X z)*pBD s X V B z.1 z.2.1 z.2.2 ∂pBM V B J)+ENNReal.ofReal (80/p)*(∫⁻z:ConeCoordinate,ENNReal.ofReal (z.1-z.2.1)*ENNReal.ofReal φ*ENNReal.ofReal (pCM s T X z)*pBD s X V B z.1 z.2.1 z.2.2 ∂pBM V B J):=by
  have hN:=physicalBinDensity_aemeasurable hs hT hX hV B hJ hJT;have hG:=hs.measurable_prefixConeGood hT hX
  have hR:Measurable (fun z:ConeCoordinate=>ENNReal.ofReal (z.1-z.2.1)):=(measurable_fst.sub (measurable_fst.comp measurable_snd)).ennreal_ofReal
  have hb:(∫⁻z:ConeCoordinate,pDSD s X V B z ∂pBM V B J)≤
      ∫⁻z:ConeCoordinate,ENNReal.ofReal (80*φ/(p*θ^2))*(ENNReal.ofReal (z.1-z.2.1)*ENNReal.ofReal (pCG s T X z)*pBD s X V B z.1 z.2.1 z.2.2)+ENNReal.ofReal (80/p)*(ENNReal.ofReal (z.1-z.2.1)*ENNReal.ofReal φ*ENNReal.ofReal (pCM s T X z)*pBD s X V B z.1 z.2.1 z.2.2)
          ∂pBM V B J:=by
    apply lintegral_mono_ae
    filter_upwards [ae_restrict_mem (measurableSet_physicalBinBase hV B hJ)] with z hz
    have hzT:z.2.1∈Icc 0 T:=⟨hz.2.1.1,hz.2.1.2.trans (hJT hz.1).2⟩;have hrz:0<z.1-z.2.1:=hr.trans_le hz.2.2.1.1
    have hb:=physicalDirectSourceDensity_bound (X:=X)
      hrz hp hθ hφ.le hq hdlo (hz.2.2.2.2.2.trans hDhi)
      (fun v=>hs.nonnegative _ hzT _)
    apply hb.trans_eq
    let G:=pCG s T X z
    let b:=pCM s T X z
    have hG0:0≤G:=add_nonneg (norm_nonneg _) (abs_nonneg _);have hb0:0≤b:=norm_nonneg _
    have heG:goodField (s.E (z.2.1,X z.1-(z.1-z.2.1) • z.2.2.1))
        (s.B (z.2.1,X z.1-(z.1-z.2.1) • z.2.2.1)) z.2.2.1=G:=by
      simp [G,pCG,prefixField,prefixClamp_eq hzT]
    have heb:‖s.B (z.2.1,X z.1-(z.1-z.2.1) • z.2.2.1)‖=b:=by
      simp [b,pCM,coneFoot,prefixField,prefixClamp_eq hzT]
    rw [heG,heb]
    have he:(80*φ/p)*(z.1-z.2.1)*(G/θ^2+b)=
        (80*φ/(p*θ^2))*((z.1-z.2.1)*G)+
          (80/p)*((z.1-z.2.1)*φ*b):=by ring
    rw [he,ENNReal.ofReal_add (by positivity) (by positivity),add_mul]
    simp only [ENNReal.ofReal_mul (by positivity:0≤80*φ/(p*θ^2)),
      ENNReal.ofReal_mul (by positivity:0≤80/p),
      ENNReal.ofReal_mul (mul_nonneg hrz.le hφ.le),ENNReal.ofReal_mul hrz.le]
    dsimp only [G,b]
    ac_rfl
  refine hb.trans_eq ?_
  have hMG:AEMeasurable (fun z:ConeCoordinate=>
      ENNReal.ofReal (80*φ/(p*θ^2))*(ENNReal.ofReal (z.1-z.2.1)*ENNReal.ofReal (pCG s T X z)*pBD s X V B z.1 z.2.1 z.2.2))
      (pBM V B J):=by
    simpa only [Pi.mul_apply] using (((hR.mul hG.ennreal_ofReal).aemeasurable.mul hN).const_mul (ENNReal.ofReal (80*φ/(p*θ^2))))
  rw [lintegral_add_left' hMG,lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
lemma dyadic_sqrt_radius_balance {a b H:ℝ} (ha:0≤a) (hb:0≤b) (hH:0<H):Summable (fun k:ℤ=>min (a*Real.sqrt (H*(2:ℝ)^k)) (b/Real.sqrt (H*(2:ℝ)^k))) ∧ (∑'k:ℤ,min (a*Real.sqrt (H*(2:ℝ)^k)) (b/Real.sqrt (H*(2:ℝ)^k)))≤dyadicBalanceConstant (1/2) (1/2)*Real.sqrt (a*b):=by
 let a':=a*Real.sqrt H
 let b':=b/Real.sqrt H
 have hHroot:0<Real.sqrt H:=Real.sqrt_pos.mpr hH
 have he (k:ℤ):min (a'*((2:ℝ)^k)^(1/2:ℝ)) (b'*((2:ℝ)^k)^(-(1/2:ℝ)))=
   min (a*Real.sqrt (H*(2:ℝ)^k)) (b/Real.sqrt (H*(2:ℝ)^k)):=by
  rw [Real.rpow_neg (zpow_pos (by norm_num:(0:ℝ)<2) k).le]
  rw [←Real.sqrt_eq_rpow,Real.sqrt_mul hH.le];dsimp [a',b'];congr 1 <;> ring
 have hs:=dyadic_power_min_summable (mul_nonneg ha hHroot.le)
  (div_nonneg hb hHroot.le) (by norm_num:(0:ℝ)<1/2) (by norm_num:(0:ℝ)<1/2)
 change Summable (fun k:ℤ=>min (a'*((2:ℝ)^k)^(1/2:ℝ)) (b'*((2:ℝ)^k)^(-(1/2:ℝ)))) at hs
 simp_rw [he] at hs
 refine ⟨hs,?_⟩
 rcases eq_or_lt_of_le ha with rfl|ha'
 ·have he0 (k:ℤ):min (0*Real.sqrt (H*(2:ℝ)^k)) (b/Real.sqrt (H*(2:ℝ)^k))=0:=by
   rw [zero_mul,min_eq_left (by positivity)]
  rw [tsum_congr he0];simp
 rcases eq_or_lt_of_le hb with rfl|hb'
 ·have he0 (k:ℤ):min (a*Real.sqrt (H*(2:ℝ)^k)) (0/Real.sqrt (H*(2:ℝ)^k))=0:=by
   rw [zero_div,min_eq_right (by positivity)]
  rw [tsum_congr he0];simp
 have ht:=dyadic_balance (mul_pos ha' hHroot) (div_pos hb' hHroot)
  (by norm_num:(0:ℝ)<1/2) (by norm_num:(0:ℝ)<1/2)
 change (∑'k:ℤ,min (a'*((2:ℝ)^k)^(1/2:ℝ)) (b'*((2:ℝ)^k)^(-(1/2:ℝ))))≤_ at ht
 simp_rw [he] at ht
 norm_num only [show (1/2:ℝ)+(1/2)=1 by norm_num,div_one] at ht
 change (∑'k:ℤ,min (a*Real.sqrt (H*(2:ℝ)^k)) (b/Real.sqrt (H*(2:ℝ)^k)))≤ dyadicBalanceConstant (1/2) (1/2)*(a'^(1/2:ℝ)*b'^(1/2:ℝ)) at ht
 rw [←Real.sqrt_eq_rpow a',←Real.sqrt_eq_rpow b',←Real.sqrt_mul (by positivity:0≤a')] at ht
 have hab:a'*b'=a*b:=by dsimp [a',b'];field_simp
 rw [hab] at ht;exact ht
lemma Admissible.direct_source_two_budget_bound {d:Datum} (hd₀:Admissible d):∃ Cg Cb:ℝ,0≤Cg ∧ 0≤Cb ∧ ∀ (s:Solution) (T:ℝ) (F:PhaseFlowOn s.E s.B T),EnergyPrefix s T → 0≤T → (∀z,s.f (0,z)=d.f₀ z) → ∀ (zX:ReceiverCurve T) (B:ClosedConeBin) (S:Set Phase) (a b I p P θ φ σ:ℝ) (k j:ℕ),IsCompact S → tsupport (fun z=>s.f (0,z))⊆S → Icc a b⊆Icc 0 T → 0<I → 0<p → 0<P → 0<θ → 0<φ → 0≤σ → 0<B.rmin → 0<B.Dmin → p≤B.qmin → B.qmax≤P → θ^2/2≤B.dmin → B.dmax≤8*θ^2 → φ^2/2≤B.Dmin → B.Dmax≤8*φ^2 → B.emax≤8*σ^2 → (∀D∈Icc B.Dmin B.Dmax,DyadicWindow k j (Real.sqrt (D/2))) →
   let X:=fun t=>(prefixCurve T zX t).1
   let V:=fun t=>(prefixCurve T zX t).2
   let M:=coneOccupation F.flow zX T s.f
    (closedBinEulerian F.flow zX T B S a b (max 0 (a-B.rmax)) (min T (b-B.rmin)))/ENNReal.ofReal (B.rmin^2*B.Dmin)
   let H:=volume (Icc a b)*ENNReal.ofReal (B.rmax-B.rmin)*ENNReal.ofReal (384*φ^2)
   let Dg:=ENNReal.ofReal (128*Cg*P^3*(min θ σ)^2)
   let Db:=ENNReal.ofReal (128*Cb*P^3*(min θ σ)^2)
   (∫⁻z:ConeCoordinate,pDSD s X V B z ∂pBM V B (Icc a b))≤ ENNReal.ofReal (80*φ/(p*θ^2))*
     ((ENNReal.ofReal I*gFB s X (fun t=>velocity (V t)) k a b I j)^(1/2:ℝ)*
      (min (Dg^2*H) (Dg*M))^(1/2:ℝ))+
    ENNReal.ofReal (80/p)*((ENNReal.ofReal (2*I)*mFB s F.flow zX T k (max 0 (a-B.rmax)) (min T (b-B.rmin)) I j)^(1/2:ℝ)*
      (min (Db^2*H) (Db*M))^(1/2:ℝ)):=by
 obtain ⟨Cg,hCg,hgood⟩:=hd₀.uniform_actual_bin_Cauchy;obtain ⟨Cb,hCb,hmag⟩:=hd₀.uniform_actual_magnetic_Cauchy;refine ⟨Cg,Cb,hCg,hCb,?_⟩
 intro s T F hs hT h0 zX B S a b I p P θ φ σ k j hS hS0 hJ hI hp hP hθ hφ hσ hR hD hqlo hqhi hdlo hdhi hDlo hDhi he hangle;dsimp only
 have hα:Continuous (fun t=>prefixCurve T zX t):=(zX.continuous_prefixCurve hT)
 have hb:=physicalDirectSource_integral_bound hs hT hα.fst.measurable hα.snd.measurable B
  measurableSet_Icc hJ hp hθ hφ hR hqlo hdlo hDhi
 exact hb.trans (add_le_add (mul_le_mul' le_rfl (hgood s T F hs hT h0 zX B S a b I P θ φ σ k j hS hS0 hJ hI hP hθ.le hφ.le hσ hR hD hqhi hdhi hDhi he hangle)) (mul_le_mul' le_rfl (hmag s T F hs hT h0 zX B S a b I P θ φ σ k j hS hS0 hJ hI hP hθ.le hφ.le hσ hR hD hDlo hqhi hdhi hDhi he hangle)))
lemma Admissible.direct_source_relative_budget {d:Datum} (hd₀:Admissible d):∃Cg Cb:ℝ,0 ≤ Cg ∧ 0 ≤ Cb ∧ ∀(s:Solution) (T:ℝ) (F:PhaseFlowOn s.E s.B T),EnergyPrefix s T → 0 ≤ T → (∀z,s.f (0,z)=d.f₀ z) → ∀(zX:ReceiverCurve T) (B:ClosedConeBin) (S:Set Phase) (M A P L a b massScale φ θ σ Cs p len I:ℝ) (k j:ℕ),IsCompact S → tsupport (fun z=>s.f (0,z))⊆S → 0 ≤ a → b ≤ T → a ≤ b → 0 < p → 0 < len → len ≤ I → b-a ≤ I → 0 < M → 0 ≤ A → 0 < P → 0 ≤ L → 0 < massScale → 0 < φ → 0 < θ → 0 < σ → σ ≤ 1 → 128 ≤ Cs → 2*len ≤ (Cs*(P/massScale)*(M/σ+Real.sqrt (A*L/σ)))⁻¹^2 → p/128 ≤ B.qmin → B.qmax ≤ p/32 → massScale ≤ B.qmin → massScale ≤ B.wmin → 0 < B.rmin → 0 ≤ B.rmax → 0 < B.Dmin → θ^2/2 ≤ B.dmin → B.dmax ≤ 8*θ^2 → φ^2/2 ≤ B.Dmin → B.Dmax ≤ 8*φ^2 → σ^2/2 ≤ B.emin → B.emax ≤ 8*σ^2 → 4 ≤ σ*B.qmin → 4 ≤ σ*B.wmin → (∀D∈Icc B.Dmin B.Dmax,DyadicWindow k j (Real.sqrt (D/2))) → IncrementBootstrap (fun t=>(zX t).2) T M A P L → (∀z∈S,IncrementBootstrap (fun t=>(F.flow z t).2) T M A P L) →
   let X:=fun t=>(prefixCurve T zX t).1
   let V:=fun t=>(prefixCurve T zX t).2
   let E:=s.E_cap
   let O:=(ENNReal.ofReal (30720*B.rmax/p*(1+φ/σ)*(1+I/len))*ENNReal.ofReal E)/
    ENNReal.ofReal (B.rmin^2*B.Dmin)
   let H:=volume (Icc a b)*ENNReal.ofReal (B.rmax-B.rmin)*ENNReal.ofReal (384*φ^2)
   let Dg:=ENNReal.ofReal (128*Cg*p^3*(min θ σ)^2)
   let Db:=ENNReal.ofReal (128*Cb*p^3*(min θ σ)^2)
   (∫⁻z:ConeCoordinate,pDSD s X V B z ∂pBM V B (Icc a b))≤ ENNReal.ofReal (80*φ/((p/128)*θ^2))*
     ((ENNReal.ofReal I*gFB s X (fun t=>velocity (V t)) k a b I j)^(1/2:ℝ)*
      (min (Dg^2*H) (Dg*O))^(1/2:ℝ))+
    ENNReal.ofReal (80/(p/128))*((ENNReal.ofReal (2*I)*mFB s F.flow zX T k (max 0 (a-B.rmax)) (min T (b-B.rmin)) I j)^(1/2:ℝ)*
      (min (Db^2*H) (Db*O))^(1/2:ℝ)):=by
 obtain ⟨Cg,Cb,hCg,hCb,hforce⟩:=hd₀.direct_source_two_budget_bound;refine ⟨Cg,Cb,hCg,hCb,?_⟩
 intro s T F hs hT h0 zX B S M A P L a b massScale φ θ σ Cs p len I k j hS hS0 ha hb hab hp hlen hlenI hJI hM hA hP hL hm hφ hθ hσ hσ1 hCs hstable hqmin hqmax hmq hmw hr hrmax hD hdlo hdhi hDlo hDhi helo hehi hq hw hangle HX HZ;dsimp only;have hI:0<I:=hlen.trans_le hlenI
 have hpq:B.qmax≤p:=hqmax.trans (by linarith)
 have hforceBound:=hforce s T F hs hT h0 zX B S a b I (p/128) p θ φ σ k j
  hS hS0 (Icc_subset_Icc ha hb) hI (by positivity) hp hθ hφ hσ.le hr hD
  hqmin hpq hdlo hdhi hDlo hDhi hehi hangle
 have ho:=F.relative_closedEulerian_baseline hs hT zX B hS ha hb hab hp hlen hlenI hJI
  hM hA hP hL hm hφ hσ hσ1 hCs hstable hqmin hqmax hmq hmw hr hrmax
  hDhi helo hehi hq hw HX HZ
 have hod:coneOccupation F.flow zX T s.f
   (closedBinEulerian F.flow zX T B S a b (max 0 (a-B.rmax)) (min T (b-B.rmin)))/ENNReal.ofReal (B.rmin^2*B.Dmin) ≤
   (ENNReal.ofReal (30720*B.rmax/p*(1+φ/σ)*(1+I/len))*ENNReal.ofReal s.E_cap)/
    ENNReal.ofReal (B.rmin^2*B.Dmin):=by
  simpa only [div_eq_mul_inv] using mul_le_mul' ho (le_refl ((ENNReal.ofReal (B.rmin^2*B.Dmin))⁻¹))
 apply hforceBound.trans;gcongr
lemma source_far_sqrt_mass {b p θ R r φ:ℝ} (hb:0≤b) (hp:0<p) (hθ:0<θ) (hR:0≤R) (hr:0<r) (hφ:0<φ):Real.sqrt (b*p^2*θ^2*R^2/(r*φ^2))=Real.sqrt b*p*θ*R/(Real.sqrt r*φ):=by
  rw [Real.sqrt_div (by positivity),Real.sqrt_mul (by positivity:0≤b*p^2*θ^2),
    Real.sqrt_mul (by positivity:0≤b*p^2),Real.sqrt_mul hb,
    Real.sqrt_mul hr.le,Real.sqrt_sq hp.le,Real.sqrt_sq hθ.le,
    Real.sqrt_sq hR,Real.sqrt_sq hφ.le]
lemma ennreal_half_ofReal {x:ℝ} (hx:0≤x):(ENNReal.ofReal x)^(1/2:ℝ)=ENNReal.ofReal (Real.sqrt x):=by
 rw [Real.sqrt_eq_rpow,ENNReal.ofReal_rpow_of_nonneg hx (by norm_num)]
lemma Admissible.direct_source_shared_radius_budget {d:Datum} (hd₀:Admissible d):∃ Cg Cb:ℝ,0 ≤ Cg ∧ 0 ≤ Cb ∧ ∀ (s:Solution) (T:ℝ) (F:PhaseFlowOn s.E s.B T),EnergyPrefix s T → 0 ≤ T → (∀ z,s.f (0,z)=d.f₀ z) → ∀ (zX:ReceiverCurve T) (S:Set Phase) (k:Fin 4→ℕ) (j:ℕ) (a b I len w M A P L massScale Cs:ℝ),IsCompact S → tsupport (fun z=>s.f (0,z))⊆S → 0 ≤ a → b ≤ T → a ≤ b → 0 < len → len ≤ I → b-a ≤ I → 0 < M → 0 ≤ A → 0 < P → 0 ≤ L → 0 < massScale → 0 < w → 128 ≤ Cs → massScale ≤ sRep (k 0)/128 → massScale ≤ w/8 → 512 ≤ cRep j*sRep (k 0) → 32 ≤ cRep j*w → 2*len ≤ (Cs*(P/massScale)*(M/cRep j+Real.sqrt (A*L/cRep j)))⁻¹^2 → max 1 T*cRep (k 3)≤I → IncrementBootstrap (fun t=>(zX t).2) T M A P L → (∀z∈S,IncrementBootstrap (fun t=>(F.flow z t).2) T M A P L) →
      let p:=sRep (k 0)
      let θ:=cRep (k 1)
      let φ:=cRep (k 2)
      let σ:=cRep j
      let r:=max 1 T*cRep (k 3)
      let X:=fun t=>(prefixCurve T zX t).1
      let V:=fun t=>(prefixCurve T zX t).2
      let B:=rRCB T w k j
      let E:=s.E_cap
      let G:=gFB s X (fun t=>velocity (V t)) 1 a b I (k 2)
      let Hf:=mFB s F.flow zX T 1 (max 0 (a-2*I)) (min T b) I (k 2)
      let O:=ENNReal.ofReal (491520*E*(1+φ/σ)*(1+I/len)/(p*r*φ^2))
      let H:=ENNReal.ofReal (576*I*r*φ^2)
      let Dg:=ENNReal.ofReal (128*Cg*p^3*(min θ σ)^2)
      let Db:=ENNReal.ofReal (128*Cb*p^3*(min θ σ)^2)
      (∫⁻z:ConeCoordinate,pDSD s X V B z ∂pBM V B (Icc a b)) ≤
      ENNReal.ofReal (10240*φ/(p*θ^2))*((ENNReal.ofReal I*G)^(1/2:ℝ)*(min (Dg^2*H) (Dg*O))^(1/2:ℝ))+
      ENNReal.ofReal (10240/p)*
        ((ENNReal.ofReal (2*I)*Hf)^(1/2:ℝ)*(min (Db^2*H) (Db*O))^(1/2:ℝ)):=by
  obtain ⟨Cg,Cb,hCg,hCb,hsource⟩:=hd₀.direct_source_relative_budget;refine ⟨Cg,Cb,hCg,hCb,?_⟩
  intro s T F hs hT h0 zX S k j a b I len w M A P L massScale Cs hS hS0 ha hb hab hlen hlenI hJI hM hA hP hL hm hw hCs hmq hmw hqσ hwσ hstable hrI HX HZ;dsimp only
  let p:=sRep (k 0)
  let θ:=cRep (k 1)
  let φ:=cRep (k 2)
  let σ:=cRep j
  let r:=max 1 T*cRep (k 3)
  let B:=rRCB T w k j
  let X:=fun t=>(prefixCurve T zX t).1
  let V:=fun t=>(prefixCurve T zX t).2
  let E:=s.E_cap
  have hp:0<p:=by dsimp [p,sRep];positivity
  have hθ:0<θ:=cappedRepresentative_pos _;have hφ:0<φ:=cappedRepresentative_pos _;have hσ:0<σ:=cappedRepresentative_pos _;have hr:0<r:=mul_pos (zero_lt_one.trans_le (le_max_left _ _)) (cappedRepresentative_pos _)
  have hBmax:B.rmax=2*r:=by dsimp [B,rRCB,representativeClosedBin,r];ring
  have hBmin:B.rmin=r/2:=rfl;have hBDmin:B.Dmin=φ^2/2:=rfl;have hI:0<I:=hlen.trans_le hlenI;have hE:0≤E:=hs.energy_nonneg;have hJ:Icc a b⊆Icc 0 T:=Icc_subset_Icc ha hb
  have hangle (D:ℝ) (hD:D∈Icc B.Dmin B.Dmax):DyadicWindow 1 (k 2) (Real.sqrt (D/2)):=dyadicWindow_one_sqrt (k 2)
      (by simpa only [B,rRCB,representativeClosedBin,cRep,inv_pow] using hD.1)
      (by simpa only [B,rRCB,representativeClosedBin,cRep,inv_pow] using hD.2)
  have hn:=hsource s T F hs hT h0 zX B S M A P L a b massScale φ θ σ Cs p len I 1 (k 2)
    hS hS0 ha hb hab hp hlen hlenI hJI hM hA hP hL hm hφ hθ hσ
    (cappedRepresentative_le_one _) hCs hstable le_rfl le_rfl hmq hmw
    (by rw [hBmin];positivity) (by rw [hBmax];positivity) (by rw [hBDmin];positivity)
    le_rfl le_rfl le_rfl le_rfl le_rfl le_rfl
    (by change 4≤σ*(p/128);dsimp [σ,p] at *;nlinarith only [hqσ])
    (by change 4≤σ*(w/8);dsimp [σ] at *;nlinarith only [hwσ]) hangle HX HZ
  dsimp only at hn
  have hmass:(ENNReal.ofReal (30720*B.rmax/p*(1+φ/σ)*(1+I/len))*ENNReal.ofReal E)/
      ENNReal.ofReal (B.rmin^2*B.Dmin) =
      ENNReal.ofReal (491520*E*(1+φ/σ)*(1+I/len)/(p*r*φ^2)):=by
    rw [hBmax,hBmin,hBDmin,←ENNReal.ofReal_mul (by positivity:0≤30720*(2*r)/p*(1+φ/σ)*(1+I/len)),
      ←ENNReal.ofReal_div_of_pos (by positivity:0<(r/2)^2*(φ^2/2))]
    congr 1;field_simp [hp.ne',hr.ne',hφ.ne',hσ.ne',hlen.ne'];ring
  have hvolume:volume (Icc a b)*ENNReal.ofReal (B.rmax-B.rmin)*ENNReal.ofReal (384*φ^2) ≤
      ENNReal.ofReal (576*I*r*φ^2):=by
    rw [Real.volume_Icc,hBmax,hBmin]
    calc
      _ ≤ ENNReal.ofReal I*ENNReal.ofReal (2*r-r/2)*ENNReal.ofReal (384*φ^2) := by gcongr
      _ = _ := by
        rw [←ENNReal.ofReal_mul hI.le,←ENNReal.ofReal_mul (mul_nonneg hI.le (by linarith:0≤2*r-r/2))]
        congr 1;ring
  have hmag:mFB s F.flow zX T 1
      (max 0 (a-B.rmax)) (min T (b-B.rmin)) I (k 2) ≤
      mFB s F.flow zX T 1 (max 0 (a-2*I)) (min T b) I (k 2):=by
    apply magneticFieldBudget_mono;apply radial_source_interval_common
    · rw [hBmin];positivity
    · rw [hBmax]
      exact mul_le_mul_of_nonneg_left hrI (by norm_num)
  have heG:80*φ/(p/128*θ^2)=10240*φ/(p*θ^2):=by ring
  have heB:80/(p/128)=10240/p:=by ring
  rw [heG,heB,hmass] at hn;apply hn.trans;apply add_le_add
  · apply mul_le_mul' le_rfl
    apply mul_le_mul' le_rfl
    apply ENNReal.rpow_le_rpow _ (by norm_num)
    exact min_le_min (mul_le_mul' le_rfl hvolume) le_rfl
  · apply mul_le_mul' le_rfl
    apply mul_le_mul' (ENNReal.rpow_le_rpow (mul_le_mul' le_rfl hmag) (by norm_num))
    apply ENNReal.rpow_le_rpow _ (by norm_num)
    exact min_le_min (mul_le_mul' le_rfl hvolume) le_rfl
lemma cappedRepresentative_mul_pow (n:ℕ):cRep n*(2:ℝ)^n=1:=by
 simp [cRep,inv_pow]
lemma PhaseFlowOn.closedEulerian_time_budget {s:Solution} {T a b c d:ℝ} (F:PhaseFlowOn s.E s.B T) (hs:EnergyPrefix s T) (hT:0≤T) (zX:ReceiverCurve T) (B:ClosedConeBin) {S:Set Phase} (hS:IsCompact S) (hJ:Icc a b⊆Icc 0 T) (hC:Icc c d⊆Icc 0 T) (hr:0<B.rmin) (hd:0≤B.dmin) (hD:0<B.Dmax):ENNReal.ofReal (B.dmin/B.Dmax)*coneOccupation F.flow zX T s.f (closedBinEulerian F.flow zX T B S a b c d)≤ ENNReal.ofReal (b-a)*ENNReal.ofReal s.E_cap:=by
 let H:=closedBinEulerian F.flow zX T B S a b c d
 have hmem (z:Phase) (r:ℝ) (hh:(r,z)∈phaseHits F.flow T H) :
   branchTime F.flow zX z T r∈Icc a b ∧
   B.dmin≤1-dot (branchDirection F.flow zX z T r) (velocity (F.flow z r).2) ∧
   1-dot (branchDirection F.flow zX z T r)
    (velocity (zX (branchTime F.flow zX z T r)).2)≤B.Dmax:=by
  have hb:=((F.mem_closedBinEulerian_iff zX z B S hC).mp hh.2).1;obtain ⟨_,_,t,ht,hbin⟩:=hb;have hrt:0<t-r:=hr.trans_le hbin.2.1.1;have hd':=F.phaseHits_in_branch zX z (H:=H) inter_subset_right hh
  have he:=F.branch_unique zX z hd' ⟨by linarith,(hJ ht).2⟩ hbin.1
  have hbin':=(inClosedConeBin_iff hrt).mp hbin;rw [he] at ht hbin';exact ⟨ht,hbin'.2.2.2.2.1.1,hbin'.2.2.2.2.2.1.2⟩
 have ho:=F.cone_occupation_angular_bound hT zX hs.f_smooth hs.vlasov
  (F.measurable_closedBinEulerian hs hT zX B hS hJ hC) inter_subset_right hd hD
  (fun z r hh=>(hmem z r hh).2.1) (fun z r hh=>(hmem z r hh).2.2)
  (by rintro z _ ⟨r,hr,rfl⟩;exact (hmem z r hr).1)
 refine ho.trans (mul_le_mul' le_rfl ?_)
 apply le_trans (lintegral_mono (fun z=>?_)) (hs.phase_energy_bound (left_mem_Icc.mpr hT))
 apply ENNReal.ofReal_le_ofReal;exact le_mul_of_one_le_left (hs.nonnegative 0 (left_mem_Icc.mpr hT) z) (one_le_q z.2)
lemma PhaseFlowOn.closedEulerian_angular_time_budget {s:Solution} {T a b c d θ φ I:ℝ} (F:PhaseFlowOn s.E s.B T) (hs:EnergyPrefix s T) (hT:0≤T) (zX:ReceiverCurve T) (B:ClosedConeBin) {S:Set Phase} (hS:IsCompact S) (hJ:Icc a b⊆Icc 0 T) (hC:Icc c d⊆Icc 0 T) (hr:0<B.rmin) (hθ:0<θ) (hφ:0<φ) (hI:0≤I) (hJI:b-a≤I) (hd:θ^2/2≤B.dmin) (hD:0<B.Dmax) (hDhi:B.Dmax≤8*φ^2):coneOccupation F.flow zX T s.f (closedBinEulerian F.flow zX T B S a b c d)≤ ENNReal.ofReal (16*I*φ^2/θ^2)*ENNReal.ofReal s.E_cap:=by
  have hd0:0<B.dmin:=(by positivity:0<θ^2/2).trans_le hd
  have ha:=F.closedEulerian_time_budget hs hT zX B hS hJ hC hr hd0.le hD;have hcoef:0<B.dmin/B.Dmax:=div_pos hd0 hD;have hc:0<ENNReal.ofReal (B.dmin/B.Dmax):=ENNReal.ofReal_pos.mpr hcoef;have hh:=mul_le_mul' (le_refl (ENNReal.ofReal (B.dmin/B.Dmax))⁻¹) ha;rw [←mul_assoc,ENNReal.inv_mul_cancel hc.ne' ENNReal.ofReal_ne_top,one_mul] at hh;rw [←mul_assoc] at hh;refine hh.trans (mul_le_mul' ?_ le_rfl)
  rw [←ENNReal.ofReal_inv_of_pos hcoef,←ENNReal.ofReal_mul (inv_nonneg.mpr hcoef.le)];apply ENNReal.ofReal_le_ofReal
  calc
    (B.dmin/B.Dmax)⁻¹*(b-a)≤(B.dmin/B.Dmax)⁻¹*I :=
      mul_le_mul_of_nonneg_left hJI (by positivity)
    _ = I*B.Dmax/B.dmin := by field_simp
    _ ≤ I*(8*φ^2)/(θ^2/2) := by gcongr
    _ = 16*I*φ^2/θ^2 := by ring
lemma cone_relative_deficit_triangle (v w n:Vec) (hn:‖n‖=1):1-dot (velocity w) (velocity v)≤2*((1-dot n (velocity v))+(1-dot n (velocity w))) ∧ 1-dot n (velocity v)≤2*((1-dot (velocity w) (velocity v))+(1-dot n (velocity w))) ∧ 1-dot n (velocity w)≤2*((1-dot (velocity w) (velocity v))+(1-dot n (velocity v))):=by
  have hi:=relative_angle_identity v w;have hv:=cone_angle_identity v n hn;have hw:=cone_angle_identity w n hn
  have hab:‖velocity v-velocity w‖≤‖n-velocity v‖+‖n-velocity w‖:=by
    calc
      _ = ‖-(n-velocity v)+(n-velocity w)‖ := by congr 1; abel
      _ ≤ ‖-(n-velocity v)‖+‖n-velocity w‖ := norm_add_le _ _
      _ = _ := by rw [norm_neg]
  have hna:‖n-velocity v‖≤‖velocity v-velocity w‖+‖n-velocity w‖:=by
    calc
      _ = ‖-(velocity v-velocity w)+(n-velocity w)‖ := by congr 1; abel
      _ ≤ ‖-(velocity v-velocity w)‖+‖n-velocity w‖ := norm_add_le _ _
      _ = _ := by rw [norm_neg]
  have hnb:‖n-velocity w‖≤‖velocity v-velocity w‖+‖n-velocity v‖:=by
    calc
      _ = ‖(velocity v-velocity w)+(n-velocity v)‖ := by congr 1; abel
      _ ≤ _ := norm_add_le _ _
  have hsq {a b c:ℝ} (ha:0≤a) (h:a≤b+c):a^2≤2*(b^2+c^2):=by
    have hbc:0≤b+c:=ha.trans h;have hh:=mul_self_le_mul_self ha h;nlinarith [sq_nonneg (b-c)]
  have hab2:=hsq (norm_nonneg _) hab;have hna2:=hsq (norm_nonneg _) hna;have hnb2:=hsq (norm_nonneg _) hnb
  refine ⟨?_,?_,?_⟩ <;>
    nlinarith [sq_nonneg ((q v)⁻¹),sq_nonneg ((q w)⁻¹)]
lemma cone_relative_bin_triangle {v w n:Vec} {θ φ σ:ℝ} (hn:‖n‖=1) (hdlo:θ^2/2≤1-dot n (velocity v)) (hdhi:1-dot n (velocity v)≤8*θ^2) (hDlo:φ^2/2≤1-dot n (velocity w)) (hDhi:1-dot n (velocity w)≤8*φ^2) (helo:σ^2/2≤1-dot (velocity w) (velocity v)) (hehi:1-dot (velocity w) (velocity v)≤8*σ^2):σ^2≤32*(θ^2+φ^2) ∧ θ^2≤32*(σ^2+φ^2) ∧ φ^2≤32*(σ^2+θ^2):=by
 obtain ⟨he,hd,hD⟩:=cone_relative_deficit_triangle v w n hn;constructor
 ·linarith
 constructor <;> linarith
lemma cone_relative_bin_upper {v w n:Vec} {θ φ σ κ:ℝ} (hn:‖n‖=1) (hθ:0≤θ) (hφ:0≤φ) (hσ:0≤σ) (hκ:0≤κ) (hsector:φ≤κ*θ) (hdlo:θ^2/2≤1-dot n (velocity v)) (hdhi:1-dot n (velocity v)≤8*θ^2) (hDlo:φ^2/2≤1-dot n (velocity w)) (hDhi:1-dot n (velocity w)≤8*φ^2) (helo:σ^2/2≤1-dot (velocity w) (velocity v)) (hehi:1-dot (velocity w) (velocity v)≤8*σ^2):σ≤8*(1+κ)*θ:=by
 have hh:=(cone_relative_bin_triangle hn hdlo hdhi hDlo hDhi helo hehi).1;have hsq:=mul_self_le_mul_self hφ hsector;have hκθ:0≤κ*θ^2:=mul_nonneg hκ (sq_nonneg θ)
 have hu:0≤8*(1+κ)*θ:=by positivity
 nlinarith [sq_nonneg (κ*θ)]
lemma large_radius_magnetic_coefficient {H p ν θ φ:ℝ} (hH:0<H) (hp:0<p) (hν:0<ν) (hθ:0<θ) (hφ:0<φ):(H*p^2*ν^2*φ)^(1/3:ℝ)*(Real.sqrt p*ν/(θ*Real.sqrt H))^(2/3:ℝ)= p*ν^(4/3:ℝ)*θ^(-(2/3:ℝ))*φ^(1/3:ℝ):=by
  rw [Real.div_rpow (by positivity) (by positivity),
    Real.mul_rpow (by positivity:0≤H*p^2*ν^2) hφ.le,
    Real.mul_rpow (by positivity:0≤H*p^2) (sq_nonneg ν),
    Real.mul_rpow hH.le (sq_nonneg p),
    Real.mul_rpow (Real.sqrt_nonneg p) hν.le,
    Real.mul_rpow hθ.le (Real.sqrt_nonneg H),
    Real.sqrt_eq_rpow,Real.sqrt_eq_rpow,
    ←Real.rpow_natCast_mul hp.le,←Real.rpow_natCast_mul hν.le,
    ←Real.rpow_mul hp.le,←Real.rpow_mul hH.le,Real.rpow_neg hθ.le]
  norm_num only [Nat.cast_ofNat,show (2:ℝ)*(1/3)=2/3 by norm_num,
    show (1/2:ℝ)*(2/3)=1/3 by norm_num]
  have hpp:p^(2/3:ℝ)*p^(1/3:ℝ)=p:=by
    rw [←Real.rpow_add hp];norm_num
  have hνν:ν^(2/3:ℝ)*ν^(2/3:ℝ)=ν^(4/3:ℝ):=by
    rw [←Real.rpow_add hν];congr 1;norm_num
  have hHp:H^(1/3:ℝ)≠0:=(Real.rpow_pos_of_pos hH _).ne';have hθp:θ^(2/3:ℝ)≠0:=(Real.rpow_pos_of_pos hθ _).ne'
  calc
    _ = (p^(2/3:ℝ)*p^(1/3:ℝ))*(ν^(2/3:ℝ)*ν^(2/3:ℝ))*
        (θ^(2/3:ℝ))⁻¹*φ^(1/3:ℝ):=by field_simp [hHp,hθp]
    _ = _ := by rw [hpp,hνν]
lemma large_radius_magnetic_balance {H p θ φ σ:ℝ} (hH:0<H) (hp:0<p) (hθ:0<θ) (hφ:0<φ) (hσ:0<σ) :
    let ν:=min θ σ
    Summable (fun k:ℤ=>min (H*(2:ℝ)^k*p^2*ν^2*φ)
      (Real.sqrt p*ν/(θ*Real.sqrt (H*(2:ℝ)^k)))) ∧
    (∑'k:ℤ,min (H*(2:ℝ)^k*p^2*ν^2*φ) (Real.sqrt p*ν/(θ*Real.sqrt (H*(2:ℝ)^k))))≤
      dyadicBalanceConstant 1 (1/2)*(p*ν^(4/3:ℝ)*θ^(-(2/3:ℝ))*φ^(1/3:ℝ)):=by
  dsimp only
  let ν:=min θ σ
  have hν:0<ν:=lt_min hθ hσ
  let a:=H*p^2*ν^2*φ
  let b:=Real.sqrt p*ν/(θ*Real.sqrt H)
  have ha:0<a:=by dsimp only [a];positivity
  have hb:0<b:=by dsimp only [b];positivity
  have he (k:ℤ):min (a*((2:ℝ)^k)^(1:ℝ)) (b*((2:ℝ)^k)^(-(1/2:ℝ)))=
      min (H*(2:ℝ)^k*p^2*ν^2*φ) (Real.sqrt p*ν/(θ*Real.sqrt (H*(2:ℝ)^k))):=by
    rw [Real.rpow_one,Real.rpow_neg (zpow_pos (by norm_num:(0:ℝ)<2) k).le,
      ←Real.sqrt_eq_rpow,Real.sqrt_mul hH.le]
    dsimp only [a,b];congr 1 <;> ring
  have hs:=dyadic_power_min_summable ha.le hb.le (by norm_num:(0:ℝ)<1) (by norm_num:(0:ℝ)<1/2)
  have ht:=dyadic_balance ha hb (by norm_num:(0:ℝ)<1) (by norm_num:(0:ℝ)<1/2)
  simp_rw [he] at hs ht
  refine ⟨hs,?_⟩
  rw [show (1/2:ℝ)/(1+1/2)=1/3 by norm_num,
    show (1:ℝ)/(1+1/2)=2/3 by norm_num] at ht
  change _≤dyadicBalanceConstant 1 (1/2)*(a^(1/3:ℝ)*b^(2/3:ℝ)) at ht;dsimp only [a,b] at ht
  rwa [large_radius_magnetic_coefficient hH hp hν hθ hφ] at ht
def relativeCauchyConstant (C E Z:ℝ):ℝ:=31457280*C*Real.sqrt Z+10240*Real.sqrt Z*Real.sqrt (62914560*C*E)
lemma relativeCauchyConstant_nonneg {C E Z:ℝ} (hC:0≤C) :
  0≤relativeCauchyConstant C E Z:=by unfold relativeCauchyConstant;positivity
lemma relative_density_near_sqrt {C I p ν r φ:ℝ} (hC:0≤C) (hI:0≤I) (hp:0≤p) (_hν:0≤ν) (hr:0≤r) (hφ:0≤φ):Real.sqrt ((128*C*p^3*ν^2)^2*(576*I*r*φ^2))=3072*C*p^3*ν^2*Real.sqrt I*Real.sqrt r*φ:=by
  rw [Real.sqrt_mul (sq_nonneg _),Real.sqrt_sq (by positivity),
    show 576*I*r*φ^2=576*((I*r)*φ^2) by ring,
    Real.sqrt_mul (by norm_num:(0:ℝ)≤576),Real.sqrt_mul (mul_nonneg hI hr),
    Real.sqrt_mul hI,Real.sqrt_sq hφ]
  norm_num;ring
lemma relative_density_far_sqrt {C E p ν R r φ κ:ℝ} (hC:0≤C) (hE:0≤E) (hp:0<p) (hν:0<ν) (hR:0≤R) (hr:0<r) (hφ:0<φ) (hκ:0≤κ):Real.sqrt ((128*C*p^3*ν^2)*(491520*E*κ*R^2/(p*r*φ^2)))=Real.sqrt (62914560*C*E)*Real.sqrt κ*p*ν*R/(Real.sqrt r*φ):=by
  have he:(128*C*p^3*ν^2)*(491520*E*κ*R^2/(p*r*φ^2))=
      (62914560*C*E*κ)*p^2*ν^2*R^2/(r*φ^2):=by
    field_simp [hp.ne',hr.ne',hφ.ne'];ring
  rw [he,source_far_sqrt_mass (by positivity) hp hν hR hr hφ,
    Real.sqrt_mul (by positivity:0≤62914560*C*E)]
lemma relative_radius_cauchy_scalar {C E Z I p ν R r φ κ γ:ℝ} (hC:0≤C) (hE:0≤E) (hZ:0≤Z) (hI:0<I) (hp:0<p) (hν:0<ν) (hR:0≤R) (hr:0<r) (hφ:0<φ) (hκ:0≤κ) (hγ:0≤γ) :
    let D:=ENNReal.ofReal (128*C*p^3*ν^2)
    let H:=ENNReal.ofReal (576*I*r*φ^2)
    let O:=ENNReal.ofReal (491520*E*κ*R^2/(p*r*φ^2))
    ENNReal.ofReal (10240*γ/p)*((ENNReal.ofReal (Z*I))^(1/2:ℝ)*(min (D^2*H) (D*O))^(1/2:ℝ)) ≤
    ENNReal.ofReal (relativeCauchyConstant C E Z*min ((I*p^2*ν^2*φ*γ)*Real.sqrt r)
        ((Real.sqrt I*R*ν*Real.sqrt κ*γ/φ)/Real.sqrt r)):=by
  dsimp only
  let K:=relativeCauchyConstant C E Z
  have hK:0≤K:=relativeCauchyConstant_nonneg hC;rw [mul_min_of_nonneg _ _ hK,ENNReal.ofReal_min];apply le_min
  · calc
      _ ≤ ENNReal.ofReal (10240*γ/p)* ((ENNReal.ofReal (Z*I))^(1/2:ℝ)*
            ((ENNReal.ofReal (128*C*p^3*ν^2))^2*ENNReal.ofReal (576*I*r*φ^2))^(1/2:ℝ)):=by
        gcongr;exact min_le_left _ _
      _ = ENNReal.ofReal ((31457280*C*Real.sqrt Z)*
          ((I*p^2*ν^2*φ*γ)*Real.sqrt r)):=by
        rw [←ENNReal.ofReal_pow (by positivity:0≤128*C*p^3*ν^2),
          ←ENNReal.ofReal_mul (sq_nonneg _),
          ennreal_half_ofReal (by positivity),ennreal_half_ofReal (by positivity),
          relative_density_near_sqrt hC hI.le hp.le hν.le hr.le hφ.le,
          Real.sqrt_mul hZ,
          ←ENNReal.ofReal_mul (by positivity:0≤Real.sqrt Z*Real.sqrt I),
          ←ENNReal.ofReal_mul (by positivity:0≤10240*γ/p)]
        congr 1;have hIsq:Real.sqrt I*Real.sqrt I=I:=Real.mul_self_sqrt hI.le
        calc
          _ = 31457280*C*Real.sqrt Z*(Real.sqrt I*Real.sqrt I)*p^2*ν^2*φ*γ*Real.sqrt r := by
            field_simp [hp.ne'];ring
          _ = _ := by rw [hIsq]; ring
      _ ≤ _ := by
        apply ENNReal.ofReal_le_ofReal
        apply mul_le_mul_of_nonneg_right _ (by positivity)
        exact le_add_of_nonneg_right (by positivity)
  · calc
      _ ≤ ENNReal.ofReal (10240*γ/p)* ((ENNReal.ofReal (Z*I))^(1/2:ℝ)* ((ENNReal.ofReal (128*C*p^3*ν^2))*
              ENNReal.ofReal (491520*E*κ*R^2/(p*r*φ^2)))^(1/2:ℝ)):=by
        gcongr;exact min_le_right _ _
      _ = ENNReal.ofReal ((10240*Real.sqrt Z*Real.sqrt (62914560*C*E))*
          ((Real.sqrt I*R*ν*Real.sqrt κ*γ/φ)/Real.sqrt r)):=by
        rw [←ENNReal.ofReal_mul (by positivity:0≤128*C*p^3*ν^2),
          ennreal_half_ofReal (by positivity),ennreal_half_ofReal (by positivity),
          relative_density_far_sqrt hC hE hp hν hR hr hφ hκ,Real.sqrt_mul hZ,
          ←ENNReal.ofReal_mul (by positivity:0≤Real.sqrt Z*Real.sqrt I),
          ←ENNReal.ofReal_mul (by positivity:0≤10240*γ/p)]
        congr 1;field_simp [hp.ne',hφ.ne',(Real.sqrt_pos.mpr hr).ne']
      _ ≤ _ := by
        apply ENNReal.ofReal_le_ofReal
        apply mul_le_mul_of_nonneg_right _ (by positivity)
        exact le_add_of_nonneg_left (by positivity)
lemma capped_sqrt_radius_ennreal_sum {a b H K:ℝ} (ha:0≤a) (hb:0≤b) (hH:0<H) (hK:0≤K):(∑'n:ℕ,ENNReal.ofReal (K*min (a*Real.sqrt (H*cRep n)) (b/Real.sqrt (H*cRep n)))) ≤ ENNReal.ofReal (K*dyadicBalanceConstant (1/2) (1/2)*Real.sqrt (a*b)):=by
  let g:ℤ→ℝ:=fun k=>min (a*Real.sqrt (H*(2:ℝ)^k)) (b/Real.sqrt (H*(2:ℝ)^k))
  have hg0 (k:ℤ):0≤g k:=by dsimp [g];positivity
  have hg:=dyadic_sqrt_radius_balance ha hb hH
  have he (n:ℕ):cRep n=(2:ℝ)^(-(n:ℤ)):=by
    simp only [cRep,zpow_neg,zpow_natCast,inv_pow]
  have hinj:Function.Injective (fun n:ℕ=>-(n:ℤ)):=by
    intro a b hab
    exact_mod_cast neg_injective hab
  calc
    _ = ∑'n : ℕ,ENNReal.ofReal (K*g (-(n:ℤ))) := by
      apply tsum_congr;intro n;rw [he]
    _ ≤ ∑'k : ℤ,ENNReal.ofReal (K*g k) :=
      ENNReal.tsum_comp_le_tsum_of_injective hinj (fun k=>ENNReal.ofReal (K*g k))
    _ = ENNReal.ofReal (K*∑'k : ℤ,g k) := by
      rw [←ENNReal.ofReal_tsum_of_nonneg (fun k=>mul_nonneg hK (hg0 k)) (hg.1.mul_left K),tsum_mul_left]
    _ ≤ _ := by
      apply ENNReal.ofReal_le_ofReal
      simpa only [g,mul_assoc] using mul_le_mul_of_nonneg_left hg.2 hK
lemma Admissible.direct_source_large_radius_budget {d:Datum} (hd₀:Admissible d):∃ Cg Cb:ℝ,0 ≤ Cg ∧ 0 ≤ Cb ∧ ∀ (s:Solution) (T:ℝ) (F:PhaseFlowOn s.E s.B T),EnergyPrefix s T → 0 ≤ T → (∀ z,s.f (0,z)=d.f₀ z) → ∀ (zX:ReceiverCurve T) (S:Set Phase) (k:Fin 4→ℕ) (j:ℕ) (a b I w:ℝ),IsCompact S → tsupport (fun z=>s.f (0,z))⊆S → 0 ≤ a → b ≤ T → b-a ≤ I → 0 < I → I ≤ max 1 T*cRep (k 3) →
      let p:=sRep (k 0)
      let θ:=cRep (k 1)
      let φ:=cRep (k 2)
      let σ:=cRep j
      let r:=max 1 T*cRep (k 3)
      let X:=fun t=>(prefixCurve T zX t).1
      let V:=fun t=>(prefixCurve T zX t).2
      let B:=rRCB T w k j
      let E:=s.E_cap
      let Og:=ENNReal.ofReal (491520*E/(p*r*φ^2))
      let Ob:=ENNReal.ofReal (491520*I*E/(r^2*θ^2))
      let H:=ENNReal.ofReal (576*I*r*φ^2)
      let Dg:=ENNReal.ofReal (128*Cg*p^3*(min θ σ)^2)
      let Db:=ENNReal.ofReal (128*Cb*p^3*(min θ σ)^2)
      (∫⁻z:ConeCoordinate,pDSD s X V B z ∂pBM V B (Icc a b)) ≤
      ENNReal.ofReal (10240*φ/(p*θ^2))*((ENNReal.ofReal (20*I*E))^(1/2:ℝ)*(min (Dg^2*H) (Dg*Og))^(1/2:ℝ))+
      ENNReal.ofReal (10240/p)*
        ((ENNReal.ofReal (120*r*E))^(1/2:ℝ)*(min (Db^2*H) (Db*Ob))^(1/2:ℝ)):=by
  obtain ⟨Cg,Cb,hCg,hCb,hsource⟩:=hd₀.direct_source_two_budget_bound;refine ⟨Cg,Cb,hCg,hCb,?_⟩
  intro s T F hs hT h0 zX S k j a b I w hS hS0 ha hb hJI hI hIr;dsimp only
  let p:=sRep (k 0)
  let θ:=cRep (k 1)
  let φ:=cRep (k 2)
  let σ:=cRep j
  let r:=max 1 T*cRep (k 3)
  let B:=rRCB T w k j
  let X:=fun t=>(prefixCurve T zX t).1
  let V:=fun t=>(prefixCurve T zX t).2
  let E:=s.E_cap
  have hp:0<p:=by dsimp [p,sRep];positivity
  have hθ:0<θ:=cappedRepresentative_pos _;have hφ:0<φ:=cappedRepresentative_pos _;have hσ:0<σ:=cappedRepresentative_pos _;have hr:0<r:=mul_pos (zero_lt_one.trans_le (le_max_left _ _)) (cappedRepresentative_pos _)
  have hBmax:B.rmax=2*r:=by dsimp [B,rRCB,representativeClosedBin,r];ring
  have hBmin:B.rmin=r/2:=rfl;have hBDmin:B.Dmin=φ^2/2:=rfl;have hqlo:B.qmin=p/128:=rfl
  have hqhi:B.qmax≤p:=by change p/32≤p;linarith only [hp]
  have hE:0≤E:=hs.energy_nonneg;have hJ:Icc a b⊆Icc 0 T:=Icc_subset_Icc ha hb;have hC:Icc (max 0 (a-B.rmax)) (min T (b-B.rmin))⊆Icc 0 T:=Icc_subset_Icc (le_max_left _ _) (min_le_left _ _)
  have hR:0<B.rmin:=by rw [hBmin];positivity
  have hD:0<B.Dmin:=by rw [hBDmin];positivity
  have hangle (D:ℝ) (hD:D∈Icc B.Dmin B.Dmax):DyadicWindow 1 (k 2) (Real.sqrt (D/2)):=dyadicWindow_one_sqrt (k 2)
      (by simpa only [B,rRCB,representativeClosedBin,cRep,inv_pow] using hD.1)
      (by simpa only [B,rRCB,representativeClosedBin,cRep,inv_pow] using hD.2)
  have hn:=hsource s T F hs hT h0 zX B S a b I (p/128) p θ φ σ 1 (k 2)
    hS hS0 hJ hI (by positivity) hp hθ hφ hσ.le hR hD le_rfl hqhi
    le_rfl le_rfl le_rfl le_rfl le_rfl hangle
  let O:=coneOccupation F.flow zX T s.f
    (closedBinEulerian F.flow zX T B S a b (max 0 (a-B.rmax)) (min T (b-B.rmin)))/ENNReal.ofReal (B.rmin^2*B.Dmin)
  have hgO:O≤ENNReal.ofReal (491520*E/(p*r*φ^2)):=by
    have ho:=F.closedEulerian_crude_budget hs hT zX B hS hJ hJI hR.le (by rw [hqlo];positivity)
    have hc:ENNReal.ofReal (I+B.rmax)/ENNReal.ofReal B.qmin≤ENNReal.ofReal (384*r/p):=by
      rw [hBmax,hqlo,←ENNReal.ofReal_div_of_pos (by positivity:0<p/128)]
      apply ENNReal.ofReal_le_ofReal
      calc
        (I+2*r)/(p/128)≤(3*r)/(p/128):=by
          apply div_le_div_of_nonneg_right _ (by positivity)
          have hIr':I≤r:=hIr;linarith only [hIr']
        _ = _ := by ring
    have ho':=ho.trans (mul_le_mul' hc le_rfl)
    calc
      O ≤ (ENNReal.ofReal (384*r/p)*ENNReal.ofReal E)/ENNReal.ofReal (B.rmin^2*B.Dmin):=by
        simpa only [O,div_eq_mul_inv] using mul_le_mul' ho' (le_refl ((ENNReal.ofReal (B.rmin^2*B.Dmin))⁻¹))
      _ = ENNReal.ofReal (3072*E/(p*r*φ^2)) := by
        rw [hBmin,hBDmin,←ENNReal.ofReal_mul (by positivity:0≤384*r/p),
          ←ENNReal.ofReal_div_of_pos (by positivity:0<(r/2)^2*(φ^2/2))]
        congr 1;field_simp [hp.ne',hr.ne',hφ.ne'];ring
      _ ≤ _ := by apply ENNReal.ofReal_le_ofReal; gcongr; norm_num
  have hbO:O≤ENNReal.ofReal (491520*I*E/(r^2*θ^2)):=by
    have ho:=F.closedEulerian_angular_time_budget hs hT zX B hS hJ hC hR hθ hφ hI.le hJI
      le_rfl (by change 0<8*φ^2;positivity) le_rfl
    calc
      O ≤ (ENNReal.ofReal (16*I*φ^2/θ^2)*ENNReal.ofReal E)/ENNReal.ofReal (B.rmin^2*B.Dmin):=by
        simpa only [O,div_eq_mul_inv] using mul_le_mul' ho (le_refl ((ENNReal.ofReal (B.rmin^2*B.Dmin))⁻¹))
      _ = ENNReal.ofReal (128*I*E/(r^2*θ^2)) := by
        rw [hBmin,hBDmin,←ENNReal.ofReal_mul (by positivity:0≤16*I*φ^2/θ^2),
          ←ENNReal.ofReal_div_of_pos (by positivity:0<(r/2)^2*(φ^2/2))]
        congr 1;field_simp [hr.ne',hφ.ne',hθ.ne'];ring
      _ ≤ _ := by apply ENNReal.ofReal_le_ofReal; gcongr; norm_num
  have hvolume:volume (Icc a b)*ENNReal.ofReal (B.rmax-B.rmin)*ENNReal.ofReal (384*φ^2) ≤
      ENNReal.ofReal (576*I*r*φ^2):=by
    rw [Real.volume_Icc,hBmax,hBmin]
    calc
      _ ≤ ENNReal.ofReal I*ENNReal.ofReal (2*r-r/2)*ENNReal.ofReal (384*φ^2) := by gcongr
      _ = _ := by
        rw [←ENNReal.ofReal_mul hI.le,←ENNReal.ofReal_mul (mul_nonneg hI.le (by linarith:0≤2*r-r/2))]
        congr 1;ring
  have hgood:ENNReal.ofReal I*gFB s X (fun t=>velocity (V t)) 1 a b I (k 2) ≤
      ENNReal.ofReal (20*I*E):=by
    have hh:=(ENNReal.le_tsum (k 2)).trans
      (hs.goodFieldBudget_uniform X (fun t=>velocity (V t)) 1 hJ hI hJI)
    calc
      _ ≤ ENNReal.ofReal I*((4*1+1:ℕ)*ENNReal.ofReal (4*E)) := mul_le_mul' le_rfl hh
      _ = _ := by
        change ENNReal.ofReal I*(5*ENNReal.ofReal (4*E))=_
        rw [←ENNReal.ofReal_ofNat (n:=5),←ENNReal.ofReal_mul (by norm_num:(0:ℝ)≤5),
          ←ENNReal.ofReal_mul hI.le]
        congr 1;ring
  have hmag:ENNReal.ofReal (2*I)*mFB s F.flow zX T 1
      (max 0 (a-B.rmax)) (min T (b-B.rmin)) I (k 2) ≤ ENNReal.ofReal (40*(I+2*r)*E):=by
    have hsub:Icc (max 0 (a-B.rmax)) (min T (b-B.rmin))⊆Icc 0 T:=Icc_subset_Icc (le_max_left _ _) (min_le_left _ _)
    have hh:min T (b-B.rmin)-max 0 (a-B.rmax) ≤ (1+2*r/I)*I:=by
      have hb':=min_le_right T (b-B.rmin);have ha':=le_max_right 0 (a-B.rmax);rw [hBmax] at ha';rw [hBmin] at hb'
      have he:(1+2*r/I)*I=I+2*r:=by field_simp
      rw [hBmin,hBmax,he];linarith only [hJI,hb',ha',hr]
    have hh:=(ENNReal.le_tsum (k 2)).trans
      (hs.magneticFieldBudget_uniform F.flow zX 1 hsub hI (by positivity:0≤1+2*r/I) hh)
    calc
      _ ≤ ENNReal.ofReal (2*I)*((2*(4*1+1):ℕ)*ENNReal.ofReal (1+2*r/I)*ENNReal.ofReal (2*E)) := mul_le_mul' le_rfl hh
      _ = _ := by
        change ENNReal.ofReal (2*I)*(10*ENNReal.ofReal (1+2*r/I)*ENNReal.ofReal (2*E))=_
        rw [←ENNReal.ofReal_ofNat (n:=10),←ENNReal.ofReal_mul (by norm_num:(0:ℝ)≤10),
          ←ENNReal.ofReal_mul (by positivity:0≤10*(1+2*r/I)),
          ←ENNReal.ofReal_mul (by positivity:0≤2*I)]
        congr 1;field_simp [hI.ne'];ring
  have hmag':ENNReal.ofReal (40*(I+2*r)*E)≤ENNReal.ofReal (120*r*E):=by
    apply ENNReal.ofReal_le_ofReal;have hIr':I≤r:=hIr;nlinarith only [mul_nonneg (sub_nonneg.mpr hIr') hE]
  have heG:80*φ/(p/128*θ^2)=10240*φ/(p*θ^2):=by ring
  have heB:80/(p/128)=10240/p:=by ring
  dsimp only at hn;rw [heG,heB] at hn;apply hn.trans;apply add_le_add
  · apply mul_le_mul' le_rfl
    apply mul_le_mul' (ENNReal.rpow_le_rpow hgood (by norm_num))
    apply ENNReal.rpow_le_rpow _ (by norm_num)
    exact min_le_min (mul_le_mul' le_rfl hvolume) (mul_le_mul' le_rfl hgO)
  · apply mul_le_mul' le_rfl
    apply mul_le_mul' (ENNReal.rpow_le_rpow (hmag.trans hmag') (by norm_num))
    apply ENNReal.rpow_le_rpow _ (by norm_num)
    exact min_le_min (mul_le_mul' le_rfl hvolume) (mul_le_mul' le_rfl hbO)
lemma relative_radius_cauchy_near {C E Z I p ν r φ γ:ℝ} (hC:0≤C) (hZ:0≤Z) (hI:0<I) (hp:0<p) (hν:0≤ν) (hr:0≤r) (hφ:0≤φ) (hγ:0≤γ):ENNReal.ofReal (10240*γ/p)*((ENNReal.ofReal (Z*I))^(1/2:ℝ)*((ENNReal.ofReal (128*C*p^3*ν^2))^2*ENNReal.ofReal (576*I*r*φ^2))^(1/2:ℝ)) ≤ ENNReal.ofReal (relativeCauchyConstant C E Z*(I*p^2*ν^2*φ*γ)*Real.sqrt r):=by
  calc
    _ = ENNReal.ofReal ((31457280*C*Real.sqrt Z)*(I*p^2*ν^2*φ*γ)*Real.sqrt r) := by
      rw [←ENNReal.ofReal_pow (by positivity:0≤128*C*p^3*ν^2),
        ←ENNReal.ofReal_mul (sq_nonneg _),
        ennreal_half_ofReal (by positivity),ennreal_half_ofReal (by positivity),
        relative_density_near_sqrt hC hI.le hp.le hν hr hφ,
        Real.sqrt_mul hZ,
        ←ENNReal.ofReal_mul (by positivity:0≤Real.sqrt Z*Real.sqrt I),
        ←ENNReal.ofReal_mul (by positivity:0≤10240*γ/p)]
      congr 1;have hIsq:Real.sqrt I*Real.sqrt I=I:=Real.mul_self_sqrt hI.le
      calc
        _ = 31457280*C*Real.sqrt Z*(Real.sqrt I*Real.sqrt I)*p^2*ν^2*φ*γ*Real.sqrt r := by
          field_simp [hp.ne'];ring
        _ = _ := by rw [hIsq]; ring
    _ ≤ _ := by
      apply ENNReal.ofReal_le_ofReal;apply mul_le_mul_of_nonneg_right _ (Real.sqrt_nonneg _)
      apply mul_le_mul_of_nonneg_right _ (by positivity)
      exact le_add_of_nonneg_right (by positivity)
lemma Admissible.direct_source_short_near {d:Datum} (hd₀:Admissible d):∃ Cg Cb:ℝ,0 ≤ Cg ∧ 0 ≤ Cb ∧ ∀ (s:Solution) (T:ℝ) (F:PhaseFlowOn s.E s.B T),EnergyPrefix s T → 0 ≤ T → (∀ z,s.f (0,z)=d.f₀ z) → ∀ (zX:ReceiverCurve T) (S:Set Phase) (k:Fin 4→ℕ) (j:ℕ) (a b I w:ℝ),IsCompact S → tsupport (fun z=>s.f (0,z))⊆S → 0 ≤ a → b ≤ T → b-a ≤ I → 0 < I → max 1 T*cRep (k 3)≤I →
      let p:=sRep (k 0)
      let θ:=cRep (k 1)
      let φ:=cRep (k 2)
      let σ:=cRep j
      let ν:=min θ σ
      let r:=max 1 T*cRep (k 3)
      let X:=fun t=>(prefixCurve T zX t).1
      let V:=fun t=>(prefixCurve T zX t).2
      let B:=rRCB T w k j
      let E:=s.E_cap
      let Kg:=relativeCauchyConstant Cg E (20*E)
      let Kb:=relativeCauchyConstant Cb E (120*E)
      (∫⁻z:ConeCoordinate,pDSD s X V B z ∂pBM V B (Icc a b)) ≤
      ENNReal.ofReal ((Kg*(I*p^2*ν^2*φ^2/θ^2)+Kb*(I*p^2*ν^2*φ))*Real.sqrt r):=by
  obtain ⟨Cg,Cb,hCg,hCb,hsource⟩:=hd₀.direct_source_two_budget_bound;refine ⟨Cg,Cb,hCg,hCb,?_⟩
  intro s T F hs hT h0 zX S k j a b I w hS hS0 ha hb hJI hI hrI;dsimp only
  let p:=sRep (k 0)
  let θ:=cRep (k 1)
  let φ:=cRep (k 2)
  let σ:=cRep j
  let r:=max 1 T*cRep (k 3)
  let B:=rRCB T w k j
  let X:=fun t=>(prefixCurve T zX t).1
  let V:=fun t=>(prefixCurve T zX t).2
  let E:=s.E_cap
  have hp:0<p:=by dsimp [p,sRep];positivity
  have hθ:0<θ:=cappedRepresentative_pos _;have hφ:0<φ:=cappedRepresentative_pos _;have hσ:0<σ:=cappedRepresentative_pos _;have hr:0<r:=mul_pos (zero_lt_one.trans_le (le_max_left _ _)) (cappedRepresentative_pos _)
  have hBmax:B.rmax=2*r:=by dsimp [B,rRCB,representativeClosedBin,r];ring
  have hBmin:B.rmin=r/2:=rfl;have hBDmin:B.Dmin=φ^2/2:=rfl;have hqlo:B.qmin=p/128:=rfl
  have hqhi:B.qmax≤p:=by change p/32≤p;linarith only [hp]
  have hE:0≤E:=hs.energy_nonneg;have hJ:Icc a b⊆Icc 0 T:=Icc_subset_Icc ha hb;have hC:Icc (max 0 (a-B.rmax)) (min T (b-B.rmin))⊆Icc 0 T:=Icc_subset_Icc (le_max_left _ _) (min_le_left _ _)
  have hR:0<B.rmin:=by rw [hBmin];positivity
  have hD:0<B.Dmin:=by rw [hBDmin];positivity
  have hangle (D:ℝ) (hD:D∈Icc B.Dmin B.Dmax):DyadicWindow 1 (k 2) (Real.sqrt (D/2)):=dyadicWindow_one_sqrt (k 2)
      (by simpa only [B,rRCB,representativeClosedBin,cRep,inv_pow] using hD.1)
      (by simpa only [B,rRCB,representativeClosedBin,cRep,inv_pow] using hD.2)
  have hn:=hsource s T F hs hT h0 zX B S a b I (p/128) p θ φ σ 1 (k 2)
    hS hS0 hJ hI (by positivity) hp hθ hφ hσ.le hR hD le_rfl hqhi
    le_rfl le_rfl le_rfl le_rfl le_rfl hangle
  have hvolume:volume (Icc a b)*ENNReal.ofReal (B.rmax-B.rmin)*ENNReal.ofReal (384*φ^2) ≤
      ENNReal.ofReal (576*I*r*φ^2):=by
    rw [Real.volume_Icc,hBmax,hBmin]
    calc
      _ ≤ ENNReal.ofReal I*ENNReal.ofReal (2*r-r/2)*ENNReal.ofReal (384*φ^2) := by gcongr
      _ = _ := by
        rw [←ENNReal.ofReal_mul hI.le,←ENNReal.ofReal_mul (mul_nonneg hI.le (by linarith:0≤2*r-r/2))]
        congr 1;ring
  have hgood:ENNReal.ofReal I*gFB s X (fun t=>velocity (V t)) 1 a b I (k 2) ≤
      ENNReal.ofReal (20*I*E):=by
    have hh:=(ENNReal.le_tsum (k 2)).trans
      (hs.goodFieldBudget_uniform X (fun t=>velocity (V t)) 1 hJ hI hJI)
    calc
      _ ≤ ENNReal.ofReal I*((4*1+1:ℕ)*ENNReal.ofReal (4*E)) := mul_le_mul' le_rfl hh
      _ = _ := by
        change ENNReal.ofReal I*(5*ENNReal.ofReal (4*E))=_
        rw [←ENNReal.ofReal_ofNat (n:=5),←ENNReal.ofReal_mul (by norm_num:(0:ℝ)≤5),
          ←ENNReal.ofReal_mul hI.le]
        congr 1;ring
  have hmag:ENNReal.ofReal (2*I)*mFB s F.flow zX T 1
      (max 0 (a-B.rmax)) (min T (b-B.rmin)) I (k 2) ≤ ENNReal.ofReal (40*(I+2*r)*E):=by
    have hsub:Icc (max 0 (a-B.rmax)) (min T (b-B.rmin))⊆Icc 0 T:=Icc_subset_Icc (le_max_left _ _) (min_le_left _ _)
    have hh:min T (b-B.rmin)-max 0 (a-B.rmax) ≤ (1+2*r/I)*I:=by
      have hb':=min_le_right T (b-B.rmin);have ha':=le_max_right 0 (a-B.rmax);rw [hBmax] at ha';rw [hBmin] at hb'
      have he:(1+2*r/I)*I=I+2*r:=by field_simp
      rw [hBmin,hBmax,he];linarith only [hJI,hb',ha',hr]
    have hh:=(ENNReal.le_tsum (k 2)).trans
      (hs.magneticFieldBudget_uniform F.flow zX 1 hsub hI (by positivity:0≤1+2*r/I) hh)
    calc
      _ ≤ ENNReal.ofReal (2*I)*((2*(4*1+1):ℕ)*ENNReal.ofReal (1+2*r/I)*ENNReal.ofReal (2*E)) := mul_le_mul' le_rfl hh
      _ = _ := by
        change ENNReal.ofReal (2*I)*(10*ENNReal.ofReal (1+2*r/I)*ENNReal.ofReal (2*E))=_
        rw [←ENNReal.ofReal_ofNat (n:=10),←ENNReal.ofReal_mul (by norm_num:(0:ℝ)≤10),
          ←ENNReal.ofReal_mul (by positivity:0≤10*(1+2*r/I)),
          ←ENNReal.ofReal_mul (by positivity:0≤2*I)]
        congr 1;field_simp [hI.ne'];ring
  have hmag':ENNReal.ofReal (40*(I+2*r)*E)≤ENNReal.ofReal (120*I*E):=by
    apply ENNReal.ofReal_le_ofReal;have hrI':r≤I:=hrI;nlinarith only [mul_nonneg (sub_nonneg.mpr hrI') hE]
  have heG:80*φ/(p/128*θ^2)=10240*φ/(p*θ^2):=by ring
  have heB:80/(p/128)=10240/p:=by ring
  dsimp only at hn;rw [heG,heB] at hn
  have hnear:=hn.trans (add_le_add
    (mul_le_mul' le_rfl (mul_le_mul' (ENNReal.rpow_le_rpow hgood (by norm_num))
      (ENNReal.rpow_le_rpow ((min_le_left _ _).trans (mul_le_mul' le_rfl hvolume)) (by norm_num))))
    (mul_le_mul' le_rfl (mul_le_mul' (ENNReal.rpow_le_rpow (hmag.trans hmag') (by norm_num))
      (ENNReal.rpow_le_rpow ((min_le_left _ _).trans (mul_le_mul' le_rfl hvolume)) (by norm_num)))))
  let ν:=min θ σ
  have hν:0≤ν:=(lt_min hθ hσ).le
  have hg:=relative_radius_cauchy_near (E:=E) hCg (show 0≤20*E by positivity)
    hI hp hν hr.le hφ.le (show 0≤φ/θ^2 by positivity)
  have hm:=relative_radius_cauchy_near (E:=E) hCb (show 0≤120*E by positivity)
    hI hp hν hr.le hφ.le (show 0≤(1:ℝ) by norm_num)
  have heγ:10240*(φ/θ^2)/p=10240*φ/(p*θ^2):=by ring
  have hea:I*p^2*ν^2*φ*(φ/θ^2)=I*p^2*ν^2*φ^2/θ^2:=by ring
  rw [heγ,hea,show (20*E)*I=20*I*E by ring] at hg
  simp only [mul_one] at hm
  rw [show (120*E)*I=120*I*E by ring] at hm
  have hG0:0≤relativeCauchyConstant Cg E (20*E)*(I*p^2*ν^2*φ^2/θ^2)*Real.sqrt r :=
    mul_nonneg (mul_nonneg (relativeCauchyConstant_nonneg hCg) (by positivity)) (Real.sqrt_nonneg _)
  have hB0:0≤relativeCauchyConstant Cb E (120*E)*(I*p^2*ν^2*φ)*Real.sqrt r :=
    mul_nonneg (mul_nonneg (relativeCauchyConstant_nonneg hCb) (by positivity)) (Real.sqrt_nonneg _)
  apply hnear.trans
  calc
    _ ≤ ENNReal.ofReal (relativeCauchyConstant Cg E (20*E)*(I*p^2*ν^2*φ^2/θ^2)*Real.sqrt r)+ ENNReal.ofReal (relativeCauchyConstant Cb E (120*E)*(I*p^2*ν^2*φ)*Real.sqrt r) := add_le_add hg hm
    _ = _ := by rw [←ENNReal.ofReal_add hG0 hB0]; congr 1; ring
lemma large_radius_magnetic_relative_sum {p θ φ K:ℝ} (hp:0≤p) (hθ:0<θ) (hφ:0≤φ) (hK:0<K) (S:Finset ℕ) (hS:∀j∈S,cRep j≤K*θ):∑j∈S,p*(min θ (cRep j))^(4/3:ℝ)*θ^(-(2/3:ℝ))*φ^(1/3:ℝ)≤ (1-((2:ℝ)⁻¹)^(4/3:ℝ))⁻¹*K^(4/3:ℝ)*p*θ^(2/3:ℝ)*φ^(1/3:ℝ):=by
  have hsum:=capped_positive_power_sum_unscaled (mul_pos hK hθ) (by norm_num:(0:ℝ)<4/3) S hS
  have he:(K*θ)^(4/3:ℝ)*θ^(-(2/3:ℝ))=K^(4/3:ℝ)*θ^(2/3:ℝ):=by
    rw [Real.mul_rpow hK.le hθ.le,mul_assoc,←Real.rpow_add hθ];congr 2;norm_num
  calc
    _ ≤ ∑j∈S,p*(cRep j)^(4/3:ℝ)*θ^(-(2/3:ℝ))*φ^(1/3:ℝ) := by
      apply Finset.sum_le_sum;intro j hj
      have hm:=Real.rpow_le_rpow (le_min hθ.le (cappedRepresentative_pos j).le)
        (min_le_right θ (cRep j)) (by norm_num:(0:ℝ)≤4/3)
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hm hp) (Real.rpow_nonneg hθ.le _)) (Real.rpow_nonneg hφ _)
    _ = p*(∑j∈S,(cRep j)^(4/3:ℝ))*θ^(-(2/3:ℝ))*φ^(1/3:ℝ) := by
      simp only [Finset.sum_mul,Finset.mul_sum]
    _ ≤ p*((1-((2:ℝ)⁻¹)^(4/3:ℝ))⁻¹*(K*θ)^(4/3:ℝ))*θ^(-(2/3:ℝ))*φ^(1/3:ℝ) := by
      gcongr
    _ = _ := by
      calc
        _ = (1-((2:ℝ)⁻¹)^(4/3:ℝ))⁻¹*p*((K*θ)^(4/3:ℝ)*θ^(-(2/3:ℝ)))*φ^(1/3:ℝ) := by ring
        _ = _ := by rw [he]; ring
lemma physical_relative_remaining_upper {T w t r κ:ℝ} {V:ℝ→Vec} {J:Set ℝ} {k:Fin 4→ℕ} {j:ℕ} {n:Sphere} {v:Vec} (hκ:0≤κ) (hsector:cRep (k 2)≤κ*cRep (k 1)) (hb:(t,r,n)∈physicalBinBase V (rRCB T w k j) J) (hv:v∈cBMS (rRCB T w k j) n.1 (velocity (V t))):cRep j≤8*(1+κ)*cRep (k 1):=by
 exact cone_relative_bin_upper (v:=v) (w:=V t) (n:=n.1) (sphere_norm n) (cappedRepresentative_pos (k 1)).le (cappedRepresentative_pos (k 2)).le (cappedRepresentative_pos j).le hκ hsector hv.2.1.1 hv.2.1.2 hb.2.2.2.2.1 hb.2.2.2.2.2 hv.2.2.1 hv.2.2.2
lemma relative_density_time_far_sqrt {C E I p ν r θ:ℝ} (hC:0≤C) (hE:0≤E) (hI:0≤I) (hp:0<p) (hν:0≤ν) (hr:0<r) (hθ:0<θ):Real.sqrt ((128*C*p^3*ν^2)*(491520*I*E/(r^2*θ^2)))=Real.sqrt (62914560*C*E)*p*Real.sqrt p*ν*Real.sqrt I/(r*θ):=by
  have he:(128*C*p^3*ν^2)*(491520*I*E/(r^2*θ^2))=
      (62914560*C*E)*p^2*p*ν^2*I/(r*θ)^2:=by ring
  rw [he,Real.sqrt_div (by positivity),Real.sqrt_sq (mul_nonneg hr.le hθ.le),
    Real.sqrt_mul (by positivity:0≤62914560*C*E*p^2*p*ν^2),
    Real.sqrt_mul (by positivity:0≤62914560*C*E*p^2*p),Real.sqrt_sq hν,
    Real.sqrt_mul (by positivity:0≤62914560*C*E*p^2),
    Real.sqrt_mul (by positivity:0≤62914560*C*E),Real.sqrt_sq hp.le]
lemma relative_large_magnetic_cauchy_scalar {C E Z I p ν r φ θ:ℝ} (hC:0≤C) (hE:0≤E) (hZ:0≤Z) (hI:0<I) (hp:0<p) (hν:0≤ν) (hr:0<r) (hφ:0≤φ) (hθ:0<θ) :
    let D:=ENNReal.ofReal (128*C*p^3*ν^2)
    let H:=ENNReal.ofReal (576*I*r*φ^2)
    let O:=ENNReal.ofReal (491520*I*E/(r^2*θ^2))
    ENNReal.ofReal (10240/p)*((ENNReal.ofReal (Z*r))^(1/2:ℝ)*(min (D^2*H) (D*O))^(1/2:ℝ)) ≤
    ENNReal.ofReal (relativeCauchyConstant C E Z*Real.sqrt I*
      min (r*p^2*ν^2*φ) (Real.sqrt p*ν/(θ*Real.sqrt r))):=by
  dsimp only
  let K:=relativeCauchyConstant C E Z
  have hK:0≤K:=relativeCauchyConstant_nonneg hC;rw [mul_min_of_nonneg _ _ (mul_nonneg hK (Real.sqrt_nonneg _)),ENNReal.ofReal_min];apply le_min
  · calc
      _ ≤ ENNReal.ofReal (10240/p)* ((ENNReal.ofReal (Z*r))^(1/2:ℝ)*
            ((ENNReal.ofReal (128*C*p^3*ν^2))^2*ENNReal.ofReal (576*I*r*φ^2))^(1/2:ℝ)):=by
        gcongr;exact min_le_left _ _
      _ = ENNReal.ofReal ((31457280*C*Real.sqrt Z)*Real.sqrt I*(r*p^2*ν^2*φ)) := by
        rw [←ENNReal.ofReal_pow (by positivity:0≤128*C*p^3*ν^2),
          ←ENNReal.ofReal_mul (sq_nonneg _),
          ennreal_half_ofReal (by positivity),ennreal_half_ofReal (by positivity),
          relative_density_near_sqrt hC hI.le hp.le hν hr.le hφ,
          Real.sqrt_mul hZ,
          ←ENNReal.ofReal_mul (by positivity:0≤Real.sqrt Z*Real.sqrt r),
          ←ENNReal.ofReal_mul (by positivity:0≤10240/p)]
        congr 1;have hrsq:Real.sqrt r*Real.sqrt r=r:=Real.mul_self_sqrt hr.le
        calc
          _ = 31457280*C*Real.sqrt Z*Real.sqrt I*(Real.sqrt r*Real.sqrt r)*p^2*ν^2*φ := by
            field_simp [hp.ne'];ring
          _ = _ := by rw [hrsq]; ring
      _ ≤ _ := by
        apply ENNReal.ofReal_le_ofReal
        apply mul_le_mul_of_nonneg_right _ (by positivity)
        apply mul_le_mul_of_nonneg_right _ (Real.sqrt_nonneg _)
        exact le_add_of_nonneg_right (by positivity)
  · calc
      _ ≤ ENNReal.ofReal (10240/p)* ((ENNReal.ofReal (Z*r))^(1/2:ℝ)* ((ENNReal.ofReal (128*C*p^3*ν^2))*
              ENNReal.ofReal (491520*I*E/(r^2*θ^2)))^(1/2:ℝ)):=by
        gcongr;exact min_le_right _ _
      _ = ENNReal.ofReal ((10240*Real.sqrt Z*Real.sqrt (62914560*C*E))*Real.sqrt I*
          (Real.sqrt p*ν/(θ*Real.sqrt r))):=by
        rw [←ENNReal.ofReal_mul (by positivity:0≤128*C*p^3*ν^2),
          ennreal_half_ofReal (by positivity),ennreal_half_ofReal (by positivity),
          relative_density_time_far_sqrt hC hE hI.le hp hν hr hθ,Real.sqrt_mul hZ,
          ←ENNReal.ofReal_mul (by positivity:0≤Real.sqrt Z*Real.sqrt r),
          ←ENNReal.ofReal_mul (by positivity:0≤10240/p)]
        congr 1;have hrsq:Real.sqrt r*Real.sqrt r=r:=Real.mul_self_sqrt hr.le;field_simp [hp.ne',hr.ne',hθ.ne',(Real.sqrt_pos.mpr hr).ne'];rw [Real.sq_sqrt hr.le];ring
      _ ≤ _ := by
        apply ENNReal.ofReal_le_ofReal
        apply mul_le_mul_of_nonneg_right _ (by positivity)
        apply mul_le_mul_of_nonneg_right _ (Real.sqrt_nonneg _)
        exact le_add_of_nonneg_left (by positivity)
lemma Admissible.direct_source_large_radius {d:Datum} (hd₀:Admissible d):∃ Cg Cb:ℝ,0 ≤ Cg ∧ 0 ≤ Cb ∧ ∀ (s:Solution) (T:ℝ) (F:PhaseFlowOn s.E s.B T),EnergyPrefix s T → 0 ≤ T → (∀ z,s.f (0,z)=d.f₀ z) → ∀ (zX:ReceiverCurve T) (S:Set Phase) (k:Fin 4→ℕ) (j:ℕ) (a b I w:ℝ),IsCompact S → tsupport (fun z=>s.f (0,z))⊆S → 0 ≤ a → b ≤ T → b-a ≤ I → 0 < I → I ≤ max 1 T*cRep (k 3) →
      let p:=sRep (k 0)
      let θ:=cRep (k 1)
      let φ:=cRep (k 2)
      let σ:=cRep j
      let r:=max 1 T*cRep (k 3)
      let X:=fun t=>(prefixCurve T zX t).1
      let V:=fun t=>(prefixCurve T zX t).2
      let B:=rRCB T w k j
      let E:=s.E_cap
      let ν:=min θ σ
      let Kg:=relativeCauchyConstant Cg E (20*E)
      let Kb:=relativeCauchyConstant Cb E (120*E)
      (∫⁻z:ConeCoordinate,pDSD s X V B z ∂pBM V B (Icc a b)) ≤
      ENNReal.ofReal (Kg*min ((I*p^2*ν^2*φ^2/θ^2)*Real.sqrt r) ((Real.sqrt I*ν/θ^2)/Real.sqrt r)+
      Kb*Real.sqrt I*min (r*p^2*ν^2*φ) (Real.sqrt p*ν/(θ*Real.sqrt r))):=by
  obtain ⟨Cg,Cb,hCg,hCb,hsource⟩:=hd₀.direct_source_large_radius_budget;refine ⟨Cg,Cb,hCg,hCb,?_⟩
  intro s T F hs hT h0 zX S k j a b I w hS hS0 ha hb hJI hI hIr;have hn:=hsource s T F hs hT h0 zX S k j a b I w hS hS0 ha hb hJI hI hIr;dsimp only at hn ⊢
  let p:=sRep (k 0)
  let θ:=cRep (k 1)
  let φ:=cRep (k 2)
  let σ:=cRep j
  let r:=max 1 T*cRep (k 3)
  let ν:=min θ σ
  let E:=s.E_cap
  have hp:0<p:=by dsimp [p,sRep];positivity
  have hθ:0<θ:=cappedRepresentative_pos _;have hφ:0<φ:=cappedRepresentative_pos _;have hσ:0<σ:=cappedRepresentative_pos _;have hν:0<ν:=lt_min hθ hσ;have hr:0<r:=mul_pos (zero_lt_one.trans_le (le_max_left _ _)) (cappedRepresentative_pos _);have hE:0≤E:=hs.energy_nonneg
  have hg:=relative_radius_cauchy_scalar hCg hE (show 0≤20*E by positivity) hI hp hν
    (show 0≤(1:ℝ) by norm_num) hr hφ (show 0≤(1:ℝ) by norm_num)
    (show 0≤φ/θ^2 by positivity)
  dsimp only at hg;simp only [one_pow,mul_one,Real.sqrt_one] at hg
  have heγ:10240*(φ/θ^2)/p=10240*φ/(p*θ^2):=by ring
  have hea:I*p^2*ν^2*φ*(φ/θ^2)=I*p^2*ν^2*φ^2/θ^2:=by ring
  have heb:Real.sqrt I*ν*(φ/θ^2)/φ=Real.sqrt I*ν/θ^2:=by field_simp [hφ.ne']
  rw [heγ,hea,heb,show (20*E)*I=20*I*E by ring] at hg
  have hm:=relative_large_magnetic_cauchy_scalar hCb hE (show 0≤120*E by positivity)
    hI hp hν.le hr hφ.le hθ
  dsimp only at hm
  rw [show (120*E)*r=120*r*E by ring] at hm
  have hG0:0≤relativeCauchyConstant Cg E (20*E)*
      min ((I*p^2*ν^2*φ^2/θ^2)*Real.sqrt r) ((Real.sqrt I*ν/θ^2)/Real.sqrt r) :=
    mul_nonneg (relativeCauchyConstant_nonneg hCg) (le_min (by positivity) (by positivity))
  have hB0:0≤relativeCauchyConstant Cb E (120*E)*Real.sqrt I*
      min (r*p^2*ν^2*φ) (Real.sqrt p*ν/(θ*Real.sqrt r)) :=
    mul_nonneg (mul_nonneg (relativeCauchyConstant_nonneg hCb) (Real.sqrt_nonneg _))
      (le_min (by positivity) (by positivity))
  exact hn.trans ((add_le_add hg hm).trans_eq (ENNReal.ofReal_add hG0 hB0).symm)
lemma capped_short_sqrt_radius_sum {H R K:ℝ} (hH:0<H) (hR:0<R) (hK:0≤K) :
    (∑'n:ℕ,if H*cRep n≤R then
      ENNReal.ofReal (K*Real.sqrt (H*cRep n)) else 0) ≤
    ENNReal.ofReal (K*(1-((2:ℝ)⁻¹)^(1/2:ℝ))⁻¹*Real.sqrt R):=by
  classical
  apply ENNReal.tsum_le_of_sum_range_le;intro N
  let S:=(Finset.range N).filter (fun n=>H*cRep n≤R)
  have hS:∀n∈S,cRep n≤R/H:=by
    intro n hn
    exact (le_div_iff₀ hH).mpr (by simpa only [mul_comm] using (Finset.mem_filter.mp hn).2)
  have hh:=capped_positive_power_sum_unscaled (div_pos hR hH) (by norm_num:(0:ℝ)<1/2) S hS
  have he (n:ℕ):Real.sqrt (H*cRep n)=
      Real.sqrt H*(cRep n)^(1/2:ℝ):=by
    rw [Real.sqrt_mul hH.le,Real.sqrt_eq_rpow (cRep n)]
  calc
    _ = ∑n∈S,ENNReal.ofReal (K*Real.sqrt (H*cRep n)) := by
      simp only [S,Finset.sum_filter]
    _ = ENNReal.ofReal (K*Real.sqrt H*(∑n∈S,(cRep n)^(1/2:ℝ))) := by
      rw [←ENNReal.ofReal_sum_of_nonneg (fun n hn=>mul_nonneg hK (Real.sqrt_nonneg _))]
      simp only [he,←mul_assoc,Finset.mul_sum]
    _ ≤ ENNReal.ofReal (K*Real.sqrt H*((1-((2:ℝ)⁻¹)^(1/2:ℝ))⁻¹*(R/H)^(1/2:ℝ))) := by
      apply ENNReal.ofReal_le_ofReal;exact mul_le_mul_of_nonneg_left hh (mul_nonneg hK (Real.sqrt_nonneg _))
    _ = _ := by
      rw [←Real.sqrt_eq_rpow (R/H),Real.sqrt_div hR.le];congr 1;field_simp [(Real.sqrt_pos.mpr hH).ne']
lemma Admissible.direct_source_short_near_sum {d:Datum} (hd₀:Admissible d):∃ Cg Cb:ℝ,0 ≤ Cg ∧ 0 ≤ Cb ∧ ∀ (s:Solution) (T:ℝ) (F:PhaseFlowOn s.E s.B T),EnergyPrefix s T → 0 ≤ T → (∀ z,s.f (0,z)=d.f₀ z) → ∀ (zX:ReceiverCurve T) (S:Set Phase) (np nθ nφ j:ℕ) (a b I w:ℝ),IsCompact S → tsupport (fun z=>s.f (0,z))⊆S → 0 ≤ a → b ≤ T → b-a ≤ I → 0 < I →
   let p:=sRep np
   let θ:=cRep nθ
   let φ:=cRep nφ
   let σ:=cRep j
   let ν:=min θ σ
   let X:=fun t=>(prefixCurve T zX t).1
   let V:=fun t=>(prefixCurve T zX t).2
   let B:=fun nr=>rRCB T w ![np,nθ,nφ,nr] j
   let E:=s.E_cap
   let Kg:=relativeCauchyConstant Cg E (20*E)
   let Kb:=relativeCauchyConstant Cb E (120*E)
   (∑'nr:ℕ,if max 1 T*cRep nr≤I then
    ∫⁻z:ConeCoordinate,pDSD s X V (B nr) z
     ∂pBM V (B nr) (Icc a b) else 0) ≤
   ENNReal.ofReal ((Kg*(I*p^2*ν^2*φ^2/θ^2)+Kb*(I*p^2*ν^2*φ))*
    (1-((2:ℝ)⁻¹)^(1/2:ℝ))⁻¹*Real.sqrt I):=by
 classical
 obtain ⟨Cg,Cb,hCg,hCb,hsource⟩:=hd₀.direct_source_short_near;refine ⟨Cg,Cb,hCg,hCb,?_⟩
 intro s T F hs hT h0 zX S np nθ nφ j a b I w hS hS0 ha hb hJI hI;dsimp only;have hKg:=relativeCauchyConstant_nonneg (E:=s.E_cap) (Z:=20*s.E_cap) hCg;have hKb:=relativeCauchyConstant_nonneg (E:=s.E_cap) (Z:=120*s.E_cap) hCb;have hφ:=(cappedRepresentative_pos nφ).le
 have hK0:0≤relativeCauchyConstant Cg s.E_cap (20*s.E_cap)*
   (I*(sRep np)^2*(min (cRep nθ) (cRep j))^2*(cRep nφ)^2/(cRep nθ)^2)+
   relativeCauchyConstant Cb s.E_cap (120*s.E_cap)*
   (I*(sRep np)^2*(min (cRep nθ) (cRep j))^2*cRep nφ):=by positivity
 apply le_trans (ENNReal.tsum_le_tsum (fun n=>?_)) (capped_short_sqrt_radius_sum
  (show 0 < max 1 T from zero_lt_one.trans_le (le_max_left _ _)) hI hK0)
 split_ifs with hrI
 ·have hh:=hsource s T F hs hT h0 zX S ![np,nθ,nφ,n] j a b I w hS hS0 ha hb hJI hI hrI
  dsimp only [Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_fin_one,Matrix.cons_val,Fin.reduceFinMk] at hh;exact hh
 ·exact le_rfl
lemma shortSqrtConstant_pos:0<(1-((2:ℝ)⁻¹)^(1/2:ℝ))⁻¹:=by
 apply inv_pos.mpr;apply sub_pos.mpr
 exact Real.rpow_lt_one (by norm_num) (by norm_num) (by norm_num)
lemma deficit_short_source_coefficient_expanded {I P p w θ φ σ Kg Kb:ℝ} (hI:0<I) (hI1:I≤1) (hP:0<P) (hp:0<p) (hw:0<w) (hθ:0<θ) (hφ:0≤φ) (hφ1:φ≤1) (hσ:0≤σ) (hsector:φ≤16384*θ) (hpP:p≤128*P) (hIP:I≤(w/P)^2) (hdeficit:σ*p≤512 ∨ σ*w≤32) (hKg:0≤Kg) (hKb:0≤Kb):Kg*(I*p^2*(min θ σ)^2*φ^2/θ^2)+Kb*(I*p^2*(min θ σ)^2*φ) ≤ (268435456*Kg+Kb)*16777216:=by
  have hν:0 ≤ min θ σ:=le_min hθ.le hσ;have hσsq:(min θ σ)^2≤σ^2:=pow_le_pow_left₀ hν (min_le_right _ _) 2
  have hIpp:I*p^2≤16384*w^2:=by
    have hp2:p^2≤16384*P^2:=by nlinarith only [sq_nonneg (128*P-p),hpP,hp,hP]
    have h:=mul_le_mul hIP hp2 (sq_nonneg _) (by positivity:0≤(w/P)^2)
    have he:(w/P)^2*(16384*P^2)=16384*w^2:=by field_simp
    exact h.trans_eq he
  have hbase:I*p^2*(min θ σ)^2≤16777216:=by
    calc
      _ ≤ I*p^2*σ^2 := mul_le_mul_of_nonneg_left hσsq (by positivity)
      _ ≤ 16777216 := by
        rcases hdeficit with hd | hd
        · have hsq:(σ*p)^2≤512^2:=pow_le_pow_left₀ (mul_nonneg hσ hp.le) hd 2
          have he:I*p^2*σ^2=I*(σ*p)^2:=by ring
          rw [he]
          calc
            _ ≤ 1*(512:ℝ)^2 := mul_le_mul hI1 hsq (sq_nonneg _) (by norm_num)
            _ ≤ _ := by norm_num
        · have hsq:(σ*w)^2≤32^2:=pow_le_pow_left₀ (mul_nonneg hσ hw.le) hd 2
          calc
            _ ≤ (16384*w^2)*σ^2 := mul_le_mul_of_nonneg_right hIpp (sq_nonneg _)
            _ = 16384*(σ*w)^2 := by ring
            _ ≤ 16384*(32:ℝ)^2 := mul_le_mul_of_nonneg_left hsq (by norm_num)
            _ = _ := by norm_num
  have hφ2:φ^2/θ^2≤268435456:=by
    apply (div_le_iff₀ (pow_pos hθ 2)).mpr;nlinarith only [sq_nonneg (16384*θ-φ),hsector,hφ,hθ]
  have hgood:I*p^2*(min θ σ)^2*φ^2/θ^2≤16777216*268435456:=by
    rw [mul_div_assoc]
    exact mul_le_mul hbase hφ2 (by positivity) (by norm_num)
  have hmag:I*p^2*(min θ σ)^2*φ≤16777216:=by
    have h:=mul_le_mul hbase hφ1 hφ (by norm_num:(0:ℝ)≤16777216)
    simpa only [mul_one] using h
  calc
    _ ≤ Kg*(16777216*268435456)+Kb*16777216 := add_le_add (mul_le_mul_of_nonneg_left hgood hKg) (mul_le_mul_of_nonneg_left hmag hKb)
    _ = _ := by ring
lemma Admissible.direct_source_deficit_short_sum_expanded {d:Datum} (hd₀:Admissible d):∃ Cg Cb:ℝ,0 ≤ Cg ∧ 0 ≤ Cb ∧ ∀ (s:Solution) (T:ℝ) (F:PhaseFlowOn s.E s.B T),EnergyPrefix s T → 0 ≤ T → (∀ z,s.f (0,z)=d.f₀ z) → ∀ (zX:ReceiverCurve T) (S:Set Phase) (np nθ nφ j:ℕ) (a b I w P:ℝ),IsCompact S → tsupport (fun z=>s.f (0,z))⊆S → 0 ≤ a → b ≤ T → b-a ≤ I → 0 < I → I≤1 → 0<w → 0<P → sRep np≤128*P → I≤(w/P)^2 → cRep nφ≤16384*cRep nθ → (cRep j*sRep np≤512 ∨ cRep j*w≤32) →
   let X:=fun t=>(prefixCurve T zX t).1
   let V:=fun t=>(prefixCurve T zX t).2
   let B:=fun nr=>rRCB T w ![np,nθ,nφ,nr] j
   let E:=s.E_cap
   let Kg:=relativeCauchyConstant Cg E (20*E)
   let Kb:=relativeCauchyConstant Cb E (120*E)
   (∑'nr:ℕ,if max 1 T*cRep nr≤I then
    ∫⁻z:ConeCoordinate,pDSD s X V (B nr) z
     ∂pBM V (B nr) (Icc a b) else 0) ≤
   ENNReal.ofReal ((268435456*Kg+Kb)*16777216*(1-((2:ℝ)⁻¹)^(1/2:ℝ))⁻¹*Real.sqrt I):=by
 classical
 obtain ⟨Cg,Cb,hCg,hCb,hsource⟩:=hd₀.direct_source_short_near_sum;refine ⟨Cg,Cb,hCg,hCb,?_⟩
 intro s T F hs hT h0 zX S np nθ nφ j a b I w P hS hS0 ha hb hJI hI hI1 hw hP hpP hIP hsector hdeficit;dsimp only;have hn:=hsource s T F hs hT h0 zX S np nθ nφ j a b I w hS hS0 ha hb hJI hI
 have hp:0<sRep np:=by dsimp [sRep];positivity
 have hθ:=cappedRepresentative_pos nθ;have hφ:=cappedRepresentative_pos nφ;have hKg:=relativeCauchyConstant_nonneg (E:=s.E_cap) (Z:=20*s.E_cap) hCg;have hKb:=relativeCauchyConstant_nonneg (E:=s.E_cap) (Z:=120*s.E_cap) hCb
 have hc:=deficit_short_source_coefficient_expanded hI hI1 hP hp hw hθ hφ.le (cappedRepresentative_le_one _)
  (cappedRepresentative_pos j).le hsector hpP hIP hdeficit hKg hKb
 exact hn.trans (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hc shortSqrtConstant_pos.le) (Real.sqrt_nonneg I)))
lemma relativePhysicalBase_receiver_floor {T w:ℝ} {V:ℝ→Vec} {J:Set ℝ} {k:Fin 4→ℕ} {j:ℕ} {z:ConeCoordinate} (hw:0<w) (hz:z∈physicalBinBase V (rRCB T w k j) J):1/(32*w)≤cRep (k 2):=by
 have hq:q (V z.1)≤8*w:=hz.2.2.2.1.2;have hD:1-dot z.2.2.1 (velocity (V z.1))≤8*(cRep (k 2))^2:=hz.2.2.2.2.2;have hf:=cappedRepresentative_pos (k 2);have hlo:=source_angle_coordinate_lower (V z.1) z.2.2.1 (sphere_norm z.2.2)
 have hroot:Real.sqrt ((1-dot z.2.2.1 (velocity (V z.1)))/2)≤2*cRep (k 2):=by
  apply Real.sqrt_le_iff.mpr
  refine ⟨by positivity,?_⟩
  nlinarith
 have hm:=mul_le_mul hq hroot (Real.sqrt_nonneg _) (by positivity:(0:ℝ)≤8*w)
 apply (div_le_iff₀ (by positivity:(0:ℝ)<32*w)).mpr
 nlinarith
lemma physicalDirectSource_integral_expanded_bad_zero (s:Solution) {T w:ℝ} {X V:ℝ→Vec} (hV:Measurable V) {J:Set ℝ} (hJ:MeasurableSet J) (hw:0<w) {k:Fin 4→ℕ} {j:ℕ} (hsector:cRep (k 2)≤16384*cRep (k 1)) (hbad:¬(1/(32*w)≤cRep (k 2) ∧ cRep j≤131080*cRep (k 1))):(∫⁻z:ConeCoordinate,pDSD s X V (rRCB T w k j) z ∂pBM V (rRCB T w k j) J)=0:=by
  apply lintegral_eq_zero_of_ae_eq_zero
  filter_upwards [ae_restrict_mem (measurableSet_physicalBinBase hV _ hJ)] with z hz
  have hempty:cBMS (rRCB T w k j) z.2.2.1 (velocity (V z.1))=∅:=by
    apply Set.eq_empty_iff_forall_notMem.mpr;intro v hv;apply hbad;refine ⟨relativePhysicalBase_receiver_floor hw hz,?_⟩
    simpa only [show (8:ℝ)*(1+16384)=131080 by norm_num] using
      physical_relative_remaining_upper (by norm_num:(0:ℝ)≤16384) hsector hz hv
  simp only [pDSD,hempty,Measure.restrict_empty,lintegral_zero_measure,mul_zero,Pi.zero_apply]
lemma ennreal_count_four_bound {N:ℕ} {C L:ℝ} (hC:0≤C) (hL:0≤L) (hN:(N:ℝ)≤C*L) (B:ℝ):(N:ℝ≥0∞)^4*ENNReal.ofReal B ≤ ENNReal.ofReal (C^4*L^4*B):=by
  have hNc:(N:ℝ≥0∞)≤ENNReal.ofReal (C*L):=by
    simpa only [ENNReal.ofReal_natCast] using ENNReal.ofReal_le_ofReal hN
  calc
    _ ≤ (ENNReal.ofReal (C*L))^4*ENNReal.ofReal B := mul_le_mul' (pow_le_pow_left' hNc 4) le_rfl
    _ = _ := by
      rw [←ENNReal.ofReal_pow (mul_nonneg hC hL),←ENNReal.ofReal_mul (pow_nonneg (mul_nonneg hC hL) 4)];congr 1;ring
lemma relative_occupation_angular_sum {θ φ K κ e:ℝ} (hθ:0<θ) (hφ:0≤φ) (hK:0<K) (hκ:0≤κ) (he:1/4<e) (hsector:φ≤κ*θ) (S:Finset ℕ) (hS:∀j∈S,cRep j≤K*θ):∑j∈S,(cRep j)^e*(1+φ/cRep j)^(1/4:ℝ) ≤ (((1-((2:ℝ)⁻¹)^e)⁻¹)*K^e+((1-((2:ℝ)⁻¹)^(e-1/4))⁻¹)*K^(e-1/4)*κ^(1/4:ℝ))*θ^e:=by
  have he0:0<e:=by linarith
  have hsub:0<e-1/4:=by linarith
  have hsum:=capped_positive_power_sum_unscaled (mul_pos hK hθ) he0 S hS;have hsum':=capped_positive_power_sum_unscaled (mul_pos hK hθ) hsub S hS
  have hpoint (j:ℕ):(cRep j)^e*(1+φ/cRep j)^(1/4:ℝ) ≤
      (cRep j)^e+φ^(1/4:ℝ)*(cRep j)^(e-1/4):=by
    have hσ:=cappedRepresentative_pos j
    have hq:=Real.rpow_add_le_add_rpow (by norm_num:(0:ℝ)≤1)
      (div_nonneg hφ hσ.le) (by norm_num:(0:ℝ)≤1/4) (by norm_num:(1/4:ℝ)≤1)
    rw [Real.one_rpow,Real.div_rpow hφ hσ.le] at hq
    calc
      _≤(cRep j)^e*(1+φ^(1/4:ℝ)/(cRep j)^(1/4:ℝ)) := mul_le_mul_of_nonneg_left hq (Real.rpow_nonneg hσ.le _)
      _= _ := by rw [Real.rpow_sub hσ]; ring
  have hφpow:=Real.rpow_le_rpow hφ hsector (by norm_num:(0:ℝ)≤1/4)
  have heq:θ^(e-1/4)*θ^(1/4:ℝ)=θ^e:=by rw [←Real.rpow_add hθ];congr 1;ring
  calc
    _ ≤ ∑j∈S,((cRep j)^e+φ^(1/4:ℝ)*(cRep j)^(e-1/4)) :=
      Finset.sum_le_sum (fun j _=>hpoint j)
    _ = (∑j∈S,(cRep j)^e)+φ^(1/4:ℝ)*(∑j∈S,(cRep j)^(e-1/4)) := by
      rw [Finset.sum_add_distrib,Finset.mul_sum]
    _ ≤ ((1-((2:ℝ)⁻¹)^e)⁻¹)*(K*θ)^e+
        (κ*θ)^(1/4:ℝ)*(((1-((2:ℝ)⁻¹)^(e-1/4))⁻¹)*(K*θ)^(e-1/4)):=by
      apply add_le_add hsum
      apply mul_le_mul hφpow hsum' (Finset.sum_nonneg (fun j _=>Real.rpow_nonneg (cappedRepresentative_pos j).le _))
      exact Real.rpow_nonneg (mul_nonneg hκ hθ.le) _
    _ = _ := by
      rw [Real.mul_rpow hK.le hθ.le,Real.mul_rpow hκ hθ.le,Real.mul_rpow hK.le hθ.le]
      calc
        _ = (((1-((2:ℝ)⁻¹)^e)⁻¹)*K^e)*θ^e+
          (((1-((2:ℝ)⁻¹)^(e-1/4))⁻¹)*K^(e-1/4)*κ^(1/4:ℝ))*(θ^(e-1/4)*θ^(1/4:ℝ)):=by ring
        _ = _ := by rw [heq]; ring
def relativeSourceAngle (θ φ σ:ℝ):ℝ:=(min θ σ)^(3/2:ℝ)*(1+φ/σ)^(1/4:ℝ)
def relativeAngularConstant (K κ e:ℝ):ℝ:=(((1-((2:ℝ)⁻¹)^e)⁻¹)*K^e+
  ((1-((2:ℝ)⁻¹)^(e-1/4))⁻¹)*K^(e-1/4)*κ^(1/4:ℝ))
lemma relativeAngularConstant_nonneg {K κ e:ℝ} (hK:0≤K) (hκ:0≤κ) (he:1/4<e):0≤relativeAngularConstant K κ e:=by
 have h0:0≤e:=by linarith
 have h1:0≤e-1/4:=by linarith
 unfold relativeAngularConstant;apply add_nonneg
 ·exact mul_nonneg (inv_nonneg.mpr (sub_nonneg.mpr (Real.rpow_le_one (by norm_num) (by norm_num) h0))) (Real.rpow_nonneg hK _)
 ·exact mul_nonneg (mul_nonneg (inv_nonneg.mpr (sub_nonneg.mpr (Real.rpow_le_one (by norm_num) (by norm_num) h1))) (Real.rpow_nonneg hK _)) (Real.rpow_nonneg hκ _)
lemma relativeSourceAngle_nonneg {θ φ σ:ℝ} (hθ:0≤θ) (hφ:0≤φ) (hσ:0<σ):0≤relativeSourceAngle θ φ σ:=by
 dsimp [relativeSourceAngle];positivity
lemma relative_source_angle_sum {θ φ K κ β:ℝ} (hθ:0<θ) (hφ:0≤φ) (hK:0<K) (hκ:0≤κ) (_hβ:0≤β) (hβ1:β≤1/2) (hsector:φ≤κ*θ) (S:Finset ℕ) (hS:∀j∈S,cRep j≤K*θ):∑j∈S,relativeSourceAngle θ φ (cRep j)/(cRep j)^β ≤ relativeAngularConstant K κ (3/2-β)*θ^(3/2-β):=by
  have he:1/4<3/2-β:=by linarith
  apply le_trans _ (relative_occupation_angular_sum hθ hφ hK hκ he hsector S hS);apply Finset.sum_le_sum;intro j hj;have hσ:=cappedRepresentative_pos j
  have hq:0≤1+φ/cRep j:=by positivity
  calc
    _ ≤ ((cRep j)^(3/2:ℝ)*(1+φ/cRep j)^(1/4:ℝ))/(cRep j)^β := by
      apply div_le_div_of_nonneg_right _ (Real.rpow_nonneg hσ.le _);apply mul_le_mul_of_nonneg_right _ (Real.rpow_nonneg hq _)
      exact Real.rpow_le_rpow (le_min hθ.le hσ.le) (min_le_right _ _) (by norm_num)
    _ = _ := by rw [Real.rpow_sub hσ]; ring
lemma capped_lower_weighted_power_sum {φ κ α:ℝ} (hφ:0<φ) (hκ:0<κ) (hα:0<α) (S:Finset ℕ) (hS:∀i∈S,φ≤κ*cRep i):∑i∈S,φ*(cRep i)^(-α) ≤ (1-((2:ℝ)⁻¹)^α)⁻¹*κ^α*φ^(1-α):=by
  have hsum:=capped_inverse_power_sum (div_pos hφ hκ) hα S
    (fun i hi=>(div_le_iff₀ hκ).mpr (by nlinarith only [hS i hi]))
  have he (i:ℕ):φ*(cRep i)^(-α)=
      (κ^α*φ^(1-α))*((φ/κ)/cRep i)^α:=by
    have hσ:=cappedRepresentative_pos i;rw [Real.rpow_neg hσ.le,Real.rpow_sub hφ,Real.rpow_one,Real.div_rpow (div_nonneg hφ.le hκ.le) hσ.le,Real.div_rpow hφ.le hκ.le];field_simp [(Real.rpow_pos_of_pos hκ α).ne',(Real.rpow_pos_of_pos hφ α).ne',(Real.rpow_pos_of_pos hσ α).ne']
  calc
    _ = (κ^α*φ^(1-α))*(∑i∈S,((φ/κ)/cRep i)^α) := by simp_rw [he]; rw [Finset.mul_sum]
    _ ≤ (κ^α*φ^(1-α))*(1-((2:ℝ)⁻¹)^α)⁻¹ :=
      mul_le_mul_of_nonneg_left hsum (by positivity)
    _ = _ := by ring
lemma remaining_good_fixed_receiver_sum {φ K κ β:ℝ} (hφ:0<φ) (hK:0<K) (hκ:0<κ) (hβ:0≤β) (hβ1:β≤1/2) (Sθ:Finset ℕ) (Sσ:ℕ→Finset ℕ) (hθ:∀i∈Sθ,φ≤κ*cRep i) (hσ:∀i∈Sθ,∀j∈Sσ i,cRep j≤K*cRep i):∑i∈Sθ,∑j∈Sσ i,(φ/(cRep i)^2)*(relativeSourceAngle (cRep i) φ (cRep j)/(cRep j)^β) ≤ relativeAngularConstant K κ (3/2-β)*(1-((2:ℝ)⁻¹)^(1/2+β))⁻¹*κ^(1/2+β)*φ^(1/2-β):=by
  let C:=relativeAngularConstant K κ (3/2-β)
  have hC:0≤C:=relativeAngularConstant_nonneg hK.le hκ.le (by linarith)
  have hp (i:ℕ) (hi:i∈Sθ):=relative_source_angle_sum (cappedRepresentative_pos i)
    hφ.le hK hκ.le hβ hβ1 (hθ i hi) (Sσ i) (hσ i hi)
  have he (i:ℕ):(φ/(cRep i)^2)*(C*(cRep i)^(3/2-β))=
      C*(φ*(cRep i)^(-(1/2+β))):=by
    have hc:=cappedRepresentative_pos i
    rw [show-(1/2+β)=3/2-β-2 by ring]
    simp only [Real.rpow_sub hc,Real.rpow_two];ring
  have hs:=capped_lower_weighted_power_sum hφ hκ (show 0<(1/2:ℝ)+β by linarith) Sθ hθ
  calc
    _ ≤ ∑i∈Sθ,(φ/(cRep i)^2)*(C*(cRep i)^(3/2-β)) := by
      apply Finset.sum_le_sum;intro i hi;rw [←Finset.mul_sum]
      exact mul_le_mul_of_nonneg_left (hp i hi) (by positivity)
    _ = C*(∑i∈Sθ,φ*(cRep i)^(-(1/2+β))) := by simp_rw [he]; rw [Finset.mul_sum]
    _ ≤ C*((1-((2:ℝ)⁻¹)^(1/2+β))⁻¹*κ^(1/2+β)*φ^(1-(1/2+β))) := mul_le_mul_of_nonneg_left hs hC
    _ = _ := by rw [show (1:ℝ)-(1/2+β)=1/2-β by ring]; dsimp [C]; ring
lemma remaining_magnetic_fixed_receiver_sum {φ K κ β:ℝ} (hφ:0≤φ) (hK:0<K) (hκ:0≤κ) (hβ:0≤β) (hβ1:β≤1/2) (Sθ:Finset ℕ) (Sσ:ℕ→Finset ℕ) (hθ:∀i∈Sθ,φ≤κ*cRep i) (hσ:∀i∈Sθ,∀j∈Sσ i,cRep j≤K*cRep i):∑i∈Sθ,∑j∈Sσ i,relativeSourceAngle (cRep i) φ (cRep j)/(cRep j)^β ≤ relativeAngularConstant K κ (3/2-β)*(1-((2:ℝ)⁻¹)^(3/2-β))⁻¹:=by
  let C:=relativeAngularConstant K κ (3/2-β)
  have hC:0≤C:=relativeAngularConstant_nonneg hK.le hκ (by linarith)
  have hs:=capped_positive_power_sum_unscaled (by norm_num:(0:ℝ)<1)
    (show 0<(3/2:ℝ)-β by linarith) Sθ (fun _ _=>cappedRepresentative_le_one _)
  rw [Real.one_rpow,mul_one] at hs
  calc
    _ ≤ ∑i∈Sθ,C*(cRep i)^(3/2-β) := by
      apply Finset.sum_le_sum;intro i hi;exact relative_source_angle_sum (cappedRepresentative_pos i) hφ hK hκ hβ hβ1 (hθ i hi) (Sσ i) (hσ i hi)
    _ = C*(∑i∈Sθ,(cRep i)^(3/2-β)) := (Finset.mul_sum ..).symm
    _ ≤ _ := mul_le_mul_of_nonneg_left hs hC
lemma square_root_clipped_stability {I P C M A p w σ:ℝ} (hI:0<I) (hP:0<P) (hC:0<C) (hM:0<M) (hA:0≤A) (hp:0<p) (hw:0<w) (hσ:0<σ) (hσ1:σ≤1):Real.sqrt (Real.sqrt (1+I/min I (stabilityLength P C M A p w σ/2))) ≤ 2+2*Real.sqrt C*(I:ℝ)^(1/4:ℝ)*Real.sqrt (P/min p w)*(Real.sqrt M+Real.sqrt (Real.sqrt (A*Real.log (2+P))))/Real.sqrt σ:=by
  have hL:0≤Real.log (2+P):=Real.log_nonneg (by linarith)
  have hm:0 < min p w:=lt_min hp hw;have hlam:=stabilityLength_pos hP hC hM hp hw hσ (A:=A);have hr:=sqrt_baseline_clipped_length hI hlam;rw [sqrt_div_stabilityLength hP.le hC.le hM.le hp.le hw.le hσ.le hI.le] at hr
  have hroot:Real.sqrt σ≤1:=by simpa only [Real.sqrt_one] using Real.sqrt_le_sqrt hσ1
  have hs:σ≤Real.sqrt σ:=by
    nlinarith [Real.sq_sqrt hσ.le,Real.sqrt_nonneg σ]
  have hrate:stabilityRate P C M A p w σ ≤
      C*(P/min p w)*(M+Real.sqrt (A*Real.log (2+P)))/σ:=by
    unfold stabilityRate;rw [Real.sqrt_div (mul_nonneg hA hL)]
    have hdiv:Real.sqrt (A*Real.log (2+P))/Real.sqrt σ≤
        Real.sqrt (A*Real.log (2+P))/σ :=
      div_le_div_of_nonneg_left (Real.sqrt_nonneg _) hσ hs
    have he:C*(P/min p w)*(M/σ+Real.sqrt (A*Real.log (2+P))/σ)=
        C*(P/min p w)*(M+Real.sqrt (A*Real.log (2+P)))/σ:=by ring
    rw [←he]
    exact mul_le_mul_of_nonneg_left (add_le_add le_rfl hdiv) (by positivity)
  have hX:0≤Real.sqrt I*stabilityRate P C M A p w σ:=by
    unfold stabilityRate;positivity
  have hsimple:Real.sqrt (2*(1+Real.sqrt I*stabilityRate P C M A p w σ))≤
      2+2*Real.sqrt (Real.sqrt I*stabilityRate P C M A p w σ):=by
    apply (Real.sqrt_le_iff).mpr;constructor
    · positivity
    · nlinarith [Real.sq_sqrt hX,Real.sqrt_nonneg (Real.sqrt I*stabilityRate P C M A p w σ)]
  have hII:Real.sqrt (Real.sqrt I)=(I:ℝ)^(1/4:ℝ):=by
    rw [Real.sqrt_eq_rpow,Real.sqrt_eq_rpow,←Real.rpow_mul hI.le];congr 1;norm_num
  have hfac:Real.sqrt (Real.sqrt I*(C*(P/min p w)*(M+Real.sqrt (A*Real.log (2+P)))/σ))=
      Real.sqrt C*(I:ℝ)^(1/4:ℝ)*Real.sqrt (P/min p w)*
        Real.sqrt (M+Real.sqrt (A*Real.log (2+P)))/Real.sqrt σ:=by
    rw [Real.sqrt_mul (Real.sqrt_nonneg I),Real.sqrt_div (by positivity),
      Real.sqrt_mul (by positivity:0≤C*(P/min p w)),Real.sqrt_mul hC.le,hII]
    ring
  calc
    _≤Real.sqrt (2*(1+Real.sqrt I*stabilityRate P C M A p w σ)) := Real.sqrt_le_sqrt hr
    _≤2+2*Real.sqrt (Real.sqrt I*stabilityRate P C M A p w σ) := hsimple
    _≤2+2*Real.sqrt (Real.sqrt I*(C*(P/min p w)*(M+Real.sqrt (A*Real.log (2+P)))/σ)) := by gcongr
    _=2+2*(Real.sqrt C*(I : ℝ)^(1/4:ℝ)*Real.sqrt (P/min p w)*
        Real.sqrt (M+Real.sqrt (A*Real.log (2+P)))/Real.sqrt σ):=by rw [hfac]
    _≤2+2*(Real.sqrt C*(I : ℝ)^(1/4:ℝ)*Real.sqrt (P/min p w)*
        (Real.sqrt M+Real.sqrt (Real.sqrt (A*Real.log (2+P))))/Real.sqrt σ):=by
      have hadd:Real.sqrt (M+Real.sqrt (A*Real.log (2+P)))≤
          Real.sqrt M+Real.sqrt (Real.sqrt (A*Real.log (2+P))):=by
        apply Real.sqrt_le_iff.mpr;constructor
        · positivity
        · nlinarith [Real.sq_sqrt hM.le,Real.sq_sqrt (Real.sqrt_nonneg (A*Real.log (2+P))),mul_nonneg (Real.sqrt_nonneg M) (Real.sqrt_nonneg (Real.sqrt (A*Real.log (2+P))))]
      gcongr
    _=_ := by ring
def remainingGoodConstant (K κ β:ℝ):ℝ:=relativeAngularConstant K κ (3/2-β)*(1-((2:ℝ)⁻¹)^(1/2+β))⁻¹*κ^(1/2+β)
def remainingMagneticConstant (K κ β:ℝ):ℝ:=relativeAngularConstant K κ (3/2-β)*(1-((2:ℝ)⁻¹)^(3/2-β))⁻¹
lemma remaining_shared_source_angular {φ K κ B g b:ℝ} (hφ:0<φ) (hK:0<K) (hκ:0<κ) (hB:0≤B) (hg:0≤g) (hb:0≤b) (R:ℕ→ℝ) (hR:∀j,R j≤2+B/Real.sqrt (cRep j)) (Sθ:Finset ℕ) (Sσ:ℕ→Finset ℕ) (hθ:∀i∈Sθ,φ≤κ*cRep i) (hσ:∀i∈Sθ,∀j∈Sσ i,cRep j≤K*cRep i):∑i∈Sθ,∑j∈Sσ i,R j*relativeSourceAngle (cRep i) φ (cRep j)*(g*(φ/(cRep i)^2)+b) ≤ g*(2*remainingGoodConstant K κ 0*Real.sqrt φ+B*remainingGoodConstant K κ (1/2))+b*(2*remainingMagneticConstant K κ 0+B*remainingMagneticConstant K κ (1/2)):=by
  let G (β:ℝ):=∑i∈Sθ,∑j∈Sσ i,(φ/(cRep i)^2)*
    (relativeSourceAngle (cRep i) φ (cRep j)/(cRep j)^β)
  let H (β:ℝ):=∑i∈Sθ,∑j∈Sσ i,
    relativeSourceAngle (cRep i) φ (cRep j)/(cRep j)^β
  have hG0:G 0≤remainingGoodConstant K κ 0*Real.sqrt φ:=by
    simpa only [G,remainingGoodConstant,add_zero,sub_zero,Real.sqrt_eq_rpow] using
      remaining_good_fixed_receiver_sum hφ hK hκ (by norm_num:(0:ℝ)≤0) (by norm_num) Sθ Sσ hθ hσ
  have hG1:G (1/2)≤remainingGoodConstant K κ (1/2):=by
    have hh:=remaining_good_fixed_receiver_sum hφ hK hκ (by norm_num:(0:ℝ)≤1/2) (by norm_num) Sθ Sσ hθ hσ
    simpa only [G,remainingGoodConstant,sub_self,Real.rpow_zero,mul_one] using hh
  have hH0:H 0≤remainingMagneticConstant K κ 0 :=
    remaining_magnetic_fixed_receiver_sum hφ.le hK hκ.le (by norm_num) (by norm_num) Sθ Sσ hθ hσ
  have hH1:H (1/2)≤remainingMagneticConstant K κ (1/2) :=
    remaining_magnetic_fixed_receiver_sum hφ.le hK hκ.le (by norm_num) (by norm_num) Sθ Sσ hθ hσ
  calc
    _≤∑i∈Sθ,∑j∈Sσ i,(2+B/Real.sqrt (cRep j))* relativeSourceAngle (cRep i) φ (cRep j)*
        (g*(φ/(cRep i)^2)+b):=by
      apply Finset.sum_le_sum;intro i hi;apply Finset.sum_le_sum;intro j hj
      apply mul_le_mul_of_nonneg_right _ (by positivity)
      exact mul_le_mul_of_nonneg_right (hR j) (relativeSourceAngle_nonneg (cappedRepresentative_pos i).le hφ.le (cappedRepresentative_pos j))
    _=g*(2*G 0+B*G (1/2))+b*(2*H 0+B*H (1/2)) := by
      simp only [G,H,Real.rpow_zero,div_one,←Real.sqrt_eq_rpow,mul_add,Finset.mul_sum,←Finset.sum_add_distrib];apply Finset.sum_congr rfl;intro i hi;apply Finset.sum_congr rfl;intro j hj;ring
    _≤_ := by
      have hgg:=add_le_add (mul_le_mul_of_nonneg_left hG0 (by norm_num:(0:ℝ)≤2))
        (mul_le_mul_of_nonneg_left hG1 hB)
      have hhh:=add_le_add (mul_le_mul_of_nonneg_left hH0 (by norm_num:(0:ℝ)≤2))
        (mul_le_mul_of_nonneg_left hH1 hB)
      have hh:=add_le_add (mul_le_mul_of_nonneg_left hgg hg) (mul_le_mul_of_nonneg_left hhh hb)
      simpa only [mul_assoc] using hh
lemma remaining_stable_source_angular {I P C M A p w φ K κ g b:ℝ} (hI:0<I) (hP:0<P) (hC:0<C) (hM:0<M) (hA:0≤A) (hp:0<p) (hw:0<w) (hφ:0<φ) (hK:0<K) (hκ:0<κ) (hg:0≤g) (hb:0≤b) (Sθ:Finset ℕ) (Sσ:ℕ→Finset ℕ) (hθ:∀i∈Sθ,φ≤κ*cRep i) (hσ:∀i∈Sθ,∀j∈Sσ i,cRep j≤K*cRep i) :
  let B:=2*Real.sqrt C*(I:ℝ)^(1/4:ℝ)*Real.sqrt (P/min p w)*
   (Real.sqrt M+Real.sqrt (Real.sqrt (A*Real.log (2+P))))
  ∑i∈Sθ,∑j∈Sσ i,Real.sqrt (Real.sqrt (1+I/min I (stabilityLength P C M A p w (cRep j)/2)))*relativeSourceAngle (cRep i) φ (cRep j)*(g*(φ/(cRep i)^2)+b) ≤
  g*(2*remainingGoodConstant K κ 0*Real.sqrt φ+B*remainingGoodConstant K κ (1/2))+
  b*(2*remainingMagneticConstant K κ 0+B*remainingMagneticConstant K κ (1/2)):=by
 apply remaining_shared_source_angular hφ hK hκ (by positivity) hg hb _ _ Sθ Sσ hθ hσ
 intro j;exact square_root_clipped_stability hI hP hC hM hA hp hw (cappedRepresentative_pos j) (cappedRepresentative_le_one j)
lemma Admissible.direct_source_shared_short_angles_expanded {d:Datum} (hd₀:Admissible d):∃ Cg Cb:ℝ,0≤Cg ∧ 0≤Cb ∧ ∀ (s:Solution) (T:ℝ) (F:PhaseFlowOn s.E s.B T),EnergyPrefix s T → 0≤T → (∀z,s.f (0,z)=d.f₀ z) → ∀ (zX:ReceiverCurve T) (S:Set Phase) (np nφ:ℕ) (a b I w M A P:ℝ),IsCompact S → tsupport (fun z=>s.f (0,z))⊆S → 0≤a → b≤T → a≤b → 0<I → b-a≤I → 0<M → 0≤A → 0<P → 0<w → IncrementBootstrap (fun t=>(zX t).2) T M A P (Real.log (2+P)) → (∀z∈S,IncrementBootstrap (fun t=>(F.flow z t).2) T M A P (Real.log (2+P))) → ∀ (Sθ:Finset ℕ) (Sσ:ℕ→Finset ℕ),(∀i∈Sθ,cRep nφ≤16384*cRep i) → (∀i∈Sθ,∀j∈Sσ i,cRep j≤131080*cRep i ∧ 512≤cRep j*sRep np ∧ 32≤cRep j*w) →
      let p:=sRep np
      let φ:=cRep nφ
      let X:=fun t=>(prefixCurve T zX t).1
      let V:=fun t=>(prefixCurve T zX t).2
      let B:=fun i j nr=>rRCB T w ![np,i,nφ,nr] j
      let E:=s.E_cap
      let Kg:=relativeCauchyConstant Cg E
        (gFB s X (fun t=>velocity (V t)) 1 a b I nφ).toReal
      let Kb:=relativeCauchyConstant Cb E
        (2*(mFB s F.flow zX T 1 (max 0 (a-2*I)) (min T b) I nφ).toReal)
      let D:=dyadicBalanceConstant (1/2) (1/2)
      let R₁:=2*Real.sqrt 16384*(I:ℝ)^(1/4:ℝ)*Real.sqrt (P/min p w)*
        (Real.sqrt M+Real.sqrt (Real.sqrt (A*Real.log (2+P))))
      (∑i∈Sθ,∑j∈Sσ i,∑'nr:ℕ,if max 1 T*cRep nr≤I then
        ∫⁻z:ConeCoordinate,pDSD s X V (B i j nr) z
          ∂pBM V (B i j nr) (Icc a b) else 0) ≤
      ENNReal.ofReal (D*(I:ℝ)^(3/4:ℝ)*p* (Kg*(2*remainingGoodConstant 131080 16384 0*Real.sqrt φ+R₁*remainingGoodConstant 131080 16384 (1/2))+
         Kb*(2*remainingMagneticConstant 131080 16384 0+R₁*remainingMagneticConstant 131080 16384 (1/2)))):=by
  classical
  have hshortRadius :
      ∃ Cg Cb:ℝ,0 ≤ Cg ∧ 0 ≤ Cb ∧
      ∀ (s:Solution) (T:ℝ) (F:PhaseFlowOn s.E s.B T),EnergyPrefix s T → 0 ≤ T → (∀ z,s.f (0,z)=d.f₀ z) →
      ∀ (zX:ReceiverCurve T) (S:Set Phase) (k:Fin 4→ℕ) (j:ℕ) (a b I len w M A P L massScale Cs:ℝ),
        IsCompact S → tsupport (fun z=>s.f (0,z))⊆S →
        0 ≤ a → b ≤ T → a ≤ b → 0 < len → len ≤ I → b-a ≤ I →
        0 < M → 0 ≤ A → 0 < P → 0 ≤ L → 0 < massScale → 0 < w → 128 ≤ Cs →
        massScale ≤ sRep (k 0)/128 → massScale ≤ w/8 →
        512 ≤ cRep j*sRep (k 0) →
        32 ≤ cRep j*w →
        2*len ≤ (Cs*(P/massScale)*(M/cRep j+Real.sqrt (A*L/cRep j)))⁻¹^2 →
        max 1 T*cRep (k 3) ≤ I →
        IncrementBootstrap (fun t=>(zX t).2) T M A P L →
        (∀z∈S,IncrementBootstrap (fun t=>(F.flow z t).2) T M A P L) →
        let p:=sRep (k 0)
        let θ:=cRep (k 1)
        let φ:=cRep (k 2)
        let σ:=cRep j
        let r:=max 1 T*cRep (k 3)
        let X:=fun t=>(prefixCurve T zX t).1
        let V:=fun t=>(prefixCurve T zX t).2
        let B:=rRCB T w k j
        let E:=s.E_cap
        let R:=Real.sqrt (1+I/len)
        let ν:=min θ σ
        let κ:=1+φ/σ
        let G:=(gFB s X (fun t=>velocity (V t)) 1 a b I (k 2)).toReal
        let Hf:=(mFB s F.flow zX T 1 (max 0 (a-2*I)) (min T b) I (k 2)).toReal
        let Kg:=relativeCauchyConstant Cg E G
        let Kb:=relativeCauchyConstant Cb E (2*Hf)
        (∫⁻z:ConeCoordinate,pDSD s X V B z ∂pBM V B (Icc a b)) ≤
        ENNReal.ofReal (Kg*min ((I*p^2*ν^2*φ^2/θ^2)*Real.sqrt r) ((Real.sqrt I*R*ν*Real.sqrt κ/θ^2)/Real.sqrt r)+
        Kb*min ((I*p^2*ν^2*φ)*Real.sqrt r)
          ((Real.sqrt I*R*ν*Real.sqrt κ/φ)/Real.sqrt r)):=by
    obtain ⟨Cg,Cb,hCg,hCb,hsource⟩:=hd₀.direct_source_shared_radius_budget;refine ⟨Cg,Cb,hCg,hCb,?_⟩
    intro s T F hs hT h0 zX S k j a b I len w M A P L massScale Cs hS hS0 ha hb hab hlen hlenI hJI hM hA hP hL hm hw hCs hmq hmw hqσ hwσ hstable hrI HX HZ
    have hn:=hsource s T F hs hT h0 zX S k j a b I len w M A P L massScale Cs
      hS hS0 ha hb hab hlen hlenI hJI hM hA hP hL hm hw hCs hmq hmw hqσ hwσ hstable hrI HX HZ
    dsimp only at hn ⊢
    let p:=sRep (k 0)
    let θ:=cRep (k 1)
    let φ:=cRep (k 2)
    let σ:=cRep j
    let r:=max 1 T*cRep (k 3)
    let ν:=min θ σ
    let κ:=1+φ/σ
    let E:=s.E_cap
    let R:=Real.sqrt (1+I/len)
    have hp:0<p:=by dsimp [p,sRep];positivity
    have hθ:0<θ:=cappedRepresentative_pos _;have hφ:0<φ:=cappedRepresentative_pos _;have hσ:0<σ:=cappedRepresentative_pos _;have hν:0<ν:=lt_min hθ hσ
    have hκ:0≤κ:=by dsimp [κ];positivity
    have hr:0<r:=mul_pos (zero_lt_one.trans_le (le_max_left _ _)) (cappedRepresentative_pos _);have hI:0<I:=hlen.trans_le hlenI;have hE:0≤E:=hs.energy_nonneg;have hR:0≤R:=Real.sqrt_nonneg _
    have hRsq:R^2=1+I/len:=Real.sq_sqrt (by positivity)
    let X:=fun t=>(prefixCurve T zX t).1
    let V:=fun t=>(prefixCurve T zX t).2
    let G:=gFB s X (fun t=>velocity (V t)) 1 a b I (k 2)
    let Hf:=mFB s F.flow zX T 1 (max 0 (a-2*I)) (min T b) I (k 2)
    have hG:G≠⊤:=ne_top_of_le_ne_top
      (hs.goodFieldBudget_finite X (fun t=>velocity (V t)) 1 (Icc_subset_Icc ha hb) hI)
      (ENNReal.le_tsum (f:=fun index=>gFB s X (fun t=>velocity (V t)) 1 a b I index) (k 2))
    have hF:Hf≠⊤:=by
      apply ne_top_of_le_ne_top _ ((ENNReal.le_tsum (k 2)).trans
        (hs.shared_magneticFieldBudget F.flow zX 1 hI (by norm_num:(0:ℝ)≤2) hJI))
      finiteness
    have hGe:ENNReal.ofReal (G.toReal*I)=ENNReal.ofReal I*G:=by
      rw [ENNReal.ofReal_mul ENNReal.toReal_nonneg,ENNReal.ofReal_toReal hG,mul_comm]
    have hFe:ENNReal.ofReal ((2*Hf.toReal)*I)=ENNReal.ofReal (2*I)*Hf:=by
      rw [show (2*Hf.toReal)*I=(2*I)*Hf.toReal by ring,
        ENNReal.ofReal_mul (by positivity),ENNReal.ofReal_toReal hF]
    have hg:=relative_radius_cauchy_scalar hCg hE ENNReal.toReal_nonneg hI hp hν hR hr hφ hκ
      (show 0≤φ/θ^2 by positivity) (Z:=G.toReal)
    dsimp only at hg
    have heγ:10240*(φ/θ^2)/p=10240*φ/(p*θ^2):=by ring
    have hea:I*p^2*ν^2*φ*(φ/θ^2)=I*p^2*ν^2*φ^2/θ^2:=by ring
    have heb:Real.sqrt I*R*ν*Real.sqrt κ*(φ/θ^2)/φ=Real.sqrt I*R*ν*Real.sqrt κ/θ^2:=by
      field_simp [hφ.ne']
    rw [heγ,hea,heb,hGe,hRsq] at hg
    have hbnd:=relative_radius_cauchy_scalar hCb hE (show 0≤2*Hf.toReal by positivity) hI hp hν hR hr hφ hκ
      (show 0≤(1:ℝ) by norm_num)
    dsimp only at hbnd;simp only [mul_one] at hbnd;rw [hFe,hRsq] at hbnd;apply hn.trans
    calc
      _ ≤ ENNReal.ofReal (relativeCauchyConstant Cg E G.toReal* min ((I*p^2*ν^2*φ^2/θ^2)*Real.sqrt r) ((Real.sqrt I*R*ν*Real.sqrt κ/θ^2)/Real.sqrt r))+ ENNReal.ofReal (relativeCauchyConstant Cb E (2*Hf.toReal)* min ((I*p^2*ν^2*φ)*Real.sqrt r)
              ((Real.sqrt I*R*ν*Real.sqrt κ/φ)/Real.sqrt r)):=by
        exact add_le_add hg hbnd
      _ = _ := by
        rw [←ENNReal.ofReal_add
          (mul_nonneg (relativeCauchyConstant_nonneg hCg) (by positivity))
          (mul_nonneg (relativeCauchyConstant_nonneg hCb) (by positivity))]
  have hshortRadialSum :
      ∃ Cg Cb:ℝ,0 ≤ Cg ∧ 0 ≤ Cb ∧
      ∀ (s:Solution) (T:ℝ) (F:PhaseFlowOn s.E s.B T),EnergyPrefix s T → 0 ≤ T → (∀ z,s.f (0,z)=d.f₀ z) →
      ∀ (zX:ReceiverCurve T) (S:Set Phase) (np nθ nφ j:ℕ) (a b I len w M A P L massScale Cs:ℝ),
        IsCompact S → tsupport (fun z=>s.f (0,z))⊆S →
        0 ≤ a → b ≤ T → a ≤ b → 0 < len → len ≤ I → b-a ≤ I →
        0 < M → 0 ≤ A → 0 < P → 0 ≤ L → 0 < massScale → 0 < w → 128 ≤ Cs →
        massScale ≤ sRep np/128 → massScale ≤ w/8 →
        512 ≤ cRep j*sRep np →
        32 ≤ cRep j*w →
        2*len ≤ (Cs*(P/massScale)*(M/cRep j+Real.sqrt (A*L/cRep j)))⁻¹^2 →
        IncrementBootstrap (fun t=>(zX t).2) T M A P L →
        (∀z∈S,IncrementBootstrap (fun t=>(F.flow z t).2) T M A P L) →
        let p:=sRep np
        let θ:=cRep nθ
        let φ:=cRep nφ
        let σ:=cRep j
        let X:=fun t=>(prefixCurve T zX t).1
        let V:=fun t=>(prefixCurve T zX t).2
        let B:=fun nr=>rRCB T w ![np,nθ,nφ,nr] j
        let E:=s.E_cap
        let R:=Real.sqrt (1+I/len)
        let ν:=min θ σ
        let κ:=1+φ/σ
        let Kg:=relativeCauchyConstant Cg E
          (gFB s (fun t=>(prefixCurve T zX t).1) (fun t=>velocity (prefixCurve T zX t).2) 1 a b I nφ).toReal
        let Kb:=relativeCauchyConstant Cb E
          (2*(mFB s F.flow zX T 1 (max 0 (a-2*I)) (min T b) I nφ).toReal)
        let D:=dyadicBalanceConstant (1/2) (1/2)
        (∑'nr:ℕ,if max 1 T*cRep nr≤I then
          ∫⁻z:ConeCoordinate,pDSD s X V (B nr) z
            ∂pBM V (B nr) (Icc a b) else 0) ≤
        ENNReal.ofReal (Kg*D*Real.sqrt ((I*p^2*ν^2*φ^2/θ^2)*(Real.sqrt I*R*ν*Real.sqrt κ/θ^2))+
          Kb*D*Real.sqrt ((I*p^2*ν^2*φ)*(Real.sqrt I*R*ν*Real.sqrt κ/φ))):=by
    obtain ⟨Cg,Cb,hCg,hCb,hsource⟩:=hshortRadius;refine ⟨Cg,Cb,hCg,hCb,?_⟩
    intro s T F hs hT h0 zX S np nθ nφ j a b I len w M A P L massScale Cs hS hS0 ha hb hab hlen hlenI hJI hM hA hP hL hm hw hCs hmq hmw hqσ hwσ hstable HX HZ;dsimp only
    let p:=sRep np
    let θ:=cRep nθ
    let φ:=cRep nφ
    let σ:=cRep j
    let ν:=min θ σ
    let κ:=1+φ/σ
    let E:=s.E_cap
    let R:=Real.sqrt (1+I/len)
    let Kg:=relativeCauchyConstant Cg E
          (gFB s (fun t=>(prefixCurve T zX t).1) (fun t=>velocity (prefixCurve T zX t).2) 1 a b I nφ).toReal
    let Kb:=relativeCauchyConstant Cb E
          (2*(mFB s F.flow zX T 1 (max 0 (a-2*I)) (min T b) I nφ).toReal)
    let ag:=I*p^2*ν^2*φ^2/θ^2
    let bg:=Real.sqrt I*R*ν*Real.sqrt κ/θ^2
    let ab:=I*p^2*ν^2*φ
    let bb:=Real.sqrt I*R*ν*Real.sqrt κ/φ
    let D:=dyadicBalanceConstant (1/2) (1/2)
    have hI:0<I:=hlen.trans_le hlenI
    have hp:0<p:=by dsimp [p,sRep];positivity
    have hθ:0<θ:=cappedRepresentative_pos _;have hφ:0<φ:=cappedRepresentative_pos _;have hσ:0<σ:=cappedRepresentative_pos _;have hν:0≤ν:=(lt_min hθ hσ).le
    have hag:0≤ag:=by dsimp [ag];positivity
    have hbg:0≤bg:=by dsimp [bg,R,κ];positivity
    have hab':0≤ab:=by dsimp [ab];positivity
    have hbb:0≤bb:=by dsimp [bb,R,κ];positivity
    have hKg:0≤Kg:=relativeCauchyConstant_nonneg hCg;have hKb:0≤Kb:=relativeCauchyConstant_nonneg hCb
    have hD:0≤D:=(dyadicBalanceConstant_pos (by norm_num) (by norm_num)).le
    have hH:0 < max 1 T:=zero_lt_one.trans_le (le_max_left _ _)
    have hpoint (nr:ℕ):=hsource s T F hs hT h0 zX S ![np,nθ,nφ,nr] j
      a b I len w M A P L massScale Cs hS hS0 ha hb hab hlen hlenI hJI
      hM hA hP hL hm hw hCs hmq hmw hqσ hwσ hstable
    calc
      _ ≤ ∑'nr : ℕ, (ENNReal.ofReal (Kg*min (ag*Real.sqrt (max 1 T*cRep nr)) (bg/Real.sqrt (max 1 T*cRep nr)))+ ENNReal.ofReal (Kb*min (ab*Real.sqrt (max 1 T*cRep nr))
          (bb/Real.sqrt (max 1 T*cRep nr)))):=by
        apply ENNReal.tsum_le_tsum;intro nr
        split_ifs with hnr
        · have hn:=hpoint nr hnr HX HZ
          dsimp only [Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_fin_one,Matrix.cons_val,Fin.reduceFinMk] at hn;refine hn.trans_eq ?_
          exact ENNReal.ofReal_add (mul_nonneg hKg (by positivity)) (mul_nonneg hKb (by positivity))
        · exact bot_le
      _ ≤ ENNReal.ofReal (Kg*D*Real.sqrt (ag*bg))+
          ENNReal.ofReal (Kb*D*Real.sqrt (ab*bb)):=by
        rw [ENNReal.tsum_add];exact add_le_add (capped_sqrt_radius_ennreal_sum hag hbg hH hKg) (capped_sqrt_radius_ennreal_sum hab' hbb hH hKb)
      _ = _ := (ENNReal.ofReal_add (by positivity) (by positivity)).symm
  have hbalanceFactor {I p ν R κ φ γ:ℝ}
      (hI:0<I) (hp:0≤p) (hν:0≤ν) (hR:0≤R) (hκ:0≤κ)
      (hφ:0<φ) (hγ:0≤γ) :
      Real.sqrt ((I*p^2*ν^2*φ*γ)*(Real.sqrt I*R*ν*Real.sqrt κ*γ/φ))=
        (I:ℝ)^(3/4:ℝ)*p*ν^(3/2:ℝ)*Real.sqrt R*κ^(1/4:ℝ)*γ:=by
    have he:(I*p^2*ν^2*φ*γ)*(Real.sqrt I*R*ν*Real.sqrt κ*γ/φ)=
        (I*Real.sqrt I)*p^2*ν^3*R*Real.sqrt κ*γ^2:=by field_simp
    have hIs:Real.sqrt (I*Real.sqrt I)=(I:ℝ)^(3/4:ℝ):=by
      rw [Real.sqrt_mul hI.le,Real.sqrt_eq_rpow,Real.sqrt_eq_rpow,←Real.rpow_mul hI.le,←Real.rpow_add hI];congr 1;norm_num
    have hνs:Real.sqrt (ν^3)=ν^(3/2:ℝ):=by
      rw [Real.sqrt_eq_rpow,←Real.rpow_natCast_mul hν];norm_num
    have hκs:Real.sqrt (Real.sqrt κ)=κ^(1/4:ℝ):=by
      rw [Real.sqrt_eq_rpow,Real.sqrt_eq_rpow,←Real.rpow_mul hκ];congr 1;norm_num
    rw [he,Real.sqrt_mul (by positivity:0≤(I*Real.sqrt I)*p^2*ν^3*R*Real.sqrt κ),
      Real.sqrt_mul (by positivity:0≤(I*Real.sqrt I)*p^2*ν^3*R),
      Real.sqrt_mul (by positivity:0≤(I*Real.sqrt I)*p^2*ν^3),
      Real.sqrt_mul (by positivity:0≤(I*Real.sqrt I)*p^2),
      Real.sqrt_mul (by positivity:0≤I*Real.sqrt I),Real.sqrt_sq hp,Real.sqrt_sq hγ,hIs,hνs,hκs]
  have hgoodBalanceFactor {I p ν R κ φ θ:ℝ}
      (hI:0<I) (hp:0≤p) (hν:0≤ν) (hR:0≤R) (hκ:0≤κ)
      (hφ:0<φ) (hθ:0<θ) :
      Real.sqrt ((I*p^2*ν^2*φ^2/θ^2)*(Real.sqrt I*R*ν*Real.sqrt κ/θ^2))=
        (I:ℝ)^(3/4:ℝ)*p*ν^(3/2:ℝ)*Real.sqrt R*κ^(1/4:ℝ)*(φ/θ^2):=by
    have he:(I*p^2*ν^2*φ^2/θ^2)*(Real.sqrt I*R*ν*Real.sqrt κ/θ^2)=
        (I*p^2*ν^2*φ*(φ/θ^2))*(Real.sqrt I*R*ν*Real.sqrt κ*(φ/θ^2)/φ):=by
      field_simp
    rw [he]
    exact hbalanceFactor hI hp hν hR hκ hφ (by positivity)
  have hshortFactored :
      ∃ Cg Cb:ℝ,0 ≤ Cg ∧ 0 ≤ Cb ∧
      ∀ (s:Solution) (T:ℝ) (F:PhaseFlowOn s.E s.B T),EnergyPrefix s T → 0 ≤ T → (∀ z,s.f (0,z)=d.f₀ z) →
      ∀ (zX:ReceiverCurve T) (S:Set Phase) (np nθ nφ j:ℕ) (a b I len w M A P L massScale Cs:ℝ),
        IsCompact S → tsupport (fun z=>s.f (0,z))⊆S →
        0 ≤ a → b ≤ T → a ≤ b → 0 < len → len ≤ I → b-a ≤ I →
        0 < M → 0 ≤ A → 0 < P → 0 ≤ L → 0 < massScale → 0 < w → 128 ≤ Cs →
        massScale ≤ sRep np/128 → massScale ≤ w/8 →
        512 ≤ cRep j*sRep np →
        32 ≤ cRep j*w →
        2*len ≤ (Cs*(P/massScale)*(M/cRep j+Real.sqrt (A*L/cRep j)))⁻¹^2 →
        IncrementBootstrap (fun t=>(zX t).2) T M A P L →
        (∀z∈S,IncrementBootstrap (fun t=>(F.flow z t).2) T M A P L) →
        let p:=sRep np
        let θ:=cRep nθ
        let φ:=cRep nφ
        let σ:=cRep j
        let X:=fun t=>(prefixCurve T zX t).1
        let V:=fun t=>(prefixCurve T zX t).2
        let B:=fun nr=>rRCB T w ![np,nθ,nφ,nr] j
        let E:=s.E_cap
        let R:=Real.sqrt (1+I/len)
        let ν:=min θ σ
        let κ:=1+φ/σ
        let Kg:=relativeCauchyConstant Cg E
          (gFB s (fun t=>(prefixCurve T zX t).1) (fun t=>velocity (prefixCurve T zX t).2) 1 a b I nφ).toReal
        let Kb:=relativeCauchyConstant Cb E
          (2*(mFB s F.flow zX T 1 (max 0 (a-2*I)) (min T b) I nφ).toReal)
        let D:=dyadicBalanceConstant (1/2) (1/2)
        (∑'nr:ℕ,if max 1 T*cRep nr≤I then
          ∫⁻z:ConeCoordinate,pDSD s X V (B nr) z
            ∂pBM V (B nr) (Icc a b) else 0) ≤
        ENNReal.ofReal (D*(I:ℝ)^(3/4:ℝ)*p*Real.sqrt R*
          relativeSourceAngle θ φ σ*(Kg*(φ/θ^2)+Kb)):=by
    obtain ⟨Cg,Cb,hCg,hCb,hsource⟩:=hshortRadialSum;refine ⟨Cg,Cb,hCg,hCb,?_⟩
    intro s T F hs hT h0 zX S np nθ nφ j a b I len w M A P L massScale Cs hS hS0 ha hb hab hlen hlenI hJI hM hA hP hL hm hw hCs hmq hmw hqσ hwσ hstable HX HZ;dsimp only
    have hn:=hsource s T F hs hT h0 zX S np nθ nφ j a b I len w M A P L massScale Cs
      hS hS0 ha hb hab hlen hlenI hJI hM hA hP hL hm hw hCs hmq hmw hqσ hwσ hstable HX HZ
    dsimp only at hn
    have hp:0 ≤ sRep np:=by dsimp [sRep];positivity
    have hθ:=cappedRepresentative_pos nθ;have hφ:=cappedRepresentative_pos nφ;have hσ:=cappedRepresentative_pos j
    have hκ:0≤1+cRep nφ/cRep j:=by positivity
    have hb:=hbalanceFactor (hlen.trans_le hlenI) hp (le_min hθ.le hσ.le)
      (Real.sqrt_nonneg (1+I/len)) hκ hφ (by norm_num:(0:ℝ)≤1)
    simp only [mul_one] at hb;rw [hgoodBalanceFactor (hlen.trans_le hlenI) hp (le_min hθ.le hσ.le) (Real.sqrt_nonneg _) hκ hφ hθ,hb] at hn
    convert hn using 1
    congr 1;dsimp [relativeSourceAngle];ring
  have hshortClipped :
      ∃ Cg Cb:ℝ,0 ≤ Cg ∧ 0 ≤ Cb ∧
      ∀ (s:Solution) (T:ℝ) (F:PhaseFlowOn s.E s.B T),EnergyPrefix s T → 0 ≤ T → (∀ z,s.f (0,z)=d.f₀ z) →
      ∀ (zX:ReceiverCurve T) (S:Set Phase) (np nθ nφ j:ℕ) (a b I w M A P:ℝ),
        IsCompact S → tsupport (fun z=>s.f (0,z))⊆S →
        0 ≤ a → b ≤ T → a ≤ b → 0 < I → b-a ≤ I →
        0 < M → 0 ≤ A → 0 < P → 0 < w →
        512 ≤ cRep j*sRep np →
        32 ≤ cRep j*w →
        IncrementBootstrap (fun t=>(zX t).2) T M A P (Real.log (2+P)) →
        (∀z∈S,IncrementBootstrap (fun t=>(F.flow z t).2) T M A P (Real.log (2+P))) →
        let p:=sRep np
        let θ:=cRep nθ
        let φ:=cRep nφ
        let σ:=cRep j
        let X:=fun t=>(prefixCurve T zX t).1
        let V:=fun t=>(prefixCurve T zX t).2
        let B:=fun nr=>rRCB T w ![np,nθ,nφ,nr] j
        let E:=s.E_cap
        let R:=Real.sqrt (1+I/min I (stabilityLength P 16384 M A p w σ/2))
        let ν:=min θ σ
        let κ:=1+φ/σ
        let Kg:=relativeCauchyConstant Cg E
          (gFB s (fun t=>(prefixCurve T zX t).1) (fun t=>velocity (prefixCurve T zX t).2) 1 a b I nφ).toReal
        let Kb:=relativeCauchyConstant Cb E
          (2*(mFB s F.flow zX T 1 (max 0 (a-2*I)) (min T b) I nφ).toReal)
        let D:=dyadicBalanceConstant (1/2) (1/2)
        (∑'nr:ℕ,if max 1 T*cRep nr≤I then
          ∫⁻z:ConeCoordinate,pDSD s X V (B nr) z
            ∂pBM V (B nr) (Icc a b) else 0) ≤
        ENNReal.ofReal (D*(I:ℝ)^(3/4:ℝ)*p*Real.sqrt R*
          relativeSourceAngle θ φ σ*(Kg*(φ/θ^2)+Kb)):=by
    obtain ⟨Cg,Cb,hCg,hCb,hsource⟩:=hshortFactored;refine ⟨Cg,Cb,hCg,hCb,?_⟩
    intro s T F hs hT h0 zX S np nθ nφ j a b I w M A P hS hS0 ha hb hab hI hJI hM hA hP hw hpσ hwσ HX HZ;dsimp only
    let p:=sRep np
    let σ:=cRep j
    let L:=Real.log (2+P)
    let lam:=stabilityLength P 16384 M A p w σ
    let len:=min I (lam/2)
    let m:=min p w/128
    have hp:0<p:=by dsimp [p,sRep];positivity
    have hσ:0<σ:=cappedRepresentative_pos _
    have hlam:0<lam:=stabilityLength_pos hP (by norm_num) hM hp hw hσ
    have hlen:0<len:=lt_min hI (by positivity)
    have hlenI:len≤I:=min_le_left _ _
    have hlenlam:2*len≤lam:=by
      have hh:len≤lam/2:=min_le_right _ _;linarith only [hh]
    have hm:0 < m:=div_pos (lt_min hp hw) (by norm_num)
    have hmq:m≤p/128:=div_le_div_of_nonneg_right (min_le_left _ _) (by norm_num)
    have hmw:m≤w/8:=by
      have hh:min p w≤w:=min_le_right _ _;dsimp [m];linarith only [hh,hw]
    have hstable:2*len≤(128*(P/m)*(M/σ+Real.sqrt (A*L/σ)))⁻¹^2:=by
      dsimp only [m,L];rw [stability_massScale_identity]
      convert hlenlam using 1;norm_num [lam]
    exact hsource s T F hs hT h0 zX S np nθ nφ j a b I len w M A P L m 128
      hS hS0 ha hb hab hlen hlenI hJI hM hA hP (Real.log_nonneg (by linarith)) hm hw
      (by norm_num) hmq hmw hpσ hwσ hstable HX HZ
  obtain ⟨Cg,Cb,hCg,hCb,hsource⟩:=hshortClipped;refine ⟨Cg,Cb,hCg,hCb,?_⟩
  intro s T F hs hT h0 zX S np nφ a b I w M A P hS hS0 ha hb hab hI hJI hM hA hP hw HX HZ Sθ Sσ hθ hσ;dsimp only
  let p:=sRep np
  let φ:=cRep nφ
  let E:=s.E_cap
  let Kg:=relativeCauchyConstant Cg E
    (gFB s (fun t=>(prefixCurve T zX t).1)
      (fun t=>velocity (prefixCurve T zX t).2) 1 a b I nφ).toReal
  let Kb:=relativeCauchyConstant Cb E
    (2*(mFB s F.flow zX T 1 (max 0 (a-2*I)) (min T b) I nφ).toReal)
  let D:=dyadicBalanceConstant (1/2) (1/2)
  let R (j:ℕ):=Real.sqrt (Real.sqrt (1+I/min I (stabilityLength P 16384 M A p w (cRep j)/2)))
  let U (i j:ℕ):=R j*relativeSourceAngle (cRep i) φ (cRep j)*
    (Kg*(φ/(cRep i)^2)+Kb)
  have hp:0<p:=by dsimp [p,sRep];positivity
  have hφ:0<φ:=cappedRepresentative_pos _;have hKg:0≤Kg:=relativeCauchyConstant_nonneg hCg;have hKb:0≤Kb:=relativeCauchyConstant_nonneg hCb
  have hD:0≤D:=(dyadicBalanceConstant_pos (by norm_num) (by norm_num)).le
  have hU (i j:ℕ):0≤U i j:=by
    dsimp only [U]
    exact mul_nonneg (mul_nonneg (Real.sqrt_nonneg _) (relativeSourceAngle_nonneg
      (cappedRepresentative_pos i).le hφ.le (cappedRepresentative_pos j))) (by positivity)
  have hn:=remaining_stable_source_angular hI hP (by norm_num:(0:ℝ)<16384) hM hA hp hw hφ
    (by norm_num:(0:ℝ)<131080) (by norm_num:(0:ℝ)<16384) hKg hKb Sθ Sσ hθ
      (fun i hi j hj=>(hσ i hi j hj).1)
  calc
    _≤∑i∈Sθ,∑j∈Sσ i,ENNReal.ofReal ((D*(I : ℝ)^(3/4:ℝ)*p)*U i j) := by
      apply Finset.sum_le_sum;intro i hi;apply Finset.sum_le_sum;intro j hj
      have hh:=hsource s T F hs hT h0 zX S np i nφ j a b I w M A P hS hS0 ha hb hab
        hI hJI hM hA hP hw (hσ i hi j hj).2.1 (hσ i hi j hj).2.2 HX HZ
      dsimp only at hh
      simpa only [U,R,D,Kg,Kb,p,φ,E,mul_assoc] using hh
    _=ENNReal.ofReal ((D*(I : ℝ)^(3/4:ℝ)*p)*(∑i∈Sθ,∑j∈Sσ i,U i j)) := by
      rw [Finset.mul_sum];rw [ENNReal.ofReal_sum_of_nonneg]
      · apply Finset.sum_congr rfl
        intro i hi;rw [Finset.mul_sum,ENNReal.ofReal_sum_of_nonneg]
        exact fun j _=>mul_nonneg (by positivity) (hU i j)
      · intro i hi
        exact mul_nonneg (by positivity) (Finset.sum_nonneg (fun j _=>hU i j))
    _≤_ := ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left hn (by positivity))
lemma relativeCauchyConstant_factor (C E Z:ℝ):relativeCauchyConstant C E Z=relativeCauchyConstant C E 1*Real.sqrt Z:=by
 simp only [relativeCauchyConstant,Real.sqrt_one,mul_one];ring
lemma relative_source_balance_factor {I p ν R κ φ γ:ℝ} (hI:0<I) (hp:0≤p) (hν:0≤ν) (hR:0≤R) (hκ:0≤κ) (hφ:0<φ) (hγ:0≤γ):Real.sqrt ((I*p^2*ν^2*φ*γ)*(Real.sqrt I*R*ν*Real.sqrt κ*γ/φ))= (I:ℝ)^(3/4:ℝ)*p*ν^(3/2:ℝ)*Real.sqrt R*κ^(1/4:ℝ)*γ:=by
  have he:(I*p^2*ν^2*φ*γ)*(Real.sqrt I*R*ν*Real.sqrt κ*γ/φ)=
      (I*Real.sqrt I)*p^2*ν^3*R*Real.sqrt κ*γ^2:=by field_simp
  have hIs:Real.sqrt (I*Real.sqrt I)=(I:ℝ)^(3/4:ℝ):=by
    rw [Real.sqrt_mul hI.le,Real.sqrt_eq_rpow,Real.sqrt_eq_rpow,←Real.rpow_mul hI.le,←Real.rpow_add hI];congr 1;norm_num
  have hνs:Real.sqrt (ν^3)=ν^(3/2:ℝ):=by
    rw [Real.sqrt_eq_rpow,←Real.rpow_natCast_mul hν];norm_num
  have hκs:Real.sqrt (Real.sqrt κ)=κ^(1/4:ℝ):=by
    rw [Real.sqrt_eq_rpow,Real.sqrt_eq_rpow,←Real.rpow_mul hκ];congr 1;norm_num
  rw [he,Real.sqrt_mul (by positivity:0≤(I*Real.sqrt I)*p^2*ν^3*R*Real.sqrt κ),
    Real.sqrt_mul (by positivity:0≤(I*Real.sqrt I)*p^2*ν^3*R),
    Real.sqrt_mul (by positivity:0≤(I*Real.sqrt I)*p^2*ν^3),
    Real.sqrt_mul (by positivity:0≤(I*Real.sqrt I)*p^2),
    Real.sqrt_mul (by positivity:0≤I*Real.sqrt I),Real.sqrt_sq hp,Real.sqrt_sq hγ,hIs,hνs,hκs]
lemma relative_source_good_balance_factor {I p ν R κ φ θ:ℝ} (hI:0<I) (hp:0≤p) (hν:0≤ν) (hR:0≤R) (hκ:0≤κ) (hφ:0<φ) (hθ:0<θ):Real.sqrt ((I*p^2*ν^2*φ^2/θ^2)*(Real.sqrt I*R*ν*Real.sqrt κ/θ^2))= (I:ℝ)^(3/4:ℝ)*p*ν^(3/2:ℝ)*Real.sqrt R*κ^(1/4:ℝ)*(φ/θ^2):=by
 have he:(I*p^2*ν^2*φ^2/θ^2)*(Real.sqrt I*R*ν*Real.sqrt κ/θ^2)=
   (I*p^2*ν^2*φ*(φ/θ^2))*(Real.sqrt I*R*ν*Real.sqrt κ*(φ/θ^2)/φ):=by
  field_simp
 rw [he]
 exact relative_source_balance_factor hI hp hν hR hκ hφ (by positivity)
def directReceiverGoodBudget {T:ℝ} (s:Solution) (F:PhaseFlowOn s.E s.B T)
  (zX:ReceiverCurve T) (a b I:ℝ) (nφ:ℕ):ℝ :=
 (gFB s (fun t=>(prefixCurve T zX t).1)
  (fun t=>velocity (prefixCurve T zX t).2) 1 a b I nφ).toReal
def directReceiverMagneticBudget {T:ℝ} (s:Solution) (F:PhaseFlowOn s.E s.B T)
  (zX:ReceiverCurve T) (a b I:ℝ) (nφ:ℕ):ℝ :=
 2*(mFB s F.flow zX T 1 (max 0 (a-2*I)) (min T b) I nφ).toReal
lemma SmoothClassicalPrefix.directReceiverGoodBudget_sum {d:Datum} {s:Solution} {T:ℝ} (hs:SmoothClassicalPrefix d s T) (hd:Admissible d) (F:PhaseFlowOn s.E s.B T) (zX:ReceiverCurve T) {a b I:ℝ} (ha:0≤a) (hb:b≤T) (hI:0<I) (hJI:b-a≤I):Summable (directReceiverGoodBudget s F zX a b I) ∧ (∑'n,directReceiverGoodBudget s F zX a b I n)≤20*datumEnergyNumber d:=by
 have hJ:Icc a b⊆Icc (0:ℝ) T:=fun _ ht=>⟨ha.trans ht.1,ht.2.trans hb⟩
 have hh:=hs.energyPrefix.goodFieldBudget_uniform (fun t=>(prefixCurve T zX t).1)
  (fun t=>velocity (prefixCurve T zX t).2) 1 hJ hI hJI
 rw [hs.initial_energy_eq] at hh;norm_num only [Nat.reduceMul,Nat.reduceAdd,Nat.cast_ofNat] at hh
 have he:(5:ℝ≥0∞)*ENNReal.ofReal (4*datumEnergyNumber d)=ENNReal.ofReal (20*datumEnergyNumber d):=by
  rw [←ENNReal.ofReal_ofNat (n:=5),←ENNReal.ofReal_mul (by norm_num:(0:ℝ)≤5)]
  congr 1;ring
 rw [he] at hh;have hf:=ne_of_lt (lt_of_le_of_lt hh ENNReal.ofReal_lt_top);have hn:=ENNReal.ne_top_of_tsum_ne_top hf;refine ⟨ENNReal.summable_toReal hf,?_⟩
 dsimp only [directReceiverGoodBudget];rw [←ENNReal.tsum_toReal_eq hn];have h:=ENNReal.toReal_mono ENNReal.ofReal_ne_top hh
 rwa [ENNReal.toReal_ofReal (mul_nonneg (by norm_num) hd.datumEnergyNumber_nonneg)] at h
lemma SmoothClassicalPrefix.directReceiverMagneticBudget_sum {d:Datum} {s:Solution} {T:ℝ} (hs:SmoothClassicalPrefix d s T) (hd:Admissible d) (F:PhaseFlowOn s.E s.B T) (zX:ReceiverCurve T) {a b I:ℝ} (hI:0<I) (hJI:b-a≤I):Summable (directReceiverMagneticBudget s F zX a b I) ∧ (∑'n,directReceiverMagneticBudget s F zX a b I n)≤120*datumEnergyNumber d:=by
  have hJ:Icc (max 0 (a-2*I)) (min T b)⊆Icc (0:ℝ) T :=
    fun _ ht=>⟨(le_max_left _ _).trans ht.1,ht.2.trans (min_le_left _ _)⟩
  have hlen:min T b-max 0 (a-2*I)≤3*I:=by
    have h1:=min_le_right T b;have h2:=le_max_right 0 (a-2*I);linarith
  have hh:=hs.energyPrefix.magneticFieldBudget_uniform F.flow zX 1 hJ hI
    (by norm_num:(0:ℝ)≤3) hlen
  rw [hs.initial_energy_eq] at hh;norm_num only [Nat.reduceMul,Nat.reduceAdd,Nat.cast_ofNat] at hh
  have he:(10:ℝ≥0∞)*ENNReal.ofReal 3*ENNReal.ofReal (2*datumEnergyNumber d)=
      ENNReal.ofReal (60*datumEnergyNumber d):=by
    rw [←ENNReal.ofReal_ofNat (n:=10),←ENNReal.ofReal_mul (by norm_num:(0:ℝ)≤10),
      ←ENNReal.ofReal_mul (by norm_num:(0:ℝ)≤10*3)]
    congr 1;ring
  rw [he] at hh;have hf:=ne_of_lt (lt_of_le_of_lt hh ENNReal.ofReal_lt_top);have hn:=ENNReal.ne_top_of_tsum_ne_top hf;have hsum:=ENNReal.summable_toReal hf;refine ⟨hsum.mul_left 2,?_⟩
  dsimp only [directReceiverMagneticBudget];rw [tsum_mul_left,←ENNReal.tsum_toReal_eq hn];have h:=ENNReal.toReal_mono ENNReal.ofReal_ne_top hh
  rw [ENNReal.toReal_ofReal (mul_nonneg (by norm_num) hd.datumEnergyNumber_nonneg)] at h
  linarith
lemma budget_sqrt_weight_sum {ι:Type*} (S:Finset ι) (G W:ι→ℝ) {E N:ℝ} (hG:∀i∈S,0≤G i) (hW:∀i∈S,0≤W i) (hE:0≤E) (hN:0≤N) (hbudget:∑i∈S,G i≤E) (hweight:∑i∈S,W i≤N):∑i∈S,Real.sqrt (G i)*Real.sqrt (W i)≤Real.sqrt E*Real.sqrt N:=by
 have hc:=Finset.sum_mul_sq_le_sq_mul_sq S (fun i=>Real.sqrt (G i)) (fun i=>Real.sqrt (W i))
 have he:(∑i∈S,(Real.sqrt (G i))^2)=∑i∈S,G i:=Finset.sum_congr rfl (fun i hi=>Real.sq_sqrt (hG i hi))
 have hn:(∑i∈S,(Real.sqrt (W i))^2)=∑i∈S,W i:=Finset.sum_congr rfl (fun i hi=>Real.sq_sqrt (hW i hi))
 rw [he,hn] at hc;have hu:=mul_le_mul hbudget hweight (Finset.sum_nonneg hW) hE
 have hp:0≤Real.sqrt E*Real.sqrt N:=by positivity
 have hs:(Real.sqrt E*Real.sqrt N)^2=E*N:=by rw [mul_pow,Real.sq_sqrt hE,Real.sq_sqrt hN]
 nlinarith
lemma budget_sqrt_sum {ι:Type*} (S:Finset ι) (G:ι→ℝ) {E N:ℝ} (hG:∀i∈S,0≤G i) (hE:0≤E) (hN:0≤N) (hbudget:∑i∈S,G i≤E) (hcard:(S.card:ℝ)≤N):∑i∈S,Real.sqrt (G i)≤Real.sqrt E*Real.sqrt N:=by
  have hh:=budget_sqrt_weight_sum S G (fun _=>1) hG (by intros;norm_num) hE hN hbudget
    (by simpa using hcard)
  simpa only [Real.sqrt_one,mul_one] using hh
lemma source_sqrt_sum_bound {x:ℝ} (_hx:0≤x) (S:Finset ℕ) (hS:∀n∈S,sRep n≤x):∑n∈S,Real.sqrt (sRep n)≤4*Real.sqrt x:=by
  have hp (n:ℕ):0 ≤ sRep n:=by dsimp [sRep];positivity
  have hgeom (N:ℕ):∑n∈Finset.range (N+1),Real.sqrt (sRep n)≤4*Real.sqrt (sRep N):=by
    induction N with
    | zero=>norm_num [sRep,Finset.sum_range_succ]
    | succ N ih =>
      rw [Finset.sum_range_succ]
      have he:sRep (N+1)=2*sRep N:=by
        dsimp only [sRep];rw [pow_succ];ring
      rw [he,Real.sqrt_mul (by norm_num:(0:ℝ)≤2)]
      have hs:(4:ℝ)≤3*Real.sqrt 2:=by nlinarith [Real.sq_sqrt (by norm_num:(0:ℝ)≤2),Real.sqrt_nonneg 2]
      nlinarith [mul_le_mul_of_nonneg_right hs (Real.sqrt_nonneg (sRep N))]
  by_cases hne:S.Nonempty
  · let N:=S.max' hne
    have hsub:S⊆Finset.range (N+1):=by
      intro n hn;apply Finset.mem_range.mpr;have hh:=S.le_max' n hn;change n≤N at hh
      omega
    have hs:(∑n∈S,Real.sqrt (sRep n))≤∑n∈Finset.range (N+1),Real.sqrt (sRep n) :=
      Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _=>Real.sqrt_nonneg _)
    exact hs.trans ((hgeom N).trans (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (hS N (S.max'_mem hne))) (by norm_num)))
  · rw [Finset.not_nonempty_iff_eq_empty.mp hne,Finset.sum_empty]
    positivity
lemma receiver_scale_card {P w:ℝ} (hP:1≤P) (hw:0<w) (hwP:w≤P) (hL:1≤Real.log (2+P)) (S:Finset ℕ) (hS:∀n∈S,1/w≤cRep n):(S.card:ℝ)≤pairCountConstant*Real.log (2+P):=by
 obtain ⟨N,hN,hcard⟩:=exists_dyadic_count_log hP
 have hsub:S⊆Finset.range N:=by
  intro n hn;apply Finset.mem_range.mpr;apply index_lt_of_two_pow_le _ hN
  have hh:=mul_le_mul_of_nonneg_right (hS n hn) (show 0≤(2:ℝ)^n by positivity)
  rw [cappedRepresentative_mul_pow] at hh
  have hh':(2:ℝ)^n≤w:=by
   have he:(1/w)*(2:ℝ)^n=(2:ℝ)^n/w:=by ring
   rw [he] at hh
   exact (div_le_iff₀ hw).mp hh |>.trans_eq (one_mul w)
  exact hh'.trans hwP
 have hc:(S.card:ℝ)≤(N:ℝ):=by
  exact_mod_cast (Finset.card_le_card hsub).trans_eq (Finset.card_range N)
 apply hc.trans (hcard.trans _)
 have hd:=div_le_div_of_nonneg_right
  (Real.log_le_log (zero_lt_one.trans_le hP) (by linarith:P≤2+P))
  (Real.log_pos (by norm_num:(1:ℝ)<2)).le
 unfold pairCountConstant;simp only [div_eq_mul_inv,one_mul] at hd ⊢;nlinarith
lemma receiver_good_sqrt_sum (S:Finset ℕ) (G:ℕ→ℝ) {E:ℝ} (hG:∀n∈S,0≤G n) (hE:0≤E) (hbudget:∑n∈S,G n≤E):∑n∈S,Real.sqrt (G n)*Real.sqrt (cRep n)≤Real.sqrt E*Real.sqrt 2:=by
  apply budget_sqrt_weight_sum S G cRep hG
    (fun n _=>(cappedRepresentative_pos n).le) hE (by norm_num) hbudget
  have hh:=capped_positive_power_sum_unscaled (by norm_num:(0:ℝ)<1)
    (by norm_num:(0:ℝ)<1) S (fun n _=>cappedRepresentative_le_one n)
  norm_num at hh;exact hh
lemma source_stability_sqrt_sum_upper {P Q w:ℝ} (hP:0<P) (hQ:0<Q) (hw:0<w) (hwQ:w≤Q) (S:Finset ℕ) (hS:∀n∈S,sRep n≤Q):∑n∈S,sRep n*Real.sqrt (P/min (sRep n) w)≤ 4*Q*Real.sqrt (P/w):=by
  have hp (n:ℕ):0<sRep n:=by dsimp [sRep];positivity
  have hpoint (n:ℕ) (hn:n∈S) :
      sRep n*Real.sqrt (P/min (sRep n) w)≤
        Real.sqrt Q*Real.sqrt (P/w)*Real.sqrt (sRep n):=by
    let p:=sRep n
    have hm:0 < min p w:=lt_min (hp n) hw;have hprod:=product_le_min_scale (hp n).le hw.le (hS n hn) hwQ
    have hratio:p/min p w≤Q/w:=(div_le_div_iff₀ hm hw).mpr (by simpa only [p,mul_comm] using hprod)
    have hq:p^2*(P/min p w)≤Q*(P/w)*p:=by
      calc
        _=(P*p)*(p/min p w) := by ring
        _≤(P*p)*(Q/w) := mul_le_mul_of_nonneg_left hratio (mul_nonneg hP.le (hp n).le)
        _=_ := by ring
    have heL:(p*Real.sqrt (P/min p w))^2=p^2*(P/min p w):=by
      rw [mul_pow,Real.sq_sqrt (div_nonneg hP.le hm.le)]
    have heR:(Real.sqrt Q*Real.sqrt (P/w)*Real.sqrt p)^2=Q*(P/w)*p:=by
      simp only [mul_pow,Real.sq_sqrt hQ.le,Real.sq_sqrt (div_nonneg hP.le hw.le),Real.sq_sqrt (show 0≤p from (hp n).le)]
    have hpos:0≤Real.sqrt Q*Real.sqrt (P/w)*Real.sqrt p:=by positivity
    nlinarith
  calc
    _≤∑n∈S,Real.sqrt Q*Real.sqrt (P/w)*Real.sqrt (sRep n) := Finset.sum_le_sum hpoint
    _=(Real.sqrt Q*Real.sqrt (P/w))*(∑n∈S,Real.sqrt (sRep n)) := (Finset.mul_sum ..).symm
    _≤(Real.sqrt Q*Real.sqrt (P/w))*(4*Real.sqrt Q) :=
      mul_le_mul_of_nonneg_left (source_sqrt_sum_bound hQ.le S hS) (by positivity)
    _=4*(Real.sqrt Q)^2*Real.sqrt (P/w) := by ring
    _=4*Q*Real.sqrt (P/w) := by rw [Real.sq_sqrt hQ.le]
lemma rpow_three_quarters_le_sqrt {I:ℝ} (hI:0<I) (hI1:I≤1):(I:ℝ)^(3/4:ℝ)≤Real.sqrt I:=by
 rw [Real.sqrt_eq_rpow]
 exact Real.rpow_le_rpow_of_exponent_ge hI hI1 (by norm_num)
lemma plain_magnetic_three_quarters {I L:ℝ} (hI:0<I) (hL:0≤L):(I:ℝ)^(3/4:ℝ)*Real.sqrt L≤Real.sqrt I+I*L:=by
  have he:(I:ℝ)^(3/4:ℝ)=Real.sqrt I*(I:ℝ)^(1/4:ℝ):=by
    rw [Real.sqrt_eq_rpow,←Real.rpow_add hI];congr 1;norm_num
  have he':Real.sqrt I*((I:ℝ)^(1/4:ℝ)*Real.sqrt L)^2=I*L:=by
    rw [mul_pow,Real.sq_sqrt hL,←Real.rpow_natCast,←Real.rpow_mul hI.le,Real.sqrt_eq_rpow];rw [←mul_assoc,←Real.rpow_add hI];norm_num
  have hx:(I:ℝ)^(1/4:ℝ)*Real.sqrt L≤1+((I:ℝ)^(1/4:ℝ)*Real.sqrt L)^2:=by
    nlinarith [sq_nonneg ((I:ℝ)^(1/4:ℝ)*Real.sqrt L-1/2)]
  have hh:=mul_le_mul_of_nonneg_left hx (Real.sqrt_nonneg I);rw [mul_add,mul_one,he'] at hh
  calc
    _=Real.sqrt I*((I : ℝ)^(1/4:ℝ)*Real.sqrt L) := by rw [he]; ring
    _≤_ := hh
lemma source_parameter_scalar {M A L X:ℝ} (hM:1≤M) (hA:1≤A) (hL:1≤L) (hX:1≤X):(Real.sqrt M+Real.sqrt (Real.sqrt (A*L)))*Real.sqrt X*Real.sqrt L≤ (M+Real.sqrt A)*X*L:=by
  have hM0:0≤M:=zero_le_one.trans hM;have hA0:0≤A:=zero_le_one.trans hA;have hL0:0≤L:=zero_le_one.trans hL;have hX0:0≤X:=zero_le_one.trans hX;have hrootM:Real.sqrt M≤M:=Real.sqrt_le_self_iff.mpr (Or.inr hM);have hrootL:Real.sqrt L≤L:=Real.sqrt_le_self_iff.mpr (Or.inr hL);have hrootX:Real.sqrt X≤X:=Real.sqrt_le_self_iff.mpr (Or.inr hX);have hAL:1≤A*L:=one_le_mul_of_one_le_of_one_le hA hL
  have hrootAL:1≤Real.sqrt (A*L):=by simpa using Real.sqrt_le_sqrt hAL
  have hdouble:Real.sqrt (Real.sqrt (A*L))≤Real.sqrt A*Real.sqrt L:=by
    rw [←Real.sqrt_mul hA0];exact Real.sqrt_le_self_iff.mpr (Or.inr hrootAL)
  have hU:(Real.sqrt M+Real.sqrt (Real.sqrt (A*L)))*Real.sqrt L≤(M+Real.sqrt A)*L:=by
    calc
      _≤(M+Real.sqrt A*Real.sqrt L)*Real.sqrt L := mul_le_mul_of_nonneg_right (add_le_add hrootM hdouble) (Real.sqrt_nonneg L)
      _=M*Real.sqrt L+Real.sqrt A*L := by
        rw [add_mul];rw [mul_assoc,←pow_two,Real.sq_sqrt hL0]
      _≤M*L+Real.sqrt A*L := add_le_add (mul_le_mul_of_nonneg_left hrootL hM0) le_rfl
      _=_ := by ring
  calc
    _=((Real.sqrt M+Real.sqrt (Real.sqrt (A*L)))*Real.sqrt L)*Real.sqrt X := by ring
    _≤((M+Real.sqrt A)*L)*X := mul_le_mul hU hrootX (Real.sqrt_nonneg X) (by positivity)
    _=_ := by ring
lemma remaining_source_uniform_numerics {I P w M A L a b c:ℝ} (hI:0<I) (hI1:I≤1) (hP:0<P) (hw:0<w) (hwP:w≤P) (hM:1≤M) (hA:1≤A) (hL:1≤L) (ha:0≤a) (hb:0≤b) (hc:0≤c):2*P*(I:ℝ)^(3/4:ℝ)*(a+b*Real.sqrt L)+4*I*P*Real.sqrt (P/w)*(Real.sqrt M+Real.sqrt (Real.sqrt (A*L)))*c*Real.sqrt L≤ (2*a+2*b+4*c)*(P*Real.sqrt I+(M+Real.sqrt A)*I*P^2*L/w):=by
  let Q:=P*Real.sqrt I
  let V:=(M+Real.sqrt A)*I*P^2*L/w
  have hM0:0≤M:=zero_le_one.trans hM;have hA0:0≤A:=zero_le_one.trans hA;have hL0:0≤L:=zero_le_one.trans hL
  have hQ:0≤Q:=by dsimp [Q];positivity
  have hV:0≤V:=by dsimp [V];positivity
  have hX:1≤P/w:=(le_div_iff₀ hw).mpr (by simpa using hwP)
  have hplain:=rpow_three_quarters_le_sqrt hI hI1;have hmag:=plain_magnetic_three_quarters hI hL0
  have hPL:I*P*L≤V:=by
    have hM1:1≤M+Real.sqrt A:=by linarith [Real.sqrt_nonneg A]
    have hx:1≤(M+Real.sqrt A)*(P/w):=one_le_mul_of_one_le_of_one_le hM1 hX
    have hh:=mul_le_mul_of_nonneg_left hx (show 0≤I*P*L by positivity)
    calc
      _=(I*P*L)*1 := (mul_one _).symm
      _≤(I*P*L)*((M+Real.sqrt A)*(P/w)) := hh
      _=V := by dsimp [V]; ring
  have hg:2*P*(I:ℝ)^(3/4:ℝ)*a≤2*a*Q:=by
    have hh:=mul_le_mul_of_nonneg_left hplain (show 0≤2*P*a by positivity)
    dsimp only [Q];nlinarith only [hh]
  have hb':2*P*(I:ℝ)^(3/4:ℝ)*b*Real.sqrt L≤2*b*(Q+V):=by
    have hh:=mul_le_mul_of_nonneg_left hmag (show 0≤2*P*b by positivity)
    have hh':=mul_le_mul_of_nonneg_left hPL (show 0≤2*b by positivity)
    dsimp only [Q] at *;nlinarith only [hh,hh']
  have hp':4*I*P*Real.sqrt (P/w)*(Real.sqrt M+Real.sqrt (Real.sqrt (A*L)))*c*Real.sqrt L≤4*c*V:=by
    calc
      _=(4*I*P*c)*((Real.sqrt M+Real.sqrt (Real.sqrt (A*L)))*Real.sqrt (P/w)*Real.sqrt L) := by ring
      _≤(4*I*P*c)*((M+Real.sqrt A)*(P/w)*L) :=
        mul_le_mul_of_nonneg_left (source_parameter_scalar hM hA hL hX) (by positivity)
      _=4*c*V := by dsimp [V]; ring
  dsimp only [Q,V] at hg hb' hp' hQ hV ⊢;nlinarith [mul_nonneg ha hV,mul_nonneg hc hQ]
lemma receiver_shared_two_budget_sum (S:Finset ℕ) (G B:ℕ→ℝ) {Eg Eb N g b g₀ g₁ b₀ b₁ x:ℝ} (hG:∀n∈S,0≤G n) (hB:∀n∈S,0≤B n) (hEg:0≤Eg) (hEb:0≤Eb) (hN:0≤N) (hg:0≤g) (hb:0≤b) (hg₀:0≤g₀) (hg₁:0≤g₁) (hb₀:0≤b₀) (hb₁:0≤b₁) (hx:0≤x) (hbudgetG:∑n∈S,G n≤Eg) (hbudgetB:∑n∈S,B n≤Eb) (hcard:(S.card:ℝ)≤N):∑n∈S,(g*Real.sqrt (G n)*(g₀*Real.sqrt (cRep n)+x*g₁)+b*Real.sqrt (B n)*(b₀+x*b₁))≤ g*g₀*Real.sqrt Eg*Real.sqrt 2+b*b₀*Real.sqrt Eb*Real.sqrt N+x*(g*g₁*Real.sqrt Eg+b*b₁*Real.sqrt Eb)*Real.sqrt N:=by
  have hgw:=receiver_good_sqrt_sum S G hG hEg hbudgetG;have hgs:=budget_sqrt_sum S G hG hEg hN hbudgetG hcard;have hbs:=budget_sqrt_sum S B hB hEb hN hbudgetB hcard
  calc
    _=(g*g₀)*(∑n∈S,Real.sqrt (G n)*Real.sqrt (cRep n))+ (b*b₀)*(∑n∈S,Real.sqrt (B n))+
        (x*g*g₁)*(∑n∈S,Real.sqrt (G n))+(x*b*b₁)*(∑n∈S,Real.sqrt (B n)):=by
      simp only [Finset.mul_sum,←Finset.sum_add_distrib];apply Finset.sum_congr rfl;intro n hn;ring
    _≤(g*g₀)*(Real.sqrt Eg*Real.sqrt 2)+(b*b₀)*(Real.sqrt Eb*Real.sqrt N)+
        (x*g*g₁)*(Real.sqrt Eg*Real.sqrt N)+(x*b*b₁)*(Real.sqrt Eb*Real.sqrt N):=by
      exact add_le_add (add_le_add (add_le_add
        (mul_le_mul_of_nonneg_left hgw (by positivity))
        (mul_le_mul_of_nonneg_left hbs (by positivity)))
        (mul_le_mul_of_nonneg_left hgs (by positivity)))
        (mul_le_mul_of_nonneg_left hbs (by positivity))
    _=_ := by ring
lemma momentum_affine_stability_sum_upper {P Q w a b:ℝ} (hP:0<P) (hQ:0<Q) (hw:0<w) (hwQ:w≤Q) (ha:0≤a) (hb:0≤b) (S:Finset ℕ) (hS:∀n∈S,sRep n≤Q):∑n∈S,sRep n*(a+b*Real.sqrt (P/min (sRep n) w))≤ 2*Q*a+4*Q*Real.sqrt (P/w)*b:=by
  calc
    _=(∑n∈S,sRep n)*a+(∑n∈S,sRep n*Real.sqrt (P/min (sRep n) w))*b := by
      simp only [Finset.sum_mul,←Finset.sum_add_distrib];apply Finset.sum_congr rfl;intro n hn;ring
    _≤_ := add_le_add (mul_le_mul_of_nonneg_right (sourceRepresentative_sum_bound hQ.le S hS) ha) (mul_le_mul_of_nonneg_right (source_stability_sqrt_sum_upper hP hQ hw hwQ S hS) hb)
lemma remaining_source_budget_total (Sp Sφ:Finset ℕ) (G B:ℕ→ℝ) {I P w M A L Eg Eb N g b g₀ g₁ b₀ b₁ H:ℝ} (hI:0<I) (hI1:I≤1) (hP:0<P) (hw:0<w) (hwP:w≤P) (hM:1≤M) (hA:1≤A) (hL:1≤L) (hG:∀n∈Sφ,0≤G n) (hB:∀n∈Sφ,0≤B n) (hEg:0≤Eg) (hEb:0≤Eb) (hN:0≤N) (hg:0≤g) (hb:0≤b) (hg₀:0≤g₀) (hg₁:0≤g₁) (hb₀:0≤b₀) (hb₁:0≤b₁) (hH:0≤H) (hbudgetG:∑n∈Sφ,G n≤Eg) (hbudgetB:∑n∈Sφ,B n≤Eb) (hcard:(Sφ.card:ℝ)≤N*L) (hp:∀n∈Sp,sRep n≤128*P) :
    let U:=Real.sqrt M+Real.sqrt (Real.sqrt (A*L))
    let a:=g*g₀*Real.sqrt Eg*Real.sqrt 2
    let b':=b*b₀*Real.sqrt Eb*Real.sqrt N
    let c:=H*(g*g₁*Real.sqrt Eg+b*b₁*Real.sqrt Eb)*Real.sqrt N
    (∑np∈Sp,∑nf∈Sφ,(I:ℝ)^(3/4:ℝ)*sRep np*(g*Real.sqrt (G nf)*(g₀*Real.sqrt (cRep nf)+H*(I:ℝ)^(1/4:ℝ)*Real.sqrt (P/min (sRep np) w)*U*g₁)+b*Real.sqrt (B nf)*(b₀+H*(I:ℝ)^(1/4:ℝ)*Real.sqrt (P/min (sRep np) w)*U*b₁)))≤
      128*(2*a+2*b'+4*c)*(P*Real.sqrt I+(M+Real.sqrt A)*I*P^2*L/w):=by
  dsimp only
  let U:=Real.sqrt M+Real.sqrt (Real.sqrt (A*L))
  let a:=g*g₀*Real.sqrt Eg*Real.sqrt 2
  let b':=b*b₀*Real.sqrt Eb*Real.sqrt N
  let c:=H*(g*g₁*Real.sqrt Eg+b*b₁*Real.sqrt Eb)*Real.sqrt N
  have hU:0≤U:=by dsimp [U];positivity
  have ha:0≤a:=by dsimp [a];positivity
  have hb':0≤b':=by dsimp [b'];positivity
  have hc:0≤c:=by dsimp [c];positivity
  have hL0:0≤L:=zero_le_one.trans hL
  have hquarter:(I:ℝ)^(3/4:ℝ)*(I:ℝ)^(1/4:ℝ)=I:=by
    rw [←Real.rpow_add hI];norm_num
  have hinner (np:ℕ) :
      (∑nf∈Sφ,(I:ℝ)^(3/4:ℝ)*sRep np*(g*Real.sqrt (G nf)*(g₀*Real.sqrt (cRep nf)+H*(I:ℝ)^(1/4:ℝ)*Real.sqrt (P/min (sRep np) w)*U*g₁)+b*Real.sqrt (B nf)*(b₀+H*(I:ℝ)^(1/4:ℝ)*Real.sqrt (P/min (sRep np) w)*U*b₁)))≤
      (I:ℝ)^(3/4:ℝ)*sRep np*
        (a+b'*Real.sqrt L+((I:ℝ)^(1/4:ℝ)*U*c*Real.sqrt L)*Real.sqrt (P/min (sRep np) w)):=by
    rw [←Finset.mul_sum]
    have hs:=receiver_shared_two_budget_sum Sφ G B hG hB hEg hEb
      (mul_nonneg hN hL0) hg hb hg₀ hg₁ hb₀ hb₁
      (show 0≤H*(I:ℝ)^(1/4:ℝ)*Real.sqrt (P/min (sRep np) w)*U by positivity)
      hbudgetG hbudgetB hcard
    apply mul_le_mul_of_nonneg_left _ (by dsimp [sRep];positivity)
    calc
      _≤_ := hs
      _=_ := by rw [Real.sqrt_mul hN]; dsimp [a,b',c]; ring
  calc
    _≤∑np∈Sp,(I : ℝ)^(3/4:ℝ)*sRep np* (a+b'*Real.sqrt L+((I : ℝ)^(1/4:ℝ)*U*c*Real.sqrt L)*Real.sqrt (P/min (sRep np) w)) :=
      Finset.sum_le_sum (fun np _=>hinner np)
    _=(I : ℝ)^(3/4:ℝ)*(∑np∈Sp,sRep np*
        (a+b'*Real.sqrt L+((I:ℝ)^(1/4:ℝ)*U*c*Real.sqrt L)*Real.sqrt (P/min (sRep np) w))):=by
      rw [Finset.mul_sum];apply Finset.sum_congr rfl;intro np hnp;ring
    _≤(I : ℝ)^(3/4:ℝ)*(2*(128*P)*(a+b'*Real.sqrt L)+ 4*(128*P)*Real.sqrt (P/w)*((I : ℝ)^(1/4:ℝ)*U*c*Real.sqrt L)) :=
      mul_le_mul_of_nonneg_left (momentum_affine_stability_sum_upper hP (by positivity) hw
        (by linarith:w≤128*P) (by positivity) (by positivity) Sp hp) (by positivity)
    _=128*(2*P*(I : ℝ)^(3/4:ℝ)*(a+b'*Real.sqrt L)+4*I*P*Real.sqrt (P/w)*U*c*Real.sqrt L) := by
      calc
        _=128*(2*P*(I : ℝ)^(3/4:ℝ)*(a+b'*Real.sqrt L)+
          4*((I:ℝ)^(3/4:ℝ)*(I:ℝ)^(1/4:ℝ))*P*Real.sqrt (P/w)*U*c*Real.sqrt L):=by ring
        _=_ := by rw [hquarter]
    _≤_ := by
      have hh:=mul_le_mul_of_nonneg_left
        (remaining_source_uniform_numerics hI hI1 hP hw hwP hM hA hL ha hb' hc)
        (by norm_num:(0:ℝ)≤128)
      simpa only [U,a,b',c,mul_assoc] using hh
lemma receiver_scale_card_enlarged {P w:ℝ} (hP:1≤P) (hw:0<w) (hwP:w≤P) (hL:1≤Real.log (2+P)) (S:Finset ℕ) (hS:∀n∈S,1/(32*w)≤cRep n):(S.card:ℝ)≤(1+Real.log 32)*pairCountConstant*Real.log (2+P):=by
  have hP0:0<P:=zero_lt_one.trans_le hP
  have hP':1≤32*P:=by linarith
  have hlog:Real.log (2+P)≤Real.log (2+32*P) :=
    Real.log_le_log (by positivity) (by linarith)
  have hc:=receiver_scale_card hP' (by positivity:0<32*w)
    (mul_le_mul_of_nonneg_left hwP (by norm_num:(0:ℝ)≤32)) (hL.trans hlog) S hS
  have hl:Real.log (2+32*P)≤(1+Real.log 32)*Real.log (2+P):=by
    calc
      _≤Real.log (32*(2+P)) := Real.log_le_log (by positivity) (by linarith)
      _=Real.log 32+Real.log (2+P) := Real.log_mul (by norm_num) (by positivity)
      _≤_ := by nlinarith [Real.log_nonneg (by norm_num : (1:ℝ)≤32)]
  have hN:0≤pairCountConstant:=by unfold pairCountConstant;positivity
  exact hc.trans (by nlinarith [mul_le_mul_of_nonneg_left hl hN])
lemma remainingGoodConstant_nonneg {K κ β:ℝ} (hK:0≤K) (hκ:0≤κ) (hβ:0≤β) (hβ1:β≤1/2):0≤remainingGoodConstant K κ β:=by
  unfold remainingGoodConstant
  exact mul_nonneg (mul_nonneg (relativeAngularConstant_nonneg hK hκ (by linarith))
    (inv_nonneg.mpr (sub_nonneg.mpr (Real.rpow_le_one (by norm_num) (by norm_num) (by linarith)))))
    (Real.rpow_nonneg hκ _)
lemma remainingMagneticConstant_nonneg {K κ β:ℝ} (hK:0≤K) (hκ:0≤κ) (_hβ:0≤β) (hβ1:β≤1/2):0≤remainingMagneticConstant K κ β:=by
  unfold remainingMagneticConstant
  exact mul_nonneg (relativeAngularConstant_nonneg hK hκ (by linarith))
    (inv_nonneg.mpr (sub_nonneg.mpr (Real.rpow_le_one (by norm_num) (by norm_num) (by linarith))))
lemma Admissible.direct_remaining_source_short_uniform_expanded {d:Datum} (hd:Admissible d):∃C:ℝ,0≤C ∧ ∀ (s:Solution) (T:ℝ) (F:PhaseFlowOn s.E s.B T),SmoothClassicalPrefix d s T → 0≤T → ∀ (zX:ReceiverCurve T) (S:Set Phase) (a b I w M A P:ℝ),IsCompact S → tsupport (fun z=>s.f (0,z))⊆S → 0≤a → b≤T → a≤b → 0<I → I≤1 → b-a≤I → 1≤M → 1≤A → 1≤P → 1≤Real.log (2+P) → 0<w → w≤P → IncrementBootstrap (fun t=>(zX t).2) T M A P (Real.log (2+P)) → (∀z∈S,IncrementBootstrap (fun t=>(F.flow z t).2) T M A P (Real.log (2+P))) → ∀ (Sp Sφ:Finset ℕ) (Sθ:ℕ→ℕ→Finset ℕ) (Sσ:ℕ→ℕ→ℕ→Finset ℕ),(∀np∈Sp,sRep np≤128*P) → (∀nf∈Sφ,1/(32*w)≤cRep nf) → (∀np∈Sp,∀nf∈Sφ,∀nt∈Sθ np nf,cRep nf≤16384*cRep nt) → (∀np∈Sp,∀nf∈Sφ,∀nt∈Sθ np nf,∀j∈Sσ np nf nt,cRep j≤131080*cRep nt ∧ 512≤cRep j*sRep np ∧ 32≤cRep j*w) →
      let X:=fun t=>(prefixCurve T zX t).1
      let V:=fun t=>(prefixCurve T zX t).2
      let B:=fun np nt nf j nr=>rRCB T w ![np,nt,nf,nr] j
      (∑np∈Sp,∑nf∈Sφ,∑nt∈Sθ np nf,∑j∈Sσ np nf nt,∑'nr:ℕ,
        if max 1 T*cRep nr≤I then
          ∫⁻z:ConeCoordinate,pDSD s X V (B np nt nf j nr) z
            ∂pBM V (B np nt nf j nr) (Icc a b) else 0)≤
      ENNReal.ofReal (C*(P*Real.sqrt I+(M+Real.sqrt A)*I*P^2*Real.log (2+P)/w)):=by
  classical
  obtain ⟨Cg,Cb,hCg,hCb,hbin⟩:=hd.direct_source_shared_short_angles_expanded
  let E:=datumEnergyNumber d
  let Eg:=20*E
  let Eb:=120*E
  let N:=(1+Real.log 32)*pairCountConstant
  let g:=relativeCauchyConstant Cg E 1
  let b':=relativeCauchyConstant Cb E 1
  let g₀:=2*remainingGoodConstant 131080 16384 0
  let g₁:=remainingGoodConstant 131080 16384 (1/2)
  let b₀:=2*remainingMagneticConstant 131080 16384 0
  let b₁:=remainingMagneticConstant 131080 16384 (1/2)
  let H:=2*Real.sqrt 16384
  let D:=dyadicBalanceConstant (1/2) (1/2)
  let aa:=g*g₀*Real.sqrt Eg*Real.sqrt 2
  let bb:=b'*b₀*Real.sqrt Eb*Real.sqrt N
  let cc:=H*(g*g₁*Real.sqrt Eg+b'*b₁*Real.sqrt Eb)*Real.sqrt N
  have hE:0≤E:=hd.datumEnergyNumber_nonneg
  have hEg:0≤Eg:=by dsimp [Eg];positivity
  have hEb:0≤Eb:=by dsimp [Eb];positivity
  have hN:0≤N:=by dsimp [N,pairCountConstant];positivity
  have hg:0≤g:=relativeCauchyConstant_nonneg hCg;have hb':0≤b':=relativeCauchyConstant_nonneg hCb
  have hg₀:0≤g₀:=mul_nonneg (by norm_num) (remainingGoodConstant_nonneg (by norm_num) (by norm_num) (by norm_num) (by norm_num))
  have hg₁:0≤g₁:=remainingGoodConstant_nonneg (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hb₀:0≤b₀:=mul_nonneg (by norm_num) (remainingMagneticConstant_nonneg (by norm_num) (by norm_num) (by norm_num) (by norm_num))
  have hb₁:0≤b₁:=remainingMagneticConstant_nonneg (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hH:0≤H:=by dsimp [H];positivity
  have hD:0≤D:=(dyadicBalanceConstant_pos (by norm_num) (by norm_num)).le
  have haa:0≤aa:=by dsimp [aa];positivity
  have hbb:0≤bb:=by dsimp [bb];positivity
  have hcc:0≤cc:=by dsimp [cc];positivity
  refine ⟨D*(128*(2*aa+2*bb+4*cc)),by positivity,?_⟩
  intro s T F hs hT zX S a b I w M A P hS hS0 ha hb hab hI hI1 hJI hM hA hP hL hw hwP HX HZ Sp Sφ Sθ Sσ hp hφ hθ hσ;dsimp only
  let G:=directReceiverGoodBudget s F zX a b I
  let B:=directReceiverMagneticBudget s F zX a b I
  let U:=Real.sqrt M+Real.sqrt (Real.sqrt (A*Real.log (2+P)))
  let f (np nf:ℕ):=(I:ℝ)^(3/4:ℝ)*sRep np*
    (g*Real.sqrt (G nf)*(g₀*Real.sqrt (cRep nf)+H*(I:ℝ)^(1/4:ℝ)*Real.sqrt (P/min (sRep np) w)*U*g₁)+b'*Real.sqrt (B nf)*(b₀+H*(I:ℝ)^(1/4:ℝ)*Real.sqrt (P/min (sRep np) w)*U*b₁))
  have hG (nf:ℕ):0≤G nf:=ENNReal.toReal_nonneg
  have hB (nf:ℕ):0≤B nf:=by dsimp [B,directReceiverMagneticBudget];positivity
  have hf (np nf:ℕ):0≤f np nf:=by dsimp [f,U,sRep];positivity
  obtain ⟨hGs,hGt⟩:=hs.directReceiverGoodBudget_sum hd F zX ha hb hI hJI;obtain ⟨hBs,hBt⟩:=hs.directReceiverMagneticBudget_sum hd F zX hI hJI
  have hGb:∑nf∈Sφ,G nf≤Eg:=(hGs.sum_le_tsum Sφ (fun n _=>hG n)).trans hGt
  have hBb:∑nf∈Sφ,B nf≤Eb:=(hBs.sum_le_tsum Sφ (fun n _=>hB n)).trans hBt
  have hi (np:ℕ) (hnp:np∈Sp) (nf:ℕ) (hnf:nf∈Sφ):=hbin s T F hs.energyPrefix hT hs.initial_f zX S np nf a b I w M A P
      hS hS0 ha hb hab hI hJI (zero_lt_one.trans_le hM) (zero_le_one.trans hA)
      (zero_lt_one.trans_le hP) hw HX HZ (Sθ np nf) (Sσ np nf) (hθ np hnp nf hnf) (hσ np hnp nf hnf)
  have he (np nf:ℕ) :
      D*(I:ℝ)^(3/4:ℝ)*sRep np*(relativeCauchyConstant Cg s.E_cap (G nf)*(2*remainingGoodConstant 131080 16384 0*Real.sqrt (cRep nf)+H*(I:ℝ)^(1/4:ℝ)*Real.sqrt (P/min (sRep np) w)*U*remainingGoodConstant 131080 16384 (1/2))+relativeCauchyConstant Cb s.E_cap (B nf)*(2*remainingMagneticConstant 131080 16384 0+H*(I:ℝ)^(1/4:ℝ)*Real.sqrt (P/min (sRep np) w)*U*remainingMagneticConstant 131080 16384 (1/2)))=
      D*f np nf:=by
    rw [hs.initial_energy_eq,relativeCauchyConstant_factor Cg,relativeCauchyConstant_factor Cb];dsimp [f,g,b',E,g₀,g₁,b₀,b₁];ring
  calc
    _≤∑np∈Sp,∑nf∈Sφ,ENNReal.ofReal (D*f np nf) := by
      apply Finset.sum_le_sum;intro np hnp;apply Finset.sum_le_sum;intro nf hnf;have hh:=hi np hnp nf hnf;dsimp only at hh;change _≤ENNReal.ofReal _ at hh;rw [←he np nf];exact hh
    _=ENNReal.ofReal (D*(∑np∈Sp,∑nf∈Sφ,f np nf)) := by
      simp_rw [←ENNReal.ofReal_sum_of_nonneg (fun n _=>mul_nonneg hD (hf _ n)),
        ←ENNReal.ofReal_sum_of_nonneg (fun n _=>Finset.sum_nonneg (fun i _=>mul_nonneg hD (hf n i))),
        ←Finset.mul_sum]
    _≤_ := by
      apply ENNReal.ofReal_le_ofReal;rw [mul_assoc];apply mul_le_mul_of_nonneg_left _ hD
      exact remaining_source_budget_total Sp Sφ G B hI hI1 (zero_lt_one.trans_le hP) hw hwP hM hA hL
        (fun n _=>hG n) (fun n _=>hB n) hEg hEb hN hg hb' hg₀ hg₁ hb₀ hb₁ hH hGb hBb
        (receiver_scale_card_enlarged hP hw hwP hL Sφ hφ) hp
lemma log_four_le_linear {P:ℝ} (hP:1≤P):(Real.log (2+P))^4≤768*P:=by
 have hpos:0<2+P:=by linarith
 have hr:=Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hpos (1/4:ℝ));rw [Real.log_rpow hpos] at hr
 have hlog:0≤Real.log (2+P):=Real.log_nonneg (by linarith)
 have hb:Real.log (2+P)≤4*(2+P)^(1/4:ℝ):=by linarith
 have hp:=pow_le_pow_left₀ hlog hb 4
 have he:((2+P)^(1/4:ℝ))^4=2+P:=by
  rw [←Real.rpow_natCast,←Real.rpow_mul hpos.le];norm_num
 rw [mul_pow,he] at hp;nlinarith
lemma Admissible.direct_remaining_source_deficit_short_uniform_expanded {d:Datum} (hd:Admissible d):∃C:ℝ,0≤C ∧ ∀ (s:Solution) (T:ℝ) (F:PhaseFlowOn s.E s.B T),SmoothClassicalPrefix d s T → 0≤T → ∀ (zX:ReceiverCurve T) (S:Set Phase) (a b I w P K:ℝ) (N:ℕ),IsCompact S → tsupport (fun z=>s.f (0,z))⊆S → 0≤a → b≤T → b-a≤I → 0<I → I≤1 → 0<w → 1≤P → I≤(w/P)^2 → 0≤K → (N:ℝ)≤K*Real.log (2+P) →
      let X:=fun t=>(prefixCurve T zX t).1
      let V:=fun t=>(prefixCurve T zX t).2
      let B:=fun np nt nf j nr=>rRCB T w ![np,nt,nf,nr] j
      (∑np∈Finset.range N,∑nf∈Finset.range N,∑nt∈Finset.range N,∑j∈Finset.range N,
        if sRep np≤128*P ∧ cRep nf≤16384*cRep nt ∧
          (cRep j*sRep np≤512 ∨ cRep j*w≤32) then
        ∑'nr:ℕ,if max 1 T*cRep nr≤I then
          ∫⁻z:ConeCoordinate,pDSD s X V (B np nt nf j nr) z
            ∂pBM V (B np nt nf j nr) (Icc a b) else 0 else 0)≤
      ENNReal.ofReal (C*K^4*(P*Real.sqrt I)):=by
  classical
  obtain ⟨Cg,Cb,hCg,hCb,hbin⟩:=hd.direct_source_deficit_short_sum_expanded
  let E:=datumEnergyNumber d
  let D:=(268435456*relativeCauchyConstant Cg E (20*E)+relativeCauchyConstant Cb E (120*E))*16777216*
    (1-((2:ℝ)⁻¹)^(1/2:ℝ))⁻¹
  have hD:0≤D:=mul_nonneg (mul_nonneg (add_nonneg
    (mul_nonneg (by norm_num) (relativeCauchyConstant_nonneg hCg))
    (relativeCauchyConstant_nonneg hCb)) (by norm_num)) shortSqrtConstant_pos.le
  refine ⟨768*D,by positivity,?_⟩
  intro s T F hs hT zX S a b I w P K N hS hS0 ha hb hJI hI hI1 hw hP hIP hK hN;dsimp only
  have hlog:0≤Real.log (2+P):=Real.log_nonneg (by linarith)
  calc
    _≤∑np∈Finset.range N,∑nf∈Finset.range N,∑nt∈Finset.range N,∑j∈Finset.range N,
        ENNReal.ofReal (D*Real.sqrt I):=by
      apply Finset.sum_le_sum;intro np hnp;apply Finset.sum_le_sum;intro nf hnf;apply Finset.sum_le_sum;intro nt hnt;apply Finset.sum_le_sum;intro j hj
      split_ifs with hsector
      · have hh:=hbin s T F hs.energyPrefix hT hs.initial_f zX S np nt nf j a b I w P
          hS hS0 ha hb hJI hI hI1 hw (zero_lt_one.trans_le hP) hsector.1 hIP hsector.2.1 hsector.2.2
        dsimp only at hh;rw [hs.initial_energy_eq] at hh;exact hh
      · exact bot_le
    _=(N:ℝ≥0∞)^4*ENNReal.ofReal (D*Real.sqrt I) := by simp only [Finset.sum_const,Finset.card_range,nsmul_eq_mul]; ring
    _≤ENNReal.ofReal (K^4*(Real.log (2+P))^4*(D*Real.sqrt I)) := ennreal_count_four_bound hK hlog hN (D*Real.sqrt I)
    _≤_ := by
      apply ENNReal.ofReal_le_ofReal
      calc
        _≤K^4*(768*P)*(D*Real.sqrt I) := by gcongr; exact log_four_le_linear hP
        _=_ := by ring
def directDyadicPowerConstant (α:ℝ):ℝ:=(1-((2:ℝ)⁻¹)^α)⁻¹
lemma directDyadicPowerConstant_nonneg {α:ℝ} (hα:0≤α):0≤directDyadicPowerConstant α:=by
 exact inv_nonneg.mpr (sub_nonneg.mpr (Real.rpow_le_one (by norm_num) (by norm_num) hα))
lemma capped_large_magnetic_sharp_ennreal_sum {H p θ φ σ K:ℝ} (hH:0<H) (hp:0<p) (hθ:0<θ) (hφ:0<φ) (hσ:0<σ) (hK:0≤K):(∑'n:ℕ,ENNReal.ofReal (K*min (H*cRep n*p^2*(min θ σ)^2*φ) (Real.sqrt p*(min θ σ)/(θ*Real.sqrt (H*cRep n)))))≤ ENNReal.ofReal (K*dyadicBalanceConstant 1 (1/2)*(p*(min θ σ)^(4/3:ℝ)*θ^(-(2/3:ℝ))*φ^(1/3:ℝ))):=by
  let g:ℤ→ℝ:=fun k=>min (H*(2:ℝ)^k*p^2*(min θ σ)^2*φ)
    (Real.sqrt p*(min θ σ)/(θ*Real.sqrt (H*(2:ℝ)^k)))
  have hν:0 < min θ σ:=lt_min hθ hσ
  have hg0 (k:ℤ):0≤g k:=by dsimp [g];positivity
  have hg:=large_radius_magnetic_balance hH hp hθ hφ hσ
  have he (n:ℕ):cRep n=(2:ℝ)^(-(n:ℤ)):=by
    simp only [cRep,zpow_neg,zpow_natCast,inv_pow]
  have hinj:Function.Injective (fun n:ℕ=>-(n:ℤ)):=by
    intro a b hab
    exact_mod_cast neg_injective hab
  calc
    _=∑'n : ℕ,ENNReal.ofReal (K*g (-(n:ℤ))) := by simp_rw [he]; rfl
    _≤∑'k : ℤ,ENNReal.ofReal (K*g k) :=
      ENNReal.tsum_comp_le_tsum_of_injective hinj (fun k=>ENNReal.ofReal (K*g k))
    _=ENNReal.ofReal (K*∑'k : ℤ,g k) := by
      rw [←ENNReal.ofReal_tsum_of_nonneg (fun k=>mul_nonneg hK (hg0 k)) (hg.1.mul_left K),tsum_mul_left]
    _≤_ := by
      apply ENNReal.ofReal_le_ofReal
      simpa only [g,mul_assoc] using mul_le_mul_of_nonneg_left hg.2 hK
lemma direct_large_good_balance {I p θ φ σ:ℝ} (hI:0<I) (hp:0≤p) (hθ:0<θ) (hφ:0<φ) (hσ:0≤σ):Real.sqrt ((I*p^2*(min θ σ)^2*φ^2/θ^2)*(Real.sqrt I*(min θ σ)/θ^2))= (I:ℝ)^(3/4:ℝ)*p*(min θ σ)^(3/2:ℝ)*(φ/θ^2):=by
 simpa only [Real.sqrt_one,Real.one_rpow,mul_one] using relative_source_good_balance_factor hI hp (le_min hθ.le hσ)
   (by norm_num:(0:ℝ)≤1) (by norm_num:(0:ℝ)≤1) hφ hθ
lemma Admissible.direct_source_large_sharp_sum {d:Datum} (hd:Admissible d):∃Cg Cb:ℝ,0≤Cg ∧ 0≤Cb ∧ ∀ (s:Solution) (T:ℝ) (F:PhaseFlowOn s.E s.B T),EnergyPrefix s T → 0≤T → (∀z,s.f (0,z)=d.f₀ z) → ∀ (zX:ReceiverCurve T) (S:Set Phase) (np nt nf j:ℕ) (a b I w:ℝ),IsCompact S → tsupport (fun z=>s.f (0,z))⊆S → 0≤a → b≤T → b-a≤I → 0<I →
      let p:=sRep np
      let θ:=cRep nt
      let φ:=cRep nf
      let σ:=cRep j
      let ν:=min θ σ
      let X:=fun t=>(prefixCurve T zX t).1
      let V:=fun t=>(prefixCurve T zX t).2
      let B:=fun nr=>rRCB T w ![np,nt,nf,nr] j
      let E:=s.E_cap
      let Kg:=relativeCauchyConstant Cg E (20*E)
      let Kb:=relativeCauchyConstant Cb E (120*E)
      (∑'nr:ℕ,if I ≤ max 1 T*cRep nr then
        ∫⁻z:ConeCoordinate,pDSD s X V (B nr) z
          ∂pBM V (B nr) (Icc a b) else 0)≤
      ENNReal.ofReal (Kg*dyadicBalanceConstant (1/2) (1/2)*((I:ℝ)^(3/4:ℝ)*p*ν^(3/2:ℝ)*(φ/θ^2))+Kb*Real.sqrt I*dyadicBalanceConstant 1 (1/2)*
          (p*ν^(4/3:ℝ)*θ^(-(2/3:ℝ))*φ^(1/3:ℝ))):=by
  classical
  obtain ⟨Cg,Cb,hCg,hCb,hsource⟩:=hd.direct_source_large_radius;refine ⟨Cg,Cb,hCg,hCb,?_⟩
  intro s T F hs hT h0 zX S np nt nf j a b I w hS hS0 ha hb hJI hI;dsimp only
  let p:=sRep np
  let θ:=cRep nt
  let φ:=cRep nf
  let σ:=cRep j
  let ν:=min θ σ
  let E:=s.E_cap
  let Kg:=relativeCauchyConstant Cg E (20*E)
  let Kb:=relativeCauchyConstant Cb E (120*E)
  let ag:=I*p^2*ν^2*φ^2/θ^2
  let bg:=Real.sqrt I*ν/θ^2
  let G:=fun n=>ENNReal.ofReal (Kg*min (ag*Real.sqrt (max 1 T*cRep n))
    (bg/Real.sqrt (max 1 T*cRep n)))
  let Bm:=fun n=>ENNReal.ofReal (Kb*Real.sqrt I*min
    (max 1 T*cRep n*p^2*ν^2*φ)
    (Real.sqrt p*ν/(θ*Real.sqrt (max 1 T*cRep n))))
  have hp:0<p:=by dsimp [p,sRep];positivity
  have hθ:0<θ:=cappedRepresentative_pos _;have hφ:0<φ:=cappedRepresentative_pos _;have hσ:0<σ:=cappedRepresentative_pos _;have hν:0<ν:=lt_min hθ hσ;have hKg:0≤Kg:=relativeCauchyConstant_nonneg hCg;have hKb:0≤Kb:=relativeCauchyConstant_nonneg hCb;have hH:0 < max 1 T:=zero_lt_one.trans_le (le_max_left _ _)
  have hg:=capped_sqrt_radius_ennreal_sum (show 0≤ag by dsimp [ag];positivity)
    (show 0≤bg by dsimp [bg];positivity) hH hKg
  have hm:=capped_large_magnetic_sharp_ennreal_sum hH hp hθ hφ hσ
    (mul_nonneg hKb (Real.sqrt_nonneg I))
  have he:Real.sqrt (ag*bg)=(I:ℝ)^(3/4:ℝ)*p*ν^(3/2:ℝ)*(φ/θ^2):=direct_large_good_balance hI hp.le hθ hφ hσ.le;rw [he] at hg
  have hDs:0≤dyadicBalanceConstant (1/2) (1/2) :=
    (dyadicBalanceConstant_pos (by norm_num) (by norm_num)).le
  have hDm:0≤dyadicBalanceConstant 1 (1/2) :=
    (dyadicBalanceConstant_pos (by norm_num) (by norm_num)).le
  calc
    _≤∑'n : ℕ,(G n+Bm n) := by
      apply ENNReal.tsum_le_tsum;intro n
      split_ifs with hIr
      · have h:=hsource s T F hs hT h0 zX S ![np,nt,nf,n] j a b I w hS hS0 ha hb hJI hI hIr
        dsimp only [Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_fin_one,Matrix.cons_val,Fin.reduceFinMk] at h;have hrad:0 < max 1 T*cRep n:=mul_pos hH (cappedRepresentative_pos _);refine h.trans_eq ?_
        exact ENNReal.ofReal_add
          (mul_nonneg hKg (by positivity))
          (mul_nonneg (mul_nonneg hKb (Real.sqrt_nonneg I)) (le_min (by positivity) (by positivity)))
      · exact bot_le
    _=(∑'n : ℕ,G n)+(∑'n : ℕ,Bm n) := ENNReal.tsum_add
    _≤_ := by
      have hh:=add_le_add hg hm
      rw [←ENNReal.ofReal_add (by positivity) (by positivity)] at hh
      exact hh
lemma remaining_large_good_receiver_expanded {φ:ℝ} (hφ:0<φ) (Sθ:Finset ℕ) (Sσ:ℕ→Finset ℕ) (hθ:∀i∈Sθ,φ≤16384*cRep i) (hσ:∀i∈Sθ,∀j∈Sσ i,cRep j≤131080*cRep i):(∑i∈Sθ,∑j∈Sσ i,(min (cRep i) (cRep j))^(3/2:ℝ)*(φ/(cRep i)^2))≤remainingGoodConstant 131080 16384 0*Real.sqrt φ:=by
  have hh:=remaining_good_fixed_receiver_sum hφ (by norm_num:(0:ℝ)<131080)
    (by norm_num:(0:ℝ)<16384) (by norm_num:(0:ℝ)≤0) (by norm_num) Sθ Sσ hθ hσ
  simp only [Real.rpow_zero,div_one,add_zero,sub_zero,←Real.sqrt_eq_rpow] at hh;simp only [remainingGoodConstant,sub_zero,add_zero,←Real.sqrt_eq_rpow];apply le_trans _ hh;apply Finset.sum_le_sum;intro i hi;apply Finset.sum_le_sum;intro j hj;have hi0:=(cappedRepresentative_pos i).le;have hj0:=(cappedRepresentative_pos j).le
  have hκ:1≤(1+φ/cRep j)^(1/4:ℝ) :=
    Real.one_le_rpow (by linarith [div_nonneg hφ.le hj0]) (by norm_num)
  rw [mul_comm _ (φ/(cRep i)^2)]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  exact le_mul_of_one_le_right (by positivity) hκ
lemma remaining_large_good_angles_expanded (Sφ:Finset ℕ) (Sθ:ℕ→Finset ℕ) (Sσ:ℕ→ℕ→Finset ℕ) (hθ:∀nf∈Sφ,∀i∈Sθ nf,cRep nf≤16384*cRep i) (hσ:∀nf∈Sφ,∀i∈Sθ nf,∀j∈Sσ nf i,cRep j≤131080*cRep i):(∑nf∈Sφ,∑i∈Sθ nf,∑j∈Sσ nf i,(min (cRep i) (cRep j))^(3/2:ℝ)*(cRep nf/(cRep i)^2))≤ remainingGoodConstant 131080 16384 0*directDyadicPowerConstant (1/2):=by
  calc
    _≤∑nf∈Sφ,remainingGoodConstant 131080 16384 0*Real.sqrt (cRep nf) :=
      Finset.sum_le_sum (fun nf hnf=>remaining_large_good_receiver_expanded (cappedRepresentative_pos nf)
        (Sθ nf) (Sσ nf) (hθ nf hnf) (hσ nf hnf))
    _≤_ := by
      rw [←Finset.mul_sum]
      apply mul_le_mul_of_nonneg_left _ (remainingGoodConstant_nonneg (by norm_num) (by norm_num) (by norm_num) (by norm_num))
      have hh:=capped_positive_power_sum_unscaled (by norm_num:(0:ℝ)<1)
        (by norm_num:(0:ℝ)<1/2) Sφ (fun n _=>cappedRepresentative_le_one n)
      simpa only [directDyadicPowerConstant,Real.one_rpow,mul_one,←Real.sqrt_eq_rpow,Real.sqrt_one] using hh
lemma remaining_large_magnetic_receiver_expanded {φ:ℝ} (hφ:0≤φ) (Sθ:Finset ℕ) (Sσ:ℕ→Finset ℕ) (hσ:∀i∈Sθ,∀j∈Sσ i,cRep j≤131080*cRep i):(∑i∈Sθ,∑j∈Sσ i,(min (cRep i) (cRep j))^(4/3:ℝ)*(cRep i)^(-(2/3:ℝ))*φ^(1/3:ℝ))≤ directDyadicPowerConstant (4/3)*(131080:ℝ)^(4/3:ℝ)*directDyadicPowerConstant (2/3)*φ^(1/3:ℝ):=by
  have hh:=capped_positive_power_sum_unscaled (by norm_num:(0:ℝ)<1)
    (by norm_num:(0:ℝ)<2/3) Sθ (fun n _=>cappedRepresentative_le_one n)
  rw [Real.one_rpow,mul_one] at hh
  have hC:0≤directDyadicPowerConstant (4/3)*(131080:ℝ)^(4/3:ℝ) :=
    mul_nonneg (directDyadicPowerConstant_nonneg (by norm_num)) (by positivity)
  calc
    _≤∑i∈Sθ,directDyadicPowerConstant (4/3)*(131080:ℝ)^(4/3:ℝ)*(cRep i)^(2/3:ℝ)*φ^(1/3:ℝ) := by
      apply Finset.sum_le_sum;intro i hi
      simpa only [one_mul,mul_one,directDyadicPowerConstant] using large_radius_magnetic_relative_sum
        (by norm_num:(0:ℝ)≤1) (cappedRepresentative_pos i) hφ (by norm_num:(0:ℝ)<131080) (Sσ i) (hσ i hi)
    _=(directDyadicPowerConstant (4/3)*(131080:ℝ)^(4/3:ℝ))*(∑i∈Sθ,(cRep i)^(2/3:ℝ))*φ^(1/3:ℝ) := by
      simp only [Finset.sum_mul,Finset.mul_sum]
    _≤_ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hh hC) (Real.rpow_nonneg hφ _)
lemma remaining_large_magnetic_angles_expanded (Sφ:Finset ℕ) (Sθ:ℕ→Finset ℕ) (Sσ:ℕ→ℕ→Finset ℕ) (hσ:∀nf∈Sφ,∀i∈Sθ nf,∀j∈Sσ nf i,cRep j≤131080*cRep i):(∑nf∈Sφ,∑i∈Sθ nf,∑j∈Sσ nf i,(min (cRep i) (cRep j))^(4/3:ℝ)*(cRep i)^(-(2/3:ℝ))*(cRep nf)^(1/3:ℝ))≤ directDyadicPowerConstant (4/3)*(131080:ℝ)^(4/3:ℝ)*directDyadicPowerConstant (2/3)*directDyadicPowerConstant (1/3):=by
  calc
    _≤∑nf∈Sφ,directDyadicPowerConstant (4/3)*(131080:ℝ)^(4/3:ℝ)*directDyadicPowerConstant (2/3)* (cRep nf)^(1/3:ℝ) :=
      Finset.sum_le_sum (fun nf hnf=>remaining_large_magnetic_receiver_expanded (cappedRepresentative_pos nf).le
        (Sθ nf) (Sσ nf) (hσ nf hnf))
    _≤_ := by
      rw [←Finset.mul_sum]
      apply mul_le_mul_of_nonneg_left _ (by
        exact mul_nonneg (mul_nonneg (directDyadicPowerConstant_nonneg (by norm_num)) (by positivity)) (directDyadicPowerConstant_nonneg (by norm_num)))
      have hh:=capped_positive_power_sum_unscaled (by norm_num:(0:ℝ)<1)
        (by norm_num:(0:ℝ)<1/3) Sφ (fun n _=>cappedRepresentative_le_one n)
      simpa only [directDyadicPowerConstant,Real.one_rpow,mul_one] using hh
lemma remaining_large_combined_angles_expanded {g b:ℝ} (hg:0≤g) (hb:0≤b) (Sφ:Finset ℕ) (Sθ:ℕ→Finset ℕ) (Sσ:ℕ→ℕ→Finset ℕ) (hθ:∀nf∈Sφ,∀i∈Sθ nf,cRep nf≤16384*cRep i) (hσ:∀nf∈Sφ,∀i∈Sθ nf,∀j∈Sσ nf i,cRep j≤131080*cRep i):(∑nf∈Sφ,∑i∈Sθ nf,∑j∈Sσ nf i,(g*(min (cRep i) (cRep j))^(3/2:ℝ)*(cRep nf/(cRep i)^2)+b*(min (cRep i) (cRep j))^(4/3:ℝ)*(cRep i)^(-(2/3:ℝ))*(cRep nf)^(1/3:ℝ)))≤ g*(remainingGoodConstant 131080 16384 0*directDyadicPowerConstant (1/2))+b*(directDyadicPowerConstant (4/3)*(131080:ℝ)^(4/3:ℝ)*directDyadicPowerConstant (2/3)*directDyadicPowerConstant (1/3)):=by
  have hg':=remaining_large_good_angles_expanded Sφ Sθ Sσ hθ hσ;have hb':=remaining_large_magnetic_angles_expanded Sφ Sθ Sσ hσ
  simp_rw [mul_assoc,Finset.sum_add_distrib,←Finset.mul_sum]
  simpa only [mul_assoc] using add_le_add (mul_le_mul_of_nonneg_left hg' hg) (mul_le_mul_of_nonneg_left hb' hb)
lemma Admissible.direct_remaining_source_large_uniform_expanded {d:Datum} (hd:Admissible d):∃C:ℝ,0≤C ∧ ∀ (s:Solution) (T:ℝ) (F:PhaseFlowOn s.E s.B T),SmoothClassicalPrefix d s T → 0≤T → ∀ (zX:ReceiverCurve T) (S:Set Phase) (a b I w P:ℝ),IsCompact S → tsupport (fun z=>s.f (0,z))⊆S → 0≤a → b≤T → b-a≤I → 0<I → I≤1 → 0≤P → ∀ (Sp Sφ:Finset ℕ) (Sθ:ℕ→ℕ→Finset ℕ) (Sσ:ℕ→ℕ→ℕ→Finset ℕ),(∀np∈Sp,sRep np≤128*P) → (∀np∈Sp,∀nf∈Sφ,∀nt∈Sθ np nf,cRep nf≤16384*cRep nt) → (∀np∈Sp,∀nf∈Sφ,∀nt∈Sθ np nf,∀j∈Sσ np nf nt,cRep j≤131080*cRep nt) →
      let X:=fun t=>(prefixCurve T zX t).1
      let V:=fun t=>(prefixCurve T zX t).2
      let B:=fun np nt nf j nr=>rRCB T w ![np,nt,nf,nr] j
      (∑np∈Sp,∑nf∈Sφ,∑nt∈Sθ np nf,∑j∈Sσ np nf nt,∑'nr:ℕ,
        if I ≤ max 1 T*cRep nr then
          ∫⁻z:ConeCoordinate,pDSD s X V (B np nt nf j nr) z
            ∂pBM V (B np nt nf j nr) (Icc a b) else 0)≤
      ENNReal.ofReal (C*(P*Real.sqrt I)):=by
  classical
  obtain ⟨Cg,Cb,hCg,hCb,hbin⟩:=hd.direct_source_large_sharp_sum
  let E:=datumEnergyNumber d
  let Kg:=relativeCauchyConstant Cg E (20*E)
  let Kb:=relativeCauchyConstant Cb E (120*E)
  let Dg:=dyadicBalanceConstant (1/2) (1/2)
  let Db:=dyadicBalanceConstant 1 (1/2)
  let Ag:=remainingGoodConstant 131080 16384 0*directDyadicPowerConstant (1/2)
  let Ab:=directDyadicPowerConstant (4/3)*(131080:ℝ)^(4/3:ℝ)*directDyadicPowerConstant (2/3)*directDyadicPowerConstant (1/3)
  have hKg:0≤Kg:=relativeCauchyConstant_nonneg hCg;have hKb:0≤Kb:=relativeCauchyConstant_nonneg hCb
  have hDg:0≤Dg:=(dyadicBalanceConstant_pos (by norm_num) (by norm_num)).le
  have hDb:0≤Db:=(dyadicBalanceConstant_pos (by norm_num) (by norm_num)).le
  have hAg:0≤Ag:=mul_nonneg
    (remainingGoodConstant_nonneg (by norm_num) (by norm_num) (by norm_num) (by norm_num))
    (directDyadicPowerConstant_nonneg (by norm_num))
  have hAb:0≤Ab:=by
    dsimp [Ab]
    exact mul_nonneg (mul_nonneg (mul_nonneg (directDyadicPowerConstant_nonneg (by norm_num))
      (by positivity)) (directDyadicPowerConstant_nonneg (by norm_num))) (directDyadicPowerConstant_nonneg (by norm_num))
  refine ⟨256*(Kg*Dg*Ag+Kb*Db*Ab),by positivity,?_⟩
  intro s T F hs hT zX S a b I w P hS hS0 ha hb hJI hI hI1 hP Sp Sφ Sθ Sσ hp hθ hσ;dsimp only
  let g (np:ℕ):=Kg*Dg*(I:ℝ)^(3/4:ℝ)*sRep np
  let b' (np:ℕ):=Kb*Real.sqrt I*Db*sRep np
  let f (np nf nt j:ℕ):=g np*(min (cRep nt) (cRep j))^(3/2:ℝ)*
      (cRep nf/(cRep nt)^2)+
    b' np*(min (cRep nt) (cRep j))^(4/3:ℝ)*(cRep nt)^(-(2/3:ℝ))*(cRep nf)^(1/3:ℝ)
  have hgn (np:ℕ):0≤g np:=by dsimp [g,sRep];positivity
  have hbn (np:ℕ):0≤b' np:=by dsimp [b',sRep];positivity
  have hfn (np nf nt j:ℕ):0≤f np nf nt j:=by
    have hnt:=(cappedRepresentative_pos nt).le;have hnf:=(cappedRepresentative_pos nf).le;have hj:=(cappedRepresentative_pos j).le;have hg0:=hgn np;have hb0:=hbn np;dsimp [f];positivity
  calc
    _≤∑np∈Sp,∑nf∈Sφ,∑nt∈Sθ np nf,∑j∈Sσ np nf nt,ENNReal.ofReal (f np nf nt j) := by
      apply Finset.sum_le_sum;intro np hnp;apply Finset.sum_le_sum;intro nf hnf;apply Finset.sum_le_sum;intro nt hnt;apply Finset.sum_le_sum;intro j hj;have hh:=hbin s T F hs.energyPrefix hT hs.initial_f zX S np nt nf j a b I w hS hS0 ha hb hJI hI;dsimp only at hh;rw [hs.initial_energy_eq] at hh;apply hh.trans_eq;congr 1;dsimp [f,g,b',Kg,Kb,Dg,Db,E];ring
    _=ENNReal.ofReal (∑np∈Sp,∑nf∈Sφ,∑nt∈Sθ np nf,∑j∈Sσ np nf nt,f np nf nt j) := by
      simp_rw [←ENNReal.ofReal_sum_of_nonneg (fun j _=>hfn _ _ _ j),
        ←ENNReal.ofReal_sum_of_nonneg (fun n _=>Finset.sum_nonneg (fun j _=>hfn _ _ n j)),
        ←ENNReal.ofReal_sum_of_nonneg (fun n _=>Finset.sum_nonneg (fun j _=>Finset.sum_nonneg (fun k _=>hfn _ n j k))),
        ←ENNReal.ofReal_sum_of_nonneg (fun n _=>Finset.sum_nonneg (fun j _=>Finset.sum_nonneg (fun k _=>Finset.sum_nonneg (fun l _=>hfn n j k l))))]
    _≤ENNReal.ofReal (∑np∈Sp,(g np*Ag+b' np*Ab)) := by
      apply ENNReal.ofReal_le_ofReal;apply Finset.sum_le_sum;intro np hnp;exact remaining_large_combined_angles_expanded (hgn np) (hbn np) Sφ (Sθ np) (Sσ np) (hθ np hnp) (hσ np hnp)
    _≤_ := by
      apply ENNReal.ofReal_le_ofReal
      have hsump:=sourceRepresentative_sum_bound (by positivity:0≤128*P) Sp hp
      have hIpow:=rpow_three_quarters_le_sqrt hI hI1
      have hs':∑np∈Sp,(g np*Ag+b' np*Ab)≤
          (Kg*Dg*Ag+Kb*Db*Ab)*Real.sqrt I*(∑np∈Sp,sRep np):=by
        rw [Finset.mul_sum];apply Finset.sum_le_sum;intro np hnp
        have hpp:0 ≤ sRep np:=by dsimp [sRep];positivity
        dsimp [g,b'];nlinarith [mul_le_mul_of_nonneg_left hIpow (mul_nonneg (mul_nonneg (mul_nonneg hKg hDg) hAg) hpp)]
      apply hs'.trans
      calc
        _≤(Kg*Dg*Ag+Kb*Db*Ab)*Real.sqrt I*(2*(128*P)) := mul_le_mul_of_nonneg_left hsump (by positivity)
        _=_ := by ring
lemma ennreal_sum_subset_bound {α:Type*} {s t:Finset α} {f g:α→ℝ≥0∞}
  (hst:s⊆t) (hfg:∀x∈s,f x≤g x):(∑x∈s,f x)≤∑x∈t,g x :=
 (Finset.sum_le_sum hfg).trans
  (Finset.sum_le_sum_of_subset_of_nonneg hst (fun _ _ _=>bot_le))
lemma ennreal_radius_split (f:ℕ→ℝ≥0∞) (r:ℕ→ℝ) (I:ℝ) :
  (∑'n,f n)≤(∑'n,if r n≤I then f n else 0)+(∑'n,if I≤r n then f n else 0):=by
 classical
 rw [←ENNReal.tsum_add];apply ENNReal.tsum_le_tsum;intro n
 by_cases h:r n≤I
 ·simp only [ite_eq_left h]
  exact le_add_right le_rfl
 ·simp [h,(not_le.mp h).le]
lemma Admissible.direct_remaining_source_complete_uniform {d:Datum} (hd:Admissible d):∃C:ℝ,0≤C ∧ ∀ (s:Solution) (T:ℝ) (F:PhaseFlowOn s.E s.B T),SmoothClassicalPrefix d s T → 0≤T → ∀ (zX:ReceiverCurve T) (S:Set Phase) (a b I w M A P K:ℝ) (N:ℕ),IsCompact S → tsupport (fun z=>s.f (0,z))⊆S → 0≤a → b≤T → a≤b → 0<I → I≤1 → b-a≤I → 1≤M → 1≤A → 1≤P → 1≤Real.log (2+P) → 0<w → w≤P → I≤(w/P)^2 → 0≤K → (N:ℝ)≤K*Real.log (2+P) → IncrementBootstrap (fun t=>(zX t).2) T M A P (Real.log (2+P)) → (∀z∈S,IncrementBootstrap (fun t=>(F.flow z t).2) T M A P (Real.log (2+P))) →
      let X:=fun t=>(prefixCurve T zX t).1
      let V:=fun t=>(prefixCurve T zX t).2
      let B:=fun np nf nt j nr=>rRCB T w ![np,nt,nf,nr] j
      let Sp:=(Finset.range N).filter (fun np=>sRep np≤128*P)
      let Sf:=(Finset.range N).filter (fun nf=>1/(32*w)≤cRep nf)
      let St:=fun nf=>(Finset.range N).filter (fun nt=>cRep nf≤16384*cRep nt)
      let Ss:=fun nt=>(Finset.range N).filter (fun j=>cRep j≤131080*cRep nt)
      (∑np∈Sp,∑nf∈Sf,∑nt∈St nf,∑j∈Ss nt,∑'nr:ℕ,∫⁻z:ConeCoordinate,pDSD s X V (B np nf nt j nr) z ∂pBM V (B np nf nt j nr) (Icc a b))≤
      ENNReal.ofReal (C*(1+K^4)*(P*Real.sqrt I+(M+Real.sqrt A)*I*P^2*Real.log (2+P)/w)):=by
  classical
  obtain ⟨Ch,hCh,hhigh⟩:=hd.direct_remaining_source_short_uniform_expanded;obtain ⟨Cl,hCl,hlow⟩:=hd.direct_remaining_source_deficit_short_uniform_expanded;obtain ⟨Cb,hCb,hlarge⟩:=hd.direct_remaining_source_large_uniform_expanded
  refine ⟨Ch+Cl+Cb,by positivity,?_⟩
  intro s T F hs hT zX S a b I w M A P K N hS hS0 ha hb hab hI hI1 hJI hM hA hP hL hw hwP hIP hK hN HX HZ;dsimp only
  let X:=fun t=>(prefixCurve T zX t).1
  let V:=fun t=>(prefixCurve T zX t).2
  let B:=fun np nf nt j nr=>rRCB T w ![np,nt,nf,nr] j
  let f:=fun np nf nt j nr=>∫⁻z:ConeCoordinate,pDSD s X V (B np nf nt j nr) z
    ∂pBM V (B np nf nt j nr) (Icc a b)
  let r:=fun nr=>max 1 T*cRep nr
  let D:=fun np nf nt j=>∑'nr,if r nr≤I then f np nf nt j nr else 0
  let L:=fun np nf nt j=>∑'nr,if I≤r nr then f np nf nt j nr else 0
  let Sp:=(Finset.range N).filter (fun np=>sRep np≤128*P)
  let Sf:=(Finset.range N).filter (fun nf=>1/(32*w)≤cRep nf)
  let St:=fun nf=>(Finset.range N).filter (fun nt=>cRep nf≤16384*cRep nt)
  let Ss:=fun nt=>(Finset.range N).filter (fun j=>cRep j≤131080*cRep nt)
  let hi:=fun np j=>512≤cRep j*sRep np ∧ 32≤cRep j*w
  let lo:=fun np j=>cRep j*sRep np≤512 ∨ cRep j*w≤32
  let Sh:=fun np nt=>(Ss nt).filter (fun j=>hi np j)
  let R:=P*Real.sqrt I+(M+Real.sqrt A)*I*P^2*Real.log (2+P)/w
  have hR:P*Real.sqrt I≤R:=le_add_of_nonneg_right (by positivity)
  have hR0:0≤R:=by dsimp [R];positivity
  have hp (np:ℕ) (hnp:np∈Sp):sRep np≤128*P:=(Finset.mem_filter.mp hnp).2;have hf (nf:ℕ) (hnf:nf∈Sf):1/(32*w)≤cRep nf:=(Finset.mem_filter.mp hnf).2;have ht (nf nt:ℕ) (hnt:nt∈St nf):cRep nf≤16384*cRep nt:=(Finset.mem_filter.mp hnt).2;have hj (nt j:ℕ) (hj:j∈Ss nt):cRep j≤131080*cRep nt:=(Finset.mem_filter.mp hj).2
  have hhigh':=hhigh s T F hs hT zX S a b I w M A P hS hS0 ha hb hab hI hI1 hJI hM hA hP hL hw hwP HX HZ
    Sp Sf (fun _ nf=>St nf) (fun np _ nt=>Sh np nt) hp hf (fun _ _ nf _ nt hnt=>ht nf nt hnt)
    (fun np _ _ _ nt _ j hj'=>⟨hj nt j (Finset.mem_filter.mp hj').1,(Finset.mem_filter.mp hj').2⟩)
  have hlarge':=hlarge s T F hs hT zX S a b I w P hS hS0 ha hb hJI hI hI1 (by positivity)
    Sp Sf (fun _ nf=>St nf) (fun _ _ nt=>Ss nt) hp (fun _ _ nf _ nt hnt=>ht nf nt hnt)
    (fun _ _ _ _ nt _ j hj'=>hj nt j hj')
  have hlow':=hlow s T F hs hT zX S a b I w P K N hS hS0 ha hb hJI hI hI1 hw hP hIP hK hN
  have hlo:(∑np∈Sp,∑nf∈Sf,∑nt∈St nf,∑j∈Ss nt,if lo np j then D np nf nt j else 0)≤
      ENNReal.ofReal (Cl*K^4*(P*Real.sqrt I)):=by
    apply le_trans _ hlow';apply ennreal_sum_subset_bound (Finset.filter_subset _ _);intro np hnp;apply ennreal_sum_subset_bound (Finset.filter_subset _ _);intro nf hnf;apply ennreal_sum_subset_bound (Finset.filter_subset _ _);intro nt hnt;apply ennreal_sum_subset_bound (Finset.filter_subset _ _);intro j hj';simp only [hp np hnp,ht nf nt hnt,true_and];exact le_rfl
  have hpoint (np nf nt j:ℕ):(∑'nr,f np nf nt j nr)≤
      (if hi np j then D np nf nt j else 0)+(if lo np j then D np nf nt j else 0)+L np nf nt j:=by
    apply (ennreal_radius_split (f np nf nt j) r I).trans;apply add_le_add _ le_rfl
    by_cases hl:lo np j
    · simp only [ite_eq_left hl]
      exact le_add_left le_rfl
    · have hh:hi np j:=by
        dsimp [lo] at hl
        push Not at hl
        exact ⟨hl.1.le,hl.2.le⟩
      simp only [ite_eq_left hh,ite_eq_right hl,add_zero];exact le_rfl
  change (∑np∈Sp,∑nf∈Sf,∑nt∈St nf,∑j∈Ss nt,∑'nr,f np nf nt j nr)≤_
  calc
    _≤∑np∈Sp,∑nf∈Sf,∑nt∈St nf,∑j∈Ss nt,
        ((if hi np j then D np nf nt j else 0)+(if lo np j then D np nf nt j else 0)+L np nf nt j) :=
      Finset.sum_le_sum (fun np _=>Finset.sum_le_sum (fun nf _=>Finset.sum_le_sum
        (fun nt _=>Finset.sum_le_sum (fun j _=>hpoint np nf nt j))))
    _=(∑np∈Sp,∑nf∈Sf,∑nt∈St nf,∑j∈Sh np nt,D np nf nt j)+
        (∑np∈Sp,∑nf∈Sf,∑nt∈St nf,∑j∈Ss nt,if lo np j then D np nf nt j else 0)+
        (∑np∈Sp,∑nf∈Sf,∑nt∈St nf,∑j∈Ss nt,L np nf nt j):=by
      simp only [Sh,Finset.sum_filter,Finset.sum_add_distrib]
    _≤ENNReal.ofReal (Ch*R)+ENNReal.ofReal (Cl*K^4*(P*Real.sqrt I))+ENNReal.ofReal (Cb*(P*Real.sqrt I)) := add_le_add (add_le_add hhigh' hlo) hlarge'
    _≤ENNReal.ofReal (Ch*R+Cl*K^4*R+Cb*R) := by
      rw [ENNReal.ofReal_add (by positivity:0≤Ch*R+Cl*K^4*R) (by positivity),
        ENNReal.ofReal_add (by positivity:0≤Ch*R) (by positivity)]
      exact add_le_add (add_le_add le_rfl (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left hR (by positivity))))
        (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left hR hCb))
    _≤_ := by
      apply ENNReal.ofReal_le_ofReal
      have hc:Ch+Cl*K^4+Cb≤(Ch+Cl+Cb)*(1+K^4):=by
        nlinarith [mul_nonneg hCh (pow_nonneg hK 4),mul_nonneg hCb (pow_nonneg hK 4)]
      calc
        _=(Ch+Cl*K^4+Cb)*R := by ring
        _≤_ := mul_le_mul_of_nonneg_right hc hR0
lemma ennreal_sum_filter_eq {α:Type*} (s:Finset α) (p:α→Prop) [DecidablePred p] (f:α→ℝ≥0∞) (hz:∀x∈s,¬p x→f x=0):(∑x∈s,f x)=∑x∈s.filter p,f x:=by
 classical
 rw [Finset.sum_filter];apply Finset.sum_congr rfl;intro x hx
 by_cases hp:p x
 ·simp only [ite_eq_left hp]
 ·simp only [ite_eq_right hp,hz x hx hp]
lemma Admissible.direct_remaining_source_unrestricted_uniform {d:Datum} (hd:Admissible d):∃C:ℝ,0≤C ∧ ∀ (s:Solution) (T:ℝ) (F:PhaseFlowOn s.E s.B T),SmoothClassicalPrefix d s T → 0≤T → ∀ (zX:ReceiverCurve T) (S:Set Phase) (a b I w M A P K:ℝ) (N:ℕ),IsCompact S → tsupport (fun z=>s.f (0,z))⊆S → 0≤a → b≤T → a≤b → 0<I → I≤1 → b-a≤I → 1≤M → 1≤A → 1≤P → 1≤Real.log (2+P) → 0<w → w≤P → I≤(w/P)^2 → 0≤K → (N:ℝ)≤K*Real.log (2+P) → IncrementBootstrap (fun t=>(zX t).2) T M A P (Real.log (2+P)) → (∀z∈S,IncrementBootstrap (fun t=>(F.flow z t).2) T M A P (Real.log (2+P))) →
      let X:=fun t=>(prefixCurve T zX t).1
      let V:=fun t=>(prefixCurve T zX t).2
      let B:=fun np nf nt j nr=>rRCB T w ![np,nt,nf,nr] j
      let Sp:=(Finset.range N).filter (fun np=>sRep np≤128*P)
      let Sf:=Finset.range N
      let St:=fun nf=>(Finset.range N).filter (fun nt=>cRep nf≤16384*cRep nt)
      let Ss:=fun _:ℕ=>Finset.range N
      (∑np∈Sp,∑nf∈Sf,∑nt∈St nf,∑j∈Ss nt,∑'nr:ℕ,∫⁻z:ConeCoordinate,pDSD s X V (B np nf nt j nr) z ∂pBM V (B np nf nt j nr) (Icc a b))≤
      ENNReal.ofReal (C*(1+K^4)*(P*Real.sqrt I+(M+Real.sqrt A)*I*P^2*Real.log (2+P)/w)):=by
  obtain ⟨C,hC,hcomplete⟩:=hd.direct_remaining_source_complete_uniform;refine ⟨C,hC,?_⟩
  intro s T F hs hT zX S a b I w M A P K N hS hS0 ha hb hab hI hI1 hJI hM hA hP hL hw hwP hIP hK hN HX HZ;dsimp only
  let X:=fun t=>(prefixCurve T zX t).1
  let V:=fun t=>(prefixCurve T zX t).2
  let B:=fun np nf nt j nr=>rRCB T w ![np,nt,nf,nr] j
  let G:=fun np nf nt j=>∑'nr:ℕ,∫⁻z:ConeCoordinate,pDSD s X V (B np nf nt j nr) z
    ∂pBM V (B np nf nt j nr) (Icc a b)
  let Sp:=(Finset.range N).filter (fun np=>sRep np≤128*P)
  let St:=fun nf=>(Finset.range N).filter (fun nt=>cRep nf≤16384*cRep nt)
  have hV:Measurable V:=((zX.continuous_prefixCurve hT)).snd.measurable
  have hzero (np nf nt j:ℕ) (hθ:cRep nf≤16384*cRep nt)
      (hbad:¬(1/(32*w)≤cRep nf ∧ cRep j≤131080*cRep nt)) :
      G np nf nt j=0:=by
    have hz (nr:ℕ):(∫⁻z:ConeCoordinate,pDSD s X V (B np nf nt j nr) z
        ∂pBM V (B np nf nt j nr) (Icc a b))=0 :=
      physicalDirectSource_integral_expanded_bad_zero s hV measurableSet_Icc hw hθ hbad
    simp only [G,hz,tsum_zero]
  have hh:=hcomplete s T F hs hT zX S a b I w M A P K N hS hS0 ha hb hab hI hI1 hJI
    hM hA hP hL hw hwP hIP hK hN HX HZ
  apply le_trans _ hh
  change (∑np∈Sp,∑nf∈Finset.range N,∑nt∈St nf,∑j∈Finset.range N,G np nf nt j)≤
    ∑np∈Sp,∑nf∈(Finset.range N).filter (fun nf=>1/(32*w)≤cRep nf),
      ∑nt∈St nf,∑j∈(Finset.range N).filter (fun j=>cRep j≤131080*cRep nt),G np nf nt j
  apply le_of_eq;apply Finset.sum_congr rfl;intro np hnp
  calc
    _=(∑nf∈(Finset.range N).filter (fun nf=>1/(32*w)≤cRep nf),
        ∑nt∈St nf,∑j∈Finset.range N,G np nf nt j):=by
      apply ennreal_sum_filter_eq;intro nf hnf hbad;apply Finset.sum_eq_zero;intro nt hnt;apply Finset.sum_eq_zero;intro j hj
      exact hzero np nf nt j (Finset.mem_filter.mp hnt).2 (fun h=>hbad h.1)
    _=_ := by
      apply Finset.sum_congr rfl;intro nf hnf;apply Finset.sum_congr rfl;intro nt hnt;apply ennreal_sum_filter_eq;intro j hj hbad
      exact hzero np nf nt j (Finset.mem_filter.mp hnt).2 (fun h=>hbad h.2)
def sST (m:ℕ) (s:Solution) (X V:ℝ → Vec) (T:ℝ) (J:Set ℝ) (z:TrianglePhase):ℝ≥0∞:=by
 classical
 exact (dTD T J).indicator (fun z =>
  let t:=z.1.1;let u:=z.1.2.1;let n:=z.1.2.2;let p:=z.2
  let l:=velocity (V t);let y:=X t-(t-u) • n.1
  let g:=pCG s T X z.1
  let b:=pCM s T X z.1
  let d:=1-dot n.1 (velocity p);let D:=1-dot n.1 l
  let w₀:=|prefixParticle s T (u,(y,p))| * ((t-u)*Real.sqrt D/q p)
  if m=0 then ENNReal.ofReal (w₀*(g/d+b))
  else if m=1 then (if 4096*d ≤ D then ENNReal.ofReal (w₀*(g/d)) else 0)
  else if m=2 then (if 4096*d ≤ D then ENNReal.ofReal (w₀*b) else 0)
  else (if 4096*d ≤ D then 0 else ENNReal.ofReal (w₀*(g/d+b)))) z
lemma measurable_sourceSplitTriangle (m:ℕ) {s:Solution} {T:ℝ} (hs:EnergyPrefix s T) (hT:0 ≤ T)
    {X V:ℝ → Vec} (hX:Measurable X) (hV:Measurable V) {J:Set ℝ} (hJ:MeasurableSet J) :
    Measurable (sST m s X V T J):=by
 classical
 refine Measurable.indicator ?_ (measurableSet_directTriangleDomain T hJ)
 have ht:Measurable (fun z:TrianglePhase=>z.1.1):=measurable_fst.comp measurable_fst
 have hu:Measurable (fun z:TrianglePhase=>z.1.2.1):=measurable_fst.comp (measurable_snd.comp measurable_fst)
 have hn:Measurable (fun z:TrianglePhase=>z.1.2.2.1):=measurable_subtype_coe.comp (measurable_snd.comp (measurable_snd.comp measurable_fst))
 have hp:Measurable (fun z:TrianglePhase=>z.2):=measurable_snd
 have hl:Measurable (fun z:TrianglePhase=>velocity (V z.1.1)):=(contDiff_velocity (k:=0)).continuous.measurable.comp (hV.comp ht)
 have hv:Measurable (fun z:TrianglePhase=>velocity z.2):=(contDiff_velocity (k:=0)).continuous.measurable.comp hp
 have hd:Measurable (fun z:TrianglePhase=>1-dot z.1.2.2.1 (velocity z.2)):=measurable_const.sub (continuous_dot.measurable.comp (hn.prodMk hv))
 have hD:Measurable (fun z:TrianglePhase=>1-dot z.1.2.2.1 (velocity (V z.1.1))):=measurable_const.sub (continuous_dot.measurable.comp (hn.prodMk hl))
 have hy:Measurable (fun z:TrianglePhase=>(z.1.2.1,(X z.1.1-(z.1.1-z.1.2.1) • z.1.2.2.1,z.2))):=hu.prodMk (((hX.comp ht).sub ((ht.sub hu).smul hn)).prodMk hp)
 have hf:Measurable (fun z:TrianglePhase=>|prefixParticle s T (z.1.2.1,(X z.1.1-(z.1.1-z.1.2.1) • z.1.2.2.1,z.2))|):=((hs.continuous_prefixParticle hT).measurable.comp hy).abs
 have hq:Measurable (fun z:TrianglePhase=>q z.2):=(contDiff_q (k:=0)).continuous.measurable.comp hp
 have hg:Measurable (fun z:TrianglePhase=>pCG s T X z.1):=(hs.measurable_prefixConeGood hT hX).comp measurable_fst
 have hb:Measurable (fun z:TrianglePhase=>pCM s T X z.1):=(hs.measurable_prefixConeMagnetic hT hX).comp measurable_fst
 have hw₀:Measurable (fun z:TrianglePhase=>|prefixParticle s T (z.1.2.1,(X z.1.1-(z.1.1-z.1.2.1) • z.1.2.2.1,z.2))| *
    ((z.1.1-z.1.2.1)*Real.sqrt (1-dot z.1.2.2.1 (velocity (V z.1.1)))/q z.2)) :=
  hf.mul (((ht.sub hu).mul hD.sqrt).div hq)
 have hS:MeasurableSet {z:TrianglePhase | 4096*(1-dot z.1.2.2.1 (velocity z.2)) ≤ 1-dot z.1.2.2.1 (velocity (V z.1.1))}:=measurableSet_le (measurable_const.mul hd) hD
 have h0:=(hw₀.mul ((hg.div hd).add hb)).ennreal_ofReal;have h1:=(hw₀.mul (hg.div hd)).ennreal_ofReal.indicator hS;have h2:=(hw₀.mul hb).ennreal_ofReal.indicator hS;have h3:=h0.indicator hS.compl
 by_cases hm0:m=0
 · simpa [hm0] using h0
 · by_cases hm1:m=1
   · convert h1 using 1
     ext z;simp only [Set.indicator_apply,Set.mem_setOf_eq,hm0,hm1,ite_false,ite_true]
     rfl
   · by_cases hm2:m=2
     · convert h2 using 1
       ext z;simp only [Set.indicator_apply,Set.mem_setOf_eq,hm0,hm1,hm2,ite_false,ite_true]
       rfl
     · convert h3 using 1
       ext z;simp only [Set.indicator_apply,Set.mem_compl_iff,Set.mem_setOf_eq,ite_not,hm0,hm1,hm2,ite_false]
       rfl
lemma sourceSplitTriangle_outside (m:ℕ) (s:Solution) (X V:ℝ → Vec) (T:ℝ) (J:Set ℝ) (z:TrianglePhase)
    (hz:z ∉ dTD T J):sST m s X V T J z=0:=by
 unfold sST;exact indicator_of_notMem hz _
lemma sourceSplitTriangle_polar_eq (m:ℕ) (hm2:m ≤ 2) {T a b:ℝ} (s:Solution) (hs:EnergyPrefix s T)
    (hT:0 ≤ T) (ha:0 ≤ a) (hb:b ≤ T) (zX:ReceiverCurve T) :
    (∫⁻ t in Icc a b,∫⁻ u in Ioo 0 t,∫⁻ n:Sphere,∫⁻ p:Vec,
      (let l:=velocity (zX t).2;let y:=(zX t).1-(t-u) • n.1
       let g:=‖s.E (u,y)+cross n.1 (s.B (u,y))‖ + |dot n.1 (s.B (u,y))|
       let d:=1-dot n.1 (velocity p);let D:=1-dot n.1 l
       let w₀:=|s.f (u,y,p)| * ((t-u)*Real.sqrt D/q p)
       if m=0 then ENNReal.ofReal (w₀*(g/d+‖s.B (u,y)‖))
       else if 4096*d ≤ D then (if m=1 then ENNReal.ofReal (w₀*(g/d)) else ENNReal.ofReal (w₀*‖s.B (u,y)‖))
       else 0) ∂volume ∂sphereMeasure) =
    ∫⁻ z,sST m s (fun t=>(prefixCurve T zX t).1) (fun t=>(prefixCurve T zX t).2) T (Icc a b) z
      ∂tPM:=by
 classical
 let X:=fun t=>(prefixCurve T zX t).1
 let V:=fun t=>(prefixCurve T zX t).2
 let g:=sST m s X V T (Icc a b)
 have hc:=zX.continuous_prefixCurve hT;have hm:Measurable g:=measurable_sourceSplitTriangle m hs hT hc.fst.measurable hc.snd.measurable measurableSet_Icc;rw [directTriangle_lintegral_polar measurableSet_Icc hm (sourceSplitTriangle_outside m s X V T (Icc a b))];rw [restrict_inside_finite_prefix (Icc_subset_Icc ha hb)];apply setLIntegral_congr_fun (measurableSet_Ioo.inter measurableSet_Icc);intro t ht
 have hm_cone:Measurable (fun z:ConeCoordinate=>∫⁻ p:Vec,g (z,p)):=hm.lintegral_prod_right'
 have hm_inner:Measurable (fun z:Sphere × ℝ=>∫⁻ p:Vec,g ((t,z.2,z.1),p)):=hm_cone.comp (measurable_const.prodMk (measurable_snd.prodMk measurable_fst))
 have hswap:(∫⁻ n:Sphere,∫⁻ u in Ioo (0:ℝ) t,∫⁻ p:Vec,g ((t,u,n),p) ∂volume ∂volume ∂sphereMeasure) =
   ∫⁻ u in Ioo (0:ℝ) t,∫⁻ n:Sphere,∫⁻ p:Vec,g ((t,u,n),p) ∂volume ∂sphereMeasure ∂volume :=
  lintegral_lintegral_swap hm_inner.aemeasurable
 dsimp only;rw [hswap];apply setLIntegral_congr_fun measurableSet_Ioo;intro u hu;apply lintegral_congr;intro n;apply lintegral_congr;intro p;have htIcc:t ∈ Icc 0 T:=⟨ht.1.1.le,ht.1.2.le⟩;have huIcc:u ∈ Icc 0 T:=⟨hu.1.le,hu.2.le.trans htIcc.2⟩;have hp_mem:((t,u,n),p) ∈ dTD T (Icc a b):=⟨⟨ht.1,hu⟩,ht.2⟩;dsimp only [g,sST,prefixParticle,pCG,pCM,coneFoot,prefixField,goodField,prefixCurve,X,V];rw [Set.indicator_of_mem hp_mem,prefixClamp_eq htIcc,prefixClamp_eq huIcc]
 interval_cases m <;> simp
lemma sourceSplitTriangle_pointwise_le (s:Solution) (X V:ℝ → Vec) (T:ℝ) (J:Set ℝ) (z:TrianglePhase) :
    sST 0 s X V T J z ≤
      sST 1 s X V T J z+sST 2 s X V T J z+sST 3 s X V T J z:=by
 classical
 by_cases hdom:z ∈ dTD T J
 · dsimp only [sST]
   simp only [Set.indicator_of_mem hdom,Nat.reduceEqDiff,ite_false,ite_true]
   by_cases hcond:4096*(1-dot z.1.2.2.1 (velocity z.2)) ≤ 1-dot z.1.2.2.1 (velocity (V z.1.1))
   · rw [if_pos hcond,if_pos hcond,if_pos hcond,add_zero]
     have hr:0 ≤ z.1.1-z.1.2.1:=sub_nonneg.mpr hdom.1.2.2.le;have hq:0 < q z.2:=q_pos z.2;have hd:0 < 1-dot z.1.2.2.1 (velocity z.2):=cone_denom_pos z.2 z.1.2.2.1 (sphere_norm z.1.2.2);have hg:0 ≤ pCG s T X z.1:=add_nonneg (norm_nonneg _) (abs_nonneg _);have hb:0 ≤ pCM s T X z.1:=norm_nonneg _
     have hw₀:0 ≤ |prefixParticle s T (z.1.2.1,(X z.1.1-(z.1.1-z.1.2.1) • z.1.2.2.1,z.2))| *
         ((z.1.1-z.1.2.1)*Real.sqrt (1-dot z.1.2.2.1 (velocity (V z.1.1)))/q z.2):=by positivity
     rw [mul_add,ENNReal.ofReal_add (mul_nonneg hw₀ (div_nonneg hg hd.le)) (mul_nonneg hw₀ hb)]
   · rw [if_neg hcond,if_neg hcond,if_neg hcond,zero_add,zero_add]
 · simp only [sourceSplitTriangle_outside _ s X V T J z hdom,zero_add,le_refl]
lemma sourceSplitTriangle_rem_cover {s:Solution} {T P w:ℝ} {N:ℕ}
    (hP:0 ≤ P) (hwP:w ≤ P) (hN:8192*P ≤ (2:ℝ)^N)
    (hphysical:∀ σ ∈ Icc 0 T,∀ z:Phase,s.f (σ,z) ≠ 0 → 1024*q z.2 ≤ P)
    (X V:ℝ → Vec) {J:Set ℝ} (hband:∀ t ∈ J,q (V t) ∈ Icc (w/8) (8*w))
    (z:TrianglePhase) (hz:sST 3 s X V T J z ≠ 0) :
    ∃ i ∈ {i:DirectOuterIndex N × ℕ |
      sRep (i.1 0).val ≤ 128*P ∧
      cRep (i.1 2).val ≤ 16384*cRep (i.1 1).val},
      z ∈ physicalBinPhaseSet V (directOuterBin T w i.1 i.2) J:=by
 classical
 by_cases hdom:z ∈ dTD T J
 · dsimp only [sST] at hz
   simp only [Set.indicator_of_mem hdom,Nat.reduceEqDiff,ite_false] at hz
   let t:=z.1.1;let u:=z.1.2.1;let n:=z.1.2.2;let p:=z.2
   let l:=velocity (V t);let y:=X t-(t-u) • n.1
   let d:=1-dot n.1 (velocity p);let D:=1-dot n.1 l
   have hnot:¬ (4096*d ≤ D):=by
    intro hc;have hc':4096*(1-dot z.1.2.2.1 (velocity z.2)) ≤ 1-dot z.1.2.2.1 (velocity (V z.1.1)):=hc;rw [if_pos hc'] at hz;exact hz rfl
   have hnot':¬ (4096*(1-dot z.1.2.2.1 (velocity z.2)) ≤ 1-dot z.1.2.2.1 (velocity (V z.1.1))):=hnot;rw [if_neg hnot'] at hz;have huT:u ∈ Icc 0 T:=⟨hdom.1.2.1.le,hdom.1.2.2.le.trans hdom.1.1.2.le⟩
   have hf_ne:s.f (u,(y,p)) ≠ 0:=by
    intro hf0;apply hz;dsimp only [t,u,n,p,y] at huT hf0 ⊢;rw [prefixParticle,prefixClamp_eq huT,hf0,abs_zero,zero_mul,zero_mul,ENNReal.ofReal_zero]
   have hqp:1024*q p ≤ P:=hphysical u huT (y,p) hf_ne;have hr:0 < t-u:=sub_pos.mpr hdom.1.2.2
   have hrT:t-u ≤ max 1 T:=by linarith [le_max_right (1:ℝ) T,hdom.1.2.1,hdom.1.1.2]
   obtain ⟨k,hpos⟩:=exists_dyadicMultiFactor_positive (physicalCutoffCoordinates_pos (v:=p) (w:=V t) (sphere_norm n) hr) (physicalCutoffCoordinates_le_one (v:=p) (w:=V t) (sphere_norm n) hrT);have hsource:sRep (k 0) ≤ P:=(sourceRepresentative_mem_range (dyadicMultiFactor_positive_bands hpos 0) hqp).2;have hmem:=physicalCutoff_positive_closedBin hdom.2 ⟨hdom.1.2.1.le,hdom.1.2.2.le⟩ (hband t hdom.2) hpos;have hd_hi:d ≤ 8*(cRep (k 1))^2:=hmem.2.2.1.2;have hD_lo:(cRep (k 2))^2/2 ≤ D:=hmem.1.2.2.2.2.1
   have hrem:cRep (k 2) ≤ 16384*cRep (k 1):=by
    have hlt:D < 4096*d:=not_le.mp hnot
    have hsq:(cRep (k 2))^2 ≤ (256*cRep (k 1))^2:=by
     nlinarith [hd_hi,hD_lo,hlt]
    have h256:cRep (k 2) ≤ 256*cRep (k 1):=by
     nlinarith [sq_nonneg (256*cRep (k 1)-cRep (k 2)),cappedRepresentative_pos (k 1),cappedRepresentative_pos (k 2)]
    linarith [cappedRepresentative_pos (k 1)]
   obtain ⟨i,hi,himem⟩:=physical_remaining_active_finite_cover hP hwP hN hdom.2 ⟨hdom.1.2.1.le,hdom.1.2.2.le⟩ (hband t hdom.2) n p hqp hsource hpos hrem;exact ⟨i,hi,himem⟩
 · exact (hz (sourceSplitTriangle_outside 3 s X V T J z hdom)).elim
lemma sourceSplitTriangle_rem_bin_bound {s:Solution} {T a b:ℝ}
    (hs:EnergyPrefix s T) (_ha:0 ≤ a) (hb:b ≤ T) (X V:ℝ → Vec)
    (B:ClosedConeBin) {z:ConeCoordinate}
    (hz:z ∈ physicalBinBase V B (Icc a b)) :
    (∫⁻ p in cBMS B z.2.2.1 (velocity (V z.1)),sST 3 s X V T (Icc a b) (z,p)) ≤
    pDSD s X V B z:=by
 classical
 unfold pDSD;rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top];apply setLIntegral_mono' (measurableSet_coneBinMomentumSet _ _ _);intro p _hp;dsimp only [sST]
 by_cases hdom:(z,p) ∈ dTD T (Icc a b)
 · simp only [Set.indicator_of_mem hdom,Nat.reduceEqDiff,ite_false]
   split_ifs with hle
   · exact bot_le
   · have hr:0 < z.1-z.2.1:=sub_pos.mpr hdom.1.2.2
     have huT:z.2.1 ∈ Icc 0 T:=⟨hz.2.1.1,hz.2.1.2.trans (hz.1.2.trans hb)⟩;have hf_nn:=hs.nonnegative z.2.1 huT (X z.1-(z.1-z.2.1) • z.2.2.1,p);rw [← ENNReal.ofReal_mul (sq_nonneg _)];apply ENNReal.ofReal_le_ofReal;dsimp only [prefixParticle,pCG,pCM,coneFoot,prefixField,sourceMajorantKernel];rw [prefixClamp_eq huT,abs_of_nonneg hf_nn];have hD_nn:0 ≤ 1-dot z.2.2.1 (velocity (V z.1)):=(cone_denom_pos (V z.1) z.2.2.1 (sphere_norm z.2.2)).le
     have hsq_le:Real.sqrt (1-dot z.2.2.1 (velocity (V z.1))) ≤ 10*Real.sqrt (2*(1-dot z.2.2.1 (velocity (V z.1)))):=by
      have h1:Real.sqrt (1-dot z.2.2.1 (velocity (V z.1))) ≤ Real.sqrt (2*(1-dot z.2.2.1 (velocity (V z.1)))) :=
       Real.sqrt_le_sqrt (by linarith)
      linarith [Real.sqrt_nonneg (2*(1-dot z.2.2.1 (velocity (V z.1))))]
     have hgb_nn:0 ≤ goodField (s.E (z.2.1,X z.1-(z.1-z.2.1) • z.2.2.1))
         (s.B (z.2.1,X z.1-(z.1-z.2.1) • z.2.2.1)) z.2.2.1/(1-dot z.2.2.1 (velocity p)) +
         ‖s.B (z.2.1,X z.1-(z.1-z.2.1) • z.2.2.1)‖:=by
      have hd_pos:=cone_denom_pos p z.2.2.1 (sphere_norm z.2.2)
      have hg_nn:0 ≤ goodField (s.E (z.2.1,X z.1-(z.1-z.2.1) • z.2.2.1))
          (s.B (z.2.1,X z.1-(z.1-z.2.1) • z.2.2.1)) z.2.2.1:=add_nonneg (norm_nonneg _) (abs_nonneg _)
      positivity
     have hq_pos:=q_pos p
     have hrad_eq:(z.1-z.2.1)^2*(s.f (z.2.1,(X z.1-(z.1-z.2.1) • z.2.2.1,p)) *
         ((10*Real.sqrt (2*(1-dot z.2.2.1 (velocity (V z.1))))/((z.1-z.2.1)*q p))*(goodField (s.E (z.2.1,X z.1-(z.1-z.2.1) • z.2.2.1)) (s.B (z.2.1,X z.1-(z.1-z.2.1) • z.2.2.1)) z.2.2.1/(1-dot z.2.2.1 (velocity p))+‖s.B (z.2.1,X z.1-(z.1-z.2.1) • z.2.2.1)‖))) =
        s.f (z.2.1,(X z.1-(z.1-z.2.1) • z.2.2.1,p))*((z.1-z.2.1)*(10*Real.sqrt (2*(1-dot z.2.2.1 (velocity (V z.1)))))/q p)*(goodField (s.E (z.2.1,X z.1-(z.1-z.2.1) • z.2.2.1)) (s.B (z.2.1,X z.1-(z.1-z.2.1) • z.2.2.1)) z.2.2.1/(1-dot z.2.2.1 (velocity p)) +
          ‖s.B (z.2.1,X z.1-(z.1-z.2.1) • z.2.2.1)‖):=by
      field_simp [hr.ne']
     rw [hrad_eq];gcongr
 · simp only [Set.indicator_of_notMem hdom];exact bot_le
end
end OAI.RVM
namespace OMA.H3Bridge
noncomputable section
open OMA.S_wp_regularity_of_solutions_of_vlasov_maxwell_equations MeasureTheory Set Filter
open scoped ContDiff ENNReal Topology
lemma main_h3:OMA.R_wp_regularity_of_solutions_of_vlasov_maxwell_equations_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.H3:=by
 classical
 intro f₀ E₀ _H hf₀_sm hf₀_cp hf₀_nn hE₀ q v dot μ e
 let d:OAI.RVM.Datum:=⟨f₀,E₀⟩
 have hd:OAI.RVM.Admissible d:=⟨hf₀_sm,hf₀_cp,hf₀_nn,hE₀⟩;obtain ⟨Cr,hCr,hrem⟩:=OAI.RVM.Admissible.direct_remaining_source_unrestricted_uniform hd;obtain ⟨K,hK,hcount⟩:=OAI.RVM.exists_direct_dyadic_count
 refine ⟨Cr*(1+K^4),by positivity,?_⟩
 intro M A P hM hA hP hL f E B T G Z hT _hTH J L ib hG0 hGode hGsur hGtr hf_sm hf_cp hE_sm hB_sm he1 he3 he2 hZ_cont hZ_ode a b I w ha hb hab hI hI1 hlen hw hwp hip hcap hband hZ_ib hG_ib W I0
 have hW_nn:0 ≤ W:=by dsimp [W,L];positivity
 have hsw:1 ≤ Real.sqrt w:=by simpa using Real.sqrt_le_sqrt hw
 rcases eq_or_lt_of_le hT with rfl | hTpos
 · have ha0:a=0:=le_antisymm (hab.trans hb) ha
   have hb0:b=0:=le_antisymm hb (ha.trans hab)
   have hvol:(volume:Measure ℝ).restrict (Icc a b)=0:=by
    rw [ha0,hb0,Measure.restrict_eq_zero];simp
   have hI0:I0 0=0:=by dsimp [I0];rw [hvol,lintegral_zero_measure]
   rw [hI0];exact bot_le
 · obtain ⟨N,hN,hNc⟩:=hcount P hP hL
   let s:OAI.RVM.Solution:=⟨f,E,B,E₀⟩
   have htp:OAI.RVM.TransportPrefix s T:=by
    refine ⟨?_,?_,?_,?_,hf_cp,?_⟩
    · exact (hf_sm.of_le (by simp)).mono fun p hp=>hp.1
    · exact (hE_sm.of_le (by simp)).mono fun p hp=>hp.1
    · exact (hB_sm.of_le (by simp)).mono fun p hp=>hp.1
    · intro t ht z
      obtain ⟨y,rfl⟩:=hGsur t ht z;change 0 ≤ f (t,G y t);rw [hGtr y t ht];exact hf₀_nn y
    · intro t ht x p
      have htJ:t ∈ Icc 0 T:=⟨ht.1.le,ht.2.le⟩;obtain ⟨y,hy⟩:=hGsur t htJ (x,p);have hyx:(G y t).1=x:=congrArg Prod.fst hy;have hyp:(G y t).2=p:=congrArg Prod.snd hy
      have hev:(fun r=>f (r,(G y r).1,(G y r).2)) =ᶠ[𝓝 t] fun _=>f₀ y:=by
       filter_upwards [Icc_mem_nhds ht.1 ht.2] with r hr
       exact hGtr y r hr
      have hconst:HasDerivAt (fun r=>f (r,(G y r).1,(G y r).2)) 0 t:=(hasDerivAt_const t (f₀ y)).congr_of_eventuallyEq hev
      have hf_diff:DifferentiableAt ℝ f (t,(G y t).1,(G y t).2):=by
       have hmem:OMA.S_wp_regularity_of_solutions_of_vlasov_maxwell_equations.densitySlab T ∈ 𝓝 (t,(G y t).1,(G y t).2):=continuous_fst.continuousAt.preimage_mem_nhds (Icc_mem_nhds ht.1 ht.2)
       exact (hf_sm.contDiffAt hmem).differentiableAt (by simp)
      have hG:=(hGode y t htJ).hasDerivAt (Icc_mem_nhds ht.1 ht.2)
      have hchain:=OAI.RVM.hasDerivAt_particle_along_curve
       (X:=fun r=>(G y r).1) (V:=fun r=>(G y r).2) hf_diff hG.fst hG.snd
      have hu:=hchain.unique hconst;rw [hyx,hyp] at hu;exact hu
   have hep:OAI.RVM.EnergyPrefix s T:=⟨htp,hE₀,fun ht=>he1 _ ht,fun ht x=>he3 _ ht x,fun ht=>he2 _ ht⟩
   have hscp:OAI.RVM.SmoothClassicalPrefix d s T:=⟨hep,fun y=>by simpa [hG0 y] using hGtr y 0 ⟨le_rfl,hT⟩,rfl⟩
   have hE2:ContDiffOn ℝ 2 E (Icc 0 T ×ˢ (univ:Set OAI.RVM.Vec)):=(hE_sm.of_le (by decide)).mono fun p hp=>hp.1
   have hB2:ContDiffOn ℝ 2 B (Icc 0 T ×ˢ (univ:Set OAI.RVM.Vec)):=(hB_sm.of_le (by decide)).mono fun p hp=>hp.1
   obtain ⟨F⟩:=OAI.RVM.exists_phaseFlowOn hTpos hE2 hB2
   have hFG:∀ y:OAI.RVM.Phase,EqOn (F.flow y) (G y) (Icc 0 T):=by
    intro y
    refine OAI.RVM.eqOn_of_within_ode
     (OAI.RVM.contDiffOn_lorentzField_slab (hE2.of_le (by decide)) (hB2.of_le (by decide)))
     (F.ode y) (fun t ht=>hGode y t ht) ⟨le_rfl,hT⟩ (F.initial y |>.trans (hG0 y).symm)
   have hHZ:∀ y ∈ tsupport d.f₀,OAI.RVM.IncrementBootstrap (fun t=>(F.flow y t).2) T M A P L:=by
    intro y hy n a' b' ha' hab' hb' hband';have hsub':Icc a' b' ⊆ Icc 0 T:=Icc_subset_Icc ha' hb'
    have hbandG:∀ t ∈ Icc a' b',q (G y t).2 ∈ Icc (2^n/8) (8*2^n):=by
     intro t ht;have heq:=congrArg Prod.snd (hFG y (hsub' ht));change OAI.RVM.q (G y t).2 ∈ Icc (2^n/8) (8*2^n);rw [← heq];exact hband' t ht
    have hbG:=hG_ib y hy n a' b' ha' hab' hb' hbandG;have ha_eq:=congrArg Prod.snd (hFG y (hsub' ⟨le_rfl,hab'⟩));have hb_eq:=congrArg Prod.snd (hFG y (hsub' ⟨hab',le_rfl⟩))
    simpa only [← ha_eq,← hb_eq] using hbG
   let zX:OAI.RVM.ReceiverCurve T:=⟨Z,hZ_ode,hZ_cont⟩
   let X:=fun t=>(OAI.RVM.prefixCurve T zX t).1
   let V:=fun t=>(OAI.RVM.prefixCurve T zX t).2
   have hcont:=zX.continuous_prefixCurve hT;have hX:Measurable X:=hcont.fst.measurable;have hV:Measurable V:=hcont.snd.measurable
   have hband':∀ t ∈ Icc a b,OAI.RVM.q (V t) ∈ Icc (w/8) (8*w):=by
    intro t ht;dsimp only [V,OAI.RVM.prefixCurve];rw [OAI.RVM.prefixClamp_eq (Icc_subset_Icc ha hb ht)];exact hband t ht
   have hp0:I0 0 = ∫⁻ z,OAI.RVM.sST 0 s X V T (Icc a b) z ∂OAI.RVM.tPM :=
    OAI.RVM.sourceSplitTriangle_polar_eq 0 (by decide) s hep hT ha hb zX
   have hp1:I0 1 = ∫⁻ z,OAI.RVM.sST 1 s X V T (Icc a b) z ∂OAI.RVM.tPM :=
    OAI.RVM.sourceSplitTriangle_polar_eq 1 (by decide) s hep hT ha hb zX
   have hp2:I0 2 = ∫⁻ z,OAI.RVM.sST 2 s X V T (Icc a b) z ∂OAI.RVM.tPM :=
    OAI.RVM.sourceSplitTriangle_polar_eq 2 (by decide) s hep hT ha hb zX
   have hm1:=OAI.RVM.measurable_sourceSplitTriangle 1 hep hT hX hV (J:=Icc a b) measurableSet_Icc;have hm2:=OAI.RVM.measurable_sourceSplitTriangle 2 hep hT hX hV (J:=Icc a b) measurableSet_Icc;have hm3:=OAI.RVM.measurable_sourceSplitTriangle 3 hep hT hX hV (J:=Icc a b) measurableSet_Icc;rw [hp0,hp1,hp2]
   have hsplit:(∫⁻ z,OAI.RVM.sST 0 s X V T (Icc a b) z ∂OAI.RVM.tPM) ≤
       (∫⁻ z,OAI.RVM.sST 1 s X V T (Icc a b) z ∂OAI.RVM.tPM) +
       (∫⁻ z,OAI.RVM.sST 2 s X V T (Icc a b) z ∂OAI.RVM.tPM) +
       (∫⁻ z,OAI.RVM.sST 3 s X V T (Icc a b) z ∂OAI.RVM.tPM):=by
    calc
      _ ≤ ∫⁻ z, (OAI.RVM.sST 1 s X V T (Icc a b) z + OAI.RVM.sST 2 s X V T (Icc a b) z + OAI.RVM.sST 3 s X V T (Icc a b) z) ∂OAI.RVM.tPM := lintegral_mono (OAI.RVM.sourceSplitTriangle_pointwise_le s X V T (Icc a b))
      _ = _ := by
        rw [lintegral_add_left (f:=fun z=>OAI.RVM.sST 1 s X V T (Icc a b) z +
              OAI.RVM.sST 2 s X V T (Icc a b) z) (hm1.add hm2),
            lintegral_add_left hm1]
   apply hsplit.trans;refine add_le_add le_rfl ?_
   let R_out:Set (OAI.RVM.DirectOuterIndex N × ℕ) :=
    {i | OAI.RVM.sRep (i.1 0).val ≤ 128*P ∧
         OAI.RVM.cRep (i.1 2).val ≤ 16384*OAI.RVM.cRep (i.1 1).val}
   let cost:=fun B:OAI.RVM.ClosedConeBin =>
    ∫⁻ z:OAI.RVM.ConeCoordinate,OAI.RVM.pDSD s X V B z ∂OAI.RVM.pBM V B (Icc a b)
   have hcov:=OAI.RVM.physicalBinFamily_cover_lintegral hV measurableSet_Icc
    (fun i:OAI.RVM.DirectOuterIndex N × ℕ=>OAI.RVM.directOuterBin T w i.1 i.2) R_out hm3
    (OAI.RVM.sourceSplitTriangle_rem_cover (zero_le_one.trans hP) hwp hN hcap X V hband')
   apply hcov.trans
   have hbins:(∑' i:OAI.RVM.DirectOuterIndex N × ℕ,R_out.indicator
      (fun i=>∫⁻ z:OAI.RVM.ConeCoordinate,∫⁻ p in OAI.RVM.cBMS (OAI.RVM.directOuterBin T w i.1 i.2) z.2.2.1 (OAI.RVM.velocity (V z.1)),
        OAI.RVM.sST 3 s X V T (Icc a b) (z,p) ∂volume ∂OAI.RVM.pBM V (OAI.RVM.directOuterBin T w i.1 i.2) (Icc a b)) i) ≤
      ∑' i:OAI.RVM.DirectOuterIndex N × ℕ,R_out.indicator (fun i=>cost (OAI.RVM.directOuterBin T w i.1 i.2)) i:=by
    apply ENNReal.tsum_le_tsum;intro i
    by_cases hi:i ∈ R_out
    · simp only [Set.indicator_of_mem hi]
      apply lintegral_mono_ae
      filter_upwards [ae_restrict_mem (OAI.RVM.measurableSet_physicalBinBase hV _ measurableSet_Icc)] with z hz
      exact OAI.RVM.sourceSplitTriangle_rem_bin_bound hep ha hb X V _ hz
    · simp only [Set.indicator_of_notMem hi,le_refl]
   apply hbins.trans
   have hf0:tsupport (fun z=>s.f (0,z)) ⊆ tsupport d.f₀:=by
    rw [show (fun z=>s.f (0,z))=d.f₀ from funext hscp.initial_f]
   have hrem_bnd:=hrem s T F hscp hT zX (tsupport d.f₀) a b I w M A P K N hd.2.1 hf0
    ha hb hab hI hI1 hlen hM hA hP hL (zero_lt_one.trans_le hw) hwp hip hK hNc hZ_ib hHZ
   have hsum_eq:(∑' i:OAI.RVM.DirectOuterIndex N × ℕ,R_out.indicator (fun i=>cost (OAI.RVM.directOuterBin T w i.1 i.2)) i) =
      ∑ np ∈ (Finset.range N).filter (fun np=>OAI.RVM.sRep np ≤ 128*P),
       ∑ nf ∈ Finset.range N,
        ∑ nt ∈ (Finset.range N).filter (fun nt=>OAI.RVM.cRep nf ≤ 16384*OAI.RVM.cRep nt),
         ∑ j ∈ Finset.range N,∑' nr:ℕ,cost (OAI.RVM.rRCB T w ![np,nt,nf,nr] j) :=
    OAI.RVM.directOuter_remaining_sum P (fun np nf nt j nr=>cost (OAI.RVM.rRCB T w ![np,nt,nf,nr] j))
   rw [hsum_eq];apply hrem_bnd.trans;dsimp only [e];apply ENNReal.ofReal_le_ofReal
   have hh:=mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hsw (by positivity:0 ≤ Cr*(1+K^4))) hW_nn
   simpa only [mul_one] using hh
end
end OMA.H3Bridge

theorem OMA.solution : OMA.R_wp_regularity_of_solutions_of_vlasov_maxwell_equations_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.H3 :=
 OMA.H3Bridge.main_h3
