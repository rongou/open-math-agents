import OMAReductions.R_wp_regularity_of_solutions_of_vlasov_maxwell_equations_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1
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
namespace OMA.R_wp_regularity_of_solutions_of_vlasov_maxwell_equations_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1
open OMA.S_wp_regularity_of_solutions_of_vlasov_maxwell_equations MeasureTheory Set Filter Function
open scoped ContDiff ENNReal Topology NNReal RealInnerProductSpace
noncomputable section
def H1 : Prop := ∀(ι:Type)[Fintype ι](S:Plasma ι)(d:Datum ι),Admissible S d→
let s:=Real.sqrt;let q:=fun p:Vec=>s (1+‖p‖^2);let v:=fun p=>(q p)⁻¹ • p
let k:=fun i=>S.charge i/(S.mass i*S.c^2);let w:=fun j=>S.charge j/S.ε₀
let f:=fun i (z:Phase)=>(S.mass i*S.c)^3*d.f₀ i (z.1,(S.mass i*S.c) • z.2)
let μ:=(volume:Measure Vec).toSphere;let e:=ENNReal.ofReal
let Ur:=fun(g:Density)(E B:Field)(Z:ℝ→Phase) t=>∫ n,(∫ u in Ioo 0 t,∫ p,let r:=t-u;let y:=(Z t).1-r • n.1;let l:=v (Z t).2;let u':=v p;let m:=n.1-u';let d₀:=1-⟪n.1,u'⟫;let b:=fderiv ℝ v p (E (u,y)+cross u' (B (u,y)));let h:=((q p*d₀)⁻¹^2) • m+(r/d₀^2) • (⟪n.1,b⟫ • m-d₀ • b);g (u,y,p) • ((1-⟪n.1,l⟫) • h+⟪l,h⟫ • n.1)) ∂μ
∀ H:ℝ,∃ C≥(0:ℝ),∀(u:Solution ι)(T:ℝ)(G:ι→Phase→ℝ→Phase),0≤T→T≤H→
let J:=Icc 0 T;let F:=fun t (z:Phase)=>u.E (t,z.1)+cross (v z.2) (u.B (t,z.1))
(∀ i z,G i z 0=z)→(∀ i z,∀ t∈J,HasDerivWithinAt (G i z) (v (G i z t).2,k i • F t (G i z t)) J t)→
(∀ i,∀ t∈J,Function.Surjective (G i · t))→(∀ i z,∀ t∈J,u.f i (t,G i z t)=f i z)→
(∀ i,ContDiffOn ℝ ∞ (u.f i) (densitySlab T))→(∃ K,IsCompact K∧∀ i,∀ t∈J,tsupport (fun z=>u.f i (t,z))⊆K)→
(∀ g∈({u.E,u.B}:Set Field),ContDiffOn ℝ ∞ g (fieldSlab T)∧∃ h:ℝ→Lp Vec 2 volume,ContinuousOn h J∧∀ t∈J,(h t:Vec→Vec)=ᵐ[volume] fun x=>g (t,x))→
(∀ x,u.E (0,x)=d.E₀ x∧u.B (0,x)=S.c • d.B₀ x)→
(∀ t∈Ico 0 T,∀ x,derivWithin (fun r=>u.E (r,x)) (Ici 0) t-curl (fun y=>u.B (t,y)) x= -(∑ i,w i • ∫ p:Vec,u.f i (t,x,p) • v p)∧derivWithin (fun r=>u.B (r,x)) (Ici 0) t+curl (fun y=>u.E (t,y)) x=0)→
(∀ j,∀ t∈J,(∫⁻z,e (q z.2*u.f j (t,z)))≤e C∧(∫⁻x,e (‖k j • u.B (t,x)‖^2))≤e (2*C)∧∀ x,(∫⁻r in Icc 0 t,∫⁻n,(let y:=x-(t-r) • n.1;let b':=k j • u.B (r,y);e ((t-r)^2*(‖k j • u.E (r,y)+cross n.1 b'‖+|⟪n.1,b'⟫|)^2)+e ((t-r)^2)*∫⁻p,e (q p*(1-⟪n.1,v p⟫)*u.f j (r,y,p))) ∂μ)≤e (4*C))∧
∀ i z,∃ Ub:ℝ→Vec,∀ t∈Ioo 0 T,‖Ub t‖≤C∧F t (G i z t)=Ub t+(4*Real.pi)⁻¹ • ∑ j,w j • Ur (u.f j) (k j • u.E) (k j • u.B) (G i z) t
def H2 : Prop := ∀(f₀:Phase→ℝ)(E₀ H:ℝ),ContDiff ℝ ∞ f₀→HasCompactSupport f₀→(∀ z,0≤f₀ z)→0≤E₀→
let s:=Real.sqrt;let q:=fun p:Vec=>s (1+‖p‖^2);let v:=fun p=>(q p)⁻¹ • p
let μ:=(volume:Measure Vec).toSphere;let e:=ENNReal.ofReal;let bd:=fun w:ℝ=>Icc (w/8) (8*w)
let Ur:=fun(f:Density)(E B:Field)(Z:ℝ→Phase) t=>∫ n,(∫ u in Ioo 0 t,∫ p,let y:=(Z t).1-(t-u) • n.1;let l:=v (Z t).2;let u':=v p;let m:=n.1-u';let d:=1-⟪n.1,u'⟫;let b:=fderiv ℝ v p (E (u,y)+cross u' (B (u,y)));let h:=(q p*d)⁻¹^2 • m+((t-u)/d^2) • (⟪n.1,b⟫ • m-d • b);f (u,y,p) • ((1-⟪n.1,l⟫) • h+⟪l,h⟫ • n.1)) ∂μ
∃ C≥(0:ℝ),∀ M A P:ℝ,1≤M→1≤A→1≤P→1≤Real.log (2+P)→
∀(f:Density)(E B:Field)(T:ℝ)(G:Phase→ℝ→Phase)(Z:ℝ→Phase),0≤T→T≤H→
let J:=Icc 0 T;let L:=Real.log (2+P)
let ib:=fun u:ℝ→Vec=>∀(n:ℕ) c d,Icc c d⊆J→c≤d→(∀ t∈Icc c d,q (u t)∈bd (2^n))→‖u d-u c‖≤M*P*s (d-c)+A*(d-c)*(P^2*L/2^n)
(∀ y,G y 0=y∧∀ t∈J,f (t,G y t)=f₀ y∧HasDerivWithinAt (G y) (v (G y t).2,E (t,(G y t).1)+cross (v (G y t).2) (B (t,(G y t).1))) J t)→
ContDiffOn ℝ ∞ f (J×ˢuniv)→ ContDiffOn ℝ ∞ (fun x=>(E x,B x)) (J×ˢuniv)→
(∀ t∈J,Surjective (G · t))→(∃ K,IsCompact K∧∀ t∈J,tsupport (f∘Prod.mk t)⊆K)→
(∀ t∈J,(∫⁻z,e (q z.2*f (t,z)))≤e E₀∧(∫⁻x,e (‖B (t,x)‖^2))≤e (2*E₀)∧∀ x,(∫⁻r in Icc 0 t,∫⁻n,(let y:=x-(t-r) • n.1;e ((t-r)^2*(‖E (r,y)+cross n.1 (B (r,y))‖+|⟪n.1,B (r,y)⟫|)^2)) ∂μ)≤e (4*E₀))→
ContinuousOn Z J→(∀ t∈J,HasDerivWithinAt (fun r=>(Z r).1) (v (Z t).2) J t)→
IntegrableOn (Ur f E B Z) (Ioo 0 T)∧
∀ a b I w:ℝ,Icc a b⊆J→a≤b→I∈Ioc 0 (min 1 ((w/P)^2))→b-a≤I→w∈Icc 1 P→
(∀ t∈J,∀ y,f (t,y)≠0→1024*q y.2≤P)→(∀ t∈Icc a b,q (Z t).2∈bd w)→
ib (Prod.snd∘Z)→(∀ y∈tsupport f₀,ib (Prod.snd∘G y))→
(∫⁻t in Icc a b,e ‖Ur f E B Z t‖)≤e (C*s w*(P*s I+(M+s A)*I*P^2*L/w))
def H3 : Prop := ∀(ι:Type)[Fintype ι](f₀:ι→Phase→ℝ)(k w:ι→ℝ) H C₀ M A,(∀ j,ContDiff ℝ ∞ (f₀ j)∧HasCompactSupport (f₀ j)∧0≤f₀ j)→0≤C₀→1≤M→1≤A→
let s:=Real.sqrt;let q:=fun p:Vec=>s (1+‖p‖^2);let v:=fun p=>(q p)⁻¹ • p;let μ:=volume.toSphere;let e:=ENNReal.ofReal
let Ur:=fun(g:Density)(E B:Field) Z t=>∫ n,(∫ u in Ioo 0 t,∫ p,let r:=t-u;let y:=(Z t).1-r • n.1;let l:=v (Z t).2;let u':=v p;let m:=n.1-u';let d:=1-⟪n.1,u'⟫;let b:=fderiv ℝ v p (E (u,y)+cross u' (B (u,y)));let h:=(q p*d)⁻¹^2 • m+(r/d^2) • (⟪n.1,b⟫ • m-d • b);g (u,y,p) • ((1-⟪n.1,l⟫) • h+⟪l,h⟫ • n.1)) ∂μ
∃ C>0,∀ᶠ P in atTop,∀(f:ι→Density)(E B:Field) T (G:ι→Phase→ℝ→Phase),T∈Icc 0 H→
let J:=Icc 0 T;let L:=Real.log (2+P);let F:=fun t (z:Phase)=>E (t,z.1)+cross (v z.2) (B (t,z.1));let o:=fun p:Vec=>‖p‖⁻¹ • p
let qb:=fun(Z:ℝ→Phase) c d x=>Icc c d⊆J∧c≤d∧∀ t∈Icc c d,q (Z t).2∈Icc (x/8) (8*x);let E':=fun j=>k j • E;let B':=fun j=>k j • B
ContDiffOn ℝ ∞ (fun x=>(E x,B x)) (J×ˢuniv)→
(∀ j,ContDiffOn ℝ ∞ (f j) (J×ˢuniv)∧(∃ K,IsCompact K∧∀ t∈J,tsupport (f j∘(t,·))⊆K)∧(∀ z,G j z 0=z∧∀ t∈J,let p:=G j z t;f j (t,p)=f₀ j z∧HasDerivWithinAt (G j z) (v p.2,k j • F t p) J t)∧∀ t∈J,Surjective (G j · t)∧(∀ y,f j (t,y)≠0→1024*q y.2≤P)∧(∫⁻z,e (q z.2*f j (t,z)))≤e C₀∧(∫⁻x,e (‖B' j (t,x)‖^2))≤e (2*C₀)∧∀ x,(∫⁻u in Icc 0 t,∫⁻n,(let a:=t-u;let y:=x-a • n.1;e (a^2*(‖E' j (u,y)+cross n.1 (B' j (u,y))‖+|⟪n.1,B' j (u,y)⟫|)^2)+e (a^2)*∫⁻p,e (q p*(1-⟪n.1,v p⟫)*f j (u,y,p))) ∂μ)≤e (4*C₀))→
(∀ i z,let Z:=G i z;z∈tsupport (f₀ i)→(∃ Ub:ℝ→Vec,∀ t∈Ioo 0 T,‖Ub t‖≤C₀∧F t (Z t)=Ub t+(4*Real.pi)⁻¹ • ∑ j,w j • Ur (f j) (E' j) (B' j) Z t)∧(∀ c d x,qb Z c d x→x∈Icc 1 P→d-c≤(x/P)^2→(∫⁻t in Icc c d,e ‖k i • F t (Z t)‖)≤e (C₀*(1+M+s A)*x*s x*L))∧∀(n:ℕ) c d,qb Z c d (2^n)→‖(Z d).2-(Z c).2‖≤M*P*s (d-c)+A*(d-c)*(P^2*L/2^n))→
∀ i z,let Z:=G i z;z∈tsupport (f₀ i)→(∀ t∈J,q (Z t).2≤P)∧∀(n:ℕ) c d δ,let x:=(2:ℝ)^n;qb Z c d x→d-c≤(x/P)^2→P^(3/5:ℝ)≤x→x≤P→x^(-3/5:ℝ)≤δ→δ≤1→
∃ N:ℕ,∃ τ,↑N≤C*L^6/δ∧τ 0=c∧τ N=d∧StrictMonoOn τ (Iic N)∧∀ m<N,∀ u∈Icc (τ m) (τ (m+1)),‖o (Z u).2-o (Z (τ m)).2‖≤δ
def H4 : Prop := ∀(f₀:Phase→ℝ) E₀ H D,ContDiff ℝ ∞ f₀→HasCompactSupport f₀→0≤f₀→0≤E₀→0≤D→
let s:=Real.sqrt;let q:=fun p:Vec=>s (1+‖p‖^2);let v:=fun p=>(q p)⁻¹ • p;let μ:=volume.toSphere;let e:=ENNReal.ofReal;let bd:=fun w:ℝ=>Icc (w/8) (8*w)
let Ur:=fun(f:Density)(E B:Field) Z t=>∫ n,(∫ u in Ioo 0 t,∫ p,let r:=t-u;let y:=(Z t).1-r • n.1;let l:=v (Z t).2;let u':=v p;let m:=n.1-u';let d:=1-⟪n.1,u'⟫;let b:=fderiv ℝ v p (E (u,y)+cross u' (B (u,y)));let h:=(q p*d)⁻¹^2 • m+(r/d^2) • (⟪n.1,b⟫ • m-d • b);f (u,y,p) • ((1-⟪n.1,l⟫) • h+⟪l,h⟫ • n.1)) ∂μ
∃ C≥0,∀ M A C₀,1≤M→1≤A→0<C₀→∀ᶠ P in atTop,
∀(f:Density)(E B:Field) T (G:Phase→ℝ→Phase)(Z:ℝ→Phase) Kz,T∈Icc 0 H→
let J:=Icc 0 T;let L:=Real.log (2+P);let o:=fun p:Vec=>‖p‖⁻¹ • p
let dr:=fun(U:ℝ→Phase) K=>∀ t∈J,HasDerivWithinAt U (v (U t).2,K t) J t
let ok:=fun u:ℝ→Vec=>∀(n:ℕ) c d,let x:=(2:ℝ)^n;Icc c d⊆J→c≤d→(∀ t∈Icc c d,q (u t)∈bd x)→‖u d-u c‖≤M*P*s (d-c)+A*(d-c)*(P^2*L/x)∧∀ δ,d-c≤(x/P)^2→P^(3/5:ℝ)≤x→x≤P→x^(-3/5:ℝ)≤δ→δ≤1→∃ N:ℕ,∃ τ,↑N≤C₀*L^6/δ∧τ 0=c∧τ N=d∧StrictMonoOn τ (Iic N)∧∀ m<N,∀ t∈Icc (τ m) (τ (m+1)),‖o (u t)-o (u (τ m))‖≤δ
(∀ y,G y 0=y∧(∀ t∈J,f (t,G y t)=f₀ y)∧dr (G y) (fun t=>E (t,(G y t).1)+cross (v (G y t).2) (B (t,(G y t).1))))→
ContDiffOn ℝ ∞ f (J×ˢuniv)→ ContDiffOn ℝ ∞ (fun x=>(E x,B x)) (J×ˢuniv)→(∃ K,IsCompact K∧∀ t∈J,tsupport (f∘(t,·))⊆K)→
(∀ t∈J,Surjective (G · t)∧(∀ y,f (t,y)≠0→1024*q y.2≤P)∧(∫⁻z,e (q z.2*f (t,z)))≤e E₀∧(∫⁻x,e (‖B (t,x)‖^2))≤e (2*E₀)∧∀ x,(∫⁻u in Icc 0 t,∫⁻n,(let a:=t-u;let y:=x-a • n.1;let b':=B (u,y);e (a^2*(‖E (u,y)+cross n.1 b'‖+|⟪n.1,b'⟫|)^2)+e (a^2)*∫⁻p,e (q p*(1-⟪n.1,v p⟫)*f (u,y,p))) ∂μ)≤e (4*E₀))→
ContinuousOn Kz J→dr Z Kz→(∀ t∈J,q (Z t).2≤P)→ ok (Prod.snd∘Z)→(∀ y∈tsupport f₀,ok (Prod.snd∘G y))→
∀ a b I w,Icc a b⊆J→a≤b→I∈Ioc 0 (min 1 ((w/P)^2))→b-a≤I→w∈Icc 1 P→(∀ t∈Icc a b,q (Z t).2∈bd w)→
∀ ψ l,LipschitzWith l ψ→(∀ t,|ψ t|≤1)→(∀ t∉Icc a b,ψ t=0)→(∀ t∈Icc a b,|deriv ψ t|≤D/I)→ψ T=0→
e ‖∫t in Ioo 0 T,ψ t • Ur f E B Z t‖≤e (C*(P*s I+(M+s A)*I*P^2*L/w))+e (C*w^(-1/2:ℝ))*∫⁻t in Icc a b,e ‖Kz t‖

lemma cross_smul_right_local (a b : Vec) (r : ℝ) : cross a (r • b) = r • cross a b := by
  ext m; fin_cases m <;> simp [cross] <;> ring

private lemma continuousCross_local : Continuous (fun z : Vec × Vec => cross z.1 z.2) := by
  apply (show ContDiff ℝ 1 _ from ?_).continuous
  apply contDiff_euclidean.mpr
  intro i; fin_cases i
  · change ContDiff ℝ 1 (fun z : Vec × Vec => z.1 1 * z.2 2 - z.1 2 * z.2 1); fun_prop
  · change ContDiff ℝ 1 (fun z : Vec × Vec => z.1 2 * z.2 0 - z.1 0 * z.2 2); fun_prop
  · change ContDiff ℝ 1 (fun z : Vec × Vec => z.1 0 * z.2 1 - z.1 1 * z.2 0); fun_prop

private lemma continuousV_local : Continuous (fun p : Vec => (Real.sqrt (1 + ‖p‖ ^ 2))⁻¹ • p) :=
  ((Real.continuous_sqrt.comp (continuous_const.add (continuous_norm.pow 2))).inv₀
    (fun p => (Real.sqrt_pos.2 (show 0 < 1 + ‖p‖ ^ 2 by positivity)).ne')).smul continuous_id

private lemma restrict_Ioo_inter_Icc {T c d : ℝ} (hsub : Icc c d ⊆ Icc 0 T) :
    (volume : Measure ℝ).restrict (Icc c d) = (volume : Measure ℝ).restrict (Ioo 0 T ∩ Icc c d) := by
  apply Measure.restrict_congr_set
  apply ae_eq_set.mpr
  refine ⟨measure_mono_null (fun t ht => ?_) (measure_union_null (measure_singleton 0) (measure_singleton T)),
    measure_mono_null (fun t ht => (ht.2 ht.1.2).elim) measure_empty⟩
  have ht0T := hsub ht.1
  rcases eq_or_lt_of_le ht0T.1 with rfl | h0
  · exact Or.inl rfl
  · rcases eq_or_lt_of_le ht0T.2 with rfl | hT
    · exact Or.inr rfl
    · exact (ht.2 ⟨⟨h0, hT⟩, ht.1⟩).elim

private lemma bounded_test_mass {a b T : ℝ} {ψ : ℝ → ℝ}
    (hab : a ≤ b) (hψ : Continuous ψ) (hψ1 : ∀ t, |ψ t| ≤ 1)
    (hout : ∀ t ∉ Icc a b, ψ t = 0) : (∫ t in Ioo (0:ℝ) T, |ψ t|) ≤ b - a := by
  have hs : tsupport ψ ⊆ Icc a b :=
    closure_minimal (fun t ht => by by_contra hn; exact ht (hout t hn)) isClosed_Icc
  have hc : HasCompactSupport ψ := isCompact_Icc.of_isClosed_subset (isClosed_tsupport ψ) hs
  have hi : Integrable ψ := hψ.integrable_of_hasCompactSupport hc
  have hone : Integrable ((Icc a b).indicator (fun _ : ℝ => (1:ℝ))) :=
    (integrableOn_const (measure_Icc_lt_top.ne)).integrable_indicator measurableSet_Icc
  calc (∫ t in Ioo (0:ℝ) T, |ψ t|)
    _ ≤ ∫ t : ℝ, |ψ t| := setIntegral_le_integral hi.norm (ae_of_all _ (fun _ => abs_nonneg _))
    _ ≤ ∫ t : ℝ, (Icc a b).indicator (fun _ : ℝ => (1:ℝ)) t := by
      apply integral_mono hi.norm hone
      intro t
      by_cases ht : t ∈ Icc a b
      · rw [indicator_of_mem ht]; exact hψ1 t
      · simp [indicator_of_notMem ht, hout t ht]
    _ = b - a := by rw [integral_indicator measurableSet_Icc, integral_const]; simp [hab]

private lemma direct_budget_le_wL {M A P w₀ I₀ L : ℝ}
    (hM : 1 ≤ M) (hA : 1 ≤ A) (hP : 1 ≤ P) (hL : 1 ≤ L)
    (hw₀ : w₀ ∈ Icc 1 P) (_hI₀ : 0 ≤ I₀) (hIP : I₀ ≤ (w₀ / P) ^ 2) :
    Real.sqrt w₀ * (P * Real.sqrt I₀ + (M + Real.sqrt A) * I₀ * P ^ 2 * L / w₀) ≤
      (1 + M + Real.sqrt A) * w₀ * Real.sqrt w₀ * L := by
  have hP0 : 0 < P := zero_lt_one.trans_le hP
  have hw0 : 0 < w₀ := zero_lt_one.trans_le hw₀.1
  have hsI : Real.sqrt I₀ ≤ w₀ / P := by
    rw [← Real.sqrt_sq (div_nonneg hw0.le hP0.le)]
    exact Real.sqrt_le_sqrt hIP
  have h1 : P * Real.sqrt I₀ ≤ w₀ * L := by
    calc P * Real.sqrt I₀ ≤ P * (w₀ / P) := mul_le_mul_of_nonneg_left hsI hP0.le
      _ = w₀ := mul_div_cancel₀ w₀ hP0.ne'
      _ ≤ w₀ * L := le_mul_of_one_le_right hw0.le hL
  have h2 : (M + Real.sqrt A) * I₀ * P ^ 2 * L / w₀ ≤ (M + Real.sqrt A) * w₀ * L := by
    have hIP2 : I₀ * P ^ 2 ≤ w₀ ^ 2 := by
      have hh := mul_le_mul_of_nonneg_right hIP (sq_nonneg P)
      rwa [div_pow, div_mul_cancel₀ _ (pow_ne_zero 2 hP0.ne')] at hh
    calc (M + Real.sqrt A) * I₀ * P ^ 2 * L / w₀
      _ = (M + Real.sqrt A) * L * ((I₀ * P ^ 2) / w₀) := by ring
      _ ≤ (M + Real.sqrt A) * L * (w₀ ^ 2 / w₀) :=
        mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hIP2 hw0.le) (by positivity)
      _ = (M + Real.sqrt A) * w₀ * L := by field_simp [hw0.ne']
  have hsum : P * Real.sqrt I₀ + (M + Real.sqrt A) * I₀ * P ^ 2 * L / w₀ ≤
      (1 + M + Real.sqrt A) * w₀ * L := by linarith
  calc Real.sqrt w₀ * (P * Real.sqrt I₀ + (M + Real.sqrt A) * I₀ * P ^ 2 * L / w₀)
    _ ≤ Real.sqrt w₀ * ((1 + M + Real.sqrt A) * w₀ * L) :=
      mul_le_mul_of_nonneg_left hsum (Real.sqrt_nonneg w₀)
    _ = (1 + M + Real.sqrt A) * w₀ * Real.sqrt w₀ * L := by ring

set_option maxHeartbeats 2000000 in
theorem main : H1 → H2 → H3 → H4 → OMA.R_wp_regularity_of_solutions_of_vlasov_maxwell_equations_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.H2 := by
  classical
  intro h1 h2 h3 h4 ι _ S d hd q v k f H D K hD
  let wc : ι → ℝ := fun j => S.charge j / S.ε₀
  let μ : Measure (Metric.sphere (0 : Vec) 1) := (volume : Measure Vec).toSphere
  let e := ENNReal.ofReal
  let Ur := fun (g : Density) (E B : Field) (Z : ℝ → Phase) t =>
    ∫ n, (∫ u in Ioo 0 t, ∫ p, let r := t - u; let y := (Z t).1 - r • n.1; let l := v (Z t).2
      let u' := v p; let m := n.1 - u'; let d₀ := 1 - ⟪n.1, u'⟫
      let b := fderiv ℝ v p (E (u, y) + cross u' (B (u, y)))
      let h := ((q p * d₀)⁻¹ ^ 2) • m + (r / d₀ ^ 2) • (⟪n.1, b⟫ • m - d₀ • b)
      g (u, y, p) • ((1 - ⟪n.1, l⟫) • h + ⟪l, h⟫ • n.1)) ∂μ
  have hf_sm : ∀ j, ContDiff ℝ ∞ (f j) := fun j =>
    contDiff_const.mul ((hd.1 j).1.comp (contDiff_fst.prodMk (contDiff_snd.const_smul (S.mass j * S.c))))
  have hf_cp : ∀ j, HasCompactSupport (f j) := by
    intro j
    let m := S.mass j * S.c
    have hm0 : m ≠ 0 := mul_ne_zero (S.mass_pos j).ne' S.c_pos.ne'
    refine HasCompactSupport.intro ((hd.1 j).2.1.image (continuous_fst.prodMk (continuous_snd.const_smul m⁻¹))) fun z hz => ?_
    have hnot : (z.1, m • z.2) ∉ tsupport (d.f₀ j) := fun hmem =>
      hz ⟨(z.1, m • z.2), hmem, Prod.ext rfl (inv_smul_smul₀ hm0 z.2)⟩
    change (S.mass j * S.c) ^ 3 * d.f₀ j (z.1, m • z.2) = 0
    rw [image_eq_zero_of_notMem_tsupport hnot, mul_zero]
  have hf_nn : ∀ j z, 0 ≤ f j z := fun j z =>
    mul_nonneg (pow_nonneg (mul_nonneg (S.mass_pos j).le S.c_pos.le) 3) ((hd.1 j).2.2 _)
  obtain ⟨C₁, hC₁, h1⟩ := h1 ι S d hd H
  choose C₂ hC₂ h2 using fun j : ι => h2 (f j) C₁ H (hf_sm j) (hf_cp j) (hf_nn j) hC₁
  choose C₄ hC₄ h4 using fun j : ι => h4 (f j) C₁ H D (hf_sm j) (hf_cp j) (hf_nn j) hC₁ hD
  let Cb : ℝ := C₁ + max 0 K
  have hCb : 0 ≤ Cb := add_nonneg hC₁ (le_max_left 0 K)
  let C : ℝ := 4 * Real.pi * Cb + ∑ j : ι, |wc j| * C₄ j
  have hC_nn : 0 ≤ C := add_nonneg (by positivity)
    (Finset.sum_nonneg fun j _ => mul_nonneg (abs_nonneg _) (hC₄ j))
  refine ⟨C, hC_nn, ?_⟩
  intro M A hM hA
  let C₀ : ℝ := C₁ + ∑ i' : ι, (|k i'| * C₁ + ∑ j : ι, |k i' * wc j / (4 * Real.pi)| * C₂ j)
  have hC₀_sum_nn : 0 ≤ ∑ i' : ι, (|k i'| * C₁ + ∑ j : ι, |k i' * wc j / (4 * Real.pi)| * C₂ j) :=
    Finset.sum_nonneg fun i' _ => add_nonneg (mul_nonneg (abs_nonneg _) hC₁)
      (Finset.sum_nonneg fun j _ => mul_nonneg (abs_nonneg _) (hC₂ j))
  have hC₀ : 0 ≤ C₀ := add_nonneg hC₁ hC₀_sum_nn
  have hC₁_le : C₁ ≤ C₀ := le_add_of_nonneg_right hC₀_sum_nn
  obtain ⟨C_osc, hC_osc, ev3⟩ := h3 ι f k wc H C₀ M A (fun j => ⟨hf_sm j, hf_cp j, hf_nn j⟩) hC₀ hM hA
  have ev4 := Filter.eventually_all.mpr (fun j : ι => h4 j M A C_osc hM hA hC_osc)
  filter_upwards [ev3, ev4] with P hp3 hp4
  intro hP hL s T G hT hTH J F h₀ hode sur tr hf hc he hi hm
    i z a b I w hz ha hb hab hI hI1 hlen hw hwp hip _V L cap band boot B U N
    ψ g hl hψ1 hout hψd hψT hg
  obtain ⟨lψ, hlψ⟩ := hl
  have hψ_cont : Continuous ψ := hlψ.continuous
  have hout0 : ∀ t ∉ Icc a b, ψ t = 0 := fun t ht => (hout t ht).1
  by_cases h_int : IntegrableOn (fun t => ψ t • (U t - g t)) (Ioo 0 T)
  · obtain ⟨henergy, hkirch⟩ := h1 s T G hT hTH h₀ hode sur tr hf hc he hi hm
    have hc_j : ∀ j : ι, ∃ K, IsCompact K ∧ ∀ t ∈ J, tsupport (fun z => s.f j (t, z)) ⊆ K :=
      fun j => let ⟨K, hK, hKc⟩ := hc; ⟨K, hK, hKc j⟩
    obtain ⟨hE_inf, _⟩ := he s.E (by simp)
    obtain ⟨hB_inf, _⟩ := he s.B (by simp)
    have hf_slab : ∀ j, ContDiffOn ℝ ∞ (s.f j) (J ×ˢ univ) := fun j => (hf j).mono fun _ hp => hp.1
    have hE_slab : ContDiffOn ℝ ∞ s.E (J ×ˢ univ) := hE_inf.mono fun _ hp => hp.1
    have hB_slab : ContDiffOn ℝ ∞ s.B (J ×ˢ univ) := hB_inf.mono fun _ hp => hp.1
    have hEB_sm : ContDiffOn ℝ ∞ (fun x => (s.E x, s.B x)) (J ×ˢ univ) := hE_slab.prodMk hB_slab
    have hcap_all : ∀ j : ι, ∀ t ∈ J, ∀ y : Phase, s.f j (t, y) ≠ 0 → 1024 * q y.2 ≤ P := by
      intro j t ht y hy
      obtain ⟨y₀, rfl⟩ := sur j t ht y
      exact cap j y₀ (by rwa [← tr j y₀ t ht]) t ht
    have hflow_j : ∀ j : ι, ∀ y : Phase,
        G j y 0 = y ∧ ∀ t ∈ J, s.f j (t, G j y t) = f j y ∧
          HasDerivWithinAt (G j y) (v (G j y t).2,
            (k j • s.E) (t, (G j y t).1) + cross (v (G j y t).2) ((k j • s.B) (t, (G j y t).1))) J t := by
      intro j y
      refine ⟨h₀ j y, fun t ht => ⟨tr j y t ht, ?_⟩⟩
      have ho := hode j y t ht
      rwa [show k j • F t (G j y t) = (k j • s.E) (t, (G j y t).1) + cross (v (G j y t).2) ((k j • s.B) (t, (G j y t).1))
        by dsimp [F]; rw [smul_add, cross_smul_right_local]] at ho
    have hEB_j : ∀ j : ι, ContDiffOn ℝ ∞ (fun x => ((k j • s.E) x, (k j • s.B) x)) (J ×ˢ univ) :=
      fun j => (hE_slab.const_smul (k j)).prodMk (hB_slab.const_smul (k j))
    have hib_j : ∀ j : ι, ∀ y ∈ tsupport (f j), ∀ (n : ℕ) c d,
        Icc c d ⊆ J → c ≤ d → (∀ t ∈ Icc c d, q ((Prod.snd ∘ G j y) t) ∈ Icc (2 ^ n / 8) (8 * 2 ^ n)) →
          ‖(Prod.snd ∘ G j y) d - (Prod.snd ∘ G j y) c‖ ≤ M * P * Real.sqrt (d - c) + A * (d - c) * (P ^ 2 * L / 2 ^ n) := by
      intro j y hy n c d hcd_J hcd hbd
      have hc0 : 0 ≤ c := (hcd_J (left_mem_Icc.mpr hcd)).1
      have hdT : d ≤ T := (hcd_J (right_mem_Icc.mpr hcd)).2
      exact boot j y hy n c d hc0 hcd hdT hbd
    have hG_cont : ∀ i' z', ContinuousOn (G i' z') J :=
      fun i' z' t ht => (hode i' z' t ht).continuousWithinAt
    have hG_pos : ∀ i' z', ∀ t ∈ J, HasDerivWithinAt (fun r => (G i' z' r).1) (v (G i' z' t).2) J t :=
      fun i' z' t ht => (hode i' z' t ht).fst
    have h2_inst := fun (j : ι) (Z : ℝ → Phase) (hZc : ContinuousOn Z J)
        (hZp : ∀ t ∈ J, HasDerivWithinAt (fun r => (Z r).1) (v (Z t).2) J t) =>
      h2 j M A P hM hA hP hL (s.f j) (k j • s.E) (k j • s.B) T (G j) Z hT hTH
        (hflow_j j) (hf_slab j) (hEB_j j) (sur j) (hc_j j)
        (fun t ht => ⟨(henergy j t ht).1, (henergy j t ht).2.1, fun x =>
          (setLIntegral_mono' measurableSet_Icc fun _ _ => lintegral_mono fun _ => le_self_add).trans ((henergy j t ht).2.2 x)⟩)
        hZc hZp
    have hL1_all : ∀ i' z', z' ∈ tsupport (f i') → ∀ c d w₀,
        Icc c d ⊆ J → c ≤ d → w₀ ∈ Icc 1 P → d - c ≤ (w₀ / P) ^ 2 →
          (∀ t ∈ Icc c d, q (G i' z' t).2 ∈ Icc (w₀ / 8) (8 * w₀)) →
            (∫⁻ t in Icc c d, e ‖k i' • F t (G i' z' t)‖) ≤
              e (C₀ * (1 + M + Real.sqrt A) * w₀ * Real.sqrt w₀ * L) := by
      intro i' z' hz' c d w₀ hcd_J hcd hw₀ hdc_len hbd_w₀
      rcases eq_or_lt_of_le hcd with rfl | hcd_lt
      · have hvol : (volume : Measure ℝ).restrict (Icc c c) = 0 := by
          rw [Measure.restrict_eq_zero, Icc_self, Real.volume_singleton]
        rw [hvol, lintegral_zero_measure]; exact bot_le
      · let I₀ := d - c
        have hI₀_pos : 0 < I₀ := sub_pos.mpr hcd_lt
        have hI₀_le1 : I₀ ≤ 1 := by
          have hwP_div : w₀ / P ≤ 1 := (div_le_one (zero_lt_one.trans_le hP)).mpr hw₀.2
          exact hdc_len.trans (by nlinarith [div_nonneg (zero_le_one.trans hw₀.1) (zero_le_one.trans hP)])
        have hI₀_mem : I₀ ∈ Ioc 0 (min 1 ((w₀ / P) ^ 2)) := ⟨hI₀_pos, le_min hI₀_le1 hdc_len⟩
        obtain ⟨Ub', hUb'⟩ := hkirch i' z'
        let Ur_fn := fun j => Ur (s.f j) (k j • s.E) (k j • s.B) (G i' z')
        have hUr_i (j : ι) : IntegrableOn (Ur_fn j) (Ioo 0 T) :=
          (h2_inst j (G i' z') (hG_cont i' z') (hG_pos i' z')).1
        have hUr_b (j : ι) : (∫⁻ t in Icc c d, e ‖Ur_fn j t‖) ≤
            e (C₂ j * Real.sqrt w₀ * (P * Real.sqrt I₀ + (M + Real.sqrt A) * I₀ * P ^ 2 * L / w₀)) :=
          (h2_inst j (G i' z') (hG_cont i' z') (hG_pos i' z')).2 c d I₀ w₀ hcd_J hcd hI₀_mem le_rfl hw₀
            (hcap_all j) hbd_w₀ (hib_j i' z' hz') (hib_j j)
        let S_sub := Ioo 0 T ∩ Icc c d
        have hae_j (j : ι) : AEMeasurable (fun t => e ‖Ur_fn j t‖) (volume.restrict S_sub) :=
          ENNReal.measurable_ofReal.comp_aemeasurable
            (((hUr_i j).mono_set (inter_subset_left : S_sub ⊆ Ioo 0 T)).aestronglyMeasurable.norm.aemeasurable)
        have hpt : ∀ t ∈ S_sub, e ‖k i' • F t (G i' z' t)‖ ≤
            e (|k i'| * C₁) + ∑ j : ι, e |k i' * wc j / (4 * Real.pi)| * e ‖Ur_fn j t‖ := by
          intro t ht
          obtain ⟨hUb_n, hF_eq⟩ := hUb' t ht.1
          have hF_eq' : F t (G i' z' t) = Ub' t + (4 * Real.pi)⁻¹ • ∑ j : ι, wc j • Ur_fn j t := hF_eq
          have hrew : k i' • F t (G i' z' t) =
              k i' • Ub' t + ∑ j : ι, (k i' * wc j / (4 * Real.pi)) • Ur_fn j t := by
            rw [hF_eq', smul_add, smul_smul, Finset.smul_sum]
            congr 1; refine Finset.sum_congr rfl fun j _ => ?_
            rw [smul_smul]; congr 1; ring
          have hn1 : ‖k i' • F t (G i' z' t)‖ ≤
              |k i'| * C₁ + ∑ j : ι, |k i' * wc j / (4 * Real.pi)| * ‖Ur_fn j t‖ := by
            rw [hrew]
            refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
            · rw [norm_smul, Real.norm_eq_abs]
              exact mul_le_mul_of_nonneg_left hUb_n (abs_nonneg _)
            · refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ => ?_)
              rw [norm_smul, Real.norm_eq_abs]
          refine (ENNReal.ofReal_le_ofReal hn1).trans_eq ?_
          dsimp only [e]
          rw [ENNReal.ofReal_add (mul_nonneg (abs_nonneg _) hC₁)
                (Finset.sum_nonneg fun _ _ => mul_nonneg (abs_nonneg _) (norm_nonneg _)),
              ENNReal.ofReal_sum_of_nonneg (fun _ _ => mul_nonneg (abs_nonneg _) (norm_nonneg _))]
          congr 1; refine Finset.sum_congr rfl fun j _ => ?_
          exact ENNReal.ofReal_mul (abs_nonneg _)
        rw [restrict_Ioo_inter_Icc hcd_J]
        have hlin : (∫⁻ t in S_sub, e ‖k i' • F t (G i' z' t)‖) ≤
            (∫⁻ _ in Icc c d, e (|k i'| * C₁)) +
              ∑ j : ι, e |k i' * wc j / (4 * Real.pi)| * ∫⁻ t in Icc c d, e ‖Ur_fn j t‖ := by
          calc (∫⁻ t in S_sub, e ‖k i' • F t (G i' z' t)‖)
            _ ≤ ∫⁻ t in S_sub, (e (|k i'| * C₁) + ∑ j : ι, e |k i' * wc j / (4 * Real.pi)| * e ‖Ur_fn j t‖) :=
              setLIntegral_mono' (measurableSet_Ioo.inter measurableSet_Icc) hpt
            _ = (∫⁻ _ in S_sub, e (|k i'| * C₁)) +
                ∑ j : ι, e |k i' * wc j / (4 * Real.pi)| * ∫⁻ t in S_sub, e ‖Ur_fn j t‖ := by
              rw [lintegral_add_left measurable_const,
                lintegral_finsetSum' _ (fun j _ => (hae_j j).const_mul _)]
              congr 1; refine Finset.sum_congr rfl fun j _ => ?_
              exact lintegral_const_mul'' _ (hae_j j)
            _ = _ := by
              dsimp only [S_sub]
              simp_rw [← restrict_Ioo_inter_Icc hcd_J]
        refine hlin.trans ?_
        have hconst_int : (∫⁻ _ in Icc c d, e (|k i'| * C₁)) = e (|k i'| * C₁ * I₀) := by
          dsimp only [e, I₀]
          rw [setLIntegral_const, Real.volume_Icc, ← ENNReal.ofReal_mul (mul_nonneg (abs_nonneg _) hC₁)]
        rw [hconst_int]
        let W₀ := P * Real.sqrt I₀ + (M + Real.sqrt A) * I₀ * P ^ 2 * L / w₀
        have hP0 : 0 ≤ P := zero_le_one.trans hP
        have hM0 : 0 ≤ M := zero_le_one.trans hM
        have hL0 : 0 ≤ L := zero_le_one.trans hL
        have hw0 : 0 ≤ w₀ := zero_le_one.trans hw₀.1
        have hI0 : 0 ≤ I₀ := hI₀_pos.le
        have hW₀_nn : 0 ≤ W₀ := by dsimp [W₀]; positivity
        have hsum_b : (∑ j : ι, e |k i' * wc j / (4 * Real.pi)| * ∫⁻ t in Icc c d, e ‖Ur_fn j t‖) ≤
            e ((∑ j : ι, |k i' * wc j / (4 * Real.pi)| * C₂ j) * (Real.sqrt w₀ * W₀)) := by
          calc _ ≤ ∑ j : ι, e |k i' * wc j / (4 * Real.pi)| * e (C₂ j * Real.sqrt w₀ * W₀) :=
                Finset.sum_le_sum fun j _ => mul_le_mul' le_rfl (hUr_b j)
            _ = ∑ j : ι, ENNReal.ofReal ((|k i' * wc j / (4 * Real.pi)| * C₂ j) * (Real.sqrt w₀ * W₀)) := by
                refine Finset.sum_congr rfl fun j _ => ?_
                dsimp only [e]
                rw [← ENNReal.ofReal_mul (abs_nonneg _)]; congr 1; ring
            _ = _ := by
                dsimp only [e]
                rw [Finset.sum_mul, ENNReal.ofReal_sum_of_nonneg fun j _ =>
                  mul_nonneg (mul_nonneg (abs_nonneg _) (hC₂ j)) (mul_nonneg (Real.sqrt_nonneg _) hW₀_nn)]
        refine (add_le_add le_rfl hsum_b).trans ?_
        dsimp only [e]
        rw [← ENNReal.ofReal_add (by positivity)
          (mul_nonneg (Finset.sum_nonneg fun j _ => mul_nonneg (abs_nonneg _) (hC₂ j))
            (mul_nonneg (Real.sqrt_nonneg _) hW₀_nn))]
        apply ENNReal.ofReal_le_ofReal
        have hW_le := direct_budget_le_wL hM hA hP hL hw₀ hI₀_pos.le hdc_len
        have h1_le : 1 ≤ (1 + M + Real.sqrt A) * w₀ * Real.sqrt w₀ * L := by
          have hs1 : 1 ≤ Real.sqrt w₀ := Real.one_le_sqrt.mpr hw₀.1
          have hM1 : 1 ≤ 1 + M + Real.sqrt A := by linarith [Real.sqrt_nonneg A]
          exact one_le_mul_of_one_le_of_one_le
            (one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le hM1 hw₀.1) hs1) hL
        have hI_le : I₀ ≤ (1 + M + Real.sqrt A) * w₀ * Real.sqrt w₀ * L := hI₀_le1.trans h1_le
        have hi'_le : |k i'| * C₁ + ∑ j : ι, |k i' * wc j / (4 * Real.pi)| * C₂ j ≤ C₀ := by
          dsimp [C₀]
          exact (Finset.single_le_sum
            (f := fun m : ι => |k m| * C₁ + ∑ j : ι, |k m * wc j / (4 * Real.pi)| * C₂ j)
            (fun m _ => add_nonneg (mul_nonneg (abs_nonneg _) hC₁)
              (Finset.sum_nonneg fun j _ => mul_nonneg (abs_nonneg _) (hC₂ j)))
            (Finset.mem_univ i')).trans (le_add_of_nonneg_left hC₁)
        have hA1 := mul_le_mul_of_nonneg_left hI_le (mul_nonneg (abs_nonneg (k i')) hC₁)
        have hA2 := mul_le_mul_of_nonneg_left hW_le
          (Finset.sum_nonneg (s := Finset.univ) fun j _ =>
            mul_nonneg (abs_nonneg (k i' * wc j / (4 * Real.pi))) (hC₂ j))
        have hA3 := mul_le_mul_of_nonneg_right hi'_le
          (show 0 ≤ (1 + M + Real.sqrt A) * w₀ * Real.sqrt w₀ * L by positivity)
        linarith
    have hp3_res := hp3 s.f s.E s.B T G ⟨hT, hTH⟩ hEB_sm
      (fun j => ⟨hf_slab j, hc_j j,
        (fun z' => ⟨h₀ j z', fun t ht => ⟨tr j z' t ht, hode j z' t ht⟩⟩),
        fun t ht => ⟨sur j t ht, hcap_all j t ht, (henergy j t ht).1.trans (ENNReal.ofReal_le_ofReal hC₁_le),
          (henergy j t ht).2.1.trans (ENNReal.ofReal_le_ofReal (by linarith)),
          fun x => ((henergy j t ht).2.2 x).trans (ENNReal.ofReal_le_ofReal (by linarith))⟩⟩)
      (fun i' z' hz' => ⟨let ⟨Ub', hUb'⟩ := hkirch i' z'
        ⟨Ub', fun t ht => ⟨(hUb' t ht).1.trans hC₁_le, (hUb' t ht).2⟩⟩,
        (fun c d w₀ hqb hw₀ hdc => hL1_all i' z' hz' c d w₀ hqb.1 hqb.2.1 hw₀ hdc hqb.2.2),
        fun n c d hqb => hib_j i' z' hz' n c d hqb.1 hqb.2.1 hqb.2.2⟩)
    let Kz : ℝ → Vec := fun t => k i • U t
    have hU_cont : ContinuousOn U J := by
      have hz_c : ContinuousOn (fun t => (t, (G i z t).1)) J :=
        continuousOn_id.prodMk (hG_cont i z).fst
      have hEc := hE_slab.continuousOn.comp hz_c (fun t ht => ⟨ht, mem_univ _⟩)
      have hBc := hB_slab.continuousOn.comp hz_c (fun t ht => ⟨ht, mem_univ _⟩)
      exact hEc.add (continuousCross_local.comp_continuousOn
        ((continuousV_local.comp_continuousOn (hG_cont i z).snd).prodMk hBc))
    have hKz_cont : ContinuousOn Kz J := hU_cont.const_smul (k i)
    have hab_J : Icc a b ⊆ J := Icc_subset_Icc ha hb
    have hres_j : ∀ j : ι,
        e ‖∫ t in Ioo 0 T, ψ t • Ur (s.f j) (k j • s.E) (k j • s.B) (G i z) t‖ ≤
          e (C₄ j * B) + e (C₄ j * w ^ (-1 / 2 : ℝ)) * N := by
      intro j
      exact hp4 j (s.f j) (k j • s.E) (k j • s.B) T (G j) (G i z) Kz ⟨hT, hTH⟩
        (fun y => ⟨h₀ j y, tr j y, fun t ht => ((hflow_j j y).2 t ht).2⟩) (hf_slab j) (hEB_j j) (hc_j j)
        (fun t ht => ⟨sur j t ht, hcap_all j t ht, henergy j t ht⟩)
        hKz_cont (fun t ht => hode i z t ht) (hp3_res i z hz).1
        (fun n c d hcd_J hcd hbd => ⟨hib_j i z hz n c d hcd_J hcd hbd,
          fun δ hdc hw₀1 hw₀2 hδ1 hδ2 => (hp3_res i z hz).2 n c d δ ⟨hcd_J, hcd, hbd⟩ hdc hw₀1 hw₀2 hδ1 hδ2⟩)
        (fun y hy n c d hcd_J hcd hbd => ⟨hib_j j y hy n c d hcd_J hcd hbd,
          fun δ hdc hw₀1 hw₀2 hδ1 hδ2 => (hp3_res j y hy).2 n c d δ ⟨hcd_J, hcd, hbd⟩ hdc hw₀1 hw₀2 hδ1 hδ2⟩)
        a b I w hab_J hab ⟨hI, le_min hI1 hip⟩ hlen ⟨hw, hwp⟩ band
        ψ lψ hlψ hψ1 hout0 hψd hψT
    obtain ⟨Ub, hUb⟩ := hkirch i z
    let Ur_i := fun j => Ur (s.f j) (k j • s.E) (k j • s.B) (G i z)
    have hψUr_int (j : ι) : Integrable (fun t => ψ t • Ur_i j t) (volume.restrict (Ioo 0 T)) := by
      have hi_u : Integrable (Ur_i j) (volume.restrict (Ioo 0 T)) :=
        (h2_inst j (G i z) (hG_cont i z) (hG_pos i z)).1
      exact hi_u.smul_of_top_right
        (memLp_top_of_bound hψ_cont.aestronglyMeasurable 1 (ae_of_all _ fun t => by simpa using hψ1 t))
    have hsum_int : Integrable (fun t => (4 * Real.pi)⁻¹ • ∑ j : ι, wc j • (ψ t • Ur_i j t)) (volume.restrict (Ioo 0 T)) :=
      Integrable.smul (4 * Real.pi)⁻¹ (integrable_finsetSum _ fun j _ => Integrable.smul (wc j) (hψUr_int j))
    have hUbg_eq : ∀ t ∈ Ioo 0 T,
        ψ t • (Ub t - g t) = ψ t • (U t - g t) - (4 * Real.pi)⁻¹ • ∑ j : ι, wc j • (ψ t • Ur_i j t) := by
      intro t ht
      have hU_eq : U t = Ub t + (4 * Real.pi)⁻¹ • ∑ j : ι, wc j • Ur_i j t := (hUb t ht).2
      rw [hU_eq, add_sub_right_comm, smul_add, smul_comm (ψ t) (4 * Real.pi)⁻¹, Finset.smul_sum]
      simp_rw [smul_comm (ψ t) (wc _)]
      exact (add_sub_cancel_right _ _).symm
    have hint_decomp : (∫ t in Ioo 0 T, ψ t • (U t - g t)) =
        (∫ t in Ioo 0 T, ψ t • (Ub t - g t)) +
          (4 * Real.pi)⁻¹ • ∑ j : ι, wc j • ∫ t in Ioo 0 T, ψ t • Ur_i j t := by
      have hsub_eq : (∫ t in Ioo 0 T, ψ t • (Ub t - g t)) =
          (∫ t in Ioo 0 T, ψ t • (U t - g t)) -
            ∫ t in Ioo 0 T, (4 * Real.pi)⁻¹ • ∑ j : ι, wc j • (ψ t • Ur_i j t) := by
        rw [← integral_sub h_int hsum_int]
        exact setIntegral_congr_fun measurableSet_Ioo hUbg_eq
      have hsum_pull : (∫ t in Ioo 0 T, (4 * Real.pi)⁻¹ • ∑ j : ι, wc j • (ψ t • Ur_i j t)) =
          (4 * Real.pi)⁻¹ • ∑ j : ι, wc j • ∫ t in Ioo 0 T, ψ t • Ur_i j t := by
        have hj_int (j : ι) : Integrable (fun t => wc j • (ψ t • Ur_i j t)) (volume.restrict (Ioo 0 T)) :=
          Integrable.smul (wc j) (hψUr_int j)
        rw [integral_smul, integral_finsetSum Finset.univ (fun j _ => hj_int j)]
        congr 1; refine Finset.sum_congr rfl fun j _ => integral_smul (wc j) _
      rw [hsum_pull] at hsub_eq
      exact eq_add_of_sub_eq hsub_eq.symm
    have hIB : I ≤ B := by
      have hi_sq : I ≤ Real.sqrt I := by nlinarith [Real.sq_sqrt hI.le, Real.sqrt_nonneg I]
      exact hi_sq.trans ((le_mul_of_one_le_left (Real.sqrt_nonneg I) hP).trans
        (le_add_of_nonneg_right (by dsimp [B, L]; positivity)))
    have hB_nn : 0 ≤ B := hI.le.trans hIB
    have hUbg_norm : ‖∫ t in Ioo 0 T, ψ t • (Ub t - g t)‖ ≤ Cb * B := by
      have hdom : IntegrableOn (fun t => Cb * |ψ t|) (Ioo 0 T) := by
        have hs : tsupport ψ ⊆ Icc a b :=
          closure_minimal (fun t ht => by by_contra hn; exact ht (hout0 t hn)) isClosed_Icc
        exact ((hψ_cont.integrable_of_hasCompactSupport
          (isCompact_Icc.of_isClosed_subset (isClosed_tsupport ψ) hs)).norm.const_mul Cb).integrableOn
      have h1 : ‖∫ t in Ioo 0 T, ψ t • (Ub t - g t)‖ ≤ ∫ t in Ioo 0 T, Cb * |ψ t| := by
        refine norm_integral_le_of_norm_le hdom ?_
        filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
        rw [norm_smul, Real.norm_eq_abs, mul_comm Cb]
        refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
        exact (norm_sub_le _ _).trans (add_le_add (hUb t ht).1 ((hg t ht).trans (le_max_right 0 K)))
      rw [integral_const_mul] at h1
      exact h1.trans (mul_le_mul_of_nonneg_left ((bounded_test_mass hab hψ_cont hψ1 hout0).trans (hlen.trans hIB)) hCb)
    have hpi_pos : 0 < 4 * Real.pi := by positivity
    have hnorm_tot : e ‖∫ t in Ioo 0 T, ψ t • (U t - g t)‖ ≤
        e (4 * Real.pi)⁻¹ * (e (4 * Real.pi * Cb * B) +
          ∑ j : ι, e |wc j| * e ‖∫ t in Ioo 0 T, ψ t • Ur_i j t‖) := by
      rw [hint_decomp]
      have hn : ‖(∫ t in Ioo 0 T, ψ t • (Ub t - g t)) +
            (4 * Real.pi)⁻¹ • ∑ j : ι, wc j • ∫ t in Ioo 0 T, ψ t • Ur_i j t‖ ≤
          (4 * Real.pi)⁻¹ * (4 * Real.pi * Cb * B +
            ∑ j : ι, |wc j| * ‖∫ t in Ioo 0 T, ψ t • Ur_i j t‖) := by
        calc _ ≤ ‖∫ t in Ioo 0 T, ψ t • (Ub t - g t)‖ +
              ‖(4 * Real.pi)⁻¹ • ∑ j : ι, wc j • ∫ t in Ioo 0 T, ψ t • Ur_i j t‖ := norm_add_le _ _
          _ ≤ Cb * B + (4 * Real.pi)⁻¹ * ∑ j : ι, |wc j| * ‖∫ t in Ioo 0 T, ψ t • Ur_i j t‖ := by
            refine add_le_add hUbg_norm ?_
            rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hpi_pos.le)]
            refine mul_le_mul_of_nonneg_left ((norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ => ?_))
              (inv_nonneg.mpr hpi_pos.le)
            rw [norm_smul, Real.norm_eq_abs]
          _ = _ := by field_simp [hpi_pos.ne']
      refine (ENNReal.ofReal_le_ofReal hn).trans_eq ?_
      dsimp only [e]
      rw [ENNReal.ofReal_mul (inv_nonneg.mpr hpi_pos.le),
        ENNReal.ofReal_add (by positivity) (Finset.sum_nonneg fun _ _ => mul_nonneg (abs_nonneg _) (norm_nonneg _)),
        ENNReal.ofReal_sum_of_nonneg (fun _ _ => mul_nonneg (abs_nonneg _) (norm_nonneg _))]
      congr 1; congr 1; refine Finset.sum_congr rfl fun j _ => ENNReal.ofReal_mul (abs_nonneg _)
    refine hnorm_tot.trans (mul_le_mul' le_rfl ?_)
    have hsum_res : (∑ j : ι, e |wc j| * e ‖∫ t in Ioo 0 T, ψ t • Ur_i j t‖) ≤
        e ((∑ j : ι, |wc j| * C₄ j) * B) + e ((∑ j : ι, |wc j| * C₄ j) * w ^ (-1 / 2 : ℝ)) * N := by
      have hw_rpow : 0 ≤ w ^ (-1 / 2 : ℝ) := Real.rpow_nonneg (zero_le_one.trans hw) _
      calc _ ≤ ∑ j : ι, e |wc j| * (e (C₄ j * B) + e (C₄ j * w ^ (-1 / 2 : ℝ)) * N) :=
            Finset.sum_le_sum fun j _ => mul_le_mul' le_rfl (hres_j j)
        _ = (∑ j : ι, e |wc j| * e (C₄ j * B)) +
            (∑ j : ι, (e |wc j| * e (C₄ j * w ^ (-1 / 2 : ℝ)))) * N := by
            simp_rw [mul_add, ← mul_assoc, Finset.sum_add_distrib, ← Finset.sum_mul]
        _ = _ := by
            dsimp only [e]
            congr 1
            · rw [Finset.sum_mul, ENNReal.ofReal_sum_of_nonneg
                (fun j _ => mul_nonneg (mul_nonneg (abs_nonneg _) (hC₄ j)) hB_nn)]
              refine Finset.sum_congr rfl fun j _ => ?_
              rw [← ENNReal.ofReal_mul (abs_nonneg _)]; congr 1; ring
            · congr 1
              rw [Finset.sum_mul, ENNReal.ofReal_sum_of_nonneg
                (fun j _ => mul_nonneg (mul_nonneg (abs_nonneg _) (hC₄ j)) hw_rpow)]
              refine Finset.sum_congr rfl fun j _ => ?_
              rw [← ENNReal.ofReal_mul (abs_nonneg _)]; congr 1; ring
    refine (add_le_add le_rfl hsum_res).trans ?_
    rw [← add_assoc]
    dsimp only [e, C]
    rw [← ENNReal.ofReal_add (by positivity)
      (mul_nonneg (Finset.sum_nonneg fun j _ => mul_nonneg (abs_nonneg _) (hC₄ j)) hB_nn)]
    refine add_le_add (le_of_eq (by congr 1; ring)) (mul_le_mul' (ENNReal.ofReal_le_ofReal ?_) le_rfl)
    exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_left (by positivity))
      (Real.rpow_nonneg (zero_le_one.trans hw) _)
  · rw [integral_undef h_int, norm_zero, ENNReal.ofReal_zero]
    exact bot_le
end
end OMA.R_wp_regularity_of_solutions_of_vlasov_maxwell_equations_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1
