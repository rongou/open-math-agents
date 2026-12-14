import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1_H3_R1_H2_R1_H2_R1

/-! Bound the product over repeated primes in the binary branch of #81219.
The selection of nineteen forced primes and the order argument are due to
JacksonAHannan. The elliptic source certifies the 266-digit factor using
35 explicit curves. Each scalar multiplication is checked in the kernel.
The congruence and residue-set proof uses the elementary curve-point bound. -/

/-
The affine arithmetic and its field-reduction proof include modifications to
HexECPP by Kim Morrison, copyright (c) 2026 Lean FRO, LLC.
Source revisions: leanprover/hex-ecpp c3127662195cab3c24c729c4bd5f0e8324835c79
and leanprover/hex-ecpp-theory 2911ff9bb39ce993181c03d4c035279744d700bf.
Local changes adapt the arithmetic lemmas to the pinned Lean version,
supply a compact simultaneous-inversion replay, and use the elementary
cardinality bound. Both upstream files are provided under Apache 2.0.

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
      except as required for describing the origin of the Work and
      reproducing the content of the NOTICE file.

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
      the Work or Derivative Works thereof, You may accept and charge a
      fee for acceptance of support, warranty, indemnity, or other liability
      obligations and/or rights consistent with this License. However, in
      accepting such obligations, You may act only on Your own behalf
      and on Your sole responsibility, not on behalf of any other Contributor,
      and only if You agree to indemnify, defend, and hold each Contributor
      harmless for any liability incurred by, or claims asserted against,
      such Contributor by reason of your accepting any such warranty or
      additional liability.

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
   WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or
   implied. See the License for the specific language governing permissions and
   limitations under the License.

-/



/- The 19 forced repeated prime divisors in the exceptional binary branch of Erdős 1052.
JacksonAHannan identified the factors, the two substitute primes, and the product exclusion.
The modular residues, primality certificates, disjointness, and rational bound are checked below. -/

/- Pratt certificates for the prime factors and the two alternate suppliers in JacksonAHannan’s group count. -/
namespace OMA.Quadratic19
open Finset
namespace Pratt
def modPow (m a : Nat) : Nat → Nat → Nat
  | 0, _ => 1 % m
  | fuel+1, e =>
    if e=0 then 1 % m else
      let r := modPow m a fuel (e/2)
      (r*r*(a^(e%2))) % m
theorem modPow_lt (m a fuel e : Nat) (hm : 0 < m) :
    modPow m a fuel e < m := by
  cases fuel with
  | zero => exact Nat.mod_lt _ hm
  | succ fuel =>
    simp only [modPow]
    split <;> exact Nat.mod_lt _ hm
theorem modPow_modEq (m a fuel e : Nat) (he : e < 2^fuel) :
    modPow m a fuel e ≡ a^e [MOD m] := by
  induction fuel generalizing e with
  | zero =>
    have he0 : e=0 := by simpa using he
    simp [he0,modPow,Nat.ModEq]
  | succ fuel ih =>
    by_cases he0 : e=0
    · simp [he0,modPow,Nat.ModEq]
    · have hh : e/2 < 2^fuel := by rw [pow_succ] at he; omega
      let r := modPow m a fuel (e/2)
      have hr : r ≡ a^(e/2) [MOD m] := ih (e/2) hh
      simp only [modPow,if_neg he0]
      change (r*r*a^(e%2))%m ≡ a^e [MOD m]
      calc
        (r*r*a^(e%2))%m ≡ r*r*a^(e%2) [MOD m] := by simp [Nat.ModEq]
        _ ≡ a^(e/2)*a^(e/2)*a^(e%2) [MOD m] :=
          (hr.mul hr).mul (Nat.ModEq.refl _)
        _ ≡ a^e [MOD m] := by
          rw [← pow_add,← pow_add]
          have heq : e/2+e/2+e%2=e := by omega
          rw [heq]
theorem modPow_correct (m a fuel e : Nat) (hm : 0 < m) (he : e < 2^fuel) :
    modPow m a fuel e = a^e % m := by
  have h := modPow_modEq m a fuel e he
  change modPow m a fuel e % m = a^e % m at h
  rwa [Nat.mod_eq_of_lt (modPow_lt m a fuel e hm)] at h






theorem certify (n g bits : ℕ) (fs : List ℕ) (hn : 1<n)
    (power : n-1 < 2^bits) (decomp : fs.prod = n-1)
    (primes : ∀ p ∈ fs, Nat.Prime p)
    (check : modPow n g bits (n-1) = 1 ∧
      fs.all (fun p => !(modPow n g bits ((n-1)/p) == 1)) = true) : n.Prime := by
  have translate (e : ℕ) (he : e < 2^bits) :
      (g : ZMod n)^e = 1 ↔ modPow n g bits e = 1 := by
    rw [modPow_correct _ _ _ _ (by omega) he]
    simpa only [Nat.cast_pow, Nat.cast_one, Nat.mod_eq_of_lt hn] using
      (ZMod.natCast_eq_natCast_iff' (g^e) 1 n)
  apply lucas_primality n (g : ZMod n) ((translate (n-1) power).mpr check.1)
  intro p hp hd
  rw [←decomp] at hd
  obtain ⟨q,hq,d⟩ := (Prime.dvd_prod_iff hp.prime).mp hd
  have eq := (Nat.prime_dvd_prime_iff_eq hp (primes q hq)).mp d
  subst q
  have test := List.all_eq_true.mp check.2 p hq
  have notone : modPow n g bits ((n-1)/p) ≠ 1 := by simpa using test
  exact fun h => notone ((translate _ (lt_of_le_of_lt (Nat.div_le_self _ _) power)).mp h)



end Pratt

private theorem cert0 : Nat.Prime 2 := by norm_num

theorem prSmall3 : Nat.Prime 3 := by norm_num

theorem prSmall5 : Nat.Prime 5 := by norm_num

theorem prSmall7 : Nat.Prime 7 := by norm_num

theorem prSmall11 : Nat.Prime 11 := by norm_num

private theorem cert5 : Nat.Prime 13 := by norm_num

theorem prSmall17 : Nat.Prime 17 := by norm_num

private theorem cert7 : Nat.Prime 19 := by norm_num

theorem prSmall23 : Nat.Prime 23 := by norm_num

private theorem cert9 : Nat.Prime 29 := by norm_num

theorem prSmall31 : Nat.Prime 31 := by norm_num

private theorem cert11 : Nat.Prime 37 := by norm_num

private theorem cert12 : Nat.Prime 41 := by norm_num

private theorem cert13 : Nat.Prime 43 := by norm_num

private theorem cert14 : Nat.Prime 47 := by norm_num

theorem prSmall53 : Nat.Prime 53 := by norm_num

private theorem cert16 : Nat.Prime 59 := by norm_num

theorem prSmall61 : Nat.Prime 61 := by norm_num

private theorem cert18 : Nat.Prime 67 := by norm_num

private theorem cert19 : Nat.Prime 71 := by norm_num

private theorem cert20 : Nat.Prime 73 := by norm_num

private theorem cert21 : Nat.Prime 79 := by norm_num

private theorem cert22 : Nat.Prime 83 := by norm_num

private theorem cert23 : Nat.Prime 101 := by norm_num

private theorem cert24 : Nat.Prime 103 := by norm_num

private theorem cert25 : Nat.Prime 107 := by norm_num

private theorem cert26 : Nat.Prime 113 := by norm_num

private theorem cert27 : Nat.Prime 137 := by norm_num

private theorem cert28 : Nat.Prime 149 := by norm_num

private theorem cert29 : Nat.Prime 163 := by norm_num

private theorem cert30 : Nat.Prime 191 := by norm_num

private theorem cert31 : Nat.Prime 193 := by norm_num

theorem prSmall223 : Nat.Prime 223 := by norm_num

private theorem cert33 : Nat.Prime 227 := by norm_num

private theorem cert34 : Nat.Prime 229 := by norm_num

private theorem cert35 : Nat.Prime 257 := by norm_num

private theorem cert36 : Nat.Prime 269 := by norm_num

private theorem cert37 : Nat.Prime 271 := by norm_num

theorem prSmall277 : Nat.Prime 277 := by norm_num

private theorem cert39 : Nat.Prime 311 := by norm_num

theorem prSmall433 : Nat.Prime 433 := by norm_num

private theorem cert41 : Nat.Prime 439 := by norm_num

private theorem cert42 : Nat.Prime 461 := by norm_num

private theorem cert43 : Nat.Prime 487 := by norm_num

private theorem cert44 : Nat.Prime 509 := by norm_num

private theorem cert45 : Nat.Prime 523 := by norm_num

private theorem cert46 : Nat.Prime 593 := by norm_num

private theorem cert47 : Nat.Prime 619 := by norm_num

private theorem cert48 : Nat.Prime 673 := by norm_num

private theorem cert49 : Nat.Prime 709 := by norm_num

private theorem cert50 : Nat.Prime 797 := by norm_num

private theorem cert51 : Nat.Prime 853 := by norm_num

private theorem cert52 : Nat.Prime 953 := by norm_num

theorem prSmall991 : Nat.Prime 991 := by norm_num

private theorem cert54 : Nat.Prime 1117 := by norm_num

private theorem cert55 : Nat.Prime 1129 := by norm_num

private theorem cert56 : Nat.Prime 1217 := by norm_num

private theorem cert57 : Nat.Prime 1531 := by norm_num

private theorem cert58 : Nat.Prime 1543 := by norm_num

private theorem cert59 : Nat.Prime 1657 := by norm_num

private theorem cert60 : Nat.Prime 1777 := by norm_num

private theorem cert61 : Nat.Prime 1907 := by norm_num

private theorem cert62 : Nat.Prime 2143 := by norm_num

private theorem cert63 : Nat.Prime 2221 := by norm_num

private theorem cert64 : Nat.Prime 2267 := by norm_num

private theorem cert65 : Nat.Prime 2647 := by norm_num

private theorem cert66 : Nat.Prime 2687 := by norm_num

private theorem cert67 : Nat.Prime 2693 := by norm_num

private theorem cert68 : Nat.Prime 3217 := by norm_num

private theorem cert69 : Nat.Prime 3413 := by norm_num

private theorem cert70 : Nat.Prime 3943 := by norm_num

private theorem cert71 : Nat.Prime 4289 := by norm_num

private theorem cert72 : Nat.Prime 4783 := by norm_num

private theorem cert73 : Nat.Prime 5387 := by norm_num

private theorem cert74 : Nat.Prime 5501 := by norm_num

private theorem cert75 : Nat.Prime 5741 := by norm_num

private theorem cert76 : Nat.Prime 6703 := by norm_num

private theorem cert77 : Nat.Prime 6827 := by norm_num

private theorem cert78 : Nat.Prime 7237 := by norm_num

private theorem cert79 : Nat.Prime 7589 := by norm_num

private theorem cert80 : Nat.Prime 8573 := by norm_num

private theorem cert81 : Nat.Prime 11003 := by norm_num

private theorem cert82 : Nat.Prime 11299 := by norm_num

private theorem cert83 : Nat.Prime 11443 := by norm_num

private theorem cert84 : Nat.Prime 11953 := by norm_num

private theorem cert85 : Nat.Prime 15661 := by norm_num

private theorem cert86 : Nat.Prime 17881 := by norm_num

private theorem cert87 : Nat.Prime 21737 := by norm_num

private theorem cert88 : Nat.Prime 26041 := by norm_num

private theorem cert89 : Nat.Prime 26813 := by norm_num

private theorem cert90 : Nat.Prime 31327 := by norm_num

private theorem cert91 : Nat.Prime 39979 := by norm_num

theorem prr1 : Nat.Prime 61441 := by norm_num

private theorem cert93 : Nat.Prime 68659 := by norm_num

private theorem cert94 : Nat.Prime 136603 := by norm_num

private theorem cert95 : Nat.Prime 159931 := by norm_num

private theorem cert96 : Nat.Prime 167759 := by norm_num

private theorem cert97 : Nat.Prime 173897 := by norm_num

private theorem cert98 : Nat.Prime 204707 := by norm_num

private theorem cert99 : Nat.Prime 212923 := by norm_num

private theorem cert100 : Nat.Prime 503911 := by norm_num

private theorem cert101 : Nat.Prime 574727 := by norm_num

private theorem cert102 : Nat.Prime 594163 := by norm_num

private theorem cert103 : Nat.Prime 1199623 := by norm_num

private theorem cert104 : Nat.Prime 1746751 := by norm_num

theorem prr2 : Nat.Prime 2424833 := by norm_num

private theorem cert106 : Nat.Prime 2865899 := by norm_num

private theorem cert107 : Nat.Prime 5503867 := by norm_num

theorem prs1 : Nat.Prime 6190081 := by norm_num

theorem prr3 : Nat.Prime 6942721 := by norm_num

private theorem cert110 : Nat.Prime 7376563 := by norm_num

private theorem cert111 : Nat.Prime 8094811 := by norm_num

private theorem cert112 : Nat.Prime 9446329 := by norm_num

set_option maxRecDepth 10000 in
theorem prr4 : Nat.Prime 12380161 := by
  apply Pratt.certify 12380161 11 24 [2,2,2,2,2,2,2,2,2,2,2,3,5,13,31] (by decide) (by decide +kernel) (by decide +kernel)
  · intro q hq
    have vals : ∀r∈([2,2,2,2,2,2,2,2,2,2,2,3,5,13,31] : List ℕ), r=2 ∨ r=3 ∨ r=5 ∨ r=13 ∨ r=31 := by decide +kernel
    rcases vals q hq with rfl|rfl|rfl|rfl|rfl
    · exact cert0
    · exact prSmall3
    · exact prSmall5
    · exact cert5
    · exact prSmall31
  · decide +kernel

set_option maxRecDepth 10000 in
private theorem cert114 : Nat.Prime 18395203 := by
  apply Pratt.certify 18395203 2 25 [2,3,7,163,2687] (by decide) (by decide +kernel) (by decide +kernel)
  · intro q hq
    have vals : ∀r∈([2,3,7,163,2687] : List ℕ), r=2 ∨ r=3 ∨ r=7 ∨ r=163 ∨ r=2687 := by decide +kernel
    rcases vals q hq with rfl|rfl|rfl|rfl|rfl
    · exact cert0
    · exact prSmall3
    · exact prSmall7
    · exact cert29
    · exact cert66
  · decide +kernel

set_option maxRecDepth 10000 in
private theorem cert115 : Nat.Prime 37785317 := by
  apply Pratt.certify 37785317 2 26 [2,2,9446329] (by decide) (by decide +kernel) (by decide +kernel)
  · intro q hq
    have vals : ∀r∈([2,2,9446329] : List ℕ), r=2 ∨ r=9446329 := by decide +kernel
    rcases vals q hq with rfl|rfl
    · exact cert0
    · exact cert112
  · decide +kernel

set_option maxRecDepth 10000 in
private theorem cert116 : Nat.Prime 40644377 := by
  apply Pratt.certify 40644377 3 26 [2,2,2,71,163,439] (by decide) (by decide +kernel) (by decide +kernel)
  · intro q hq
    have vals : ∀r∈([2,2,2,71,163,439] : List ℕ), r=2 ∨ r=71 ∨ r=163 ∨ r=439 := by decide +kernel
    rcases vals q hq with rfl|rfl|rfl|rfl
    · exact cert0
    · exact cert19
    · exact cert29
    · exact cert41
  · decide +kernel

set_option maxRecDepth 10000 in
private theorem cert117 : Nat.Prime 45177623 := by
  apply Pratt.certify 45177623 5 26 [2,7,47,68659] (by decide) (by decide +kernel) (by decide +kernel)
  · intro q hq
    have vals : ∀r∈([2,7,47,68659] : List ℕ), r=2 ∨ r=7 ∨ r=47 ∨ r=68659 := by decide +kernel
    rcases vals q hq with rfl|rfl|rfl|rfl
    · exact cert0
    · exact prSmall7
    · exact cert14
    · exact cert93
  · decide +kernel

set_option maxRecDepth 10000 in
private theorem cert118 : Nat.Prime 54376541 := by
  apply Pratt.certify 54376541 2 26 [2,2,5,17,159931] (by decide) (by decide +kernel) (by decide +kernel)
  · intro q hq
    have vals : ∀r∈([2,2,5,17,159931] : List ℕ), r=2 ∨ r=5 ∨ r=17 ∨ r=159931 := by decide +kernel
    rcases vals q hq with rfl|rfl|rfl|rfl
    · exact cert0
    · exact prSmall5
    · exact prSmall17
    · exact cert95
  · decide +kernel

set_option maxRecDepth 10000 in
private theorem cert119 : Nat.Prime 82488781 := by
  apply Pratt.certify 82488781 2 27 [2,2,3,3,3,3,3,5,11,1543] (by decide) (by decide +kernel) (by decide +kernel)
  · intro q hq
    have vals : ∀r∈([2,2,3,3,3,3,3,5,11,1543] : List ℕ), r=2 ∨ r=3 ∨ r=5 ∨ r=11 ∨ r=1543 := by decide +kernel
    rcases vals q hq with rfl|rfl|rfl|rfl|rfl
    · exact cert0
    · exact prSmall3
    · exact prSmall5
    · exact prSmall11
    · exact cert58
  · decide +kernel

set_option maxRecDepth 10000 in
private theorem cert120 : Nat.Prime 93517631 := by
  apply Pratt.certify 93517631 7 27 [2,5,523,17881] (by decide) (by decide +kernel) (by decide +kernel)
  · intro q hq
    have vals : ∀r∈([2,5,523,17881] : List ℕ), r=2 ∨ r=5 ∨ r=523 ∨ r=17881 := by decide +kernel
    rcases vals q hq with rfl|rfl|rfl|rfl
    · exact cert0
    · exact prSmall5
    · exact cert45
    · exact cert86
  · decide +kernel

set_option maxRecDepth 10000 in
private theorem cert121 : Nat.Prime 123455153 := by
  apply Pratt.certify 123455153 3 27 [2,2,2,2,193,39979] (by decide) (by decide +kernel) (by decide +kernel)
  · intro q hq
    have vals : ∀r∈([2,2,2,2,193,39979] : List ℕ), r=2 ∨ r=193 ∨ r=39979 := by decide +kernel
    rcases vals q hq with rfl|rfl|rfl
    · exact cert0
    · exact cert31
    · exact cert91
  · decide +kernel

set_option maxRecDepth 10000 in
private theorem cert122 : Nat.Prime 150165479 := by
  apply Pratt.certify 150165479 7 28 [2,149,503911] (by decide) (by decide +kernel) (by decide +kernel)
  · intro q hq
    have vals : ∀r∈([2,149,503911] : List ℕ), r=2 ∨ r=149 ∨ r=503911 := by decide +kernel
    rcases vals q hq with rfl|rfl|rfl
    · exact cert0
    · exact cert28
    · exact cert100
  · decide +kernel

set_option maxRecDepth 10000 in
theorem pre1 : Nat.Prime 209725441 := by
  apply Pratt.certify 209725441 22 28 [2,2,2,2,2,2,2,2,2,2,2,3,5,6827] (by decide) (by decide +kernel) (by decide +kernel)
  · intro q hq
    have vals : ∀r∈([2,2,2,2,2,2,2,2,2,2,2,3,5,6827] : List ℕ), r=2 ∨ r=3 ∨ r=5 ∨ r=6827 := by decide +kernel
    rcases vals q hq with rfl|rfl|rfl|rfl
    · exact cert0
    · exact prSmall3
    · exact prSmall5
    · exact cert77
  · decide +kernel

set_option maxRecDepth 10000 in
private theorem cert124 : Nat.Prime 370124189 := by
  apply Pratt.certify 370124189 2 29 [2,2,7,23,574727] (by decide) (by decide +kernel) (by decide +kernel)
  · intro q hq
    have vals : ∀r∈([2,2,7,23,574727] : List ℕ), r=2 ∨ r=7 ∨ r=23 ∨ r=574727 := by decide +kernel
    rcases vals q hq with rfl|rfl|rfl|rfl
    · exact cert0
    · exact prSmall7
    · exact prSmall23
    · exact cert101
  · decide +kernel

set_option maxRecDepth 10000 in
private theorem cert125 : Nat.Prime 1084262953 := by
  apply Pratt.certify 1084262953 5 31 [2,2,2,3,45177623] (by decide) (by decide +kernel) (by decide +kernel)
  · intro q hq
    have vals : ∀r∈([2,2,2,3,45177623] : List ℕ), r=2 ∨ r=3 ∨ r=45177623 := by decide +kernel
    rcases vals q hq with rfl|rfl|rfl
    · exact cert0
    · exact prSmall3
    · exact cert117
  · decide +kernel

set_option maxRecDepth 10000 in
private theorem cert126 : Nat.Prime 1706198771 := by
  apply Pratt.certify 1706198771 6 31 [2,5,31,5503867] (by decide) (by decide +kernel) (by decide +kernel)
  · intro q hq
    have vals : ∀r∈([2,5,31,5503867] : List ℕ), r=2 ∨ r=5 ∨ r=31 ∨ r=5503867 := by decide +kernel
    rcases vals q hq with rfl|rfl|rfl|rfl
    · exact cert0
    · exact prSmall5
    · exact prSmall31
    · exact cert107
  · decide +kernel

set_option maxRecDepth 10000 in
private theorem cert127 : Nat.Prime 3412397543 := by
  apply Pratt.certify 3412397543 5 32 [2,1706198771] (by decide) (by decide +kernel) (by decide +kernel)
  · intro q hq
    have vals : ∀r∈([2,1706198771] : List ℕ), r=2 ∨ r=1706198771 := by decide +kernel
    rcases vals q hq with rfl|rfl
    · exact cert0
    · exact cert126
  · decide +kernel

set_option maxRecDepth 10000 in
private theorem cert128 : Nat.Prime 7365290971 := by
  apply Pratt.certify 7365290971 10 33 [2,3,5,17,461,31327] (by decide) (by decide +kernel) (by decide +kernel)
  · intro q hq
    have vals : ∀r∈([2,3,5,17,461,31327] : List ℕ), r=2 ∨ r=3 ∨ r=5 ∨ r=17 ∨ r=461 ∨ r=31327 := by decide +kernel
    rcases vals q hq with rfl|rfl|rfl|rfl|rfl|rfl
    · exact cert0
    · exact prSmall3
    · exact prSmall5
    · exact prSmall17
    · exact cert42
    · exact cert90
  · decide +kernel

set_option maxRecDepth 10000 in
private theorem cert129 : Nat.Prime 12088361983 := by
  apply Pratt.certify 12088361983 6 34 [2,3,19,37,2865899] (by decide) (by decide +kernel) (by decide +kernel)
  · intro q hq
    have vals : ∀r∈([2,3,19,37,2865899] : List ℕ), r=2 ∨ r=3 ∨ r=19 ∨ r=37 ∨ r=2865899 := by decide +kernel
    rcases vals q hq with rfl|rfl|rfl|rfl|rfl
    · exact cert0
    · exact prSmall3
    · exact cert7
    · exact cert11
    · exact cert106
  · decide +kernel

set_option maxRecDepth 10000 in
private theorem cert130 : Nat.Prime 20474385259 := by
  apply Pratt.certify 20474385259 2 35 [2,3,3412397543] (by decide) (by decide +kernel) (by decide +kernel)
  · intro q hq
    have vals : ∀r∈([2,3,3412397543] : List ℕ), r=2 ∨ r=3 ∨ r=3412397543 := by decide +kernel
    rcases vals q hq with rfl|rfl|rfl
    · exact cert0
    · exact prSmall3
    · exact cert127
  · decide +kernel

set_option maxRecDepth 10000 in
private theorem cert131 : Nat.Prime 20860160203 := by
  apply Pratt.certify 20860160203 2 35 [2,3,3,3,3,7,18395203] (by decide) (by decide +kernel) (by decide +kernel)
  · intro q hq
    have vals : ∀r∈([2,3,3,3,3,7,18395203] : List ℕ), r=2 ∨ r=3 ∨ r=7 ∨ r=18395203 := by decide +kernel
    rcases vals q hq with rfl|rfl|rfl|rfl
    · exact cert0
    · exact prSmall3
    · exact prSmall7
    · exact cert114
  · decide +kernel

set_option maxRecDepth 10000 in
theorem pre2 : Nat.Prime 31039365121 := by
  apply Pratt.certify 31039365121 11 35 [2,2,2,2,2,2,2,2,2,2,2,2,2,3,5,37,6827] (by decide) (by decide +kernel) (by decide +kernel)
  · intro q hq
    have vals : ∀r∈([2,2,2,2,2,2,2,2,2,2,2,2,2,3,5,37,6827] : List ℕ), r=2 ∨ r=3 ∨ r=5 ∨ r=37 ∨ r=6827 := by decide +kernel
    rcases vals q hq with rfl|rfl|rfl|rfl|rfl
    · exact cert0
    · exact prSmall3
    · exact prSmall5
    · exact cert11
    · exact cert77
  · decide +kernel

set_option maxRecDepth 10000 in
private theorem cert133 : Nat.Prime 41856465617 := by
  apply Pratt.certify 41856465617 3 36 [2,2,2,2,7,7,7,487,15661] (by decide) (by decide +kernel) (by decide +kernel)
  · intro q hq
    have vals : ∀r∈([2,2,2,2,7,7,7,487,15661] : List ℕ), r=2 ∨ r=7 ∨ r=487 ∨ r=15661 := by decide +kernel
    rcases vals q hq with rfl|rfl|rfl|rfl
    · exact cert0
    · exact prSmall7
    · exact cert43
    · exact cert85
  · decide +kernel

set_option maxRecDepth 10000 in
private theorem cert134 : Nat.Prime 57377968091 := by
  apply Pratt.certify 57377968091 2 36 [2,5,4783,1199623] (by decide) (by decide +kernel) (by decide +kernel)
  · intro q hq
    have vals : ∀r∈([2,5,4783,1199623] : List ℕ), r=2 ∨ r=5 ∨ r=4783 ∨ r=1199623 := by decide +kernel
    rcases vals q hq with rfl|rfl|rfl|rfl
    · exact cert0
    · exact prSmall5
    · exact cert72
    · exact cert103
  · decide +kernel

set_option maxRecDepth 10000 in
private theorem cert135 : Nat.Prime 72174509311 := by
  apply Pratt.certify 72174509311 3 37 [2,3,5,11299,212923] (by decide) (by decide +kernel) (by decide +kernel)
  · intro q hq
    have vals : ∀r∈([2,3,5,11299,212923] : List ℕ), r=2 ∨ r=3 ∨ r=5 ∨ r=11299 ∨ r=212923 := by decide +kernel
    rcases vals q hq with rfl|rfl|rfl|rfl|rfl
    · exact cert0
    · exact prSmall3
    · exact prSmall5
    · exact cert82
    · exact cert99
  · decide +kernel

set_option maxRecDepth 10000 in
private theorem cert136 : Nat.Prime 204743852591 := by
  apply Pratt.certify 204743852591 11 38 [2,5,20474385259] (by decide) (by decide +kernel) (by decide +kernel)
  · intro q hq
    have vals : ∀r∈([2,5,20474385259] : List ℕ), r=2 ∨ r=5 ∨ r=20474385259 := by decide +kernel
    rcases vals q hq with rfl|rfl|rfl
    · exact cert0
    · exact prSmall5
    · exact cert130
  · decide +kernel

set_option maxRecDepth 10000 in
private theorem cert137 : Nat.Prime 7871739519977 := by
  apply Pratt.certify 7871739519977 3 43 [2,2,2,26041,37785317] (by decide) (by decide +kernel) (by decide +kernel)
  · intro q hq
    have vals : ∀r∈([2,2,2,26041,37785317] : List ℕ), r=2 ∨ r=26041 ∨ r=37785317 := by decide +kernel
    rcases vals q hq with rfl|rfl|rfl
    · exact cert0
    · exact cert88
    · exact cert115
  · decide +kernel

set_option maxRecDepth 10000 in
private theorem cert138 : Nat.Prime 17338437577121 := by
  apply Pratt.certify 17338437577121 3 44 [2,2,2,2,2,5,11,1217,8094811] (by decide) (by decide +kernel) (by decide +kernel)
  · intro q hq
    have vals : ∀r∈([2,2,2,2,2,5,11,1217,8094811] : List ℕ), r=2 ∨ r=5 ∨ r=11 ∨ r=1217 ∨ r=8094811 := by decide +kernel
    rcases vals q hq with rfl|rfl|rfl|rfl|rfl
    · exact cert0
    · exact prSmall5
    · exact prSmall11
    · exact cert56
    · exact cert111
  · decide +kernel

set_option maxRecDepth 10000 in
private theorem cert139 : Nat.Prime 47967509597083 := by
  apply Pratt.certify 47967509597083 2 46 [2,3,191,41856465617] (by decide) (by decide +kernel) (by decide +kernel)
  · intro q hq
    have vals : ∀r∈([2,3,191,41856465617] : List ℕ), r=2 ∨ r=3 ∨ r=191 ∨ r=41856465617 := by decide +kernel
    rcases vals q hq with rfl|rfl|rfl|rfl
    · exact cert0
    · exact prSmall3
    · exact cert30
    · exact cert133
  · decide +kernel

set_option maxRecDepth 10000 in
private theorem cert140 : Nat.Prime 116975551201423 := by
  apply Pratt.certify 116975551201423 3 47 [2,3,2647,7365290971] (by decide) (by decide +kernel) (by decide +kernel)
  · intro q hq
    have vals : ∀r∈([2,3,2647,7365290971] : List ℕ), r=2 ∨ r=3 ∨ r=2647 ∨ r=7365290971 := by decide +kernel
    rcases vals q hq with rfl|rfl|rfl|rfl
    · exact cert0
    · exact prSmall3
    · exact cert65
    · exact cert128
  · decide +kernel

set_option maxRecDepth 10000 in
private theorem cert141 : Nat.Prime 1143290228161321 := by
  apply Pratt.certify 1143290228161321 26 51 [2,2,2,3,3,5,29,101,1084262953] (by decide) (by decide +kernel) (by decide +kernel)
  · intro q hq
    have vals : ∀r∈([2,2,2,3,3,5,29,101,1084262953] : List ℕ), r=2 ∨ r=3 ∨ r=5 ∨ r=29 ∨ r=101 ∨ r=1084262953 := by decide +kernel
    rcases vals q hq with rfl|rfl|rfl|rfl|rfl|rfl
    · exact cert0
    · exact prSmall3
    · exact prSmall5
    · exact cert9
    · exact cert23
    · exact cert125
  · decide +kernel

set_option maxRecDepth 10000 in
theorem prr5 : Nat.Prime 3587745015951361 := by
  apply Pratt.certify 3587745015951361 13 52 [2,2,2,2,2,2,2,2,2,2,2,2,3,5,11,43,123455153] (by decide) (by decide +kernel) (by decide +kernel)
  · intro q hq
    have vals : ∀r∈([2,2,2,2,2,2,2,2,2,2,2,2,3,5,11,43,123455153] : List ℕ), r=2 ∨ r=3 ∨ r=5 ∨ r=11 ∨ r=43 ∨ r=123455153 := by decide +kernel
    rcases vals q hq with rfl|rfl|rfl|rfl|rfl|rfl
    · exact cert0
    · exact prSmall3
    · exact prSmall5
    · exact prSmall11
    · exact cert13
    · exact cert121
  · decide +kernel

set_option maxRecDepth 10000 in
theorem pre3 : Nat.Prime 3809217664106497 := by
  apply Pratt.certify 3809217664106497 5 52 [2,2,2,2,2,2,2,2,2,2,2,2,2,2,3,3,3,3,593,709,6827] (by decide) (by decide +kernel) (by decide +kernel)
  · intro q hq
    have vals : ∀r∈([2,2,2,2,2,2,2,2,2,2,2,2,2,2,3,3,3,3,593,709,6827] : List ℕ), r=2 ∨ r=3 ∨ r=593 ∨ r=709 ∨ r=6827 := by decide +kernel
    rcases vals q hq with rfl|rfl|rfl|rfl|rfl
    · exact cert0
    · exact prSmall3
    · exact cert46
    · exact cert49
    · exact cert77
  · decide +kernel

set_option maxRecDepth 10000 in
theorem prr6 : Nat.Prime 4661788185292801 := by
  apply Pratt.certify 4661788185292801 11 53 [2,2,2,2,2,2,2,2,2,2,2,2,3,5,5,41,370124189] (by decide) (by decide +kernel) (by decide +kernel)
  · intro q hq
    have vals : ∀r∈([2,2,2,2,2,2,2,2,2,2,2,2,3,5,5,41,370124189] : List ℕ), r=2 ∨ r=3 ∨ r=5 ∨ r=41 ∨ r=370124189 := by decide +kernel
    rcases vals q hq with rfl|rfl|rfl|rfl|rfl
    · exact cert0
    · exact prSmall3
    · exact prSmall5
    · exact cert12
    · exact cert124
  · decide +kernel

set_option maxRecDepth 10000 in
private theorem cert145 : Nat.Prime 53531740710344629 := by
  apply Pratt.certify 53531740710344629 2 56 [2,2,3,3,31,47967509597083] (by decide) (by decide +kernel) (by decide +kernel)
  · intro q hq
    have vals : ∀r∈([2,2,3,3,31,47967509597083] : List ℕ), r=2 ∨ r=3 ∨ r=31 ∨ r=47967509597083 := by decide +kernel
    rcases vals q hq with rfl|rfl|rfl|rfl
    · exact cert0
    · exact prSmall3
    · exact prSmall31
    · exact cert139
  · decide +kernel

set_option maxRecDepth 10000 in
theorem prs2 : Nat.Prime 436148433819087629 := by
  apply Pratt.certify 436148433819087629 2 59 [2,2,11953,167759,54376541] (by decide) (by decide +kernel) (by decide +kernel)
  · intro q hq
    have vals : ∀r∈([2,2,11953,167759,54376541] : List ℕ), r=2 ∨ r=11953 ∨ r=167759 ∨ r=54376541 := by decide +kernel
    rcases vals q hq with rfl|rfl|rfl|rfl
    · exact cert0
    · exact cert84
    · exact cert96
    · exact cert118
  · decide +kernel

set_option maxRecDepth 10000 in
private theorem cert147 : Nat.Prime 514601075709020317 := by
  apply Pratt.certify 514601075709020317 5 59 [2,2,3,594163,72174509311] (by decide) (by decide +kernel) (by decide +kernel)
  · intro q hq
    have vals : ∀r∈([2,2,3,594163,72174509311] : List ℕ), r=2 ∨ r=3 ∨ r=594163 ∨ r=72174509311 := by decide +kernel
    rcases vals q hq with rfl|rfl|rfl|rfl
    · exact cert0
    · exact prSmall3
    · exact cert102
    · exact cert135
  · decide +kernel

set_option maxRecDepth 10000 in
private theorem cert148 : Nat.Prime 1392542208042011209 := by
  apply Pratt.certify 1392542208042011209 11 61 [2,2,2,3,3,3,3,3,7,13,7871739519977] (by decide) (by decide +kernel) (by decide +kernel)
  · intro q hq
    have vals : ∀r∈([2,2,2,3,3,3,3,3,7,13,7871739519977] : List ℕ), r=2 ∨ r=3 ∨ r=7 ∨ r=13 ∨ r=7871739519977 := by decide +kernel
    rcases vals q hq with rfl|rfl|rfl|rfl|rfl
    · exact cert0
    · exact prSmall3
    · exact prSmall7
    · exact cert5
    · exact cert137
  · decide +kernel

set_option maxRecDepth 10000 in
private theorem cert149 : Nat.Prime 43226490359557706629 := by
  apply Pratt.certify 43226490359557706629 6 66 [2,2,3,7,514601075709020317] (by decide) (by decide +kernel) (by decide +kernel)
  · intro q hq
    have vals : ∀r∈([2,2,3,7,514601075709020317] : List ℕ), r=2 ∨ r=3 ∨ r=7 ∨ r=514601075709020317 := by decide +kernel
    rcases vals q hq with rfl|rfl|rfl|rfl
    · exact cert0
    · exact prSmall3
    · exact prSmall7
    · exact cert147
  · decide +kernel

set_option maxRecDepth 10000 in
private theorem cert150 : Nat.Prime 3088888502468305782559 := by
  apply Pratt.certify 3088888502468305782559 3 72 [2,3,59,163,53531740710344629] (by decide) (by decide +kernel) (by decide +kernel)
  · intro q hq
    have vals : ∀r∈([2,3,59,163,53531740710344629] : List ℕ), r=2 ∨ r=3 ∨ r=59 ∨ r=163 ∨ r=53531740710344629 := by decide +kernel
    rcases vals q hq with rfl|rfl|rfl|rfl|rfl
    · exact cert0
    · exact prSmall3
    · exact cert16
    · exact cert29
    · exact cert145
  · decide +kernel

set_option maxRecDepth 10000 in
theorem prr7 : Nat.Prime 3691447116284587622401 := by
  apply Pratt.certify 3691447116284587622401 7 72 [2,2,2,2,2,2,2,2,2,2,2,2,2,2,3,3,5,5,19,23,107,229,93517631] (by decide) (by decide +kernel) (by decide +kernel)
  · intro q hq
    have vals : ∀r∈([2,2,2,2,2,2,2,2,2,2,2,2,2,2,3,3,5,5,19,23,107,229,93517631] : List ℕ), r=2 ∨ r=3 ∨ r=5 ∨ r=19 ∨ r=23 ∨ r=107 ∨ r=229 ∨ r=93517631 := by decide +kernel
    rcases vals q hq with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · exact cert0
    · exact prSmall3
    · exact prSmall5
    · exact cert7
    · exact prSmall23
    · exact cert25
    · exact cert34
    · exact cert120
  · decide +kernel

set_option maxRecDepth 10000 in
theorem prr8 : Nat.Prime 46396598092806903797761 := by
  apply Pratt.certify 46396598092806903797761 17 76 [2,2,2,2,2,2,2,2,2,2,2,3,5,7376563,204743852591] (by decide) (by decide +kernel) (by decide +kernel)
  · intro q hq
    have vals : ∀r∈([2,2,2,2,2,2,2,2,2,2,2,3,5,7376563,204743852591] : List ℕ), r=2 ∨ r=3 ∨ r=5 ∨ r=7376563 ∨ r=204743852591 := by decide +kernel
    rcases vals q hq with rfl|rfl|rfl|rfl|rfl
    · exact cert0
    · exact prSmall3
    · exact prSmall5
    · exact cert110
    · exact cert136
  · decide +kernel

set_option maxRecDepth 10000 in
private theorem cert153 : Nat.Prime 47693050184150210064839 := by
  apply Pratt.certify 47693050184150210064839 11 76 [2,17,1657,7237,116975551201423] (by decide) (by decide +kernel) (by decide +kernel)
  · intro q hq
    have vals : ∀r∈([2,17,1657,7237,116975551201423] : List ℕ), r=2 ∨ r=17 ∨ r=1657 ∨ r=7237 ∨ r=116975551201423 := by decide +kernel
    rcases vals q hq with rfl|rfl|rfl|rfl|rfl
    · exact cert0
    · exact prSmall17
    · exact cert59
    · exact cert78
    · exact cert140
  · decide +kernel

set_option maxRecDepth 10000 in
theorem prr9 : Nat.Prime 162921417618471030507137658881 := by
  apply Pratt.certify 162921417618471030507137658881 3 98 [2,2,2,2,2,2,2,2,2,2,2,2,5,7,41,3217,150165479,57377968091] (by decide) (by decide +kernel) (by decide +kernel)
  · intro q hq
    have vals : ∀r∈([2,2,2,2,2,2,2,2,2,2,2,2,5,7,41,3217,150165479,57377968091] : List ℕ), r=2 ∨ r=5 ∨ r=7 ∨ r=41 ∨ r=3217 ∨ r=150165479 ∨ r=57377968091 := by decide +kernel
    rcases vals q hq with rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · exact cert0
    · exact prSmall5
    · exact prSmall7
    · exact cert12
    · exact cert68
    · exact cert122
    · exact cert134
  · decide +kernel

set_option maxRecDepth 10000 in
theorem prr10 : Nat.Prime 10259749374292951523157004642279801700591617 := by
  apply Pratt.certify 10259749374292951523157004642279801700591617 5 143 [2,2,2,2,2,2,2,2,2,2,2,3,3,7,257,311,20860160203,47693050184150210064839] (by decide) (by decide +kernel) (by decide +kernel)
  · intro q hq
    have vals : ∀r∈([2,2,2,2,2,2,2,2,2,2,2,3,3,7,257,311,20860160203,47693050184150210064839] : List ℕ), r=2 ∨ r=3 ∨ r=7 ∨ r=257 ∨ r=311 ∨ r=20860160203 ∨ r=47693050184150210064839 := by decide +kernel
    rcases vals q hq with rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · exact cert0
    · exact prSmall3
    · exact prSmall7
    · exact cert35
    · exact cert39
    · exact cert131
    · exact cert153
  · decide +kernel

set_option maxRecDepth 10000 in
theorem prr11 : Nat.Prime 7455602825647884208337395736200454918783366342657 := by
  apply Pratt.certify 7455602825647884208337395736200454918783366342657 3 163 [2,2,2,2,2,2,2,2,2,2,2,19,47,82488781,1143290228161321,43226490359557706629] (by decide) (by decide +kernel) (by decide +kernel)
  · intro q hq
    have vals : ∀r∈([2,2,2,2,2,2,2,2,2,2,2,19,47,82488781,1143290228161321,43226490359557706629] : List ℕ), r=2 ∨ r=19 ∨ r=47 ∨ r=82488781 ∨ r=1143290228161321 ∨ r=43226490359557706629 := by decide +kernel
    rcases vals q hq with rfl|rfl|rfl|rfl|rfl|rfl
    · exact cert0
    · exact cert7
    · exact cert14
    · exact cert119
    · exact cert141
    · exact cert149
  · decide +kernel

set_option maxRecDepth 10000 in
private theorem cert157 : Nat.Prime 16975143302271505426897585653131126520182328037821729720833840187223 := by
  apply Pratt.certify 16975143302271505426897585653131126520182328037821729720833840187223 3 224 [2,3,3,3,13,1531,173897,1746751,12088361983,1392542208042011209,3088888502468305782559] (by decide) (by decide +kernel) (by decide +kernel)
  · intro q hq
    have vals : ∀r∈([2,3,3,3,13,1531,173897,1746751,12088361983,1392542208042011209,3088888502468305782559] : List ℕ), r=2 ∨ r=3 ∨ r=13 ∨ r=1531 ∨ r=173897 ∨ r=1746751 ∨ r=12088361983 ∨ r=1392542208042011209 ∨ r=3088888502468305782559 := by decide +kernel
    rcases vals q hq with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · exact cert0
    · exact prSmall3
    · exact cert5
    · exact cert57
    · exact cert97
    · exact cert104
    · exact cert129
    · exact cert148
    · exact cert150
  · decide +kernel

set_option maxRecDepth 10000 in
theorem prr12 : Nat.Prime 741640062627530801524787141901937474059940781097519023905821316144415759504705008092818711693940737 := by
  apply Pratt.certify 741640062627530801524787141901937474059940781097519023905821316144415759504705008092818711693940737 3 329 [2,2,2,2,2,2,2,2,2,2,2,1129,26813,40644377,17338437577121,16975143302271505426897585653131126520182328037821729720833840187223] (by decide) (by decide +kernel) (by decide +kernel)
  · intro q hq
    have vals : ∀r∈([2,2,2,2,2,2,2,2,2,2,2,1129,26813,40644377,17338437577121,16975143302271505426897585653131126520182328037821729720833840187223] : List ℕ), r=2 ∨ r=1129 ∨ r=26813 ∨ r=40644377 ∨ r=17338437577121 ∨ r=16975143302271505426897585653131126520182328037821729720833840187223 := by decide +kernel
    rcases vals q hq with rfl|rfl|rfl|rfl|rfl|rfl
    · exact cert0
    · exact cert55
    · exact cert89
    · exact cert116
    · exact cert138
    · exact cert157
  · decide +kernel

end OMA.Quadratic19


/- Repeated prime groups from the exceptional binary source, using JacksonAHannan’s factorization and two substitutions. -/
namespace OMA.Quadratic19
open Finset
abbrev C : ℕ := 2245766254059890858824455393091485712162971498305206525495999789355794068860597629208547195281682813055975286065472146802278981673540746692360312454039521953375506290821215171250164853214619410774192841120954416850265991217446961268306523241737243473332849284368869188789820625874401994671842684768300455461420371010431168428609221628767051315106333730595480934051091192231716937026199340638931333255043655890365318321382608841749603867482608912988171928873440964913107634663183209663605326565717710905734988335150207845589724603950458881
abbrev fixed : Finset ℕ := {40961,838901761,61441,2424833,6942721,3587745015951361,4661788185292801,3691447116284587622401,162921417618471030507137658881,10259749374292951523157004642279801700591617,7455602825647884208337395736200454918783366342657,741640062627530801524787141901937474059940781097519023905821316144415759504705008092818711693940737,209725441,31039365121,3809217664106497}
abbrev starA : Finset ℕ := {12380161,6190081}
abbrev starB : Finset ℕ := {46396598092806903797761,436148433819087629}
abbrev names : Finset ℕ := fixed ∪ starA ∪ starB
abbrev accepted : List ℕ := [2,3,5,7,19,31,223,991,1783]
abbrev seeds : List ℕ := [3,5,7,19,31,223,991,1783]
abbrev bad : Finset ℕ := {3,7,31,11,17,23,53,61,277,433}

structure Physics (n : ℕ) (S : Finset ℕ) : Prop where
  perfect : Erdos1052.IsUnitaryPerfect n
  kernel : ∀p,p∈S ↔ p.Prime ∧ p≠2 ∧ p^2∣n
  zS : 40961∈S
  pS : 838901761∈S
  floor : ∀p∈S,40961≤p
  card : S.card≤20
  small : ∀p : ℕ,p.Prime → p∣n → p<1899 → p∈accepted
  fixed_dvd : ∀p∈seeds,p∣n
  seed : (2^52431360+1:ℕ)∣n

private theorem single {n r : ℕ} {S : Finset ℕ} (D : Physics n S) (pr : r.Prime)
    (r2 : r≠2) (div : r∣n) (out : r∉S) : n.factorization r=1 := by
  have pos := pr.factorization_pos_of_dvd D.perfect.2.ne' div
  have no : ¬2≤n.factorization r := fun le => out ((D.kernel r).mpr
    ⟨pr,r2,(pr.pow_dvd_iff_le_factorization D.perfect.2.ne').mpr le⟩)
  omega

private theorem from_component {n r c : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (pr : r.Prime) (dr : r∣n) (pc : c.Prime) (c2 : c≠2) (dv : c∣r^(n.factorization r)+1) : c∣n := by
  have big := dvd_prod_of_mem (fun q : ℕ => 1+q^n.factorization q) (Nat.mem_primeFactors.mpr ⟨pr,dr,h.2.ne'⟩)
  rw [OMA.R_Erdos1052_erdos_1052_R1_H2_R1.prod_eq_two_mul h,add_comm 1] at big
  exact (pc.dvd_mul.mp (dv.trans big)).resolve_left (fun hit => c2 ((Nat.prime_dvd_prime_iff_eq pc Nat.prime_two).mp hit))

private theorem paid {n r q c : ℕ} {S : Finset ℕ} (D : Physics n S) (pr : r.Prime)
    (rn : r∣n) (r2 : r≠2) (cr : c∣r+1) (cq : c∣q+1) (cp : c.Prime) (c2 : c≠2)
    (cl : c<40961) (qp : q.Prime) (q2 : q≠2) (qm : q∈seeds) (ql : q<40961) (ne : r≠q) : r∈S := by
  by_contra no
  have qr := D.fixed_dvd q qm
  have eqR := single D pr r2 rn no
  have eqQ := single D qp q2 qr (fun mem => (Nat.not_le_of_gt ql) (D.floor q mem))
  have sub : ({r,q}:Finset ℕ)⊆n.primeFactors := insert_subset_iff.mpr
    ⟨Nat.mem_primeFactors.mpr ⟨pr,rn,D.perfect.2.ne'⟩,
      singleton_subset_iff.mpr (Nat.mem_primeFactors.mpr ⟨qp,qr,D.perfect.2.ne'⟩)⟩
  have h := prod_dvd_prod_of_subset _ _ (fun b : ℕ => 1+b^n.factorization b) sub
  rw [OMA.R_Erdos1052_erdos_1052_R1_H2_R1.prod_eq_two_mul D.perfect,
    prod_insert (notMem_singleton.mpr ne),prod_singleton,eqR,eqQ,pow_one,pow_one,add_comm 1 r,add_comm 1 q] at h
  have notTwo : ¬c∣2 := fun dv => c2 ((Nat.prime_dvd_prime_iff_eq cp Nat.prime_two).mp dv)
  have cw := ((cp.coprime_iff_not_dvd.mpr notTwo).pow_left 2).dvd_of_dvd_mul_left
    (show c^2∣2*n by simpa only [pow_two] using (Nat.mul_dvd_mul cr cq).trans h)
  exact (Nat.not_le_of_gt cl) (D.floor c ((D.kernel c).mpr ⟨cp,c2,cw⟩))

private theorem charged {n r c : ℕ} {S : Finset ℕ} (D : Physics n S) (pr : r.Prime) (rlo : 1899≤r)
    (rn : r∣n) (cp : c.Prime) (c2 : c≠2) (tab : c∈bad) (div : c∣r+1) : r∈S := by
  have r2 : r≠2 := by omega
  by_cases t : c=3
  · subst c
    exact paid D pr rn r2 div (by decide : 3∣5+1) prSmall3 (by decide) (by decide)
      prSmall5 (by decide) (by decide) (by decide) (by omega)
  by_cases s : c=7
  · subst c
    exact paid D pr rn r2 div (by decide : 7∣223+1) prSmall7 (by decide) (by decide)
      prSmall223 (by decide) (by decide) (by decide) (by omega)
  by_cases l : c=31
  · subst c
    exact paid D pr rn r2 div (by decide : 31∣991+1) prSmall31 (by decide) (by decide)
      prSmall991 (by decide) (by decide) (by decide) (by omega)
  have ct := (by decide : ∀c∈bad,c≠3 → c≠7 → c≠31 → c<1899 ∧ c∉accepted) c tab t s l
  by_contra no
  have re := single D pr r2 rn no
  have cd := from_component D.perfect pr rn cp c2 (by simpa only [re,pow_one] using div)
  exact ct.2 (D.small c cp cd ct.1)

private theorem seed_factor {n p : ℕ} {S : Finset ℕ} (D : Physics n S) (pr : p.Prime)
    (cert : (Pratt.modPow p 2 26 52431360+1)%p=0) : p∣n := by
  apply dvd_trans _ D.seed
  apply Nat.dvd_of_mod_eq_zero
  rw [Nat.add_mod,←Pratt.modPow_correct p 2 26 52431360 pr.pos (by decide),Nat.mod_eq_of_lt pr.one_lt]
  exact cert

private theorem fixed_groups {n : ℕ} {S : Finset ℕ} (D : Physics n S) : fixed⊆S := by
  intro p pm
  simp only [fixed,mem_insert,mem_singleton] at pm
  rcases pm with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact D.zS
  · exact D.pS
  · exact charged D prr1 (by decide) (seed_factor D prr1 (by decide +kernel)) prSmall31 (by decide) (by decide) (by decide)
  · exact charged D prr2 (by decide) (seed_factor D prr2 (by decide +kernel)) prSmall3 (by decide) (by decide) (by decide)
  · exact charged D prr3 (by decide) (seed_factor D prr3 (by decide +kernel)) prSmall433 (by decide) (by decide) (by decide)
  · exact charged D prr5 (by decide) (seed_factor D prr5 (by decide +kernel)) prSmall7 (by decide) (by decide) (by decide)
  · exact charged D prr6 (by decide) (seed_factor D prr6 (by decide +kernel)) prSmall53 (by decide) (by decide) (by decide)
  · exact charged D prr7 (by decide) (seed_factor D prr7 (by decide +kernel)) prSmall11 (by decide) (by decide) (by decide)
  · exact charged D prr9 (by decide) (seed_factor D prr9 (by decide +kernel)) prSmall3 (by decide) (by decide) (by decide)
  · exact charged D prr10 (by decide) (seed_factor D prr10 (by decide +kernel)) prSmall17 (by decide) (by decide) (by decide)
  · exact charged D prr11 (by decide) (seed_factor D prr11 (by decide +kernel)) prSmall3 (by decide) (by decide) (by decide)
  · exact charged D prr12 (by decide) (seed_factor D prr12 (by decide +kernel)) prSmall3 (by decide) (by decide) (by decide)
  · exact charged D pre1 (by decide) (seed_factor D pre1 (by decide +kernel)) prSmall61 (by decide) (by decide) (by decide)
  · exact charged D pre2 (by decide) (seed_factor D pre2 (by decide +kernel)) prSmall23 (by decide) (by decide) (by decide)
  · exact charged D pre3 (by decide) (seed_factor D pre3 (by decide +kernel)) prSmall277 (by decide) (by decide) (by decide)

private theorem star_A {n : ℕ} {S : Finset ℕ} (D : Physics n S) : ∃a∈starA,a∈S := by
  have pn := seed_factor D prr4 (by decide +kernel)
  by_cases inside : 12380161∈S
  · exact ⟨_,by decide,inside⟩
  have e := single D prr4 (by decide) pn inside
  have qn := from_component D.perfect prr4 pn prs1 (by decide) (by rw [e,pow_one];decide)
  exact ⟨6190081,by decide,charged D prs1 (by decide) qn prSmall23 (by decide) (by decide) (by decide)⟩

private theorem star_B {n : ℕ} {S : Finset ℕ} (D : Physics n S) : ∃a∈starB,a∈S := by
  have pn := seed_factor D prr8 (by decide +kernel)
  by_cases inside : 46396598092806903797761∈S
  · exact ⟨_,by decide,inside⟩
  have e := single D prr8 (by decide) pn inside
  have qn := from_component D.perfect prr8 pn prs2 (by decide) (by rw [e,pow_one];decide)
  exact ⟨436148433819087629,by decide,charged D prs2 (by decide) qn prSmall3 (by decide) (by decide) (by decide)⟩
private theorem component_order {b e r s : ℕ} (rp : r.Prime) (r2 : r≠2)
    (de : 2^s∣ e) (divides : r∣ b^e+1) : 2^(s+1)∣ r-1 := by
  let _ : Fact r.Prime := ⟨rp⟩
  obtain ⟨k,eq⟩ := de
  have neg : ((b^k:ℕ):ZMod r)^(2^s) = -1 := by
    have z : ((b^e+1:ℕ):ZMod r)=0 := (ZMod.natCast_eq_zero_iff _ _).mpr divides
    have ee : e=k*2^s := eq.trans (Nat.mul_comm _ _)
    rw [ee,pow_mul] at z
    push_cast at z ⊢
    exact eq_neg_of_add_eq_zero_left z
  have ne : (-1:ZMod r)≠1 := by
    intro eq
    have two : ((2:ℕ):ZMod r)=0 := by
      have : (2:ZMod r)=0 := by linear_combination -eq
      exact_mod_cast this
    exact r2 ((Nat.prime_dvd_prime_iff_eq rp Nat.prime_two).mp ((ZMod.natCast_eq_zero_iff 2 r).mp two))
  have ord : orderOf ((b^k:ℕ):ZMod r)=2^(s+1) :=
    orderOf_eq_prime_pow (p:=2) (n:=s) (by rw [neg]; exact ne) (by rw [pow_succ,pow_mul,neg]; norm_num)
  have nz : ((b^k:ℕ):ZMod r)≠0 := fun eq => by
    rw [eq,zero_pow (by positivity)] at neg
    exact one_ne_zero (neg_eq_zero.mp neg.symm)
  exact ord ▸ ZMod.orderOf_dvd_card_sub_one nz

private theorem prime_two_mod_three (n : ℕ) (rem : n%3=2) :
    ∃r:ℕ, r.Prime ∧ r∣n ∧ r%3=2 := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    obtain ⟨p,pp,pd⟩ := Nat.exists_prime_and_dvd (show n≠1 by omega)
    by_cases good : p%3=2
    · exact ⟨p,pp,pd,good⟩
    obtain ⟨k,hk⟩ := pd
    have kp : 0<k := by
      by_contra! zero
      have e : k=0 := by omega
      simp [e] at hk
      omega
    have lt : k<n := by
      rw [hk]
      simpa using Nat.mul_lt_mul_of_pos_right pp.one_lt kp
    have kr : k%3=2 := by
      rw [hk,Nat.mul_mod] at rem
      rcases (show p%3=0 ∨ p%3=1 by omega) with m|m
      · simp [m] at rem
      · simp only [m,one_mul,Nat.mod_mod] at rem
        exact rem
    obtain ⟨r,rp,rk,mod⟩ := ih k lt kr
    exact ⟨r,rp,rk.trans ⟨p,by rw [hk,mul_comm]⟩,mod⟩
private def trial (j : ℕ) := (List.range 64).all (fun i => decide (C%(3072*(64*j+i)+1025)≠0))

set_option maxRecDepth 4096 in
private theorem trial_ok : ∀j∈range 51,trial j=true := by decide +kernel

private theorem red_floor {q : ℕ} (qp : q.Prime) (qc : q∣C) (red : q%3=2) : 10000000≤q := by
  have q2 : q≠2 := by
    intro eq
    exact (by decide +kernel : ¬2∣C) (eq ▸ qc)
  have h := qc.trans (by decide +kernel : C∣(2:ℕ)^7680+1)
  have ord := component_order (s:=9) qp q2 (by decide : 2^9∣7680) h
  obtain ⟨k,hk⟩ := ord
  change q-1=1024*k at hk
  have pos := qp.pos
  by_contra! small
  let j:=k/3
  have explicit : 3072*(64*(j/64)+j%64)+1025=q := by dsimp only [j];omega
  have idx : j/64<51 := by dsimp only [j];omega
  have b := trial_ok (j/64) (mem_range.mpr idx)
  have test := of_decide_eq_true ((List.all_eq_true.mp b) (j%64) (List.mem_range.mpr (Nat.mod_lt _ (by decide))))
  rw [explicit] at test
  exact test (Nat.mod_eq_zero_of_dvd qc)

private theorem odd_lift (b d : ℕ) (o : Odd d) : b+1∣b^d+1 := by
  simpa only [one_pow] using o.nat_add_dvd_pow_add_pow b 1

private theorem red_seed {n : ℕ} {S : Finset ℕ} (D : Physics n S) : C∣n := by
  have odd : Odd (6827:ℕ) := by decide
  have div := odd_lift ((2:ℕ)^7680) 6827 odd
  rw [←pow_mul,show 7680*6827=52431360 by decide] at div
  exact (show C∣(2:ℕ)^7680+1 by decide +kernel).trans (div.trans D.seed)

theorem repeat_groups {n : ℕ} {S : Finset ℕ} (D : Physics n S) :
    fixed⊆S ∧ (∃a∈starA,a∈S) ∧ (∃b∈starB,b∈S) ∧
    ∃q∈S,q.Prime ∧ q∣C ∧ 10000000≤q ∧ q∉names := by
  obtain ⟨q,qp,qc,red⟩ := prime_two_mod_three C (by decide +kernel)
  have lo := red_floor qp qc red
  have mem := charged D qp (by omega) (qc.trans (red_seed D)) prSmall3 (by decide) (by decide) (by omega)
  have off : q∉names := by
    intro qm
    have h : ∀p∈names,¬p∣C := by decide +kernel
    exact h q qm qc
  exact ⟨fixed_groups D,star_A D,star_B D,q,mem,qp,qc,lo,off⟩


abbrev R13 : ℕ := 17521803596554263326477829182447415414435279370992173091246850422212125803839054418990124454875297766573579748341543107410659783390537952508143165811461373533082194305913979927727330161606694702396946630108164897001760372083574687976756035661091044120899438640781313

/-- The white 266-digit factor is the final disjoint repeated prime when prime. -/
theorem last_from_prime {n : ℕ} {S : Finset ℕ} (D : Physics n S) (rp : R13.Prime) :
    ∃r∈S,16000000≤r ∧ r∉names ∧ ¬r∣C := by
  have dn := seed_factor D rp (by decide +kernel)
  refine ⟨R13,charged D rp (by decide) dn prSmall17 (by decide) (by decide) (by decide +kernel),
    by decide,by decide +kernel,by decide +kernel⟩

end OMA.Quadratic19


/- A rational bound with eighteen certified groups and one additional, disjoint repeated prime. -/
namespace OMA.Quadratic19
open Finset

private abbrev wt (p : ℕ) : ℚ := 1+5/(p:ℚ)
private theorem wt_nonneg (p : ℕ) : 0≤wt p := by unfold wt; positivity
private theorem wt_anti {p q : ℕ} (pp : 0<p) (le : p≤q) : wt q≤wt p := by
  change 1+(5:ℚ)/(q:ℚ)≤1+5/(p:ℚ)
  apply add_le_add le_rfl
  exact div_le_div_of_nonneg_left (by norm_num) (by exact_mod_cast pp) (by exact_mod_cast le)

/-- One more large repeated prime beyond the eighteen groups gives the registered upper bound. -/
theorem bound_from_last {n : ℕ} {S : Finset ℕ} (D : Physics n S)
    (last : ∃r∈S,16000000≤r ∧ r∉names ∧ ¬r∣C) :
    (∏p∈S,(1+5/(p:ℚ)))≤100033/100000 := by
  classical
  obtain ⟨f,⟨a,am,aS⟩,⟨b,bm,bS⟩,q,qS,_,qc,qlo,qoff⟩ := repeat_groups D
  obtain ⟨r,rS,rlo,roff,rC⟩ := last
  have ad := (by decide +kernel : ∀t∈starA,t∉fixed ∧ 6190081≤t) a am
  have bd := (by decide +kernel : ∀x∈starA,∀y∈starB,y∉fixed ∧ y≠x ∧ 436148433819087629≤y) a am b bm
  have bnot : b∉insert a fixed := fun m => (mem_insert.mp m).elim bd.2.1 bd.1
  let G:=insert b (insert a fixed)
  have gsub : G⊆names := by
    intro t tm
    rcases mem_insert.mp tm with eq|sub
    · exact eq ▸ mem_union_right _ bm
    rcases mem_insert.mp sub with eq|sub
    · exact eq ▸ mem_union_left _ (mem_union_right _ am)
    · exact mem_union_left _ (mem_union_left _ sub)
  have qnot : q∉G := fun m => qoff (gsub m)
  have rnot : r∉insert q G := by
    intro m
    rcases mem_insert.mp m with eq|sub
    · exact rC (eq ▸ qc)
    · exact roff (gsub sub)
  let A := insert r (insert q G)
  have ass : A⊆S := insert_subset_iff.mpr ⟨rS,insert_subset_iff.mpr ⟨qS,insert_subset_iff.mpr
    ⟨bS,insert_subset_iff.mpr ⟨aS,f⟩⟩⟩⟩
  have sz : A.card=19 := by
    dsimp only [A]
    rw [card_insert_of_notMem rnot,card_insert_of_notMem qnot]
    dsimp only [G]
    rw [card_insert_of_notMem bnot,
      card_insert_of_notMem ad.1,show fixed.card=15 by decide +kernel]
  have rem : (S\A).card≤1 := by rw [card_sdiff_of_subset ass,sz];have sc:=D.card;omega
  have outer : (∏p∈S\A,wt p)≤wt 40961 := calc
    _ ≤ ∏_p∈S\A,wt 40961 := prod_le_prod (fun p _ => wt_nonneg p)
          (fun p hp => wt_anti (by decide) (D.floor p (mem_sdiff.mp hp).1))
    _ = (wt 40961)^(S\A).card := prod_const ..
    _ ≤ (wt 40961)^1 := pow_le_pow_right₀ (by norm_num [wt]) rem
    _ = _ := pow_one _
  have inside : (∏p∈A,wt p)≤wt 16000000*(wt 10000000*(wt 436148433819087629*(wt 6190081*(∏p∈fixed,wt p)))) := by
    dsimp only [A]
    rw [prod_insert rnot,prod_insert qnot]
    dsimp only [G]
    rw [prod_insert bnot,prod_insert ad.1]
    apply mul_le_mul (wt_anti (by decide) rlo) _ (mul_nonneg (wt_nonneg q)
      (mul_nonneg (wt_nonneg b) (mul_nonneg (wt_nonneg a) (prod_nonneg fun p _ => wt_nonneg p)))) (wt_nonneg _)
    apply mul_le_mul (wt_anti (by decide) qlo) _ (mul_nonneg (wt_nonneg b)
      (mul_nonneg (wt_nonneg a) (prod_nonneg fun p _ => wt_nonneg p))) (wt_nonneg _)
    apply mul_le_mul (wt_anti (by decide) bd.2.2) _ (mul_nonneg (wt_nonneg a)
      (prod_nonneg fun p _ => wt_nonneg p)) (wt_nonneg _)
    exact mul_le_mul_of_nonneg_right (wt_anti (by decide) ad.2) (prod_nonneg fun p _ => wt_nonneg p)
  change (∏p∈S,wt p)≤100033/100000
  calc
    _ = (∏p∈S\A,wt p)*(∏p∈A,wt p) := by rw [←prod_union sdiff_disjoint,sdiff_union_of_subset ass]
    _ ≤ _ := mul_le_mul outer inside (prod_nonneg fun p _ => wt_nonneg p) (wt_nonneg _)
    _ ≤ 100033/100000 := by decide +kernel

end OMA.Quadratic19


/- The registered bound from JacksonAHannan’s nineteen-group count, reduced to the last primality certificate. -/
namespace OMA.Quadratic19

theorem original_of_prime (rp : R13.Prime) :
    OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1_H3_R1_H2_R1_H2_R1.H2 := by
  intro n S perfect repeated givenZ givenP floor cap small fixed source
  let D : Physics n S := ⟨perfect,repeated,givenZ,givenP,floor,cap,small,fixed,source⟩
  exact bound_from_last D (last_from_prime D rp)

end OMA.Quadratic19


/- Closing Pratt certificate for the terminal prime in the R13 elliptic certificate. -/
namespace OMA.Quadratic19.EcppLeaf
private theorem p2 : Nat.Prime 2 := by norm_num
private theorem p3 : Nat.Prime 3 := by norm_num
private theorem p53 : Nat.Prime 53 := by norm_num
private theorem p23 : Nat.Prime 23 := by norm_num
private theorem p277 : Nat.Prime 277 := by norm_num
private theorem p29363 : Nat.Prime 29363 := by norm_num
private theorem p58727 : Nat.Prime 58727 := by norm_num
private theorem p109 : Nat.Prime 109 := by norm_num
private theorem p5 : Nat.Prime 5 := by norm_num
private theorem p11 : Nat.Prime 11 := by norm_num
private theorem p2399 : Nat.Prime 2399 := by norm_num
private theorem p105557 : Nat.Prime 105557 := by norm_num
private theorem p844457 : Nat.Prime 844457 := by norm_num
set_option maxRecDepth 4096 in
private theorem p194225111 : Nat.Prime 194225111 := by
  apply Pratt.certify 194225111 11 28 [2,5,23,844457] (by decide) (by decide +kernel) (by decide +kernel)
  · intro q hq
    have tab : ∀q∈([2,5,23,844457] : List ℕ), q=2 ∨ q=5 ∨ q=23 ∨ q=844457 := by decide +kernel
    rcases tab q hq with rfl|rfl|rfl|rfl
    · exact p2
    · exact p5
    · exact p23
    · exact p844457
  · decide +kernel
set_option maxRecDepth 4096 in
private theorem p169364296793 : Nat.Prime 169364296793 := by
  apply Pratt.certify 169364296793 3 38 [2,2,2,109,194225111] (by decide) (by decide +kernel) (by decide +kernel)
  · intro q hq
    have tab : ∀q∈([2,2,2,109,194225111] : List ℕ), q=2 ∨ q=109 ∨ q=194225111 := by decide +kernel
    rcases tab q hq with rfl|rfl|rfl
    · exact p2
    · exact p109
    · exact p194225111
  · decide +kernel
set_option maxRecDepth 4096 in
theorem prime_tail : Nat.Prime 59677542346575067 := by
  apply Pratt.certify 59677542346575067 2 56 [2,3,58727,169364296793] (by decide) (by decide +kernel) (by decide +kernel)
  · intro q hq
    have tab : ∀q∈([2,3,58727,169364296793] : List ℕ), q=2 ∨ q=3 ∨ q=58727 ∨ q=169364296793 := by decide +kernel
    rcases tab q hq with rfl|rfl|rfl|rfl
    · exact p2
    · exact p3
    · exact p58727
    · exact p169364296793
  · decide +kernel

end OMA.Quadratic19.EcppLeaf




/- Checked elliptic-curve additions modulo an unproved natural number.

The arithmetic and reduction lemmas below are adapted from HexECPP/Affine.lean
and HexECPPTheory/Reduction.lean. Copyright (c) 2026 Lean FRO, LLC.
Author: Kim Morrison. Apache License, Version 2.0. The source archive includes
the upstream license, source revisions and the local changes. -/

namespace Hex.ECPP

/-- Coordinates used when checking a primality certificate's scalar
multiplication: either the point at infinity or a finite pair of natural
numbers. Curve membership and reduced coordinates are checked separately. -/
inductive Point where
  | infinity
  | affine (x y : Nat)
deriving Repr, BEq, DecidableEq

/-- Natural subtraction interpreted modulo `n`, for canonical operands. -/
def modSub (n a b : Nat) : Nat := (a % n + n - b % n) % n

/-- The equation of the short Weierstrass curve. -/
def onCurve (n a b x y : Nat) : Bool :=
  (y * y) % n == (x * x * x + a * x + b) % n

/-- A canonical point has both coordinates below the modulus. -/
def Point.canonical (n : Nat) : Point → Bool
  | .infinity => true
  | .affine x y => x < n && y < n

/-- Infinity belongs to every short curve; finite points satisfy its equation. -/
def Point.onCurve (n a b : Nat) : Point → Bool
  | .infinity => true
  | .affine x y => Hex.ECPP.onCurve n a b x y

/-- Complete one division branch, consuming exactly one inverse witness. -/
def addWithInverse (n x₁ y₁ x₂ d v : Nat)
    (inverses : List Nat) : Option (Point × List Nat) := do
  let u :: rest := inverses | none
  if !(u < n && d * u % n == 1) then none
  else
    let slope := v * u % n
    let x₃ := modSub n (modSub n (slope * slope % n) x₁) x₂
    let y₃ := modSub n (slope * (modSub n x₁ x₃) % n) y₁
    some (.affine x₃ y₃, rest)

/-- Partial affine addition with explicit inverse witnesses. -/
def add? (n a : Nat) (P Q : Point) (inverses : List Nat) :
    Option (Point × List Nat) :=
  match P, Q with
  | .infinity, Q => some (Q, inverses)
  | P, .infinity => some (P, inverses)
  | .affine x₁ y₁, .affine x₂ y₂ =>
    if x₁ == x₂ then
      if (y₁ + y₂) % n == 0 then some (.infinity, inverses)
      else if y₁ == y₂ then
        addWithInverse n x₁ y₁ x₂ (2 * y₁ % n)
          ((3 * x₁ * x₁ + a) % n) inverses
      else none
    else
      addWithInverse n x₁ y₁ x₂ (modSub n x₂ x₁)
        (modSub n y₂ y₁) inverses

/-- Replay accepts only canonical points on the supplied curve after each
addition. This makes both arithmetic invariants local, executable checks. -/
def checkedAdd? (n a b : Nat) (P Q : Point) (inverses : List Nat) :
    Option (Point × List Nat) := do
  let (R, rest) ← add? n a P Q inverses
  if R.canonical n && R.onCurve n a b then some (R, rest) else none

/-- Accepted checked additions satisfy the raw branch and both local arithmetic invariants. -/
theorem checkedAdd_facts {n a b : Nat} {P Q R : Point}
    {ws rest : List Nat}
    (h : checkedAdd? n a b P Q ws = some (R, rest)) :
    add? n a P Q ws = some (R, rest) ∧
      R.canonical n = true ∧ R.onCurve n a b = true := by
  unfold checkedAdd? at h
  cases hadd : add? n a P Q ws with
  | none => simp [hadd] at h
  | some pair =>
      rcases pair with ⟨S, tail⟩
      simp [hadd] at h
      rcases h with ⟨⟨hcan, hcurve⟩, rfl, rfl⟩
      exact ⟨rfl, hcan, hcurve⟩

/-- Modular subtraction returns a canonical residue for a positive modulus. -/
theorem modSub_lt {n a b : Nat} (hn : 0 < n) : modSub n a b < n := by
  exact Nat.mod_lt _ hn

/-- A successful division branch returns canonical coordinates. -/
theorem addWithInverse_canonical {n x₁ y₁ x₂ d v : Nat}
    {ws rest : List Nat} {R : Point} (hn : 0 < n)
    (h : addWithInverse n x₁ y₁ x₂ d v ws = some (R, rest)) :
    R.canonical n = true := by
  unfold addWithInverse at h
  cases ws with
  | nil => simp at h
  | cons u tail =>
    simp only at h
    split at h
    · simp at h
    · cases h
      simp [Point.canonical, modSub_lt hn]

/-- A successful division branch used exactly the next checked witness. -/
theorem addWithInverse_spec {n x₁ y₁ x₂ d v : Nat}
    {ws rest : List Nat} {R : Point}
    (h : addWithInverse n x₁ y₁ x₂ d v ws = some (R, rest)) :
    ∃ u, ws = u :: rest ∧ u < n ∧ d * u % n = 1 ∧
      R = .affine
        (modSub n (modSub n ((v * u % n) * (v * u % n) % n) x₁) x₂)
        (modSub n ((v * u % n) *
          (modSub n x₁ (modSub n (modSub n ((v * u % n) * (v * u % n) % n) x₁) x₂)) % n) y₁) := by
  cases ws with
  | nil => simp [addWithInverse] at h
  | cons u tail =>
    by_cases hu : u < n ∧ d * u % n = 1
    · have hbool : (u < n && d * u % n == 1) = true := by
        simp [hu.1, hu.2]
      simp only [addWithInverse, hbool, Bool.not_true, Bool.false_eq_true,
        ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at h
      rcases h with ⟨rfl, rfl⟩
      exact ⟨u, rfl, hu.1, hu.2, rfl⟩
    · have hbool : (u < n && d * u % n == 1) = false := by
        by_cases lt : u < n
        · have unavailable : d * u % n ≠ 1 := fun equal => hu ⟨lt,equal⟩
          simp [lt,unavailable]
        · simp [lt]
      simp [addWithInverse, hbool] at h

end Hex.ECPP

namespace Hex.ECPP

open WeierstrassCurve

/-- The short Weierstrass curve supplied by an ECPP step, reduced modulo `p`. -/
def shortCurve (p a b : ℕ) : WeierstrassCurve (ZMod p) :=
  ⟨0, 0, 0, a, b⟩

/-- The checker's short curve has zero coefficients `a₁`, `a₂` and `a₃`. -/
instance shortCurveIsShortNF (p a b : ℕ) : (shortCurve p a b).IsShortNF :=
  ⟨rfl, rfl, rfl⟩

/-- The checker coprimality guard excludes characteristics two and three. -/
theorem prime_divisor_gt_three {p n : ℕ} (prime : p.Prime) (hp : p ∣ n)
    (hmod : n % 6 = 1 ∨ n % 6 = 5) : 3 < p := by
  have hp2 := prime.two_le
  by_contra h
  have hsmall : p = 2 ∨ p = 3 := by omega
  rcases hsmall with rfl | rfl
  · obtain ⟨k, rfl⟩ := hp
    rcases hmod with hmod | hmod <;> omega
  · obtain ⟨k, rfl⟩ := hp
    rcases hmod with hmod | hmod <;> omega

/-- Reduction modulo a multiple of `p` preserves the residue in `ZMod p`. -/
theorem cast_mod {p n : ℕ} (hp : p ∣ n) (t : ℕ) :
    ((t % n : ℕ) : ZMod p) = t := by
  exact (ZMod.natCast_eq_natCast_iff _ _ p).mpr
    ((Nat.mod_modEq t n).of_dvd hp)

/-- The checker's natural modular subtraction is field subtraction after
reduction at any prime divisor. -/
theorem cast_modSub {p n : ℕ} (hp : p ∣ n) (hn : 0 < n) (a b : ℕ) :
    ((modSub n a b : ℕ) : ZMod p) = (a : ZMod p) - b := by
  have hle : b % n ≤ a % n + n := by
    have hb := Nat.mod_lt b hn
    omega
  simp only [modSub, cast_mod hp, Nat.cast_sub hle, Nat.cast_add]
  rw [(ZMod.natCast_eq_zero_iff n p).mpr hp]
  ring

/-- A consumed inverse witness is an actual inverse in every prime residue field. -/
theorem inverse_witness {p n d u : ℕ} [Fact p.Prime] (hp : p ∣ n)
    (h : d * u % n = 1) : (u : ZMod p) = (d : ZMod p)⁻¹ := by
  have hdu := congrArg (fun t : ℕ => (t : ZMod p)) h
  simp only [cast_mod hp, Nat.cast_mul, Nat.cast_one] at hdu
  exact eq_inv_of_mul_eq_one_left (by simpa only [mul_comm] using hdu)

/-- The coordinates produced by a checked division branch are the field
secant or tangent formulas over every prime divisor. -/
theorem addWithInverse_reduced {p n x₁ y₁ x₂ d v : ℕ} [Fact p.Prime]
    {ws rest : List ℕ} {R : Point} (hp : p ∣ n) (hn : 0 < n)
    (h : addWithInverse n x₁ y₁ x₂ d v ws = some (R, rest)) :
    ∃ X Y : ℕ, R = .affine X Y ∧
      (X : ZMod p) = ((v : ZMod p) / d) ^ 2 - x₁ - x₂ ∧
      (Y : ZMod p) = ((v : ZMod p) / d) * ((x₁ : ZMod p) - X) - y₁ := by
  obtain ⟨u, _, _, hdu, rfl⟩ := addWithInverse_spec h
  let s := v * u % n
  let X := modSub n (modSub n (s * s % n) x₁) x₂
  let Y := modSub n (s * (modSub n x₁ X) % n) y₁
  have hs : (s : ZMod p) = (v : ZMod p) / d := by
    dsimp [s]
    rw [cast_mod hp, Nat.cast_mul, inverse_witness hp hdu, div_eq_mul_inv]
  refine ⟨X, Y, rfl, ?_, ?_⟩
  · dsimp [X]
    rw [cast_modSub hp hn, cast_modSub hp hn, cast_mod hp, Nat.cast_mul, hs]
    ring
  · dsimp [Y]
    rw [cast_modSub hp hn, cast_mod hp, Nat.cast_mul, cast_modSub hp hn, hs]

/-- A checked raw point lies on the reduced short curve. -/
theorem onCurve_reduced {p n a b x y : ℕ} (hp : p ∣ n)
    (h : onCurve n a b x y = true) :
    (shortCurve p a b).toAffine.Equation (x : ZMod p) (y : ZMod p) := by
  have heq : (y * y) % n = (x * x * x + a * x + b) % n := by
    simpa only [onCurve, beq_iff_eq] using h
  have heq' := congrArg (fun t : ℕ => (t : ZMod p)) heq
  simp only [cast_mod hp, Nat.cast_mul, Nat.cast_add] at heq'
  rw [WeierstrassCurve.Affine.equation_iff]
  dsimp [shortCurve]
  simp only [zero_mul, add_zero]
  calc
    (y : ZMod p) ^ 2 = y * y := by ring
    _ = x * x * x + (a : ZMod p) * x + b := heq'
    _ = x ^ 3 + (a : ZMod p) * x + b := by ring

/-- The checked discriminant inverse makes the reduced short curve nonsingular. -/
theorem shortCurve_elliptic {p n a b inv : ℕ} (prime : p.Prime)
    (hp3 : 3 < p) (hp : p ∣ n)
    (h : ((4 * a * a * a + 27 * b * b) * inv) % n = 1) :
    (shortCurve p a b).toAffine.IsElliptic := by
  have : Fact p.Prime := ⟨prime⟩
  have hcast := congrArg (fun t : ℕ => (t : ZMod p)) h
  simp only [cast_mod hp, Nat.cast_mul, Nat.cast_add, Nat.cast_one] at hcast
  have hfactor : (4 * (a : ZMod p) ^ 3 + 27 * (b : ZMod p) ^ 2) * inv = 1 := by
    calc
      _ = (4 * (a : ZMod p) * a * a + 27 * (b : ZMod p) * b) * inv := by ring
      _ = 1 := hcast
  have hD : (4 * (a : ZMod p) ^ 3 + 27 * (b : ZMod p) ^ 2) ≠ 0 := by
    intro hz
    have hzero : (0 : ZMod p) = 1 := by simpa only [hz, zero_mul] using hfactor
    exact zero_ne_one hzero
  have h16 : (16 : ZMod p) ≠ 0 := by
    intro hz
    have hdiv : p ∣ 16 := (ZMod.natCast_eq_zero_iff 16 p).mp hz
    have hpow : p ∣ 2 ^ 4 := by simpa using hdiv
    have h2 : p ∣ 2 := prime.dvd_of_dvd_pow hpow
    have : p ≤ 2 := Nat.le_of_dvd (by omega) h2
    omega
  apply (WeierstrassCurve.isElliptic_iff (shortCurve p a b)).2
  rw [WeierstrassCurve.Δ_of_isShortNF]
  dsimp [shortCurve]
  have hne : (-16 * (4 * (a : ZMod p) ^ 3 + 27 * (b : ZMod p) ^ 2)) ≠ 0 :=
    mul_ne_zero (neg_ne_zero.mpr h16) hD
  exact isUnit_iff_ne_zero.mpr hne

/-- A raw point represents an actual nonsingular affine point after reducing
its coordinates into a prime field. -/
def Point.Rep (p a b : ℕ) (raw : Point)
    (P : (shortCurve p a b).toAffine.Point) : Prop :=
  match raw with
  | .infinity => P = 0
  | .affine x y =>
      ∃ h : (shortCurve p a b).toAffine.Nonsingular (x : ZMod p) (y : ZMod p),
        P = .some _ _ h

/-- The checked starting point represents a nonidentity group element over
every prime divisor of the candidate. -/
theorem startingPoint_rep {p n a b x y inv : ℕ} (prime : p.Prime)
    (hp3 : 3 < p) (hp : p ∣ n)
    (hdisc : ((4 * a * a * a + 27 * b * b) * inv) % n = 1)
    (hcurve : onCurve n a b x y = true) :
    ∃ P : (shortCurve p a b).toAffine.Point,
      (Point.affine x y).Rep p a b P ∧ P ≠ 0 := by
  have : Fact p.Prime := ⟨prime⟩
  have : (shortCurve p a b).toAffine.IsElliptic :=
    shortCurve_elliptic prime hp3 hp hdisc
  have heq := onCurve_reduced hp hcurve
  have hnon : (shortCurve p a b).toAffine.Nonsingular (x : ZMod p) (y : ZMod p) :=
    (WeierstrassCurve.Affine.equation_iff_nonsingular).mp heq
  refine ⟨.some _ _ hnon, ⟨hnon, rfl⟩, ?_⟩
  exact WeierstrassCurve.Affine.Point.some_ne_zero hnon

/-- The witness quotient in the distinct-abscissa branch is Mathlib's
secant slope. -/
theorem secant_slope {p n a b x₁ y₁ x₂ y₂ : ℕ} [Fact p.Prime]
    (hp : p ∣ n) (hn : 0 < n) (hne : (x₁ : ZMod p) ≠ x₂) :
    (shortCurve p a b).toAffine.slope x₁ x₂ y₁ y₂ =
      ((modSub n y₂ y₁ : ℕ) : ZMod p) /
        ((modSub n x₂ x₁ : ℕ) : ZMod p) := by
  rw [WeierstrassCurve.Affine.slope, if_neg hne,
    cast_modSub hp hn, cast_modSub hp hn]
  have hy : (y₁ : ZMod p) - y₂ = -((y₂ : ZMod p) - y₁) := by ring
  have hx : (x₁ : ZMod p) - x₂ = -((x₂ : ZMod p) - x₁) := by ring
  rw [hy, hx]
  simp only [div_neg, neg_div, neg_neg]

/-- The witness quotient in the equal-point branch is Mathlib's tangent
slope. The inverse witness excludes a vertical tangent in every field. -/
theorem tangent_slope {p n a b x y u : ℕ} [Fact p.Prime]
    (hp : p ∣ n)
    (hu : (2 * y % n) * u % n = 1) :
    (shortCurve p a b).toAffine.slope x x y y =
      (((3 * x * x + a) % n : ℕ) : ZMod p) /
        (((2 * y) % n : ℕ) : ZMod p) := by
  have hdu := congrArg (fun t : ℕ => (t : ZMod p)) hu
  simp only [cast_mod hp, Nat.cast_mul, Nat.cast_one] at hdu
  have h2y : (2 : ZMod p) * y ≠ 0 := by
    intro hz
    simp [hz] at hdu
  have hne : (y : ZMod p) ≠ (shortCurve p a b).toAffine.negY x y := by
    intro hy
    simp only [WeierstrassCurve.Affine.negY, shortCurve, zero_mul,
      sub_zero] at hy
    apply h2y
    have hsum : (y : ZMod p) + y = 0 := by
      nth_rw 1 [hy]
      exact neg_add_cancel _
    simpa only [two_mul] using hsum
  rw [WeierstrassCurve.Affine.slope, if_pos rfl, if_neg hne,
    cast_mod hp, cast_mod hp]
  simp only [WeierstrassCurve.Affine.negY, shortCurve, zero_mul,
    sub_zero, Nat.cast_add, Nat.cast_mul]
  congr 1 <;> ring

/-- If raw coordinates equal Mathlib's affine addition formulas, they
represent the actual group sum. -/
theorem formula_rep {p a b x₁ y₁ x₂ y₂ X Y : ℕ} [Fact p.Prime]
    (h₁ : (shortCurve p a b).toAffine.Nonsingular (x₁ : ZMod p) (y₁ : ZMod p))
    (h₂ : (shortCurve p a b).toAffine.Nonsingular (x₂ : ZMod p) (y₂ : ZMod p))
    (hxy : ¬((x₁ : ZMod p) = x₂ ∧
      (y₁ : ZMod p) = (shortCurve p a b).toAffine.negY x₂ y₂))
    (hx : (X : ZMod p) = (shortCurve p a b).toAffine.addX x₁ x₂
      ((shortCurve p a b).toAffine.slope x₁ x₂ y₁ y₂))
    (hy : (Y : ZMod p) = (shortCurve p a b).toAffine.addY x₁ x₂ y₁
      ((shortCurve p a b).toAffine.slope x₁ x₂ y₁ y₂)) :
    (Point.affine X Y).Rep p a b
      (.some _ _ h₁ + .some _ _ h₂) := by
  have hsum := (shortCurve p a b).toAffine.nonsingular_add h₁ h₂ hxy
  have hXY : (shortCurve p a b).toAffine.Nonsingular (X : ZMod p) (Y : ZMod p) := by
    rw [hx, hy]
    exact hsum
  refine ⟨hXY, ?_⟩
  rw [WeierstrassCurve.Affine.Point.add_some hxy]
  simp only [← hx, ← hy]

/-- A checked secant branch is the actual affine group sum in every prime
residue field. -/
theorem secant_rep {p n a b x₁ y₁ x₂ y₂ : ℕ} [Fact p.Prime]
    {ws rest : List ℕ} {R : Point} (hp : p ∣ n) (hn : 0 < n)
    (h₁ : (shortCurve p a b).toAffine.Nonsingular (x₁ : ZMod p) (y₁ : ZMod p))
    (h₂ : (shortCurve p a b).toAffine.Nonsingular (x₂ : ZMod p) (y₂ : ZMod p))
    (h : addWithInverse n x₁ y₁ x₂ (modSub n x₂ x₁)
      (modSub n y₂ y₁) ws = some (R, rest)) :
    R.Rep p a b (.some _ _ h₁ + .some _ _ h₂) := by
  obtain ⟨u, _, _, hdu, _⟩ := addWithInverse_spec h
  have hduF := congrArg (fun t : ℕ => (t : ZMod p)) hdu
  simp only [cast_mod hp, Nat.cast_mul, Nat.cast_one,
    cast_modSub hp hn] at hduF
  have hneq : (x₁ : ZMod p) ≠ x₂ := by
    intro heq
    have hz : (x₂ : ZMod p) - x₁ = 0 := sub_eq_zero.mpr heq.symm
    rw [hz] at hduF
    simp at hduF
  obtain ⟨X, Y, rfl, hx, hy⟩ := addWithInverse_reduced hp hn h
  have hslope := secant_slope (a := a) (b := b)
    (x₁ := x₁) (y₁ := y₁) (x₂ := x₂) (y₂ := y₂) hp hn hneq
  have hxF : (X : ZMod p) = (shortCurve p a b).toAffine.addX x₁ x₂
      ((shortCurve p a b).toAffine.slope x₁ x₂ y₁ y₂) := by
    rw [hslope]
    simpa only [WeierstrassCurve.Affine.addX, shortCurve,
      zero_mul, add_zero, zero_sub, sub_zero] using hx
  have hyF : (Y : ZMod p) = (shortCurve p a b).toAffine.addY x₁ x₂ y₁
      ((shortCurve p a b).toAffine.slope x₁ x₂ y₁ y₂) := by
    rw [hslope]
    simp only [WeierstrassCurve.Affine.addY,
      WeierstrassCurve.Affine.negAddY, WeierstrassCurve.Affine.negY]
    have hxF' := hxF
    rw [hslope] at hxF'
    rw [← hxF']
    dsimp [shortCurve]
    simp only [zero_mul, sub_zero]
    ring_nf at hy ⊢
    exact hy
  exact formula_rep h₁ h₂ (fun hxy => hneq hxy.1) hxF hyF

/-- A checked tangent branch is the actual affine group sum in every prime
residue field. -/
theorem tangent_rep {p n a b x y : ℕ} [Fact p.Prime]
    {ws rest : List ℕ} {R : Point} (hp : p ∣ n) (hn : 0 < n)
    (hpoint : (shortCurve p a b).toAffine.Nonsingular (x : ZMod p) (y : ZMod p))
    (h : addWithInverse n x y x (2 * y % n)
      ((3 * x * x + a) % n) ws = some (R, rest)) :
    R.Rep p a b (.some _ _ hpoint + .some _ _ hpoint) := by
  obtain ⟨u, _, _, hdu, _⟩ := addWithInverse_spec h
  have hduF := congrArg (fun t : ℕ => (t : ZMod p)) hdu
  simp only [cast_mod hp, Nat.cast_mul, Nat.cast_one] at hduF
  have hne : (y : ZMod p) ≠ (shortCurve p a b).toAffine.negY x y := by
    intro heq
    simp only [WeierstrassCurve.Affine.negY, shortCurve, zero_mul,
      sub_zero] at heq
    have hz : (2 : ZMod p) * y = 0 := by
      have hsum : (y : ZMod p) + y = 0 := by
        nth_rw 1 [heq]
        exact neg_add_cancel _
      simpa only [two_mul] using hsum
    norm_num only [Nat.cast_ofNat] at hduF
    rw [hz] at hduF
    simp at hduF
  obtain ⟨X, Y, rfl, hx, hy⟩ := addWithInverse_reduced hp hn h
  have hslope := tangent_slope (a := a) (b := b) (x := x) (y := y) hp hdu
  have hxF : (X : ZMod p) = (shortCurve p a b).toAffine.addX x x
      ((shortCurve p a b).toAffine.slope x x y y) := by
    rw [hslope]
    simpa only [WeierstrassCurve.Affine.addX, shortCurve,
      zero_mul, add_zero, zero_sub, sub_zero] using hx
  have hyF : (Y : ZMod p) = (shortCurve p a b).toAffine.addY x x y
      ((shortCurve p a b).toAffine.slope x x y y) := by
    rw [hslope]
    simp only [WeierstrassCurve.Affine.addY,
      WeierstrassCurve.Affine.negAddY, WeierstrassCurve.Affine.negY]
    have hxF' := hxF
    rw [hslope] at hxF'
    rw [← hxF']
    dsimp [shortCurve]
    simp only [zero_mul, sub_zero]
    ring_nf at hy ⊢
    exact hy
  exact formula_rep hpoint hpoint (fun hxy => hne hxy.2) hxF hyF

/-- Every accepted raw addition agrees with Mathlib's group law after
reduction to a prime divisor. -/
theorem add_rep {p n a b : ℕ} [Fact p.Prime] (hp : p ∣ n) (hn : 0 < n)
    {P Q R : Point} {U V : (shortCurve p a b).toAffine.Point}
    {ws rest : List ℕ} (hP : P.Rep p a b U) (hQ : Q.Rep p a b V)
    (h : add? n a P Q ws = some (R, rest)) :
    R.Rep p a b (U + V) := by
  cases P with
  | infinity =>
    simp only [Point.Rep] at hP
    simp only [add?] at h
    cases h
    simpa [hP] using hQ
  | affine x₁ y₁ =>
    cases Q with
    | infinity =>
      simp only [Point.Rep] at hQ
      simp only [add?] at h
      cases h
      simpa [hQ] using hP
    | affine x₂ y₂ =>
      obtain ⟨h₁, rfl⟩ := hP
      obtain ⟨h₂, rfl⟩ := hQ
      by_cases hx : x₁ = x₂
      · subst x₂
        by_cases hzero : (y₁ + y₂) % n = 0
        · have hfield := congrArg (fun t : ℕ => (t : ZMod p)) hzero
          simp only [cast_mod hp, Nat.cast_add, Nat.cast_zero] at hfield
          have hy : (y₁ : ZMod p) =
              (shortCurve p a b).toAffine.negY x₁ y₂ := by
            simp only [WeierstrassCurve.Affine.negY, shortCurve,
              zero_mul, sub_zero]
            exact eq_neg_of_add_eq_zero_left hfield
          have hgroup := WeierstrassCurve.Affine.Point.add_of_Y_eq
            (h₁ := h₁) (h₂ := h₂) rfl hy
          simp [add?, hzero] at h
          rcases h with ⟨rfl, rfl⟩
          simp [Point.Rep, hgroup]
        · by_cases hy : y₁ = y₂
          · subst y₂
            have h' : addWithInverse n x₁ y₁ x₁ (2 * y₁ % n)
                ((3 * x₁ * x₁ + a) % n) ws = some (R, rest) := by
              simpa [add?, hzero] using h
            exact tangent_rep hp hn h₁ h'
          · simp [add?, hzero, hy] at h
      · have h' : addWithInverse n x₁ y₁ x₂ (modSub n x₂ x₁)
            (modSub n y₂ y₁) ws = some (R, rest) := by
          simpa [add?, hx] using h
        exact secant_rep hp hn h₁ h₂ h'

end Hex.ECPP


/-
The elementary two-per-abscissa bound for nonsingular points on any
Weierstrass curve over a finite field, including the point at infinity.
-/
namespace OMA.ECPPCard
open Finset

theorem curve_card {K : Type*} [Field K] [Fintype K] (E : WeierstrassCurve K) :
    Nat.card E.toAffine.Point ≤ 2 * Fintype.card K + 1 := by
  classical
  let W := E.toAffine
  have fiber (x : K) : Fintype.card {y : K // W.Nonsingular x y} ≤ 2 := by
    rw [Fintype.card_subtype]
    by_cases ex : ∃y, W.Nonsingular x y
    · obtain ⟨r,hr⟩ := ex
      have small : (univ.filter (fun y => W.Nonsingular x y)) ⊆ {r,W.negY x r} := by
        intro y hy
        simpa only [mem_insert,mem_singleton] using
          WeierstrassCurve.Affine.Y_eq_of_X_eq (mem_filter.mp hy).2.1 hr.1 rfl
      exact (card_le_card small).trans card_le_two
    · have empty : univ.filter (fun y => W.Nonsingular x y)=∅ := by
        apply eq_empty_iff_forall_notMem.mpr
        intro y h
        exact ex ⟨y,(mem_filter.mp h).2⟩
      simp [empty]
  have affine : Nat.card {v : K×K // W.Nonsingular v.1 v.2} ≤ 2*Fintype.card K := by
    rw [Nat.card_congr (Equiv.subtypeProdEquivSigmaSubtype W.Nonsingular), Nat.card_eq_fintype_card,
      Fintype.card_sigma]
    calc
      _ ≤ ∑ _ : K, 2 := sum_le_sum (fun x _ => fiber x)
      _ = _ := by simp [mul_comm]
  change Nat.card W.Point ≤ _
  rw [Nat.card_congr W.nonsingularPointEquiv]
  change Nat.card (Option {v : K×K // W.Nonsingular v.1 v.2})≤_
  rw [Finite.card_option]
  omega

theorem zmod_card {p : ℕ} [Fact p.Prime] (E : WeierstrassCurve (ZMod p)) :
    Nat.card E.toAffine.Point ≤ 2*p+1 := by
  simpa only [ZMod.card] using curve_card E

theorem prime_le_card {G : Type*} [AddGroup G] [Finite G] {q : ℕ} (prime : q.Prime)
    {P : G} (nz : P ≠ 0) (kill : q • P = 0) : q≤Nat.card G := by
  let : Fact q.Prime := ⟨prime⟩
  have order : addOrderOf P=q := addOrderOf_eq_prime kill nz
  exact Nat.le_of_dvd (Finite.card_pos) (order ▸ addOrderOf_dvd_natCard P)

theorem point_prime_bound {p q : ℕ} [Fact p.Prime] (E : WeierstrassCurve (ZMod p))
    (prime : q.Prime) (P : E.toAffine.Point) (nz : P≠0) (kill : q • P=0) :
    q ≤ Nat.card E.toAffine.Point ∧ q ≤ 2*p+1 := by
  classical
  let : Finite E.toAffine.Point := Finite.of_equiv
    (Option {xy : ZMod p × ZMod p // E.toAffine.Nonsingular xy.1 xy.2})
    E.toAffine.nonsingularPointEquiv.symm
  have bound := prime_le_card prime nz kill
  exact ⟨bound,bound.trans (zmod_card E)⟩

/-- A nonzero point killed by a sufficiently large prime over every small
prime residue field certifies primality of the integer. -/
theorem prime_of_points {N q : ℕ} (Npos : 1<N) (prime : q.Prime)
    (size : 2*Nat.sqrt N+1<q)
    (witness : ∀p : ℕ, (hp : p.Prime) → p∣N → p≤Nat.sqrt N →
      letI : Fact p.Prime := ⟨hp⟩
      ∃E : WeierstrassCurve (ZMod p), ∃P : E.toAffine.Point, P≠0 ∧ q • P=0) :
    N.Prime := by
  by_contra bad
  have hp := Nat.minFac_prime (show N≠1 by omega)
  have small := Nat.le_sqrt'.2 (Nat.minFac_sq_le_self (by omega) bad)
  let : Fact N.minFac.Prime := ⟨hp⟩
  obtain ⟨E,P,nz,kill⟩ := witness N.minFac hp (Nat.minFac_dvd N) small
  have lim := (point_prime_bound E prime P nz kill).2
  omega

end OMA.ECPPCard



/- Compact elliptic certificates with simultaneous inversion.
The replay lemmas are adapted from HexECPP and HexECPPTheory by Kim Morrison,
copyright (c) 2026 Lean FRO, LLC, Apache License Version 2.0. -/
namespace Hex.ECPP

def bitWidth (n : ℕ) := n.log2+1
theorem boundWidth (n : ℕ) : n < 2^(bitWidth n) := by
  by_cases zero : n=0
  · simp [zero,bitWidth]
  · exact (Nat.log2_lt zero).mp (Nat.lt_succ_self _)

def replayBits (n a b q : Nat) (Q : Point) :
    (bits : Nat) → Point → List Nat → Option (Point × List Nat)
  | 0, R, inverses => some (R, inverses)
  | bits + 1, R, inverses => do
      let (D, inverses) ← checkedAdd? n a b R R inverses
      let (S, inverses) ←
        if q.testBit bits then checkedAdd? n a b D Q inverses
        else some (D, inverses)
      replayBits n a b q Q bits S inverses

/-- Calculate `q • Q` by binary doubling and addition modulo `n`, verifying
the supplied inverse for every division. Return the resulting point and any
unused inverses, or `none` if a required arithmetic check fails. -/
def replay (n a b q : Nat) (Q : Point) (inverses : List Nat) :
    Option (Point × List Nat) :=
  replayBits n a b q Q (bitWidth q) .infinity inverses

theorem bit_mod_succ (q k : Nat) :
    q % 2 ^ (k + 1) =
      q % 2 ^ k + (q.testBit k).toNat * 2 ^ k := by
  rw [Nat.mod_pow_succ, Nat.toNat_testBit, Nat.mul_comm]

theorem replayBits_rep {p n a b q : ℕ} [Fact p.Prime] (hp : p ∣ n) (hn : 0 < n)
    (Q : Point) (V : (shortCurve p a b).toAffine.Point)
    (hQ : Q.Rep p a b V) :
    ∀ (k : ℕ) {R S : Point} {ws rest : List ℕ}
      (U : (shortCurve p a b).toAffine.Point),
      R.Rep p a b U → replayBits n a b q Q k R ws = some (S, rest) →
      S.Rep p a b ((2 ^ k) • U + (q % 2 ^ k) • V)
  | 0, R, S, ws, rest, U, hR, h => by
      simp only [replayBits, Option.some.injEq, Prod.mk.injEq] at h
      rcases h with ⟨rfl, rfl⟩
      simpa [Nat.mod_one] using hR
  | k + 1, R, S, ws, rest, U, hR, h => by
      cases hD : checkedAdd? n a b R R ws with
      | none => simp [replayBits, hD] at h
      | some pair =>
        rcases pair with ⟨D, ws₁⟩
        have hDrep := add_rep hp hn hR hR (checkedAdd_facts hD).1
        cases hbit : q.testBit k with
        | false =>
          have hrec : replayBits n a b q Q k D ws₁ = some (S, rest) := by
            simpa [replayBits, hD, hbit] using h
          have hrecRep := replayBits_rep hp hn Q V hQ k (U + U) hDrep hrec
          have hscalar : (2 ^ k) • (U + U) + (q % 2 ^ k) • V =
              (2 ^ (k + 1)) • U + (q % 2 ^ (k + 1)) • V := by
            rw [bit_mod_succ]
            simp [hbit, pow_succ, mul_nsmul, nsmul_add, two_nsmul]
          rw [← hscalar]
          exact hrecRep
        | true =>
          cases hT : checkedAdd? n a b D Q ws₁ with
          | none => simp [replayBits, hD, hbit, hT] at h
          | some pair =>
            rcases pair with ⟨T, ws₂⟩
            have hrec : replayBits n a b q Q k T ws₂ = some (S, rest) := by
              simpa [replayBits, hD, hbit, hT] using h
            have hTrep := add_rep hp hn hDrep hQ (checkedAdd_facts hT).1
            have hrecRep := replayBits_rep hp hn Q V hQ k
              ((U + U) + V) hTrep hrec
            have hscalar : (2 ^ k) • ((U + U) + V) + (q % 2 ^ k) • V =
                (2 ^ (k + 1)) • U + (q % 2 ^ (k + 1)) • V := by
              rw [bit_mod_succ]
              simp [hbit, pow_succ, mul_nsmul, nsmul_add, add_nsmul, two_nsmul]
              abel
            rw [← hscalar]
            exact hrecRep

/-- If the complete replay returns infinity, its field point is annihilated
by the child subject. -/
theorem replay_zero {p n a b q : ℕ} [Fact p.Prime] (hp : p ∣ n) (hn : 0 < n)
    (Q : Point) (V : (shortCurve p a b).toAffine.Point)
    (hQ : Q.Rep p a b V) {ws rest : List ℕ}
    (h : replay n a b q Q ws = some (.infinity, rest)) : q • V = 0 := by
  have hrep := replayBits_rep hp hn Q V hQ (bitWidth q)
    (R := .infinity) (S := .infinity) (ws := ws) (rest := rest)
    0 (by rfl) h
  change (2 ^ bitWidth q) • (0 : (shortCurve p a b).toAffine.Point) +
    (q % 2 ^ bitWidth q) • V = 0 at hrep
  simpa [Nat.mod_eq_of_lt (boundWidth q)] using hrep


end Hex.ECPP

namespace OMA.ECPP81219
open Hex.ECPP

/-- A simultaneous inverse is only a hint. Every resulting affine division
must still pass the independent point-addition checker. -/
inductive Homogeneous where
  | zero
  | point (x y z : ℕ)

structure Products where
  total : ℕ
  reverse : List (ℕ × ℕ × ℕ)

def projectAdd (n a : ℕ) (P Q : Homogeneous) (tr : Products) : Homogeneous × Products :=
  match P,Q with
  | .zero,T | T,.zero => (T,tr)
  | .point x y z,.point u v w =>
    let common := z*w%n
    let cross := modSub n (u*z) (x*w)
    if cross=0 && (y*w+v*z)%n=0 then (.zero,tr) else
      let num := if cross=0 then (3*x*x+a*z*z)%n else modSub n (v*z) (y*w)
      let den := if cross=0 then 2*y*z%n else cross
      let scale := if cross=0 then z*z%n else common
      let nx := modSub n (num*num*common) (den*den*(x*w+u*z))
      let dx := den*den*common%n
      let xx := nx*den*z%n
      let yy := modSub n (num*(modSub n (x*dx) (nx*z))) (den*y*dx)
      let zz := den*z*dx%n
      (.point xx yy zz,⟨tr.total*den%n,(tr.total,den,scale)::tr.reverse⟩)

def projectBits (n a q : ℕ) (Q : Homogeneous) : ℕ → Homogeneous → Products → Products
  | 0,_,tr => tr
  | k+1,R,tr =>
    let (D,td) := projectAdd n a R R tr
    let (S,ts) := if q.testBit k then projectAdd n a D Q td else (D,td)
    projectBits n a q Q k S ts

def invertBatch (n : ℕ) : ℕ → List (ℕ × ℕ × ℕ) → List ℕ → List ℕ
  | _,[],ws => ws
  | totalInv,(preceding,den,scale)::rest,ws =>
    invertBatch n (totalInv*den%n) rest ((totalInv*preceding*scale%n)::ws)

structure BatchRow where
  n : ℕ
  q : ℕ
  a : ℕ
  b : ℕ
  x : ℕ
  y : ℕ
  discInv : ℕ
  productInv : ℕ

def BatchRow.inverses (r : BatchRow) : List ℕ :=
  let trace := projectBits r.n r.a r.q (.point r.x r.y 1) (bitWidth r.q) .zero ⟨1,[]⟩
  invertBatch r.n r.productInv trace.reverse []

def BatchRow.Valid (r : BatchRow) : Prop :=
  1<r.n ∧ (r.n%6=1 ∨ r.n%6=5) ∧ 2*Nat.sqrt r.n+1<r.q ∧
  (4*r.a*r.a*r.a+27*r.b*r.b)*r.discInv%r.n=1 ∧ onCurve r.n r.a r.b r.x r.y=true ∧
  replay r.n r.a r.b r.q (.affine r.x r.y) r.inverses=some (.infinity,[])

instance (r : BatchRow) : Decidable r.Valid := by unfold BatchRow.Valid; infer_instance

theorem batch_prime {r : BatchRow} (hq : r.q.Prime) (ok : r.Valid) : r.n.Prime := by
  obtain ⟨hn,modulus,size,disc,eq,certificate⟩ := ok
  apply OMA.ECPPCard.prime_of_points hn hq size
  intro p hp divides _
  let : Fact p.Prime := ⟨hp⟩
  have characteristic := prime_divisor_gt_three hp divides modulus
  obtain ⟨P,rep,nonzero⟩ := startingPoint_rep hp characteristic divides disc eq
  have zero := replay_zero divides (by omega) _ P rep certificate
  exact ⟨shortCurve p r.a r.b,P,nonzero,zero⟩

end OMA.ECPP81219




/- Kernel-checked elliptic certificate chain using one inverse hint per curve. -/
namespace OMA.ECPP81219.R13Chain

open OMA.ECPP81219

def curve0 : BatchRow := ⟨17521803596554263326477829182447415414435279370992173091246850422212125803839054418990124454875297766573579748341543107410659783390537952508143165811461373533082194305913979927727330161606694702396946630108164897001760372083574687976756035661091044120899438640781313,13888127742210143572351385128747141943484054766056037496658592848043002636918369215750404398465248590582234496826384653146153363514084430002415062319117187563935541300377205792706800960845569382703209230327605803391645466195027110077183244023901025026188412607,8297542363147087061391417376392621895345957613710575068918683049014336761853557135718980246431709090144633119096802884874006183913162917223654909022271080099198216274751063335242632856381576335339093610162875080209245078710666593799303265525864975241854921284850065,6440425535078679516522844632794391054747662629653171430115761728746586966010134860097865932158934165214080877339125206885830295789948715516489206924640162587766215593816381031824863823956292602896445251136098349424153523327889568451804270659172868806689257010907752,1059324916350781980288423401696876757944711978339724993498326809262874267030381230208261563722641347281182948315759811727353949093148943686572874497041680274120107350157221586419526973780312148065117543142822916061516132308606309929411642309775852772666378231468599,8423878492826406096022594849553758376221445544846600132767638942386884632309463486741625365732460626825635534311744653632210210082389573972950334554383261867640893102803706532349808405765156217203775342185517401709022291963562579816277920656694074894773837545498249,2452330015420416731454423686143318847276954853232009751733726179127473411237652219439828784245780204164598526092955106486734448962258919485624655364046154884908381141954539813773793654519383389595468428662527444183064920779921644615426609461977022848154297267212414,2903253731033529165575880299086695807830948529198641110869091638538902538759157401355270114135190560536896564404241034097226180894067950436117925734670309225502772684176356754724332588322438603820691881814590125334577777436525929326947484820624798887876483963116931⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem curve0_valid : curve0.Valid := by decide +kernel

def curve1 : BatchRow := ⟨13888127742210143572351385128747141943484054766056037496658592848043002636918369215750404398465248590582234496826384653146153363514084430002415062319117187563935541300377205792706800960845569382703209230327605803391645466195027110077183244023901025026188412607,6797908831233550451469106768843437074637324897726890600420260816467451119392251206926287028127874983153320850135283726454309037451044161969257242474165850734089450908460819476017198797619297286139746153600082316337783590732130178127610119731057759662668431,13242224459093168502545414867182805872909087074653434714667124045742435543233320255989594735001353961263075805871622536613155061266254997685119364649109971436988288733619349539377364016895966572885406071909622798174011150865056106086752026481637915237833482745,3993083813365109941613876856558697199420548577594683522153356358714617168848991349923813459721018850143912055137232527059159382405251095679922503650931572002387537633878556121604853930905619145152855048132591151077264466345259668962753479585747604091159453562,3686785449880187257484983212762055362229499063626359220226629308671869364397109918708927654393611251113055888032328786202834783880585654359334411632310575410111983014439340111367891863915635037260638348770709130480051726178684058624248749149016528538359398269,11113955455762458943057902567911182236694188607810598563931891315712307434553106431417779307153904058737529813070693607383035835398288500683422804697963215727526519031579124374772661962358741826791757335475288049008387764711452084681747952000677455171569485681,10174527813082092848944735115289811154054414515355348272966282179002710487045817968576304674300250208072575061689770185108120933781910607597093646523614774671185023452326078390031603376748733522005414578608408962342321754776721171290835471517600860799550770644,11739928167061401106519500598734709304461015156717518230997080323583837840628058205288230682202506426497118039505015528517414989005843388439629726698864452776665256554786537394821666238042935894864800172390827938683359936753835355759160197675918193310220824920⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem curve1_valid : curve1.Valid := by decide +kernel

def curve2 : BatchRow := ⟨6797908831233550451469106768843437074637324897726890600420260816467451119392251206926287028127874983153320850135283726454309037451044161969257242474165850734089450908460819476017198797619297286139746153600082316337783590732130178127610119731057759662668431,1045671255381256799179988735401236282823769404357312813477966592288486558897439041213088298435298413036966751289845212498740045763174421517468400759344018045234939979833048074640578478781337180460051023818596485555957937956178045555818459084661220740859,6274152619708807246780047220237505725678043342627400089443050458627386910332995577249979394316273321266959687006132095201132264838468891303456521162864265243551428837432487994952858623003490767079802862161847233320220384432766881526124277526319297814355410,1292468029497411216023784877682395501789531076136834597252760610397473519215767516105254712755930136959348932158826644887413685161149777721835251938010426053363607835653867020589568916317823165442954980155598314369248305398804830235579153890464921639447801,5318428286161472736451392884644508334024408600793716835366499805850540347339964821907153758148718260547248818848060147455064461004061397026631631915335117488227083430674311432402861236160703159322262087577812729158872398416229770009755554766329343943484020,3789949074598020530698539988468328871883978028233525314459475411339146478413826084449089400575105246108150660206332365652344729922357478942938048200365576260760490151657664153804164119094723269000848286958063280799727746186910170083704991114072258203863454,2317748823142055606906504164963150055979806924687242042393687357315909955169387558797193060279811564406319286590250138447258708643767356722208523367905453089383142724331468127418669578413027319115476684375249377086496411504388739620545003482227538865516886,2328065733171954193696124445961988518741656517305625061322725593073199560001218490021856870302455579176800146212474549971828348781204228801167049369364835193825714079486629537843829182993959061146113569496796043734205737063040985778429209794222731311914443⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem curve2_valid : curve2.Valid := by decide +kernel

def curve3 : BatchRow := ⟨1045671255381256799179988735401236282823769404357312813477966592288486558897439041213088298435298413036966751289845212498740045763174421517468400759344018045234939979833048074640578478781337180460051023818596485555957937956178045555818459084661220740859,6376044240129614629146272776836806602583959782666541545597357270051747310350238056177367673385965933152236288352714710358171013560877870646623656814653969454709769218389823030180868343393683643103404391405069552608220460589444119596300617201279265161,701761091288796870555369898944437872605960509738355397266468229273330803383095381787407029715219073884487644423468178464230840964871162058116047622075020824921759795227696960400490756565479795806160924335348597512464539453933084034468439370150493655517,250093243743141012841122808445553330104995681237764640795510657028788237833260327258530485103825672016066824678838173909311322220661766111618277433785174696944833310640432715380494442615258566251813812467984791032917670716882901816824707757943870902203,205526432433280574955397555240954347527837313260173916452637244444485263106715753680601218640514640545056024921225181476001631827229003910090284494596209535717883867304274011717996657207619170437683554333770958889249000145099731386447790438189734401903,683450192731772870218955263441977355182018439745049358596888619102401104921971423396421125267904447139417414711116920687465828613244860975757191479746898697843901684686099781852458522991181837659558606485052474076726077091117691213167858681925839332768,608777999488114726884755210109629587514991543606662411415286710978217978087943027958485013222992065931848300938865335540384041879621638297063531492558771836861849476747914742151071602330932546246317899669939605480797821150856733302340839026457882367463,655777446930736890450449500621809038549190063085991397246640463070159259627680104833382915482417695932018775731867883567138248202474757053535841799768643976026783653242161353116865969308835868624716757352034750517048612025695530095565172985374883677660⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem curve3_valid : curve3.Valid := by decide +kernel

def curve4 : BatchRow := ⟨6376044240129614629146272776836806602583959782666541545597357270051747310350238056177367673385965933152236288352714710358171013560877870646623656814653969454709769218389823030180868343393683643103404391405069552608220460589444119596300617201279265161,218416008386533311305131182199268108298063234770559378290098382975709457125385614942531003630627140723842249978096238190141576128927090121565164836942048376179544194504867795700863471625390464238781691003213532454299143801805763583658469919,4590257082733467330867701942644306934029363109382769736226912967864257222334582583447386006673756915649155948200715671892696818927895346670737587189582921826700797399763078290481264338930886097916077940288784550200998084643397932263331272068330722963,4064247019620707159841058940965334261784663791968972119812036341054362029180590939567547859032944607672740630353912979504881344620782855081860566600208856122878414949480220261211273310699938464022313144483122392142798088161356056431731738211505863259,5781342598309764419053095174494436989660944964122460558231856636282723809232071322131623834415074037730851292884212608993766610042932432857219892667692810144230833056436431979259254092200459277581745088523384283387286160376803437611669815290715492631,3643272099604605604603990523791933029830748757982816152083135539987742873178298775982457757176617347091492032330722799694766944415741485630183172530925891801579907163610934367914133713258602620732218567651477786989477667179912499562591060177074952950,3971285695086303181106987401510653710388724655971173072239941931281436106971814142253005712575891728028207755347726359672283723175493299352132538453515895614596657216591750549503096375162240935004590162433631668237266218201080140418322980807770186966,3902129372610798202566459078467990374722255377516166257607943163813214463029218641889380705530192338659732142679268064803389857404195224133793458393211983216642294888443950348081177847055214864603275760801610953068227920404410503045249414912400343528⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem curve4_valid : curve4.Valid := by decide +kernel

def curve5 : BatchRow := ⟨218416008386533311305131182199268108298063234770559378290098382975709457125385614942531003630627140723842249978096238190141576128927090121565164836942048376179544194504867795700863471625390464238781691003213532454299143801805763583658469919,295556168317365779844561816237169294043387327159078996333015403214762458897680128474331534006261354159461772636124814872549856423422186214886437475108093339567859383817222125122030083543551972449802476332522990656019851500097250159354103,218416008386533311305131182199268108298063234770559378290098382975709457125385614942531003630627140723842249978096238190141576128927090121565164836942048376179544194504867795700863471625390464238781691003006754775190815773105569564445157919,36191251243309190333816863458093815778056469479424000,153992352785960980503712154722918338776502158285659685390911006711406378177881839614774200316337975820127374122746535262689300869572238055520006239141602016130955017814513672470939438124455467718975893808087340440592147539401626605503032929,59864974634167223808032538239851972403945868102223125509537490603358208305681859914053266624349139294063493466924622036913994777472091996534711122800423763995737883519740786929755826353072103685464659455080599518352715477827123111624368184,203745742139580880712916584849462145194757433797799809891419213732234159598407679375344113295210596925056544667453339599474684517822013361384186114136830999819689272885366374169760225152836294811461100290316043869925513235589062118980755891,110362200621560704903423837101656976649960966443899389413785334684474556870296576909227902645620670707935123955309801577820132315344902120758012133897742541116508997169965032612193445225786167138242824696352920388742165567725346843106816608⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem curve5_valid : curve5.Valid := by decide +kernel

def curve6 : BatchRow := ⟨295556168317365779844561816237169294043387327159078996333015403214762458897680128474331534006261354159461772636124814872549856423422186214886437475108093339567859383817222125122030083543551972449802476332522990656019851500097250159354103,4283422729237185215138577046915497015121555466073608642507469611808151578227248238758428029076251509557416994726446592713381280656010816360355901270960547757504271531364524817705769961463596139209240451033652043404954173474306232207547,238823751549566827355609474412679998879889703408444307967804239325235147741693004009739230657148154289350946986032343625553329698151951056568259176844603365149260452104931968847122834562867967351166133223342590969212053284486829019359546,239333031182605650401900222638841435896213497640228008426533918083713799191725713658684819206906087062680705139135676810209623631895885044087552174656931039689994754047712808541160021829258744019311446063924010157877572507662071462807255,25972160882291978271591845963272939842494083591923638178712192952673542433903012974367685924096668304499798847998225853363365457660662299637499793684913664506803506299543458679781226398870774033118553370864440797369130519027834331507067,245037583238819798521811847371617928417376496503635090128735711991898433071758029273551817231290770876687168692436662329059282359375283888869557630662443024011801049989703337997681660039361278142848054426673995679150127520678795176689678,105819874938690439348451279907876708987207916656453719909074615927261741127593039541894308861383306694466363067179197736070045403392137856816935852681823556460003750090259072635974331712915278068465332705993671287200214828328240733353194,165880103462473598754302862210881243991494153322457627387517504184820027268797199940617763881444626318327672027067547183598767256591289619337058159963893431503450380991573316702698669957052237540266544850875322333179568181906577880058444⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem curve6_valid : curve6.Valid := by decide +kernel

def curve7 : BatchRow := ⟨4283422729237185215138577046915497015121555466073608642507469611808151578227248238758428029076251509557416994726446592713381280656010816360355901270960547757504271531364524817705769961463596139209240451033652043404954173474306232207547,802139087872132062760033154853089328674448589152361169008889440413511531503230007258132589714653840741089324855139811249591716526628401846125814956332812543665071320711707377415289519940143603367069036367291535428496894420994879071,4283422729237185215138577046915497015121555466073608642507469611808151578227248238758428029076251509557416994726446592713381280656010816360355901270960547757504271531364524817705769961463596139209240451033652043404954173474302841112763,77986137112576,559748018175556949486538833773698965423416002644143366081754741082637167564342091470788829290390352558349200725592553747064050523379946785095663084771756466398274924229824894240825152292286262213468322372165242069373171370705078598256,3850380924663868878430125817277435711236201649285621299731238844526330524933187163445887916169536661776639570212208222437024047352836414819727182293888491779890687909434920021137246368962594807720349370387186669604238466984512285507674,3344555013852950449134959188182437281933600327739694477144700771797206565814426460843854375828264715173402543177762158095588934082777683203542260768317411330855613521931461481364135906360073061154131003649368657635529323540716520217202,2986634414125976372266495240759092586937849739075631481812593040399282182347035039135297166587460064055150168617804621307105839969438648733838545129337033336467785433250617077175550862164797431626832492995033818424820381303222532412652⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem curve7_valid : curve7.Valid := by decide +kernel

def curve8 : BatchRow := ⟨802139087872132062760033154853089328674448589152361169008889440413511531503230007258132589714653840741089324855139811249591716526628401846125814956332812543665071320711707377415289519940143603367069036367291535428496894420994879071,102378673268211781903845715757317634576281019561549852865919143095272699067519232760762080090152423561106136376669572617414765964150769571609763926951962481619082051365330491905517367708476978736713933971746394209697387291,583379830958756120596508270749252087890518359317753282635742280250703721455575765987720876667482848821148622702813584849994774580521954221794235359286150048194902897012739111713315115532820340220969443144390794155491451080829754853,54771738454248669479697785653563153918340415173155024557389964938719009397699720537748685011278528288940670758826780863493842952757404251415221883449283142158150489739056849353449100782647367044602289782872267262777555301680193248,559362710010108427618712054579343185903338834430610692692825423717084857609208869451920637294028039236016373822444086507149019157377292885877060250226027951529851268737455747283311438828690958492333265170772409712593470942950572849,133124271264665931623062292716859266596218750000460663275630873802887381559318329144062579481234430818655950084553775650420819696716887182413687765857411988543806555619813581052857200773467208736888502162212807511398072875131541029,104413683527722112766428857544406525982703235881942682115551470154401340334440454741388556605778692074890652307385691203691848952457163088493781027501290515696302342899612286322758963279391242257066395172764960491700379156575750926,655267099722942234864255554430224058802658072118792192576886910053991103370412821726576470484835955133814035760732304719185228092813796809631818649900051428757735173333480284945156312632098126029870286169401742163558095559174838663⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem curve8_valid : curve8.Valid := by decide +kernel

def curve9 : BatchRow := ⟨102378673268211781903845715757317634576281019561549852865919143095272699067519232760762080090152423561106136376669572617414765964150769571609763926951962481619082051365330491905517367708476978736713933971746394209697387291,7080355767121451729913204402334129525872888854509034304271626319960755251483085611778334832700216532582585721386330590108137701584037214516765567764316460741540758968322641862390054731100467713449496710383997738011,102378673268211781903845715757317634576281019561549852865919143095272699067519232760762080090152423561106136376669572617414765964150769571609763926951962481619082051365330491905517367708476978736713933971746394209546859291,629407744000,41955996760602760523140751842460446039308262955971734123078135264794529164403787128453906518498359420638277509694027474146539395232817504292299728041806060788070842005587797199010086132908136705770357652238278704040494664,55883109900529567535611585185500811999806521367993050318550120359031459272708236378361953086504423118376873942068795937285500742363584851756522951096150350452560081922307002072542476634012784842671316784328131945505330628,35964804439294290298181472554711533837626626581296308776891900215310158338360527008702246006978600285848941365062951208706959077677212934248209880579522679776908795367754694242349024473485035544650396227778577416147122919,86860613339461854265638970293915840901992267624383139340594066994323943500057863806494037237430447283359848664762545504303682784106649155716704077826472717293793283524879684341559886549718308025353688253793703752715487429⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem curve9_valid : curve9.Valid := by decide +kernel

def curve10 : BatchRow := ⟨7080355767121451729913204402334129525872888854509034304271626319960755251483085611778334832700216532582585721386330590108137701584037214516765567764316460741540758968322641862390054731100467713449496710383997738011,990458151608676732156372978713929055918681440606207986411625273829506124884729296995419478967965659866467016863696841504159602865659778870618186844463562743155643411575047361975256182171293066901620375331,0,1392147942839122856495551067445864199944003979465458750274326699180333665622163542216958591866104978195457703856981604779532798177337179879410488732714187428602805519637785231423843137403991649547893371569515172629,6341825517372623688985195641264821803153786343779384773769831540100694398766774951471857492481770816100970351160969293924760026752750569534569714864339800060734697713641227869171964475944266913655287043677034983261,5753577131014253916391126972105471336570963578804909509735083180785003333543084720310146691380593991110624833132836918441720246590435729294221195494438281339023519376408126519165447021427943594745474429156003025276,5118580035638106217482877883990045044574156511531282116528192669448077182190728860211908703786354249287325031700121543124222109661790155499108804161994897572885922715650887728600718622184448074122410001831998231313,4131983203907985969042285655325186286127446188932329046805800493156214432426184772091389944444231368265764423181708632370080513469854300161493207128348594441131637013561203302853564407003572749144548306024378623890⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem curve10_valid : curve10.Valid := by decide +kernel

def curve11 : BatchRow := ⟨990458151608676732156372978713929055918681440606207986411625273829506124884729296995419478967965659866467016863696841504159602865659778870618186844463562743155643411575047361975256182171293066901620375331,319915423646213414779190238602690263539625788309498703621325992838987766435636077840897764524536711842664437568648561551455033844969947338219727213361121675281548537832686381030551551630249365460617721,990458151608676732156372978713929055918681440606207986411625273829506124884729296995419478967965659866467016863696841504159602865659778870618186844463562743155643411575047361975256182171293066901568707456,175774110750,942513480732749996785534200977121815934882875271072577157358519194643613935747958989786231764788395945832010130022649378254494773604658684391576921007349850808154944701503658654020419092940277691644755047,321551260612066819482262500823980552782809055095297719885228874395219489577632138281137892628000782636410379217405207920101934083179858990242059378915987662440739579878000234235324794829910659503062064002,760182064667910743415851344601565577208042788803206031522624409840225166440234082683347478856193825458124578421053309560744065770458975010445559669568777638222343118251933689274479230732581913765845895068,502455276767422299345566097575361318741850440347505464349797507195653133134947087797805671626855269834886228462529436824740813350734793929286024066010374309119065550932490546701253802159201263023829209881⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem curve11_valid : curve11.Valid := by decide +kernel

def curve12 : BatchRow := ⟨319915423646213414779190238602690263539625788309498703621325992838987766435636077840897764524536711842664437568648561551455033844969947338219727213361121675281548537832686381030551551630249365460617721,106638474548737804926396746200896754513208596103166234540441997612995922145212025946965921508178903957010241636235854139864621640404615663259607286520733625805368182424333741959625681106296092866727631,0,33917585671470822622661024156544400253566507792051236310499392036760074248924535135194991073510011930567783019082730324237298584928315561642188948889207963615851997039605638196525516189082291118123242,263742203067032145482820783275669381926409170107261015818852859909804180482662854774108919507344735095690797462699476511135863027998895636379449053710776180691707332934163045063556977599929553805883787,286452259634902617301746407323499344683062847487215442889946395393758166941735628015067926282462038934059591740814470477430641779316109551997665365244084774042022119508211659376842261074390194722500688,224623758016032194030471695583589274579204639054049511957594472202667048187149624851106569142523647270662701130066056199241578529672450210469851177636998739867300226645347145387107074482678145839656782,99995438818068789386590067468841128285754029141047841965990747597562758414652062868115971048039457002471245821552609792148527932653379417264854424018880327876000552793520836639345334489772909416056240⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem curve12_valid : curve12.Valid := by decide +kernel

def curve13 : BatchRow := ⟨106638474548737804926396746200896754513208596103166234540441997612995922145212025946965921508178903957010241636235854139864621640404615663259607286520733625805368182424333741959625681106296092866727631,3342465240486275390712989088789466995857686911546058394913295508425768088536653034791536713353906136911111157387004977741823457805439664350827084564933021971654340853354070842931670703,7922816029400336860785517635010870250901754824712962311265434773589752981383662266966633531660813346547089228017714557411770606775736722471443768351591479934475112925119813641879302895194978057982070,57900844103261196489882666475367315794420663555952693064319931757703668177995118392332861264207442946510820851113482588959649023335008551030793020621291559545904581177504056588983498899205284801911391,18870542826879942858410444644623682230143240542385560993424879695996420194661946999170792687763281023121461620459737721764980462829748753086719426535148896226892313585497125715111914289787206066755008,24960775611649370026091521082473594584390706028801297239190107510749373468900825664519874767367676030833839734750542125718845273843014571403623485094209140766706408488428732615147298975890261247562700,9038463462862199179454576218901397893351982253716048453474228723633002870591215226292341096792956796142006190682362388345802347647035897947469661100291921849562098395951300652288371509301365609801664,96166491760856271306778329110879164647584569718087599193173137655823328668004858920912123103694472406358075020152190550943228901067704630303967593291560082825113167643208249000198249544848303263575095⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem curve13_valid : curve13.Valid := by decide +kernel

def curve14 : BatchRow := ⟨3342465240486275390712989088789466995857686911546058394913295508425768088536653034791536713353906136911111157387004977741823457805439664350827084564933021971654340853354070842931670703,10467056867008339770145954499446597725704525936525135455343521476174463870164371531552483359852676299374537764883687965758930525248641060756699589322794029094851441399214998479,3244826205183920276666843988808350894937086289754561157624371586208965344070632900887162842033043958990451938973451240125259527879735875044940986147625055505078854198854030056612444491,583105608857112871535547948547815779875509443791635788080234813632332291258662671281821087283144354657343688167232091548234358475058871348144102692403486183768205433659753077410594774,678488647541402709723300735304148446753974511977605779496023528794955344459695131499804359088512013874296351069807056061781001569255975177850649790143913199622950944152801707856758304,2068462082268084864278097734342673204610423297096536893714784851597516311131850165605350489048384372872673132432336662172107455759698601110736562070164233301810867291341041985229509569,22097414775292306555161985820823182797526120148664078513543253926108684075143523291599750655296380760881443060546395310172641324567866979869775848584524983430533733288358891556937100,1881898296279386830899842766155866781481561562767869492137314390125071269591707761195962609062473939130846777796782647081052785175663713599481996540312353895418629300417634774323648235⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem curve14_valid : curve14.Valid := by decide +kernel

def curve15 : BatchRow := ⟨10467056867008339770145954499446597725704525936525135455343521476174463870164371531552483359852676299374537764883687965758930525248641060756699589322794029094851441399214998479,133576143675643850602918552416214471274949933404323840982658030516821557872498062641924515287873183511296830241792360877241837519305529113654368362605410401775243341,0,1,7260783410138157264756298561258380750264500227109487707797619831636397236843375282688957759534433994250423534839307255195930081791963718363442053698001198004678045993389896296,2702061191743177607285627643719495234588413156109184600433781762772893974086078518590464175953104717224642978670856407037051640774302782829210214566645405309759082470057481258,775337545704321464455255888847896127829964884187047070766186776012923249641805298633517285915013059212928723324717627093254112981380819315311080690577335488507514177719629517,9278836040925563145942768911264884084236652810817260491537913454146818635947282617215574327071245974350276766700618807324095258451523113847486843440944176058483108887291010129⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem curve15_valid : curve15.Valid := by decide +kernel

def curve16 : BatchRow := ⟨133576143675643850602918552416214471274949933404323840982658030516821557872498062641924515287873183511296830241792360877241837519305529113654368362605410401775243341,27673576305489934870936901164052521993690734154752181228386755364058925053863425583101621057105826858198427864127851297021653477264309816109771097268436549,0,1,118500593362401912530406028379995610770294822156344990423600911751917036019169117689037546807189709514352856550669895478837795441024693745475092040211858228116569709,23664456927285088179195351544924234934559424595419653254382884590873550894313710550722831233690732128088650990501753614786145852486225273573866562951697666097537794,128628879095064448728736383808206527894396232167126661687004029386568907580924060321853236943877880418285836529133384548455102796368287294630132497323728535042826921,40005954467991345074820552796093975325906976526143752677682429351519236183649850074582714437449938213780518062639645992327698207139650047433999026843115859586397144⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem curve16_valid : curve16.Valid := by decide +kernel

def curve17 : BatchRow := ⟨27673576305489934870936901164052521993690734154752181228386755364058925053863425583101621057105826858198427864127851297021653477264309816109771097268436549,1108014785614494904955393126596909260877593469693061733573163733549915772403984620555680119156745387349310481982761912613956464434995293957,3549130874620608495050909973128685984111217302841794904108836777843447818223916371156204383908774994173747324146712023027949986244042125679935773553111632,6210410167344443296982549020201496464882097788509775572063024669860439284489939305401549925142935218954842609748037988030043726422489773002019709343955790,9311595019871048059320959189955537817972047530823226057654864657231875114110779821150218737262552950797287158860184774151647275831291429118698828512892545,20822647469049549665174888593031895866812846727778337981077115157264734309068286633546100231158429284262336042770863499625665238257487618017572361292167372,222717879189820292239021360560835059794477842395390578515605826670405238619306936464412226952342023710105258076596974153436573364294895265029821802628143,23985227241985006075589025716602630455583266749767507635727754939302911783718638920573091819238444409425331645066895833733147469034904544385126420979411591⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem curve17_valid : curve17.Valid := by decide +kernel

def curve18 : BatchRow := ⟨1108014785614494904955393126596909260877593469693061733573163733549915772403984620555680119156745387349310481982761912613956464434995293957,42083435968494622088016754399973765083276746921381812206052783377641256797941726348299253005482856537236161642658099609943320032642537,282184915939024350044006438469472256144540908273758782772130000078219967454245169138759364254174131224262813663731276462428518953203415840,707135173318790687029870509777015153155380177443994956914611141573712942357052897519243928559677991653486447360378047129567265944318659785,1010599024812719262554360808753655153558673140016241946433452833110261294473457371558288334370502889616901170230299270509717354848507577944,898770261087685781915580599102265221117943755019495507570556584879101416249429514352013893246387595851868152548193080724638062289851240530,295003227246053568983749921305938911719065421044507506426765227365184420962613122534305618181859519137739813086045826814330648137149391328,196811149920385641316831221040527111262204084424953015873163698988556797961998221826044304721689039033395935787720326619968595353711297975⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem curve18_valid : curve18.Valid := by decide +kernel

def curve19 : BatchRow := ⟨42083435968494622088016754399973765083276746921381812206052783377641256797941726348299253005482856537236161642658099609943320032642537,500993285339221691524008980952068631943770796683116811976818849733944574101488181126671399447059748994507391601611767485084875290581,14196024329188465639923973961375149007788445393552101149733994109620277980824552883898200585662803427015335883824239066219879332561030,3569116611799901914249173684290542665807955538291681519710661015892015923421277962305459025171678490157778180354078353858840228581763,26329403033509915457054055897451730370277136906032564583215788537382357050850027602167060613432928567311455307288575314841764839266343,30954538349049498017821235937184553393809968502606182863598655419343625116640027867630303623889367402186532909697874563772617757029226,6955492985214913103394819115546604791650213125217099756192560575228456585872096215837016878301374143601930380338129648764476589892081,25720105784374990232779122159949177420727231314131707567720978653048862836029271721676490919585134239693595229289043471452294769725678⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem curve19_valid : curve19.Valid := by decide +kernel

def curve20 : BatchRow := ⟨500993285339221691524008980952068631943770796683116811976818849733944574101488181126671399447059748994507391601611767485084875290581,27117363211865856104141216830964472635657417953078041243670844369913452927906420006409793889785633106212162425336875245685811151,204302528368244111447591365859383484980257644196242392745208543831242783907924592730759549148983339291645387932970841808654015265988,393483741694766488487084006243667188144545483662592880265510395230851338007914981402001947826729190279658049139017209135575487140439,58344558390773990181247507389646038305767823337005806884998934151543150643388191051781838060757614320496787422557955027385155149071,170517018498067056124432096121198885073123362867177141408482995757732211143725217311481845616713300160554083843556505090240139708245,155443033553574704336375037490860374064640531886027472593420518581463132558978121627051564700656206513588530599370280467410161898355,6612822954944418170605801144439408925934309198351835773128211662568017592021344222620817881222288077386401762492663263120347147129⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem curve20_valid : curve20.Valid := by decide +kernel

def curve21 : BatchRow := ⟨27117363211865856104141216830964472635657417953078041243670844369913452927906420006409793889785633106212162425336875245685811151,5335293052911865079539643946896173332757008851127709910418732237142382778833975601308627589947686085819019805542889476683,24560144473859501734660463639105948912286709936935834479986175448643894746779965092597719065515136498694973879066809486808089293,3413938328859216254256717127290249668921614287865117690651896505111108239669286389786295588062455703711074088107475516760490821,8366196238610128698179830073105743812343893729730995473982143280845560362253605796925909313335163679622149481003186079021448047,17445101378793168920603112007109458074908266401153973052471387517241189938180027410947306326609255000982163583642918624544163290,15031186518102259105500559933577361989394708379542860652212368050918991858726891164188894024442774275208331210580727965054872585,7789906954066024733207539017264832756977561270952709981433071439881524428685055349666773645802313765606506199314966691669600173⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem curve21_valid : curve21.Valid := by decide +kernel

def curve22 : BatchRow := ⟨5335293052911865079539643946896173332757008851127709910418732237142382778833975601308627589947686085819019805542889476683,913108514960100133414281010935508015190314710102295038579279393745974102252212290233852649510318932072725379940362487,4713429390795031409600255584863872625446976648764355117072045160801859779025285516210996815222814354926815362927062876826,2709336770180640694140519595119985516056425956413278796083002045151462450672168298609845022379598983021781307074769380336,360430913804546668989726840082350778964379052348415358378211383586011866236520985491130510962293814317316194667596827531,2972616654736011268103610861491176204666433225242339420150319794342109402895534945909371576792305917379299001248304883721,2616573534701780107834913791983135383842089481254204593495407337656675283715046069944368676340404053949138914673354118514,4814807734806664007008314251594177390010440117068554545192696519896976202402719473359029460766300340420869585928654896008⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem curve22_valid : curve22.Valid := by decide +kernel

def curve23 : BatchRow := ⟨913108514960100133414281010935508015190314710102295038579279393745974102252212290233852649510318932072725379940362487,7804346281710257550549410349876136881968501795746111440848628880303212430082923146146241048867763598093231515002409,0,203489458918204766258913021061896090867805923867542664044658425780906904027506570834085667607940613945906742440893863,808341627611138688037093437442385149406284464333809120578108571657205686000251954616163920840541659227575732182453745,140999922410302725706628441973830205799172111619397930607853842024179231933417540722963635397087499507726315568978270,263130018509254049997940075463259187738424937094373066525676973829027891985685760874948328293694947112899861166631602,422568877975108183114564486205329901791076880896143421729968565626311193657226718270669842474076519412722240404327090⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem curve23_valid : curve23.Valid := by decide +kernel

def curve24 : BatchRow := ⟨7804346281710257550549410349876136881968501795746111440848628880303212430082923146146241048867763598093231515002409,2016536805419952026410454147956633996883750098720680504620711156934488122249680796636878597502538015064559,0,1,6034140670298310467237197086734573193344773013298985063972015186447330882663151466033963775339900357988513787170177,3878881332981440740439278677670041509060332021339030967979493678073081520270861174728580420759710164343617555651355,4913847658854606605901480590662752851609797426951255351645432998709430048570729388314299919657480783984627250186702,19358139764907899323848326512927930032198516103888055239200977195824530653155081889240172565690459723014726533834⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem curve24_valid : curve24.Valid := by decide +kernel

def curve25 : BatchRow := ⟨2016536805419952026410454147956633996883750098720680504620711156934488122249680796636878597502538015064559,26125252468329551319652314935300845207334620666680200315007584321626977296079823918785296041,1446325250731377414594623800463974773985070088398987936375645256728565918844968725514751723801580263184226,1350483800261387749690116765793221795747810766976668457401499219442058926936211343666260072285155459072209,1070547506714714099660630613972902524697099616600912245070794317189803478990311270706241316512135059520960,756971532638610042176715009435210784804726899239133417672770909151655675382495360037234502256820782660875,147106637861634398918802164539256219718788574221473426135192787868795416257652810272818207837545764354378,619681959365146537029541860853629833479890339528362887283121113074298093318824675351121953140562764563328⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem curve25_valid : curve25.Valid := by decide +kernel

def curve26 : BatchRow := ⟨26125252468329551319652314935300845207334620666680200315007584321626977296079823918785296041,933044731011769689987582676260744471690522166429177022666679062043593784865088028308911603,0,8849580123507514895451769952314393506421360910506778332607279578182453539183866250488262343,25433639755107246110574708143703144661731608567585318282346010282538650707397738994870879006,11059887651278520056558837761095188259453806934289184092347961941488465466124579024693853910,25765392663615292353064694982592376313315026942752070709199496892184828507523961790754586161,25627868614667714520632583279661321244683539838667859763173385587528875471838082970722794404⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem curve26_valid : curve26.Valid := by decide +kernel

def curve27 : BatchRow := ⟨933044731011769689987582676260744471690522166429177022666679062043593784865088028308911603,165094174282800491248174039163502023233764070139556801885671590658468607373,0,1,209840978597600006472881543039545459321572603097880507842988503573729197500839248659755207,159679840554475326500250076901568865141211546024202631577740987743428729031375003082839363,794815881972988995174607464962856401810444808439669315604948830629728038959149061152035810,412892749138800607216043298090779082179748545812169820120323463106524869517701041366499122⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem curve27_valid : curve27.Valid := by decide +kernel

def curve28 : BatchRow := ⟨165094174282800491248174039163502023233764070139556801885671590658468607373,16321986557760019511417226507896417252331900974776669151411511289,0,60556478396266156890843104503608530294941218727220426073205357938755805569,54766786943460662039776137785634591256913400610240183027270348191020232767,40328832460379644544655159664741988024721421029596767839500566916315600855,45842282982682062607822790144536624007050122569546270287854546146808980350,112346810587659995434214005140895428868694811147238104803470581580840865031⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem curve28_valid : curve28.Valid := by decide +kernel

def curve29 : BatchRow := ⟨16321986557760019511417226507896417252331900974776669151411511289,2212582159883924183059540212137425941878811978528492547,0,13043016060242603517613123279508906969133988093367071345853281133,11391966248446873652778166571876178696693643522050639135642699615,8809372530679281290052474705559384744823693844460181107847288774,2681291409671629027521815216586283694634915970046952777635277027,14736281726346726109565131996975542794056241046745136323070211965⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem curve29_valid : curve29.Valid := by decide +kernel

def curve30 : BatchRow := ⟨2212582159883924183059540212137425941878811978528492547,154530419912802974574598978931614153535297877343,0,2186378689681484766562559294179032258472832848305020031,1855919571348180078751262133070495034928510529867497304,1264027765734479035380265830347360662438399327906768278,1089933764643072039332932412577998114638454586062435820,1597477131140745599962957642116057182418527882045931760⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem curve30_valid : curve30.Valid := by decide +kernel

def curve31 : BatchRow := ⟨154530419912802974574598978931614153535297877343,12762670954146264831070218267701426555543473,0,1,138001965751242465806728009983695103024231722221,12318091635760940107494434782187781311698765621,80126884399231172001643915001577709240524825289,117611031793165943345815839679274769838154894299⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem curve31_valid : curve31.Valid := by decide +kernel

def curve32 : BatchRow := ⟨12762670954146264831070218267701426555543473,855936715371395979043637323487317,0,12753844205859710603884027768821831452357976,5927373188129904171489687022520306492199893,5006967795971286874749273719468930014807486,5160215751733220322105438699172869740917036,8368490016092338754562454324001264761053072⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem curve32_valid : curve32.Valid := by decide +kernel

def curve33 : BatchRow := ⟨855936715371395979043637323487317,4761526222992729001424396389,0,735119574322233056731885178681210,207726689954047921896087924873750,241024120321556021071533673634850,400221487435175182349367851612510,13972035296427155086423565154083⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem curve33_valid : curve33.Valid := by decide +kernel

def curve34 : BatchRow := ⟨4761526222992729001424396389,59677542346575067,0,1,2472381211070948450111570081,809433053338061962077079463,881764115369023889152665998,3091020852790596085595457222⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem curve34_valid : curve34.Valid := by decide +kernel

theorem prime_of_tail (tail : Nat.Prime 59677542346575067) : Nat.Prime 17521803596554263326477829182447415414435279370992173091246850422212125803839054418990124454875297766573579748341543107410659783390537952508143165811461373533082194305913979927727330161606694702396946630108164897001760372083574687976756035661091044120899438640781313 := by
  have h34 : curve34.n.Prime := batch_prime (r:=curve34) tail curve34_valid
  have h33 : curve33.n.Prime := batch_prime (r:=curve33) h34 curve33_valid
  have h32 : curve32.n.Prime := batch_prime (r:=curve32) h33 curve32_valid
  have h31 : curve31.n.Prime := batch_prime (r:=curve31) h32 curve31_valid
  have h30 : curve30.n.Prime := batch_prime (r:=curve30) h31 curve30_valid
  have h29 : curve29.n.Prime := batch_prime (r:=curve29) h30 curve29_valid
  have h28 : curve28.n.Prime := batch_prime (r:=curve28) h29 curve28_valid
  have h27 : curve27.n.Prime := batch_prime (r:=curve27) h28 curve27_valid
  have h26 : curve26.n.Prime := batch_prime (r:=curve26) h27 curve26_valid
  have h25 : curve25.n.Prime := batch_prime (r:=curve25) h26 curve25_valid
  have h24 : curve24.n.Prime := batch_prime (r:=curve24) h25 curve24_valid
  have h23 : curve23.n.Prime := batch_prime (r:=curve23) h24 curve23_valid
  have h22 : curve22.n.Prime := batch_prime (r:=curve22) h23 curve22_valid
  have h21 : curve21.n.Prime := batch_prime (r:=curve21) h22 curve21_valid
  have h20 : curve20.n.Prime := batch_prime (r:=curve20) h21 curve20_valid
  have h19 : curve19.n.Prime := batch_prime (r:=curve19) h20 curve19_valid
  have h18 : curve18.n.Prime := batch_prime (r:=curve18) h19 curve18_valid
  have h17 : curve17.n.Prime := batch_prime (r:=curve17) h18 curve17_valid
  have h16 : curve16.n.Prime := batch_prime (r:=curve16) h17 curve16_valid
  have h15 : curve15.n.Prime := batch_prime (r:=curve15) h16 curve15_valid
  have h14 : curve14.n.Prime := batch_prime (r:=curve14) h15 curve14_valid
  have h13 : curve13.n.Prime := batch_prime (r:=curve13) h14 curve13_valid
  have h12 : curve12.n.Prime := batch_prime (r:=curve12) h13 curve12_valid
  have h11 : curve11.n.Prime := batch_prime (r:=curve11) h12 curve11_valid
  have h10 : curve10.n.Prime := batch_prime (r:=curve10) h11 curve10_valid
  have h9 : curve9.n.Prime := batch_prime (r:=curve9) h10 curve9_valid
  have h8 : curve8.n.Prime := batch_prime (r:=curve8) h9 curve8_valid
  have h7 : curve7.n.Prime := batch_prime (r:=curve7) h8 curve7_valid
  have h6 : curve6.n.Prime := batch_prime (r:=curve6) h7 curve6_valid
  have h5 : curve5.n.Prime := batch_prime (r:=curve5) h6 curve5_valid
  have h4 : curve4.n.Prime := batch_prime (r:=curve4) h5 curve4_valid
  have h3 : curve3.n.Prime := batch_prime (r:=curve3) h4 curve3_valid
  have h2 : curve2.n.Prime := batch_prime (r:=curve2) h3 curve2_valid
  have h1 : curve1.n.Prime := batch_prime (r:=curve1) h2 curve1_valid
  have h0 : curve0.n.Prime := batch_prime (r:=curve0) h1 curve0_valid
  exact h0

end OMA.ECPP81219.R13Chain


theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1_H3_R1_H2_R1_H2_R1.H2 :=
  OMA.Quadratic19.original_of_prime (OMA.ECPP81219.R13Chain.prime_of_tail OMA.Quadratic19.EcppLeaf.prime_tail)
