import FormalConjectures.GreensOpenProblems.«14»
import Mathlib.Data.ENat.Lattice
import Mathlib.Data.Set.Card
import Mathlib.Algebra.Module.NatInt
import Mathlib.NumberTheory.LucasPrimality
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Data.List.MinMax
import Mathlib.Algebra.Polynomial.SpecificDegree
import Mathlib.RingTheory.AdjoinRoot
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.GroupTheory.Index
import Mathlib.Algebra.Group.TypeTags.Basic
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Abel
import Mathlib.Tactic.IntervalCases

/-
Green's problem 14, explicit coloring variant.
Project port to Lean 4.33.1: @hiattco.

Kenta Kitamura formalized the coloring and its proof. This port adapts
lean/Green14Lean4Web.lean from KitaKen1/green14-explicit-coloring, commit
05845144e51d7c10eeda31e64cc1239f534992f6, licensed under Apache-2.0.
https://github.com/KitaKen1/green14-explicit-coloring/tree/05845144e51d7c10eeda31e64cc1239f534992f6

The port uses the catalogue's arithmetic progression definitions, renames
the helper namespace, and connects the executable coloring to the supplied
answer format. The upstream statement definitions are by the Formal
Conjectures Authors, Copyright 2025, also licensed under Apache-2.0.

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

namespace KitamuraColoring

open Set

/-- The domain used by the upstream value declaration. -/
abbrev Answer := (r : ℕ) × (↑(Icc 1 (2 * r ^ 2 - 1)) → Fin 2)

/-- The body of the upstream theorem, with its answer definition as an argument. -/
def ValidAnswer (ans : Answer) : Prop :=
  let r := ans.1
  let c := ans.2
  3 ≤ r ∧
  ¬ ((∃ s : Finset (Icc 1 (2 * r ^ 2 - 1)), ({(s' : ℕ) | s' ∈ s}).IsAPOfLength 3 ∧ ∀ x ∈ s, c x = 0) ∨
     (∃ s : Finset (Icc 1 (2 * r ^ 2 - 1)), ({(s' : ℕ) | s' ∈ s}).IsAPOfLength r ∧ ∀ x ∈ s, c x = 1))

/-- An interval colouring has a monochromatic progression precisely when its
    start and positive difference are witnessed in the interval. -/
theorem hasMono_iff {N k : ℕ} (hk : 2 ≤ k) (c : ℕ → Fin 2) (i : Fin 2) :
    (∃ s : Finset (Icc 1 N), ({(s' : ℕ) | s' ∈ s}).IsAPOfLength k ∧
      ∀ x ∈ s, c x = i) ↔
    ∃ a d : ℕ, 1 ≤ a ∧ 0 < d ∧ a + (k - 1) * d ≤ N ∧
      ∀ j < k, c (a + j * d) = i := by
  classical
  constructor
  · rintro ⟨s, ⟨a, d, hcard, hset⟩, hcolor⟩
    have mem (j : ℕ) (hj : j < k) :
        ∃ x : Icc 1 N, x ∈ s ∧ (x : ℕ) = a + j * d := by
      have h : a + j * d ∈ ({(s' : ℕ) | s' ∈ s} : Set ℕ) := by
        rw [hset]
        exact ⟨j, by exact_mod_cast hj, by simp⟩
      exact h
    have hd : d ≠ 0 := by
      intro h
      subst d
      have single : ({(s' : ℕ) | s' ∈ s} : Set ℕ) = {a} := by
        rw [hset]
        ext z
        simp only [nsmul_zero, add_zero, mem_ofPred_eq, mem_singleton_iff]
        constructor
        · rintro ⟨_, _, heq⟩
          exact heq.symm
        · rintro rfl
          exact ⟨0, by exact_mod_cast (show 0 < k by omega), rfl⟩
      rw [single] at hcard
      have hone : (1 : ℕ∞) = k := by simpa using hcard
      exact (show (1 : ℕ) ≠ k by omega) (by exact_mod_cast hone)
    obtain ⟨first, _, heq⟩ := mem 0 (by omega)
    obtain ⟨last, _, hlast⟩ := mem (k - 1) (by omega)
    refine ⟨a, d, ?_, Nat.pos_of_ne_zero hd, hlast ▸ last.property.2, ?_⟩
    · simpa [heq] using first.property.1
    · intro j hj
      obtain ⟨x, hx, he⟩ := mem j hj
      simpa only [← he] using hcolor x hx
  · rintro ⟨a, d, ha, hd, hlast, hcolor⟩
    let q16 (j : Fin k) : Icc 1 N := ⟨a + j.val * d, by
      refine ⟨ha.trans (Nat.le_add_right _ _), ?_⟩
      exact (Nat.add_le_add_left (Nat.mul_le_mul_right d (by omega : j.val ≤ k - 1)) a).trans hlast⟩
    have hinj : Function.Injective (fun j : Fin k => (q16 j : ℕ)) := by
      intro x y h
      apply Fin.ext
      exact Nat.eq_of_mul_eq_mul_right hd (Nat.add_left_cancel h)
    let emb : Fin k ↪ Icc 1 N := ⟨q16, fun _ _ h => hinj (congrArg Subtype.val h)⟩
    let s := Finset.univ.map emb
    have hs : ({(s' : ℕ) | s' ∈ s} : Set ℕ) = Set.range (fun j : Fin k => (q16 j : ℕ)) := by
      ext z
      constructor
      · rintro ⟨x, hx, rfl⟩
        obtain ⟨j, _, rfl⟩ := Finset.mem_map.mp hx
        exact ⟨j, rfl⟩
      · rintro ⟨j, rfl⟩
        exact ⟨q16 j, Finset.mem_map.mpr ⟨j, Finset.mem_univ _, rfl⟩, rfl⟩
    refine ⟨s, ⟨a, d, ?_, ?_⟩, ?_⟩
    · rw [hs]
      rw [← Set.image_univ, ENat.card_coe_set_eq, hinj.encard_image]
      simp
    · rw [hs]
      ext z
      constructor
      · rintro ⟨j, rfl⟩
        exact ⟨j.val, by exact_mod_cast j.isLt, by simp [q16]⟩
      · rintro ⟨j, hj, rfl⟩
        exact ⟨⟨j, by exact_mod_cast hj⟩, by simp [q16]⟩
    · intro x hx
      obtain ⟨j, _, rfl⟩ := Finset.mem_map.mp hx
      exact hcolor _ j.isLt

end KitamuraColoring


namespace KitamuraColoring

def q : ℕ := 32274531745793
def v : ℕ := q ^ 2 + q + 1
def r : ℕ := (v - 3) / 2
def N : ℕ := 2 * r ^ 2 - 1
def w : ℕ := 3 ^ 56
def hits : ℕ := 16136748895708
def hitFloor : ℕ := 16000000000000
def q18 : ℕ := 8068374447853

private def powModAux (a m : ℕ) : ℕ → ℕ → ℕ
  | 0, _ => 1 % m
  | fuel + 1, n =>
    if n = 0 then 1 % m
    else
      let b := powModAux a m fuel (n / 2)
      ((b * b % m) * (if n % 2 = 0 then 1 else a)) % m

private theorem powModAux_correct (a m fuel n : ℕ) (h : n ≤ fuel) :
    powModAux a m fuel n = a ^ n % m := by
  induction fuel generalizing n with
  | zero =>
    have : n = 0 := by omega
    subst n
    simp [powModAux]
  | succ fuel ih =>
    simp only [powModAux]
    split
    · subst n
      simp
    · have hsplit : n = n / 2 + n / 2 + n % 2 := by omega
      have parity : (if n % 2 = 0 then 1 else a) = a ^ (n % 2) := by
        have : n % 2 = 0 ∨ n % 2 = 1 := by omega
        rcases this with h | h <;> simp [h]
      have hhalf : n / 2 ≤ fuel := by omega
      simp only [ih _ hhalf, parity]
      conv_rhs => rw [hsplit, pow_add, pow_add]
      simp only [Nat.mod_mul_mod, Nat.mul_mod_mod]

private def powMod (a m n : ℕ) : ℕ := powModAux a m n n

private theorem powMod_correct (a m n : ℕ) : powMod a m n = a ^ n % m :=
  powModAux_correct a m n n le_rfl

private theorem zpow_eq_of_certificate {a m n b : ℕ} [NeZero m]
    (h : powMod a m n = b) : (a : ZMod m) ^ n = (b : ZMod m) := by
  rw [powMod_correct] at h
  rw [← h, ZMod.natCast_mod, Nat.cast_pow]

private theorem prime_of_factors {n a : ℕ} [NeZero n] (factors : List ℕ)
    (hf : factors.prod = n - 1)
    (hprime : ∀ p ∈ factors, Nat.Prime p)
    (h : powMod a n (n - 1) = 1)
    (hc : ∀ p ∈ factors, powMod a n ((n - 1) / p) ≠ 1) (hn : 1 < n) : n.Prime := by
  refine lucas_primality n a (by simpa using zpow_eq_of_certificate h) ?_
  intro p hp hpd he
  rw [← hf] at hpd
  have find_factor (l : List ℕ) (hd : p ∣ l.prod) : ∃ x ∈ l, p ∣ x := by
    induction l with
    | nil => exact (hp.not_dvd_one hd).elim
    | cons x l ih =>
      rcases hp.dvd_mul.mp hd with hx | hl
      · exact ⟨x, List.mem_cons_self, hx⟩
      · obtain ⟨y, hy, hpy⟩ := ih hl
        exact ⟨y, List.mem_cons_of_mem _ hy, hpy⟩
  have hmem := find_factor factors hpd
  let : Fact (1 < n) := ⟨hn⟩
  have hval := congrArg ZMod.val he
  rw [← Nat.cast_pow, ZMod.val_natCast, ZMod.val_one] at hval
  rw [← powMod_correct] at hval
  exact hc p (by
    obtain ⟨x, hx, hpx⟩ := hmem
    rwa [(Nat.prime_dvd_prime_iff_eq hp (hprime x hx)).mp hpx]) hval

set_option maxRecDepth 4096 in
private theorem prime_58913 : Nat.Prime 58913 := by
  refine prime_of_factors (a := 3) (List.replicate 5 2 ++ [7, 263])
    (by decide) ?_ (by decide) ?_ (by decide)
  · simp; decide
  · simp; decide

private theorem prime_121949911 : Nat.Prime 121949911 := by
  refine prime_of_factors (a := 13) [2, 3, 3, 5, 23, 58913]
    (by decide) ?_ (by decide) ?_ (by decide)
  · simp only [List.mem_cons, List.not_mem_nil, or_false]
    rintro p (rfl | rfl | rfl | rfl | rfl | rfl)
    all_goals first | exact prime_58913 | decide
  · simp only [List.mem_cons, List.not_mem_nil, or_false]
    rintro p (rfl | rfl | rfl | rfl | rfl | rfl) <;> decide

instance : NeZero q := ⟨by decide⟩
instance : NeZero v := ⟨by decide⟩

set_option maxRecDepth 4096 in
theorem q_prime : q.Prime := by
  refine prime_of_factors (a := 3) (List.replicate 31 2 ++ [7, 19, 113])
    (by decide) ?_ (by decide) ?_ (by decide)
  · simp; decide
  · simp; decide

set_option maxRecDepth 4096 in
theorem v_prime : v.Prime := by
  refine prime_of_factors (a := 5) [q, 2, 3, 3, 3, 13, 13, 29, 121949911]
    (by decide) ?_ (by decide) ?_ (by decide)
  · simp only [List.mem_cons, List.not_mem_nil, or_false]
    rintro p (rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl)
    all_goals first | exact q_prime | exact prime_121949911 | decide
  · simp only [List.mem_cons, List.not_mem_nil, or_false]
    rintro p (rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl) <;> decide

/-- Exact integer inequalities used by the paper proof. -/
theorem q7 :
    3 ≤ r ∧ r < v ∧ (N - 1) / (r - 1) = v - 1 ∧ N < v ^ 2 ∧ N / v < w ∧
    hits = r * (q + 1) / v - 5681068 * 91 ∧
    3 * 90 < q18 * (hits - 2 - q18) * 2 ^ 56 / ((q + 1) * w) := by
  decide

end KitamuraColoring

namespace KitamuraColoring

open Set

/-- Numbers obtained from at most `m` ternary digits, all 0 or 1. -/
def q6 : ℕ → ℕ → Prop
  | 0, x => x = 0
  | m + 1, x => x % 3 ≤ 1 ∧ q6 m (x / 3)

theorem binaryTernary_noTriple (m x y z : ℕ)
    (hx : q6 m x) (hy : q6 m y)
    (hz : q6 m z) (h : x + z ≡ y + y [MOD 3 ^ m]) :
    x = y ∧ z = y := by
  induction m generalizing x y z with
  | zero => simp_all [q6]
  | succ m ih =>
    obtain ⟨hx, hxd⟩ := hx
    obtain ⟨hy, hyd⟩ := hy
    obtain ⟨hz, hzd⟩ := hz
    rw [pow_succ'] at h
    have h₃ := Nat.ModEq.of_mul_right (3 ^ m) (by
      simpa [Nat.mul_comm] using h : x + z ≡ y + y [MOD 3 * 3 ^ m])
    rw [Nat.ModEq, Nat.add_mod x z, Nat.add_mod y y] at h₃
    rw [Nat.mod_eq_of_lt (show x % 3 + z % 3 < 3 by omega),
      Nat.mod_eq_of_lt (show y % 3 + y % 3 < 3 by omega)] at h₃
    have hxy : x % 3 = y % 3 := by omega
    have hzy : z % 3 = y % 3 := by omega
    have split (a : ℕ) : a = 3 * (a / 3) + a % 3 := by omega
    have hl : x + z = 3 * (x / 3 + z / 3) + (y % 3 + y % 3) := by omega
    have hr : y + y = 3 * (y / 3 + y / 3) + (y % 3 + y % 3) := by omega
    rw [hl, hr] at h
    have hdiv := Nat.ModEq.mul_left_cancel' (by decide : 3 ≠ 0)
      (Nat.ModEq.add_right_cancel' _ h)
    obtain ⟨he, hf⟩ := ih _ _ _ hxd hyd hzd hdiv
    omega

instance : NeZero w := ⟨by decide⟩

/-- Translating the digit set preserves the absence of a nonconstant modular triple. -/
theorem shiftedDigits_noTriple (x y z shift : ZMod w)
    (hx : q6 56 (x - shift).val)
    (hy : q6 56 (y - shift).val)
    (hz : q6 56 (z - shift).val) (h : x + z = y + y) :
    x = y ∧ z = y := by
  have hs : (x - shift) + (z - shift) = (y - shift) + (y - shift) := by
    linear_combination h
  have hm : (x - shift).val + (z - shift).val ≡
      (y - shift).val + (y - shift).val [MOD w] := by
    apply (ZMod.natCast_eq_natCast_iff _ _ _).mp
    simpa only [Nat.cast_add, ZMod.natCast_zmod_val] using hs
  obtain ⟨hxy, hzy⟩ := binaryTernary_noTriple 56 _ _ _ hx hy hz hm
  have eq₁ := congrArg (fun a : ℕ => (a : ZMod w)) hxy
  have eq₂ := congrArg (fun a : ℕ => (a : ZMod w)) hzy
  simp only [ZMod.natCast_zmod_val] at eq₁ eq₂
  exact ⟨by simpa using congrArg (· + shift) eq₁, by simpa using congrArg (· + shift) eq₂⟩

/-- A column is red at the positions in one translated digit set. -/
def RedAt (shift : ZMod v → Option (ZMod w)) (n : ℕ) : Prop :=
  ∃ s, shift (n : ZMod v) = some s ∧ q6 56 ((n / v : ℕ) - s : ZMod w).val

/-- The modular property of a Singer difference set needed to exclude red triples. -/
def ColumnsFree (C : Set (ZMod v)) : Prop :=
  ∀ x ∈ C, ∀ y ∈ C, ∀ z ∈ C, x + z = y + y → x = y ∧ z = y

theorem noRedTriple (C : Set (ZMod v)) (free : ColumnsFree C)
    (shift : ZMod v → Option (ZMod w))
    (occupied : ∀ a s, shift a = some s → a ∈ C)
    {x y z : ℕ} (hx : x ≤ N) (hy : y ≤ N) (hz : z ≤ N)
    (h : x + z = y + y) (rx : RedAt shift x) (ry : RedAt shift y)
    (rz : RedAt shift z) : x = y ∧ z = y := by
  obtain ⟨sx, hsx, hdx⟩ := rx
  obtain ⟨sy, hsy, hdy⟩ := ry
  obtain ⟨sz, hsz, hdz⟩ := rz
  have hc : (x : ZMod v) + (z : ZMod v) = (y : ZMod v) + (y : ZMod v) := by
    simpa only [Nat.cast_add] using congrArg (fun a : ℕ => (a : ZMod v)) h
  obtain ⟨hxy, hzy⟩ := free _ (occupied _ _ hsx) _ (occupied _ _ hsy)
    _ (occupied _ _ hsz) hc
  have hsxy : sx = sy := Option.some.inj (hsx.symm.trans (hxy ▸ hsy))
  have hszy : sz = sy := Option.some.inj (hsz.symm.trans (hzy ▸ hsy))
  subst sx
  subst sz
  have hremxy := (ZMod.natCast_eq_natCast_iff' _ _ _).mp hxy
  have hremzy := (ZMod.natCast_eq_natCast_iff' _ _ _).mp hzy
  have split (n : ℕ) : v * (n / v) + n % v = n := Nat.div_add_mod n v
  have hsx' := split x
  have hsy' := split y
  have hsz' := split z
  have hquot : x / v + z / v = y / v + y / v := by
    apply Nat.eq_of_mul_eq_mul_left (show 0 < v by decide)
    rw [Nat.mul_add, Nat.mul_add]
    omega
  have hquot' : (↑(x / v) : ZMod w) + ↑(z / v) = ↑(y / v) + ↑(y / v) := by
    simpa only [Nat.cast_add] using congrArg (fun a : ℕ => (a : ZMod w)) hquot
  obtain ⟨hqxy, hqzy⟩ := shiftedDigits_noTriple _ _ _ sy hdx hdy hdz hquot'
  have bounded (a : ℕ) (ha : a ≤ N) : a / v < w :=
    (Nat.div_le_div_right ha).trans_lt q7.2.2.2.2.1
  have hq (a b : ℕ) (ha : a ≤ N) (hb : b ≤ N) :
      (↑(a / v) : ZMod w) = ↑(b / v) → a / v = b / v := by
    intro he
    simpa [Nat.mod_eq_of_lt (bounded a ha), Nat.mod_eq_of_lt (bounded b hb)]
      using (ZMod.natCast_eq_natCast_iff' _ _ _).mp he
  have hq₁ := hq x y hx hy hqxy
  have hq₂ := hq z y hz hy hqzy
  rw [hq₁, hremxy] at hsx'
  rw [hq₂, hremzy] at hsz'
  constructor <;> omega

end KitamuraColoring

namespace KitamuraColoring

open Set

/-- A maximizer hits at least the incidence average. -/
theorem greedy_average {P C : Type*} (live : Finset P) (q8 : Finset C)
    (hit : C → P → Prop) [DecidableRel hit] (nonempty : q8.Nonempty)
    (m : ℕ) (many : ∀ p ∈ live, m ≤ (q8.filter (fun c => hit c p)).card) :
    ∃ c ∈ q8, ∀ c' ∈ q8,
      (live.filter (hit c')).card ≤ (live.filter (hit c)).card ∧
      live.card * m ≤ q8.card * (live.filter (hit c)).card := by
  obtain ⟨c, hc, hmax⟩ := q8.exists_max_image (fun c => (live.filter (hit c)).card) nonempty
  have hsum : live.card * m ≤ q8.card * (live.filter (hit c)).card := calc
    _ = ∑ _ ∈ live, m := by simp
    _ ≤ ∑ p ∈ live, ∑ b ∈ q8, if hit b p then 1 else 0 := by
      exact Finset.sum_le_sum (fun p hp => by simpa using many p hp)
    _ = ∑ b ∈ q8, ∑ p ∈ live, if hit b p then 1 else 0 := Finset.sum_comm
    _ ≤ ∑ _ ∈ q8, (live.filter (hit c)).card := by
      exact Finset.sum_le_sum (fun b hb => by simpa using hmax b hb)
    _ = _ := by simp
  exact ⟨c, hc, fun c' hc' => ⟨hmax c' hc', hsum⟩⟩

/-- A progression of length `r` in the construction meets each column at most once. -/
theorem distinctColumns (a d : ℕ) (ha : 1 ≤ a) (hd : 0 < d)
    (hend : a + (r - 1) * d ≤ N) :
    Function.Injective (fun j : Fin r => (↑(a + j.val * d) : ZMod v)) := by
  have hdv : d < v := by
    have hn : d ≤ (N - 1) / (r - 1) := by
      apply (Nat.le_div_iff_mul_le (by decide : 0 < r - 1)).2
      rw [Nat.mul_comm]
      omega
    rw [q7.2.2.1] at hn
    have hv : 0 < v := by decide
    omega
  let : Fact v.Prime := ⟨v_prime⟩
  have nonzero : (d : ZMod v) ≠ 0 := by
    intro he
    have : d = 0 := by simpa [ZMod.val_natCast_of_lt hdv] using congrArg ZMod.val he
    omega
  intro i j h
  push_cast at h
  have he : (i.val : ZMod v) = (j.val : ZMod v) :=
    mul_right_cancel₀ nonzero (add_left_cancel h)
  exact Fin.ext (by simpa only [ZMod.val_natCast_of_lt (i.isLt.trans q7.2.1),
    ZMod.val_natCast_of_lt (j.isLt.trans q7.2.1)] using congrArg ZMod.val he)

def q20 : ℕ := (hitFloor - 2 - q18) * 2 ^ 56

/-- The guaranteed fraction removed at each greedy step. -/
noncomputable def q4 : ℝ :=
  (q20 : ℝ) / (((q + 1) * w : ℕ) : ℝ)

private theorem ratio_mul_lower {a b c k : ℕ} (hc : 0 < c) (hab : k * c ≤ a * b) :
    (k : ℝ) ≤ (a : ℝ) * ((b : ℝ) / (c : ℝ)) := by
  rw [← mul_div_assoc, le_div_iff₀ (Nat.cast_pos.mpr hc)]
  exact_mod_cast hab

theorem removal_exponent : 270 ≤ (q18 : ℝ) * q4 :=
  ratio_mul_lower (a := q18) (b := q20) (c := (q + 1) * w) (k := 270)
    (by decide) (by decide)

/-- The certified contraction forces an integer count of zero. -/
theorem greedyTerminates (remaining : ℕ → ℕ) (q14 : remaining 0 ≤ v ^ 3)
    (decrease : ∀ t < q18,
      (remaining (t + 1) : ℝ) ≤ remaining t * (1 - q4)) :
    remaining q18 = 0 := by
  have hgamma := removal_exponent
  have hexp : 1 - q4 ≤ Real.exp (-q4) := by
    simpa [sub_eq_add_neg, add_comm] using Real.add_one_le_exp (-q4)
  have hdec (t : ℕ) (ht : t < q18) :
      (remaining (t + 1) : ℝ) ≤ remaining t * Real.exp (-q4) :=
    (decrease t ht).trans (mul_le_mul_of_nonneg_left hexp (Nat.cast_nonneg _))
  have hbound (t : ℕ) (ht : t ≤ q18) :
      (remaining t : ℝ) ≤ (v : ℝ) ^ 3 * Real.exp (-(t : ℝ) * q4) := by
    induction t with
    | zero =>
      have h : (remaining 0 : ℝ) ≤ (v : ℝ) ^ 3 := by exact_mod_cast q14
      simpa using h
    | succ t ih =>
      calc
        _ ≤ (remaining t : ℝ) * Real.exp (-q4) := hdec t (by omega)
        _ ≤ ((v : ℝ) ^ 3 * Real.exp (-(t : ℝ) * q4)) *
              Real.exp (-q4) :=
          mul_le_mul_of_nonneg_right (ih (by omega)) (Real.exp_nonneg _)
        _ = _ := by
          rw [mul_assoc, ← Real.exp_add]
          push_cast
          ring_nf
  have smallNat : v ^ 3 < (2 : ℕ) ^ 135 * 2 ^ 135 := by decide
  have small : (v : ℝ) ^ 3 < 2 ^ (270 : ℕ) := calc
    _ < (2 : ℝ) ^ 135 * 2 ^ 135 := by exact_mod_cast smallNat
    _ = _ := (pow_add (2 : ℝ) 135 135).symm
  have great : (2 : ℝ) ^ (270 : ℕ) ≤ Real.exp 270 := by
    rw [show (270 : ℝ) = (270 : ℕ) * 1 by norm_num, Real.exp_nat_mul]
    gcongr
    have he := Real.add_one_le_exp (1 : ℝ)
    norm_num at he
    exact he
  have hfinal : (remaining q18 : ℝ) < 1 := calc
    _ ≤ (v : ℝ) ^ 3 * Real.exp (-(q18 : ℝ) * q4) :=
      hbound q18 le_rfl
    _ ≤ (v : ℝ) ^ 3 * Real.exp (-270) := by
      apply mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by positivity)
      linarith only [hgamma]
    _ < Real.exp 270 * Real.exp (-270) :=
      mul_lt_mul_of_pos_right (small.trans_le great) (Real.exp_pos _)
    _ = 1 := by rw [← Real.exp_add]; norm_num
  have : remaining q18 < 1 := by exact_mod_cast hfinal
  omega

noncomputable def coloring (shift : ZMod v → Option (ZMod w)) (n : ℕ) : Fin 2 :=
  open Classical in
  if RedAt shift n then 0 else 1

/-- The geometric and covering certificates suffice for the exact FC answer body. -/
theorem valid_of_cover (C : Set (ZMod v)) (free : ColumnsFree C)
    (shift : ZMod v → Option (ZMod w))
    (occupied : ∀ a s, shift a = some s → a ∈ C)
    (cover : ∀ a d : ℕ, 1 ≤ a → 0 < d → a + (r - 1) * d ≤ N →
      ∃ j < r, RedAt shift (a + j * d)) :
    ValidAnswer ⟨r, fun x => coloring shift x.val⟩ := by
  classical
  refine ⟨q7.1, ?_⟩
  rintro (hr | hb)
  · obtain ⟨a, d, ha, hd, hlast, hmono⟩ :=
      (hasMono_iff (N := N) (by decide : 2 ≤ 3) (coloring shift) 0).mp hr
    have red (j : ℕ) (hj : j < 3) : RedAt shift (a + j * d) := by
      by_contra h
      simpa [coloring, h] using hmono j hj
    have hred := noRedTriple C free shift occupied
      (x := a) (y := a + d) (z := a + 2 * d) (by omega) (by omega) hlast (by omega)
      (by simpa using red 0 (by decide)) (by simpa using red 1 (by decide)) (red 2 (by decide))
    omega
  · have hlen : 2 ≤ r := le_trans (by decide : 2 ≤ 3) q7.1
    obtain ⟨a, d, ha, hd, hlast, hmono⟩ :=
      (hasMono_iff (N := N) hlen (coloring shift) 1).mp hb
    obtain ⟨j, hj, hred⟩ := cover a d ha hd hlast
    simpa [coloring, hred] using hmono j hj

end KitamuraColoring

namespace KitamuraColoring.Greedy

/-- A cubic model with relation X³ = X + constant. -/
structure q2 where
  q : ℕ
  constant : ℕ
  r : ℕ
  n : ℕ
  digits : ℕ

def q2.v (inst : q2) : ℕ := inst.q ^ 2 + inst.q + 1

def q2.w (inst : q2) : ℕ := 3 ^ inst.digits

abbrev Coefficients := ℕ × ℕ × ℕ

def multiply (inst : q2) (x y : Coefficients) : Coefficients :=
  let (a, b, c) := x
  let (d, e, f) := y
  -- Reduce X³ and X⁴ using the fixed cubic relation.
  let high3 := b * f + c * e
  let high4 := c * f
  ((a * d + inst.constant * high3) % inst.q,
   (a * e + b * d + high3 + inst.constant * high4) % inst.q,
   (a * f + b * e + c * d + high4) % inst.q)

def powerAux (inst : q2) : ℕ → ℕ → Coefficients
  | 0, _ => (1, 0, 0)
  | fuel + 1, q12 =>
    if q12 = 0 then (1, 0, 0)
    else
      let half := powerAux inst fuel (q12 / 2)
      let squared := multiply inst half half
      if q12 % 2 = 0 then squared else multiply inst squared (0, 1, 0)

def powerX (inst : q2) (q12 : ℕ) : Coefficients :=
  powerAux inst q12 q12

def eligible (inst : q2) (a : ℕ) : Bool := (powerX inst a).2.2 == 0

def q27 : ℕ → ℕ → Bool
  | 0, n => n == 0
  | m + 1, n => n % 3 ≤ 1 && q27 m (n / 3)

abbrev q5 := List (ℕ × ℕ)
abbrev q3 := ℕ × ℕ

def q11 (inst : q2) (b shift : ℕ) : Bool :=
  q27 inst.digits ((b % inst.w + inst.w - shift) % inst.w)

def q34 (inst : q2) (selected : q5) (n : ℕ) : Bool :=
  match selected.find? (fun pair => pair.1 == n % inst.v) with
  | none => false
  | some (_, shift) => q11 inst (n / inst.v) shift

def fields (inst : q2) (p : q3) : List ℕ :=
  (List.range inst.r).map (fun j => p.1 + j * p.2)

def q9 (inst : q2) : List q3 :=
  (List.range ((inst.n - 1) / (inst.r - 1))).flatMap fun step =>
    let d := step + 1
    (List.range (inst.n - (inst.r - 1) * d)).map fun start => (start + 1, d)

def score (inst : q2) (live : List q3) (a shift : ℕ) : ℕ :=
  (live.filter fun p => (fields inst p).any fun n =>
    n % inst.v == a && q11 inst (n / inst.v) shift).length

def live (inst : q2) (selected : q5) : List q3 :=
  (q9 inst).filter fun p => !(fields inst p).any (q34 inst selected)

def used (selected : q5) (a : ℕ) : Bool :=
  selected.any fun pair => pair.1 == a

def q8 (inst : q2) (selected : q5) : List (ℕ × ℕ) :=
  (List.range inst.v).flatMap fun a =>
    if eligible inst a && !used selected a then
      (List.range inst.w).map fun shift => (a, shift)
    else []

/-- `List.argmax` returns the first maximizer in the list, whose order is lexicographic. -/
def q26 (inst : q2) (selected : q5) : Option (ℕ × ℕ) :=
  let rating := fun b : ℕ × ℕ => score inst (live inst selected) b.1 b.2
  ((q8 inst selected).argmax rating).filter fun b => 0 < rating b

def q35 (inst : q2) (selected : q5) : q5 :=
  match q26 inst selected with
  | none => selected
  | some next => selected ++ [next]

def run (inst : q2) : ℕ → q5 → q5
  | 0, selected => selected
  | fuel + 1, selected =>
    match q26 inst selected with
    | none => selected
    | some next => run inst fuel (selected ++ [next])

def q14 : q5 := [(0, 0), (1, 0)]

def full : q2 := ⟨q, 2, r, N, 56⟩

def small : q2 := ⟨5, 2, 18, 68, 1⟩

def color (n : ℕ) : Fin 2 :=
  let a := n % full.v
  let red :=
    if a == 0 || a == 1 then q11 full (n / full.v) 0
    else if eligible full a then q34 full (run full q18 q14) n
    else false
  if red then 0 else 1

/-- The algorithmic candidate with the exact domain of the upstream answer. -/
def answer : Answer := ⟨r, fun x => color x.val⟩

set_option maxRecDepth 4096 in
set_option maxHeartbeats 500000 in
theorem smallModel :
    run small 4 q14 = [(0, 0), (1, 0), (18, 0), (3, 1)] := by
  decide

end KitamuraColoring.Greedy

namespace KitamuraColoring.Singer

open Polynomial

abbrev F := ZMod q
instance : Fact q.Prime := ⟨q_prime⟩

noncomputable def cubic : F[X] := X ^ 3 - X - 2

theorem cubic_monic : cubic.Monic := by
  have hx : (X ^ 3 - X : F[X]).Monic :=
    (monic_X.pow 3).sub_of_left (by simp)
  exact hx.sub_of_left (by
    have hh := natDegree_sub_eq_left_of_natDegree_lt (p := (X ^ 3 : F[X])) (q := X) (by simp)
    rw [degree_eq_natDegree hx.ne_zero, hh]
    have hc : (2 : F[X]).degree ≤ 0 := by
      simpa only [map_ofNat] using (degree_C_le : (C (2 : F)).degree ≤ 0)
    exact hc.trans_lt (by simp))

theorem cubic_degree : cubic.natDegree = 3 := by
  unfold cubic
  rw [natDegree_sub_eq_left_of_natDegree_lt, natDegree_sub_eq_left_of_natDegree_lt]
  · simp
  · simp
  · rw [natDegree_sub_eq_left_of_natDegree_lt (by simp : (X : F[X]).natDegree < (X ^ 3 : F[X]).natDegree)]
    simp

def q17 {R : Type*} [CommRing R] [Algebra F R]
    (x : R) (a : Greedy.Coefficients) : R :=
  algebraMap F R (a.1 : F) + algebraMap F R (a.2.1 : F) * x +
    algebraMap F R (a.2.2 : F) * x ^ 2

theorem evalMultiply {R : Type*} [CommRing R] [Algebra F R]
    (x : R) (hx : x ^ 3 = x + 2) (a b : Greedy.Coefficients) :
    q17 x (Greedy.multiply Greedy.full a b) = q17 x a * q17 x b := by
  rcases a with ⟨a0, a1, a2⟩
  rcases b with ⟨b0, b1, b2⟩
  have hx4 : x ^ 4 = x ^ 2 + 2 * x := by
    rw [show (4 : ℕ) = 3 + 1 by decide, pow_succ, hx]
    ring
  simp only [Greedy.multiply, Greedy.full, q17, ZMod.natCast_mod,
    Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, map_add, map_mul, map_ofNat, map_natCast]
  linear_combination
    -(↑a1 * ↑b2 + ↑a2 * ↑b1 : R) * hx - (↑a2 * ↑b2 : R) * hx4

theorem evalPowerAux {R : Type*} [CommRing R] [Algebra F R]
    (x : R) (hx : x ^ 3 = x + 2) (fuel n : ℕ) (hn : n ≤ fuel) :
    q17 x (Greedy.powerAux Greedy.full fuel n) = x ^ n := by
  induction fuel generalizing n with
  | zero =>
    have he : n = 0 := by omega
    subst n
    simp [Greedy.powerAux, q17]
  | succ fuel ih =>
    simp only [Greedy.powerAux]
    split
    · subst n
      simp [q17]
    · have hhalf : n / 2 ≤ fuel := by omega
      have hn' : n / 2 + n / 2 + n % 2 = n := by omega
      have hr : x ^ n = x ^ (n / 2) * x ^ (n / 2) * x ^ (n % 2) := by
        rw [← pow_add, ← pow_add, hn']
      rw [hr]
      split
      · rename_i h
        simp [evalMultiply x hx, ih _ hhalf, h]
      · have h : n % 2 = 1 := by omega
        have hone : q17 x (0, 1, 0) = x := by simp [q17]
        rw [evalMultiply x hx, evalMultiply x hx, ih _ hhalf, hone, h, pow_one]

theorem evalPower {R : Type*} [CommRing R] [Algebra F R]
    (x : R) (hx : x ^ 3 = x + 2) (n : ℕ) :
    q17 x (Greedy.powerX Greedy.full n) = x ^ n :=
  evalPowerAux x hx n n le_rfl

set_option maxRecDepth 4096 in
set_option maxHeartbeats 3000000 in
theorem frobenius_remainder :
    Greedy.powerX Greedy.full q = (645765156831, 2905943205739, 15168618137650) := by
  decide

theorem no_cubic_root (x : F) : ¬ cubic.IsRoot x := by
  intro h
  have hf : x ^ 3 - x - 2 = 0 := by simpa [Polynomial.IsRoot, cubic] using h
  have hx : x ^ 3 = x + 2 := by linear_combination hf
  have hy : (645765156831 : F) + 2905943205738 * x + 15168618137650 * x ^ 2 = 0 := by
    have he := evalPower x hx q
    have hp : x ^ q = x := by simp
    rw [frobenius_remainder, hp] at he
    simp [q17] at he
    linear_combination he
  have b0 : (17124145504135 : F) * (-2) + 22369007678038 * 645765156831 = 1 := by decide
  have b1 : (-17124145504135 : F) - 2 * 30471395711364 +
      22369007678038 * 2905943205738 + 8999629044500 * 645765156831 = 0 := by decide
  have b2 : (-30471395711364 : F) + 22369007678038 * 15168618137650 +
      8999629044500 * 2905943205738 + 23411242905704 * 645765156831 = 0 := by decide
  have b3 : (17124145504135 : F) + 8999629044500 * 15168618137650 +
      23411242905704 * 2905943205738 = 0 := by decide
  have b4 : (30471395711364 : F) + 23411242905704 * 15168618137650 = 0 := by decide
  have hone : (1 : F) = 0 := by
    linear_combination (17124145504135 + 30471395711364 * x) * hf +
      (22369007678038 + 8999629044500 * x + 23411242905704 * x ^ 2) * hy -
      b0 - x * b1 - x ^ 2 * b2 - x ^ 3 * b3 - x ^ 4 * b4
  exact one_ne_zero hone

theorem cubic_irreducible : Irreducible cubic :=
  Polynomial.irreducible_of_degree_le_three_of_not_isRoot (by simp [cubic_degree]) no_cubic_root

abbrev K := AdjoinRoot cubic
instance : Fact (Irreducible cubic) := ⟨cubic_irreducible⟩

end KitamuraColoring.Singer

namespace KitamuraColoring

/-- Nonzero differences of members have unique ordered representations. -/
def q13 {G : Type*} [AddCommGroup G] (C : Finset G) : Prop :=
  ∀ x ∈ C, ∀ y ∈ C, ∀ z ∈ C, ∀ u ∈ C,
    x ≠ y → x - y = z - u → x = z ∧ y = u

theorem q13.columnsFree {C : Finset (ZMod v)}
    (hs : q13 C) : ColumnsFree (C : Set (ZMod v)) := by
  intro x hx y hy z hz h
  by_cases e : x = y
  · subst x
    exact ⟨rfl, add_left_cancel h⟩
  · have h' : x - y = y - z := by linear_combination h
    exact (e (hs x hx y hy y hy z hz e h').1).elim

section Moments

variable {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]

noncomputable def bit (C : Finset G) (x : G) : ℝ := if x ∈ C then 1 else 0

noncomputable def q19 (C S : Finset G) (t : G) : ℝ :=
  ∑ i ∈ S, bit C (t + i)

theorem sum_bit_translate (C : Finset G) (i : G) :
    ∑ t : G, bit C (t + i) = C.card := by
  calc
    _ = ∑ t : G, bit C t := Equiv.sum_comp (Equiv.addRight i) (bit C)
    _ = _ := by simp [bit]

theorem overlap_first (C S : Finset G) :
    ∑ t : G, q19 C S t = (S.card : ℝ) * C.card := by
  unfold q19
  rw [Finset.sum_comm]
  simp [sum_bit_translate]

theorem bit_pair_bound (C : Finset G) (hs : q13 C) (i j : G) :
    ∑ t : G, bit C (t + i) * bit C (t + j) ≤ if i = j then (C.card : ℝ) else 1 := by
  classical
  by_cases h : i = j
  · subst j
    have hprod (x : G) : bit C x * bit C x = bit C x := by
      by_cases hx : x ∈ C <;> simp [bit, hx]
    simp [hprod, sum_bit_translate]
  · let good := (Finset.univ : Finset G).filter fun t => t + i ∈ C ∧ t + j ∈ C
    have hc : good.card ≤ 1 := by
      rw [Finset.card_le_one]
      intro x hx y hy
      have hx' := (Finset.mem_filter.mp hx).2
      have hy' := (Finset.mem_filter.mp hy).2
      have hne : x + i ≠ x + j := fun he => h (add_left_cancel he)
      have hdiff : (x + i) - (x + j) = (y + i) - (y + j) := by abel
      exact add_right_cancel (hs _ hx'.1 _ hx'.2 _ hy'.1 _ hy'.2 hne hdiff).1
    calc
      _ = (good.card : ℝ) := by
        have product (x : G) : bit C (x + i) * bit C (x + j) =
            if x + i ∈ C ∧ x + j ∈ C then 1 else 0 := by
          by_cases hi : x + i ∈ C <;> by_cases hj : x + j ∈ C <;> simp [bit, hi, hj]
        simp [product, good]
      _ ≤ _ := by simp [h]; exact_mod_cast hc

theorem overlap_second (C S : Finset G) (hs : q13 C) :
    ∑ t : G, q19 C S t ^ 2 ≤
      (S.card : ℝ) * ((C.card : ℝ) + S.card - 1) := by
  classical
  have expand (t : G) : q19 C S t ^ 2 =
      ∑ i ∈ S, ∑ j ∈ S, bit C (t + i) * bit C (t + j) := by
    rw [q19, pow_two, Finset.sum_mul]
    exact Finset.sum_congr rfl (fun i _ => Finset.mul_sum ..)
  simp only [expand]
  rw [Finset.sum_comm]
  calc
    _ ≤ ∑ _i ∈ S, ((C.card : ℝ) + S.card - 1) := by
      apply Finset.sum_le_sum
      intro i hi
      rw [Finset.sum_comm]
      calc
        _ ≤ ∑ j ∈ S, if i = j then (C.card : ℝ) else 1 :=
          Finset.sum_le_sum (fun j _ => bit_pair_bound C hs i j)
        _ = _ := by
          have h (j : G) : (if i = j then (C.card : ℝ) else 1) =
              1 + (if j = i then (C.card : ℝ) - 1 else 0) := by
            by_cases he : i = j <;> simp [he, eq_comm]
          simp [h, Finset.sum_add_distrib, hi]
          ring
    _ = _ := by simp; ring

theorem overlap_variance (C S : Finset G) (hs : q13 C) :
    let μ := (S.card : ℝ) * C.card / Fintype.card G
    ∑ t : G, (q19 C S t - μ) ^ 2 ≤
      (S.card : ℝ) * ((C.card : ℝ) + S.card - 1) - Fintype.card G * μ ^ 2 := by
  classical
  dsimp only
  set μ : ℝ := (S.card : ℝ) * C.card / Fintype.card G
  have hcard : (Fintype.card G : ℝ) ≠ 0 := by
    exact_mod_cast (Fintype.card_ne_zero : Fintype.card G ≠ 0)
  have hμ : (Fintype.card G : ℝ) * μ = (S.card : ℝ) * C.card := by
    dsimp [μ]
    field_simp
  have expand (t : G) : (q19 C S t - μ) ^ 2 =
      q19 C S t ^ 2 - q19 C S t * (2 * μ) + μ ^ 2 := by ring
  simp only [expand, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.sum_mul,
    Finset.sum_const, Finset.card_univ, nsmul_eq_mul, overlap_first]
  nlinarith only [overlap_second C S hs, congrArg (fun a : ℝ => a * (2 * μ)) hμ]

end Moments

end KitamuraColoring

namespace KitamuraColoring.Singer

open Polynomial

noncomputable section

theorem mk_low_injective {f g : F[X]} (hf : f.natDegree ≤ 2) (hg : g.natDegree ≤ 2)
    (h : AdjoinRoot.mk cubic f = AdjoinRoot.mk cubic g) : f = g := by
  have hdvd : cubic ∣ f - g := AdjoinRoot.mk_eq_zero.mp (by rw [map_sub, h, sub_self])
  by_contra he
  have hl := natDegree_le_of_dvd hdvd (sub_ne_zero.mpr he)
  rw [cubic_degree] at hl
  exact (by decide : ¬3 ≤ 2) (hl.trans (natDegree_sub_le_of_le hf hg))

/-- Normalized representatives of the lines of the plane spanned by 1 and X. -/
def line : Option F → F[X]
  | none => 1
  | some t => X + C t

theorem line_monic (i : Option F) : (line i).Monic := by
  cases i <;> simp [line, monic_X_add_C]

@[simp] theorem line_degree_some (i : F) : (line (some i)).natDegree = 1 := by
  simp [line]

theorem line_degree (i : Option F) : (line i).natDegree ≤ 1 := by
  cases i <;> simp [line]

theorem line_injective : Function.Injective line := by
  intro i j h
  cases i <;> cases j
  · rfl
  · have hn := congrArg natDegree h
    simp [line] at hn
  · have hn := congrArg natDegree h
    simp [line] at hn
  · simpa [line] using h

theorem line_product_unique (a b c d : Option F)
    (h : line a * line b = line c * line d) :
    (a = c ∧ b = d) ∨ (a = d ∧ b = c) := by
  have cancel {i j k : Option F} (e : line i * line j = line i * line k) : j = k :=
    line_injective (mul_left_cancel₀ (line_monic i).ne_zero e)
  cases a with
  | none =>
    by_cases hc : c = none
    · subst c
      exact Or.inl ⟨rfl, cancel h⟩
    by_cases hd : d = none
    · subst d
      exact Or.inr ⟨rfl, cancel (h.trans (mul_comm _ _))⟩
    obtain ⟨c', rfl⟩ := Option.ne_none_iff_exists'.mp hc
    obtain ⟨d', rfl⟩ := Option.ne_none_iff_exists'.mp hd
    have hn := congrArg natDegree h
    have hdegree : (line b).natDegree = 2 := by
      rw [natDegree_mul (line_monic (some c')).ne_zero (line_monic (some d')).ne_zero,
        line_degree_some, line_degree_some] at hn
      simpa only [line, one_mul] using hn
    have := line_degree b
    omega
  | some a =>
    have root_line (i : Option F) : (line i).eval (-a) = 0 ↔ i = some a := by
      cases i <;> simp [line, add_comm, add_neg_eq_zero]
    have he := congrArg (eval (-a)) h
    simp only [eval_mul, (root_line _).mpr rfl, zero_mul] at he
    rcases mul_eq_zero.mp he.symm with hc | hd
    · have e := (root_line c).mp hc
      subst c
      exact Or.inl ⟨rfl, cancel h⟩
    · have e := (root_line d).mp hd
      subst d
      exact Or.inr ⟨rfl, cancel (h.trans (mul_comm _ _))⟩

def q15 (i : Option F) : Kˣ :=
  Units.mk0 (AdjoinRoot.mk cubic (line i)) (fun h => by
    have hz : line i = 0 := mk_low_injective ((line_degree i).trans (by decide)) (by simp) (by simpa using h)
    exact (line_monic i).ne_zero hz)

def baseMap : Fˣ →* Kˣ := Units.map (algebraMap F K).toMonoidHom

def scalars : Subgroup Kˣ := baseMap.range

abbrev Q := Kˣ ⧸ scalars

def proj : Kˣ →* Q := QuotientGroup.mk' scalars

def q30 (i : Option F) : Q := proj (q15 i)

theorem q25 (a b : Kˣ) :
    proj a = proj b ↔ ∃ u : Fˣ, (a : K) = algebraMap F K (u : F) * (b : K) := by
  rw [show proj a = proj b ↔ a / b ∈ scalars from QuotientGroup.eq_iff_div_mem]
  constructor
  · rintro ⟨u, hu⟩
    refine ⟨u, (div_eq_iff (Units.ne_zero b)).mp ?_⟩
    simpa [baseMap] using (congrArg Units.val hu).symm
  · rintro ⟨u, hu⟩
    refine ⟨u, Units.ext ?_⟩
    simpa [baseMap] using ((div_eq_iff (Units.ne_zero b)).mpr hu).symm

theorem label_product_unique (a b c d : Option F)
    (h : q30 a * q30 b = q30 c * q30 d) :
    (a = c ∧ b = d) ∨ (a = d ∧ b = c) := by
  have hp : proj (q15 a * q15 b) = proj (q15 c * q15 d) := by
    simpa only [map_mul, q30] using h
  obtain ⟨u, hu⟩ := (q25 _ _).mp hp
  have deg (i j : Option F) : (line i * line j).natDegree ≤ 2 :=
    natDegree_mul_le_of_le (line_degree i) (line_degree j)
  have he : line a * line b = C (u : F) * (line c * line d) :=
    mk_low_injective (deg _ _) ((natDegree_C_mul_le _ _).trans (deg _ _))
      (by simpa [q15, AdjoinRoot.algebraMap_eq] using hu)
  have hm := congrArg leadingCoeff he
  simp only [leadingCoeff_mul, (line_monic _).leadingCoeff, leadingCoeff_C, mul_one] at hm
  apply line_product_unique
  simpa [← hm] using he

theorem label_injective : Function.Injective q30 := by
  intro a b h
  have ht : q30 a * q30 none = q30 b * q30 none := by rw [h]
  rcases label_product_unique a none b none ht with h' | h'
  · exact h'.1
  · exact h'.1.trans h'.2

theorem card_quotient : Nat.card Q = v := by
  let : Module.Finite F K := cubic_monic.finite_adjoinRoot
  have hK : Nat.card K = q ^ 3 := by
    rw [Module.natCard_eq_pow_finrank (K := F), Nat.card_zmod,
      (AdjoinRoot.powerBasis' cubic_monic).finrank]
    exact congrArg (q ^ ·) cubic_degree
  have hsc : Nat.card scalars = q - 1 := by
    have hmap := Units.map_injective (algebraMap F K).injective
    unfold scalars baseMap
    rw [← Nat.card_congr (MonoidHom.ofInjective hmap).toEquiv, Nat.card_units, Nat.card_zmod]
  apply Nat.eq_of_mul_eq_mul_right (by decide : 0 < q - 1)
  calc
    Nat.card Q * (q - 1) = Nat.card Kˣ := by
      rw [← hsc]
      exact scalars.index_mul_card
    _ = q ^ 3 - 1 := by rw [Nat.card_units, hK]
    _ = v * (q - 1) := by decide

def θ : K := AdjoinRoot.root cubic

def q32 : Q := q30 (some 0)

theorem generator_order : orderOf q32 = v := by
  have hne : q32 ≠ 1 := by
    intro h
    have hnone : q30 none = 1 := by simp [q30, q15, line]
    have := label_injective (h.trans hnone.symm)
    contradiction
  have hd := orderOf_dvd_natCard q32
  rw [card_quotient] at hd
  exact (v_prime.eq_one_or_self_of_dvd _ hd).resolve_left (orderOf_eq_one_iff.not.mpr hne)

def intExponent : ℤ →+ Additive Q where
  toFun n := Additive.ofMul (q32 ^ n)
  map_zero' := by simp
  map_add' a b := by simp [zpow_add]

def q12 : ZMod v →+ Additive Q :=
  ZMod.lift (A := Additive Q) v ⟨intExponent, by
    change Additive.ofMul (q32 ^ (v : ℤ)) = 0
    rw [zpow_natCast, ← generator_order, pow_orderOf_eq_one]
    rfl⟩

theorem exponent_pow (a : ZMod v) : (q12 a).toMul = q32 ^ a.val := by
  calc
    (q12 a).toMul = (q12 ((a.val : ℤ) : ZMod v)).toMul := by simp
    _ = _ := by
      unfold q12
      rw [ZMod.lift_coe]
      change q32 ^ (a.val : ℤ) = q32 ^ a.val
      rw [zpow_natCast]

theorem q29 : Function.Bijective q12 := by
  let : Finite Q := (Nat.card_pos_iff.mp (card_quotient ▸ Nat.ne_zero_iff_zero_lt.mp (by decide : v ≠ 0))).2
  apply (Nat.bijective_iff_injective_and_card _).mpr
  refine ⟨?_, by rw [Nat.card_zmod]; exact card_quotient.symm⟩
  intro a b h
  have he := congrArg Additive.toMul h
  rw [exponent_pow, exponent_pow] at he
  have hm := (pow_inj_mod (x := q32)).mp he
  rw [generator_order, Nat.mod_eq_of_lt a.val_lt, Nat.mod_eq_of_lt b.val_lt] at hm
  exact ZMod.val_injective v hm

theorem root_cubic : θ ^ 3 = θ + 2 := by
  have h : AdjoinRoot.mk cubic (X ^ 3 - X - 2) = 0 := AdjoinRoot.mk_self
  rw [map_sub, map_sub, map_pow, AdjoinRoot.mk_X, map_ofNat] at h
  change θ ^ 3 - θ - 2 = 0 at h
  linear_combination h

theorem rootUnit_val : ((q15 (some 0) : Kˣ) : K) = θ := by
  simp [q15, line, θ]

def q22 (a : Greedy.Coefficients) : F[X] :=
  C (a.1 : F) + C (a.2.1 : F) * X + C (a.2.2 : F) * X ^ 2

theorem coeffPoly_degree (a : Greedy.Coefficients) : (q22 a).natDegree ≤ 2 := by
  have h1 : (C (a.1 : F) + C (a.2.1 : F) * X).natDegree ≤ 2 := by
    exact (natDegree_add_le_of_le
      (show (C (a.1 : F)).natDegree ≤ 0 by simp)
      (show (C (a.2.1 : F) * X).natDegree ≤ 1 from (natDegree_C_mul_le ..).trans (by simp))).trans
      (by decide)
  have h2 : (C (a.2.2 : F) * X ^ 2).natDegree ≤ 2 :=
    (natDegree_C_mul_le ..).trans (by simp)
  simpa only [q22, max_self] using natDegree_add_le_of_le h1 h2

theorem coeffPoly_last (a : Greedy.Coefficients) : (q22 a).coeff 2 = (a.2.2 : F) := by
  simp [q22, coeff_X_pow]

theorem coeffPoly_eval (a : ZMod v) :
    AdjoinRoot.mk cubic (q22 (Greedy.powerX Greedy.full a.val)) =
      ((q15 (some 0) ^ a.val : Kˣ) : K) := by
  rw [Units.val_pow_eq_pow_val, rootUnit_val, ← evalPower θ root_cubic a.val]
  simp [q22, q17, θ, AdjoinRoot.algebraMap_eq]

theorem powerAux_last_lt (fuel n : ℕ) : (Greedy.powerAux Greedy.full fuel n).2.2 < q := by
  have hmul (a b : Greedy.Coefficients) : (Greedy.multiply Greedy.full a b).2.2 < q := by
    rcases a with ⟨a0, a1, a2⟩
    rcases b with ⟨b0, b1, b2⟩
    exact Nat.mod_lt _ q_prime.pos
  cases fuel with
  | zero => exact q_prime.pos
  | succ fuel =>
    simp only [Greedy.powerAux]
    split
    · exact q_prime.pos
    · split <;> apply hmul

end

/-- The actual eligible columns enumerated by the colouring algorithm. -/
def columns : Finset (ZMod v) :=
  Finset.univ.filter fun a => Greedy.eligible Greedy.full a.val

noncomputable section

theorem q28 (a : ZMod v) :
    a ∈ columns ↔ ∃ i, (q12 a).toMul = q30 i := by
  let coeffs := Greedy.powerX Greedy.full a.val
  have hp : proj (q15 (some 0) ^ a.val) = (q12 a).toMul := by
    rw [exponent_pow, map_pow]
    rfl
  have he := coeffPoly_eval a
  change AdjoinRoot.mk cubic (q22 coeffs) = ((q15 (some 0) ^ a.val : Kˣ) : K) at he
  constructor
  · intro h
    have hc : coeffs.2.2 = 0 := by simpa [columns, Greedy.eligible, coeffs] using h
    have polynomial : q22 coeffs = C (coeffs.1 : F) + C (coeffs.2.1 : F) * X := by
      simp [q22, hc]
    by_cases hb : (coeffs.2.1 : F) = 0
    · have ha : (coeffs.1 : F) ≠ 0 := by
        intro ha
        simp [polynomial, ha, hb] at he
        exact pow_ne_zero _ (Units.ne_zero (q15 (some 0))) he.symm
      refine ⟨none, hp ▸ (q25 _ _).mpr ⟨Units.mk0 _ ha, ?_⟩⟩
      rw [← he]
      simp [polynomial, hb, q15, line, AdjoinRoot.algebraMap_eq]
    · let t : F := (coeffs.1 : F) / (coeffs.2.1 : F)
      have ht : (coeffs.2.1 : F) * t = (coeffs.1 : F) := by
        dsimp [t]
        field_simp
      have heq : q22 coeffs = C (coeffs.2.1 : F) * line (some t) := by
        rw [polynomial, line, mul_add, ← C_mul, ht, add_comm]
      refine ⟨some t, hp ▸ (q25 _ _).mpr ⟨Units.mk0 _ hb, ?_⟩⟩
      rw [← he]
      simp [heq, q15, AdjoinRoot.algebraMap_eq]
  · rintro ⟨i, hx⟩
    have hpr : proj (q15 (some 0) ^ a.val) = proj (q15 i) := hp.trans hx
    obtain ⟨u, hu⟩ := (q25 _ _).mp hpr
    have hpoly : q22 coeffs = C (u : F) * line i :=
      mk_low_injective (coeffPoly_degree _) ((natDegree_C_mul_le ..).trans ((line_degree _).trans (by decide)))
        (by rw [he]; simpa [q15, AdjoinRoot.algebraMap_eq] using hu)
    have hz : (coeffs.2.2 : F) = 0 := by
      rw [← coeffPoly_last, hpoly]
      apply coeff_eq_zero_of_natDegree_lt
      exact ((natDegree_C_mul_le ..).trans (line_degree _)).trans_lt (by decide)
    have hc : coeffs.2.2 = 0 := by
      have h' := congrArg ZMod.val hz
      simpa [ZMod.val_natCast_of_lt (powerAux_last_lt a.val a.val), coeffs, Greedy.powerX] using h'
    simpa [columns, Greedy.eligible, coeffs] using hc

theorem columns_card : columns.card = q + 1 := by
  let e := Equiv.ofBijective q12 q29
  let f (i : Option F) := e.symm (Additive.ofMul (q30 i))
  have image : columns = Finset.univ.image f := by
    ext a
    rw [q28]
    simp only [Finset.mem_image, Finset.mem_univ, true_and]
    apply exists_congr
    intro i
    change (e a).toMul = q30 i ↔ e.symm (Additive.ofMul (q30 i)) = a
    rw [Equiv.symm_apply_eq]
    exact ⟨fun h => (congrArg Additive.ofMul h).symm, fun h => (congrArg Additive.toMul h).symm⟩
  have hinj : Function.Injective f := e.symm.injective.comp (Additive.ofMul.injective.comp label_injective)
  rw [image, Finset.card_image_of_injective _ hinj]
  simp [ZMod.card]

theorem columns_uniqueDifferences : q13 columns := by
  intro x hx y hy z hz u hu hne hd
  obtain ⟨a, ha⟩ := (q28 x).mp hx
  obtain ⟨b, hb⟩ := (q28 y).mp hy
  obtain ⟨c, hc⟩ := (q28 z).mp hz
  obtain ⟨d, hdd⟩ := (q28 u).mp hu
  have had : q30 a * q30 d = q30 c * q30 b := by
    have hsum : x + u = z + y := sub_eq_sub_iff_add_eq_add.mp hd
    have hh := congrArg q12 hsum
    rw [map_add, map_add] at hh
    have he := congrArg Additive.toMul hh
    change (q12 x).toMul * (q12 u).toMul = (q12 z).toMul * (q12 y).toMul at he
    rwa [ha, hb, hc, hdd] at he
  rcases label_product_unique a d c b had with ⟨hac, hdb⟩ | ⟨hab, _⟩
  · subst c
    subst d
    exact ⟨q29.injective (Additive.toMul.injective (ha.trans hc.symm)),
      q29.injective (Additive.toMul.injective (hb.trans hdd.symm))⟩
  · subst b
    exact (hne (q29.injective (Additive.toMul.injective (ha.trans hb.symm)))).elim

end

end KitamuraColoring.Singer


namespace KitamuraColoring

open Finset

def window : ℕ := 100000000000000000000
def q31 : ℕ := 20000000000
def q33 : ℕ := 100000000000

def q16 (a d : ZMod v) (j : ℕ) : ZMod v := a + (j : ZMod v) * d

theorem q10 (a d : ZMod v) (hd : d ≠ 0) {i j : ℕ}
    (hi : i < v) (hj : j < v) (h : q16 a d i = q16 a d j) : i = j := by
  let : Fact v.Prime := ⟨v_prime⟩
  have he : (i : ZMod v) = j := mul_right_cancel₀ hd (add_left_cancel h)
  simpa only [ZMod.val_natCast_of_lt hi, ZMod.val_natCast_of_lt hj] using congrArg ZMod.val he

def tail (C : Finset (ZMod v)) (a d : ZMod v) : Finset ℕ :=
  (Ico r (r + window)).filter fun j => q16 a d j ∈ C

theorem tail_card_bound (C : Finset (ZMod v)) (hs : q13 C)
    (a d : ZMod v) (hd : d ≠ 0) :
    (tail C a d).card ≤ q31 := by
  let T := tail C a d
  let f (p : ℕ × ℕ) : ℤ := (p.1 : ℤ) - p.2
  have bound : r + window < v := by decide
  have hb : T.offDiag.card ≤ (Ioo (-(window : ℤ)) (window : ℤ)).card := by
    apply Finset.card_le_card_of_injOn f
    · intro p hp
      have hp' := Finset.mem_offDiag.mp hp
      have h1 := Finset.mem_Ico.mp (Finset.mem_filter.mp hp'.1).1
      have h2 := Finset.mem_Ico.mp (Finset.mem_filter.mp hp'.2.1).1
      exact Finset.mem_Ioo.mpr (by dsimp [f]; omega)
    · intro p hp t ht e
      have hp' := Finset.mem_offDiag.mp hp
      have ht' := Finset.mem_offDiag.mp ht
      obtain ⟨hpi, hpc⟩ := Finset.mem_filter.mp hp'.1
      obtain ⟨hpj, hpd⟩ := Finset.mem_filter.mp hp'.2.1
      obtain ⟨hti, htc⟩ := Finset.mem_filter.mp ht'.1
      obtain ⟨htj, htd⟩ := Finset.mem_filter.mp ht'.2.1
      have vp1 := (Finset.mem_Ico.mp hpi).2.trans bound
      have vp2 := (Finset.mem_Ico.mp hpj).2.trans bound
      have vt1 := (Finset.mem_Ico.mp hti).2.trans bound
      have vt2 := (Finset.mem_Ico.mp htj).2.trans bound
      have e' := congrArg (fun i : ℤ => (i : ZMod v)) e
      simp only [f, Int.cast_sub, Int.cast_natCast] at e'
      have ed : q16 a d p.1 - q16 a d p.2 = q16 a d t.1 - q16 a d t.2 := by
        unfold q16
        linear_combination d * e'
      have en : q16 a d p.1 ≠ q16 a d p.2 :=
        fun h => hp'.2.2 (q10 _ _ hd vp1 vp2 h)
      obtain ⟨ei, ej⟩ := hs _ hpc _ hpd _ htc _ htd en ed
      exact Prod.ext (q10 _ _ hd vp1 vt1 ei)
        (q10 _ _ hd vp2 vt2 ej)
  rw [Finset.offDiag_card, Int.card_Ioo] at hb
  change T.card ≤ q31
  by_contra! h
  have hm : q31 * (q31 - 1) ≤ T.card * (T.card - 1) :=
    Nat.mul_le_mul h.le (Nat.sub_le_sub_right h.le 1)
  exact (by decide : ¬q31 * (q31 - 1) ≤
    ((window : ℤ) - -(window : ℤ) - 1).toNat)
      (hm.trans (by simpa only [Nat.mul_sub_left_distrib, Nat.mul_one] using hb))

def firstHits (C : Finset (ZMod v)) (a d : ZMod v) : Finset ℕ :=
  (range r).filter fun j => q16 a d j ∈ C

/-- The q19 variance and short-tail Sidon bound give a uniform hit count. -/
theorem hit_count (C : Finset (ZMod v)) (hc : C.card = q + 1)
    (hu : q13 C) (a d : ZMod v) (hd : d ≠ 0) :
    hitFloor ≤ (firstHits C a d).card := by
  classical
  let S := (range r).image (q16 0 d)
  have hr : r < v := q7.2.1
  have hS : S.card = r := by
    rw [(Finset.card_image_iff.mpr (fun _ hi _ hj h =>
      q10 _ _ hd ((Finset.mem_range.mp hi).trans hr)
        ((Finset.mem_range.mp hj).trans hr) h)), Finset.card_range]
  let μ : ℝ := (r : ℝ) * ((q + 1 : ℕ) : ℝ) / (v : ℝ)
  have hμ : (hitFloor : ℝ) + q31 + q33 ≤ μ := by
    norm_num [μ, hitFloor, q31, q33, r, v, q]
  let tests := (range window).image (q16 a d)
  have htests : tests.card = window := by
    have hlen : window < v := by decide
    rw [(Finset.card_image_iff.mpr (fun _ hi _ hj h =>
      q10 _ _ hd ((Finset.mem_range.mp hi).trans hlen)
        ((Finset.mem_range.mp hj).trans hlen) h)), Finset.card_range]
  by_contra! hl
  have le_test (t : ℕ) (ht : t < window) :
      q19 C S (q16 a d t) ≤ (hitFloor : ℝ) + q31 := by
    let R := ((range r).image (t + ·)).filter fun j => q16 a d j ∈ C
    have hR : q19 C S (q16 a d t) = R.card := by
      unfold q19
      dsimp only [S, R]
      rw [Finset.sum_image (fun _ hi _ hj h =>
        q10 _ _ hd ((Finset.mem_range.mp hi).trans hr)
          ((Finset.mem_range.mp hj).trans hr) h)]
      have had (j : ℕ) : q16 a d t + q16 0 d j = q16 a d (t + j) := by
        simp only [q16, zero_add, Nat.cast_add]
        ring
      simp only [had, bit, ← Finset.sum_boole]
      rw [Finset.sum_image (fun _ _ _ _ h => Nat.add_left_cancel h)]
    have hsubset : R ⊆ firstHits C a d ∪ tail C a d := by
      intro j hj
      obtain ⟨hidx, hjC⟩ := Finset.mem_filter.mp hj
      obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hidx
      have hi' := Finset.mem_range.mp hi
      by_cases h : t + i < r
      · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr h, hjC⟩)
      · exact Finset.mem_union_right _ (Finset.mem_filter.mpr
          ⟨Finset.mem_Ico.mpr (by omega), hjC⟩)
    rw [hR]
    have hcard := (Finset.card_le_card hsubset).trans (Finset.card_union_le _ _)
    exact_mod_cast hcard.trans (Nat.add_le_add hl.le (tail_card_bound C hu a d hd))
  have lower : (window : ℝ) * (q33 : ℝ) ^ 2 ≤
      ∑ g : ZMod v, (q19 C S g - μ) ^ 2 := calc
    _ = ∑ _g ∈ tests, (q33 : ℝ) ^ 2 := by simp [htests]
    _ ≤ ∑ g ∈ tests, (q19 C S g - μ) ^ 2 := by
      apply Finset.sum_le_sum
      intro g hg
      obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hg
      have he := le_test j (Finset.mem_range.mp hj)
      have hdv : 0 ≤ (q33 : ℝ) := Nat.cast_nonneg _
      have hmul := mul_nonneg (show 0 ≤ μ - q19 C S (q16 a d j) - q33 by linarith)
        (show 0 ≤ μ - q19 C S (q16 a d j) + q33 by linarith)
      nlinarith only [hmul]
    _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (by
      intro i _ _
      exact sq_nonneg _)
  have upper := overlap_variance C S hu
  dsimp only at upper
  rw [hS, hc, ZMod.card] at upper
  have numeric :
      (r : ℝ) * ((((q + 1 : ℕ) : ℝ)) + r - 1) - v * μ ^ 2 <
        (window : ℝ) * (q33 : ℝ) ^ 2 := by
    norm_num [μ, q, v, r, window, q33]
  exact (not_lt_of_ge (lower.trans upper)) numeric

end KitamuraColoring

namespace KitamuraColoring.Greedy

open Finset


theorem used_iff {s : q5} {a : ℕ} :
    used s a = true ↔ ∃ b ∈ s, (b : ℕ × ℕ).1 = a := by
  simp [used]

theorem mem_candidates {s : q5} {b : ℕ × ℕ} :
    b ∈ q8 full s ↔ b.1 < v ∧ eligible full b.1 = true ∧
      used s b.1 = false ∧ b.2 < w := by
  rcases b with ⟨a, shift⟩
  simp only [q8, List.mem_flatMap, List.mem_range]
  constructor
  · rintro ⟨i, hi, hs⟩
    split at hs
    · rename_i h
      obtain ⟨j, hj, hji⟩ := List.mem_map.mp hs
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj hji
      have he := Bool.and_eq_true_iff.mp h
      exact ⟨hi, he.1, Bool.eq_false_of_not_eq_true' he.2, List.mem_range.mp hj⟩
    · simp at hs
  · rintro ⟨ha, he, hu, hw⟩
    exact ⟨a, ha, by simpa [he, hu] using (show shift < full.w from hw)⟩

theorem best_mem {inst : q2} {s : q5} {b : ℕ × ℕ} (h : q26 inst s = some b) :
    b ∈ q8 inst s := by
  unfold q26 at h
  exact List.argmax_mem (by simpa only [Option.mem_def] using Option.eq_some_of_filter_eq_some h)

theorem argmax_positive {α : Type*} (ls : List α) (rating : α → ℕ)
    {b : α} (hb : b ∈ ls) (positive : 0 < rating b) :
    ∃ chosen, (ls.argmax rating).filter (fun c => decide (0 < rating c)) = some chosen ∧
      ∀ c ∈ ls, rating c ≤ rating chosen := by
  cases h : ls.argmax rating with
  | none => simp [List.argmax_eq_none.mp h] at hb
  | some chosen =>
    have hmem : chosen ∈ ls.argmax rating := by rw [Option.mem_def]; exact h
    have hm : ∀ c ∈ ls, rating c ≤ rating chosen :=
      fun _ hc => List.le_of_mem_argmax hc hmem
    have hp : 0 < rating chosen := positive.trans_le (hm _ hb)
    exact ⟨chosen, Option.filter_some_pos (decide_eq_true hp), hm⟩

theorem exists_best {inst : q2} {s : q5} {b : ℕ × ℕ} (hb : b ∈ q8 inst s)
    (positive : 0 < score inst (live inst s) b.1 b.2) :
    ∃ chosen, q26 inst s = some chosen ∧
      ∀ c ∈ q8 inst s, score inst (live inst s) c.1 c.2 ≤
        score inst (live inst s) chosen.1 chosen.2 := by
  obtain ⟨c, hc, hm⟩ := @argmax_positive (ℕ × ℕ) (q8 inst s)
    (fun c => score inst (live inst s) c.1 c.2) b hb positive
  refine ⟨c, ?_, hm⟩
  unfold q26
  exact hc

theorem run_succ_end (s : q5) (n : ℕ) {inst : q2} :
    run inst (n + 1) s = q35 inst (run inst n s) := by
  induction n generalizing s with
  | zero =>
    cases h : q26 inst s <;> simp [run, q35, h]
  | succ n ih =>
    cases h : q26 inst s with
    | none => simp only [run, h, q35]
    | some b => simpa only [run, h] using ih (s ++ [b])

theorem mem_fields {inst : q2} {p : q3} {n : ℕ} :
    n ∈ fields inst p ↔ ∃ j < inst.r, p.1 + j * p.2 = n := by
  simp only [fields, List.mem_map, List.mem_range]

theorem mem_progressions_of_pos {inst : q2} (hr : 0 < inst.r - 1) {p : q3} :
    p ∈ q9 inst ↔ 1 ≤ p.1 ∧ 0 < p.2 ∧ p.1 + (inst.r - 1) * p.2 ≤ inst.n := by
  rcases p with ⟨a, d⟩
  unfold q9
  simp only [List.mem_flatMap, List.mem_range, List.mem_map, Prod.mk.injEq]
  constructor
  · rintro ⟨k, _, j, hj, rfl, rfl⟩
    exact ⟨by omega, by omega, by omega⟩
  · rintro ⟨ha, hd, hlast⟩
    have hk : d ≤ (inst.n - 1) / (inst.r - 1) := by
      refine (Nat.le_div_iff_mul_le hr).mpr ?_
      rw [Nat.mul_comm]
      omega
    refine ⟨d - 1, by omega, a - 1, ?_, by omega, by omega⟩
    rw [show d - 1 + 1 = d by omega]
    omega

theorem q24 {p : q3} :
    p ∈ q9 full ↔ 1 ≤ p.1 ∧ 0 < p.2 ∧ p.1 + (r - 1) * p.2 ≤ N :=
  mem_progressions_of_pos (inst := full) (by decide)

theorem progressions_nodup {inst : q2} : (q9 inst).Nodup := by
  unfold q9
  rw [List.nodup_flatMap]
  refine ⟨fun k _ => List.nodup_range.map (fun _ _ e => by
    have := congrArg Prod.fst e
    omega), ?_⟩
  refine List.Pairwise.imp ?_ List.nodup_range
  intro a b h
  apply List.disjoint_left.mpr
  intro p h₁ h₂
  obtain ⟨_, _, rfl⟩ := List.mem_map.mp h₁
  obtain ⟨_, _, he⟩ := List.mem_map.mp h₂
  exact h (by have := congrArg Prod.snd he; omega)

theorem mem_live {inst : q2} {s : q5} {p : q3} :
    p ∈ live inst s ↔ p ∈ q9 inst ∧
      ∀ n ∈ fields inst p, q34 inst s n = false := by
  simp [live, Bool.not_eq_true]

def hitsPairFor (inst : q2) (b : ℕ × ℕ) (p : q3) : Bool :=
  (fields inst p).any fun n => n % inst.v == b.1 && q11 inst (n / inst.v) b.2

abbrev hitsPair := hitsPairFor full

theorem score_card {inst : q2} (s : q5) (b : ℕ × ℕ) :
    score inst (live inst s) b.1 b.2 =
      ((live inst s).toFinset.filter (fun p => hitsPairFor inst b p)).card := by
  rw [← List.toFinset_filter, List.toFinset_card_of_nodup]
  · rfl
  · exact (progressions_nodup.filter _).filter _

theorem old_red {inst : q2} {s : q5} {b : ℕ × ℕ} {n : ℕ} (h : q34 inst s n = true) :
    q34 inst (s ++ [b]) n = true := by
  unfold q34 at h ⊢
  rw [List.find?_append]
  split at h <;> rename_i hf
  · contradiction
  · simpa [hf] using h

theorem new_red {inst : q2} {s : q5} {b : ℕ × ℕ} {n : ℕ}
    (unused : used s b.1 = false) (ha : n % inst.v = b.1)
    (hr : q11 inst (n / inst.v) b.2 = true) :
    q34 inst (s ++ [b]) n = true := by
  have hnone : s.find? (fun p => p.1 == n % inst.v) = none := by
    rw [List.find?_eq_none]
    intro p hp e
    have hused : used s b.1 = true := used_iff.mpr ⟨p, hp, (beq_iff_eq.mp e).trans ha⟩
    simp [unused] at hused
  rw [ha] at hnone
  simpa [q34, ha, hnone] using hr

theorem allowed_spec (m z : ℕ) :
    q27 m z = true ↔ q6 m z := by
  induction m generalizing z with
  | zero => simp [q27, q6]
  | succ m ih => simp [q27, q6, ih]

theorem translated_val (b shift : ℕ) (hs : shift < w) :
    ((b % w + w - shift) % w) = ((b : ZMod w) - (shift : ZMod w)).val := by
  have he : (((b % w + w - shift) % w : ℕ) : ZMod w) =
      (b : ZMod w) - (shift : ZMod w) := by
    rw [ZMod.natCast_mod, Nat.cast_sub (by omega : shift ≤ b % w + w), Nat.cast_add,
      ZMod.natCast_self, add_zero, ZMod.natCast_mod]
  simpa only [ZMod.val_natCast_of_lt (Nat.mod_lt _ (by decide : 0 < w))] using
    congrArg ZMod.val he

theorem translation_spec (b shift : ℕ) (hs : shift < w) :
    q11 full b shift = true ↔ q6 56
      ((b : ZMod w) - (shift : ZMod w)).val := by
  change q27 56 ((b % w + w - shift) % w) = true ↔ _
  rw [translated_val _ _ hs, allowed_spec]

/-- Read a binary numeral as ternary, preserving digits. -/
def q23 : ℕ → ℕ → ℕ
  | 0, _ => 0
  | m + 1, n => n % 2 + 3 * q23 m (n / 2)

theorem encode_lt (m n : ℕ) : q23 m n < 3 ^ m := by
  induction m generalizing n with
  | zero => simp [q23]
  | succ m ih =>
    rw [q23, pow_succ]
    have := ih (n / 2)
    omega

theorem encode_digits (m n : ℕ) : q6 m (q23 m n) := by
  induction m generalizing n with
  | zero => rfl
  | succ m ih =>
    rw [q23, q6]
    constructor
    · omega
    · have h : (n % 2 + 3 * q23 m (n / 2)) / 3 = q23 m (n / 2) := by omega
      rw [h]
      exact ih _

theorem encode_inj (m i j : ℕ) (hi : i < 2 ^ m) (hj : j < 2 ^ m)
    (h : q23 m i = q23 m j) : i = j := by
  induction m generalizing i j with
  | zero => simp at hi hj; omega
  | succ m ih =>
    rw [q23, q23] at h
    rw [pow_succ] at hi hj
    have he : i / 2 = j / 2 := ih _ _ (by omega) (by omega) (by omega)
    omega

def shiftFor (b i : ℕ) : ℕ := ((b : ZMod w) - (q23 56 i : ZMod w)).val

theorem shiftFor_lt (b i : ℕ) : shiftFor b i < w := ZMod.val_lt _

theorem shiftFor_hits (b i : ℕ) : q11 full b (shiftFor b i) = true := by
  apply (translation_spec _ _ (shiftFor_lt ..)).mpr
  unfold shiftFor
  rw [ZMod.natCast_zmod_val, sub_sub_cancel,
    ZMod.val_natCast_of_lt (show q23 56 i < w from encode_lt ..)]
  exact encode_digits ..

theorem shiftFor_inj (b i j : ℕ) (hi : i < 2 ^ 56) (hj : j < 2 ^ 56)
    (h : shiftFor b i = shiftFor b j) : i = j := by
  have e := ZMod.val_injective w h
  have e' : (q23 56 i : ZMod w) = (q23 56 j : ZMod w) := sub_right_injective e
  apply encode_inj 56 i j hi hj
  have hv := congrArg ZMod.val e'
  rw [ZMod.val_natCast_of_lt (show q23 56 i < w from encode_lt 56 i),
    ZMod.val_natCast_of_lt (show q23 56 j < w from encode_lt 56 j)] at hv
  exact hv

end KitamuraColoring.Greedy

namespace KitamuraColoring.Greedy

open Finset



theorem mem_eligible {a : ZMod v} :
    a ∈ Singer.columns ↔ eligible full a.val = true := by
  simp [Singer.columns]

theorem mem_hit {a d : ZMod v} {j : ℕ} :
    j ∈ firstHits Singer.columns a d ↔ j < r ∧ q16 a d j ∈ Singer.columns := by
  simp [firstHits]


def coord (p : q3) (j : ℕ) : ℕ := (p.1 + j * p.2) % v

theorem diff_lt_of_end {a d : ℕ} (ha : 1 ≤ a) (hl : a + (r - 1) * d ≤ N) : d < v := by
  have hd : d ≤ (N - 1) / (r - 1) := by
    refine (Nat.le_div_iff_mul_le (by decide : 0 < r - 1)).mpr ?_
    rw [Nat.mul_comm]
    omega
  rw [q7.2.2.1] at hd
  have hpos : 0 < v := by decide
  omega

theorem diff_lt {p : q3} (hp : p ∈ q9 full) : p.2 < v :=
  diff_lt_of_end ((q24 (p := p)).mp hp).1 ((q24 (p := p)).mp hp).2.2

theorem diff_nonzero {p : q3} (hp : p ∈ q9 full) :
    (p.2 : ZMod v) ≠ 0 := by
  intro h
  have he := congrArg ZMod.val h
  rw [ZMod.val_natCast_of_lt (diff_lt hp), ZMod.val_zero] at he
  exact (Nat.ne_of_gt (q24.mp hp).2.1) he

theorem point_val (p : q3) (j : ℕ) :
    (q16 (p.1 : ZMod v) (p.2 : ZMod v) j).val = coord p j := by
  unfold coord
  rw [← ZMod.val_natCast v (p.1 + j * p.2)]
  simp only [q16, Nat.cast_add, Nat.cast_mul]

theorem coord_inj {p : q3} (hp : p ∈ q9 full)
    {i j : ℕ} (hi : i < r) (hj : j < r) (h : coord p i = coord p j) : i = j := by
  apply q10 (p.1 : ZMod v) _ (diff_nonzero hp)
    (hi.trans q7.2.1) (hj.trans q7.2.1)
  apply ZMod.val_injective v
  simpa only [point_val] using h

def choices (s : q5) : Finset (ℕ × ℕ) := (q8 full s).toFinset

theorem choices_card_aux (s : q5) (width : ℕ) (hw : w ≤ width) :
    (choices s).card ≤ (q + 1) * width := by
  obtain ⟨colNums, hcols⟩ : ∃ A : Finset ℕ, A = Singer.columns.image ZMod.val := ⟨_, rfl⟩
  have hcard : colNums.card = q + 1 := by
    rw [hcols, Finset.card_image_of_injective _ (ZMod.val_injective v), Singer.columns_card]
  have hsubset : choices s ⊆ colNums ×ˢ range width := by
    intro b hb
    have ⟨ha, he, _, hs⟩ := (mem_candidates (s := s) (b := b)).mp (List.mem_toFinset.mp hb)
    apply (Finset.mem_product (s := colNums) (t := range width) (p := b)).mpr
    refine ⟨?_, Finset.mem_range.mpr (hs.trans_le hw)⟩
    rw [hcols]
    refine Finset.mem_image.mpr ⟨(b.1 : ZMod v), ?_, ZMod.val_natCast_of_lt ha⟩
    exact mem_eligible.mpr (by rwa [ZMod.val_natCast_of_lt ha])
  exact (Finset.card_le_card hsubset).trans (by
    rw [Finset.card_product colNums (range width), Finset.card_range, hcard])

theorem choices_card (s : q5) : (choices s).card ≤ (q + 1) * w :=
  choices_card_aux s w le_rfl

def seenHits (s : q5) (p : q3) : Finset ℕ :=
  (firstHits Singer.columns (p.1 : ZMod v) (p.2 : ZMod v)).filter fun j =>
    used s (coord p j)

def unusedHits (s : q5) (p : q3) : Finset ℕ :=
  (firstHits Singer.columns (p.1 : ZMod v) (p.2 : ZMod v)).filter fun j =>
    used s (coord p j) = false

theorem unusedHits_card (s : q5) (p : q3) (hp : p ∈ q9 full) :
    hitFloor - s.length ≤ (unusedHits s p).card := by
  have hseen : (seenHits s p).card ≤ s.length := by
    refine le_trans (Finset.card_le_card_of_injOn (coord p)
        (s := seenHits s p) (t := (s.map Prod.fst).toFinset) ?_ ?_)
      (by simpa using (s.map Prod.fst).toFinset_card_le)
    · intro j hj
      have hj' := (Finset.mem_filter.mp hj).2
      obtain ⟨b, hb, eb⟩ := used_iff.mp hj'
      exact List.mem_toFinset.mpr (List.mem_map.mpr ⟨b, hb, eb⟩)
    · intro i hi j hj e
      have hi' := (mem_hit.mp (Finset.mem_filter.mp hi).1).1
      have hj' := (mem_hit.mp (Finset.mem_filter.mp hj).1).1
      exact coord_inj hp hi' hj' e
  have hpartition : (seenHits s p).card + (unusedHits s p).card =
      (firstHits Singer.columns (p.1 : ZMod v) (p.2 : ZMod v)).card := by
    simpa [seenHits, unusedHits, Bool.not_eq_true] using
      (firstHits Singer.columns (p.1 : ZMod v) (p.2 : ZMod v)).card_filter_add_card_filter_not
        (fun j => used s (coord p j))
  have hits := hit_count Singer.columns Singer.columns_card Singer.columns_uniqueDifferences
    (p.1 : ZMod v) (p.2 : ZMod v) (diff_nonzero hp)
  omega

theorem unused_hit_spec {s : q5} {p : q3} {j : ℕ} :
    j ∈ unusedHits s p ↔
      (j < r ∧ q16 (p.1 : ZMod v) (p.2 : ZMod v) j ∈ Singer.columns) ∧
      used s (coord p j) = false := by rw [unusedHits, Finset.mem_filter, mem_hit]


/-- Each unassigned hit column offers at least \(k\) translations for \(k\le 2^{56}\). -/
theorem many_choices_aux (s : q5) (hsize : s.length ≤ q18 + 2)
    (p : q3) (hp : p ∈ q9 full) (k : ℕ) (hk : k ≤ 2 ^ 56) :
    (hitFloor - 2 - q18) * k ≤ ((choices s).filter fun b => hitsPair b p).card := by
  obtain ⟨U, hUeq⟩ : ∃ A : Finset ℕ, A = unusedHits s p := ⟨_, rfl⟩
  let encodePair (x : ℕ × ℕ) : ℕ × ℕ :=
    (coord p x.1, shiftFor ((p.1 + x.1 * p.2) / v) x.2)
  have hcount : (hitFloor - 2 - q18) * k ≤ (U ×ˢ range k).card := by
    rw [Finset.card_product U (range k), Finset.card_range]
    have hU : hitFloor - s.length ≤ U.card := by rw [hUeq]; exact unusedHits_card s p hp
    exact Nat.mul_le_mul_right _ (by omega)
  refine hcount.trans (Finset.card_le_card_of_injOn encodePair ?_ ?_)
  · intro x hx
    have hU := ((Finset.mem_product (s := U) (t := range k) (p := x)).mp hx).1
    rw [hUeq] at hU
    obtain ⟨⟨hjRange, hjC⟩, unused⟩ := unused_hit_spec.mp hU
    have held := mem_eligible.mp hjC
    rw [point_val] at held
    have hshift := shiftFor_lt ((p.1 + x.1 * p.2) / v) x.2
    apply Finset.mem_filter.mpr
    refine ⟨List.mem_toFinset.mpr (mem_candidates.mpr
      ⟨Nat.mod_lt _ (by decide : v > 0), held, unused, hshift⟩), ?_⟩
    exact List.any_eq_true.mpr
      ⟨p.1 + x.1 * p.2, mem_fields.mpr ⟨x.1, hjRange, rfl⟩,
        Bool.and_eq_true_iff.mpr ⟨beq_self_eq_true _, shiftFor_hits _ _⟩⟩
  · intro x hx y hy e
    obtain ⟨hx₁, hx₂⟩ := (Finset.mem_product (s := U) (t := range k) (p := x)).mp hx
    obtain ⟨hy₁, hy₂⟩ := (Finset.mem_product (s := U) (t := range k) (p := y)).mp hy
    rw [hUeq] at hx₁ hy₁
    have hxi := (unused_hit_spec.mp hx₁).1.1
    have hyi := (unused_hit_spec.mp hy₁).1.1
    have e₁ := coord_inj hp hxi hyi (congrArg Prod.fst e)
    have e₂ := congrArg Prod.snd e
    change shiftFor ((p.1 + x.1 * p.2) / v) x.2 =
      shiftFor ((p.1 + y.1 * p.2) / v) y.2 at e₂
    rw [← e₁] at e₂
    exact Prod.ext e₁ (shiftFor_inj _ _ _ ((Finset.mem_range.mp hx₂).trans_le hk)
      ((Finset.mem_range.mp hy₂).trans_le hk) e₂)

theorem many_choices (s : q5) (hsize : s.length ≤ q18 + 2)
    (p : q3) (hp : p ∈ q9 full) :
    q20 ≤ ((choices s).filter fun b => hitsPair b p).card :=
  many_choices_aux s hsize p hp (2 ^ 56) le_rfl

def q1 (s : q5) : Finset q3 := (live full s).toFinset

def q21 (s : q5) (b : ℕ × ℕ) : Finset q3 :=
  (q1 s).filter (fun p => hitsPair b p)

theorem no_new_live (s : q5) (b : ℕ × ℕ) :
    q1 (s ++ [b]) ⊆ q1 s := by
  intro p hp
  have ⟨hprog, hp'⟩ := mem_live.mp (List.mem_toFinset.mp hp)
  refine List.mem_toFinset.mpr (mem_live.mpr ⟨hprog, ?_⟩)
  intro n hn
  apply Bool.eq_false_iff.mpr
  intro h
  have he := old_red (b := b) h
  rw [hp' n hn] at he
  exact Bool.false_ne_true he

theorem remaining_after {s : q5} {b : ℕ × ℕ} (hb : b ∈ choices s) :
    q1 (s ++ [b]) ⊆ (q1 s) \ q21 s b := by
  intro p hp
  refine Finset.mem_sdiff.mpr ⟨no_new_live s b hp, ?_⟩
  intro hit
  unfold q21 at hit
  obtain ⟨n, hn, hhit⟩ := List.any_eq_true.mp (Finset.mem_filter.mp hit).2
  have unused := (mem_candidates.mp (List.mem_toFinset.mp hb)).2.2.1
  have he := new_red (inst := full) unused (beq_iff_eq.mp (Bool.and_eq_true_iff.mp hhit).1)
    (Bool.and_eq_true_iff.mp hhit).2
  rw [(mem_live.mp (List.mem_toFinset.mp hp)).2 n hn] at he
  exact Bool.false_ne_true he

theorem remaining_card_mul (s : q5) (width height : ℕ)
    (hwidth : N + 1 ≤ width) (hheight : v ≤ height) :
    (q1 s).card ≤ width * height := by
  have hsub : q1 s ⊆ range width ×ˢ range height := by
    intro p hp
    have hprog := (mem_live.mp (List.mem_toFinset.mp hp)).1
    have he := (q24.mp hprog).2.2
    exact (Finset.mem_product (s := range width) (t := range height) (p := p)).mpr
      ⟨Finset.mem_range.mpr (by omega), Finset.mem_range.mpr ((diff_lt hprog).trans_le hheight)⟩
  exact (Finset.card_le_card hsub).trans (by rw [Finset.card_product, Finset.card_range, Finset.card_range])

theorem remaining_start (s : q5) : (q1 s).card ≤ v ^ 3 := by
  calc
    _ ≤ v ^ 2 * v := remaining_card_mul s (v ^ 2) v q7.2.2.2.1 le_rfl
    _ = _ := (pow_succ _ _).symm

theorem score_killed (s : q5) (b : ℕ × ℕ) :
    score full (live full s) b.1 b.2 = (q21 s b).card :=
  score_card (inst := full) s b

theorem best_hits_bound (s : q5) (hs : s.length ≤ q18 + 2)
    (hnon : (q1 s).Nonempty) :
    ∃ b, q26 full s = some b ∧
      (q1 s).card * q20 ≤ ((q + 1) * w) * (q21 s b).card := by
  have many : ∀ p ∈ q1 s, q20 ≤
      ((choices s).filter fun b => hitsPair b p).card := fun p hp =>
    many_choices s hs p ((mem_live (inst := full)).mp (List.mem_toFinset.mp hp)).1
  obtain ⟨someP, hsomeP⟩ := hnon
  have inc_pos : 0 < q20 := by decide
  have nonempty : (choices s).Nonempty :=
    (Finset.card_pos.mp (inc_pos.trans_le (many _ hsomeP))).mono (Finset.filter_subset ..)
  obtain ⟨b, hb, hAvg⟩ := greedy_average (q1 s) (choices s)
    (fun b p => hitsPair b p = true) nonempty q20 many
  have below : (q1 s).card * q20 ≤ (choices s).card * (q21 s b).card :=
    (hAvg b hb).2
  have bpos : 0 < score full (live full s) b.1 b.2 := by
    rw [score_killed]
    apply Nat.pos_of_ne_zero
    intro hz
    rw [hz, Nat.mul_zero] at below
    exact (Nat.not_lt_zero _) ((Nat.mul_pos (Finset.card_pos.mpr ⟨_, hsomeP⟩) inc_pos).trans_le below)
  obtain ⟨best, hbest, hmax⟩ := exists_best (inst := full) (List.mem_toFinset.mp hb) bpos
  have hkill : (q21 s b).card ≤ (q21 s best).card := by
    rw [← score_killed, ← score_killed]
    exact hmax b (List.mem_toFinset.mp hb)
  exact ⟨best, hbest, below.trans (Nat.mul_le_mul (choices_card s) hkill)⟩

theorem counts_contract_aux {current next killed inc den : ℕ} (hd : 0 < den)
    (hnext : next + killed ≤ current) (hcnt : current * inc ≤ den * killed) :
    (next : ℝ) ≤ current * (1 - (inc : ℝ) / den) := by
  have hden : 0 < (den : ℝ) := by exact_mod_cast hd
  have hr : (current : ℝ) * ((inc : ℝ) / den) ≤ (killed : ℝ) := by
    rw [← mul_div_assoc, div_le_iff₀ hden, mul_comm (killed : ℝ) (den : ℝ)]
    exact_mod_cast hcnt
  have hnext' : (next : ℝ) + (killed : ℝ) ≤ (current : ℝ) := by exact_mod_cast hnext
  rw [mul_sub, mul_one]
  linarith only [hnext', hr]

theorem counts_contract {current next killed : ℕ} (hnext : next + killed ≤ current)
    (hcnt : current * q20 ≤ ((q + 1) * w) * killed) :
    (next : ℝ) ≤ current * (1 - q4) := by
  unfold q4
  exact counts_contract_aux (by decide : 0 < (q + 1) * w) hnext hcnt

theorem card_removed {α : Type*} [DecidableEq α] {old gone next : Finset α}
    (hsub : gone ⊆ old) (hnext : next ⊆ old \ gone) :
    next.card + gone.card ≤ old.card := by
  have hle := Finset.card_le_card hnext
  rw [Finset.card_sdiff_of_subset hsub] at hle
  exact (Nat.le_sub_iff_add_le (Finset.card_le_card hsub)).mp hle

theorem killed_subset (s : q5) (b : ℕ × ℕ) : q21 s b ⊆ q1 s := by
  unfold q21
  exact Finset.filter_subset _ _


theorem advance_kills (s : q5) {b : ℕ × ℕ} (hb : q26 full s = some b) :
    (q1 (q35 full s)).card + (q21 s b).card ≤ (q1 s).card := by
  have hmem : b ∈ choices s := List.mem_toFinset.mpr (best_mem (inst := full) hb)
  rw [q35, hb]
  exact card_removed (killed_subset s b) (remaining_after hmem)

private theorem contract_of_counts (current next : ℕ) (hmono : next ≤ current)
    (hcert : 0 < current → ∃ killed, next + killed ≤ current ∧
      current * q20 ≤ ((q + 1) * w) * killed) :
    (next : ℝ) ≤ current * (1 - q4) := by
  by_cases h : current = 0
  · have hz := Nat.eq_zero_of_le_zero (hmono.trans h.le)
    simp only [hz, h, Nat.cast_zero, zero_mul, le_refl]
  · obtain ⟨k, hk, hc⟩ := hcert (Nat.pos_of_ne_zero h)
    exact @counts_contract current next k hk hc

private theorem advance_subset (s : q5) (inst : q2) :
    q1 (q35 inst s) ⊆ q1 s := by
  unfold q35
  cases h : q26 inst s with
  | none => exact fun _ ha => ha
  | some b => exact no_new_live s b

theorem contract (s : q5) (hs : s.length ≤ q18 + 2) :
    ((q1 (q35 full s)).card : ℝ) ≤
      (q1 s).card * (1 - q4) := by
  refine contract_of_counts (q1 s).card (q1 (q35 full s)).card
    (Finset.card_le_card (advance_subset s full)) ?_
  intro hp
  obtain ⟨b, hb, hcount⟩ := best_hits_bound s hs (Finset.card_pos.mp hp)
  exact ⟨(q21 s b).card, advance_kills s hb, hcount⟩

theorem run_length (t : ℕ) {inst : q2} : (run inst t q14).length ≤ t + 2 := by
  induction t with
  | zero => simp [run, q14]
  | succ t ih =>
    rw [run_succ_end, q35]
    split
    · exact ih.trans (Nat.le_succ _)
    · simp only [List.length_append, List.length_singleton]
      exact Nat.succ_le_succ ih

theorem final_live_empty : (q1 (run full q18 q14)).card = 0 := by
  refine greedyTerminates (fun t => (q1 (run full t q14)).card)
    (remaining_start (run full 0 q14)) ?_
  intro t ht
  simp only [run_succ_end]
  exact contract (run full t q14) ((run_length (inst := full) t).trans (Nat.add_le_add_right ht.le 2))

end KitamuraColoring.Greedy

namespace KitamuraColoring.Greedy



theorem run_eligible (t : ℕ) :
    ∀ b ∈ run full t q14, eligible full b.1 = true ∧ b.2 < w := by
  induction t with
  | zero =>
    intro b hb
    rw [run] at hb
    change b ∈ [(0, 0), (1, 0)] at hb
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hb
    rcases hb with rfl | rfl <;> decide
  | succ t ih =>
    rw [run_succ_end, q35]
    split
    · exact ih
    · rename_i b hb
      have hc := mem_candidates.mp (best_mem hb)
      intro c he
      rcases List.mem_append.mp he with h | h
      · exact ih c h
      · have h' : c = b := by simpa using h
        subst c
        exact ⟨hc.2.1, hc.2.2.2⟩

theorem run_prefix (t : ℕ) : q14 <+: run full t q14 := by
  induction t with
  | zero => rw [run]
  | succ t ih =>
    rw [run_succ_end, q35]
    split
    · exact ih
    · exact ih.trans ⟨_, rfl⟩

def shiftAt (selected : q5) (a : ZMod v) : Option (ZMod w) :=
  (selected.find? (fun b => b.1 == a.val)).map (fun b => (b.2 : ZMod w))

abbrev finalShifts := shiftAt (run full q18 q14)

theorem final_occupied (a : ZMod v) (s : ZMod w) (h : finalShifts a = some s) :
    a ∈ Singer.columns := by
  change shiftAt (run full q18 q14) a = some s at h
  unfold shiftAt at h
  cases hfind : (run full q18 q14).find? (fun b => b.1 == a.val) with
  | none => simp [hfind] at h
  | some b =>
    have hb := (run_eligible q18 _ (List.mem_of_find?_eq_some hfind)).1
    have hbeq : (b.1 == a.val) = true :=
      List.find?_some (p := fun c : ℕ × ℕ => c.1 == a.val) hfind
    have he : b.1 = a.val := beq_iff_eq.mp hbeq
    simpa only [Singer.columns, Finset.mem_filter, Finset.mem_univ, true_and, ← he] using hb

theorem state_red (selected : q5) (hshift : ∀ b ∈ selected, b.2 < w) (n : ℕ) :
    q34 full selected n = true ↔ RedAt (shiftAt selected) n := by
  unfold RedAt shiftAt q34
  rw [show full.v = v from rfl, ZMod.val_natCast]
  cases hf : selected.find? (fun b => b.1 == n % v) with
  | none => simp
  | some b =>
    have hb := hshift _ (List.mem_of_find?_eq_some hf)
    rcases b with ⟨a, b⟩
    rw [translation_spec _ _ hb]
    simp

theorem final_red (n : ℕ) : q34 full (run full q18 q14) n = true ↔ RedAt finalShifts n :=
  state_red _ (fun b hb => (run_eligible q18 b hb).2) n

theorem color_branch (selected : q5) (hpref : q14 <+: selected)
    (selGood : ∀ b ∈ selected, eligible full b.1 = true) (n : ℕ) :
    (let a := n % v
     if a == 0 || a == 1 then q11 full (n / v) 0
     else if eligible full a then q34 full selected n else false) = q34 full selected n := by
  dsimp only
  let a := n % v
  change (if a == 0 || a == 1 then q11 full (n / v) 0
    else if eligible full a then q34 full selected n else false) = _
  by_cases h : a = 0 ∨ a = 1
  · have hp : q14.find? (fun b => b.1 == a) = some (a, 0) := by
      rcases h with h | h <;> simp [h, q14]
    have hf := hpref.find?_eq_some hp
    have his : q34 full selected n = q11 full (n / v) 0 := by
      unfold q34
      rw [show full.v = v from rfl, ← show a = n % v from rfl, hf]
    rcases h with h | h <;> simp [h, his]
  · obtain ⟨h0, h1⟩ := not_or.mp h
    by_cases hgood : eligible full a = true
    · simp [h0, h1, hgood]
    · have hnone : selected.find? (fun b => b.1 == a) = none := by
        rw [List.find?_eq_none]
        intro b hb he
        have e := beq_iff_eq.mp he
        exact hgood (e ▸ selGood b hb)
      have his : q34 full selected n = false := by
        unfold q34
        rw [show full.v = v from rfl, ← show a = n % v from rfl, hnone]
      simp [h0, h1, hgood, his]

theorem color_eq (n : ℕ) : color n = coloring finalShifts n := by
  classical
  let a := n % v
  let selected := run full q18 q14
  have hred := color_branch selected (run_prefix q18) (fun b hb => (run_eligible q18 b hb).1) n
  dsimp only at hred
  unfold color coloring
  change (if (if a == 0 || a == 1 then q11 full (n / v) 0
    else if eligible full a then q34 full selected n else false) then 0 else 1) = _
  rw [hred]
  by_cases h : q34 full selected n = true
  · simp [h, (final_red n).mp h]
  · have hn : ¬ RedAt finalShifts n := fun hr => h ((final_red n).mpr hr)
    simp [h, hn]

theorem final_cover (a d : ℕ) (ha : 1 ≤ a) (hd : 0 < d)
    (hl : a + (r - 1) * d ≤ N) :
    ∃ j < r, RedAt finalShifts (a + j * d) := by
  by_contra! h
  have hp : (a, d) ∈ q9 full := q24.mpr ⟨ha, hd, hl⟩
  have hLive : (a, d) ∈ q1 (run full q18 q14) := List.mem_toFinset.mpr
    (mem_live.mpr ⟨hp, fun n hn => by
      obtain ⟨j, hj, rfl⟩ := mem_fields.mp hn
      exact Bool.eq_false_iff.mpr (fun he => h j hj ((final_red _).mp he))⟩)
  have hpos := Finset.card_pos.mpr ⟨_, hLive⟩
  rw [final_live_empty] at hpos
  exact (Nat.lt_irrefl 0) hpos

theorem answer_valid : ValidAnswer answer := by
  have hc := valid_of_cover (Singer.columns : Set (ZMod v))
    Singer.columns_uniqueDifferences.columnsFree finalShifts final_occupied final_cover
  simpa only [answer, color_eq] using hc

end KitamuraColoring.Greedy

def OMA.answer : KitamuraColoring.Answer := KitamuraColoring.Greedy.answer

theorem OMA.solution :
    Green14.green_14_variant_2r2.answer = OMA.answer →
      type_of% @Green14.green_14_variant_2r2 := by
  intro h
  change KitamuraColoring.ValidAnswer Green14.green_14_variant_2r2.answer
  rw [h]
  exact KitamuraColoring.Greedy.answer_valid
