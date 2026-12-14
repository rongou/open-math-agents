import OMAReductions.R_oeis_a233359_R1
import Mathlib

-- Proof of the bounded Lucas-number and distinct-partition check in A233359.
-- Credit: @pankajarm
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/7c05c769c0ebc4179268cf539c883cf0f8cb6aa6/proofs/oeis-a232504.R1.H1.lean (via LTS Wiki)
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/7c05c769c0ebc4179268cf539c883cf0f8cb6aa6/proofs/oeis-a232504.R1.H1.lean#L284-L290 (via LTS Wiki)
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/7c05c769c0ebc4179268cf539c883cf0f8cb6aa6/proofs/oeis-a072849.lean#L154-L157 (via LTS Wiki)
-- ECPP implementation and elementary prime step are adapted from A072849.

/- License for the Hex ECPP portions adapted above.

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


/-!
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Authors of Hex ECPP computational replay and its soundness theorem: Kim Morrison.
Adapted from the Apache-2.0 licensed leanprover/hex-ecpp and leanprover/hex-ecpp-theory.
This adaptation computes missing inverse witnesses and uses the elementary point count.
-/

namespace Hex.ECPP

def bitLength (n : ℕ) := n.log2 + 1
theorem lt_two_pow_bitLength (n : ℕ) : n < 2 ^ bitLength n := by
  simpa [bitLength, Nat.log2_eq_log_two] using (Nat.lt_pow_succ_log_self (by decide : 1 < 2) n)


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
  let u := (inverses.head?).getD ((Nat.gcdA d n % (n : ℤ)).toNat)
  let rest := inverses.tail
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

theorem addWithInverse_spec {n x₁ y₁ x₂ d v : Nat}
    {ws rest : List Nat} {R : Point}
    (h : addWithInverse n x₁ y₁ x₂ d v ws = some (R, rest)) :
    ∃ u, True ∧ u < n ∧ d * u % n = 1 ∧
      R = .affine
        (modSub n (modSub n ((v * u % n) * (v * u % n) % n) x₁) x₂)
        (modSub n ((v * u % n) *
          (modSub n x₁ (modSub n (modSub n ((v * u % n) * (v * u % n) % n) x₁) x₂)) % n) y₁) := by
  unfold addWithInverse at h
  dsimp only at h
  generalize _val : ws.head?.getD ((Nat.gcdA d n % (n : ℤ)).toNat) = u at h
  split at h
  · contradiction
  · rename_i hguard
    simp only [Bool.not_eq_true'] at hguard
    have hvalid : (u < n && d * u % n == 1) = true := by
      cases hb : (u < n && d * u % n == 1) <;> simp_all
    simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hvalid
    simp only [Option.some.injEq, Prod.mk.injEq] at h
    exact ⟨u, trivial, hvalid.1, hvalid.2, h.1.symm⟩

/-- Replay the remaining `bits` of `q`, from high index to low index. -/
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
  replayBits n a b q Q (bitLength q) .infinity inverses

/-- Verify `q • Q = O` modulo `n`, with every supplied inverse used exactly
once. The certificate for `q` and the curve's nonsingularity are checked
separately by `check`. -/
def replayDone (n a b q : Nat) (Q : Point) (inverses : List Nat) : Bool :=
  match replay n a b q Q inverses with
  | some (.infinity, []) => true
  | _ => false

/-- Every point returned by an accepted replay prefix is a canonical point
on the supplied curve. The induction follows the actual bit schedule. -/
theorem replayBits_facts {n a b q : Nat} (Q : Point) :
    ∀ bits R S ws rest,
      R.canonical n = true → R.onCurve n a b = true →
      replayBits n a b q Q bits R ws = some (S, rest) →
      S.canonical n = true ∧ S.onCurve n a b = true
  | 0, R, S, ws, rest, hcan, hcurve, h => by
      simp only [replayBits, Option.some.injEq, Prod.mk.injEq] at h
      rcases h with ⟨rfl, rfl⟩
      exact ⟨hcan, hcurve⟩
  | bits + 1, R, S, ws, rest, _, _, h => by
      cases hD : checkedAdd? n a b R R ws with
      | none => simp [replayBits, hD] at h
      | some pair =>
          rcases pair with ⟨D, ws₁⟩
          have hDf := checkedAdd_facts hD
          cases hbit : q.testBit bits with
          | false =>
              have hrec : replayBits n a b q Q bits D ws₁ =
                  some (S, rest) := by
                simpa [replayBits, hD, hbit] using h
              exact replayBits_facts Q bits D S ws₁ rest hDf.2.1 hDf.2.2 hrec
          | true =>
              cases hT : checkedAdd? n a b D Q ws₁ with
              | none => simp [replayBits, hD, hbit, hT] at h
              | some pair =>
                  rcases pair with ⟨T, ws₂⟩
                  have hTf := checkedAdd_facts hT
                  have hrec : replayBits n a b q Q bits T ws₂ =
                      some (S, rest) := by
                    simpa [replayBits, hD, hbit, hT] using h
                  exact replayBits_facts Q bits T S ws₂ rest
                    hTf.2.1 hTf.2.2 hrec

/-- A successful scalar replay returns canonical coordinates satisfying the curve equation. -/
theorem replay_facts {n a b q : Nat} {Q S : Point} {ws rest : List Nat}
    (h : replay n a b q Q ws = some (S, rest)) :
    S.canonical n = true ∧ S.onCurve n a b = true := by
  exact replayBits_facts Q (bitLength q) .infinity S ws rest
    (by rfl) (by rfl) h

/-- Scalar acceptance means infinity with no unused inverse witnesses. -/
theorem replayDone_eq_true_iff {n a b q : Nat} {Q : Point}
    {inverses : List Nat} :
    replayDone n a b q Q inverses = true ↔
      replay n a b q Q inverses = some (.infinity, []) := by
  unfold replayDone
  cases h : replay n a b q Q inverses with
  | none => simp
  | some pair =>
    rcases pair with ⟨P, ws⟩
    cases P <;> cases ws <;> simp

/-- The next binary digit extends the truncated scalar by its positional value. -/
theorem bit_mod_succ (q k : Nat) :
    q % 2 ^ (k + 1) =
      q % 2 ^ k + (q.testBit k).toNat * 2 ^ k := by
  rw [Nat.mod_pow_succ, Nat.toNat_testBit, Nat.mul_comm]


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
  letI : Fact p.Prime := ⟨prime⟩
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
  letI : Fact p.Prime := ⟨prime⟩
  letI : (shortCurve p a b).toAffine.IsElliptic :=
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


/-- A nonzero point annihilated by a prime has that order, which divides the
cardinality of its finite group. -/
theorem prime_order_dvd_card {G : Type*} [AddGroup G] [Fintype G]
    {q : ℕ} (hq : q.Prime) {Q : G} (hne : Q ≠ 0) (hzero : q • Q = 0) :
    q ∣ Fintype.card G := by
  letI : Fact q.Prime := ⟨hq⟩
  have hord : addOrderOf Q = q := addOrderOf_eq_prime hzero hne
  rw [← hord]
  exact addOrderOf_dvd_card

/-- A prime annihilating a nonzero point is at most the finite group order. -/
theorem prime_order_le_card {G : Type*} [AddGroup G] [Fintype G]
    {q : ℕ} (hq : q.Prime) {Q : G} (hne : Q ≠ 0) (hzero : q • Q = 0) :
    q ≤ Fintype.card G := by
  exact Nat.le_of_dvd Fintype.card_pos (prime_order_dvd_card hq hne hzero)


/-- The structurally recursive raw replay computes the canonical binary
prefix of the scalar in the actual elliptic-curve group. -/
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
  have hrep := replayBits_rep hp hn Q V hQ (bitLength q)
    (R := .infinity) (S := .infinity) (ws := ws) (rest := rest)
    0 (by rfl) h
  change (2 ^ bitLength q) • (0 : (shortCurve p a b).toAffine.Point) +
    (q % 2 ^ bitLength q) • V = 0 at hrep
  simpa [Nat.mod_eq_of_lt (lt_two_pow_bitLength q)] using hrep


end Hex.ECPP

namespace Hex.ECPP.Hints
-- Fractions modulo n provide addition and multiplication without modular inverses.
structure Frac where
  num : Nat
  den : Nat

def Frac.lit (k : Nat) : Frac := ⟨k,1⟩
def Frac.plus (n : Nat) (a b : Frac) : Frac :=
  ⟨(a.num*b.den+b.num*a.den)%n, a.den*b.den%n⟩
def Frac.minus (n : Nat) (a b : Frac) : Frac :=
  ⟨modSub n (a.num*b.den) (b.num*a.den), a.den*b.den%n⟩
def Frac.times (n : Nat) (a b : Frac) : Frac :=
  ⟨a.num*b.num%n, a.den*b.den%n⟩
def Frac.recip (a : Frac) : Frac := ⟨a.den,a.num⟩

abbrev FPoint := Option (Frac × Frac)

-- Each division records its denominator and preceding product for one batch inversion.
structure Trail where
  prod : Nat
  steps : List (Nat × Nat)

def Trail.record (n : Nat) (t : Trail) (d : Frac) : Trail :=
  ⟨t.prod*d.num%n,(t.prod*d.den%n,d.num)::t.steps⟩

def add (n a : Nat) (left right : FPoint) (t : Trail) : FPoint × Trail :=
  match left,right with
  | none,Q => (Q,t)
  | P,none => (P,t)
  | some (x,y), some (u,v) =>
    let dx := u.minus n x
    if dx.num == 0 && (y.plus n v).num == 0 then (none,t)
    else
      let d := if dx.num == 0 then (Frac.lit 2).times n y else dx
      let top := if dx.num == 0 then
        (((Frac.lit 3).times n x).times n x).plus n (Frac.lit a)
        else v.minus n y
      let s := top.times n d.recip
      let X := ((s.times n s).minus n x).minus n u
      let Y := (s.times n (x.minus n X)).minus n y
      (some (X,Y), t.record n d)

def loop (n a q : Nat) (Q : FPoint) : Nat → FPoint → Trail → Trail
  | 0,_,t => t
  | k+1,R,t =>
    let (D,t) := add n a R R t
    let (S,t) := if q.testBit k then add n a D Q t else (D,t)
    loop n a q Q k S t

def denominators (n a q x y : Nat) : Trail :=
  loop n a q (some (.lit x,.lit y)) (bitLength q) none ⟨1,[]⟩

def recover (n inv : Nat) (steps : List (Nat × Nat)) : List Nat :=
  (steps.foldl (fun (acc : Nat × List Nat) (pair : Nat × Nat) =>
    ((acc.1 * pair.2)%n, ((acc.1 * pair.1)%n)::acc.2)) (inv,[])).2

def batch (n a q x y inv : Nat) : List Nat :=
  recover n inv (denominators n a q x y).steps

end Hex.ECPP.Hints
namespace Hex.ECPP

private def pointCode (p a b : ℕ) [Fact p.Prime] :
    (shortCurve p a b).toAffine.Point → Option (ZMod p × Bool)
  | .zero => none
  | .some x y _ => some (x, decide (y.val ≤ (-y).val))

private theorem pointCode_inj (p a b : ℕ) [Fact p.Prime] :
    Function.Injective (pointCode p a b) := by
  rintro ( _ | ⟨x,y,hy⟩) ( _ | ⟨X,Y,hY⟩) h
  · rfl
  · contradiction
  · contradiction
  · have hh : x = X ∧ (y.val ≤ (-y).val ↔ Y.val ≤ (-Y).val) := by
      simpa [pointCode] using h
    obtain ⟨rfl, hh⟩ := hh
    have ey := (WeierstrassCurve.Affine.equation_iff ..).mp hy.1
    have eY := (WeierstrassCurve.Affine.equation_iff ..).mp hY.1
    simp [shortCurve] at ey eY
    have e : y^2 = Y^2 := by rw [ey,eY]
    obtain h | h := sq_eq_sq_iff_eq_or_eq_neg.mp e
    · subst Y; rfl
    · have vv : y.val = Y.val := by
        have hh' := hh
        rw [h,neg_neg] at hh'
        rw [h]
        omega
      have he := ZMod.val_injective p vv
      subst Y; rfl

theorem elementary_prime_step {n a b x y dinv q : ℕ} (hint : ℕ)
    (hq : q.Prime) (h3 : 3 < n) (hmod : n % 6 = 1 ∨ n % 6 = 5)
    (hc : onCurve n a b x y = true)
    (hd : ((4*a*a*a + 27*b*b) * dinv) % n = 1)
    (hs : 2 * n.sqrt + 1 < q)
    (hr : replayDone n a b q (.affine x y) (Hints.batch n a q x y hint) = true) : n.Prime := by
  by_contra hnp
  let p := n.minFac
  have prime : p.Prime := Nat.minFac_prime (by omega : n ≠ 1)
  have dvd : p ∣ n := Nat.minFac_dvd n
  have small : p ≤ n.sqrt := (Nat.le_sqrt).mpr (by
    simpa only [pow_two] using Nat.minFac_sq_le_self (by omega : 0 < n) hnp)
  letI : Fact p.Prime := ⟨prime⟩
  have hp3 : 3 < p := prime_divisor_gt_three prime dvd hmod
  letI : (shortCurve p a b).toAffine.IsElliptic := shortCurve_elliptic prime hp3 dvd hd
  obtain ⟨P, hP, hP0⟩ := startingPoint_rep prime hp3 dvd hd hc
  have hz : q • P = 0 := replay_zero dvd (by omega) _ P hP (replayDone_eq_true_iff.mp hr)
  classical
  letI := Fintype.ofInjective (pointCode p a b) (pointCode_inj p a b)
  have ho := prime_order_le_card hq hP0 hz
  have hb := Fintype.card_le_of_injective (pointCode p a b) (pointCode_inj p a b)
  simp only [Fintype.card_option, Fintype.card_prod, ZMod.card, Fintype.card_bool] at hb
  omega

end Hex.ECPP

namespace A233359

open Finset

/-! ### Part 1: Fast GMP `pow2` and bit-packed polynomial arithmetic -/

private def powNatGo : ℕ → ℕ → ℕ → ℕ → ℕ
  | 0, _, _, acc => acc
  | fuel + 1, b, e, acc =>
    match Nat.beq e 0 with
    | true => acc
    | false =>
      let acc' := match Nat.beq (e % 2) 1 with
        | true => acc * b
        | false => acc
      powNatGo fuel (b * b) (e / 2) acc'

private def pow2 (e : ℕ) : ℕ := powNatGo 25 2 e 1

private lemma powNatGo_eq : ∀ fuel b e acc : ℕ,
    e < 2 ^ fuel → powNatGo fuel b e acc = acc * b ^ e
  | 0, b, e, acc, he => by
    have h0 : e = 0 := by omega
    subst h0; simp [powNatGo]
  | fuel + 1, b, e, acc, he => by
    unfold powNatGo
    cases h0 : Nat.beq e 0
    · dsimp only
      have he2 : e / 2 < 2 ^ fuel := by
        have : 2 ^ (fuel + 1) = 2 ^ fuel * 2 := pow_succ 2 fuel
        omega
      rw [powNatGo_eq fuel (b * b) (e / 2) _ he2]
      have hdiv : e = 2 * (e / 2) + e % 2 := (Nat.div_add_mod e 2).symm
      have hr : e % 2 < 2 := Nat.mod_lt e (by decide)
      have hsq : (b * b) ^ (e / 2) = b ^ (2 * (e / 2)) := by
        rw [show b * b = b ^ 2 by ring, ← pow_mul]
      rcases (by omega : e % 2 = 0 ∨ e % 2 = 1) with h | h
      · simp only [h]
        rw [hsq]
        conv_rhs => rw [hdiv, h, add_zero]
      · simp only [h]
        rw [hsq]
        conv_rhs => rw [hdiv, h, pow_add, pow_one]
        ring
    · have he0 : e = 0 := Nat.beq_eq.mp h0
      subst he0; simp

private lemma pow2_eq (e : ℕ) (he : e < 2 ^ 25) : pow2 e = 2 ^ e := by
  unfold pow2
  rw [powNatGo_eq 25 2 e 1 he, one_mul]

private def lane (W V n : ℕ) : ℕ :=
  (V / pow2 (W * n)) % pow2 W

private def Packed (W N : ℕ) (f : ℕ → ℕ) (V : ℕ) : Prop :=
  V = ∑ n ∈ Finset.range N, f n * 2 ^ (W * n) ∧ ∀ n < N, f n < 2 ^ W

private lemma sum_lt_pow_of_lt (W : ℕ) (f : ℕ → ℕ) :
    ∀ k : ℕ, (∀ i < k, f i < 2 ^ W) → ∑ i ∈ Finset.range k, f i * 2 ^ (W * i) < 2 ^ (W * k)
  | 0, _ => by simp
  | k + 1, hf => by
    rw [Finset.sum_range_succ]
    have ih := sum_lt_pow_of_lt W f k (fun i hi => hf i (by omega))
    have hk : f k ≤ 2 ^ W - 1 := Nat.le_sub_one_of_lt (hf k (by omega))
    have hmul : f k * 2 ^ (W * k) ≤ (2 ^ W - 1) * 2 ^ (W * k) := Nat.mul_le_mul_right _ hk
    have hpow : 2 ^ (W * (k + 1)) = 2 ^ W * 2 ^ (W * k) := by
      rw [← pow_add, show W * (k + 1) = W + W * k by ring]
    have h1 : 1 ≤ 2 ^ W := Nat.one_le_pow W 2 (by decide)
    have hsub : (2 ^ W - 1) * 2 ^ (W * k) + 2 ^ (W * k) = 2 ^ W * 2 ^ (W * k) := by
      rw [Nat.sub_mul, one_mul, Nat.sub_add_cancel]
      exact Nat.le_mul_of_pos_left _ (by omega)
    omega

private lemma packed_lane (W N : ℕ) (f : ℕ → ℕ) (V : ℕ) (hP : Packed W N f V)
    (n : ℕ) (hn : n < N) (hW : W < 2 ^ 25) (hWn : W * n < 2 ^ 25) :
    lane W V n = f n := by
  rcases hP with ⟨rfl, hlt⟩
  unfold lane
  rw [pow2_eq (W * n) hWn, pow2_eq W hW]
  have hsplit : ∑ i ∈ Finset.range N, f i * 2 ^ (W * i) =
      (∑ i ∈ Finset.range n, f i * 2 ^ (W * i)) +
      (f n * 2 ^ (W * n) +
       (∑ j ∈ Finset.range (N - (n + 1)), f (n + 1 + j) * 2 ^ (W * j)) * 2 ^ (W * (n + 1))) := by
    have hN : N = n + 1 + (N - (n + 1)) := by omega
    conv_lhs => rw [hN, Finset.sum_range_add, Finset.sum_range_succ]
    rw [add_assoc]
    congr 1
    congr 1
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [mul_assoc, ← pow_add, show W * (n + 1 + j) = W * j + W * (n + 1) by ring]
  rw [hsplit]
  set lo := ∑ i ∈ Finset.range n, f i * 2 ^ (W * i)
  set hi := ∑ j ∈ Finset.range (N - (n + 1)), f (n + 1 + j) * 2 ^ (W * j)
  have hlo : lo < 2 ^ (W * n) := sum_lt_pow_of_lt W f n (fun i hi' => hlt i (by omega))
  have hpos : 0 < 2 ^ (W * n) := Nat.pow_pos (by decide)
  have hpow1 : 2 ^ (W * (n + 1)) = 2 ^ W * 2 ^ (W * n) := by
    rw [← pow_add, show W * (n + 1) = W + W * n by ring]
  have hcomb : f n * 2 ^ (W * n) + hi * 2 ^ (W * (n + 1)) = (f n + hi * 2 ^ W) * 2 ^ (W * n) := by
    rw [hpow1]; ring
  rw [hcomb, Nat.add_mul_div_right _ _ hpos, Nat.div_eq_of_lt hlo, zero_add]
  rw [Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (hlt n hn)]

private lemma packed_add_shift (W N s : ℕ) (f : ℕ → ℕ) (V : ℕ) (hP : Packed W N f V)
    (hs : 1 ≤ s)
    (hbnd : ∀ n < N, f n + (if s ≤ n then f (n - s) else 0) < 2 ^ W) :
    Packed W N (fun n => f n + if s ≤ n then f (n - s) else 0)
      ((V + V * 2 ^ (W * s)) % 2 ^ (W * N)) := by
  refine ⟨?_, hbnd⟩
  rcases hP with ⟨rfl, _⟩
  set f' : ℕ → ℕ := fun n => f n + if s ≤ n then f (n - s) else 0
  have hmain : (∑ i ∈ Finset.range N, f i * 2 ^ (W * i)) +
      (∑ i ∈ Finset.range N, f i * 2 ^ (W * i)) * 2 ^ (W * s) =
      (∑ n ∈ Finset.range N, f' n * 2 ^ (W * n)) +
      (∑ j ∈ Finset.Ico (N - s) N, f j * 2 ^ (W * (j + s - N))) * 2 ^ (W * N) := by
    rw [Finset.sum_mul]
    have hmul : ∑ i ∈ Finset.range N, f i * 2 ^ (W * i) * 2 ^ (W * s) =
        ∑ i ∈ Finset.range N, f i * 2 ^ (W * (i + s)) := by
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [mul_assoc, ← pow_add, show W * (i + s) = W * i + W * s by ring]
    rw [hmul]
    have hcut : Finset.range N = Finset.range (N - s) ∪ Finset.Ico (N - s) N := by
      ext x; simp only [Finset.mem_union, Finset.mem_range, Finset.mem_Ico]; omega
    have hdisj : Disjoint (Finset.range (N - s)) (Finset.Ico (N - s) N) := by
      rw [Finset.disjoint_left]; intro x hx1 hx2
      simp only [Finset.mem_range] at hx1; simp only [Finset.mem_Ico] at hx2; omega
    conv_lhs => arg 2; rw [hcut, Finset.sum_union hdisj]
    have hhigh : ∑ j ∈ Finset.Ico (N - s) N, f j * 2 ^ (W * (j + s)) =
        (∑ j ∈ Finset.Ico (N - s) N, f j * 2 ^ (W * (j + s - N))) * 2 ^ (W * N) := by
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun j hj => ?_
      simp only [Finset.mem_Ico] at hj
      rw [mul_assoc, ← pow_add, show W * (j + s) = W * (j + s - N) + W * N by
        have : j + s - N + N = j + s := by omega
        calc W * (j + s) = W * (j + s - N + N) := by rw [this]
          _ = W * (j + s - N) + W * N := Nat.mul_add _ _ _]
    rw [hhigh, ← add_assoc]
    congr 1
    have hlow' : ∑ i ∈ Finset.range (N - s), f i * 2 ^ (W * (i + s)) =
        ∑ n ∈ Finset.range N, (if s ≤ n then f (n - s) else 0) * 2 ^ (W * n) := by
      have hIco : ∑ n ∈ Finset.Ico s N, f (n - s) * 2 ^ (W * n) =
          ∑ i ∈ Finset.range (N - s), f i * 2 ^ (W * (i + s)) := by
        refine Finset.sum_nbij' (fun n => n - s) (fun i => i + s) ?_ ?_ ?_ ?_ ?_
        · intro n hn; simp only [Finset.mem_coe, Finset.mem_Ico, Finset.mem_range] at hn ⊢; omega
        · intro i hi; simp only [Finset.mem_coe, Finset.mem_range, Finset.mem_Ico] at hi ⊢; omega
        · intro n hn; simp only [Finset.mem_coe, Finset.mem_Ico] at hn; omega
        · intro i _; omega
        · intro n hn; simp only [Finset.mem_coe, Finset.mem_Ico] at hn
          have : n - s + s = n := by omega
          rw [this]
      rw [← hIco]
      symm
      simp_rw [ite_mul, zero_mul]
      rw [← Finset.sum_filter]
      refine Finset.sum_congr ?_ (fun _ _ => rfl)
      ext n; simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Ico]; omega
    rw [hlow', ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun n _ => ?_
    dsimp only [f']
    ring
  rw [hmain, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (sum_lt_pow_of_lt W f' N hbnd)]

/-! ### Part 2: Exact partition recurrences and simple upper bounds -/

private def qSet (M n : ℕ) : Finset (Nat.Partition n) :=
  (Nat.Partition.distincts n).filter (fun π => ∀ x ∈ π.parts, x ≤ M)

private lemma qSet_zero (n : ℕ) : (qSet 0 n).card = if n = 0 then 1 else 0 := by
  by_cases hn : n = 0
  · subst hn
    rw [if_pos rfl, Finset.card_eq_one]
    refine ⟨⟨0, by simp, by simp⟩, ?_⟩
    ext π
    simp only [qSet, Nat.Partition.distincts, Finset.mem_filter, Finset.mem_univ, true_and,
      Finset.mem_singleton]
    constructor
    · intro _
      ext a
      simp only [Multiset.count_zero]
      exact Multiset.count_eq_zero.mpr (fun hx => by
        have hpos := π.parts_pos hx
        have hsum := Multiset.sum_eq_zero_iff.mp π.parts_sum a hx
        omega)
    · rintro rfl
      simp
  · rw [if_neg hn, Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
    intro π hπ
    simp only [qSet, Finset.mem_filter] at hπ
    have hne : π.parts ≠ 0 := by
      intro h0
      have := π.parts_sum
      rw [h0, Multiset.sum_zero] at this
      exact hn this.symm
    obtain ⟨x, hx⟩ := Multiset.exists_mem_of_ne_zero hne
    have hpos := π.parts_pos hx
    have hle := hπ.2 x hx
    omega

private lemma qSet_succ (M n : ℕ) :
    (qSet (M + 1) n).card = (qSet M n).card + if M + 1 ≤ n then (qSet M (n - (M + 1))).card else 0 := by
  have hpart := (Finset.card_filter_add_card_filter_not (s := qSet (M + 1) n)
    (p := fun π => M + 1 ∉ π.parts)).symm
  rw [hpart]
  have h1 : (qSet (M + 1) n).filter (fun π => M + 1 ∉ π.parts) = qSet M n := by
    ext π
    simp only [qSet, Finset.mem_filter]
    constructor
    · rintro ⟨⟨hd, hle⟩, hnot⟩
      refine ⟨hd, fun x hx => ?_⟩
      have := hle x hx
      have hne : x ≠ M + 1 := fun h => hnot (h ▸ hx)
      omega
    · rintro ⟨hd, hle⟩
      refine ⟨⟨hd, fun x hx => by have := hle x hx; omega⟩, ?_⟩
      intro hmem
      have := hle (M + 1) hmem
      omega
  rw [h1]
  congr 1
  by_cases hle : M + 1 ≤ n
  · rw [if_pos hle]
    refine Finset.card_bij
      (fun π hπ => by
        have hmem : M + 1 ∈ π.parts := by
          simp only [Finset.mem_filter, not_not] at hπ
          exact hπ.2
        exact Nat.Partition.partitionWithPartEquiv (by omega : 1 ≤ M + 1) hle ⟨π, hmem⟩)
      ?_ ?_ ?_
    · intro π hπ
      simp only [Finset.mem_filter, not_not, qSet, Nat.Partition.distincts, Finset.mem_univ,
        true_and] at hπ ⊢
      have hnd : (π.parts.erase (M + 1)).Nodup := hπ.1.1.erase _
      refine ⟨hnd, fun x hx => ?_⟩
      have hx_orig : x ∈ π.parts := Multiset.mem_of_mem_erase hx
      have hx_le : x ≤ M + 1 := hπ.1.2 x hx_orig
      have hx_ne : x ≠ M + 1 := by
        intro hEq
        subst hEq
        have hcnt := Multiset.nodup_iff_count_le_one.mp hπ.1.1 (M + 1)
        have hcnt_erase : (π.parts.erase (M + 1)).count (M + 1) = π.parts.count (M + 1) - 1 :=
          Multiset.count_erase_self _ _
        have hpos : 0 < (π.parts.erase (M + 1)).count (M + 1) := Multiset.count_pos.mpr hx
        omega
      omega
    · intro π₁ hπ₁ π₂ hπ₂ heq
      have h := congrArg (Nat.Partition.partitionWithPartEquiv (by omega : 1 ≤ M + 1) hle).symm heq
      simp only [Equiv.symm_apply_apply, Subtype.mk.injEq] at h
      exact h
    · intro π' hπ'
      simp only [qSet, Nat.Partition.distincts, Finset.mem_filter, Finset.mem_univ, true_and] at hπ'
      set res := (Nat.Partition.partitionWithPartEquiv (by omega : 1 ≤ M + 1) hle).symm π'
      refine ⟨res.1, ?_, ?_⟩
      · simp only [Finset.mem_filter, not_not, qSet, Nat.Partition.distincts, Finset.mem_univ,
          true_and]
        have hparts : res.1.parts = (M + 1) ::ₘ π'.parts :=
          Nat.Partition.partitionWithPartEquiv_symm_apply_parts _ _ _
        have hnot : M + 1 ∉ π'.parts := by
          intro hmem
          have := hπ'.2 (M + 1) hmem
          omega
        refine ⟨⟨?_, ?_⟩, ?_⟩
        · rw [hparts, Multiset.nodup_cons]
          exact ⟨hnot, hπ'.1⟩
        · intro x hx
          rw [hparts, Multiset.mem_cons] at hx
          rcases hx with rfl | hx'
          · omega
          · have := hπ'.2 x hx'; omega
        · rw [hparts]; simp
      · exact (Nat.Partition.partitionWithPartEquiv (by omega : 1 ≤ M + 1) hle).apply_symm_apply π'
  · rw [if_neg hle, Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
    intro π hπ
    simp only [Finset.mem_filter, not_not] at hπ
    have := Nat.Partition.le_of_mem_parts hπ.2
    omega

private lemma qSet_eq_distincts (M n : ℕ) (h : n ≤ M) :
    (qSet M n).card = (Nat.Partition.distincts n).card := by
  congr 1
  ext π
  simp only [qSet, Finset.mem_filter, and_iff_left_iff_imp]
  intro _ x hx
  exact le_trans (Nat.Partition.le_of_mem_parts hx) h

private lemma finset_sum_ge_tri : ∀ (k : ℕ) (s : Finset ℕ),
    s.card = k → (∀ x ∈ s, 1 ≤ x) → k * (k + 1) ≤ 2 * s.sum id
  | 0, s, hcard, _ => by simp
  | k + 1, s, hcard, hpos => by
    have hne : s.Nonempty := Finset.card_pos.mp (by omega)
    set m := s.max' hne
    have hm_mem : m ∈ s := Finset.max'_mem s hne
    have hsub : s ⊆ Finset.Icc 1 m := fun x hx =>
      Finset.mem_Icc.mpr ⟨hpos x hx, Finset.le_max' s x hx⟩
    have hm_ge : k + 1 ≤ m := by
      have hc := Finset.card_le_card hsub
      simp only [Nat.card_Icc, hcard] at hc
      omega
    set s' := s.erase m
    have hs'_card : s'.card = k := by
      have := Finset.card_erase_add_one hm_mem
      change s'.card + 1 = s.card at this
      omega
    have ih := finset_sum_ge_tri k s' hs'_card (fun x hx => hpos x (Finset.mem_of_mem_erase hx))
    have hsum : s.sum id = s'.sum id + m := by
      rw [← Finset.sum_erase_add s id hm_mem]
      rfl
    rw [hsum]
    nlinarith

private lemma qSet_card_lt (M n : ℕ) (hn : n ≤ 1000) : (qSet M n).card < 2 ^ 450 := by
  have hle_dist : (qSet M n).card ≤ (Nat.Partition.distincts n).card :=
    Finset.card_le_card (Finset.filter_subset _ _)
  have hinj : (Nat.Partition.distincts n).card ≤
      ((Finset.Icc 1 1000).powerset.filter (fun s => s.card ≤ 44)).card := by
    refine Finset.card_le_card_of_injOn (fun π => π.parts.toFinset) ?_ ?_
    · intro π hπ
      simp only [Finset.mem_coe, Nat.Partition.distincts, Finset.mem_filter, Finset.mem_univ,
        true_and] at hπ
      simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_powerset]
      refine ⟨?_, ?_⟩
      · intro x hx
        rw [Multiset.mem_toFinset] at hx
        exact Finset.mem_Icc.mpr ⟨π.parts_pos hx, le_trans (Nat.Partition.le_of_mem_parts hx) hn⟩
      · have htri := finset_sum_ge_tri π.parts.toFinset.card π.parts.toFinset rfl (fun x hx => by
          rw [Multiset.mem_toFinset] at hx; exact π.parts_pos hx)
        have hsum_eq : π.parts.toFinset.sum id = n := by
          have : π.parts.toFinset.val = π.parts := Multiset.dedup_eq_self.mpr hπ
          change (π.parts.toFinset.val.map id).sum = n
          rw [this, Multiset.map_id, π.parts_sum]
        rw [hsum_eq] at htri
        by_contra hgt
        have h45 : 45 ≤ π.parts.toFinset.card := by omega
        have : 45 * 46 ≤ π.parts.toFinset.card * (π.parts.toFinset.card + 1) :=
          Nat.mul_le_mul h45 (by omega)
        omega
    · intro π₁ hπ₁ π₂ hπ₂ heq
      simp only [Finset.mem_coe, Nat.Partition.distincts, Finset.mem_filter, Finset.mem_univ,
        true_and] at hπ₁ hπ₂
      dsimp only at heq
      ext
      have h1 : π₁.parts.toFinset.val = π₁.parts := Multiset.dedup_eq_self.mpr hπ₁
      have h2 : π₂.parts.toFinset.val = π₂.parts := Multiset.dedup_eq_self.mpr hπ₂
      rw [← h1, ← h2, heq]
  have hpow_card : ((Finset.Icc 1 1000).powerset.filter (fun s => s.card ≤ 44)).card ≤
      ∑ k ∈ Finset.range 45, Nat.choose 1000 k := by
    have hunion : (Finset.Icc 1 1000).powerset.filter (fun s => s.card ≤ 44) =
        (Finset.range 45).biUnion (fun k => (Finset.Icc 1 1000).powersetCard k) := by
      ext s
      simp only [Finset.mem_filter, Finset.mem_powerset, Finset.mem_biUnion, Finset.mem_range,
        Finset.mem_powersetCard]
      constructor
      · rintro ⟨hsub, hle⟩; exact ⟨s.card, by omega, hsub, rfl⟩
      · rintro ⟨k, hk, hsub, hcard⟩; exact ⟨hsub, by omega⟩
    rw [hunion]
    calc ((Finset.range 45).biUnion (fun k => (Finset.Icc 1 1000).powersetCard k)).card
        ≤ ∑ k ∈ Finset.range 45, ((Finset.Icc 1 1000).powersetCard k).card :=
          Finset.card_biUnion_le
      _ = ∑ k ∈ Finset.range 45, Nat.choose 1000 k := by
          refine Finset.sum_congr rfl fun k _ => ?_
          rw [Finset.card_powersetCard, Nat.card_Icc]
  have hchoose_le : ∀ k < 45, Nat.choose 1000 k ≤ 2 ^ 440 := by
    intro k hk
    have hch : Nat.choose 1000 k ≤ 1000 ^ k := by
      have h1 : k.factorial * Nat.choose 1000 k = Nat.descFactorial 1000 k :=
        (Nat.descFactorial_eq_factorial_mul_choose 1000 k).symm
      have h2 : Nat.descFactorial 1000 k ≤ 1000 ^ k := Nat.descFactorial_le_pow 1000 k
      have h3 : Nat.choose 1000 k ≤ k.factorial * Nat.choose 1000 k :=
        Nat.le_mul_of_pos_left _ (Nat.factorial_pos k)
      exact le_trans h3 (h1 ▸ h2)
    calc Nat.choose 1000 k ≤ 1000 ^ k := hch
      _ ≤ 1024 ^ k := Nat.pow_le_pow_left (by decide) k
      _ ≤ 1024 ^ 44 := Nat.pow_le_pow_right (by decide) (by omega)
      _ = 2 ^ 440 := by
          rw [show (1024 : ℕ) = 2 ^ 10 by decide, ← pow_mul]
  have hsum_le : ∑ k ∈ Finset.range 45, Nat.choose 1000 k ≤ 45 * 2 ^ 440 := by
    calc ∑ k ∈ Finset.range 45, Nat.choose 1000 k
        ≤ ∑ _k ∈ Finset.range 45, 2 ^ 440 := Finset.sum_le_sum fun k hk => hchoose_le k (Finset.mem_range.mp hk)
      _ = 45 * 2 ^ 440 := by simp
  have hlt_pow : 45 * 2 ^ 440 < 2 ^ 450 := by
    have : 2 ^ 450 = 1024 * 2 ^ 440 := by
      rw [show (1024 : ℕ) = 2 ^ 10 by decide, ← pow_add]
    have hpos : 0 < 2 ^ 440 := Nat.pow_pos (by decide)
    omega
  omega

private def runQGo (modQ stepMul : ℕ) : ℕ → ℕ → ℕ → ℕ
  | 0, _, V => V
  | len + 1, sh, V =>
    let V' := (V + V * sh) % modQ
    runQGo modQ stepMul len (sh * stepMul) V'

private def runQBlocks (modQ stepMul step100 : ℕ) : ℕ → ℕ → ℕ → ℕ
  | 0, _, V => V
  | b + 1, sh, V =>
    let V' := runQGo modQ stepMul 100 sh V
    runQBlocks modQ stepMul step100 b (sh * step100) V'

private lemma runQGo_sound (modQ stepMul : ℕ) (hmod : modQ = 2 ^ (450 * 1001))
    (hstep : stepMul = 2 ^ 450) :
    ∀ len M sh V : ℕ,
      sh = 2 ^ (450 * (M + 1)) →
      Packed 450 1001 (fun n => (qSet M n).card) V →
      Packed 450 1001 (fun n => (qSet (M + len) n).card) (runQGo modQ stepMul len sh V)
  | 0, M, _, V, _, hP => hP
  | len + 1, M, sh, V, hsh, hP => by
    unfold runQGo
    have hbnd : ∀ n < 1001, (qSet M n).card + (if M + 1 ≤ n then (qSet M (n - (M + 1))).card else 0) < 2 ^ 450 := by
      intro n hn
      rw [← qSet_succ M n]
      exact qSet_card_lt (M + 1) n (by omega)
    have hP1 := packed_add_shift 450 1001 (M + 1) (fun n => (qSet M n).card) V hP (by omega) hbnd
    have hfun : (fun n => (qSet M n).card + if M + 1 ≤ n then (qSet M (n - (M + 1))).card else 0) =
        (fun n => (qSet (M + 1) n).card) := by
      funext n; exact (qSet_succ M n).symm
    rw [hfun, ← hsh, ← hmod] at hP1
    have hsh' : sh * stepMul = 2 ^ (450 * (M + 1 + 1)) := by
      rw [hsh, hstep, ← pow_add, show 450 * (M + 1) + 450 = 450 * (M + 1 + 1) by ring]
    have hres := runQGo_sound modQ stepMul hmod hstep len (M + 1) (sh * stepMul) _ hsh' hP1
    rwa [show M + 1 + len = M + (len + 1) by omega] at hres

private lemma runQBlocks_sound (modQ stepMul step100 : ℕ) (hmod : modQ = 2 ^ (450 * 1001))
    (hstep : stepMul = 2 ^ 450) (h100 : step100 = 2 ^ (450 * 100)) :
    ∀ b M sh V : ℕ,
      sh = 2 ^ (450 * (M + 1)) →
      Packed 450 1001 (fun n => (qSet M n).card) V →
      Packed 450 1001 (fun n => (qSet (M + b * 100) n).card) (runQBlocks modQ stepMul step100 b sh V)
  | 0, M, _, V, _, hP => by simpa [runQBlocks] using hP
  | b + 1, M, sh, V, hsh, hP => by
    unfold runQBlocks
    have hP1 := runQGo_sound modQ stepMul hmod hstep 100 M sh V hsh hP
    have hsh' : sh * step100 = 2 ^ (450 * (M + 100 + 1)) := by
      rw [hsh, h100, ← pow_add, show 450 * (M + 1) + 450 * 100 = 450 * (M + 100 + 1) by ring]
    have hres := runQBlocks_sound modQ stepMul step100 hmod hstep h100 b (M + 100) (sh * step100) _ hsh' hP1
    rwa [show M + 100 + b * 100 = M + (b + 1) * 100 by omega] at hres
/-! ### Part 4: Radix-4 `powMod` and Pocklington primality certificate verifier -/

private def primes97 : List ℕ :=
  [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89, 97]

private lemma exists_dvd_primes97 : ∀ m : ℕ, 2 ≤ m → m ≤ 100 → ∃ q ∈ primes97, q ∣ m := by
  decide

private def isPrime10000 (p : ℕ) : Bool :=
  Nat.ble 2 p && Nat.ble p 10000 &&
  primes97.all (fun q => Nat.beq p q || Nat.beq (p % q) 0 == false)

private lemma isPrime10000_sound (p : ℕ) (h : isPrime10000 p = true) : p.Prime := by
  unfold isPrime10000 at h
  simp only [Bool.and_eq_true, Nat.ble_eq, List.all_eq_true, Bool.or_eq_true,
    Nat.beq_eq, beq_iff_eq, Bool.eq_false_iff, ne_eq] at h
  obtain ⟨⟨hp2, hp10000⟩, hall⟩ := h
  rw [Nat.prime_def_le_sqrt]
  refine ⟨hp2, ?_⟩
  intro m hm2 hmsqrt hmdvd
  have hmsq : m * m ≤ p := Nat.le_sqrt.mp hmsqrt
  have hm100 : m ≤ 100 := by
    by_contra hgt
    have hm101 : 101 ≤ m := by omega
    have : 101 * 101 ≤ m * m := Nat.mul_le_mul hm101 hm101
    omega
  obtain ⟨q, hqmem, hqdvd⟩ := exists_dvd_primes97 m hm2 hm100
  have hqle : q ≤ m := Nat.le_of_dvd (by omega) hqdvd
  have hqlt : q < p := by
    have : 2 * m ≤ m * m := Nat.mul_le_mul_right m hm2
    omega
  have hqp : q ∣ p := hqdvd.trans hmdvd
  rcases hall q hqmem with rfl | hne
  · omega
  · exact hne (Nat.mod_eq_zero_of_dvd hqp)

private def powModGo (m : ℕ) : ℕ → ℕ → ℕ → ℕ → ℕ
  | 0, _, _, acc => acc
  | fuel + 1, b, e, acc =>
    match Nat.beq e 0 with
    | true => acc
    | false =>
      let b2 := (b * b) % m
      let acc' :=
        match e % 4 with
        | 0 => acc
        | 1 => (acc * b) % m
        | 2 => (acc * b2) % m
        | _ => (acc * ((b2 * b) % m)) % m
      powModGo m fuel ((b2 * b2) % m) (e / 4) acc'

private def powMod (b e m : ℕ) : ℕ :=
  powModGo m 100 (b % m) e (1 % m)

private lemma powModGo_eq (m : ℕ) : ∀ fuel b e acc : ℕ,
    e < 4 ^ fuel → powModGo m fuel b e acc % m = (acc * b ^ e) % m
  | 0, b, e, acc, he => by
    have h0 : e = 0 := by omega
    subst h0; simp [powModGo]
  | fuel + 1, b, e, acc, he => by
    unfold powModGo
    cases h0 : Nat.beq e 0
    · dsimp only
      have he4 : e / 4 < 4 ^ fuel := by
        have : 4 ^ (fuel + 1) = 4 ^ fuel * 4 := pow_succ 4 fuel
        omega
      rw [powModGo_eq m fuel _ (e / 4) _ he4]
      have hdiv : e = 4 * (e / 4) + e % 4 := (Nat.div_add_mod e 4).symm
      have hr : e % 4 < 4 := Nat.mod_lt e (by decide)
      have hb4_base : ((b * b % m) * (b * b % m) % m) % m = (b ^ 4) % m := by
        rw [Nat.mod_mod, Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod]
        ring_nf
      have hb4 : ((b * b % m) * (b * b % m) % m) ^ (e / 4) % m = (b ^ (4 * (e / 4))) % m := by
        rw [Nat.pow_mod, hb4_base, ← Nat.pow_mod, ← pow_mul]
      have hstep : ∀ c : ℕ, ((acc * c % m) * (((b * b % m) * (b * b % m)) % m) ^ (e / 4)) % m =
          (acc * c * b ^ (4 * (e / 4))) % m := by
        intro c
        rw [Nat.mul_mod, Nat.mod_mod, hb4, ← Nat.mul_mod, Nat.mul_assoc]
      rcases (by omega : e % 4 = 0 ∨ e % 4 = 1 ∨ e % 4 = 2 ∨ e % 4 = 3) with h | h | h | h
      · simp only [h]
        rw [Nat.mul_mod, hb4, ← Nat.mul_mod]
        conv_rhs => rw [hdiv, h, add_zero]
      · simp only [h]
        rw [hstep b]
        conv_rhs => rw [hdiv, h, pow_add, pow_one]
        ring_nf
      · simp only [h]
        rw [hstep (b * b % m)]
        rw [Nat.mul_mod (acc * (b * b % m)), Nat.mul_mod acc, Nat.mod_mod, ← Nat.mul_mod acc, ← Nat.mul_mod]
        conv_rhs => rw [hdiv, h, pow_add]
        ring_nf
      · simp only [h]
        rw [hstep ((b * b % m) * b % m)]
        have h3 : ((b * b % m) * b % m) % m = (b ^ 3) % m := by
          rw [Nat.mod_mod, Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod]; ring_nf
        rw [Nat.mul_mod (acc * _), Nat.mul_mod acc, h3, ← Nat.mul_mod acc, ← Nat.mul_mod]
        conv_rhs => rw [hdiv, h, pow_add]
        ring_nf
    · have he0 : e = 0 := Nat.beq_eq.mp h0
      subst he0; simp

private lemma powMod_eq (b e m : ℕ) (he : e < 4 ^ 100) :
    powMod b e m = (b ^ e) % m := by
  have hlt : powMod b e m < m ∨ m = 0 := by
    by_cases hm : m = 0
    · exact Or.inr hm
    · left
      unfold powMod
      have hgo : ∀ fuel b e acc, acc < m → powModGo m fuel b e acc < m := by
        intro fuel
        induction fuel with
        | zero => intro _ _ _ hacc; exact hacc
        | succ fuel ih =>
          intro b e acc hacc
          unfold powModGo
          cases Nat.beq e 0
          · dsimp only
            apply ih
            split <;> first | exact hacc | exact Nat.mod_lt _ (Nat.pos_of_ne_zero hm)
          · exact hacc
      exact hgo 100 _ _ _ (Nat.mod_lt _ (Nat.pos_of_ne_zero hm))
  have hmod : powMod b e m % m = (b ^ e) % m := by
    unfold powMod
    rw [powModGo_eq m 100 (b % m) e (1 % m) he]
    rw [Nat.mul_mod, Nat.mod_mod, Nat.pow_mod, Nat.mod_mod, ← Nat.pow_mod, ← Nat.mul_mod, one_mul]
  rcases hlt with h | rfl
  · rwa [Nat.mod_eq_of_lt h] at hmod
  · simpa using hmod

private lemma pocklington_prime (P F a : ℕ) (hP2 : 2 ≤ P) (hF1 : 1 ≤ F)
    (hFsq : P < F * F) (hFdvd : F ∣ P - 1)
    (hfermat : (a ^ (P - 1)) % P = 1)
    (hcop : ∀ r : ℕ, r.Prime → r ∣ F → Nat.gcd ((a ^ ((P - 1) / r)) % P - 1) P = 1 ∧
      1 ≤ (a ^ ((P - 1) / r)) % P) :
    P.Prime := by
  by_contra hnp
  set q := P.minFac
  have hqp : q.Prime := Nat.minFac_prime (by omega)
  have hqdvd : q ∣ P := Nat.minFac_dvd P
  have hqsq : q ^ 2 ≤ P := Nat.minFac_sq_le_self (by omega) hnp
  have hqltF : q < F := by nlinarith
  have : Fact q.Prime := ⟨hqp⟩
  set x : ZMod q := (a : ZMod q)
  set d := orderOf x
  have hx_pow : x ^ (P - 1) = 1 := by
    have hq_mod : (a ^ (P - 1)) % q = 1 % q := by
      have := Nat.mod_mod_of_dvd (a ^ (P - 1)) hqdvd
      rw [hfermat] at this
      exact this.symm
    have hcast : ((a ^ (P - 1) : ℕ) : ZMod q) = ((1 : ℕ) : ZMod q) :=
      (ZMod.natCast_eq_natCast_iff' _ _ q).mpr hq_mod
    simpa [x] using hcast
  have hd_dvd_Pm1 : d ∣ P - 1 := orderOf_dvd_of_pow_eq_one hx_pow
  have hx_ne : x ≠ 0 := by
    intro hx0
    have : (0 : ZMod q) ^ (P - 1) = 1 := by rw [← hx0, hx_pow]
    rw [zero_pow (by omega : P - 1 ≠ 0)] at this
    exact zero_ne_one this
  have hd_dvd_qm1 : d ∣ q - 1 := by
    apply orderOf_dvd_of_pow_eq_one
    exact ZMod.pow_card_sub_one_eq_one hx_ne
  have hF_dvd_d : F ∣ d := by
    have hd_pos : d ≠ 0 := by
      intro hd0
      rw [hd0, zero_dvd_iff] at hd_dvd_qm1
      have := hqp.two_le
      omega
    rw [← Nat.factorization_le_iff_dvd (by omega) hd_pos]
    intro r
    by_cases hrF : r ∣ F
    · by_cases hrp : r.Prime
      · by_contra hlt
        have hlt' : d.factorization r < F.factorization r := by omega
        have hFm : F.factorization r ≤ (P - 1).factorization r :=
          (Nat.factorization_le_iff_dvd (by omega) (by omega)).mpr hFdvd r
        have hd_dvd_div : d ∣ (P - 1) / r := by
          have hr_dvd_Pm1 : r ∣ P - 1 := dvd_trans hrF hFdvd
          have hdiv_ne : (P - 1) / r ≠ 0 := by
            have := Nat.le_of_dvd (by omega) hr_dvd_Pm1
            exact Nat.div_ne_zero_iff.mpr ⟨hrp.ne_zero, this⟩
          rw [← Nat.factorization_le_iff_dvd hd_pos hdiv_ne]
          intro s
          have hfac_div : ((P - 1) / r).factorization s =
              (P - 1).factorization s - if s = r then 1 else 0 := by
            rw [Nat.factorization_div hr_dvd_Pm1, Finsupp.tsub_apply, hrp.factorization]
            by_cases hs : s = r
            · subst hs; simp
            · simp [hs]
          rw [hfac_div]
          have hds := (Nat.factorization_le_iff_dvd hd_pos (by omega)).mpr hd_dvd_Pm1 s
          by_cases hs : s = r
          · subst hs; simp; omega
          · simp [hs, hds]
        have hx_div : x ^ ((P - 1) / r) = 1 := by
          obtain ⟨k, hk⟩ := hd_dvd_div
          rw [hk, pow_mul, pow_orderOf_eq_one, one_pow]
        obtain ⟨hgcd, hge1⟩ := hcop r hrp hrF
        set v := (a ^ ((P - 1) / r)) % P
        have hv_mod : v % q = 1 % q := by
          have hvq : (v : ZMod q) = ((1 : ℕ) : ZMod q) := by
            have h1 : (v : ZMod q) = ((a ^ ((P - 1) / r) : ℕ) : ZMod q) := by
              rw [ZMod.natCast_eq_natCast_iff']
              exact Nat.mod_mod_of_dvd (a ^ ((P - 1) / r)) hqdvd
            rw [h1]; simpa [x] using hx_div
          exact (ZMod.natCast_eq_natCast_iff' v 1 q).mp hvq
        have hq_dvd_v1 : q ∣ v - 1 := (Nat.modEq_iff_dvd' hge1).mp hv_mod.symm
        have hq_dvd_gcd : q ∣ Nat.gcd (v - 1) P := Nat.dvd_gcd hq_dvd_v1 hqdvd
        rw [hgcd] at hq_dvd_gcd
        have := Nat.le_of_dvd (by decide) hq_dvd_gcd
        have := hqp.two_le
        omega
      · simp [Nat.factorization_eq_zero_of_not_prime F hrp]
    · simp [Nat.factorization_eq_zero_of_not_dvd hrF]
  have hF_le : F ≤ q - 1 := by
    have := Nat.le_of_dvd (by have := hqp.two_le; omega) (dvd_trans hF_dvd_d hd_dvd_qm1)
    exact this
  omega

private inductive PockCert : Type
  | s : PockCert
  | n (a : ℕ) (fs : List (ℕ × ℕ × PockCert)) : PockCert

private def prodF : List (ℕ × ℕ × PockCert) → ℕ
  | [] => 1
  | (r, e, _) :: rest => r ^ e * prodF rest

private def checkCert : ℕ → ℕ → PockCert → Bool
  | 0, _, _ => false
  | _ + 1, P, .s => isPrime10000 P
  | fuel + 1, P, .n a fs =>
    match fs with
    | [] => false
    | (r0, e0, c0) :: rest =>
      let F := prodF fs
      if Nat.ble 2 P && Nat.blt P (F * F) && Nat.blt P (pow2 200) && Nat.beq ((P - 1) % F) 0 then
        let u := powMod a ((P - 1) / F) P
        let t0 := powMod u (F / r0) P
        Nat.ble 1 e0 && Nat.ble 1 t0 && Nat.beq (Nat.gcd (t0 - 1) P) 1 &&
        Nat.beq (powMod t0 r0 P) 1 &&
        checkCert fuel r0 c0 &&
        rest.all (fun (r, e, c) =>
          let t := powMod u (F / r) P
          Nat.ble 1 e && Nat.ble 1 t && Nat.beq (Nat.gcd (t - 1) P) 1 && checkCert fuel r c)
      else false

private lemma prime_dvd_prodF : ∀ (fs : List (ℕ × ℕ × PockCert)) (p : ℕ),
    p.Prime → (∀ x ∈ fs, x.1.Prime) → p ∣ prodF fs → ∃ x ∈ fs, x.1 = p
  | [], p, hp, _, hd => by
    simp [prodF] at hd
    exact (hp.ne_one hd).elim
  | (r, e, c) :: rest, p, hp, hall, hd => by
    simp only [prodF] at hd
    rcases hp.dvd_mul.mp hd with h1 | h2
    · have hpr : p ∣ r := hp.dvd_of_dvd_pow h1
      have hrp : r.Prime := hall (r, e, c) (by simp)
      have heq : r = p := ((Nat.prime_dvd_prime_iff_eq hp hrp).mp hpr).symm
      exact ⟨(r, e, c), by simp, heq⟩
    · obtain ⟨x, hxmem, hxeq⟩ := prime_dvd_prodF rest p hp (fun y hy => hall y (by simp [hy])) h2
      exact ⟨x, by simp [hxmem], hxeq⟩

private lemma prodF_pos : ∀ fs : List (ℕ × ℕ × PockCert),
    (∀ x ∈ fs, x.1.Prime) → 1 ≤ prodF fs
  | [], _ => by simp [prodF]
  | (r, e, c) :: rest, hall => by
    simp only [prodF]
    have hr : 1 ≤ r ^ e := Nat.one_le_pow e r (hall (r, e, c) (by simp)).pos
    have hrest : 1 ≤ prodF rest := prodF_pos rest (fun y hy => hall y (by simp [hy]))
    exact Nat.mul_le_mul hr hrest

private lemma powMod_u_eq (P F a r : ℕ) (hP2 : 2 ≤ P) (hFdvd : F ∣ P - 1) (hrdvd : r ∣ F)
    (hPlt : P < 4 ^ 100) :
    powMod (powMod a ((P - 1) / F) P) (F / r) P = (a ^ ((P - 1) / r)) % P := by
  have h1 : (P - 1) / F < 4 ^ 100 := lt_of_le_of_lt (Nat.div_le_self _ _) (by omega)
  have h2 : F / r < 4 ^ 100 := by
    have hFle : F ≤ P - 1 := Nat.le_of_dvd (by omega) hFdvd
    exact lt_of_le_of_lt (Nat.div_le_self _ _) (by omega)
  rw [powMod_eq _ _ P h2, powMod_eq _ _ P h1, ← Nat.pow_mod, ← pow_mul]
  have hexp : (P - 1) / F * (F / r) = (P - 1) / r := by
    obtain ⟨m, hm⟩ := hFdvd
    obtain ⟨k, hk⟩ := hrdvd
    by_cases hF0 : F = 0
    · subst hF0; simp at hm; simp [hm]
    · have hr0 : r ≠ 0 := by intro h0; subst h0; simp at hk; exact hF0 hk
      have h1' : (P - 1) / F = m := by rw [hm, Nat.mul_div_cancel_left m (Nat.pos_of_ne_zero hF0)]
      have h2' : F / r = k := by rw [hk, Nat.mul_div_cancel_left k (Nat.pos_of_ne_zero hr0)]
      have h3' : (P - 1) / r = k * m := by
        rw [hm, hk, mul_assoc, Nat.mul_div_cancel_left (k * m) (Nat.pos_of_ne_zero hr0)]
      rw [h1', h2', h3', mul_comm]
  rw [hexp]

private lemma checkCert_sound : ∀ (fuel : ℕ) (P : ℕ) (c : PockCert), checkCert fuel P c = true → P.Prime
  | 0, _, _, h => by simp [checkCert] at h
  | _ + 1, P, .s, h => isPrime10000_sound P h
  | _ + 1, P, .n a [], h => by simp [checkCert] at h
  | fuel + 1, P, .n a ((r0, e0, c0) :: rest), h => by
    unfold checkCert at h
    dsimp only at h
    split_ifs at h with hcond
    · simp only [Bool.and_eq_true, Nat.ble_eq, Nat.blt_eq, Nat.beq_eq] at hcond
      obtain ⟨⟨⟨hP2, hFsq⟩, hPlt0⟩, hFmod⟩ := hcond
      have hPlt : P < 4 ^ 100 := by
        have hpow : pow2 200 = 4 ^ 100 := by
          rw [pow2_eq 200 (by decide), show (4 : ℕ) = 2 ^ 2 by decide, ← pow_mul]
        omega
      simp only [Bool.and_eq_true, Nat.ble_eq, Nat.beq_eq, List.all_eq_true] at h
      obtain ⟨⟨⟨⟨⟨he0, ht0_ge1⟩, ht0_gcd⟩, hferm_raw⟩, hc0⟩, hrest⟩ := h
      set fs := (r0, e0, c0) :: rest
      set F := prodF fs
      have hFdvd : F ∣ P - 1 := Nat.dvd_of_mod_eq_zero hFmod
      have hr0_prime : r0.Prime := checkCert_sound fuel r0 c0 hc0
      have hall_prime : ∀ x ∈ fs, x.1.Prime := by
        intro x hx
        simp only [fs, List.mem_cons] at hx
        rcases hx with rfl | hxm
        · exact hr0_prime
        · have hxok := hrest x hxm
          rcases x with ⟨rx, ex, cx⟩
          exact checkCert_sound fuel rx cx hxok.2
      have hFpos : 1 ≤ F := prodF_pos fs hall_prime
      have hr0_dvd_F : r0 ∣ F := by
        simp only [F, fs, prodF]
        exact dvd_mul_of_dvd_left (dvd_pow_self r0 (by omega)) _
      have hr0_lt : r0 < 4 ^ 100 := by
        have hFle : F ≤ P - 1 := Nat.le_of_dvd (by omega) hFdvd
        have := Nat.le_of_dvd (by omega) hr0_dvd_F
        omega
      have ht0_eq : powMod (powMod a ((P - 1) / F) P) (F / r0) P = (a ^ ((P - 1) / r0)) % P :=
        powMod_u_eq P F a r0 hP2 hFdvd hr0_dvd_F hPlt
      have hferm : (a ^ (P - 1)) % P = 1 := by
        rw [powMod_eq _ _ P hr0_lt, ht0_eq, ← Nat.pow_mod, ← pow_mul] at hferm_raw
        have hr0_dvd_Pm1 : r0 ∣ P - 1 := dvd_trans hr0_dvd_F hFdvd
        rw [Nat.div_mul_cancel hr0_dvd_Pm1] at hferm_raw
        exact hferm_raw
      apply pocklington_prime P F a hP2 hFpos hFsq hFdvd hferm
      intro r hrp hrdvd
      obtain ⟨x, hxmem, rfl⟩ := prime_dvd_prodF fs r hrp hall_prime hrdvd
      simp only [fs, List.mem_cons] at hxmem
      rcases hxmem with rfl | hxm
      · rw [← ht0_eq]
        exact ⟨ht0_gcd, ht0_ge1⟩
      · have hxok := hrest x hxm
        rcases x with ⟨rx, ex, cx⟩
        have hrx_eq : powMod (powMod a ((P - 1) / F) P) (F / rx) P = (a ^ ((P - 1) / rx)) % P :=
          powMod_u_eq P F a rx hP2 hFdvd hrdvd hPlt
        rw [← hrx_eq]
        exact ⟨hxok.1.2, hxok.1.1.2⟩

private lemma packed_init (W N : ℕ) (hW : 1 ≤ W) (hN : 1 ≤ N) (f : ℕ → ℕ)
    (hf : ∀ n, f n = if n = 0 then 1 else 0) :
    Packed W N f 1 := by
  refine ⟨?_, ?_⟩
  · have hmem : 0 ∈ Finset.range N := Finset.mem_range.mpr (by omega)
    rw [Finset.sum_eq_single 0]
    · simp [hf 0]
    · intro b _ hb; simp [hf b, hb]
    · intro h0; exact (h0 hmem).elim
  · intro n _
    rw [hf n]
    split_ifs
    · exact Nat.one_lt_pow (by omega) (by decide)
    · exact Nat.pow_pos (by decide)


private theorem ecpp_816_leaf : Nat.Prime 26403997437913 :=
  checkCert_sound 12 _ (.n 2 [(561023233,1,.n 3 [(179,1,.s),(53,1,.s),(11,1,.s)])]) rfl

set_option maxRecDepth 30000 in
set_option maxHeartbeats 5000000 in
private theorem ecpp_816_row_9 : Nat.Prime 709724107505780590826789 := by
  apply Hex.ECPP.elementary_prime_step 449433105802239034780284
    (a := 300210687141580789407211) (b := 0)
    (x := 532490882907085746112112) (y := 115951727286388830566553) (dinv := 252483698661840345058500) ecpp_816_leaf
    <;> decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 5000000 in
private theorem ecpp_816_row_8 : Nat.Prime 1419448215013616954207033 := by
  apply Hex.ECPP.elementary_prime_step 1399768498930326548149093
    (a := 165624078079136382230340) (b := 0)
    (x := 522171694554404297282253) (y := 172166492275622631321727) (dinv := 1378042195493832858649448) ecpp_816_row_9
    <;> decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 5000000 in
private theorem ecpp_816_row_7 : Nat.Prime 1738463537739549508511121568854697 := by
  apply Hex.ECPP.elementary_prime_step 1239555708173485199522774356652637
    (a := 958778130214285089408811995150729) (b := 0)
    (x := 5289819782367513052917881757913) (y := 1387898567787659967440535126187947) (dinv := 194921351881316104775577393425992) ecpp_816_row_8
    <;> decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 5000000 in
private theorem ecpp_816_row_6 : Nat.Prime 325443851191919147089023347865881155069 := by
  apply Hex.ECPP.elementary_prime_step 258121270431034219218411996998199108505
    (a := 122047341786203516253986420389643311562) (b := 0)
    (x := 69827252593999152294421392628356314767) (y := 294505463670586240341195211559936147548) (dinv := 193233761042510452608008279030351405425) ecpp_816_row_7
    <;> decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 5000000 in
private theorem ecpp_816_row_5 : Nat.Prime 821414050436760560344463008352080372077008412331 := by
  apply Hex.ECPP.elementary_prime_step 708633284801625552106171714036641169327708289176
    (a := 0) (b := 427335542391396781498796228763092476958507629478)
    (x := 172185986831266445908544403248700332062192192089) (y := 818731458390450199475551936955776334400306738776) (dinv := 523313351704125918379795490797911473680000063041) ecpp_816_row_6
    <;> decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 5000000 in
private theorem ecpp_816_row_4 : Nat.Prime 931505711374648267965750352432031942814956996253532909 := by
  apply Hex.ECPP.elementary_prime_step 465381497014796450947375811723943455150120619718845801
    (a := 0) (b := 341176584271285333637676163660330901997874618434791581)
    (x := 879463463132513183092585686011482258940330350802156397) (y := 535874983522089690167239170996795919235715771721979271) (dinv := 92145134279671662408087513335312303881507291780779934) ecpp_816_row_5
    <;> decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 5000000 in
private theorem ecpp_816_row_3 : Nat.Prime 39612280376206917595243533737568491440505227878270030168391 := by
  apply Hex.ECPP.elementary_prime_step 35179186789407212345854270504513351847059777840809766006045
    (a := 0) (b := 31619520071468625009750595114320077067972580775218716339436)
    (x := 28890613692400207492584095312733695301549612273973079577321) (y := 3431537371922518481868586384009707403338731811730843197074) (dinv := 19444740499715173366159153898709235204908019529480527831338) ecpp_816_row_4
    <;> decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 5000000 in
private theorem ecpp_816_row_2 : Nat.Prime 636414517205403564526071571072489549293364772241000317098775841415009 := by
  apply Hex.ECPP.elementary_prime_step 253939090788688813903755345009645145080983105832888778822244933948424
    (a := 0) (b := 203675007481019382349595852616583973626865090661766489658818369809852)
    (x := 229163419483625038435099888046815698555286290564660508861962312883591) (y := 511420732916590369696974609301339835419685305166562005516351653581256) (dinv := 294668492798312061703840629388770042459804616443274110610072935900611) ecpp_816_row_3
    <;> decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 5000000 in
private theorem ecpp_816_row_1 : Nat.Prime 1173383113878324997458686185631025048751479991029545076454772736792775801909039 := by
  apply Hex.ECPP.elementary_prime_step 380781841595385944681226377654976631450004564991507584035970711570693749559006
    (a := 0) (b := 38759673311759909090412032036168836043555261865918845686877169524207513359688)
    (x := 672749372925701248236223605285114561131011245026858176376501047085473575186603) (y := 882451366919010731883795979970841758289683806518477531399355211345812098999147) (dinv := 1161823441687012379205246740567174933549255630927372651921230871420589802099972) ecpp_816_row_2
    <;> decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 5000000 in
private theorem ecpp_816_row_0 : Nat.Prime 15587777049457875937727958614423557583211825821806371486356961781303899200725330000990753 := by
  apply Hex.ECPP.elementary_prime_step 3367256411311230516325283304884992184697639232414671770142086617901991467964488421429987
    (a := 0) (b := 1802270304307472384372254923470644748439037852031372018199358123818943333442615390915104)
    (x := 12870886839623068677707018716484929998694966893022296124428208479300334376398220159799344) (y := 13197090856333234033289596267851755232492696469391745140453626635868464869735701815886687) (dinv := 8866434151057066972879932701983415021077745346683847539976825689415575793528841210903650) ecpp_816_row_1
    <;> decide +kernel

private theorem ecpp_916_leaf : Nat.Prime 593876466133 :=
  checkCert_sound 12 _ (.n 2 [(49489705511,1,.n 2 [(100999399,1,.n 2 [(43951,1,.n 2 [(293,1,.s)])])])]) rfl

set_option maxRecDepth 30000 in
set_option maxHeartbeats 5000000 in
private theorem ecpp_916_row_4 : Nat.Prime 1396683036263953710379 := by
  apply Hex.ECPP.elementary_prime_step 68723048987197580854
    (a := 0) (b := 936160596536934350434)
    (x := 1195756646121054954894) (y := 1073540482924477044859) (dinv := 106784461779919134049) ecpp_916_leaf
    <;> decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 5000000 in
private theorem ecpp_916_row_3 : Nat.Prime 3471739103413992577847412762587729371 := by
  apply Hex.ECPP.elementary_prime_step 3467114248083849766567097706047040450
    (a := 3471739103413992577847412762437201371) (b := 629407744000)
    (x := 1279045989135201578680772762896887008) (y := 139467314033795371133797021193104597) (dinv := 545409798407223824596700480969598063) ecpp_916_row_4
    <;> decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 5000000 in
private theorem ecpp_916_row_2 : Nat.Prime 14802686560000979147229195742840408521475783348962736969 := by
  apply Hex.ECPP.elementary_prime_step 1094681907465855925146980510006889315515847147469898384
    (a := 0) (b := 4262654934084366366512964176068739981328802787011477737)
    (x := 9368402333629926624296482455426785646244391475143883379) (y := 10770940402550789330807370276436436994284467143477814023) (dinv := 148515368511157622424428894402009030985879477069310195) ecpp_916_row_3
    <;> decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 5000000 in
private theorem ecpp_916_row_1 : Nat.Prime 449445631776779246390041340283899339449955633026829520913084976757433 := by
  apply Hex.ECPP.elementary_prime_step 100552257044055422876433738326749806654923983553390224459625149848352
    (a := 1) (b := 0)
    (x := 252009089977311554399230528811762922956190823718873673312588284608934) (y := 142949701857568052319946261375300442751683677064247740309326315357414) (dinv := 337084223832584434792531005212924504587466724770122140684813732568075) ecpp_916_row_2
    <;> decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 5000000 in
private theorem ecpp_916_row_0 : Nat.Prime 113709744839525149336680459091826532688903186653162058008433718783053967 := by
  apply Hex.ECPP.elementary_prime_step 87263236331792974821242893602003889741570534958997894831373563595654809
    (a := 113709744839525149336680459091826532688903186653162055660155763223629967) (b := 1385073402076086505832448000)
    (x := 93353006051984591182299812050640956717895485426178452337239504694126132) (y := 26870237812513102613526843769909197390059636321193398127309441525796734) (dinv := 20354662743940275063139747900776453926627584177993888779326649818696604) ecpp_916_row_1
    <;> decide +kernel

private theorem ecpp_979_leaf : Nat.Prime 235692589156976873 :=
  checkCert_sound 12 _ (.n 2 [(82065664748251,1,.n 2 [(4692349,1,.n 2 [(130343,1,.n 2 [(65171,1,.n 2 [(19,1,.s),(7,3,.s)])])]),(2591,1,.s)])]) rfl

set_option maxRecDepth 30000 in
set_option maxHeartbeats 5000000 in
private theorem ecpp_979_row_3 : Nat.Prime 8848095935611820766706698929 := by
  apply Hex.ECPP.elementary_prime_step 7136560229543717451663643234
    (a := 1432688495576985788460337547) (b := 0)
    (x := 8269037273039746746550612758) (y := 511277809373467317214786804) (dinv := 6277899827814619127914939810) ecpp_979_leaf
    <;> decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 5000000 in
private theorem ecpp_979_row_2 : Nat.Prime 2055465556631206275790691464056305969021 := by
  apply Hex.ECPP.elementary_prime_step 1962692568116085873295874992133349975201
    (a := 551070771884039225947315429452519175368) (b := 0)
    (x := 1248160993858757636873639819052272864322) (y := 2026896163750974958295288549580687456178) (dinv := 137767692971009806486828857363129793842) ecpp_979_row_3
    <;> decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 5000000 in
private theorem ecpp_979_row_1 : Nat.Prime 36829215204050964687734889898080882815629604681 := by
  apply Hex.ECPP.elementary_prime_step 36578172398601803264607316800074864467544804796
    (a := 15192657512743764455433842161605105693607305994) (b := 0)
    (x := 5671449040502106638261512818651098161519868160) (y := 22362083322147385606927894528773348074742808187) (dinv := 22212771980211423457725905489441717831216628839) ecpp_979_row_2
    <;> decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 5000000 in
private theorem ecpp_979_row_0 : Nat.Prime 2497054563254829184878325469378729125678742218135415666336051 := by
  apply Hex.ECPP.elementary_prime_step 2139121047487721889381450182372659813834954775472817700610624
    (a := 929878364193434980039448898418880352995742880526772887464457) (b := 1983123261664975994813654104509627191842767983184237574918640)
    (x := 2024298529665337656350849621924288341417365273526015604554839) (y := 1104765993797876496761877853308642517394460481091193923982698) (dinv := 369420511261898323220595716659482193230253840827333270617275) ecpp_979_row_1
    <;> decide +kernel

private def exceptionalPrime (p : ℕ) : Bool :=
  p == 15587777049457875937727958614423557583211825821806371486356961781303899200725330000990753 ||
  p == 113709744839525149336680459091826532688903186653162058008433718783053967 ||
  p == 2497054563254829184878325469378729125678742218135415666336051

private theorem exceptionalPrime_sound (p : ℕ) (h : exceptionalPrime p = true) : p.Prime := by
  unfold exceptionalPrime at h
  simp only [Bool.or_eq_true, beq_iff_eq] at h
  rcases h with (rfl | rfl) | rfl
  · exact ecpp_816_row_0
  · exact ecpp_916_row_0
  · exact ecpp_979_row_0

private def lucasFast (n : ℕ) : ℕ :=
  let f := Nat.fastFibAux n
  2 * f.2 - f.1

private theorem lucasFast_eq (n : ℕ) : lucasFast n = OMA.S_oeis_a233359.L n := by
  let L := OMA.S_oeis_a233359.L
  have h : ∀ n : ℕ, L n + Nat.fib n = 2 * Nat.fib (n + 1) ∧
      L (n + 1) + Nat.fib (n + 1) = 2 * Nat.fib (n + 2) := by
    intro n
    induction n with
    | zero => decide +kernel
    | succ n ih =>
      refine ⟨ih.2, ?_⟩
      change L (n + 2) + Nat.fib (n + 2) = 2 * Nat.fib (n + 3)
      have eqL : L (n + 2) = L (n + 1) + L n := rfl
      have eqF₀ : Nat.fib (n + 2) = Nat.fib n + Nat.fib (n + 1) := Nat.fib_add_two
      have eqF₁ : Nat.fib (n + 3) = Nat.fib (n + 1) + Nat.fib (n + 2) :=
        Nat.fib_add_two (n := n + 1)
      calc
        L (n + 2) + Nat.fib (n + 2) =
            (L (n + 1) + L n) + (Nat.fib n + Nat.fib (n + 1)) := congrArg₂ (· + ·) eqL eqF₀
        _ = (L (n + 1) + Nat.fib (n + 1)) + (L n + Nat.fib n) := by ac_rfl
        _ = 2 * Nat.fib (n + 2) + 2 * Nat.fib (n + 1) := congrArg₂ (· + ·) ih.2 ih.1
        _ = 2 * Nat.fib (n + 3) := by rw [eqF₁]; ring
  unfold lucasFast
  rw [Nat.fastFibAux_eq]
  have hn := (h n).1
  change 2 * Nat.fib (n + 1) - Nat.fib n = L n
  omega

private def checkPrime (p : ℕ) (cert : Option PockCert) : Bool :=
  match cert with
  | some c => checkCert 12 p c
  | none => exceptionalPrime p

private theorem checkPrime_sound (p : ℕ) (c : Option PockCert)
    (h : checkPrime p c = true) : p.Prime := by
  cases c with
  | none => exact exceptionalPrime_sound p h
  | some c => exact checkCert_sound 12 p c h

private def checkChunk (qVal : ℕ) : ℕ → List (ℕ × Option PockCert) → Bool
  | _, [] => true
  | n, (k, cert) :: rest =>
    Nat.blt 0 k && Nat.blt k n && Nat.ble n 1000 &&
    checkPrime (lucasFast k + lane 450 qVal (n - k)) cert &&
    checkChunk qVal (n + 1) rest

private theorem checkChunk_sound (qVal : ℕ)
    (hq : Packed 450 1001 (fun m => (qSet 1000 m).card) qVal) :
    ∀ (start : ℕ) (xs : List (ℕ × Option PockCert)),
      checkChunk qVal start xs = true →
      ∀ n : ℕ, start ≤ n → n < start + xs.length →
        0 < OMA.S_oeis_a233359.a n
  | _, [], _, _, hstart, hend => by simp at hend; omega
  | start, (k, cert) :: rest, h, n, hstart, hend => by
    unfold checkChunk at h
    simp only [Bool.and_eq_true, Nat.blt_eq, Nat.ble_eq] at h
    obtain ⟨⟨⟨⟨hk0, hkn⟩, hn1000⟩, hcert⟩, hrest⟩ := h
    rcases Nat.eq_or_lt_of_le hstart with rfl | hlt
    · have hpr := checkPrime_sound _ cert hcert
      have h25 : 2 ^ 25 = 33554432 := by decide
      rw [lucasFast_eq,
          packed_lane 450 1001 _ qVal hq (start - k) (by omega) (by omega) (by omega),
          qSet_eq_distincts 1000 (start - k) (by omega)] at hpr
      exact Finset.card_pos.mpr ⟨k, Finset.mem_filter.mpr ⟨Finset.mem_Ioo.mpr ⟨hk0, hkn⟩, hpr⟩⟩
    · exact checkChunk_sound qVal hq (start + 1) rest hrest n (by omega) (by simp at hend; omega)

private def chunk0 : List (ℕ × Option PockCert) := [
  (1, some (.s)),
  (1, some (.s)),
  (1, some (.s)),
  (1, some (.s)),
  (2, some (.s)),
  (1, some (.s)),
  (2, some (.s)),
  (1, some (.s)),
  (4, some (.s)),
  (1, some (.s)),
  (1, some (.s)),
  (5, some (.s)),
  (4, some (.s)),
  (3, some (.s)),
  (5, some (.s)),
  (13, some (.s)),
  (4, some (.s)),
  (2, some (.s)),
  (7, some (.s)),
  (5, some (.s)),
  (4, some (.s)),
  (4, some (.s)),
  (7, some (.s)),
  (4, some (.s)),
  (7, some (.s)),
  (8, some (.s)),
  (6, some (.s)),
  (4, some (.s)),
  (1, some (.s)),
  (7, some (.s)),
  (4, some (.s)),
  (10, some (.s)),
  (1, some (.s)),
  (8, some (.s)),
  (8, some (.s)),
  (5, some (.s)),
  (12, some (.s)),
  (10, some (.s)),
  (10, some (.s)),
  (10, some (.s)),
  (22, some (.n 2 [(601,1,.s)])),
  (10, some (.s)),
  (11, some (.s)),
  (13, some (.s)),
  (8, some (.s)),
  (10, some (.s)),
  (7, some (.s)),
  (11, some (.s)),
  (11, some (.s)),
  (8, some (.s)),
  (11, some (.s)),
  (10, some (.s)),
  (8, some (.s)),
  (15, some (.s)),
  (13, some (.s)),
  (11, some (.s)),
  (14, some (.s)),
  (11, some (.s)),
  (11, some (.s)),
  (14, some (.s)),
  (2, some (.n 2 [(5441,1,.s)])),
  (5, some (.s)),
  (5, some (.s)),
  (16, some (.s)),
  (13, some (.s)),
  (17, some (.s)),
  (13, some (.s)),
  (11, some (.s)),
  (14, some (.s)),
  (19, some (.n 2 [(199,1,.s)])),
  (15, some (.s)),
  (7, some (.n 2 [(7,1,.s),(5,1,.s),(3,2,.s)])),
  (19, some (.n 2 [(2621,1,.s)])),
  (17, some (.n 2 [(2063,1,.s)])),
  (8, some (.n 2 [(947,1,.s)])),
  (2, some (.n 2 [(757,1,.s)])),
  (16, some (.n 2 [(13,1,.s),(5,2,.s)])),
  (20, some (.n 2 [(4153,1,.s)])),
  (11, some (.n 2 [(61,1,.s),(7,1,.s)])),
  (16, some (.n 2 [(179,1,.s)])),
  (19, some (.n 2 [(263,1,.s)])),
  (19, some (.n 2 [(31,1,.s),(13,1,.s)])),
  (16, some (.n 2 [(1913,1,.s)])),
  (5, some (.n 2 [(263,1,.s),(7,2,.s)])),
  (67, some (.n 2 [(110928642697,1,.n 2 [(57062059,1,.n 2 [(36161,1,.n 2 [(113,1,.s),(5,1,.s)])])])])),
  (22, some (.n 2 [(28901,1,.n 2 [(17,2,.s)])])),
  (19, some (.n 2 [(61,1,.s),(23,1,.s)])),
  (20, some (.n 2 [(139,1,.s),(19,1,.s)])),
  (17, some (.n 2 [(173,1,.s),(7,1,.s)])),
  (20, some (.n 2 [(491,1,.s)])),
  (20, some (.n 2 [(3677,1,.s)])),
  (17, some (.n 2 [(947,1,.s)])),
  (4, some (.n 2 [(1823,1,.s)])),
  (11, some (.n 2 [(41,1,.s),(17,1,.s)])),
  (37, some (.n 2 [(30559,1,.n 2 [(463,1,.s)])])),
  (19, some (.n 2 [(36791,1,.n 2 [(283,1,.s)])])),
  (17, some (.n 2 [(701,1,.s)])),
  (23, some (.n 2 [(7333,1,.s)])),
  (22, some (.n 2 [(509,1,.s)])),
  (2, some (.n 2 [(5683,1,.s)]))
]

private def chunk1 : List (ℕ × Option PockCert) := [
  (16, some (.n 2 [(4513,1,.s)])),
  (19, some (.n 2 [(1097,1,.s)])),
  (11, some (.n 2 [(123059,1,.n 2 [(4733,1,.s)])])),
  (22, some (.n 2 [(157,1,.s),(5,2,.s)])),
  (19, some (.n 2 [(151,1,.s),(19,1,.s)])),
  (11, some (.n 2 [(158993,1,.n 2 [(523,1,.s)])])),
  (22, some (.n 2 [(4547,1,.s)])),
  (14, some (.n 2 [(173,1,.s),(47,1,.s)])),
  (7, some (.n 2 [(4673,1,.s)])),
  (14, some (.n 2 [(103,1,.s),(17,1,.s)])),
  (22, some (.n 2 [(269,1,.s),(71,1,.s)])),
  (17, some (.n 2 [(3919,1,.s)])),
  (25, some (.n 2 [(6323,1,.s)])),
  (25, some (.n 2 [(439,1,.s),(37,1,.s)])),
  (24, some (.n 2 [(811,1,.s)])),
  (31, some (.n 2 [(37423,1,.n 6 [(11,1,.s),(7,1,.s),(3,5,.s)])])),
  (25, some (.n 2 [(5171,1,.s)])),
  (27, some (.n 2 [(55399,1,.n 2 [(1319,1,.s)])])),
  (68, some (.n 2 [(932487331,1,.n 2 [(526829,1,.n 2 [(131707,1,.n 3 [(271,1,.s),(3,5,.s)])])])])),
  (11, some (.n 2 [(55819,1,.n 2 [(443,1,.s)])])),
  (19, some (.n 2 [(359,1,.s),(269,1,.s)])),
  (17, some (.n 2 [(6653,1,.s)])),
  (19, some (.n 2 [(1367,1,.s)])),
  (17, some (.n 2 [(1069,1,.s)])),
  (23, some (.n 2 [(113,1,.s),(61,1,.s)])),
  (20, some (.n 2 [(402383,1,.n 2 [(10589,1,.n 2 [(2647,1,.s)])])])),
  (22, some (.n 2 [(1471,1,.s)])),
  (19, some (.n 2 [(7681,1,.s)])),
  (11, some (.n 2 [(28229,1,.n 2 [(7057,1,.s)])])),
  (13, some (.n 2 [(104561,1,.n 2 [(1307,1,.s)])])),
  (14, some (.n 2 [(94121,1,.n 2 [(181,1,.s),(13,1,.s)])])),
  (8, some (.n 2 [(89087,1,.n 2 [(44543,1,.n 2 [(22271,1,.n 2 [(131,1,.s),(17,1,.s)])])])])),
  (28, some (.n 2 [(1301,1,.s)])),
  (26, some (.n 2 [(223,1,.s),(7,1,.s)])),
  (22, some (.n 2 [(101279,1,.n 2 [(641,1,.s)])])),
  (22, some (.n 2 [(21859,1,.n 2 [(3643,1,.s)])])),
  (25, some (.n 2 [(1439,1,.s)])),
  (2, some (.n 2 [(3877889,1,.n 2 [(541,1,.s),(7,1,.s)])])),
  (22, some (.n 2 [(96059,1,.n 2 [(48029,1,.n 2 [(12007,1,.n 2 [(29,1,.s),(23,1,.s)])])])])),
  (25, some (.n 2 [(63541,1,.n 2 [(353,1,.s)])])),
  (29, some (.n 2 [(359,1,.s),(211,1,.s)])),
  (10, some (.n 2 [(580213,1,.n 2 [(227,1,.s),(71,1,.s)])])),
  (10, some (.n 2 [(317,1,.s),(107,1,.s)])),
  (25, some (.n 2 [(131,1,.s),(23,1,.s)])),
  (25, some (.n 2 [(271,1,.s),(13,1,.s)])),
  (28, some (.n 2 [(563,1,.s),(29,1,.s)])),
  (16, some (.n 2 [(449563,1,.n 2 [(2417,1,.s)])])),
  (31, some (.n 2 [(1063,1,.s),(59,1,.s)])),
  (26, some (.n 2 [(1327,1,.s),(1223,1,.s)])),
  (13, some (.n 2 [(383,1,.s),(31,1,.s)])),
  (25, some (.n 2 [(22901,1,.n 2 [(229,1,.s)])])),
  (27, some (.n 2 [(43,1,.s),(41,1,.s),(17,1,.s)])),
  (22, some (.n 2 [(61729,1,.n 2 [(643,1,.s)])])),
  (22, some (.n 2 [(2273,1,.s),(257,1,.s)])),
  (22, some (.n 2 [(353,1,.s),(139,1,.s)])),
  (12, some (.n 2 [(685001,1,.n 2 [(137,1,.s),(5,4,.s)])])),
  (26, some (.n 2 [(41647,1,.n 2 [(631,1,.s)])])),
  (29, some (.n 2 [(48371,1,.n 2 [(691,1,.s)])])),
  (26, some (.n 2 [(1801,1,.s),(113,1,.s)])),
  (29, some (.n 5 [(47,1,.s),(29,1,.s),(5,2,.s)])),
  (26, some (.n 2 [(3743543,1,.n 2 [(647,1,.s),(263,1,.s)])])),
  (26, some (.n 2 [(10009,1,.n 2 [(139,1,.s)])])),
  (31, some (.n 2 [(2141,1,.s),(7,3,.s)])),
  (31, some (.n 2 [(37607,1,.n 2 [(18803,1,.n 2 [(79,1,.s),(17,1,.s)])])])),
  (16, some (.n 2 [(2719,1,.s),(83,1,.s)])),
  (32, some (.n 2 [(1619,1,.s),(73,1,.s)])),
  (29, some (.n 2 [(953,1,.s),(31,1,.s)])),
  (32, some (.n 2 [(701479,1,.n 2 [(38971,1,.n 2 [(433,1,.s)])])])),
  (32, some (.n 2 [(1831,1,.s),(601,1,.s)])),
  (14, some (.n 2 [(1097,1,.s),(61,1,.s)])),
  (27, some (.n 2 [(7069451,1,.n 2 [(8317,1,.s)])])),
  (25, some (.n 2 [(24799,1,.n 2 [(4133,1,.s)])])),
  (28, some (.n 2 [(90617,1,.n 2 [(241,1,.s),(47,1,.s)])])),
  (32, some (.n 3 [(2389,1,.s),(13,1,.s)])),
  (28, some (.n 2 [(800209,1,.n 2 [(5557,1,.s)])])),
  (20, some (.n 2 [(55949,1,.n 2 [(197,1,.s),(71,1,.s)])])),
  (16, some (.n 2 [(40123,1,.n 2 [(743,1,.s)])])),
  (22, some (.n 2 [(3049,1,.s),(857,1,.s)])),
  (1, some (.n 2 [(137771,1,.n 2 [(599,1,.s)])])),
  (36, some (.n 2 [(81181,1,.n 2 [(41,1,.s),(11,1,.s)])])),
  (19, some (.n 2 [(977,1,.s),(47,1,.s)])),
  (34, some (.n 2 [(57149,1,.n 2 [(157,1,.s),(13,1,.s)])])),
  (31, some (.n 2 [(36599,1,.n 2 [(631,1,.s)])])),
  (31, some (.n 2 [(18661,1,.n 2 [(311,1,.s)])])),
  (22, some (.n 2 [(683,1,.s),(101,1,.s)])),
  (13, some (.n 2 [(26951,1,.n 2 [(11,1,.s),(7,2,.s)])])),
  (19, some (.n 2 [(46933,1,.n 2 [(3911,1,.s)])])),
  (19, some (.n 2 [(99259,1,.n 2 [(233,1,.s),(71,1,.s)])])),
  (22, some (.n 2 [(931123,1,.n 2 [(401,1,.s),(43,1,.s)])])),
  (31, some (.n 2 [(2473,1,.s),(199,1,.s)])),
  (29, some (.n 2 [(510403,1,.n 2 [(331,1,.s),(257,1,.s)])])),
  (28, some (.n 2 [(257987,1,.n 2 [(128993,1,.n 2 [(139,1,.s),(29,1,.s)])])])),
  (32, some (.n 2 [(2309,1,.s),(251,1,.s)])),
  (38, some (.n 2 [(3297781,1,.n 3 [(197,1,.s),(31,1,.s)])])),
  (16, some (.n 2 [(70616993,1,.n 2 [(95947,1,.n 2 [(15991,1,.n 2 [(41,1,.s),(13,1,.s)])])])])),
  (4, some (.n 2 [(26459,1,.n 2 [(13229,1,.n 2 [(3307,1,.s)])])])),
  (34, some (.n 2 [(44159,1,.n 2 [(22079,1,.n 2 [(83,1,.s),(19,1,.s)])])])),
  (31, some (.n 2 [(516283,1,.n 2 [(6619,1,.s)])])),
  (29, some (.n 2 [(24611,1,.n 2 [(107,1,.s),(23,1,.s)])])),
  (77, some (.n 2 [(660006661,1,.n 2 [(11000111,1,.n 2 [(9091,1,.s)])])]))
]

private def chunk2 : List (ℕ × Option PockCert) := [
  (25, some (.n 2 [(39791,1,.n 2 [(173,1,.s),(23,1,.s)])])),
  (25, some (.n 2 [(6917899,1,.n 2 [(2861,1,.s)])])),
  (25, some (.n 2 [(2141,1,.s),(1823,1,.s)])),
  (31, some (.n 2 [(19433,1,.n 2 [(347,1,.s)])])),
  (30, some (.n 2 [(18546841,1,.n 2 [(1321,1,.s),(13,1,.s)])])),
  (29, some (.n 2 [(9601,1,.s),(43,1,.s)])),
  (38, some (.n 2 [(26940031,1,.n 2 [(1031,1,.s),(67,1,.s)])])),
  (11, some (.n 3 [(881,1,.s),(79,1,.s)])),
  (44, some (.n 2 [(32510249,1,.n 2 [(4063781,1,.n 2 [(29027,1,.n 2 [(631,1,.s)])])])])),
  (76, some (.n 2 [(3201371,1,.n 2 [(449,1,.s),(31,1,.s)]),(20681,1,.n 2 [(47,1,.s),(11,1,.s)])])),
  (38, some (.n 2 [(11476147,1,.n 2 [(4241,1,.s)])])),
  (23, some (.n 2 [(14969,1,.n 2 [(1871,1,.s)]),(883,1,.s)])),
  (35, some (.n 2 [(631,1,.s),(229,1,.s)])),
  (25, some (.n 2 [(23333,1,.n 2 [(307,1,.s)])])),
  (35, some (.n 2 [(2193677,1,.n 2 [(18911,1,.n 2 [(61,1,.s),(31,1,.s)])])])),
  (35, some (.n 2 [(72313,1,.n 2 [(131,1,.s),(23,1,.s)])])),
  (34, some (.n 2 [(6367,1,.s),(463,1,.s)])),
  (41, some (.n 2 [(20608453,1,.n 2 [(1103,1,.s),(173,1,.s)])])),
  (55, some (.n 2 [(10091,1,.n 2 [(1009,1,.s)]),(4001,1,.s)])),
  (41, some (.n 2 [(460793,1,.n 2 [(241,1,.s),(239,1,.s)])])),
  (34, some (.n 2 [(2339,1,.s),(277,1,.s)])),
  (34, some (.n 2 [(3957013,1,.n 2 [(59,1,.s),(23,1,.s),(3,6,.s)])])),
  (19, some (.n 2 [(4982401,1,.n 2 [(173,1,.s),(5,2,.s)])])),
  (37, some (.n 2 [(30851,1,.n 2 [(617,1,.s)])])),
  (38, some (.n 2 [(3593,1,.s),(47,1,.s)])),
  (16, some (.n 2 [(1511,1,.s),(223,1,.s)])),
  (34, some (.n 2 [(3654757,1,.n 2 [(14503,1,.n 2 [(2417,1,.s)])])])),
  (38, some (.n 2 [(23549,1,.n 2 [(29,2,.s)])])),
  (37, some (.n 2 [(8317,1,.s),(5591,1,.s)])),
  (14, some (.n 2 [(27784199,1,.n 2 [(12007,1,.n 2 [(29,1,.s),(23,1,.s)])])])),
  (14, some (.n 2 [(2633,1,.s),(37,1,.s)])),
  (32, some (.n 2 [(463,1,.s),(199,1,.s)])),
  (32, some (.n 2 [(2281,1,.s),(719,1,.s)])),
  (28, some (.n 2 [(4129,1,.s),(157,1,.s)])),
  (22, some (.n 2 [(111959509,1,.n 2 [(104831,1,.n 2 [(953,1,.s)])])])),
  (22, some (.n 2 [(197831443,1,.n 2 [(218357,1,.n 2 [(691,1,.s)])])])),
  (25, some (.n 2 [(4649,1,.s),(59,1,.s)])),
  (41, some (.n 2 [(1733,1,.s),(41,1,.s)])),
  (35, some (.n 2 [(217823,1,.n 2 [(9901,1,.s)])])),
  (37, some (.n 2 [(3931,1,.s),(59,1,.s)])),
  (16, some (.n 2 [(124401787,1,.n 2 [(20733631,1,.n 2 [(691121,1,.n 2 [(163,1,.s),(53,1,.s)])])])])),
  (41, some (.n 2 [(2833,1,.s),(887,1,.s)])),
  (43, some (.n 2 [(247780783,1,.n 2 [(509837,1,.n 2 [(647,1,.s),(197,1,.s)])])])),
  (31, some (.n 2 [(13363879,1,.n 2 [(10657,1,.n 2 [(37,1,.s),(3,2,.s)])])])),
  (36, some (.n 2 [(1800731,1,.n 2 [(180073,1,.n 2 [(61,1,.s),(41,1,.s)])])])),
  (31, some (.n 2 [(4569743,1,.n 2 [(2284871,1,.n 2 [(4663,1,.s)])])])),
  (32, some (.n 2 [(210518261,1,.n 2 [(10525913,1,.n 2 [(12071,1,.n 2 [(71,1,.s),(17,1,.s)])])])])),
  (22, some (.n 2 [(26489,1,.n 2 [(43,1,.s),(11,1,.s)]),(1721,1,.s)])),
  (31, some (.n 2 [(5599687,1,.n 2 [(2543,1,.s)])])),
  (37, some (.n 2 [(1811071,1,.n 2 [(20123,1,.n 2 [(10061,1,.n 2 [(503,1,.s)])])])])),
  (38, some (.n 2 [(120695929,1,.n 2 [(5028997,1,.n 2 [(137,1,.s),(23,1,.s)])])])),
  (26, some (.n 2 [(4898317,1,.n 2 [(5167,1,.s)])])),
  (41, some (.n 2 [(195893,1,.n 2 [(48973,1,.n 2 [(53,1,.s),(11,1,.s)])])])),
  (32, some (.n 2 [(6520457,1,.n 2 [(1321,1,.s),(617,1,.s)])])),
  (40, some (.n 2 [(19301,1,.n 2 [(193,1,.s)]),(12841,1,.n 2 [(107,1,.s),(5,1,.s)])])),
  (31, some (.n 2 [(181,1,.s),(109,1,.s),(41,1,.s)])),
  (37, some (.n 2 [(433783843,1,.n 2 [(72297307,1,.n 2 [(8017,1,.s),(167,1,.s)])])])),
  (41, some (.n 2 [(22067,1,.n 2 [(59,1,.s),(17,1,.s)]),(167,1,.s)])),
  (22, some (.n 2 [(133631,1,.n 2 [(83,1,.s),(23,1,.s)])])),
  (34, some (.n 2 [(9491,1,.s),(439,1,.s)])),
  (50, some (.n 2 [(24323371,1,.n 2 [(2927,1,.s),(277,1,.s)])])),
  (37, some (.n 2 [(811,1,.s),(137,1,.s)])),
  (37, some (.n 2 [(1327,1,.s),(47,1,.s)])),
  (41, some (.n 2 [(86239,1,.n 2 [(1597,1,.s)])])),
  (41, some (.n 2 [(21929,1,.n 2 [(2741,1,.s)]),(1619,1,.s)])),
  (34, some (.n 2 [(79551809,1,.n 2 [(71,1,.s),(61,1,.s),(41,1,.s)])])),
  (43, some (.n 2 [(17939,1,.n 2 [(8969,1,.s)]),(811,1,.s)])),
  (34, some (.n 2 [(101999,1,.n 2 [(3923,1,.s)])])),
  (11, some (.n 2 [(2462869,1,.n 2 [(43,2,.s)])])),
  (38, some (.n 2 [(89107,1,.n 2 [(14851,1,.n 2 [(11,1,.s),(5,2,.s)])])])),
  (12, some (.n 2 [(7300483013,1,.n 2 [(3098677,1,.n 2 [(997,1,.s),(37,1,.s)])])])),
  (34, some (.n 2 [(1166763187,1,.n 2 [(64820177,1,.n 2 [(4051261,1,.n 2 [(317,1,.s),(71,1,.s)])])])])),
  (31, some (.n 2 [(599,1,.s),(71,1,.s),(23,1,.s)])),
  (125, some (.n 2 [(2211179088902788992979,1,.n 2 [(215687,1,.n 2 [(107843,1,.n 2 [(7703,1,.s)])]),(138959,1,.n 3 [(67,1,.s),(61,1,.s)]),(43711,1,.n 2 [(47,1,.s),(31,1,.s)])])])),
  (62, some (.n 2 [(88224673,1,.n 2 [(11633,1,.n 2 [(727,1,.s)])])])),
  (38, some (.n 2 [(74729,1,.n 2 [(9341,1,.s)])])),
  (29, some (.n 2 [(42533,1,.n 2 [(31,1,.s),(7,3,.s)]),(4517,1,.s)])),
  (43, some (.n 2 [(1226806429,1,.n 2 [(146677,1,.n 2 [(719,1,.s)])])])),
  (16, some (.n 2 [(1489,1,.s),(1117,1,.s)])),
  (43, some (.n 2 [(28723,1,.n 2 [(4787,1,.s)]),(11689,1,.n 2 [(487,1,.s)])])),
  (46, some (.n 2 [(145963,1,.n 2 [(53,1,.s),(17,1,.s)])])),
  (43, some (.n 2 [(601,1,.s),(101,1,.s),(11,1,.s)])),
  (53, some (.n 2 [(9607849,1,.n 2 [(1279,1,.s),(313,1,.s)])])),
  (40, some (.n 2 [(6503389,1,.n 2 [(23563,1,.n 2 [(17,1,.s),(11,1,.s)])])])),
  (32, some (.n 2 [(39205993,1,.n 2 [(2141,1,.s),(109,1,.s)])])),
  (37, some (.n 2 [(88883,1,.n 2 [(2339,1,.s)]),(4019,1,.s)])),
  (35, some (.n 2 [(69756487,1,.n 2 [(2539,1,.s),(241,1,.s)])])),
  (43, some (.n 2 [(11362639,1,.n 2 [(270539,1,.n 2 [(109,1,.s),(73,1,.s)])])])),
  (38, some (.n 2 [(8803,1,.s),(3299,1,.s)])),
  (11, some (.n 2 [(11928113,1,.n 2 [(106501,1,.n 2 [(71,1,.s),(5,3,.s)])])])),
  (46, some (.n 2 [(31607,1,.n 2 [(15803,1,.n 2 [(7901,1,.s)])]),(1229,1,.s)])),
  (32, some (.n 2 [(81097,1,.n 2 [(109,1,.s),(31,1,.s)]),(4523,1,.s)])),
  (35, some (.n 2 [(1153241,1,.n 2 [(2621,1,.s)])])),
  (43, some (.n 2 [(373767187,1,.n 2 [(467,1,.s),(331,1,.s)])])),
  (41, some (.n 2 [(7052083,1,.n 2 [(263,1,.s),(109,1,.s)])])),
  (19, some (.n 2 [(1252944533,1,.n 2 [(758441,1,.n 2 [(283,1,.s),(67,1,.s)])])])),
  (51, some (.n 2 [(3769362053,1,.n 2 [(942340513,1,.n 2 [(9816047,1,.n 2 [(258317,1,.n 2 [(64579,1,.n 2 [(229,1,.s),(47,1,.s)])])])])])])),
  (16, some (.n 2 [(69466459,1,.n 2 [(130087,1,.n 2 [(73,1,.s),(11,1,.s)])])])),
  (38, some (.n 2 [(2627983,1,.n 2 [(20857,1,.n 3 [(79,1,.s),(11,1,.s)])])])),
  (43, some (.n 2 [(66973,1,.n 2 [(5581,1,.s)]),(373,1,.s)]))
]

private def chunk3 : List (ℕ × Option PockCert) := [
  (42, some (.n 2 [(361905721,1,.n 2 [(274171,1,.n 2 [(37,1,.s),(19,1,.s)])])])),
  (47, some (.n 2 [(74911831,1,.n 2 [(1531,1,.s),(233,1,.s)])])),
  (83, some (.n 2 [(672140715815441,1,.n 2 [(4539673,1,.n 2 [(21017,1,.n 2 [(71,1,.s),(37,1,.s)])]),(1201,1,.s)])])),
  (28, some (.n 2 [(61328233,1,.n 2 [(863,1,.s),(47,1,.s)])])),
  (28, some (.n 2 [(142382717,1,.n 2 [(12433,1,.n 2 [(37,1,.s),(7,1,.s)])])])),
  (32, some (.n 2 [(42904921,1,.n 2 [(12329,1,.n 2 [(67,1,.s),(23,1,.s)])])])),
  (49, some (.n 2 [(15617559791,1,.n 2 [(35933,1,.n 2 [(691,1,.s)]),(887,1,.s)])])),
  (32, some (.n 2 [(17848595903,1,.n 2 [(1123,1,.s),(727,1,.s)])])),
  (44, some (.n 2 [(19273,1,.n 2 [(73,1,.s),(11,1,.s)]),(3769,1,.s)])),
  (28, some (.n 2 [(35237123,1,.n 2 [(223,1,.s),(47,1,.s)])])),
  (41, some (.n 2 [(2648521999,1,.n 2 [(809,1,.s),(761,1,.s)])])),
  (35, some (.n 2 [(34823111,1,.n 2 [(497473,1,.n 2 [(2591,1,.s)])])])),
  (37, some (.n 2 [(7036681,1,.n 2 [(8377,1,.s)])])),
  (34, some (.n 2 [(593134193,1,.n 2 [(3371,1,.s),(1571,1,.s)])])),
  (44, some (.n 2 [(419,1,.s),(113,1,.s),(79,1,.s)])),
  (46, some (.n 2 [(51461,1,.n 2 [(83,1,.s),(31,1,.s)]),(7529,1,.s)])),
  (38, some (.n 2 [(39733,1,.n 2 [(43,1,.s),(11,1,.s)]),(733,1,.s)])),
  (26, some (.n 2 [(663979,1,.n 2 [(15809,1,.n 2 [(19,1,.s),(13,1,.s)])])])),
  (22, some (.n 2 [(17325001843,1,.n 2 [(17290421,1,.n 2 [(123503,1,.n 2 [(61751,1,.n 2 [(19,1,.s),(13,1,.s),(5,3,.s)])])])])])),
  (44, some (.n 2 [(46021,1,.n 2 [(59,1,.s),(13,1,.s)]),(5867,1,.s)])),
  (49, some (.n 2 [(12098479,1,.n 2 [(15161,1,.n 2 [(379,1,.s)])])])),
  (43, some (.n 2 [(10661537413,1,.n 2 [(37379,1,.n 2 [(1699,1,.s)]),(139,1,.s)])])),
  (22, some (.n 2 [(287093,1,.n 2 [(5521,1,.s)]),(1889,1,.s)])),
  (56, some (.n 2 [(9196697,1,.n 2 [(1149587,1,.n 2 [(373,1,.s),(67,1,.s)])])])),
  (43, some (.n 2 [(36413981,1,.n 2 [(1820699,1,.n 2 [(82759,1,.n 2 [(1061,1,.s)])])])])),
  (25, some (.n 2 [(317371,1,.n 2 [(149,1,.s),(71,1,.s)]),(373,1,.s)])),
  (47, some (.n 2 [(24549571,1,.n 2 [(6653,1,.s)])])),
  (44, some (.n 2 [(7759987,1,.n 2 [(99487,1,.n 2 [(5527,1,.s)])])])),
  (50, some (.n 2 [(13902943,1,.n 2 [(74747,1,.n 2 [(281,1,.s)])])])),
  (40, some (.n 2 [(12219672541,1,.n 2 [(1373,1,.s),(211,1,.s)])])),
  (40, some (.n 2 [(38197,1,.n 2 [(1061,1,.s)]),(131,1,.s)])),
  (49, some (.n 2 [(17422927,1,.n 2 [(170813,1,.n 2 [(42703,1,.n 2 [(647,1,.s)])])])])),
  (29, some (.n 2 [(31547851,1,.n 2 [(210319,1,.n 2 [(35053,1,.n 2 [(127,1,.s),(23,1,.s)])])])])),
  (7, some (.n 2 [(225333265739,1,.n 2 [(10303,1,.n 2 [(101,1,.s),(17,1,.s)]),(8179,1,.s)])])),
  (31, some (.n 2 [(1666409,1,.n 2 [(12253,1,.n 2 [(1021,1,.s)])])])),
  (52, some (.n 2 [(339229393,1,.n 2 [(307273,1,.n 2 [(59,1,.s),(31,1,.s)])])])),
  (51, some (.n 2 [(457364357,1,.n 2 [(114341089,1,.n 2 [(62687,1,.n 2 [(2411,1,.s)])])])])),
  (46, some (.n 2 [(28378937,1,.n 2 [(122323,1,.n 2 [(37,1,.s),(29,1,.s)])])])),
  (38, some (.n 2 [(1244999359,1,.n 2 [(88789,1,.n 2 [(151,1,.s),(7,2,.s)])])])),
  (28, some (.n 2 [(172401347,1,.n 2 [(613,1,.s),(373,1,.s)])])),
  (25, some (.n 2 [(1697,1,.s),(281,1,.s),(277,1,.s)])),
  (50, some (.n 2 [(138682153,1,.n 2 [(13103,1,.n 2 [(6551,1,.s)])])])),
  (46, some (.n 2 [(8333803,1,.n 2 [(4327,1,.s)])])),
  (46, some (.n 2 [(421,1,.s),(109,1,.s),(53,1,.s)])),
  (35, some (.n 2 [(3958457309,1,.n 2 [(124183,1,.n 2 [(6899,1,.s)])])])),
  (52, some (.n 2 [(3440993,1,.n 2 [(367,1,.s),(293,1,.s)])])),
  (50, some (.n 2 [(10151,1,.n 2 [(29,1,.s),(7,1,.s)]),(271,1,.s)])),
  (23, some (.n 2 [(1227337,1,.n 2 [(4649,1,.s)])])),
  (47, some (.n 2 [(7289921,1,.n 2 [(109,1,.s),(19,1,.s),(11,1,.s)])])),
  (49, some (.n 2 [(455159,1,.n 2 [(1217,1,.s)])])),
  (47, some (.n 2 [(108692131,1,.n 2 [(3623071,1,.n 2 [(10979,1,.n 2 [(499,1,.s)])])])])),
  (49, some (.n 2 [(15754235593,1,.n 2 [(1020881,1,.n 2 [(1823,1,.s)])])])),
  (40, some (.n 2 [(616829,1,.n 2 [(193,1,.s),(47,1,.s)])])),
  (35, some (.n 2 [(93761,1,.n 2 [(293,1,.s),(5,1,.s)]),(62921,1,.n 2 [(13,1,.s),(11,2,.s)])])),
  (50, some (.n 2 [(207338969,1,.n 2 [(11927,1,.n 2 [(89,1,.s),(67,1,.s)]),(53,1,.s)])])),
  (47, some (.n 2 [(711933643,1,.n 2 [(807181,1,.n 2 [(1223,1,.s)])])])),
  (55, some (.n 2 [(35317,1,.n 5 [(109,1,.s),(3,4,.s)]),(1103,1,.s)])),
  (5, some (.n 2 [(763463357939,1,.n 2 [(381731678969,1,.n 2 [(122327,1,.n 2 [(1973,1,.s)]),(12583,1,.n 2 [(233,1,.s)])])])])),
  (53, some (.n 2 [(1889,1,.s),(263,1,.s),(137,1,.s)])),
  (47, some (.n 2 [(58957130437,1,.n 2 [(20386283,1,.n 2 [(439,1,.s),(107,1,.s)])])])),
  (40, some (.n 2 [(4123089199,1,.n 2 [(47711,1,.n 2 [(367,1,.s)]),(4801,1,.s)])])),
  (49, some (.n 2 [(1999339,1,.n 2 [(30293,1,.n 2 [(7573,1,.s)])])])),
  (46, some (.n 2 [(23810581,1,.n 2 [(739,1,.s),(179,1,.s)])])),
  (50, some (.n 2 [(1194293,1,.n 2 [(27143,1,.n 2 [(331,1,.s)])])])),
  (47, some (.n 2 [(474751,1,.n 3 [(211,1,.s),(5,3,.s)]),(13687,1,.n 2 [(2281,1,.s)])])),
  (41, some (.n 2 [(6831472619,1,.n 2 [(3415736309,1,.n 2 [(51383,1,.n 2 [(1117,1,.s)]),(16619,1,.n 2 [(1187,1,.s)])])])])),
  (35, some (.n 2 [(10997595139,1,.n 2 [(1832932523,1,.n 2 [(3527,1,.s),(1319,1,.s)])])])),
  (35, some (.n 2 [(224041,1,.n 2 [(1867,1,.s)]),(3329,1,.s)])),
  (43, some (.n 2 [(1025200573,1,.n 2 [(1013,1,.s),(41,1,.s)])])),
  (50, some (.n 2 [(175044797393,1,.n 2 [(4957091,1,.n 2 [(199,1,.s),(53,1,.s)])])])),
  (64, some (.n 2 [(331,1,.s),(163,1,.s),(131,1,.s)])),
  (55, some (.n 2 [(164999,1,.n 2 [(82499,1,.n 3 [(167,1,.s),(19,1,.s)])]),(22943,1,.n 2 [(11471,1,.n 3 [(37,1,.s),(31,1,.s)])])])),
  (28, some (.n 2 [(1052851,1,.n 2 [(7019,1,.s)])])),
  (44, some (.n 2 [(260783856323,1,.n 2 [(34761911,1,.n 2 [(3079,1,.s),(1129,1,.s)])])])),
  (58, some (.n 2 [(133671919,1,.n 2 [(1310509,1,.n 2 [(617,1,.s),(59,1,.s)])])])),
  (23, some (.n 2 [(763463389973,1,.n 2 [(4655264573,1,.n 2 [(183307,1,.n 2 [(223,1,.s),(137,1,.s)])])])])),
  (49, some (.n 2 [(122527667683,1,.n 2 [(31177,1,.n 2 [(433,1,.s)]),(281,1,.s)])])),
  (53, some (.n 2 [(318516241,1,.n 2 [(189593,1,.n 2 [(1823,1,.s)])])])),
  (52, some (.n 2 [(5461956601,1,.n 2 [(1693,1,.s),(283,1,.s)])])),
  (35, some (.n 2 [(4582176569,1,.n 2 [(572772071,1,.n 2 [(41177,1,.n 2 [(5147,1,.s)])])])])),
  (26, some (.n 2 [(346621673,1,.n 2 [(26729,1,.n 2 [(257,1,.s)])])])),
  (46, some (.n 2 [(1016282693,1,.n 2 [(3853,1,.s),(61,1,.s)])])),
  (23, some (.n 2 [(483958751,1,.n 2 [(577,1,.s),(61,1,.s)])])),
  (52, some (.n 2 [(907,1,.s),(347,1,.s),(139,1,.s)])),
  (31, some (.n 2 [(3812363,1,.n 2 [(14551,1,.n 2 [(97,1,.s),(5,2,.s)])])])),
  (44, some (.n 2 [(76473399323,1,.n 2 [(38236699661,1,.n 2 [(10303,1,.n 2 [(101,1,.s),(17,1,.s)]),(1913,1,.s)])])])),
  (37, some (.n 2 [(1085873,1,.n 2 [(67867,1,.n 2 [(11311,1,.n 2 [(29,1,.s),(13,1,.s)])])]),(223,1,.s)])),
  (47, some (.n 2 [(4834073,1,.n 2 [(604259,1,.n 2 [(7369,1,.s)])])])),
  (50, some (.n 2 [(103003984529,1,.n 2 [(12647837,1,.n 2 [(11173,1,.n 2 [(19,1,.s),(7,2,.s)])])])])),
  (52, some (.n 2 [(163403,1,.n 2 [(81701,1,.n 2 [(43,1,.s),(19,1,.s)])]),(113,1,.s)])),
  (53, some (.n 2 [(1702643,1,.n 2 [(851321,1,.n 2 [(21283,1,.n 2 [(3547,1,.s)])])])])),
  (32, some (.n 2 [(1742843,1,.n 2 [(199,1,.s),(151,1,.s)])])),
  (53, some (.n 2 [(47059,1,.n 2 [(31,1,.s),(23,1,.s)]),(9787,1,.s)])),
  (55, some (.n 2 [(4735073197,1,.n 2 [(18789973,1,.n 2 [(211,1,.s),(181,1,.s)])])])),
  (55, some (.n 2 [(343313,1,.n 2 [(499,1,.s),(43,1,.s)]),(587,1,.s)])),
  (41, some (.n 2 [(837276328799,1,.n 2 [(9145963,1,.n 2 [(2503,1,.s),(29,1,.s)])])])),
  (113, some (.n 2 [(14589315429149,1,.n 2 [(1439924539,1,.n 2 [(1201,1,.s),(809,1,.s)])])])),
  (50, some (.n 2 [(59629103,1,.n 2 [(2293427,1,.n 2 [(1146713,1,.n 2 [(20477,1,.n 2 [(5119,1,.s)])])])])])),
  (11, some (.n 2 [(59604986323,1,.n 2 [(9275597,1,.n 2 [(210809,1,.n 2 [(2027,1,.s)])])])])),
  (67, some (.n 2 [(106128721,1,.n 2 [(147401,1,.n 2 [(67,1,.s),(11,1,.s)])])]))
]

private def chunk4 : List (ℕ × Option PockCert) := [
  (31, some (.n 2 [(122899039,1,.n 2 [(305719,1,.n 2 [(251,1,.s),(29,1,.s)])])])),
  (76, some (.n 2 [(1273309065630073,1,.n 2 [(83027456027,1,.n 2 [(1121992649,1,.n 2 [(2861,1,.s),(149,1,.s)])])])])),
  (49, some (.n 2 [(13313,1,.n 3 [(13,1,.s),(2,10,.s)]),(2543,1,.s)])),
  (28, some (.n 2 [(124339,1,.n 2 [(53,1,.s),(23,1,.s)]),(28789,1,.n 2 [(2399,1,.s)])])),
  (59, some (.n 2 [(881,1,.s),(811,1,.s),(277,1,.s)])),
  (58, some (.n 2 [(93817457,1,.n 2 [(5863591,1,.n 3 [(127,1,.s),(19,1,.s),(5,1,.s)])])])),
  (56, some (.n 2 [(13361240353,1,.n 2 [(43103,1,.n 2 [(937,1,.s)]),(3229,1,.s)])])),
  (55, some (.n 2 [(1959283,1,.n 2 [(2791,1,.s)])])),
  (52, some (.n 2 [(875593,1,.n 2 [(12161,1,.n 3 [(19,1,.s),(5,1,.s),(2,7,.s)])]),(4523,1,.s)])),
  (52, some (.n 2 [(142270021,1,.n 2 [(1657,1,.s),(53,1,.s)])])),
  (11, some (.n 2 [(9591289,1,.n 2 [(1543,1,.s),(37,1,.s)])])),
  (62, some (.n 2 [(2107361,1,.n 2 [(13171,1,.n 2 [(439,1,.s)])]),(9631,1,.s)])),
  (58, some (.n 2 [(2853656887,1,.n 2 [(386989,1,.n 2 [(271,1,.s),(17,1,.s)])])])),
  (49, some (.n 2 [(1065958753,1,.n 2 [(139,1,.s),(127,1,.s),(37,1,.s)])])),
  (47, some (.n 2 [(10384681,1,.n 2 [(86539,1,.n 2 [(14423,1,.n 2 [(7211,1,.s)])])])])),
  (52, some (.n 3 [(1264853,1,.n 2 [(316213,1,.n 2 [(2027,1,.s)])]),(271,1,.s)])),
  (41, some (.n 2 [(8941783,1,.n 2 [(1490297,1,.n 2 [(1741,1,.s)])])])),
  (67, some (.n 2 [(16240751,1,.n 2 [(389,1,.s),(167,1,.s)])])),
  (65, some (.n 2 [(429581,1,.n 3 [(457,1,.s),(47,1,.s)]),(10247,1,.n 2 [(109,1,.s)])])),
  (5, some (.n 2 [(32213,1,.n 2 [(8053,1,.s)]),(19211,1,.n 3 [(113,1,.s),(17,1,.s)])])),
  (59, some (.n 2 [(555696329501,1,.n 2 [(1030021,1,.n 2 [(17167,1,.n 2 [(2861,1,.s)])])])])),
  (53, some (.n 2 [(1525217,1,.n 2 [(619,1,.s),(11,1,.s)]),(4789,1,.s)])),
  (56, some (.n 2 [(276879353,1,.n 2 [(1116449,1,.n 2 [(251,1,.s),(139,1,.s)])])])),
  (50, some (.n 2 [(2978267,1,.n 2 [(34631,1,.n 2 [(3463,1,.s)])])])),
  (52, some (.n 2 [(43827391,1,.n 2 [(486971,1,.n 2 [(233,1,.s),(19,1,.s)])])])),
  (86, some (.n 2 [(495041079401159,1,.n 2 [(24797873,1,.n 2 [(140897,1,.n 2 [(37,1,.s),(17,1,.s)])])])])),
  (43, some (.n 2 [(8475637,1,.n 2 [(54331,1,.n 2 [(1811,1,.s)])])])),
  (52, some (.n 2 [(367679191871,1,.n 2 [(1033,1,.s),(467,1,.s),(383,1,.s)])])),
  (58, some (.n 2 [(193541,1,.n 2 [(9677,1,.s)]),(1061,1,.s)])),
  (73, some (.n 2 [(112828671471667,1,.n 2 [(143547928081,1,.n 2 [(598116367,1,.n 2 [(11076229,1,.n 2 [(3457,1,.s)])])])])])),
  (43, some (.n 2 [(3695993813441,1,.n 2 [(11549980667,1,.n 2 [(824998619,1,.n 2 [(28411,1,.n 2 [(947,1,.s)]),(14519,1,.n 2 [(61,1,.s),(17,1,.s)])])])])])),
  (56, some (.n 2 [(225446293,1,.n 2 [(6262397,1,.n 2 [(359,1,.s),(89,1,.s)])])])),
  (43, some (.n 2 [(1533629,1,.n 2 [(821,1,.s),(467,1,.s)]),(19937,1,.n 2 [(89,1,.s),(7,1,.s)])])),
  (62, some (.n 2 [(3517,1,.s),(2347,1,.s)])),
  (16, some (.n 2 [(226267,1,.n 2 [(877,1,.s)]),(613,1,.s)])),
  (62, some (.n 2 [(241739,1,.n 2 [(557,1,.s)]),(15329,1,.n 2 [(479,1,.s)])])),
  (55, some (.n 2 [(2265314747,1,.n 2 [(722819,1,.n 2 [(361409,1,.n 2 [(5647,1,.s)])])])])),
  (56, some (.n 2 [(1300744013,1,.n 2 [(206993,1,.n 2 [(761,1,.s)])])])),
  (58, some (.n 2 [(76871,1,.n 2 [(7687,1,.s)]),(3089,1,.s)])),
  (31, some (.n 2 [(2396018281,1,.n 2 [(688511,1,.n 2 [(2221,1,.s)])])])),
  (55, some (.n 2 [(5346605923,1,.n 2 [(12251,1,.n 2 [(7,2,.s),(5,3,.s)]),(10391,1,.n 2 [(1039,1,.s)])])])),
  (23, some (.n 2 [(13917858641,1,.n 2 [(857011,1,.n 2 [(53,1,.s),(11,1,.s),(7,2,.s)])])])),
  (61, some (.n 2 [(939088351741,1,.n 2 [(203265877,1,.n 2 [(81047,1,.n 2 [(827,1,.s)])])])])),
  (37, some (.n 2 [(428731,1,.n 2 [(461,1,.s),(31,1,.s)]),(24169,1,.n 2 [(53,1,.s),(19,1,.s)])])),
  (47, some (.n 2 [(636640362679,1,.n 2 [(1192210417,1,.n 2 [(4021,1,.s),(71,1,.s)])])])),
  (10, some (.n 2 [(37856204327,1,.n 2 [(78539843,1,.n 2 [(39269921,1,.n 2 [(245437,1,.n 2 [(181,1,.s),(113,1,.s)])])])])])),
  (47, some (.n 2 [(6250042123439,1,.n 2 [(70229927,1,.n 2 [(2701151,1,.n 2 [(607,1,.s),(89,1,.s)])])])])),
  (14, some (.n 2 [(44323907,1,.n 2 [(2014723,1,.n 2 [(137,1,.s),(43,1,.s)])])])),
  (53, some (.n 2 [(137048063,1,.n 2 [(68524031,1,.n 2 [(2657,1,.s),(2579,1,.s)])])])),
  (56, some (.n 2 [(7847691707,1,.n 2 [(4187669,1,.n 2 [(1046917,1,.n 2 [(2237,1,.s)])])])])),
  (49, some (.n 2 [(47371896541,1,.n 2 [(3331357,1,.n 2 [(39659,1,.n 2 [(251,1,.s)])])])])),
  (49, some (.n 2 [(4096049821,1,.n 2 [(418819,1,.n 2 [(83,1,.s),(29,2,.s)])])])),
  (20, some (.n 2 [(13903047091,1,.n 2 [(7129,1,.s),(233,1,.s)])])),
  (1, some (.n 2 [(65047829383,1,.n 2 [(1213081,1,.n 2 [(919,1,.s),(11,1,.s)])])])),
  (49, some (.n 2 [(341695483,1,.n 2 [(158633,1,.n 2 [(251,1,.s),(79,1,.s)])])])),
  (62, some (.n 2 [(3348996817,1,.n 2 [(6342797,1,.n 2 [(1585699,1,.n 2 [(264283,1,.n 2 [(2591,1,.s)])])])])])),
  (43, some (.n 2 [(24656473,1,.n 2 [(342451,1,.n 2 [(761,1,.s)])])])),
  (32, some (.n 2 [(275218571,1,.n 2 [(2501987,1,.n 2 [(499,1,.s),(109,1,.s)])])])),
  (46, some (.n 2 [(3239834113,1,.n 2 [(78121,1,.n 3 [(31,1,.s),(7,1,.s),(5,1,.s)])])])),
  (56, some (.n 2 [(2861,1,.s),(1697,1,.s)])),
  (50, some (.n 2 [(11760376423,1,.n 2 [(953,1,.s),(401,1,.s)])])),
  (56, some (.n 2 [(456750241,1,.n 2 [(1231,1,.s),(773,1,.s)])])),
  (58, some (.n 2 [(8417787976043,1,.n 2 [(85726093,1,.n 2 [(7143841,1,.n 2 [(41,1,.s),(11,2,.s)])])])])),
  (25, some (.n 2 [(1141477,1,.n 2 [(127,1,.s),(107,1,.s)]),(4211,1,.s)])),
  (59, some (.n 2 [(2427727,1,.n 2 [(57803,1,.n 2 [(28901,1,.n 2 [(17,2,.s)])])]),(2861,1,.s)])),
  (49, some (.n 2 [(3245879667257,1,.n 2 [(405734958407,1,.n 2 [(2008588903,1,.n 2 [(546109,1,.n 2 [(2677,1,.s)])])])])])),
  (113, some (.n 2 [(1869496246489,1,.n 2 [(5991975149,1,.n 2 [(14543629,1,.n 2 [(461,1,.s),(239,1,.s)])])])])),
  (11, some (.n 2 [(10944831587,1,.n 2 [(34513,1,.n 2 [(719,1,.s)]),(12197,1,.n 2 [(3049,1,.s)])])])),
  (64, some (.n 2 [(7739362747,1,.n 2 [(429964597,1,.n 2 [(599,1,.s),(157,1,.s)])])])),
  (58, some (.n 2 [(2159351,1,.n 2 [(2273,1,.s)]),(10177,1,.n 2 [(53,1,.s),(3,1,.s)])])),
  (29, some (.n 2 [(2762147,1,.n 2 [(3847,1,.s)]),(6529,1,.s)])),
  (50, some (.n 2 [(36278953,1,.n 2 [(88919,1,.n 2 [(1933,1,.s)])])])),
  (110, some (.n 2 [(22018901258087,1,.n 2 [(21750629,1,.n 2 [(7757,1,.s)])])])),
  (41, some (.n 2 [(28611251,1,.n 2 [(487,1,.s),(47,1,.s)])])),
  (40, some (.n 2 [(238591,1,.n 2 [(241,1,.s),(11,1,.s)]),(5437,1,.s)])),
  (50, some (.n 2 [(4546742509,1,.n 2 [(1993,1,.s),(823,1,.s)])])),
  (65, some (.n 2 [(434112949,1,.n 2 [(179,1,.s),(101,1,.s),(29,1,.s)])])),
  (44, some (.n 2 [(306981853,1,.n 2 [(1504813,1,.n 2 [(1409,1,.s)])])])),
  (62, some (.n 2 [(11971,1,.n 2 [(19,1,.s),(7,1,.s)]),(977,1,.s)])),
  (32, some (.n 2 [(113178113,1,.n 2 [(13003,1,.n 2 [(197,1,.s)])])])),
  (50, some (.n 2 [(5216115193,1,.n 2 [(62869,1,.n 2 [(31,1,.s),(13,2,.s)]),(3457,1,.s)])])),
  (47, some (.n 2 [(112640687,1,.n 2 [(56320343,1,.n 2 [(2166167,1,.n 2 [(1083083,1,.n 2 [(541,1,.s),(13,1,.s)])])])])])),
  (64, some (.n 2 [(81470851841,1,.n 2 [(14737,1,.n 2 [(307,1,.s)]),(617,1,.s)])])),
  (79, some (.n 2 [(271938221,1,.n 2 [(468859,1,.n 2 [(6011,1,.s)])])])),
  (38, some (.n 2 [(58005397,1,.n 2 [(179029,1,.n 2 [(4973,1,.s)])])])),
  (67, some (.n 2 [(214033,1,.n 2 [(13,1,.s),(7,3,.s)]),(6653,1,.s)])),
  (59, some (.n 2 [(26799004109,1,.n 2 [(17961799,1,.n 2 [(80909,1,.n 2 [(179,1,.s),(113,1,.s)])])])])),
  (62, some (.n 2 [(366917,1,.n 2 [(269,1,.s),(31,1,.s)]),(15643,1,.n 2 [(79,1,.s),(11,1,.s)])])),
  (64, some (.n 2 [(23917513,1,.n 2 [(996563,1,.n 2 [(10169,1,.n 3 [(41,1,.s),(31,1,.s)])])])])),
  (77, some (.n 2 [(61057,1,.n 2 [(53,1,.s),(3,2,.s)]),(3967,1,.s)])),
  (52, some (.n 2 [(428683253,1,.n 2 [(3457123,1,.n 2 [(5099,1,.s)])])])),
  (50, some (.n 2 [(10858997,1,.n 2 [(2714749,1,.n 2 [(269,1,.s),(29,2,.s)])])])),
  (53, some (.n 2 [(3571427,1,.n 2 [(1785713,1,.n 2 [(479,1,.s),(233,1,.s)])]),(2699,1,.s)])),
  (61, some (.n 2 [(56773,1,.n 2 [(83,1,.s),(19,1,.s)]),(6673,1,.s)])),
  (55, some (.n 2 [(1557622859027,1,.n 2 [(18082877,1,.n 2 [(653,1,.s),(43,1,.s)])])])),
  (70, some (.n 2 [(2912953,1,.n 2 [(2477,1,.s)]),(36131,1,.n 2 [(3613,1,.s)])])),
  (35, some (.n 2 [(4222859,1,.n 2 [(49103,1,.n 2 [(24551,1,.n 2 [(491,1,.s)])])]),(50539,1,.n 2 [(8423,1,.s)])])),
  (41, some (.n 2 [(154747,1,.n 2 [(8597,1,.s)]),(1933,1,.s)])),
  (64, some (.n 2 [(1633724461,1,.n 2 [(9076247,1,.n 2 [(156487,1,.n 2 [(2371,1,.s)])])])])),
  (7, some (.n 2 [(333493,1,.n 2 [(27791,1,.n 2 [(397,1,.s)])]),(142369,1,.n 2 [(1483,1,.s)])]))
]

private def chunk5 : List (ℕ × Option PockCert) := [
  (61, some (.n 2 [(43071199,1,.n 2 [(3209,1,.s),(2237,1,.s)])])),
  (19, some (.n 2 [(6436619957,1,.n 2 [(23663,1,.n 2 [(11831,1,.n 2 [(13,2,.s)])]),(5231,1,.s)])])),
  (41, some (.n 2 [(43717,1,.n 2 [(3643,1,.s)]),(1033,1,.s)])),
  (23, some (.n 2 [(60098675357453,1,.n 2 [(311695721,1,.n 2 [(1113199,1,.n 2 [(185533,1,.n 2 [(15461,1,.n 2 [(773,1,.s)])])])])])])),
  (35, some (.n 2 [(116141452769099,1,.n 2 [(1350482008943,1,.n 2 [(10748651,1,.n 2 [(19543,1,.n 2 [(3257,1,.s)])])])])])),
  (47, some (.n 2 [(700801,1,.n 3 [(73,1,.s),(5,2,.s)]),(146933,1,.n 2 [(337,1,.s),(109,1,.s)])])),
  (71, some (.n 2 [(3959520319,1,.n 2 [(4177,1,.s),(4051,1,.s)])])),
  (47, some (.n 2 [(185903957,1,.n 2 [(8087,1,.s),(821,1,.s)])])),
  (52, some (.n 2 [(40306891,1,.n 2 [(571,1,.s),(181,1,.s)])])),
  (50, some (.n 2 [(77546515614299,1,.n 2 [(381750547,1,.n 2 [(6991,1,.s),(479,1,.s)])])])),
  (58, some (.n 2 [(46279,1,.n 2 [(857,1,.s)]),(1607,1,.s)])),
  (43, some (.n 2 [(9296908301413,1,.n 2 [(258247452817,1,.n 2 [(13711,1,.n 2 [(457,1,.s)]),(941,1,.s)])])])),
  (61, some (.n 2 [(2092960477,1,.n 2 [(58137791,1,.n 2 [(14869,1,.n 2 [(59,1,.s),(7,1,.s)])])])])),
  (53, some (.n 2 [(1079809,1,.n 5 [(37,1,.s),(19,1,.s),(3,1,.s)]),(21157,1,.n 2 [(43,1,.s),(41,1,.s)])])),
  (35, some (.n 2 [(2670086483,1,.n 2 [(6152273,1,.n 2 [(337,1,.s),(163,1,.s)])])])),
  (55, some (.n 2 [(96438211,1,.n 2 [(857,1,.s),(31,1,.s)])])),
  (2, some (.n 2 [(7994999,1,.n 2 [(21377,1,.n 2 [(167,1,.s)])]),(8389,1,.s)])),
  (58, some (.n 2 [(10301,1,.n 2 [(103,1,.s)]),(8287,1,.s)])),
  (55, some (.n 2 [(1033652357,1,.n 2 [(461,1,.s),(389,1,.s)])])),
  (58, some (.n 2 [(13476247,1,.n 2 [(4789,1,.s)])])),
  (62, some (.n 2 [(78975662211221,1,.n 2 [(106723867853,1,.n 2 [(22067,1,.n 2 [(59,1,.s),(17,1,.s)]),(3259,1,.s)])])])),
  (79, some (.n 2 [(783981343,1,.n 2 [(2339,1,.s),(2069,1,.s)])])),
  (58, some (.n 2 [(48952254971,1,.n 2 [(2691163,1,.n 2 [(487,1,.s),(307,1,.s)])])])),
  (56, some (.n 2 [(17842528741,1,.n 2 [(15651341,1,.n 2 [(19087,1,.n 2 [(3181,1,.s)])])])])),
  (46, some (.n 2 [(32995367,1,.n 2 [(16497683,1,.n 2 [(8248841,1,.n 2 [(206221,1,.n 2 [(491,1,.s)])])])])])),
  (40, some (.n 2 [(32719,1,.n 2 [(41,1,.s),(19,1,.s)]),(6361,1,.s)])),
  (40, some (.n 2 [(91573,1,.n 2 [(587,1,.s)]),(14533,1,.n 2 [(173,1,.s)])])),
  (70, some (.n 2 [(19255224647,1,.n 2 [(8713,1,.s),(3671,1,.s)])])),
  (67, some (.n 2 [(134337778799489,1,.n 2 [(95410354261,1,.n 2 [(7195351,1,.n 2 [(47969,1,.n 2 [(1499,1,.s)])])])])])),
  (44, some (.n 2 [(210577457141,1,.n 2 [(139339,1,.n 2 [(7741,1,.s)]),(97,1,.s)])])),
  (67, some (.n 2 [(653797,1,.n 2 [(127,1,.s),(13,1,.s)]),(4919,1,.s)])),
  (22, some (.n 2 [(13706650074241,1,.n 2 [(3319,1,.s),(2447,1,.s)])])),
  (58, some (.n 2 [(2403076681,1,.n 2 [(117109,1,.n 2 [(3253,1,.s)])])])),
  (53, some (.n 2 [(729018919,1,.n 2 [(1094623,1,.n 2 [(757,1,.s),(241,1,.s)])])])),
  (56, some (.n 2 [(55584409419277,1,.n 2 [(201392787751,1,.n 2 [(3487321,1,.n 2 [(3229,1,.s)])])])])),
  (61, some (.n 2 [(107747,1,.n 2 [(3169,1,.s)]),(7727,1,.s)])),
  (62, some (.n 2 [(50833,1,.n 2 [(353,1,.s)]),(11059,1,.n 2 [(97,1,.s),(19,1,.s)])])),
  (76, some (.n 2 [(6054673991,1,.n 2 [(605467399,1,.n 2 [(10223,1,.n 2 [(269,1,.s)]),(9871,1,.s)])])])),
  (64, some (.n 2 [(58653872819,1,.n 2 [(71704001,1,.n 2 [(8963,1,.s)])])])),
  (70, some (.n 2 [(75239,1,.n 2 [(37619,1,.n 2 [(2687,1,.s)])]),(659,1,.s)])),
  (53, some (.n 2 [(60911581,1,.n 2 [(6079,1,.s),(167,1,.s)])])),
  (48, some (.n 2 [(254094959,1,.n 2 [(238363,1,.n 2 [(39727,1,.n 2 [(2207,1,.s)])])])])),
  (44, some (.n 2 [(512984449,1,.n 2 [(983,1,.s),(151,1,.s)])])),
  (53, some (.n 2 [(29927,1,.n 2 [(1151,1,.s)]),(419,2,.s)])),
  (98, some (.n 2 [(2889298556440313,1,.n 2 [(21244842326767,1,.n 2 [(3540807054461,1,.n 2 [(13618488671,1,.n 2 [(1361848867,1,.n 2 [(112979,1,.n 2 [(56489,1,.n 2 [(307,1,.s)])])])])])])])])),
  (29, some (.n 2 [(367981166144833,1,.n 2 [(112739327863,1,.n 2 [(110879,1,.n 2 [(55439,1,.n 2 [(523,1,.s)])]),(563,1,.s)])])])),
  (26, some (.n 2 [(9861244811647,1,.n 2 [(1643540801941,1,.n 2 [(4321241,1,.n 2 [(61,1,.s),(23,1,.s),(11,1,.s)])])])])),
  (43, some (.n 2 [(3267525731,1,.n 2 [(46678939,1,.n 2 [(17327,1,.n 2 [(8663,1,.s)])])])])),
  (127, some (.n 2 [(9296690563247,1,.n 2 [(1049524787,1,.n 2 [(168247,1,.n 2 [(719,1,.s)])])]),(72519071381,1,.n 2 [(230117,1,.n 2 [(57529,1,.n 2 [(47,1,.s),(17,1,.s)])]),(2251,1,.s)])])),
  (68, some (.n 2 [(200083849709,1,.n 2 [(2632682233,1,.n 2 [(335459,1,.n 2 [(167729,1,.n 2 [(953,1,.s)])])])])])),
  (65, some (.n 2 [(13279785055717,1,.n 2 [(8449829,1,.n 2 [(7853,1,.s)])])])),
  (71, some (.n 2 [(15679,1,.n 2 [(67,1,.s),(13,1,.s)]),(1789,1,.s),(1051,1,.s)])),
  (61, some (.n 2 [(1301728711,1,.n 2 [(9679,1,.s),(4483,1,.s)])])),
  (68, some (.n 2 [(437719669,1,.n 2 [(36476639,1,.n 2 [(1658029,1,.n 2 [(593,1,.s),(233,1,.s)])])])])),
  (62, some (.n 2 [(11161,1,.n 2 [(31,1,.s),(5,1,.s)]),(10301,1,.n 2 [(103,1,.s)])])),
  (52, some (.n 2 [(364438301,1,.n 2 [(36083,1,.n 2 [(18041,1,.n 2 [(41,1,.s),(11,1,.s)])])])])),
  (68, some (.n 2 [(1979894561,1,.n 2 [(1767763,1,.n 2 [(109,1,.s),(53,1,.s)])])])),
  (43, some (.n 2 [(10075411,1,.n 2 [(111949,1,.n 2 [(491,1,.s)])]),(12743,1,.n 2 [(277,1,.s)])])),
  (23, some (.n 2 [(53770009,1,.n 2 [(3329,1,.s),(673,1,.s)]),(25933,1,.n 2 [(2161,1,.s)])])),
  (64, some (.n 2 [(1219877,1,.n 2 [(2293,1,.s)]),(142067,1,.n 2 [(283,1,.s),(251,1,.s)])])),
  (44, some (.n 2 [(30665129829731,1,.n 2 [(715357,1,.n 2 [(641,1,.s),(31,1,.s)]),(389699,1,.n 2 [(719,1,.s)])])])),
  (59, some (.n 2 [(486643,1,.n 2 [(367,1,.s),(17,1,.s)]),(16231,1,.n 2 [(541,1,.s)])])),
  (25, some (.n 2 [(999953,1,.n 2 [(62497,1,.n 7 [(31,1,.s),(7,1,.s),(3,2,.s)])]),(613,1,.s)])),
  (32, some (.n 2 [(314939289563,1,.n 2 [(932761,1,.n 2 [(2591,1,.s)])])])),
  (58, some (.n 2 [(4134499,1,.n 2 [(983,1,.s),(701,1,.s)]),(34183,1,.n 2 [(211,1,.s)])])),
  (106, some (.n 2 [(1856376451929863,1,.n 2 [(4038919921,1,.n 2 [(4027,1,.s),(199,1,.s)])])])),
  (68, some (.n 2 [(16819549,1,.n 2 [(1401629,1,.n 2 [(281,1,.s),(43,1,.s)])]),(1774921,1,.n 2 [(2113,1,.s)])])),
  (52, some (.n 2 [(3677765323,1,.n 2 [(169373,1,.n 3 [(263,1,.s),(23,1,.s)])])])),
  (52, some (.n 2 [(38190077437,1,.n 2 [(454643779,1,.n 2 [(75773963,1,.n 2 [(15173,1,.n 2 [(3793,1,.s)])])])])])),
  (29, some (.n 2 [(229537333,1,.n 3 [(709,1,.s),(23,2,.s)])])),
  (59, some (.n 2 [(3350911,1,.n 2 [(111697,1,.n 3 [(179,1,.s),(13,1,.s)])]),(22147,1,.n 2 [(3691,1,.s)])])),
  (28, some (.n 2 [(22484437,1,.n 2 [(11087,1,.n 2 [(241,1,.s)])]),(74297,1,.n 2 [(251,1,.s),(37,1,.s)])])),
  (67, some (.n 2 [(48368279903,1,.n 2 [(4025993,1,.n 2 [(503249,1,.n 2 [(443,1,.s),(71,1,.s)])])])])),
  (46, some (.n 2 [(32213,1,.n 2 [(8053,1,.s)]),(13297,1,.n 2 [(277,1,.s)])])),
  (59, some (.n 2 [(7504914797,1,.n 2 [(25701763,1,.n 2 [(91141,1,.n 2 [(31,1,.s),(7,2,.s)])])])])),
  (59, some (.n 2 [(13903,1,.n 2 [(331,1,.s)]),(3881,1,.s)])),
  (70, some (.n 2 [(28528702233329,1,.n 2 [(285979,1,.n 2 [(619,1,.s)]),(6829,1,.s)])])),
  (65, some (.n 2 [(2683529,1,.n 2 [(3769,1,.s)]),(145777,1,.n 2 [(3037,1,.s)])])),
  (52, some (.n 2 [(34796719007789,1,.n 2 [(8699179751947,1,.n 2 [(483287763997,1,.n 2 [(57616567,1,.n 2 [(1597,1,.s),(859,1,.s)])])])])])),
  (142, some (.n 2 [(165286167779,1,.n 2 [(1758363487,1,.n 2 [(26641871,1,.n 2 [(2664187,1,.n 2 [(277,1,.s),(229,1,.s)])])])]),(13499644693,1,.n 2 [(37019,1,.n 2 [(223,1,.s)]),(30389,1,.n 2 [(107,1,.s),(71,1,.s)])])])),
  (68, some (.n 2 [(101638462283,1,.n 2 [(52991899,1,.n 2 [(8831983,1,.n 2 [(3221,1,.s)])])])])),
  (67, some (.n 2 [(170491476877,1,.n 2 [(69988291,1,.n 2 [(3209,1,.s),(727,1,.s)])])])),
  (68, some (.n 2 [(38488624247,1,.n 2 [(598151,1,.n 2 [(1709,1,.s)])])])),
  (62, some (.n 2 [(128096667827,1,.n 2 [(261167,1,.n 2 [(1949,1,.s)]),(569,1,.s)])])),
  (68, some (.n 2 [(826406381,1,.n 2 [(2430607,1,.n 2 [(229,1,.s),(61,1,.s)])])])),
  (58, some (.n 2 [(1642909,1,.n 2 [(4721,1,.s)]),(6173,1,.s)])),
  (43, some (.n 2 [(341622691846549,1,.n 2 [(363671359,1,.n 2 [(477259,1,.n 2 [(4679,1,.s)])])])])),
  (59, some (.n 2 [(1207403,1,.n 2 [(86243,1,.n 2 [(107,1,.s),(31,1,.s)])]),(90071,1,.n 2 [(9007,1,.s)])])),
  (52, some (.n 2 [(105033109251197,1,.n 2 [(17778115987,1,.n 2 [(2963019331,1,.n 2 [(291349,1,.n 2 [(8093,1,.s)])])])])])),
  (38, some (.n 2 [(422069,1,.n 2 [(105517,1,.n 2 [(977,1,.s)])]),(18133,1,.n 2 [(1511,1,.s)])])),
  (92, some (.n 2 [(167880346141,1,.n 2 [(1904701,1,.n 2 [(907,1,.s),(7,1,.s)])])])),
  (68, some (.n 2 [(2703221009431,1,.n 2 [(4976383,1,.n 2 [(15649,1,.n 2 [(163,1,.s)])])])])),
  (59, some (.n 2 [(2494764889,1,.n 2 [(28723,1,.n 2 [(4787,1,.s)]),(47,1,.s)])])),
  (70, some (.n 2 [(4662703512377,1,.n 2 [(2438071,1,.n 2 [(449,1,.s),(181,1,.s)])])])),
  (29, some (.n 2 [(421670756899339,1,.n 2 [(103793477,1,.n 2 [(98663,1,.n 2 [(49331,1,.n 2 [(4933,1,.s)])])])])])),
  (71, some (.n 2 [(1557318125653,1,.n 2 [(69899,1,.n 2 [(34949,1,.n 2 [(8737,1,.s)])]),(907,1,.s)])])),
  (200, some (.n 2 [(82577461239902653,1,.n 2 [(1572271,1,.n 2 [(7487,1,.s)]),(980677,1,.n 2 [(27241,1,.n 2 [(227,1,.s)])])]),(727777,1,.n 2 [(19,2,.s),(7,1,.s)])])),
  (47, some (.n 2 [(14791468233023,1,.n 2 [(3406602541,1,.n 2 [(469229,1,.n 2 [(117307,1,.n 2 [(19,1,.s),(7,3,.s)])])])])])),
  (52, some (.n 2 [(79080947478619,1,.n 2 [(13180157913103,1,.n 2 [(27806240323,1,.n 2 [(139409,1,.n 2 [(8713,1,.s)]),(1583,1,.s)])])])])),
  (68, some (.n 2 [(12636727,1,.n 2 [(4027,1,.s)]),(361843,1,.n 2 [(4639,1,.s)])]))
]

private def chunk6 : List (ℕ × Option PockCert) := [
  (67, some (.n 2 [(13139573,1,.n 2 [(971,1,.s),(199,1,.s)]),(10080353,1,.n 2 [(315011,1,.n 2 [(109,1,.s),(17,2,.s)])])])),
  (56, some (.n 2 [(1674865601,1,.n 2 [(1046791,1,.n 2 [(3877,1,.s)])])])),
  (67, some (.n 2 [(2581441,1,.n 2 [(2689,1,.s)]),(853,1,.s)])),
  (44, some (.n 2 [(40856872614983,1,.n 2 [(12080683801,1,.n 2 [(6711491,1,.n 2 [(7541,1,.s)])])])])),
  (73, some (.n 2 [(587693,1,.n 2 [(151,1,.s),(139,1,.s)]),(2791,1,.s)])),
  (22, some (.n 2 [(1789252431537733,1,.n 2 [(3042946312139,1,.n 2 [(140191,1,.n 2 [(4673,1,.s)]),(96043,1,.n 2 [(16007,1,.n 2 [(151,1,.s)])])])])])),
  (64, some (.n 2 [(662055669090197,1,.n 2 [(47313983,1,.n 2 [(22769,1,.n 2 [(1423,1,.s)])])])])),
  (73, some (.n 2 [(1018247,1,.n 2 [(509123,1,.n 2 [(3067,1,.s)])]),(4721,1,.s)])),
  (64, some (.n 2 [(1186822478423,1,.n 2 [(115968583,1,.n 2 [(137,1,.s),(41,1,.s),(37,1,.s)])])])),
  (26, some (.n 2 [(93140231,1,.n 2 [(9314023,1,.n 2 [(1552337,1,.n 2 [(97021,1,.n 2 [(11,1,.s),(7,2,.s)])])])]),(286721,1,.n 11 [(7,1,.s),(5,1,.s),(2,13,.s)])])),
  (32, some (.n 2 [(11222078473,1,.n 2 [(4723097,1,.n 2 [(193,1,.s),(23,1,.s)])])])),
  (68, some (.n 2 [(32400803,1,.n 2 [(2621,1,.s),(883,1,.s)]),(1657,1,.s)])),
  (32, some (.n 2 [(215859869,1,.n 2 [(60703,1,.n 2 [(151,1,.s),(67,1,.s)])])])),
  (47, some (.n 2 [(4088873,1,.n 2 [(511109,1,.n 2 [(9829,1,.s)])]),(1981247,1,.n 2 [(18691,1,.n 2 [(89,1,.s),(7,1,.s)])])])),
  (61, some (.n 2 [(460806061,1,.n 2 [(1249,1,.s),(43,1,.s)])])),
  (79, some (.n 2 [(801467969,1,.n 2 [(1788991,1,.n 2 [(1217,1,.s),(7,2,.s)])])])),
  (23, some (.n 2 [(188231872817,1,.n 2 [(69612379,1,.n 2 [(1054733,1,.n 2 [(271,1,.s),(139,1,.s)])])])])),
  (41, some (.n 2 [(25054109,1,.n 2 [(6263527,1,.n 2 [(1043921,1,.n 2 [(13049,1,.n 2 [(233,1,.s)])])])]),(11537749,1,.n 2 [(2273,1,.s),(47,1,.s)])])),
  (70, some (.n 2 [(392327347,1,.n 2 [(208907,1,.n 2 [(1559,1,.s)])])])),
  (58, some (.n 2 [(368861246797,1,.n 2 [(4391205319,1,.n 2 [(81318617,1,.n 2 [(25997,1,.n 2 [(97,1,.s),(67,1,.s)])])])])])),
  (22, some (.n 2 [(2563044101,1,.n 2 [(65551,1,.n 2 [(23,1,.s),(19,1,.s)])])])),
  (70, some (.n 2 [(48759419129,1,.n 2 [(289559,1,.n 2 [(144779,1,.n 2 [(379,1,.s),(191,1,.s)])])])])),
  (97, some (.n 2 [(6356081,1,.n 2 [(79451,1,.n 3 [(227,1,.s),(7,1,.s)])]),(2666101,1,.n 2 [(8887,1,.s)])])),
  (70, some (.n 2 [(17382763,1,.n 2 [(761,1,.s),(47,1,.s)]),(242399,1,.n 2 [(9323,1,.s)])])),
  (59, some (.n 2 [(4708709,1,.n 2 [(3373,1,.s)]),(28517,1,.n 2 [(7129,1,.s)])])),
  (49, some (.n 2 [(279693301,1,.n 2 [(49069,1,.n 2 [(47,1,.s),(29,1,.s)])])])),
  (35, some (.n 2 [(3980601286661401,1,.n 2 [(6634335477769,1,.n 2 [(1481,1,.s),(103,1,.s),(67,1,.s)])])])),
  (61, some (.n 2 [(17024064587,1,.n 2 [(139541513,1,.n 2 [(1585699,1,.n 2 [(264283,1,.n 2 [(2591,1,.s)])])])])])),
  (65, some (.n 2 [(286366967867,1,.n 2 [(844297,1,.n 2 [(277,1,.s),(127,1,.s)])])])),
  (67, some (.n 2 [(321429617,1,.n 2 [(427433,1,.n 2 [(101,1,.s),(23,2,.s)])])])),
  (55, some (.n 2 [(8510803269119,1,.n 2 [(4255401634559,1,.n 2 [(11442143,1,.n 2 [(853,1,.s),(353,1,.s)])])])])),
  (37, some (.n 2 [(25528116149,1,.n 2 [(6382029037,1,.n 2 [(531835753,1,.n 2 [(6007,1,.s),(31,1,.s)])])])])),
  (53, some (.n 2 [(13676723,1,.n 2 [(37781,1,.n 2 [(1889,1,.s)])]),(36433,1,.n 2 [(23,1,.s),(11,1,.s)])])),
  (71, some (.n 2 [(5539122009067,1,.n 2 [(18587533,1,.n 2 [(1548961,1,.n 2 [(461,1,.s),(7,1,.s)])])])])),
  (62, some (.n 2 [(468781566731,1,.n 2 [(10929857,1,.n 2 [(787,1,.s),(31,1,.s)])])])),
  (55, some (.n 2 [(2700542209,1,.n 2 [(2273,1,.s),(17,1,.s),(13,1,.s)])])),
  (61, some (.n 2 [(554903456399,1,.n 2 [(277451728199,1,.n 2 [(34631,1,.n 2 [(3463,1,.s)]),(167,1,.s)])])])),
  (37, some (.n 2 [(54634822999,1,.n 2 [(2101501,1,.n 2 [(467,1,.s),(5,3,.s)])])])),
  (32, some (.n 2 [(943511,1,.n 2 [(94351,1,.n 2 [(37,1,.s),(17,1,.s)])]),(30841,1,.n 2 [(257,1,.s)])])),
  (53, some (.n 2 [(653421254569,1,.n 2 [(96911,1,.n 2 [(881,1,.s)]),(563,1,.s)])])),
  (67, some (.n 2 [(13285051981,1,.n 2 [(221417533,1,.n 2 [(878641,1,.n 2 [(523,1,.s),(7,1,.s)])])])])),
  (55, some (.n 2 [(750412361,1,.n 2 [(18760309,1,.n 2 [(223337,1,.n 2 [(27917,1,.n 2 [(997,1,.s)])])])])])),
  (58, some (.n 2 [(4518881,1,.n 2 [(463,1,.s),(61,1,.s)]),(719,1,.s)])),
  (67, some (.n 2 [(14378981387,1,.n 2 [(4914211,1,.n 2 [(3343,1,.s)])])])),
  (74, some (.n 2 [(94788149,1,.n 2 [(37201,1,.n 3 [(31,1,.s),(5,2,.s)])]),(3917,1,.s)])),
  (94, some (.n 2 [(179455780353522163,1,.n 2 [(1583088801439,1,.n 2 [(263848133573,1,.n 2 [(90703,1,.n 2 [(5039,1,.s)]),(15473,1,.n 2 [(967,1,.s)])])])])])),
  (62, some (.n 2 [(887663107,1,.n 2 [(4483147,1,.n 2 [(7703,1,.s)])])])),
  (71, some (.n 2 [(7817869,1,.n 2 [(217163,1,.n 2 [(9871,1,.s)])]),(400457,1,.n 2 [(7151,1,.s)])])),
  (55, some (.n 2 [(475270344190777,1,.n 2 [(5336381,1,.n 3 [(811,1,.s),(47,1,.s)]),(571,1,.s)])])),
  (73, some (.n 2 [(566713229143,1,.n 2 [(127189,1,.n 2 [(3533,1,.s)]),(1723,1,.s)])])),
  (52, some (.n 2 [(96801427,1,.n 2 [(227,1,.s),(149,1,.s)]),(69313,1,.n 2 [(19,2,.s)])])),
  (71, some (.n 2 [(593129099971,1,.n 2 [(1149943,1,.n 2 [(191657,1,.n 2 [(23957,1,.n 2 [(113,1,.s),(53,1,.s)])])])])])),
  (31, some (.n 2 [(480373,1,.n 2 [(40031,1,.n 2 [(4003,1,.s)])]),(409043,1,.n 2 [(204521,1,.n 2 [(5113,1,.s)])])])),
  (28, some (.n 2 [(37044323,1,.n 2 [(2646023,1,.n 2 [(2833,1,.s)])]),(9709621,1,.n 2 [(3947,1,.s)])])),
  (62, some (.n 2 [(2160824200433,1,.n 2 [(275053997,1,.n 2 [(4451,1,.s),(2207,1,.s)])])])),
  (46, some (.n 2 [(49275454786213,1,.n 2 [(110209289,1,.n 2 [(1968023,1,.n 2 [(8269,1,.s)])])])])),
  (88, some (.n 2 [(878419,1,.n 2 [(16267,1,.n 2 [(2711,1,.s)])]),(16963,1,.n 2 [(257,1,.s)])])),
  (34, some (.n 2 [(37221932979809849,1,.n 2 [(88129739,1,.n 2 [(454277,1,.n 2 [(337,2,.s)])]),(52794229,1,.n 2 [(41117,1,.n 2 [(541,1,.s)])])])])),
  (121, some (.n 2 [(5824582239253150939,1,.n 2 [(841291472759,1,.n 2 [(181234699,1,.n 2 [(30205783,1,.n 2 [(88321,1,.n 2 [(23,1,.s),(5,1,.s),(3,1,.s)])])])])])])),
  (58, some (.n 2 [(6177189817,1,.n 2 [(8389,1,.s),(487,1,.s)])])),
  (76, some (.n 2 [(27226212588623,1,.n 2 [(202343,1,.n 2 [(149,1,.s),(97,1,.s)]),(11351,1,.n 2 [(227,1,.s)])])])),
  (62, some (.n 2 [(2592871737037,1,.n 2 [(30867520679,1,.n 2 [(376433179,1,.n 2 [(3181,1,.s),(163,1,.s)])])])])),
  (73, some (.n 2 [(72102950693,1,.n 2 [(107599,1,.n 2 [(227,1,.s),(79,1,.s)]),(719,1,.s)])])),
  (65, some (.n 2 [(93128993,1,.n 2 [(197,1,.s),(79,1,.s)]),(521,1,.s)])),
  (25, some (.n 2 [(7632075963037,1,.n 2 [(90858047179,1,.n 2 [(334423,1,.n 2 [(563,1,.s),(11,1,.s)])])])])),
  (31, some (.n 2 [(9110340592846489,1,.n 2 [(120338791,1,.n 2 [(28051,1,.n 2 [(17,1,.s),(11,1,.s)])])])])),
  (62, some (.n 2 [(11161632649,1,.n 2 [(20220349,1,.n 2 [(31793,1,.n 2 [(1987,1,.s)])])])])),
  (25, some (.n 2 [(46244400168919,1,.n 2 [(172643,1,.n 2 [(2333,1,.s)]),(1777,1,.s)])])),
  (74, some (.n 2 [(1546393199107,1,.n 2 [(399151,1,.n 2 [(887,1,.s)]),(92243,1,.n 2 [(2713,1,.s)])])])),
  (46, some (.n 2 [(13958383,1,.n 2 [(16981,1,.n 2 [(283,1,.s)])]),(584917,1,.n 2 [(617,1,.s),(79,1,.s)])])),
  (13, some (.n 2 [(24166473375211207,1,.n 2 [(135948478163,1,.n 2 [(1877171,1,.n 2 [(6473,1,.s)])])])])),
  (73, some (.n 2 [(650129343289373,1,.n 2 [(1157711,1,.n 2 [(115771,1,.n 2 [(227,1,.s),(17,1,.s)])]),(82729,1,.n 2 [(383,1,.s)])])])),
  (59, some (.n 2 [(281438000560193,1,.n 2 [(628209822679,1,.n 2 [(24379,1,.n 2 [(239,1,.s)]),(23993,1,.n 2 [(2999,1,.s)])])])])),
  (53, some (.n 2 [(2392826875653121,1,.n 2 [(299007677,1,.n 2 [(6795629,1,.n 2 [(8369,1,.s)])])])])),
  (53, some (.n 2 [(17604400909,1,.n 2 [(351217,1,.n 3 [(271,1,.s),(3,4,.s)])])])),
  (76, some (.n 2 [(2410124999,1,.n 2 [(1205062499,1,.n 2 [(31712171,1,.n 2 [(19697,1,.n 2 [(1231,1,.s)])])])])])),
  (38, some (.n 2 [(485819,1,.n 2 [(541,1,.s),(449,1,.s)]),(823,1,.s)])),
  (69, some (.n 2 [(89171933,1,.n 2 [(37217,1,.n 2 [(1163,1,.s)])]),(313087,1,.n 2 [(52181,1,.n 2 [(2609,1,.s)])])])),
  (1, some (.n 2 [(4497323179,1,.n 2 [(749553863,1,.n 2 [(1555091,1,.n 2 [(155509,1,.n 2 [(12959,1,.n 2 [(31,1,.s),(19,1,.s)])])])])])])),
  (73, some (.n 2 [(73950931,1,.n 2 [(821677,1,.n 2 [(68473,1,.n 2 [(317,1,.s)])])]),(11443,1,.n 2 [(1907,1,.s)])])),
  (55, some (.n 2 [(9981334853538221,1,.n 2 [(387977,1,.n 2 [(48497,1,.n 2 [(433,1,.s)])]),(7283,1,.s)])])),
  (59, some (.n 2 [(280380817,1,.n 2 [(67141,1,.n 2 [(373,1,.s)])])])),
  (67, some (.n 2 [(1917615017777,1,.n 2 [(163567,1,.n 2 [(233,1,.s),(13,1,.s)]),(2341,1,.s)])])),
  (77, some (.n 2 [(829097057,1,.n 2 [(25909283,1,.n 2 [(19079,1,.n 2 [(9539,1,.s)])])])])),
  (50, some (.n 2 [(54662057627450321,1,.n 2 [(13762124521,1,.n 2 [(383,1,.s),(277,1,.s),(47,1,.s)])])])),
  (64, some (.n 2 [(1652848242449923,1,.n 2 [(13117843194047,1,.n 2 [(1074000589,1,.n 2 [(44683,1,.n 2 [(677,1,.s)])])])])])),
  (62, some (.n 2 [(128516409314317,1,.n 2 [(21283739,1,.n 2 [(7489,1,.s)])])])),
  (91, some (.n 2 [(522438102700214339,1,.n 2 [(453239,1,.n 3 [(167,1,.s),(59,1,.s)]),(67211,1,.n 2 [(47,1,.s),(13,1,.s)])])])),
  (50, some (.n 2 [(10468263411604301,1,.n 2 [(5509612321897,1,.n 2 [(341110223,1,.n 2 [(2441,1,.s),(653,1,.s)])])])])),
  (89, some (.n 2 [(2702197,1,.n 2 [(10723,1,.n 2 [(1787,1,.s)])]),(67021,1,.n 2 [(1117,1,.s)])])),
  (1, some (.n 2 [(290447,1,.n 2 [(11171,1,.n 2 [(1117,1,.s)])]),(3571,1,.s)])),
  (89, some (.n 2 [(5957825092570817,1,.n 2 [(93091017071419,1,.n 2 [(9229726063,1,.n 2 [(13577,1,.n 2 [(1697,1,.s)]),(12589,1,.n 2 [(1049,1,.s)])])])])])),
  (61, some (.n 2 [(81606786629,1,.n 2 [(228593,1,.n 2 [(157,1,.s),(13,1,.s)]),(2879,1,.s)])])),
  (70, some (.n 2 [(13130409768239,1,.n 2 [(544333379,1,.n 2 [(4461749,1,.n 2 [(151,1,.s),(89,1,.s)])])])])),
  (67, some (.n 2 [(6262107179749,1,.n 2 [(74548894997,1,.n 2 [(16091,1,.n 2 [(1609,1,.s)]),(1277,1,.s)])])])),
  (91, some (.n 2 [(2090329,1,.n 2 [(347,1,.s),(251,1,.s)]),(128147,1,.n 2 [(3769,1,.s)])])),
  (58, some (.n 2 [(1327426223,1,.n 2 [(1204561,1,.n 2 [(239,1,.s),(7,1,.s)])])])),
  (73, some (.n 2 [(561470593,1,.n 2 [(1462163,1,.n 2 [(56237,1,.n 2 [(827,1,.s)])])])])),
  (73, some (.n 2 [(65789,1,.n 2 [(16447,1,.n 2 [(2741,1,.s)])]),(20983,1,.n 2 [(269,1,.s)])])),
  (55, some (.n 2 [(288816593101,1,.n 2 [(570671,1,.n 2 [(383,1,.s),(149,1,.s)])])]))
]

private def chunk7 : List (ℕ × Option PockCert) := [
  (38, some (.n 2 [(3564193,1,.n 2 [(271,1,.s),(137,1,.s)]),(170557,1,.n 2 [(233,1,.s),(61,1,.s)])])),
  (47, some (.n 2 [(96239257696171,1,.n 2 [(75309887,1,.n 2 [(1093,1,.s),(733,1,.s)])])])),
  (76, some (.n 2 [(1342118419,1,.n 2 [(1171133,1,.n 2 [(2591,1,.s)])])])),
  (29, some (.n 2 [(371887000151759,1,.n 2 [(291905023667,1,.n 2 [(1191031,1,.n 2 [(37,2,.s)])])])])),
  (82, some (.n 2 [(1597344571,1,.n 2 [(45161,1,.n 2 [(1129,1,.s)])])])),
  (50, some (.n 2 [(71252791,1,.n 2 [(2441,1,.s),(139,1,.s)]),(12967,1,.n 2 [(2161,1,.s)])])),
  (68, some (.n 2 [(353929,1,.n 2 [(14747,1,.n 2 [(101,1,.s),(73,1,.s)])]),(28687,1,.n 2 [(683,1,.s)])])),
  (80, some (.n 2 [(26997204953,1,.n 2 [(200003,1,.n 2 [(9091,1,.s)])])])),
  (50, some (.n 2 [(10312681,1,.n 2 [(12277,1,.n 2 [(31,1,.s),(11,1,.s)])]),(233,2,.s)])),
  (52, some (.n 2 [(224267,1,.n 2 [(193,1,.s),(83,1,.s)]),(11681,1,.n 2 [(73,1,.s),(5,1,.s)])])),
  (55, some (.n 2 [(33909715163,1,.n 2 [(186709,1,.n 2 [(15559,1,.n 2 [(2593,1,.s)])])])])),
  (59, some (.n 2 [(42025391,1,.n 2 [(4603,1,.s),(83,1,.s)]),(113797,1,.n 2 [(109,1,.s),(29,1,.s)])])),
  (56, some (.n 2 [(437201,1,.n 2 [(1093,1,.s)]),(61261,1,.n 2 [(1021,1,.s)])])),
  (79, some (.n 2 [(27536669,1,.n 2 [(404951,1,.n 2 [(89,1,.s),(13,1,.s)])]),(212161,1,.n 2 [(17,1,.s),(13,1,.s),(5,1,.s)])])),
  (53, some (.n 2 [(6925788143674861,1,.n 2 [(11903661173,1,.n 2 [(5119,1,.s),(227,1,.s)])])])),
  (37, some (.n 2 [(94924118167139,1,.n 2 [(88919,1,.n 2 [(1933,1,.s)]),(563,1,.s)])])),
  (68, some (.n 2 [(113116247,1,.n 2 [(56558123,1,.n 2 [(11867,1,.n 2 [(349,1,.s)])])]),(87629,1,.n 2 [(1153,1,.s)])])),
  (55, some (.n 2 [(428119577,1,.n 2 [(31277,1,.n 2 [(1117,1,.s)])]),(38333,1,.n 2 [(37,2,.s)])])),
  (65, some (.n 2 [(22160218391,1,.n 2 [(5526239,1,.n 2 [(2763119,1,.n 2 [(1381559,1,.n 2 [(2549,1,.s)])])])])])),
  (65, some (.n 2 [(36352756565929603,1,.n 2 [(33390361,1,.n 2 [(719,1,.s),(43,1,.s)]),(20161483,1,.n 2 [(305477,1,.n 2 [(76369,1,.n 2 [(43,1,.s),(37,1,.s)])])])])])),
  (79, some (.n 2 [(838153,1,.n 2 [(1663,1,.s)]),(557371,1,.n 3 [(563,1,.s),(11,1,.s)])])),
  (79, some (.n 2 [(101988251269699,1,.n 2 [(16998041878283,1,.n 2 [(8499020939141,1,.n 2 [(424951046957,1,.n 2 [(1256107,1,.n 2 [(7219,1,.s)])])])])])])),
  (20, some (.n 2 [(268853548906001,1,.n 2 [(34144469,1,.n 2 [(1103,1,.s),(109,1,.s)])])])),
  (73, some (.n 2 [(22901029,1,.n 2 [(22993,1,.n 2 [(479,1,.s)])]),(329993,1,.n 2 [(167,1,.s),(19,1,.s)])])),
  (77, some (.n 2 [(12358915183,1,.n 2 [(686606399,1,.n 2 [(896353,1,.n 2 [(9337,1,.s)])])])])),
  (74, some (.n 2 [(868116957769703,1,.n 2 [(167365463,1,.n 2 [(7607521,1,.n 2 [(587,1,.s),(5,1,.s)])])])])),
  (80, some (.n 2 [(2984797841,1,.n 2 [(37309973,1,.n 2 [(190357,1,.n 2 [(547,1,.s)])])])])),
  (110, some (.n 2 [(4109437845238961593,1,.n 2 [(90926113,1,.n 2 [(15527,1,.n 2 [(1109,1,.s)])]),(635981,1,.n 2 [(31799,1,.n 2 [(1223,1,.s)])])])])),
  (43, some (.n 2 [(8989639,1,.n 2 [(30577,1,.n 2 [(13,1,.s),(7,2,.s)])]),(390739,1,.n 2 [(65123,1,.n 2 [(32561,1,.n 2 [(37,1,.s),(11,1,.s)])])])])),
  (74, some (.n 2 [(570319177243,1,.n 2 [(103171,1,.n 2 [(181,1,.s),(19,1,.s)]),(13751,1,.n 5 [(11,1,.s),(5,4,.s)])])])),
  (40, some (.n 2 [(4895671495669,1,.n 2 [(1111639,1,.n 2 [(16843,1,.n 2 [(401,1,.s)])]),(367001,1,.n 2 [(367,1,.s),(5,3,.s)])])])),
  (43, some (.n 2 [(15627472194827,1,.n 2 [(432007,1,.n 2 [(809,1,.s)]),(9719,1,.s)])])),
  (53, some (.n 2 [(16990726717005227,1,.n 2 [(292943564086297,1,.n 2 [(4547,1,.s),(3163,1,.s),(239,1,.s)])])])),
  (64, some (.n 2 [(356784961439,1,.n 2 [(178392480719,1,.n 2 [(117828587,1,.n 2 [(2561491,1,.n 2 [(179,1,.s),(53,1,.s)])])])])])),
  (38, some (.n 2 [(66821708791,1,.n 2 [(742463431,1,.n 2 [(24748781,1,.n 2 [(176777,1,.n 2 [(1163,1,.s)])])])])])),
  (67, some (.n 2 [(10041517,1,.n 2 [(853,1,.s),(109,1,.s)]),(6469,1,.s)])),
  (11, some (.n 2 [(11953077709421,1,.n 2 [(8187039527,1,.n 2 [(27473287,1,.n 2 [(97423,1,.n 2 [(1249,1,.s)])])])])])),
  (76, some (.n 2 [(1079427095399,1,.n 2 [(235307,1,.n 2 [(4057,1,.s)]),(134921,1,.n 2 [(3373,1,.s)])])])),
  (23, some (.n 2 [(140537190335211413,1,.n 2 [(9646261243,1,.n 2 [(3089,1,.s),(137,1,.s)])])])),
  (2, some (.n 2 [(158479948631,1,.n 2 [(299018771,1,.n 2 [(1601,1,.s),(983,1,.s)])])])),
  (58, some (.n 2 [(191513619887257,1,.n 2 [(1680297781,1,.n 2 [(4000709,1,.n 2 [(14087,1,.n 2 [(7043,1,.s)])])])])])),
  (82, some (.n 2 [(540281210221,1,.n 2 [(43201,1,.n 3 [(5,2,.s),(3,3,.s)]),(67,1,.s)])])),
  (44, some (.n 2 [(692799641341,1,.n 2 [(605393,1,.n 2 [(241,1,.s),(157,1,.s)]),(19073,1,.n 2 [(149,1,.s)])])])),
  (59, some (.n 2 [(2485306196843,1,.n 2 [(177521871203,1,.n 2 [(6827764277,1,.n 2 [(41632709,1,.n 2 [(3527,1,.s),(227,1,.s)])])])])])),
  (77, some (.n 2 [(76151027,1,.n 2 [(5439359,1,.n 2 [(143141,1,.n 2 [(421,1,.s)])])]),(452983,1,.n 2 [(4441,1,.s)])])),
  (82, some (.n 2 [(1017958536880561,1,.n 2 [(914239,1,.n 2 [(3907,1,.s)]),(140587,1,.n 2 [(23431,1,.n 2 [(71,1,.s),(11,1,.s)])])])])),
  (20, some (.n 2 [(341049373810891,1,.n 2 [(672561821,1,.n 2 [(282589,1,.n 2 [(23549,1,.n 2 [(29,2,.s)])])])])])),
  (88, some (.n 2 [(2620544299,1,.n 2 [(9241,1,.s),(313,1,.s)])])),
  (44, some (.n 2 [(755284446270857,1,.n 2 [(7084541,1,.n 2 [(5807,1,.s)]),(701383,1,.n 2 [(10627,1,.n 2 [(23,1,.s),(11,1,.s)])])])])),
  (71, some (.n 2 [(6366713124337,1,.n 2 [(132639856757,1,.n 2 [(103949731,1,.n 2 [(7549,1,.s),(17,1,.s)])])])])),
  (49, some (.n 2 [(29669863387,1,.n 2 [(4944977231,1,.n 2 [(21499901,1,.n 2 [(12647,1,.n 2 [(6323,1,.s)])])])])])),
  (76, some (.n 2 [(225167,1,.n 2 [(112583,1,.n 2 [(311,1,.s),(181,1,.s)])]),(2069,1,.s),(1549,1,.s)])),
  (20, some (.n 2 [(3158483945261087,1,.n 2 [(95251133,1,.n 2 [(1021,1,.s),(281,1,.s)])])])),
  (43, some (.n 2 [(510138323,1,.n 2 [(255069161,1,.n 2 [(5483,1,.s),(1163,1,.s)])]),(199819,1,.n 2 [(653,1,.s)])])),
  (80, some (.n 2 [(17338177,1,.n 2 [(971,1,.s),(31,1,.s)]),(765287,1,.n 2 [(382643,1,.n 2 [(14717,1,.n 2 [(283,1,.s)])])])])),
  (71, some (.n 2 [(26104561657,1,.n 2 [(1087690069,1,.n 2 [(30213613,1,.n 2 [(5869,1,.s)])])])])),
  (1, some (.n 2 [(2070504610067,1,.n 2 [(335033,1,.n 2 [(41879,1,.n 2 [(20939,1,.n 2 [(29,1,.s),(19,2,.s)])])]),(18503,1,.n 3 [(29,2,.s)])])])),
  (77, some (.n 2 [(415893319537,1,.n 2 [(8664444157,1,.n 2 [(67867,1,.n 2 [(11311,1,.n 2 [(29,1,.s),(13,1,.s)])]),(10639,1,.n 2 [(197,1,.s)])])])])),
  (55, some (.n 2 [(6794657,1,.n 2 [(199,1,.s),(97,1,.s)]),(5770279,1,.n 2 [(383,1,.s),(31,1,.s)])])),
  (79, some (.n 2 [(15473299609,1,.n 2 [(209257,1,.n 2 [(8719,1,.s)])])])),
  (59, some (.n 2 [(7754160046397,1,.n 2 [(1938540011599,1,.n 2 [(1804841,1,.n 2 [(45121,1,.n 2 [(47,1,.s),(5,1,.s)])])])])])),
  (73, some (.n 2 [(69119373099008317,1,.n 2 [(10918081,1,.n 2 [(223,1,.s),(17,1,.s)]),(3276773,1,.n 2 [(19051,1,.n 2 [(127,1,.s),(5,2,.s)])])])])),
  (67, some (.n 2 [(2060750357,1,.n 2 [(1098481,1,.n 2 [(199,1,.s),(23,1,.s)])])])),
  (68, some (.n 2 [(473418343,1,.n 2 [(26301019,1,.n 2 [(4383503,1,.n 2 [(46633,1,.n 2 [(67,1,.s),(29,1,.s)])])])]),(2986351,1,.n 2 [(463,1,.s),(43,1,.s)])])),
  (41, some (.n 2 [(45653986633477217,1,.n 2 [(262796857,1,.n 2 [(26513,1,.n 2 [(1657,1,.s)])])])])),
  (73, some (.n 2 [(48603444349,1,.n 2 [(109467217,1,.n 2 [(461,1,.s),(97,1,.s)])])])),
  (80, some (.n 2 [(18239642909743,1,.n 2 [(24317773,1,.n 2 [(239,1,.s),(139,1,.s)])])])),
  (76, some (.n 2 [(1228527533,1,.n 2 [(1223633,1,.n 2 [(2467,1,.s)])])])),
  (82, some (.n 2 [(568198888866611,1,.n 2 [(63467401,1,.n 2 [(761,1,.s),(139,1,.s)])])])),
  (89, some (.n 2 [(3046654090939,1,.n 2 [(38534999,1,.n 2 [(469939,1,.n 2 [(167,1,.s),(67,1,.s)])])])])),
  (14, some (.n 2 [(3181229092197579173,1,.n 2 [(4702536721,1,.n 2 [(9619,1,.s),(97,1,.s)])])])),
  (83, some (.n 2 [(34338134683873,1,.n 2 [(43089857,1,.n 2 [(401,1,.s),(73,1,.s)])])])),
  (68, some (.n 2 [(11908562527007,1,.n 2 [(5954281263503,1,.n 2 [(1421977,1,.n 2 [(331,1,.s),(179,1,.s)]),(13,1,.s)])])])),
  (73, some (.n 2 [(30067559,1,.n 2 [(190301,1,.n 2 [(173,1,.s),(11,1,.s)])]),(15857561,1,.n 2 [(97,1,.s),(67,1,.s)])])),
  (1, some (.n 2 [(746659,1,.n 2 [(419,1,.s),(11,1,.s)]),(14107,1,.n 2 [(2351,1,.s)])])),
  (38, some (.n 2 [(3346919607321779,1,.n 2 [(111388891,1,.n 2 [(119773,1,.n 2 [(1109,1,.s)])])])])),
  (29, some (.n 2 [(23886538259,1,.n 2 [(1085751739,1,.n 2 [(849571,1,.n 2 [(28319,1,.n 2 [(14159,1,.n 2 [(7079,1,.s)])])])])])])),
  (56, some (.n 2 [(20215529,1,.n 2 [(607,1,.s),(181,1,.s)]),(96293,1,.n 2 [(181,1,.s),(19,1,.s)])])),
  (82, some (.n 2 [(288431797,1,.n 2 [(1289,1,.s),(643,1,.s)]),(14149,1,.n 2 [(131,1,.s)])])),
  (56, some (.n 2 [(70336110638587,1,.n 2 [(9649,1,.s),(619,1,.s),(107,1,.s)])])),
  (77, some (.n 2 [(2039692727,1,.n 2 [(9901421,1,.n 2 [(495071,1,.n 2 [(1597,1,.s)])])])])),
  (64, some (.n 2 [(67033,1,.n 2 [(19,1,.s),(7,2,.s)]),(10733,1,.n 2 [(2683,1,.s)]),(269,1,.s)])),
  (83, some (.n 2 [(10156127698897,1,.n 2 [(300975809,1,.n 3 [(1861,1,.s),(19,2,.s)])])])),
  (65, some (.n 2 [(38337744048589,1,.n 2 [(354979111561,1,.n 2 [(10007,1,.n 2 [(5003,1,.s)]),(607,1,.s)])])])),
  (61, some (.n 2 [(660424149601,1,.n 2 [(275176729,1,.n 2 [(349,1,.s),(233,1,.s)])])])),
  (83, some (.n 2 [(46141,1,.n 2 [(769,1,.s)]),(4133,1,.s),(3061,1,.s)])),
  (65, some (.n 2 [(203603251,1,.n 2 [(271471,1,.n 2 [(9049,1,.s)])]),(1727029,1,.n 2 [(15991,1,.n 2 [(41,1,.s),(13,1,.s)])])])),
  (85, some (.n 2 [(75416750593,1,.n 2 [(49099447,1,.n 2 [(467,1,.s),(59,1,.s)])])])),
  (14, some (.n 2 [(27448855102049,1,.n 2 [(7390231,1,.n 2 [(1361,1,.s),(181,1,.s)])])])),
  (80, some (.n 2 [(91250733533,1,.n 2 [(252887,1,.n 2 [(126443,1,.n 2 [(331,1,.s),(191,1,.s)])]),(263,1,.s)])])),
  (34, some (.n 2 [(187131123070820869,1,.n 2 [(15594260255901739,1,.n 2 [(29876387,1,.n 2 [(145031,1,.n 2 [(14503,1,.n 2 [(2417,1,.s)])])]),(9721,1,.s)])])])),
  (86, some (.n 2 [(18402436573831,1,.n 2 [(204471517487,1,.n 2 [(664123,1,.n 2 [(383,1,.s),(17,2,.s)])])])])),
  (35, some (.n 2 [(320688620848829,1,.n 2 [(2764557076283,1,.n 2 [(105060313,1,.n 2 [(307,1,.s),(97,1,.s)])])])])),
  (53, some (.n 2 [(634280098274716711,1,.n 2 [(1604191399,1,.n 2 [(267365233,1,.n 2 [(5477,1,.s),(113,1,.s)])])])])),
  (82, some (.n 2 [(25636065493,1,.n 2 [(588361,1,.n 2 [(4903,1,.s)])])])),
  (64, some (.n 2 [(145991,1,.n 2 [(1123,1,.s)]),(53653,1,.n 2 [(263,1,.s)])])),
  (85, some (.n 2 [(930790571,1,.n 2 [(93079057,1,.n 2 [(277021,1,.n 2 [(19,1,.s),(5,1,.s),(3,6,.s)])])]),(1617311,1,.n 2 [(161731,1,.n 2 [(599,1,.s)])])])),
  (58, some (.n 2 [(23342923,1,.n 2 [(1296829,1,.n 2 [(163,1,.s),(17,1,.s)])]),(4794733,1,.n 2 [(133187,1,.n 2 [(66593,1,.n 2 [(2081,1,.s)])])])])),
  (77, some (.n 2 [(99169111,1,.n 2 [(641,1,.s),(191,1,.s)]),(1223953,1,.n 2 [(593,1,.s),(43,1,.s)])])),
  (71, some (.n 2 [(32060532421,1,.n 2 [(519283,1,.n 2 [(1697,1,.s)])])]))
]

private def chunk8 : List (ℕ × Option PockCert) := [
  (62, some (.n 2 [(8983056059,1,.n 2 [(4491528029,1,.n 2 [(4546081,1,.n 2 [(41,1,.s),(11,1,.s),(7,1,.s)])])])])),
  (85, some (.n 2 [(32269500267673111,1,.n 2 [(461322311,1,.n 2 [(7823,1,.s),(5897,1,.s)])])])),
  (107, some (.n 2 [(19826039204923710047,1,.n 2 [(16494208989121223,1,.n 2 [(114389010563,1,.n 2 [(57194505281,1,.n 2 [(797,1,.s),(37,1,.s),(29,1,.s)])])])])])),
  (52, some (.n 2 [(208521708774526031,1,.n 2 [(1098307391,1,.n 2 [(109830739,1,.n 2 [(8161,1,.s),(2243,1,.s)])])])])),
  (85, some (.n 2 [(6648124657,1,.n 2 [(18289,1,.n 2 [(127,1,.s),(3,2,.s)]),(7573,1,.s)])])),
  (77, some (.n 2 [(17642658258289,1,.n 2 [(110079479,1,.n 2 [(55039739,1,.n 2 [(72997,1,.n 2 [(79,1,.s),(11,1,.s)])])])])])),
  (8, some (.n 2 [(3987684726378823517,1,.n 2 [(1675174453,1,.n 2 [(186379,1,.n 2 [(31063,1,.n 2 [(167,1,.s),(31,1,.s)])])]),(19197253,1,.n 2 [(533257,1,.n 2 [(1307,1,.s)])])])])),
  (72, some (.n 2 [(164253069241,1,.n 2 [(359353,1,.n 2 [(31,1,.s),(23,1,.s)]),(293,1,.s)])])),
  (74, some (.n 2 [(3245826801541,1,.n 2 [(54097113359,1,.n 2 [(67789,1,.n 2 [(269,1,.s)]),(13759,1,.n 2 [(2293,1,.s)])])])])),
  (83, some (.n 2 [(19412539,1,.n 2 [(2293,1,.s),(83,1,.s)]),(316817,1,.n 2 [(19801,1,.n 2 [(11,1,.s),(5,2,.s)])])])),
  (70, some (.n 2 [(4732979,1,.n 2 [(2366489,1,.n 2 [(15569,1,.n 2 [(139,1,.s)])])]),(2551,1,.s)])),
  (79, some (.n 2 [(27615170131,1,.n 2 [(758867,1,.n 2 [(379433,1,.n 2 [(1103,1,.s)])])])])),
  (49, some (.n 2 [(16569597389332387,1,.n 2 [(1722769535177,1,.n 2 [(215346191897,1,.n 2 [(2777657,1,.n 2 [(257,1,.s),(193,1,.s)])])])])])),
  (64, some (.n 2 [(25679,1,.n 2 [(347,1,.s)]),(16189,1,.n 2 [(71,1,.s),(19,1,.s)]),(2927,1,.s)])),
  (422, none),
  (83, some (.n 2 [(4643,1,.s),(1721,1,.s),(941,1,.s)])),
  (70, some (.n 2 [(37822872877,1,.n 2 [(3151906073,1,.n 2 [(49853,1,.n 2 [(103,1,.s),(11,2,.s)]),(1129,1,.s)])])])),
  (65, some (.n 2 [(617579,1,.n 2 [(23753,1,.n 2 [(2969,1,.s)])]),(374333,1,.n 2 [(461,1,.s),(29,1,.s)])])),
  (71, some (.n 2 [(92447773433,1,.n 2 [(7541,1,.s),(1223,1,.s)])])),
  (88, some (.n 2 [(795592961587661,1,.n 2 [(39779648079383,1,.n 2 [(589974907,1,.n 2 [(1855267,1,.n 2 [(271,1,.s),(163,1,.s)])])])])])),
  (82, some (.n 2 [(931864966379,1,.n 2 [(5064979,1,.n 2 [(844163,1,.n 2 [(38371,1,.n 2 [(1279,1,.s)])])])])])),
  (13, some (.n 2 [(149358350418737,1,.n 2 [(7142231753,1,.n 2 [(3932947,1,.n 2 [(1447,1,.s),(151,1,.s)])])])])),
  (50, some (.n 2 [(6776005657,1,.n 2 [(64123,1,.n 2 [(10687,1,.n 2 [(137,1,.s)])]),(37,1,.s)])])),
  (86, some (.n 2 [(183067007050766957,1,.n 2 [(191604851,1,.n 2 [(3832097,1,.n 2 [(3863,1,.s)])]),(101513,1,.n 2 [(12689,1,.n 2 [(61,1,.s),(13,1,.s)])])])])),
  (59, some (.n 2 [(374110086289,1,.n 2 [(458468243,1,.n 2 [(229234121,1,.n 2 [(1217,1,.s),(277,1,.s)])])])])),
  (86, some (.n 2 [(256906531017296891,1,.n 2 [(20249137,1,.n 2 [(2467,1,.s),(19,1,.s)]),(176531,1,.n 2 [(139,1,.s),(127,1,.s)])])])),
  (43, some (.n 2 [(70607947,1,.n 2 [(37123,1,.n 2 [(269,1,.s)])]),(27731441,1,.n 2 [(31513,1,.n 2 [(101,1,.s),(13,1,.s)])])])),
  (110, some (.n 2 [(4167012490111,1,.n 2 [(15433379593,1,.n 2 [(27959021,1,.n 2 [(1397951,1,.n 2 [(383,1,.s),(73,1,.s)])])])])])),
  (74, some (.n 2 [(59838491,1,.n 2 [(5983849,1,.n 2 [(2131,1,.s),(13,1,.s)])]),(2944153,1,.n 2 [(397,1,.s),(103,1,.s)])])),
  (85, some (.n 2 [(205643063,1,.n 2 [(102821531,1,.n 2 [(50651,1,.n 2 [(1013,1,.s)])])]),(70228661,1,.n 2 [(152671,1,.n 2 [(727,1,.s)])])])),
  (74, some (.n 2 [(187216946617828969,1,.n 2 [(561588809,1,.n 2 [(5021,1,.s),(41,1,.s)])])])),
  (59, some (.n 2 [(28292686961622089,1,.n 2 [(144204397,1,.n 2 [(11369,1,.n 2 [(29,1,.s),(7,2,.s)]),(151,1,.s)]),(5039,1,.s)])])),
  (64, some (.n 2 [(13675644101407,1,.n 2 [(325610573843,1,.n 2 [(787751,1,.n 2 [(137,1,.s),(23,1,.s)])])])])),
  (64, some (.n 2 [(10425210079,1,.n 2 [(40407791,1,.n 2 [(4040779,1,.n 2 [(89,1,.s),(47,1,.s)])])])])),
  (56, some (.n 2 [(2585317348961,1,.n 2 [(9413,1,.s),(3049,1,.s)])])),
  (1, some (.n 2 [(335988573587,1,.n 2 [(536722961,1,.n 2 [(8293,1,.s),(809,1,.s)])])])),
  (41, some (.n 2 [(3631825231602279211,1,.n 2 [(96771255838057,1,.n 2 [(3807493541,1,.n 2 [(30223,1,.n 2 [(73,1,.s),(23,1,.s)]),(6299,1,.s)])])])])),
  (61, some (.n 2 [(51748752799,1,.n 2 [(4221631,1,.n 2 [(6701,1,.s)])])])),
  (4, some (.n 2 [(3177256028719,1,.n 2 [(1354329083,1,.n 2 [(35640239,1,.n 2 [(937901,1,.n 2 [(113,1,.s),(83,1,.s)])])])])])),
  (61, some (.n 2 [(4623486143,1,.n 2 [(210158461,1,.n 2 [(1167547,1,.n 2 [(194591,1,.n 2 [(61,1,.s),(29,1,.s)])])])])])),
  (73, some (.n 2 [(4516526017583118449,1,.n 2 [(23323380657601,1,.n 2 [(520853,1,.n 2 [(2207,1,.s)]),(491,1,.s)])])])),
  (83, some (.n 2 [(1013832317,1,.n 2 [(36208297,1,.n 2 [(787,1,.s),(71,1,.s)])]),(21227,1,.n 2 [(10613,1,.n 2 [(379,1,.s)])])])),
  (70, some (.n 2 [(894625873,1,.n 2 [(91813,1,.n 2 [(1093,1,.s)])]),(376577,1,.n 2 [(1471,1,.s)])])),
  (68, some (.n 2 [(1938991396738241801,1,.n 2 [(25991841779333,1,.n 2 [(1412461,1,.n 2 [(59,1,.s),(19,1,.s),(7,1,.s)]),(607,1,.s)])])])),
  (34, some (.n 2 [(222574697,1,.n 2 [(22861,1,.n 2 [(127,1,.s),(5,1,.s)])]),(24663469,1,.n 2 [(50129,1,.n 2 [(241,1,.s)])])])),
  (74, some (.n 2 [(24416179446097451,1,.n 2 [(122509,1,.n 2 [(83,1,.s),(41,1,.s)]),(106861,1,.n 2 [(137,1,.s),(13,1,.s)])])])),
  (53, some (.n 2 [(490949,1,.n 2 [(883,1,.s)]),(7219,1,.s),(2039,1,.s)])),
  (22, some (.n 2 [(3307870519848901,1,.n 2 [(1070039,1,.n 2 [(535019,1,.n 2 [(293,1,.s),(83,1,.s)])]),(617,1,.s)])])),
  (86, some (.n 2 [(16485287381,1,.n 2 [(8963,1,.s),(2243,1,.s)])])),
  (71, some (.n 2 [(556602371957,1,.n 2 [(3080393,1,.n 2 [(821,1,.s),(67,1,.s)])])])),
  (91, some (.n 2 [(8834748044640673,1,.n 2 [(89653961,1,.n 2 [(5507,1,.s),(37,1,.s)]),(13331,1,.n 2 [(43,1,.s),(31,1,.s)])])])),
  (74, some (.n 2 [(1532550662329,1,.n 2 [(7790201,1,.n 2 [(3541,1,.s)])])])),
  (41, some (.n 2 [(167451701,1,.n 2 [(7577,1,.s),(17,1,.s)]),(2633,1,.s)])),
  (61, some (.n 2 [(2745584029247,1,.n 2 [(38201,1,.n 2 [(191,1,.s),(5,2,.s)]),(17977,1,.n 2 [(107,1,.s),(7,1,.s)])])])),
  (38, some (.n 2 [(290484477305999,1,.n 2 [(1102416251,1,.n 2 [(379,1,.s),(179,1,.s)])])])),
  (73, some (.n 2 [(97786640359,1,.n 2 [(4219,1,.s),(101,1,.s)])])),
  (79, some (.n 2 [(10712651,1,.n 2 [(16481,1,.n 2 [(103,1,.s),(5,1,.s)])]),(9547,1,.s)])),
  (68, some (.n 2 [(2130883723,1,.n 2 [(10762039,1,.n 2 [(401,1,.s),(71,1,.s)])]),(6960787,1,.n 2 [(9749,1,.s)])])),
  (83, some (.n 2 [(1159493371,1,.n 2 [(461,1,.s),(59,1,.s),(29,1,.s)]),(4871,1,.s)])),
  (76, some (.n 2 [(819114481636463,1,.n 2 [(37232476438021,1,.n 2 [(1957543451,1,.n 2 [(39150869,1,.n 2 [(515143,1,.n 2 [(28619,1,.n 2 [(349,1,.s)])])])])])])])),
  (37, some (.n 2 [(59229935710279,1,.n 2 [(9871655951713,1,.n 2 [(102829749497,1,.n 2 [(3240161,1,.n 5 [(263,1,.s),(11,1,.s)])])])])])),
  (89, some (.n 2 [(254867815260407,1,.n 2 [(11899523,1,.n 2 [(8117,1,.s)]),(135559,1,.n 2 [(443,1,.s)])])])),
  (25, some (.n 2 [(451373125845746147,1,.n 2 [(4605848222915777,1,.n 2 [(71966378483059,1,.n 2 [(11994396413843,1,.n 2 [(902241343,1,.n 2 [(5569391,1,.n 2 [(556939,1,.n 2 [(30941,1,.n 2 [(17,1,.s),(13,1,.s)])])])])])])])])])),
  (46, some (.n 2 [(56462909,1,.n 2 [(8951,1,.s)]),(185699,1,.n 2 [(92849,1,.n 2 [(829,1,.s)])])])),
  (47, some (.n 2 [(2445986189,1,.n 2 [(15919,1,.n 2 [(379,1,.s)]),(359,1,.s)]),(8623,1,.s)])),
  (13, some (.n 2 [(7268217412410137,1,.n 2 [(25238869,1,.n 2 [(2103239,1,.n 2 [(1051619,1,.n 2 [(525809,1,.n 2 [(557,1,.s),(59,1,.s)])])])]),(23269,1,.n 2 [(277,1,.s)])])])),
  (124, some (.n 2 [(96824699,1,.n 2 [(3083,1,.s),(383,1,.s)]),(914363,1,.n 2 [(26893,1,.n 5 [(83,1,.s),(3,4,.s)])])])),
  (25, some (.n 2 [(2671656081217,1,.n 2 [(34171,1,.n 2 [(67,1,.s),(17,1,.s)]),(1301,1,.s)])])),
  (86, some (.n 2 [(367712702084078749,1,.n 2 [(98007481597,1,.n 2 [(355099571,1,.n 2 [(907,1,.s),(47,1,.s)])])])])),
  (49, some (.n 2 [(83211231197,1,.n 2 [(13859299,1,.n 2 [(769961,1,.n 2 [(19249,1,.n 2 [(401,1,.s)])])])])])),
  (46, some (.n 2 [(339203539117,1,.n 2 [(11881867,1,.n 2 [(503,1,.s),(127,1,.s)])])])),
  (76, some (.n 2 [(11040489791,1,.n 2 [(5282531,1,.n 2 [(48023,1,.n 2 [(1847,1,.s)])])])])),
  (76, some (.n 2 [(2201406157,1,.n 2 [(1422097,1,.n 2 [(53,1,.s),(43,1,.s)])]),(290761,1,.n 2 [(2423,1,.s)])])),
  (179, some (.n 2 [(1339381478457248981,1,.n 2 [(272290672067,1,.n 2 [(19449333719,1,.n 2 [(8263,1,.s),(647,1,.s)])])]),(2896035951481,1,.n 2 [(492523121,1,.n 2 [(6156539,1,.n 2 [(911,1,.s),(109,1,.s)])])])])),
  (58, some (.n 2 [(9922701663526279,1,.n 2 [(31320413,1,.n 2 [(7830103,1,.n 2 [(26633,1,.n 2 [(3329,1,.s)])])]),(39671,1,.n 2 [(3967,1,.s)])])])),
  (80, some (.n 2 [(3507261014267,1,.n 2 [(144414931,1,.n 2 [(359,1,.s),(53,1,.s)])])])),
  (86, some (.n 2 [(711579458412241,1,.n 2 [(1219909,1,.n 2 [(367,1,.s),(277,1,.s)]),(317,1,.s)])])),
  (92, some (.n 2 [(3301554753472453,1,.n 2 [(275129562789371,1,.n 2 [(78833685613,1,.n 2 [(181693,1,.n 2 [(103,1,.s),(7,2,.s)]),(173,1,.s)])])])])),
  (73, some (.n 2 [(22402549101859,1,.n 2 [(3733758183643,1,.n 2 [(622293030607,1,.n 2 [(346874599,1,.n 2 [(2251,1,.s),(1223,1,.s)])])])])])),
  (80, some (.n 2 [(9968184539311,1,.n 2 [(3406913,1,.n 2 [(53233,1,.n 2 [(1109,1,.s)])])])])),
  (104, some (.n 2 [(18384679,1,.n 2 [(26189,1,.n 2 [(6547,1,.s)])]),(257639,1,.n 2 [(128819,1,.n 2 [(2221,1,.s)])])])),
  (47, some (.n 2 [(1659887083871969,1,.n 2 [(5937559,1,.n 2 [(89963,1,.n 2 [(1451,1,.s)])]),(178289,1,.n 2 [(1013,1,.s)])])])),
  (92, some (.n 2 [(58631895799397,1,.n 2 [(106477223,1,.n 2 [(22859,1,.n 2 [(1039,1,.s)])])])])),
  (83, some (.n 2 [(23520101047400081,1,.n 2 [(4421227,1,.n 2 [(736871,1,.n 2 [(2377,1,.s)])]),(3499877,1,.n 2 [(46051,1,.n 2 [(307,1,.s)])])])])),
  (73, some (.n 2 [(7852305322805243,1,.n 2 [(23144435833,1,.n 2 [(137764499,1,.n 2 [(13829,1,.n 2 [(3457,1,.s)])])])])])),
  (161, some (.n 2 [(97907512797402301530519608407,1,.n 2 [(90386983006398515483,1,.n 2 [(261234054931787617,1,.n 2 [(17406580091,1,.n 2 [(13619,1,.n 2 [(619,1,.s)]),(5557,1,.s)])])])])])),
  (70, some (.n 2 [(7837710771452147,1,.n 2 [(173346989239,1,.n 2 [(84389,1,.n 2 [(73,1,.s),(17,2,.s)]),(821,1,.s)])])])),
  (88, some (.n 2 [(17823510649817,1,.n 2 [(1040606647,1,.n 2 [(173434441,1,.n 2 [(1445287,1,.n 2 [(240881,1,.n 2 [(3011,1,.s)])])])])])])),
  (109, some (.n 2 [(1619889224710756463,1,.n 2 [(4602426557,1,.n 2 [(5519,1,.s),(79,1,.s)])])])),
  (53, some (.n 2 [(29001281866153,1,.n 2 [(139309,1,.n 2 [(47,1,.s),(19,1,.s)]),(51941,1,.n 3 [(53,1,.s),(7,2,.s)])])])),
  (37, some (.n 2 [(360621103,1,.n 2 [(587,1,.s),(317,1,.s)]),(80505311,1,.n 2 [(58763,1,.n 2 [(2671,1,.s)])])])),
  (77, some (.n 2 [(8535719509,1,.n 2 [(197641,1,.n 2 [(61,1,.s),(5,1,.s),(3,4,.s)])])])),
  (94, some (.n 2 [(441991580573928037,1,.n 2 [(13946471682883,1,.n 2 [(175838713,1,.n 2 [(1046659,1,.n 2 [(174443,1,.n 2 [(87221,1,.n 5 [(89,1,.s),(7,2,.s)])])])])])])])),
  (23, some (.n 2 [(18248343889282151,1,.n 2 [(379846609,1,.n 2 [(29201,1,.n 2 [(73,1,.s),(5,2,.s)])])])])),
  (110, some (.n 2 [(34720486194859,1,.n 2 [(5769439381,1,.n 2 [(20507,1,.n 2 [(10253,1,.n 2 [(233,1,.s)])]),(521,1,.s)])])])),
  (70, some (.n 2 [(203986925503836271,1,.n 2 [(9745391329,1,.n 2 [(101514493,1,.n 2 [(811,1,.s),(61,1,.s)])])])])),
  (76, some (.n 2 [(24335463819437,1,.n 2 [(866057,1,.n 2 [(3733,1,.s)]),(13033,1,.n 2 [(181,1,.s)])])])),
  (67, some (.n 2 [(294128816480197,1,.n 2 [(3398133191,1,.n 2 [(339813319,1,.n 2 [(9533,1,.s),(457,1,.s)])])])])),
  (83, some (.n 2 [(17471885522629,1,.n 2 [(109712189,1,.n 2 [(101963,1,.n 2 [(7283,1,.s)])])])])),
  (82, some (.n 2 [(1299180984019,1,.n 2 [(816131,1,.n 2 [(131,1,.s),(89,1,.s)]),(265313,1,.n 2 [(8291,1,.s)])])]))
]

private def chunk9 : List (ℕ × Option PockCert) := [
  (68, some (.n 2 [(99612474373,1,.n 2 [(40499,1,.n 2 [(20249,1,.n 2 [(2531,1,.s)])]),(4019,1,.s)])])),
  (91, some (.n 2 [(22567776109106194919,1,.n 2 [(348400660367,1,.n 2 [(68743,1,.n 2 [(67,1,.s),(19,1,.s)]),(2153,1,.s)])])])),
  (71, some (.n 2 [(33398249,1,.n 2 [(5443,1,.s),(59,1,.s)]),(746429,1,.n 2 [(977,1,.s)])])),
  (62, some (.n 2 [(152564635940816329,1,.n 2 [(1002227,1,.n 2 [(1601,1,.s)]),(9929,1,.s)])])),
  (50, some (.n 2 [(66452428035352601681,1,.n 2 [(27014060634229,1,.n 2 [(118115941,1,.n 2 [(1968599,1,.n 2 [(984299,1,.n 2 [(421,1,.s),(167,1,.s)])])])])])])),
  (104, some (.n 2 [(37883335515303322039,1,.n 2 [(2790569,1,.n 2 [(1669,1,.s),(19,1,.s)]),(2245121,1,.n 2 [(877,1,.s),(5,1,.s)])])])),
  (95, some (.n 2 [(7972598281,1,.n 2 [(911,1,.s),(313,1,.s)]),(18028523,1,.n 2 [(50359,1,.n 2 [(109,1,.s),(11,1,.s)])])])),
  (58, some (.n 2 [(57148292643960019181,1,.n 2 [(17747916970173919,1,.n 2 [(1649741306021,1,.n 2 [(82487065301,1,.n 2 [(255457,1,.n 2 [(887,1,.s)]),(3229,1,.s)])])])])])),
  (85, some (.n 2 [(156774757418291,1,.n 2 [(25593497,1,.n 2 [(3199187,1,.n 2 [(30181,1,.n 2 [(503,1,.s)])])])])])),
  (95, some (.n 2 [(312708430676149649,1,.n 2 [(30667619,1,.n 2 [(494639,1,.n 2 [(10753,1,.n 11 [(7,1,.s),(3,1,.s),(2,9,.s)])])]),(2460593,1,.n 2 [(5303,1,.s)])])])),
  (1, some (.n 2 [(93717773,1,.n 2 [(24229,1,.n 2 [(673,1,.s)])]),(2142923,1,.n 2 [(15091,1,.n 2 [(503,1,.s)])])])),
  (62, some (.n 2 [(2513248447093,1,.n 2 [(157433,1,.n 2 [(1789,1,.s)]),(457,1,.s)])])),
  (77, some (.n 2 [(2440847063087,1,.n 2 [(287279,1,.n 2 [(601,1,.s)]),(4261,1,.s)])])),
  (76, some (.n 2 [(17975858321,1,.n 2 [(13759,1,.n 2 [(2293,1,.s)]),(2333,1,.s)])])),
  (340, none),
  (83, some (.n 2 [(1673444171809,1,.n 2 [(60139,1,.n 2 [(257,1,.s)]),(1823,1,.s)])])),
  (32, some (.n 2 [(2960411395586299979,1,.n 2 [(104165317,1,.n 2 [(2893481,1,.n 2 [(72337,1,.n 2 [(137,1,.s),(11,1,.s)])])]),(27274777,1,.n 2 [(1136449,1,.n 2 [(1973,1,.s)])])])])),
  (91, some (.n 2 [(1403344069500073,1,.n 2 [(741784789,1,.n 2 [(17359,1,.n 2 [(263,1,.s)]),(1187,1,.s)])])])),
  (80, some (.n 2 [(48303458989,1,.n 2 [(41497817,1,.n 2 [(305131,1,.n 2 [(1453,1,.s)])])])])),
  (79, some (.n 2 [(121589290139497931,1,.n 2 [(773813340161,1,.n 2 [(10795387,1,.n 2 [(503,1,.s),(73,1,.s)])])])])),
  (8, some (.n 2 [(10216447,1,.n 2 [(1702741,1,.n 2 [(59,1,.s),(37,1,.s)])]),(153407,1,.n 2 [(367,1,.s),(19,1,.s)])])),
  (76, some (.n 2 [(36383388905629,1,.n 2 [(1061773,1,.n 2 [(3847,1,.s)]),(951851,1,.n 2 [(19037,1,.n 2 [(4759,1,.s)])])])])),
  (97, some (.n 2 [(1598077177,1,.n 2 [(66586549,1,.n 2 [(792697,1,.n 2 [(33029,1,.n 2 [(359,1,.s)])])])]),(5801,1,.s)])),
  (74, some (.n 2 [(4774875222583,1,.n 2 [(9824846137,1,.n 2 [(8354461,1,.n 2 [(139241,1,.n 2 [(59,2,.s)])])])])])),
  (88, some (.n 2 [(6760841,1,.n 2 [(977,1,.s),(173,1,.s)]),(20411,1,.n 2 [(157,1,.s)])])),
  (85, some (.n 2 [(9600409084247,1,.n 2 [(30103,1,.n 2 [(173,1,.s),(29,1,.s)]),(2239,1,.s)])])),
  (82, some (.n 2 [(1018408342873813,1,.n 2 [(7715214718741,1,.n 2 [(519499,1,.n 2 [(31,1,.s),(19,1,.s),(7,2,.s)]),(82507,1,.n 2 [(13751,1,.n 5 [(11,1,.s),(5,4,.s)])])])])])),
  (49, some (.n 2 [(12387953914221885283,1,.n 2 [(688219661901215849,1,.n 2 [(164023348207,1,.n 2 [(15045253,1,.n 2 [(18713,1,.n 2 [(2339,1,.s)])])])])])])),
  (70, some (.n 2 [(4224106597,1,.n 2 [(111149,1,.n 2 [(751,1,.s)])]),(1279,1,.s)])),
  (20, some (.n 2 [(183916153,1,.n 2 [(3613,1,.s),(101,1,.s)]),(81416563,1,.n 2 [(139891,1,.n 2 [(4663,1,.s)])])])),
  (98, some (.n 2 [(1556673784333,1,.n 2 [(5640122407,1,.n 2 [(6961,1,.s),(1627,1,.s)])])])),
  (55, some (.n 2 [(1966713791944981,1,.n 2 [(5376649,1,.n 2 [(224027,1,.n 2 [(599,1,.s)])]),(157,1,.s)])])),
  (73, some (.n 2 [(2703887095170043,1,.n 2 [(5813131,1,.n 2 [(193771,1,.n 2 [(2153,1,.s)])]),(66089,1,.n 2 [(751,1,.s)])])])),
  (95, some (.n 2 [(3958673897,1,.n 2 [(1881499,1,.n 2 [(313583,1,.n 2 [(401,1,.s),(23,1,.s)])])]),(35141,1,.n 2 [(251,1,.s)])])),
  (84, some (.n 2 [(6014998988897,1,.n 2 [(3072539,1,.n 2 [(219467,1,.n 2 [(367,1,.s),(23,1,.s)])])])])),
  (89, some (.n 2 [(110240162321,1,.n 2 [(69677,1,.n 2 [(17419,1,.n 2 [(2903,1,.s)])]),(19777,1,.n 7 [(103,1,.s),(3,1,.s)])])])),
  (94, some (.n 2 [(7589560198482583961,1,.n 2 [(57098707481813,1,.n 2 [(90921508729,1,.n 2 [(47639,1,.n 2 [(23819,1,.n 2 [(11909,1,.n 2 [(229,1,.s)])])]),(283,1,.s)])])])])),
  (91, some (.n 2 [(6504743737,1,.n 2 [(66089,1,.n 2 [(751,1,.s)]),(1367,1,.s)]),(9051019,1,.n 2 [(2437,1,.s),(619,1,.s)])])),
  (70, some (.n 2 [(42623909566763893,1,.n 2 [(532772230973,1,.n 2 [(958223437,1,.n 2 [(79851953,1,.n 2 [(2237,1,.s),(97,1,.s)])])])])])),
  (80, some (.n 2 [(3359326858567302367,1,.n 2 [(2168099449,1,.n 2 [(90337477,1,.n 2 [(396217,1,.n 2 [(5503,1,.s)])])])])])),
  (83, some (.n 2 [(75622477577,1,.n 2 [(9452809697,1,.n 2 [(26854573,1,.n 2 [(21727,1,.n 2 [(71,1,.s),(17,1,.s)])])])])])),
  (18, some (.n 2 [(15851816089,1,.n 2 [(7957739,1,.n 2 [(2029,1,.s),(53,1,.s)])]),(7460503,1,.n 2 [(9349,1,.s)])])),
  (77, some (.n 2 [(23117759474505705551,1,.n 2 [(7925319074549,1,.n 2 [(385831,1,.n 2 [(1429,1,.s)]),(8573,1,.s)])])])),
  (29, some (.n 2 [(20346812669,1,.n 2 [(55897837,1,.n 2 [(8839,1,.s)])]),(47476241,1,.n 2 [(4987,1,.s),(17,1,.s)])])),
  (76, some (.n 2 [(63098891,1,.n 2 [(1093,1,.s),(251,1,.s)]),(96527,1,.n 2 [(167,1,.s),(17,2,.s)])])),
  (74, some (.n 2 [(12785240519,1,.n 2 [(136013197,1,.n 2 [(331,1,.s),(283,1,.s)])]),(8652769087,1,.n 2 [(57389,1,.n 2 [(14347,1,.n 2 [(797,1,.s)])]),(1933,1,.s)])])),
  (43, some (.n 2 [(17052159308399,1,.n 2 [(267679,1,.n 2 [(4957,1,.s)]),(11299,1,.n 2 [(269,1,.s)])])])),
  (88, some (.n 2 [(1975883780516977,1,.n 2 [(11952067,1,.n 2 [(284573,1,.n 2 [(71143,1,.n 2 [(167,1,.s),(71,1,.s)])])]),(1831,1,.s)])])),
  (71, some (.n 2 [(28747187057,1,.n 2 [(1959323,1,.n 2 [(4099,1,.s)])])])),
  (41, some (.n 2 [(19698639635089,1,.n 2 [(4861,1,.s),(1493,1,.s)])])),
  (74, some (.n 2 [(26589425443190317,1,.n 2 [(25601,1,.n 3 [(5,2,.s),(2,10,.s)]),(16339,1,.n 2 [(389,1,.s)])])])),
  (44, some (.n 2 [(51117347,1,.n 2 [(3651239,1,.n 2 [(5231,1,.s)])]),(3894041,1,.n 2 [(1453,1,.s),(67,1,.s)])])),
  (95, some (.n 2 [(8586876935113,1,.n 2 [(97729183,1,.n 2 [(49811,1,.n 2 [(293,1,.s)])])])])),
  (35, some (.n 2 [(1718769721823199307,1,.n 2 [(86470079,1,.n 2 [(43235039,1,.n 2 [(6529,1,.s),(43,1,.s)])]),(55511,1,.n 2 [(61,1,.s),(13,1,.s)])])])),
  (55, some (.n 2 [(535191391416901,1,.n 2 [(644129,1,.n 2 [(20129,1,.n 2 [(37,1,.s),(17,1,.s)])]),(2221,1,.s)])])),
  (83, some (.n 2 [(13336839592243,1,.n 2 [(53950307,1,.n 2 [(11069,1,.n 2 [(2767,1,.s)])])])])),
  (94, some (.n 2 [(2368579278139649413,1,.n 2 [(197381606511637451,1,.n 2 [(2028137,1,.n 2 [(1213,1,.s),(19,1,.s)]),(1455821,1,.n 2 [(877,1,.s),(83,1,.s)])])])])),
  (52, some (.n 2 [(302245447738705615811,1,.n 2 [(2023412719,1,.n 2 [(1979,1,.s),(239,1,.s)]),(473197,1,.n 2 [(839,1,.s)])])])),
  (104, some (.n 2 [(821991452201,1,.n 2 [(4109957261,1,.n 2 [(1747,1,.s),(151,1,.s)])])])),
  (56, some (.n 2 [(1451762029,1,.n 2 [(13537,1,.n 2 [(47,1,.s),(3,2,.s)]),(331,1,.s)]),(116384501,1,.n 2 [(12251,1,.n 2 [(7,2,.s),(5,3,.s)])])])),
  (74, some (.n 2 [(12627683977721,1,.n 2 [(2525557,1,.n 2 [(53,1,.s),(19,2,.s)]),(2551,1,.s)])])),
  (80, some (.n 2 [(8662301401842899,1,.n 2 [(19754807,1,.n 2 [(31159,1,.n 2 [(577,1,.s)])]),(156269,1,.n 2 [(5581,1,.s)])])])),
  (92, some (.n 2 [(9069811948408901,1,.n 2 [(188561578969,1,.n 2 [(13856671,1,.n 2 [(17107,1,.n 2 [(2851,1,.s)])])])])])),
  (37, some (.n 2 [(4757383,1,.n 2 [(2221,1,.s)]),(124171,1,.n 2 [(4139,1,.s)])])),
  (90, some (.n 2 [(19426978088338901,1,.n 2 [(11278733,1,.n 2 [(2819683,1,.n 2 [(3643,1,.s)])]),(7039,1,.s)])])),
  (59, some (.n 2 [(86708684793733,1,.n 2 [(41767189207,1,.n 2 [(6961198201,1,.n 2 [(22441,1,.n 2 [(17,1,.s),(11,1,.s)]),(47,1,.s)])])])])),
  (91, some (.n 2 [(3258636896491019,1,.n 2 [(175402997981,1,.n 2 [(178982651,1,.n 2 [(46489,1,.n 2 [(149,1,.s),(13,1,.s)])])])])])),
  (80, some (.n 2 [(2811415661,1,.n 2 [(19993,1,.n 2 [(17,1,.s),(7,2,.s)]),(89,1,.s)]),(7929637,1,.n 2 [(4621,1,.s)])])),
  (86, some (.n 2 [(6688011857,1,.n 2 [(6763,1,.s),(3253,1,.s)]),(313,1,.s)])),
  (82, some (.n 2 [(2045771580857,1,.n 2 [(483405383,1,.n 2 [(4463,1,.s),(1747,1,.s)])])])),
  (71, some (.n 2 [(262653768810809,1,.n 2 [(32831721101351,1,.n 2 [(67478617,1,.n 2 [(312401,1,.n 2 [(71,1,.s),(11,1,.s)])])])])])),
  (85, some (.n 2 [(4123932017,1,.n 2 [(22279,1,.n 2 [(79,1,.s),(47,1,.s)]),(503,1,.s)]),(855221,1,.n 2 [(701,1,.s),(61,1,.s)])])),
  (89, some (.n 2 [(25837539943,1,.n 2 [(280337,1,.n 2 [(2503,1,.s)])])])),
  (58, some (.n 2 [(13958061188990973937,1,.n 2 [(6263682163,1,.n 2 [(1043947027,1,.n 2 [(57997057,1,.n 2 [(157,1,.s),(37,1,.s),(13,1,.s)])])])])])),
  (92, some (.n 2 [(2718219198879629,1,.n 2 [(679554799719907,1,.n 2 [(18254303,1,.n 2 [(75431,1,.n 2 [(397,1,.s)])]),(1091,1,.s)])])])),
  (47, some (.n 2 [(21003850704656779,1,.n 2 [(9950687137,1,.n 2 [(885923,1,.n 2 [(442961,1,.n 2 [(113,1,.s),(7,2,.s)])])])])])),
  (67, some (.n 2 [(1892696711,1,.n 2 [(1736419,1,.n 2 [(1153,1,.s),(251,1,.s)])]),(69044957,1,.n 2 [(1015367,1,.n 2 [(46153,1,.n 2 [(641,1,.s)])])])])),
  (289, none),
  (73, some (.n 2 [(205135734409,1,.n 2 [(70639027,1,.n 2 [(10891,1,.n 2 [(11,2,.s)])])])])),
  (85, some (.n 2 [(23061910579,1,.n 2 [(549093109,1,.n 2 [(162839,1,.n 2 [(6263,1,.s)])])])])),
  (124, some (.n 2 [(14611153127,1,.n 2 [(160481,1,.n 2 [(59,1,.s),(17,1,.s)])]),(2837,1,.s)])),
  (92, some (.n 2 [(3585638771606351477,1,.n 2 [(896409692901587869,1,.n 2 [(570235173601519,1,.n 2 [(328297583,1,.n 2 [(1913,1,.s),(1619,1,.s)])])])])])),
  (91, some (.n 2 [(136006121840503,1,.n 2 [(22667686973417,1,.n 2 [(2748264667,1,.n 2 [(9347839,1,.n 2 [(1557973,1,.n 2 [(3329,1,.s)])])])])])])),
  (79, some (.n 2 [(349446571651794703,1,.n 2 [(21936157,1,.n 2 [(166183,1,.n 2 [(27697,1,.n 2 [(577,1,.s)])])]),(1778317,1,.n 2 [(148193,1,.n 2 [(421,1,.s)])])])])),
  (91, some (.n 2 [(74357233735921393,1,.n 2 [(5890148426483,1,.n 2 [(1239247,1,.n 3 [(433,1,.s),(53,1,.s)]),(21031,1,.n 2 [(701,1,.s)])])])])),
  (65, some (.n 2 [(3000469,1,.n 2 [(4099,1,.s)]),(2106199,1,.n 2 [(6883,1,.s)])])),
  (64, some (.n 2 [(8069076139,1,.n 2 [(3853427,1,.n 2 [(46993,1,.n 2 [(89,1,.s),(11,1,.s)])])]),(231481,1,.n 2 [(643,1,.s)])])),
  (97, some (.n 2 [(183825079,1,.n 2 [(30637513,1,.n 2 [(425521,1,.n 2 [(197,1,.s),(5,1,.s)])])]),(20947,1,.n 2 [(3491,1,.s)])])),
  (58, some (.n 2 [(119900630653,1,.n 2 [(51461,1,.n 2 [(83,1,.s),(31,1,.s)]),(929,1,.s)])])),
  (16, some (.n 2 [(4366168883,1,.n 2 [(176041,1,.n 2 [(163,1,.s),(5,1,.s)])]),(104060611,1,.n 2 [(1156229,1,.n 2 [(1597,1,.s)])])])),
  (83, some (.n 2 [(6356907751,1,.n 2 [(6007,1,.s),(83,1,.s)]),(134753,1,.n 2 [(4211,1,.s)])])),
  (85, some (.n 2 [(77879216114184455759,1,.n 2 [(66352333591,1,.n 2 [(112919,1,.n 2 [(101,1,.s),(43,1,.s)]),(6529,1,.s)])])])),
  (67, some (.n 2 [(35351853527,1,.n 2 [(1606902433,1,.n 2 [(389269,1,.n 2 [(983,1,.s)])])])])),
  (100, some (.n 2 [(158101375193491,1,.n 2 [(3594673,1,.n 2 [(157,1,.s),(53,1,.s)]),(31193,1,.n 2 [(557,1,.s)])])])),
  (79, some (.n 2 [(565867287304883,1,.n 2 [(282933643652441,1,.n 2 [(7481,1,.s),(4621,1,.s)])])])),
  (80, some (.n 2 [(14082224690419,1,.n 2 [(80932325807,1,.n 2 [(3368531,1,.n 2 [(271,1,.s),(113,1,.s)])])])])),
  (83, some (.n 2 [(17362324268117658209,1,.n 2 [(820836056548679,1,.n 2 [(1583629,1,.n 2 [(131969,1,.n 2 [(1031,1,.s)])]),(5867,1,.s)])])])),
  (44, some (.n 2 [(100947378566265601319,1,.n 2 [(1802597,1,.n 2 [(450649,1,.n 2 [(569,1,.s),(11,1,.s)])]),(479903,1,.n 2 [(173,1,.s),(73,1,.s)])])])),
  (89, some (.n 2 [(1570343083,1,.n 2 [(4013,1,.s),(11,3,.s)]),(237011,1,.n 2 [(173,1,.s),(137,1,.s)])]))
]
private def allChunks : List (ℕ × List (ℕ × Option PockCert)) := [(2, chunk0), (102, chunk1), (202, chunk2), (302, chunk3), (402, chunk4), (502, chunk5), (602, chunk6), (702, chunk7), (802, chunk8), (902, chunk9)]

private def qValComp : ℕ :=
  runQBlocks (pow2 (450 * 1001)) (pow2 450) (pow2 (450 * 100)) 10 (pow2 450) 1

private def checkAll : Bool :=
  allChunks.all (fun (start, xs) => checkChunk qValComp start xs)

set_option maxHeartbeats 16000000 in
set_option maxRecDepth 30000 in
private theorem checkAll_ok : checkAll = true := by
  have h0 : checkChunk qValComp 2 chunk0 = true := by decide +kernel
  have h1 : checkChunk qValComp 102 chunk1 = true := by decide +kernel
  have h2 : checkChunk qValComp 202 chunk2 = true := by decide +kernel
  have h3 : checkChunk qValComp 302 chunk3 = true := by decide +kernel
  have h4 : checkChunk qValComp 402 chunk4 = true := by decide +kernel
  have h5 : checkChunk qValComp 502 chunk5 = true := by decide +kernel
  have h6 : checkChunk qValComp 602 chunk6 = true := by decide +kernel
  have h7 : checkChunk qValComp 702 chunk7 = true := by decide +kernel
  have h8 : checkChunk qValComp 802 chunk8 = true := by decide +kernel
  have h9 : checkChunk qValComp 902 chunk9 = true := by decide +kernel
  simp [checkAll, allChunks, h0, h1, h2, h3, h4, h5, h6, h7, h8, h9]


private lemma mem_allChunks_cover (n : ℕ) (hn1 : 1 < n) (hn2 : n ≤ 1000) :
    ∃ p ∈ allChunks, p.1 ≤ n ∧ n < p.1 + p.2.length := by
  by_cases h0 : n < 102
  · exact ⟨(2, chunk0), by simp [allChunks], by omega, by dsimp only; have : chunk0.length = 100 := rfl; omega⟩
  by_cases h1 : n < 202
  · exact ⟨(102, chunk1), by simp [allChunks], by omega, by dsimp only; have : chunk1.length = 100 := rfl; omega⟩
  by_cases h2 : n < 302
  · exact ⟨(202, chunk2), by simp [allChunks], by omega, by dsimp only; have : chunk2.length = 100 := rfl; omega⟩
  by_cases h3 : n < 402
  · exact ⟨(302, chunk3), by simp [allChunks], by omega, by dsimp only; have : chunk3.length = 100 := rfl; omega⟩
  by_cases h4 : n < 502
  · exact ⟨(402, chunk4), by simp [allChunks], by omega, by dsimp only; have : chunk4.length = 100 := rfl; omega⟩
  by_cases h5 : n < 602
  · exact ⟨(502, chunk5), by simp [allChunks], by omega, by dsimp only; have : chunk5.length = 100 := rfl; omega⟩
  by_cases h6 : n < 702
  · exact ⟨(602, chunk6), by simp [allChunks], by omega, by dsimp only; have : chunk6.length = 100 := rfl; omega⟩
  by_cases h7 : n < 802
  · exact ⟨(702, chunk7), by simp [allChunks], by omega, by dsimp only; have : chunk7.length = 100 := rfl; omega⟩
  by_cases h8 : n < 902
  · exact ⟨(802, chunk8), by simp [allChunks], by omega, by dsimp only; have : chunk8.length = 100 := rfl; omega⟩
  · exact ⟨(902, chunk9), by simp [allChunks], by omega, by dsimp only; have : chunk9.length = 99 := rfl; omega⟩

end A233359


theorem OMA.solution : OMA.R_oeis_a233359_R1.H1 := by
  have hok := A233359.checkAll_ok
  unfold A233359.checkAll at hok
  simp only [List.all_eq_true] at hok
  have hQ0 := A233359.packed_init 450 1001 (by decide) (by decide)
    (fun n => (A233359.qSet 0 n).card) A233359.qSet_zero
  have hQ := A233359.runQBlocks_sound
    (A233359.pow2 (450 * 1001)) (A233359.pow2 450)
    (A233359.pow2 (450 * 100))
    (A233359.pow2_eq _ (by decide))
    (A233359.pow2_eq _ (by decide))
    (A233359.pow2_eq _ (by decide))
    10 0 (A233359.pow2 450) 1
    (A233359.pow2_eq _ (by decide)) hQ0
  intro n hn1 hn1000
  obtain ⟨⟨start, xs⟩, hmem, hlo, hhi⟩ := A233359.mem_allChunks_cover n hn1 hn1000
  exact A233359.checkChunk_sound A233359.qValComp hQ start xs (hok _ hmem) n hlo hhi
