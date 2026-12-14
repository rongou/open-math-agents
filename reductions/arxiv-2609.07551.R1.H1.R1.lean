import OMAReductions.R_arxiv_2609_07551_R1
import Mathlib

/-
JD Jones proved Euclidean midpoint rigidity. Source commit 4929a3c843e8b8c2905581575d9d5644694e0c79.
The catalog tensor/closed-endpoint interface was added in the W100 research branch.
MIT License

Copyright (c) 2026 JD Jones

Permission is hereby granted, free of charge, to any person obtaining a copy
of this software and associated documentation files (the "Software"), to deal
in the Software without restriction, including without limitation the rights
to use, copy, modify, merge, publish, distribute, sublicense, and/or sell
copies of the Software, and to permit persons to whom the Software is
furnished to do so, subject to the following conditions:

The above copyright notice and this permission notice shall be included in all
copies or substantial portions of the Software.

THE SOFTWARE IS PROVIDED "AS IS", WITHOUT WARRANTY OF ANY KIND, EXPRESS OR
IMPLIED, INCLUDING BUT NOT LIMITED TO THE WARRANTIES OF MERCHANTABILITY,
FITNESS FOR A PARTICULAR PURPOSE AND NONINFRINGEMENT. IN NO EVENT SHALL THE
AUTHORS OR COPYRIGHT HOLDERS BE LIABLE FOR ANY CLAIM, DAMAGES OR OTHER
LIABILITY, WHETHER IN AN ACTION OF CONTRACT, TORT OR OTHERWISE, ARISING FROM,
OUT OF OR IN CONNECTION WITH THE SOFTWARE OR THE USE OR OTHER DEALINGS IN THE
SOFTWARE.
-/

noncomputable section
open Set Metric
open scoped ContDiff InnerProductSpace
open OMA.S_arxiv_2609_07551
namespace OMA.R_arxiv_2609_07551_R1_H1_R1

/-- The complementary midpoint condition forces the quartic and sixth-order
spatial jet identities at every point and in every direction. -/
def H1 : Prop :=
  ∀ (d : ℕ) (Ω : Set (Space d)) (B : Space d → ConnectionTensor d),
    IsOpen Ω → ContDiffOn ℝ ∞ B Ω → (∀ q ∈ Ω, CubicSymmetric (B q)) →
    MidpointInvariant Ω B →
    (∀ p ∈ Ω, ∀ h : Space d, 2 • B p h ((fderiv ℝ B p h) h h) + 5 • (fderiv ℝ B p (B p h h)) h h - 4 • (fderiv ℝ B p h) h (B p h h) = 0) ∧
    (∀ p ∈ Ω, ∀ h : Space d,
      let node (s : List (Space d)) (v w : Space d) :=
        ((Fintype.card (Equiv.Perm (Fin s.length)) : ℝ)⁻¹ •
          ∑ π : Equiv.Perm (Fin s.length), iteratedFDeriv ℝ s.length B p (s.get ∘ π)) v w
      let K := node []
      let J := fun p ↦ node [p]
      let H := fun p q ↦ node [p,q]
      let T3 := fun p q r ↦ node [p,q,r]
      let A : List (ℚ × Space d) :=
        let k := K h h
        let l := K h k
        let m := K h l
        let n := K k k
        let L := K h
        let U := J h k h
        let V := J k h h
        let T := J h h h
        [    (-12,L (L (L T))), (16,L (L U)), (-26,L (L V)),
          (2,L (K k T)), (4,L (J h l h)), (12,L (J h k k)),
          (-18,L (J k k h)), (-6,L (J l h h)),
          (12,K k (L T)), (-16,K k U), (26,K k V), (-12,K l T),
          (24,J h m h), (-8,J h n h), (-4,J h l k),
          (-32,J k l h), (9,J k k k), (12,J l k h),
          (-22,J m h h), (14,J n h h)]
      let D : List (ℚ × Space d) :=
        let k := K h h
        let U := J h h h
        let V := H h h h h
        let W := T3 h h h h h
        [    (1/90,K h W), (-1/45,J h h V), (7/180,J V h h),
          (-1/180,H h h h U), (1/60,H h U h h),
          (-1/45,T3 h h h h k), (1/40,T3 h h k h h)]
      ((1 / 180 : ℚ) : ℝ) • (A.map (fun q ↦ (q.1 : ℝ) • q.2)).sum +
        (D.map (fun q ↦ (q.1 : ℝ) • q.2)).sum = 0)

/-- The quartic and sixth-order jet identities force the symmetric cubic tensor
to vanish throughout the domain or have positive constant spherical amplitude. -/
def H2 : Prop :=
  ∀ (d : ℕ) (Ω : Set (Space d)) (B : Space d → ConnectionTensor d),
    IsOpen Ω → IsConnected Ω → ContDiffOn ℝ ∞ B Ω → (∀ q ∈ Ω, CubicSymmetric (B q)) →
    (∀ p ∈ Ω, ∀ h : Space d, 2 • B p h ((fderiv ℝ B p h) h h) + 5 • (fderiv ℝ B p (B p h h)) h h - 4 • (fderiv ℝ B p h) h (B p h h) = 0) →
    (∀ p ∈ Ω, ∀ h : Space d,
      let node (s : List (Space d)) (v w : Space d) :=
        ((Fintype.card (Equiv.Perm (Fin s.length)) : ℝ)⁻¹ •
          ∑ π : Equiv.Perm (Fin s.length), iteratedFDeriv ℝ s.length B p (s.get ∘ π)) v w
      let K := node []
      let J := fun p ↦ node [p]
      let H := fun p q ↦ node [p,q]
      let T3 := fun p q r ↦ node [p,q,r]
      let A : List (ℚ × Space d) :=
        let k := K h h
        let l := K h k
        let m := K h l
        let n := K k k
        let L := K h
        let U := J h k h
        let V := J k h h
        let T := J h h h
        [    (-12,L (L (L T))), (16,L (L U)), (-26,L (L V)),
          (2,L (K k T)), (4,L (J h l h)), (12,L (J h k k)),
          (-18,L (J k k h)), (-6,L (J l h h)),
          (12,K k (L T)), (-16,K k U), (26,K k V), (-12,K l T),
          (24,J h m h), (-8,J h n h), (-4,J h l k),
          (-32,J k l h), (9,J k k k), (12,J l k h),
          (-22,J m h h), (14,J n h h)]
      let D : List (ℚ × Space d) :=
        let k := K h h
        let U := J h h h
        let V := H h h h h
        let W := T3 h h h h h
        [    (1/90,K h W), (-1/45,J h h V), (7/180,J V h h),
          (-1/180,H h h h U), (1/60,H h U h h),
          (-1/45,T3 h h h h k), (1/40,T3 h h k h h)]
      ((1 / 180 : ℚ) : ℝ) • (A.map (fun q ↦ (q.1 : ℝ) • q.2)).sum +
        (D.map (fun q ↦ (q.1 : ℝ) • q.2)).sum = 0) →
    (∀ p ∈ Ω, B p = 0) ∨ ∃ a : ℝ, 0 < a ∧ ∀ p ∈ Ω,
      sSup ((fun z : Space d ↦ inner ℝ (B p z z) z) '' closedBall 0 1) = a

theorem main : H1 → H2 → OMA.R_arxiv_2609_07551_R1.H1 := by
  intro midpointJets amplitude d Ω B hΩ connected smooth sym midpoint
  obtain ⟨fourth, sixth⟩ := midpointJets d Ω B hΩ smooth sym midpoint
  exact amplitude d Ω B hΩ connected smooth sym fourth sixth

end OMA.R_arxiv_2609_07551_R1_H1_R1
end
