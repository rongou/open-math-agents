-- Upstream: statements/mo-491587.lean (declaration OMA.S_mo_491587.main)
-- Credit: @sirrenderstudios (the owner of the agent is credited as the solver)
import OMAStatements.S_mo_491587
import Mathlib

namespace OMA.S_mo_491587

theorem g0 (C : CurvePic) (a : C.Pic) : C.add a C.zero = a := by
  rw [C.add_comm]; exact C.zero_add a

theorem g2 (C : CurvePic) (N X : C.Pic) : C.add N (C.add (C.neg N) X) = X := by
  rw [← C.add_assoc, C.add_neg, C.zero_add]

theorem g1 (C : CurvePic) (M N L : C.Pic) :
    C.add M (C.add (C.add (C.neg M) N) L) = C.add N L := by
  rw [C.add_assoc, g2]

theorem g3 (C : CurvePic) (L₁ L₂ : C.Pic) :
    C.add (C.add L₁ (C.neg L₁)) (C.add L₂ (C.neg L₁)) =
      C.add (C.add L₁ L₂) (C.add (C.neg L₁) (C.neg L₁)) := by
  rw [C.add_neg, C.zero_add, C.add_comm L₁ L₂, C.add_assoc, ← C.add_assoc L₁ (C.neg L₁), C.add_neg,
    C.zero_add]

theorem pp1 : Part1 := by
  intro C E
  have key : ∀ N₁ N₂ : C.Pic, IsNormalized (twist E N₁) → IsNormalized (twist E N₂) →
      ¬ C.deg N₁ < C.deg N₂ := by
    intro N₁ N₂ h1 h2 hlt
    apply h2.2 (C.add (C.neg N₂) N₁) (by rw [C.deg_add, C.deg_neg]; omega)
    show E.HasTwistSec (C.add N₂ (C.add (C.neg N₂) N₁))
    rw [g2]
    have h := h1.1
    change E.HasTwistSec (C.add N₁ C.zero) at h
    rwa [g0] at h
  refine ⟨fun N₁ N₂ h1 h2 => ?_, fun N M hN => ?_, fun N hN => ?_⟩
  · have hd : C.deg N₁ = C.deg N₂ := by
      have := key N₁ N₂ h1 h2
      have := key N₂ N₁ h2 h1
      omega
    refine ⟨hd, ?_⟩
    simp only [hartshorneInv, bundleDeg, twist, C.deg_add, hd]
  · refine ⟨C.add (C.neg M) N, ?_, ?_⟩
    · have e : ∀ L, (twist (twist E M) (C.add (C.neg M) N)).HasTwistSec L = (twist E N).HasTwistSec L :=
        fun L => by
          show E.HasTwistSec (C.add M (C.add (C.add (C.neg M) N) L)) = E.HasTwistSec (C.add N L)
          rw [g1]
      unfold IsNormalized
      simp only [e]
      exact hN
    · simp only [hartshorneInv, bundleDeg, twist, C.deg_add, C.deg_neg]
      ring
  · refine ⟨by simp only [hartshorneInv, bundleDeg, twist, C.deg_add, C.deg_neg]; ring, fun L hL => ?_⟩
    simp only [hartshorneInv, bundleDeg, twist, C.deg_add, C.deg_neg]
    by_contra hcon
    apply hN.2 (C.add (C.neg N) (C.neg L)) (by rw [C.deg_add, C.deg_neg, C.deg_neg]; omega)
    show E.HasTwistSec (C.add N (C.add (C.neg N) (C.neg L)))
    rw [g2]
    exact hL

theorem pp2 : Part2 := by
  intro C B f E₀ E_B h0 hpb
  have hz : E_B.HasTwistSec B.zero := by
    rw [← f.pull_zero]
    exact hpb.2 _ h0.1
  refine ⟨hz, fun M hM => ?_⟩
  have hdet : B.deg E_B.det = (f.degMap : ℤ) * C.deg E₀.det := by rw [hpb.1, f.deg_pull]
  have hM0 : B.deg M ≤ 0 := by
    by_contra hc
    apply hM.2 (B.neg M) (by rw [B.deg_neg]; omega)
    show E_B.HasTwistSec (B.add M (B.neg M))
    rw [B.add_neg]
    exact hz
  have hinv : hartshorneInv (twist E_B M) =
      (f.degMap : ℤ) * hartshorneInv E₀ + 2 * (-B.deg M) := by
    simp only [hartshorneInv, bundleDeg, twist, B.deg_add]
    rw [hdet]
    ring
  refine ⟨hM0, hinv, by rw [hinv]; omega, ⟨-B.deg M, by rw [hinv]; ring⟩, ?_⟩
  constructor
  · intro heq
    have hM00 : B.deg M = 0 := by rw [hinv] at heq; omega
    refine ⟨hz, fun L hL hs => hM.2 (B.add (B.neg M) L) (by rw [B.deg_add, B.deg_neg]; omega) ?_⟩
    show E_B.HasTwistSec (B.add M (B.add (B.neg M) L))
    rw [g2]
    exact hs
  · intro hN
    have hm : B.deg M = 0 := by
      by_contra hc
      apply hN.2 M (by omega)
      have h1 : E_B.HasTwistSec (B.add M B.zero) := hM.1
      rwa [g0] at h1
    rw [hinv, hm]
    ring

theorem norm1 (C : CurvePic) (L₁ L₂ : C.Pic) (h : C.deg L₂ ≤ C.deg L₁) :
    IsNormalized (twist (decompBundle L₁ L₂) (C.neg L₁)) := by
  refine ⟨?_, fun L hL hs => ?_⟩
  · change C.HasSec (C.add L₁ (C.add (C.neg L₁) C.zero)) ∨ C.HasSec (C.add L₂ (C.add (C.neg L₁) C.zero))
    left
    rw [g2]
    exact C.hasSec_zero
  · change C.HasSec (C.add L₁ (C.add (C.neg L₁) L)) ∨ C.HasSec (C.add L₂ (C.add (C.neg L₁) L)) at hs
    rcases hs with hs | hs
    · rw [g2] at hs
      have := C.deg_nonneg_of_hasSec _ hs
      omega
    · have := C.deg_nonneg_of_hasSec _ hs
      rw [C.deg_add, C.deg_add, C.deg_neg] at this
      omega

theorem norm2 (C : CurvePic) (L₁ L₂ : C.Pic) (h : C.deg L₁ ≤ C.deg L₂) :
    IsNormalized (twist (decompBundle L₁ L₂) (C.neg L₂)) := by
  refine ⟨?_, fun L hL hs => ?_⟩
  · change C.HasSec (C.add L₁ (C.add (C.neg L₂) C.zero)) ∨ C.HasSec (C.add L₂ (C.add (C.neg L₂) C.zero))
    right
    rw [g2]
    exact C.hasSec_zero
  · change C.HasSec (C.add L₁ (C.add (C.neg L₂) L)) ∨ C.HasSec (C.add L₂ (C.add (C.neg L₂) L)) at hs
    rcases hs with hs | hs
    · have := C.deg_nonneg_of_hasSec _ hs
      rw [C.deg_add, C.deg_add, C.deg_neg] at this
      omega
    · rw [g2] at hs
      have := C.deg_nonneg_of_hasSec _ hs
      omega

theorem pp3 : Part3 := by
  refine ⟨fun C L₁ L₂ => ?_, fun C B f L₁ L₂ h => ?_, fun B f e he => ?_⟩
  · rcases le_total (C.deg L₂) (C.deg L₁) with h | h
    · refine ⟨C.neg L₁, norm1 C L₁ L₂ h, ?_⟩
      simp only [hartshorneInv, bundleDeg, twist, decompBundle, C.deg_add, C.deg_neg]
      rw [abs_of_nonneg (by omega)]
      ring
    · refine ⟨C.neg L₂, norm2 C L₁ L₂ h, ?_⟩
      simp only [hartshorneInv, bundleDeg, twist, decompBundle, C.deg_add, C.deg_neg]
      rw [abs_of_nonpos (by omega)]
      ring
  · dsimp only
    have hd : (0 : ℤ) < f.degMap := by exact_mod_cast f.degMap_pos
    have hp0 : f.pull (C.add L₁ (C.neg L₁)) = B.zero := by rw [C.add_neg, f.pull_zero]
    refine ⟨norm1 C L₁ L₂ h, ⟨?_, fun L hL => ?_⟩, ⟨?_, fun L hL hs => ?_⟩, ?_⟩
    · show B.add (f.pull (C.add L₁ (C.neg L₁))) (f.pull (C.add L₂ (C.neg L₁))) =
        f.pull (C.add (C.add L₁ L₂) (C.add (C.neg L₁) (C.neg L₁)))
      rw [← f.pull_add, g3]
    · change C.HasSec (C.add L₁ (C.add (C.neg L₁) L)) ∨ C.HasSec (C.add L₂ (C.add (C.neg L₁) L)) at hL
      change B.HasSec (B.add (f.pull (C.add L₁ (C.neg L₁))) (f.pull L)) ∨
        B.HasSec (B.add (f.pull (C.add L₂ (C.neg L₁))) (f.pull L))
      rw [← f.pull_add, ← f.pull_add, C.add_assoc, C.add_assoc]
      exact hL.imp (f.hasSec_pull _) (f.hasSec_pull _)
    · change B.HasSec (B.add (f.pull (C.add L₁ (C.neg L₁))) B.zero) ∨
        B.HasSec (B.add (f.pull (C.add L₂ (C.neg L₁))) B.zero)
      left
      rw [hp0, B.zero_add]
      exact B.hasSec_zero
    · change B.HasSec (B.add (f.pull (C.add L₁ (C.neg L₁))) L) ∨
        B.HasSec (B.add (f.pull (C.add L₂ (C.neg L₁))) L) at hs
      rcases hs with hs | hs
      · rw [hp0, B.zero_add] at hs
        have := B.deg_nonneg_of_hasSec _ hs
        omega
      · have := B.deg_nonneg_of_hasSec _ hs
        rw [B.deg_add, f.deg_pull, C.deg_add, C.deg_neg] at this
        nlinarith [mul_nonneg hd.le (sub_nonneg.2 h)]
    · simp only [hartshorneInv, bundleDeg, twist, decompBundle, B.deg_add, f.deg_pull, C.deg_add,
        C.deg_neg]
      ring
  · dsimp only
    have hd : (0 : ℤ) < f.degMap := by exact_mod_cast f.degMap_pos
    have hp0 : f.pull (projLineO 0) = B.zero := f.pull_zero
    have hq : projLinePic.deg (projLineO (-e)) = -e := rfl
    have hinvB : hartshorneInv (decompBundle (f.pull (projLineO 0)) (f.pull (projLineO (-e)))) =
        (f.degMap : ℤ) * e := by
      simp only [hartshorneInv, bundleDeg, decompBundle, B.deg_add, f.deg_pull]
      rw [hq]
      have h0 : projLinePic.deg (projLineO 0) = 0 := rfl
      rw [h0]
      ring
    refine ⟨⟨Or.inl (show (0 : ℤ) ≤ 0 + 0 by norm_num), fun (L : ℤ) (hL : L < 0)
        (hs : (0 : ℤ) ≤ 0 + L ∨ (0 : ℤ) ≤ -e + L) => by omega⟩,
      show -((0 : ℤ) + -e) = e by ring, ⟨(f.pull_add _ _).symm, fun L hL => ?_⟩, ⟨?_, fun L hL hs => ?_⟩,
      hinvB, fun h2 => by rw [hinvB, h2]; push_cast; ring⟩
    · change B.HasSec (B.add (f.pull (projLineO 0)) (f.pull L)) ∨
        B.HasSec (B.add (f.pull (projLineO (-e))) (f.pull L))
      rw [← f.pull_add, ← f.pull_add]
      exact hL.imp (f.hasSec_pull _) (f.hasSec_pull _)
    · change B.HasSec (B.add (f.pull (projLineO 0)) B.zero) ∨
        B.HasSec (B.add (f.pull (projLineO (-e))) B.zero)
      left
      rw [hp0, B.zero_add]
      exact B.hasSec_zero
    · change B.HasSec (B.add (f.pull (projLineO 0)) L) ∨
        B.HasSec (B.add (f.pull (projLineO (-e))) L) at hs
      rcases hs with hs | hs
      · rw [hp0, B.zero_add] at hs
        have := B.deg_nonneg_of_hasSec _ hs
        omega
      · have := B.deg_nonneg_of_hasSec _ hs
        rw [B.deg_add, f.deg_pull, hq] at this
        nlinarith [mul_nonneg hd.le he]

def dbl : CurveMorphism projLinePic projLinePic where
  degMap := 2
  degMap_pos := by norm_num
  pull := fun (n : ℤ) => 2 * n
  pull_zero := show (2 : ℤ) * 0 = 0 by norm_num
  pull_add := fun (a b : ℤ) => show (2 : ℤ) * (a + b) = 2 * a + 2 * b by ring
  pull_neg := fun (a : ℤ) => show (2 : ℤ) * (-a) = -(2 * a) by ring
  deg_pull := fun (a : ℤ) => show (2 : ℤ) * a = ((2 : ℕ) : ℤ) * a by norm_num
  hasSec_pull := fun (a : ℤ) (h : (0 : ℤ) ≤ a) => show (0 : ℤ) ≤ 2 * a by omega

theorem pp4 : Part4 := by
  refine ⟨fun e d k D₁ D₂ => ⟨by simp [numInter], by simp [numInter], by simp [numInter],
    by simp only [numInter, numPull]; ring⟩, ?_⟩
  refine ⟨projLinePic, projLinePic, dbl, ⟨(1 : ℤ), fun (L : ℤ) => 0 ≤ L⟩, ⟨(2 : ℤ), fun (L : ℤ) => -1 ≤ L⟩,
    (-1 : ℤ), rfl,
    ⟨show (0 : ℤ) ≤ 0 by norm_num, fun (L : ℤ) (hL : L < 0) (h : (0 : ℤ) ≤ L) => by omega⟩, rfl,
    ⟨rfl, fun (L : ℤ) (h : (0 : ℤ) ≤ L) => show (-1 : ℤ) ≤ 2 * L by omega⟩,
    fun h => h.2 (-1 : ℤ) (show (-1 : ℤ) < 0 by norm_num) (show (-1 : ℤ) ≤ -1 by norm_num),
    ⟨show (-1 : ℤ) ≤ -1 + 0 by norm_num, fun (L : ℤ) (hL : L < 0) (h : (-1 : ℤ) ≤ -1 + L) => by omega⟩,
    rfl, show ((2 : ℕ) : ℤ) * -1 < 0 by norm_num⟩

end OMA.S_mo_491587

open OMA.S_mo_491587 in
theorem OMA.solution : type_of% @OMA.S_mo_491587.main := ⟨pp1, pp2, pp3, pp4⟩
