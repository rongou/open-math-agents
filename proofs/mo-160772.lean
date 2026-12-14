import OMAStatements.S_mo_160772
import Mathlib
-- Credit: @pankajarm

namespace OMA.X185w3B

open OMA.S_mo_160772

theorem cob_sub {X : Type} {k : ℕ} (c d : (Fin (k + 1) → X) → ZMod 2) :
    coboundary (c - d) = coboundary c - coboundary d := by
  funext σ; simp [coboundary, Finset.sum_sub_distrib]

theorem cob_add {X : Type} {k : ℕ} (c d : (Fin (k + 1) → X) → ZMod 2) :
    coboundary (c + d) = coboundary c + coboundary d := by
  funext σ; simp [coboundary, Finset.sum_add_distrib]

theorem cob_cob {X : Type} {k : ℕ} (c : (Fin (k + 1) → X) → ZMod 2) :
    coboundary (coboundary c) = 0 := by
  funext σ
  simp only [coboundary, Pi.zero_apply]
  rw [← Finset.sum_product']
  refine Finset.sum_involution (fun p _ => (p.1.succAbove p.2, p.2.predAbove p.1)) ?_ ?_ ?_ ?_
  · intro p _
    have h : (σ ∘ p.1.succAbove) ∘ p.2.succAbove =
        (σ ∘ (p.1.succAbove p.2).succAbove) ∘ (p.2.predAbove p.1).succAbove := by
      funext m
      simp [Fin.succAbove_succAbove_succAbove_predAbove]
    rw [← h]
    generalize c ((σ ∘ p.1.succAbove) ∘ p.2.succAbove) = z
    revert z; decide
  · intro p _ _ h
    have := congrArg Prod.fst h
    exact Fin.succAbove_ne _ _ this
  · intro p _; simp
  · intro p _
    ext
    · simp [Fin.succAbove_succAbove_predAbove]
    · simp [Fin.predAbove_predAbove_succAbove]

theorem cob_pull {P X : Type} {k : ℕ} (π : P → X) (c : (Fin (k + 1) → X) → ZMod 2) :
    coboundary (pullback π c) = pullback π (coboundary c) := by
  funext σ; rfl

theorem cone {E : Type} {n : ℕ} (x₀ : E) (w : (Fin (n + 2) → E) → ZMod 2)
    (hw : coboundary w = 0) : coboundary (canonTriv x₀ w) = w := by
  funext σ
  have h := congrFun hw (Fin.cons x₀ σ)
  simp only [coboundary, Pi.zero_apply] at h
  rw [Fin.sum_univ_succ] at h
  have h0 : (Fin.cons x₀ σ : Fin (n + 3) → E) ∘ (0 : Fin (n + 3)).succAbove = σ := by
    funext m; simp
  have hs : ∀ i : Fin (n + 2), (Fin.cons x₀ σ : Fin (n + 3) → E) ∘ i.succ.succAbove =
      Fin.cons x₀ (σ ∘ i.succAbove) := by
    intro i; funext m
    refine Fin.cases ?_ (fun m' => ?_) m
    · simp
    · simp [Fin.succ_succAbove_succ]
  rw [h0] at h
  simp only [hs] at h
  simp only [coboundary, canonTriv]
  generalize (∑ x : Fin (n + 2), w (Fin.cons x₀ (σ ∘ x.succAbove))) = A at h ⊢
  generalize w σ = B at h ⊢
  revert h; revert A B; decide

theorem zmod2_aux (a b c d : ZMod 2) : a = b + c + d ↔ b + c + a = d := by
  revert a b c d; decide

theorem part4 (G G' : Type) [Group G] [Group G']
      (ι : ZMod 2 → G') (s : G → G') (w : G → G → ZMod 2)
      (h0 : ι 0 = 1)
      (hadd : ∀ a b, ι (a + b) = ι a * ι b)
      (hc : ∀ a g, ι a * g = g * ι a)
      (hinj : Function.Injective ι)
      (hs : ∀ g h, s g * s h = ι (w g h) * s (g * h)) :
      coboundary (barW2 w) = 0 ∧
      (∀ η : G → ZMod 2,
        (∀ g h, ι (η (g * h)) * s (g * h) = (ι (η g) * s g) * (ι (η h) * s h)) ↔
        (∀ g h, η g + η h + η (g * h) = w g h)) := by
  have assoc : ∀ a b c : G, w a b + w (a * b) c = w b c + w a (b * c) := by
    intro a b c
    apply hinj
    have e1 : (s a * s b) * s c = ι (w a b + w (a * b) c) * s (a * b * c) := by
      rw [hs a b, mul_assoc (ι (w a b)) (s (a * b)) (s c), hs (a * b) c, ← mul_assoc, ← hadd]
    have e2 : s a * (s b * s c) = ι (w b c + w a (b * c)) * s (a * b * c) := by
      rw [hs b c, ← mul_assoc, ← hc, mul_assoc, hs a (b * c), ← mul_assoc, ← hadd,
        show a * (b * c) = a * b * c from (mul_assoc a b c).symm]
    have := e1.symm.trans ((mul_assoc _ _ _).trans e2)
    exact mul_right_cancel this
  refine ⟨?_, ?_⟩
  · funext σ
    simp only [coboundary, barW2, Pi.zero_apply, Function.comp]
    have e := assoc ((σ 0)⁻¹ * σ 1) ((σ 1)⁻¹ * σ 2) ((σ 2)⁻¹ * σ 3)
    have r1 : (σ 0)⁻¹ * σ 1 * ((σ 1)⁻¹ * σ 2) = (σ 0)⁻¹ * σ 2 := by group
    have r2 : (σ 1)⁻¹ * σ 2 * ((σ 2)⁻¹ * σ 3) = (σ 1)⁻¹ * σ 3 := by group
    rw [r1, r2] at e
    show ∑ i : Fin 4, _ = 0
    rw [Fin.sum_univ_four]
    simp only [show ((0 : Fin 4).succAbove (0 : Fin 3)) = (1 : Fin 4) from rfl,
      show ((0 : Fin 4).succAbove (1 : Fin 3)) = (2 : Fin 4) from rfl,
      show ((0 : Fin 4).succAbove (2 : Fin 3)) = (3 : Fin 4) from rfl,
      show ((1 : Fin 4).succAbove (0 : Fin 3)) = (0 : Fin 4) from rfl,
      show ((1 : Fin 4).succAbove (1 : Fin 3)) = (2 : Fin 4) from rfl,
      show ((1 : Fin 4).succAbove (2 : Fin 3)) = (3 : Fin 4) from rfl,
      show ((2 : Fin 4).succAbove (0 : Fin 3)) = (0 : Fin 4) from rfl,
      show ((2 : Fin 4).succAbove (1 : Fin 3)) = (1 : Fin 4) from rfl,
      show ((2 : Fin 4).succAbove (2 : Fin 3)) = (3 : Fin 4) from rfl,
      show ((3 : Fin 4).succAbove (0 : Fin 3)) = (0 : Fin 4) from rfl,
      show ((3 : Fin 4).succAbove (1 : Fin 3)) = (1 : Fin 4) from rfl,
      show ((3 : Fin 4).succAbove (2 : Fin 3)) = (2 : Fin 4) from rfl]
    revert e
    generalize w ((σ 1)⁻¹ * σ 2) ((σ 2)⁻¹ * σ 3) = A
    generalize w ((σ 0)⁻¹ * σ 1) ((σ 1)⁻¹ * σ 3) = B
    generalize w ((σ 0)⁻¹ * σ 1) ((σ 1)⁻¹ * σ 2) = C
    generalize w ((σ 0)⁻¹ * σ 2) ((σ 2)⁻¹ * σ 3) = D
    revert A B C D; decide
  · intro η
    have key : ∀ g h, (ι (η (g * h)) * s (g * h) = (ι (η g) * s g) * (ι (η h) * s h)) ↔
        η (g * h) = η g + η h + w g h := by
      intro g h
      have : (ι (η g) * s g) * (ι (η h) * s h) = ι (η g + η h + w g h) * s (g * h) := by
        rw [mul_assoc, ← mul_assoc (s g), ← hc, mul_assoc, ← mul_assoc, ← hadd, hs,
          ← mul_assoc, ← hadd]
      rw [this, mul_left_inj]
      exact ⟨fun h => hinj h, fun h => by rw [h]⟩
    simp only [key, zmod2_aux]

theorem final160772 : type_of% @OMA.S_mo_160772.main := by
  refine ⟨fun X k c => cob_cob c, fun P X k π c => cob_pull π c,
    fun E n x₀ w hw => cone x₀ w hw, fun G G' _ _ ι s w h0 hadd hc hinj hs =>
      part4 G G' ι s w h0 hadd hc hinj hs, ?_, ?_, ?_⟩
  · intro P X n π w F η hF hη
    refine ⟨?_, ?_, ?_⟩
    · rw [cob_sub, cob_pull, hF, hη, sub_self]
    · intro hn σ ⟨x, hx⟩
      have hp : pullback π η σ = 0 := by
        have : π ∘ σ = fun _ => x := funext hx
        simp only [pullback, this, hn]
      have : (pullback π η - F) σ = F σ := by
        rw [Pi.sub_apply, hp, zero_sub]
        generalize F σ = z; revert z; decide
      exact ⟨this, by rw [this]⟩
    · intro η₂ hη₂
      refine ⟨by rw [cob_sub, hη, hη₂, sub_self], ?_⟩
      funext σ; simp [pullback]
  · intro P X k π w F η β hF hη
    refine ⟨by rw [cob_add, hη, cob_cob, add_zero], ?_⟩
    rw [cob_pull]
    funext σ
    simp only [Pi.sub_apply, Pi.add_apply, pullback]; ring
  · refine ⟨?_, ?_⟩ <;> decide

end OMA.X185w3B

theorem OMA.solution : type_of% @OMA.S_mo_160772.main := OMA.X185w3B.final160772
