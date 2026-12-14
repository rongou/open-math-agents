import OMAStatements.S_mo_275349
import Mathlib
open OMA.S_mo_275349

/-- All statements are direct componentwise computations in the mapping cone: d² = 0 uses the
chain-map identity and linearity, the long exact sequence pieces are explicit lifts (using
(q−1)+1 = q), the product Leibniz rule uses sign(p−1) = −sign(p), the homotopy map is an explicit
isomorphism, and surjectivity of f* gives the vanishing statements by choosing preimages. -/
theorem OMA.solution : type_of% @OMA.S_mo_275349.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro A_M A_S _ _ dM dS fStar hM hS hF hM2 hS2 hC
    have hM0 : ∀ q, dM q 0 = 0 := fun q => by simpa using hM q 0 0
    have hF0 : ∀ q, fStar q 0 = 0 := fun q => by simpa using hF q 0 0
    refine ⟨fun q x => ?_, fun θ => rfl, fun a b h => ?_, fun ω => ⟨(ω, 0), rfl⟩,
      fun x => ?_, fun q θ => ?_, fun q x => rfl⟩
    · obtain ⟨x1, x2⟩ := x
      simp only [coneDiff, add_sub_cancel_right]
      have h2 := hS2 (q - 1) x2
      rw [sub_add_cancel] at h2
      rw [hM2, hS, hC, h2]
      simp
    · simpa [coneAlpha] using h
    · obtain ⟨x1, x2⟩ := x
      simp only [coneBeta, coneAlpha, Prod.mk.injEq]
      constructor
      · rintro rfl; exact ⟨x2, rfl, rfl⟩
      · rintro ⟨θ, h, -⟩; exact h.symm
    · simp [coneDiff, coneAlpha, hM0, hF0]
  · intro A_M A_S _ _ dM dS fStar hM0 hS hS0 hF0 hF hM2 hS2 hC
    have hSneg : ∀ q a, dS q (-a) = -dS q a := fun q a => by
      have := hS q 0 a; simpa [hS0] using this
    refine ⟨fun q ω hω => ?_, fun q θ hθ => ?_, fun q x hx => ?_⟩
    · constructor
      · rintro ⟨⟨x1, x2⟩, hx, η, hη⟩
        simp only [coneDiff, coneBeta, Prod.mk_eq_zero] at hx hη
        have e : ω = x1 - dM (q - 1) η := by rw [← hη]; abel
        refine ⟨x2 - fStar (q - 1) η, ?_⟩
        have hc := hC (q - 1) η
        rw [sub_add_cancel] at hc
        rw [e, hF, hS, hc, sub_eq_zero.mp hx.2]
      · rintro ⟨θ, hθ⟩
        refine ⟨(ω, θ), ?_, 0, ?_⟩
        · simp [coneDiff, hω, hθ]
        · simp [coneBeta, hM0]
    · constructor
      · rintro ⟨⟨x1, x2⟩, hx⟩
        simp only [coneDiff, coneAlpha, Prod.mk.injEq] at hx
        refine ⟨x1, -x2, hx.1, ?_⟩
        rw [hSneg, ← hx.2]; abel
      · rintro ⟨ω, η, hω, hη⟩
        refine ⟨(ω, -η), ?_⟩
        simp only [coneDiff, coneAlpha, Prod.mk.injEq, hω, hSneg, true_and]
        rw [← hη]; abel
    · obtain ⟨x1, x2⟩ := x
      simp only [coneDiff, Prod.mk_eq_zero, add_sub_cancel_right] at hx
      constructor
      · rintro ⟨θ, -, ⟨y1, y2⟩, hy⟩
        simp only [coneDiff, coneAlpha, Prod.mk_sub_mk, Prod.mk.injEq, sub_zero] at hy
        exact ⟨y1, hy.1⟩
      · rintro ⟨η, hη⟩
        simp only [coneBeta] at hη
        refine ⟨x2 - fStar q η, ?_, (η, 0), ?_⟩
        · rw [hS, hC, ← hη, ← sub_eq_zero.mp hx.2, sub_self]
        · ext <;> simp [coneDiff, coneAlpha, hS0, hη] <;> abel
  · intro A_M A_S _ _ dM dS fStar mulM mulS hMa hSa hSsub hSneg hFm hC hLM hLS
    refine ⟨fun p q x₁ x₂ => ?_, fun q r x₁ x₂ x₃ => ?_, fun q x₁ x₂ => rfl⟩
    · obtain ⟨a1, b1⟩ := x₁
      obtain ⟨a2, b2⟩ := x₂
      simp only [coneDiff, coneProd, Prod.mk_add_mk, Prod.mk.injEq]
      refine ⟨hLM p q a1 a2, ?_⟩
      have e : p + q - 1 = (p - 1) + q := by ring
      rw [e, hLS, hC, hFm, hSsub]
      have hsg : ∀ c : A_S, signAction (p - 1) c = -signAction p c := by
        intro c
        simp only [signAction]
        rcases Int.emod_two_eq_zero_or_one p with h | h
        · have : (p - 1) % 2 = 1 := by omega
          simp [h, this]
        · have : (p - 1) % 2 = 0 := by omega
          simp [h, this]
      rw [hsg]; abel
    · obtain ⟨a1, b1⟩ := x₁
      obtain ⟨a2, b2⟩ := x₂
      obtain ⟨a3, b3⟩ := x₃
      simp only [coneProd, Prod.mk.injEq]
      exact ⟨hMa a1 a2 a3, by rw [hFm, hSa]⟩
  · intro A_M A_S _ _ dM dS fStar gStar K hS hK
    refine ⟨fun q x => ?_, fun q x => ?_, fun q x => ?_⟩
    · obtain ⟨x1, x2⟩ := x
      simp only [coneHomotopyMap, coneDiff, Prod.mk.injEq, true_and]
      rw [hS]
      have := hK q x1
      rw [sub_eq_iff_eq_add] at this
      rw [this]; abel
    · obtain ⟨x1, x2⟩ := x
      simp [coneHomotopyMap]
    · obtain ⟨x1, x2⟩ := x
      simp [coneHomotopyMap]
  · intro A_M A_S _ _ dM dS fStar hM hM2 hS0 hF hC hsurj
    refine ⟨fun q x hx => ?_, fun q ω y hω hy => ?_⟩
    · obtain ⟨x1, x2⟩ := x
      simp only [coneDiff, Prod.mk_eq_zero] at hx
      obtain ⟨η, hη⟩ := hsurj (q - 1) x2
      refine ⟨x1 - dM (q - 1) η, η, ?_, ?_, ?_⟩
      · have h2 := hM2 (q - 1) η
        rw [sub_add_cancel] at h2
        rw [hM, hx.1, h2, sub_zero]
      · have hc := hC (q - 1) η
        rw [sub_add_cancel] at hc
        rw [hF, ← hc, hη, sub_eq_zero.mp hx.2, sub_self]
      · ext <;> simp [coneEmbed, coneDiff, hS0, hη]
    · obtain ⟨y1, y2⟩ := y
      simp only [coneEmbed, coneDiff, Prod.mk.injEq] at hy
      obtain ⟨z, hz⟩ := hsurj (q - 1 - 1) y2
      refine ⟨y1 - dM (q - 1 - 1) z, ?_, ?_⟩
      · have hc := hC (q - 1 - 1) z
        rw [sub_add_cancel] at hc
        rw [hF, ← hc, hz, ← sub_eq_zero.mp hy.2.symm, sub_self]
      · have h2 := hM2 (q - 1 - 1) z
        rw [sub_add_cancel] at h2
        rw [hM, h2, sub_zero, hy.1]
