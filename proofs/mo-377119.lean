import OMAStatements.S_mo_377119
import Mathlib.GroupTheory.GroupAction.Basic

theorem OMA.solution : type_of% @OMA.S_mo_377119.main := by
  intro A X _ _ _ x G
  constructor
  · rintro ⟨hinj, hsurj⟩ y
    obtain ⟨a, ha⟩ := MulAction.exists_smul_eq A x y
    obtain ⟨⟨g, h⟩, hgh⟩ := hsurj a
    dsimp only at hgh
    have hgx : (g : A) • x = y := by
      have h1 : (g : A) • x = ((g : A) * (h : A)) • x := by
        rw [mul_smul, MulAction.mem_stabilizer_iff.mp h.prop]
      rw [h1, hgh, ha]
    refine ⟨g, hgx, ?_⟩
    · intro g' hg'
      have hstab : (g' : A)⁻¹ * (g : A) ∈ MulAction.stabilizer A x := by
        rw [MulAction.mem_stabilizer_iff, mul_smul, hgx, ← hg', inv_smul_smul]
      have hp : (g', (⟨(g' : A)⁻¹ * (g : A), hstab⟩ : MulAction.stabilizer A x)) =
          (g, (1 : MulAction.stabilizer A x)) := by
        apply hinj
        simp
      exact congrArg Prod.fst hp
  · intro hreg
    constructor
    · rintro ⟨g₁, h₁⟩ ⟨g₂, h₂⟩ heq
      dsimp only at heq
      have hsmul : (g₁ : A) • x = (g₂ : A) • x := by
        calc
          (g₁ : A) • x = (g₁ : A) • ((h₁ : A) • x) := by
            rw [MulAction.mem_stabilizer_iff.mp h₁.prop]
          _ = ((g₁ : A) * (h₁ : A)) • x := (mul_smul _ _ _).symm
          _ = ((g₂ : A) * (h₂ : A)) • x := by rw [heq]
          _ = (g₂ : A) • ((h₂ : A) • x) := mul_smul _ _ _
          _ = (g₂ : A) • x := by rw [MulAction.mem_stabilizer_iff.mp h₂.prop]
      obtain ⟨g, _, huniq⟩ := hreg ((g₂ : A) • x)
      have hg1 : g₁ = g := huniq g₁ hsmul
      have hg2 : g₂ = g := huniq g₂ rfl
      have hg : g₁ = g₂ := hg1.trans hg2.symm
      subst hg
      have hh : (h₁ : A) = (h₂ : A) := mul_left_cancel heq
      exact Prod.ext rfl (Subtype.ext hh)
    · intro a
      obtain ⟨g, hg, _⟩ := hreg (a • x)
      have hstab : (g : A)⁻¹ * a ∈ MulAction.stabilizer A x := by
        rw [MulAction.mem_stabilizer_iff, mul_smul, ← hg, inv_smul_smul]
      refine ⟨(g, ⟨(g : A)⁻¹ * a, hstab⟩), ?_⟩
      simp
