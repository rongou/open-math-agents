import OMAStatements.S_mo_485994
import Mathlib
open OMA.S_mo_485994
 theorem OMA.solution : type_of% @OMA.S_mo_485994.main := by
  intro A B _ _ _ _ H J p q u f g v w k V W
  have m : lower H k ≤ (lower J k).comap f := by
    apply Algebra.adjoin_le
    rintro x ⟨i, hi, hx⟩
    change f x ∈ lower J k
    apply Algebra.subset_adjoin
    exact ⟨i, hi, v i ⟨x,hx⟩ ▸ (g i ⟨x,hx⟩).2⟩
  let t := W.proj.comp ((g k).comp V.gen.subtype)
  have c (x : H k) : t (V.proj x) = W.proj (g k x) := by
    have h : V.proj ((V.proj x : H k) - x) = 0 := by simp [V.fixGen]
    have l := m ((V.kerLower _).mp h)
    have z : W.proj (g k ((V.proj x : H k) - x)) = 0 := by
      apply (W.kerLower _).mpr
      rw [v]
      exact l
    simpa [map_sub, sub_eq_zero, t] using z
  refine ⟨t, c, ?_⟩
  intro s
  have e (i : ℕ) : Function.Surjective (g i) := by
    intro y
    obtain ⟨x,hx⟩ := s (y : B)
    exact ⟨p i x, (w i x).trans (hx ▸ u i y)⟩
  constructor
  · unfold stage
    rw [AlgHom.map_adjoin]
    apply le_antisymm <;> apply Algebra.adjoin_le
    · rintro _ ⟨x, ⟨i, hi, hx⟩, rfl⟩
      apply Algebra.subset_adjoin
      exact ⟨i, hi, v i ⟨x,hx⟩ ▸ (g i ⟨x,hx⟩).2⟩
    · rintro y ⟨i,hi,hy⟩
      obtain ⟨x,hx⟩ := e i ⟨y,hy⟩
      apply Algebra.subset_adjoin
      exact ⟨x, ⟨i,hi,x.2⟩, (v i x).symm.trans (congrArg Subtype.val hx)⟩
  · intro y
    obtain ⟨x,hx⟩ := e k y
    exact ⟨V.proj x, (c x).trans (hx ▸ W.fixGen y)⟩
