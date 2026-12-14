import OMAStatements.S_mo_255593
import Mathlib
open OMA.S_mo_255593
private abbrev G := Equiv.Perm (Fin 3)
private def H (i : Fin 3) : Subgroup G := MulAction.stabilizer G i
private theorem crit (m : G) (A : Subgroup G) : Reduction m A ↔ ∃ g : G, g⁻¹ * m * g ∈ A := by
  constructor
  · rintro ⟨s,hs,he⟩
    obtain ⟨g,hg⟩ := QuotientGroup.mk_surjective (s 0)
    refine ⟨g, ?_⟩
    have h : s 0 = m • s 0 := (hs.apply_eq_of_preconnectedSpace 0 (0+1)).trans (he 0)
    rw [← hg] at h
    change (g : G ⧸ A) = ((m*g : G) : G ⧸ A) at h
    simpa [mul_assoc] using (QuotientGroup.eq.mp h)
  · rintro ⟨g,h⟩
    refine ⟨fun _ => (g : G ⧸ A), IsLocallyConstant.const _, fun _ => ?_⟩
    apply QuotientGroup.eq.mpr
    simpa [mul_assoc] using h
private lemma recenter {X K : Type} [TopologicalSpace X] [Group K] [TopologicalSpace K] {A : Subgroup K} {Q : X → Set K} (h : Adapted A Q) (y : X) {a : K} (ha : a ∈ Q y) (g : K) : g ∈ Q y ↔ a⁻¹ * g ∈ A := by
  obtain ⟨U,_,hy,f,_,hf⟩ := h y
  rw [hf y hy g, ← A.mul_mem_cancel_left (A.inv_mem ((hf y hy a).1 ha))]
  simp [mul_assoc]
theorem OMA.solution : type_of% @OMA.S_mo_255593.main := by
  constructor
  · intro X K _ _ _ _ A B Q R hQ hR
    constructor
    · intro h x
      obtain ⟨U,oU,hx,f,hf,hm⟩ := h x
      refine ⟨U,oU,hx,f,hf,fun y hy g => ?_⟩
      exact and_congr (recenter hQ y (hm y hy).1 g) (recenter hR y (hm y hy).2 g)
    · intro h x
      obtain ⟨U,oU,hx,f,hf,hm⟩ := h x
      exact ⟨U,oU,hx,f,hf,fun y hy => (hm y hy (f y)).2 (by simp)⟩
  intro hall
  have hm (i : Fin 3) (g : G) : g ∈ H i ↔ g i = i := Iff.rfl
  obtain ⟨g, hg⟩ := (crit ..).1 (hall G (Equiv.swap 1 2) _ _
    (fun h => absurd ((hm 1 _).1 (h ▸ (hm 0 (Equiv.swap 1 2)).2 (by decide))) (by decide))
    ((crit ..).2 ⟨1, (hm 0 _).2 (by decide)⟩) ((crit ..).2 ⟨Equiv.swap 0 1, (hm 1 _).2 (by decide)⟩))
  rw [Subgroup.mem_inf, hm, hm] at hg
  revert g; decide
