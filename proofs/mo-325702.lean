import OMAStatements.S_mo_325702
import Mathlib.Order.WellFounded

open OMA.S_mo_325702

namespace OMA.P_mo_325702

theorem lob_char (F : KripkeFrame) :
    ValidOnFrame F lobAxiom ↔ (TransitiveFrame F ∧ ConverselyWellFounded F) := by
  classical
  change (∀ V : ℕ → F.W → Prop, ∀ w,
    (∀ u, F.R w u → (∀ v, F.R u v → V 0 v) → V 0 u) →
      ∀ u, F.R w u → V 0 u) ↔ _
  constructor
  · intro hv
    constructor
    · intro x y z hxy hyz
      by_contra hxz
      let V : ℕ → F.W → Prop := fun _ u => u ≠ y ∧ u ≠ z
      have h : ∀ u, F.R x u → (∀ v, F.R u v → V 0 v) → V 0 u := by
        intro u hxu hu
        change u ≠ y ∧ u ≠ z
        constructor
        · intro e
          subst u
          exact (hu z hyz).2 rfl
        · intro e
          subst u
          exact hxz hxu
      exact (hv V x h y hxy).1 rfl
    · constructor
      intro w
      constructor
      intro u hwu
      let V : ℕ → F.W → Prop := fun _ u => Acc (fun a b => F.R b a) u
      apply hv V w _ u hwu
      intro v _ h
      exact Acc.intro v h
  · rintro ⟨ht, hw⟩ V w h u hwu
    have haux : ∀ u, F.R w u → V 0 u := by
      intro v
      induction v using hw.induction with
      | h v ih =>
        intro hwv
        apply h v hwv
        intro z hvz
        exact ih z hvz (ht w v z hwv hvz)
    exact haux u hwu

theorem fixed (F : KripkeFrame) (T : (F.W → Prop) → (F.W → Prop))
    (hw : ConverselyWellFounded F) (hm : IsModalized F T) :
    ∃ P : F.W → Prop, (∀ w, T P w ↔ P w) ∧
      ∀ Q : F.W → Prop, (∀ w, T Q w ↔ Q w) → ∀ w, Q w ↔ P w := by
  classical
  let G : ∀ w : F.W, (∀ u, F.R w u → Prop) → Prop :=
    fun w g => T (fun u => if h : F.R w u then g u h else False) w
  let P : F.W → Prop := hw.fix G
  have hp (w : F.W) : T P w ↔ P w := by
    have he : P w = G w (fun u _ => P u) := hw.fix_eq G w
    rw [he]
    apply hm
    intro u hu
    simp [hu]
  refine ⟨P, hp, ?_⟩
  intro Q hq w
  induction w using hw.induction with
  | h w ih =>
    exact (hq w).symm.trans ((hm Q P w ih).trans (hp w))

end OMA.P_mo_325702

theorem OMA.solution : type_of% @OMA.S_mo_325702.main := by
  classical
  refine ⟨OMA.P_mo_325702.lob_char, ?_, OMA.P_mo_325702.fixed, ?_⟩
  · intro F hw
    constructor
    · intro S hS
      obtain ⟨m, hm, hmin⟩ := hw.has_min S hS
      exact ⟨m, hm, fun u hru hu => hmin u hu hru⟩
    · rintro ⟨f, hf⟩
      exact (wellFounded_iff_isEmpty_descending_chain.mp hw).false ⟨f, hf⟩
  · intro F
    have hm : IsModalized F (negBoxOp F) := by
      intro P Q w h
      unfold negBoxOp
      exact not_congr ⟨fun hp u hu => (h u hu).mp (hp u hu),
        fun hq u hu => (h u hu).mpr (hq u hu)⟩
    refine ⟨hm, ?_⟩
    intro hv
    obtain ⟨P, hp, hu⟩ :=
      OMA.P_mo_325702.fixed F (negBoxOp F) ((OMA.P_mo_325702.lob_char F).mp hv).2 hm
    refine ⟨P, hp, hu, ?_⟩
    intro w hdead hpw
    exact (hp w).mpr hpw (fun u hur => False.elim (hdead u hur))
