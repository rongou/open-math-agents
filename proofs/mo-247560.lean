import OMAStatements.S_mo_247560
import Mathlib

open OMA.S_mo_247560

theorem OMA.solution : type_of% @OMA.S_mo_247560.main := by
  have im (t : TopologicalSpace Prop) (A : Set Prop) : A ∈ images t ↔ A.Nonempty := by
    let _ := t
    refine ⟨fun ⟨f, _, hf⟩ => hf ▸ ⟨f True, True, rfl⟩, fun ⟨p, hp⟩ => ?_⟩
    by_cases hA : A = Set.univ
    · exact ⟨id, continuous_id, by simp [hA]⟩
    · refine ⟨fun _ => p, continuous_const, Set.ext fun q => ⟨by rintro ⟨_, rfl⟩; exact hp, fun hq => ?_⟩⟩
      simp only [Set.mem_range, exists_const]
      by_contra hn; apply hA; ext r; simp only [Set.mem_univ, iff_true]
      by_cases hr : r <;> by_cases hp' : p <;> by_cases hq' : q <;> simp_all
  let D : Set (Prop × Prop) := {z | z.1 ↔ ¬z.2}
  refine ⟨Prop, ⊥, sierpinskiSpace, Set.ext fun A => (im _ A).trans (im _ A).symm, fun he => ?_⟩
  have hd : D ∈ images (square ⊥) := by
    let _ : TopologicalSpace Prop := ⊥; let _ : DiscreteTopology Prop := ⟨rfl⟩
    refine ⟨fun z => (z.1, ¬z.1), show Continuous fun z : Prop × Prop => (z.1, ¬z.1) from continuous_of_discreteTopology,
      Set.ext fun ⟨p, q⟩ => ⟨by rintro ⟨⟨r, _⟩, ⟨⟩⟩; change r ↔ ¬¬r; tauto, fun h => ⟨(p, False), Prod.ext rfl (propext ?_)⟩⟩⟩
    change p ↔ ¬q at h; tauto
  obtain ⟨f, hf, hr⟩ := he ▸ hd
  let _ : TopologicalSpace Prop := sierpinskiSpace
  have low (p) : p ⤳ False := by simp [specializes_iff_nhds]
  have bel (z) : f z ⤳ f (False, False) := ((low z.1).prod (low z.2)).map hf
  have neg (p) (h : False ⤳ p) : ¬p := fun hp => by
    simpa using h.mem_open isOpen_singleton_true (propext (iff_true_intro hp))
  obtain ⟨a, ha⟩ : (True, False) ∈ Set.range f := by rw [hr]; decide
  obtain ⟨b, hb⟩ : (False, True) ∈ Set.range f := by rw [hr]; decide
  have h1 := (bel b).fst; rw [hb] at h1
  have h2 := (bel a).snd; rw [ha] at h2
  exact neg _ h1 ((hr ▸ Set.mem_range_self _).2 (neg _ h2))
