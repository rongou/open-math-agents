import OMAStatements.S_mo_308344
open OMA.S_mo_308344

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_308344.main) := by
  intro h
  let G : SimpleGraph (ULift Unit) := ⊥
  have hc : G.Connected := by
    constructor
    intro u v
    have huv : v = u := Subsingleton.elim _ _
    subst v
    exact SimpleGraph.Reachable.refl u
  have emptyDart (d : G.Dart) : False := d.adj
  have hr (d e : G.Dart) :
      InSameOrbit (1 : Equiv.Perm G.Dart) d e ↔ d.fst = e.fst :=
    (emptyDart d).elim
  let face : G.Dart → Fin 1 := fun _ => 0
  have hn : ¬ Function.Surjective face := by
    intro hs
    obtain ⟨d, _⟩ := hs 0
    exact emptyDart d
  obtain ⟨_, dart, _, _⟩ := (h G hc 1 hr 1 (by decide) face).mp
    (fun hs _ _ => (hn hs).elim)
  exact emptyDart (dart 0)
