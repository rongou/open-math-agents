import OMAStatements.S_mo_324068

open OMA.S_mo_324068

theorem OMA.solution : type_of% @OMA.S_mo_324068.main := by
  intro X _ n p h1 h2 H _
  have key : ∀ f : X ≃ᵢ X, f = 1 := by
    intro f
    have hp : (fun i => f (p i)) = p := h1 _ (fun i j => f.dist_eq (p i) (p j))
    refine IsometryEquiv.ext fun x => h2 _ _ fun i => ?_
    calc dist (f x) (p i) = dist (f x) (f (p i)) := by rw [congrFun hp i]
      _ = dist x (p i) := f.dist_eq x (p i)
      _ = dist ((1 : X ≃ᵢ X) x) (p i) := rfl
  haveI : Subsingleton H := ⟨fun a b => Subtype.ext ((key a).trans (key b).symm)⟩
  exact { isPreconnected_univ := Set.subsingleton_of_subsingleton.isPreconnected,
          toNonempty := ⟨1⟩ }
