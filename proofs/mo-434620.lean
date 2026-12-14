import OMAStatements.S_mo_434620

open OMA.S_mo_434620

theorem OMA.solution : type_of% @OMA.S_mo_434620.main := by
  intro W U V X f g p q ⟨hcomm, huniv⟩
  have hbase_g : ∀ w : W, cofiberIn g (g w) = cofiberBase g := by
    intro w
    exact (Quot.sound (show cofiberRel g none (some (g w)) from ⟨w, rfl⟩)).symm
  have hbase_p : ∀ u : U, cofiberIn p (p u) = cofiberBase p := by
    intro u
    exact (Quot.sound (show cofiberRel p none (some (p u)) from ⟨u, rfl⟩)).symm
  -- Forward map Φ : Cofiber g → Cofiber p
  let Φ_raw : Option V → Cofiber p
    | none => cofiberBase p
    | some v => cofiberIn p (q v)
  have hΦ_wd : ∀ a b : Option V, cofiberRel g a b → Φ_raw a = Φ_raw b := by
    intro a b hab
    cases a with
    | none =>
      cases b with
      | none => rfl
      | some v =>
        rcases hab with ⟨w, rfl⟩
        change cofiberBase p = cofiberIn p (q (g w))
        rw [← hcomm w, hbase_p]
    | some v₁ =>
      cases b with
      | none =>
        rcases hab with ⟨w, rfl⟩
        change cofiberIn p (q (g w)) = cofiberBase p
        rw [← hcomm w, hbase_p]
      | some v₂ =>
        rcases hab with rfl | ⟨⟨w₁, rfl⟩, ⟨w₂, rfl⟩⟩
        · rfl
        · change cofiberIn p (q (g w₁)) = cofiberIn p (q (g w₂))
          rw [← hcomm w₁, ← hcomm w₂, hbase_p, hbase_p]
  let Φ : Cofiber g → Cofiber p := Quot.lift Φ_raw hΦ_wd
  -- Backward map Ψ : Cofiber p → Cofiber g via the pushout universal property
  have hcompat : ∀ w : W, cofiberBase g = cofiberIn g (g w) := fun w => (hbase_g w).symm
  obtain ⟨h, ⟨hhp, hhq⟩, hh_uniq⟩ :=
    huniv (Cofiber g) (fun _ => cofiberBase g) (fun v => cofiberIn g v) hcompat
  let Ψ_raw : Option X → Cofiber g
    | none => cofiberBase g
    | some x => h x
  have hΨ_wd : ∀ a b : Option X, cofiberRel p a b → Ψ_raw a = Ψ_raw b := by
    intro a b hab
    cases a with
    | none =>
      cases b with
      | none => rfl
      | some x =>
        rcases hab with ⟨u, rfl⟩
        exact (hhp u).symm
    | some x₁ =>
      cases b with
      | none =>
        rcases hab with ⟨u, rfl⟩
        exact hhp u
      | some x₂ =>
        rcases hab with rfl | ⟨⟨u₁, rfl⟩, ⟨u₂, rfl⟩⟩
        · rfl
        · exact (hhp u₁).trans (hhp u₂).symm
  let Ψ : Cofiber p → Cofiber g := Quot.lift Ψ_raw hΨ_wd
  refine ⟨Φ, Ψ, rfl, rfl, fun _ => rfl, ?_, ?_⟩
  · -- Ψ ∘ Φ = id
    intro x
    refine Quot.inductionOn x ?_
    intro o
    cases o with
    | none => rfl
    | some v => exact hhq v
  · -- Φ ∘ Ψ = id
    have hcomp : ∀ x : X, Φ (h x) = cofiberIn p x := by
      have hcompat2 : ∀ w : W, cofiberBase p = cofiberIn p (q (g w)) := by
        intro w
        rw [← hcomm w, hbase_p]
      obtain ⟨k, ⟨_, _⟩, hk_uniq⟩ :=
        huniv (Cofiber p) (fun _ => cofiberBase p) (fun v => cofiberIn p (q v)) hcompat2
      have h1 : (fun x => Φ (h x)) = k := hk_uniq (fun x => Φ (h x)) ⟨
        fun u => by dsimp; rw [hhp u]; rfl,
        fun v => by dsimp; rw [hhq v]; rfl⟩
      have h2 : (fun x => cofiberIn p x) = k := hk_uniq (fun x => cofiberIn p x) ⟨
        fun u => hbase_p u,
        fun v => rfl⟩
      intro x
      exact congrFun (h1.trans h2.symm) x
    intro y
    refine Quot.inductionOn y ?_
    intro o
    cases o with
    | none => rfl
    | some x => exact hcomp x
