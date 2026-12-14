import OMAStatements.S_mo_191476

open OMA.S_mo_191476
open CategoryTheory

theorem OMA.solution : type_of% @OMA.S_mo_191476.main := by
  classical
  intro C _ A _ G H i p hi hp hex
  constructor
  · rintro ⟨s, hs⟩ x
    exact ⟨s.app x, congrArg (fun t : H ⟶ H => t.app x) hs, fun ℓ => s.naturality ℓ⟩
  · intro h
    let R : Setoid C :=
      { r := fun x y => Nonempty (x ⟶ y)
        iseqv := ⟨fun x => ⟨𝟙 x⟩, fun ⟨f⟩ => ⟨Groupoid.inv f⟩,
          fun ⟨f⟩ ⟨g⟩ => ⟨f ≫ g⟩⟩ }
    let q : C → Quotient R := Quotient.mk R
    let r (x : C) : C := (q x).out
    have hr (x : C) : Nonempty (r x ⟶ x) :=
      Quotient.exact (Quotient.out_eq (q x))
    let t (x : C) : r x ⟶ x := Classical.choice (hr x)
    let σ (x : C) : H.obj x ⟶ G.obj x := Classical.choose (h x)
    have hs (x : C) : σ x ≫ p.app x = 𝟙 (H.obj x) :=
      (Classical.choose_spec (h x)).1
    have hl (x : C) (ℓ : x ⟶ x) : H.map ℓ ≫ σ x = σ x ≫ G.map ℓ :=
      (Classical.choose_spec (h x)).2 ℓ
    have naturality (x y b b' : C) (k : x ⟶ y) (f : b ⟶ x) (g : b' ⟶ y)
        (e : b = b') :
        H.map k ≫ (H.map (Groupoid.inv g) ≫ σ b' ≫ G.map g) =
          (H.map (Groupoid.inv f) ≫ σ b ≫ G.map f) ≫ G.map k := by
      subst b'
      let ℓ : b ⟶ b := f ≫ k ≫ Groupoid.inv g
      have eh : H.map k ≫ H.map (Groupoid.inv g) =
          H.map (Groupoid.inv f) ≫ H.map ℓ := by
        rw [← H.map_comp, ← H.map_comp]
        simp [ℓ]
      have eg : G.map ℓ ≫ G.map g = G.map f ≫ G.map k := by
        rw [← G.map_comp, ← G.map_comp]
        simp [ℓ, Category.assoc]
      calc
        _ = H.map (Groupoid.inv f) ≫ (H.map ℓ ≫ σ b) ≫ G.map g := by
          simp only [← Category.assoc, ← eh]
        _ = H.map (Groupoid.inv f) ≫ (σ b ≫ G.map ℓ) ≫ G.map g := by
          rw [hl]
        _ = _ := by simp only [Category.assoc, eg]
    let s : H ⟶ G :=
      { app := fun x => H.map (Groupoid.inv (t x)) ≫ σ (r x) ≫ G.map (t x)
        naturality := by
          intro x y k
          have e : q x = q y := Quotient.sound ⟨k⟩
          exact naturality x y (r x) (r y) k (t x) (t y) (congrArg Quotient.out e) }
    refine ⟨s, ?_⟩
    apply NatTrans.ext
    funext x
    change (H.map (Groupoid.inv (t x)) ≫ σ (r x) ≫ G.map (t x)) ≫ p.app x =
      𝟙 (H.obj x)
    rw [Category.assoc, Category.assoc, p.naturality, ← Category.assoc (σ (r x)),
      hs, Category.id_comp, ← H.map_comp, Groupoid.inv_comp, H.map_id]
