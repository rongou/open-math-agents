import OMAStatements.S_mo_379275

namespace OMA.S_mo_379275.Proof

open OMA.S_mo_379275

/-! ## Section 1: Basic Preadditive & Triangulated Category Lemmas -/

private theorem add_right_neg (T : PreadditiveCat) {X Y : T.Obj} (f : T.Hom X Y) :
    T.add f (T.neg f) = T.zero X Y := by
  rw [T.add_comm, T.add_left_neg]

private theorem add_left_cancel (T : PreadditiveCat) {X Y : T.Obj} {f g h : T.Hom X Y}
    (heq : T.add f g = T.add f h) : g = h := by
  calc g = T.add (T.zero X Y) g := (T.zero_add g).symm
    _ = T.add (T.add (T.neg f) f) g := by rw [T.add_left_neg]
    _ = T.add (T.neg f) (T.add f g) := T.add_assoc _ _ _
    _ = T.add (T.neg f) (T.add f h) := by rw [heq]
    _ = T.add (T.add (T.neg f) f) h := (T.add_assoc _ _ _).symm
    _ = T.add (T.zero X Y) h := by rw [T.add_left_neg]
    _ = h := T.zero_add h

private theorem neg_zero (T : PreadditiveCat) (X Y : T.Obj) :
    T.neg (T.zero X Y) = T.zero X Y := by
  apply add_left_cancel T (f := T.zero X Y)
  rw [add_right_neg, T.zero_add]

private theorem eq_of_add_neg_eq_zero (T : PreadditiveCat) {X Y : T.Obj} {f g : T.Hom X Y}
    (h : T.add f (T.neg g) = T.zero X Y) : f = g := by
  calc f = T.add f (T.zero X Y) := (T.add_zero f).symm
    _ = T.add f (T.add (T.neg g) g) := by rw [T.add_left_neg]
    _ = T.add (T.add f (T.neg g)) g := (T.add_assoc _ _ _).symm
    _ = T.add (T.zero X Y) g := by rw [h]
    _ = g := T.zero_add g

private theorem comp_zero (T : PreadditiveCat) {X Y Z : T.Obj} (g : T.Hom Y Z) :
    T.comp g (T.zero X Y) = T.zero X Z := by
  apply add_left_cancel T (f := T.comp g (T.zero X Y))
  rw [← T.comp_add, T.zero_add, T.add_zero]

private theorem zero_comp (T : PreadditiveCat) {X Y Z : T.Obj} (f : T.Hom X Y) :
    T.comp (T.zero Y Z) f = T.zero X Z := by
  apply add_left_cancel T (f := T.comp (T.zero Y Z) f)
  rw [← T.add_comp, T.zero_add, T.add_zero]

private theorem comp_neg (T : PreadditiveCat) {X Y Z : T.Obj} (g : T.Hom Y Z) (f : T.Hom X Y) :
    T.comp g (T.neg f) = T.neg (T.comp g f) := by
  apply add_left_cancel T (f := T.comp g f)
  rw [← T.comp_add, add_right_neg, comp_zero, add_right_neg]

private theorem neg_comp (T : PreadditiveCat) {X Y Z : T.Obj} (g : T.Hom Y Z) (f : T.Hom X Y) :
    T.comp (T.neg g) f = T.neg (T.comp g f) := by
  apply add_left_cancel T (f := T.comp g f)
  rw [← T.add_comp, add_right_neg, zero_comp, add_right_neg]

private theorem map_zero {T : PreadditiveCat} (S : AdditiveAuto T) (X Y : T.Obj) :
    S.map (T.zero X Y) = T.zero (S.obj X) (S.obj Y) := by
  apply add_left_cancel T (f := S.map (T.zero X Y))
  rw [← S.map_add, T.zero_add, T.add_zero]

private theorem map_inj {T : PreadditiveCat} (S : AdditiveAuto T) {X Y : T.Obj} {f g : T.Hom X Y}
    (h : S.map f = S.map g) : f = g := by
  have := congrArg S.invMap h
  rwa [S.inv_map, S.inv_map] at this

/-- For any object `W`, the triangle `0 --0--> W --id--> W --0--> S 0` is distinguished. -/
private theorem zero_id_dist (TC : TriangulatedCat) (W : TC.T.Obj) :
    TC.dist ⟨TC.T.zeroObj, W, W,
      TC.T.zero TC.T.zeroObj W, TC.T.id W, TC.T.zero W (TC.S.obj TC.T.zeroObj)⟩ := by
  let t : Triangle TC.T TC.S :=
    ⟨TC.T.zeroObj, W, W, TC.T.zero TC.T.zeroObj W, TC.T.id W, TC.T.zero W (TC.S.obj TC.T.zeroObj)⟩
  rw [TC.tr2 t]
  have hiso : TriangleIso (idTriangle TC.T TC.S W) (rotateTriangle t) := {
    fwd := {
      u := TC.T.id W
      v := TC.T.id W
      w := TC.T.zero TC.T.zeroObj (TC.S.obj TC.T.zeroObj)
      comm₁ := rfl
      comm₂ := by dsimp [idTriangle, rotateTriangle, t]; rw [zero_comp, TC.T.comp_id]
      comm₃ := by
        dsimp [idTriangle, rotateTriangle, t]
        rw [comp_zero, map_zero, neg_zero, zero_comp]
    }
    bwd := {
      u := TC.T.id W
      v := TC.T.id W
      w := TC.T.zero (TC.S.obj TC.T.zeroObj) TC.T.zeroObj
      comm₁ := rfl
      comm₂ := by
        dsimp [idTriangle, rotateTriangle, t]
        exact (TC.T.hom_to_zero _ _).trans (TC.T.hom_to_zero _ _).symm
      comm₃ := by
        dsimp [idTriangle, rotateTriangle, t]
        rw [map_zero, neg_zero, comp_zero, zero_comp]
    }
    u_left := TC.T.id_comp _
    u_right := TC.T.id_comp _
    v_left := TC.T.id_comp _
    v_right := TC.T.id_comp _
    w_left := by
      dsimp [idTriangle, rotateTriangle, t]
      exact (TC.T.hom_from_zero _ _).trans (TC.T.hom_from_zero _ _).symm
    w_right := by
      dsimp [idTriangle, rotateTriangle, t]
      have hz : TC.T.id (TC.S.obj TC.T.zeroObj) = TC.T.zero _ _ := by
        rw [← TC.S.map_id, TC.T.hom_from_zero _ (TC.T.id TC.T.zeroObj), map_zero]
      rw [hz, comp_zero]
  }
  exact TC.tr1_iso hiso (TC.tr1_id W)

/-- Contravariant cohomological exactness: if `X --f--> Y --g--> Z --h--> S X` is distinguished
and `k ∘ g = 0`, then `k` factors through `h : Z → S X`. -/
private theorem cohom_exact_contra (TC : TriangulatedCat)
    {X Y Z W : TC.T.Obj} (f : TC.T.Hom X Y) (g : TC.T.Hom Y Z) (h : TC.T.Hom Z (TC.S.obj X))
    (hdist : TC.dist ⟨X, Y, Z, f, g, h⟩)
    (k : TC.T.Hom Z W) (hk : TC.T.comp k g = TC.T.zero Y W) :
    ∃ u : TC.T.Hom (TC.S.obj X) W, TC.T.comp u h = k := by
  have hrot : TC.dist (rotateTriangle ⟨X, Y, Z, f, g, h⟩) := (TC.tr2 _).mp hdist
  have hW : TC.dist ⟨TC.T.zeroObj, W, W,
      TC.T.zero TC.T.zeroObj W, TC.T.id W, TC.T.zero W (TC.S.obj TC.T.zeroObj)⟩ :=
    zero_id_dist TC W
  have hsq : TC.T.comp k g = TC.T.comp (TC.T.zero TC.T.zeroObj W) (TC.T.zero Y TC.T.zeroObj) := by
    rw [hk, comp_zero]
  rcases TC.tr3 hrot hW (TC.T.zero Y TC.T.zeroObj) k hsq with ⟨u, hu, _⟩
  refine ⟨u, ?_⟩
  dsimp [rotateTriangle] at hu
  rw [TC.T.id_comp] at hu
  exact hu

/-! ## Section 2: Clause 1 — Universal Counterexample to the Naive 3x3 Lemma -/

private theorem clause1_counterexample (TC : TriangulatedCat) (V : TC.T.Obj)
    (hV : TC.T.id V ≠ TC.T.zero V V) :
    ∃ D : Diagram3x3 TC,
      TC.dist D.row1 ∧ TC.dist D.row2 ∧
      TC.dist D.col1 ∧ TC.dist D.col2 ∧ TC.dist D.col3 ∧
      TC.T.comp (TC.S.map D.h₁) D.c₃ = TC.T.comp (TC.S.map D.a₃) D.h₃ ∧
      TC.T.comp D.g₃ D.f₃ = TC.T.zero D.A₃ D.C₃ ∧
      TC.T.comp D.h₃ D.g₃ = TC.T.zero D.B₃ (TC.S.obj D.A₃) ∧
      ¬ TC.dist D.row3 := by
  let SV := TC.S.obj V
  let Z0 := TC.T.zeroObj
  let SZ0 := TC.S.obj Z0
  let D : Diagram3x3 TC := {
    A₁ := V, B₁ := V, C₁ := Z0
    A₂ := V, B₂ := Z0, C₂ := SV
    A₃ := Z0, B₃ := SV, C₃ := SV
    f₁ := TC.T.id V
    g₁ := TC.T.zero V Z0
    h₁ := TC.T.zero Z0 SV
    f₂ := TC.T.zero V Z0
    g₂ := TC.T.zero Z0 SV
    h₂ := TC.T.neg (TC.S.map (TC.T.id V))
    f₃ := TC.T.zero Z0 SV
    g₃ := TC.T.zero SV SV
    h₃ := TC.T.zero SV SZ0
    a₁ := TC.T.id V
    a₂ := TC.T.zero V Z0
    a₃ := TC.T.zero Z0 SV
    b₁ := TC.T.zero V Z0
    b₂ := TC.T.zero Z0 SV
    b₃ := TC.T.neg (TC.S.map (TC.T.id V))
    c₁ := TC.T.zero Z0 SV
    c₂ := TC.T.id SV
    c₃ := TC.T.zero SV SZ0
    sq11 := by rw [zero_comp]
    sq12 := by rw [zero_comp]
    sq13 := by rw [comp_zero, comp_zero]
    sq21 := by rw [comp_zero]
    sq22 := by rw [comp_zero, zero_comp]
    sq23 := by rw [map_zero, zero_comp, zero_comp]
    sq31 := by rw [comp_zero, comp_zero]
    sq32 := by rw [map_zero, zero_comp, comp_zero]
    sq33_anti := by rw [comp_zero, neg_zero]
  }
  have hrow1 : TC.dist D.row1 := TC.tr1_id V
  have hrow2 : TC.dist D.row2 := (TC.tr2 (idTriangle TC.T TC.S V)).mp (TC.tr1_id V)
  have hcol1 : TC.dist D.col1 := TC.tr1_id V
  have hcol2 : TC.dist D.col2 := (TC.tr2 (idTriangle TC.T TC.S V)).mp (TC.tr1_id V)
  have hcol3 : TC.dist D.col3 := zero_id_dist TC SV
  have hnot : ¬ TC.dist D.row3 := by
    intro hdist3
    have hsq : TC.T.comp (TC.T.id SV) D.row3.f = TC.T.comp D.col3.f (TC.T.zero Z0 Z0) := by
      dsimp [D, Diagram3x3.row3, Diagram3x3.col3]
      rw [comp_zero, comp_zero]
    rcases TC.tr3 hdist3 hcol3 (TC.T.zero Z0 Z0) (TC.T.id SV) hsq with ⟨w, hw, _⟩
    change TC.T.Hom SV SV at w
    change TC.T.comp w (TC.T.zero SV SV) = TC.T.comp (TC.T.id SV) (TC.T.id SV) at hw
    rw [comp_zero, TC.T.id_comp] at hw
    have hidSV : TC.S.map (TC.T.id V) = TC.S.map (TC.T.zero V V) := by
      rw [TC.S.map_id, map_zero]
      exact hw.symm
    exact hV (map_inj TC.S hidSV)
  refine ⟨D, hrow1, hrow2, hcol1, hcol2, hcol3, ?_, ?_, ?_, hnot⟩
  · rfl
  · dsimp [D]; rw [comp_zero]
  · dsimp [D]; rw [comp_zero]

/-! ## Section 3: Clause 2 — Genuine Triangulated 3x3 Lemma (May Lemma 2.6) -/

private theorem clause2_triangulated_3x3 (TC : TriangulatedCat)
    {A₁ B₁ C₁ A₂ B₂ C₂ A₃ B₃ : TC.T.Obj}
    (f₁ : TC.T.Hom A₁ B₁) (g₁ : TC.T.Hom B₁ C₁) (h₁ : TC.T.Hom C₁ (TC.S.obj A₁))
    (f₂ : TC.T.Hom A₂ B₂) (g₂ : TC.T.Hom B₂ C₂) (h₂ : TC.T.Hom C₂ (TC.S.obj A₂))
    (a₁ : TC.T.Hom A₁ A₂) (a₂ : TC.T.Hom A₂ A₃) (a₃ : TC.T.Hom A₃ (TC.S.obj A₁))
    (b₁ : TC.T.Hom B₁ B₂) (b₂ : TC.T.Hom B₂ B₃) (b₃ : TC.T.Hom B₃ (TC.S.obj B₁))
    (hsq : TC.T.comp b₁ f₁ = TC.T.comp f₂ a₁)
    (hrow1 : TC.dist ⟨A₁, B₁, C₁, f₁, g₁, h₁⟩)
    (hrow2 : TC.dist ⟨A₂, B₂, C₂, f₂, g₂, h₂⟩)
    (hcol1 : TC.dist ⟨A₁, A₂, A₃, a₁, a₂, a₃⟩)
    (hcol2 : TC.dist ⟨B₁, B₂, B₃, b₁, b₂, b₃⟩) :
    ∃ D : Diagram3x3 TC,
      D.row1 = ⟨A₁, B₁, C₁, f₁, g₁, h₁⟩ ∧
      D.row2 = ⟨A₂, B₂, C₂, f₂, g₂, h₂⟩ ∧
      D.col1 = ⟨A₁, A₂, A₃, a₁, a₂, a₃⟩ ∧
      D.col2 = ⟨B₁, B₂, B₃, b₁, b₂, b₃⟩ ∧
      TC.dist D.row3 ∧ TC.dist D.col3 := by
  rcases TC.tr1_cone (TC.T.comp b₁ f₁) with ⟨W, q, r, hW⟩
  rcases TC.tr4 f₁ b₁ g₁ h₁ b₂ b₃ q r hrow1 hcol2 hW with
    ⟨u₁, v₁, hoct1, ho1_1, ho1_2, ho1_3, ho1_4⟩
  have hW' : TC.dist ⟨A₁, B₂, W, TC.T.comp f₂ a₁, q, r⟩ := by rwa [← hsq]
  rcases TC.tr4 a₁ f₂ a₂ a₃ g₂ h₂ q r hcol1 hrow2 hW' with
    ⟨u₂, v₂, hoct2, ho2_1, ho2_2, ho2_3, ho2_4⟩
  let f₃ : TC.T.Hom A₃ B₃ := TC.T.comp v₁ u₂
  rcases TC.tr1_cone f₃ with ⟨C₃, g₃, h₃, hrow3⟩
  have hoct1_rot : TC.dist (rotateTriangle ⟨C₁, W, B₃, u₁, v₁, TC.T.comp (TC.S.map g₁) b₃⟩) :=
    (TC.tr2 _).mp hoct1
  rcases TC.tr4 u₂ v₁ v₂ (TC.T.comp (TC.S.map a₂) h₂)
      (TC.T.comp (TC.S.map g₁) b₃) (TC.T.neg (TC.S.map u₁))
      g₃ h₃ hoct2 hoct1_rot hrow3 with
    ⟨c₂, c₃, hoct3, ho3_1, ho3_2, ho3_3, ho3_4⟩
  let c₁ : TC.T.Hom C₁ C₂ := TC.T.comp v₂ u₁
  have hrot_col3 : rotateTriangle ⟨C₁, C₂, C₃, c₁, c₂, c₃⟩ =
      ⟨C₂, C₃, TC.S.obj C₁, c₂, c₃, TC.T.comp (TC.S.map v₂) (TC.T.neg (TC.S.map u₁))⟩ := by
    dsimp [rotateTriangle, c₁]
    congr 1
    rw [comp_neg, ← TC.S.map_comp]
  have hcol3 : TC.dist ⟨C₁, C₂, C₃, c₁, c₂, c₃⟩ := by
    rw [TC.tr2, hrot_col3]
    exact hoct3
  let D : Diagram3x3 TC := {
    A₁ := A₁, B₁ := B₁, C₁ := C₁
    A₂ := A₂, B₂ := B₂, C₂ := C₂
    A₃ := A₃, B₃ := B₃, C₃ := C₃
    f₁ := f₁, g₁ := g₁, h₁ := h₁
    f₂ := f₂, g₂ := g₂, h₂ := h₂
    f₃ := f₃, g₃ := g₃, h₃ := h₃
    a₁ := a₁, a₂ := a₂, a₃ := a₃
    b₁ := b₁, b₂ := b₂, b₃ := b₃
    c₁ := c₁, c₂ := c₂, c₃ := c₃
    sq11 := hsq
    sq12 := by
      calc TC.T.comp (TC.T.comp v₂ u₁) g₁
          = TC.T.comp v₂ (TC.T.comp u₁ g₁) := TC.T.comp_assoc _ _ _
        _ = TC.T.comp v₂ (TC.T.comp q b₁) := by rw [ho1_1]
        _ = TC.T.comp (TC.T.comp v₂ q) b₁ := (TC.T.comp_assoc _ _ _).symm
        _ = TC.T.comp g₂ b₁ := by rw [ho2_3]
    sq13 := by
      calc TC.T.comp (TC.S.map a₁) h₁
          = TC.T.comp (TC.S.map a₁) (TC.T.comp r u₁) := by rw [ho1_2]
        _ = TC.T.comp (TC.T.comp (TC.S.map a₁) r) u₁ := (TC.T.comp_assoc _ _ _).symm
        _ = TC.T.comp (TC.T.comp h₂ v₂) u₁ := by rw [← ho2_4]
        _ = TC.T.comp h₂ (TC.T.comp v₂ u₁) := TC.T.comp_assoc _ _ _
    sq21 := by
      calc TC.T.comp b₂ f₂
          = TC.T.comp (TC.T.comp v₁ q) f₂ := by rw [← ho1_3]
        _ = TC.T.comp v₁ (TC.T.comp q f₂) := TC.T.comp_assoc _ _ _
        _ = TC.T.comp v₁ (TC.T.comp u₂ a₂) := by rw [← ho2_1]
        _ = TC.T.comp (TC.T.comp v₁ u₂) a₂ := (TC.T.comp_assoc _ _ _).symm
    sq22 := by
      calc TC.T.comp c₂ g₂
          = TC.T.comp c₂ (TC.T.comp v₂ q) := by rw [← ho2_3]
        _ = TC.T.comp (TC.T.comp c₂ v₂) q := (TC.T.comp_assoc _ _ _).symm
        _ = TC.T.comp (TC.T.comp g₃ v₁) q := by rw [ho3_1]
        _ = TC.T.comp g₃ (TC.T.comp v₁ q) := TC.T.comp_assoc _ _ _
        _ = TC.T.comp g₃ b₂ := by rw [ho1_3]
    sq23 := ho3_2.symm
    sq31 := by
      calc TC.T.comp (TC.S.map f₁) a₃
          = TC.T.comp (TC.S.map f₁) (TC.T.comp r u₂) := by rw [← ho2_2]
        _ = TC.T.comp (TC.T.comp (TC.S.map f₁) r) u₂ := (TC.T.comp_assoc _ _ _).symm
        _ = TC.T.comp (TC.T.comp b₃ v₁) u₂ := by rw [← ho1_4]
        _ = TC.T.comp b₃ (TC.T.comp v₁ u₂) := TC.T.comp_assoc _ _ _
    sq32 := ho3_3.symm
    sq33_anti := by
      have hneg_u1 : TC.T.comp (TC.S.map u₁) c₃ = TC.T.neg (TC.T.comp (TC.S.map u₂) h₃) := by
        have h1 : TC.T.neg (TC.T.comp (TC.S.map u₁) c₃) = TC.T.comp (TC.S.map u₂) h₃ := by
          rw [← neg_comp]; exact ho3_4
        apply add_left_cancel TC.T (f := TC.T.neg (TC.T.comp (TC.S.map u₁) c₃))
        rw [TC.T.add_left_neg, h1, add_right_neg]
      calc TC.T.comp (TC.S.map h₁) c₃
          = TC.T.comp (TC.S.map (TC.T.comp r u₁)) c₃ := by rw [← ho1_2]
        _ = TC.T.comp (TC.T.comp (TC.S.map r) (TC.S.map u₁)) c₃ := by rw [TC.S.map_comp]
        _ = TC.T.comp (TC.S.map r) (TC.T.comp (TC.S.map u₁) c₃) := TC.T.comp_assoc _ _ _
        _ = TC.T.comp (TC.S.map r) (TC.T.neg (TC.T.comp (TC.S.map u₂) h₃)) := by rw [hneg_u1]
        _ = TC.T.neg (TC.T.comp (TC.S.map r) (TC.T.comp (TC.S.map u₂) h₃)) := comp_neg _ _ _
        _ = TC.T.neg (TC.T.comp (TC.T.comp (TC.S.map r) (TC.S.map u₂)) h₃) := by rw [TC.T.comp_assoc]
        _ = TC.T.neg (TC.T.comp (TC.S.map (TC.T.comp r u₂)) h₃) := by rw [← TC.S.map_comp]
        _ = TC.T.neg (TC.T.comp (TC.S.map a₃) h₃) := by rw [ho2_2]
  }
  exact ⟨D, rfl, rfl, rfl, rfl, hrow3, hcol3⟩

/-! ## Section 4: Clause 3 — Hom-Vanishing Uniqueness & Middling-Goodness -/

private theorem clause3_hom_vanishing (TC : TriangulatedCat)
    {A₁ B₁ C₁ A₂ B₂ C₂ A₃ B₃ : TC.T.Obj}
    (f₁ : TC.T.Hom A₁ B₁) (g₁ : TC.T.Hom B₁ C₁) (h₁ : TC.T.Hom C₁ (TC.S.obj A₁))
    (f₂ : TC.T.Hom A₂ B₂) (g₂ : TC.T.Hom B₂ C₂) (h₂ : TC.T.Hom C₂ (TC.S.obj A₂))
    (a₁ : TC.T.Hom A₁ A₂) (a₂ : TC.T.Hom A₂ A₃) (a₃ : TC.T.Hom A₃ (TC.S.obj A₁))
    (b₁ : TC.T.Hom B₁ B₂) (b₂ : TC.T.Hom B₂ B₃) (b₃ : TC.T.Hom B₃ (TC.S.obj B₁))
    (hsq : TC.T.comp b₁ f₁ = TC.T.comp f₂ a₁)
    (hrow1 : TC.dist ⟨A₁, B₁, C₁, f₁, g₁, h₁⟩)
    (hrow2 : TC.dist ⟨A₂, B₂, C₂, f₂, g₂, h₂⟩)
    (hcol1 : TC.dist ⟨A₁, A₂, A₃, a₁, a₂, a₃⟩)
    (hcol2 : TC.dist ⟨B₁, B₂, B₃, b₁, b₂, b₃⟩)
    (hvan : ∀ u : TC.T.Hom (TC.S.obj A₁) C₂, u = TC.T.zero (TC.S.obj A₁) C₂) :
    (∀ c₁ c₁' : TC.T.Hom C₁ C₂,
      TC.T.comp c₁ g₁ = TC.T.comp g₂ b₁ →
      TC.T.comp c₁' g₁ = TC.T.comp g₂ b₁ →
      c₁ = c₁') ∧
    (∀ c₁ : TC.T.Hom C₁ C₂,
      TC.T.comp c₁ g₁ = TC.T.comp g₂ b₁ →
      TC.T.comp (TC.S.map a₁) h₁ = TC.T.comp h₂ c₁ →
      ∃ D : Diagram3x3 TC,
        D.row1 = ⟨A₁, B₁, C₁, f₁, g₁, h₁⟩ ∧
        D.row2 = ⟨A₂, B₂, C₂, f₂, g₂, h₂⟩ ∧
        D.col1 = ⟨A₁, A₂, A₃, a₁, a₂, a₃⟩ ∧
        D.col2 = ⟨B₁, B₂, B₃, b₁, b₂, b₃⟩ ∧
        HEq D.c₁ c₁ ∧ TC.dist D.row3 ∧ TC.dist D.col3) := by
  have huniq : ∀ c₁ c₁' : TC.T.Hom C₁ C₂,
      TC.T.comp c₁ g₁ = TC.T.comp g₂ b₁ →
      TC.T.comp c₁' g₁ = TC.T.comp g₂ b₁ →
      c₁ = c₁' := by
    intro c₁ c₁' hc₁ hc₁'
    have hdiff : TC.T.comp (TC.T.add c₁ (TC.T.neg c₁')) g₁ = TC.T.zero B₁ C₂ := by
      rw [TC.T.add_comp, neg_comp, hc₁, hc₁', add_right_neg]
    rcases cohom_exact_contra TC f₁ g₁ h₁ hrow1 _ hdiff with ⟨u, hu⟩
    rw [hvan u, zero_comp] at hu
    exact eq_of_add_neg_eq_zero TC.T hu.symm
  refine ⟨huniq, fun c₁ hc₁ _ => ?_⟩
  rcases clause2_triangulated_3x3 TC f₁ g₁ h₁ f₂ g₂ h₂ a₁ a₂ a₃ b₁ b₂ b₃
      hsq hrow1 hrow2 hcol1 hcol2 with
    ⟨D, hr1, hr2, hc1, hc2, hdist3, hdistc3⟩
  have hD_c1 : HEq D.c₁ c₁ := by
    rcases D with ⟨A₁', B₁', C₁', A₂', B₂', C₂', A₃', B₃', C₃',
      f₁', g₁', h₁', f₂', g₂', h₂', f₃', g₃', h₃',
      a₁', a₂', a₃', b₁', b₂', b₃', c₁', c₂', c₃',
      _, sq12, _, _, _, _, _, _, _⟩
    dsimp [Diagram3x3.row1, Diagram3x3.row2, Diagram3x3.col1, Diagram3x3.col2] at hr1 hr2 hc1 hc2
    cases hr1; cases hr2; cases hc1; cases hc2
    exact heq_of_eq (huniq c₁' c₁ sq12 hc₁)
  exact ⟨D, hr1, hr2, hc1, hc2, hD_c1, hdist3, hdistc3⟩

/-! ## Section 5: Clause 4 — Constructive Nontrivial Triangulated Category `FinVecF2` -/

private abbrev F2Vec (n : Nat) : Type := Fin n → Bool

private def f2Zero (n : Nat) : F2Vec n := fun _ => false

private def f2Add {n : Nat} (x y : F2Vec n) : F2Vec n := fun i => xor (x i) (y i)

private theorem f2Add_assoc {n : Nat} (x y z : F2Vec n) :
    f2Add (f2Add x y) z = f2Add x (f2Add y z) := by
  funext i; dsimp [f2Add]; cases x i <;> cases y i <;> cases z i <;> rfl

private theorem f2Add_zero {n : Nat} (x : F2Vec n) : f2Add x (f2Zero n) = x := by
  funext i; dsimp [f2Add, f2Zero]; cases x i <;> rfl

private theorem f2Zero_add {n : Nat} (x : F2Vec n) : f2Add (f2Zero n) x = x := by
  funext i; dsimp [f2Add, f2Zero]; cases x i <;> rfl

private theorem f2Add_self {n : Nat} (x : F2Vec n) : f2Add x x = f2Zero n := by
  funext i; dsimp [f2Add, f2Zero]; cases x i <;> rfl

private theorem f2Add_comm {n : Nat} (x y : F2Vec n) : f2Add x y = f2Add y x := by
  funext i; dsimp [f2Add]; cases x i <;> cases y i <;> rfl

private def f2Cons {n : Nat} (b : Bool) (v : F2Vec n) : F2Vec (n + 1) :=
  fun i => if h : i.1 = 0 then b else v ⟨i.1 - 1, by have := i.2; omega⟩

private def f2Head {n : Nat} (v : F2Vec (n + 1)) : Bool := v ⟨0, by omega⟩

private def f2Tail {n : Nat} (v : F2Vec (n + 1)) : F2Vec n :=
  fun i => v ⟨i.1 + 1, by have := i.2; omega⟩

private theorem f2Cons_head_tail {n : Nat} (v : F2Vec (n + 1)) :
    f2Cons (f2Head v) (f2Tail v) = v := by
  funext i
  dsimp [f2Cons, f2Head, f2Tail]
  rcases Decidable.em (i.1 = 0) with h | h
  · rw [dif_pos h]; congr 1; exact Fin.ext h.symm
  · rw [dif_neg h]; congr 1; apply Fin.ext; dsimp only; omega

private theorem f2Head_cons {n : Nat} (b : Bool) (v : F2Vec n) :
    f2Head (f2Cons b v) = b := rfl

private theorem f2Tail_cons {n : Nat} (b : Bool) (v : F2Vec n) :
    f2Tail (f2Cons b v) = v := by
  funext i; rfl

private theorem f2Cons_add {n : Nat} (b₁ b₂ : Bool) (v₁ v₂ : F2Vec n) :
    f2Add (f2Cons b₁ v₁) (f2Cons b₂ v₂) = f2Cons (xor b₁ b₂) (f2Add v₁ v₂) := by
  funext i
  dsimp [f2Add, f2Cons]
  rcases Decidable.em (i.1 = 0) with h | h
  · simp only [dif_pos h]
  · simp only [dif_neg h]

private theorem f2Cons_zero {n : Nat} : f2Cons false (f2Zero n) = f2Zero (n + 1) := by
  funext i
  dsimp [f2Cons, f2Zero]
  split <;> rfl

/-- Computable equality check on `F2Vec n`. -/
private def f2VecEq : {n : Nat} → F2Vec n → F2Vec n → Bool
  | 0, _, _ => true
  | _ + 1, x, y => (f2Head x == f2Head y) && f2VecEq (f2Tail x) (f2Tail y)

private theorem f2VecEq_true_iff : ∀ {n : Nat} (x y : F2Vec n),
    f2VecEq x y = true ↔ x = y
  | 0, x, y => by
    constructor
    · intro _; funext i; exact Fin.elim0 i
    · intro _; rfl
  | n + 1, x, y => by
    dsimp [f2VecEq]
    constructor
    · intro h
      have h1 : (f2Head x == f2Head y) = true := by
        cases h0 : (f2Head x == f2Head y) <;> simp_all
      have h2 : f2VecEq (f2Tail x) (f2Tail y) = true := by
        cases h0 : (f2Head x == f2Head y) <;> simp_all
      have hh : f2Head x = f2Head y := beq_iff_eq.mp h1
      have ht : f2Tail x = f2Tail y := (f2VecEq_true_iff _ _).mp h2
      rw [← f2Cons_head_tail x, ← f2Cons_head_tail y, hh, ht]
    · intro h
      subst h
      have h2 : f2VecEq (f2Tail x) (f2Tail x) = true := (f2VecEq_true_iff _ _).mpr rfl
      rw [h2]; cases f2Head x <;> rfl

/-- Constructive finite search over `F2Vec n`. -/
private def f2Find : (n : Nat) → (F2Vec n → Bool) → Option (F2Vec n)
  | 0, P => if P (f2Zero 0) then some (f2Zero 0) else none
  | n + 1, P =>
    match f2Find n (fun v => P (f2Cons false v)) with
    | some v => some (f2Cons false v)
    | none =>
      match f2Find n (fun v => P (f2Cons true v)) with
      | some v => some (f2Cons true v)
      | none => none

private theorem f2Find_some : ∀ {n : Nat} {P : F2Vec n → Bool} {v : F2Vec n},
    f2Find n P = some v → P v = true
  | 0, P, v, h => by
    dsimp [f2Find] at h
    rcases Decidable.em (P (f2Zero 0) = true) with hp | hp
    · rw [if_pos hp] at h; injection h with hv; subst hv; exact hp
    · rw [if_neg hp] at h; cases h
  | n + 1, P, v, h => by
    dsimp [f2Find] at h
    cases hf : f2Find n (fun w => P (f2Cons false w)) with
    | some w =>
      rw [hf] at h; injection h with hv; subst hv
      exact @f2Find_some n (fun w => P (f2Cons false w)) w hf
    | none =>
      rw [hf] at h
      cases ht : f2Find n (fun w => P (f2Cons true w)) with
      | some w =>
        rw [ht] at h; injection h with hv; subst hv
        exact @f2Find_some n (fun w => P (f2Cons true w)) w ht
      | none => rw [ht] at h; cases h

private theorem f2Find_none : ∀ {n : Nat} {P : F2Vec n → Bool},
    f2Find n P = none → ∀ v : F2Vec n, P v = false
  | 0, P, h, v => by
    dsimp [f2Find] at h
    have hv : v = f2Zero 0 := by funext i; exact Fin.elim0 i
    subst hv
    cases hp : P (f2Zero 0)
    · rfl
    · rw [hp] at h; cases h
  | n + 1, P, h, v => by
    dsimp [f2Find] at h
    cases hf : f2Find n (fun w => P (f2Cons false w)) with
    | some w => rw [hf] at h; cases h
    | none =>
      rw [hf] at h
      cases ht : f2Find n (fun w => P (f2Cons true w)) with
      | some w => rw [ht] at h; cases h
      | none =>
        rw [← f2Cons_head_tail v]
        cases f2Head v
        · exact @f2Find_none n (fun w => P (f2Cons false w)) hf (f2Tail v)
        · exact @f2Find_none n (fun w => P (f2Cons true w)) ht (f2Tail v)

/-- Linear maps `F₂^n → F₂^m`. -/
private structure F2Lin (n m : Nat) where
  toFun : F2Vec n → F2Vec m
  map_zero : toFun (f2Zero n) = f2Zero m
  map_add : ∀ x y : F2Vec n, toFun (f2Add x y) = f2Add (toFun x) (toFun y)

private theorem F2Lin.ext {n m : Nat} {f g : F2Lin n m}
    (h : ∀ x, f.toFun x = g.toFun x) : f = g := by
  cases f; cases g; congr 1; funext x; exact h x

private def f2LinZero (n m : Nat) : F2Lin n m :=
  ⟨fun _ => f2Zero m, rfl, fun _ _ => (f2Add_zero _).symm⟩

private def f2LinAdd {n m : Nat} (f g : F2Lin n m) : F2Lin n m :=
  ⟨fun x => f2Add (f.toFun x) (g.toFun x),
   by rw [f.map_zero, g.map_zero, f2Add_zero],
   fun x y => by
     rw [f.map_add, g.map_add, f2Add_assoc, ← f2Add_assoc (f.toFun y),
         f2Add_comm (f.toFun y) (g.toFun x), f2Add_assoc, ← f2Add_assoc]⟩

private def f2LinId (n : Nat) : F2Lin n n :=
  ⟨fun x => x, rfl, fun _ _ => rfl⟩

private def f2LinComp {a b c : Nat} (g : F2Lin b c) (f : F2Lin a b) : F2Lin a c :=
  ⟨fun x => g.toFun (f.toFun x),
   by rw [f.map_zero, g.map_zero],
   fun x y => by rw [f.map_add, g.map_add]⟩

/-- Constructive isomorphism of any decidable `F₂`-subspace `P ⊆ F₂^n` with `F₂^d`. -/
private structure SubspaceSplit (n : Nat) (P : F2Vec n → Bool) where
  dim : Nat
  inc : F2Lin dim n
  proj : F2Lin n dim
  proj_inc : ∀ u, proj.toFun (inc.toFun u) = u
  inc_mem : ∀ u, P (inc.toFun u) = true
  mem_proj : ∀ v, P v = true → inc.toFun (proj.toFun v) = v

private def buildSubspaceSplit : (n : Nat) → (P : F2Vec n → Bool) →
    P (f2Zero n) = true →
    (∀ x y, P x = true → P y = true → P (f2Add x y) = true) →
    SubspaceSplit n P
  | 0, P, h0, _ => {
      dim := 0
      inc := f2LinId 0
      proj := f2LinId 0
      proj_inc := fun _ => rfl
      inc_mem := fun u => by
        have hu : u = f2Zero 0 := by funext i; exact Fin.elim0 i
        rw [f2LinId, hu]; exact h0
      mem_proj := fun _ _ => rfl
    }
  | n + 1, P, h0, hadd =>
    let P0 : F2Vec n → Bool := fun v => P (f2Cons false v)
    have h0' : P0 (f2Zero n) = true := by dsimp [P0]; rw [f2Cons_zero]; exact h0
    have hadd' : ∀ x y, P0 x = true → P0 y = true → P0 (f2Add x y) = true := by
      intro x y hx hy; dsimp [P0]
      have := hadd (f2Cons false x) (f2Cons false y) hx hy
      rwa [f2Cons_add] at this
    let sp0 := buildSubspaceSplit n P0 h0' hadd'
    match hf : f2Find n (fun w => P (f2Cons true w)) with
    | none => {
        dim := sp0.dim
        inc := {
          toFun := fun u => f2Cons false (sp0.inc.toFun u)
          map_zero := by rw [sp0.inc.map_zero, f2Cons_zero]
          map_add := fun x y => by rw [sp0.inc.map_add, f2Cons_add]; rfl
        }
        proj := {
          toFun := fun v => sp0.proj.toFun (f2Tail v)
          map_zero := sp0.proj.map_zero
          map_add := fun x y => sp0.proj.map_add (f2Tail x) (f2Tail y)
        }
        proj_inc := fun u => by dsimp only; rw [f2Tail_cons, sp0.proj_inc]
        inc_mem := fun u => sp0.inc_mem u
        mem_proj := fun v hv => by
          dsimp only
          have hh : f2Head v = false := by
            cases hb : f2Head v
            · rfl
            · have hfalse := @f2Find_none n (fun w => P (f2Cons true w)) hf (f2Tail v)
              rw [← f2Cons_head_tail v, hb] at hv
              rw [hv] at hfalse; cases hfalse
          have ht : P0 (f2Tail v) = true := by
            dsimp [P0]; rw [← hh, f2Cons_head_tail]; exact hv
          rw [sp0.mem_proj (f2Tail v) ht, ← hh, f2Cons_head_tail]
      }
    | some w0 =>
      have hw0 : P (f2Cons true w0) = true :=
        @f2Find_some n (fun w => P (f2Cons true w)) w0 hf
      {
        dim := sp0.dim + 1
        inc := {
          toFun := fun u =>
            let b := f2Head u
            let r := sp0.inc.toFun (f2Tail u)
            f2Cons b (if b then f2Add w0 r else r)
          map_zero := by
            change f2Cons false (sp0.inc.toFun (f2Zero sp0.dim)) = f2Zero (n + 1)
            rw [sp0.inc.map_zero, f2Cons_zero]
          map_add := fun x y => by
            dsimp only
            have hH : f2Head (f2Add x y) = xor (f2Head x) (f2Head y) := rfl
            have hT : f2Tail (f2Add x y) = f2Add (f2Tail x) (f2Tail y) := rfl
            rw [hH, hT, sp0.inc.map_add, f2Cons_add]
            congr 1
            cases f2Head x <;> cases f2Head y <;>
              simp only [Bool.xor_false, Bool.xor_true, Bool.not_false, Bool.not_true,
                         Bool.false_eq_true, ↓reduceIte]
            · rw [f2Add_comm (sp0.inc.toFun (f2Tail x)) (f2Add w0 _),
                  ← f2Add_assoc, f2Add_assoc w0,
                  f2Add_comm (sp0.inc.toFun (f2Tail x)) (sp0.inc.toFun (f2Tail y)),
                  ← f2Add_assoc]
            · rw [f2Add_assoc]
            · rw [f2Add_assoc, ← f2Add_assoc (sp0.inc.toFun (f2Tail x)) w0,
                  f2Add_comm (sp0.inc.toFun (f2Tail x)) w0, ← f2Add_assoc,
                  ← f2Add_assoc w0 w0, f2Add_self, f2Zero_add]
        }
        proj := {
          toFun := fun v =>
            let b := f2Head v
            let t := f2Tail v
            f2Cons b (sp0.proj.toFun (if b then f2Add t w0 else t))
          map_zero := by
            change f2Cons false (sp0.proj.toFun (f2Zero n)) = f2Zero (sp0.dim + 1)
            rw [sp0.proj.map_zero, f2Cons_zero]
          map_add := fun x y => by
            dsimp only
            have hH : f2Head (f2Add x y) = xor (f2Head x) (f2Head y) := rfl
            have hT : f2Tail (f2Add x y) = f2Add (f2Tail x) (f2Tail y) := rfl
            rw [hH, hT, f2Cons_add]
            congr 1
            rw [← sp0.proj.map_add]
            congr 1
            cases f2Head x <;> cases f2Head y <;>
              simp only [Bool.xor_false, Bool.xor_true, Bool.not_false, Bool.not_true,
                         Bool.false_eq_true, ↓reduceIte]
            · rw [f2Add_assoc]
            · rw [f2Add_assoc, f2Add_comm (f2Tail y) w0, ← f2Add_assoc]
            · rw [f2Add_assoc, ← f2Add_assoc w0 (f2Tail y), f2Add_comm w0 (f2Tail y),
                  f2Add_assoc, f2Add_self, f2Add_zero]
        }
        proj_inc := fun u => by
          dsimp only
          rw [f2Head_cons, f2Tail_cons]
          cases hb : f2Head u
          · change f2Cons false (sp0.proj.toFun (sp0.inc.toFun (f2Tail u))) = u
            rw [sp0.proj_inc, ← hb, f2Cons_head_tail]
          · change f2Cons true (sp0.proj.toFun (f2Add (f2Add w0 (sp0.inc.toFun (f2Tail u))) w0)) = u
            rw [f2Add_comm w0 _, f2Add_assoc, f2Add_self, f2Add_zero,
                sp0.proj_inc, ← hb, f2Cons_head_tail]
        inc_mem := fun u => by
          dsimp only
          have hr : P (f2Cons false (sp0.inc.toFun (f2Tail u))) = true := sp0.inc_mem (f2Tail u)
          cases f2Head u
          · exact hr
          · have := hadd (f2Cons true w0) (f2Cons false (sp0.inc.toFun (f2Tail u))) hw0 hr
            rwa [f2Cons_add] at this
        mem_proj := fun v hv => by
          dsimp only
          rw [f2Head_cons, f2Tail_cons]
          cases hb : f2Head v
          · have ht : P0 (f2Tail v) = true := by
              dsimp [P0]; rw [← hb, f2Cons_head_tail]; exact hv
            change f2Cons false (sp0.inc.toFun (sp0.proj.toFun (f2Tail v))) = v
            rw [sp0.mem_proj _ ht, ← hb, f2Cons_head_tail]
          · have hv' : P (f2Cons true (f2Tail v)) = true := by
              have hveq : f2Cons true (f2Tail v) = v := by rw [← hb, f2Cons_head_tail]
              rw [hveq]; exact hv
            have ht : P0 (f2Add (f2Tail v) w0) = true := by
              dsimp [P0]
              have := hadd (f2Cons true (f2Tail v)) (f2Cons true w0) hv' hw0
              rwa [f2Cons_add] at this
            change f2Cons true (f2Add w0 (sp0.inc.toFun (sp0.proj.toFun (f2Add (f2Tail v) w0)))) = v
            rw [sp0.mem_proj _ ht, f2Add_comm (f2Tail v) w0, ← f2Add_assoc,
                f2Add_self, f2Zero_add, ← hb, f2Cons_head_tail]
      }

private def f2Pair {a b : Nat} (x : F2Vec a) (y : F2Vec b) : F2Vec (a + b) :=
  fun i => if h : i.1 < a then x ⟨i.1, h⟩ else y ⟨i.1 - a, by have := i.2; omega⟩

private def f2Fst {a b : Nat} (z : F2Vec (a + b)) : F2Vec a :=
  fun i => z ⟨i.1, by have := i.2; omega⟩

private def f2Snd {a b : Nat} (z : F2Vec (a + b)) : F2Vec b :=
  fun i => z ⟨a + i.1, by have := i.2; omega⟩

private theorem f2Fst_pair {a b : Nat} (x : F2Vec a) (y : F2Vec b) :
    f2Fst (f2Pair x y) = x := by
  funext i; dsimp [f2Fst, f2Pair]; rw [dif_pos i.2]

private theorem f2Snd_pair {a b : Nat} (x : F2Vec a) (y : F2Vec b) :
    f2Snd (f2Pair x y) = y := by
  funext i; dsimp [f2Snd, f2Pair]; rw [dif_neg (by omega)]
  congr 1; apply Fin.ext; dsimp only; omega

private theorem f2Pair_fst_snd {a b : Nat} (z : F2Vec (a + b)) :
    f2Pair (f2Fst z) (f2Snd z) = z := by
  funext i; dsimp [f2Pair, f2Fst, f2Snd]
  rcases Decidable.em (i.1 < a) with h | h
  · rw [dif_pos h]
  · rw [dif_neg h]; congr 1; apply Fin.ext; dsimp only; omega

private theorem f2Pair_add {a b : Nat} (x₁ x₂ : F2Vec a) (y₁ y₂ : F2Vec b) :
    f2Add (f2Pair x₁ y₁) (f2Pair x₂ y₂) = f2Pair (f2Add x₁ x₂) (f2Add y₁ y₂) := by
  funext i; dsimp [f2Add, f2Pair]
  rcases Decidable.em (i.1 < a) with h | h
  · simp only [dif_pos h]
  · simp only [dif_neg h]

private theorem f2Pair_zero {a b : Nat} : f2Pair (f2Zero a) (f2Zero b) = f2Zero (a + b) := by
  funext i; dsimp [f2Pair, f2Zero]
  split <;> rfl

private def f2Basis {n : Nat} (j : Fin n) : F2Vec n :=
  fun i => Nat.beq i.1 j.1

private def f2LinOfBasisAux {n m : Nat} (vals : Fin n → F2Vec m) :
    (k : Nat) → k ≤ n → F2Vec n → F2Vec m
  | 0, _, _ => f2Zero m
  | k + 1, hk, x =>
    let rest := f2LinOfBasisAux vals k (by omega) x
    if x ⟨k, by omega⟩ then f2Add (vals ⟨k, by omega⟩) rest else rest

private theorem f2LinOfBasisAux_zero {n m : Nat} (vals : Fin n → F2Vec m) :
    ∀ (k : Nat) (hk : k ≤ n), f2LinOfBasisAux vals k hk (f2Zero n) = f2Zero m
  | 0, _ => rfl
  | k + 1, hk => by
    dsimp [f2LinOfBasisAux, f2Zero]
    exact f2LinOfBasisAux_zero vals k (by omega)

private theorem f2LinOfBasisAux_add {n m : Nat} (vals : Fin n → F2Vec m) :
    ∀ (k : Nat) (hk : k ≤ n) (x y : F2Vec n),
      f2LinOfBasisAux vals k hk (f2Add x y) =
        f2Add (f2LinOfBasisAux vals k hk x) (f2LinOfBasisAux vals k hk y)
  | 0, _, _, _ => (f2Add_zero _).symm
  | k + 1, hk, x, y => by
    dsimp [f2LinOfBasisAux, f2Add]
    rw [f2LinOfBasisAux_add vals k (by omega) x y]
    rcases Bool.eq_false_or_eq_true (x ⟨k, by omega⟩) with hx | hx <;>
      rcases Bool.eq_false_or_eq_true (y ⟨k, by omega⟩) with hy | hy <;>
      simp only [hx, hy, Bool.xor_false, Bool.xor_true, Bool.not_false, Bool.not_true,
                 Bool.false_eq_true, ↓reduceIte]
    · rw [f2Add_assoc, ← f2Add_assoc (f2LinOfBasisAux vals k _ x),
          f2Add_comm (f2LinOfBasisAux vals k _ x) (vals ⟨k, _⟩),
          ← f2Add_assoc, ← f2Add_assoc (vals ⟨k, _⟩) (vals ⟨k, _⟩),
          f2Add_self, f2Zero_add]
    · rw [f2Add_assoc]
    · rw [f2Add_comm (f2LinOfBasisAux vals k _ x), ← f2Add_assoc, f2Add_comm]

private theorem f2LinOfBasisAux_comp {n m p : Nat} (g : F2Lin m p) (vals : Fin n → F2Vec m) :
    ∀ (k : Nat) (hk : k ≤ n) (x : F2Vec n),
      g.toFun (f2LinOfBasisAux vals k hk x) =
        f2LinOfBasisAux (fun j => g.toFun (vals j)) k hk x
  | 0, _, _ => g.map_zero
  | k + 1, hk, x => by
    dsimp [f2LinOfBasisAux]
    rcases Bool.eq_false_or_eq_true (x ⟨k, by omega⟩) with hx | hx <;>
      simp only [hx, Bool.false_eq_true, ↓reduceIte]
    · rw [g.map_add, f2LinOfBasisAux_comp g vals k (by omega) x]
    · exact f2LinOfBasisAux_comp g vals k (by omega) x

private theorem f2LinOfBasisAux_id {n : Nat} :
    ∀ (k : Nat) (hk : k ≤ n) (x : F2Vec n) (i : Fin n),
      (f2LinOfBasisAux f2Basis k hk x) i = if i.1 < k then x i else false
  | 0, _, _, _ => rfl
  | k + 1, hk, x, i => by
    dsimp [f2LinOfBasisAux]
    have ih := f2LinOfBasisAux_id k (Nat.le_of_succ_le hk) x i
    rcases Nat.lt_trichotomy i.1 k with hlt | heq | hgt
    · have hne : Nat.beq i.1 k = false := by cases h : Nat.beq i.1 k with | false => rfl | true => exact absurd (Nat.eq_of_beq_eq_true h) (Nat.ne_of_lt hlt)
      rw [if_pos (Nat.lt_succ_of_lt hlt)]
      cases x ⟨k, Nat.lt_of_succ_le hk⟩
      · simp only [Bool.false_eq_true, ↓reduceIte]; rw [ih, if_pos hlt]
      · simp only [↓reduceIte]; dsimp [f2Add, f2Basis]; rw [hne, ih, if_pos hlt]; cases x i <;> rfl
    · have hnotlt : ¬(i.1 < k) := fun h => Nat.lt_irrefl k (heq ▸ h)
      have hfin : i = ⟨k, Nat.lt_of_succ_le hk⟩ := Fin.ext heq
      have hlt1 : i.1 < k + 1 := heq ▸ Nat.lt_succ_self k
      rw [if_pos hlt1, hfin]
      cases x ⟨k, Nat.lt_of_succ_le hk⟩
      · simp only [Bool.false_eq_true, ↓reduceIte]; rw [← hfin, ih, if_neg hnotlt]
      · simp only [↓reduceIte]; dsimp [f2Add, f2Basis]; rw [Nat.beq_refl k, ← hfin, ih, if_neg hnotlt]; rfl
    · have hnotlt : ¬(i.1 < k) := Nat.not_lt.mpr (Nat.le_of_lt hgt)
      have hnotlt1 : ¬(i.1 < k + 1) := Nat.not_lt.mpr hgt
      have hne : Nat.beq i.1 k = false := by cases h : Nat.beq i.1 k with | false => rfl | true => exact absurd (Nat.eq_of_beq_eq_true h) (Nat.ne_of_gt hgt)
      rw [if_neg hnotlt1]
      cases x ⟨k, Nat.lt_of_succ_le hk⟩
      · simp only [Bool.false_eq_true, ↓reduceIte]; rw [ih, if_neg hnotlt]
      · simp only [↓reduceIte]; dsimp [f2Add, f2Basis]; rw [hne, ih, if_neg hnotlt]; rfl

private def f2LinOfBasis {n m : Nat} (vals : Fin n → F2Vec m) : F2Lin n m :=
  ⟨f2LinOfBasisAux vals n (Nat.le_refl n),
   f2LinOfBasisAux_zero vals n (Nat.le_refl n),
   f2LinOfBasisAux_add vals n (Nat.le_refl n)⟩

private theorem f2LinOfBasis_id_eq {n : Nat} (x : F2Vec n) :
    f2LinOfBasisAux f2Basis n (Nat.le_refl n) x = x := by
  funext i
  rw [f2LinOfBasisAux_id n (Nat.le_refl n) x i, if_pos i.2]

/-- Constructive linear section of any `f : F2Lin a b` on its image `im f`. -/
private def f2LinSection {a b : Nat} (f : F2Lin a b) :
    { s : F2Lin b a // ∀ y, (∃ x, f.toFun x = y) → f.toFun (s.toFun y) = y } :=
  let P : F2Vec b → Bool := fun y => (f2Find a (fun x => f2VecEq (f.toFun x) y)).isSome
  have hP_iff : ∀ y, P y = true ↔ ∃ x, f.toFun x = y := by
    intro y; dsimp [P]
    cases hf : f2Find a (fun x => f2VecEq (f.toFun x) y) with
    | none =>
      constructor
      · intro h; cases h
      · rintro ⟨x, hx⟩
        have hfalse := @f2Find_none a (fun x => f2VecEq (f.toFun x) y) hf x
        have htrue := (f2VecEq_true_iff (f.toFun x) y).mpr hx
        rw [htrue] at hfalse; cases hfalse
    | some x =>
      constructor
      · intro _
        exact ⟨x, (f2VecEq_true_iff _ _).mp (@f2Find_some a (fun x => f2VecEq (f.toFun x) y) x hf)⟩
      · intro _; rfl
  have hP0 : P (f2Zero b) = true := (hP_iff _).mpr ⟨f2Zero a, f.map_zero⟩
  have hPadd : ∀ y₁ y₂, P y₁ = true → P y₂ = true → P (f2Add y₁ y₂) = true := by
    intro y₁ y₂ h1 h2
    rcases (hP_iff _).mp h1 with ⟨x₁, hx₁⟩
    rcases (hP_iff _).mp h2 with ⟨x₂, hx₂⟩
    exact (hP_iff _).mpr ⟨f2Add x₁ x₂, by rw [f.map_add, hx₁, hx₂]⟩
  let sp := buildSubspaceSplit b P hP0 hPadd
  let vals : Fin sp.dim → F2Vec a := fun j =>
    match f2Find a (fun x => f2VecEq (f.toFun x) (sp.inc.toFun (f2Basis j))) with
    | some x => x
    | none => f2Zero a
  have hvals : ∀ j, f.toFun (vals j) = sp.inc.toFun (f2Basis j) := by
    intro j; dsimp [vals]
    cases hf : f2Find a (fun x => f2VecEq (f.toFun x) (sp.inc.toFun (f2Basis j))) with
    | some x =>
      exact (f2VecEq_true_iff _ _).mp
        (@f2Find_some a (fun x => f2VecEq (f.toFun x) (sp.inc.toFun (f2Basis j))) x hf)
    | none =>
      have hmem : P (sp.inc.toFun (f2Basis j)) = true := sp.inc_mem (f2Basis j)
      rcases (hP_iff _).mp hmem with ⟨x, hx⟩
      have hfalse := @f2Find_none a (fun x => f2VecEq (f.toFun x) (sp.inc.toFun (f2Basis j))) hf x
      have htrue := (f2VecEq_true_iff _ _).mpr hx
      rw [htrue] at hfalse; cases hfalse
  let s0 : F2Lin sp.dim a := f2LinOfBasis vals
  let s : F2Lin b a := f2LinComp s0 sp.proj
  ⟨s, fun y hy => by
    have hpy : P y = true := (hP_iff y).mpr hy
    have hcomp : ∀ u : F2Vec sp.dim, f.toFun (s0.toFun u) = sp.inc.toFun u := by
      intro u
      dsimp [s0, f2LinOfBasis]
      rw [f2LinOfBasisAux_comp]
      have : (fun j => f.toFun (vals j)) = (fun j => sp.inc.toFun (f2Basis j)) := funext hvals
      rw [this, ← f2LinOfBasisAux_comp sp.inc f2Basis, f2LinOfBasis_id_eq]
    dsimp [s, f2LinComp]
    rw [hcomp, sp.mem_proj y hpy]⟩

/-- Standalone exact 3-cycle predicate on `Nat` / `F2Lin`. -/
private def F2Exact3Raw {a b c : Nat} (f : F2Lin a b) (g : F2Lin b c) (h : F2Lin c a) : Prop :=
  (∀ x, g.toFun (f.toFun x) = f2Zero c) ∧
  (∀ y, g.toFun y = f2Zero c → ∃ x, f.toFun x = y) ∧
  (∀ y, h.toFun (g.toFun y) = f2Zero a) ∧
  (∀ z, h.toFun z = f2Zero a → ∃ y, g.toFun y = z) ∧
  (∀ z, f.toFun (h.toFun z) = f2Zero b) ∧
  (∀ x, f.toFun x = f2Zero b → ∃ z, h.toFun z = x)

private theorem f2_tr1_cone_raw {a b : Nat} (f : F2Lin a b) :
    ∃ (c : Nat) (u : F2Lin b c) (v : F2Lin c a), F2Exact3Raw f u v := by
  let Pim : F2Vec b → Bool := fun y => (f2Find a (fun x => f2VecEq (f.toFun x) y)).isSome
  have hPim_iff : ∀ y, Pim y = true ↔ ∃ x, f.toFun x = y := by
    intro y; dsimp [Pim]
    cases hf : f2Find a (fun x => f2VecEq (f.toFun x) y) with
    | none =>
      constructor
      · intro h; cases h
      · rintro ⟨x, hx⟩
        have hfalse := @f2Find_none a (fun x => f2VecEq (f.toFun x) y) hf x
        have htrue := (f2VecEq_true_iff _ _).mpr hx
        rw [htrue] at hfalse; cases hfalse
    | some x =>
      constructor
      · intro _
        exact ⟨x, (f2VecEq_true_iff _ _).mp (@f2Find_some a (fun x => f2VecEq (f.toFun x) y) x hf)⟩
      · intro _; rfl
  have hPim0 : Pim (f2Zero b) = true := (hPim_iff _).mpr ⟨f2Zero a, f.map_zero⟩
  have hPimAdd : ∀ y₁ y₂, Pim y₁ = true → Pim y₂ = true → Pim (f2Add y₁ y₂) = true := by
    intro y₁ y₂ h1 h2
    rcases (hPim_iff _).mp h1 with ⟨x₁, hx₁⟩
    rcases (hPim_iff _).mp h2 with ⟨x₂, hx₂⟩
    exact (hPim_iff _).mpr ⟨f2Add x₁ x₂, by rw [f.map_add, hx₁, hx₂]⟩
  let spIm := buildSubspaceSplit b Pim hPim0 hPimAdd
  let πIm : F2Lin b b := f2LinComp spIm.inc spIm.proj
  have hπIm_idemp : ∀ y, πIm.toFun (πIm.toFun y) = πIm.toFun y := fun y => by
    dsimp [πIm, f2LinComp]; rw [spIm.proj_inc]
  have hπIm_mem : ∀ y, Pim (πIm.toFun y) = true := fun y => spIm.inc_mem _
  have hπIm_fix : ∀ y, Pim y = true → πIm.toFun y = y := fun y hy => spIm.mem_proj y hy
  let Pc : F2Vec b → Bool := fun y => f2VecEq (πIm.toFun y) (f2Zero b)
  have hPc0 : Pc (f2Zero b) = true := (f2VecEq_true_iff _ _).mpr πIm.map_zero
  have hPcAdd : ∀ y₁ y₂, Pc y₁ = true → Pc y₂ = true → Pc (f2Add y₁ y₂) = true := by
    intro y₁ y₂ h1 h2
    have e1 := (f2VecEq_true_iff _ _).mp h1
    have e2 := (f2VecEq_true_iff _ _).mp h2
    exact (f2VecEq_true_iff _ _).mpr (by rw [πIm.map_add, e1, e2, f2Add_zero])
  let spC := buildSubspaceSplit b Pc hPc0 hPcAdd
  let Pk : F2Vec a → Bool := fun x => f2VecEq (f.toFun x) (f2Zero b)
  have hPk0 : Pk (f2Zero a) = true := (f2VecEq_true_iff _ _).mpr f.map_zero
  have hPkAdd : ∀ x₁ x₂, Pk x₁ = true → Pk x₂ = true → Pk (f2Add x₁ x₂) = true := by
    intro x₁ x₂ h1 h2
    have e1 := (f2VecEq_true_iff _ _).mp h1
    have e2 := (f2VecEq_true_iff _ _).mp h2
    exact (f2VecEq_true_iff _ _).mpr (by rw [f.map_add, e1, e2, f2Add_zero])
  let spK := buildSubspaceSplit a Pk hPk0 hPkAdd
  let u : F2Lin b (spC.dim + spK.dim) := {
    toFun := fun y => f2Pair (spC.proj.toFun (f2Add y (πIm.toFun y))) (f2Zero spK.dim)
    map_zero := by rw [πIm.map_zero, f2Add_zero, spC.proj.map_zero, f2Pair_zero]
    map_add := fun y₁ y₂ => by
      rw [πIm.map_add, f2Pair_add, f2Add_zero, ← spC.proj.map_add]
      congr 2
      rw [f2Add_assoc, ← f2Add_assoc y₂, f2Add_comm y₂ (πIm.toFun y₁), f2Add_assoc, ← f2Add_assoc]
  }
  let v : F2Lin (spC.dim + spK.dim) a := {
    toFun := fun z => spK.inc.toFun (f2Snd z)
    map_zero := spK.inc.map_zero
    map_add := fun z₁ z₂ => spK.inc.map_add (f2Snd z₁) (f2Snd z₂)
  }
  refine ⟨spC.dim + spK.dim, u, v, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro x
    dsimp [u]
    have hx : Pim (f.toFun x) = true := (hPim_iff _).mpr ⟨x, rfl⟩
    rw [hπIm_fix _ hx, f2Add_self, spC.proj.map_zero, f2Pair_zero]
  · intro y hy
    have hfst : spC.proj.toFun (f2Add y (πIm.toFun y)) = f2Zero spC.dim := by
      have := congrArg f2Fst hy
      rwa [f2Fst_pair] at this
    have hmem : Pc (f2Add y (πIm.toFun y)) = true :=
      (f2VecEq_true_iff _ _).mpr (by rw [πIm.map_add, hπIm_idemp, f2Add_self])
    have hzero : f2Add y (πIm.toFun y) = f2Zero b := by
      rw [← spC.mem_proj _ hmem, hfst, spC.inc.map_zero]
    have hy_eq : y = πIm.toFun y := by
      calc y = f2Add y (f2Zero b) := (f2Add_zero y).symm
        _ = f2Add y (f2Add (πIm.toFun y) (πIm.toFun y)) := by rw [f2Add_self]
        _ = f2Add (f2Add y (πIm.toFun y)) (πIm.toFun y) := (f2Add_assoc _ _ _).symm
        _ = f2Add (f2Zero b) (πIm.toFun y) := by rw [hzero]
        _ = πIm.toFun y := f2Zero_add _
    rw [hy_eq]
    exact (hPim_iff _).mp (hπIm_mem y)
  · intro y; dsimp [u, v]; rw [f2Snd_pair, spK.inc.map_zero]
  · intro z hz
    have hsnd : f2Snd z = f2Zero spK.dim := by
      have := congrArg spK.proj.toFun hz
      rwa [spK.proj_inc, spK.proj.map_zero] at this
    refine ⟨spC.inc.toFun (f2Fst z), ?_⟩
    dsimp [u]
    have hpc : πIm.toFun (spC.inc.toFun (f2Fst z)) = f2Zero b :=
      (f2VecEq_true_iff _ _).mp (spC.inc_mem (f2Fst z))
    rw [hpc, f2Add_zero, spC.proj_inc, ← hsnd, f2Pair_fst_snd]
  · intro z; dsimp [v]; exact (f2VecEq_true_iff _ _).mp (spK.inc_mem (f2Snd z))
  · intro x hx
    have hpk : Pk x = true := (f2VecEq_true_iff _ _).mpr hx
    refine ⟨f2Pair (f2Zero spC.dim) (spK.proj.toFun x), ?_⟩
    dsimp [v]; rw [f2Snd_pair, spK.mem_proj x hpk]

private theorem f2_eq_of_add_eq_zero {n : Nat} {a b : F2Vec n}
    (h : f2Add a b = f2Zero n) : a = b := by
  calc a = f2Add a (f2Zero n) := (f2Add_zero a).symm
    _ = f2Add a (f2Add b b) := by rw [f2Add_self]
    _ = f2Add (f2Add a b) b := (f2Add_assoc a b b).symm
    _ = f2Add (f2Zero n) b := by rw [h]
    _ = b := f2Zero_add b

private theorem f2_tr3_raw {a₁ b₁ c₁ a₂ b₂ c₂ : Nat}
    (f₁ : F2Lin a₁ b₁) (g₁ : F2Lin b₁ c₁) (h₁ : F2Lin c₁ a₁)
    (f₂ : F2Lin a₂ b₂) (g₂ : F2Lin b₂ c₂) (h₂ : F2Lin c₂ a₂)
    (he1 : F2Exact3Raw f₁ g₁ h₁) (he2 : F2Exact3Raw f₂ g₂ h₂)
    (u : F2Lin a₁ a₂) (v : F2Lin b₁ b₂) (hsq : f2LinComp v f₁ = f2LinComp f₂ u) :
    ∃ w : F2Lin c₁ c₂, f2LinComp w g₁ = f2LinComp g₂ v ∧ f2LinComp u h₁ = f2LinComp h₂ w := by
  rcases he1 with ⟨_, hkg1, hhg1, _, hfh1, _⟩
  rcases he2 with ⟨hgf2, _, hhg2, _, _, hkf2⟩
  have hsq' : ∀ x, v.toFun (f₁.toFun x) = f₂.toFun (u.toFun x) := fun x =>
    congrArg (fun m : F2Lin _ _ => m.toFun x) hsq
  rcases f2LinSection g₁ with ⟨sg1, hsg1⟩
  rcases f2LinSection h₁ with ⟨sh1, _⟩
  rcases f2LinSection h₂ with ⟨sh2, hsh2⟩
  let w : F2Lin c₁ c₂ :=
    f2LinAdd
      (f2LinComp g₂ (f2LinComp v (f2LinComp sg1 (f2LinAdd (f2LinId c₁) (f2LinComp sh1 h₁)))))
      (f2LinComp sh2 (f2LinComp u h₁))
  refine ⟨w, F2Lin.ext fun y => ?_, F2Lin.ext fun z => ?_⟩
  · dsimp [w, f2LinComp, f2LinAdd, f2LinId]
    rw [hhg1 y, sh1.map_zero, f2Add_zero, u.map_zero, sh2.map_zero, f2Add_zero]
    have hdiff : g₁.toFun (f2Add (sg1.toFun (g₁.toFun y)) y) = f2Zero c₁ := by
      rw [g₁.map_add, hsg1 _ ⟨y, rfl⟩, f2Add_self]
    rcases hkg1 _ hdiff with ⟨x, hx⟩
    have hv : f2Add (v.toFun (sg1.toFun (g₁.toFun y))) (v.toFun y) = f₂.toFun (u.toFun x) := by
      rw [← v.map_add, ← hx, hsq']
    have hg : f2Add (g₂.toFun (v.toFun (sg1.toFun (g₁.toFun y)))) (g₂.toFun (v.toFun y)) = f2Zero c₂ := by
      rw [← g₂.map_add, hv, hgf2]
    exact f2_eq_of_add_eq_zero hg
  · dsimp [w, f2LinComp, f2LinAdd, f2LinId]
    rw [h₂.map_add, hhg2, f2Zero_add]
    have hf2 : f₂.toFun (u.toFun (h₁.toFun z)) = f2Zero b₂ := by
      rw [← hsq', hfh1, v.map_zero]
    exact (hsh2 _ (hkf2 _ hf2)).symm

private theorem f2_tr4_raw {X Y Z Cf Cg Cgf : Nat}
    (f : F2Lin X Y) (g : F2Lin Y Z)
    (u₁ : F2Lin Y Cf) (v₁ : F2Lin Cf X)
    (u₂ : F2Lin Z Cg) (v₂ : F2Lin Cg Y)
    (u₃ : F2Lin Z Cgf) (v₃ : F2Lin Cgf X)
    (h1 : F2Exact3Raw f u₁ v₁) (h2 : F2Exact3Raw g u₂ v₂)
    (h3 : F2Exact3Raw (f2LinComp g f) u₃ v₃) :
    ∃ (α : F2Lin Cf Cgf) (β : F2Lin Cgf Cg),
      F2Exact3Raw α β (f2LinComp u₁ v₂) ∧
      f2LinComp α u₁ = f2LinComp u₃ g ∧
      f2LinComp v₃ α = v₁ ∧
      f2LinComp β u₃ = u₂ ∧
      f2LinComp v₂ β = f2LinComp f v₃ := by
  rcases h1 with ⟨hu1f, hku1, hv1u1, hkv1, hfv1, hkf⟩
  rcases h2 with ⟨hu2g, hku2, hv2u2, hkv2, hgv2, hkg⟩
  rcases h3 with ⟨hu3gf, hku3, hv3u3, hkv3, hgf_v3, hkgf⟩
  rcases f2LinSection u₁ with ⟨su1, hsu1⟩
  rcases f2LinSection v₁ with ⟨sv1, _⟩
  rcases f2LinSection u₃ with ⟨su3, hsu3⟩
  rcases f2LinSection v₃ with ⟨sv3, hsv3⟩
  rcases f2LinSection v₂ with ⟨sv2, hsv2⟩
  let α : F2Lin Cf Cgf :=
    f2LinAdd
      (f2LinComp u₃ (f2LinComp g (f2LinComp su1 (f2LinAdd (f2LinId Cf) (f2LinComp sv1 v₁)))))
      (f2LinComp sv3 v₁)
  let β : F2Lin Cgf Cg :=
    f2LinAdd
      (f2LinComp u₂ (f2LinComp su3 (f2LinAdd (f2LinId Cgf) (f2LinComp sv3 v₃))))
      (f2LinComp sv2 (f2LinComp f v₃))
  have hα_u1 : ∀ y, α.toFun (u₁.toFun y) = u₃.toFun (g.toFun y) := by
    intro y
    dsimp [α, f2LinComp, f2LinAdd, f2LinId]
    rw [hv1u1 y, sv1.map_zero, f2Add_zero, sv3.map_zero, f2Add_zero]
    have hd : u₁.toFun (f2Add (su1.toFun (u₁.toFun y)) y) = f2Zero Cf := by
      rw [u₁.map_add, hsu1 _ ⟨y, rfl⟩, f2Add_self]
    rcases hku1 _ hd with ⟨x, hx⟩
    have h0 : f2Add (u₃.toFun (g.toFun (su1.toFun (u₁.toFun y)))) (u₃.toFun (g.toFun y)) = f2Zero Cgf := by
      rw [← u₃.map_add, ← g.map_add, ← hx]; exact hu3gf x
    exact f2_eq_of_add_eq_zero h0
  have hv3_α : ∀ x, v₃.toFun (α.toFun x) = v₁.toFun x := by
    intro x
    dsimp [α, f2LinComp, f2LinAdd, f2LinId]
    rw [v₃.map_add, hv3u3, f2Zero_add]
    have h0 : g.toFun (f.toFun (v₁.toFun x)) = f2Zero Z := by rw [hfv1, g.map_zero]
    exact hsv3 _ (hkgf _ h0)
  have hβ_u3 : ∀ z, β.toFun (u₃.toFun z) = u₂.toFun z := by
    intro z
    dsimp [β, f2LinComp, f2LinAdd, f2LinId]
    rw [hv3u3 z, sv3.map_zero, f2Add_zero, f.map_zero, sv2.map_zero, f2Add_zero]
    have hd : u₃.toFun (f2Add (su3.toFun (u₃.toFun z)) z) = f2Zero Cgf := by
      rw [u₃.map_add, hsu3 _ ⟨z, rfl⟩, f2Add_self]
    rcases hku3 _ hd with ⟨x, hx⟩
    have h0 : f2Add (u₂.toFun (su3.toFun (u₃.toFun z))) (u₂.toFun z) = f2Zero Cg := by
      rw [← u₂.map_add, ← hx]; exact hu2g (f.toFun x)
    exact f2_eq_of_add_eq_zero h0
  have hv2_β : ∀ z, v₂.toFun (β.toFun z) = f.toFun (v₃.toFun z) := by
    intro z
    dsimp [β, f2LinComp, f2LinAdd, f2LinId]
    rw [v₂.map_add, hv2u2, f2Zero_add]
    exact hsv2 _ (hkg _ (hgf_v3 z))
  have hβα : ∀ x, β.toFun (α.toFun x) = f2Zero Cg := by
    intro x
    dsimp [α, f2LinComp, f2LinAdd, f2LinId]
    rw [β.map_add, hβ_u3, hu2g, f2Zero_add]
    dsimp [β, f2LinComp, f2LinAdd, f2LinId]
    have hv3_sv3 : v₃.toFun (sv3.toFun (v₁.toFun x)) = v₁.toFun x :=
      hsv3 _ (hkgf _ (by dsimp [f2LinComp]; rw [hfv1, g.map_zero]))
    rw [hv3_sv3, f2Add_self, su3.map_zero, u₂.map_zero, hfv1, sv2.map_zero, f2Add_zero]
  refine ⟨α, β, ⟨hβα, ?_, ?_, ?_, ?_, ?_⟩, F2Lin.ext hα_u1, F2Lin.ext hv3_α,
          F2Lin.ext hβ_u3, F2Lin.ext hv2_β⟩
  · intro z hz
    have hfv3 : f.toFun (v₃.toFun z) = f2Zero Y := by rw [← hv2_β, hz, v₂.map_zero]
    rcases hkf _ hfv3 with ⟨x₀, hx₀⟩
    have hv3z' : v₃.toFun (f2Add z (α.toFun x₀)) = f2Zero X := by
      rw [v₃.map_add, hv3_α, hx₀, f2Add_self]
    rcases hkv3 _ hv3z' with ⟨c, hc⟩
    have hu2c : u₂.toFun c = f2Zero Cg := by
      rw [← hβ_u3, hc, β.map_add, hz, hβα, f2Add_zero]
    rcases hku2 _ hu2c with ⟨b, hb⟩
    refine ⟨f2Add x₀ (u₁.toFun b), ?_⟩
    rw [α.map_add, hα_u1, hb, hc, f2Add_comm z, ← f2Add_assoc, f2Add_self, f2Zero_add]
  · intro z; dsimp [f2LinComp]; rw [hv2_β, hu1f]
  · intro y hy
    dsimp [f2LinComp] at hy
    rcases hku1 _ hy with ⟨a, ha⟩
    have hgfa : g.toFun (f.toFun a) = f2Zero Z := by rw [ha, hgv2]
    rcases hkgf _ hgfa with ⟨z₀, hz₀⟩
    have hv2y' : v₂.toFun (f2Add y (β.toFun z₀)) = f2Zero Y := by
      rw [v₂.map_add, hv2_β, hz₀, ha, f2Add_self]
    rcases hkv2 _ hv2y' with ⟨c, hc⟩
    refine ⟨f2Add z₀ (u₃.toFun c), ?_⟩
    rw [β.map_add, hβ_u3, hc, f2Add_comm y, ← f2Add_assoc, f2Add_self, f2Zero_add]
  · intro y; dsimp [f2LinComp]; rw [hα_u1, hgv2, u₃.map_zero]
  · intro x hx
    have hv1x : v₁.toFun x = f2Zero X := by rw [← hv3_α, hx, v₃.map_zero]
    rcases hkv1 _ hv1x with ⟨b, hb⟩
    have hu3gb : u₃.toFun (g.toFun b) = f2Zero Cgf := by rw [← hα_u1, hb, hx]
    rcases hku3 _ hu3gb with ⟨a, ha⟩
    have hgb' : g.toFun (f2Add b (f.toFun a)) = f2Zero Z := by
      rw [g.map_add]; dsimp [f2LinComp] at ha; rw [← ha, f2Add_self]
    rcases hkg _ hgb' with ⟨y, hy⟩
    refine ⟨y, ?_⟩
    dsimp [f2LinComp]
    rw [hy, u₁.map_add, hu1f, f2Add_zero, hb]

/-- The preadditive category `FinVecF2` of finite-dimensional `F₂`-vector spaces. -/
private def finVecF2Cat : PreadditiveCat where
  Obj := Nat
  Hom := F2Lin
  zero := f2LinZero
  add := f2LinAdd
  neg := fun f => f
  add_assoc := fun f g h => F2Lin.ext fun x => f2Add_assoc _ _ _
  zero_add := fun f => F2Lin.ext fun x => f2Zero_add _
  add_zero := fun f => F2Lin.ext fun x => f2Add_zero _
  add_left_neg := fun f => F2Lin.ext fun x => f2Add_self _
  add_comm := fun f g => F2Lin.ext fun x => f2Add_comm _ _
  id := f2LinId
  comp := f2LinComp
  id_comp := fun _ => F2Lin.ext fun _ => rfl
  comp_id := fun _ => F2Lin.ext fun _ => rfl
  comp_assoc := fun _ _ _ => F2Lin.ext fun _ => rfl
  comp_add := fun g f₁ f₂ => F2Lin.ext fun x => g.map_add _ _
  add_comp := fun _ _ _ => F2Lin.ext fun _ => rfl
  zeroObj := 0
  hom_from_zero := fun _ f => F2Lin.ext fun x => by
    have hx : x = f2Zero 0 := by funext i; exact Fin.elim0 i
    rw [hx, f.map_zero]; rfl
  hom_to_zero := fun _ _ => F2Lin.ext fun _ => by funext i; exact Fin.elim0 i

/-- The identity shift automorphism on `FinVecF2`. -/
private def finVecF2Shift : AdditiveAuto finVecF2Cat where
  obj := fun n => n
  invObj := fun n => n
  obj_inv := fun _ => rfl
  inv_obj := fun _ => rfl
  map := fun f => f
  invMap := fun f => f
  map_id := fun _ => rfl
  map_comp := fun _ _ => rfl
  map_add := fun _ _ => rfl
  inv_map := fun _ => rfl
  map_inv := fun _ => rfl

/-- Concrete constructive `TriangulatedCat` instance on `FinVecF2`. -/
private def finVecF2Triangulated : TriangulatedCat where
  T := finVecF2Cat
  S := finVecF2Shift
  dist := fun t => F2Exact3Raw t.f t.g t.h
  tr1_iso := by
    rintro ⟨X₁, Y₁, Z₁, f₁, g₁, h₁⟩ ⟨X₂, Y₂, Z₂, f₂, g₂, h₂⟩ iso h1
    rcases h1 with ⟨hgf, hker_g, hhg, hker_h, hfh, hker_f⟩
    have uR : ∀ x, iso.fwd.u.toFun (iso.bwd.u.toFun x) = x := fun x =>
      congrArg (fun m : F2Lin _ _ => m.toFun x) iso.u_right
    have vR : ∀ y, iso.fwd.v.toFun (iso.bwd.v.toFun y) = y := fun y =>
      congrArg (fun m : F2Lin _ _ => m.toFun y) iso.v_right
    have wR : ∀ z, iso.fwd.w.toFun (iso.bwd.w.toFun z) = z := fun z =>
      congrArg (fun m : F2Lin _ _ => m.toFun z) iso.w_right
    have c1f : ∀ x, iso.fwd.v.toFun (f₁.toFun x) = f₂.toFun (iso.fwd.u.toFun x) := fun x =>
      congrArg (fun m : F2Lin _ _ => m.toFun x) iso.fwd.comm₁
    have c2f : ∀ y, iso.fwd.w.toFun (g₁.toFun y) = g₂.toFun (iso.fwd.v.toFun y) := fun y =>
      congrArg (fun m : F2Lin _ _ => m.toFun y) iso.fwd.comm₂
    have c3f : ∀ z, iso.fwd.u.toFun (h₁.toFun z) = h₂.toFun (iso.fwd.w.toFun z) := fun z =>
      congrArg (fun m : F2Lin _ _ => m.toFun z) iso.fwd.comm₃
    have c1b : ∀ x, iso.bwd.v.toFun (f₂.toFun x) = f₁.toFun (iso.bwd.u.toFun x) := fun x =>
      congrArg (fun m : F2Lin _ _ => m.toFun x) iso.bwd.comm₁
    have c2b : ∀ y, iso.bwd.w.toFun (g₂.toFun y) = g₁.toFun (iso.bwd.v.toFun y) := fun y =>
      congrArg (fun m : F2Lin _ _ => m.toFun y) iso.bwd.comm₂
    have c3b : ∀ z, iso.bwd.u.toFun (h₂.toFun z) = h₁.toFun (iso.bwd.w.toFun z) := fun z =>
      congrArg (fun m : F2Lin _ _ => m.toFun z) iso.bwd.comm₃
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro x; rw [← uR x, ← c1f, ← c2f, hgf, iso.fwd.w.map_zero]
    · intro y hy
      have h1g : g₁.toFun (iso.bwd.v.toFun y) = f2Zero Z₁ := by
        rw [← c2b, hy, iso.bwd.w.map_zero]
      rcases hker_g _ h1g with ⟨x₁, hx₁⟩
      exact ⟨iso.fwd.u.toFun x₁, by rw [← c1f, hx₁, vR]⟩
    · intro y; rw [← vR y, ← c2f, ← c3f, hhg, iso.fwd.u.map_zero]
    · intro z hz
      have h1h : h₁.toFun (iso.bwd.w.toFun z) = f2Zero X₁ := by
        rw [← c3b, hz, iso.bwd.u.map_zero]
      rcases hker_h _ h1h with ⟨y₁, hy₁⟩
      exact ⟨iso.fwd.v.toFun y₁, by rw [← c2f, hy₁, wR]⟩
    · intro z; rw [← wR z, ← c3f]; exact (c1f _).symm.trans (by rw [hfh, iso.fwd.v.map_zero])
    · intro x hx
      have h1f : f₁.toFun (iso.bwd.u.toFun x) = f2Zero Y₁ := by
        rw [← c1b, hx, iso.bwd.v.map_zero]
      rcases hker_f _ h1f with ⟨z₁, hz₁⟩
      exact ⟨iso.fwd.w.toFun z₁, by rw [← c3f, hz₁, uR]⟩
  tr1_id := by
    intro n
    refine ⟨fun _ => rfl, fun y _ => ⟨y, rfl⟩, fun _ => rfl,
            fun z _ => ⟨f2Zero n, by funext i; exact Fin.elim0 i⟩,
            fun _ => rfl, fun x hx => ⟨f2Zero 0, hx.symm⟩⟩
  tr1_cone := fun f => f2_tr1_cone_raw f
  tr2 := by
    intro t
    dsimp [F2Exact3Raw, rotateTriangle, finVecF2Cat, finVecF2Shift]
    constructor
    · rintro ⟨a, b, c, d, e, f⟩; exact ⟨c, d, e, f, a, b⟩
    · rintro ⟨c, d, e, f, a, b⟩; exact ⟨a, b, c, d, e, f⟩
  tr3 := fun h1 h2 u v hsq => f2_tr3_raw _ _ _ _ _ _ h1 h2 u v hsq
  tr4 := fun f g u₁ v₁ u₂ v₂ u₃ v₃ h1 h2 h3 => f2_tr4_raw f g u₁ v₁ u₂ v₂ u₃ v₃ h1 h2 h3

private theorem clause4_model_witness :
    ∃ (TC : TriangulatedCat) (V : TC.T.Obj), TC.T.id V ≠ TC.T.zero V V := by
  refine ⟨finVecF2Triangulated, (1 : Nat), fun h => ?_⟩
  have h1 := congrArg (fun m : F2Lin 1 1 => m.toFun (fun _ => true) ⟨0, by omega⟩) h
  cases h1

end OMA.S_mo_379275.Proof

theorem OMA.solution : type_of% @OMA.S_mo_379275.main :=
  ⟨OMA.S_mo_379275.Proof.clause1_counterexample,
   OMA.S_mo_379275.Proof.clause2_triangulated_3x3,
   OMA.S_mo_379275.Proof.clause3_hom_vanishing,
   OMA.S_mo_379275.Proof.clause4_model_witness⟩
