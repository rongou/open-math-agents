import OMAReductions.R_EquationalTheories_677_255_Finite_Equation677_implies_Equation255_R1_H2_R2

namespace OMA.R_EquationalTheories_677_255_Finite_Equation677_implies_Equation255_R1_H2_R2_H1_R2

open EquationalTheories_677_255
open OMA.R_EquationalTheories_677_255_Finite_Equation677_implies_Equation255_R1 (fibre_transport diagonal_preimage)
open OMA.R_EquationalTheories_677_255_Finite_Equation677_implies_Equation255_R1_H2_R2 (cancel_left_related)

-- Source: reductions/EquationalTheories_677_255.Finite.Equation677_implies_Equation255.R1.H2.R2.lean
-- Adapted from the fibre transport and liftAtSmallClass.
private abbrev Fibre {G : Type} (r : Setoid G) (x : G) := {y : G // r.r y x}

private def relatedFibres {G : Type} (r : Setoid G) {x y : G} (hr : r.r x y) :
    Fibre r x ≃ Fibre r y where
  toFun z := ⟨z.val, r.trans z.property hr⟩
  invFun z := ⟨z.val, r.trans z.property (r.symm hr)⟩
  left_inv _ := Subtype.ext rfl
  right_inv _ := Subtype.ext rfl

private noncomputable def transport {G : Type} [Magma G] [Finite G]
    (h : Equation677 G) (r : Setoid G)
    (hc : ∀ a b c d, r.r a c → r.r b d → r.r (a ◇ b) (c ◇ d))
    (y a b : G) (hy : r.r (y ◇ a) b) : Fibre r a ≃ Fibre r b :=
  (Equiv.ofBijective _ (fibre_transport h r hc y a)).trans (relatedFibres r hy)

-- Source: reductions/EquationalTheories_677_255.Finite.Equation677_implies_Equation255.R2.lean
-- Adapted from bijective_row and agreement_next.
private theorem distinguish {G : Type} [Magma G] [Finite G] (h : Equation677 G)
    {a b t z : G} (ha : a ◇ t = z) (hb : b ◇ t = z) (next : a ◇ z = b ◇ z) :
    a = b := by
  have inj (y : G) : Function.Injective (fun x : G => y ◇ x) :=
    Finite.injective_iff_surjective.mpr (fun x => ⟨x ◇ ((y ◇ x) ◇ y), (h x y).symm⟩)
  have back (y : G) (hy : y ◇ t = z) : z ◇ ((y ◇ z) ◇ y) = t :=
    by
      apply inj y
      change y ◇ (z ◇ ((y ◇ z) ◇ y)) = y ◇ t
      exact (h z y).symm.trans hy.symm
  have e := inj z ((back a ha).trans (back b hb).symm)
  rw [next] at e
  exact inj (b ◇ z) e

/-- Four-point permutation problem. In the absence of a fixer at the
specified point, all the rows of D must coincide. -/
def H1 : Prop :=
  ∀ (A B C F : Type) [Finite A] [Finite B] [Finite C] [Finite F],
    Nat.card A = 4 → Nat.card B = 4 → Nat.card C = 4 → Nat.card F = 4 →
    ∀ (P : A → Equiv.Perm B) (Q : B → A ≃ F) (R : B → F ≃ B)
      (D : B → B ≃ C) (E : C → B ≃ A) (U : F → C ≃ A),
      (∀ u t, t = P u (R t (Q (P u t) u))) →
      (∀ s t, t = R s (Q t (E (D s t) s))) →
      (∀ s i, i = Q s (U i (D (R s i) s))) →
      ∀ t0 : B, (∃ u, P u t0 = t0) ∨ (∀ s v t, D s t = D v t)

/-- Residual lift at x when rows from its class agree on that class
and are pointwise distinct on the class of its square. -/
def H2 : Prop :=
  ∀ (G : Type) [Magma G] [Finite G], Equation677 G →
    ∀ r : Setoid G,
      (∀ a b c d, r.r a c → r.r b d → r.r (a ◇ b) (c ◇ d)) →
      r ≠ ⊥ → r ≠ ⊤ →
      (∀ x : G, r.r x (((x ◇ x) ◇ x) ◇ x)) →
      (∀ x : G, Nat.card {y : G // r.r y x} = 4) →
      (∀ x y : G, r.r (x ◇ x) y → r.r (y ◇ y) x → r.r x y) →
      ∀ x : G,
        (∀ a b t, r.r a x → r.r b x → r.r t x → a ◇ t = b ◇ t) →
        (∀ a b z, r.r a x → r.r b x → r.r z (x ◇ x) → a ◇ z = b ◇ z → a = b) →
        x = ((x ◇ x) ◇ x) ◇ x

theorem main : H1 → H2 → OMA.R_EquationalTheories_677_255_Finite_Equation677_implies_Equation255_R1_H2_R2.H1 := by
  intro four residual G _ _ h r hc hbot htop hq sizes squares x
  let cRef := x ◇ x
  let aRef := cRef ◇ x
  let fRef := x ◇ aRef
  let B := Fibre r x
  let A := Fibre r aRef
  let C := Fibre r cRef
  let F := Fibre r fRef
  have ab : r.r (aRef ◇ x) x := r.symm (hq x)
  have bf : r.r (x ◇ fRef) x := by
    have pair : r.r ((aRef ◇ x) ◇ aRef) fRef :=
      hc _ _ _ _ ab (r.refl aRef)
    have equation : r.r
        (aRef ◇ (x ◇ ((aRef ◇ x) ◇ aRef))) (aRef ◇ (x ◇ fRef)) :=
      hc _ _ _ _ (r.refl aRef) (hc _ _ _ _ (r.refl x) pair)
    rw [← h x aRef] at equation
    exact cancel_left_related h r hc aRef (r.trans (r.symm equation) (r.symm ab))
  have fc : r.r (fRef ◇ cRef) aRef := by
    have inner : r.r ((x ◇ fRef) ◇ x) cRef := hc _ _ _ _ bf (r.refl x)
    have eq : r.r (x ◇ (fRef ◇ ((x ◇ fRef) ◇ x))) (x ◇ (fRef ◇ cRef)) :=
      hc _ _ _ _ (r.refl x) (hc _ _ _ _ (r.refl fRef) inner)
    rw [← h fRef x] at eq
    exact cancel_left_related h r hc x (r.symm eq)
  let P (u : A) : Equiv.Perm B :=
    transport h r hc u.val x x (r.trans (hc _ _ _ _ u.property (r.refl x)) ab)
  let Q (t : B) : A ≃ F :=
    transport h r hc t.val aRef fRef (hc _ _ _ _ t.property (r.refl aRef))
  let R (s : B) : F ≃ B :=
    transport h r hc s.val fRef x (r.trans (hc _ _ _ _ s.property (r.refl fRef)) bf)
  let D (s : B) : B ≃ C :=
    transport h r hc s.val x cRef (hc _ _ _ _ s.property (r.refl x))
  let E (v : C) : B ≃ A :=
    transport h r hc v.val x aRef (hc _ _ _ _ v.property (r.refl x))
  let U (i : F) : C ≃ A :=
    transport h r hc i.val cRef aRef (r.trans (hc _ _ _ _ i.property (r.refl cRef)) fc)
  have law (u : A) (t : B) : t = P u (R t (Q (P u t) u)) := by
    apply Subtype.ext
    exact h t.val u.val
  have lawTwo (s t : B) : t = R s (Q t (E (D s t) s)) := by
    apply Subtype.ext
    exact h t.val s.val
  have lawThree (s : B) (i : F) : i = Q s (U i (D (R s i) s)) := by
    apply Subtype.ext
    exact h i.val s.val
  let t0 : B := ⟨x, r.refl x⟩
  rcases four A B C F (sizes aRef) (sizes x) (sizes cRef) (sizes fRef)
      P Q R D E U law lawTwo lawThree t0 with ⟨u, fixes⟩ | flat
  · have fixed : u.val ◇ x = x := congrArg Subtype.val fixes
    have formula := diagonal_preimage h fixed
    rw [formula] at fixed
    exact fixed.symm
  · apply residual G h r hc hbot htop hq sizes squares x
    · intro a b t ha hb ht
      exact congrArg Subtype.val (flat ⟨a, ha⟩ ⟨b, hb⟩ ⟨t, ht⟩)
    · intro a b z ha hb hz next
      let s : B := ⟨a, ha⟩
      let v : B := ⟨b, hb⟩
      obtain ⟨t, ht⟩ := (D s).surjective (⟨z, hz⟩ : C)
      have az : a ◇ t.val = z := congrArg Subtype.val ht
      have bz : b ◇ t.val = z := congrArg Subtype.val ((flat v s t).trans ht)
      exact distinguish h az bz next

end OMA.R_EquationalTheories_677_255_Finite_Equation677_implies_Equation255_R1_H2_R2_H1_R2
