import OMAStatements.S_mo_376168

open OMA.S_mo_376168

theorem OMA.solution : type_of% @OMA.S_mo_376168.main := by
  intro I X G
  constructor
  · intro hcoh
    have huniq : ∀ {i j} {e f : X i ≃ X j}, Generated G e → Generated G f → e = f := by
      intro i j e f he hf
      have h1 : e.trans f.symm = Equiv.refl (X i) := hcoh i _ (Generated.comp he (Generated.inv hf))
      calc
        e = (e.trans f.symm).trans f := by ext x; simp
        _ = (Equiv.refl (X i)).trans f := by rw [h1]
        _ = f := by ext x; simp
    let r : I → I → Prop := fun i j => ∃ e : X i ≃ X j, Generated G e
    let s : Setoid I :=
      { r := r
        iseqv :=
          { refl := fun i => ⟨Equiv.refl (X i), Generated.id i⟩
            symm := fun ⟨e, he⟩ => ⟨e.symm, Generated.inv he⟩
            trans := fun ⟨e, he⟩ ⟨f, hf⟩ => ⟨e.trans f, Generated.comp he hf⟩ } }
    let U := Quotient s
    let code : I → U := Quotient.mk s
    let El : U → Type _ := fun u => X (Quotient.out u)
    have hrep : ∀ i : I, ∃ e : X i ≃ El (code i), Generated G e := fun i =>
      Quotient.exact (Quotient.out_eq (code i)).symm
    let n : ∀ i : I, X i ≃ El (code i) := fun i => Classical.choose (hrep i)
    have hn : ∀ i : I, Generated G (n i) := fun i => Classical.choose_spec (hrep i)
    have hcast : ∀ {i j : I} {a b : U} (p : a = b) (e1 : X i ≃ El a) (e2 : X j ≃ El b),
        Generated G e1 → Generated G e2 →
        Generated G ((e1.trans (Equiv.cast (congrArg El p))).trans e2.symm) := by
      intro i j a b p e1 e2 h1 h2
      cases p
      simpa using Generated.comp h1 (Generated.inv h2)
    refine ⟨U, code, El, n, Quotient.exists_rep, ?_⟩
    intro i j e
    constructor
    · intro he
      have p : code i = code j := Quotient.sound ⟨e, he⟩
      refine ⟨p, huniq he (hcast p (n i) (n j) (hn i) (hn j))⟩
    · rintro ⟨p, rfl⟩
      exact hcast p (n i) (n j) (hn i) (hn j)
  · rintro ⟨U, code, El, n, -, hiff⟩ i e he
    rcases (hiff i i e).mp he with ⟨p, rfl⟩
    ext x
    simp
