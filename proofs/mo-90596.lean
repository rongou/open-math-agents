import OMAStatements.S_mo_90596

namespace OMA.S_mo_90596

private lemma extends_eval {I : Type} [Fintype I] {Ω : Option I → Option I → ℤ} {a : Arr I}
    {b : Arr (Option I)} (hb : Extends Ω a b) :
    (∀ i j k, b (some i) (some j) (some k) = a i j k) ∧
    (∀ i j, b (some i) (some j) none = u Ω a i j) ∧
    (∀ i j, b (some i) none (some j) = u Ω a i j) ∧
    (∀ i j, b none (some i) (some j) = u Ω a i j) ∧
    (∀ i, b (some i) none none = v Ω a i) ∧
    (∀ i, b none (some i) none = v Ω a i) ∧
    (∀ i, b none none (some i) = v Ω a i) ∧
    b none none none = w Ω a := by
  rcases hb with ⟨⟨hsym, _, hsum⟩, hcore⟩
  have h1 : ∀ i j, b (some i) (some j) none = u Ω a i j := by
    intro i j
    have hs := hsum (some i) (some j)
    rw [Fintype.sum_option] at hs
    simp only [hcore] at hs
    unfold u
    linarith
  have h2 : ∀ i j, b (some i) none (some j) = u Ω a i j := fun i j => by
    rw [hsym.2, h1]
  have h3 : ∀ i j, b none (some i) (some j) = u Ω a i j := fun i j => by
    rw [hsym.1, h2]
  have h4 : ∀ i, b (some i) none none = v Ω a i := by
    intro i
    have hs := hsum (some i) none
    rw [Fintype.sum_option] at hs
    simp only [h2] at hs
    unfold v
    linarith
  have h5 : ∀ i, b none (some i) none = v Ω a i := fun i => by
    rw [hsym.1, h4]
  have h6 : ∀ i, b none none (some i) = v Ω a i := fun i => by
    rw [hsym.2, h5]
  have h7 : b none none none = w Ω a := by
    have hs := hsum none none
    rw [Fintype.sum_option] at hs
    simp only [h6] at hs
    unfold w
    linarith
  exact ⟨hcore, h1, h2, h3, h4, h5, h6, h7⟩

private def mkB {I : Type} [Fintype I] (Ω : Option I → Option I → ℤ) (a : Arr I) :
    Arr (Option I)
  | some i, some j, some k => a i j k
  | some i, some j, none => u Ω a i j
  | some i, none, some j => u Ω a i j
  | none, some i, some j => u Ω a i j
  | some i, none, none => v Ω a i
  | none, some i, none => v Ω a i
  | none, none, some i => v Ω a i
  | none, none, none => w Ω a

private lemma u_symm {I : Type} [Fintype I] {Ω : Option I → Option I → ℤ} {a : Arr I}
    (hΩ : ∀ x y, Ω x y = Ω y x) (ha : Sym a) (i j : I) :
    u Ω a i j = u Ω a j i := by
  unfold u
  rw [hΩ (some i) (some j)]
  have hsum : ∑ k : I, a i j k = ∑ k : I, a j i k :=
    Finset.sum_congr rfl (fun k _ => ha.1 i j k)
  rw [hsum]

end OMA.S_mo_90596

theorem OMA.solution : type_of% @OMA.S_mo_90596.main := by
  intro I _ Ω a
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · rintro ⟨hΩ, hsyma, hbita, hbitu, hbitv, hbitw⟩
    refine ⟨OMA.S_mo_90596.mkB Ω a, ⟨⟨?_, ?_, ?_⟩, fun _ _ _ => rfl⟩⟩
    · refine ⟨?_, ?_⟩
      · intro x y z
        cases x <;> cases y <;> cases z
        · rfl
        · rfl
        · rfl
        · rfl
        · rfl
        · rfl
        · exact OMA.S_mo_90596.u_symm hΩ hsyma _ _
        · exact hsyma.1 _ _ _
      · intro x y z
        cases x <;> cases y <;> cases z
        · rfl
        · rfl
        · rfl
        · exact OMA.S_mo_90596.u_symm hΩ hsyma _ _
        · rfl
        · rfl
        · rfl
        · exact hsyma.2 _ _ _
    · intro x y z
      cases x <;> cases y <;> cases z
      · exact hbitw
      · exact hbitv _
      · exact hbitv _
      · exact hbitu _ _
      · exact hbitv _
      · exact hbitu _ _
      · exact hbitu _ _
      · exact hbita _ _ _
    · intro x y
      rw [Fintype.sum_option]
      cases x <;> cases y
      · change OMA.S_mo_90596.w Ω a + ∑ k : I, OMA.S_mo_90596.v Ω a k = Ω none none
        unfold OMA.S_mo_90596.w; ring
      · rename_i j
        change OMA.S_mo_90596.v Ω a j + ∑ k : I, OMA.S_mo_90596.u Ω a j k = Ω none (some j)
        rw [hΩ none (some j)]
        unfold OMA.S_mo_90596.v; ring
      · rename_i i
        change OMA.S_mo_90596.v Ω a i + ∑ k : I, OMA.S_mo_90596.u Ω a i k = Ω (some i) none
        unfold OMA.S_mo_90596.v; ring
      · rename_i i j
        change OMA.S_mo_90596.u Ω a i j + ∑ k : I, a i j k = Ω (some i) (some j)
        unfold OMA.S_mo_90596.u; ring
  · rintro ⟨b, hb⟩
    have hev := OMA.S_mo_90596.extends_eval hb
    rcases hb with ⟨⟨hsymb, hbitb, hsum⟩, hcore⟩
    refine ⟨?_, ⟨?_, ?_⟩, ?_, ?_, ?_, ?_⟩
    · intro x y
      rw [← hsum x y, ← hsum y x]
      exact Finset.sum_congr rfl (fun k _ => hsymb.1 x y k)
    · intro i j k
      rw [← hcore i j k, ← hcore j i k]
      exact hsymb.1 _ _ _
    · intro i j k
      rw [← hcore i j k, ← hcore i k j]
      exact hsymb.2 _ _ _
    · intro i j k
      rw [← hcore i j k]
      exact hbitb _ _ _
    · intro i j
      rw [← hev.2.1 i j]
      exact hbitb _ _ _
    · intro i
      rw [← hev.2.2.2.2.1 i]
      exact hbitb _ _ _
    · rw [← hev.2.2.2.2.2.2.2]
      exact hbitb _ _ _
  · intro b c hb hc
    have eb := OMA.S_mo_90596.extends_eval hb
    have ec := OMA.S_mo_90596.extends_eval hc
    funext x y z
    cases x <;> cases y <;> cases z
    · rw [eb.2.2.2.2.2.2.2, ec.2.2.2.2.2.2.2]
    · rw [eb.2.2.2.2.2.2.1, ec.2.2.2.2.2.2.1]
    · rw [eb.2.2.2.2.2.1, ec.2.2.2.2.2.1]
    · rw [eb.2.2.2.1, ec.2.2.2.1]
    · rw [eb.2.2.2.2.1, ec.2.2.2.2.1]
    · rw [eb.2.2.1, ec.2.2.1]
    · rw [eb.2.1, ec.2.1]
    · rw [eb.1, ec.1]
