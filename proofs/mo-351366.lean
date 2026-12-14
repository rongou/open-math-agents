import OMAStatements.S_mo_351366
import Mathlib.Tactic.Order

open OMA.S_mo_351366

namespace OMA.P_mo_351366

theorem suffixDK {R : RelCat} (h : HasTwoOutOfThree R) (q : Nat)
    {X₁ X₂ Y : R.cat.Obj} {a : R.cat.Hom X₁ X₂}
    {z₁ : ZigZag R (List.replicate q .bwd) X₁ Y}
    {z₂ : ZigZag R (List.replicate q .bwd) X₂ Y}
    (m : HammockMorFrom R a z₁ z₂) : R.W a ∧ IsDKHammock m := by
  induction q generalizing X₁ X₂ with
  | zero =>
    cases m
    exact ⟨R.w_id _, trivial⟩
  | succ q ih =>
    cases m with
    | @consBwd _ _ _ _ _ _ _ b w₁ hw₁ w₂ hw₂ _ _ sq rest =>
      obtain ⟨hb, hr⟩ := ih rest
      exact ⟨(h w₁ _).1 hw₁ (sq.symm ▸ R.w_comp hb hw₂), hb, hr⟩

theorem outerDK {R : RelCat} (h : HasTwoOutOfThree R) (p q : Nat)
    {X₁ X₂ Y : R.cat.Obj} {a : R.cat.Hom X₁ X₂}
    {z₁ : ZigZag R (outerBwdShape p q) X₁ Y}
    {z₂ : ZigZag R (outerBwdShape p q) X₂ Y}
    (m : HammockMorFrom R a z₁ z₂) (ha : R.W a) : IsDKHammock m := by
  induction p generalizing X₁ X₂ with
  | zero =>
    cases m with
    | consFwd _ _ rest => exact suffixDK h q rest
  | succ p ih =>
    cases m with
    | @consBwd _ _ _ _ _ _ _ b w₁ hw₁ w₂ hw₂ _ _ sq rest =>
      have hb := (h b w₂).2 hw₂ (sq ▸ R.w_comp hw₁ ha)
      exact ⟨hb, ih rest hb⟩

theorem evalMor {R : RelCat} {D : SmallCat} (F : LocalizingFunctor R D)
    {s : List Dir} {X₁ X₂ Y : R.cat.Obj} {a : R.cat.Hom X₁ X₂}
    {z₁ : ZigZag R s X₁ Y} {z₂ : ZigZag R s X₂ Y}
    (m : HammockMorFrom R a z₁ z₂) :
    D.comp (evalZigZag F z₂) (F.map a) = evalZigZag F z₁ := by
  induction m with
  | nil Y => rw [F.map_id, D.comp_id]
  | @consFwd _ _ _ _ _ _ a b f₁ f₂ r₁ r₂ sq rest ih =>
    have hs := congrArg (fun f => F.map f) sq
    simp only [F.map_comp] at hs
    simp only [evalZigZag]
    rw [D.comp_assoc, ← hs, ← D.comp_assoc, ih]
  | @consBwd _ _ _ _ _ _ a b w₁ hw₁ w₂ hw₂ r₁ r₂ sq rest ih =>
    have hs := congrArg (fun f => F.map f) sq
    simp only [F.map_comp] at hs
    have hinv : D.comp (F.invW hw₂).inv (F.map a) =
        D.comp (F.map b) (F.invW hw₁).inv := by
      calc
        _ = D.comp (D.comp (F.invW hw₂).inv (D.comp (F.map a) (F.map w₁)))
            (F.invW hw₁).inv := by
          rw [D.comp_assoc, D.comp_assoc, (F.invW hw₁).right_inv, D.comp_id]
        _ = _ := by
          rw [hs, ← D.comp_assoc, (F.invW hw₂).left_inv, D.id_comp]
    simp only [evalZigZag]
    rw [D.comp_assoc, hinv, ← D.comp_assoc, ih]

abbrev forkCat : SmallCat where
  Obj := Nat
  Hom x y := PLift (x ≤ y ∧ (x < 2 ∨ x = y))
  id x := ⟨Nat.le_refl x, Or.inr rfl⟩
  comp g f := ⟨Nat.le_trans f.down.1 g.down.1, by
    rcases f.down.2 with hx | rfl
    · exact Or.inl hx
    · exact g.down.2⟩
  id_comp _ := Subsingleton.elim _ _
  comp_id _ := Subsingleton.elim _ _
  comp_assoc _ _ _ := Subsingleton.elim _ _

abbrev forkRel (extra : Bool) : RelCat where
  cat := forkCat
  W {x y} _ := x = y ∨ (extra = true ∧ y = 2)
  w_id _ := Or.inl rfl
  w_comp {x y z} {f g} hf hg := by
    change x = z ∨ (extra = true ∧ z = 2)
    rcases hf with rfl | ⟨he, hy⟩
    · exact hg
    · have h : y < 2 ∨ y = z := g.down.2
      rcases h with hlt | hyz
      · exact (Nat.not_lt_of_ge (Nat.le_of_eq hy.symm) hlt).elim
      · exact Or.inr ⟨he, hyz.symm.trans hy⟩

def firstMid {R : RelCat} {d : Dir} {s : List Dir} {X Y : R.cat.Obj}
    (z : ZigZag R (d :: s) X Y) : R.cat.Obj :=
  match z with
  | @ZigZag.consFwd _ _ _ M _ _ _ => M
  | @ZigZag.consBwd _ _ _ M _ _ _ _ => M

theorem firstOfNarrow {z : ZigZag (forkRel true) [.bwd, .fwd, .bwd] 2 3} :
    firstMid z ≠ 2 := by
  cases z with
  | consBwd _ _ r =>
    cases r with
    | consFwd f r =>
      cases r with
      | consBwd w _ r =>
        cases r
        have hf := f.down.2
        have hw := w.down.2
        simp only [firstMid]
        omega

theorem wideSame {z₁ z₂ : ZigZag (forkRel false) [.fwd, .bwd, .fwd] 0 3}
    (h : DKConnected z₁ z₂) : firstMid z₁ = firstMid z₂ := by
  induction h with
  | refl => rfl
  | step m =>
    rcases m with ⟨m, hm⟩
    cases m with
    | consFwd a _ _ =>
      rcases hm.1 with h | ⟨h, _⟩
      · exact h
      · cases h
  | symm _ ih => exact ih.symm
  | trans _ _ ih₁ ih₂ => exact ih₁.trans ih₂

theorem narrowSame {z₁ z₂ : ZigZag (forkRel true) [.bwd, .fwd, .bwd] 2 3}
    (h : DKConnected z₁ z₂) : firstMid z₁ = firstMid z₂ := by
  induction h with
  | refl => rfl
  | @step _ z₂ m =>
    have hn := firstOfNarrow (z := z₂)
    rcases m with ⟨m, hm⟩
    cases m with
    | consBwd a _ _ =>
      rcases hm.1 with h | ⟨_, h⟩
      · exact h
      · exact (hn h).elim
  | symm _ ih => exact ih.symm
  | trans _ _ ih₁ ih₂ => exact ih₁.trans ih₂

abbrev wide (i : Nat) (a : forkCat.Hom 0 i) (b : forkCat.Hom i 3) :
    ZigZag (forkRel false) [.fwd, .bwd, .fwd] 0 3 :=
  .consFwd a (.consBwd (forkCat.id i) (Or.inl rfl) (.consFwd b (ZigZag.nil (R := forkRel false) 3)))

abbrev narrow (i : Nat) (a : forkCat.Hom i 2) (b : forkCat.Hom i 3) :
    ZigZag (forkRel true) [.bwd, .fwd, .bwd] 2 3 :=
  .consBwd a (Or.inr ⟨rfl, rfl⟩) (.consFwd b
    (.consBwd (forkCat.id 3) (Or.inl rfl) (ZigZag.nil (R := forkRel true) 3)))

end OMA.P_mo_351366

open OMA.P_mo_351366

theorem OMA.solution : type_of% @OMA.S_mo_351366.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro R h p q X Y z₁ z₂
    refine ⟨fun m => outerDK h p q m (R.w_id X), ⟨?_, ?_⟩, ?_⟩
    · exact fun _ _ h => Subtype.ext h
    · exact fun m => ⟨⟨m, outerDK h p q m (R.w_id X)⟩, rfl⟩
    · constructor <;> intro hc
      · induction hc with
        | refl => exact .refl _
        | step m => exact .step ⟨m, outerDK h p q m (R.w_id X)⟩
        | symm _ ih => exact .symm ih
        | trans _ _ ih₁ ih₂ => exact .trans ih₁ ih₂
      · induction hc with
        | refl => exact .refl _
        | step m => exact .step m.val
        | symm _ ih => exact .symm ih
        | trans _ _ ih₁ ih₂ => exact .trans ih₁ ih₂
  · intro R s X Y z₁ z₂ hc D F
    induction hc with
    | refl => rfl
    | step m => simpa only [F.map_id, D.comp_id] using (evalMor F m).symm
    | symm _ ih => exact ih.symm
    | trans _ _ ih₁ ih₂ => exact ih₁.trans ih₂
  · let z₀ := wide 0 ⟨by decide⟩ ⟨by decide⟩
    let z₁ := wide 1 ⟨by decide⟩ ⟨by decide⟩
    let a : forkCat.Hom 0 1 := ⟨by decide⟩
    let m : RelaxedHammockMor z₀ z₁ := by
      refine .consFwd a ?_ (.consBwd a ?_ (.consFwd (forkCat.id 3) ?_ ?_))
      · apply Subsingleton.elim
      · apply Subsingleton.elim
      · apply Subsingleton.elim
      · exact HammockMorFrom.nil (R := forkRel false) 3
    refine ⟨forkRel false, ?_, 0, 3, z₀, z₁, m, ?_, ?_⟩
    · intro x y z f g
      change (x = y ∨ _ → x = z ∨ _ → y = z ∨ _) ∧
        (y = z ∨ _ → x = z ∨ _ → x = y ∨ _)
      simp only [Bool.false_eq_true, false_and, or_false]
      exact ⟨fun h k => h.symm.trans k, fun h k => k.trans h.symm⟩
    · intro h
      have hh : 0 = 1 ∨ (false = true ∧ 1 = 2) := h.1
      exact (by decide : ¬ (0 = 1 ∨ (false = true ∧ 1 = 2))) hh
    · exact fun h => (by decide : (0 : Nat) ≠ 1) (wideSame h)
  · let z₀ := narrow 0 ⟨by decide⟩ ⟨by decide⟩
    let z₁ := narrow 1 ⟨by decide⟩ ⟨by decide⟩
    let a : forkCat.Hom 0 1 := ⟨by decide⟩
    let m : RelaxedHammockMor z₀ z₁ := by
      refine .consBwd a ?_ (.consFwd (forkCat.id 3) ?_ (.consBwd (forkCat.id 3) ?_ ?_))
      · apply Subsingleton.elim
      · apply Subsingleton.elim
      · apply Subsingleton.elim
      · exact HammockMorFrom.nil (R := forkRel true) 3
    refine ⟨forkRel true, 2, 3, z₀, z₁, m, ?_, ?_⟩
    · intro h
      have hh : 0 = 1 ∨ (true = true ∧ 1 = 2) := h.1
      exact (by decide : ¬ (0 = 1 ∨ (true = true ∧ 1 = 2))) hh
    · exact fun h => (by decide : (0 : Nat) ≠ 1) (narrowSame h)
