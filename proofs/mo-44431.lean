import OMAStatements.S_mo_44431

namespace OMA.P_mo_44431

open OMA.S_mo_44431

/-! ### Part 1: Strict Wire-Count Conservation (No Copying / No Deletion) -/

private theorem bitWeight_le : ∀ {n : Nat} (v : Fin n → Bool), bitWeight v ≤ n
  | 0, _ => Nat.le_refl 0
  | n + 1, v => by
      have ih := bitWeight_le (fun i : Fin n => v ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩)
      show (if v ⟨n, Nat.lt_succ_self n⟩ then 1 else 0) +
        bitWeight (fun i : Fin n => v ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩) ≤ n + 1
      cases v ⟨n, Nat.lt_succ_self n⟩ <;> simp <;> omega

private theorem bitWeight_allTrue : ∀ n : Nat, bitWeight (fun _ : Fin n => true) = n
  | 0 => rfl
  | n + 1 => by
      show 1 + bitWeight (fun _ : Fin n => true) = n + 1
      rw [bitWeight_allTrue n]
      omega

private theorem consCirc_eq_width (n m : Nat) (h : Nonempty (ConsCirc n m)) : n = m := by
  rcases h with ⟨f⟩
  have h1 : n ≤ m := by
    have hw := f.preserves_weight (fun _ : Fin n => true)
    rw [bitWeight_allTrue n] at hw
    have hle := bitWeight_le (f.equiv (fun _ : Fin n => true))
    omega
  have h2 : m ≤ n := by
    have hw := (consDag f).preserves_weight (fun _ : Fin m => true)
    rw [bitWeight_allTrue m] at hw
    have hle := bitWeight_le ((consDag f).equiv (fun _ : Fin m => true))
    omega
  omega

private theorem no_copy_no_delete :
    (∀ n m, Nonempty (ConsCirc n m) → n = m) ∧
    ¬ Nonempty (ConsCirc 1 2) ∧ ¬ Nonempty (ConsCirc 1 0) :=
  ⟨consCirc_eq_width,
   fun h => by have := consCirc_eq_width 1 2 h; omega,
   fun h => by have := consCirc_eq_width 1 0 h; omega⟩

/-! ### Part 2: Faithful †-Monoidal Embedding `ConsCirc ↪ FinRel` -/

private theorem consCirc_ext {n m : Nat} {f g : ConsCirc n m}
    (h : ∀ x, f.equiv x = g.equiv x) : f = g := by
  cases f with
  | mk e₁ p₁ =>
    cases g with
    | mk e₂ p₂ =>
      have he : e₁ = e₂ := Equiv.ext h
      subst he
      rfl

private theorem embedCons_id (n : Nat) : embedCons (consId n) = relId n := rfl

private theorem embedCons_comp {n m k : Nat} (g : ConsCirc m k) (f : ConsCirc n m) :
    embedCons (consComp g f) = relComp (embedCons g) (embedCons f) := by
  funext x z
  apply propext
  constructor
  · intro h
    exact ⟨f.equiv x, rfl, h⟩
  · rintro ⟨y, rfl, h⟩
    exact h

private theorem embedCons_tensor {n₁ m₁ n₂ m₂ : Nat}
    (f : ConsCirc n₁ m₁) (g : ConsCirc n₂ m₂) :
    embedCons (consTensor f g) = relTensor (embedCons f) (embedCons g) := by
  funext u v
  apply propext
  constructor
  · intro h
    have hL : bitSplitLeft (bitAppend (f.equiv (bitSplitLeft u)) (g.equiv (bitSplitRight u))) =
        f.equiv (bitSplitLeft u) :=
      congrArg Prod.fst ((bitSplitEquiv m₁ m₂).right_inv (f.equiv (bitSplitLeft u), g.equiv (bitSplitRight u)))
    have hR : bitSplitRight (bitAppend (f.equiv (bitSplitLeft u)) (g.equiv (bitSplitRight u))) =
        g.equiv (bitSplitRight u) :=
      congrArg Prod.snd ((bitSplitEquiv m₁ m₂).right_inv (f.equiv (bitSplitLeft u), g.equiv (bitSplitRight u)))
    have h' : bitAppend (f.equiv (bitSplitLeft u)) (g.equiv (bitSplitRight u)) = v := h
    constructor
    · exact hL.symm.trans (congrArg bitSplitLeft h')
    · exact hR.symm.trans (congrArg bitSplitRight h')
  · rintro ⟨hL, hR⟩
    show bitAppend (f.equiv (bitSplitLeft u)) (g.equiv (bitSplitRight u)) = v
    rw [hL, hR]
    exact (bitSplitEquiv m₁ m₂).left_inv v

private theorem embedCons_dag {n m : Nat} (f : ConsCirc n m) :
    embedCons (consDag f) = relDag (embedCons f) := by
  funext y x
  apply propext
  constructor
  · intro h
    have h' : f.equiv.symm y = x := h
    show f.equiv x = y
    rw [← h', f.equiv.apply_symm_apply]
  · intro h
    show f.equiv.symm y = x
    rw [← h, f.equiv.symm_apply_apply]

private theorem embedCons_faithful {n m : Nat} (f g : ConsCirc n m)
    (h : embedCons f = embedCons g) : f = g := by
  apply consCirc_ext
  intro x
  have hx : embedCons f x (f.equiv x) = embedCons g x (f.equiv x) :=
    congrFun (congrFun h x) (f.equiv x)
  have h1 : g.equiv x = f.equiv x := Eq.mp hx rfl
  exact h1.symm

private theorem embedCons_unitary {n m : Nat} (f : ConsCirc n m) :
    relComp (embedCons f) (relDag (embedCons f)) = relId m ∧
    relComp (relDag (embedCons f)) (embedCons f) = relId n := by
  constructor
  · funext y₁ y₂
    apply propext
    constructor
    · rintro ⟨x, h1, h2⟩
      exact h1.symm.trans h2
    · intro h
      subst h
      exact ⟨f.equiv.symm y₁, f.equiv.apply_symm_apply y₁, f.equiv.apply_symm_apply y₁⟩
  · funext x₁ x₂
    apply propext
    constructor
    · rintro ⟨y, h1, h2⟩
      have heq : f.equiv x₁ = f.equiv x₂ := h1.trans h2.symm
      have := congrArg f.equiv.symm heq
      rw [f.equiv.symm_apply_apply, f.equiv.symm_apply_apply] at this
      exact this
    · intro h
      subst h
      exact ⟨f.equiv x₁, rfl, rfl⟩

/-! ### Part 3: Compact Closed Snake Identity in `FinRel` -/

private theorem finRel_snake (n : Nat) (x y : Fin n → Bool) :
    (∃ (a b c : Fin n → Bool),
      (relId n x a ∧ mllUnit n (fun i => Fin.elim0 i) (bitAppend b c)) ∧
      (mllCounit n (bitAppend a b) (fun i => Fin.elim0 i) ∧ relId n c y)) ↔
    relId n x y := by
  have hSplitL : ∀ (u v : Fin n → Bool), bitSplitLeft (bitAppend u v) = u :=
    fun u v => congrArg Prod.fst ((bitSplitEquiv n n).right_inv (u, v))
  have hSplitR : ∀ (u v : Fin n → Bool), bitSplitRight (bitAppend u v) = v :=
    fun u v => congrArg Prod.snd ((bitSplitEquiv n n).right_inv (u, v))
  constructor
  · rintro ⟨a, b, c, ⟨hxa, hbc⟩, ⟨hab, hcy⟩⟩
    unfold mllUnit at hbc
    unfold mllCounit at hab
    rw [hSplitL, hSplitR] at hbc hab
    exact hxa.trans (hab.trans (hbc.trans hcy))
  · intro hxy
    refine ⟨x, x, x, ⟨rfl, ?_⟩, ⟨?_, hxy⟩⟩
    · unfold mllUnit; rw [hSplitL, hSplitR]
    · unfold mllCounit; rw [hSplitL, hSplitR]

/-! ### Part 4: Universal Conservative Gate (`fredkinGate : ConsCirc 3 3`) -/

private theorem fredkin_involutive (v : Fin 3 → Bool) : fredkinFun (fredkinFun v) = v := by
  funext ⟨k, hk⟩
  cases h0 : v ⟨0, by decide⟩
  · match k, hk with
    | 0, _ => unfold fredkinFun; simp only [h0, Bool.false_eq_true, ↓reduceIte]
    | 1, _ => unfold fredkinFun; simp only [h0, Bool.false_eq_true, ↓reduceIte]
    | 2, _ => unfold fredkinFun; simp only [h0, Bool.false_eq_true, ↓reduceIte]
  · match k, hk with
    | 0, _ => unfold fredkinFun; simp only [h0, ↓reduceIte]
    | 1, _ => unfold fredkinFun; simp only [h0, ↓reduceIte]
    | 2, _ => unfold fredkinFun; simp only [h0, ↓reduceIte]

private theorem fredkin_weight (v : Fin 3 → Bool) : bitWeight (fredkinFun v) = bitWeight v := by
  show (if fredkinFun v ⟨2, by decide⟩ then 1 else 0) +
      ((if fredkinFun v ⟨1, by decide⟩ then 1 else 0) +
       ((if fredkinFun v ⟨0, by decide⟩ then 1 else 0) + 0)) =
    (if v ⟨2, by decide⟩ then 1 else 0) +
      ((if v ⟨1, by decide⟩ then 1 else 0) +
       ((if v ⟨0, by decide⟩ then 1 else 0) + 0))
  unfold fredkinFun
  cases h0 : v ⟨0, by decide⟩ <;>
    cases h1 : v ⟨1, by decide⟩ <;>
    cases h2 : v ⟨2, by decide⟩ <;>
    rfl

private def fredkinGate : ConsCirc 3 3 where
  equiv :=
    { toFun := fredkinFun
      invFun := fredkinFun
      left_inv := fredkin_involutive
      right_inv := fredkin_involutive }
  preserves_weight := fredkin_weight

private theorem fredkin_witness :
    ∃ F : ConsCirc 3 3,
      (∀ v, F.equiv v = fredkinFun v) ∧
      consDag F = F ∧
      consComp F F = consId 3 ∧
      ¬ isWirePerm F := by
  refine ⟨fredkinGate, fun _ => rfl, ?_, ?_, ?_⟩
  · exact consCirc_ext (fun _ => rfl)
  · exact consCirc_ext fredkin_involutive
  · rintro ⟨σ, hσ⟩
    -- Test on v₁ = (true, true, false) where fredkin swaps bits 1 and 2,
    -- and v₂ = (false, true, false) where fredkin leaves bits 1 and 2 fixed.
    let v₁ : Fin 3 → Bool := fun i => match i.val with | 0 => true | 1 => true | _ => false
    let v₂ : Fin 3 → Bool := fun i => match i.val with | 0 => false | 1 => true | _ => false
    have h1' : v₁ (σ ⟨1, by decide⟩) = false := by rw [← hσ v₁ ⟨1, by decide⟩]; rfl
    have h2' : v₂ (σ ⟨1, by decide⟩) = true := by rw [← hσ v₂ ⟨1, by decide⟩]; rfl
    generalize σ ⟨1, by decide⟩ = idx at h1' h2'
    rcases idx with ⟨k, hk⟩
    match k, hk with
    | 0, _ => exact Bool.noConfusion h1'
    | 1, _ => exact Bool.noConfusion h1'
    | 2, _ => exact Bool.noConfusion h2'

/-! ### Part 5: Strict Three-Level Hierarchy (`ConsCirc ⊊ RevCirc ⊊ FinRel`) -/

private theorem hierarchy_witnesses :
    (relComp (embedRev notGate) (relDag (embedRev notGate)) = relId 1 ∧
      ¬ IsWeightPreserving notGate) ∧
    ¬ Nonempty (RevCirc 0 2) := by
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · funext y₁ y₂
    apply propext
    constructor
    · rintro ⟨x, h1, h2⟩
      exact h1.symm.trans h2
    · intro h
      subst h
      exact ⟨notGate.symm y₁, notGate.apply_symm_apply y₁, notGate.apply_symm_apply y₁⟩
  · intro hw
    have h0 := hw (fun _ : Fin 1 => false)
    have hL : bitWeight (notGate (fun _ : Fin 1 => false)) = 1 := rfl
    have hR : bitWeight (fun _ : Fin 1 => false) = 0 := rfl
    rw [hL, hR] at h0
    exact Nat.noConfusion h0
  · rintro ⟨e⟩
    let v₁ : Fin 2 → Bool := fun _ => false
    let v₂ : Fin 2 → Bool := fun _ => true
    have hEq0 : e.symm v₁ = e.symm v₂ := funext (fun i => Fin.elim0 i)
    have hEq := congrArg e hEq0
    rw [e.apply_symm_apply, e.apply_symm_apply] at hEq
    have hbit := congrFun hEq ⟨0, by decide⟩
    exact Bool.noConfusion hbit

end OMA.P_mo_44431

/-! ### Final Theorem Binding (`OMA.solution`) -/

theorem OMA.solution : type_of% @OMA.S_mo_44431.main :=
  ⟨OMA.P_mo_44431.no_copy_no_delete,
   ⟨OMA.P_mo_44431.embedCons_id,
    fun g f => OMA.P_mo_44431.embedCons_comp g f,
    fun f g => OMA.P_mo_44431.embedCons_tensor f g,
    fun f => OMA.P_mo_44431.embedCons_dag f,
    fun f g h => OMA.P_mo_44431.embedCons_faithful f g h,
    fun f => OMA.P_mo_44431.embedCons_unitary f⟩,
   OMA.P_mo_44431.finRel_snake,
   OMA.P_mo_44431.fredkin_witness,
   OMA.P_mo_44431.hierarchy_witnesses⟩
