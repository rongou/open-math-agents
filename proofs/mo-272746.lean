import OMAStatements.S_mo_272746

namespace OMA.S_mo_272746

/-! ### Part 1: Non-degeneracy of Cantor space -/

private def embedNat : Nat → Cantor :=
  fun n k => decide (k = n)

private theorem inj_nat_cantor : Inj Nat Cantor := by
  refine ⟨embedNat, ?_⟩
  intro m n h
  have hm : decide (m = m) = decide (m = n) := congrFun h m
  have h1 : decide (m = m) = true := decide_eq_true rfl
  rw [h1] at hm
  exact of_decide_eq_true hm.symm

private def cantorDiag (f : Nat → Cantor) : Cantor :=
  fun n => !(f n n)

private theorem cantorDiag_ne (f : Nat → Cantor) (n : Nat) :
    f n ≠ cantorDiag f := by
  intro h
  have hn : f n n = !(f n n) := congrFun h n
  cases hval : f n n
  · rw [hval] at hn; cases hn
  · rw [hval] at hn; cases hn

private theorem not_surj_nat_cantor : ¬ Surj Nat Cantor := by
  rintro ⟨f, hf⟩
  obtain ⟨n, hn⟩ := hf (cantorDiag f)
  exact cantorDiag_ne f n hn

private theorem not_equiv_cantor_nat : ¬ Nonempty (Cantor ≃ Nat) := by
  rintro ⟨e⟩
  exact not_surj_nat_cantor ⟨e.symm, fun x => ⟨e x, e.symm_apply_apply x⟩⟩

private def cantorPair : Cantor ≃ Cantor × Cantor where
  toFun s := (fun n => s (2 * n), fun n => s (2 * n + 1))
  invFun p k := if k % 2 = 0 then p.1 (k / 2) else p.2 (k / 2)
  left_inv s := by
    funext k
    by_cases hk : k % 2 = 0
    · simp only [hk, ↓reduceIte]
      have h2 : 2 * (k / 2) = k := by omega
      rw [h2]
    · simp only [hk, ↓reduceIte]
      have h2 : 2 * (k / 2) + 1 = k := by omega
      rw [h2]
  right_inv p := by
    cases p with
    | mk a b =>
      apply Prod.ext
      · funext n
        have hmod : (2 * n) % 2 = 0 := by omega
        have hdiv : (2 * n) / 2 = n := by omega
        simp only [hmod, ↓reduceIte, hdiv]
      · funext n
        have hmod : (2 * n + 1) % 2 ≠ 0 := by omega
        have hdiv : (2 * n + 1) / 2 = n := by omega
        simp only [hmod, ↓reduceIte, hdiv]

/-! ### Part 2: Constructive proof of Asaf's ZF implication -/

private def embedSum : Cantor ⊕ Nat → Cantor
  | Sum.inl s => fun k => match k with | 0 => true | n + 1 => s n
  | Sum.inr m => fun k => match k with | 0 => false | n + 1 => decide (n = m)

private theorem embedSum_inj : Function.Injective embedSum := by
  intro u v h
  cases u with
  | inl s₁ =>
    cases v with
    | inl s₂ =>
      apply congrArg Sum.inl
      funext n
      exact congrFun h (n + 1)
    | inr m =>
      have h0 : true = false := congrFun h 0
      cases h0
  | inr m₁ =>
    cases v with
    | inl s₂ =>
      have h0 : false = true := congrFun h 0
      cases h0
    | inr m₂ =>
      apply congrArg Sum.inr
      have hm : decide (m₁ = m₁) = decide (m₁ = m₂) := congrFun h (m₁ + 1)
      have h1 : decide (m₁ = m₁) = true := decide_eq_true rfl
      rw [h1] at hm
      exact of_decide_eq_true hm.symm

private def augSet (A : Cantor → Prop) : Cantor → Prop :=
  fun y => (∃ x, A x ∧ embedSum (Sum.inl x) = y) ∨ (∃ n, embedSum (Sum.inr n) = y)

private theorem augSet_tail_mem {A : Cantor → Prop} {y : Cantor}
    (hy : augSet A y) (h0 : y 0 = true) : A (fun k => y (k + 1)) := by
  cases hy with
  | inl hx =>
    obtain ⟨x, hAx, hxy⟩ := hx
    have hEq : (fun k => y (k + 1)) = x := by
      funext k
      have hk := congrFun hxy (k + 1)
      exact hk.symm
    rw [hEq]
    exact hAx
  | inr hn =>
    obtain ⟨n, hny⟩ := hn
    have hcontra : false = true := (congrFun hny 0).trans h0
    cases hcontra

private theorem noIntermSurjCH_implies_rathjenCH : NoIntermSurjCH → RathjenCH := by
  intro hCH A hInh
  obtain ⟨x₀, hx₀⟩ := hInh
  have hInjNat : Inj Nat {y : Cantor // augSet A y} := by
    refine ⟨fun n => ⟨embedSum (Sum.inr n), Or.inr ⟨n, rfl⟩⟩, ?_⟩
    intro m n h
    have h' : embedSum (Sum.inr m) = embedSum (Sum.inr n) := congrArg Subtype.val h
    exact Sum.inr.inj (embedSum_inj h')
  cases hCH (augSet A) hInjNat with
  | inl hSurjNat =>
    left
    obtain ⟨p, hp⟩ := hSurjNat
    refine ⟨fun n =>
      if h0 : (p n).val 0 = true then
        ⟨fun k => (p n).val (k + 1), augSet_tail_mem (p n).property h0⟩
      else
        ⟨x₀, hx₀⟩, ?_⟩
    intro ⟨x, hx⟩
    obtain ⟨n, hn⟩ := hp ⟨embedSum (Sum.inl x), Or.inl ⟨x, hx, rfl⟩⟩
    refine ⟨n, ?_⟩
    have h0 : (p n).val 0 = true := by rw [hn]; rfl
    simp only [h0, ↓reduceDIte]
    apply Subtype.ext
    funext k
    exact congrFun (congrArg Subtype.val hn) (k + 1)
  | inr hSurjCantor =>
    right
    obtain ⟨q, hq⟩ := hSurjCantor
    let h : {y : Cantor // augSet A y} → Cantor × Cantor := fun y => cantorPair (q y)
    let c₀ : Cantor := cantorDiag (fun n => (h ⟨embedSum (Sum.inr n), Or.inr ⟨n, rfl⟩⟩).1)
    refine ⟨fun a => (h ⟨embedSum (Sum.inl a.val), Or.inl ⟨a.val, a.property, rfl⟩⟩).2, ?_⟩
    intro z
    obtain ⟨y, hy⟩ := hq (cantorPair.symm (c₀, z))
    have hhy : h y = (c₀, z) := by
      change cantorPair (q y) = (c₀, z)
      rw [hy, cantorPair.apply_symm_apply]
    cases y.property with
    | inl hx =>
      obtain ⟨x, hAx, hxy⟩ := hx
      refine ⟨⟨x, hAx⟩, ?_⟩
      have hyEq : (⟨embedSum (Sum.inl x), Or.inl ⟨x, hAx, rfl⟩⟩ : {y : Cantor // augSet A y}) = y :=
        Subtype.ext hxy
      change (h ⟨embedSum (Sum.inl x), Or.inl ⟨x, hAx, rfl⟩⟩).2 = z
      rw [hyEq, hhy]
    | inr hn =>
      obtain ⟨n, hny⟩ := hn
      have hyEq : (⟨embedSum (Sum.inr n), Or.inr ⟨n, rfl⟩⟩ : {y : Cantor // augSet A y}) = y :=
        Subtype.ext hny
      have h1 : (h ⟨embedSum (Sum.inr n), Or.inr ⟨n, rfl⟩⟩).1 = c₀ := by
        rw [hyEq, hhy]
      exact False.elim (cantorDiag_ne (fun m => (h ⟨embedSum (Sum.inr m), Or.inr ⟨m, rfl⟩⟩).1) n h1)

private theorem equivCH_implies_noIntermSurjCH : EquivCH → NoIntermSurjCH := by
  intro hCH A hInj
  cases hCH A hInj with
  | inl hEq =>
    left
    obtain ⟨e⟩ := hEq
    exact ⟨e.symm, fun a => ⟨e a, e.symm_apply_apply a⟩⟩
  | inr hEq =>
    right
    obtain ⟨e⟩ := hEq
    exact ⟨e, fun c => ⟨e.symm c, e.apply_symm_apply c⟩⟩

private theorem equivCH_implies_rathjenCH : EquivCH → RathjenCH :=
  fun h => noIntermSurjCH_implies_rathjenCH (equivCH_implies_noIntermSurjCH h)

/-! ### Part 3: Converse under the Partition Principle & Cantor–Bernstein -/

private theorem pp_rathjenCH_implies_cardCH_inj :
    PartitionPrincipleCantor → RathjenCH → CardCH_Inj := by
  intro hPP hR A hInj
  obtain ⟨f, _⟩ := hInj
  have hInh : ∃ x, A x := ⟨(f 0).val, (f 0).property⟩
  cases hR A hInh with
  | inl hSurjNat => exact Or.inl ((hPP A).1 hSurjNat)
  | inr hSurjCantor => exact Or.inr ((hPP A).2 hSurjCantor)

private theorem pp_rathjenCH_no_intermediate :
    PartitionPrincipleCantor → RathjenCH →
      ¬ ∃ A : Cantor → Prop,
        Inj Nat {x : Cantor // A x} ∧
        ¬ Inj {x : Cantor // A x} Nat ∧
        ¬ Inj Cantor {x : Cantor // A x} := by
  intro hPP hR hEx
  obtain ⟨A, hInj, hNotNat, hNotCantor⟩ := hEx
  cases pp_rathjenCH_implies_cardCH_inj hPP hR A hInj with
  | inl h => exact hNotNat h
  | inr h => exact hNotCantor h

private theorem pp_cb_rathjenCH_iff_equivCH :
    PartitionPrincipleCantor → CantorBernsteinCantor → (RathjenCH ↔ EquivCH) := by
  intro hPP hCB
  constructor
  · intro hR A hInj
    cases pp_rathjenCH_implies_cardCH_inj hPP hR A hInj with
    | inl hInjNat => exact Or.inl ((hCB A).1 hInj hInjNat)
    | inr hInjCantor => exact Or.inr ((hCB A).2 hInjCantor)
  · exact equivCH_implies_rathjenCH

/-! ### Part 4: Equivariant `ℤ/4ℤ`-set positive & negative separation witnesses -/

private def homNatToTriv : Z4Hom z4Nat z4Triv where
  toFun n := ⟨Sum.inl (Sum.inl n), trivial⟩
  map_act _ _ := rfl

private def homTrivToNat : Z4Hom z4Triv z4Nat where
  toFun x := match x with
    | ⟨Sum.inl (Sum.inl n), _⟩ => n
    | ⟨Sum.inl (Sum.inr _), h⟩ => False.elim h
    | ⟨Sum.inr _, h⟩ => False.elim h
  map_act _ x := by
    cases x with
    | mk v hv =>
      cases v with
      | inl y =>
        cases y with
        | inl n => rfl
        | inr _ => exact False.elim hv
      | inr _ => exact False.elim hv

private theorem z4Inj_nat_triv : Z4Inj z4Nat z4Triv := by
  refine ⟨homNatToTriv, ?_⟩
  intro m n h
  exact Sum.inl.inj (Sum.inl.inj (congrArg Subtype.val h))

private theorem z4Inj_triv_nat : Z4Inj z4Triv z4Nat := by
  refine ⟨homTrivToNat, ?_⟩
  intro x y h
  cases x with
  | mk vx hvx =>
    cases vx with
    | inl ux =>
      cases ux with
      | inl nx =>
        cases y with
        | mk vy hvy =>
          cases vy with
          | inl uy =>
            cases uy with
            | inl ny =>
              have hEq : nx = ny := h
              exact Subtype.ext (by rw [hEq])
            | inr _ => exact False.elim hvy
          | inr _ => exact False.elim hvy
      | inr _ => exact False.elim hvx
    | inr _ => exact False.elim hvx

private theorem z4Surj_nat_triv : Z4Surj z4Nat z4Triv := by
  refine ⟨homNatToTriv, ?_⟩
  intro x
  cases x with
  | mk v hv =>
    cases v with
    | inl y =>
      cases y with
      | inl n => exact ⟨n, rfl⟩
      | inr _ => exact False.elim hv
    | inr _ => exact False.elim hv

private def homNatToInterm : Z4Hom z4Nat z4Interm where
  toFun n := ⟨Sum.inl (Sum.inl n), trivial⟩
  map_act _ _ := rfl

private theorem z4Inj_nat_interm : Z4Inj z4Nat z4Interm := by
  refine ⟨homNatToInterm, ?_⟩
  intro m n h
  exact Sum.inl.inj (Sum.inl.inj (congrArg Subtype.val h))

private theorem not_z4Inj_interm_nat : ¬ Z4Inj z4Interm z4Nat := by
  rintro ⟨f, hf⟩
  let x₀ : z4Interm.carrier := ⟨Sum.inr (0, ⟨0, by decide⟩), trivial⟩
  let g₁ : Fin 4 := ⟨1, by decide⟩
  have hEq : f.toFun (z4Interm.act g₁ x₀) = f.toFun x₀ := f.map_act g₁ x₀
  have hAct : z4Interm.act g₁ x₀ = x₀ := hf hEq
  have hVal : (⟨1, by decide⟩ : Fin 4) = ⟨0, by decide⟩ := by
    have h1 := congrArg Subtype.val hAct
    have h2 := Sum.inr.inj h1
    exact congrArg Prod.snd h2
  have h10 : (1 : Nat) = 0 := congrArg Fin.val hVal
  cases h10

private def homIntermToSpace : Z4Hom z4Interm z4Space where
  toFun x := match x with
    | ⟨Sum.inl (Sum.inl n), _⟩ => Sum.inl (Sum.inl n)
    | ⟨Sum.inl (Sum.inr _), h⟩ => False.elim h
    | ⟨Sum.inr (0, k), _⟩ =>
        Sum.inl (Sum.inr ⟨k.val % 2, Nat.mod_lt _ (by decide)⟩)
    | ⟨Sum.inr (n + 1, k), _⟩ => Sum.inr (n, k)
  map_act g x := by
    cases x with
    | mk v hv =>
      cases v with
      | inl y =>
        cases y with
        | inl n => rfl
        | inr _ => exact False.elim hv
      | inr p =>
        cases p with
        | mk n k =>
          cases n with
          | zero =>
            apply congrArg (fun t => Sum.inl (Sum.inr t))
            apply Fin.ext
            change ((g.val + k.val) % 4) % 2 = (g.val + k.val % 2) % 2
            omega
          | succ m => rfl

private theorem z4Surj_interm_space : Z4Surj z4Interm z4Space := by
  refine ⟨homIntermToSpace, ?_⟩
  intro y
  cases y with
  | inl u =>
    cases u with
    | inl n => exact ⟨⟨Sum.inl (Sum.inl n), trivial⟩, rfl⟩
    | inr b =>
      refine ⟨⟨Sum.inr (0, ⟨b.val, by omega⟩), trivial⟩, ?_⟩
      apply congrArg (fun t => Sum.inl (Sum.inr t))
      apply Fin.ext
      change b.val % 2 = b.val
      have hb : b.val < 2 := b.isLt
      omega
  | inr p =>
    cases p with
    | mk n k => exact ⟨⟨Sum.inr (n + 1, k), trivial⟩, rfl⟩

private theorem not_z4Inj_space_interm : ¬ Z4Inj z4Space z4Interm := by
  rintro ⟨f, hf⟩
  let z : z4Space.carrier := Sum.inl (Sum.inr ⟨0, by decide⟩)
  let g₁ : Fin 4 := ⟨1, by decide⟩
  let g₂ : Fin 4 := ⟨2, by decide⟩
  have hz₂ : z4Space.act g₂ z = z := by
    apply congrArg (fun t => Sum.inl (Sum.inr t))
    apply Fin.ext
    decide
  have hfz₂ : z4Interm.act g₂ (f.toFun z) = f.toFun z := by
    rw [← f.map_act g₂ z, hz₂]
  cases hfz : f.toFun z with
  | mk v hv =>
    cases v with
    | inl u =>
      cases u with
      | inl n =>
        have h1 : f.toFun (z4Space.act g₁ z) = f.toFun z := by
          rw [f.map_act g₁ z, hfz]
          rfl
        have hz₁ : z4Space.act g₁ z = z := hf h1
        have h10 : (1 : Nat) = 0 := by
          have h' := Sum.inr.inj (Sum.inl.inj hz₁)
          exact congrArg Fin.val h'
        cases h10
      | inr _ => exact False.elim hv
    | inr p =>
      cases p with
      | mk n k =>
        rw [hfz] at hfz₂
        have hVal : (2 + k.val) % 4 = k.val := by
          have h1 := congrArg Subtype.val hfz₂
          have h2 := congrArg Prod.snd (Sum.inr.inj h1)
          exact congrArg Fin.val h2
        have hk : k.val < 4 := k.isLt
        omega

end OMA.S_mo_272746

theorem OMA.solution : type_of% @OMA.S_mo_272746.main :=
  ⟨⟨OMA.S_mo_272746.inj_nat_cantor,
    OMA.S_mo_272746.not_surj_nat_cantor,
    OMA.S_mo_272746.not_equiv_cantor_nat,
    ⟨OMA.S_mo_272746.cantorPair⟩⟩,
   ⟨OMA.S_mo_272746.noIntermSurjCH_implies_rathjenCH,
    OMA.S_mo_272746.equivCH_implies_rathjenCH⟩,
   ⟨OMA.S_mo_272746.pp_rathjenCH_implies_cardCH_inj,
    OMA.S_mo_272746.pp_rathjenCH_no_intermediate,
    OMA.S_mo_272746.pp_cb_rathjenCH_iff_equivCH⟩,
   ⟨⟨OMA.S_mo_272746.z4Inj_nat_triv,
     OMA.S_mo_272746.z4Inj_triv_nat,
     OMA.S_mo_272746.z4Surj_nat_triv⟩,
    ⟨OMA.S_mo_272746.z4Inj_nat_interm,
     OMA.S_mo_272746.not_z4Inj_interm_nat,
     OMA.S_mo_272746.z4Surj_interm_space,
     OMA.S_mo_272746.not_z4Inj_space_interm⟩⟩⟩
