import OMAStatements.S_mo_508874
import Mathlib
open OMA.S_mo_508874

def OMA.S_mo_508874.acg (T : Type) (zero : T) (add : T → T → T) (neg : T → T)
    (h1 : ∀ a b c, add (add a b) c = add a (add b c)) (h2 : ∀ a b, add a b = add b a)
    (h3 : ∀ a, add zero a = a) (h4 : ∀ a, add (neg a) a = zero) : AddCommGroup T :=
  { add := add, zero := zero, neg := neg, add_assoc := h1, zero_add := h3,
    add_zero := fun a => (h2 a zero).trans (h3 a), neg_add_cancel := h4, add_comm := h2,
    nsmul := fun n a => @Nat.rec (fun _ => T) zero (fun _ acc => add acc a) n,
    nsmul_zero := fun _ => rfl, nsmul_succ := fun _ _ => rfl,
    zsmul := fun z a => match z with
      | Int.ofNat n => @Nat.rec (fun _ => T) zero (fun _ acc => add acc a) n
      | Int.negSucc n => neg (@Nat.rec (fun _ => T) zero (fun _ acc => add acc a) (n + 1)),
    zsmul_zero' := fun _ => rfl, zsmul_succ' := fun _ _ => rfl, zsmul_neg' := fun _ _ => rfl }

def OMA.S_mo_508874.iK (K : CRing) : AddCommGroup K.carrier :=
  acg K.carrier K.zero K.add K.neg K.add_assoc K.add_comm K.zero_add K.add_left_neg

def OMA.S_mo_508874.iM {K : CRing} (M : KMod K) : AddCommGroup M.carrier :=
  acg M.carrier M.zero M.add M.neg M.add_assoc M.add_comm M.zero_add M.add_left_neg

theorem OMA.S_mo_508874.gen {K : CRing} (D : DMCoarseChowData K) :
    (∀ α β1 β2, D.interDeg α (D.A_stack_c.add β1 (D.A_stack_c.neg β2)) =
      K.add (D.interDeg α β1) (K.neg (D.interDeg α β2))) ∧
    (∀ α1 α2 β, D.interDeg (D.A_stack_k.add α1 (D.A_stack_k.neg α2)) β =
      K.add (D.interDeg α1 β) (K.neg (D.interDeg α2 β))) ∧
    (∀ x y : K.carrier, K.add x (K.neg y) = K.zero ↔ x = y) ∧
    (∀ x, K.mul D.degFactor x = K.zero ↔ x = K.zero) ∧
    (∀ x1 x2, D.piPush.toHom.fn (D.A_stack_k.add x1 (D.A_stack_k.neg x2)) =
      D.A_coarse_k.add (D.piPush.toHom.fn x1) (D.A_coarse_k.neg (D.piPush.toHom.fn x2))) ∧
    (∀ β, D.interDeg D.A_stack_k.zero β = K.zero) ∧
    (∀ x, D.A_coarse_k.add x (D.A_coarse_k.neg (D.piPush.toHom.fn D.A_stack_k.zero)) = x) := by
  let _ : AddCommGroup K.carrier := iK K
  let _ : AddCommGroup D.A_stack_k.carrier := iM D.A_stack_k
  let _ : AddCommGroup D.A_stack_c.carrier := iM D.A_stack_c
  let _ : AddCommGroup D.A_coarse_k.carrier := iM D.A_coarse_k
  have mz : ∀ a, K.mul a K.zero = K.zero := by
    intro a
    have h : K.mul a K.zero + K.mul a K.zero = K.mul a K.zero + 0 := by
      have := K.left_distrib a K.zero K.zero
      rw [K.zero_add] at this
      exact this.symm.trans (add_zero _).symm
    exact add_left_cancel h
  refine ⟨fun α β1 β2 => ?_, fun α1 α2 β => ?_, fun x y => ?_, fun x => ?_, fun x1 x2 => ?_,
    fun β => ?_, fun x => ?_⟩
  · exact (AddMonoidHom.mk' (fun β => D.interDeg α β) (fun a b => D.interDeg_add_right α a b)).map_sub
      β1 β2
  · exact (AddMonoidHom.mk' (fun α => D.interDeg α β) (fun a b => D.interDeg_add_left a b β)).map_sub
      α1 α2
  · exact sub_eq_zero
  · constructor
    · intro h
      calc x = K.mul K.one x := (K.one_mul x).symm
        _ = K.mul (K.mul D.degFactorInv D.degFactor) x := by rw [D.degFactor_inv]
        _ = K.mul D.degFactorInv (K.mul D.degFactor x) := K.mul_assoc _ _ _
        _ = K.zero := by rw [h, mz]
    · intro h
      rw [h, mz]
  · exact (AddMonoidHom.mk' D.piPush.toHom.fn D.piPush.toHom.map_add).map_sub x1 x2
  · exact (AddMonoidHom.mk' (fun α => D.interDeg α β) (fun a b => D.interDeg_add_left a b β)).map_zero
  · have h0 : D.piPush.toHom.fn D.A_stack_k.zero = D.A_coarse_k.zero :=
      (AddMonoidHom.mk' D.piPush.toHom.fn D.piPush.toHom.map_add).map_zero
    rw [h0]
    show x + -0 = x
    rw [neg_zero, add_zero]

theorem OMA.S_mo_508874.p1 {K : CRing} (D : DMCoarseChowData K) :
    (∀ α, IsStackNumTriv D α → IsCoarseNumTriv D (D.piPush.toHom.fn α)) ∧
       (∃ q : NInt D → NOp D,
          (∀ α, q (Quot.mk (StackNumRel D) α) = Quot.mk (CoarseNumRel D) (D.piPush.toHom.fn α)) ∧
          (∀ y : NOp D, ∃ x : NInt D, q x = y)) ∧
       (∃ pairInt : NInt D → NIntComp D → K.carrier,
          (∀ α β, pairInt (Quot.mk (StackNumRel D) α) (Quot.mk (CompNumRel D) β) = D.interDeg α β) ∧
          (∀ x1 x2 : NInt D, (∀ y : NIntComp D, pairInt x1 y = pairInt x2 y) → x1 = x2) ∧
          (∀ y1 y2 : NIntComp D, (∀ x : NInt D, pairInt x y1 = pairInt x y2) → y1 = y2)) := by
  obtain ⟨g1, g2, g4, g5, g6, _, _⟩ := OMA.S_mo_508874.gen D
  have stc : ∀ α, IsStackNumTriv D α → IsCoarseNumTriv D (D.piPush.toHom.fn α) := by
    intro α h c
    rw [D.proj_formula, h (D.piPull.fn c)]
    exact (g5 _).mpr rfl
  refine ⟨stc, ⟨Quot.lift (fun α => Quot.mk (CoarseNumRel D) (D.piPush.toHom.fn α))
    (fun a1 a2 h => Quot.sound (by
      show IsCoarseNumTriv D (D.A_coarse_k.add (D.piPush.toHom.fn a1)
        (D.A_coarse_k.neg (D.piPush.toHom.fn a2)))
      rw [← g6]
      exact stc _ h)), fun α => rfl, ?_⟩, ?_⟩
  · intro y
    obtain ⟨x, rfl⟩ := Quot.exists_rep y
    refine ⟨Quot.mk _ (D.piPush.invHom.fn x), ?_⟩
    show Quot.mk (CoarseNumRel D) (D.piPush.toHom.fn (D.piPush.invHom.fn x)) = _
    rw [D.piPush.right_inv]
  · refine ⟨Quot.lift₂ (fun α β => D.interDeg α β)
      (fun a b1 b2 h => (g4 _ _).mp (by rw [← g1]; exact h a))
      (fun a1 a2 b h => (g4 _ _).mp (by rw [← g2]; exact h b)), fun α β => rfl, ?_, ?_⟩
    · intro x1 x2 h
      obtain ⟨a, rfl⟩ := Quot.exists_rep x1
      obtain ⟨b, rfl⟩ := Quot.exists_rep x2
      apply Quot.sound
      intro β
      rw [g2]
      exact (g4 _ _).mpr (h (Quot.mk _ β))
    · intro y1 y2 h
      obtain ⟨a, rfl⟩ := Quot.exists_rep y1
      obtain ⟨b, rfl⟩ := Quot.exists_rep y2
      apply Quot.sound
      intro α
      rw [g1]
      exact (g4 _ _).mpr (h (Quot.mk _ α))

theorem OMA.S_mo_508874.p2 {K : CRing} (D : DMCoarseChowData K) :
    ((∀ α, IsCoarseNumTriv D (D.piPush.toHom.fn α) → IsStackNumTriv D α) ↔
        (∃ pairOp : NOp D → NIntComp D → K.carrier,
           ∀ α β, pairOp (Quot.mk (CoarseNumRel D) (D.piPush.toHom.fn α))
                         (Quot.mk (CompNumRel D) β) = D.interDeg α β)) ∧
       ((∀ α, IsCoarseNumTriv D (D.piPush.toHom.fn α) → IsStackNumTriv D α) ↔
        (∀ α, (∀ c, D.interDeg α (D.piPull.fn c) = K.zero) → IsStackNumTriv D α)) ∧
       ((∀ β : D.A_stack_c.carrier, ∃ c : D.Op_coarse_k.carrier, D.piPull.fn c = β) →
        ∀ α, IsCoarseNumTriv D (D.piPush.toHom.fn α) → IsStackNumTriv D α) := by
  obtain ⟨g1, g2, g4, g5, g6, g8, g9⟩ := OMA.S_mo_508874.gen D
  have ce : ∀ α, IsCoarseNumTriv D (D.piPush.toHom.fn α) ↔
      ∀ c, D.interDeg α (D.piPull.fn c) = K.zero := fun α =>
    forall_congr' fun c => by rw [D.proj_formula]; exact g5 _
  refine ⟨⟨fun ha => ?_, fun hb => ?_⟩, ⟨fun ha α hc => ha α ((ce α).mpr hc),
    fun hc α h => hc α ((ce α).mp h)⟩, fun hs α h β => ?_⟩
  · refine ⟨Quot.lift₂ (fun x β => D.interDeg (D.piPush.invHom.fn x) β)
      (fun a b1 b2 h => (g4 _ _).mp (by rw [← g1]; exact h _))
      (fun x1 x2 b h => (g4 _ _).mp (by
        rw [← g2]
        apply ha
        rw [g6, D.piPush.right_inv, D.piPush.right_inv]
        exact h)), fun α β => ?_⟩
    show D.interDeg (D.piPush.invHom.fn (D.piPush.toHom.fn α)) β = D.interDeg α β
    rw [D.piPush.left_inv]
  · obtain ⟨pairOp, hp⟩ := hb
    intro α h β
    have e : Quot.mk (CoarseNumRel D) (D.piPush.toHom.fn α) =
        Quot.mk (CoarseNumRel D) (D.piPush.toHom.fn D.A_stack_k.zero) := Quot.sound (by
      show IsCoarseNumTriv D (D.A_coarse_k.add (D.piPush.toHom.fn α)
        (D.A_coarse_k.neg (D.piPush.toHom.fn D.A_stack_k.zero)))
      rw [g9]
      exact h)
    rw [← hp α β, e, hp, g8]
  · obtain ⟨c, rfl⟩ := hs β
    exact (ce α).mp h c

theorem OMA.S_mo_508874.rd (a b c : f3Ring.carrier) :
    f3Ring.mul (f3Ring.add a b) c = f3Ring.add (f3Ring.mul a c) (f3Ring.mul b c) := by
  rw [f3Ring.mul_comm, f3Ring.left_distrib, f3Ring.mul_comm c, f3Ring.mul_comm c]

def OMA.S_mo_508874.F3M : KMod f3Ring where
  carrier := f3Ring.carrier
  zero := f3Ring.zero
  add := f3Ring.add
  neg := f3Ring.neg
  smul := f3Ring.mul
  add_assoc := f3Ring.add_assoc
  add_comm := f3Ring.add_comm
  zero_add := f3Ring.zero_add
  add_left_neg := f3Ring.add_left_neg
  one_smul := f3Ring.one_mul
  mul_smul := f3Ring.mul_assoc
  smul_add := f3Ring.left_distrib
  add_smul := OMA.S_mo_508874.rd

def OMA.S_mo_508874.idH : KModHom F3M F3M := ⟨fun x => x, fun _ _ => rfl, fun _ _ => rfl⟩

def OMA.S_mo_508874.D1 : DMCoarseChowData f3Ring where
  A_stack_k := F3M
  A_stack_c := F3M
  A_coarse_k := F3M
  Op_coarse_k := F3M
  piPush := ⟨idH, idH, fun _ => rfl, fun _ => rfl⟩
  piPull := idH
  interDeg := f3Ring.mul
  interDeg_add_left := fun a b c => OMA.S_mo_508874.rd a b c
  interDeg_add_right := fun a b c => f3Ring.left_distrib a b c
  interDeg_smul_left := fun r a b => f3Ring.mul_assoc r a b
  interDeg_smul_right := fun r a b => (f3Ring.mul_assoc a r b).symm.trans
    ((congrArg (fun z => f3Ring.mul z b) (f3Ring.mul_comm a r)).trans (f3Ring.mul_assoc r a b))
  opDeg := fun c x => f3Ring.mul (2 : Fin 3) (f3Ring.mul x c)
  opDeg_add_right := fun c x1 x2 =>
    (congrArg (f3Ring.mul (2 : Fin 3)) (OMA.S_mo_508874.rd x1 x2 c)).trans
      (f3Ring.left_distrib (2 : Fin 3) _ _)
  degFactor := (2 : Fin 3)
  degFactorInv := (2 : Fin 3)
  degFactor_inv := rfl
  proj_formula := fun _ _ => rfl

def OMA.S_mo_508874.zH : KModHom F3M F3M :=
  ⟨fun _ => f3Ring.zero, fun _ _ => rfl, fun _ _ => rfl⟩

def OMA.S_mo_508874.D2 : DMCoarseChowData f3Ring where
  A_stack_k := F3M
  A_stack_c := F3M
  A_coarse_k := F3M
  Op_coarse_k := F3M
  piPush := ⟨idH, idH, fun _ => rfl, fun _ => rfl⟩
  piPull := zH
  interDeg := f3Ring.mul
  interDeg_add_left := fun a b c => OMA.S_mo_508874.rd a b c
  interDeg_add_right := fun a b c => f3Ring.left_distrib a b c
  interDeg_smul_left := fun r a b => f3Ring.mul_assoc r a b
  interDeg_smul_right := fun r a b => (f3Ring.mul_assoc a r b).symm.trans
    ((congrArg (fun z => f3Ring.mul z b) (f3Ring.mul_comm a r)).trans (f3Ring.mul_assoc r a b))
  opDeg := fun _ _ => f3Ring.zero
  opDeg_add_right := fun _ _ _ => rfl
  degFactor := (2 : Fin 3)
  degFactorInv := (2 : Fin 3)
  degFactor_inv := rfl
  proj_formula := fun _ _ => rfl

/-- Using bilinearity (built from the structure axioms via additive group instances) and the
projection formula opDeg c (π α) = d·⟨α, π*c⟩ with d invertible: stack-trivial classes are
coarse-trivial, so π induces a surjection on the quotients; the pairing descends and is
nondegenerate on both sides by construction. The three criteria are equivalent: coarse-triviality
of π α is exactly vanishing against all π*c, and a descended pairing forces ⟨α, β⟩ =
⟨0, β⟩ = 0 whenever [π α] = [π 0]. Over 𝔽₃ the identity data with d = 2 has surjective π* and a
nonzero pairing, while zero pullback/zero operational degree makes α = 1 coarse- but not
stack-trivial, and then no pairing can descend. -/
theorem OMA.solution : type_of% @OMA.S_mo_508874.main := by
  refine ⟨fun D => OMA.S_mo_508874.p1 D, fun D => OMA.S_mo_508874.p2 D, ?_, ?_⟩
  · obtain ⟨hab, _, hsurj⟩ := OMA.S_mo_508874.p2 D1
    have ha := hsurj (fun β => ⟨β, rfl⟩)
    obtain ⟨pairOp, hp⟩ := hab.mp ha
    obtain ⟨_, g2, g4, _, _, _, _⟩ := OMA.S_mo_508874.gen D1
    refine ⟨D1, fun α => ⟨ha α, (OMA.S_mo_508874.p1 D1).1 α⟩, pairOp, hp, ?_, ?_⟩
    · intro x1 x2 h
      obtain ⟨u, rfl⟩ := Quot.exists_rep x1
      obtain ⟨v, rfl⟩ := Quot.exists_rep x2
      apply Quot.sound
      have hs : IsStackNumTriv D1 (D1.A_stack_k.add u (D1.A_stack_k.neg v)) := by
        intro β
        have e1 : pairOp (Quot.mk _ u) (Quot.mk _ β) = D1.interDeg u β := hp u β
        have e2 : pairOp (Quot.mk _ v) (Quot.mk _ β) = D1.interDeg v β := hp v β
        exact (g2 u v β).trans ((g4 _ _).mpr (e1.symm.trans ((h (Quot.mk _ β)).trans e2)))
      exact (OMA.S_mo_508874.p1 D1).1 _ hs
    · refine ⟨Quot.mk _ (1 : Fin 3), Quot.mk _ (1 : Fin 3), ?_⟩
      rw [show pairOp (Quot.mk _ (1 : Fin 3)) (Quot.mk _ (1 : Fin 3)) =
        D1.interDeg (1 : Fin 3) (1 : Fin 3) from hp _ _]
      exact (by decide : ¬ (@Eq (Fin 3) 1 0))
  · refine ⟨D2, ⟨(1 : Fin 3), fun _ => rfl, fun h => ?_⟩, ?_⟩
    · have := h (1 : Fin 3)
      exact (by decide : ¬ (@Eq (Fin 3) 1 0)) this
    · rintro ⟨pairOp, hp⟩
      have e : Quot.mk (CoarseNumRel D2) (D2.piPush.toHom.fn (1 : Fin 3)) =
          Quot.mk (CoarseNumRel D2) (D2.piPush.toHom.fn (0 : Fin 3)) :=
        Quot.sound (fun _ => rfl)
      have h1 := hp (1 : Fin 3) (1 : Fin 3)
      rw [e, hp (0 : Fin 3) (1 : Fin 3)] at h1
      exact (by decide : ¬ (@Eq (Fin 3) 0 1)) h1
