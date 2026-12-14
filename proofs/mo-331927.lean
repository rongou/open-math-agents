import OMAStatements.S_mo_331927

namespace OMA.S_mo_331927

section BasicHelpers

private theorem kv_add_left_cancel {k : KField} (V : KVec k) {a b c : V.Carrier}
    (h : V.add a b = V.add a c) : b = c := by
  have h1 := congrArg (V.add (V.neg a)) h
  rw [← V.add_assoc, ← V.add_assoc, V.add_left_neg, V.zero_add, V.zero_add] at h1
  exact h1

private theorem kv_zero_smul {k : KField} (V : KVec k) (v : V.Carrier) :
    V.smul k.zero v = V.zero := by
  apply kv_add_left_cancel V (a := V.smul k.zero v)
  rw [← V.add_smul, k.zero_add, V.add_zero]

private theorem kv_smul_zero {k : KField} (V : KVec k) (r : k.Carrier) :
    V.smul r V.zero = V.zero := by
  apply kv_add_left_cancel V (a := V.smul r V.zero)
  rw [← V.smul_add, V.zero_add, V.add_zero]

private theorem kf_inv_mul_cancel (k : KField) (a : k.Carrier) (ha : a ≠ k.zero) :
    k.mul (k.inv a) a = k.one := by
  rw [k.mul_comm, k.mul_inv_cancel a ha]

private theorem finSum_congr {k : KField} (B : KVec k) :
    ∀ {r : Nat} (f g : Fin r → B.Carrier), (∀ i, f i = g i) → finSum B f = finSum B g
  | 0, _, _, _ => rfl
  | _ + 1, f, g, h => by
      dsimp only [finSum]
      rw [h ⟨0, Nat.zero_lt_succ _⟩, finSum_congr B (fun i => f i.succ) (fun i => g i.succ) (fun i => h i.succ)]

end BasicHelpers

section Part1_EquivNonZero

private theorem conj_nonzero {k : KField} {A A' B B' : KVec k}
    (phi : KLinIso A A') (psi : KLinIso B B') (f : KLin A B)
    (hf : IsNonZeroLin f) :
    ∃ a' : A'.Carrier, psi.toLin.toFun (f.toFun (phi.invLin.toFun a')) ≠ B'.zero := by
  rcases hf with ⟨a, ha⟩
  refine ⟨phi.toLin.toFun a, ?_⟩
  rw [phi.left_inv a]
  intro h0
  have h1 := congrArg psi.invLin.toFun h0
  rw [psi.left_inv, psi.invLin.map_zero] at h1
  exact ha h1

end Part1_EquivNonZero

section Part2_DiagonalScalingAndImageEq

private theorem scalar_ne_zero_of_nonzero {k : KField} {A B : KVec k}
    {f' fT : KLin A B} {c : k.Carrier}
    (hfT : IsNonZeroLin fT) (hscale : IsScalarMulLin c f' fT) :
    c ≠ k.zero := by
  intro hc0
  rcases hfT with ⟨a, ha⟩
  have h1 := hscale a
  rw [hc0, kv_zero_smul] at h1
  exact ha h1

private def diagIso {k : KField} {r : Nat} (A : Fin r → KVec k)
    (c : Fin r → k.Carrier) (hc : ∀ i, c i ≠ k.zero) :
    KLinIso (finDirectSum A) (finDirectSum A) where
  toLin :=
    { toFun := fun x i => (A i).smul (c i) (x i)
      map_zero := funext fun i => kv_smul_zero (A i) (c i)
      map_add := fun x y => funext fun i => (A i).smul_add (c i) (x i) (y i)
      map_smul := fun s x => funext fun i => by
        dsimp only [finDirectSum]
        rw [← (A i).mul_smul, k.mul_comm (c i) s, (A i).mul_smul] }
  invLin :=
    { toFun := fun x i => (A i).smul (k.inv (c i)) (x i)
      map_zero := funext fun i => kv_smul_zero (A i) (k.inv (c i))
      map_add := fun x y => funext fun i => (A i).smul_add (k.inv (c i)) (x i) (y i)
      map_smul := fun s x => funext fun i => by
        dsimp only [finDirectSum]
        rw [← (A i).mul_smul, k.mul_comm (k.inv (c i)) s, (A i).mul_smul] }
  left_inv x := funext fun i => by
    dsimp only
    rw [← (A i).mul_smul, kf_inv_mul_cancel k (c i) (hc i), (A i).one_smul]
  right_inv x := funext fun i => by
    dsimp only
    rw [← (A i).mul_smul, k.mul_inv_cancel (c i) (hc i), (A i).one_smul]

private theorem sumMap_factor_fwd {k : KField} {r : Nat} (A : Fin r → KVec k) (B : KVec k)
    (f' fT : (i : Fin r) → KLin (A i) B) (c : Fin r → k.Carrier)
    (hc : ∀ i, c i ≠ k.zero) (hscale : ∀ i, IsScalarMulLin (c i) (f' i) (fT i))
    (x : (finDirectSum A).Carrier) :
    sumMapFun fT x = sumMapFun f' ((diagIso A c hc).toLin.toFun x) := by
  dsimp only [sumMapFun, diagIso]
  apply finSum_congr B
  intro i
  rw [(f' i).map_smul, hscale i (x i)]

private theorem sumMap_factor_bwd {k : KField} {r : Nat} (A : Fin r → KVec k) (B : KVec k)
    (f' fT : (i : Fin r) → KLin (A i) B) (c : Fin r → k.Carrier)
    (hc : ∀ i, c i ≠ k.zero) (hscale : ∀ i, IsScalarMulLin (c i) (f' i) (fT i))
    (x : (finDirectSum A).Carrier) :
    sumMapFun f' x = sumMapFun fT ((diagIso A c hc).invLin.toFun x) := by
  rw [sumMap_factor_fwd A B f' fT c hc hscale, (diagIso A c hc).right_inv]

private theorem image_eq_of_scaling {k : KField} {r : Nat} (A : Fin r → KVec k) (B : KVec k)
    (f' fT : (i : Fin r) → KLin (A i) B) (c : Fin r → k.Carrier)
    (hc : ∀ i, c i ≠ k.zero) (hscale : ∀ i, IsScalarMulLin (c i) (f' i) (fT i))
    (b : B.Carrier) :
    InImage (sumMapFun fT) b ↔ InImage (sumMapFun f') b := by
  constructor
  · rintro ⟨x, hx⟩
    exact ⟨(diagIso A c hc).toLin.toFun x, by rw [← sumMap_factor_fwd A B f' fT c hc hscale, hx]⟩
  · rintro ⟨x, hx⟩
    exact ⟨(diagIso A c hc).invLin.toFun x, by rw [← sumMap_factor_bwd A B f' fT c hc hscale, hx]⟩

end Part2_DiagonalScalingAndImageEq

section Part3_CokernelIso

private def cokerEquivOfScaling {k : KField} {r : Nat} (A : Fin r → KVec k) (B : KVec k)
    (f' fT : (i : Fin r) → KLin (A i) B) (c : Fin r → k.Carrier)
    (hc : ∀ i, c i ≠ k.zero) (hscale : ∀ i, IsScalarMulLin (c i) (f' i) (fT i)) :
    Coker (sumMapFun fT) ≃ Coker (sumMapFun f') where
  toFun := Quot.lift (Quot.mk _) (fun _ _ h =>
    Quot.sound ((image_eq_of_scaling A B f' fT c hc hscale _).mp h))
  invFun := Quot.lift (Quot.mk _) (fun _ _ h =>
    Quot.sound ((image_eq_of_scaling A B f' fT c hc hscale _).mpr h))
  left_inv q := by
    induction q using Quot.ind with
    | _ _ => rfl
  right_inv q := by
    induction q using Quot.ind with
    | _ _ => rfl

private def univCokerIsoOfScaling {k : KField} {r : Nat} (A : Fin r → KVec k) (B : KVec k)
    (f' fT : (i : Fin r) → KLin (A i) B) (c : Fin r → k.Carrier)
    (hc : ∀ i, c i ≠ k.zero) (hscale : ∀ i, IsScalarMulLin (c i) (f' i) (fT i))
    (Q1 Q2 : KVec k)
    (C1 : UnivCoker (sumMapFun fT) Q1)
    (C2 : UnivCoker (sumMapFun f') Q2) :
    KLinIso Q1 Q2 :=
  let h2 : ∀ x, C2.proj.toFun (sumMapFun fT x) = Q2.zero := fun x => by
    rw [sumMap_factor_fwd A B f' fT c hc hscale]
    exact C2.comp_zero _
  let h1 : ∀ x, C1.proj.toFun (sumMapFun f' x) = Q1.zero := fun x => by
    rw [sumMap_factor_bwd A B f' fT c hc hscale]
    exact C1.comp_zero _
  let u : KLin Q1 Q2 := C1.desc Q2 C2.proj h2
  let v : KLin Q2 Q1 := C2.desc Q1 C1.proj h1
  let id1 : KLin Q1 Q1 :=
    { toFun := fun q => q
      map_zero := rfl
      map_add := fun _ _ => rfl
      map_smul := fun _ _ => rfl }
  let id2 : KLin Q2 Q2 :=
    { toFun := fun q => q
      map_zero := rfl
      map_add := fun _ _ => rfl
      map_smul := fun _ _ => rfl }
  let comp1 : KLin Q1 Q1 :=
    { toFun := fun q => v.toFun (u.toFun q)
      map_zero := by rw [u.map_zero, v.map_zero]
      map_add := fun x y => by rw [u.map_add, v.map_add]
      map_smul := fun s x => by rw [u.map_smul, v.map_smul] }
  let comp2 : KLin Q2 Q2 :=
    { toFun := fun q => u.toFun (v.toFun q)
      map_zero := by rw [v.map_zero, u.map_zero]
      map_add := fun x y => by rw [v.map_add, u.map_add]
      map_smul := fun s x => by rw [v.map_smul, u.map_smul] }
  { toLin := u
    invLin := v
    left_inv := C1.uniq Q1 comp1 id1 (fun b => by
      dsimp only [comp1, id1, u, v]
      rw [C1.desc_comp, C2.desc_comp])
    right_inv := C2.uniq Q2 comp2 id2 (fun b => by
      dsimp only [comp2, id2, u, v]
      rw [C2.desc_comp, C1.desc_comp]) }

end Part3_CokernelIso

section Part4_F5Witnesses

private def f5Inv (a : Fin 5) : Fin 5 :=
  match a with
  | 0 => 0
  | 1 => 1
  | 2 => 3
  | 3 => 2
  | 4 => 4

private abbrev f5Field : KField where
  Carrier := Fin 5
  zero := 0
  one := 1
  add := fun a b => a + b
  neg := fun a => -a
  mul := fun a b => a * b
  inv := f5Inv
  zero_ne_one := by decide
  add_assoc := by decide
  add_comm := by decide
  zero_add := by decide
  add_zero := by decide
  add_left_neg := by decide
  mul_assoc := by decide
  mul_comm := by decide
  one_mul := by decide
  mul_one := by decide
  left_distrib := by decide
  mul_inv_cancel := by decide

private theorem f5_right_distrib (r s x : Fin 5) : (r + s) * x = r * x + s * x := by
  revert r s x; decide

private abbrev f5Vec1 : KVec f5Field where
  Carrier := Fin 5
  zero := 0
  add := fun a b => a + b
  neg := fun a => -a
  smul := fun r a => r * a
  add_assoc := f5Field.add_assoc
  add_comm := f5Field.add_comm
  zero_add := f5Field.zero_add
  add_zero := f5Field.add_zero
  add_left_neg := f5Field.add_left_neg
  one_smul := f5Field.one_mul
  mul_smul := f5Field.mul_assoc
  smul_add := f5Field.left_distrib
  add_smul := f5_right_distrib

private abbrev f5Vec2 : KVec f5Field where
  Carrier := Fin 5 × Fin 5
  zero := (0, 0)
  add := fun a b => (a.1 + b.1, a.2 + b.2)
  neg := fun a => (-a.1, -a.2)
  smul := fun r a => (r * a.1, r * a.2)
  add_assoc := fun _ _ _ => Prod.ext (f5Field.add_assoc _ _ _) (f5Field.add_assoc _ _ _)
  add_comm := fun _ _ => Prod.ext (f5Field.add_comm _ _) (f5Field.add_comm _ _)
  zero_add := fun _ => Prod.ext (f5Field.zero_add _) (f5Field.zero_add _)
  add_zero := fun _ => Prod.ext (f5Field.add_zero _) (f5Field.add_zero _)
  add_left_neg := fun _ => Prod.ext (f5Field.add_left_neg _) (f5Field.add_left_neg _)
  one_smul := fun _ => Prod.ext (f5Field.one_mul _) (f5Field.one_mul _)
  mul_smul := fun r s _ => Prod.ext (f5Field.mul_assoc r s _) (f5Field.mul_assoc r s _)
  smul_add := fun r _ _ => Prod.ext (f5Field.left_distrib r _ _) (f5Field.left_distrib r _ _)
  add_smul := fun r s _ => Prod.ext (f5_right_distrib r s _) (f5_right_distrib r s _)

private abbrev f5Vec3 : KVec f5Field where
  Carrier := Fin 5 × Fin 5 × Fin 5
  zero := (0, 0, 0)
  add := fun a b => (a.1 + b.1, a.2.1 + b.2.1, a.2.2 + b.2.2)
  neg := fun a => (-a.1, -a.2.1, -a.2.2)
  smul := fun r a => (r * a.1, r * a.2.1, r * a.2.2)
  add_assoc := fun _ _ _ => Prod.ext (f5Field.add_assoc _ _ _)
    (Prod.ext (f5Field.add_assoc _ _ _) (f5Field.add_assoc _ _ _))
  add_comm := fun _ _ => Prod.ext (f5Field.add_comm _ _)
    (Prod.ext (f5Field.add_comm _ _) (f5Field.add_comm _ _))
  zero_add := fun _ => Prod.ext (f5Field.zero_add _)
    (Prod.ext (f5Field.zero_add _) (f5Field.zero_add _))
  add_zero := fun _ => Prod.ext (f5Field.add_zero _)
    (Prod.ext (f5Field.add_zero _) (f5Field.add_zero _))
  add_left_neg := fun _ => Prod.ext (f5Field.add_left_neg _)
    (Prod.ext (f5Field.add_left_neg _) (f5Field.add_left_neg _))
  one_smul := fun _ => Prod.ext (f5Field.one_mul _)
    (Prod.ext (f5Field.one_mul _) (f5Field.one_mul _))
  mul_smul := fun r s _ => Prod.ext (f5Field.mul_assoc r s _)
    (Prod.ext (f5Field.mul_assoc r s _) (f5Field.mul_assoc r s _))
  smul_add := fun r _ _ => Prod.ext (f5Field.left_distrib r _ _)
    (Prod.ext (f5Field.left_distrib r _ _) (f5Field.left_distrib r _ _))
  add_smul := fun r s _ => Prod.ext (f5_right_distrib r s _)
    (Prod.ext (f5_right_distrib r s _) (f5_right_distrib r s _))

private def scaleLin {k : KField} {A B : KVec k} (c : k.Carrier) (f : KLin A B) : KLin A B where
  toFun a := B.smul c (f.toFun a)
  map_zero := by rw [f.map_zero, kv_smul_zero]
  map_add u v := by rw [f.map_add, B.smul_add]
  map_smul r v := by rw [f.map_smul, ← B.mul_smul, k.mul_comm c r, B.mul_smul]

private def posF0 : KLin f5Vec2 f5Vec3 where
  toFun p := (p.1, p.2, 0)
  map_zero := rfl
  map_add _ _ := Prod.ext rfl (Prod.ext rfl (by decide : (0 : Fin 5) = 0 + 0))
  map_smul r _ := Prod.ext rfl (Prod.ext rfl ((by decide : ∀ x : Fin 5, (0 : Fin 5) = x * 0) r))

private def posF1 : KLin f5Vec2 f5Vec3 where
  toFun p := (0, p.1, 0)
  map_zero := rfl
  map_add _ _ := Prod.ext (by decide : (0 : Fin 5) = 0 + 0)
    (Prod.ext rfl (by decide : (0 : Fin 5) = 0 + 0))
  map_smul r _ := Prod.ext ((by decide : ∀ x : Fin 5, (0 : Fin 5) = x * 0) r)
    (Prod.ext rfl ((by decide : ∀ x : Fin 5, (0 : Fin 5) = x * 0) r))

private theorem pos_witness :
    ∃ (k : KField) (A : Fin 2 → KVec k) (B : KVec k)
      (f' fT : (i : Fin 2) → KLin (A i) B) (c : Fin 2 → k.Carrier)
      (bOverlap : B.Carrier),
      (∀ i, IsNonZeroLin (fT i)) ∧
      (∀ i, IsScalarMulLin (c i) (f' i) (fT i)) ∧
      (∃ x, sumMapFun fT x ≠ sumMapFun f' x) ∧
      bOverlap ≠ B.zero ∧
      InImage (f' ⟨0, Nat.zero_lt_two⟩).toFun bOverlap ∧
      InImage (f' ⟨1, Nat.lt_succ_self 1⟩).toFun bOverlap ∧
      (∀ b, InImage (sumMapFun fT) b ↔ InImage (sumMapFun f') b) := by
  let A : Fin 2 → KVec f5Field := fun _ => f5Vec2
  let c : Fin 2 → Fin 5 := fun i => match i with | ⟨0, _⟩ => 2 | ⟨1, _⟩ => 3
  let f' : (i : Fin 2) → KLin (A i) f5Vec3 := fun i =>
    match i with | ⟨0, _⟩ => posF0 | ⟨1, _⟩ => posF1
  let fT : (i : Fin 2) → KLin (A i) f5Vec3 := fun i => scaleLin (c i) (f' i)
  have hc : ∀ i : Fin 2, c i ≠ f5Field.zero := by
    intro ⟨i, hi⟩
    cases i with
    | zero => exact (by decide : (2 : Fin 5) ≠ 0)
    | succ j =>
      cases j with
      | zero => exact (by decide : (3 : Fin 5) ≠ 0)
      | succ _ => exact False.elim (Nat.not_lt_zero _ (Nat.lt_of_succ_lt_succ (Nat.lt_of_succ_lt_succ hi)))
  have hscale : ∀ i : Fin 2, IsScalarMulLin (c i) (f' i) (fT i) := fun _ _ => rfl
  refine ⟨f5Field, A, f5Vec3, f', fT, c, (0, 1, 0), ?_, hscale, ?_, by decide, ?_, ?_, ?_⟩
  · intro ⟨i, hi⟩
    cases i with
    | zero => exact ⟨(1, 0), by exact (by decide : ((2 : Fin 5) * 1, (2 : Fin 5) * 0, (2 : Fin 5) * 0) ≠ (0, 0, 0))⟩
    | succ j =>
      cases j with
      | zero => exact ⟨(1, 0), by exact (by decide : ((3 : Fin 5) * 0, (3 : Fin 5) * 1, (3 : Fin 5) * 0) ≠ (0, 0, 0))⟩
      | succ _ => exact False.elim (Nat.not_lt_zero _ (Nat.lt_of_succ_lt_succ (Nat.lt_of_succ_lt_succ hi)))
  · refine ⟨fun i => match i with | ⟨0, _⟩ => (1, 0) | ⟨1, _⟩ => (0, 0), ?_⟩
    decide
  · exact ⟨(0, 1), rfl⟩
  · exact ⟨(1, 0), rfl⟩
  · exact image_eq_of_scaling A f5Vec3 f' fT c hc hscale

private def neg1F0 : KLin f5Vec1 f5Vec2 where
  toFun a := (a, 0)
  map_zero := rfl
  map_add _ _ := Prod.ext rfl (by decide : (0 : Fin 5) = 0 + 0)
  map_smul r _ := Prod.ext rfl ((by decide : ∀ x : Fin 5, (0 : Fin 5) = x * 0) r)

private def neg1F1 : KLin f5Vec1 f5Vec2 where
  toFun a := (0, a)
  map_zero := rfl
  map_add _ _ := Prod.ext (by decide : (0 : Fin 5) = 0 + 0) rfl
  map_smul r _ := Prod.ext ((by decide : ∀ x : Fin 5, (0 : Fin 5) = x * 0) r) rfl

private theorem neg1_witness :
    ∃ (k : KField) (A : Fin 2 → KVec k) (B : KVec k)
      (f' fT : (i : Fin 2) → KLin (A i) B) (c : Fin 2 → k.Carrier)
      (bMiss : B.Carrier),
      (∀ i, IsScalarMulLin (c i) (f' i) (fT i)) ∧
      c ⟨1, Nat.lt_succ_self 1⟩ = k.zero ∧
      InImage (sumMapFun f') bMiss ∧
      ¬ InImage (sumMapFun fT) bMiss := by
  let A : Fin 2 → KVec f5Field := fun _ => f5Vec1
  let c : Fin 2 → Fin 5 := fun i => match i with | ⟨0, _⟩ => 2 | ⟨1, _⟩ => 0
  let f' : (i : Fin 2) → KLin (A i) f5Vec2 := fun i =>
    match i with | ⟨0, _⟩ => neg1F0 | ⟨1, _⟩ => neg1F1
  let fT : (i : Fin 2) → KLin (A i) f5Vec2 := fun i => scaleLin (c i) (f' i)
  refine ⟨f5Field, A, f5Vec2, f', fT, c, (0, 1), fun _ _ => rfl, rfl, ?_, ?_⟩
  · refine ⟨fun i => match i with | ⟨0, _⟩ => 0 | ⟨1, _⟩ => 1, ?_⟩
    decide
  · rintro ⟨x, hx⟩
    have h2 : (sumMapFun fT x).2 = (1 : Fin 5) := congrArg Prod.snd hx
    dsimp only [sumMapFun, finSum, fT, scaleLin, f', neg1F0, neg1F1, c, f5Vec2] at h2
    exact (by decide : ∀ a b : Fin 5, 2 * 0 + (0 * b + 0) = 1 → False) (x ⟨0, Nat.zero_lt_two⟩)
      (x ⟨1, Nat.lt_succ_self 1⟩) h2

private theorem neg2_witness :
    ∃ (k : KField) (A B : KVec k) (f' fT : KLin A B) (bMiss : B.Carrier),
      (∀ a1 a2, f'.toFun a1 = f'.toFun a2 → a1 = a2) ∧
      (∀ a1 a2, fT.toFun a1 = fT.toFun a2 → a1 = a2) ∧
      IsNonZeroLin f' ∧
      IsNonZeroLin fT ∧
      (∀ c : k.Carrier, ¬ IsScalarMulLin c f' fT) ∧
      InImage fT.toFun bMiss ∧
      ¬ InImage f'.toFun bMiss := by
  refine ⟨f5Field, f5Vec1, f5Vec2, neg1F0, neg1F1, (0, 1), ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro a1 a2 h; exact congrArg Prod.fst h
  · intro a1 a2 h; exact congrArg Prod.snd h
  · exact ⟨1, by decide⟩
  · exact ⟨1, by decide⟩
  · intro c hc
    have h1 := congrArg Prod.snd (hc 1)
    exact (by decide : ∀ r : Fin 5, (1 : Fin 5) = r * 0 → False) c h1
  · exact ⟨1, rfl⟩
  · rintro ⟨a, ha⟩
    have h1 := congrArg Prod.snd ha
    exact (by decide : (0 : Fin 5) ≠ 1) h1

end Part4_F5Witnesses

end OMA.S_mo_331927

open OMA.S_mo_331927 in
theorem OMA.solution : type_of% @OMA.S_mo_331927.main :=
  ⟨fun _ _ _ _ _ phi psi f hf => conj_nonzero phi psi f hf,
   fun _ _ A B f' fT c hfT hscale =>
      let hc : ∀ i, c i ≠ _ := fun i => scalar_ne_zero_of_nonzero (hfT i) (hscale i)
      ⟨hc,
       ⟨diagIso A c hc,
        sumMap_factor_fwd A B f' fT c hc hscale,
        sumMap_factor_bwd A B f' fT c hc hscale⟩,
       image_eq_of_scaling A B f' fT c hc hscale⟩,
   fun _ _ A B f' fT c hfT hscale =>
      let hc : ∀ i, c i ≠ _ := fun i => scalar_ne_zero_of_nonzero (hfT i) (hscale i)
      ⟨⟨cokerEquivOfScaling A B f' fT c hc hscale⟩,
       fun Q1 Q2 C1 C2 =>
         ⟨univCokerIsoOfScaling A B f' fT c hc hscale Q1 Q2 C1 C2,
          fun b => C1.desc_comp Q2 C2.proj _ b,
          fun b => C2.desc_comp Q1 C1.proj _ b⟩⟩,
   ⟨pos_witness, neg1_witness, neg2_witness⟩⟩
