import OMAStatements.S_mo_320326

/-!
# Proof of mo-320326: Characterizing Injective Objects in the Category of G-Equivariant Sheaves

Purely constructive proof (zero `Classical.choice`, axioms `[propext, Quot.sound]`) establishing:
1. Section 1: General characterization of injective objects in any `ExactBiAdjunction E C`
   (`Ind ⊣ For ⊣ Coind` with mono-preserving `For`, `Ind` and mono unit `η`).
2. Section 2: Constructive proof that every object in `FinVect(k)` is injective (for any
   decidable field `k`, via inductive splitting of injective linear maps `k^n → k^m`).
3. Section 3: Explicit `ExactBiAdjunction` for `z2For k : FinRep_{ℤ/2}(k) → FinVect(k)`.
4. Section 4: Positive witnesses in char 3 (Maschke averaging on `FinRep_{ℤ/2}(𝔽₃)` and the
   non-trivial sign sheaf `signRepF3`) and char 2 (`z2CoindObj fieldF2 1`), plus the negative
   separation witness `trivRep fieldF2` in char 2.
-/

namespace OMA.P_mo_320326

open OMA.S_mo_320326

/-! ### Section 1: General Characterization in an Exact Bi-Adjunction -/

private theorem rightAdjoint_preserves_mono {C D : Cat} {L : Functor D C} {R : Functor C D}
    (adj : Adjunction L R) : PreservesMono R := by
  intro X Y m hm Z u v huv
  have h1 : C.comp m (C.comp (adj.counit X) (L.map u)) =
            C.comp m (C.comp (adj.counit X) (L.map v)) := by
    rw [← C.comp_assoc, ← adj.counit_nat m, C.comp_assoc, ← L.map_comp, huv,
      L.map_comp, ← C.comp_assoc, adj.counit_nat m, C.comp_assoc]
  have h2 : C.comp (adj.counit X) (L.map u) = C.comp (adj.counit X) (L.map v) :=
    hm _ _ h1
  calc
    u = D.comp (D.id (R.obj X)) u := (D.id_comp u).symm
    _ = D.comp (D.comp (R.map (adj.counit X)) (adj.unit (R.obj X))) u := by
          rw [adj.right_triangle X]
    _ = D.comp (R.map (adj.counit X)) (D.comp (adj.unit (R.obj X)) u) := D.comp_assoc _ _ _
    _ = D.comp (R.map (adj.counit X)) (D.comp (R.map (L.map u)) (adj.unit Z)) := by
          rw [adj.unit_nat u]
    _ = D.comp (D.comp (R.map (adj.counit X)) (R.map (L.map u))) (adj.unit Z) :=
          (D.comp_assoc _ _ _).symm
    _ = D.comp (R.map (C.comp (adj.counit X) (L.map u))) (adj.unit Z) := by
          rw [← R.map_comp]
    _ = D.comp (R.map (C.comp (adj.counit X) (L.map v))) (adj.unit Z) := by rw [h2]
    _ = D.comp (D.comp (R.map (adj.counit X)) (R.map (L.map v))) (adj.unit Z) := by
          rw [R.map_comp]
    _ = D.comp (R.map (adj.counit X)) (D.comp (R.map (L.map v)) (adj.unit Z)) :=
          D.comp_assoc _ _ _
    _ = D.comp (R.map (adj.counit X)) (D.comp (adj.unit (R.obj X)) v) := by
          rw [adj.unit_nat v]
    _ = D.comp (D.comp (R.map (adj.counit X)) (adj.unit (R.obj X))) v :=
          (D.comp_assoc _ _ _).symm
    _ = D.comp (D.id (R.obj X)) v := by rw [adj.right_triangle X]
    _ = v := D.id_comp v

theorem rightAdjoint_preserves_injective {C D : Cat} {L : Functor D C} {R : Functor C D}
    (adj : Adjunction L R) (hL : PreservesMono L) {J : C.Obj} (hJ : Injective C J) :
    Injective D (R.obj J) := by
  intro A B m hm ψ
  have hLm : IsMono C (L.map m) := hL m hm
  let ψb : C.Hom (L.obj A) J := C.comp (adj.counit J) (L.map ψ)
  obtain ⟨χb, hχb⟩ := hJ (L.map m) hLm ψb
  refine ⟨D.comp (R.map χb) (adj.unit B), ?_⟩
  calc
    D.comp (D.comp (R.map χb) (adj.unit B)) m
        = D.comp (R.map χb) (D.comp (adj.unit B) m) := D.comp_assoc _ _ _
    _ = D.comp (R.map χb) (D.comp (R.map (L.map m)) (adj.unit A)) := by rw [adj.unit_nat m]
    _ = D.comp (D.comp (R.map χb) (R.map (L.map m))) (adj.unit A) := (D.comp_assoc _ _ _).symm
    _ = D.comp (R.map (C.comp χb (L.map m))) (adj.unit A) := by rw [← R.map_comp]
    _ = D.comp (R.map (C.comp (adj.counit J) (L.map ψ))) (adj.unit A) := by rw [hχb]
    _ = D.comp (D.comp (R.map (adj.counit J)) (R.map (L.map ψ))) (adj.unit A) := by
          rw [R.map_comp]
    _ = D.comp (R.map (adj.counit J)) (D.comp (R.map (L.map ψ)) (adj.unit A)) :=
          D.comp_assoc _ _ _
    _ = D.comp (R.map (adj.counit J)) (D.comp (adj.unit (R.obj J)) ψ) := by rw [adj.unit_nat ψ]
    _ = D.comp (D.comp (R.map (adj.counit J)) (adj.unit (R.obj J))) ψ :=
          (D.comp_assoc _ _ _).symm
    _ = D.comp (D.id (R.obj J)) ψ := by rw [adj.right_triangle J]
    _ = ψ := D.id_comp ψ

theorem retract_of_injective {E : Cat} {X Y : E.Obj}
    (hY : Injective E Y) (hret : IsRetractOf E X Y) : Injective E X := by
  obtain ⟨i, r, hri⟩ := hret
  intro A B m hm ψ
  obtain ⟨χ, hχ⟩ := hY m hm (E.comp i ψ)
  refine ⟨E.comp r χ, ?_⟩
  rw [E.comp_assoc, hχ, ← E.comp_assoc, hri, E.id_comp]

theorem biAdj_injective_iff {E C : Cat} (B : ExactBiAdjunction E C) (I : E.Obj) :
    (Injective E I ↔ (Injective C (B.For.obj I) ∧ Retracts E (B.adjR.unit I))) ∧
    (Injective E I ↔ ∃ J : C.Obj, Injective C J ∧ IsRetractOf E I (B.Coind.obj J)) := by
  constructor
  · constructor
    · intro hI
      refine ⟨rightAdjoint_preserves_injective B.adjL B.Ind_mono hI, ?_⟩
      exact hI (B.adjR.unit I) (B.unitR_mono I) (E.id I)
    · rintro ⟨hFor, ⟨r, hr⟩⟩
      exact retract_of_injective
        (rightAdjoint_preserves_injective B.adjR B.For_mono hFor) ⟨B.adjR.unit I, r, hr⟩
  · constructor
    · intro hI
      have hFor : Injective C (B.For.obj I) :=
        rightAdjoint_preserves_injective B.adjL B.Ind_mono hI
      obtain ⟨r, hr⟩ := hI (B.adjR.unit I) (B.unitR_mono I) (E.id I)
      exact ⟨B.For.obj I, hFor, ⟨B.adjR.unit I, r, hr⟩⟩
    · rintro ⟨J, hJ, hret⟩
      exact retract_of_injective (rightAdjoint_preserves_injective B.adjR B.For_mono hJ) hret

/-! ### Section 2: Constructive Injectivity of All Objects in `FinVect(k)` -/

private theorem linMap_ext {k : FieldData} {n m : Nat} {f g : LinMap k n m}
    (h : ∀ v, f.toFun v = g.toFun v) : f = g := by
  cases f; cases g
  congr 1
  exact funext h

private theorem z2RepHom_ext {k : FieldData} {X Y : Z2Rep k} {f g : Z2RepHom k X Y}
    (h : ∀ v, f.lin.toFun v = g.lin.toFun v) : f = g := by
  cases f; cases g
  congr 1
  exact linMap_ext h

private theorem field_add_left_cancel (k : FieldData) {a b c : k.Carrier}
    (h : k.add a b = k.add a c) : b = c := by
  have h1 := congrArg (fun x => k.add (k.neg a) x) h
  rw [← k.add_assoc, ← k.add_assoc, k.add_comm (k.neg a) a, k.add_neg, k.zero_add, k.zero_add] at h1
  exact h1

private theorem field_mul_zero (k : FieldData) (a : k.Carrier) :
    k.mul a k.zero = k.zero := by
  apply field_add_left_cancel k (a := k.mul a k.zero)
  rw [← k.left_distrib, k.add_zero, k.add_zero]

private theorem field_zero_mul (k : FieldData) (a : k.Carrier) :
    k.mul k.zero a = k.zero := by
  rw [k.mul_comm, field_mul_zero]

private theorem field_right_distrib (k : FieldData) (a b c : k.Carrier) :
    k.mul (k.add a b) c = k.add (k.mul a c) (k.mul b c) := by
  rw [k.mul_comm, k.left_distrib, k.mul_comm c a, k.mul_comm c b]

private theorem field_mul_neg (k : FieldData) (a b : k.Carrier) :
    k.mul a (k.neg b) = k.neg (k.mul a b) := by
  apply field_add_left_cancel k (a := k.mul a b)
  rw [← k.left_distrib, k.add_neg, field_mul_zero, k.add_neg]

private theorem field_neg_mul (k : FieldData) (a b : k.Carrier) :
    k.mul (k.neg a) b = k.neg (k.mul a b) := by
  rw [k.mul_comm, field_mul_neg, k.mul_comm]

private theorem field_neg_add (k : FieldData) (a b : k.Carrier) :
    k.neg (k.add a b) = k.add (k.neg a) (k.neg b) := by
  apply field_add_left_cancel k (a := k.add a b)
  rw [k.add_neg, k.add_assoc, ← k.add_assoc b (k.neg a), k.add_comm b (k.neg a),
    k.add_assoc (k.neg a) b, k.add_neg, k.add_zero, k.add_neg]

private theorem field_inv_mul (k : FieldData) (a : k.Carrier) (ha : a ≠ k.zero) :
    k.mul (k.inv a) a = k.one := by
  rw [k.mul_comm, k.mul_inv a ha]

private def vecZero (k : FieldData) (n : Nat) : Fin n → k.Carrier :=
  fun _ => k.zero

private def vecNeg (k : FieldData) {n : Nat} (v : Fin n → k.Carrier) : Fin n → k.Carrier :=
  fun i => k.neg (v i)

private def vecSub (k : FieldData) {n : Nat} (u v : Fin n → k.Carrier) : Fin n → k.Carrier :=
  vecAdd k u (vecNeg k v)

private theorem lin_map_zero {k : FieldData} {n m : Nat} (f : LinMap k n m) :
    f.toFun (vecZero k n) = vecZero k m := by
  have h0 : vecSmul k k.zero (vecZero k n) = vecZero k n := by
    funext i; exact field_zero_mul k k.zero
  rw [← h0, f.map_smul]
  funext i
  exact field_zero_mul k _

private theorem lin_map_neg {k : FieldData} {n m : Nat} (f : LinMap k n m) (v : Fin n → k.Carrier) :
    f.toFun (vecNeg k v) = vecNeg k (f.toFun v) := by
  have h1 : vecNeg k v = vecSmul k (k.neg k.one) v := by
    funext i
    change k.neg (v i) = k.mul (k.neg k.one) (v i)
    rw [field_neg_mul, k.one_mul]
  rw [h1, f.map_smul]
  funext i
  change k.mul (k.neg k.one) (f.toFun v i) = k.neg (f.toFun v i)
  rw [field_neg_mul, k.one_mul]

private theorem lin_map_sub {k : FieldData} {n m : Nat} (f : LinMap k n m)
    (u v : Fin n → k.Carrier) :
    f.toFun (vecSub k u v) = vecSub k (f.toFun u) (f.toFun v) := by
  unfold vecSub
  rw [f.map_add, lin_map_neg]

private theorem finVect_mono_injective {k : FieldData} {n m : Nat}
    (f : LinMap k n m) (hf : IsMono (finVectCat k) f) :
    ∀ u v : Fin n → k.Carrier, f.toFun u = f.toFun v → u = v := by
  intro u v huv
  let mkL (w : Fin n → k.Carrier) : LinMap k 1 n := {
    toFun := fun c i => k.mul (c ⟨0, Nat.zero_lt_one⟩) (w i)
    map_add := by
      intro a b
      funext i
      exact field_right_distrib k _ _ _
    map_smul := by
      intro c a
      funext i
      exact k.mul_assoc c (a ⟨0, Nat.zero_lt_one⟩) (w i)
  }
  have heq : (finVectCat k).comp f (mkL u) = (finVectCat k).comp f (mkL v) := by
    apply linMap_ext
    intro c
    change f.toFun (vecSmul k (c ⟨0, Nat.zero_lt_one⟩) u) =
      f.toFun (vecSmul k (c ⟨0, Nat.zero_lt_one⟩) v)
    rw [f.map_smul, f.map_smul, huv]
  have hmk : mkL u = mkL v := hf (mkL u) (mkL v) heq
  have h1 := congrFun (congrArg LinMap.toFun hmk) (fun _ => k.one)
  funext i
  have hi := congrFun h1 i
  change k.mul k.one (u i) = k.mul k.one (v i) at hi
  rw [k.one_mul, k.one_mul] at hi
  exact hi

private def findNonzeroIdx (k : FieldData) :
    ∀ {m : Nat} (w : Fin m → k.Carrier), (w ≠ vecZero k m) → { j : Fin m // w j ≠ k.zero }
  | 0, w, hw => by
      exfalso
      apply hw
      funext i
      exact Fin.elim0 i
  | m + 1, w, hw =>
      match k.decEq (w ⟨0, Nat.zero_lt_succ m⟩) k.zero with
      | isFalse hne => ⟨⟨0, Nat.zero_lt_succ m⟩, hne⟩
      | isTrue h0 =>
          have htail : (fun i : Fin m => w i.succ) ≠ vecZero k m := by
            intro h
            apply hw
            funext i
            cases i using Fin.cases with
            | zero => exact h0
            | succ j => exact congrFun h j
          let ⟨j, hj⟩ := findNonzeroIdx k (fun i : Fin m => w i.succ) htail
          ⟨j.succ, hj⟩

private def consVec {k : FieldData} {n : Nat} (a : k.Carrier) (u : Fin n → k.Carrier) :
    Fin (n + 1) → k.Carrier :=
  Fin.cases a u

private def e0Vec (k : FieldData) (n : Nat) : Fin (n + 1) → k.Carrier :=
  consVec k.one (vecZero k n)

private theorem vec_decomp {k : FieldData} {n : Nat} (v : Fin (n + 1) → k.Carrier) :
    v = vecAdd k (vecSmul k (v 0) (e0Vec k n)) (consVec k.zero (fun i : Fin n => v i.succ)) := by
  funext i
  cases i using Fin.cases with
  | zero =>
    change v 0 = k.add (k.mul (v 0) k.one) k.zero
    rw [k.mul_one, k.add_zero]
  | succ j =>
    change v j.succ = k.add (k.mul (v 0) k.zero) (v j.succ)
    rw [field_mul_zero, k.zero_add]

private def linMap_left_inv (k : FieldData) :
    ∀ {n m : Nat} (f : LinMap k n m),
      (∀ u v, f.toFun u = f.toFun v → u = v) →
      { g : LinMap k m n // (finVectCat k).comp g f = (finVectCat k).id n }
  | 0, m, _, _ =>
      ⟨{ toFun := fun _ i => Fin.elim0 i
         map_add := by intro _ _; funext i; exact Fin.elim0 i
         map_smul := by intro _ _; funext i; exact Fin.elim0 i },
       linMap_ext fun _ => funext fun i => Fin.elim0 i⟩
  | n + 1, m, f, hf => by
      have he0_ne : f.toFun (e0Vec k n) ≠ vecZero k m := by
        intro h0
        have heq : e0Vec k n = vecZero k (n + 1) := hf _ _ (h0.trans (lin_map_zero f).symm)
        have h1 : k.one = k.zero := congrFun heq 0
        exact k.zero_ne_one h1.symm
      let ⟨j0, hj0⟩ := findNonzeroIdx k (f.toFun (e0Vec k n)) he0_ne
      let lam (w : Fin m → k.Carrier) : k.Carrier := k.mul (k.inv (f.toFun (e0Vec k n) j0)) (w j0)
      have hlam_add : ∀ w₁ w₂, lam (vecAdd k w₁ w₂) = k.add (lam w₁) (lam w₂) := by
        intro w₁ w₂
        exact k.left_distrib _ _ _
      have hlam_smul : ∀ c w, lam (vecSmul k c w) = k.mul c (lam w) := by
        intro c w
        change k.mul (k.inv _) (k.mul c (w j0)) = k.mul c (k.mul (k.inv _) (w j0))
        rw [← k.mul_assoc, k.mul_comm (k.inv _) c, k.mul_assoc]
      have hlam_e0 : lam (f.toFun (e0Vec k n)) = k.one :=
        field_inv_mul k _ hj0
      let P : LinMap k m m := {
        toFun := fun w => vecSub k w (vecSmul k (lam w) (f.toFun (e0Vec k n)))
        map_add := by
          intro w₁ w₂
          funext i
          change k.add (k.add (w₁ i) (w₂ i))
            (k.neg (k.mul (lam (vecAdd k w₁ w₂)) (f.toFun (e0Vec k n) i))) =
            k.add (k.add (w₁ i) (k.neg (k.mul (lam w₁) (f.toFun (e0Vec k n) i))))
              (k.add (w₂ i) (k.neg (k.mul (lam w₂) (f.toFun (e0Vec k n) i))))
          rw [hlam_add, field_right_distrib, field_neg_add]
          rw [k.add_assoc, k.add_assoc, ← k.add_assoc (w₂ i), k.add_comm (w₂ i),
            k.add_assoc _ (w₂ i), ← k.add_assoc (w₁ i)]
        map_smul := by
          intro c w
          funext i
          change k.add (k.mul c (w i))
            (k.neg (k.mul (lam (vecSmul k c w)) (f.toFun (e0Vec k n) i))) =
            k.mul c (k.add (w i) (k.neg (k.mul (lam w) (f.toFun (e0Vec k n) i))))
          rw [hlam_smul, k.left_distrib, field_mul_neg, k.mul_assoc]
      }
      have hP_e0 : P.toFun (f.toFun (e0Vec k n)) = vecZero k m := by
        funext i
        change k.add (f.toFun (e0Vec k n) i)
          (k.neg (k.mul (lam (f.toFun (e0Vec k n))) (f.toFun (e0Vec k n) i))) = k.zero
        rw [hlam_e0, k.one_mul, k.add_neg]
      let emb : LinMap k n (n + 1) := {
        toFun := fun u => consVec k.zero u
        map_add := by
          intro u v
          funext i
          cases i using Fin.cases with
          | zero => exact (k.add_zero k.zero).symm
          | succ j => rfl
        map_smul := by
          intro c u
          funext i
          cases i using Fin.cases with
          | zero => exact (field_mul_zero k c).symm
          | succ j => rfl
      }
      let f' : LinMap k n m := (finVectCat k).comp P ((finVectCat k).comp f emb)
      have hf' : ∀ u v, f'.toFun u = f'.toFun v → u = v := by
        intro u v huv
        have hsub : f'.toFun (vecSub k u v) = vecZero k m := by
          rw [lin_map_sub, huv]
          funext i
          exact k.add_neg _
        let d := vecSub k u v
        have hPd : P.toFun (f.toFun (emb.toFun d)) = vecZero k m := hsub
        have hfd : f.toFun (emb.toFun d) =
            vecSmul k (lam (f.toFun (emb.toFun d))) (f.toFun (e0Vec k n)) := by
          funext i
          have hi := congrFun hPd i
          change k.add (f.toFun (emb.toFun d) i)
            (k.neg (k.mul (lam (f.toFun (emb.toFun d))) (f.toFun (e0Vec k n) i))) = k.zero at hi
          apply field_add_left_cancel k
            (a := k.neg (k.mul (lam (f.toFun (emb.toFun d))) (f.toFun (e0Vec k n) i)))
          rw [k.add_comm _ (f.toFun (emb.toFun d) i), hi]
          change k.zero = k.add (k.neg (k.mul (lam (f.toFun (emb.toFun d))) (f.toFun (e0Vec k n) i)))
            (k.mul (lam (f.toFun (emb.toFun d))) (f.toFun (e0Vec k n) i))
          rw [k.add_comm, k.add_neg]
        rw [← f.map_smul] at hfd
        have hemb : emb.toFun d = vecSmul k (lam (f.toFun (emb.toFun d))) (e0Vec k n) :=
          hf _ _ hfd
        funext i
        have hi := congrFun hemb i.succ
        change k.add (u i) (k.neg (v i)) =
          k.mul (lam (f.toFun (emb.toFun d))) k.zero at hi
        rw [field_mul_zero] at hi
        apply field_add_left_cancel k (a := k.neg (v i))
        rw [k.add_comm _ (u i), hi, k.add_comm, k.add_neg]
      let ⟨g', hg'⟩ := linMap_left_inv k f' hf'
      let gTail : LinMap k m n := (finVectCat k).comp g' P
      let g : LinMap k m (n + 1) := {
        toFun := fun w =>
          consVec (lam (vecSub k w (f.toFun (emb.toFun (gTail.toFun w))))) (gTail.toFun w)
        map_add := by
          intro w₁ w₂
          funext i
          cases i using Fin.cases with
          | zero =>
            change lam (vecSub k (vecAdd k w₁ w₂)
              (f.toFun (emb.toFun (gTail.toFun (vecAdd k w₁ w₂))))) =
              k.add (lam (vecSub k w₁ (f.toFun (emb.toFun (gTail.toFun w₁)))))
                (lam (vecSub k w₂ (f.toFun (emb.toFun (gTail.toFun w₂)))))
            rw [gTail.map_add, emb.map_add, f.map_add, ← hlam_add]
            congr 1
            funext j
            change k.add (k.add (w₁ j) (w₂ j))
              (k.neg (k.add (f.toFun (emb.toFun (gTail.toFun w₁)) j)
                (f.toFun (emb.toFun (gTail.toFun w₂)) j))) =
              k.add (k.add (w₁ j) (k.neg (f.toFun (emb.toFun (gTail.toFun w₁)) j)))
                (k.add (w₂ j) (k.neg (f.toFun (emb.toFun (gTail.toFun w₂)) j)))
            rw [field_neg_add, k.add_assoc, k.add_assoc, ← k.add_assoc (w₂ j),
              k.add_comm (w₂ j), k.add_assoc _ (w₂ j), ← k.add_assoc (w₁ j)]
          | succ j =>
            exact congrFun (gTail.map_add w₁ w₂) j
        map_smul := by
          intro c w
          funext i
          cases i using Fin.cases with
          | zero =>
            change lam (vecSub k (vecSmul k c w)
              (f.toFun (emb.toFun (gTail.toFun (vecSmul k c w))))) =
              k.mul c (lam (vecSub k w (f.toFun (emb.toFun (gTail.toFun w)))))
            rw [gTail.map_smul, emb.map_smul, f.map_smul, ← hlam_smul]
            congr 1
            funext j
            change k.add (k.mul c (w j))
              (k.neg (k.mul c (f.toFun (emb.toFun (gTail.toFun w)) j))) =
              k.mul c (k.add (w j) (k.neg (f.toFun (emb.toFun (gTail.toFun w)) j)))
            rw [k.left_distrib, field_mul_neg]
          | succ j =>
            exact congrFun (gTail.map_smul c w) j
      }
      refine ⟨g, linMap_ext fun v => ?_⟩
      let u : Fin n → k.Carrier := fun j => v j.succ
      have hfv : f.toFun v =
          vecAdd k (vecSmul k (v 0) (f.toFun (e0Vec k n))) (f.toFun (emb.toFun u)) := by
        rw [← f.map_smul, ← f.map_add]
        exact congrArg f.toFun (vec_decomp v)
      have hPf : P.toFun (f.toFun v) = f'.toFun u := by
        rw [hfv, P.map_add, P.map_smul, hP_e0]
        funext i
        change k.add (k.mul (v 0) k.zero) (P.toFun (f.toFun (emb.toFun u)) i) =
          P.toFun (f.toFun (emb.toFun u)) i
        rw [field_mul_zero, k.zero_add]
      have hTail : gTail.toFun (f.toFun v) = u := by
        change g'.toFun (P.toFun (f.toFun v)) = u
        rw [hPf]
        exact congrFun (congrArg LinMap.toFun hg') u
      funext i
      cases i using Fin.cases with
      | zero =>
        change lam (vecSub k (f.toFun v) (f.toFun (emb.toFun (gTail.toFun (f.toFun v))))) = v 0
        rw [hTail, hfv]
        have hdiff : vecSub k
            (vecAdd k (vecSmul k (v 0) (f.toFun (e0Vec k n))) (f.toFun (emb.toFun u)))
            (f.toFun (emb.toFun u)) = vecSmul k (v 0) (f.toFun (e0Vec k n)) := by
          funext j
          change k.add (k.add (k.mul (v 0) (f.toFun (e0Vec k n) j)) (f.toFun (emb.toFun u) j))
            (k.neg (f.toFun (emb.toFun u) j)) = k.mul (v 0) (f.toFun (e0Vec k n) j)
          rw [k.add_assoc, k.add_neg, k.add_zero]
        rw [hdiff, hlam_smul, hlam_e0, k.mul_one]
      | succ j =>
        exact congrFun hTail j

theorem finVect_all_injective (k : FieldData) (q : Nat) : Injective (finVectCat k) q := by
  intro n m f hf ψ
  let ⟨g, hg⟩ := linMap_left_inv k f (finVect_mono_injective f hf)
  refine ⟨(finVectCat k).comp ψ g, ?_⟩
  apply linMap_ext
  intro v
  exact congrArg ψ.toFun (congrFun (congrArg LinMap.toFun hg) v)

/-! ### Section 3: Exact Bi-Adjunction `Ind ⊣ For ⊣ Coind` for `FinRep_{ℤ/2}(k)` -/

private def firstHalf (k : FieldData) (n : Nat) (v : Fin (n + n) → k.Carrier) : Fin n → k.Carrier :=
  fun i => v ⟨i.1, Nat.lt_of_lt_of_le i.2 (Nat.le_add_right n n)⟩

private def secondHalf (k : FieldData) (n : Nat) (v : Fin (n + n) → k.Carrier) : Fin n → k.Carrier :=
  fun i => v ⟨i.1 + n, Nat.add_lt_add_right i.2 n⟩

private def pairVec (k : FieldData) (n : Nat) (u w : Fin n → k.Carrier) :
    Fin (n + n) → k.Carrier :=
  fun i =>
    if h : i.1 < n then u ⟨i.1, h⟩
    else w ⟨i.1 - n, Nat.sub_lt_right_of_lt_add (Nat.le_of_not_lt h) i.2⟩

private theorem firstHalf_pair (k : FieldData) (n : Nat) (u w : Fin n → k.Carrier) :
    firstHalf k n (pairVec k n u w) = u := by
  funext i
  unfold firstHalf pairVec
  simp only [i.2, ↓reduceDIte]

private theorem secondHalf_pair (k : FieldData) (n : Nat) (u w : Fin n → k.Carrier) :
    secondHalf k n (pairVec k n u w) = w := by
  funext i
  unfold secondHalf pairVec
  have hnot : ¬ i.1 + n < n := Nat.not_lt.mpr (Nat.le_add_left n i.1)
  simp only [hnot, ↓reduceDIte]
  exact congrArg w (Fin.ext (Nat.add_sub_cancel i.1 n))

private theorem swapVec_pair (k : FieldData) (n : Nat) (u w : Fin n → k.Carrier) :
    swapVec k n (pairVec k n u w) = pairVec k n w u := by
  funext i
  unfold swapVec pairVec
  by_cases h : i.1 < n
  · have hnot : ¬ i.1 + n < n := Nat.not_lt.mpr (Nat.le_add_left n i.1)
    simp only [h, ↓reduceDIte, hnot]
    exact congrArg w (Fin.ext (Nat.add_sub_cancel i.1 n))
  · have hge : n ≤ i.1 := Nat.le_of_not_lt h
    have hlt : i.1 - n < n := Nat.sub_lt_right_of_lt_add hge i.2
    simp only [h, ↓reduceDIte, hlt]

private theorem firstHalf_swap (k : FieldData) (n : Nat) (v : Fin (n + n) → k.Carrier) :
    firstHalf k n (swapVec k n v) = secondHalf k n v := by
  funext i
  unfold firstHalf swapVec secondHalf
  simp only [i.2, ↓reduceDIte]

private theorem secondHalf_swap (k : FieldData) (n : Nat) (v : Fin (n + n) → k.Carrier) :
    secondHalf k n (swapVec k n v) = firstHalf k n v := by
  funext i
  unfold secondHalf swapVec firstHalf
  have hnot : ¬ i.1 + n < n := Nat.not_lt.mpr (Nat.le_add_left n i.1)
  simp only [hnot, ↓reduceDIte]
  exact congrArg v (Fin.ext (Nat.add_sub_cancel i.1 n))

private theorem pair_first_second (k : FieldData) (n : Nat) (v : Fin (n + n) → k.Carrier) :
    pairVec k n (firstHalf k n v) (secondHalf k n v) = v := by
  funext i
  unfold pairVec firstHalf secondHalf
  by_cases h : i.1 < n
  · simp only [h, ↓reduceDIte]
  · have hge : n ≤ i.1 := Nat.le_of_not_lt h
    simp only [h, ↓reduceDIte]
    exact congrArg v (Fin.ext (Nat.sub_add_cancel hge))

private def z2CoindMap (k : FieldData) {n m : Nat} (f : LinMap k n m) :
    Z2RepHom k (z2CoindObj k n) (z2CoindObj k m) where
  lin := {
    toFun := fun v => pairVec k m (f.toFun (firstHalf k n v)) (f.toFun (secondHalf k n v))
    map_add := by
      intro u w
      funext i
      unfold pairVec vecAdd
      by_cases h : i.1 < m
      · simp only [h, ↓reduceDIte]
        exact congrFun (f.map_add (firstHalf k n u) (firstHalf k n w)) ⟨i.1, h⟩
      · simp only [h, ↓reduceDIte]
        exact congrFun (f.map_add (secondHalf k n u) (secondHalf k n w))
          ⟨i.1 - m, Nat.sub_lt_right_of_lt_add (Nat.le_of_not_lt h) i.2⟩
    map_smul := by
      intro c u
      funext i
      unfold pairVec vecSmul
      by_cases h : i.1 < m
      · simp only [h, ↓reduceDIte]
        exact congrFun (f.map_smul c (firstHalf k n u)) ⟨i.1, h⟩
      · simp only [h, ↓reduceDIte]
        exact congrFun (f.map_smul c (secondHalf k n u))
          ⟨i.1 - m, Nat.sub_lt_right_of_lt_add (Nat.le_of_not_lt h) i.2⟩
  }
  equivar := by
    intro v0
    let v : Fin (n + n) → k.Carrier := v0
    change pairVec k m (f.toFun (firstHalf k n (swapVec k n v)))
        (f.toFun (secondHalf k n (swapVec k n v))) =
      swapVec k m (pairVec k m (f.toFun (firstHalf k n v)) (f.toFun (secondHalf k n v)))
    rw [firstHalf_swap, secondHalf_swap, swapVec_pair]

/-- Coinduction / induction functor `FinVect(k) → FinRep_{ℤ/2}(k)`. -/
def z2CoindFunctor (k : FieldData) : Functor (finVectCat k) (finRepZ2Cat k) where
  obj := z2CoindObj k
  map := fun f => z2CoindMap k f
  map_id := fun n => z2RepHom_ext fun v => pair_first_second k n v
  map_comp := fun {n₁ n₂ n₃ : Nat} (g : LinMap k n₂ n₃) (f : LinMap k n₁ n₂) =>
    z2RepHom_ext fun v0 => by
      let v : Fin (n₁ + n₁) → k.Carrier := v0
      change pairVec k n₃ (g.toFun (f.toFun (firstHalf k n₁ v)))
          (g.toFun (f.toFun (secondHalf k n₁ v))) =
        pairVec k n₃ (g.toFun (firstHalf k n₂ (pairVec k n₂ (f.toFun (firstHalf k n₁ v))
          (f.toFun (secondHalf k n₁ v)))))
          (g.toFun (secondHalf k n₂ (pairVec k n₂ (f.toFun (firstHalf k n₁ v))
            (f.toFun (secondHalf k n₁ v)))))
      rw [firstHalf_pair, secondHalf_pair]

private def z2AdjRUnit (k : FieldData) (X : Z2Rep k) : Z2RepHom k X (z2CoindObj k X.dim) where
  lin := {
    toFun := fun v => pairVec k X.dim v (X.act.toFun v)
    map_add := by
      intro u w
      funext i
      unfold pairVec vecAdd
      by_cases h : i.1 < X.dim
      · simp only [h, ↓reduceDIte]
      · simp only [h, ↓reduceDIte]
        exact congrFun (X.act.map_add u w)
          ⟨i.1 - X.dim, Nat.sub_lt_right_of_lt_add (Nat.le_of_not_lt h) i.2⟩
    map_smul := by
      intro c u
      funext i
      unfold pairVec vecSmul
      by_cases h : i.1 < X.dim
      · simp only [h, ↓reduceDIte]
      · simp only [h, ↓reduceDIte]
        exact congrFun (X.act.map_smul c u)
          ⟨i.1 - X.dim, Nat.sub_lt_right_of_lt_add (Nat.le_of_not_lt h) i.2⟩
  }
  equivar := by
    intro v
    change pairVec k X.dim (X.act.toFun v) (X.act.toFun (X.act.toFun v)) =
      swapVec k X.dim (pairVec k X.dim v (X.act.toFun v))
    rw [X.act_sq, swapVec_pair]

/-- Right adjunction `For ⊣ Coind` for `FinRep_{ℤ/2}(k)`. -/
def z2AdjR (k : FieldData) : Adjunction (z2For k) (z2CoindFunctor k) where
  unit := z2AdjRUnit k
  counit := fun n => {
    toFun := firstHalf k n
    map_add := by intro _ _; rfl
    map_smul := by intro _ _; rfl
  }
  unit_nat := fun {X Y} f => z2RepHom_ext fun v => by
    change pairVec k Y.dim (f.lin.toFun (firstHalf k X.dim (pairVec k X.dim v (X.act.toFun v))))
        (f.lin.toFun (secondHalf k X.dim (pairVec k X.dim v (X.act.toFun v)))) =
      pairVec k Y.dim (f.lin.toFun v) (Y.act.toFun (f.lin.toFun v))
    rw [firstHalf_pair, secondHalf_pair, f.equivar]
  counit_nat := fun {n m} f => linMap_ext fun v => firstHalf_pair k m _ _
  left_triangle := fun X => linMap_ext fun v => firstHalf_pair k X.dim v (X.act.toFun v)
  right_triangle := fun (n : Nat) => z2RepHom_ext fun v0 => by
    let v : Fin (n + n) → k.Carrier := v0
    change pairVec k n
        (firstHalf k n (firstHalf k (n + n) (pairVec k (n + n) v (swapVec k n v))))
        (firstHalf k n (secondHalf k (n + n) (pairVec k (n + n) v (swapVec k n v)))) = v
    rw [firstHalf_pair, secondHalf_pair, firstHalf_swap, pair_first_second]

private def z2AdjLCounit (k : FieldData) (X : Z2Rep k) : Z2RepHom k (z2CoindObj k X.dim) X where
  lin := {
    toFun := fun v => vecAdd k (firstHalf k X.dim v) (X.act.toFun (secondHalf k X.dim v))
    map_add := by
      intro u w
      funext i
      change k.add (k.add (firstHalf k X.dim u i) (firstHalf k X.dim w i))
        (X.act.toFun (vecAdd k (secondHalf k X.dim u) (secondHalf k X.dim w)) i) =
        k.add (k.add (firstHalf k X.dim u i) (X.act.toFun (secondHalf k X.dim u) i))
          (k.add (firstHalf k X.dim w i) (X.act.toFun (secondHalf k X.dim w) i))
      rw [X.act.map_add]
      change k.add (k.add (firstHalf k X.dim u i) (firstHalf k X.dim w i))
        (k.add (X.act.toFun (secondHalf k X.dim u) i) (X.act.toFun (secondHalf k X.dim w) i)) = _
      rw [k.add_assoc, k.add_assoc, ← k.add_assoc (firstHalf k X.dim w i),
        k.add_comm (firstHalf k X.dim w i), k.add_assoc _ (firstHalf k X.dim w i),
        ← k.add_assoc (firstHalf k X.dim u i)]
    map_smul := by
      intro c u
      funext i
      change k.add (k.mul c (firstHalf k X.dim u i))
        (X.act.toFun (vecSmul k c (secondHalf k X.dim u)) i) =
        k.mul c (k.add (firstHalf k X.dim u i) (X.act.toFun (secondHalf k X.dim u) i))
      rw [X.act.map_smul, k.left_distrib]
      rfl
  }
  equivar := by
    intro v0
    let v : Fin (X.dim + X.dim) → k.Carrier := v0
    change vecAdd k (firstHalf k X.dim (swapVec k X.dim v))
        (X.act.toFun (secondHalf k X.dim (swapVec k X.dim v))) =
      X.act.toFun (vecAdd k (firstHalf k X.dim v) (X.act.toFun (secondHalf k X.dim v)))
    rw [firstHalf_swap, secondHalf_swap, X.act.map_add, X.act_sq]
    funext i
    exact k.add_comm _ _

/-- Left adjunction `Ind ⊣ For` (where `Ind = Coind`) for `FinRep_{ℤ/2}(k)`. -/
def z2AdjL (k : FieldData) : Adjunction (z2CoindFunctor k) (z2For k) where
  unit := fun (n : Nat) => {
    toFun := fun v => pairVec k n v (vecZero k n)
    map_add := by
      intro u w
      funext i
      unfold pairVec vecAdd vecZero
      by_cases h : i.1 < n
      · simp only [h, ↓reduceDIte]
      · simp only [h, ↓reduceDIte]
        exact (k.add_zero k.zero).symm
    map_smul := by
      intro c u
      funext i
      unfold pairVec vecSmul vecZero
      by_cases h : i.1 < n
      · simp only [h, ↓reduceDIte]
      · simp only [h, ↓reduceDIte]
        exact (field_mul_zero k c).symm
  }
  counit := z2AdjLCounit k
  unit_nat := fun {n m : Nat} (f : LinMap k n m) => linMap_ext fun v => by
    change pairVec k m (f.toFun (firstHalf k n (pairVec k n v (vecZero k n))))
        (f.toFun (secondHalf k n (pairVec k n v (vecZero k n)))) =
      pairVec k m (f.toFun v) (vecZero k m)
    rw [firstHalf_pair, secondHalf_pair, lin_map_zero]
  counit_nat := fun {X Y : Z2Rep k} (f : Z2RepHom k X Y) => z2RepHom_ext fun v0 => by
    let v : Fin (X.dim + X.dim) → k.Carrier := v0
    change vecAdd k (firstHalf k Y.dim (pairVec k Y.dim (f.lin.toFun (firstHalf k X.dim v))
          (f.lin.toFun (secondHalf k X.dim v))))
        (Y.act.toFun (secondHalf k Y.dim (pairVec k Y.dim (f.lin.toFun (firstHalf k X.dim v))
          (f.lin.toFun (secondHalf k X.dim v))))) =
      f.lin.toFun (vecAdd k (firstHalf k X.dim v) (X.act.toFun (secondHalf k X.dim v)))
    rw [firstHalf_pair, secondHalf_pair, f.lin.map_add, f.equivar]
  left_triangle := fun (n : Nat) => z2RepHom_ext fun v0 => by
    let v : Fin (n + n) → k.Carrier := v0
    change vecAdd k (firstHalf k (n + n) (pairVec k (n + n)
        (pairVec k n (firstHalf k n v) (vecZero k n))
        (pairVec k n (secondHalf k n v) (vecZero k n))))
      (swapVec k n (secondHalf k (n + n) (pairVec k (n + n)
        (pairVec k n (firstHalf k n v) (vecZero k n))
        (pairVec k n (secondHalf k n v) (vecZero k n))))) = v
    rw [firstHalf_pair, secondHalf_pair, swapVec_pair]
    funext i
    unfold vecAdd pairVec firstHalf secondHalf vecZero
    by_cases h : i.1 < n
    · simp only [h, ↓reduceDIte]
      exact k.add_zero _
    · have hge : n ≤ i.1 := Nat.le_of_not_lt h
      simp only [h, ↓reduceDIte]
      rw [k.zero_add]
      exact congrArg v (Fin.ext (Nat.sub_add_cancel hge))
  right_triangle := fun (X : Z2Rep k) => linMap_ext fun v0 => by
    let v : Fin X.dim → k.Carrier := v0
    change vecAdd k (firstHalf k X.dim (pairVec k X.dim v (vecZero k X.dim)))
      (X.act.toFun (secondHalf k X.dim (pairVec k X.dim v (vecZero k X.dim)))) = v
    rw [firstHalf_pair, secondHalf_pair, lin_map_zero]
    funext i
    exact k.add_zero _

/-- Complete `ExactBiAdjunction` for `z2For k : FinRep_{ℤ/2}(k) → FinVect(k)`. -/
def z2ExactBiAdj (k : FieldData) : ExactBiAdjunction (finRepZ2Cat k) (finVectCat k) where
  For := z2For k
  Ind := z2CoindFunctor k
  Coind := z2CoindFunctor k
  adjL := z2AdjL k
  adjR := z2AdjR k
  For_mono := rightAdjoint_preserves_mono (z2AdjL k)
  Ind_mono := rightAdjoint_preserves_mono (z2AdjR k)
  unitR_mono := by
    intro I Z u v huv
    apply z2RepHom_ext
    intro x
    have hx := congrFun (congrArg (fun f => f.lin.toFun) huv) x
    have h1 := congrArg (firstHalf k I.dim) hx
    change firstHalf k I.dim (pairVec k I.dim (u.lin.toFun x) (I.act.toFun (u.lin.toFun x))) =
      firstHalf k I.dim (pairVec k I.dim (v.lin.toFun x) (I.act.toFun (v.lin.toFun x))) at h1
    rw [firstHalf_pair, firstHalf_pair] at h1
    exact h1

/-! ### Section 4: Positive Witnesses (`𝔽₃` Maschke & `𝔽₂` Coind) and Negative Witness (`𝔽₂` Triv) -/

/-- Over `𝔽₃`, every `ℤ/2ℤ`-equivariant sheaf admits a Maschke equivariant retraction of `η`. -/
theorem f3_maschke_retraction (X : Z2Rep fieldF3) :
    Retracts (finRepZ2Cat fieldF3) ((z2ExactBiAdj fieldF3).adjR.unit X) := by
  let cF3 : fieldF3.Carrier := F3.z2
  let r : Z2RepHom fieldF3 (z2CoindObj fieldF3 X.dim) X := {
    lin := {
      toFun := fun w => vecSmul fieldF3 cF3 ((z2AdjLCounit fieldF3 X).lin.toFun w)
      map_add := by
        intro u w
        funext i
        have h := congrFun ((z2AdjLCounit fieldF3 X).lin.map_add u w) i
        change fieldF3.mul cF3 ((z2AdjLCounit fieldF3 X).lin.toFun (vecAdd fieldF3 u w) i) =
          fieldF3.add (fieldF3.mul cF3 ((z2AdjLCounit fieldF3 X).lin.toFun u i))
            (fieldF3.mul cF3 ((z2AdjLCounit fieldF3 X).lin.toFun w i))
        rw [h]
        exact fieldF3.left_distrib cF3 _ _
      map_smul := by
        intro c u
        funext i
        have h := congrFun ((z2AdjLCounit fieldF3 X).lin.map_smul c u) i
        change fieldF3.mul cF3 ((z2AdjLCounit fieldF3 X).lin.toFun (vecSmul fieldF3 c u) i) =
          fieldF3.mul c (fieldF3.mul cF3 ((z2AdjLCounit fieldF3 X).lin.toFun u i))
        rw [h]
        change fieldF3.mul cF3 (fieldF3.mul c _) = fieldF3.mul c (fieldF3.mul cF3 _)
        rw [← fieldF3.mul_assoc, fieldF3.mul_comm cF3 c, fieldF3.mul_assoc]
    }
    equivar := by
      intro w
      have h := (z2AdjLCounit fieldF3 X).equivar w
      change vecSmul fieldF3 cF3 ((z2AdjLCounit fieldF3 X).lin.toFun
          ((z2CoindObj fieldF3 X.dim).act.toFun w)) =
        X.act.toFun (vecSmul fieldF3 cF3 ((z2AdjLCounit fieldF3 X).lin.toFun w))
      rw [h, X.act.map_smul]
  }
  refine ⟨r, z2RepHom_ext fun v => ?_⟩
  change vecSmul fieldF3 cF3
    (vecAdd fieldF3 (firstHalf fieldF3 X.dim (pairVec fieldF3 X.dim v (X.act.toFun v)))
      (X.act.toFun (secondHalf fieldF3 X.dim (pairVec fieldF3 X.dim v (X.act.toFun v))))) = v
  rw [firstHalf_pair, secondHalf_pair, X.act_sq]
  funext i
  change f3Mul F3.z2 (f3Add (v i) (v i)) = v i
  cases v i <;> rfl

theorem f3_all_rep_injective (X : Z2Rep fieldF3) : Injective (finRepZ2Cat fieldF3) X :=
  ((biAdj_injective_iff (z2ExactBiAdj fieldF3) X).1).mpr
    ⟨finVect_all_injective fieldF3 X.dim, f3_maschke_retraction X⟩

theorem signRepF3_nontrivial : signRepF3.act ≠ (finVectCat fieldF3).id (1 : Nat) := by
  intro h
  have h1 := congrFun (congrFun (congrArg LinMap.toFun h) (fun _ => F3.z1)) ⟨0, Nat.zero_lt_one⟩
  cases h1

theorem f2_coind_injective : Injective (finRepZ2Cat fieldF2) (z2CoindObj fieldF2 1) :=
  rightAdjoint_preserves_injective (z2ExactBiAdj fieldF2).adjR (z2ExactBiAdj fieldF2).For_mono
    (finVect_all_injective fieldF2 1)

theorem f2_triv_not_injective : ¬ Injective (finRepZ2Cat fieldF2) (trivRep fieldF2) := by
  intro hInj
  obtain ⟨r0, hr0⟩ :=
    hInj ((z2ExactBiAdj fieldF2).adjR.unit (trivRep fieldF2))
      ((z2ExactBiAdj fieldF2).unitR_mono (trivRep fieldF2))
      ((finRepZ2Cat fieldF2).id (trivRep fieldF2))
  let r : Z2RepHom fieldF2 (z2CoindObj fieldF2 1) (trivRep fieldF2) := r0
  let e0 : Fin (z2CoindObj fieldF2 1).dim → fieldF2.Carrier :=
    pairVec fieldF2 1 (fun _ => true) (fun _ => false)
  let e1 : Fin (z2CoindObj fieldF2 1).dim → fieldF2.Carrier :=
    pairVec fieldF2 1 (fun _ => false) (fun _ => true)
  have hswap : swapVec fieldF2 1 e0 = e1 := swapVec_pair fieldF2 1 _ _
  have hsum : vecAdd fieldF2 e0 e1 =
      (z2AdjRUnit fieldF2 (trivRep fieldF2)).lin.toFun (fun _ => true) := by
    funext i
    match i with
    | ⟨0, _⟩ => rfl
    | ⟨1, _⟩ => rfl
  have heq : r.lin.toFun e1 = r.lin.toFun e0 := by
    rw [← hswap]
    exact r.equivar e0
  have hval : r.lin.toFun (vecAdd fieldF2 e0 e1) ⟨0, Nat.zero_lt_one⟩ = false := by
    rw [r.lin.map_add, heq]
    change fieldF2.add (r.lin.toFun e0 ⟨0, Nat.zero_lt_one⟩)
      (r.lin.toFun e0 ⟨0, Nat.zero_lt_one⟩) = false
    cases r.lin.toFun e0 ⟨0, Nat.zero_lt_one⟩ <;> rfl
  have hret : r.lin.toFun (vecAdd fieldF2 e0 e1) ⟨0, Nat.zero_lt_one⟩ = true := by
    rw [hsum]
    exact congrFun (congrFun (congrArg (fun f => f.lin.toFun) hr0) (fun _ => true))
      ⟨0, Nat.zero_lt_one⟩
  have hcontra : false = true := hval.symm.trans hret
  cases hcontra

theorem f2_triv_no_unit_retraction
    (B : ExactBiAdjunction (finRepZ2Cat fieldF2) (finVectCat fieldF2))
    (hFor : B.For = z2For fieldF2) :
    ¬ Retracts (finRepZ2Cat fieldF2) (B.adjR.unit (trivRep fieldF2)) := by
  intro hret
  have hForInj : Injective (finVectCat fieldF2) (B.For.obj (trivRep fieldF2)) := by
    rw [hFor]
    exact finVect_all_injective fieldF2 1
  have hInj : Injective (finRepZ2Cat fieldF2) (trivRep fieldF2) :=
    ((biAdj_injective_iff B (trivRep fieldF2)).1).mpr ⟨hForInj, hret⟩
  exact f2_triv_not_injective hInj

end OMA.P_mo_320326

theorem OMA.solution : type_of% @OMA.S_mo_320326.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro E C B I
    exact OMA.P_mo_320326.biAdj_injective_iff B I
  · exact ⟨⟨OMA.P_mo_320326.z2ExactBiAdj OMA.S_mo_320326.fieldF3, rfl⟩,
      OMA.P_mo_320326.finVect_all_injective OMA.S_mo_320326.fieldF3,
      OMA.P_mo_320326.f3_all_rep_injective,
      OMA.P_mo_320326.signRepF3_nontrivial,
      OMA.P_mo_320326.f3_all_rep_injective OMA.S_mo_320326.signRepF3⟩
  · exact ⟨⟨OMA.P_mo_320326.z2ExactBiAdj OMA.S_mo_320326.fieldF2, rfl⟩,
      OMA.P_mo_320326.finVect_all_injective OMA.S_mo_320326.fieldF2,
      OMA.P_mo_320326.f2_coind_injective⟩
  · exact ⟨OMA.P_mo_320326.finVect_all_injective OMA.S_mo_320326.fieldF2 1,
      OMA.P_mo_320326.f2_triv_no_unit_retraction,
      OMA.P_mo_320326.f2_triv_not_injective⟩
