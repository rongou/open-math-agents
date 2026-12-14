import OMAStatements.S_mo_428420
import Mathlib.Data.Quot
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic

open OMA.S_mo_428420

namespace OMA.P_mo_428420

theorem quotientKey {X : Type} {Y : Sort*} (r : X → X → Prop) (f : X → Y)
    (hs : Function.Surjective f) (hr : ∀ x y, r x y ↔ f x = f y) : Nonempty (Quot r ≃ Y) := by
  let g : Quot r → Y := Quot.lift f (fun x y h => (hr x y).mp h)
  refine ⟨Equiv.ofBijective g ⟨?_, ?_⟩⟩
  · intro a b
    induction a using Quot.ind with
    | _ x =>
      induction b using Quot.ind with
      | _ y => exact fun h => Quot.sound ((hr x y).mpr h)
  · intro y
    obtain ⟨x, rfl⟩ := hs y
    exact ⟨Quot.mk r x, rfl⟩

theorem split {A0 A1 B0 B1 C0 C1 : AbGrp}
    (i0 : AbHom A0 B0) (i1 : AbHom A1 B1) (o0 : AbHom B0 C0) (o1 : AbHom B1 C1) :
    Nonempty (Homology (i0.prod i1) (o0.prod o1) ≃ Homology i0 o0 × Homology i1 o1) := by
  let p0 : Cycle (o0.prod o1) → Cycle o0 := fun x => ⟨x.val.1, congrArg Prod.fst x.property⟩
  let p1 : Cycle (o0.prod o1) → Cycle o1 := fun x => ⟨x.val.2, congrArg Prod.snd x.property⟩
  let j : Cycle o0 → Cycle o1 → Cycle (o0.prod o1) := fun x y => ⟨(x.val,y.val), Prod.ext x.property y.property⟩
  have h0 : ∀ x y, Homologous (i0.prod i1) (o0.prod o1) x y → Homologous i0 o0 (p0 x) (p0 y) :=
    fun _ _ ⟨a,h⟩ => ⟨a.1, congrArg Prod.fst h⟩
  have h1 : ∀ x y, Homologous (i0.prod i1) (o0.prod o1) x y → Homologous i1 o1 (p1 x) (p1 y) :=
    fun _ _ ⟨a,h⟩ => ⟨a.2, congrArg Prod.snd h⟩
  have reflH {A B C : AbGrp} (i : AbHom A B) (o : AbHom B C) (x : Cycle o) : Homologous i o x x :=
    ⟨A.zero, by rw [B.add_comm, B.add_left_neg, i.map_zero]⟩
  refine ⟨{
    toFun := fun q => (Quot.map p0 (fun {x y} => h0 x y) q, Quot.map p1 (fun {x y} => h1 x y) q)
    invFun := fun q => Quot.map₂ j (fun a b c h => ?_) (fun a b c h => ?_) q.1 q.2
    left_inv := ?_
    right_inv := ?_ }⟩
  · obtain ⟨u,hu⟩ := reflH i0 o0 a
    obtain ⟨v,hv⟩ := h
    exact ⟨(u,v), Prod.ext hu hv⟩
  · obtain ⟨u,hu⟩ := h
    obtain ⟨v,hv⟩ := reflH i1 o1 c
    exact ⟨(u,v), Prod.ext hu hv⟩
  · intro q
    induction q using Quot.ind with
    | _ x => rfl
  · rintro ⟨q,r⟩
    induction q using Quot.ind with
    | _ x =>
      induction r using Quot.ind with
      | _ y => rfl

theorem diffZero (k : KField) (x y : k.Carrier) : k.add x (k.neg y) = k.zero ↔ x = y := by
  constructor
  · intro h
    have hh := congrArg (fun z => k.add z y) h
    rw [k.add_assoc, k.add_left_neg, k.add_zero, k.zero_add] at hh
    exact hh
  · rintro rfl
    rw [k.add_comm, k.add_left_neg]

theorem mulZero (k : KField) (a : k.Carrier) : k.mul a k.zero = k.zero := by
  have h := k.left_distrib a k.zero k.zero
  rw [k.zero_add] at h
  have hh := congrArg (k.add (k.neg (k.mul a k.zero))) h
  rw [k.add_left_neg, ← k.add_assoc, k.add_left_neg, k.zero_add] at hh
  exact hh.symm

theorem mulSolve (k : KField) {a : k.Carrier} (ha : a ≠ k.zero) (b : k.Carrier) :
    k.mul a (k.mul (k.inv a) b) = b := by
  rw [← k.mul_assoc, k.mul_inv_cancel a ha, k.one_mul]

theorem mulZeroIff (k : KField) {a b : k.Carrier} (ha : a ≠ k.zero) :
    k.mul a b = k.zero ↔ b = k.zero := by
  constructor
  · intro h
    have hh := mulSolve k ha b
    rw [← k.mul_assoc, k.mul_comm a (k.inv a), k.mul_assoc, h, mulZero] at hh
    exact hh.symm
  · rintro rfl
    exact mulZero k a

theorem posCoeff (k : CharZeroField) (n : Nat) (h : 0 < n) : k.toKField.ofNat n ≠ k.zero := by
  cases n with
  | zero => omega
  | succ n => exact k.nat_succ_ne_zero n

theorem zeroRel (k : KField) {r s : Nat} {C : AbGrp} (o : AbHom (finVecGrp k r) C)
    (x y : Cycle o) : Homologous (AbHom.zero (finVecGrp k s) (finVecGrp k r)) o x y ↔ x = y := by
  constructor
  · rintro ⟨a,h⟩
    apply Subtype.ext
    funext j
    exact (diffZero k _ _).mp (congrFun h j)
  · rintro rfl
    refine ⟨fun _ => k.zero, ?_⟩
    funext j
    exact (diffZero k _ _).mpr rfl

theorem hh (k : KField) : Nonempty (Homology (dualHHB k) (dualHHB k) ≃ k.Carrier) := by
  apply quotientKey _ (fun x => x.val 0)
  · intro y
    exact ⟨⟨fun _ => y, rfl⟩, rfl⟩
  · intro x y
    unfold dualHHB at x y ⊢
    rw [zeroRel]
    constructor
    · rintro rfl
      rfl
    · intro h
      apply Subtype.ext
      funext j
      have hj : j = 0 := by omega
      simpa [hj] using h

theorem evenEven (k : CharZeroField) (m : Nat) :
    Nonempty (HCEvenDegEvenPart k.toKField m ≃ k.Carrier) := by
  let K := k.toKField
  apply quotientKey _ (fun x => x.val 0)
  · intro y
    exact ⟨⟨fun _ => y, rfl⟩, rfl⟩
  · intro x y
    constructor
    · rintro ⟨a,h⟩
      exact (diffZero K _ _).mp (congrFun h 0)
    · intro h
      refine ⟨fun i => if hi : i.val+1 < m+1 then K.mul (K.inv (K.ofNat (2*i.val+2)))
        (K.add (x.val ⟨i.val+1,hi⟩) (K.neg (y.val ⟨i.val+1,hi⟩))) else K.zero, ?_⟩
      funext ⟨j,hj⟩
      cases j with
      | zero => exact (diffZero K _ _).mpr h
      | succ j =>
        change K.add _ (K.neg _) = K.mul (K.ofNat (2*j+2)) (if hi : j+1 < m+1 then _ else _)
        rw [dif_pos hj, mulSolve K (posCoeff k _ (by omega))]

theorem kernelLast (k : KField) (m : Nat) {C : AbGrp} (o : AbHom (finVecGrp k (m+1)) C)
    (hc : ∀ f : Fin (m+1) → k.Carrier, o.toFun f = C.zero ↔ ∀ j, j.val < m → f j = k.zero)
    (s : Nat) : Nonempty (Homology (AbHom.zero (finVecGrp k s) (finVecGrp k (m+1))) o ≃ k.Carrier) := by
  apply quotientKey _ (fun x => x.val (Fin.last m))
  · intro y
    refine ⟨⟨fun j => if j.val = m then y else k.zero, (hc _).mpr ?_⟩, by simp⟩
    intro j hj
    simp [show j.val ≠ m by omega]
  · intro x y
    rw [zeroRel]
    constructor
    · rintro rfl
      rfl
    · intro h
      apply Subtype.ext
      funext j
      by_cases hj : j.val < m
      · rw [(hc _).mp x.property j hj, (hc _).mp y.property j hj]
      · have he : j = Fin.last m := Fin.ext (by simp; omega)
        simpa [he] using h

theorem oddOut (k : CharZeroField) (m : Nat) :
    Nonempty (HCEvenDegOddPart k.toKField m ≃ k.Carrier) := by
  apply kernelLast
  cases m with
  | zero => simp [dualCOddEvenOut, AbHom.zero]
  | succ m =>
    intro f
    constructor
    · intro h j hj
      exact (mulZeroIff k.toKField (posCoeff k (2*j.val+1) (by omega))).mp (congrFun h ⟨j.val,hj⟩)
    · intro h
      funext j
      exact (mulZeroIff k.toKField (posCoeff k (2*j.val+1) (by omega))).mpr (h ⟨j.val, by omega⟩ j.isLt)

theorem evenOut (k : CharZeroField) (m : Nat) :
    Nonempty (HCOddDegEvenPart k.toKField m ≃ k.Carrier) := by
  apply kernelLast
  intro f
  constructor
  · intro h j hj
    exact (mulZeroIff k.toKField (posCoeff k (2*j.val+2) (by omega))).mp (congrFun h ⟨j.val+1, by omega⟩)
  · intro h
    funext ⟨j,hj⟩
    cases j with
    | zero => rfl
    | succ j =>
      exact (mulZeroIff k.toKField (posCoeff k (2*j+2) (by omega))).mpr (h ⟨j,by omega⟩ (show j < m by omega))

theorem oddOdd (k : CharZeroField) (m : Nat) :
    Nonempty (HCOddDegOddPart k.toKField m ≃ PUnit) := by
  let K := k.toKField
  apply quotientKey _ (fun _ => PUnit.unit)
  · intro y
    exact ⟨⟨fun _ => K.zero, rfl⟩, rfl⟩
  · intro x y
    refine ⟨fun _ => rfl, fun _ => ?_⟩
    refine ⟨fun j => if hj : j.val < m+1 then K.mul (K.inv (K.ofNat (2*j.val+1)))
      (K.add (x.val ⟨j.val,hj⟩) (K.neg (y.val ⟨j.val,hj⟩))) else K.zero, ?_⟩
    funext j
    change K.add _ (K.neg _) = K.mul (K.ofNat (2*j.val+1)) (if hj : j.val < m+1 then _ else _)
    rw [dif_pos j.isLt, mulSolve K (posCoeff k _ (by omega))]

theorem charThree : ∃ (k3 : KField) (cls0 cls1 : HCOddDegOddPart k3 1),
    k3.ofNat 3 = k3.zero ∧ cls1 ≠ cls0 := by
  let K : KField := {
    Carrier := ZMod 3
    zero := 0
    one := 1
    add := (· + ·)
    neg := Neg.neg
    mul := (· * ·)
    inv := Inv.inv
    zero_ne_one := by decide
    add_assoc := add_assoc
    add_comm := add_comm
    zero_add := zero_add
    add_zero := add_zero
    add_left_neg := neg_add_cancel
    mul_assoc := mul_assoc
    mul_comm := mul_comm
    one_mul := one_mul
    mul_one := mul_one
    left_distrib := mul_add
    mul_inv_cancel := fun a h => mul_inv_cancel₀ h }
  have h3 : K.ofNat 3 = K.zero := by decide
  let f : HCOddDegOddPart K 1 → K.Carrier := Quot.lift (fun x => x.val 1) (by
    rintro x y ⟨a,h⟩
    apply (diffZero K _ _).mp
    have hh := congrFun h (1 : Fin 2)
    change K.add _ (K.neg _) = K.mul (K.ofNat 3) _ at hh
    rw [h3, K.mul_comm, mulZero] at hh
    exact hh)
  refine ⟨K, Quot.mk _ ⟨fun _ => K.zero, rfl⟩, Quot.mk _ ⟨fun _ => K.one, rfl⟩, h3, ?_⟩
  intro h
  exact K.zero_ne_one (congrArg f h).symm

theorem appendDeg {ι : Type} (deg : ι → Bool) (xs ys : List ι) :
    totalZ2Deg deg (xs ++ ys) = xor (totalZ2Deg deg xs) (totalZ2Deg deg ys) := by
  induction xs with
  | nil => simp [totalZ2Deg]
  | cons x xs ih =>
    simp only [List.cons_append, totalZ2Deg, ih]
    cases deg x <;> cases totalZ2Deg deg xs <;> cases totalZ2Deg deg ys <;> rfl

end OMA.P_mo_428420

open OMA.P_mo_428420

theorem OMA.solution : type_of% @OMA.S_mo_428420.main := by
  refine ⟨fun _ _ _ _ _ _ => split, ?_, ⟨?_, ?_, ?_, hh⟩, ?_, ⟨by decide, charThree⟩⟩
  · intro ι deg mul h
    constructor
    · intro pre suf a b
      simp only [appendDeg, totalZ2Deg, h]
      cases deg a <;> cases deg b <;> rfl
    · intro xs a
      simp only [appendDeg, totalZ2Deg]
      cases deg a <;> cases totalZ2Deg deg xs <;> rfl
  · intro n hn
    unfold dualLastFaceSign signPow
    simp only [Nat.one_mul, Nat.mul_one]
    rw [if_neg (by omega)]
  · intro n
    unfold dualCyclicSign signPow
    simp only [Nat.one_mul, Nat.mul_one]
    rw [if_pos (by omega)]
  · intro m
    simp only [omega1Parity, omega2Parity]
    simp only [decide_eq_true_eq, decide_eq_false_iff_not]
    omega
  · intro k m
    exact ⟨evenEven k m, oddOut k m, evenOut k m, oddOdd k m⟩
