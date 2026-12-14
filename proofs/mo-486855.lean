import OMAStatements.S_mo_486855
import Mathlib

open OMA.S_mo_486855
open scoped BigOperators

namespace OMA.P_mo_486855

instance (R : CommRingData) : CommRing R.Carrier :=
  letI : Add R.Carrier := ⟨R.add⟩
  letI : Mul R.Carrier := ⟨R.mul⟩
  letI : Neg R.Carrier := ⟨R.neg⟩
  letI : Zero R.Carrier := ⟨R.zero⟩
  letI : One R.Carrier := ⟨R.one⟩
  CommRing.ofMinimalAxioms R.add_assoc R.zero_add R.add_left_neg R.mul_assoc
    R.mul_comm R.one_mul R.left_distrib

variable {R : CommRingData} {n : Nat}

theorem mul_eq (a b : R.Carrier) : R.mul a b = a * b := rfl
theorem one_eq : R.one = (1 : R.Carrier) := rfl
theorem zero_eq : R.zero = (0 : R.Carrier) := rfl

theorem sum_eq (f : Fin n → R.Carrier) : sumFin f = ∑ i, f i := by
  induction n with
  | zero => simp [sumFin]; rfl
  | succ n ih =>
    rw [sumFin, Fin.sum_univ_castSucc, ih]
    rfl

theorem conv_eq (C : FinCoalgebra R n) (a b : Fin n → R.Carrier) (k : Fin n) :
    C.conv a b k = ∑ i, ∑ j, C.comul k i j * (a i * b j) := by
  unfold FinCoalgebra.conv
  simp_rw [sum_eq]
  rfl

theorem left_eq (C : FinCoalgebra R n) (a x : Fin n → R.Carrier) (i : Fin n) :
    C.leftAct a x i = ∑ k, x k * (∑ j, C.comul k i j * a j) := by
  unfold FinCoalgebra.leftAct
  simp_rw [sum_eq]
  rfl

theorem right_eq (C : FinCoalgebra R n) (x a : Fin n → R.Carrier) (j : Fin n) :
    C.rightAct x a j = ∑ k, x k * (∑ i, C.comul k i j * a i) := by
  unfold FinCoalgebra.rightAct
  simp_rw [sum_eq]
  rfl

theorem pair_eq (a x : Fin n → R.Carrier) :
    pairing R a x = ∑ i, a i * x i := by
  unfold pairing
  rw [sum_eq]
  rfl

theorem delta_eq (i j : Fin n) :
    kronDelta R i j = if i = j then 1 else 0 := rfl

theorem coassoc_eq (C : FinCoalgebra R n) (k a b c : Fin n) :
    (∑ i, C.comul k i c * C.comul i a b) =
    ∑ j, C.comul k a j * C.comul j b c := by
  simpa only [sum_eq, mul_eq] using C.coassoc k a b c

theorem counit_l (C : FinCoalgebra R n) (k b : Fin n) :
    (∑ i, C.comul k i b * C.counit i) = if k = b then 1 else 0 := by
  have hh := C.counit_left k b
  simp only [sum_eq, delta_eq, mul_eq] at hh
  simpa only [mul_comm (C.counit _) (C.comul k _ b)] using hh

theorem counit_r (C : FinCoalgebra R n) (k a : Fin n) :
    (∑ j, C.comul k a j * C.counit j) = if k = a then 1 else 0 := by
  simpa only [sum_eq, delta_eq, mul_eq] using C.counit_right k a

theorem conv_assoc (C : FinCoalgebra R n) (α β γ : Fin n → R.Carrier) :
    C.conv (C.conv α β) γ = C.conv α (C.conv β γ) := by
  funext k
  simp_rw [conv_eq, Finset.sum_mul, Finset.mul_sum]
  calc
    _ = ∑ i, ∑ j, ∑ a, ∑ b, (C.comul k i j * C.comul i a b) * (α a * β b * γ j) := by
      congr 1; ext i; congr 1; ext j; congr 1; ext a; congr 1; ext b; ring
    _ = ∑ j, ∑ i, ∑ a, ∑ b, (C.comul k i j * C.comul i a b) * (α a * β b * γ j) := Finset.sum_comm
    _ = ∑ j, ∑ a, ∑ i, ∑ b, (C.comul k i j * C.comul i a b) * (α a * β b * γ j) := by
      congr 1; ext j; exact Finset.sum_comm
    _ = ∑ j, ∑ a, ∑ b, ∑ i, (C.comul k i j * C.comul i a b) * (α a * β b * γ j) := by
      congr 1; ext j; congr 1; ext a; exact Finset.sum_comm
    _ = ∑ j, ∑ a, ∑ b, (∑ i, C.comul k i j * C.comul i a b) * (α a * β b * γ j) := by simp_rw [Finset.sum_mul]
    _ = ∑ j, ∑ a, ∑ b, (∑ i, C.comul k a i * C.comul i b j) * (α a * β b * γ j) := by simp_rw [coassoc_eq]
    _ = ∑ j, ∑ a, ∑ b, ∑ i, (C.comul k a i * C.comul i b j) * (α a * β b * γ j) := by simp_rw [Finset.sum_mul]
    _ = ∑ j, ∑ a, ∑ i, ∑ b, (C.comul k a i * C.comul i b j) * (α a * β b * γ j) := by
      congr 1; ext j; congr 1; ext a; exact Finset.sum_comm
    _ = ∑ j, ∑ i, ∑ a, ∑ b, (C.comul k a i * C.comul i b j) * (α a * β b * γ j) := by
      congr 1; ext j; exact Finset.sum_comm
    _ = ∑ i, ∑ j, ∑ a, ∑ b, (C.comul k a i * C.comul i b j) * (α a * β b * γ j) := Finset.sum_comm
    _ = ∑ i, ∑ a, ∑ j, ∑ b, (C.comul k a i * C.comul i b j) * (α a * β b * γ j) := by
      congr 1; ext i; exact Finset.sum_comm
    _ = ∑ a, ∑ i, ∑ j, ∑ b, (C.comul k a i * C.comul i b j) * (α a * β b * γ j) := Finset.sum_comm
    _ = ∑ a, ∑ i, ∑ b, ∑ j, (C.comul k a i * C.comul i b j) * (α a * β b * γ j) := by
      congr 1; ext a; congr 1; ext i; exact Finset.sum_comm
    _ = _ := by congr 1; ext a; congr 1; ext i; congr 1; ext b; congr 1; ext j; ring

theorem conv_l (C : FinCoalgebra R n) (α : Fin n → R.Carrier) :
    C.conv C.convUnit α = α := by
  funext k
  rw [conv_eq, Finset.sum_comm]
  simp_rw [FinCoalgebra.convUnit, ← mul_assoc, ← Finset.sum_mul, counit_l, ite_mul, one_mul, zero_mul]
  simp

theorem conv_r (C : FinCoalgebra R n) (α : Fin n → R.Carrier) :
    C.conv α C.convUnit = α := by
  funext k
  rw [conv_eq]
  simp_rw [FinCoalgebra.convUnit, mul_left_comm (C.comul k _ _) (α _), ← Finset.mul_sum, counit_r, mul_ite, mul_one, mul_zero]
  simp

theorem pair_left (C : FinCoalgebra R n) (u a x : Fin n → R.Carrier) :
    pairing R u (C.leftAct a x) = pairing R (C.conv u a) x := by
  simp_rw [pair_eq, left_eq, conv_eq, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  congr 1; ext k; congr 1; ext i; congr 1; ext j; ring

theorem pair_right (C : FinCoalgebra R n) (u a x : Fin n → R.Carrier) :
    pairing R u (C.rightAct x a) = pairing R (C.conv a u) x := by
  simp_rw [pair_eq, right_eq, conv_eq, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  congr 1; ext k; rw [Finset.sum_comm]
  congr 1; ext i; congr 1; ext j; ring

theorem pair_sep (x y : Fin n → R.Carrier)
    (h : ∀ u, pairing R u x = pairing R u y) : x = y := by
  funext k
  specialize h (fun i => if i = k then 1 else 0)
  simpa [pair_eq, ite_mul] using h

theorem criterion (C : FinCoalgebra R n) :
    ((∀ α β, C.conv α β = pwMul R α β) ∧ C.convUnit = pwOne R n) ↔
      ((∀ k i j, C.comul k i j = if i = k ∧ j = k then R.one else R.zero) ∧
        (∀ k, C.counit k = R.one)) := by
  constructor
  · rintro ⟨h, hu⟩
    refine ⟨?_, fun k => congrFun hu k⟩
    intro k i j
    have hh := congrFun (h (fun a => if a = i then 1 else 0) (fun b => if b = j then 1 else 0)) k
    change _ = (if i = k ∧ j = k then (1 : R.Carrier) else 0)
    rw [conv_eq] at hh
    simp only [pwMul, mul_eq, mul_ite, ite_mul, mul_one, one_mul, mul_zero, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, if_true] at hh
    rw [hh]
    simp only [show (i = k) ↔ (k = i) from eq_comm, show (j = k) ↔ (k = j) from eq_comm]
    by_cases hi : k = i <;> by_cases hj : k = j <;> simp [hi, hj]
  · rintro ⟨h, hu⟩
    refine ⟨?_, funext hu⟩
    intro α β
    funext k
    simp only [conv_eq, h, one_eq, zero_eq, ite_mul, one_mul, zero_mul, pwMul, mul_eq]
    change (∑ i, ∑ j, if i = k ∧ j = k then α i * β j else (0 : R.Carrier)) = α k * β k
    simp [ite_and]

end OMA.P_mo_486855

open OMA.P_mo_486855

theorem OMA.solution : type_of% @OMA.S_mo_486855.main := by
  refine ⟨fun R n C α β γ => ⟨conv_assoc C α β γ, conv_l C α, conv_r C α⟩, ?_, ?_, ?_, (fun R n C => criterion C), ?_, ?_, ?_, ?_⟩
  · intro R n C α β x
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · apply pair_sep; intro u; simp_rw [pair_left, conv_assoc]
    · apply pair_sep; intro u; simp_rw [pair_left, conv_r]
    · apply pair_sep; intro u; simp_rw [pair_right, conv_assoc]
    · apply pair_sep; intro u; simp_rw [pair_right, conv_l]
    · apply pair_sep; intro u; simp only [pair_left, pair_right, conv_assoc]
    · change pairing R C.convUnit (C.leftAct α x) = _
      rw [pair_left, conv_l]
    · change pairing R C.convUnit (C.rightAct x α) = _
      rw [pair_right, conv_r]
  · intro R n C A D h m hm a b
    apply h
    funext k
    rw [hm, D.mul_dual]
  · intro R n C A e hm ho α β
    constructor <;> apply e.injective <;> funext k
    · simp [hm]
    · simp [ho]
  · apply (criterion groupLikeCoalg).2
    exact ⟨fun _ _ _ => rfl, fun _ => rfl⟩
  · let A : AssocUnitalAlg := ⟨Bool, (· && ·), true, by decide, by decide, by decide⟩
    let B : AssocUnitalAlg := ⟨Bool, (· || ·), false, by decide, by decide, by decide⟩
    let D : KroneckerDuality A trivialRank1Coalg := ⟨fun _ _ => (1 : Int), by intro a b k; fin_cases k; rfl, by intro k; rfl⟩
    let E : KroneckerDuality B trivialRank1Coalg := ⟨fun _ _ => (1 : Int), by intro a b k; fin_cases k; rfl, by intro k; rfl⟩
    exact ⟨A, B, rfl, D, E, fun _ => rfl, true, false, by change false ≠ true; decide⟩
  · refine ⟨fun i => if i.val = 1 then (1 : Int) else 0, ?_⟩
    intro h
    have hh := congrFun h (1 : Fin 2)
    change (0 : Int) = 1 at hh
    omega
  · refine ⟨fun i => if i.val = 1 then (1 : Int) else 0, fun i => if i.val = 2 then (1 : Int) else 0, ?_, ?_⟩
    · intro h
      have hh := congrFun h (0 : Fin 4)
      change (1 : Int) = 0 at hh
      omega
    · funext i
      exact intRing.mul_comm _ _
