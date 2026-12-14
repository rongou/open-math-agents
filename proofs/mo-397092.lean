import OMAStatements.S_mo_397092
import Mathlib
-- Credit: @pankajarm

namespace OMA.P_mo_397092

open OMA.S_mo_397092

theorem eval_hom {L : Signature} {A B : Alg L} (f : AlgHom A B) {n : ℕ} (env : Fin n → A.carrier)
    (t : Term L n) : evalTerm B (fun i => f.toFun (env i)) t = f.toFun (evalTerm A env t) := by
  induction t with
  | var i => rfl
  | app op args ih =>
    simp only [evalTerm]
    rw [f.map_op]
    congr 1
    funext i
    exact ih i

theorem eval_prod {L : Signature} (I : Type) (F : I → Alg L) {n : ℕ}
    (env : Fin n → (AlgProd I F).carrier) (t : Term L n) (i : I) :
    evalTerm (AlgProd I F) env t i = evalTerm (F i) (fun j => env j i) t := by
  induction t with
  | var j => rfl
  | app op args ih =>
    simp only [evalTerm]
    show (F i).eval op _ = _
    congr 1
    funext j
    exact ih j

theorem var_H {L : Signature} (E : Type) (eqs : E → Equation L) :
    ClosedH (Variety L E eqs) := by
  intro A B hA ⟨f, hf⟩ e env
  choose g hg using hf
  have h1 := eval_hom f (fun i => g (env i)) (eqs e).lhs
  have h2 := eval_hom f (fun i => g (env i)) (eqs e).rhs
  simp only [hg] at h1 h2
  rw [h1, h2, hA e]

theorem var_S {L : Signature} (E : Type) (eqs : E → Equation L) :
    ClosedS (Variety L E eqs) := by
  intro A B hB ⟨f, hf⟩ e env
  apply hf
  rw [← eval_hom, ← eval_hom]
  exact hB e _

theorem var_P {L : Signature} (E : Type) (eqs : E → Equation L) :
    ClosedP (Variety L E eqs) := by
  intro I F hF e env
  funext i
  rw [eval_prod, eval_prod]
  exact hF i e _

theorem var_HSP {L : Signature} (E : Type) (eqs : E → Equation L) :
    IsHSPClosed (Variety L E eqs) :=
  ⟨var_H E eqs, var_S E eqs, var_P E eqs⟩

theorem spec_hom {L : Signature} {k : ℕ} (S : ImplicitOpSpec L k) {A B : Alg L} (f : AlgHom A B)
    (xs : Fin k → A.carrier) (y : A.carrier) (h : SatisfiesSpec S A xs y) :
    SatisfiesSpec S B (fun i => f.toFun (xs i)) (f.toFun y) := by
  intro i
  have e : extendEnv (fun i => f.toFun (xs i)) (f.toFun y) =
      fun j => f.toFun (extendEnv xs y j) := by
    funext j
    unfold extendEnv
    split_ifs <;> rfl
  rw [e, eval_hom, eval_hom, h i]

theorem near_H {L : Signature} (E : Type) (eqs : E → Equation L) {k : ℕ}
    (S : ImplicitOpSpec L k) : ClosedH (NearSubvariety (Variety L E eqs) S) := by
  intro A B hA ⟨f, hf⟩
  refine ⟨var_H E eqs A B hA.1 ⟨f, hf⟩, ?_⟩
  intro xs
  choose g hg using hf
  obtain ⟨y, hy⟩ := hA.2 (fun i => g (xs i))
  refine ⟨f.toFun y, ?_⟩
  have := spec_hom S f _ y hy
  simp only [hg] at this
  exact this

theorem near_P {L : Signature} (E : Type) (eqs : E → Equation L) {k : ℕ}
    (S : ImplicitOpSpec L k) : ClosedP (NearSubvariety (Variety L E eqs) S) := by
  intro I F hF
  refine ⟨var_P E eqs I F (fun i => (hF i).1), ?_⟩
  intro xs
  choose y hy using fun i => (hF i).2 (fun j => xs j i)
  refine ⟨fun i => y i, ?_⟩
  intro s
  funext i
  have e : (fun j => extendEnv xs (fun i => y i : (AlgProd I F).carrier) j i) =
      extendEnv (fun j => xs j i) (y i) := by
    funext j
    unfold extendEnv
    by_cases hj : j.val < k <;> simp [hj]
  rw [eval_prod, eval_prod, e]
  exact hy i s

theorem part2 (L : Signature) (E : Type) (eqs : E → Equation L) (k : ℕ) (S : ImplicitOpSpec L k)
    (hS : IsFunctionalOn (Variety L E eqs) S) :
      (∀ (A B : Alg (ExpandSig L k)),
        ExpandedVariety (Variety L E eqs) S A →
        ExpandedVariety (Variety L E eqs) S B →
        ∀ (f : AlgHom (reduct A) (reduct B)) (xs : Fin k → A.carrier),
          f.toFun (A.eval none xs) = B.eval none (fun i => f.toFun (xs i))) ∧
      (∀ (A₁ A₂ : Alg (ExpandSig L k)),
        ExpandedVariety (Variety L E eqs) S A₁ →
        ExpandedVariety (Variety L E eqs) S A₂ →
        reduct A₁ = reduct A₂ →
        A₁ = A₂) ∧
      ClosedH (NearSubvariety (Variety L E eqs) S) ∧
      ClosedP (NearSubvariety (Variety L E eqs) S) ∧
      (IsHSPClosed (NearSubvariety (Variety L E eqs) S) ↔
        ClosedS (NearSubvariety (Variety L E eqs) S)) := by
  refine ⟨?_, ?_, near_H E eqs S, near_P E eqs S, ?_⟩
  · intro A B hA hB f xs
    exact hS (reduct B) hB.1 _ _ _ (spec_hom S f xs _ (hA.2 xs)) (hB.2 _)
  · intro A₁ A₂ h1 h2 h
    obtain ⟨C1, e1⟩ := A₁
    obtain ⟨C2, e2⟩ := A₂
    unfold reduct at h
    injection h with hc he
    subst hc
    have he' := eq_of_heq he
    have hsome : ∀ op v, e1 (some op) v = e2 (some op) v := fun op v =>
      congrFun (congrFun he' op) v
    have hr : reduct (⟨C1, e1⟩ : Alg (ExpandSig L k)) = reduct (⟨C1, e2⟩ : Alg (ExpandSig L k)) := by
      unfold reduct; rw [he']
    congr 1
    funext o v
    cases o with
    | none =>
      have s2 := h2.2 v
      unfold reduct at s2
      rw [← he'] at s2
      exact hS _ h1.1 v _ _ (h1.2 v) s2
    | some op => exact hsome op v
  · constructor
    · exact fun h => h.2.1
    · exact fun h => ⟨near_H E eqs S, h, near_P E eqs S⟩

theorem eval_bin {L : Signature} {n : ℕ} (A : Alg L) (env : Fin n → A.carrier) (op : L.Op)
    (h : L.arity op = 2) (t₁ t₂ : Term L n) :
    evalTerm A env (binTerm op h t₁ t₂) =
      A.eval op (fun i => if i.val = 0 then evalTerm A env t₁ else evalTerm A env t₂) := by
  simp only [binTerm, evalTerm]
  congr 1
  funext i
  split_ifs <;> rfl

theorem eval_un {L : Signature} {n : ℕ} (A : Alg L) (env : Fin n → A.carrier) (op : L.Op)
    (h : L.arity op = 1) (t : Term L n) :
    evalTerm A env (unTerm op h t) = A.eval op (fun _ => evalTerm A env t) := rfl

theorem fun_arity0 {L : Signature} {X : Type} (op : L.Op) (h : L.arity op = 0)
    (v w : Fin (L.arity op) → X) : v = w := by
  funext i
  exact absurd i.2 (by omega)

theorem eval_null {L : Signature} {n : ℕ} (A : Alg L) (env : Fin n → A.carrier) (op : L.Op)
    (h : L.arity op = 0) (v : Fin (L.arity op) → A.carrier) :
    evalTerm A env (nullTerm op h) = A.eval op v := by
  simp only [nullTerm, evalTerm]
  congr 1
  exact fun_arity0 op h _ _

/-! Monoids -/

theorem eval_bin_m {n : ℕ} (A : Alg monoidSig) (env : Fin n → A.carrier) (op : MonOp)
    (h : monoidSig.arity op = 2) (t₁ t₂ : Term monoidSig n) :
    evalTerm A env (binTerm (L := monoidSig) op h t₁ t₂) =
      A.eval op (fun i => if i.val = 0 then evalTerm A env t₁ else evalTerm A env t₂) :=
  eval_bin A env op h t₁ t₂

def mone (A : Alg monoidSig) : A.carrier :=
  A.eval MonOp.one (fun i => absurd i.2 (by simp [monoidSig]))

theorem eval_null_m {n : ℕ} (A : Alg monoidSig) (env : Fin n → A.carrier)
    (h : monoidSig.arity MonOp.one = 0) :
    evalTerm A env (nullTerm (L := monoidSig) MonOp.one h) = mone A :=
  eval_null A env _ h _

def mmul (A : Alg monoidSig) (a b : A.carrier) : A.carrier :=
  A.eval MonOp.mul (fun i => if i.val = 0 then a else b)

theorem monoid_functional : IsFunctionalOn monoidVariety groupSpec := by
  intro A hA xs y₁ y₂ h1 h2
  have assoc : ∀ a b c, mmul A (mmul A a b) c = mmul A a (mmul A b c) := by
    intro a b c
    have := hA ⟨0, by omega⟩ (fun i => if i.val = 0 then a else if i.val = 1 then b else c)
    simp only [monoidEqs] at this
    repeat erw [eval_bin_m] at this
    simpa [evalTerm, mmul] using this
  have lone : ∀ a, mmul A (mone A) a = a := by
    intro a
    have := hA ⟨1, by omega⟩ (fun _ => a)
    simp only [monoidEqs] at this
    erw [eval_bin_m, eval_null_m] at this
    simpa [evalTerm, mmul] using this
  have rone : ∀ a, mmul A a (mone A) = a := by
    intro a
    have := hA ⟨2, by omega⟩ (fun _ => a)
    simp only [monoidEqs] at this
    erw [eval_bin_m, eval_null_m] at this
    simpa [evalTerm, mmul] using this
  have a1 := h1 ⟨1, by omega⟩
  have a2 := h2 ⟨0, by omega⟩
  simp only [groupSpec] at a1 a2
  erw [eval_bin_m, eval_null_m] at a1 a2
  have a1' : mmul A y₁ (xs 0) = mone A := by simpa [mmul, evalTerm, extendEnv] using a1
  have a2' : mmul A (xs 0) y₂ = mone A := by simpa [mmul, evalTerm, extendEnv] using a2
  calc y₁ = mmul A y₁ (mone A) := (rone y₁).symm
    _ = mmul A y₁ (mmul A (xs 0) y₂) := by rw [a2']
    _ = mmul A (mmul A y₁ (xs 0)) y₂ := (assoc _ _ _).symm
    _ = y₂ := by rw [a1', lone]

def intMon : Alg monoidSig where
  carrier := ℤ
  eval op := match op with
    | .mul => fun v => v ⟨0, by decide⟩ + v ⟨1, by decide⟩
    | .one => fun _ => 0

def natMon : Alg monoidSig where
  carrier := ℕ
  eval op := match op with
    | .mul => fun v => v ⟨0, by decide⟩ + v ⟨1, by decide⟩
    | .one => fun _ => 0

def natToInt : AlgHom natMon intMon where
  toFun := fun (n : ℕ) => ((n : ℕ) : ℤ)
  map_op op v := by
    cases op with
    | mul =>
      show (((@id ℕ (v ⟨0, by decide⟩)) + (@id ℕ (v ⟨1, by decide⟩)) : ℕ) : ℤ) =
        ((@id ℕ (v ⟨0, by decide⟩) : ℕ) : ℤ) + ((@id ℕ (v ⟨1, by decide⟩) : ℕ) : ℤ)
      push_cast; rfl
    | one => rfl

theorem intMon_near : NearSubvariety monoidVariety groupSpec intMon := by
  refine ⟨?_, ?_⟩
  · intro e env
    fin_cases e
    · simp only [monoidEqs]
      repeat erw [eval_bin_m]
      simp [evalTerm, intMon]
      exact Int.add_assoc _ _ _
    · simp only [monoidEqs]
      erw [eval_bin_m, eval_null_m]
      simp [evalTerm, intMon, mone]
      exact Int.zero_add _
    · simp only [monoidEqs]
      erw [eval_bin_m, eval_null_m]
      simp [evalTerm, intMon, mone]
      exact Int.add_zero _
  · intro xs
    refine ⟨-(@id ℤ (xs 0)), ?_⟩
    show ∀ i : Fin 2, _
    intro i
    fin_cases i
    · simp only [groupSpec]
      erw [eval_bin_m, eval_null_m]
      simp [evalTerm, intMon, mone, extendEnv]
      exact Int.add_right_neg _
    · simp only [groupSpec]
      erw [eval_bin_m, eval_null_m]
      simp [evalTerm, intMon, mone, extendEnv]
      exact Int.add_left_neg _

theorem monoid_not_S : ¬ ClosedS (NearSubvariety monoidVariety groupSpec) := by
  intro h
  have := (h natMon intMon intMon_near ⟨natToInt, fun a b hab => by
    have h2 : ((@id ℕ a : ℕ) : ℤ) = ((@id ℕ b : ℕ) : ℤ) := hab
    exact_mod_cast h2⟩).2 (fun _ => (1 : ℕ))
  obtain ⟨y, hy⟩ := this
  have a := hy ⟨0, by omega⟩
  simp only [groupSpec] at a
  erw [eval_bin_m, eval_null_m] at a
  simp [evalTerm, natMon, mone, extendEnv] at a
  have a2 : (1 : ℕ) + @id ℕ y = 0 := a
  omega

/-! Commutative rings -/

theorem eval_bin_r {n : ℕ} (A : Alg commRingSig) (env : Fin n → A.carrier) (op : RingOp)
    (h : commRingSig.arity op = 2) (t₁ t₂ : Term commRingSig n) :
    evalTerm A env (binTerm (L := commRingSig) op h t₁ t₂) =
      A.eval op (fun i => if i.val = 0 then evalTerm A env t₁ else evalTerm A env t₂) :=
  eval_bin A env op h t₁ t₂

def rmul (A : Alg commRingSig) (a b : A.carrier) : A.carrier :=
  A.eval RingOp.mul (fun i => if i.val = 0 then a else b)

theorem ring_functional : IsFunctionalOn commRingVariety vnrSpec := by
  intro A hA xs y₁ y₂ h1 h2
  have assoc : ∀ a b c, rmul A (rmul A a b) c = rmul A a (rmul A b c) := by
    intro a b c
    have := hA ⟨4, by omega⟩ (fun i => if i.val = 0 then a else if i.val = 1 then b else c)
    simp only [commRingEqs] at this
    repeat erw [eval_bin_r] at this
    simpa [evalTerm, rmul] using this
  have comm : ∀ a b, rmul A a b = rmul A b a := by
    intro a b
    have := hA ⟨5, by omega⟩ (fun i => if i.val = 0 then a else b)
    simp only [commRingEqs] at this
    repeat erw [eval_bin_r] at this
    simpa [evalTerm, rmul] using this
  let _ : CommSemigroup A.carrier :=
    { mul := rmul A, mul_assoc := assoc, mul_comm := comm }
  have spec : ∀ y, SatisfiesSpec vnrSpec A xs y → xs 0 * xs 0 * y = xs 0 ∧ y * y * xs 0 = y := by
    intro y hy
    have a0 := hy ⟨0, by omega⟩
    have a1 := hy ⟨1, by omega⟩
    simp only [vnrSpec] at a0 a1
    repeat erw [eval_bin_r] at a0
    repeat erw [eval_bin_r] at a1
    constructor
    · change rmul A (rmul A (xs 0) (xs 0)) y = xs 0
      simpa [rmul, evalTerm, extendEnv] using a0
    · change rmul A (rmul A y y) (xs 0) = y
      simpa [rmul, evalTerm, extendEnv] using a1
  obtain ⟨p1, q1⟩ := spec y₁ h1
  obtain ⟨p2, q2⟩ := spec y₂ h2
  set x := xs 0
  have k1 : y₁ = y₁ * x * y₂ := by
    calc y₁ = y₁ * y₁ * x := q1.symm
      _ = y₁ * y₁ * (x * x * y₂) := by rw [p2]
      _ = (y₁ * y₁ * x) * x * y₂ := by simp only [mul_assoc]
      _ = y₁ * x * y₂ := by rw [q1]
  have k2 : y₂ = y₂ * x * y₁ := by
    calc y₂ = y₂ * y₂ * x := q2.symm
      _ = y₂ * y₂ * (x * x * y₁) := by rw [p1]
      _ = (y₂ * y₂ * x) * x * y₁ := by simp only [mul_assoc]
      _ = y₂ * x * y₁ := by rw [q2]
  calc y₁ = y₁ * x * y₂ := k1
    _ = y₂ * x * y₁ := by rw [mul_comm (y₁ * x) y₂, mul_comm y₁ x, ← mul_assoc]
    _ = y₂ := k2.symm

abbrev ratRing : Alg commRingSig where
  carrier := ℚ
  eval op := match op with
    | .add => fun v => v ⟨0, by decide⟩ + v ⟨1, by decide⟩
    | .zero => fun _ => 0
    | .neg => fun v => - v ⟨0, by decide⟩
    | .mul => fun v => v ⟨0, by decide⟩ * v ⟨1, by decide⟩
    | .one => fun _ => 1

abbrev intRing : Alg commRingSig where
  carrier := ℤ
  eval op := match op with
    | .add => fun v => v ⟨0, by decide⟩ + v ⟨1, by decide⟩
    | .zero => fun _ => 0
    | .neg => fun v => - v ⟨0, by decide⟩
    | .mul => fun v => v ⟨0, by decide⟩ * v ⟨1, by decide⟩
    | .one => fun _ => 1

def intToRat : AlgHom intRing ratRing where
  toFun := fun (n : ℤ) => ((n : ℤ) : ℚ)
  map_op op v := by
    cases op <;> simp

theorem ratRing_near : NearSubvariety commRingVariety vnrSpec ratRing := by
  refine ⟨?_, ?_⟩
  · intro e env
    fin_cases e <;> simp only [commRingEqs] <;> repeat erw [eval_bin_r]
    all_goals simp [evalTerm, nullTerm, unTerm]
    all_goals ring
  · intro xs
    refine ⟨(xs 0)⁻¹, ?_⟩
    show ∀ i : Fin 2, _
    intro i
    fin_cases i <;> simp only [vnrSpec] <;> repeat erw [eval_bin_r]
    all_goals simp [evalTerm, extendEnv]
    all_goals
      by_cases hx : xs 0 = 0
      · simp [hx]
      · field_simp

theorem ring_not_S : ¬ ClosedS (NearSubvariety commRingVariety vnrSpec) := by
  intro h
  have := (h intRing ratRing ratRing_near ⟨intToRat, fun a b hab => by
    have h2 : ((a : ℤ) : ℚ) = ((b : ℤ) : ℚ) := hab
    exact_mod_cast h2⟩).2 (fun _ => (2 : ℤ))
  obtain ⟨y, hy⟩ := this
  have a := hy ⟨0, by omega⟩
  simp only [vnrSpec] at a
  repeat erw [eval_bin_r] at a
  simp [evalTerm, extendEnv] at a
  omega

/-! Bounded distributive lattices -/

theorem eval_bin_b {n : ℕ} (A : Alg bdlSig) (env : Fin n → A.carrier) (op : BdlOp)
    (h : bdlSig.arity op = 2) (t₁ t₂ : Term bdlSig n) :
    evalTerm A env (binTerm (L := bdlSig) op h t₁ t₂) =
      A.eval op (fun i => if i.val = 0 then evalTerm A env t₁ else evalTerm A env t₂) :=
  eval_bin A env op h t₁ t₂

def bmeet (A : Alg bdlSig) (a b : A.carrier) : A.carrier :=
  A.eval BdlOp.meet (fun i => if i.val = 0 then a else b)

def bjoin (A : Alg bdlSig) (a b : A.carrier) : A.carrier :=
  A.eval BdlOp.join (fun i => if i.val = 0 then a else b)

def bbot (A : Alg bdlSig) : A.carrier :=
  A.eval BdlOp.bot (fun i => absurd i.2 (by simp [bdlSig]))

def btop (A : Alg bdlSig) : A.carrier :=
  A.eval BdlOp.top (fun i => absurd i.2 (by simp [bdlSig]))

theorem eval_bot_b {n : ℕ} (A : Alg bdlSig) (env : Fin n → A.carrier)
    (h : bdlSig.arity BdlOp.bot = 0) :
    evalTerm A env (nullTerm (L := bdlSig) BdlOp.bot h) = bbot A :=
  eval_null A env _ h _

theorem eval_top_b {n : ℕ} (A : Alg bdlSig) (env : Fin n → A.carrier)
    (h : bdlSig.arity BdlOp.top = 0) :
    evalTerm A env (nullTerm (L := bdlSig) BdlOp.top h) = btop A :=
  eval_null A env _ h _

theorem bool_functional : IsFunctionalOn bdlVariety boolSpec := by
  intro A hA xs y₁ y₂ h1 h2
  have mcomm : ∀ a b, bmeet A a b = bmeet A b a := by
    intro a b
    have := hA ⟨1, by omega⟩ (fun i => if i.val = 0 then a else b)
    simp only [bdlEqs] at this
    repeat erw [eval_bin_b] at this
    simpa [evalTerm, bmeet] using this
  have jcomm : ∀ a b, bjoin A a b = bjoin A b a := by
    intro a b
    have := hA ⟨4, by omega⟩ (fun i => if i.val = 0 then a else b)
    simp only [bdlEqs] at this
    repeat erw [eval_bin_b] at this
    simpa [evalTerm, bjoin] using this
  have distr : ∀ a b c, bmeet A a (bjoin A b c) = bjoin A (bmeet A a b) (bmeet A a c) := by
    intro a b c
    have := hA ⟨8, by omega⟩ (fun i => if i.val = 0 then a else if i.val = 1 then b else c)
    simp only [bdlEqs] at this
    repeat erw [eval_bin_b] at this
    simpa [evalTerm, bmeet, bjoin] using this
  have mtop : ∀ a, bmeet A a (btop A) = a := by
    intro a
    have := hA ⟨9, by omega⟩ (fun _ => a)
    simp only [bdlEqs] at this
    erw [eval_bin_b, eval_top_b] at this
    simpa [evalTerm, bmeet] using this
  have jbot : ∀ a, bjoin A a (bbot A) = a := by
    intro a
    have := hA ⟨10, by omega⟩ (fun _ => a)
    simp only [bdlEqs] at this
    erw [eval_bin_b, eval_bot_b] at this
    simpa [evalTerm, bjoin] using this
  have spec : ∀ y, SatisfiesSpec boolSpec A xs y →
      bmeet A (xs 0) y = bbot A ∧ bjoin A (xs 0) y = btop A := by
    intro y hy
    have a0 := hy ⟨0, by omega⟩
    have a1 := hy ⟨1, by omega⟩
    simp only [boolSpec] at a0 a1
    erw [eval_bin_b, eval_bot_b] at a0
    erw [eval_bin_b, eval_top_b] at a1
    constructor
    · simpa [bmeet, evalTerm, extendEnv] using a0
    · simpa [bjoin, evalTerm, extendEnv] using a1
  obtain ⟨p1, q1⟩ := spec y₁ h1
  obtain ⟨p2, q2⟩ := spec y₂ h2
  have key : ∀ u v, bmeet A (xs 0) u = bbot A → bjoin A (xs 0) v = btop A →
      u = bmeet A u v := by
    intro u v hu hv
    calc u = bmeet A u (btop A) := (mtop u).symm
      _ = bmeet A u (bjoin A (xs 0) v) := by rw [hv]
      _ = bjoin A (bmeet A u (xs 0)) (bmeet A u v) := distr _ _ _
      _ = bjoin A (bbot A) (bmeet A u v) := by rw [mcomm u (xs 0), hu]
      _ = bmeet A u v := by rw [jcomm, jbot]
  calc y₁ = bmeet A y₁ y₂ := key y₁ y₂ p1 q2
    _ = bmeet A y₂ y₁ := mcomm _ _
    _ = y₂ := (key y₂ y₁ p2 q1).symm

abbrev boolAlg : Alg bdlSig where
  carrier := Bool × Bool
  eval op := match op with
    | .meet => fun v => ((v ⟨0, by decide⟩).1 && (v ⟨1, by decide⟩).1,
        (v ⟨0, by decide⟩).2 && (v ⟨1, by decide⟩).2)
    | .join => fun v => ((v ⟨0, by decide⟩).1 || (v ⟨1, by decide⟩).1,
        (v ⟨0, by decide⟩).2 || (v ⟨1, by decide⟩).2)
    | .bot => fun _ => (false, false)
    | .top => fun _ => (true, true)

abbrev chainAlg : Alg bdlSig where
  carrier := Fin 3
  eval op := match op with
    | .meet => fun v => min (v ⟨0, by decide⟩) (v ⟨1, by decide⟩)
    | .join => fun v => max (v ⟨0, by decide⟩) (v ⟨1, by decide⟩)
    | .bot => fun _ => 0
    | .top => fun _ => 2

def chainEmb (a : Fin 3) : Bool × Bool := (decide (1 ≤ a.val), decide (2 ≤ a.val))

def chainToBool : AlgHom chainAlg boolAlg where
  toFun := chainEmb
  map_op op v := by
    cases op with
    | meet =>
      show chainEmb (min (v ⟨0, by decide⟩) (v ⟨1, by decide⟩)) =
        ((chainEmb (v ⟨0, by decide⟩)).1 && (chainEmb (v ⟨1, by decide⟩)).1,
          (chainEmb (v ⟨0, by decide⟩)).2 && (chainEmb (v ⟨1, by decide⟩)).2)
      generalize v ⟨0, by decide⟩ = a
      generalize v ⟨1, by decide⟩ = b
      revert a b
      decide
    | join =>
      show chainEmb (max (v ⟨0, by decide⟩) (v ⟨1, by decide⟩)) =
        ((chainEmb (v ⟨0, by decide⟩)).1 || (chainEmb (v ⟨1, by decide⟩)).1,
          (chainEmb (v ⟨0, by decide⟩)).2 || (chainEmb (v ⟨1, by decide⟩)).2)
      generalize v ⟨0, by decide⟩ = a
      generalize v ⟨1, by decide⟩ = b
      revert a b
      decide
    | bot => rfl
    | top => rfl

theorem boolAlg_near : NearSubvariety bdlVariety boolSpec boolAlg := by
  refine ⟨?_, ?_⟩
  · intro e env
    fin_cases e <;> simp only [bdlEqs] <;> repeat erw [eval_bin_b]
    all_goals simp [evalTerm, nullTerm]
    all_goals simp [Prod.ext_iff, Bool.and_assoc, Bool.or_assoc, Bool.and_or_distrib_left,
      Bool.and_comm, Bool.or_comm, Bool.and_left_comm, Bool.or_left_comm]
    all_goals tauto
  · intro xs
    refine ⟨(!(xs 0).1, !(xs 0).2), ?_⟩
    show ∀ i : Fin 2, _
    intro i
    fin_cases i <;> simp only [boolSpec] <;> repeat erw [eval_bin_b]
    all_goals simp [evalTerm, extendEnv, nullTerm]

theorem bool_not_S : ¬ ClosedS (NearSubvariety bdlVariety boolSpec) := by
  intro h
  have := (h chainAlg boolAlg boolAlg_near ⟨chainToBool, by
    intro a b hab
    revert a b
    show ∀ a b : Fin 3, chainEmb a = chainEmb b → a = b
    decide⟩).2 (fun _ => (1 : Fin 3))
  obtain ⟨y, hy⟩ := this
  have a0 := hy ⟨0, by omega⟩
  have a1 := hy ⟨1, by omega⟩
  simp only [boolSpec] at a0 a1
  repeat erw [eval_bin_b] at a0
  repeat erw [eval_bin_b] at a1
  simp [evalTerm, extendEnv, nullTerm] at a0 a1
  clear hy
  revert a0 a1
  revert y
  decide

end OMA.P_mo_397092

theorem OMA.solution : type_of% @OMA.S_mo_397092.main :=
  ⟨fun _ E eqs => OMA.P_mo_397092.var_HSP E eqs,
    fun L E eqs k S hS => OMA.P_mo_397092.part2 L E eqs k S hS,
    ⟨OMA.P_mo_397092.monoid_functional, OMA.P_mo_397092.monoid_not_S⟩,
    ⟨OMA.P_mo_397092.ring_functional, OMA.P_mo_397092.ring_not_S⟩,
    ⟨OMA.P_mo_397092.bool_functional, OMA.P_mo_397092.bool_not_S⟩⟩
