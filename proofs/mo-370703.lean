import OMAStatements.S_mo_370703

/- Crux: For every k : ℕ, x : ℤ, and t : Tuple,
   (doubleGate ^ k) (cons x (cons 0 (cons 0 (cons 0 t)))) =
     cons ((2 : ℤ) ^ k * x) (cons 0 (cons 0 (cons 0 t))).
   Each doubling restores all three scratch registers and preserves the tail. -/

namespace MO370703

open OMA.S_mo_370703

private def cons (a : ℤ) (t : Tuple) : Tuple
  | 0 => a
  | n + 1 => t n

private def tail (v : Tuple) : Tuple := fun n => v (n + 1)

private theorem cons_eta (v : Tuple) : cons (v 0) (tail v) = v := by
  funext n
  cases n <;> rfl

private theorem succ_cons (a : ℤ) (t : Tuple) :
    succ (cons a t) = cons (a + 1) t := by
  change Function.update (cons a t) 0 (a + 1) = _
  funext n
  cases n <;> simp [cons]

private theorem succ_inv_cons (a : ℤ) (t : Tuple) :
    succ⁻¹ (cons a t) = cons (a - 1) t := by
  change Function.update (cons a t) 0 (a - 1) = _
  funext n
  cases n <;> simp [cons]

private theorem expo_cons (f : Equiv.Perm Tuple) (a : ℤ) (t : Tuple) :
    expo f (cons a t) = cons a ((f ^ a) t) := by
  funext n
  cases n <;> rfl

private theorem expo_inv_cons (f : Equiv.Perm Tuple) (a : ℤ) (t : Tuple) :
    (expo f)⁻¹ (cons a t) = cons a ((f ^ (-a)) t) := by
  funext n
  cases n <;> rfl

private theorem power_translation {α : Type*} (f : Equiv.Perm α)
    (state : ℤ → α) (c : ℤ) (step : ∀ a, f (state a) = state (a + c))
    (k : ℤ) : ∀ a, (f ^ k) (state a) = state (a + k * c) := by
  have backward (a : ℤ) : f⁻¹ (state a) = state (a - c) := by
    apply f.injective
    rw [Equiv.Perm.inv_def, Equiv.apply_symm_apply, step, sub_add_cancel]
  induction k using Int.induction_on with
  | zero =>
      intro a
      simp
  | succ k ih =>
      intro a
      rw [zpow_add_one, Equiv.Perm.mul_apply, step, ih]
      congr 1
      ring
  | pred k ih =>
      intro a
      rw [zpow_sub_one, Equiv.Perm.mul_apply, backward, ih]
      congr 1
      ring

private theorem succ_power_cons (k a : ℤ) (t : Tuple) :
    (succ ^ k) (cons a t) = cons (a + k) t := by
  simpa only [mul_one] using
    power_translation succ (fun b => cons b t) 1 (fun b => succ_cons b t) k a

-- Shift a gate by one register. The two powers on the tail have exponents
-- whose sum is one, regardless of the value in the first register.
private def onTail (f : Equiv.Perm Tuple) : Equiv.Perm Tuple :=
  expo f * succ * (expo f)⁻¹ * succ⁻¹

private theorem onTail_inR {f : Equiv.Perm Tuple} (hf : InR f) : InR (onTail f) :=
  ((hf.expo.mul InR.succ).mul (hf.expo.inv)).mul InR.succ.inv

private theorem onTail_apply (f : Equiv.Perm Tuple) (a : ℤ) (t : Tuple) :
    onTail f (cons a t) = cons a (f t) := by
  simp only [onTail, Equiv.Perm.mul_apply, succ_inv_cons, expo_inv_cons, succ_cons,
    sub_add_cancel, expo_cons]
  rw [← Equiv.Perm.mul_apply, ← zpow_add]
  have h : a + -(a - 1) = 1 := by omega
  rw [h, zpow_one]

private def exchange (i j : ℕ) (f : Equiv.Perm Tuple) : Equiv.Perm Tuple :=
  reorder (Equiv.swap i j) * f * (reorder (Equiv.swap i j))⁻¹

private theorem exchange_inR (i j : ℕ) {f : Equiv.Perm Tuple} (hf : InR f) :
    InR (exchange i j f) := by
  apply InR.perm (Equiv.swap i j) _ hf
  have hs : ({i, j} : Set ℕ).Finite := Set.finite_insert.mpr (Set.finite_singleton j)
  refine hs.subset ?_
  intro n hn
  change Equiv.swap i j n ≠ n at hn
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
  by_contra! h
  exact hn (Equiv.swap_apply_of_ne_of_ne h.1 h.2)

private theorem reorder_apply (σ : Equiv.Perm ℕ) (v : Tuple) (n : ℕ) :
    reorder σ v n = v (σ.symm n) := rfl

private theorem reorder_inv_apply (σ : Equiv.Perm ℕ) (v : Tuple) :
    (reorder σ)⁻¹ v = fun n => v (σ n) := rfl

private theorem exchange_apply (i j : ℕ) (f : Equiv.Perm Tuple) (v : Tuple) :
    exchange i j f v = fun n => f (fun k => v (Equiv.swap i j k)) (Equiv.swap i j n) := by
  funext n
  simp only [exchange, Equiv.Perm.mul_apply, reorder_apply, reorder_inv_apply,
    Equiv.symm_swap]

private theorem swap01_cons (a b : ℤ) (t : Tuple) :
    (fun n => cons a (cons b t) (Equiv.swap 0 1 n)) = cons b (cons a t) := by
  funext n
  rcases n with _ | _ | n
  · rw [Equiv.swap_apply_left]
    rfl
  · rw [Equiv.swap_apply_right]
    rfl
  · rw [Equiv.swap_apply_of_ne_of_ne (by omega) (by omega)]
    rfl

private def addRight : Equiv.Perm Tuple := expo succ
private def addLeft : Equiv.Perm Tuple := exchange 0 1 addRight

private theorem addRight_inR : InR addRight := InR.succ.expo
private theorem addLeft_inR : InR addLeft := exchange_inR 0 1 addRight_inR

private theorem addRight_apply (a b : ℤ) (t : Tuple) :
    addRight (cons a (cons b t)) = cons a (cons (b + a) t) := by
  rw [addRight, expo_cons, succ_power_cons]

private theorem addRight_inv_apply (a b : ℤ) (t : Tuple) :
    addRight⁻¹ (cons a (cons b t)) = cons a (cons (b - a) t) := by
  rw [addRight, expo_inv_cons, succ_power_cons, sub_eq_add_neg]

private theorem addRight_power_cons (k a b : ℤ) (t : Tuple) :
    (addRight ^ k) (cons a (cons b t)) = cons a (cons (b + k * a) t) :=
  power_translation addRight (fun d => cons a (cons d t)) a
    (fun d => addRight_apply a d t) k b

private theorem addLeft_apply (a b : ℤ) (t : Tuple) :
    addLeft (cons a (cons b t)) = cons (a + b) (cons b t) := by
  rw [addLeft, exchange_apply, swap01_cons, addRight_apply, swap01_cons]

private def rotate : Equiv.Perm Tuple := addLeft * addRight⁻¹ * addLeft

private theorem rotate_inR : InR rotate :=
  (addLeft_inR.mul addRight_inR.inv).mul addLeft_inR

private theorem rotate_apply (a b : ℤ) (t : Tuple) :
    rotate (cons a (cons b t)) = cons b (cons (-a) t) := by
  simp only [rotate, Equiv.Perm.mul_apply, addLeft_apply, addRight_inv_apply]
  have h : b - (a + b) = -a := by omega
  rw [h]
  have h' : a + b + -a = b := by omega
  rw [h']

private def flip : Equiv.Perm Tuple := succ * (rotate ^ (2 : ℕ))

private theorem flip_inR : InR flip := by
  rw [flip, pow_two]
  exact InR.succ.mul (rotate_inR.mul rotate_inR)

private theorem flip_apply (b s : ℤ) (t : Tuple) :
    flip (cons b (cons s t)) = cons (1 - b) (cons (-s) t) := by
  simp only [flip, pow_two, Equiv.Perm.mul_apply, rotate_apply, succ_cons]
  have h : -b + 1 = 1 - b := by omega
  rw [h]

private theorem flip_sq : flip ^ (2 : ℕ) = 1 := by
  apply Equiv.ext
  intro v
  rw [← cons_eta v, ← cons_eta (tail v)]
  simp only [pow_two, Equiv.Perm.mul_apply, Equiv.Perm.one_apply, flip_apply, neg_neg]
  have h : 1 - (1 - v 0) = v 0 := by omega
  rw [h]

-- Two steps increment the accumulator and restore both other registers.
private def halfStep : Equiv.Perm Tuple := onTail flip * addLeft

private theorem halfStep_inR : InR halfStep := (onTail_inR flip_inR).mul addLeft_inR

private theorem halfStep_apply (a b s : ℤ) (t : Tuple) :
    halfStep (cons a (cons b (cons s t))) = cons (a + b) (cons (1 - b) (cons (-s) t)) := by
  simp only [halfStep, Equiv.Perm.mul_apply, addLeft_apply, onTail_apply, flip_apply]

private theorem halfStep_sq : halfStep ^ (2 : ℕ) = succ := by
  apply Equiv.ext
  intro v
  rw [← cons_eta v, ← cons_eta (tail v), ← cons_eta (tail (tail v))]
  simp only [pow_two, Equiv.Perm.mul_apply, halfStep_apply, succ_cons, neg_neg]
  have h : 1 - (1 - tail v 0) = tail v 0 := by omega
  have h' : v 0 + tail v 0 + (1 - tail v 0) = v 0 + 1 := by omega
  rw [h, h']

private theorem halfStep_even_power (a b s k : ℤ) (t : Tuple) :
    (halfStep ^ (2 * k)) (cons a (cons b (cons s t))) =
      cons (a + k) (cons b (cons s t)) := by
  have h : halfStep ^ (2 : ℤ) = halfStep ^ (2 : ℕ) := zpow_natCast halfStep 2
  rw [zpow_mul, h, halfStep_sq, succ_power_cons]

-- Compute 2x in the second register, then erase x with the even power
-- of halfStep controlled by that new value.
private def doubleGate : Equiv.Perm Tuple :=
  rotate * exchange 0 1 (expo halfStep)⁻¹ * (addRight ^ (2 : ℤ))

private theorem doubleGate_inR : InR doubleGate := by
  have h : addRight ^ (2 : ℤ) = addRight ^ (2 : ℕ) := zpow_natCast addRight 2
  rw [doubleGate, h, pow_two]
  exact (rotate_inR.mul (exchange_inR 0 1 halfStep_inR.expo.inv)).mul
    (addRight_inR.mul addRight_inR)

private theorem doubleGate_apply (x : ℤ) (t : Tuple) :
    doubleGate (cons x (cons 0 (cons 0 (cons 0 t)))) =
      cons (2 * x) (cons 0 (cons 0 (cons 0 t))) := by
  simp only [doubleGate, Equiv.Perm.mul_apply, addRight_power_cons, zero_add,
    exchange_apply, swap01_cons, expo_inv_cons]
  rw [← mul_neg, halfStep_even_power, add_neg_cancel, swap01_cons, rotate_apply, neg_zero]

private theorem doubleGate_power (k : ℕ) (x : ℤ) (t : Tuple) :
    (doubleGate ^ k) (cons x (cons 0 (cons 0 (cons 0 t)))) =
      cons ((2 : ℤ) ^ k * x) (cons 0 (cons 0 (cons 0 t))) := by
  induction k with
  | zero => simp
  | succ k ih => rw [pow_succ', Equiv.Perm.mul_apply, ih, doubleGate_apply, pow_succ', mul_assoc]

private theorem flip_readout (k : ℕ) (t : Tuple) :
    expo flip (cons ((2 : ℤ) ^ k) (cons 0 (cons 0 t))) =
      cons ((2 : ℤ) ^ k) (cons (if k = 0 then 1 else 0) (cons 0 t)) := by
  rw [expo_cons]
  cases k with
  | zero => simp [flip_apply]
  | succ k =>
      have h : (2 : ℤ) ^ (k + 1) = ↑((2 : ℕ) ^ (k + 1)) := by norm_cast
      rw [h, zpow_natCast, pow_succ' (2 : ℕ) k, pow_mul, flip_sq, one_pow]
      simp

private def squareGate : Equiv.Perm Tuple := addRight⁻¹ * expo addRight * addRight

private theorem squareGate_inR : InR squareGate :=
  (addRight_inR.inv.mul addRight_inR.expo).mul addRight_inR

private theorem squareGate_apply (z n : ℤ) (t : Tuple) :
    squareGate (cons z (cons 0 (cons n t))) = cons z (cons 0 (cons (n + z * z) t)) := by
  simp only [squareGate, Equiv.Perm.mul_apply, addRight_apply, expo_cons,
    addRight_power_cons, addRight_inv_apply, zero_add, sub_self]

private def finish : Equiv.Perm Tuple :=
  onTail (expo flip) * expo doubleGate * onTail succ

private theorem finish_inR : InR finish :=
  ((onTail_inR flip_inR.expo).mul doubleGate_inR.expo).mul (onTail_inR InR.succ)

private theorem finish_apply (n : ℤ) (hn : 0 ≤ n) (t : Tuple) :
    finish (cons n (cons 0 (cons 0 (cons 0 (cons 0 t))))) =
      cons n (cons ((2 : ℤ) ^ n.toNat)
        (cons (if n.toNat = 0 then 1 else 0) (cons 0 (cons 0 t)))) := by
  have h : doubleGate ^ n = doubleGate ^ n.toNat := calc
    doubleGate ^ n = doubleGate ^ (n.toNat : ℤ) := by rw [Int.toNat_of_nonneg hn]
    _ = _ := zpow_natCast doubleGate _
  simp only [finish, Equiv.Perm.mul_apply, onTail_apply, succ_cons, zero_add,
    expo_cons doubleGate, h, doubleGate_power, mul_one, flip_readout]

def program : Equiv.Perm Tuple := onTail (onTail finish) * squareGate

theorem program_inR : InR program :=
  (onTail_inR (onTail_inR finish_inR)).mul squareGate_inR

private theorem program_apply (z : ℤ) (t : Tuple) :
    program (cons z (cons 0 (cons 0 (cons 0 (cons 0 (cons 0 (cons 0 t))))))) =
      cons z (cons 0 (cons (z * z) (cons ((2 : ℤ) ^ (z * z).toNat)
        (cons (if z = 0 then 1 else 0) (cons 0 (cons 0 t)))))) := by
  have hn : 0 ≤ z * z := mul_self_nonneg z
  have hz : (z * z).toNat = 0 ↔ z = 0 := by
    rw [Int.toNat_eq_zero]
    constructor
    · intro h
      exact (mul_eq_zero.mp (le_antisymm h hn)).elim id id
    · rintro rfl
      simp
  simp only [program, Equiv.Perm.mul_apply, squareGate_apply, zero_add, onTail_apply,
    finish_apply _ hn, hz]

private def zeros : Tuple := fun _ => 0

private theorem zeros_cons : cons 0 zeros = zeros := by
  funext n
  cases n <;> rfl

private theorem zeroInput_cons (z : ℤ) : zeroInput z = cons z zeros := by
  funext n
  cases n <;> simp [zeroInput, cons, zeros]

private theorem swap14_input (z : ℤ) :
    (fun n => zeroInput z (Equiv.swap 1 4 n)) = zeroInput z := by
  have h0 : Equiv.swap (1 : ℕ) 4 0 = 0 := by decide
  funext n
  by_cases hn : n = 0
  · subst n
    rw [h0]
  · have hn' : Equiv.swap (1 : ℕ) 4 n ≠ 0 := fun h =>
      hn ((Equiv.swap 1 4).injective (h.trans h0.symm))
    simp [zeroInput, hn, hn']

def result : Equiv.Perm Tuple := exchange 1 4 program

theorem result_inR : InR result := exchange_inR 1 4 program_inR

theorem result_apply (z : ℤ) :
    result (zeroInput z) 0 = z ∧ result (zeroInput z) 1 = if z = 0 then 1 else 0 := by
  have h := program_apply z zeros
  simp only [zeros_cons, ← zeroInput_cons z] at h
  rw [result, exchange_apply, swap14_input, h]
  constructor
  · rfl
  · rfl

end MO370703

theorem OMA.solution : type_of% @OMA.S_mo_370703.main :=
  ⟨MO370703.result, MO370703.result_inR, MO370703.result_apply⟩
