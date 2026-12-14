import OMAStatements.S_mo_474196
import Mathlib

open OMA.S_mo_474196 (Ty TTerm denoteT ElemTerm evalElem boundedRec tower elemDoubleExp
  part1_efa_vs_systemT part2_witnesses)

namespace Pf474196

abbrev N : Ty := Ty.nat

def I {a : Ty} : TTerm (.arr a a) :=
  .app (.app (@TTerm.sComb a (.arr a a) a) (@TTerm.kComb a (.arr a a))) (@TTerm.kComb a a)

def B {a b c : Ty} (f : TTerm (.arr b c)) (g : TTerm (.arr a b)) : TTerm (.arr a c) :=
  .app (.app TTerm.sComb (.app TTerm.kComb f)) g

def S2 {a b c d : Ty} (h : TTerm (.arr b (.arr c d))) (f : TTerm (.arr a b))
    (g : TTerm (.arr a c)) : TTerm (.arr a d) :=
  .app (.app TTerm.sComb (B h f)) g

def one : TTerm N := .app TTerm.succ TTerm.zero

def addT : TTerm (.arr N (.arr N N)) :=
  .app (.app TTerm.sComb TTerm.natRec) (.app TTerm.kComb (.app TTerm.kComb TTerm.succ))

def mulT : TTerm (.arr N (.arr N N)) :=
  B (.app TTerm.natRec TTerm.zero) (B (@TTerm.kComb (.arr N N) N) addT)

def predT : TTerm (.arr N N) := .app (.app TTerm.natRec TTerm.zero) (@TTerm.kComb N N)

def subT : TTerm (.arr N (.arr N N)) :=
  .app (.app TTerm.sComb TTerm.natRec) (.app TTerm.kComb (.app TTerm.kComb predT))

def minT : TTerm (.arr N (.arr N N)) :=
  .app (.app TTerm.sComb (.app (.app TTerm.sComb (.app TTerm.kComb (@TTerm.sComb N N N)))
    (B (@TTerm.kComb (.arr N N) N) subT))) subT

def pow2T : TTerm (.arr N N) :=
  .app (.app TTerm.natRec one) (.app (@TTerm.kComb (.arr N N) N) (.app (.app TTerm.sComb addT) I))

section D
variable {a b c : Ty}
@[simp] theorem d_app (f : TTerm (.arr a b)) (x : TTerm a) :
    denoteT (.app f x) = denoteT f (denoteT x) := by simp [denoteT]
@[simp] theorem d_k : denoteT (@TTerm.kComb a b) = fun x _ => x := by simp [denoteT]
@[simp] theorem d_s : denoteT (@TTerm.sComb a b c) = fun f g x => f x (g x) := by simp [denoteT]
@[simp] theorem d_zero : denoteT TTerm.zero = (0 : Nat) := by simp [denoteT]
@[simp] theorem d_succ : denoteT TTerm.succ = Nat.succ := by simp [denoteT]
@[simp] theorem d_rec : denoteT (@TTerm.natRec a) =
    fun z s n => Nat.rec (motive := fun _ => OMA.S_mo_474196.denoteTy a) z (fun m acc => s m acc) n := by
  simp [denoteT]
end D

@[simp] theorem d_recN : denoteT (@TTerm.natRec Ty.nat) =
    fun (z : Nat) (s : Nat → Nat → Nat) (n : Nat) => Nat.rec (motive := fun _ => Nat) z (fun m acc => s m acc) n := d_rec

theorem recS {α : Type} (z : α) (s : Nat → α → α) (n : Nat) :
    (Nat.rec (motive := fun _ => α) z s (n + 1)) = s n (Nat.rec (motive := fun _ => α) z s n) := rfl

theorem I_spec {a : Ty} (x : OMA.S_mo_474196.denoteTy a) : denoteT (@I a) x = x := by
  simp [I]

theorem addT_spec (a b : Nat) : denoteT addT a b = a + b := by
  simp only [addT, d_app, d_s, d_k, d_recN, d_succ]
  induction b with
  | zero => rfl
  | succ n ih => simp only [ih]; exact (show (a + n).succ = a + (n + 1) by omega)

theorem mulT_spec (a b : Nat) : denoteT mulT a b = a * b := by
  simp only [mulT, B, d_app, d_s, d_k, d_recN, d_zero]
  induction b with
  | zero => rfl
  | succ n ih => simp only [addT_spec] at ih ⊢; rw [ih]; ring

theorem predT_spec (a : Nat) : denoteT predT a = a - 1 := by
  simp only [predT, d_app, d_k, d_recN, d_zero]
  cases a with
  | zero => rfl
  | succ n => simp

theorem subT_spec (a b : Nat) : denoteT subT a b = a - b := by
  simp only [subT, d_app, d_s, d_k, d_recN]
  induction b with
  | zero => rfl
  | succ n ih => simp only [predT_spec] at ih ⊢; rw [ih]; exact (show a - n - 1 = a - (n + 1) by omega)

theorem minT_spec (a b : Nat) : denoteT minT a b = min a b := by
  have : denoteT minT a b = denoteT subT a (denoteT subT a b) := by
    simp only [minT, B, d_app, d_s, d_k]
  rw [this, subT_spec, subT_spec]; exact (show a - (a - b) = min a b by omega)

theorem pow2T_spec (n : Nat) : denoteT pow2T n = 2 ^ n := by
  simp only [pow2T, one, I_spec, d_app, d_s, d_k, d_recN, d_succ, d_zero]
  induction n with
  | zero => rfl
  | succ n ih => simp only [addT_spec] at ih ⊢; rw [ih, Nat.pow_succ]; exact (Nat.mul_two (2 ^ n)).symm

def compile : ElemTerm → TTerm (.arr N N)
  | .var0 => I
  | .zero => .app (@TTerm.kComb N N) TTerm.zero
  | .succ t => B TTerm.succ (compile t)
  | .add t u => S2 addT (compile t) (compile u)
  | .mul t u => S2 mulT (compile t) (compile u)
  | .pow2 t => B pow2T (compile t)
  | .bRec b s u n =>
    .app (.app TTerm.sComb (.app (.app TTerm.sComb (B TTerm.natRec (S2 minT (compile b) (compile u))))
      (B (@TTerm.kComb (.arr N N) N)
        (B (.app TTerm.sComb (B minT (compile s))) (B (@TTerm.kComb N N) (compile u))))))
      (compile n)

theorem bRec_eq (base bound : Nat) (step : Nat → Nat → Nat) (n : Nat) :
    boundedRec base step bound n =
      Nat.rec (motive := fun _ => Nat) (min base bound) (fun m acc => min (step m acc) bound) n := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [boundedRec, ih]

theorem compile_spec (t : ElemTerm) (x : Nat) : denoteT (compile t) x = evalElem t x := by
  induction t generalizing x with
  | var0 => simp [compile, I_spec, evalElem]
  | zero => simp [compile, evalElem]
  | succ t ih => simp [compile, B, evalElem, ih]
  | add t u iht ihu => simp [compile, S2, B, evalElem, addT_spec, iht, ihu]
  | mul t u iht ihu => simp [compile, S2, B, evalElem, mulT_spec, iht, ihu]
  | pow2 t ih => simp [compile, B, evalElem, pow2T_spec, ih]
  | bRec b s u n ihb ihs ihu ihn =>
    simp only [compile, S2, B, d_app, d_s, d_k, d_rec, minT_spec, ihb, ihs, ihu, ihn, evalElem, bRec_eq]

def hT : TTerm (.arr (.arr N N) (.arr N N)) :=
  .app (.app TTerm.sComb (B TTerm.natRec (.app (.app TTerm.sComb I) (.app TTerm.kComb one))))
    (@TTerm.kComb (.arr N N) N)

def ackT : TTerm (.arr N (.arr N N)) :=
  .app (.app TTerm.natRec TTerm.succ) (.app (@TTerm.kComb (.arr (.arr N N) (.arr N N)) N) hT)

def diagT : TTerm (.arr N N) := .app (.app TTerm.sComb ackT) I

def aF (m : Nat) : Nat → Nat :=
  Nat.rec (motive := fun _ => Nat → Nat) Nat.succ
    (fun _ f => fun y => Nat.rec (motive := fun _ => Nat) (f 1) (fun _ acc => f acc) y) m

theorem ackT_eq (m y : Nat) : denoteT ackT m y = aF m y := by
  simp only [ackT, hT, B, one, I_spec, d_app, d_s, d_k, d_rec, d_succ, d_zero, aF]

theorem ack_eq (m n : Nat) : OMA.S_mo_474196.ack m n = ack m n := by
  induction m generalizing n with
  | zero => simp [OMA.S_mo_474196.ack]
  | succ m ih =>
    induction n with
    | zero => simp [OMA.S_mo_474196.ack, ih]
    | succ n ihn => simp [OMA.S_mo_474196.ack, ih, ihn, ack_succ_succ]

theorem aF_spec (m y : Nat) : aF m y = ack m y := by
  induction m generalizing y with
  | zero => simp [aF]
  | succ m ih =>
    show Nat.rec (motive := fun _ => Nat) (aF m 1) (fun _ acc => aF m acc) y = ack (m + 1) y
    induction y with
    | zero => rw [ih]; simp
    | succ y ihy => simp only [ih, ack_succ_succ] at ihy ⊢; rw [ihy]

theorem ackT_spec (m y : Nat) : denoteT ackT m y = ack m y := by
  rw [ackT_eq, aF_spec]

theorem tower_mono_right (k : Nat) {y y' : Nat} (h : y ≤ y') : tower k y ≤ tower k y' := by
  induction k with
  | zero => exact h
  | succ k ih => exact Nat.pow_le_pow_right (by norm_num) ih

theorem tower_le_succ (k y : Nat) : tower k y ≤ tower (k + 1) y :=
  (Nat.lt_two_pow_self).le

theorem tower_mono {k k' y y' : Nat} (hk : k ≤ k') (hy : y ≤ y') : tower k y ≤ tower k' y' := by
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le hk
  refine le_trans (tower_mono_right k hy) ?_
  clear hk
  induction j with
  | zero => exact le_rfl
  | succ j ih => exact ih.trans (tower_le_succ _ _)

theorem two_mul_le (T : Nat) : T + T ≤ 2 ^ T := by
  induction T with
  | zero => norm_num
  | succ n ih =>
    rcases Nat.eq_zero_or_pos n with h | h
    · subst h; norm_num
    · have : 1 ≤ 2 ^ n := Nat.one_le_two_pow
      rw [Nat.pow_succ]; omega

theorem bound (t : ElemTerm) : ∃ k c : Nat, ∀ x : Nat, evalElem t x ≤ tower k (x + c) := by
  induction t with
  | var0 => exact ⟨0, 0, fun x => le_rfl⟩
  | zero => exact ⟨0, 0, fun x => Nat.zero_le _⟩
  | succ t ih =>
    obtain ⟨k, c, h⟩ := ih
    refine ⟨k + 1, c, fun x => ?_⟩
    show evalElem t x + 1 ≤ 2 ^ tower k (x + c)
    exact (Nat.succ_le_succ (h x)).trans Nat.lt_two_pow_self
  | add t u iht ihu =>
    obtain ⟨k1, c1, h1⟩ := iht
    obtain ⟨k2, c2, h2⟩ := ihu
    refine ⟨max k1 k2 + 2, max c1 c2, fun x => ?_⟩
    have a1 := (h1 x).trans (tower_mono (le_max_left k1 k2) (Nat.add_le_add_left (le_max_left c1 c2) x))
    have a2 := (h2 x).trans (tower_mono (le_max_right k1 k2) (Nat.add_le_add_left (le_max_right c1 c2) x))
    show _ ≤ 2 ^ 2 ^ tower (max k1 k2) (x + max c1 c2)
    have := two_mul_le (tower (max k1 k2) (x + max c1 c2))
    have := (Nat.lt_two_pow_self (n := 2 ^ tower (max k1 k2) (x + max c1 c2))).le
    show evalElem t x + evalElem u x ≤ _
    omega
  | mul t u iht ihu =>
    obtain ⟨k1, c1, h1⟩ := iht
    obtain ⟨k2, c2, h2⟩ := ihu
    refine ⟨max k1 k2 + 2, max c1 c2, fun x => ?_⟩
    have a1 := (h1 x).trans (tower_mono (le_max_left k1 k2) (Nat.add_le_add_left (le_max_left c1 c2) x))
    have a2 := (h2 x).trans (tower_mono (le_max_right k1 k2) (Nat.add_le_add_left (le_max_right c1 c2) x))
    set T := tower (max k1 k2) (x + max c1 c2)
    show evalElem t x * evalElem u x ≤ 2 ^ 2 ^ T
    calc evalElem t x * evalElem u x ≤ 2 ^ T * 2 ^ T :=
          Nat.mul_le_mul (a1.trans Nat.lt_two_pow_self.le) (a2.trans Nat.lt_two_pow_self.le)
      _ = 2 ^ (T + T) := (pow_add 2 T T).symm
      _ ≤ 2 ^ 2 ^ T := Nat.pow_le_pow_right (by norm_num) (two_mul_le T)
  | pow2 t ih =>
    obtain ⟨k, c, h⟩ := ih
    exact ⟨k + 1, c, fun x => Nat.pow_le_pow_right (by norm_num) (h x)⟩
  | bRec b s u n _ _ ihu _ =>
    obtain ⟨k, c, h⟩ := ihu
    refine ⟨k, c, fun x => le_trans ?_ (h x)⟩
    show boundedRec _ _ _ _ ≤ _
    cases evalElem n x with
    | zero => exact min_le_right _ _
    | succ m => exact min_le_right _ _

theorem two_pow_lt_ack_three (z : Nat) : 2 ^ z < ack 3 z := by
  rw [ack_three]
  have : 1 ≤ 2 ^ z := Nat.one_le_two_pow
  rw [Nat.pow_add]; omega

theorem tower_lt_ack (k : Nat) : ∀ y, tower k y < ack (k + 3) (y + k) := by
  induction k with
  | zero => intro y; exact lt_ack_right 3 y
  | succ k ih =>
    intro y
    calc tower (k + 1) y = 2 ^ tower k y := rfl
      _ < ack 3 (tower k y) := two_pow_lt_ack_three _
      _ ≤ ack 3 (ack (k + 3) (y + k)) := ack_mono_right 3 (ih y).le
      _ ≤ ack (k + 3) (ack (k + 3 + 1) (y + k)) :=
          (ack_mono_left _ (show 3 ≤ k + 3 by omega)).trans (ack_mono_right _ (ack_mono_left _ (show k + 3 ≤ k + 3 + 1 by omega)))
      _ = ack (k + 1 + 3) (y + (k + 1)) := by
          rw [show y + (k + 1) = (y + k) + 1 by omega, show k + 1 + 3 = (k + 3) + 1 by omega,
            ack_succ_succ]

theorem ack_shift (j : Nat) : ∀ m n, ack m (n + j) ≤ ack (m + j) n := by
  induction j with
  | zero => intro m n; exact le_rfl
  | succ j ih =>
    intro m n
    calc ack m (n + (j + 1)) = ack m ((n + 1) + j) := by rw [show n + (j + 1) = n + 1 + j by omega]
      _ ≤ ack (m + j) (n + 1) := ih m (n + 1)
      _ ≤ ack (m + j + 1) n := ack_succ_right_le_ack_succ_left _ _
      _ = ack (m + (j + 1)) n := by rw [Nat.add_assoc]

theorem dom (k c : Nat) : ∃ n : Nat, tower k (n + c) < OMA.S_mo_474196.ack n n := by
  refine ⟨2 * k + 3 + c, ?_⟩
  rw [ack_eq]
  calc tower k (2 * k + 3 + c + c) < ack (k + 3) (2 * k + 3 + c + c + k) := tower_lt_ack k _
    _ ≤ ack (k + 3 + (c + k)) (2 * k + 3 + c) := by
        have := ack_shift (c + k) (k + 3) (2 * k + 3 + c)
        rw [show 2 * k + 3 + c + c + k = 2 * k + 3 + c + (c + k) by omega]; exact this
    _ ≤ ack (2 * k + 3 + c) (2 * k + 3 + c) := ack_mono_left _ (show k + 3 + (c + k) ≤ 2 * k + 3 + c by omega)

end Pf474196

open Pf474196 in
theorem OMA.solution : type_of% @OMA.S_mo_474196.main := by
  refine ⟨⟨bound, fun t => ⟨compile t, compile_spec t⟩, ⟨diagT, fun x => ?_⟩, dom⟩,
    ⟨⟨compile elemDoubleExp, fun x => ⟨compile_spec _ x, rfl⟩⟩, ?_⟩⟩
  · simp only [diagT, d_app, d_s, I_spec, ackT_spec, ack_eq]
  · rintro ⟨t, ht⟩
    obtain ⟨k, c, hk⟩ := bound t
    obtain ⟨n, hn⟩ := dom k c
    have := hk n
    rw [ht] at this
    omega
