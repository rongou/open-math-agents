import OMAStatements.S_mo_429645
import Mathlib

open DihedralGroup in
def OMA.W275.ev (odd : Bool) (E E2 T : ZMod 3) (c : DihedralGroup 3) :
    DihedralGroup 3 → DihedralGroup 3
  | r i => r (E * i) * c
  | sr i => (if odd then sr (E2 * i + T) else r (E2 * i + T)) * c

open DihedralGroup in
def OMA.W275.nx :
    ZMod 3 × ZMod 3 × ZMod 3 × DihedralGroup 3 → DihedralGroup 3 →
      ZMod 3 × ZMod 3 × ZMod 3 × DihedralGroup 3
  | (E, E2, T, r k), a => (E + 1, 1 - E2, k - T, r k * a)
  | (E, E2, T, sr k), a => (E - 1, -1 - E2, 2 * k - T, sr k * a)

def OMA.W275.prm (a0 : DihedralGroup 3) :
    List (DihedralGroup 3) → ZMod 3 × ZMod 3 × ZMod 3 × DihedralGroup 3
  | [] => (0, 0, 0, a0)
  | a :: as => OMA.W275.nx (OMA.W275.prm a0 as) a

def OMA.W275.par : List (DihedralGroup 3) → Bool
  | [] => false
  | _ :: as => !(OMA.W275.par as)

def OMA.W275.evp (odd : Bool) (p : ZMod 3 × ZMod 3 × ZMod 3 × DihedralGroup 3) :
    DihedralGroup 3 → DihedralGroup 3 :=
  OMA.W275.ev odd p.1 p.2.1 p.2.2.1 p.2.2.2

open DihedralGroup in
theorem OMA.W275.step (odd : Bool) (p : ZMod 3 × ZMod 3 × ZMod 3 × DihedralGroup 3)
    (a x : DihedralGroup 3) :
    OMA.W275.evp odd p x * x * a = OMA.W275.evp (!odd) (OMA.W275.nx p a) x := by
  obtain ⟨E, E2, T, c⟩ := p
  cases c with
  | r k =>
    cases x with
    | r i =>
      simp only [OMA.W275.evp, OMA.W275.nx, OMA.W275.ev, mul_assoc, r_mul_r]
      simp only [← mul_assoc, r_mul_r]
      congr 2; ring
    | sr i =>
      cases odd <;>
      simp only [OMA.W275.evp, OMA.W275.nx, OMA.W275.ev, Bool.not_false, Bool.not_true,
        if_true, if_false, ← mul_assoc, r_mul_r, r_mul_sr, sr_mul_r, sr_mul_sr,
        Bool.false_eq_true] <;> congr 2 <;> first | ring1 | (revert E2 T k i; decide)
  | sr k =>
    cases x with
    | r i =>
      simp only [OMA.W275.evp, OMA.W275.nx, OMA.W275.ev, ← mul_assoc, r_mul_r, r_mul_sr,
        sr_mul_r, sr_mul_sr]
      congr 2; ring
    | sr i =>
      cases odd <;>
      simp only [OMA.W275.evp, OMA.W275.nx, OMA.W275.ev, Bool.not_false, Bool.not_true,
        if_true, if_false, ← mul_assoc, r_mul_r, r_mul_sr, sr_mul_r, sr_mul_sr,
        Bool.false_eq_true] <;> congr 2 <;> first | ring1 | (revert E2 T k i; decide)

open DihedralGroup in
def OMA.W275.tabO : List (DihedralGroup 3 × List (DihedralGroup 3)) :=
  [(r 0, [r 0, r 0, r 0, sr 0, sr 0]),
    (r 0, [r 0, r 0, r 0, sr 1, sr 1]),
    (r 0, [r 0, r 0, r 0, sr 2, sr 2]),
    (r 0, [sr 0, r 0, r 0, r 0, sr 0]),
    (r 0, [sr 0, r 0, r 0, r 2, sr 1]),
    (r 0, [sr 0, r 0, r 0, r 1, sr 2]),
    (r 0, [r 0, r 0, sr 0, sr 0, r 0]),
    (r 0, [r 0, r 0, sr 0, sr 2, r 2]),
    (r 0, [r 0, r 0, sr 0, sr 1, r 1]),
    (r 0, [sr 0, sr 0, sr 0, sr 0, r 0]),
    (r 0, [sr 0, sr 0, sr 0, sr 2, r 2]),
    (r 0, [sr 0, sr 0, sr 0, sr 1, r 1]),
    (r 0, [r 0, r 0, sr 0, r 0, sr 0]),
    (r 0, [r 0, r 0, sr 0, r 2, sr 1]),
    (r 0, [r 0, r 0, sr 0, r 1, sr 2]),
    (r 0, [r 0, sr 0, sr 0, sr 0, sr 0]),
    (r 0, [r 0, sr 0, sr 0, sr 1, sr 1]),
    (r 0, [r 0, sr 0, sr 0, sr 2, sr 2]),
    (r 0, [r 0, sr 0, r 0, r 0, sr 0]),
    (r 0, [r 0, sr 0, r 0, r 2, sr 1]),
    (r 0, [r 0, sr 0, r 0, r 1, sr 2]),
    (r 0, [r 0, r 0, r 0, r 0, r 0]),
    (r 0, [r 0, r 0, r 0, r 1, r 2]),
    (r 0, [r 0, r 0, r 0, r 2, r 1]),
    (r 0, [sr 0, r 0, r 0, sr 0, r 0]),
    (r 0, [sr 0, r 0, r 0, sr 2, r 2]),
    (r 0, [sr 0, r 0, r 0, sr 1, r 1])]

open DihedralGroup in
def OMA.W275.tabE : List (DihedralGroup 3 × List (DihedralGroup 3)) :=
  [(r 0, [r 0, sr 0, r 0, sr 0]),
    (r 0, [r 0, sr 0, r 1, sr 2]),
    (r 0, [r 0, sr 0, r 2, sr 1]),
    (sr 0, [r 0, sr 0, sr 0, sr 0]),
    (sr 0, [r 0, sr 0, sr 1, sr 1]),
    (sr 0, [r 0, sr 0, sr 2, sr 2]),
    (r 0, [sr 0, sr 0, sr 0, sr 0]),
    (r 0, [sr 0, sr 0, sr 2, sr 2]),
    (r 0, [sr 0, sr 0, sr 1, sr 1]),
    (r 0, [r 0, r 0, r 0, r 0]),
    (r 0, [r 0, r 0, r 2, r 1]),
    (r 0, [r 0, r 0, r 1, r 2]),
    (r 0, [sr 0, r 0, r 0, sr 0]),
    (r 0, [sr 0, r 0, r 1, sr 2]),
    (r 0, [sr 0, r 0, r 2, sr 1]),
    (sr 0, [r 0, sr 0, r 0, r 0]),
    (sr 0, [r 0, sr 0, r 1, r 2]),
    (sr 0, [r 0, sr 0, r 2, r 1]),
    (sr 0, [sr 0, r 0, r 0, r 0]),
    (sr 0, [sr 0, r 0, r 1, r 2]),
    (sr 0, [sr 0, r 0, r 2, r 1]),
    (r 0, [r 0, r 0, sr 0, sr 0]),
    (r 0, [r 0, r 0, sr 2, sr 2]),
    (r 0, [r 0, r 0, sr 1, sr 1]),
    (r 0, [r 0, sr 0, sr 0, r 0]),
    (r 0, [r 0, sr 0, sr 1, r 1]),
    (r 0, [r 0, sr 0, sr 2, r 2])]

def OMA.W275.look (odd : Bool) (E E2 T : ZMod 3) : DihedralGroup 3 × List (DihedralGroup 3) :=
  (if odd then OMA.W275.tabO else OMA.W275.tabE).getD (E.val * 9 + E2.val * 3 + T.val) (1, [])

theorem OMA.W275.look_ok : ∀ (odd : Bool) (E E2 T : ZMod 3),
    1 ≤ (OMA.W275.look odd E E2 T).2.length ∧ (OMA.W275.look odd E E2 T).2.length ≤ 6 ∧
    ∀ x, OMA.W275.ev odd E E2 T 1 x =
      OMA.S_mo_429645.polyEval (OMA.W275.look odd E E2 T).1 (OMA.W275.look odd E E2 T).2 x := by
  decide

theorem OMA.W275.base (a0 x : DihedralGroup 3) :
    OMA.W275.evp false (OMA.W275.prm a0 []) x = a0 := by
  cases x <;> simp [OMA.W275.evp, OMA.W275.prm, OMA.W275.ev]

theorem OMA.W275.repr (a0 : DihedralGroup 3) (as : List (DihedralGroup 3)) (x : DihedralGroup 3) :
    OMA.S_mo_429645.polyEval a0 as x = OMA.W275.evp (OMA.W275.par as) (OMA.W275.prm a0 as) x := by
  induction as with
  | nil => exact (OMA.W275.base a0 x).symm
  | cons a as ih =>
    show OMA.S_mo_429645.polyEval a0 as x * x * a = _
    rw [ih, OMA.W275.step]
    rfl

theorem OMA.W275.ev_c (odd : Bool) (E E2 T : ZMod 3) (c x : DihedralGroup 3) :
    OMA.W275.ev odd E E2 T c x = OMA.W275.ev odd E E2 T 1 x * c := by
  cases x <;> simp [OMA.W275.ev]

theorem OMA.W275.pe_c (b0 b c x : DihedralGroup 3) (bs : List (DihedralGroup 3)) :
    OMA.S_mo_429645.polyEval b0 (b :: bs) x * c = OMA.S_mo_429645.polyEval b0 (b * c :: bs) x := by
  simp [OMA.S_mo_429645.polyEval, mul_assoc]

theorem OMA.solution : type_of% @OMA.S_mo_429645.main := by
  intro a0 as _
  obtain ⟨h1, h2, h3⟩ := OMA.W275.look_ok (OMA.W275.par as) (OMA.W275.prm a0 as).1
    (OMA.W275.prm a0 as).2.1 (OMA.W275.prm a0 as).2.2.1
  generalize OMA.W275.look (OMA.W275.par as) (OMA.W275.prm a0 as).1
    (OMA.W275.prm a0 as).2.1 (OMA.W275.prm a0 as).2.2.1 = L at h1 h2 h3
  obtain ⟨b0, bs⟩ := L
  cases bs with
  | nil => simp at h1
  | cons b bs =>
    refine ⟨b0, b * (OMA.W275.prm a0 as).2.2.2 :: bs, h1, ?_, ?_⟩
    · rw [DihedralGroup.card]; simpa using h2
    · intro x
      rw [OMA.W275.repr, OMA.W275.evp, OMA.W275.ev_c, h3 x, OMA.W275.pe_c]
