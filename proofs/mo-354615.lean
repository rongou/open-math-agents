import OMAStatements.S_mo_354615
import Mathlib

namespace LabS
/-- the library ring structure carried by a hand-rolled ring -/
abbrev ringOf (R : OMA.S_mo_354615.AssocRing) : Ring R.carrier :=
  letI : Add R.carrier := ⟨R.add⟩
  letI : Mul R.carrier := ⟨R.mul⟩
  letI : Neg R.carrier := ⟨R.neg⟩
  letI : Zero R.carrier := ⟨R.zero⟩
  letI : One R.carrier := ⟨R.one⟩
  Ring.ofMinimalAxioms R.add_assoc R.zero_add R.add_left_neg R.mul_assoc R.one_mul R.mul_one
    R.left_distrib R.right_distrib
/-- square matrices of size m over a hand-rolled ring, again as a hand-rolled ring -/
def matRing (R : OMA.S_mo_354615.AssocRing) (m : ℕ) : OMA.S_mo_354615.AssocRing :=
  letI := ringOf R
  { carrier := Matrix (Fin m) (Fin m) R.carrier
    zero := 0
    one := 1
    add := fun a b => a + b
    neg := fun a => -a
    mul := fun a b => a * b
    add_assoc := add_assoc
    zero_add := zero_add
    add_zero := add_zero
    add_comm := add_comm
    add_left_neg := neg_add_cancel
    mul_assoc := mul_assoc
    one_mul := one_mul
    mul_one := mul_one
    left_distrib := mul_add
    right_distrib := add_mul }
/-- scalar matrices: the structure map into the matrix ring -/
def scalarHom (R : OMA.S_mo_354615.AssocRing) (m : ℕ) :
    OMA.S_mo_354615.RingHom R (matRing R m) :=
  letI := ringOf R
  { toFun := fun r => Matrix.scalar (Fin m) r
    map_zero := (Matrix.scalar (Fin m)).map_zero
    map_one := (Matrix.scalar (Fin m)).map_one
    map_add := (Matrix.scalar (Fin m)).map_add
    map_mul := (Matrix.scalar (Fin m)).map_mul }
end LabS

namespace LabJ
open OMA.S_mo_354615

/-- down-chain: `dn B e b u` is `b` backward steps starting at vertex `u`; zero when `u < b` -/
def dn {A : Type} [Ring A] (B e : ℕ → A) : ℕ → ℕ → A
  | 0, u => e u
  | _ + 1, 0 => 0
  | b + 1, u + 1 => B u * dn B e b u

/-- up-chain: `up F e f u` is `f` forward steps starting at vertex `u` -/
def up {A : Type} [Ring A] (F e : ℕ → A) : ℕ → ℕ → A
  | 0, u => e u
  | f + 1, u => F u * up F e f (u + 1)

theorem dn_zero_of_lt {A : Type} [Ring A] (B e : ℕ → A) (b : ℕ) :
    ∀ u : ℕ, u < b → dn B e b u = 0 := by
  induction b with
  | zero => intro u h; exact absurd h (Nat.not_lt_zero u)
  | succ b ih =>
    intro u h
    cases u with
    | zero => rfl
    | succ u =>
      show B u * dn B e b u = 0
      rw [ih u (by omega), mul_zero]

theorem up_zero_of_le {A : Type} [Ring A] (F e : ℕ → A) (n : ℕ)
    (he : ∀ v, n ≤ v → e v = 0) (f : ℕ) :
    ∀ u : ℕ, n ≤ u + f → up F e f u = 0 := by
  induction f with
  | zero => intro u h; exact he u (by omega)
  | succ f ih =>
    intro u h
    show F u * up F e f (u + 1) = 0
    rw [ih (u + 1) (by omega), mul_zero]

/-- a forward step in front of a down-chain is a right multiple of the down-chain one vertex lower -/
theorem fwd_dn {A : Type} [Ring A] (F B e : ℕ → A)
    (h0 : F 0 * B 0 = 0)
    (hR : ∀ u, B u * F u = -(F (u + 1) * B (u + 1)))
    (hFt : ∀ u, F u * e (u + 1) = F u)
    (hFs : ∀ u, e u * F u = F u)
    (b : ℕ) : ∀ u : ℕ, ∃ r : A, F u * dn B e b (u + 1) = dn B e b u * r := by
  induction b with
  | zero =>
    intro u
    refine ⟨F u, ?_⟩
    show F u * e (u + 1) = e u * F u
    rw [hFt, hFs]
  | succ b ih =>
    intro u
    cases u with
    | zero =>
      refine ⟨0, ?_⟩
      show F 0 * (B 0 * dn B e b 0) = dn B e (b + 1) 0 * 0
      rw [← mul_assoc, h0, zero_mul, mul_zero]
    | succ u =>
      obtain ⟨r, hr⟩ := ih u
      refine ⟨-r, ?_⟩
      have h1 : F (u + 1) * B (u + 1) = -(B u * F u) := by rw [hR u, neg_neg]
      calc F (u + 1) * dn B e (b + 1) (u + 1 + 1)
          = F (u + 1) * (B (u + 1) * dn B e b (u + 1)) := rfl
        _ = (F (u + 1) * B (u + 1)) * dn B e b (u + 1) := (mul_assoc _ _ _).symm
        _ = -(B u * F u) * dn B e b (u + 1) := by rw [h1]
        _ = -(B u * (F u * dn B e b (u + 1))) := by rw [neg_mul, mul_assoc]
        _ = -(B u * (dn B e b u * r)) := by rw [hr]
        _ = B u * dn B e b u * -r := by rw [mul_neg, mul_assoc]
        _ = dn B e (b + 1) (u + 1) * -r := rfl

/-- a backward step in front of an up-chain is a right multiple of the up-chain one vertex higher -/
theorem bwd_up {A : Type} [Ring A] (F B e : ℕ → A)
    (hR : ∀ u, B u * F u = -(F (u + 1) * B (u + 1)))
    (hBt : ∀ u, B u * e u = B u)
    (hBs : ∀ u, e (u + 1) * B u = B u)
    (f : ℕ) : ∀ u : ℕ, ∃ r : A, B u * up F e f u = up F e f (u + 1) * r := by
  induction f with
  | zero =>
    intro u
    refine ⟨B u, ?_⟩
    show B u * e u = e (u + 1) * B u
    rw [hBt, hBs]
  | succ f ih =>
    intro u
    obtain ⟨r, hr⟩ := ih (u + 1)
    refine ⟨-r, ?_⟩
    calc B u * up F e (f + 1) u
        = B u * (F u * up F e f (u + 1)) := rfl
      _ = (B u * F u) * up F e f (u + 1) := (mul_assoc _ _ _).symm
      _ = -(F (u + 1) * B (u + 1)) * up F e f (u + 1) := by rw [hR u]
      _ = -(F (u + 1) * (B (u + 1) * up F e f (u + 1))) := by rw [neg_mul, mul_assoc]
      _ = -(F (u + 1) * (up F e f (u + 1 + 1) * r)) := by rw [hr]
      _ = F (u + 1) * up F e f (u + 1 + 1) * -r := by rw [mul_neg, mul_assoc]
      _ = up F e (f + 1) (u + 1) * -r := rfl

theorem R_zero_mul (R : AssocRing) (a : R.carrier) : R.mul R.zero a = R.zero :=
  @zero_mul R.carrier (LabS.ringOf R).toMulZeroClass a

theorem R_mul_zero (R : AssocRing) (a : R.carrier) : R.mul a R.zero = R.zero :=
  @mul_zero R.carrier (LabS.ringOf R).toMulZeroClass a

/-- total forward arrow value -/
def tF {n : ℕ} {R : AssocRing} (φ : QuiverAlgHom n R) (i : ℕ) : R.carrier :=
  if h : i + 1 < n then φ.fwdVal i h else R.zero

/-- total backward arrow value -/
def tB {n : ℕ} {R : AssocRing} (φ : QuiverAlgHom n R) (i : ℕ) : R.carrier :=
  if h : i + 1 < n then φ.bwdVal i h else R.zero

/-- total vertex idempotent -/
def tE {n : ℕ} {R : AssocRing} (φ : QuiverAlgHom n R) (v : ℕ) : R.carrier :=
  if h : v < n then φ.idem ⟨v, h⟩ else R.zero

theorem tF_pos {n : ℕ} {R : AssocRing} (φ : QuiverAlgHom n R) (i : ℕ) (h : i + 1 < n) :
    tF φ i = φ.fwdVal i h := by
  unfold tF
  exact dif_pos h

theorem tF_neg {n : ℕ} {R : AssocRing} (φ : QuiverAlgHom n R) (i : ℕ) (h : ¬ i + 1 < n) :
    tF φ i = R.zero := by
  unfold tF
  exact dif_neg h

theorem tB_pos {n : ℕ} {R : AssocRing} (φ : QuiverAlgHom n R) (i : ℕ) (h : i + 1 < n) :
    tB φ i = φ.bwdVal i h := by
  unfold tB
  exact dif_pos h

theorem tB_neg {n : ℕ} {R : AssocRing} (φ : QuiverAlgHom n R) (i : ℕ) (h : ¬ i + 1 < n) :
    tB φ i = R.zero := by
  unfold tB
  exact dif_neg h

theorem tE_pos {n : ℕ} {R : AssocRing} (φ : QuiverAlgHom n R) (v : ℕ) (h : v < n) :
    tE φ v = φ.idem ⟨v, h⟩ := by
  unfold tE
  exact dif_pos h

theorem tE_neg {n : ℕ} {R : AssocRing} (φ : QuiverAlgHom n R) (v : ℕ) (h : n ≤ v) :
    tE φ v = R.zero := by
  unfold tE
  exact dif_neg (Nat.not_lt.mpr h)

theorem tF_src {n : ℕ} {R : AssocRing} (φ : QuiverAlgHom n R) (u : ℕ) :
    R.mul (tE φ u) (tF φ u) = tF φ u := by
  by_cases h : u + 1 < n
  · rw [tF_pos φ u h, tE_pos φ u (Nat.lt_of_succ_lt h)]
    exact φ.fwd_src u h
  · rw [tF_neg φ u h]
    exact R_mul_zero R _

theorem tF_tgt {n : ℕ} {R : AssocRing} (φ : QuiverAlgHom n R) (u : ℕ) :
    R.mul (tF φ u) (tE φ (u + 1)) = tF φ u := by
  by_cases h : u + 1 < n
  · rw [tF_pos φ u h, tE_pos φ (u + 1) h]
    exact φ.fwd_tgt u h
  · rw [tF_neg φ u h]
    exact R_zero_mul R _

theorem tB_src {n : ℕ} {R : AssocRing} (φ : QuiverAlgHom n R) (u : ℕ) :
    R.mul (tE φ (u + 1)) (tB φ u) = tB φ u := by
  by_cases h : u + 1 < n
  · rw [tB_pos φ u h, tE_pos φ (u + 1) h]
    exact φ.bwd_src u h
  · rw [tB_neg φ u h]
    exact R_mul_zero R _

theorem tB_tgt {n : ℕ} {R : AssocRing} (φ : QuiverAlgHom n R) (u : ℕ) :
    R.mul (tB φ u) (tE φ u) = tB φ u := by
  by_cases h : u + 1 < n
  · rw [tB_pos φ u h, tE_pos φ u (Nat.lt_of_succ_lt h)]
    exact φ.bwd_tgt u h
  · rw [tB_neg φ u h]
    exact R_zero_mul R _

/-- the relation at vertex 0 -/
theorem rel0 {n : ℕ} {R : AssocRing} (φ : QuiverAlgHom n R) (hP : SatisfiesP1 φ) :
    R.mul (tF φ 0) (tB φ 0) = R.zero := by
  by_cases h : 0 + 1 < n
  · rw [tF_pos φ 0 h, tB_pos φ 0 h]
    have key := hP ⟨0, Nat.lt_of_succ_lt h⟩
    unfold preprojElem at key
    rw [dif_pos h, dif_neg (Nat.lt_irrefl 0)] at key
    rw [← key]
    exact (R.add_zero _).symm
  · rw [tF_neg φ 0 h]
    exact R_zero_mul R _

/-- the relation at vertex `u + 1` -/
theorem relS {n : ℕ} {R : AssocRing} (φ : QuiverAlgHom n R) (hP : SatisfiesP1 φ) (u : ℕ) :
    R.mul (tB φ u) (tF φ u) = R.neg (R.mul (tF φ (u + 1)) (tB φ (u + 1))) := by
  letI := LabS.ringOf R
  by_cases h1 : u + 1 < n
  · have key := hP ⟨u + 1, h1⟩
    unfold preprojElem at key
    have hpos : 0 < u + 1 := Nat.succ_pos u
    rw [dif_pos hpos] at key
    rw [tB_pos φ u h1, tF_pos φ u h1]
    by_cases h2 : u + 1 + 1 < n
    · rw [dif_pos h2] at key
      rw [tF_pos φ (u + 1) h2, tB_pos φ (u + 1) h2]
      have key' : φ.fwdVal (u + 1) h2 * φ.bwdVal (u + 1) h2 + φ.bwdVal u h1 * φ.fwdVal u h1 = 0 :=
        key
      show φ.bwdVal u h1 * φ.fwdVal u h1 = -(φ.fwdVal (u + 1) h2 * φ.bwdVal (u + 1) h2)
      exact eq_neg_of_add_eq_zero_right key'
    · rw [dif_neg h2] at key
      rw [tF_neg φ (u + 1) h2]
      have key' : (0 : R.carrier) + φ.bwdVal u h1 * φ.fwdVal u h1 = 0 := key
      show φ.bwdVal u h1 * φ.fwdVal u h1 = -((0 : R.carrier) * tB φ (u + 1))
      rw [zero_mul, neg_zero]
      rw [zero_add] at key'
      exact key'
  · rw [tB_neg φ u h1, tF_neg φ (u + 1) (by omega)]
    show (0 : R.carrier) * tF φ u = -((0 : R.carrier) * tB φ (u + 1))
    rw [zero_mul, zero_mul, neg_zero]

/-- the down-chain of a realization -/
abbrev dnR {n : ℕ} {R : AssocRing} (φ : QuiverAlgHom n R) (b u : ℕ) : R.carrier :=
  @dn R.carrier (LabS.ringOf R) (tB φ) (tE φ) b u

/-- the up-chain of a realization -/
abbrev upR {n : ℕ} {R : AssocRing} (φ : QuiverAlgHom n R) (f u : ℕ) : R.carrier :=
  @up R.carrier (LabS.ringOf R) (tF φ) (tE φ) f u

theorem fwd_dnR {n : ℕ} {R : AssocRing} (φ : QuiverAlgHom n R) (hP : SatisfiesP1 φ) (b u : ℕ) :
    ∃ r : R.carrier, R.mul (tF φ u) (dnR φ b (u + 1)) = R.mul (dnR φ b u) r :=
  @fwd_dn R.carrier (LabS.ringOf R) (tF φ) (tB φ) (tE φ) (rel0 φ hP) (relS φ hP)
    (tF_tgt φ) (tF_src φ) b u

theorem bwd_upR {n : ℕ} {R : AssocRing} (φ : QuiverAlgHom n R) (hP : SatisfiesP1 φ) (f u : ℕ) :
    ∃ r : R.carrier, R.mul (tB φ u) (upR φ f u) = R.mul (upR φ f (u + 1)) r :=
  @bwd_up R.carrier (LabS.ringOf R) (tF φ) (tB φ) (tE φ) (relS φ hP)
    (tB_tgt φ) (tB_src φ) f u

theorem dnR_zero {n : ℕ} {R : AssocRing} (φ : QuiverAlgHom n R) (b u : ℕ) (h : u < b) :
    dnR φ b u = R.zero :=
  @dn_zero_of_lt R.carrier (LabS.ringOf R) (tB φ) (tE φ) b u h

theorem upR_zero {n : ℕ} {R : AssocRing} (φ : QuiverAlgHom n R) (f u : ℕ) (h : n ≤ u + f) :
    upR φ f u = R.zero :=
  @up_zero_of_le R.carrier (LabS.ringOf R) (tF φ) (tE φ) n (tE_neg φ) f u h

/-- every valid path is a right multiple of a down-chain and of an up-chain -/
theorem path_form {n : ℕ} {R : AssocRing} (φ : QuiverAlgHom n R) (hP : SatisfiesP1 φ)
    (w : List (ArrowAn n)) :
    ∀ (u v : Fin n), IsValidPath u v w →
      ∃ b f : ℕ, b + f = w.length ∧
        (∃ r : R.carrier, evalPath φ u w = R.mul (dnR φ b u.val) r) ∧
        (∃ r : R.carrier, evalPath φ u w = R.mul (upR φ f u.val) r) := by
  induction w with
  | nil =>
    intro u v _
    refine ⟨0, 0, rfl, ⟨R.one, ?_⟩, ⟨R.one, ?_⟩⟩
    · show φ.idem u = R.mul (tE φ u.val) R.one
      rw [R.mul_one, tE_pos φ u.val u.isLt]
    · show φ.idem u = R.mul (tE φ u.val) R.one
      rw [R.mul_one, tE_pos φ u.val u.isLt]
  | cons a rest ih =>
    intro u v hv
    cases a with
    | fwd i hi =>
      have hv' : (⟨i, Nat.lt_of_succ_lt hi⟩ : Fin n) = u ∧ IsValidPath (⟨i + 1, hi⟩ : Fin n) v rest :=
        hv
      obtain ⟨hsrc, hrest⟩ := hv'
      subst hsrc
      obtain ⟨b, f, hbf, ⟨r1, h1⟩, ⟨r2, h2⟩⟩ := ih ⟨i + 1, hi⟩ v hrest
      have h1' : evalPath φ ⟨i + 1, hi⟩ rest = R.mul (dnR φ b (i + 1)) r1 := h1
      have h2' : evalPath φ ⟨i + 1, hi⟩ rest = R.mul (upR φ f (i + 1)) r2 := h2
      obtain ⟨r, hr⟩ := fwd_dnR φ hP b i
      refine ⟨b, f + 1, ?_, ⟨R.mul r r1, ?_⟩, ⟨r2, ?_⟩⟩
      · show b + (f + 1) = rest.length + 1
        omega
      · show R.mul (φ.fwdVal i hi) (evalPath φ ⟨i + 1, hi⟩ rest) = R.mul (dnR φ b i) (R.mul r r1)
        rw [h1', ← R.mul_assoc, ← tF_pos φ i hi, hr, R.mul_assoc]
      · show R.mul (φ.fwdVal i hi) (evalPath φ ⟨i + 1, hi⟩ rest)
            = R.mul (R.mul (tF φ i) (upR φ f (i + 1))) r2
        rw [h2', ← R.mul_assoc, ← tF_pos φ i hi]
    | bwd i hi =>
      have hv' : (⟨i + 1, hi⟩ : Fin n) = u ∧ IsValidPath (⟨i, Nat.lt_of_succ_lt hi⟩ : Fin n) v rest :=
        hv
      obtain ⟨hsrc, hrest⟩ := hv'
      subst hsrc
      obtain ⟨b, f, hbf, ⟨r1, h1⟩, ⟨r2, h2⟩⟩ := ih ⟨i, Nat.lt_of_succ_lt hi⟩ v hrest
      have h1' : evalPath φ ⟨i, Nat.lt_of_succ_lt hi⟩ rest = R.mul (dnR φ b i) r1 := h1
      have h2' : evalPath φ ⟨i, Nat.lt_of_succ_lt hi⟩ rest = R.mul (upR φ f i) r2 := h2
      obtain ⟨r, hr⟩ := bwd_upR φ hP f i
      refine ⟨b + 1, f, ?_, ⟨r1, ?_⟩, ⟨R.mul r r2, ?_⟩⟩
      · show b + 1 + f = rest.length + 1
        omega
      · show R.mul (φ.bwdVal i hi) (evalPath φ ⟨i, Nat.lt_of_succ_lt hi⟩ rest)
            = R.mul (R.mul (tB φ i) (dnR φ b i)) r1
        rw [h1', ← R.mul_assoc, ← tB_pos φ i hi]
      · show R.mul (φ.bwdVal i hi) (evalPath φ ⟨i, Nat.lt_of_succ_lt hi⟩ rest)
            = R.mul (upR φ f (i + 1)) (R.mul r r2)
        rw [h2', ← R.mul_assoc, ← tB_pos φ i hi, hr, R.mul_assoc]

theorem jn :
    ∀ (n : Nat) (_hn : 1 ≤ n) (R : AssocRing) (φ : QuiverAlgHom n R),
      SatisfiesP1 φ →
      ∀ (u v : Fin n) (w : List (ArrowAn n)),
        IsValidPath u v w → n ≤ w.length → evalPath φ u w = R.zero := by
  intro n _hn R φ hP u v w hw hlen
  obtain ⟨b, f, hbf, ⟨r1, h1⟩, ⟨r2, h2⟩⟩ := path_form φ hP w u v hw
  by_cases hb : u.val < b
  · rw [h1, dnR_zero φ b u.val hb]
    exact R_zero_mul R r1
  · rw [h2, upR_zero φ f u.val (by omega)]
    exact R_zero_mul R r2
end LabJ

namespace LabC
open OMA.S_mo_354615

theorem entry_row_first (n j : ℕ) (hj : j < n + 2) : cartanEntry (n + 2) 0 j = 1 := by
  unfold cartanEntry; omega

theorem entry_row_last (n j : ℕ) (hj : j < n + 2) : cartanEntry (n + 2) (n + 1) j = 1 := by
  unfold cartanEntry; omega

theorem entry_col_first (n i : ℕ) (hi : i < n + 2) : cartanEntry (n + 2) i 0 = 1 := by
  unfold cartanEntry; omega

theorem entry_col_last (n i : ℕ) (hi : i < n + 2) : cartanEntry (n + 2) i (n + 1) = 1 := by
  unfold cartanEntry; omega

theorem entry_inner (n i j : ℕ) (hi : i < n) (hj : j < n) :
    cartanEntry (n + 2) (i + 1) (j + 1) = cartanEntry n i j + 1 := by
  unfold cartanEntry; omega

theorem row_first_upto (n : ℕ) :
    ∀ m : ℕ, m ≤ n + 2 → cartanRowSum (n + 2) 0 m = m := by
  intro m
  induction m with
  | zero => intro _; rfl
  | succ m ih =>
    intro h
    have h1 : cartanRowSum (n + 2) 0 (m + 1)
        = cartanRowSum (n + 2) 0 m + cartanEntry (n + 2) 0 m := rfl
    have h2 := ih (by omega)
    have h3 := entry_row_first n m (by omega)
    omega

theorem row_last_upto (n : ℕ) :
    ∀ m : ℕ, m ≤ n + 2 → cartanRowSum (n + 2) (n + 1) m = m := by
  intro m
  induction m with
  | zero => intro _; rfl
  | succ m ih =>
    intro h
    have h1 : cartanRowSum (n + 2) (n + 1) (m + 1)
        = cartanRowSum (n + 2) (n + 1) m + cartanEntry (n + 2) (n + 1) m := rfl
    have h2 := ih (by omega)
    have h3 := entry_row_last n m (by omega)
    omega

theorem row_inner_upto (n i : ℕ) (hi : i < n) :
    ∀ m : ℕ, m ≤ n →
      cartanRowSum (n + 2) (i + 1) (m + 1) = cartanRowSum n i m + m + 1 := by
  intro m
  induction m with
  | zero =>
    intro _
    have h1 : cartanRowSum (n + 2) (i + 1) (0 + 1)
        = cartanRowSum (n + 2) (i + 1) 0 + cartanEntry (n + 2) (i + 1) 0 := rfl
    have h2 : cartanRowSum (n + 2) (i + 1) 0 = 0 := rfl
    have h3 : cartanRowSum n i 0 = 0 := rfl
    have h4 := entry_col_first n (i + 1) (by omega)
    omega
  | succ m ih =>
    intro h
    have h1 : cartanRowSum (n + 2) (i + 1) (m + 1 + 1)
        = cartanRowSum (n + 2) (i + 1) (m + 1) + cartanEntry (n + 2) (i + 1) (m + 1) := rfl
    have h2 := ih (by omega)
    have h3 := entry_inner n i m hi (by omega)
    have h4 : cartanRowSum n i (m + 1) = cartanRowSum n i m + cartanEntry n i m := rfl
    omega

theorem row_inner (n i : ℕ) (hi : i < n) :
    cartanRowSum (n + 2) (i + 1) (n + 2) = cartanRowSum n i n + (n + 2) := by
  have h1 : cartanRowSum (n + 2) (i + 1) (n + 2)
      = cartanRowSum (n + 2) (i + 1) (n + 1) + cartanEntry (n + 2) (i + 1) (n + 1) := rfl
  have h2 := row_inner_upto n i hi n (le_refl n)
  have h3 := entry_col_last n (i + 1) (by omega)
  omega

theorem aux_upto (n : ℕ) :
    ∀ m : ℕ, m ≤ n →
      cartanSumAux (n + 2) (m + 1) = cartanSumAux n m + m * (n + 2) + (n + 2) := by
  intro m
  induction m with
  | zero =>
    intro _
    have h1 : cartanSumAux (n + 2) (0 + 1)
        = cartanSumAux (n + 2) 0 + cartanRowSum (n + 2) 0 (n + 2) := rfl
    have h2 : cartanSumAux (n + 2) 0 = 0 := rfl
    have h3 : cartanSumAux n 0 = 0 := rfl
    have h4 := row_first_upto n (n + 2) (le_refl _)
    omega
  | succ m ih =>
    intro h
    have h1 : cartanSumAux (n + 2) (m + 1 + 1)
        = cartanSumAux (n + 2) (m + 1) + cartanRowSum (n + 2) (m + 1) (n + 2) := rfl
    have h2 := ih (by omega)
    have h3 := row_inner n m (by omega)
    have h4 : cartanSumAux n (m + 1) = cartanSumAux n m + cartanRowSum n m n := rfl
    rw [h1, h2, h3, h4]
    ring

theorem peel (n : ℕ) : cartanSum (n + 2) = cartanSum n + (n + 2) * (n + 2) := by
  have h1 : cartanSum (n + 2)
      = cartanSumAux (n + 2) (n + 1) + cartanRowSum (n + 2) (n + 1) (n + 2) := rfl
  have h2 := aux_upto n n (le_refl n)
  have h3 := row_last_upto n (n + 2) (le_refl _)
  have h4 : cartanSum n = cartanSumAux n n := rfl
  rw [h1, h2, h3, h4]
  ring

theorem cartan_pair (n : ℕ) :
    6 * cartanSum n = n * (n + 1) * (n + 2) ∧
      6 * cartanSum (n + 1) = (n + 1) * (n + 1 + 1) * (n + 1 + 2) := by
  induction n with
  | zero => exact ⟨by decide, by decide⟩
  | succ n ih =>
    refine ⟨ih.2, ?_⟩
    have h : cartanSum (n + 1 + 1) = cartanSum n + (n + 2) * (n + 2) := peel n
    have h1 := ih.1
    rw [h]
    generalize cartanSum n = c at h1
    calc 6 * (c + (n + 2) * (n + 2))
        = 6 * c + 6 * ((n + 2) * (n + 2)) := by ring
      _ = n * (n + 1) * (n + 2) + 6 * ((n + 2) * (n + 2)) := by rw [h1]
      _ = (n + 1 + 1) * (n + 1 + 1 + 1) * (n + 1 + 1 + 2) := by ring

theorem cartan :
    ∀ n : Nat, 6 * cartanSum n = n * (n + 1) * (n + 2) :=
  fun n => (cartan_pair n).1

end LabC

namespace LabW
open OMA.S_mo_354615

/-- value of a word in two elements of a library ring (false gives x, true gives y) -/
def ev {A : Type} [Ring A] (x y : A) : List Bool → A
  | [] => 1
  | false :: rest => x * ev x y rest
  | true :: rest => y * ev x y rest

/-- the additive span of x^k and of the x^a * s * x^b with a + b + 1 = k -/
inductive InW {A : Type} [Ring A] (x s : A) : ℕ → A → Prop
  | zero (k : ℕ) : InW x s k 0
  | add {k : ℕ} {a b : A} : InW x s k a → InW x s k b → InW x s k (a + b)
  | neg {k : ℕ} {a : A} : InW x s k a → InW x s k (-a)
  | pw (k : ℕ) : InW x s k (x ^ k)
  | gen (a b : ℕ) : InW x s (a + b + 1) (x ^ a * s * x ^ b)

theorem inW_recast {A : Type} [Ring A] {x s : A} {k k' : ℕ} {r r' : A}
    (h : InW x s k r) (hk : k = k') (hr : r = r') : InW x s k' r' := by
  subst hk
  subst hr
  exact h

theorem pow_zero_of_three {A : Type} [Ring A] {x : A} (hx : x * x * x = 0)
    (n : ℕ) (hn : 3 ≤ n) : x ^ n = 0 := by
  have h3 : x ^ 3 = 0 := by
    rw [pow_succ, pow_two]
    exact hx
  have hn' : n = 3 + (n - 3) := by omega
  rw [hn', pow_add, h3, zero_mul]

theorem ha_of {A : Type} [Ring A] {x y : A} (hx : x * x * x = 0) (hy : y * y * y = 0)
    (hs : (x + y) * (x + y) = 0) :
    (x + y) * x * (x + y) = (x + y) * x * x + x * (x + y) * x + x * x * (x + y) := by
  have key : (x + y) * x * (x + y)
      = (x + y) * x * x + x * (x + y) * x + x * x * (x + y)
        + (y * ((x + y) * (x + y)) - y * y * y - (x + y) * (x + y) * x - x * x * x) := by
    noncomm_ring
  rw [key, hs, hy, hx]
  simp only [mul_zero, zero_mul, sub_zero, add_zero]

theorem hb_of {A : Type} [Ring A] {x s : A} (hss : s * s = 0) (hx : x * x * x = 0)
    (ha : s * x * s = s * x * x + x * s * x + x * x * s) :
    s * x * x * s = -(x * s * x * x + x * x * s * x) := by
  have hD : s * x * s - (s * x * x + x * s * x + x * x * s) = 0 := sub_eq_zero.mpr ha
  have key : s * x * x * s
      = -(x * s * x * x + x * x * s * x)
        + (s * s * x * s - s * s * x * x - s * (x * x * x)
            - s * (s * x * s - (s * x * x + x * s * x + x * x * s))
            - (s * x * s - (s * x * x + x * s * x + x * x * s)) * x) := by
    noncomm_ring
  rw [key, hD, hss, hx]
  simp only [mul_zero, zero_mul, sub_zero, add_zero]

theorem inW_mul_x {A : Type} [Ring A] {x s : A} {k : ℕ} {r : A}
    (h : InW x s k r) : InW x s (k + 1) (x * r) := by
  induction h with
  | zero k => exact inW_recast (InW.zero (k + 1)) rfl (mul_zero x).symm
  | add _ _ iha ihb => exact inW_recast (InW.add iha ihb) rfl (mul_add _ _ _).symm
  | neg _ ih => exact inW_recast (InW.neg ih) rfl (mul_neg _ _).symm
  | pw k => exact inW_recast (InW.pw (k + 1)) rfl (pow_succ' x k)
  | gen a b =>
    exact inW_recast (InW.gen (a + 1) b) (by omega) (by simp only [pow_succ', mul_assoc])

theorem inW_mul_s {A : Type} [Ring A] {x s : A} (hss : s * s = 0)
    (hx3 : ∀ n : ℕ, 3 ≤ n → x ^ n = 0)
    (ha : s * x * s = s * x * x + x * s * x + x * x * s)
    (hb : s * x * x * s = -(x * s * x * x + x * x * s * x))
    {k : ℕ} {r : A} (h : InW x s k r) : InW x s (k + 1) (s * r) := by
  induction h with
  | zero k => exact inW_recast (InW.zero (k + 1)) rfl (mul_zero s).symm
  | add _ _ iha ihb => exact inW_recast (InW.add iha ihb) rfl (mul_add _ _ _).symm
  | neg _ ih => exact inW_recast (InW.neg ih) rfl (mul_neg _ _).symm
  | pw k => exact inW_recast (InW.gen 0 k) (by omega) (by rw [pow_zero, one_mul])
  | gen a b =>
    obtain rfl | rfl | rfl | h3 : a = 0 ∨ a = 1 ∨ a = 2 ∨ 3 ≤ a := by omega
    · exact inW_recast (InW.zero _) rfl
        (by rw [pow_zero, one_mul, ← mul_assoc, hss, zero_mul])
    · have e : x ^ 0 * s * x ^ (b + 1 + 1) + x ^ 1 * s * x ^ (b + 1) + x ^ 2 * s * x ^ b
          = s * (x ^ 1 * s * x ^ b) := by
        have e' : s * (x ^ 1 * s * x ^ b) = s * x * s * x ^ b := by
          rw [pow_one]
          simp only [mul_assoc]
        rw [e', ha]
        simp only [pow_succ', pow_zero, one_mul, mul_one, add_mul, mul_assoc]
      exact inW_recast
        (InW.add
          (InW.add
            (inW_recast (InW.gen 0 (b + 1 + 1)) (by omega : 0 + (b + 1 + 1) + 1 = b + 3) rfl)
            (inW_recast (InW.gen 1 (b + 1)) (by omega : 1 + (b + 1) + 1 = b + 3) rfl))
          (inW_recast (InW.gen 2 b) (by omega : 2 + b + 1 = b + 3) rfl))
        (by omega) e
    · have e : -(x ^ 1 * s * x ^ (b + 1 + 1) + x ^ 2 * s * x ^ (b + 1))
          = s * (x ^ 2 * s * x ^ b) := by
        have e' : s * (x ^ 2 * s * x ^ b) = s * x * x * s * x ^ b := by
          rw [pow_two]
          simp only [mul_assoc]
        rw [e', hb]
        simp only [pow_succ', pow_zero, mul_one, add_mul, neg_mul, mul_assoc]
      exact inW_recast
        (InW.neg
          (InW.add
            (inW_recast (InW.gen 1 (b + 1 + 1)) (by omega : 1 + (b + 1 + 1) + 1 = b + 4) rfl)
            (inW_recast (InW.gen 2 (b + 1)) (by omega : 2 + (b + 1) + 1 = b + 4) rfl)))
        (by omega) e
    · exact inW_recast (InW.zero _) rfl
        (by rw [hx3 a h3, zero_mul, zero_mul, mul_zero])

theorem inW_zero_of_six {A : Type} [Ring A] {x s : A}
    (hx3 : ∀ n : ℕ, 3 ≤ n → x ^ n = 0)
    {k : ℕ} {r : A} (h : InW x s k r) : 6 ≤ k → r = 0 := by
  induction h with
  | zero k => intro _; rfl
  | add _ _ iha ihb => intro hk; rw [iha hk, ihb hk, add_zero]
  | neg _ ih => intro hk; rw [ih hk, neg_zero]
  | pw k => intro hk; exact hx3 k (by omega)
  | gen a b =>
    intro hk
    rcases (by omega : 3 ≤ a ∨ 3 ≤ b) with h | h
    · rw [hx3 a h, zero_mul, zero_mul]
    · rw [hx3 b h, mul_zero]

theorem ev_mem {A : Type} [Ring A] (x y : A) (hx : x * x * x = 0) (hy : y * y * y = 0)
    (hs : (x + y) * (x + y) = 0) (w : List Bool) :
    InW x (x + y) w.length (ev x y w) := by
  have hx3 : ∀ n : ℕ, 3 ≤ n → x ^ n = 0 := pow_zero_of_three hx
  have ha := ha_of hx hy hs
  have hb := hb_of hs hx ha
  induction w with
  | nil => exact inW_recast (InW.pw 0) rfl (pow_zero x)
  | cons b t ih =>
    cases b with
    | false =>
      show InW x (x + y) (t.length + 1) (x * ev x y t)
      exact inW_mul_x ih
    | true =>
      show InW x (x + y) (t.length + 1) (y * ev x y t)
      exact inW_recast (InW.add (inW_mul_s hs hx3 ha hb ih) (InW.neg (inW_mul_x ih))) rfl
        (by rw [add_mul]; abel)

theorem words_ring {A : Type} [Ring A] (x y : A) (hx : x * x * x = 0) (hy : y * y * y = 0)
    (hs : (x + y) * (x + y) = 0) (w : List Bool) (hw : w.length = 6) : ev x y w = 0 :=
  inW_zero_of_six (pow_zero_of_three hx) (ev_mem x y hx hy hs w) (by omega)

theorem words :
    ∀ (R : AssocRing) (x y : R.carrier),
      R.mul (R.mul x x) x = R.zero →
      R.mul (R.mul y y) y = R.zero →
      R.mul (R.add x y) (R.add x y) = R.zero →
      ∀ w : List Bool, w.length = 6 → evalWord2 R x y w = R.zero := by
  intro R x y hx hy hs w hw
  have key : ∀ v : List Bool,
      evalWord2 R x y v = @ev R.carrier (LabS.ringOf R) x y v := by
    intro v
    induction v with
    | nil => rfl
    | cons b t ih =>
      cases b with
      | false => exact congrArg (R.mul x) ih
      | true => exact congrArg (R.mul y) ih
  exact (key w).trans (@words_ring R.carrier (LabS.ringOf R) x y hx hy hs w hw)

end LabW

namespace LabQ
open OMA.S_mo_354615

/-- zero times anything is zero in a hand-rolled ring -/
theorem zmul (R : AssocRing) (a : R.carrier) : R.mul R.zero a = R.zero := by
  let _ := LabS.ringOf R
  exact (zero_mul a : (0 : R.carrier) * a = 0)

/-- anything times zero is zero in a hand-rolled ring -/
theorem mulz (R : AssocRing) (a : R.carrier) : R.mul a R.zero = R.zero := by
  let _ := LabS.ringOf R
  exact (mul_zero a : a * (0 : R.carrier) = 0)

/-- if (b f)^2 = 0 then (f b)^3 = 0 -/
theorem cube_of_sq {A : Type} [Ring A] (f b : A) (h : (b * f) * (b * f) = 0) :
    ((f * b) * (f * b)) * (f * b) = 0 := by
  have e : ((f * b) * (f * b)) * (f * b) = f * ((b * f) * (b * f)) * b := by
    simp only [mul_assoc]
  rw [e, h, mul_zero, zero_mul]

/-- the same in a hand-rolled ring -/
theorem cube_of_sq' (R : AssocRing) (f b : R.carrier)
    (h : R.mul (R.mul b f) (R.mul b f) = R.zero) :
    R.mul (R.mul (R.mul f b) (R.mul f b)) (R.mul f b) = R.zero := by
  let _ := LabS.ringOf R
  exact cube_of_sq f b h

/-! the case n = 2 -/

theorem pre2_0 {R : AssocRing} (φ : QuiverAlgHom 2 R) :
    preprojElem φ ⟨0, by omega⟩ =
      R.add (R.mul (φ.fwdVal 0 (by omega)) (φ.bwdVal 0 (by omega))) R.zero := rfl

theorem pre2_1 {R : AssocRing} (φ : QuiverAlgHom 2 R) :
    preprojElem φ ⟨1, by omega⟩ =
      R.add R.zero (R.mul (φ.bwdVal 0 (by omega)) (φ.fwdVal 0 (by omega))) := rfl

/-- two steps of a valid path in Q_2 return to the start vertex and give f b or b f -/
theorem two2 {R : AssocRing} (φ : QuiverAlgHom 2 R) {u v : Fin 2} {a b : ArrowAn 2}
    {rest : List (ArrowAn 2)} (h : IsValidPath u v (a :: b :: rest)) :
    IsValidPath u v rest ∧
      ((u.val = 0 ∧ evalPath φ u (a :: b :: rest) =
          R.mul (R.mul (φ.fwdVal 0 (by omega)) (φ.bwdVal 0 (by omega))) (evalPath φ u rest)) ∨
       (u.val = 1 ∧ evalPath φ u (a :: b :: rest) =
          R.mul (R.mul (φ.bwdVal 0 (by omega)) (φ.fwdVal 0 (by omega))) (evalPath φ u rest))) := by
  have h1 : a.src = u ∧ b.src = a.tgt ∧ IsValidPath b.tgt v rest := h
  obtain ⟨hs, hb, ht⟩ := h1
  cases a with
  | fwd i hi =>
    have hi0 : i = 0 := by omega
    subst hi0
    cases b with
    | fwd j hj =>
      exfalso
      have hj1 : j = 0 + 1 := congrArg Fin.val hb
      omega
    | bwd j hj =>
      have hj0 : j = 0 := by omega
      subst hj0
      subst hs
      exact ⟨ht, Or.inl ⟨rfl, (R.mul_assoc _ _ _).symm⟩⟩
  | bwd i hi =>
    have hi0 : i = 0 := by omega
    subst hi0
    cases b with
    | fwd j hj =>
      have hj0 : j = 0 := by omega
      subst hj0
      subst hs
      exact ⟨ht, Or.inr ⟨rfl, (R.mul_assoc _ _ _).symm⟩⟩
    | bwd j hj =>
      exfalso
      have hj1 : j + 1 = 0 := congrArg Fin.val hb
      omega

theorem b2 :
    ∀ (R : AssocRing) (φ : QuiverAlgHom 2 R),
      SatisfiesP2 φ →
      ∀ (u v : Fin 2) (w : List (ArrowAn 2)),
        IsValidPath u v w → 4 ≤ w.length → evalPath φ u w = R.zero := by
  intro R φ hP u v w hw hlen
  have h0 : R.mul (R.mul (φ.fwdVal 0 (by omega)) (φ.bwdVal 0 (by omega)))
      (R.mul (φ.fwdVal 0 (by omega)) (φ.bwdVal 0 (by omega))) = R.zero := by
    have h := hP ⟨0, by omega⟩
    rw [pre2_0, R.add_zero] at h
    exact h
  have h1 : R.mul (R.mul (φ.bwdVal 0 (by omega)) (φ.fwdVal 0 (by omega)))
      (R.mul (φ.bwdVal 0 (by omega)) (φ.fwdVal 0 (by omega))) = R.zero := by
    have h := hP ⟨1, by omega⟩
    rw [pre2_1, R.zero_add] at h
    exact h
  match w, hw, hlen with
  | [], _, hlen => exact absurd hlen (by show ¬ 4 ≤ 0; omega)
  | [_], _, hlen => exact absurd hlen (by show ¬ 4 ≤ 1; omega)
  | [_, _], _, hlen => exact absurd hlen (by show ¬ 4 ≤ 2; omega)
  | [_, _, _], _, hlen => exact absurd hlen (by show ¬ 4 ≤ 3; omega)
  | a1 :: a2 :: a3 :: a4 :: rest, hw, _ =>
    obtain ⟨hw2, hA⟩ := two2 φ hw
    obtain ⟨_, hB⟩ := two2 φ hw2
    rcases hA with ⟨hu, hA⟩ | ⟨hu, hA⟩
    · rcases hB with ⟨_, hB⟩ | ⟨hu', _⟩
      · rw [hA, hB, ← R.mul_assoc, h0]
        exact zmul R _
      · omega
    · rcases hB with ⟨hu', _⟩ | ⟨_, hB⟩
      · omega
      · rw [hA, hB, ← R.mul_assoc, h1]
        exact zmul R _

/-! the case n = 3 -/

/-- the middle vertex of Q_3 -/
abbrev v1 : Fin 3 := ⟨1, by omega⟩

/-- the loop 1 → 2 → 1 -/
abbrev X3 {R : AssocRing} (φ : QuiverAlgHom 3 R) : R.carrier :=
  R.mul (φ.fwdVal 1 (by omega)) (φ.bwdVal 1 (by omega))

/-- the loop 1 → 0 → 1 -/
abbrev Y3 {R : AssocRing} (φ : QuiverAlgHom 3 R) : R.carrier :=
  R.mul (φ.bwdVal 0 (by omega)) (φ.fwdVal 0 (by omega))

theorem pre3_0 {R : AssocRing} (φ : QuiverAlgHom 3 R) :
    preprojElem φ ⟨0, by omega⟩ =
      R.add (R.mul (φ.fwdVal 0 (by omega)) (φ.bwdVal 0 (by omega))) R.zero := rfl

theorem pre3_1 {R : AssocRing} (φ : QuiverAlgHom 3 R) :
    preprojElem φ ⟨1, by omega⟩ = R.add (X3 φ) (Y3 φ) := rfl

theorem pre3_2 {R : AssocRing} (φ : QuiverAlgHom 3 R) :
    preprojElem φ ⟨2, by omega⟩ =
      R.add R.zero (R.mul (φ.bwdVal 1 (by omega)) (φ.fwdVal 1 (by omega))) := rfl

theorem x_cube {R : AssocRing} (φ : QuiverAlgHom 3 R) (hP : SatisfiesP2 φ) :
    R.mul (R.mul (X3 φ) (X3 φ)) (X3 φ) = R.zero := by
  have h := hP ⟨2, by omega⟩
  rw [pre3_2, R.zero_add] at h
  exact cube_of_sq' R _ _ h

theorem y_cube {R : AssocRing} (φ : QuiverAlgHom 3 R) (hP : SatisfiesP2 φ) :
    R.mul (R.mul (Y3 φ) (Y3 φ)) (Y3 φ) = R.zero := by
  have h := hP ⟨0, by omega⟩
  rw [pre3_0, R.add_zero] at h
  exact cube_of_sq' R _ _ h

theorem xy_sq {R : AssocRing} (φ : QuiverAlgHom 3 R) (hP : SatisfiesP2 φ) :
    R.mul (R.add (X3 φ) (Y3 φ)) (R.add (X3 φ) (Y3 φ)) = R.zero := by
  have h := hP ⟨1, by omega⟩
  rw [pre3_1] at h
  exact h

/-- two steps of a valid path from the middle vertex of Q_3 return to it and give X or Y -/
theorem two3 {R : AssocRing} (φ : QuiverAlgHom 3 R) {v : Fin 3} {a b : ArrowAn 3}
    {rest : List (ArrowAn 3)} (h : IsValidPath v1 v (a :: b :: rest)) :
    IsValidPath v1 v rest ∧
      (evalPath φ v1 (a :: b :: rest) = R.mul (X3 φ) (evalPath φ v1 rest) ∨
       evalPath φ v1 (a :: b :: rest) = R.mul (Y3 φ) (evalPath φ v1 rest)) := by
  have h1 : a.src = v1 ∧ b.src = a.tgt ∧ IsValidPath b.tgt v rest := h
  obtain ⟨hs, hb, ht⟩ := h1
  cases a with
  | fwd i hi =>
    have hi1 : i = 1 := congrArg Fin.val hs
    subst hi1
    cases b with
    | fwd j hj =>
      exfalso
      have hj1 : j = 1 + 1 := congrArg Fin.val hb
      omega
    | bwd j hj =>
      have hj1 : j + 1 = 1 + 1 := congrArg Fin.val hb
      have hj2 : j = 1 := by omega
      subst hj2
      exact ⟨ht, Or.inl (R.mul_assoc _ _ _).symm⟩
  | bwd i hi =>
    have hi1 : i + 1 = 1 := congrArg Fin.val hs
    have hi0 : i = 0 := by omega
    subst hi0
    cases b with
    | fwd j hj =>
      have hj0 : j = 0 := congrArg Fin.val hb
      subst hj0
      exact ⟨ht, Or.inr (R.mul_assoc _ _ _).symm⟩
    | bwd j hj =>
      exfalso
      have hj1 : j + 1 = 0 := congrArg Fin.val hb
      omega

/-- a valid path of length at least 2k from the middle vertex of Q_3 starts with a word of
length k in X and Y -/
theorem words3 {R : AssocRing} (φ : QuiverAlgHom 3 R) (v : Fin 3) :
    ∀ (k : Nat) (w : List (ArrowAn 3)), IsValidPath v1 v w → 2 * k ≤ w.length →
      ∃ (word : List Bool) (r : R.carrier), word.length = k ∧
        evalPath φ v1 w = R.mul (evalWord2 R (X3 φ) (Y3 φ) word) r := by
  intro k
  induction k with
  | zero =>
    intro w _ _
    exact ⟨[], evalPath φ v1 w, rfl, (R.one_mul _).symm⟩
  | succ k ih =>
    intro w hw hlen
    match w, hw, hlen with
    | [], _, hlen => exact absurd hlen (by show ¬ 2 * (k + 1) ≤ 0; omega)
    | [_], _, hlen => exact absurd hlen (by show ¬ 2 * (k + 1) ≤ 1; omega)
    | a :: b :: rest, hw, hlen =>
      obtain ⟨hrest, hev⟩ := two3 φ hw
      have hlen' : 2 * k ≤ rest.length := by
        have hl : 2 * (k + 1) ≤ rest.length + 1 + 1 := hlen
        omega
      obtain ⟨word, r, hwl, hr⟩ := ih rest hrest hlen'
      rcases hev with hev | hev
      · refine ⟨false :: word, r, congrArg Nat.succ hwl, ?_⟩
        rw [hev, hr]
        exact (R.mul_assoc _ _ _).symm
      · refine ⟨true :: word, r, congrArg Nat.succ hwl, ?_⟩
        rw [hev, hr]
        exact (R.mul_assoc _ _ _).symm

theorem b3
    (hW : ∀ (R : AssocRing) (x y : R.carrier),
          R.mul (R.mul x x) x = R.zero →
          R.mul (R.mul y y) y = R.zero →
          R.mul (R.add x y) (R.add x y) = R.zero →
          ∀ w : List Bool, w.length = 6 → evalWord2 R x y w = R.zero) :
    ∀ (R : AssocRing) (φ : QuiverAlgHom 3 R),
      SatisfiesP2 φ →
      ∀ (u v : Fin 3) (w : List (ArrowAn 3)),
        IsValidPath u v w → 13 ≤ w.length → evalPath φ u w = R.zero := by
  intro R φ hP u v w hw hlen
  have key : ∀ (w : List (ArrowAn 3)), IsValidPath v1 v w → 12 ≤ w.length →
      evalPath φ v1 w = R.zero := by
    intro w hw hlen
    obtain ⟨word, r, hwl, hr⟩ := words3 φ v 6 w hw (by omega)
    rw [hr, hW R (X3 φ) (Y3 φ) (x_cube φ hP) (y_cube φ hP) (xy_sq φ hP) word hwl]
    exact zmul R r
  match w, hw, hlen with
  | [], _, hlen => exact absurd hlen (by show ¬ 13 ≤ 0; omega)
  | a :: rest, hw, hlen =>
    have h1 : a.src = u ∧ IsValidPath a.tgt v rest := hw
    obtain ⟨hs, ht⟩ := h1
    have hlen' : 12 ≤ rest.length := by
      have hl : 13 ≤ rest.length + 1 := hlen
      omega
    cases a with
    | fwd i hi =>
      have hi' : i = 0 ∨ i = 1 := by omega
      rcases hi' with rfl | rfl
      · show R.mul (φ.fwdVal 0 hi) (evalPath φ v1 rest) = R.zero
        rw [key rest ht hlen']
        exact mulz R _
      · subst hs
        exact key _ hw (Nat.le_succ_of_le hlen')
    | bwd i hi =>
      have hi' : i = 0 ∨ i = 1 := by omega
      rcases hi' with rfl | rfl
      · subst hs
        exact key _ hw (Nat.le_succ_of_le hlen')
      · show R.mul (φ.bwdVal 1 hi) (evalPath φ v1 rest) = R.zero
        rw [key rest ht hlen']
        exact mulz R _

end LabQ

namespace LabM
open OMA.S_mo_354615

/-- six by six integer matrices -/
abbrev MZ : Type := Matrix (Fin 6) (Fin 6) ℤ

/-- integer matrix unit: 1 at position (a, b), 0 elsewhere -/
def E (a b : Fin 6) : MZ := Matrix.of fun i j => if i = a ∧ j = b then 1 else 0

/-- vertex idempotents: blocks {0}, {1,2}, {3,4}, {5}, nothing from vertex 4 on -/
def zI (v : ℕ) : MZ :=
  if v = 0 then E 0 0 else if v = 1 then E 1 1 + E 2 2 else if v = 2 then E 3 3 + E 4 4
  else if v = 3 then E 5 5 else 0

/-- forward arrows i to i+1 -/
def zF (i : ℕ) : MZ :=
  if i = 0 then E 0 1 else if i = 1 then E 1 3 + E 2 4 else if i = 2 then -E 4 5 else 0

/-- backward arrows i+1 to i -/
def zB (i : ℕ) : MZ :=
  if i = 0 then -E 2 0 else if i = 1 then E 3 2 + E 4 1 else if i = 2 then E 5 3 else 0

/-- left summand of the preprojective element at vertex v -/
def zL (v : ℕ) : MZ := if 0 < v then zB (v - 1) * zF (v - 1) else 0

/-- the preprojective element at vertex v -/
def zP (v : ℕ) : MZ := zF v * zB v + zL v

/-- the value of the loop fwd 1, bwd 1 -/
def zX : MZ := E 1 2 + E 2 1

theorem zI_ge (v : ℕ) (h : 4 ≤ v) : zI v = 0 := by
  have h0 : ¬ v = 0 := by omega
  have h1 : ¬ v = 1 := by omega
  have h2 : ¬ v = 2 := by omega
  have h3 : ¬ v = 3 := by omega
  unfold zI
  rw [if_neg h0, if_neg h1, if_neg h2, if_neg h3]

theorem zF_ge (i : ℕ) (h : 3 ≤ i) : zF i = 0 := by
  have h0 : ¬ i = 0 := by omega
  have h1 : ¬ i = 1 := by omega
  have h2 : ¬ i = 2 := by omega
  unfold zF
  rw [if_neg h0, if_neg h1, if_neg h2]

theorem zB_ge (i : ℕ) (h : 3 ≤ i) : zB i = 0 := by
  have h0 : ¬ i = 0 := by omega
  have h1 : ¬ i = 1 := by omega
  have h2 : ¬ i = 2 := by omega
  unfold zB
  rw [if_neg h0, if_neg h1, if_neg h2]

theorem zI_sq_small : ∀ u : ℕ, u < 4 → zI u * zI u = zI u := by decide +kernel

theorem zI_ne_small : ∀ u : ℕ, u < 4 → ∀ v : ℕ, v < 4 → u ≠ v → zI u * zI v = 0 := by
  decide +kernel

theorem src_tgt_small : ∀ i : ℕ, i < 3 →
    zI i * zF i = zF i ∧ zF i * zI (i + 1) = zF i ∧
      zI (i + 1) * zB i = zB i ∧ zB i * zI i = zB i := by
  decide +kernel

theorem zP_sq_small : ∀ v : ℕ, v < 4 → zP v * zP v = 0 := by decide +kernel

theorem loop_small :
    zF 1 * (zB 1 * zI 1) = zX ∧ zF 1 * (zB 1 * zX) = zI 1 ∧ zI 1 1 1 = 1 ∧ zX 1 2 = 1 := by
  decide +kernel

theorem zI_sq (u : ℕ) : zI u * zI u = zI u := by
  by_cases h : u < 4
  · exact zI_sq_small u h
  · rw [zI_ge u (by omega)]
    exact mul_zero _

theorem zI_ne (u v : ℕ) (h : u ≠ v) : zI u * zI v = 0 := by
  by_cases hu : u < 4
  · by_cases hv : v < 4
    · exact zI_ne_small u hu v hv h
    · rw [zI_ge v (by omega)]
      exact mul_zero _
  · rw [zI_ge u (by omega)]
    exact zero_mul _

theorem fwd_src (i : ℕ) : zI i * zF i = zF i := by
  by_cases h : i < 3
  · exact (src_tgt_small i h).1
  · rw [zF_ge i (by omega)]
    exact mul_zero _

theorem fwd_tgt (i : ℕ) : zF i * zI (i + 1) = zF i := by
  by_cases h : i < 3
  · exact (src_tgt_small i h).2.1
  · rw [zF_ge i (by omega)]
    exact zero_mul _

theorem bwd_src (i : ℕ) : zI (i + 1) * zB i = zB i := by
  by_cases h : i < 3
  · exact (src_tgt_small i h).2.2.1
  · rw [zB_ge i (by omega)]
    exact mul_zero _

theorem bwd_tgt (i : ℕ) : zB i * zI i = zB i := by
  by_cases h : i < 3
  · exact (src_tgt_small i h).2.2.2
  · rw [zB_ge i (by omega)]
    exact zero_mul _

theorem zP_sq (v : ℕ) : zP v * zP v = 0 := by
  by_cases h : v < 4
  · exact zP_sq_small v h
  · have hpos : 0 < v := by omega
    have h0 : zP v = 0 := by
      unfold zP zL
      rw [zF_ge v (by omega), if_pos hpos, zB_ge (v - 1) (by omega), zero_mul, zero_mul, add_zero]
    rw [h0]
    exact mul_zero _

/-- entrywise cast of an integer matrix into a ring, as a ring homomorphism -/
def cz (A : Type) [Ring A] : MZ →+* Matrix (Fin 6) (Fin 6) A := (Int.castRingHom A).mapMatrix

theorem c_mul (A : Type) [Ring A] {P Q W : MZ} (h : P * Q = W) :
    cz A P * cz A Q = cz A W := by
  rw [← h, map_mul]

theorem c_mul_zero (A : Type) [Ring A] {P Q : MZ} (h : P * Q = 0) :
    cz A P * cz A Q = 0 := by
  rw [← map_mul, h, map_zero]

theorem c_mul3 (A : Type) [Ring A] {P Q T W : MZ} (h : P * (Q * T) = W) :
    cz A P * (cz A Q * cz A T) = cz A W := by
  rw [← h, map_mul, map_mul]

theorem c_entry (A : Type) [Ring A] (M : MZ) (i j : Fin 6) : cz A M i j = ((M i j : ℤ) : A) := rfl

theorem c_ne_zero (A : Type) [Ring A] (h1 : (1 : A) ≠ 0) (M : MZ) (i j : Fin 6) (hM : M i j = 1) :
    cz A M ≠ 0 := by
  intro h
  apply h1
  have h2 : cz A M i j = 0 := by
    rw [h]
    rfl
  rw [c_entry, hM, Int.cast_one] at h2
  exact h2

theorem c_pre (A : Type) [Ring A] (n v : ℕ) (hn : 4 ≤ n)
    [d1 : Decidable (v + 1 < n)] [d2 : Decidable (0 < v)] :
    (if _h : v + 1 < n then cz A (zF v) * cz A (zB v) else 0) +
      (if _h : 0 < v then cz A (zB (v - 1)) * cz A (zF (v - 1)) else 0) = cz A (zP v) := by
  have hr : (if _h : v + 1 < n then cz A (zF v) * cz A (zB v) else 0) = cz A (zF v * zB v) := by
    by_cases h : v + 1 < n
    · rw [dif_pos h, map_mul]
    · rw [dif_neg h, zF_ge v (by omega), zero_mul, map_zero]
  have hl : (if _h : 0 < v then cz A (zB (v - 1)) * cz A (zF (v - 1)) else 0) = cz A (zL v) := by
    by_cases h : 0 < v
    · rw [dif_pos h, zL, if_pos h, map_mul]
    · rw [dif_neg h, zL, if_neg h, map_zero]
  rw [hr, hl, ← map_add]
  rfl

/-- the realization of the double quiver in six by six matrices -/
def phi (n : ℕ) (R : AssocRing) : QuiverAlgHom n (LabS.matRing R 6) :=
  letI := LabS.ringOf R
  { idem := fun u => cz R.carrier (zI u.val)
    fwdVal := fun i _ => cz R.carrier (zF i)
    bwdVal := fun i _ => cz R.carrier (zB i)
    idem_mul := by
      intro u v
      by_cases h : u = v
      · subst h
        exact (c_mul R.carrier (zI_sq u.val)).trans (if_pos rfl).symm
      · exact (c_mul_zero R.carrier (zI_ne u.val v.val (fun h' => h (Fin.ext h')))).trans
          (if_neg h).symm
    fwd_src := fun i _ => c_mul R.carrier (fwd_src i)
    fwd_tgt := fun i _ => c_mul R.carrier (fwd_tgt i)
    bwd_src := fun i _ => c_mul R.carrier (bwd_src i)
    bwd_tgt := fun i _ => c_mul R.carrier (bwd_tgt i) }

theorem phi_p2 (n : ℕ) (hn : 4 ≤ n) (R : AssocRing) : SatisfiesP2 (phi n R) := by
  intro v
  have hp : preprojElem (phi n R) v = @cz R.carrier (LabS.ringOf R) (zP v.val) :=
    @c_pre R.carrier (LabS.ringOf R) n v.val hn _ _
  rw [hp]
  exact @c_mul_zero R.carrier (LabS.ringOf R) _ _ (zP_sq v.val)

theorem loop_valid (n : ℕ) (hn : 4 ≤ n) (h : 1 < n) (k : ℕ) :
    IsValidPath (⟨1, h⟩ : Fin n) ⟨1, h⟩ (loopAtOne n hn k) := by
  induction k with
  | zero => exact rfl
  | succ k ih => exact ⟨rfl, rfl, ih⟩

theorem loop_length (n : ℕ) (hn : 4 ≤ n) (k : ℕ) : (loopAtOne n hn k).length = 2 * k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    show (loopAtOne n hn k).length + 1 + 1 = 2 * (k + 1)
    omega

theorem loop_val (n : ℕ) (hn : 4 ≤ n) (h : 1 < n) (R : AssocRing) (k : ℕ) :
    evalPath (phi n R) ⟨1, h⟩ (loopAtOne n hn k) = @cz R.carrier (LabS.ringOf R) (zI 1) ∨
      evalPath (phi n R) ⟨1, h⟩ (loopAtOne n hn k) = @cz R.carrier (LabS.ringOf R) zX := by
  induction k with
  | zero => exact Or.inl rfl
  | succ k ih =>
    have step : evalPath (phi n R) ⟨1, h⟩ (loopAtOne n hn (k + 1)) =
        (LabS.matRing R 6).mul ((phi n R).fwdVal 1 (by omega))
          ((LabS.matRing R 6).mul ((phi n R).bwdVal 1 (by omega))
            (evalPath (phi n R) ⟨1, h⟩ (loopAtOne n hn k))) := rfl
    rcases ih with ih | ih
    · right
      rw [step, ih]
      exact @c_mul3 R.carrier (LabS.ringOf R) _ _ _ _ loop_small.1
    · left
      rw [step, ih]
      exact @c_mul3 R.carrier (LabS.ringOf R) _ _ _ _ loop_small.2.1

theorem inf :
    ∀ (n : Nat) (hn : 4 ≤ n) (R : AssocRing),
      R.one ≠ R.zero →
      ∃ (S : AssocRing) (_ι : OMA.S_mo_354615.RingHom R S) (φ : QuiverAlgHom n S),
        SatisfiesP2 φ ∧
        ∀ k : Nat,
          IsValidPath ⟨1, by omega⟩ ⟨1, by omega⟩ (loopAtOne n hn k) ∧
          (loopAtOne n hn k).length = 2 * k ∧
          evalPath φ ⟨1, by omega⟩ (loopAtOne n hn k) ≠ S.zero := by
  intro n hn R h1
  have h1n : 1 < n := by omega
  have hne : ∀ (M : MZ) (i j : Fin 6), M i j = 1 →
      @cz R.carrier (LabS.ringOf R) M ≠ (LabS.matRing R 6).zero :=
    fun M i j hM => @c_ne_zero R.carrier (LabS.ringOf R) h1 M i j hM
  refine ⟨LabS.matRing R 6, LabS.scalarHom R 6, phi n R, phi_p2 n hn R,
    fun k => ⟨loop_valid n hn h1n k, loop_length n hn k, ?_⟩⟩
  intro hz
  rcases loop_val n hn h1n R k with h | h
  · exact hne (zI 1) 1 1 loop_small.2.2.1 (h.symm.trans hz)
  · exact hne zX 1 2 loop_small.2.2.2 (h.symm.trans hz)

end LabM

namespace LabN
open OMA.S_mo_354615

/-- 3 x 3 matrices over a library ring -/
abbrev M (A : Type) : Type := Matrix (Fin 3) (Fin 3) A

/-- matrix unit of size 3 over a library ring -/
abbrev E {A : Type} [Ring A] (a b : Fin 3) : M A := Matrix.single a b 1

theorem E_ne_zero {A : Type} [Ring A] (h : (1 : A) ≠ 0) (a b : Fin 3) :
    (E a b : M A) ≠ 0 := by
  intro H
  apply h
  have h2 := congrFun (congrFun H a) b
  simpa only [E, Matrix.single_apply_same, Matrix.zero_apply] using h2

/- The witness for the preprojective relation: E00, E11, E22, forward arrows E01, E12 -/

theorem idA_mul {A : Type} [Ring A] (u v : Fin 3) :
    (E u u : M A) * E v v = if u = v then E u u else 0 := by
  by_cases h : u = v
  · subst h
    simp only [E, Matrix.single_mul_single_same, mul_one, ↓reduceIte]
  · simp only [E, ne_eq, h, not_false_eq_true, Matrix.single_mul_single_of_ne, ↓reduceIte]

theorem fwA_src {A : Type} [Ring A] (i : ℕ) (hi : i + 1 < 3) :
    (E ⟨i, Nat.lt_of_succ_lt hi⟩ ⟨i, Nat.lt_of_succ_lt hi⟩ : M A)
      * E ⟨i, Nat.lt_of_succ_lt hi⟩ ⟨i + 1, hi⟩ = E ⟨i, Nat.lt_of_succ_lt hi⟩ ⟨i + 1, hi⟩ := by
  simp only [E, Matrix.single_mul_single_same, mul_one]

theorem fwA_tgt {A : Type} [Ring A] (i : ℕ) (hi : i + 1 < 3) :
    (E ⟨i, Nat.lt_of_succ_lt hi⟩ ⟨i + 1, hi⟩ : M A)
      * E ⟨i + 1, hi⟩ ⟨i + 1, hi⟩ = E ⟨i, Nat.lt_of_succ_lt hi⟩ ⟨i + 1, hi⟩ := by
  simp only [E, Matrix.single_mul_single_same, mul_one]

theorem zA_src {A : Type} [Ring A] (i : ℕ) (hi : i + 1 < 3) :
    (E ⟨i + 1, hi⟩ ⟨i + 1, hi⟩ : M A) * 0 = 0 :=
  mul_zero _

theorem zA_tgt {A : Type} [Ring A] (i : ℕ) (hi : i + 1 < 3) :
    (0 : M A) * E ⟨i, Nat.lt_of_succ_lt hi⟩ ⟨i, Nat.lt_of_succ_lt hi⟩ = 0 :=
  zero_mul _

/-- realization of the double quiver of type A_3 with all backward arrows zero -/
def phiA (R : AssocRing) : QuiverAlgHom 3 (LabS.matRing R 3) where
  idem := fun v => @E R.carrier (LabS.ringOf R) v v
  fwdVal := fun i hi => @E R.carrier (LabS.ringOf R) ⟨i, Nat.lt_of_succ_lt hi⟩ ⟨i + 1, hi⟩
  bwdVal := fun _ _ => (LabS.matRing R 3).zero
  idem_mul := @idA_mul R.carrier (LabS.ringOf R)
  fwd_src := @fwA_src R.carrier (LabS.ringOf R)
  fwd_tgt := @fwA_tgt R.carrier (LabS.ringOf R)
  bwd_src := @zA_src R.carrier (LabS.ringOf R)
  bwd_tgt := @zA_tgt R.carrier (LabS.ringOf R)

theorem phiA_P1 (R : AssocRing) : SatisfiesP1 (phiA R) := by
  let := LabS.ringOf R
  intro v
  fin_cases v
  · show (E 0 1 : M R.carrier) * 0 + 0 = (0 : M R.carrier)
    simp only [mul_zero, add_zero]
  · show (E 1 2 : M R.carrier) * 0 + 0 * (E 0 1 : M R.carrier) = (0 : M R.carrier)
    simp only [mul_zero, zero_mul, add_zero]
  · show (0 : M R.carrier) + 0 * (E 1 2 : M R.carrier) = (0 : M R.carrier)
    simp only [zero_mul, add_zero]

theorem keyA {A : Type} [Ring A] : (E 0 1 : M A) * (E 1 2 * E 2 2) = E 0 2 := by
  simp only [E, Matrix.single_mul_single_same, mul_one]

theorem phiA_path (R : AssocRing) (h1 : R.one ≠ R.zero) :
    evalPath (phiA R) ⟨0, by decide⟩ [ArrowAn.fwd 0 (by decide), ArrowAn.fwd 1 (by decide)]
      ≠ (LabS.matRing R 3).zero := by
  let := LabS.ringOf R
  intro H
  have H2 : (E 0 1 : M R.carrier) * ((E 1 2 : M R.carrier) * (E 2 2 : M R.carrier))
      = (0 : M R.carrier) := H
  rw [keyA] at H2
  exact E_ne_zero h1 0 2 H2

/- The witness for the squared relation: E00, E11 + E22, 0, arrows E02 and E10 -/

/-- idempotents of the second witness -/
def idB {A : Type} [Ring A] (v : Fin 3) : M A :=
  if v = 0 then E 0 0 else if v = 1 then E 1 1 + E 2 2 else 0

/-- forward arrows of the second witness -/
def fwB {A : Type} [Ring A] (i : ℕ) (_hi : i + 1 < 3) : M A :=
  if i = 0 then E 0 2 else 0

/-- backward arrows of the second witness -/
def bwB {A : Type} [Ring A] (i : ℕ) (_hi : i + 1 < 3) : M A :=
  if i = 0 then E 1 0 else 0

theorem idB_mul {A : Type} [Ring A] (u v : Fin 3) :
    (idB u : M A) * idB v = if u = v then idB u else 0 := by
  fin_cases u <;> fin_cases v <;> simp only
    [idB, E, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue, Fin.reduceEq, ↓reduceIte,
    one_ne_zero, zero_ne_one, ne_eq, not_false_eq_true, mul_add, add_mul, Matrix.single_mul_single_same,
    Matrix.single_mul_single_of_ne, mul_one, mul_zero, zero_mul, add_zero, zero_add]

theorem fwB_src {A : Type} [Ring A] (i : ℕ) (hi : i + 1 < 3) :
    (idB ⟨i, Nat.lt_of_succ_lt hi⟩ : M A) * fwB i hi = fwB i hi := by
  obtain rfl | rfl : i = 0 ∨ i = 1 := by omega
  · simp only [idB, Fin.zero_eta, Fin.isValue, ↓reduceIte, E, fwB, Matrix.single_mul_single_same, mul_one]
  · simp only [idB, Fin.mk_one, Fin.isValue, one_ne_zero, ↓reduceIte, fwB, mul_zero]

theorem fwB_tgt {A : Type} [Ring A] (i : ℕ) (hi : i + 1 < 3) :
    (fwB i hi : M A) * idB ⟨i + 1, hi⟩ = fwB i hi := by
  obtain rfl | rfl : i = 0 ∨ i = 1 := by omega
  · simp only [fwB, ↓reduceIte, E, Fin.isValue, idB, zero_add, Fin.mk_one, one_ne_zero, mul_add, ne_eq,
      Fin.reduceEq, not_false_eq_true, Matrix.single_mul_single_of_ne, Matrix.single_mul_single_same, mul_one]
  · simp only [fwB, one_ne_zero, ↓reduceIte, idB, Nat.reduceAdd, Fin.reduceFinMk, Fin.isValue, Fin.reduceEq,
      mul_zero]

theorem bwB_src {A : Type} [Ring A] (i : ℕ) (hi : i + 1 < 3) :
    (idB ⟨i + 1, hi⟩ : M A) * bwB i hi = bwB i hi := by
  obtain rfl | rfl : i = 0 ∨ i = 1 := by omega
  · simp only [idB, zero_add, Fin.mk_one, Fin.isValue, one_ne_zero, ↓reduceIte, E, bwB, add_mul,
      Matrix.single_mul_single_same, mul_one, ne_eq, Fin.reduceEq, not_false_eq_true,
      Matrix.single_mul_single_of_ne, add_zero]
  · simp only [idB, Nat.reduceAdd, Fin.reduceFinMk, Fin.isValue, Fin.reduceEq, ↓reduceIte, bwB, one_ne_zero,
      mul_zero]

theorem bwB_tgt {A : Type} [Ring A] (i : ℕ) (hi : i + 1 < 3) :
    (bwB i hi : M A) * idB ⟨i, Nat.lt_of_succ_lt hi⟩ = bwB i hi := by
  obtain rfl | rfl : i = 0 ∨ i = 1 := by omega
  · simp only [bwB, ↓reduceIte, E, Fin.isValue, idB, Fin.zero_eta, Matrix.single_mul_single_same, mul_one]
  · simp only [bwB, one_ne_zero, ↓reduceIte, idB, Fin.mk_one, Fin.isValue, E, zero_mul]

/-- realization of the double quiver of type A_3 whose preprojective element at the middle
vertex is a nonzero matrix unit of square zero -/
def phiB (R : AssocRing) : QuiverAlgHom 3 (LabS.matRing R 3) where
  idem := @idB R.carrier (LabS.ringOf R)
  fwdVal := @fwB R.carrier (LabS.ringOf R)
  bwdVal := @bwB R.carrier (LabS.ringOf R)
  idem_mul := @idB_mul R.carrier (LabS.ringOf R)
  fwd_src := @fwB_src R.carrier (LabS.ringOf R)
  fwd_tgt := @fwB_tgt R.carrier (LabS.ringOf R)
  bwd_src := @bwB_src R.carrier (LabS.ringOf R)
  bwd_tgt := @bwB_tgt R.carrier (LabS.ringOf R)

theorem keyB0 {A : Type} [Ring A] : (E 0 2 : M A) * E 1 0 + 0 = 0 := by
  simp only [E, Fin.isValue, ne_eq, Fin.reduceEq, not_false_eq_true, Matrix.single_mul_single_of_ne,
    add_zero]

theorem keyB1 {A : Type} [Ring A] : (0 : M A) * 0 + E 1 0 * E 0 2 = E 1 2 := by
  simp only [mul_zero, E, Matrix.single_mul_single_same, mul_one, zero_add]

theorem keyB1sq {A : Type} [Ring A] : (E 1 2 : M A) * E 1 2 = 0 := by
  simp only [E, Fin.isValue, ne_eq, Fin.reduceEq, not_false_eq_true, Matrix.single_mul_single_of_ne]

theorem phiB_p0 (R : AssocRing) :
    preprojElem (phiB R) ⟨0, by decide⟩ = (LabS.matRing R 3).zero := by
  let := LabS.ringOf R
  show (E 0 2 : M R.carrier) * (E 1 0 : M R.carrier) + 0 = (0 : M R.carrier)
  exact keyB0

theorem phiB_p1 (R : AssocRing) :
    preprojElem (phiB R) ⟨1, by decide⟩ = @E R.carrier (LabS.ringOf R) 1 2 := by
  let := LabS.ringOf R
  show (0 : M R.carrier) * 0 + (E 1 0 : M R.carrier) * (E 0 2 : M R.carrier) = (E 1 2 : M R.carrier)
  exact keyB1

theorem phiB_p2 (R : AssocRing) :
    preprojElem (phiB R) ⟨2, by decide⟩ = (LabS.matRing R 3).zero := by
  let := LabS.ringOf R
  show (0 : M R.carrier) + 0 * 0 = (0 : M R.carrier)
  simp only [mul_zero, add_zero]

theorem mat_zero_mul_zero (R : AssocRing) :
    (LabS.matRing R 3).mul (LabS.matRing R 3).zero (LabS.matRing R 3).zero
      = (LabS.matRing R 3).zero := by
  let := LabS.ringOf R
  show (0 : M R.carrier) * 0 = (0 : M R.carrier)
  exact mul_zero _

theorem phiB_P2 (R : AssocRing) : SatisfiesP2 (phiB R) := by
  intro v
  fin_cases v
  · show (LabS.matRing R 3).mul (preprojElem (phiB R) ⟨0, by decide⟩)
      (preprojElem (phiB R) ⟨0, by decide⟩) = (LabS.matRing R 3).zero
    rw [phiB_p0]
    exact mat_zero_mul_zero R
  · show (LabS.matRing R 3).mul (preprojElem (phiB R) ⟨1, by decide⟩)
      (preprojElem (phiB R) ⟨1, by decide⟩) = (LabS.matRing R 3).zero
    rw [phiB_p1]
    exact @keyB1sq R.carrier (LabS.ringOf R)
  · show (LabS.matRing R 3).mul (preprojElem (phiB R) ⟨2, by decide⟩)
      (preprojElem (phiB R) ⟨2, by decide⟩) = (LabS.matRing R 3).zero
    rw [phiB_p2]
    exact mat_zero_mul_zero R

theorem phiB_ne (R : AssocRing) (h1 : R.one ≠ R.zero) :
    preprojElem (phiB R) ⟨1, by decide⟩ ≠ (LabS.matRing R 3).zero := by
  rw [phiB_p1]
  exact @E_ne_zero R.carrier (LabS.ringOf R) h1 1 2

theorem wit :
    cartanSum 3 = 10 ∧
      cartanSum 4 = 20 ∧
      (∀ R : AssocRing, R.one ≠ R.zero →
        ∃ (S : AssocRing) (_ι : OMA.S_mo_354615.RingHom R S) (φ : QuiverAlgHom 3 S),
          SatisfiesP1 φ ∧
          evalPath φ ⟨0, by decide⟩ [ArrowAn.fwd 0 (by decide), ArrowAn.fwd 1 (by decide)] ≠ S.zero) ∧
      (∀ R : AssocRing, R.one ≠ R.zero →
        ∃ (S : AssocRing) (_ι : OMA.S_mo_354615.RingHom R S) (φ : QuiverAlgHom 3 S),
          SatisfiesP2 φ ∧
          preprojElem φ ⟨1, by decide⟩ ≠ S.zero) :=
  ⟨by decide, by decide,
    fun R h1 => ⟨LabS.matRing R 3, LabS.scalarHom R 3, phiA R, phiA_P1 R, phiA_path R h1⟩,
    fun R h1 => ⟨LabS.matRing R 3, LabS.scalarHom R 3, phiB R, phiB_P2 R, phiB_ne R h1⟩⟩

end LabN

namespace LabA
open OMA.S_mo_354615
theorem result : type_of% @OMA.S_mo_354615.main :=
  ⟨⟨LabJ.jn, LabC.cartan⟩, LabQ.b2, ⟨LabW.words, LabQ.b3 LabW.words⟩, LabM.inf, LabN.wit⟩
end LabA

theorem OMA.solution : type_of% @OMA.S_mo_354615.main := LabA.result
