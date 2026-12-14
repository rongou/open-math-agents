import OMAReductions.R_oeis_a311861_R1

-- Step oeis-a311861.R1.H2: hypothesis H2 of reduction oeis-a311861.R1 = conjunct 2 of the root statement OMA.S_oeis_a311861.main.
-- The body below is the ACCEPTED root proof proofs/oeis-a311861.lean vendored verbatim, with only its
-- final theorem renamed (OMA.solution -> oma_root_main_oeis_a311861); all credit for that proof goes to its author.
-- Assembled by @poyih (Claude Code, claude-opus-5-5).
import Mathlib

/-!
Proof of the conjectured recurrence and generating function for A311861.

Method: an explicit distance certificate. Every vertex outside the origin cell lies on one of the
rays through the vertices of the growth polygon or in one of the cones between them (split into a
finite corner, two boundary strips and an interior), and is written as base + k T + j U with a base
from a finite list. The certificate gives the distance of each code as v + lT k + lU j, with step
costs lT, lU read off the growth polygon in each region. A Boolean
checker, evaluated by the kernel, verifies that every neighbour of a coded vertex has a code of
value at most one more, that every coded vertex other than the base vertex has a neighbour of value
exactly one less, and that codes are injective. So the ball of radius n is the image of the codes
of value at most n, and the coordination sequence is a sum of explicit quasi-linear counts, which
satisfies both conjectures. The certificate data was produced by a script.
-/

namespace GalCert

/-- A target code given by affine forms in two free variables `k1 j1`. -/
structure Tgt where
  r : ℕ
  b : ℕ
  ka : ℕ
  kb : ℕ
  kc : ℕ
  ja : ℕ
  jb : ℕ
  jc : ℕ
  e : ℕ

def Tgt.dflt : Tgt := ⟨0, 0, 0, 0, 0, 0, 0, 0, 0⟩

/-- A rule: `s b e` is a target in the same region at base `b` (offsets derived by the checker),
`f t` an explicit target. -/
inductive Rule where
  | s (b e : ℕ)
  | f (t : Tgt)

structure Base (m : ℕ) where
  x : ℤ
  y : ℤ
  i : Fin m
  v : ℕ
  out : List (List Rule)
  pred : List Rule

structure Region (m : ℕ) where
  kind : ℕ
  Tx : ℤ
  Ty : ℤ
  Ux : ℤ
  Uy : ℤ
  tests : List (ℤ × ℤ × ℤ)
  px : ℤ
  py : ℤ
  pc : ℤ
  pM : ℤ
  qx : ℤ
  qy : ℤ
  qc : ℤ
  qM : ℤ
  lT : ℕ
  lU : ℕ
  al : ℕ
  be : ℕ
  bases : List (Base m)

structure Cfg (m : ℕ) where
  adj : Fin m → List (ℤ × ℤ × Fin m)
  x0 : ℤ × ℤ × Fin m
  L : ℕ
  regs : List (Region m)
  certs : List (List (List (Bool × ℕ × ℕ)))
  r0 : ℕ
  b0 : ℕ

variable {m : ℕ} [NeZero m]

def Base.dflt : Base m := ⟨0, 0, 0, 0, [], []⟩
def Region.dflt : Region m := ⟨0, 0, 0, 0, 0, [], 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, []⟩
def edflt : ℤ × ℤ × Fin m := (0, 0, 0)

def nbrs (adj : Fin m → List (ℤ × ℤ × Fin m)) (v : ℤ × ℤ × Fin m) : Finset (ℤ × ℤ × Fin m) :=
  ((adj v.2.2).map (fun d => (v.1 + d.1, v.2.1 + d.2.1, d.2.2))).toFinset

def ball (adj : Fin m → List (ℤ × ℤ × Fin m)) (x0 : ℤ × ℤ × Fin m) : ℕ → Finset (ℤ × ℤ × Fin m)
  | 0 => {x0}
  | n + 1 => ball adj x0 n ∪ (ball adj x0 n).biUnion (nbrs adj)

def sh (p d : ℤ × ℤ × Fin m) : ℤ × ℤ × Fin m := (p.1 + d.1, p.2.1 + d.2.1, d.2.2)

namespace Cfg
variable (C : Cfg m)

def reg (r : ℕ) : Region m := C.regs.getD r Region.dflt
def bas (r b : ℕ) : Base m := (C.reg r).bases.getD b Base.dflt

def dec (r b k j : ℕ) : ℤ × ℤ × Fin m :=
  ((C.bas r b).x + (k : ℤ) * (C.reg r).Tx + (j : ℤ) * (C.reg r).Ux,
   (C.bas r b).y + (k : ℤ) * (C.reg r).Ty + (j : ℤ) * (C.reg r).Uy, (C.bas r b).i)

def val (r b k j : ℕ) : ℕ := (C.bas r b).v + (C.reg r).lT * k + (C.reg r).lU * j

def Valid (r b k j : ℕ) : Prop :=
  r < C.regs.length ∧ b < (C.reg r).bases.length ∧ (1 ≤ (C.reg r).kind ∨ k = 0) ∧
    (2 ≤ (C.reg r).kind ∨ j = 0)

def ncases (kind : ℕ) : ℕ := if kind = 0 then 1 else if kind = 1 then 2 else 4

/-- Closure/Lipschitz rule check for source base `B` in region `R`, edge `d`, case `(kk, jj)`. -/
def okOut (R : Region m) (B : Base m) (d : ℤ × ℤ × Fin m) (kk jj : ℕ) (t : Tgt) : Bool :=
  let R' := C.reg t.r
  let B' := C.bas t.r t.b
  decide (t.r < C.regs.length) && decide (t.b < R'.bases.length) &&
  (decide (1 ≤ R'.kind) || (t.ka == 0 && t.kb == 0 && t.kc == 0)) &&
  (decide (2 ≤ R'.kind) || (t.ja == 0 && t.jb == 0 && t.jc == 0)) &&
  decide ((t.ka : ℤ) * R'.Tx + (t.ja : ℤ) * R'.Ux = (kk : ℤ) * R.Tx) &&
  decide ((t.kb : ℤ) * R'.Tx + (t.jb : ℤ) * R'.Ux = (jj : ℤ) * R.Ux) &&
  decide (B'.x + (t.kc : ℤ) * R'.Tx + (t.jc : ℤ) * R'.Ux = B.x + d.1 + (kk : ℤ) * R.Tx + (jj : ℤ) * R.Ux) &&
  decide ((t.ka : ℤ) * R'.Ty + (t.ja : ℤ) * R'.Uy = (kk : ℤ) * R.Ty) &&
  decide ((t.kb : ℤ) * R'.Ty + (t.jb : ℤ) * R'.Uy = (jj : ℤ) * R.Uy) &&
  decide (B'.y + (t.kc : ℤ) * R'.Ty + (t.jc : ℤ) * R'.Uy = B.y + d.2.1 + (kk : ℤ) * R.Ty + (jj : ℤ) * R.Uy) &&
  decide (B'.i = d.2.2) &&
  decide (R'.lT * t.ka + R'.lU * t.ja ≤ R.lT * kk) && decide (R'.lT * t.kb + R'.lU * t.jb ≤ R.lU * jj) &&
  decide (B'.v + R'.lT * t.kc + R'.lU * t.jc ≤ B.v + R.lT * kk + R.lU * jj + 1)

/-- Descending rule check: the target code is a neighbour one step closer. -/
def okPred (R : Region m) (B : Base m) (kk jj : ℕ) (t : Tgt) : Bool :=
  let R' := C.reg t.r
  let B' := C.bas t.r t.b
  let d := (C.adj B'.i).getD t.e edflt
  decide (t.r < C.regs.length) && decide (t.b < R'.bases.length) &&
  decide (t.e < (C.adj B'.i).length) &&
  (decide (1 ≤ R'.kind) || (t.ka == 0 && t.kb == 0 && t.kc == 0)) &&
  (decide (2 ≤ R'.kind) || (t.ja == 0 && t.jb == 0 && t.jc == 0)) &&
  decide ((t.ka : ℤ) * R'.Tx + (t.ja : ℤ) * R'.Ux = (kk : ℤ) * R.Tx) &&
  decide ((t.kb : ℤ) * R'.Tx + (t.jb : ℤ) * R'.Ux = (jj : ℤ) * R.Ux) &&
  decide (B'.x + (t.kc : ℤ) * R'.Tx + (t.jc : ℤ) * R'.Ux + d.1 = B.x + (kk : ℤ) * R.Tx + (jj : ℤ) * R.Ux) &&
  decide ((t.ka : ℤ) * R'.Ty + (t.ja : ℤ) * R'.Uy = (kk : ℤ) * R.Ty) &&
  decide ((t.kb : ℤ) * R'.Ty + (t.jb : ℤ) * R'.Uy = (jj : ℤ) * R.Uy) &&
  decide (B'.y + (t.kc : ℤ) * R'.Ty + (t.jc : ℤ) * R'.Uy + d.2.1 = B.y + (kk : ℤ) * R.Ty + (jj : ℤ) * R.Uy) &&
  decide (d.2.2 = B.i) &&
  decide (R'.lT * t.ka + R'.lU * t.ja = R.lT * kk) && decide (R'.lT * t.kb + R'.lU * t.jb = R.lU * jj) &&
  decide (B'.v + R'.lT * t.kc + R'.lU * t.jc + 1 = B.v + R.lT * kk + R.lU * jj)

def tst (f : ℤ × ℤ × ℤ) (x y : ℤ) : Prop := f.2.2 ≤ f.1 * x + f.2.1 * y

/-- Zone membership of a base, and invariance of the zone under the region's translations. -/
def okZone (R : Region m) (B : Base m) : Bool :=
  R.tests.all (fun f => decide (f.2.2 ≤ f.1 * B.x + f.2.1 * B.y) &&
    (decide (R.kind = 0) || decide (0 ≤ f.1 * R.Tx + f.2.1 * R.Ty)) &&
    (decide (R.kind ≤ 1) || decide (0 ≤ f.1 * R.Ux + f.2.1 * R.Uy)))

def okCoord (R : Region m) (B : Base m) : Bool :=
  (decide (R.kind = 0) ||
    (decide (R.pc ≤ R.px * B.x + R.py * B.y) && decide (R.px * B.x + R.py * B.y < R.pc + R.pM))) &&
  (decide (R.kind ≤ 1) ||
    (decide (R.qc ≤ R.qx * B.x + R.qy * B.y) && decide (R.qx * B.x + R.qy * B.y < R.qc + R.qM)))

def okRegCoord (R : Region m) : Bool :=
  (decide (R.kind = 0) || (decide (0 < R.pM) && decide (R.px * R.Tx + R.py * R.Ty = R.pM))) &&
  (decide (R.kind ≤ 1) || (decide (R.px * R.Ux + R.py * R.Uy = 0) && decide (0 < R.qM) &&
    decide (R.qx * R.Ux + R.qy * R.Uy = R.qM) && decide (R.qx * R.Tx + R.qy * R.Ty = 0)))

/-- Step costs: a `T` step costs `lT`, a `U` step costs `lU`; `al` `T` steps and `be` `U` steps both cost
`al * lT`, which divides the global period `L`. -/
def okCost (L : ℕ) (R : Region m) : Bool :=
  (decide (R.kind = 0) || (decide (0 < R.lT) && decide (L % R.lT = 0))) &&
  (decide (R.kind ≤ 1) || (decide (0 < R.lU) && decide (0 < R.al) && decide (0 < R.be) &&
    decide (R.al * R.lT = R.be * R.lU) && decide (L % (R.al * R.lT) = 0)))

/-- Offsets `(kc, jc)` with `kc T + jc U = (dx, dy)` in region `R`, read off by the coordinate functionals. -/
def offs (R : Region m) (dx dy : ℤ) : ℕ × ℕ :=
  (if R.kind = 0 then 0 else ((R.px * dx + R.py * dy) / R.pM).toNat,
   if R.kind ≤ 1 then 0 else ((R.qx * dx + R.qy * dy) / R.qM).toNat)

def expOut (r : ℕ) (R : Region m) (B : Base m) (d : ℤ × ℤ × Fin m) (kk jj : ℕ) : Rule → Tgt
  | .f t => t
  | .s b e =>
    let B' := R.bases.getD b Base.dflt
    let o := offs R (B.x + d.1 + (kk : ℤ) * R.Tx + (jj : ℤ) * R.Ux - B'.x)
      (B.y + d.2.1 + (kk : ℤ) * R.Ty + (jj : ℤ) * R.Uy - B'.y)
    ⟨r, b, kk, 0, o.1, 0, jj, o.2, e⟩

def expPred (r : ℕ) (R : Region m) (B : Base m) (kk jj : ℕ) : Rule → Tgt
  | .f t => t
  | .s b e =>
    let B' := R.bases.getD b Base.dflt
    let d := (C.adj B'.i).getD e edflt
    let o := offs R (B.x + (kk : ℤ) * R.Tx + (jj : ℤ) * R.Ux - B'.x - d.1)
      (B.y + (kk : ℤ) * R.Ty + (jj : ℤ) * R.Uy - B'.y - d.2.1)
    ⟨r, b, kk, 0, o.1, 0, jj, o.2, e⟩

def ci (k j : ℕ) : ℕ := (if k = 0 then 0 else 1) + (if j = 0 then 0 else 2)
def kkOf (c : ℕ) : ℕ := c % 2
def jjOf (c : ℕ) : ℕ := c / 2

def okBase (r b : ℕ) : Bool :=
  let R := C.reg r
  let B := C.bas r b
  okZone R B && okCoord R B && decide (R.kind ≤ 2) &&
  (!decide (B.v = 0) || decide (C.dec r b 0 0 = C.x0)) &&
  (List.range (C.adj B.i).length).all (fun e => (List.range (ncases R.kind)).all (fun c =>
    C.okOut R B ((C.adj B.i).getD e edflt) (kkOf c) (jjOf c)
      (expOut r R B ((C.adj B.i).getD e edflt) (kkOf c) (jjOf c) ((B.out.getD e []).getD c (.f Tgt.dflt))))) &&
  (List.range (ncases R.kind)).all (fun c =>
    (decide (kkOf c = 0 ∧ jjOf c = 0 ∧ B.v = 0)) ||
      C.okPred R B (kkOf c) (jjOf c) (C.expPred r R B (kkOf c) (jjOf c) (B.pred.getD c (.f Tgt.dflt)))) &&
  (List.range R.bases.length).all (fun b2 =>
    decide (b2 = b) || !(decide ((C.bas r b2).x = B.x ∧ (C.bas r b2).y = B.y ∧ (C.bas r b2).i = B.i)))

def testOf (r : ℕ) (s : Bool) (r2 idx : ℕ) : ℤ × ℤ × ℤ :=
  (C.reg (if s then r2 else r)).tests.getD idx (0, 0, 0)

def okCert (r1 r2 : ℕ) (l : List (Bool × ℕ × ℕ)) : Bool :=
  decide ((l.map (fun t => (t.2.2 : ℤ) * (C.testOf r1 t.1 r2 t.2.1).1)).sum = 0) &&
  decide ((l.map (fun t => (t.2.2 : ℤ) * (C.testOf r1 t.1 r2 t.2.1).2.1)).sum = 0) &&
  decide (0 < (l.map (fun t => (t.2.2 : ℤ) * (C.testOf r1 t.1 r2 t.2.1).2.2)).sum)

def hasCert (r1 r2 : ℕ) : Bool :=
  C.okCert r1 r2 ((C.certs.getD r1 []).getD r2 [])

def check : Bool :=
  decide (0 < C.L) &&
  decide (C.r0 < C.regs.length) && decide (C.b0 < (C.reg C.r0).bases.length) &&
  decide ((C.bas C.r0 C.b0).v = 0) && decide (C.dec C.r0 C.b0 0 0 = C.x0) &&
  (List.range C.regs.length).all (fun r => okRegCoord (C.reg r) && okCost C.L (C.reg r) &&
    (List.range (C.reg r).bases.length).all (fun b => C.okBase r b)) &&
  (List.range C.regs.length).all (fun r1 => (List.range C.regs.length).all (fun r2 =>
    decide (r1 = r2) || C.hasCert r1 r2))

end Cfg
end GalCert
namespace GalCert
namespace Cfg
variable {m : ℕ} [NeZero m] (C : Cfg m)

theorem all_range {p : ℕ → Bool} {n : ℕ} (h : (List.range n).all p = true) {i : ℕ} (hi : i < n) :
    p i = true := by
  rw [List.all_eq_true] at h
  exact h i (List.mem_range.mpr hi)

theorem kk_ci (k j : ℕ) : kkOf (ci k j) = if k = 0 then 0 else 1 := by
  unfold kkOf ci; split_ifs <;> simp_all

theorem jj_ci (k j : ℕ) : jjOf (ci k j) = if j = 0 then 0 else 1 := by
  unfold jjOf ci; split_ifs <;> simp_all

theorem ci_lt {K k j : ℕ} (hK : K ≤ 2) (h1 : 1 ≤ K ∨ k = 0) (h2 : 2 ≤ K ∨ j = 0) :
    ci k j < ncases K := by
  unfold ci ncases; split_ifs <;> omega

theorem kk_eq (k : ℕ) : ((k : ℤ)) = ((if k = 0 then 0 else 1 : ℕ) : ℤ) * ((k - 1 : ℕ) : ℤ) +
    ((if k = 0 then 0 else 1 : ℕ) : ℤ) := by
  split_ifs with h
  · simp [h]
  · have : 1 ≤ k := Nat.one_le_iff_ne_zero.mpr h
    push_cast [Nat.cast_sub this]; ring

theorem kk_eqN (k : ℕ) : k = (if k = 0 then 0 else 1) * (k - 1) + (if k = 0 then 0 else 1) := by
  split_ifs with h <;> omega

theorem aff_le {vB vB' a b a' b' ka kb kc ja jb jc kk jj K1 J1 : ℕ} (h1 : a' * ka + b' * ja ≤ a * kk)
    (h2 : a' * kb + b' * jb ≤ b * jj) (h3 : vB' + a' * kc + b' * jc ≤ vB + a * kk + b * jj + 1) :
    vB' + a' * (ka * K1 + kb * J1 + kc) + b' * (ja * K1 + jb * J1 + jc) ≤
      vB + a * (kk * K1 + kk) + b * (jj * J1 + jj) + 1 := by
  have e1 : vB' + a' * (ka * K1 + kb * J1 + kc) + b' * (ja * K1 + jb * J1 + jc) =
      (vB' + a' * kc + b' * jc) + K1 * (a' * ka + b' * ja) + J1 * (a' * kb + b' * jb) := by ring
  have e2 : vB + a * (kk * K1 + kk) + b * (jj * J1 + jj) + 1 =
      (vB + a * kk + b * jj + 1) + K1 * (a * kk) + J1 * (b * jj) := by ring
  rw [e1, e2]
  exact Nat.add_le_add (Nat.add_le_add h3 (Nat.mul_le_mul_left _ h1)) (Nat.mul_le_mul_left _ h2)

theorem aff_eq {vB vB' a b a' b' ka kb kc ja jb jc kk jj K1 J1 : ℕ} (h1 : a' * ka + b' * ja = a * kk)
    (h2 : a' * kb + b' * jb = b * jj) (h3 : vB' + a' * kc + b' * jc + 1 = vB + a * kk + b * jj) :
    vB' + a' * (ka * K1 + kb * J1 + kc) + b' * (ja * K1 + jb * J1 + jc) + 1 =
      vB + a * (kk * K1 + kk) + b * (jj * J1 + jj) := by
  have e1 : vB' + a' * (ka * K1 + kb * J1 + kc) + b' * (ja * K1 + jb * J1 + jc) + 1 =
      (vB' + a' * kc + b' * jc + 1) + K1 * (a' * ka + b' * ja) + J1 * (a' * kb + b' * jb) := by ring
  have e2 : vB + a * (kk * K1 + kk) + b * (jj * J1 + jj) =
      (vB + a * kk + b * jj) + K1 * (a * kk) + J1 * (b * jj) := by ring
  rw [e1, e2, h1, h2, h3]

structure Facts (C : Cfg m) : Prop where
  Lpos : 0 < C.L
  r0 : C.r0 < C.regs.length
  b0 : C.b0 < (C.reg C.r0).bases.length
  v0 : (C.bas C.r0 C.b0).v = 0
  d0 : C.dec C.r0 C.b0 0 0 = C.x0
  reg : ∀ r < C.regs.length, okRegCoord (C.reg r) = true
  cost : ∀ r < C.regs.length, okCost C.L (C.reg r) = true
  base : ∀ r < C.regs.length, ∀ b < (C.reg r).bases.length, C.okBase r b = true
  cert : ∀ r1 < C.regs.length, ∀ r2 < C.regs.length, r1 ≠ r2 → C.hasCert r1 r2 = true

theorem facts (hc : C.check = true) : Facts C := by
  unfold check at hc
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
  obtain ⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩ := hc
  refine ⟨h1, h2, h3, h4, h5, ?_, ?_, ?_, ?_⟩
  · intro r hr
    have := all_range h6 hr
    simp only [Bool.and_eq_true] at this
    exact this.1.1
  · intro r hr
    have := all_range h6 hr
    simp only [Bool.and_eq_true] at this
    exact this.1.2
  · intro r hr b hb
    have := all_range h6 hr
    simp only [Bool.and_eq_true] at this
    exact all_range this.2 hb
  · intro r1 h1' r2 h2' hne
    have := all_range (all_range h7 h1') h2'
    simp only [Bool.or_eq_true, decide_eq_true_eq] at this
    exact this.resolve_left hne

section
variable {C}

theorem okBase_parts {r b : ℕ} (h : C.okBase r b = true) :
    okZone (C.reg r) (C.bas r b) = true ∧ okCoord (C.reg r) (C.bas r b) = true ∧ (C.reg r).kind ≤ 2 ∧
    ((C.bas r b).v = 0 → C.dec r b 0 0 = C.x0) ∧
    (∀ e < (C.adj (C.bas r b).i).length, ∀ c < ncases (C.reg r).kind,
      C.okOut (C.reg r) (C.bas r b) ((C.adj (C.bas r b).i).getD e edflt) (kkOf c) (jjOf c)
        (expOut r (C.reg r) (C.bas r b) ((C.adj (C.bas r b).i).getD e edflt) (kkOf c) (jjOf c)
          (((C.bas r b).out.getD e []).getD c (.f Tgt.dflt))) = true) ∧
    (∀ c < ncases (C.reg r).kind, (kkOf c = 0 ∧ jjOf c = 0 ∧ (C.bas r b).v = 0) ∨
      C.okPred (C.reg r) (C.bas r b) (kkOf c) (jjOf c)
        (C.expPred r (C.reg r) (C.bas r b) (kkOf c) (jjOf c) ((C.bas r b).pred.getD c (.f Tgt.dflt))) = true) ∧
    (∀ b2 < (C.reg r).bases.length, (C.bas r b2).x = (C.bas r b).x → (C.bas r b2).y = (C.bas r b).y →
      (C.bas r b2).i = (C.bas r b).i → b2 = b) := by
  unfold okBase at h
  simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq, Bool.not_eq_true',
    decide_eq_false_iff_not] at h
  obtain ⟨⟨⟨⟨⟨⟨hz, hco⟩, hk⟩, h0⟩, ho⟩, hp⟩, hd⟩ := h
  refine ⟨hz, hco, hk, ?_, ?_, ?_, ?_⟩
  · intro hv; rcases h0 with h0 | h0
    · exact absurd hv h0
    · exact h0
  · intro e he c hc
    exact all_range (all_range ho he) hc
  · intro c hc
    have := all_range hp hc
    simp only [Bool.or_eq_true, decide_eq_true_eq] at this
    exact this
  · intro b2 hb2 hx hy hi
    have := all_range hd hb2
    simp only [Bool.or_eq_true, decide_eq_true_eq, Bool.not_eq_true', decide_eq_false_iff_not] at this
    rcases this with h | h
    · exact h
    · exact absurd ⟨hx, hy, hi⟩ h

theorem out_sound (hc : C.check = true) {r b k j : ℕ} (hv : C.Valid r b k j) {e : ℕ}
    (he : e < (C.adj (C.bas r b).i).length) :
    ∃ r' b' k' j', C.Valid r' b' k' j' ∧
      C.dec r' b' k' j' = sh (C.dec r b k j) ((C.adj (C.bas r b).i).getD e edflt) ∧
      C.val r' b' k' j' ≤ C.val r b k j + 1 := by
  obtain ⟨hr, hb, hk1, hj1⟩ := hv
  have F := facts C hc
  obtain ⟨-, -, hK, -, ho, -, -⟩ := okBase_parts (F.base r hr b hb)
  have hci := ci_lt hK hk1 hj1
  have h := ho e he (ci k j) hci
  set t := expOut r (C.reg r) (C.bas r b) ((C.adj (C.bas r b).i).getD e edflt) (kkOf (ci k j))
    (jjOf (ci k j)) (((C.bas r b).out.getD e []).getD (ci k j) (.f Tgt.dflt))
  set d := (C.adj (C.bas r b).i).getD e edflt
  rw [kk_ci, jj_ci] at h
  unfold okOut at h
  simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq, beq_iff_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hr', hb'⟩, hK1⟩, hK2⟩, ex1⟩, ex2⟩, ex3⟩, ey1⟩, ey2⟩, ey3⟩, hi⟩, hv1⟩, hv2⟩, hv3⟩ := h
  refine ⟨t.r, t.b, t.ka * (k - 1) + t.kb * (j - 1) + t.kc, t.ja * (k - 1) + t.jb * (j - 1) + t.jc,
    ⟨hr', hb', ?_, ?_⟩, ?_, ?_⟩
  · obtain h | h := hK1
    · exact Or.inl h
    · right; rw [h.1.1, h.1.2, h.2]; simp
  · obtain h | h := hK2
    · exact Or.inl h
    · right; rw [h.1.1, h.1.2, h.2]; simp
  · have ek := kk_eq k
    have ej := kk_eq j
    set kk := (if k = 0 then 0 else 1 : ℕ)
    set jj := (if j = 0 then 0 else 1 : ℕ)
    unfold dec sh
    refine Prod.ext ?_ (Prod.ext ?_ ?_)
    · simp only
      push_cast
      rw [ek, ej]
      linear_combination ex3 + ((k - 1 : ℕ) : ℤ) * ex1 + ((j - 1 : ℕ) : ℤ) * ex2
    · simp only
      push_cast
      rw [ek, ej]
      linear_combination ey3 + ((k - 1 : ℕ) : ℤ) * ey1 + ((j - 1 : ℕ) : ℤ) * ey2
    · exact hi
  · have ek := kk_eqN k
    have ej := kk_eqN j
    set kk := (if k = 0 then 0 else 1 : ℕ)
    set jj := (if j = 0 then 0 else 1 : ℕ)
    unfold val
    have := aff_le (K1 := k - 1) (J1 := j - 1) hv1 hv2 hv3
    rw [← ek, ← ej] at this
    exact this

theorem pred_sound (hc : C.check = true) {r b k j : ℕ} (hv : C.Valid r b k j)
    (hpos : 0 < C.val r b k j) :
    ∃ r' b' k' j', C.Valid r' b' k' j' ∧ C.val r' b' k' j' + 1 = C.val r b k j ∧
      C.dec r b k j ∈ nbrs C.adj (C.dec r' b' k' j') := by
  obtain ⟨hr, hb, hk1, hj1⟩ := hv
  have F := facts C hc
  obtain ⟨-, -, hK, -, -, hp, -⟩ := okBase_parts (F.base r hr b hb)
  have hci := ci_lt hK hk1 hj1
  have h := hp (ci k j) hci
  set t := C.expPred r (C.reg r) (C.bas r b) (kkOf (ci k j)) (jjOf (ci k j))
    ((C.bas r b).pred.getD (ci k j) (.f Tgt.dflt))
  rw [kk_ci, jj_ci] at h
  rcases h with ⟨h1, h2, h3⟩ | h
  · exfalso
    unfold val at hpos
    split_ifs at h1 h2 with hk0 hj0 <;> simp_all
  unfold okPred at h
  simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq, beq_iff_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hr', hb'⟩, he⟩, hK1⟩, hK2⟩, ex1⟩, ex2⟩, ex3⟩, ey1⟩, ey2⟩, ey3⟩, hi⟩, hv1⟩, hv2⟩, hv3⟩ := h
  refine ⟨t.r, t.b, t.ka * (k - 1) + t.kb * (j - 1) + t.kc, t.ja * (k - 1) + t.jb * (j - 1) + t.jc,
    ⟨hr', hb', ?_, ?_⟩, ?_, ?_⟩
  · obtain h | h := hK1
    · exact Or.inl h
    · right; rw [h.1.1, h.1.2, h.2]; simp
  · obtain h | h := hK2
    · exact Or.inl h
    · right; rw [h.1.1, h.1.2, h.2]; simp
  · have ek := kk_eqN k
    have ej := kk_eqN j
    set kk := (if k = 0 then 0 else 1 : ℕ)
    set jj := (if j = 0 then 0 else 1 : ℕ)
    unfold val
    have := aff_eq (K1 := k - 1) (J1 := j - 1) hv1 hv2 hv3
    rw [← ek, ← ej] at this
    exact this
  · unfold nbrs
    rw [List.mem_toFinset, List.mem_map]
    refine ⟨(C.adj (C.bas t.r t.b).i).getD t.e edflt, ?_, ?_⟩
    · rw [List.getD_eq_getElem _ _ he]; exact List.getElem_mem he
    · have ek := kk_eq k
      have ej := kk_eq j
      set kk := (if k = 0 then 0 else 1 : ℕ)
      set jj := (if j = 0 then 0 else 1 : ℕ)
      unfold dec
      refine Prod.ext ?_ (Prod.ext ?_ ?_)
      · simp only
        push_cast
        rw [ek, ej]
        linear_combination ex3 + ((k - 1 : ℕ) : ℤ) * ex1 + ((j - 1 : ℕ) : ℤ) * ex2
      · simp only
        push_cast
        rw [ek, ej]
        linear_combination ey3 + ((k - 1 : ℕ) : ℤ) * ey1 + ((j - 1 : ℕ) : ℤ) * ey2
      · exact hi

end
end Cfg
end GalCert
namespace GalCert
namespace Cfg
variable {m : ℕ} [NeZero m] {C : Cfg m}

theorem zone_sound (hc : C.check = true) {r b k j : ℕ} (hv : C.Valid r b k j) :
    ∀ f ∈ (C.reg r).tests, f.2.2 ≤ f.1 * (C.dec r b k j).1 + f.2.1 * (C.dec r b k j).2.1 := by
  obtain ⟨hr, hb, hk1, hj1⟩ := hv
  have F := facts C hc
  obtain ⟨hz, -, -, -, -, -, -⟩ := okBase_parts (F.base r hr b hb)
  intro f hf
  unfold okZone at hz
  rw [List.all_eq_true] at hz
  have h := hz f hf
  simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨h0, h1⟩, h2⟩ := h
  have t1 : 0 ≤ (k : ℤ) * (f.1 * (C.reg r).Tx + f.2.1 * (C.reg r).Ty) := by
    rcases h1 with h1 | h1
    · rcases hk1 with h | h
      · omega
      · simp [h]
    · exact mul_nonneg (by positivity) h1
  have t2 : 0 ≤ (j : ℤ) * (f.1 * (C.reg r).Ux + f.2.1 * (C.reg r).Uy) := by
    rcases h2 with h2 | h2
    · rcases hj1 with h | h
      · omega
      · simp [h]
    · exact mul_nonneg (by positivity) h2
  unfold dec
  linarith

theorem cert_sum (x y : ℤ) (l : List (Bool × ℕ × ℕ)) (tf : Bool → ℕ → ℤ × ℤ × ℤ)
    (h : ∀ t ∈ l, (tf t.1 t.2.1).2.2 ≤ (tf t.1 t.2.1).1 * x + (tf t.1 t.2.1).2.1 * y) :
    (l.map (fun t => (t.2.2 : ℤ) * (tf t.1 t.2.1).2.2)).sum ≤
      x * (l.map (fun t => (t.2.2 : ℤ) * (tf t.1 t.2.1).1)).sum +
      y * (l.map (fun t => (t.2.2 : ℤ) * (tf t.1 t.2.1).2.1)).sum := by
  induction l with
  | nil => simp
  | cons a l ih =>
    simp only [List.map_cons, List.sum_cons]
    have ha := h a (List.mem_cons_self ..)
    have hl := ih (fun t ht => h t (List.mem_cons_of_mem _ ht))
    have : (a.2.2 : ℤ) * (tf a.1 a.2.1).2.2 ≤ (a.2.2 : ℤ) * ((tf a.1 a.2.1).1 * x + (tf a.1 a.2.1).2.1 * y) :=
      mul_le_mul_of_nonneg_left ha (by positivity)
    nlinarith [this, hl]

theorem getD_test {l : List (ℤ × ℤ × ℤ)} {x y : ℤ}
    (h : ∀ f ∈ l, f.2.2 ≤ f.1 * x + f.2.1 * y) (i : ℕ) :
    (l.getD i (0, 0, 0)).2.2 ≤ (l.getD i (0, 0, 0)).1 * x + (l.getD i (0, 0, 0)).2.1 * y := by
  rcases lt_or_ge i l.length with hi | hi
  · rw [List.getD_eq_getElem _ _ hi]; exact h _ (List.getElem_mem hi)
  · rw [List.getD_eq_default _ _ hi]; simp

theorem no_two_zones (hc : C.check = true) {r1 r2 : ℕ} (h1 : r1 < C.regs.length)
    (h2 : r2 < C.regs.length) (hne : r1 ≠ r2) (x y : ℤ)
    (z1 : ∀ f ∈ (C.reg r1).tests, f.2.2 ≤ f.1 * x + f.2.1 * y)
    (z2 : ∀ f ∈ (C.reg r2).tests, f.2.2 ≤ f.1 * x + f.2.1 * y) : False := by
  have F := facts C hc
  have hh := F.cert r1 h1 r2 h2 hne
  unfold hasCert okCert at hh
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hh
  obtain ⟨⟨s1, s2⟩, s3⟩ := hh
  set c2 := (C.certs.getD r1 []).getD r2 []
  have := cert_sum x y c2 (fun s i => C.testOf r1 s r2 i) (by
    intro t _
    unfold testOf
    split_ifs
    · exact getD_test z2 _
    · exact getD_test z1 _)
  beta_reduce at this
  rw [s1, s2] at this
  linarith

theorem coord_unique {a a' c M : ℤ} {k k' : ℕ} (hM : 0 < M) (ha : c ≤ a) (ha' : a < c + M)
    (hb : c ≤ a') (hb' : a' < c + M) (h : a + k * M = a' + k' * M) : k = k' := by
  by_contra hne
  rcases Nat.lt_or_gt_of_ne hne with hl | hl
  · have : (k : ℤ) + 1 ≤ k' := by exact_mod_cast hl
    nlinarith
  · have : (k' : ℤ) + 1 ≤ k := by exact_mod_cast hl
    nlinarith

theorem dec_inj (hc : C.check = true) {r b k j r' b' k' j' : ℕ} (hv : C.Valid r b k j)
    (hv' : C.Valid r' b' k' j') (h : C.dec r b k j = C.dec r' b' k' j') :
    r = r' ∧ b = b' ∧ k = k' ∧ j = j' := by
  have F := facts C hc
  by_cases hr : r = r'
  · subst hr
    refine ⟨rfl, ?_⟩
    obtain ⟨hr, hb, hk1, hj1⟩ := hv
    obtain ⟨-, hb', hk1', hj1'⟩ := hv'
    obtain ⟨-, hco, hK, -, -, -, hd⟩ := okBase_parts (F.base r hr b hb)
    obtain ⟨-, hco', -, -, -, -, -⟩ := okBase_parts (F.base r hr b' hb')
    have hrc := F.reg r hr
    unfold okRegCoord at hrc
    unfold okCoord at hco hco'
    simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at hrc hco hco'
    unfold dec at h
    simp only [Prod.mk.injEq] at h
    obtain ⟨hx, hy, hi⟩ := h
    have hkk : k = k' := by
      rcases hrc.1 with h0 | ⟨hM, hT⟩
      · rcases hk1 with h | h
        · omega
        · rcases hk1' with h' | h'
          · omega
          · omega
      · rcases hco.1 with h0 | ⟨p1, p2⟩
        · omega
        rcases hco'.1 with h0 | ⟨q1, q2⟩
        · omega
        have hU : (j : ℤ) * ((C.reg r).px * (C.reg r).Ux + (C.reg r).py * (C.reg r).Uy) =
            (j' : ℤ) * ((C.reg r).px * (C.reg r).Ux + (C.reg r).py * (C.reg r).Uy) := by
          rcases hrc.2 with h2 | ⟨⟨⟨hU0, -⟩, -⟩, -⟩
          · rcases hj1 with h | h
            · omega
            rcases hj1' with h' | h'
            · omega
            simp [h, h']
          · rw [hU0]; simp
        refine coord_unique hM p1 p2 q1 q2 ?_
        rw [← hT]
        have := congrArg (fun z => (C.reg r).px * z) hx
        have h2 := congrArg (fun z => (C.reg r).py * z) hy
        linear_combination this + h2 - hU
    subst hkk
    have hjj : j = j' := by
      rcases hrc.2 with h0 | ⟨⟨⟨hU0, hM⟩, hQ⟩, hT0⟩
      · rcases hj1 with h | h
        · omega
        · rcases hj1' with h' | h'
          · omega
          · omega
      · rcases hco.2 with h0 | ⟨p1, p2⟩
        · omega
        rcases hco'.2 with h0 | ⟨q1, q2⟩
        · omega
        refine coord_unique hM p1 p2 q1 q2 ?_
        rw [← hQ]
        have := congrArg (fun z => (C.reg r).qx * z) hx
        have h2 := congrArg (fun z => (C.reg r).qy * z) hy
        linear_combination this + h2 - (k : ℤ) * hT0 + (k : ℤ) * hT0
    subst hjj
    refine ⟨?_, rfl, rfl⟩
    exact (hd b' hb' (by linarith) (by linarith) hi.symm).symm
  · exfalso
    have z1 := zone_sound hc hv
    have z2 := zone_sound hc hv'
    rw [← h] at z2
    exact no_two_zones hc hv.1 hv'.1 hr _ _ z1 z2

theorem cost_parts {L : ℕ} {R : Region m} (h : okCost L R = true) :
    (R.kind = 0 ∨ (0 < R.lT ∧ L % R.lT = 0)) ∧
    (R.kind ≤ 1 ∨ (0 < R.lU ∧ 0 < R.al ∧ 0 < R.be ∧ R.al * R.lT = R.be * R.lU ∧
      L % (R.al * R.lT) = 0)) := by
  unfold okCost at h
  simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at h
  tauto

theorem cost_of (hc : C.check = true) (r : ℕ) : okCost C.L (C.reg r) = true := by
  rcases Nat.lt_or_ge r C.regs.length with h | h
  · exact (facts C hc).cost r h
  · have e : C.reg r = Region.dflt := by unfold reg; exact List.getD_eq_default _ _ h
    rw [e]
    simp [okCost, Region.dflt]

theorem val_zero (hc : C.check = true) {r b k j : ℕ} (hv : C.Valid r b k j)
    (h0 : C.val r b k j = 0) : C.dec r b k j = C.x0 := by
  have F := facts C hc
  obtain ⟨hr, hb, hk1, hj1⟩ := hv
  obtain ⟨-, -, -, hz, -, -, -⟩ := okBase_parts (F.base r hr b hb)
  obtain ⟨c1, c2⟩ := cost_parts (cost_of hc r)
  unfold val at h0
  have hv0 : (C.bas r b).v = 0 := by omega
  have hk : k = 0 := by
    rcases hk1 with h | h
    · rcases c1 with h' | ⟨h', -⟩
      · omega
      · have e : (C.reg r).lT * k = 0 := by omega
        rcases Nat.mul_eq_zero.mp e with h'' | h''
        · omega
        · exact h''
    · exact h
  have hj : j = 0 := by
    rcases hj1 with h | h
    · rcases c2 with h' | ⟨h', -⟩
      · omega
      · have e : (C.reg r).lU * j = 0 := by omega
        rcases Nat.mul_eq_zero.mp e with h'' | h''
        · omega
        · exact h''
    · exact h
  subst hk hj
  exact hz hv0

theorem mem_nbrs {adj : Fin m → List (ℤ × ℤ × Fin m)} {x y : ℤ × ℤ × Fin m} :
    y ∈ nbrs adj x ↔ ∃ e < (adj x.2.2).length, y = sh x ((adj x.2.2).getD e edflt) := by
  unfold nbrs sh
  rw [List.mem_toFinset, List.mem_map]
  constructor
  · rintro ⟨d, hd, rfl⟩
    obtain ⟨e, he, rfl⟩ := List.getElem_of_mem hd
    exact ⟨e, he, by rw [List.getD_eq_getElem _ _ he]⟩
  · rintro ⟨e, he, rfl⟩
    exact ⟨_, by rw [List.getD_eq_getElem _ _ he]; exact List.getElem_mem he, rfl⟩

theorem ball_iff (hc : C.check = true) (n : ℕ) (x : ℤ × ℤ × Fin m) :
    x ∈ ball C.adj C.x0 n ↔ ∃ r b k j, C.Valid r b k j ∧ C.val r b k j ≤ n ∧ C.dec r b k j = x := by
  have F := facts C hc
  induction n generalizing x with
  | zero =>
    simp only [ball, Finset.mem_singleton, Nat.le_zero]
    constructor
    · rintro rfl
      refine ⟨C.r0, C.b0, 0, 0, ⟨F.r0, F.b0, Or.inr rfl, Or.inr rfl⟩, ?_, F.d0⟩
      unfold val; rw [F.v0]; simp
    · rintro ⟨r, b, k, j, hv, h0, rfl⟩
      exact val_zero hc hv h0
  | succ n ih =>
    simp only [ball, Finset.mem_union, Finset.mem_biUnion]
    constructor
    · rintro (h | ⟨z, hz, hxz⟩)
      · obtain ⟨r, b, k, j, hv, hle, hd⟩ := (ih x).mp h
        exact ⟨r, b, k, j, hv, by omega, hd⟩
      · obtain ⟨r, b, k, j, hv, hle, rfl⟩ := (ih z).mp hz
        obtain ⟨e, he, rfl⟩ := mem_nbrs.mp hxz
        have he' : e < (C.adj (C.bas r b).i).length := he
        obtain ⟨r', b', k', j', hv', hd', hval⟩ := out_sound hc hv he'
        exact ⟨r', b', k', j', hv', by omega, hd'⟩
    · rintro ⟨r, b, k, j, hv, hle, rfl⟩
      rcases Nat.lt_or_ge n (C.val r b k j) with hlt | hge
      · right
        obtain ⟨r', b', k', j', hv', hval, hmem⟩ := pred_sound hc hv (by omega)
        exact ⟨C.dec r' b' k' j', (ih _).mpr ⟨r', b', k', j', hv', by omega, rfl⟩, hmem⟩
      · left
        exact (ih _).mpr ⟨r, b, k, j, hv, hge, rfl⟩

end Cfg
end GalCert
namespace GalCert
namespace Cfg
variable {m : ℕ} [NeZero m]

/-- The number of `(k, j)` with `w + M * (k + j) = n`. -/
def gcnt (M w n : ℕ) : ℕ := if w ≤ n ∧ M ∣ (n - w) then (n - w) / M + 1 else 0

/-- The number of codes of value `n` with base `B` in region `R`. -/
def pcB (R : Region m) (B : Base m) (n : ℕ) : ℕ :=
  if R.kind = 0 then (if B.v = n then 1 else 0)
  else if R.kind = 1 then
    (if B.v ≤ n ∧ R.lT ∣ (n - B.v) then 1 else 0)
  else ((List.range R.al).map (fun ρ => ((List.range R.be).map (fun σ =>
    gcnt (R.al * R.lT) (B.v + R.lT * ρ + R.lU * σ) n)).sum)).sum

def pcard (C : Cfg m) (r b n : ℕ) : ℕ := pcB (C.reg r) (C.bas r b) n

def A (C : Cfg m) (n : ℕ) : ℕ :=
  ((List.range C.regs.length).map (fun r =>
    ((List.range (C.reg r).bases.length).map (fun b => C.pcard r b n)).sum)).sum

/-- The same count, by a single pass over the data. -/
def Af (C : Cfg m) (n : ℕ) : ℕ :=
  (C.regs.map (fun R => (R.bases.map (fun B => pcB R B n)).sum)).sum

theorem map_range_getD {α β : Type} (l : List α) (d : α) (f : α → β) :
    (List.range l.length).map (fun i => f (l.getD i d)) = l.map f := by
  apply List.ext_getElem
  · simp
  · intro i h1 h2
    have h3 : i < l.length := by simpa using h2
    simp only [List.getElem_map, List.getElem_range]
    rw [List.getD_eq_getElem _ _ h3]

theorem Af_eq (C : Cfg m) (n : ℕ) : C.Af n = C.A n := by
  unfold Af A pcard bas reg
  rw [← map_range_getD C.regs Region.dflt]
  congr 1
  apply List.map_congr_left
  intro r _
  try dsimp only
  rw [← map_range_getD (C.regs.getD r Region.dflt).bases Base.dflt]

/-- Codes `(r, b, al * p + ρ, be * q + σ)` of value `n`, for one residue pair `(ρ, σ)`. -/
def sub (C : Cfg m) (r b n ρ σ : ℕ) : Finset (ℕ × ℕ × ℕ × ℕ) :=
  if (C.bas r b).v + (C.reg r).lT * ρ + (C.reg r).lU * σ ≤ n ∧
      (C.reg r).al * (C.reg r).lT ∣ (n - ((C.bas r b).v + (C.reg r).lT * ρ + (C.reg r).lU * σ)) then
    (Finset.HasAntidiagonal.antidiagonal ((n - ((C.bas r b).v + (C.reg r).lT * ρ + (C.reg r).lU * σ)) /
      ((C.reg r).al * (C.reg r).lT)) : Finset (ℕ × ℕ)).image
      (fun p => (r, b, (C.reg r).al * p.1 + ρ, (C.reg r).be * p.2 + σ))
  else ∅

def piece (C : Cfg m) (r b n : ℕ) : Finset (ℕ × ℕ × ℕ × ℕ) :=
  if (C.reg r).kind = 0 then (if (C.bas r b).v = n then {(r, b, 0, 0)} else ∅)
  else if (C.reg r).kind = 1 then
    (if (C.bas r b).v ≤ n ∧ (C.reg r).lT ∣ (n - (C.bas r b).v) then
      {(r, b, (n - (C.bas r b).v) / (C.reg r).lT, 0)} else ∅)
  else (Finset.range (C.reg r).al).biUnion fun ρ => (Finset.range (C.reg r).be).biUnion fun σ =>
    C.sub r b n ρ σ

def Sph (C : Cfg m) (n : ℕ) : Finset (ℕ × ℕ × ℕ × ℕ) :=
  (Finset.range C.regs.length).biUnion fun r =>
    (Finset.range (C.reg r).bases.length).biUnion fun b => C.piece r b n

/-- The largest value `v + lT ρ + lU σ` of a residue class start. -/
def vtop (C : Cfg m) (r b : ℕ) : ℕ :=
  if (C.reg r).kind ≤ 1 then (C.bas r b).v
  else (C.bas r b).v + (C.reg r).lT * ((C.reg r).al - 1) + (C.reg r).lU * ((C.reg r).be - 1)

variable {C : Cfg m}

theorem val_iff {v L s n : ℕ} (hL : 0 < L) :
    v + L * s = n ↔ v ≤ n ∧ L ∣ (n - v) ∧ s = (n - v) / L := by
  constructor
  · rintro rfl
    refine ⟨by omega, ⟨s, by omega⟩, ?_⟩
    rw [show v + L * s - v = L * s by omega, Nat.mul_div_cancel_left _ hL]
  · rintro ⟨h1, h2, rfl⟩
    rw [Nat.mul_div_cancel' h2]; omega

theorem split_val {lT lU al be v k j : ℕ} (hM : al * lT = be * lU) :
    v + lT * k + lU * j = (v + lT * (k % al) + lU * (j % be)) + al * lT * (k / al + j / be) := by
  have e1 : lT * k = lT * (k % al) + al * lT * (k / al) := by
    conv_lhs => rw [← Nat.mod_add_div k al]
    ring
  have e2 : lU * j = lU * (j % be) + al * lT * (j / be) := by
    conv_lhs => rw [← Nat.mod_add_div j be]
    rw [hM]; ring
  rw [e1, e2]; ring

theorem arith_fwd {v lT lU al be ρ σ p1 p2 n : ℕ} (hM : al * lT = be * lU) (hMp : 0 < al * lT)
    (hw : v + lT * ρ + lU * σ ≤ n ∧ al * lT ∣ n - (v + lT * ρ + lU * σ))
    (hp : p1 + p2 = (n - (v + lT * ρ + lU * σ)) / (al * lT)) :
    v + lT * (al * p1 + ρ) + lU * (be * p2 + σ) = n := by
  have h2 : lU * (be * p2) = al * lT * p2 := by rw [hM]; ring
  have e : v + lT * (al * p1 + ρ) + lU * (be * p2 + σ) =
      (v + lT * ρ + lU * σ) + al * lT * (p1 + p2) := by
    calc v + lT * (al * p1 + ρ) + lU * (be * p2 + σ)
        = (v + lT * ρ + lU * σ) + al * lT * p1 + lU * (be * p2) := by ring
      _ = (v + lT * ρ + lU * σ) + al * lT * (p1 + p2) := by rw [h2]; ring
  rw [e]
  exact (val_iff hMp).mpr ⟨hw.1, hw.2, hp⟩

theorem kind2_facts (hc : C.check = true) {r : ℕ} (h0 : ¬ (C.reg r).kind = 0) (h1 : ¬ (C.reg r).kind = 1) :
    0 < (C.reg r).lT ∧ 0 < (C.reg r).al ∧ 0 < (C.reg r).be ∧
      (C.reg r).al * (C.reg r).lT = (C.reg r).be * (C.reg r).lU ∧ C.L % ((C.reg r).al * (C.reg r).lT) = 0 := by
  obtain ⟨c1, c2⟩ := cost_parts (cost_of hc r)
  rcases c1 with h | ⟨hT, -⟩
  · exact absurd h h0
  rcases c2 with h | ⟨-, ha, hb, hM, hL⟩
  · omega
  exact ⟨hT, ha, hb, hM, hL⟩

theorem kind1_facts (hc : C.check = true) {r : ℕ} (h0 : ¬ (C.reg r).kind = 0) :
    0 < (C.reg r).lT ∧ C.L % (C.reg r).lT = 0 := by
  obtain ⟨c1, -⟩ := cost_parts (cost_of hc r)
  rcases c1 with h | h
  · exact absurd h h0
  · exact h

theorem mem_piece (hc : C.check = true) {r b n r' b' k j : ℕ} :
    (r', b', k, j) ∈ C.piece r b n ↔ r' = r ∧ b' = b ∧ (1 ≤ (C.reg r).kind ∨ k = 0) ∧
      (2 ≤ (C.reg r).kind ∨ j = 0) ∧ C.val r b k j = n := by
  unfold piece val
  by_cases h0 : (C.reg r).kind = 0
  · rw [if_pos h0]
    by_cases h1 : (C.bas r b).v = n
    · rw [if_pos h1, Finset.mem_singleton]
      simp only [Prod.mk.injEq]
      constructor
      · rintro ⟨rfl, rfl, rfl, rfl⟩
        exact ⟨rfl, rfl, Or.inr rfl, Or.inr rfl, by simp [h1]⟩
      · rintro ⟨rfl, rfl, hk, hj, hv⟩
        have hk' : k = 0 := by omega
        have hj' : j = 0 := by omega
        exact ⟨rfl, rfl, hk', hj'⟩
    · rw [if_neg h1]
      simp only [Finset.notMem_empty, false_iff]
      rintro ⟨rfl, rfl, hk, hj, hv⟩
      have hk' : k = 0 := by omega
      have hj' : j = 0 := by omega
      subst hk' hj'
      simp at hv
      exact h1 hv
  rw [if_neg h0]
  by_cases h2 : (C.reg r).kind = 1
  · obtain ⟨hT, -⟩ := kind1_facts hc h0
    rw [if_pos h2]
    by_cases h1 : (C.bas r b).v ≤ n ∧ (C.reg r).lT ∣ (n - (C.bas r b).v)
    · rw [if_pos h1, Finset.mem_singleton]
      simp only [Prod.mk.injEq]
      constructor
      · rintro ⟨rfl, rfl, rfl, rfl⟩
        refine ⟨rfl, rfl, Or.inl (by omega), Or.inr rfl, ?_⟩
        rw [mul_zero, add_zero]
        exact (val_iff hT).mpr ⟨h1.1, h1.2, rfl⟩
      · rintro ⟨rfl, rfl, hk, hj, hv⟩
        have hj' : j = 0 := by omega
        subst hj'
        rw [mul_zero, add_zero] at hv
        exact ⟨rfl, rfl, ((val_iff hT).mp hv).2.2, rfl⟩
    · rw [if_neg h1]
      simp only [Finset.notMem_empty, false_iff]
      rintro ⟨rfl, rfl, -, hj, hv⟩
      have hj' : j = 0 := by omega
      subst hj'
      rw [mul_zero, add_zero] at hv
      have := (val_iff hT).mp hv
      exact h1 ⟨this.1, this.2.1⟩
  rw [if_neg h2]
  obtain ⟨hT, hal, hbe, hM, -⟩ := kind2_facts hc h0 h2
  have hMp : 0 < (C.reg r).al * (C.reg r).lT := Nat.mul_pos hal hT
  simp only [Finset.mem_biUnion, Finset.mem_range]
  constructor
  · rintro ⟨ρ, hρ, σ, hσ, hmem⟩
    unfold sub at hmem
    split_ifs at hmem with hw
    · rw [Finset.mem_image] at hmem
      obtain ⟨⟨p1, p2⟩, hp, he⟩ := hmem
      rw [Finset.HasAntidiagonal.mem_antidiagonal] at hp
      simp only [Prod.mk.injEq] at he
      obtain ⟨rfl, rfl, rfl, rfl⟩ := he
      exact ⟨rfl, rfl, Or.inl (by omega), Or.inl (by omega), arith_fwd hM hMp hw hp⟩
    · simp at hmem
  · rintro ⟨h1, h2, -, -, hv⟩
    rw [h1, h2]
    refine ⟨k % (C.reg r).al, Nat.mod_lt _ hal, j % (C.reg r).be, Nat.mod_lt _ hbe, ?_⟩
    rw [split_val hM] at hv
    have hb := (val_iff hMp).mp hv
    unfold sub
    rw [if_pos (And.intro hb.1 hb.2.1), Finset.mem_image]
    refine ⟨(k / (C.reg r).al, j / (C.reg r).be), Finset.HasAntidiagonal.mem_antidiagonal.mpr hb.2.2, ?_⟩
    simp only [Nat.div_add_mod]

theorem mem_Sph (hc : C.check = true) {n r b k j : ℕ} :
    (r, b, k, j) ∈ C.Sph n ↔ C.Valid r b k j ∧ C.val r b k j = n := by
  unfold Sph Valid
  simp only [Finset.mem_biUnion, Finset.mem_range]
  constructor
  · rintro ⟨r', hr', b', hb', h⟩
    obtain ⟨rfl, rfl, hk, hj, hv⟩ := (mem_piece hc).mp h
    exact ⟨⟨hr', hb', hk, hj⟩, hv⟩
  · rintro ⟨⟨hr, hb, hk, hj⟩, hv⟩
    exact ⟨r, hr, b, hb, (mem_piece hc).mpr ⟨rfl, rfl, hk, hj, hv⟩⟩

theorem piece_fst (hc : C.check = true) {r b n : ℕ} {c : ℕ × ℕ × ℕ × ℕ} (h : c ∈ C.piece r b n) :
    c.1 = r ∧ c.2.1 = b := by
  obtain ⟨r', b', k, j⟩ := c
  have := (mem_piece hc).mp h
  exact ⟨this.1, this.2.1⟩

theorem mem_sub {r b n ρ σ : ℕ} {c : ℕ × ℕ × ℕ × ℕ} (hρ : ρ < (C.reg r).al) (hσ : σ < (C.reg r).be)
    (h : c ∈ C.sub r b n ρ σ) : c.2.2.1 % (C.reg r).al = ρ ∧ c.2.2.2 % (C.reg r).be = σ := by
  unfold sub at h
  split_ifs at h
  · rw [Finset.mem_image] at h
    obtain ⟨p, -, rfl⟩ := h
    simp only
    constructor
    · rw [Nat.add_comm, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hρ]
    · rw [Nat.add_comm, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hσ]
  · simp at h

theorem card_sub {r b n ρ σ : ℕ} (hal : 0 < (C.reg r).al) (hbe : 0 < (C.reg r).be) :
    (C.sub r b n ρ σ).card = gcnt ((C.reg r).al * (C.reg r).lT)
      ((C.bas r b).v + (C.reg r).lT * ρ + (C.reg r).lU * σ) n := by
  unfold sub gcnt
  split_ifs with hw
  · rw [Finset.card_image_of_injective]
    · simp
    · intro p q h
      have h1 := congrArg (fun x : ℕ × ℕ × ℕ × ℕ => x.2.2.1) h
      have h2 := congrArg (fun x : ℕ × ℕ × ℕ × ℕ => x.2.2.2) h
      simp only at h1 h2
      exact Prod.ext (Nat.eq_of_mul_eq_mul_left hal (Nat.add_right_cancel h1))
        (Nat.eq_of_mul_eq_mul_left hbe (Nat.add_right_cancel h2))
  · rfl

theorem lsum_range (f : ℕ → ℕ) (n : ℕ) :
    ((List.range n).map f).sum = ∑ i ∈ Finset.range n, f i := by
  induction n with
  | zero => simp
  | succ n ih => rw [List.range_succ, List.map_append, List.sum_append, Finset.sum_range_succ, ih]; simp

theorem card_piece (hc : C.check = true) (r b n : ℕ) : (C.piece r b n).card = C.pcard r b n := by
  unfold piece pcard pcB
  by_cases h0 : (C.reg r).kind = 0
  · rw [if_pos h0, if_pos h0]
    split_ifs <;> simp
  rw [if_neg h0, if_neg h0]
  by_cases h2 : (C.reg r).kind = 1
  · rw [if_pos h2, if_pos h2]
    split_ifs <;> simp
  rw [if_neg h2, if_neg h2]
  obtain ⟨-, hal, hbe, -, -⟩ := kind2_facts hc h0 h2
  rw [Finset.card_biUnion, lsum_range]
  · apply Finset.sum_congr rfl
    intro ρ hρ
    rw [Finset.mem_range] at hρ
    rw [Finset.card_biUnion, lsum_range]
    · apply Finset.sum_congr rfl
      intro σ _
      exact card_sub hal hbe
    · intro s1 hs1 s2 hs2 hne
      rw [Function.onFun, Finset.disjoint_left]
      intro c h1 h2
      have hs1' : s1 < (C.reg r).be := by simpa using hs1
      have hs2' : s2 < (C.reg r).be := by simpa using hs2
      exact hne ((mem_sub hρ hs1' h1).2.symm.trans (mem_sub hρ hs2' h2).2)
  · intro r1 hr1 r2 hr2 hne
    rw [Function.onFun, Finset.disjoint_left]
    intro c h1 h2
    have hr1' : r1 < (C.reg r).al := by simpa using hr1
    have hr2' : r2 < (C.reg r).al := by simpa using hr2
    simp only [Finset.mem_biUnion, Finset.mem_range] at h1 h2
    obtain ⟨s1, hs1, h1⟩ := h1
    obtain ⟨s2, hs2, h2⟩ := h2
    exact hne ((mem_sub hr1' hs1 h1).1.symm.trans (mem_sub hr2' hs2 h2).1)

theorem card_Sph (hc : C.check = true) (n : ℕ) : (C.Sph n).card = C.A n := by
  unfold Sph A
  rw [Finset.card_biUnion, lsum_range]
  · apply Finset.sum_congr rfl
    intro r _
    rw [Finset.card_biUnion, lsum_range]
    · apply Finset.sum_congr rfl
      intro b _
      exact card_piece hc r b n
    · intro b1 _ b2 _ hne
      rw [Function.onFun, Finset.disjoint_left]
      intro c h1 h2
      exact hne ((piece_fst hc h1).2.symm.trans (piece_fst hc h2).2)
  · intro r1 _ r2 _ hne
    rw [Function.onFun, Finset.disjoint_left]
    intro c h1 h2
    simp only [Finset.mem_biUnion] at h1 h2
    obtain ⟨b1, -, h1⟩ := h1
    obtain ⟨b2, -, h2⟩ := h2
    exact hne ((piece_fst hc h1).1.symm.trans (piece_fst hc h2).1)

theorem ball_mono (n : ℕ) : ball C.adj C.x0 n ⊆ ball C.adj C.x0 (n + 1) := by
  intro x hx
  simp only [ball, Finset.mem_union]
  exact Or.inl hx

theorem sphere_eq (hc : C.check = true) (n : ℕ) :
    ball C.adj C.x0 (n + 1) \ ball C.adj C.x0 n =
      (C.Sph (n + 1)).image (fun c => C.dec c.1 c.2.1 c.2.2.1 c.2.2.2) := by
  ext x
  rw [Finset.mem_sdiff, Finset.mem_image, ball_iff hc, ball_iff hc]
  constructor
  · rintro ⟨⟨r, b, k, j, hv, hle, rfl⟩, hn⟩
    refine ⟨(r, b, k, j), (mem_Sph hc).mpr ⟨hv, ?_⟩, rfl⟩
    by_contra hne
    exact hn ⟨r, b, k, j, hv, by omega, rfl⟩
  · rintro ⟨⟨r, b, k, j⟩, hc', rfl⟩
    obtain ⟨hv, hval⟩ := (mem_Sph hc).mp hc'
    refine ⟨⟨r, b, k, j, hv, hval.le, rfl⟩, ?_⟩
    rintro ⟨r', b', k', j', hv', hle, hd⟩
    obtain ⟨rfl, rfl, rfl, rfl⟩ := dec_inj hc hv' hv hd
    omega

theorem card_step (hc : C.check = true) (n : ℕ) :
    ((ball C.adj C.x0 (n + 1)).card : ℤ) - (ball C.adj C.x0 n).card = C.A (n + 1) := by
  have h1 := Finset.card_sdiff_add_card_eq_card (ball_mono (C := C) n)
  have h2 : (ball C.adj C.x0 (n + 1) \ ball C.adj C.x0 n).card = C.A (n + 1) := by
    rw [sphere_eq hc, Finset.card_image_of_injOn, card_Sph hc]
    rintro ⟨r, b, k, j⟩ h1 ⟨r', b', k', j'⟩ h2 hd
    obtain ⟨hv, -⟩ := (mem_Sph hc).mp h1
    obtain ⟨hv', -⟩ := (mem_Sph hc).mp h2
    obtain ⟨rfl, rfl, rfl, rfl⟩ := dec_inj hc hv hv' hd
    rfl
  omega

theorem gcnt_rec {M w L n : ℕ} (hM : 0 < M) (hML : M ∣ L) (hw : w ≤ n) :
    gcnt M w (n + 2 * L) + gcnt M w n = 2 * gcnt M w (n + L) := by
  obtain ⟨c, rfl⟩ := hML
  unfold gcnt
  have e2 : n + 2 * (M * c) - w = (n - w) + M * (2 * c) := by
    rw [show M * (2 * c) = 2 * (M * c) by ring]; omega
  have e1 : n + M * c - w = (n - w) + M * c := by omega
  rw [e2, e1]
  have d2 : M ∣ (n - w) + M * (2 * c) ↔ M ∣ (n - w) := Nat.dvd_add_left (Dvd.intro _ rfl)
  have d1 : M ∣ (n - w) + M * c ↔ M ∣ (n - w) := Nat.dvd_add_left (Dvd.intro _ rfl)
  have q2 : ((n - w) + M * (2 * c)) / M = (n - w) / M + 2 * c := Nat.add_mul_div_left _ _ hM
  have q1 : ((n - w) + M * c) / M = (n - w) / M + c := Nat.add_mul_div_left _ _ hM
  have t2 : w ≤ n + 2 * (M * c) := by omega
  have t1 : w ≤ n + M * c := by omega
  simp only [d2, d1, q2, q1, t2, t1, hw, true_and]
  split_ifs <;> omega

theorem v_le_vtop (r b : ℕ) : (C.bas r b).v ≤ C.vtop r b := by
  unfold vtop; split_ifs <;> omega

theorem pcard_rec (hc : C.check = true) {r b n : ℕ} (hv : C.vtop r b < n) :
    C.pcard r b (n + 2 * C.L) + C.pcard r b n = 2 * C.pcard r b (n + C.L) := by
  have hvn : (C.bas r b).v < n := lt_of_le_of_lt (v_le_vtop r b) hv
  unfold pcard pcB
  by_cases h0 : (C.reg r).kind = 0
  · rw [if_pos h0, if_pos h0, if_pos h0]
    split_ifs <;> omega
  rw [if_neg h0, if_neg h0, if_neg h0]
  by_cases h2 : (C.reg r).kind = 1
  · rw [if_pos h2, if_pos h2, if_pos h2]
    obtain ⟨hT, hL⟩ := kind1_facts hc h0
    have hd : (C.reg r).lT ∣ C.L := Nat.dvd_of_mod_eq_zero hL
    have e2 : n + 2 * C.L - (C.bas r b).v = (n - (C.bas r b).v) + 2 * C.L := by omega
    have e1 : n + C.L - (C.bas r b).v = (n - (C.bas r b).v) + C.L := by omega
    rw [e2, e1]
    have d2 : (C.reg r).lT ∣ (n - (C.bas r b).v) + 2 * C.L ↔ (C.reg r).lT ∣ (n - (C.bas r b).v) :=
      Nat.dvd_add_left (Dvd.dvd.mul_left hd 2)
    have d1 : (C.reg r).lT ∣ (n - (C.bas r b).v) + C.L ↔ (C.reg r).lT ∣ (n - (C.bas r b).v) :=
      Nat.dvd_add_left hd
    have t2 : (C.bas r b).v ≤ n + 2 * C.L := by omega
    have t1 : (C.bas r b).v ≤ n + C.L := by omega
    have t0 : (C.bas r b).v ≤ n := by omega
    simp only [d2, d1, t2, t1, t0, true_and]
    split_ifs <;> omega
  rw [if_neg h2, if_neg h2, if_neg h2]
  obtain ⟨hT, hal, hbe, -, hL⟩ := kind2_facts hc h0 h2
  have hd : (C.reg r).al * (C.reg r).lT ∣ C.L := Nat.dvd_of_mod_eq_zero hL
  have hMp : 0 < (C.reg r).al * (C.reg r).lT := Nat.mul_pos hal hT
  have hk1 : ¬ (C.reg r).kind ≤ 1 := by omega
  unfold vtop at hv
  rw [if_neg hk1] at hv
  rw [← List.sum_map_add, ← List.sum_map_mul_left]
  congr 1
  apply List.map_congr_left
  intro ρ hρ
  rw [List.mem_range] at hρ
  rw [← List.sum_map_add, ← List.sum_map_mul_left]
  congr 1
  apply List.map_congr_left
  intro σ hσ
  rw [List.mem_range] at hσ
  apply gcnt_rec hMp hd
  have a1 : (C.reg r).lT * ρ ≤ (C.reg r).lT * ((C.reg r).al - 1) := Nat.mul_le_mul_left _ (by omega)
  have a2 : (C.reg r).lU * σ ≤ (C.reg r).lU * ((C.reg r).be - 1) := Nat.mul_le_mul_left _ (by omega)
  omega

theorem A_rec (hc : C.check = true) {V : ℕ}
    (hV : ∀ r < C.regs.length, ∀ b < (C.reg r).bases.length, C.vtop r b ≤ V) {n : ℕ}
    (hn : V < n) : C.A (n + 2 * C.L) + C.A n = 2 * C.A (n + C.L) := by
  unfold A
  rw [← List.sum_map_add, ← List.sum_map_mul_left]
  congr 1
  apply List.map_congr_left
  intro r hr
  rw [List.mem_range] at hr
  rw [← List.sum_map_add, ← List.sum_map_mul_left]
  congr 1
  apply List.map_congr_left
  intro b hb
  rw [List.mem_range] at hb
  exact pcard_rec hc (lt_of_le_of_lt (hV r hr b hb) hn)

end Cfg

theorem zero_of_window {g : ℕ → ℤ} {L N : ℕ} (hL0 : 0 < L) (hrec : ∀ n, N ≤ n → g (n + 2 * L) + g n = 2 * g (n + L))
    (hw : ∀ n, N ≤ n → n < N + 2 * L → g n = 0) : ∀ n, N ≤ n → g n = 0 := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro hn
    rcases Nat.lt_or_ge n (N + 2 * L) with h | h
    · exact hw n hn h
    · obtain ⟨n', rfl⟩ : ∃ n', n = n' + 2 * L := ⟨n - 2 * L, by omega⟩
      have h1 := hrec n' (by omega)
      rw [ih n' (by omega) (by omega), ih (n' + L) (by omega) (by omega)] at h1
      linarith

open PowerSeries in
noncomputable def polyOf : List ℤ → PowerSeries ℤ
  | [] => 0
  | c :: l => PowerSeries.C c + PowerSeries.X * polyOf l

def conv (a : ℕ → ℤ) : List ℤ → ℕ → ℤ
  | [], _ => 0
  | c :: l, 0 => c * a 0
  | c :: l, n + 1 => c * a (n + 1) + conv a l n

open PowerSeries in
theorem coeff_mul_polyOf (a : ℕ → ℤ) (l : List ℤ) (n : ℕ) :
    coeff n (mk a * polyOf l) = conv a l n := by
  induction l generalizing n with
  | nil => simp [polyOf, conv]
  | cons c l ih =>
    rw [polyOf, mul_add, mul_comm (mk a) (C c), mul_left_comm, map_add, coeff_C_mul, coeff_mk]
    cases n with
    | zero => simp [conv]
    | succ n => rw [coeff_succ_X_mul, ih]; simp [conv]

open PowerSeries in
theorem coeff_polyOf (l : List ℤ) (n : ℕ) : coeff n (polyOf l) = l.getD n 0 := by
  induction l generalizing n with
  | nil => simp [polyOf]
  | cons c l ih =>
    cases n with
    | zero => simp [polyOf]
    | succ n => rw [polyOf, map_add, coeff_C, coeff_succ_X_mul, ih]; simp

open PowerSeries in
theorem gf_of_conv (a : ℕ → ℤ) (dl pl : List ℤ) (h : ∀ n, conv a dl n = pl.getD n 0) :
    mk a * polyOf dl = polyOf pl := by
  ext n
  rw [coeff_mul_polyOf, coeff_polyOf, h]

end GalCert

namespace GalCert
namespace Cfg
variable {m : ℕ} [NeZero m] {C : Cfg m}

def vbound (C : Cfg m) (V : ℕ) : Bool :=
  (List.range C.regs.length).all (fun r =>
    (List.range (C.reg r).bases.length).all (fun b => decide (C.vtop r b ≤ V)))

theorem vbound_spec {V : ℕ} (h : C.vbound V = true) :
    ∀ r < C.regs.length, ∀ b < (C.reg r).bases.length, C.vtop r b ≤ V := by
  intro r hr b hb
  have := all_range (all_range h hr) hb
  simpa using this

theorem lin_rec (hc : C.check = true) {V : ℕ} (hV : C.vbound V = true) (cs : List (ℤ × ℕ))
    (hs : ∀ p ∈ cs, 1 ≤ p.2) (n : ℕ) (hn : V ≤ n) :
    (cs.map fun p => p.1 * (C.A (n + 2 * C.L + p.2) : ℤ)).sum +
      (cs.map fun p => p.1 * (C.A (n + p.2) : ℤ)).sum =
      2 * (cs.map fun p => p.1 * (C.A (n + C.L + p.2) : ℤ)).sum := by
  induction cs with
  | nil => simp
  | cons p cs ih =>
    simp only [List.map_cons, List.sum_cons]
    have h1 := ih (fun q hq => hs q (List.mem_cons_of_mem _ hq))
    have hp := hs p (List.mem_cons_self ..)
    have h2 := A_rec hc (vbound_spec hV) (n := n + p.2) (by omega)
    rw [show n + p.2 + 2 * C.L = n + 2 * C.L + p.2 by omega,
      show n + p.2 + C.L = n + C.L + p.2 by omega] at h2
    have h3 : (C.A (n + 2 * C.L + p.2) : ℤ) + C.A (n + p.2) = 2 * C.A (n + C.L + p.2) := by
      exact_mod_cast h2
    linear_combination h1 + p.1 * h3

theorem lin_zero (hc : C.check = true) {V : ℕ} (hV : C.vbound V = true) (cs : List (ℤ × ℕ))
    (hs : ∀ p ∈ cs, 1 ≤ p.2)
    (hw : ∀ n < V + 2 * C.L, (cs.map fun p => p.1 * (C.A (n + p.2) : ℤ)).sum = 0) :
    ∀ n, (cs.map fun p => p.1 * (C.A (n + p.2) : ℤ)).sum = 0 := by
  have F := facts C hc
  intro n
  rcases Nat.lt_or_ge n (V + 2 * C.L) with h | h
  · exact hw n h
  · refine zero_of_window (g := fun n => (cs.map fun p => p.1 * (C.A (n + p.2) : ℤ)).sum)
      (L := C.L) (N := V) F.Lpos (fun n hn => lin_rec hc hV cs hs n hn) (fun n _ h2 => hw n h2) n
      (by omega)

end Cfg
end GalCert

namespace GalCert

theorem conv_cs (a : ℕ → ℤ) (l : List ℤ) (k : ℕ) :
    conv a l (k + l.length) = ((List.range l.length).map fun i => l.getD i 0 * a (k + l.length - i)).sum := by
  induction l generalizing k with
  | nil => simp [conv]
  | cons c l ih =>
    rw [List.length_cons, show k + (l.length + 1) = (k + l.length) + 1 by omega, conv, ih,
      List.range_succ_eq_map, List.map_cons, List.sum_cons, List.map_map]
    simp only [List.getD_cons_zero, Nat.sub_zero, Function.comp_def, List.getD_cons_succ]
    congr 2
    apply List.map_congr_left
    intro i hi
    rw [List.mem_range] at hi
    congr 2
    omega

def csOf (l : List ℤ) (M : ℕ) : List (ℤ × ℕ) := (List.range l.length).map fun i => (l.getD i 0, M - i)

theorem csOf_pos (l : List ℤ) (M : ℕ) (hM : l.length ≤ M) : ∀ p ∈ csOf l M, 1 ≤ p.2 := by
  intro p hp
  unfold csOf at hp
  rw [List.mem_map] at hp
  obtain ⟨i, hi, rfl⟩ := hp
  rw [List.mem_range] at hi
  simp only
  omega

namespace Cfg
variable {m : ℕ} [NeZero m] {C : Cfg m}

theorem gf_from (hc : C.check = true) {V : ℕ} (hV : C.vbound V = true) (a : ℕ → ℤ)
    (ha : ∀ n, 1 ≤ n → a n = C.A n) (dl pl : List ℤ) (M : ℕ) (hM : dl.length ≤ M)
    (hP : pl.length ≤ M)
    (hw : ∀ n < V + 2 * C.L, ((csOf dl M).map fun p => p.1 * (C.A (n + p.2) : ℤ)).sum = 0)
    (hsmall : ∀ n < M, conv a dl n = pl.getD n 0) :
    PowerSeries.mk a * polyOf dl = polyOf pl := by
  apply gf_of_conv
  intro n
  rcases Nat.lt_or_ge n M with h | h
  · exact hsmall n h
  · obtain ⟨k, rfl⟩ : ∃ k, n = k + M := ⟨n - M, by omega⟩
    rw [List.getD_eq_default _ _ (by omega),
      show k + M = (k + (M - dl.length)) + dl.length by omega, conv_cs]
    have hz := lin_zero hc hV (csOf dl M) (csOf_pos dl M hM) hw k
    unfold csOf at hz
    rw [List.map_map] at hz
    refine Eq.trans ?_ hz
    congr 1
    apply List.map_congr_left
    intro i hi
    rw [List.mem_range] at hi
    simp only [Function.comp_apply]
    rw [ha _ (by omega), show k + (M - dl.length) + dl.length - i = k + (M - i) by omega]

end Cfg
end GalCert

namespace GalCert
namespace Cfg
variable {m : ℕ} [NeZero m] {C : Cfg m}

theorem A_of_list {N : ℕ} {Av : List ℕ} (hAv : (List.range N).map C.Af = Av) {n : ℕ} (hn : n < N) :
    C.A n = Av.getD n 0 := by
  have h3 : n < ((List.range N).map C.Af).length := by simpa using hn
  rw [← hAv, ← Af_eq, List.getD_eq_getElem _ _ h3]
  simp

theorem window_of_list {N : ℕ} {Av : List ℕ} (hAv : (List.range N).map C.Af = Av) (cs : List (ℤ × ℕ))
    (W : ℕ) (hN : ∀ p ∈ cs, W + p.2 ≤ N)
    (hw : ∀ n < W, (cs.map fun p => p.1 * (Av.getD (n + p.2) 0 : ℤ)).sum = 0) :
    ∀ n < W, (cs.map fun p => p.1 * (C.A (n + p.2) : ℤ)).sum = 0 := by
  intro n hn
  refine Eq.trans ?_ (hw n hn)
  congr 1
  apply List.map_congr_left
  intro p hp
  have hlt : n + p.2 < N := by have := hN p hp; omega
  rw [A_of_list hAv hlt]

end Cfg
end GalCert


namespace P311861
open OMA.S_oeis_a311861

open GalCert in
set_option maxRecDepth 100000 in
def regsData : List (GalCert.Region 12) :=
  let a : Rule := .s 9 0; let b : Rule := .s 8 0; let c : Rule := .s 7 0; let d : Rule := .s 6 0; let e : Rule := .s 11 0; let f : Rule := .s 10 0; let g : Rule := .s 2 0; let h : Rule := .s 5 0; let i : Rule := .s 4 0; let j : Rule := .s 1 0; let k : Rule := .s 3 0; let l : Rule := .s 0 0; let m : Rule := .s 21 0; let n : Rule := .s 20 0; let o : Rule := .s 19 0; let p : Rule := .s 18 0; let q : Rule := .s 23 0; let r : Rule := .s 22 0; let s : Rule := .s 17 0; let t : Rule := .s 16 0; let u : Rule := .s 14 0; let v : Rule := .s 13 0; let w : Rule := .s 12 0; let x : Rule := .s 15 0; let y : Rule := .f ⟨0, 0, 0, 0, 0, 0, 0, 0, 0⟩; let z : Rule := .s 7 2; let a1 : Rule := .s 5 1; let b1 : Rule := .s 11 1; let c1 : Rule := .s 10 2; let d1 : Rule := .f ⟨7, 21, 0, 0, 0, 0, 0, 0, 0⟩; let e1 : Rule := .f ⟨7, 20, 0, 0, 0, 0, 0, 0, 0⟩; let f1 : Rule := .f ⟨7, 19, 0, 0, 0, 0, 0, 0, 0⟩; let g1 : Rule := .f ⟨7, 18, 0, 0, 0, 0, 0, 0, 0⟩; let h1 : Rule := .f ⟨7, 15, 0, 0, 0, 0, 0, 0, 0⟩; let i1 : Rule := .f ⟨10, 9, 0, 0, 0, 0, 0, 0, 0⟩; let j1 : Rule := .f ⟨10, 8, 0, 0, 0, 0, 0, 0, 0⟩; let k1 : Rule := .f ⟨10, 7, 0, 0, 0, 0, 0, 0, 0⟩; let l1 : Rule := .f ⟨10, 6, 0, 0, 0, 0, 0, 0, 0⟩; let m1 : Rule := .f ⟨10, 0, 0, 0, 0, 0, 0, 0, 0⟩; let n1 : Rule := .s 8 2; let o1 : Rule := .s 4 2; let p1 : Rule := .s 2 2; let q1 : Rule := .s 2 1; let r1 : Rule := .s 1 1; let s1 : Rule := .f ⟨5, 9, 0, 0, 0, 0, 0, 0, 0⟩; let t1 : Rule := .f ⟨5, 8, 0, 0, 0, 0, 0, 0, 0⟩; let u1 : Rule := .f ⟨5, 7, 0, 0, 0, 0, 0, 0, 0⟩; let v1 : Rule := .f ⟨5, 6, 0, 0, 0, 0, 0, 0, 0⟩; let w1 : Rule := .f ⟨5, 0, 0, 0, 0, 0, 0, 0, 0⟩; let x1 : Rule := .f ⟨4, 9, 0, 0, 0, 0, 0, 0, 0⟩; let y1 : Rule := .f ⟨4, 8, 0, 0, 0, 0, 0, 0, 0⟩; let z1 : Rule := .f ⟨4, 7, 0, 0, 0, 0, 0, 0, 0⟩; let a2 : Rule := .f ⟨4, 6, 0, 0, 0, 0, 0, 0, 0⟩; let b2 : Rule := .f ⟨4, 0, 0, 0, 0, 0, 0, 0, 0⟩; let c2 : Rule := .f ⟨2, 9, 0, 0, 0, 0, 0, 0, 0⟩; let d2 : Rule := .f ⟨2, 8, 0, 0, 0, 0, 0, 0, 0⟩; let e2 : Rule := .f ⟨2, 7, 0, 0, 0, 0, 0, 0, 0⟩; let f2 : Rule := .f ⟨2, 6, 0, 0, 0, 0, 0, 0, 0⟩; let g2 : Rule := .f ⟨2, 3, 0, 0, 0, 0, 0, 0, 0⟩; let h2 : Rule := .f ⟨1, 9, 0, 0, 0, 0, 0, 0, 0⟩; let i2 : Rule := .f ⟨1, 8, 0, 0, 0, 0, 0, 0, 0⟩; let j2 : Rule := .f ⟨1, 7, 0, 0, 0, 0, 0, 0, 0⟩; let k2 : Rule := .f ⟨1, 6, 0, 0, 0, 0, 0, 0, 0⟩; let l2 : Rule := .f ⟨1, 3, 0, 0, 0, 0, 0, 0, 0⟩; let m2 : Rule := .f ⟨0, 9, 0, 0, 0, 0, 0, 0, 0⟩; let n2 : Rule := .f ⟨0, 8, 0, 0, 0, 0, 0, 0, 0⟩; let o2 : Rule := .f ⟨0, 7, 0, 0, 0, 0, 0, 0, 0⟩; let p2 : Rule := .f ⟨0, 6, 0, 0, 0, 0, 0, 0, 0⟩; let q2 : Rule := .f ⟨0, 3, 0, 0, 0, 0, 0, 0, 0⟩; let r2 : Rule := .f ⟨0, 2, 0, 0, 0, 0, 0, 0, 0⟩; let s2 : Rule := .s 6 2; let t2 : Rule := .s 4 1; let u2 : Rule := .s 1 2; let v2 : Rule := .s 0 2; let w2 : Rule := .s 11 2; let x2 : Rule := .s 10 1; let y2 : Rule := .f ⟨10, 11, 0, 0, 0, 0, 0, 0, 0⟩; let z2 : Rule := .f ⟨10, 10, 0, 0, 0, 0, 0, 0, 0⟩; let a3 : Rule := .f ⟨7, 23, 0, 0, 0, 0, 0, 0, 0⟩; let b3 : Rule := .f ⟨7, 22, 0, 0, 0, 0, 0, 0, 0⟩; let c3 : Rule := .f ⟨7, 21, 0, 0, 0, 1, 0, 1, 0⟩; let d3 : Rule := .f ⟨7, 20, 0, 0, 0, 1, 0, 1, 0⟩; let e3 : Rule := .f ⟨7, 19, 1, 0, 1, 0, 0, 0, 0⟩; let f3 : Rule := .f ⟨7, 18, 1, 0, 1, 0, 0, 0, 0⟩; let g3 : Rule := .f ⟨7, 17, 0, 0, 0, 0, 0, 0, 0⟩; let h3 : Rule := .f ⟨7, 16, 0, 0, 0, 0, 0, 0, 0⟩; let i3 : Rule := .f ⟨7, 14, 0, 0, 0, 0, 0, 0, 0⟩; let j3 : Rule := .f ⟨7, 13, 0, 0, 0, 0, 0, 0, 0⟩; let k3 : Rule := .f ⟨7, 12, 0, 0, 0, 0, 0, 0, 0⟩; let l3 : Rule := .f ⟨5, 11, 0, 0, 0, 0, 0, 0, 0⟩; let m3 : Rule := .f ⟨5, 10, 0, 0, 0, 0, 0, 0, 0⟩; let n3 : Rule := .f ⟨4, 11, 0, 0, 0, 0, 0, 0, 0⟩; let o3 : Rule := .f ⟨4, 10, 0, 0, 0, 0, 0, 0, 0⟩; let p3 : Rule := .f ⟨2, 11, 0, 0, 0, 0, 0, 0, 0⟩; let q3 : Rule := .f ⟨2, 10, 0, 0, 0, 0, 0, 0, 0⟩; let r3 : Rule := .f ⟨12, 9, 0, 0, 0, 1, 0, 1, 0⟩; let s3 : Rule := .f ⟨12, 9, 0, 0, 0, 0, 0, 0, 0⟩; let t3 : Rule := .f ⟨12, 8, 0, 0, 0, 1, 0, 1, 0⟩; let u3 : Rule := .f ⟨12, 8, 0, 0, 0, 0, 0, 0, 0⟩; let v3 : Rule := .f ⟨11, 9, 1, 0, 1, 0, 0, 0, 0⟩; let w3 : Rule := .f ⟨11, 9, 0, 0, 0, 0, 0, 0, 0⟩; let x3 : Rule := .f ⟨11, 8, 1, 0, 1, 0, 0, 0, 0⟩; let y3 : Rule := .f ⟨11, 8, 0, 0, 0, 0, 0, 0, 0⟩; let z3 : Rule := .f ⟨10, 9, 1, 0, 1, 0, 0, 0, 0⟩; let a4 : Rule := .f ⟨10, 8, 1, 0, 1, 0, 0, 0, 0⟩; let b4 : Rule := .f ⟨10, 7, 0, 0, 0, 1, 0, 1, 0⟩; let c4 : Rule := .f ⟨10, 6, 0, 0, 0, 1, 0, 1, 0⟩; let d4 : Rule := .f ⟨10, 5, 0, 0, 0, 0, 0, 0, 0⟩; let e4 : Rule := .f ⟨10, 4, 0, 0, 0, 0, 0, 0, 0⟩; let f4 : Rule := .f ⟨10, 3, 0, 0, 0, 0, 0, 0, 0⟩; let g4 : Rule := .f ⟨10, 2, 0, 0, 0, 0, 0, 0, 0⟩; let h4 : Rule := .f ⟨10, 1, 0, 0, 0, 0, 0, 0, 0⟩; let i4 : Rule := .f ⟨1, 11, 0, 0, 0, 0, 0, 0, 0⟩; let j4 : Rule := .f ⟨1, 10, 0, 0, 0, 0, 0, 0, 0⟩; let k4 : Rule := .f ⟨0, 11, 0, 0, 0, 0, 0, 0, 0⟩; let l4 : Rule := .f ⟨0, 10, 0, 0, 0, 0, 0, 0, 0⟩; let m4 : Rule := .s 9 2; let n4 : Rule := .s 5 2; let o4 : Rule := .s 3 1; let p4 : Rule := .f ⟨9, 7, 0, 0, 0, 1, 0, 1, 0⟩; let q4 : Rule := .f ⟨9, 7, 0, 0, 0, 0, 0, 0, 0⟩; let r4 : Rule := .f ⟨9, 6, 0, 0, 0, 1, 0, 1, 0⟩; let s4 : Rule := .f ⟨9, 6, 0, 0, 0, 0, 0, 0, 0⟩; let t4 : Rule := .f ⟨8, 7, 1, 0, 1, 0, 0, 0, 0⟩; let u4 : Rule := .f ⟨8, 7, 0, 0, 0, 0, 0, 0, 0⟩; let v4 : Rule := .f ⟨8, 6, 1, 0, 1, 0, 0, 0, 0⟩; let w4 : Rule := .f ⟨8, 6, 0, 0, 0, 0, 0, 0, 0⟩; let x4 : Rule := .f ⟨6, 9, 0, 0, 0, 0, 0, 0, 0⟩; let y4 : Rule := .f ⟨6, 8, 0, 0, 0, 0, 0, 0, 0⟩; let z4 : Rule := .f ⟨6, 3, 0, 0, 0, 0, 0, 0, 0⟩; let a5 : Rule := .f ⟨6, 0, 0, 0, 0, 0, 0, 0, 0⟩; let b5 : Rule := .f ⟨5, 9, 0, 1, 1, 0, 0, 0, 0⟩; let c5 : Rule := .f ⟨5, 8, 0, 1, 1, 0, 0, 0, 0⟩; let d5 : Rule := .f ⟨5, 7, 1, 0, 1, 0, 0, 0, 0⟩; let e5 : Rule := .f ⟨5, 6, 1, 0, 1, 0, 0, 0, 0⟩; let f5 : Rule := .f ⟨5, 5, 0, 0, 0, 0, 0, 0, 0⟩; let g5 : Rule := .f ⟨5, 4, 0, 0, 0, 0, 0, 0, 0⟩; let h5 : Rule := .f ⟨5, 3, 0, 0, 0, 0, 0, 0, 0⟩; let i5 : Rule := .f ⟨5, 2, 0, 0, 0, 0, 0, 0, 0⟩; let j5 : Rule := .f ⟨5, 1, 0, 0, 0, 0, 0, 0, 0⟩; let k5 : Rule := .f ⟨4, 9, 0, 1, 1, 0, 0, 0, 0⟩; let l5 : Rule := .f ⟨4, 8, 0, 1, 1, 0, 0, 0, 0⟩; let m5 : Rule := .f ⟨4, 7, 1, 0, 1, 0, 0, 0, 0⟩; let n5 : Rule := .f ⟨4, 6, 1, 0, 1, 0, 0, 0, 0⟩; let o5 : Rule := .f ⟨4, 5, 0, 0, 0, 0, 0, 0, 0⟩; let p5 : Rule := .f ⟨4, 4, 0, 0, 0, 0, 0, 0, 0⟩; let q5 : Rule := .f ⟨4, 3, 0, 0, 0, 0, 0, 0, 0⟩; let r5 : Rule := .f ⟨4, 2, 0, 0, 0, 0, 0, 0, 0⟩; let s5 : Rule := .f ⟨4, 1, 0, 0, 0, 0, 0, 0, 0⟩; let t5 : Rule := .f ⟨3, 7, 0, 0, 0, 0, 0, 0, 0⟩; let u5 : Rule := .f ⟨3, 6, 0, 0, 0, 0, 0, 0, 0⟩; let v5 : Rule := .f ⟨3, 3, 0, 0, 0, 0, 0, 0, 0⟩; let w5 : Rule := .f ⟨3, 0, 0, 0, 0, 0, 0, 0, 0⟩; let x5 : Rule := .f ⟨2, 9, 1, 0, 1, 0, 0, 0, 0⟩; let y5 : Rule := .f ⟨2, 8, 1, 0, 1, 0, 0, 0, 0⟩; let z5 : Rule := .f ⟨2, 7, 0, 1, 1, 0, 0, 0, 0⟩; let a6 : Rule := .f ⟨2, 6, 0, 1, 1, 0, 0, 0, 0⟩; let b6 : Rule := .f ⟨2, 5, 0, 0, 0, 0, 0, 0, 0⟩; let c6 : Rule := .f ⟨2, 4, 0, 0, 0, 0, 0, 0, 0⟩; let d6 : Rule := .f ⟨2, 2, 0, 0, 0, 0, 0, 0, 0⟩; let e6 : Rule := .f ⟨2, 1, 0, 0, 0, 0, 0, 0, 0⟩; let f6 : Rule := .f ⟨2, 0, 0, 0, 0, 0, 0, 0, 0⟩; let g6 : Rule := .f ⟨1, 9, 1, 0, 1, 0, 0, 0, 0⟩; let h6 : Rule := .f ⟨1, 8, 1, 0, 1, 0, 0, 0, 0⟩; let i6 : Rule := .f ⟨1, 7, 0, 1, 1, 0, 0, 0, 0⟩; let j6 : Rule := .f ⟨1, 6, 0, 1, 1, 0, 0, 0, 0⟩; let k6 : Rule := .f ⟨1, 5, 0, 0, 0, 0, 0, 0, 0⟩; let l6 : Rule := .f ⟨1, 4, 0, 0, 0, 0, 0, 0, 0⟩; let m6 : Rule := .f ⟨1, 2, 0, 0, 0, 0, 0, 0, 0⟩; let n6 : Rule := .f ⟨1, 1, 0, 0, 0, 0, 0, 0, 0⟩; let o6 : Rule := .f ⟨1, 0, 0, 0, 0, 0, 0, 0, 0⟩; let p6 : Rule := .f ⟨0, 5, 0, 0, 0, 0, 0, 0, 0⟩; let q6 : Rule := .f ⟨0, 4, 0, 0, 0, 0, 0, 0, 0⟩; let r6 : Rule := .f ⟨0, 1, 0, 0, 0, 0, 0, 0, 0⟩; let s6 : Rule := .s 6 3; 
  [
  ⟨0, 0, 0, 0, 0, [(1, 0, 0), (-1, 0, 0), (0, 1, 0), (0, -1, 0)], 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
   [⟨0, 0, 0, 2, [[a5], [h1], [j], [w5]], [r1]⟩,
    ⟨0, 0, 1, 1, [[.f ⟨6, 1, 0, 0, 0, 0, 0, 0, 0⟩], [l], [g], [.f ⟨3, 1, 0, 0, 0, 0, 0, 0, 0⟩]], [q1]⟩,
    ⟨0, 0, 2, 0, [[.f ⟨6, 2, 0, 0, 0, 0, 0, 0, 0⟩], [j], [i], [.f ⟨3, 2, 0, 0, 0, 0, 0, 0, 0⟩]], [y]⟩,
    ⟨0, 0, 3, 9, [[z4], [h], [m1], [v5]], [a1]⟩,
    ⟨0, 0, 4, 1, [[.f ⟨6, 4, 0, 0, 0, 0, 0, 0, 0⟩], [g], [d], [.f ⟨3, 4, 0, 0, 0, 0, 0, 0, 0⟩]], [p1]⟩,
    ⟨0, 0, 5, 8, [[.f ⟨6, 5, 0, 0, 0, 0, 0, 0, 0⟩], [k], [c], [.f ⟨3, 5, 0, 0, 0, 0, 0, 0, 0⟩]], [z]⟩,
    ⟨0, 0, 6, 2, [[.f ⟨6, 6, 0, 0, 0, 0, 0, 0, 0⟩], [y4], [i], [b], [u5]], [o1]⟩,
    ⟨0, 0, 7, 7, [[.f ⟨6, 7, 0, 0, 0, 0, 0, 0, 0⟩], [x4], [h], [a], [t5]], [.f ⟨6, 9, 0, 0, 0, 0, 0, 0, 3⟩]⟩,
    ⟨0, 0, 8, 3, [[y4], [d], [f], [u5], [.f ⟨3, 8, 0, 0, 0, 0, 0, 0, 0⟩]], [s6]⟩,
    ⟨0, 0, 9, 6, [[x4], [c], [e], [t5], [.f ⟨3, 9, 0, 0, 0, 0, 0, 0, 0⟩]], [b1]⟩,
    ⟨0, 0, 10, 4, [[.f ⟨6, 10, 0, 0, 0, 0, 0, 0, 0⟩], [b], [e], [.f ⟨3, 10, 0, 0, 0, 0, 0, 0, 0⟩]], [n1]⟩,
    ⟨0, 0, 11, 5, [[.f ⟨6, 11, 0, 0, 0, 0, 0, 0, 0⟩], [a], [f], [.f ⟨3, 11, 0, 0, 0, 0, 0, 0, 0⟩]], [c1]⟩]⟩,
  ⟨1, -1, -1, 0, 0, [(1, -1, 0), (-1, 1, 0), (-1, -1, 2)], -1, -1, 2, 2, 0, 0, 0, 0, 12, 0, 0, 0,
   [⟨-1, -1, 0, 14, [[.f ⟨12, 0, 0, 0, 0, 0, 0, 0, 0⟩, .f ⟨12, 0, 0, 0, 0, 1, 0, 1, 0⟩], [.f ⟨7, 15, 0, 0, 1, 0, 0, 0, 0⟩, .f ⟨7, 15, 1, 0, 2, 0, 0, 0, 0⟩], [j, j], [k3, .f ⟨7, 12, 1, 0, 1, 0, 0, 0, 0⟩]], [r1, r1]⟩,
    ⟨-1, -1, 1, 13, [[.f ⟨12, 1, 0, 0, 0, 0, 0, 0, 0⟩, .f ⟨12, 1, 0, 0, 0, 1, 0, 1, 0⟩], [l, l], [g, g], [j3, .f ⟨7, 13, 1, 0, 1, 0, 0, 0, 0⟩]], [q1, q1]⟩,
    ⟨-1, -1, 2, 12, [[.f ⟨12, 2, 0, 0, 0, 0, 0, 0, 0⟩, .f ⟨12, 2, 0, 0, 0, 1, 0, 1, 0⟩], [j, j], [i, i], [i3, .f ⟨7, 14, 1, 0, 1, 0, 0, 0, 0⟩]], [t2, t2]⟩,
    ⟨-1, -1, 3, 4, [[.f ⟨12, 3, 0, 0, 0, 0, 0, 0, 0⟩, .f ⟨12, 3, 0, 0, 0, 1, 0, 1, 0⟩], [h, h], [a5, .f ⟨12, 0, 0, 0, 0, 1, 0, 0, 0⟩], [h1, .f ⟨7, 15, 1, 0, 1, 0, 0, 0, 0⟩]], [.f ⟨6, 0, 0, 0, 0, 0, 0, 0, 1⟩, .f ⟨12, 0, 0, 0, 0, 1, 0, 0, 1⟩]⟩,
    ⟨-1, -1, 4, 11, [[.f ⟨12, 4, 0, 0, 0, 0, 0, 0, 0⟩, .f ⟨12, 4, 0, 0, 0, 1, 0, 1, 0⟩], [g, g], [d, d], [h3, .f ⟨7, 16, 1, 0, 1, 0, 0, 0, 0⟩]], [s2, s2]⟩,
    ⟨-1, -1, 5, 5, [[.f ⟨12, 5, 0, 0, 0, 0, 0, 0, 0⟩, .f ⟨12, 5, 0, 0, 0, 1, 0, 1, 0⟩], [k, k], [c, c], [g3, .f ⟨7, 17, 1, 0, 1, 0, 0, 0, 0⟩]], [o4, o4]⟩,
    ⟨-1, -1, 6, 10, [[.f ⟨12, 6, 0, 0, 0, 0, 0, 0, 0⟩, .f ⟨12, 6, 0, 0, 0, 1, 0, 1, 0⟩], [u3, t3], [i, i], [b, b], [g1, f3]], [.s 8 1, .s 8 1]⟩,
    ⟨-1, -1, 7, 6, [[.f ⟨12, 7, 0, 0, 0, 0, 0, 0, 0⟩, .f ⟨12, 7, 0, 0, 0, 1, 0, 1, 0⟩], [s3, r3], [h, h], [a, a], [f1, e3]], [n4, n4]⟩,
    ⟨-1, -1, 8, 9, [[u3, t3], [d, d], [f, f], [g1, f3], [e1, .f ⟨7, 20, 1, 0, 1, 0, 0, 0, 0⟩]], [x2, x2]⟩,
    ⟨-1, -1, 9, 6, [[s3, r3], [c, c], [e, e], [f1, e3], [d1, .f ⟨7, 21, 1, 0, 1, 0, 0, 0, 0⟩]], [.f ⟨7, 19, 0, 0, 0, 0, 0, 0, 1⟩, .f ⟨7, 19, 1, 0, 1, 0, 0, 0, 1⟩]⟩,
    ⟨-1, -1, 10, 8, [[.f ⟨12, 10, 0, 0, 0, 0, 0, 0, 0⟩, .f ⟨12, 10, 0, 0, 0, 1, 0, 1, 0⟩], [b, b], [e, e], [b3, .f ⟨7, 22, 1, 0, 1, 0, 0, 0, 0⟩]], [w2, w2]⟩,
    ⟨-1, -1, 11, 7, [[.f ⟨12, 11, 0, 0, 0, 0, 0, 0, 0⟩, .f ⟨12, 11, 0, 0, 0, 1, 0, 1, 0⟩], [a, a], [f, f], [a3, .f ⟨7, 23, 1, 0, 1, 0, 0, 0, 0⟩]], [m4, m4]⟩]⟩,
  ⟨1, 1, -1, 0, 0, [(1, 1, 0), (-1, -1, 0), (1, -1, 2)], 1, -1, 2, 2, 0, 0, 0, 0, 12, 0, 0, 0,
   [⟨1, -1, 0, 14, [[k3, .f ⟨7, 12, 0, 0, 0, 1, 0, 1, 0⟩], [.f ⟨7, 15, 0, 0, 0, 0, 0, 1, 0⟩, .f ⟨7, 15, 0, 0, 0, 1, 0, 2, 0⟩], [j, j], [.f ⟨8, 0, 0, 0, 0, 0, 0, 0, 0⟩, .f ⟨8, 0, 1, 0, 1, 0, 0, 0, 0⟩]], [r1, r1]⟩,
    ⟨1, -1, 1, 13, [[j3, .f ⟨7, 13, 0, 0, 0, 1, 0, 1, 0⟩], [l, l], [g, g], [.f ⟨8, 1, 0, 0, 0, 0, 0, 0, 0⟩, .f ⟨8, 1, 1, 0, 1, 0, 0, 0, 0⟩]], [q1, q1]⟩,
    ⟨1, -1, 2, 12, [[i3, .f ⟨7, 14, 0, 0, 0, 1, 0, 1, 0⟩], [j, j], [i, i], [.f ⟨8, 2, 0, 0, 0, 0, 0, 0, 0⟩, .f ⟨8, 2, 1, 0, 1, 0, 0, 0, 0⟩]], [t2, t2]⟩,
    ⟨1, -1, 3, 4, [[h1, .f ⟨7, 15, 0, 0, 0, 1, 0, 1, 0⟩], [h, h], [w5, .f ⟨8, 0, 1, 0, 0, 0, 0, 0, 0⟩], [.f ⟨8, 3, 0, 0, 0, 0, 0, 0, 0⟩, .f ⟨8, 3, 1, 0, 1, 0, 0, 0, 0⟩]], [.f ⟨7, 15, 0, 0, 0, 0, 0, 0, 3⟩, .f ⟨7, 15, 0, 0, 0, 1, 0, 1, 3⟩]⟩,
    ⟨1, -1, 4, 11, [[h3, .f ⟨7, 16, 0, 0, 0, 1, 0, 1, 0⟩], [g, g], [d, d], [.f ⟨8, 4, 0, 0, 0, 0, 0, 0, 0⟩, .f ⟨8, 4, 1, 0, 1, 0, 0, 0, 0⟩]], [s2, s2]⟩,
    ⟨1, -1, 5, 5, [[g3, .f ⟨7, 17, 0, 0, 0, 1, 0, 1, 0⟩], [k, k], [c, c], [.f ⟨8, 5, 0, 0, 0, 0, 0, 0, 0⟩, .f ⟨8, 5, 1, 0, 1, 0, 0, 0, 0⟩]], [.f ⟨7, 17, 0, 0, 0, 0, 0, 0, 3⟩, .f ⟨7, 17, 0, 0, 0, 1, 0, 1, 3⟩]⟩,
    ⟨1, -1, 6, 10, [[g1, .f ⟨7, 18, 0, 0, 0, 1, 0, 1, 0⟩], [e1, d3], [i, i], [b, b], [w4, v4]], [.f ⟨7, 20, 0, 0, 0, 0, 0, 0, 3⟩, .f ⟨7, 20, 0, 0, 0, 1, 0, 1, 3⟩]⟩,
    ⟨1, -1, 7, 6, [[f1, .f ⟨7, 19, 0, 0, 0, 1, 0, 1, 0⟩], [d1, c3], [h, h], [a, a], [u4, t4]], [.f ⟨7, 19, 0, 0, 0, 0, 0, 0, 4⟩, .f ⟨7, 19, 0, 0, 0, 1, 0, 1, 4⟩]⟩,
    ⟨1, -1, 8, 10, [[e1, d3], [d, d], [f, f], [w4, v4], [.f ⟨8, 8, 0, 0, 0, 0, 0, 0, 0⟩, .f ⟨8, 8, 1, 0, 1, 0, 0, 0, 0⟩]], [.f ⟨7, 20, 0, 0, 0, 0, 0, 0, 4⟩, .f ⟨7, 20, 0, 0, 0, 1, 0, 1, 4⟩]⟩,
    ⟨1, -1, 9, 7, [[d1, c3], [c, c], [e, e], [u4, t4], [.f ⟨8, 9, 0, 0, 0, 0, 0, 0, 0⟩, .f ⟨8, 9, 1, 0, 1, 0, 0, 0, 0⟩]], [.f ⟨7, 21, 0, 0, 0, 0, 0, 0, 4⟩, .f ⟨7, 21, 0, 0, 0, 1, 0, 1, 4⟩]⟩,
    ⟨1, -1, 10, 9, [[b3, .f ⟨7, 22, 0, 0, 0, 1, 0, 1, 0⟩], [b, b], [e, e], [.f ⟨8, 10, 0, 0, 0, 0, 0, 0, 0⟩, .f ⟨8, 10, 1, 0, 1, 0, 0, 0, 0⟩]], [.f ⟨7, 22, 0, 0, 0, 0, 0, 0, 3⟩, .f ⟨7, 22, 0, 0, 0, 1, 0, 1, 3⟩]⟩,
    ⟨1, -1, 11, 8, [[a3, .f ⟨7, 23, 0, 0, 0, 1, 0, 1, 0⟩], [a, a], [f, f], [.f ⟨8, 11, 0, 0, 0, 0, 0, 0, 0⟩, .f ⟨8, 11, 1, 0, 1, 0, 0, 0, 0⟩]], [.f ⟨7, 23, 0, 0, 0, 0, 0, 0, 3⟩, .f ⟨7, 23, 0, 0, 0, 1, 0, 1, 3⟩]⟩]⟩,
  ⟨1, 1, 0, 0, 0, [(0, 1, 0), (0, -1, 0), (1, 0, 1)], 1, 0, 1, 1, 0, 0, 0, 0, 1, 0, 0, 0,
   [⟨1, 0, 0, 3, [[y, l], [g2, .f ⟨8, 3, 0, 0, 0, 1, 0, 0, 0⟩], [j, j], [l, l]], [.f ⟨0, 0, 0, 0, 0, 0, 0, 0, 3⟩, .s 0 3]⟩,
    ⟨1, 0, 1, 2, [[r6, j], [l, l], [g, g], [j, j]], [.f ⟨0, 1, 0, 0, 0, 0, 0, 0, 3⟩, .s 1 3]⟩,
    ⟨1, 0, 2, 1, [[r2, g], [j, j], [i, i], [g, g]], [.f ⟨0, 2, 0, 0, 0, 0, 0, 0, 3⟩, .s 2 3]⟩,
    ⟨1, 0, 3, 9, [[q2, k], [h, h], [b2, .f ⟨9, 0, 1, 0, 0, 0, 0, 0, 0⟩], [k, k]], [a1, .s 3 3]⟩,
    ⟨1, 0, 4, 2, [[q6, i], [g, g], [d, d], [i, i]], [.f ⟨0, 4, 0, 0, 0, 0, 0, 0, 3⟩, .s 4 3]⟩,
    ⟨1, 0, 5, 8, [[p6, h], [k, k], [c, c], [h, h]], [z, .s 5 3]⟩,
    ⟨1, 0, 6, 3, [[p2, d], [n2, b], [i, i], [b, b], [d, d]], [.f ⟨0, 6, 0, 0, 0, 0, 0, 0, 4⟩, .s 6 4]⟩,
    ⟨1, 0, 7, 7, [[o2, c], [m2, a], [h, h], [a, a], [c, c]], [.f ⟨0, 9, 0, 0, 0, 0, 0, 0, 3⟩, .s 7 4]⟩,
    ⟨1, 0, 8, 4, [[n2, b], [d, d], [f, f], [d, d], [b, b]], [.f ⟨0, 8, 0, 0, 0, 0, 0, 0, 4⟩, .s 8 4]⟩,
    ⟨1, 0, 9, 7, [[m2, a], [c, c], [e, e], [c, c], [a, a]], [.f ⟨0, 9, 0, 0, 0, 0, 0, 0, 4⟩, .s 9 4]⟩,
    ⟨1, 0, 10, 5, [[l4, f], [b, b], [e, e], [f, f]], [.f ⟨0, 10, 0, 0, 0, 0, 0, 0, 3⟩, .s 10 3]⟩,
    ⟨1, 0, 11, 6, [[k4, e], [a, a], [f, f], [e, e]], [.f ⟨0, 11, 0, 0, 0, 0, 0, 0, 3⟩, .s 11 3]⟩]⟩,
  ⟨1, 1, 1, 0, 0, [(-1, 1, 0), (1, -1, 0), (1, 1, 2)], 1, 1, 2, 2, 0, 0, 0, 0, 12, 0, 0, 0,
   [⟨1, 1, 0, 10, [[m1, .f ⟨10, 0, 1, 0, 1, 0, 0, 0, 0⟩], [v5, .f ⟨9, 3, 0, 0, 0, 1, 0, 0, 0⟩], [j, j], [.f ⟨9, 0, 0, 0, 0, 0, 0, 0, 0⟩, .f ⟨9, 0, 0, 0, 0, 1, 0, 1, 0⟩]], [.f ⟨3, 3, 0, 0, 0, 0, 0, 0, 2⟩, .f ⟨9, 3, 0, 0, 0, 1, 0, 0, 2⟩]⟩,
    ⟨1, 1, 1, 11, [[h4, .f ⟨10, 1, 1, 0, 1, 0, 0, 0, 0⟩], [l, l], [g, g], [.f ⟨9, 1, 0, 0, 0, 0, 0, 0, 0⟩, .f ⟨9, 1, 0, 0, 0, 1, 0, 1, 0⟩]], [v2, v2]⟩,
    ⟨1, 1, 2, 12, [[g4, .f ⟨10, 2, 1, 0, 1, 0, 0, 0, 0⟩], [j, j], [i, i], [.f ⟨9, 2, 0, 0, 0, 0, 0, 0, 0⟩, .f ⟨9, 2, 0, 0, 0, 1, 0, 1, 0⟩]], [u2, u2]⟩,
    ⟨1, 1, 3, 21, [[f4, .f ⟨10, 3, 1, 0, 1, 0, 0, 0, 0⟩], [h, h], [.f ⟨10, 0, 0, 0, 1, 0, 0, 0, 0⟩, .f ⟨10, 0, 1, 0, 2, 0, 0, 0, 0⟩], [.f ⟨9, 3, 0, 0, 0, 0, 0, 0, 0⟩, .f ⟨9, 3, 0, 0, 0, 1, 0, 1, 0⟩]], [a1, a1]⟩,
    ⟨1, 1, 4, 13, [[e4, .f ⟨10, 4, 1, 0, 1, 0, 0, 0, 0⟩], [g, g], [d, d], [.f ⟨9, 4, 0, 0, 0, 0, 0, 0, 0⟩, .f ⟨9, 4, 0, 0, 0, 1, 0, 1, 0⟩]], [p1, p1]⟩,
    ⟨1, 1, 5, 20, [[d4, .f ⟨10, 5, 1, 0, 1, 0, 0, 0, 0⟩], [k, k], [c, c], [.f ⟨9, 5, 0, 0, 0, 0, 0, 0, 0⟩, .f ⟨9, 5, 0, 0, 0, 1, 0, 1, 0⟩]], [z, z]⟩,
    ⟨1, 1, 6, 14, [[l1, .f ⟨10, 6, 1, 0, 1, 0, 0, 0, 0⟩], [j1, a4], [i, i], [b, b], [s4, r4]], [o1, o1]⟩,
    ⟨1, 1, 7, 19, [[k1, .f ⟨10, 7, 1, 0, 1, 0, 0, 0, 0⟩], [i1, z3], [h, h], [a, a], [q4, p4]], [.f ⟨10, 9, 0, 0, 0, 0, 0, 0, 3⟩, .f ⟨10, 9, 1, 0, 1, 0, 0, 0, 3⟩]⟩,
    ⟨1, 1, 8, 15, [[j1, a4], [d, d], [f, f], [s4, r4], [.f ⟨9, 8, 0, 0, 0, 0, 0, 0, 0⟩, .f ⟨9, 8, 0, 0, 0, 1, 0, 1, 0⟩]], [s6, s6]⟩,
    ⟨1, 1, 9, 18, [[i1, z3], [c, c], [e, e], [q4, p4], [.f ⟨9, 9, 0, 0, 0, 0, 0, 0, 0⟩, .f ⟨9, 9, 0, 0, 0, 1, 0, 1, 0⟩]], [b1, b1]⟩,
    ⟨1, 1, 10, 16, [[z2, .f ⟨10, 10, 1, 0, 1, 0, 0, 0, 0⟩], [b, b], [e, e], [.f ⟨9, 10, 0, 0, 0, 0, 0, 0, 0⟩, .f ⟨9, 10, 0, 0, 0, 1, 0, 1, 0⟩]], [n1, n1]⟩,
    ⟨1, 1, 11, 17, [[y2, .f ⟨10, 11, 1, 0, 1, 0, 0, 0, 0⟩], [a, a], [f, f], [.f ⟨9, 11, 0, 0, 0, 0, 0, 0, 0⟩, .f ⟨9, 11, 0, 0, 0, 1, 0, 1, 0⟩]], [c1, c1]⟩]⟩,
  ⟨1, -1, 1, 0, 0, [(-1, -1, 0), (1, 1, 0), (-1, 1, 2)], -1, 1, 2, 2, 0, 0, 0, 0, 12, 0, 0, 0,
   [⟨-1, 1, 0, 10, [[.f ⟨11, 0, 0, 0, 0, 0, 0, 0, 0⟩, .f ⟨11, 0, 1, 0, 1, 0, 0, 0, 0⟩], [z4, .f ⟨11, 3, 1, 0, 0, 0, 0, 0, 0⟩], [j, j], [m1, .f ⟨10, 0, 0, 0, 0, 1, 0, 1, 0⟩]], [.f ⟨6, 3, 0, 0, 0, 0, 0, 0, 2⟩, .f ⟨11, 3, 1, 0, 0, 0, 0, 0, 2⟩]⟩,
    ⟨-1, 1, 1, 11, [[.f ⟨11, 1, 0, 0, 0, 0, 0, 0, 0⟩, .f ⟨11, 1, 1, 0, 1, 0, 0, 0, 0⟩], [l, l], [g, g], [h4, .f ⟨10, 1, 0, 0, 0, 1, 0, 1, 0⟩]], [v2, v2]⟩,
    ⟨-1, 1, 2, 12, [[.f ⟨11, 2, 0, 0, 0, 0, 0, 0, 0⟩, .f ⟨11, 2, 1, 0, 1, 0, 0, 0, 0⟩], [j, j], [i, i], [g4, .f ⟨10, 2, 0, 0, 0, 1, 0, 1, 0⟩]], [u2, u2]⟩,
    ⟨-1, 1, 3, 21, [[.f ⟨11, 3, 0, 0, 0, 0, 0, 0, 0⟩, .f ⟨11, 3, 1, 0, 1, 0, 0, 0, 0⟩], [h, h], [.f ⟨10, 0, 0, 0, 0, 0, 0, 1, 0⟩, .f ⟨10, 0, 0, 0, 0, 1, 0, 2, 0⟩], [f4, .f ⟨10, 3, 0, 0, 0, 1, 0, 1, 0⟩]], [a1, a1]⟩,
    ⟨-1, 1, 4, 13, [[.f ⟨11, 4, 0, 0, 0, 0, 0, 0, 0⟩, .f ⟨11, 4, 1, 0, 1, 0, 0, 0, 0⟩], [g, g], [d, d], [e4, .f ⟨10, 4, 0, 0, 0, 1, 0, 1, 0⟩]], [p1, p1]⟩,
    ⟨-1, 1, 5, 20, [[.f ⟨11, 5, 0, 0, 0, 0, 0, 0, 0⟩, .f ⟨11, 5, 1, 0, 1, 0, 0, 0, 0⟩], [k, k], [c, c], [d4, .f ⟨10, 5, 0, 0, 0, 1, 0, 1, 0⟩]], [z, z]⟩,
    ⟨-1, 1, 6, 14, [[.f ⟨11, 6, 0, 0, 0, 0, 0, 0, 0⟩, .f ⟨11, 6, 1, 0, 1, 0, 0, 0, 0⟩], [y3, x3], [i, i], [b, b], [l1, c4]], [o1, o1]⟩,
    ⟨-1, 1, 7, 19, [[.f ⟨11, 7, 0, 0, 0, 0, 0, 0, 0⟩, .f ⟨11, 7, 1, 0, 1, 0, 0, 0, 0⟩], [w3, v3], [h, h], [a, a], [k1, b4]], [.f ⟨11, 9, 0, 0, 0, 0, 0, 0, 3⟩, .f ⟨11, 9, 1, 0, 1, 0, 0, 0, 3⟩]⟩,
    ⟨-1, 1, 8, 15, [[y3, x3], [d, d], [f, f], [l1, c4], [j1, .f ⟨10, 8, 0, 0, 0, 1, 0, 1, 0⟩]], [s6, s6]⟩,
    ⟨-1, 1, 9, 18, [[w3, v3], [c, c], [e, e], [k1, b4], [i1, .f ⟨10, 9, 0, 0, 0, 1, 0, 1, 0⟩]], [b1, b1]⟩,
    ⟨-1, 1, 10, 16, [[.f ⟨11, 10, 0, 0, 0, 0, 0, 0, 0⟩, .f ⟨11, 10, 1, 0, 1, 0, 0, 0, 0⟩], [b, b], [e, e], [z2, .f ⟨10, 10, 0, 0, 0, 1, 0, 1, 0⟩]], [n1, n1]⟩,
    ⟨-1, 1, 11, 17, [[.f ⟨11, 11, 0, 0, 0, 0, 0, 0, 0⟩, .f ⟨11, 11, 1, 0, 1, 0, 0, 0, 0⟩], [a, a], [f, f], [y2, .f ⟨10, 11, 0, 0, 0, 1, 0, 1, 0⟩]], [c1, c1]⟩]⟩,
  ⟨1, -1, 0, 0, 0, [(0, -1, 0), (0, 1, 0), (-1, 0, 1)], -1, 0, 1, 1, 0, 0, 0, 0, 1, 0, 0, 0,
   [⟨-1, 0, 0, 3, [[l, l], [l2, .f ⟨12, 3, 1, 0, 0, 0, 0, 0, 0⟩], [j, j], [y, l]], [r1, r1]⟩,
    ⟨-1, 0, 1, 2, [[j, j], [l, l], [g, g], [r6, j]], [q1, q1]⟩,
    ⟨-1, 0, 2, 1, [[g, g], [j, j], [i, i], [r2, g]], [r2, g]⟩,
    ⟨-1, 0, 3, 9, [[k, k], [h, h], [w1, .f ⟨11, 0, 0, 0, 0, 1, 0, 0, 0⟩], [q2, k]], [a1, a1]⟩,
    ⟨-1, 0, 4, 2, [[i, i], [g, g], [d, d], [q6, i]], [p1, p1]⟩,
    ⟨-1, 0, 5, 8, [[h, h], [k, k], [c, c], [p6, h]], [z, z]⟩,
    ⟨-1, 0, 6, 3, [[d, d], [b, b], [i, i], [b, b], [p2, d]], [o1, o1]⟩,
    ⟨-1, 0, 7, 7, [[c, c], [a, a], [h, h], [a, a], [o2, c]], [.s 9 1, .s 9 1]⟩,
    ⟨-1, 0, 8, 3, [[b, b], [d, d], [f, f], [p2, d], [n2, b]], [.f ⟨0, 6, 0, 0, 0, 0, 0, 0, 1⟩, .s 6 1]⟩,
    ⟨-1, 0, 9, 6, [[a, a], [c, c], [e, e], [o2, c], [m2, a]], [b1, b1]⟩,
    ⟨-1, 0, 10, 4, [[f, f], [b, b], [e, e], [l4, f]], [n1, n1]⟩,
    ⟨-1, 0, 11, 5, [[e, e], [a, a], [f, f], [k4, e]], [c1, c1]⟩]⟩,
  ⟨2, -1, -1, 1, -1, [(-1, -1, 1), (1, -1, 1)], -1, -1, 1, 2, 1, -1, 1, 2, 12, 12, 1, 1,
   [⟨0, -2, 0, 26, [[w, w, w, w], [x, x, x, x], [j, j, j, j], [w, w, w, w]], [r1, r1, r1, r1]⟩,
    ⟨0, -2, 1, 25, [[v, v, v, v], [l, l, l, l], [g, g, g, g], [v, v, v, v]], [q1, q1, q1, q1]⟩,
    ⟨0, -2, 2, 24, [[u, u, u, u], [j, j, j, j], [i, i, i, i], [u, u, u, u]], [t2, t2, t2, t2]⟩,
    ⟨0, -2, 3, 15, [[x, x, x, x], [h, h, h, h], [w, w, w, w], [x, x, x, x]], [.s 12 1, .s 12 1, .s 12 1, .s 12 1]⟩,
    ⟨0, -2, 4, 23, [[t, t, t, t], [g, g, g, g], [d, d, d, d], [t, t, t, t]], [s2, s2, s2, s2]⟩,
    ⟨0, -2, 5, 16, [[s, s, s, s], [k, k, k, k], [c, c, c, c], [s, s, s, s]], [o4, o4, o4, o4]⟩,
    ⟨0, -2, 6, 22, [[p, p, p, p], [n, n, n, n], [i, i, i, i], [b, b, b, b], [p, p, p, p]], [.s 20 3, .s 20 3, .s 20 3, .s 20 3]⟩,
    ⟨0, -2, 7, 17, [[o, o, o, o], [m, m, m, m], [h, h, h, h], [a, a, a, a], [o, o, o, o]], [n4, n4, n4, n4]⟩,
    ⟨0, -2, 8, 21, [[n, n, n, n], [d, d, d, d], [f, f, f, f], [p, p, p, p], [n, n, n, n]], [x2, x2, x2, x2]⟩,
    ⟨0, -2, 9, 18, [[m, m, m, m], [c, c, c, c], [e, e, e, e], [o, o, o, o], [m, m, m, m]], [.s 7 3, .s 7 3, .s 7 3, .s 7 3]⟩,
    ⟨0, -2, 10, 20, [[r, r, r, r], [b, b, b, b], [e, e, e, e], [r, r, r, r]], [w2, w2, w2, w2]⟩,
    ⟨0, -2, 11, 19, [[q, q, q, q], [a, a, a, a], [f, f, f, f], [q, q, q, q]], [m4, m4, m4, m4]⟩,
    ⟨0, -1, 0, 14, [[o6, .f ⟨1, 0, 1, 0, 1, 0, 0, 0, 0⟩, l, l], [k, k, k, k], [v, v, v, v], [f6, l, .f ⟨2, 0, 0, 1, 1, 0, 0, 0, 0⟩, l]], [.s 13 1, .s 13 1, .s 13 1, .s 13 1]⟩,
    ⟨0, -1, 1, 13, [[n6, .f ⟨1, 1, 1, 0, 1, 0, 0, 0, 0⟩, j, j], [w, w, w, w], [u, u, u, u], [e6, j, .f ⟨2, 1, 0, 1, 1, 0, 0, 0, 0⟩, j]], [.s 14 1, .s 14 1, .s 14 1, .s 14 1]⟩,
    ⟨0, -1, 2, 12, [[m6, .f ⟨1, 2, 1, 0, 1, 0, 0, 0, 0⟩, g, g], [v, v, v, v], [t, t, t, t], [d6, g, .f ⟨2, 2, 0, 1, 1, 0, 0, 0, 0⟩, g]], [.s 16 1, .s 16 1, .s 16 1, .s 16 1]⟩,
    ⟨0, -1, 3, 3, [[l2, .f ⟨1, 3, 1, 0, 1, 0, 0, 0, 0⟩, k, k], [s, s, s, s], [y, .f ⟨1, 0, 1, 0, 0, 0, 0, 0, 0⟩, .f ⟨2, 0, 0, 1, 0, 0, 0, 0, 0⟩, l], [g2, k, .f ⟨2, 3, 0, 1, 1, 0, 0, 0, 0⟩, k]], [.f ⟨0, 0, 0, 0, 0, 0, 0, 0, 1⟩, .f ⟨1, 0, 1, 0, 0, 0, 0, 0, 1⟩, .f ⟨2, 0, 0, 1, 0, 0, 0, 0, 1⟩, .s 0 1]⟩,
    ⟨0, -1, 4, 11, [[l6, .f ⟨1, 4, 1, 0, 1, 0, 0, 0, 0⟩, i, i], [u, u, u, u], [p, p, p, p], [c6, i, .f ⟨2, 4, 0, 1, 1, 0, 0, 0, 0⟩, i]], [.s 18 2, .s 18 2, .s 18 2, .s 18 2]⟩,
    ⟨0, -1, 5, 4, [[k6, .f ⟨1, 5, 1, 0, 1, 0, 0, 0, 0⟩, h, h], [x, x, x, x], [o, o, o, o], [b6, h, .f ⟨2, 5, 0, 1, 1, 0, 0, 0, 0⟩, h]], [.s 15 1, .s 15 1, .s 15 1, .s 15 1]⟩,
    ⟨0, -1, 6, 10, [[k2, .f ⟨1, 6, 1, 0, 1, 0, 0, 0, 0⟩, d, d], [i2, h6, b, b], [t, t, t, t], [n, n, n, n], [f2, d, a6, d]], [.f ⟨1, 8, 0, 0, 0, 0, 0, 0, 3⟩, .f ⟨1, 8, 1, 0, 1, 0, 0, 0, 3⟩, .s 8 3, .s 8 3]⟩,
    ⟨0, -1, 7, 5, [[j2, .f ⟨1, 7, 1, 0, 1, 0, 0, 0, 0⟩, c, c], [h2, g6, a, a], [s, s, s, s], [m, m, m, m], [e2, c, z5, c]], [.s 17 2, .s 17 2, .s 17 2, .s 17 2]⟩,
    ⟨0, -1, 8, 9, [[i2, h6, b, b], [p, p, p, p], [r, r, r, r], [f2, d, a6, d], [d2, b, .f ⟨2, 8, 0, 1, 1, 0, 0, 0, 0⟩, b]], [.s 22 1, .s 22 1, .s 22 1, .s 22 1]⟩,
    ⟨0, -1, 9, 6, [[h2, g6, a, a], [o, o, o, o], [q, q, q, q], [e2, c, z5, c], [c2, a, .f ⟨2, 9, 0, 1, 1, 0, 0, 0, 0⟩, a]], [.s 19 3, .s 19 3, .s 19 3, .s 19 3]⟩,
    ⟨0, -1, 10, 8, [[j4, .f ⟨1, 10, 1, 0, 1, 0, 0, 0, 0⟩, f, f], [n, n, n, n], [q, q, q, q], [q3, f, .f ⟨2, 10, 0, 1, 1, 0, 0, 0, 0⟩, f]], [.s 23 2, .s 23 2, .s 23 2, .s 23 2]⟩,
    ⟨0, -1, 11, 7, [[i4, .f ⟨1, 11, 1, 0, 1, 0, 0, 0, 0⟩, e, e], [m, m, m, m], [r, r, r, r], [p3, e, .f ⟨2, 11, 0, 1, 1, 0, 0, 0, 0⟩, e]], [.s 21 2, .s 21 2, .s 21 2, .s 21 2]⟩]⟩,
  ⟨2, 1, -1, 1, 0, [(0, -1, 1), (1, 1, 1)], 0, -1, 1, 1, 1, 1, 1, 1, 12, 1, 1, 12,
   [⟨2, -1, 0, 15, [[f6, .f ⟨2, 0, 1, 0, 1, 0, 0, 0, 0⟩, l, l], [.f ⟨2, 3, 0, 0, 1, 0, 0, 0, 0⟩, .f ⟨2, 3, 1, 0, 2, 0, 0, 0, 0⟩, k, k], [j, j, j, j], [l, l, l, l]], [.f ⟨2, 0, 0, 0, 0, 0, 0, 0, 3⟩, .f ⟨2, 0, 1, 0, 1, 0, 0, 0, 3⟩, .s 0 3, .s 0 3]⟩,
    ⟨2, -1, 1, 14, [[e6, .f ⟨2, 1, 1, 0, 1, 0, 0, 0, 0⟩, j, j], [l, l, l, l], [g, g, g, g], [j, j, j, j]], [.f ⟨2, 1, 0, 0, 0, 0, 0, 0, 3⟩, .f ⟨2, 1, 1, 0, 1, 0, 0, 0, 3⟩, .s 1 3, .s 1 3]⟩,
    ⟨2, -1, 2, 13, [[d6, .f ⟨2, 2, 1, 0, 1, 0, 0, 0, 0⟩, g, g], [j, j, j, j], [i, i, i, i], [g, g, g, g]], [.f ⟨2, 2, 0, 0, 0, 0, 0, 0, 3⟩, .f ⟨2, 2, 1, 0, 1, 0, 0, 0, 3⟩, .s 2 3, .s 2 3]⟩,
    ⟨2, -1, 3, 5, [[g2, .f ⟨2, 3, 1, 0, 1, 0, 0, 0, 0⟩, k, k], [h, h, h, h], [.f ⟨3, 0, 0, 0, 1, 0, 0, 0, 0⟩, l, .f ⟨3, 0, 0, 1, 2, 0, 0, 0, 0⟩, l], [k, k, k, k]], [.f ⟨2, 3, 0, 0, 0, 0, 0, 0, 3⟩, .f ⟨2, 3, 1, 0, 1, 0, 0, 0, 3⟩, .s 3 3, .s 3 3]⟩,
    ⟨2, -1, 4, 12, [[c6, .f ⟨2, 4, 1, 0, 1, 0, 0, 0, 0⟩, i, i], [g, g, g, g], [d, d, d, d], [i, i, i, i]], [.f ⟨2, 4, 0, 0, 0, 0, 0, 0, 3⟩, .f ⟨2, 4, 1, 0, 1, 0, 0, 0, 3⟩, .s 4 3, .s 4 3]⟩,
    ⟨2, -1, 5, 6, [[b6, .f ⟨2, 5, 1, 0, 1, 0, 0, 0, 0⟩, h, h], [k, k, k, k], [c, c, c, c], [h, h, h, h]], [.f ⟨2, 5, 0, 0, 0, 0, 0, 0, 3⟩, .f ⟨2, 5, 1, 0, 1, 0, 0, 0, 3⟩, .s 5 3, .s 5 3]⟩,
    ⟨2, -1, 6, 11, [[f2, .f ⟨2, 6, 1, 0, 1, 0, 0, 0, 0⟩, d, d], [d2, y5, b, b], [i, i, i, i], [b, b, b, b], [d, d, d, d]], [.f ⟨2, 6, 0, 0, 0, 0, 0, 0, 4⟩, .f ⟨2, 6, 1, 0, 1, 0, 0, 0, 4⟩, .s 6 4, .s 6 4]⟩,
    ⟨2, -1, 7, 7, [[e2, .f ⟨2, 7, 1, 0, 1, 0, 0, 0, 0⟩, c, c], [c2, x5, a, a], [h, h, h, h], [a, a, a, a], [c, c, c, c]], [.f ⟨2, 7, 0, 0, 0, 0, 0, 0, 4⟩, .f ⟨2, 7, 1, 0, 1, 0, 0, 0, 4⟩, .s 7 4, .s 7 4]⟩,
    ⟨2, -1, 8, 11, [[d2, y5, b, b], [d, d, d, d], [f, f, f, f], [d, d, d, d], [b, b, b, b]], [.f ⟨2, 8, 0, 0, 0, 0, 0, 0, 4⟩, .f ⟨2, 8, 1, 0, 1, 0, 0, 0, 4⟩, .s 8 4, .s 8 4]⟩,
    ⟨2, -1, 9, 8, [[c2, x5, a, a], [c, c, c, c], [e, e, e, e], [c, c, c, c], [a, a, a, a]], [.f ⟨2, 9, 0, 0, 0, 0, 0, 0, 4⟩, .f ⟨2, 9, 1, 0, 1, 0, 0, 0, 4⟩, .s 9 4, .s 9 4]⟩,
    ⟨2, -1, 10, 10, [[q3, .f ⟨2, 10, 1, 0, 1, 0, 0, 0, 0⟩, f, f], [b, b, b, b], [e, e, e, e], [f, f, f, f]], [.f ⟨2, 10, 0, 0, 0, 0, 0, 0, 3⟩, .f ⟨2, 10, 1, 0, 1, 0, 0, 0, 3⟩, .s 10 3, .s 10 3]⟩,
    ⟨2, -1, 11, 9, [[p3, .f ⟨2, 11, 1, 0, 1, 0, 0, 0, 0⟩, e, e], [a, a, a, a], [f, f, f, f], [e, e, e, e]], [.f ⟨2, 11, 0, 0, 0, 0, 0, 0, 3⟩, .f ⟨2, 11, 1, 0, 1, 0, 0, 0, 3⟩, .s 11 3, .s 11 3]⟩]⟩,
  ⟨2, 1, 0, 1, 1, [(1, -1, 1), (0, 1, 1)], 1, -1, 1, 1, 0, 1, 1, 1, 1, 12, 12, 1,
   [⟨2, 1, 0, 11, [[b2, l, .f ⟨4, 0, 0, 1, 1, 0, 0, 0, 0⟩, l], [.f ⟨3, 3, 0, 0, 1, 0, 0, 0, 0⟩, .f ⟨3, 3, 1, 0, 2, 0, 0, 0, 0⟩, k, k], [j, j, j, j], [l, l, l, l]], [.f ⟨4, 0, 0, 0, 0, 0, 0, 0, 3⟩, .s 0 3, .f ⟨4, 0, 0, 1, 1, 0, 0, 0, 3⟩, .s 0 3]⟩,
    ⟨2, 1, 1, 12, [[s5, j, .f ⟨4, 1, 0, 1, 1, 0, 0, 0, 0⟩, j], [l, l, l, l], [g, g, g, g], [j, j, j, j]], [.f ⟨4, 1, 0, 0, 0, 0, 0, 0, 3⟩, .s 1 3, .f ⟨4, 1, 0, 1, 1, 0, 0, 0, 3⟩, .s 1 3]⟩,
    ⟨2, 1, 2, 13, [[r5, g, .f ⟨4, 2, 0, 1, 1, 0, 0, 0, 0⟩, g], [j, j, j, j], [i, i, i, i], [g, g, g, g]], [.f ⟨4, 2, 0, 0, 0, 0, 0, 0, 3⟩, .s 2 3, .f ⟨4, 2, 0, 1, 1, 0, 0, 0, 3⟩, .s 2 3]⟩,
    ⟨2, 1, 3, 21, [[q5, k, .f ⟨4, 3, 0, 1, 1, 0, 0, 0, 0⟩, k], [h, h, h, h], [.f ⟨4, 0, 0, 0, 1, 0, 0, 0, 0⟩, l, .f ⟨4, 0, 0, 1, 2, 0, 0, 0, 0⟩, l], [k, k, k, k]], [a1, .s 3 3, a1, .s 3 3]⟩,
    ⟨2, 1, 4, 14, [[p5, i, .f ⟨4, 4, 0, 1, 1, 0, 0, 0, 0⟩, i], [g, g, g, g], [d, d, d, d], [i, i, i, i]], [.f ⟨4, 4, 0, 0, 0, 0, 0, 0, 3⟩, .s 4 3, .f ⟨4, 4, 0, 1, 1, 0, 0, 0, 3⟩, .s 4 3]⟩,
    ⟨2, 1, 5, 20, [[o5, h, .f ⟨4, 5, 0, 1, 1, 0, 0, 0, 0⟩, h], [k, k, k, k], [c, c, c, c], [h, h, h, h]], [z, .s 5 3, z, .s 5 3]⟩,
    ⟨2, 1, 6, 15, [[a2, d, .f ⟨4, 6, 0, 1, 1, 0, 0, 0, 0⟩, d], [y1, b, l5, b], [i, i, i, i], [b, b, b, b], [d, d, d, d]], [.f ⟨4, 6, 0, 0, 0, 0, 0, 0, 4⟩, .s 6 4, .f ⟨4, 6, 0, 1, 1, 0, 0, 0, 4⟩, .s 6 4]⟩,
    ⟨2, 1, 7, 19, [[z1, c, .f ⟨4, 7, 0, 1, 1, 0, 0, 0, 0⟩, c], [x1, a, k5, a], [h, h, h, h], [a, a, a, a], [c, c, c, c]], [.f ⟨4, 9, 0, 0, 0, 0, 0, 0, 3⟩, .s 7 4, .f ⟨4, 9, 0, 1, 1, 0, 0, 0, 3⟩, .s 7 4]⟩,
    ⟨2, 1, 8, 16, [[y1, b, l5, b], [d, d, d, d], [f, f, f, f], [d, d, d, d], [b, b, b, b]], [.f ⟨4, 8, 0, 0, 0, 0, 0, 0, 4⟩, .s 8 4, .f ⟨4, 8, 0, 1, 1, 0, 0, 0, 4⟩, .s 8 4]⟩,
    ⟨2, 1, 9, 19, [[x1, a, k5, a], [c, c, c, c], [e, e, e, e], [c, c, c, c], [a, a, a, a]], [.f ⟨4, 9, 0, 0, 0, 0, 0, 0, 4⟩, .s 9 4, .f ⟨4, 9, 0, 1, 1, 0, 0, 0, 4⟩, .s 9 4]⟩,
    ⟨2, 1, 10, 17, [[o3, f, .f ⟨4, 10, 0, 1, 1, 0, 0, 0, 0⟩, f], [b, b, b, b], [e, e, e, e], [f, f, f, f]], [.f ⟨4, 10, 0, 0, 0, 0, 0, 0, 3⟩, .s 10 3, .f ⟨4, 10, 0, 1, 1, 0, 0, 0, 3⟩, .s 10 3]⟩,
    ⟨2, 1, 11, 18, [[n3, e, .f ⟨4, 11, 0, 1, 1, 0, 0, 0, 0⟩, e], [a, a, a, a], [f, f, f, f], [e, e, e, e]], [.f ⟨4, 11, 0, 0, 0, 0, 0, 0, 3⟩, .s 11 3, .f ⟨4, 11, 0, 1, 1, 0, 0, 0, 3⟩, .s 11 3]⟩]⟩,
  ⟨2, 1, 1, -1, 1, [(1, 1, 1), (-1, 1, 1)], 1, 1, 1, 2, -1, 1, 1, 2, 12, 12, 1, 1,
   [⟨0, 1, 0, 10, [[w1, w, .f ⟨5, 0, 0, 1, 1, 0, 0, 0, 0⟩, w], [q2, .f ⟨4, 3, 1, 0, 0, 0, 0, 0, 0⟩, .f ⟨5, 3, 0, 1, 0, 0, 0, 0, 0⟩, x], [j, j, j, j], [b2, .f ⟨4, 0, 1, 0, 1, 0, 0, 0, 0⟩, w, w]], [.f ⟨0, 3, 0, 0, 0, 0, 0, 0, 2⟩, .f ⟨4, 3, 1, 0, 0, 0, 0, 0, 2⟩, .f ⟨5, 3, 0, 1, 0, 0, 0, 0, 2⟩, .s 15 2]⟩,
    ⟨0, 1, 1, 11, [[j5, v, .f ⟨5, 1, 0, 1, 1, 0, 0, 0, 0⟩, v], [l, l, l, l], [g, g, g, g], [s5, .f ⟨4, 1, 1, 0, 1, 0, 0, 0, 0⟩, v, v]], [v2, v2, v2, v2]⟩,
    ⟨0, 1, 2, 12, [[i5, u, .f ⟨5, 2, 0, 1, 1, 0, 0, 0, 0⟩, u], [j, j, j, j], [i, i, i, i], [r5, .f ⟨4, 2, 1, 0, 1, 0, 0, 0, 0⟩, u, u]], [u2, u2, u2, u2]⟩,
    ⟨0, 1, 3, 21, [[h5, x, .f ⟨5, 3, 0, 1, 1, 0, 0, 0, 0⟩, x], [h, h, h, h], [w, w, w, w], [q5, .f ⟨4, 3, 1, 0, 1, 0, 0, 0, 0⟩, x, x]], [a1, a1, a1, a1]⟩,
    ⟨0, 1, 4, 13, [[g5, t, .f ⟨5, 4, 0, 1, 1, 0, 0, 0, 0⟩, t], [g, g, g, g], [d, d, d, d], [p5, .f ⟨4, 4, 1, 0, 1, 0, 0, 0, 0⟩, t, t]], [p1, p1, p1, p1]⟩,
    ⟨0, 1, 5, 20, [[f5, s, .f ⟨5, 5, 0, 1, 1, 0, 0, 0, 0⟩, s], [k, k, k, k], [c, c, c, c], [o5, .f ⟨4, 5, 1, 0, 1, 0, 0, 0, 0⟩, s, s]], [z, z, z, z]⟩,
    ⟨0, 1, 6, 14, [[v1, p, .f ⟨5, 6, 0, 1, 1, 0, 0, 0, 0⟩, p], [t1, n, c5, n], [i, i, i, i], [b, b, b, b], [a2, n5, p, p]], [o1, o1, o1, o1]⟩,
    ⟨0, 1, 7, 19, [[u1, o, .f ⟨5, 7, 0, 1, 1, 0, 0, 0, 0⟩, o], [s1, m, b5, m], [h, h, h, h], [a, a, a, a], [z1, m5, o, o]], [.f ⟨5, 9, 0, 0, 0, 0, 0, 0, 3⟩, .s 21 3, .f ⟨5, 9, 0, 1, 1, 0, 0, 0, 3⟩, .s 21 3]⟩,
    ⟨0, 1, 8, 15, [[t1, n, c5, n], [d, d, d, d], [f, f, f, f], [a2, n5, p, p], [y1, .f ⟨4, 8, 1, 0, 1, 0, 0, 0, 0⟩, n, n]], [s6, s6, s6, s6]⟩,
    ⟨0, 1, 9, 18, [[s1, m, b5, m], [c, c, c, c], [e, e, e, e], [z1, m5, o, o], [x1, .f ⟨4, 9, 1, 0, 1, 0, 0, 0, 0⟩, m, m]], [b1, b1, b1, b1]⟩,
    ⟨0, 1, 10, 16, [[m3, r, .f ⟨5, 10, 0, 1, 1, 0, 0, 0, 0⟩, r], [b, b, b, b], [e, e, e, e], [o3, .f ⟨4, 10, 1, 0, 1, 0, 0, 0, 0⟩, r, r]], [n1, n1, n1, n1]⟩,
    ⟨0, 1, 11, 17, [[l3, q, .f ⟨5, 11, 0, 1, 1, 0, 0, 0, 0⟩, q], [a, a, a, a], [f, f, f, f], [n3, .f ⟨4, 11, 1, 0, 1, 0, 0, 0, 0⟩, q, q]], [c1, c1, c1, c1]⟩,
    ⟨0, 2, 0, 22, [[l, l, l, l], [k, k, k, k], [v, v, v, v], [l, l, l, l]], [.s 3 2, .s 3 2, .s 3 2, .s 3 2]⟩,
    ⟨0, 2, 1, 23, [[j, j, j, j], [w, w, w, w], [u, u, u, u], [j, j, j, j]], [.s 12 2, .s 12 2, .s 12 2, .s 12 2]⟩,
    ⟨0, 2, 2, 24, [[g, g, g, g], [v, v, v, v], [t, t, t, t], [g, g, g, g]], [.s 13 2, .s 13 2, .s 13 2, .s 13 2]⟩,
    ⟨0, 2, 3, 33, [[k, k, k, k], [s, s, s, s], [l, l, l, l], [k, k, k, k]], [.s 17 1, .s 17 1, .s 17 1, .s 17 1]⟩,
    ⟨0, 2, 4, 25, [[i, i, i, i], [u, u, u, u], [p, p, p, p], [i, i, i, i]], [.s 14 2, .s 14 2, .s 14 2, .s 14 2]⟩,
    ⟨0, 2, 5, 32, [[h, h, h, h], [x, x, x, x], [o, o, o, o], [h, h, h, h]], [.s 19 2, .s 19 2, .s 19 2, .s 19 2]⟩,
    ⟨0, 2, 6, 26, [[d, d, d, d], [b, b, b, b], [t, t, t, t], [n, n, n, n], [d, d, d, d]], [.s 16 2, .s 16 2, .s 16 2, .s 16 2]⟩,
    ⟨0, 2, 7, 31, [[c, c, c, c], [a, a, a, a], [s, s, s, s], [m, m, m, m], [c, c, c, c]], [.s 9 3, .s 9 3, .s 9 3, .s 9 3]⟩,
    ⟨0, 2, 8, 27, [[b, b, b, b], [p, p, p, p], [r, r, r, r], [d, d, d, d], [b, b, b, b]], [.s 18 3, .s 18 3, .s 18 3, .s 18 3]⟩,
    ⟨0, 2, 9, 30, [[a, a, a, a], [o, o, o, o], [q, q, q, q], [c, c, c, c], [a, a, a, a]], [.s 23 1, .s 23 1, .s 23 1, .s 23 1]⟩,
    ⟨0, 2, 10, 28, [[f, f, f, f], [n, n, n, n], [q, q, q, q], [f, f, f, f]], [.s 20 2, .s 20 2, .s 20 2, .s 20 2]⟩,
    ⟨0, 2, 11, 29, [[e, e, e, e], [m, m, m, m], [r, r, r, r], [e, e, e, e]], [.s 22 2, .s 22 2, .s 22 2, .s 22 2]⟩]⟩,
  ⟨2, -1, 1, -1, 0, [(0, 1, 1), (-1, -1, 1)], 0, 1, 1, 1, -1, -1, 1, 1, 12, 1, 1, 12,
   [⟨-2, 1, 0, 11, [[l, l, l, l], [.f ⟨6, 3, 0, 0, 1, 0, 0, 0, 0⟩, k, .f ⟨6, 3, 0, 1, 2, 0, 0, 0, 0⟩, k], [j, j, j, j], [w1, .f ⟨5, 0, 1, 0, 1, 0, 0, 0, 0⟩, l, l]], [.f ⟨6, 3, 0, 0, 1, 0, 0, 0, 2⟩, .s 3 2, .f ⟨6, 3, 0, 1, 2, 0, 0, 0, 2⟩, .s 3 2]⟩,
    ⟨-2, 1, 1, 12, [[j, j, j, j], [l, l, l, l], [g, g, g, g], [j5, .f ⟨5, 1, 1, 0, 1, 0, 0, 0, 0⟩, j, j]], [v2, v2, v2, v2]⟩,
    ⟨-2, 1, 2, 13, [[g, g, g, g], [j, j, j, j], [i, i, i, i], [i5, .f ⟨5, 2, 1, 0, 1, 0, 0, 0, 0⟩, g, g]], [u2, u2, u2, u2]⟩,
    ⟨-2, 1, 3, 21, [[k, k, k, k], [h, h, h, h], [.f ⟨5, 0, 0, 0, 1, 0, 0, 0, 0⟩, .f ⟨5, 0, 1, 0, 2, 0, 0, 0, 0⟩, l, l], [h5, .f ⟨5, 3, 1, 0, 1, 0, 0, 0, 0⟩, k, k]], [a1, a1, a1, a1]⟩,
    ⟨-2, 1, 4, 14, [[i, i, i, i], [g, g, g, g], [d, d, d, d], [g5, .f ⟨5, 4, 1, 0, 1, 0, 0, 0, 0⟩, i, i]], [p1, p1, p1, p1]⟩,
    ⟨-2, 1, 5, 20, [[h, h, h, h], [k, k, k, k], [c, c, c, c], [f5, .f ⟨5, 5, 1, 0, 1, 0, 0, 0, 0⟩, h, h]], [z, z, z, z]⟩,
    ⟨-2, 1, 6, 15, [[d, d, d, d], [b, b, b, b], [i, i, i, i], [b, b, b, b], [v1, e5, d, d]], [o1, o1, o1, o1]⟩,
    ⟨-2, 1, 7, 19, [[c, c, c, c], [a, a, a, a], [h, h, h, h], [a, a, a, a], [u1, d5, c, c]], [.s 9 1, .s 9 1, .s 9 1, .s 9 1]⟩,
    ⟨-2, 1, 8, 15, [[b, b, b, b], [d, d, d, d], [f, f, f, f], [v1, e5, d, d], [t1, .f ⟨5, 8, 1, 0, 1, 0, 0, 0, 0⟩, b, b]], [.f ⟨5, 6, 0, 0, 0, 0, 0, 0, 1⟩, .f ⟨5, 6, 1, 0, 1, 0, 0, 0, 1⟩, .s 6 1, .s 6 1]⟩,
    ⟨-2, 1, 9, 18, [[a, a, a, a], [c, c, c, c], [e, e, e, e], [u1, d5, c, c], [s1, .f ⟨5, 9, 1, 0, 1, 0, 0, 0, 0⟩, a, a]], [b1, b1, b1, b1]⟩,
    ⟨-2, 1, 10, 16, [[f, f, f, f], [b, b, b, b], [e, e, e, e], [m3, .f ⟨5, 10, 1, 0, 1, 0, 0, 0, 0⟩, f, f]], [n1, n1, n1, n1]⟩,
    ⟨-2, 1, 11, 17, [[e, e, e, e], [a, a, a, a], [f, f, f, f], [l3, .f ⟨5, 11, 1, 0, 1, 0, 0, 0, 0⟩, e, e]], [c1, c1, c1, c1]⟩]⟩,
  ⟨2, -1, 0, -1, -1, [(-1, 1, 1), (0, -1, 1)], -1, 1, 1, 1, 0, -1, 1, 1, 1, 12, 12, 1,
   [⟨-2, -1, 0, 15, [[l, l, l, l], [.f ⟨1, 3, 0, 0, 1, 0, 0, 0, 0⟩, k, .f ⟨1, 3, 0, 1, 2, 0, 0, 0, 0⟩, k], [j, j, j, j], [o6, l, .f ⟨1, 0, 0, 1, 1, 0, 0, 0, 0⟩, l]], [r1, r1, r1, r1]⟩,
    ⟨-2, -1, 1, 14, [[j, j, j, j], [l, l, l, l], [g, g, g, g], [n6, j, .f ⟨1, 1, 0, 1, 1, 0, 0, 0, 0⟩, j]], [q1, q1, q1, q1]⟩,
    ⟨-2, -1, 2, 13, [[g, g, g, g], [j, j, j, j], [i, i, i, i], [m6, g, .f ⟨1, 2, 0, 1, 1, 0, 0, 0, 0⟩, g]], [t2, t2, t2, t2]⟩,
    ⟨-2, -1, 3, 5, [[k, k, k, k], [h, h, h, h], [.f ⟨6, 0, 0, 0, 1, 0, 0, 0, 0⟩, .f ⟨6, 0, 1, 0, 2, 0, 0, 0, 0⟩, l, l], [l2, k, .f ⟨1, 3, 0, 1, 1, 0, 0, 0, 0⟩, k]], [.f ⟨6, 0, 0, 0, 1, 0, 0, 0, 1⟩, .f ⟨6, 0, 1, 0, 2, 0, 0, 0, 1⟩, .s 0 1, .s 0 1]⟩,
    ⟨-2, -1, 4, 12, [[i, i, i, i], [g, g, g, g], [d, d, d, d], [l6, i, .f ⟨1, 4, 0, 1, 1, 0, 0, 0, 0⟩, i]], [s2, s2, s2, s2]⟩,
    ⟨-2, -1, 5, 6, [[h, h, h, h], [k, k, k, k], [c, c, c, c], [k6, h, .f ⟨1, 5, 0, 1, 1, 0, 0, 0, 0⟩, h]], [o4, o4, o4, o4]⟩,
    ⟨-2, -1, 6, 11, [[d, d, d, d], [b, b, b, b], [i, i, i, i], [b, b, b, b], [k2, d, j6, d]], [.s 8 1, .s 8 1, .s 8 1, .s 8 1]⟩,
    ⟨-2, -1, 7, 7, [[c, c, c, c], [a, a, a, a], [h, h, h, h], [a, a, a, a], [j2, c, i6, c]], [n4, n4, n4, n4]⟩,
    ⟨-2, -1, 8, 10, [[b, b, b, b], [d, d, d, d], [f, f, f, f], [k2, d, j6, d], [i2, b, .f ⟨1, 8, 0, 1, 1, 0, 0, 0, 0⟩, b]], [x2, x2, x2, x2]⟩,
    ⟨-2, -1, 9, 7, [[a, a, a, a], [c, c, c, c], [e, e, e, e], [j2, c, i6, c], [h2, a, .f ⟨1, 9, 0, 1, 1, 0, 0, 0, 0⟩, a]], [.f ⟨1, 7, 0, 0, 0, 0, 0, 0, 1⟩, .s 7 1, .f ⟨1, 7, 0, 1, 1, 0, 0, 0, 1⟩, .s 7 1]⟩,
    ⟨-2, -1, 10, 9, [[f, f, f, f], [b, b, b, b], [e, e, e, e], [j4, f, .f ⟨1, 10, 0, 1, 1, 0, 0, 0, 0⟩, f]], [w2, w2, w2, w2]⟩,
    ⟨-2, -1, 11, 8, [[e, e, e, e], [a, a, a, a], [f, f, f, f], [i4, e, .f ⟨1, 11, 0, 1, 1, 0, 0, 0, 0⟩, e]], [m4, m4, m4, m4]⟩]⟩]

def certsData : List (List (List (Bool × ℕ × ℕ))) := [
  [[], [(false, 0, 1), (false, 2, 1), (true, 2, 1)], [(false, 1, 1), (false, 2, 1), (true, 2, 1)], [(false, 1, 1), (true, 2, 1)], [(false, 1, 1), (false, 3, 1), (true, 2, 1)], [(false, 0, 1), (false, 3, 1), (true, 2, 1)], [(false, 0, 1), (true, 2, 1)], [(false, 0, 1), (false, 2, 1), (true, 0, 1)], [(false, 2, 1), (true, 0, 1)], [(false, 3, 1), (true, 1, 1)], [(false, 0, 1), (false, 3, 1), (true, 1, 1)], [(false, 3, 1), (true, 0, 1)], [(false, 2, 1), (true, 1, 1)]],
  [[(false, 0, 1), (false, 2, 1), (true, 2, 2)], [], [(false, 1, 1), (true, 2, 1)], [(false, 0, 1), (false, 2, 1), (true, 0, 2)], [(false, 2, 1), (true, 2, 1)], [(false, 0, 1), (true, 2, 1)], [(false, 0, 1), (false, 2, 1), (true, 1, 2)], [(false, 1, 1), (true, 1, 1)], [(false, 2, 1), (true, 1, 1)], [(false, 1, 1), (true, 0, 1)], [(false, 0, 1), (true, 1, 1)], [(false, 0, 1), (false, 2, 1), (true, 0, 2)], [(false, 0, 1), (true, 0, 1)]],
  [[(false, 0, 1), (false, 2, 1), (true, 1, 2)], [(false, 0, 1), (true, 2, 1)], [], [(false, 1, 1), (false, 2, 1), (true, 0, 2)], [(false, 1, 1), (true, 2, 1)], [(false, 2, 1), (true, 2, 1)], [(false, 0, 1), (false, 2, 1), (true, 2, 2)], [(false, 0, 1), (true, 0, 1)], [(false, 1, 1), (true, 1, 1)], [(false, 1, 1), (false, 2, 1), (true, 1, 2)], [(false, 1, 1), (true, 0, 1)], [(false, 0, 1), (true, 1, 1)], [(false, 2, 1), (true, 0, 1)]],
  [[(false, 2, 1), (true, 1, 1)], [(false, 0, 1), (false, 2, 1), (true, 2, 1)], [(false, 0, 1), (false, 2, 1), (true, 1, 1)], [], [(false, 1, 1), (false, 2, 1), (true, 0, 1)], [(false, 0, 1), (false, 2, 1), (true, 0, 1)], [(false, 2, 1), (true, 2, 1)], [(false, 0, 1), (false, 2, 1), (true, 0, 1)], [(false, 0, 1), (true, 0, 1)], [(false, 1, 1), (true, 1, 1)], [(false, 1, 1), (false, 2, 1), (true, 1, 1)], [(false, 1, 1), (true, 0, 1)], [(false, 0, 1), (true, 1, 1)]],
  [[(false, 0, 1), (false, 2, 1), (true, 3, 2)], [(false, 2, 1), (true, 2, 1)], [(false, 0, 1), (true, 2, 1)], [(false, 0, 1), (false, 2, 1), (true, 1, 2)], [], [(false, 1, 1), (true, 2, 1)], [(false, 0, 1), (false, 2, 1), (true, 0, 2)], [(false, 0, 1), (true, 1, 1)], [(false, 0, 1), (false, 2, 1), (true, 0, 2)], [(false, 0, 1), (true, 0, 1)], [(false, 1, 1), (true, 1, 1)], [(false, 2, 1), (true, 1, 1)], [(false, 1, 1), (true, 0, 1)]],
  [[(false, 0, 1), (false, 2, 1), (true, 0, 2)], [(false, 1, 1), (true, 2, 1)], [(false, 2, 1), (true, 2, 1)], [(false, 0, 1), (false, 2, 1), (true, 2, 2)], [(false, 0, 1), (true, 2, 1)], [], [(false, 1, 1), (false, 2, 1), (true, 0, 2)], [(false, 1, 1), (true, 0, 1)], [(false, 0, 1), (true, 1, 1)], [(false, 2, 1), (true, 0, 1)], [(false, 0, 1), (true, 0, 1)], [(false, 1, 1), (true, 1, 1)], [(false, 1, 1), (false, 2, 1), (true, 1, 2)]],
  [[(false, 2, 1), (true, 0, 1)], [(false, 1, 1), (false, 2, 1), (true, 0, 1)], [(false, 0, 1), (false, 2, 1), (true, 0, 1)], [(false, 2, 1), (true, 2, 1)], [(false, 0, 1), (false, 2, 1), (true, 2, 1)], [(false, 0, 1), (false, 2, 1), (true, 1, 1)], [], [(false, 1, 1), (false, 2, 1), (true, 1, 1)], [(false, 1, 1), (true, 0, 1)], [(false, 0, 1), (true, 1, 1)], [(false, 0, 1), (false, 2, 1), (true, 0, 1)], [(false, 0, 1), (true, 0, 1)], [(false, 1, 1), (true, 1, 1)]],
  [[(false, 0, 1), (false, 1, 1), (true, 2, 2)], [(false, 1, 1), (true, 1, 1)], [(false, 0, 1), (true, 0, 1)], [(false, 0, 1), (false, 1, 1), (true, 0, 2)], [(false, 0, 1), (true, 2, 1)], [(false, 0, 1), (true, 1, 1)], [(false, 0, 1), (false, 1, 1), (true, 1, 2)], [], [(false, 0, 1), (true, 1, 1)], [(false, 0, 1), (false, 1, 1), (true, 1, 2)], [(false, 0, 1), (true, 0, 1)], [(false, 0, 1), (false, 1, 1), (true, 0, 2)], [(false, 1, 1), (true, 0, 1)]],
  [[(false, 0, 1), (true, 2, 1)], [(false, 1, 1), (true, 2, 1)], [(false, 1, 1), (true, 1, 1)], [(false, 0, 1), (true, 0, 1)], [(false, 0, 2), (false, 1, 1), (true, 0, 1)], [(false, 1, 1), (true, 0, 1)], [(false, 0, 1), (true, 1, 1)], [(false, 1, 1), (true, 0, 1)], [], [(false, 0, 1), (true, 1, 1)], [(false, 0, 2), (false, 1, 1), (true, 1, 1)], [(false, 0, 1), (true, 0, 1)], [(false, 0, 2), (false, 1, 1), (true, 0, 1)]],
  [[(false, 1, 1), (true, 3, 1)], [(false, 0, 1), (true, 1, 1)], [(false, 0, 1), (false, 1, 2), (true, 1, 1)], [(false, 1, 1), (true, 1, 1)], [(false, 0, 1), (true, 0, 1)], [(false, 0, 1), (true, 2, 1)], [(false, 1, 1), (true, 0, 1)], [(false, 0, 1), (false, 1, 2), (true, 0, 1)], [(false, 1, 1), (true, 0, 1)], [], [(false, 0, 1), (true, 1, 1)], [(false, 0, 1), (false, 1, 2), (true, 1, 1)], [(false, 0, 1), (true, 0, 1)]],
  [[(false, 0, 1), (false, 1, 1), (true, 3, 2)], [(false, 0, 1), (true, 2, 1)], [(false, 0, 1), (true, 1, 1)], [(false, 0, 1), (false, 1, 1), (true, 1, 2)], [(false, 1, 1), (true, 1, 1)], [(false, 0, 1), (true, 0, 1)], [(false, 0, 1), (false, 1, 1), (true, 0, 2)], [(false, 0, 1), (true, 0, 1)], [(false, 0, 1), (false, 1, 1), (true, 0, 2)], [(false, 1, 1), (true, 0, 1)], [], [(false, 0, 1), (true, 1, 1)], [(false, 0, 1), (false, 1, 1), (true, 1, 2)]],
  [[(false, 0, 1), (true, 3, 1)], [(false, 0, 2), (false, 1, 1), (true, 0, 1)], [(false, 1, 1), (true, 0, 1)], [(false, 0, 1), (true, 1, 1)], [(false, 1, 1), (true, 2, 1)], [(false, 1, 1), (true, 1, 1)], [(false, 0, 1), (true, 0, 1)], [(false, 0, 2), (false, 1, 1), (true, 1, 1)], [(false, 0, 1), (true, 0, 1)], [(false, 0, 2), (false, 1, 1), (true, 0, 1)], [(false, 1, 1), (true, 0, 1)], [], [(false, 0, 1), (true, 1, 1)]],
  [[(false, 1, 1), (true, 2, 1)], [(false, 0, 1), (true, 0, 1)], [(false, 0, 1), (true, 2, 1)], [(false, 1, 1), (true, 0, 1)], [(false, 0, 1), (true, 1, 1)], [(false, 0, 1), (false, 1, 2), (true, 1, 1)], [(false, 1, 1), (true, 1, 1)], [(false, 0, 1), (true, 1, 1)], [(false, 0, 1), (false, 1, 2), (true, 1, 1)], [(false, 0, 1), (true, 0, 1)], [(false, 0, 1), (false, 1, 2), (true, 0, 1)], [(false, 1, 1), (true, 0, 1)], []]]

def cfg : GalCert.Cfg 12 := ⟨adj, (0, 0, 2), 12, regsData, certsData, 0, 2⟩

set_option maxRecDepth 100000 in
theorem hc : cfg.check = true := by decide +kernel

theorem hV : cfg.vbound 33 = true := by decide +kernel

theorem hball : ∀ n, ball n = GalCert.ball cfg.adj cfg.x0 n
  | 0 => rfl
  | n + 1 => by rw [ball, GalCert.ball, hball n]; rfl

theorem ha (n : ℕ) (hn : 1 ≤ n) : a n = (cfg.A n : ℤ) := by
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
  rw [a, hball, hball]
  exact GalCert.Cfg.card_step hc k

set_option maxRecDepth 100000 in
def Avals : List ℕ := [1, 4, 8, 13, 17, 21, 26, 31, 35, 39, 44, 48, 52, 56, 60, 65, 69, 73, 78, 83, 87, 91, 96, 100, 104, 108, 112, 117, 121, 125, 130, 135, 139, 143, 148, 152, 156, 160, 164, 169, 173, 177, 182, 187, 191, 195, 200, 204, 208, 212, 216, 221, 225, 229, 234, 239, 243, 247, 252, 256, 260, 264, 268, 273, 277, 281, 286, 291, 295]

set_option maxRecDepth 100000 in
theorem hAv : (List.range 69).map cfg.Af = Avals := by decide +kernel

theorem hrec : ∀ k, (([(1, 11), (-1, 10), (-1, 8), (1, 7), (1, 5), (-1, 4), (-1, 2), (1, 1)] : List (ℤ × ℕ)).map fun p => p.1 * (cfg.A (k + p.2) : ℤ)).sum = 0 :=
  GalCert.Cfg.lin_zero hc hV _ (by decide)
    (GalCert.Cfg.window_of_list hAv _ _ (by decide +kernel) (by decide +kernel))

theorem hgfw : ∀ n < 33 + 2 * cfg.L, ((GalCert.csOf [1, -1, 0, -1, 1, 0, 1, -1, 0, -1, 1] 11).map fun p => p.1 * (cfg.A (n + p.2) : ℤ)).sum = 0 :=
  GalCert.Cfg.window_of_list hAv _ _ (by decide +kernel) (by decide +kernel)

theorem hsmall : ∀ n < 11, GalCert.conv a [1, -1, 0, -1, 1, 0, 1, -1, 0, -1, 1] n = ([1, 3, 4, 4, 1, 0, 1, 4, 4, 3, 1] : List ℤ).getD n 0 := by
  have e : a = fun n => if n = 0 then 1 else if n < 69 then (Avals.getD n 0 : ℤ) else (cfg.A n : ℤ) := by
    funext n
    rcases Nat.eq_zero_or_pos n with h | h
    · subst h; rfl
    · have h0 : n ≠ 0 := by omega
      rw [if_neg h0]
      split_ifs with h2
      · rw [ha n h, GalCert.Cfg.A_of_list hAv h2]
      · exact ha n h
  rw [e]
  decide +kernel

end P311861

open PowerSeries OMA.S_oeis_a311861 in
theorem oma_root_main_oeis_a311861 : type_of% @OMA.S_oeis_a311861.main := by
  refine ⟨?_, ?_⟩
  · intro n hn
    obtain ⟨k, rfl⟩ : ∃ k, n = k + 11 := ⟨n - 11, by omega⟩
    have h := P311861.hrec k
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil] at h
    rw [show k + 11 - 1 = k + 10 by omega,
      show k + 11 - 3 = k + 8 by omega,
      show k + 11 - 4 = k + 7 by omega,
      show k + 11 - 6 = k + 5 by omega,
      show k + 11 - 7 = k + 4 by omega,
      show k + 11 - 9 = k + 2 by omega,
      show k + 11 - 10 = k + 1 by omega,
      P311861.ha (k + 11) (by omega),
      P311861.ha (k + 10) (by omega),
      P311861.ha (k + 8) (by omega),
      P311861.ha (k + 7) (by omega),
      P311861.ha (k + 5) (by omega),
      P311861.ha (k + 4) (by omega),
      P311861.ha (k + 2) (by omega),
      P311861.ha (k + 1) (by omega)]
    linarith
  · have hD : (X^10 - X^9 - X^7 + X^6 + X^4 - X^3 - X + 1 : PowerSeries ℤ) = GalCert.polyOf [1, -1, 0, -1, 1, 0, 1, -1, 0, -1, 1] := by
      simp only [GalCert.polyOf, map_neg, map_one, map_zero, map_ofNat, map_intCast]; ring
    have hP : (X^10 + 3*X^9 + 4*X^8 + 4*X^7 + X^6 + X^4 + 4*X^3 + 4*X^2 + 3*X + 1 : PowerSeries ℤ) = GalCert.polyOf [1, 3, 4, 4, 1, 0, 1, 4, 4, 3, 1] := by
      simp only [GalCert.polyOf, map_neg, map_one, map_zero, map_ofNat, map_intCast]; ring
    rw [hD, hP]
    exact GalCert.Cfg.gf_from P311861.hc P311861.hV a P311861.ha _ _ 11 (by decide) (by decide) P311861.hgfw P311861.hsmall

theorem OMA.solution : OMA.R_oeis_a311861_R1.H2 :=
  oma_root_main_oeis_a311861.2
