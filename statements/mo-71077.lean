import Mathlib

/-! # Is the category of tangles that includes X, Y, and Lambda a free Frobenius braided category?
https://mathoverflow.net/questions/71077

Strict tensor-power notation: objects are strand counts. A target is a strict braided monoidal category on powers of its distinguished object; casts below are implemented by heterogeneous equality. The designated cup and cap are duality maps and the two trivalent vertices are mates. Presentation equality is the equational (all-models) congruence. We test freeness in the standard unital Frobenius sense, with braiding not assumed symmetric.
-/
namespace OMA.S_mo_71077

structure Model where
  H : ℕ → ℕ → Type
  i : ∀ n, H n n
  c : ∀ {a b d}, H a b → H b d → H a d
  t : ∀ {a b d e}, H a b → H d e → H (a+d) (b+e)
  lid : ∀ {a b} (f : H a b), c (i a) f = f
  rid : ∀ {a b} (f : H a b), c f (i b) = f
  ca : ∀ {a b d e} (f : H a b) (g : H b d) (h : H d e), c (c f g) h = c f (c g h)
  ti : ∀ a b, t (i a) (i b) = i (a+b)
  tc : ∀ {a b d e j k} (f : H a b) (g : H b d) (h : H e j) (l : H j k), t (c f g) (c h l) = c (t f h) (t g l)
  ta : ∀ {a b d e j k} (f : H a b) (g : H d e) (h : H j k), HEq (t (t f g) h) (t f (t g h))
  tl : ∀ {a b} (f : H a b), HEq (t (i 0) f) f
  tr : ∀ {a b} (f : H a b), t f (i 0) = f
  br : ∀ a b, H (a+b) (b+a)
  inv : ∀ a b, H (b+a) (a+b)
  bi : ∀ a b, c (br a b) (inv a b) = i (a+b)
  ib : ∀ a b, c (inv a b) (br a b) = i (b+a)
  natBr : ∀ {a b d e} (f : H a b) (g : H d e), c (t f g) (br b e) = c (br a d) (t g f)
  hexL : ∀ a b d, HEq (br (a+b) d) (c (t (i a) (br b d)) (Eq.mp (β := H (a+(d+b)) ((d+a)+b)) (by simp [Nat.add_assoc]) (t (br a d) (i b))))
  hexR : ∀ a b d, HEq (br a (b+d)) (c (t (br a b) (i d)) (Eq.mp (β := H ((b+a)+d) (b+(d+a))) (by simp [Nat.add_assoc]) (t (i b) (br a d))))
  m : H 2 1
  d : H 1 2
  cup : H 0 2
  cap : H 2 0
  snakeL : c (@t 0 2 1 1 cup (i 1)) (@t 1 1 2 0 (i 1) cap) = i 1
  snakeR : c (@t 1 1 0 2 (i 1) cup) (@t 2 0 1 1 cap (i 1)) = i 1
  assocM : c (@t 2 1 1 1 m (i 1)) m = c (@t 1 1 2 1 (i 1) m) m
  assocD : c d (@t 1 2 1 1 d (i 1)) = c d (@t 1 1 1 2 (i 1) d)
  frobL : c m d = c (@t 1 1 1 2 (i 1) d) (@t 2 1 1 1 m (i 1))
  frobR : c m d = c (@t 1 2 1 1 d (i 1)) (@t 1 1 2 1 (i 1) m)
  mateL : c (@t 0 2 1 1 cup (i 1)) (@t 1 1 2 1 (i 1) m) = d
  mateR : c (@t 1 1 0 2 (i 1) cup) (@t 2 1 1 1 m (i 1)) = d

inductive Word : ℕ → ℕ → Type
  | i (a) : Word a a
  | x : Word 2 2
  | xi : Word 2 2
  | cup : Word 0 2
  | cap : Word 2 0
  | m : Word 2 1
  | d : Word 1 2
  | c {a b e} : Word a b → Word b e → Word a e
  | t {a b d e} : Word a b → Word d e → Word (a+d) (b+e)

def ev (M : Model) : {a b : ℕ} → Word a b → M.H a b
  | _, _, .i n => M.i n
  | _, _, .x => M.br 1 1
  | _, _, .xi => M.inv 1 1
  | _, _, .cup => M.cup
  | _, _, .cap => M.cap
  | _, _, .m => M.m
  | _, _, .d => M.d
  | _, _, .c f g => M.c (ev M f) (ev M g)
  | _, _, .t f g => M.t (ev M f) (ev M g)

structure Units (M : Model) where
  u : M.H 0 1
  e : M.H 1 0
  left : M.c (M.t u (M.i 1)) M.m = M.i 1
  right : M.c (M.t (M.i 1) u) M.m = M.i 1
  cp : M.c u M.d = M.cup
  ct : M.c M.m e = M.cap
  cleft : M.c M.d (M.t e (M.i 1)) = M.i 1
  cright : M.c M.d (M.t (M.i 1) e) = M.i 1

/-- Representatives for the Frobenius unit and counit of the proposed free category. The first condition puts the algebra laws in the presented category; the second is the unique generator-preserving extension property (on all other words the extension is forced recursively by `ev`). -/
theorem main : ∃ (u : Word 0 1) (e : Word 1 0),
    (∀ M : Model, ∃ U : Units M, U.u = ev M u ∧ U.e = ev M e) ∧
    (∀ (M : Model) (U : Units M), ev M u = U.u ∧ ev M e = U.e) := by sorry
end OMA.S_mo_71077
