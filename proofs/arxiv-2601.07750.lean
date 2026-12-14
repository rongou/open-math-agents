import OMAStatements.S_arxiv_2601_07750

/- We refute the predicted minimum at order four. The coefficients below
give a two-color alternating polynomial over the rationals. This file
checks both the matrix identity and a nonzero evaluation by contraction.

A label records a color and a matrix unit. A scalar sequence assigns an
integer to each list of labels. The operator gen inserts a letter in all
positions with alternating signs, and del reads a fixed initial letter.
Matrices of these operators let us work with words and traces. -/
namespace Verify

abbrev W := List Bool
abbrev TS := List W
def parity : W → Bool
| [] => false
| _::w => !(parity w)

abbrev Idx := Fin 4
abbrev Lab := Bool × Idx × Idx
abbrev LS := List Lab
abbrev Sq := Matrix Idx Idx ℤ
abbrev Space := LS → ℤ
abbrev R := AddMonoid.End Space
abbrev M := Matrix Idx Idx R
abbrev G := LS → Sq

def del (e : Lab) : R where
  toFun s l := s (e::l)
  map_zero' := rfl
  map_add' _ _ := rfl

def insertA (e : Lab) : LS → Space → ℤ
| [], _ => 0
| h::l, s => (if e = h then s l else 0) - insertA e l (fun t => s (h::t))

theorem insertA_zero (e : Lab) (l : LS) : insertA e l 0 = 0 := by
  induction l with
  | nil => rfl
  | cons h l ih =>
    change (if e = h then (0 : ℤ) else 0) - insertA e l 0 = 0
    simp [ih]

theorem insertA_add (e : Lab) (l : LS) (s t : Space) :
    insertA e l (s + t) = insertA e l s + insertA e l t := by
  induction l generalizing s t with
  | nil => simp [insertA]
  | cons h l ih =>
    simp only [insertA, Pi.add_apply]
    rw [show (fun z => s (h::z) + t (h::z)) =
      (fun z => s (h::z)) + (fun z => t (h::z)) from rfl, ih]
    split <;> abel

def gen (e : Lab) : R where
  toFun s l := insertA e l s
  map_zero' := funext (insertA_zero e)
  map_add' s t := funext (fun l => insertA_add e l s t)

theorem gen_nil (e : Lab) (s : Space) : gen e s [] = 0 := rfl

theorem gen_cons (e h : Lab) (s : Space) (l : LS) :
    gen e s (h::l) = (if e = h then s l else 0) - gen e (del h s) l := rfl

theorem del_gen (e f : Lab) :
    del e * gen f = (if f = e then (1 : R) else 0) - gen f * del e := by
  ext s l
  change gen f s (e::l) = (if f = e then (1 : R) else 0) s l - gen f (del e s) l
  rw [gen_cons]
  split <;> rfl

theorem gen_anti_apply (e f : Lab) (l : LS) (s : Space) :
    gen e (gen f s) l = -gen f (gen e s) l := by
  induction l generalizing s with
  | nil => simp [gen_nil]
  | cons h l ih =>
    have he : del h (gen e s) = (if e = h then s else 0) - gen e (del h s) := by
      funext t
      change gen e s (h::t) = _
      rw [gen_cons]
      split <;> rfl
    have hf : del h (gen f s) = (if f = h then s else 0) - gen f (del h s) := by
      funext t
      change gen f s (h::t) = _
      rw [gen_cons]
      split <;> rfl
    rw [gen_cons, gen_cons f h, he, hf, map_sub, map_sub, Pi.sub_apply, Pi.sub_apply, ih]
    split_ifs <;> simp [map_zero]
    all_goals abel

theorem gen_anti (e f : Lab) : gen e * gen f = -(gen f * gen e) := by
  ext s l
  exact gen_anti_apply e f l s

def vacuum : Space := fun l => if l = [] then 1 else 0

def applyM : M →+ G where
  toFun m l i j := m i j vacuum l
  map_zero' := rfl
  map_add' _ _ := rfl

def X (b : Bool) : M := fun i j => gen (b,i,j)
def D (b : Bool) : M := fun i j => del (b,j,i)

def contract (b : Bool) : G →+ G where
  toFun F l i j := ∑ k : Idx, F ((b,k,i)::l) k j
  map_zero' := by
    funext l i j
    simp
  map_add' F H := by
    funext l i j
    simp [Finset.sum_add_distrib]
    rfl

theorem sum_R (f : Idx → R) (s : Space) (l : LS) :
    (∑ i, f i) s l = ∑ i, f i s l := by
  simp only [Idx, Fin.sum_univ_four]
  rfl

theorem contract_applyM (b : Bool) (U : M) :
    contract b (applyM U) = applyM (D b * U) := by
  funext l i j
  change (∑ k : Idx, U k j vacuum ((b,k,i)::l)) = (D b * U) i j vacuum l
  rw [Matrix.mul_apply, sum_R]
  rfl

end Verify

/- Signed commutation rules. Entries of two word matrices commute up to
a minus sign precisely when both word lengths are odd. -/
namespace Verify

def sig {α : Type} [Neg α] (b : Bool) (x : α) : α := if b then -x else x

theorem sig_ff {α : Type} [Neg α] (x : α) : sig false x = x := rfl
theorem sig_tt {α : Type} [Neg α] (x : α) : sig true x = -x := rfl

theorem sig_xor {α : Type} [AddCommGroup α] (b c : Bool) (x : α) :
    sig (b != c) x = sig b (sig c x) := by
  cases b <;> cases c <;> simp [sig]

theorem sig_sum {α β : Type} [AddCommGroup α] [Fintype β] (p : Bool) (f : β → α) :
    sig p (∑ i, f i) = ∑ i, sig p (f i) := by
  cases p <;> simp [sig, Finset.sum_neg_distrib]

theorem sig_L {α : Type} [Ring α] (p : Bool) (x y : α) :
    sig p x * y = sig p (x * y) := by cases p <;> simp [sig]

theorem sig_R {α : Type} [Ring α] (p : Bool) (x y : α) :
    x * sig p y = sig p (x * y) := by cases p <;> simp [sig]

theorem map_sig {α β : Type} [AddCommGroup α] [AddCommGroup β] (f : α →+ β)
    (p : Bool) (x : α) : f (sig p x) = sig p (f x) := by cases p <;> simp [sig]

theorem sig_apply (p : Bool) (A : M) (i j : Idx) :
    sig p A i j = sig p (A i j) := by cases p <;> rfl

theorem parity_append (w v : W) : parity (w ++ v) = (parity w != parity v) := by
  induction w with
  | nil => simp [parity]
  | cons a w ih => simp only [List.cons_append, parity, ih]; cases parity w <;> cases parity v <;> rfl

def word : W → M
| [] => 1
| b::w => X b * word w

theorem word_append (u v : W) : word (u ++ v) = word u * word v := by
  induction u with
  | nil => simp [word]
  | cons a u ih => simp only [List.cons_append, word, ih, mul_assoc]

def tr (w : W) := (word w).trace
def trs : TS → R
| [] => 1
| t::ts => tr t * trs ts

def tp : TS → Bool
| [] => false
| t::ts => parity t != tp ts

theorem trs_append (ts vs : TS) : trs (ts ++ vs) = trs ts * trs vs := by
  induction ts with
  | nil => simp [trs]
  | cons a u ih => simp only [List.cons_append, trs, ih, mul_assoc]

theorem tp_append (ts vs : TS) : tp (ts ++ vs) = (tp ts != tp vs) := by
  induction ts with
  | nil => simp [tp]
  | cons a u ih =>
    simp only [List.cons_append, tp, ih]
    cases parity a <;> cases tp u <;> cases tp vs <;> rfl

def sc : R →+* M := Matrix.scalar Idx
theorem sc_left (r : R) (A : M) (i j : Idx) : (sc r * A) i j = r * A i j :=
  Matrix.diagonal_mul _ _ _ _
theorem sc_right (A : M) (r : R) (i j : Idx) : (A * sc r) i j = A i j * r :=
  Matrix.mul_diagonal _ _ _ _

def diagram (w : W) (ts : TS) : M := word w * sc (trs ts)

theorem gen_word (e : Lab) (w : W) (i j : Idx) :
    gen e * word w i j = sig (parity w) (word w i j * gen e) := by
  induction w generalizing i with
  | nil => simp [word, Matrix.one_apply, sig, parity]
  | cons a w ih =>
    simp only [word, Matrix.mul_apply, Finset.mul_sum, Finset.sum_mul, sig_sum]
    apply Finset.sum_congr rfl
    intro k _
    change gen e * (gen (a,i,k) * word w k j) =
      sig (!(parity w)) (gen (a,i,k) * word w k j * gen e)
    rw [← mul_assoc, gen_anti, show ∀ x y : R, -x * y = -(x * y) from fun x y => neg_mul x y, mul_assoc, ih, sig_R, mul_assoc]
    cases parity w <;> simp [sig]

theorem word_comm (u v : W) (i j k l : Idx) :
    word u i j * word v k l = sig (parity u && parity v) (word v k l * word u i j) := by
  induction u generalizing i with
  | nil => simp [word, Matrix.one_apply, sig, parity]
  | cons a u ih =>
    simp only [word, Matrix.mul_apply, Finset.mul_sum, Finset.sum_mul, sig_sum]
    apply Finset.sum_congr rfl
    intro m _
    change (gen (a,i,m) * word u m j) * word v k l =
      sig (!(parity u) && parity v) (word v k l * (gen (a,i,m) * word u m j))
    rw [mul_assoc, ih, sig_R, ← mul_assoc, gen_word, sig_L, mul_assoc]
    cases parity u <;> cases parity v <;> simp [sig]

theorem tr_word (u v : W) (i j : Idx) :
    tr u * word v i j = sig (parity u && parity v) (word v i j * tr u) := by
  simp only [tr, Matrix.trace, Matrix.diag_apply, Finset.mul_sum, Finset.sum_mul, sig_sum]
  exact Finset.sum_congr rfl fun k _ => word_comm u v k k i j

theorem tr_comm (u v : W) :
    tr u * tr v = sig (parity u && parity v) (tr v * tr u) := by
  change tr u * (∑ i, word v i i) = sig (parity u && parity v) ((∑ i, word v i i) * tr u)
  simp only [Finset.mul_sum, Finset.sum_mul, sig_sum]
  exact Finset.sum_congr rfl fun k _ => tr_word u v k k

theorem tr_cyc (u v : W) :
    tr (u ++ v) = sig (parity u && parity v) (tr (v ++ u)) := by
  simp only [tr, word_append, Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, sig_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro j _
  exact Finset.sum_congr rfl fun i _ => word_comm u v i j j i

end Verify

/- Moving a deletion past one factor of an open word, or inside a trace.
A deletion that reaches the empty input contributes zero. -/
namespace Verify

def pending (b : Bool) (P : M) : M :=
  fun i j => ∑ k : Idx, P k j * del (b,k,i)

theorem pending_one (b : Bool) : pending b 1 = D b := by
  funext i j
  simp [pending, Matrix.one_apply, ite_mul, D]

theorem pending_end (b : Bool) (P : M) : applyM (pending b P) = 0 := by
  funext l i j
  change (∑ k : Idx, P k j * del (b,k,i)) vacuum l = 0
  rw [sum_R]
  apply Finset.sum_eq_zero
  intro k _
  have h : del (b,k,i) vacuum = 0 := by
    funext u
    change vacuum ((b,k,i)::u) = 0
    simp [vacuum]
  change (P k j) (del (b,k,i) vacuum) l = 0
  rw [h, map_zero]
  rfl

theorem pending_mul (b a : Bool) (P : M) :
    pending b P * X a = (if a = b then sc P.trace else 0) - pending b (P * X a) := by
  funext i j
  simp only [Matrix.mul_apply, pending, X, Finset.sum_mul, mul_assoc, del_gen, mul_sub,
    Finset.sum_sub_distrib, Matrix.sub_apply]
  congr 1
  · by_cases h : a = b
    · subst a
      simp only [if_true, sc, Matrix.scalar_apply, Matrix.diagonal_apply, Matrix.trace,
        Matrix.diag_apply, Prod.mk.injEq, true_and, mul_ite, mul_one, mul_zero]
      by_cases hij : i = j
      · subst j; simp
      · simp [hij, Ne.symm hij]
    · simp [h]
  · rw [Finset.sum_comm]

def pendTr (e : Lab) (P V : M) : R :=
  ∑ j, ∑ l, P j l * del e * V l j

theorem pendTr_one (e : Lab) (V : M) : pendTr e 1 V = del e * V.trace := by
  simp [pendTr, Matrix.one_apply, ite_mul, Matrix.trace, Matrix.diag_apply, Finset.mul_sum]

theorem pendTr_end (e : Lab) (P : M) : pendTr e P 1 = P.trace * del e := by
  simp [pendTr, Matrix.one_apply, mul_ite, Matrix.trace, Matrix.diag_apply, Finset.sum_mul]

theorem pendTr_mul (b a : Bool) (k i : Idx) (P V : M) :
    pendTr (b,k,i) P (X a * V) =
      (if a = b then ∑ j, P j k * V i j else 0) - pendTr (b,k,i) (P * X a) V := by
  simp only [pendTr, Matrix.mul_apply, X, Finset.sum_mul, Finset.mul_sum, mul_assoc]
  simp_rw [← mul_assoc (del _) (gen _), del_gen, sub_mul, mul_sub, Finset.sum_sub_distrib]
  congr 1
  · by_cases h : a = b
    · subst a
      simp [ite_mul, mul_ite, ite_and, Finset.sum_ite_irrel]
    · simp [h]
  · apply Finset.sum_congr rfl
    intro j _
    rw [Finset.sum_comm]
    simp [mul_assoc]

end Verify

/- Finite certificate checker. A term is a diagram key and an integer
coefficient. Each word has a length and a binary payload in reading
order, first bit least significant. A key concatenates an open word
and a list of trace words, each prefixed by its length plus one in four
bits. The rotation table merely chooses cyclic representatives.
Equal keys are combined by signed addition. -/
namespace NF
abbrev Pairs := List (Nat × Int)
def sg (b : Bool) (z : Int) := cond b (-z) z

def stepM (f : Pairs → Pairs → Pairs) : Pairs → Pairs → Pairs
| [], b => b
| a, [] => a
| a::as', b::bs =>
  cond (Nat.ble a.1 b.1)
    (cond (Nat.beq a.1 b.1)
      (let z := Int.add a.2 b.2
       cond (z == 0) (f as' bs) ((a.1,z)::f as' bs))
      (a :: f as' (b::bs)))
    (b::f (a::as') bs)
def mixN (n : Nat) : Pairs → Pairs → Pairs :=
  Nat.rec (motive := fun _ => Pairs → Pairs → Pairs) (fun a b => a ++ b) (fun _ f => stepM f) n

def mx := mixN 10000

abbrev U := Nat × Nat
def power (n : Nat) := Nat.shiftLeft 1 n
def tag (u : U) := Nat.add (Nat.mul 16 u.2) (Nat.add u.1 1)
def put (u : U) (ts : Nat) := Nat.add (tag u) (Nat.shiftLeft ts (Nat.add 4 u.1))
def ulen (k : Nat) := Nat.sub (Nat.mod k 16) 1
def hd (k : Nat) : U := (ulen k, Nat.mod (Nat.div k 16) (power (ulen k)))
def tl (k : Nat) := Nat.shiftRight k (Nat.add 4 (ulen k))
def oddU (u : U) := Nat.beq (Nat.mod u.1 2) 1
def cat (u v : U) : U := (Nat.add u.1 v.1, Nat.add u.2 (Nat.shiftLeft v.2 u.1))
def lo (u : U) (j : Nat) : U := (j,Nat.mod u.2 (power j))
def hi (u : U) (j : Nat) : U := (Nat.sub u.1 j,Nat.shiftRight u.2 j)
def guide := 0x11223333444244445552553355555555666263336662444466666663666666667172733377424444777277335555555577777773777777447777777777777777812283338442444488825533555555558882883388824444666666636666666688828883888884448888888388885555888888888888888488888888888888889122333394424444915255335555555599929333666244446666666366666666999293339992444499929933555555557777777377777744777777777777777799929933999294449999999399555555999999939999994499999993666666669999999399999994999999999999995599999999999999999999999999999999a122333344424444a152553355555555a1226333666244446666666366666666a1a2a333a3424444777277335555555577727773777777447777777777777777aaa2a333aa424444aaa2a53355555555aaa2aa33aaa2444466666663666666668882888388828444888888838888555588888888888888848888888888888888aaa2aa33aaa24444aaa2aa33a5555555aaa2aaa3aaa2a444aaa2666366666666aaaaaaa3aaaaa444aaaaaaa3aaa55555aaaaaaa3aaaaaa447777777777777777aaaaaaa3aaaaaa44aaaaaaa3aaaaa555aaaaaaaaaaaaaaa4aaaaaaaaaaaa6666aaaaaaaaaaaaaaa4aaaaaaaaaaaaaaa5aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaab1223333414244445152553355555555b1226333666244446662666366666666b122333371424444717277335555555577727773777777447777777777777777b122b333b1424444b132553355555555818283338882444466626663666666668882883388828444888288838888555588888883888888848888888888888888b1b2b333b1424444b1b2553355555555b1b2b333b16244446662666366666666b1b2b333b1b24444b1b2b133555555557772777377777744777777777777777799929933999294449992993399555555999299939992994499999993666666669999999399999994999999939999995599999999999999999999999999999999bbb2bb33bbb24444bbb2bb3355555555bbb2bb33bbb24444bb62666366666666bbb2bb33bbb2b444bbb2bb33b5555555bbb2bb33777277447777777777777777bbb2bbb3bbb2b444bbb2bbb3bb555555bbb2bbb3bbb2b444bbb2bb6366666666bbb2bbb3bbb2bb44bbb2bbb3bbb3555588888883888888848888888888888888bbbbbbb3bbbbbb44bbbbbbb3bbbb5555bbbbbbb3bbbbbb44bbbbbbb3bb666666bbbbbbb3bbbbbbb4bbbbbbb3bbbbb555bbbbbbb3bbbbbbb4bbbbbbb377777777bbbbbbbbbbbbbbb4bbbbbbbbbbbbbb55bbbbbbbbbbbbbbb4bbbbbbbbbbbbbb66bbbbbbbbbbbbbbbbbbbbbbbbbbbbbbb5bbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbb012231334142444451225133555255550122613361624444666266636666666601223133714244447172713355525555717277337772774477777773777777770122313301424444812251335552555581228133818244446662666366666666818281338882844488828883888255558882888388888884888888888888888801223133014244440122513355525555012231336162444461626663666666669122913391424444919291335552555571727133777277447777777377777777919291339192444491929133915255559992993399929444999299936666666699929993999299449999999399999955999999939999999499999999999999990122013301424444012251335152555501220133016244446162666366666666012201330142444401227133515255557172713371727744777277737777777701220133014244440122013351525555012201330102444461626663666666668182813381828444818281838882555588828883888288848888888888888888a1a2a133a1a24444a1a2a133a1525555a1a2a133a1a24444a1a2616366666666a1a2a133a1a2a444a1a2a133a1a25555a1a2a1a3a1a2a3447772777377777777aaa2aaa3aaa2aa44aaa2aaa3aaa2a555aaa2aaa3aaa2aa44aaa2aaa3aaa26666aaaaaaa3aaaaaaa4aaaaaaa3aaaaaaa5aaaaaaaaaaaaaaa4aaaaaaaaaaaaaaaa010201330102414401020133515255550102013301024144016261636662666601020133010241440102013351525555010271337172714471727773777777770102013301024144010201330152555501020133010241440102616366626666010201330102014481828133818255558182818388828884888288838888888801020133010201440102013301525555010201330102014401020163616266660102013301020144010201330152555501020133010271447172717377777777010201330102014401020133010255550102013301020144010201336162666691929193919291449192919391929155999299939992999499999993999999990102010301020144010201030102515501020103010201440102010301626666010201030102014401020103010251550102010301020144010271737172777701020103010201440102010301020155010201030102014401020103010266660102010301020144010201030102015501020103010201048182818388828888010201030102010401020103010201550102010301020104010201030102016601020103010201040102010301020155010201030102010401020103010271770102010301020104010201030102010501020103010201040102010301020106010201030102010401020103010201050102010301020104010201030102010101223333444244445552553355555555666263336662444466666663666666667172733377424444777277335555555577777773777777447777777777777777812283338442444488825533555555558882883388824444666666636666666688828883888884448888888388885555888888888888888488888888888888889122333394424444915255335555555591929333666244446666666366666666999293339992444499929933555555557772777377777744777777777777777799929933999294449992999399555555999999939999994499999993666666669999999399999994999999999999995599999999999999999999999999999999a122333341424444a152553355555555a1226333666244446662666366666666a122a333a1424444717277335555555577727773777777447777777777777777a1a2a333a1424444a1a2a53355555555a1a2a333a1a2444466626663666666668882883388828444888288838888555588888883888888848888888888888888aaa2aa33aaa24444aaa2aa33a5555555aaa2aa33aaa2a444aaa2666366666666aaa2aaa3aaa2a444aaa2aaa3aaa55555aaa2aaa3aaa2aa447777777777777777aaaaaaa3aaaaaa44aaaaaaa3aaaaa555aaaaaaa3aaaaaaa4aaaaaaa3aaaa6666aaaaaaaaaaaaaaa4aaaaaaaaaaaaaaa5aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa012231334142444451225133555255550122613361624444666266636666666601223133714244447172713355525555717277337772774477777773777777770122313301424444012251335552555581228133818244446162666366666666818281338182844488828883888255558882888388888884888888888888888801220133014244440122513351525555012201330162444461626663666666660122013301424444012201335152555571727133717277447772777377777777919291339192444491929133915255559192913391929444919291936666666699929993999299449992999399929955999999939999999499999999999999990102013301024144010201335152555501020133010241440162616366626666010201330102414401020133015255550102013371727144717277737777777701020133010201440102013301525555010201330102014401020163616266660102013301020144010201330102555581828183818281848882888388888888010201030102014401020103010251550102010301020144010201030162666601020103010201440102010301020155010201030102014401020103717277770102010301020104010201030102015501020103010201040102010301020166010201030102010401020103010201050102010301020104010201030102010011223333444244445552553355555555656263336662444466666663666666667152733377424444777277335555555577757773777777447777777777777777812253338442444481825533555555558882853388824444666666636666666688828853888284448888888388885555888888858888888488888888888888889122333351424444915255335555555591229333656244446662666366666666919293339152444491929133555555557772777377757744777777777777777799929933999254449992993399555555999299939992954499929993666666669999999399999954999999939999995599999999999999959999999999999999012231334142444451225133555255550122613361624444656266636666666601223133014244447152713355525555717271337772774477757773777777770122013301424444012251335152555501220133010244446162656366666666818281338182844481828153818255558882888388828884888888858888888801020133010241440102013351525555010201330102414401026163656266660102013301020144010201330152555501020133010201447172717377757777010201030102014401020103010251550102010301020144010201030102656601020103010201040102010301020155010201030102010401020103010201010122333344424444555255335555555561626333666244446666666366666666712273337142444477727733555555557772777377777744777777777777777781223333814244448122553355555555818283338182444466626663666666668882883388828444888288838882555588888883888888848888888888888888012231334142444401225133555255550122013361624444616266636666666601220133014244440122013351525555717271337172714477727773777777770102013301024144010201330152555501020133010201440102010361626666010201030102014401020103010201550102010301020104010201030102010011223333444244445152553355555555612263336662444466626663666666667122333371424444717271335555555577727733777277447777777377777777012231330142444401225133515255550122013301024444616261636662666601020133010201440102013301025155010201030102010401020103010201010122333344424444515255335555555561226333616244446662666366666666012231330142444401220133515255550102013301020144010201030102010011223333434244445132513355535555012231330102434401020133010201010122333341424444012201330102010011223133010201010122010011010000
def rotate (u : U) :=
  let j := Nat.mod (Nat.shiftRight guide (Nat.mul 4 (Nat.add (power u.1) u.2))) 16
  Nat.mod j u.1

def ins (f : Nat → Int → Pairs) (t : U) (p : Bool) : Nat → Nat → Int → Pairs
| 0, ts, c => f (put t ts) c
| n+1, ts, c =>
  let u := hd ts
  cond (Nat.beq ts 0 || Nat.ble (tag t) (tag u))
    (cond (p && Nat.beq (tag t) (tag u)) [] (f (put t ts) c))
    (ins (fun r => f (put u r)) t p n (tl ts) (sg (p && oddU u) c))

def newT (w : U) (ts : Nat) (c : Int) (pre : U) : Pairs :=
  cond (Nat.beq pre.1 0) [(put w ts,4*c)]
    (let j := rotate pre
     let u := cat (hi pre j) (lo pre j)
     let p := oddU pre
     let neg := (!p) && (Nat.beq (Nat.mod j 2) 1)
     cond (neg && Nat.beq u.2 pre.2) []
       (ins (fun s z => [(put w s,z)]) u p 12 ts (sg (neg != (p && oddU w)) c)))

def cuts (b : Nat) (u : U) (f : U → U → Pairs) (n : Nat) : Pairs :=
  Nat.rec (motive := fun _ => Pairs) [] (fun j rest =>
    cond (Nat.beq (Nat.mod (Nat.shiftRight u.2 j) 2) b)
      (mx (f (lo u j) (hi u (Nat.add j 1))) rest) rest) n

def dw (b : Nat) (w : U) (ts : Nat) (c : Int) : Pairs :=
  cuts b w (fun a v => newT v ts (sg (oddU a) c) a) w.1

def dt (b : Nat) (w : U) (ts : Nat) (c : Int) (u : U) : Pairs :=
  cuts b u (fun a v => [(put (cat v (cat a w)) ts,sg ((!oddU u) && oddU a) c)]) u.1

def ds (b : Nat) (w : U) (c : Int) : Nat → Bool → (Nat → Nat) → Nat → Pairs
| 0, _, _, _ => []
| n+1, p, pre, ts =>
  cond (Nat.beq ts 0) []
    (let u := hd ts
     let r := tl ts
     mx (dt b w (pre r) (sg (p && oddU u) c) u)
       (ds b w c n (p != oddU u) (fun q => pre (put u q)) r))

def der (b : Nat) (k : Nat) (c : Int) : Pairs :=
  let w := hd k
  let t := tl k
  mx (dw b w t c) (ds b w c 12 (oddU w) id t)

def accum : Pairs → List (Option Pairs) → List (Option Pairs)
| x, [] => [some x]
| x, none::xs => some x::xs
| x, some t::xs => none::accum (mx x t) xs

def finish : List (Option Pairs) → Pairs
| [] => []
| none::xs => finish xs
| some t::xs => mx t (finish xs)
def scaleP (c : Int) : Pairs → Pairs
| [] => []
| (k,d)::s => (k,c*d)::scaleP c s

def steps (b : Nat) : Pairs → List (Option Pairs) → Pairs
| [], s => finish s
| a::xs, s => steps b xs (accum (scaleP a.2 (der b a.1 1)) s)

def step (b : Nat) (l : Pairs) := steps b l []

def getZ (c : Nat) : Int :=
  cond (Nat.beq (Nat.mod c 2) 0) (Int.ofNat (Nat.div c 2)) (Int.negSucc (Nat.div c 2))
def load (a c : Nat) : Nat → Nat → Pairs
| 0, _ => []
| n+1, r =>
  (Nat.mod r (power a), getZ (Nat.mod (Nat.shiftRight r a) (power c))) ::
   load a c n (Nat.shiftRight r (Nat.add a c))

def same : Pairs → Pairs → Bool
| [],[] => true
| a::xs,b::ys => Nat.beq a.1 b.1 && a.2 == b.2 && same xs ys
| _,_ => false
end NF

/- Encoding lemmas. The checker only needs to distinguish diagrams whose
total weight is at most twelve. Empty traces have weight one here. -/
namespace Verify
open NF

theorem nadd (x y : ℕ) : Nat.add x y = x+y := rfl
theorem nsub (x y : ℕ) : Nat.sub x y = x-y := rfl
theorem nmul (x y : ℕ) : Nat.mul x y = x*y := rfl
theorem ndiv (x y : ℕ) : Nat.div x y = x/y := rfl
theorem nmod (x y : ℕ) : Nat.mod x y = x%y := rfl
theorem shl (x y : ℕ) : Nat.shiftLeft x y = x*2^y := Nat.shiftLeft_eq x y
theorem pow_e (n : ℕ) : power n = 2^n := by rw [power, shl, one_mul]
theorem shr (x y : ℕ) : Nat.shiftRight x y = x/2^y := Nat.shiftRight_eq_div_pow x y

def bits : W → ℕ
| [] => 0
| a::w => a.toNat + 2 * bits w

def enc (w : W) : U := (w.length,bits w)
def te : TS → ℕ
| [] => 0
| t::ts => put (enc t) (te ts)
def key (w : W) (ts : TS) := put (enc w) (te ts)
def wt : TS → ℕ
| [] => 0
| t::ts => max 1 t.length + wt ts

theorem wt_ge (s : TS) : s.length ≤ wt s := by
  induction s with
  | nil => exact le_rfl
  | cons t s ih => rw [List.length_cons, wt]; omega

theorem wt_append (s t : TS) : wt (s ++ t) = wt s + wt t := by
  induction s with
  | nil => simp [wt]
  | cons a s ih => simp [wt, ih, add_assoc]

theorem bits_lt (w : W) : bits w < 2^w.length := by
  induction w with
  | nil => simp [bits]
  | cons a w ih =>
    cases a <;> simp only [bits, List.length_cons, pow_succ, Bool.toNat, cond_true, cond_false] <;> omega

theorem bits_append (u v : W) : bits (u ++ v) = bits u + 2^u.length * bits v := by
  induction u with
  | nil => simp [bits]
  | cons a u ih =>
    simp only [List.cons_append, List.length_cons, bits, ih, pow_succ]
    ring

theorem enc_inj {u v : W} (h : enc u = enc v) : u = v := by
  simp only [enc, Prod.mk.injEq] at h
  induction u generalizing v with
  | nil => simpa using h.1.symm
  | cons a u ih =>
    cases v with
    | nil => simp at h
    | cons b v =>
      simp only [List.length_cons, bits] at h
      have hb : a = b := by
        cases a <;> cases b <;> simp only [Bool.toNat, cond_true, cond_false] at h <;> first | rfl | omega
      subst b
      exact congrArg (List.cons a) (ih (by constructor <;> omega))

theorem enc_cat (u v : W) : cat (enc u) (enc v) = enc (u ++ v) := by
  simp only [cat, enc, List.length_append, bits_append, nadd, shl, mul_comm (bits v)]

theorem enc_odd (w : W) : oddU (enc w) = parity w := by
  simp only [oddU, enc, nmod]
  induction w with
  | nil => rfl
  | cons a w ih =>
    simp only [parity, List.length_cons, ← ih]
    rcases (show w.length % 2 = 0 ∨ w.length % 2 = 1 by omega) with hh|hh
    · rw [hh, show (w.length + 1) % 2 = 1 by omega]
      rfl
    · rw [hh, show (w.length + 1) % 2 = 0 by omega]
      rfl

theorem put_enc (w : W) (k : ℕ) :
    put (enc w) k = (w.length+1) + 16 * (bits w + 2^w.length * k) := by
  simp only [put, enc, tag, nadd, nmul, shl, pow_add]
  ring

theorem ulen_put (w : W) (k : ℕ) (hw : w.length ≤ 12) :
    ulen (put (enc w) k) = w.length := by
  rw [put_enc]
  simp only [ulen, nsub, nmod]
  omega

theorem hd_put (w : W) (k : ℕ) (hw : w.length ≤ 12) :
    hd (put (enc w) k) = enc w := by
  have h : put (enc w) k / 16 = bits w + 2^w.length * k := by rw [put_enc]; omega
  simp only [hd, nmod, ndiv]
  rw [ulen_put w k hw, h]
  simp [enc, pow_e, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (bits_lt w)]

theorem tl_put (w : W) (k : ℕ) (hw : w.length ≤ 12) :
    tl (put (enc w) k) = k := by
  have h : put (enc w) k / 16 = bits w + 2^w.length * k := by rw [put_enc]; omega
  simp only [tl, shr, nadd]
  rw [ulen_put w k hw, pow_add, ← Nat.div_div_eq_div_mul]
  change put (enc w) k / 16 / 2 ^ w.length = k
  rw [h, Nat.add_mul_div_left _ _ (by positivity), Nat.div_eq_of_lt (bits_lt w), zero_add]

theorem te_ne (w : W) (s : TS) : te (w::s) ≠ 0 := by
  rw [te, put_enc]
  omega

theorem te_inj {s t : TS} (hs : wt s ≤ 12) (ht : wt t ≤ 12) (h : te s = te t) :
    s = t := by
  induction s generalizing t with
  | nil =>
    cases t with
    | nil => rfl
    | cons b t => exact (te_ne b t h.symm).elim
  | cons a s ih =>
    cases t with
    | nil => exact (te_ne a s h).elim
    | cons b t =>
      rw [wt] at hs ht
      simp only [te] at h
      have h₁ := congrArg hd h
      have h₂ := congrArg tl h
      rw [hd_put a _ (by omega), hd_put b _ (by omega)] at h₁
      rw [tl_put a _ (by omega), tl_put b _ (by omega)] at h₂
      exact congrArg₂ List.cons (enc_inj h₁) (ih (by omega) (by omega) h₂)

theorem lo_enc (u v : W) : lo (enc (u ++ v)) u.length = enc u := by
  simp [lo, enc, bits_append, pow_e, nmod, Nat.add_mul_mod_self_left,
    Nat.mod_eq_of_lt (bits_lt u)]

theorem hi_enc (u v : W) : hi (enc (u ++ v)) u.length = enc v := by
  simp only [hi, enc, nsub, List.length_append, Nat.add_sub_cancel_left, bits_append,
    shr, Nat.add_mul_div_left _ _ (by positivity : 0 < 2 ^ u.length),
    Nat.div_eq_of_lt (bits_lt u), zero_add]

end Verify

/- The sum denoted by a list is preserved by collecting terms, regardless
of the order of keys or the fuel available to the merge routine. -/
namespace Verify
open NF

def total (f : ℕ → G) : Pairs → G
| [] => 0
| (k,c)::s => c • f k + total f s

theorem total_append (f : ℕ → G) (s t : Pairs) :
    total f (s ++ t) = total f s + total f t := by
  induction s with
  | nil => simp [total]
  | cons a s ih =>
    obtain ⟨k,c⟩ := a
    simp [total, ih, add_assoc]

theorem total_mx (f : ℕ → G) (s t : Pairs) :
    total f (mx s t) = total f s + total f t := by
  unfold mx
  generalize (10000 : Nat) = n
  induction n generalizing s t with
  | zero => exact total_append f s t
  | succ n ih =>
    cases s with
    | nil => exact (zero_add _).symm
    | cons a s =>
      cases t with
      | nil => exact (add_zero _).symm
      | cons b t =>
        obtain ⟨x,u⟩ := a
        obtain ⟨y,v⟩ := b
        rw [show mixN (n+1) = stepM (mixN n) from rfl]
        simp only [stepM]
        cases Nat.ble x y
        · simp only [cond_false, total, ih]
          abel
        cases he : Nat.beq x y
        · simp only [cond_true, cond_false, total, ih]
          abel
        have h : x = y := by simpa [Nat.beq_eq] using he
        subst y
        change total f (cond (u + v == 0) _ _) = _
        by_cases hz : u + v = 0
        · have hu : u = -v := eq_neg_of_add_eq_zero_left hz
          rw [hz, beq_self_eq_true, cond_true, ih]
          simp only [total, hu, neg_smul]
          abel
        · simp only [beq_eq_false_iff_ne.mpr hz, cond_false, total, ih]
          change (u + v) • f x + _ = _
          rw [add_smul]
          abel

theorem total_accum (f : ℕ → G) (s : Pairs) (st : List (Option Pairs)) :
    total f (finish (accum s st)) = total f s + total f (finish st) := by
  induction st generalizing s with
  | nil => exact total_mx f s []
  | cons a st ih =>
    cases a with
    | none => exact total_mx f s (finish st)
    | some p =>
      simp only [accum, finish, ih, total_mx, add_assoc]

theorem total_scaleP (f : ℕ → G) (s : Pairs) (c : ℤ) :
    total f (scaleP c s) = c • total f s := by
  induction s with
  | nil => simp [scaleP, total]
  | cons a s ih =>
    obtain ⟨k,d⟩ := a
    simp only [total, scaleP, ih, smul_add, mul_smul]

theorem total_steps (f : ℕ → G) (b : ℕ) (s : Pairs) (st : List (Option Pairs)) :
    total f (steps b s st) =
      total (fun k => total f (der b k 1)) s + total f (finish st) := by
  induction s generalizing st with
  | nil => simp [steps, total]
  | cons a s ih =>
    obtain ⟨k,c⟩ := a
    simp only [steps, ih, total, total_accum, total_scaleP]
    abel

theorem same_eq (s t : Pairs) (h : same s t = true) : s = t := by
  induction s generalizing t with
  | nil => cases t <;> simp_all [same]
  | cons a s ih =>
    cases t with
    | nil => simp [same] at h
    | cons b t =>
      obtain ⟨x,u⟩ := a
      obtain ⟨y,v⟩ := b
      simp [same, Nat.beq_eq] at h
      exact congrArg₂ List.cons (Prod.ext h.1.1 h.1.2) (ih t h.2)

end Verify

/- A certificate represents a matrix sequence when it gives the right
linear sum after every additive observer. This lets the next contraction
serve as part of the observer, without assuming arbitrary keys are valid. -/
namespace Verify
open NF

def bounded (w : W) (s : TS) : Prop := w.length + wt s ≤ 12 ∧ s.length ≤ 12

def agrees (r : ℕ → G) (h : M →+ G) : Prop :=
  ∀ (w : W) (s : TS), bounded w s → r (key w s) = h (diagram w s)

def cert (l : Pairs) (F : G) : Prop :=
  ∀ (H : G →+ G) (r : ℕ → G), agrees r (H.comp applyM) → total r l = H F

theorem key_inj {w v : W} {s t : TS} (h : bounded w s) (h' : bounded v t)
    (e : key w s = key v t) : w = v ∧ s = t := by
  unfold bounded at h h'
  unfold key at e
  have eq₁ := congrArg hd e
  have eq₂ := congrArg tl e
  rw [hd_put w _ (by omega), hd_put v _ (by omega)] at eq₁
  rw [tl_put w _ (by omega), tl_put v _ (by omega)] at eq₂
  exact ⟨enc_inj eq₁, te_inj (by omega) (by omega) eq₂⟩

theorem exists_agree (h : M →+ G) : ∃ r, agrees r h := by
  classical
  let T := {x : W × TS // bounded x.1 x.2}
  let encode : T → ℕ := fun a => key a.val.1 a.val.2
  have hi : Function.Injective encode := by
    intro a b e
    have he := key_inj a.property b.property e
    exact Subtype.ext (Prod.ext he.1 he.2)
  let _ : Nonempty T := ⟨⟨([],[]), by simp [bounded, wt]⟩⟩
  let d := Function.invFun encode
  refine ⟨fun k => h (diagram (d k).val.1 (d k).val.2), ?_⟩
  intro w t hw
  have hd : d (key w t) = ⟨(w,t),hw⟩ := Function.leftInverse_invFun hi ⟨(w,t),hw⟩
  dsimp only
  rw [hd]

theorem cert_unique {l : Pairs} {F P : G} (h : cert l F) (g : cert l P) : F = P := by
  obtain ⟨r,hr⟩ := exists_agree ((AddMonoidHom.id G).comp applyM)
  exact (h _ _ hr).symm.trans (g _ _ hr)

theorem cert_zero : cert [] 0 := by
  intro H r _
  exact (map_zero H).symm

theorem cert_mx {l k : Pairs} {F P : G} (h : cert l F) (g : cert k P) :
    cert (mx l k) (F + P) := by
  intro H r hr
  rw [total_mx, h H r hr, g H r hr, map_add]

theorem cert_scale {l : Pairs} {F : G} (c : ℤ) (h : cert l F) :
    cert (scaleP c l) (c • F) := by
  intro H r hr
  rw [total_scaleP, h H r hr, map_zsmul]

theorem sg_smul {α : Type} [AddCommGroup α] (p : Bool) (c : ℤ) (x : α) :
    sg p c • x = c • sig p x := by
  cases p <;> simp [sg, sig]

theorem sig_add {α : Type} [AddCommGroup α] (b : Bool) (x y : α) :
    sig b (x+y) = sig b x + sig b y := by cases b <;> simp [sig, add_comm]

theorem sig_sub {α : Type} [AddCommGroup α] (b : Bool) (x y : α) :
    sig b (x-y) = sig b x - sig b y := by cases b <;> simp [sig, sub_eq_add_neg, add_comm]

theorem sig_neg {α : Type} [AddCommGroup α] (p : Bool) (x : α) :
    sig (!p) x = -sig p x := by cases p <;> simp [sig]

theorem self_neg_R (r : R) (h : r = -r) : r = 0 := by
  ext s l
  have h' : r s l = -r s l := congrArg (fun z : R => z s l) h
  change r s l = 0
  omega

theorem tr_square (w : W) (p : parity w = true) : tr w * tr w = 0 := by
  apply self_neg_R
  simpa only [p, Bool.and_self, sig_tt] using tr_comm w w

end Verify

/- Cutting a word before and after each occurrence of a given color. -/
namespace Verify
open NF

def parts {α : Type} [AddCommGroup α] (b : Bool) (f : W → W → α) (a : W) : W → α
| [] => 0
| x::u => (if x = b then f a u else 0) + parts b f (a ++ [x]) u

theorem parts_map {α β : Type} [AddCommGroup α] [AddCommGroup β]
    (b : Bool) (f : W → W → α) (a u : W) (g : α → β) (hz : g 0 = 0)
    (ha : ∀ x y, g (x+y) = g x + g y) :
    g (parts b f a u) = parts b (fun p q => g (f p q)) a u := by
  induction u generalizing a with
  | nil => exact hz
  | cons x u ih =>
    rw [parts, parts, ha, ih]
    split <;> simp [hz]

theorem parts_congr {α : Type} [AddCommGroup α] (b : Bool) (f g : W → W → α)
    (a u : W) (h : ∀ l r, a ++ u = l ++ b::r → f l r = g l r) :
    parts b f a u = parts b g a u := by
  induction u generalizing a with
  | nil => rfl
  | cons x u ih =>
    rw [parts, parts, ih (a ++ [x]) (by simpa using h)]
    by_cases hx : x = b
    · subst x; rw [h a u rfl]
    · simp [hx]

theorem bit_at (a u : W) (x : Bool) :
    Nat.mod (Nat.shiftRight (enc (a ++ x::u)).2 a.length) 2 = x.toNat := by
  have h := congrArg Prod.snd (hi_enc a (x::u))
  change Nat.shiftRight (enc (a ++ x::u)).2 a.length = bits (x::u) at h
  rw [h,nmod,bits]
  cases x <;> simp

theorem total_cuts_aux (r : ℕ → G) (b : Bool) (f : U → U → Pairs)
    (a u : W) :
    total r (cuts b.toNat (enc (a ++ u)) f (a++u).length) =
      total r (cuts b.toNat (enc (a ++ u)) f a.length) +
        parts b (fun p q => total r (f (enc p) (enc q))) a u := by
  induction u generalizing a with
  | nil => simp [parts]
  | cons x u ih =>
    have h := ih (a ++ [x])
    rw [List.append_assoc, List.singleton_append, List.length_append (as := a) (bs := [x]),
      List.length_singleton] at h
    have hx : hi (enc (a++x::u)) (Nat.add a.length 1) = enc u := by
      simpa only [List.append_assoc, List.singleton_append, List.length_append, List.length_singleton,
        nadd] using hi_enc (a ++ [x]) u
    have hr : ∀ w n, cuts b.toNat w f (n+1) =
        cond (Nat.beq (Nat.mod (Nat.shiftRight w.2 n) 2) b.toNat)
          (mx (f (lo w n) (hi w (Nat.add n 1))) (cuts b.toNat w f n))
          (cuts b.toNat w f n) := by intros; rfl
    rw [h, hr, bit_at, lo_enc, hx, parts]
    have he : Nat.beq x.toNat b.toNat = decide (x = b) := by cases x <;> cases b <;> rfl
    rw [he]
    by_cases eq : x = b
    · simp only [eq, decide_true, cond_true, total_mx, if_true]
      abel
    · simp [eq]

theorem total_cuts (r : ℕ → G) (b : Bool) (f : U → U → Pairs)
    (u : W) :
    total r (cuts b.toNat (enc u) f (enc u).1) =
      parts b (fun p q => total r (f (enc p) (enc q))) [] u := by
  have h := total_cuts_aux r b f [] u
  rw [List.nil_append, List.length_nil] at h
  have hz : cuts b.toNat (enc u) f 0 = [] := rfl
  rw [hz, total, zero_add] at h
  exact h

end Verify

/- A deletion inside a trace opens it into the cyclically remaining word. -/
namespace Verify

theorem sign_rot (p q : Bool) :
    (p != (p && q)) = ((!(p != !q)) && p) := by cases p <;> cases q <;> rfl

theorem tail_eq (p : W) (x : Bool) : word (p ++ [x]) = word p * X x := by
  rw [word_append, word, word, mul_one]

theorem parity_tail (p : W) (x : Bool) : parity (p ++ [x]) = !parity p := by
  rw [parity_append]
  cases parity p <;> rfl

theorem signed_cycle (p u : W) (i k : Idx) :
    (∑ j, word p j k * word u i j) =
       sig (parity p && parity u) (word (u ++ p) i k) := by
  rw [word_append, Matrix.mul_apply, sig_sum]
  exact Finset.sum_congr rfl fun j _ => word_comm p u j k i j

def rotations (b : Bool) (t : W) :=
  parts b (fun p q => sig ((!parity t) && parity p) (word (q ++ p))) [] t

theorem pendTr_parts (b : Bool) (k i : Idx) (a u : W) :
    sig (parity a) (pendTr (b,k,i) (word a) (word u)) =
      (parts b (fun p q => sig ((!parity (a++u)) && parity p) (word (q ++ p))) a u) i k +
        sig (parity (a++u)) (tr (a++u) * del (b,k,i)) := by
  induction u generalizing a with
  | nil =>
    rw [parts, Matrix.zero_apply, zero_add, List.append_nil, show word [] = 1 from rfl, pendTr_end]
    rfl
  | cons x u ih =>
    have h := ih (a ++ [x])
    rw [parity_tail, sig_neg, tail_eq, List.append_assoc, List.singleton_append] at h
    rw [show word (x::u) = X x * word u from rfl, pendTr_mul, sig_sub, sub_eq_add_neg, h, parts, Matrix.add_apply, add_assoc]
    congr 1
    by_cases hx : x = b
    · subst x
      rw [if_pos rfl, if_pos rfl, signed_cycle, ← sig_xor, sig_apply, parity_append,
        parity, sign_rot]
    · simp [hx, sig]

theorem del_tr (b : Bool) (k i : Idx) (t : W) :
    del (b,k,i) * tr t = rotations b t i k + sig (parity t) (tr t * del (b,k,i)) := by
  have h := pendTr_parts b k i [] t
  rw [show word [] = 1 from rfl, pendTr_one, parity, sig_ff, List.nil_append] at h
  exact h

theorem trs_word (s : TS) (v : W) (i j : Idx) :
    trs s * word v i j = sig (tp s && parity v) (word v i j * trs s) := by
  induction s with
  | nil => simp [trs, tp, sig]
  | cons t s ih =>
    rw [trs, tp, mul_assoc, ih, sig_R, ← mul_assoc, tr_word, sig_L, mul_assoc]
    cases parity t <;> cases tp s <;> cases parity v <;> simp [sig]

theorem diagram_comm (w : W) (s : TS) (v : W) (i j k l : Idx) :
    diagram w s i j * word v k l =
      sig ((parity w != tp s) && parity v) (word v k l * diagram w s i j) := by
  rw [diagram, sc_right, mul_assoc, trs_word, sig_R, ← mul_assoc, word_comm, sig_L, mul_assoc]
  cases parity w <;> cases tp s <;> cases parity v <;> simp [sig]

theorem rot_comm (b : Bool) (w : W) (s : TS) (t : W) (i j k l : Idx) :
    diagram w s i j * rotations b t k l =
      sig ((parity w != tp s) && !parity t) (rotations b t k l * diagram w s i j) := by
  let P := diagram w s i j
  let q := (parity w != tp s) && !parity t
  let f : W → W → M := fun p v => sig ((!parity t) && parity p) (word (v ++ p))
  change (fun m : M => P * m k l) (parts b f [] t) =
    (fun m : M => sig q (m k l * P)) (parts b f [] t)
  refine (parts_map b f [] t (fun m : M => P * m k l) (by simp) (by simp [mul_add])).trans ?_
  refine Eq.trans ?_ (parts_map b f [] t (fun m : M => sig q (m k l * P))
    (by cases q <;> simp [sig]) (by simp [add_mul, sig_add])).symm
  apply parts_congr
  intro p v hv
  rw [List.nil_append] at hv
  have hpar : parity (v ++ p) = !parity t := by
    rw [hv, parity_append, parity_append, parity]
    cases parity v <;> cases parity p <;> rfl
  dsimp only [f, q, P]
  rw [sig_apply, sig_R, sig_L, diagram_comm, hpar]
  cases (!parity t && parity p) <;> cases ((parity w != tp s) && !parity t) <;> simp [sig]

end Verify

/- Combining the open-word and trace contributions. A deletion in the
open word closes its prefix into a new trace. -/
namespace Verify

theorem diagram_tail (w : W) (s : TS) (u : W) :
    diagram w (s ++ [u]) = diagram w s * sc (tr u) := by
  simp only [diagram, trs_append, trs, mul_one, map_mul, mul_assoc]

theorem diagram_append (w : W) (s t : TS) :
    diagram w (s ++ t) = diagram w s * sc (trs t) := by
  simp only [diagram, trs_append, map_mul, mul_assoc]

theorem pending_scalar (b : Bool) (w : W) (s : TS) (t : W) :
    sig (parity w != tp s) (pending b (diagram w s) * sc (tr t)) =
      sig ((parity w != tp s) && parity t) (rotations b t * diagram w s) +
        sig ((parity w != tp s) != parity t) (pending b (diagram w (s ++ [t]))) := by
  funext i j
  rw [sig_apply, sc_right, Matrix.add_apply, sig_apply, sig_apply, diagram_tail, Matrix.mul_apply]
  simp only [pending, Finset.sum_mul, mul_assoc, del_tr, mul_add, Finset.sum_add_distrib,
    sig_add, sig_sum, sc_right, rot_comm, sig_R]
  congr 1
  · apply Finset.sum_congr rfl
    intro k _
    cases (parity w != tp s) <;> cases parity t <;> simp [sig]
  · apply Finset.sum_congr rfl
    intro k _
    simp only [sig_xor]

def openPart (b : Bool) (w : W) (ts : TS) :=
  parts b (fun a v => sig (parity a) (sc (tr a) * word v * sc (trs ts))) [] w

theorem pending_parts (b : Bool) (a u : W) (s : TS) :
    sig (parity a) (pending b (word a) * word u * sc (trs s)) =
      parts b (fun p q => sig (parity p) (sc (tr p) * word q * sc (trs s))) a u +
        sig (parity (a++u)) (pending b (word (a++u)) * sc (trs s)) := by
  induction u generalizing a with
  | nil => simp [word, parts]
  | cons x u ih =>
    have h := ih (a ++ [x])
    rw [parity_tail, sig_neg, tail_eq, List.append_assoc, List.singleton_append] at h
    rw [show word (x::u) = X x * word u from rfl, ← mul_assoc, pending_mul, sub_mul, sub_mul, sig_sub, sub_eq_add_neg,
      h, parts, add_assoc]
    congr 1
    by_cases hx : x = b
    · subst x
      rw [if_pos rfl, if_pos rfl]
      rfl
    · simp [hx, sig]

theorem D_diagram (b : Bool) (w : W) (s : TS) :
    D b * diagram w s =
      openPart b w s + sig (parity w) (pending b (word w) * sc (trs s)) := by
  have h := pending_parts b [] w s
  rw [parity, sig_ff, show word [] = 1 from rfl, pending_one, List.nil_append, mul_assoc] at h
  exact h

theorem sc_word (t w : W) : sc (tr t) * word w =
    sig (parity t && parity w) (word w * sc (tr t)) := by
  funext i j
  rw [sc_left, sig_apply, sc_right, tr_word]

theorem open_rotate (t v : W) (ts : TS) :
    sc (tr t) * word v * sc (trs ts) =
      sig (parity t && parity v) (diagram v (t::ts)) := by
  rw [sc_word, sig_L, diagram, trs, map_mul, mul_assoc]

theorem open_empty (w : W) (s : TS) :
    sc (tr []) * word w * sc (trs s) = (4 : ℤ) • diagram w s := by
  have ht : tr [] = (4 : ℤ) • (1 : R) := by
    rw [tr, word, Matrix.trace_one]
    simp [Idx, zsmul_eq_mul]
  rw [ht, map_zsmul, map_one, diagram, zsmul_eq_mul, zsmul_eq_mul, mul_one, mul_assoc]

end Verify

/- Inserting a trace among other traces. Equal odd traces have square zero. -/
namespace Verify
open NF

theorem nb_false {x y : ℕ} (h : x ≠ y) : Nat.beq x y = false := by
  cases he : Nat.beq x y
  · rfl
  · exact (h (by simpa [Nat.beq_eq] using he)).elim

theorem bound (w : W) (s : TS) (h : w.length + wt s ≤ 12) : bounded w s :=
  ⟨h, (wt_ge s).trans (by omega)⟩

def front : TS → ℕ → ℕ
| [], k => k
| t::ts, k => put (enc t) (front ts k)

theorem front_te (p s : TS) : front p (te s) = te (p ++ s) := by
  induction p with
  | nil => rfl
  | cons a p ih => simp only [front, ih, List.cons_append, te]

theorem front_more (p : TS) (t : W) :
    (fun k => front p (put (enc t) k)) = front (p ++ [t]) := by
  funext k
  induction p with
  | nil => rfl
  | cons a p ih => simp only [front, List.cons_append, ih]

theorem tag_inj (t u : W) (ht : t.length ≤ 12) (hu : u.length ≤ 12)
    (h : tag (enc t) = tag (enc u)) : t = u := by
  have e : put (enc t) 0 = put (enc u) 0 := by simp only [put, h, shl, zero_mul, nadd, add_zero]
  have z := congrArg hd e
  rw [hd_put _ _ ht, hd_put _ _ hu] at z
  exact enc_inj z

theorem diag_swap (w : W) (p : TS) (t u : W) (s : TS) :
    diagram w (p ++ t::u::s) =
      sig (parity t && parity u) (diagram w (p ++ u::t::s)) := by
  rw [diagram_append, diagram_append w p]
  simp only [trs, ← mul_assoc (tr t) (tr u), ← mul_assoc (tr u) (tr t)]
  rw [tr_comm t u, sig_L]
  cases (parity t && parity u) <;> simp [sig]

theorem diag_repeat (w : W) (p : TS) (t : W) (s : TS) (h : parity t = true) :
    diagram w (p ++ t::t::s) = 0 := by
  rw [diagram_append, trs, trs, ← mul_assoc, tr_square t h, zero_mul, map_zero, mul_zero]

theorem total_single (r : ℕ → G) (h : M →+ G) (hr : agrees r h) (w : W) (s : TS)
    (hw : w.length + wt s ≤ 12) (c : ℤ) :
    total r [(put (enc w) (te s),c)] = c • h (diagram w s) := by
  change total r [(key w s,c)] = _
  rw [total, total, add_zero, hr _ _ (bound w s hw)]

theorem total_ins (r : ℕ → G) (h : M →+ G) (hr : agrees r h)
    (w t : W) (p s : TS) (n : ℕ) (c : ℤ)
    (hw : w.length + wt (p ++ t::s) ≤ 12) :
    total r (ins (fun k z => [(put (enc w) (front p k),z)]) (enc t) (parity t) n (te s) c) =
      c • h (diagram w (p ++ t::s)) := by
  induction n generalizing p s c with
  | zero =>
    rw [ins, ← show te (t::s) = put (enc t) (te s) from rfl, front_te]
    exact total_single r h hr _ _ hw c
  | succ n ih =>
    have ht : t.length ≤ 12 := by rw [wt_append, wt] at hw; omega
    cases s with
    | nil =>
      have he : (parity t && Nat.beq (tag (enc t)) (tag (hd 0))) = false := by
        by_cases hz : t = []
        · subst t; rfl
        · have hne : tag (enc t) ≠ tag (hd 0) := fun e => hz (tag_inj t [] ht (by simp) e)
          rw [nb_false hne, Bool.and_false]
      rw [ins, show te [] = 0 from rfl, show Nat.beq 0 0 = true from rfl, Bool.true_or,
        cond_true, he, cond_false]
      change total r [(put (enc w) (front p (te [t])),c)] = _
      rw [front_te]
      exact total_single r h hr _ _ hw c
    | cons u s =>
      have hu : u.length ≤ 12 := by rw [wt_append, wt, wt] at hw; omega
      have hn : Nat.beq (te (u::s)) 0 = false := by
        exact nb_false (te_ne u s)
      have hd' : hd (te (u::s)) = enc u := hd_put _ _ hu
      have tl' : tl (te (u::s)) = te s := tl_put _ _ hu
      rw [ins, hd', hn, Bool.false_or]
      cases Nat.ble (tag (enc t)) (tag (enc u))
      · rw [cond_false, tl', enc_odd]
        simp only [show ∀ k, front p (put (enc u) k) = front (p ++ [u]) k from congrFun (front_more p u)]
        rw [ih (p ++ [u]) s _ (by
            simp only [wt_append, wt] at hw ⊢; omega), List.append_assoc, List.singleton_append,
            diag_swap w p t u, map_sig, sg_smul]
      · rw [cond_true]
        cases he : (parity t && Nat.beq (tag (enc t)) (tag (enc u)))
        · rw [cond_false]
          change total r [(put (enc w) (front p (te (t::u::s))),c)] = _
          rw [front_te]
          exact total_single r h hr _ _ hw c
        · have he' := Bool.and_eq_true _ _ |>.mp he
          have e := tag_inj t u ht hu (by simpa [Nat.beq_eq] using he'.2)
          subst u
          rw [cond_true, total, diag_repeat w p t s he'.1, map_zero, smul_zero]

end Verify

/- Rotation is sound for every choice made by the table. A sign-reversing
rotation fixing the word forces its trace to vanish. -/
namespace Verify
open NF

theorem rotate_valid (t : W) (ht : t ≠ []) :
    ∃ v : W, v.length = t.length ∧
      cat (hi (enc t) (rotate (enc t))) (lo (enc t) (rotate (enc t))) = enc v ∧
      tr t = sig ((!parity t) && Nat.beq (Nat.mod (rotate (enc t)) 2) 1) (tr v) := by
  let j := rotate (enc t)
  have hj : j < t.length := Nat.mod_lt _ (List.length_pos_of_ne_nil ht)
  let a := t.take j
  let b := t.drop j
  have hab : a ++ b = t := List.take_append_drop _ _
  have ha : a.length = j := by simp [a, min_eq_left hj.le]
  have he : hi (enc t) j = enc b := by
    simpa only [hab, ha] using hi_enc a b
  have hl : lo (enc t) j = enc a := by
    simpa only [hab, ha] using lo_enc a b
  have hp : parity a = Nat.beq (Nat.mod j 2) 1 := by
    rw [← enc_odd a, ← ha]
    rfl
  refine ⟨b ++ a, ?_, ?_, ?_⟩
  · have h := congrArg List.length hab
    rw [List.length_append] at h ⊢
    omega
  · change cat (hi (enc t) j) (lo (enc t) j) = _
    rw [he, hl, enc_cat]
  · change tr t = sig ((!parity t) && Nat.beq (Nat.mod j 2) 1) _
    rw [← hp, ← hab, tr_cyc a b, parity_append]
    cases parity a <;> cases parity b <;> rfl

theorem parity_of_length {t u : W} (h : t.length = u.length) : parity t = parity u := by
  rw [← enc_odd, ← enc_odd u]
  simp only [oddU, enc, h]

theorem tr_sig (t v : W) (b : Bool) (h : tr t = sig b (tr v)) (w : W) (s : TS) :
    diagram w (t::s) = sig b (diagram w (v::s)) := by
  simp only [diagram, trs, h]
  cases b <;> simp [sig]

theorem total_newT (r : ℕ → G) (h : M →+ G) (hr : agrees r h)
    (w t : W) (s : TS) (c : ℤ) (hw : w.length + t.length + wt s ≤ 12) :
    total r (newT (enc w) (te s) c (enc t)) =
      c • h (sc (tr t) * word w * sc (trs s)) := by
  by_cases ht : t = []
  · subst t
    rw [newT, show Nat.beq (enc []).1 0 = true from rfl, cond_true,
      total_single r h hr w s (by simpa using hw) (4*c), open_empty, map_zsmul,
      mul_comm (4 : ℤ) c, mul_smul]
  have hp := List.length_pos_of_ne_nil ht
  have hn : Nat.beq (enc t).1 0 = false := by
    exact nb_false (by exact Nat.ne_of_gt hp)
  obtain ⟨v,hv,hrot,htr⟩ := rotate_valid t ht
  let neg := (!parity t) && Nat.beq (Nat.mod (rotate (enc t)) 2) 1
  have hn' : tr t = sig neg (tr v) := htr
  rw [newT, hn, cond_false, open_rotate]
  simp only [hrot, enc_odd]
  cases he : (neg && Nat.beq (enc v).2 (enc t).2)
  · have hx := total_ins r h hr w v [] s 12 (sg (neg != (parity t && parity w)) c)
      (by simp only [List.nil_append, wt]; omega)
    rw [List.nil_append] at hx
    rw [parity_of_length hv] at hx
    rw [cond_false]
    change total r (ins (fun k z => [(put (enc w) (front [] k),z)]) (enc v) (parity t)
      12 (te s) (sg (neg != (parity t && parity w)) c)) = _
    rw [hx, sg_smul, tr_sig t v neg hn', map_sig, map_sig, sig_xor]
    cases neg <;> cases (parity t && parity w) <;> simp [sig]
  · have hd := (Bool.and_eq_true _ _).mp he
    have et : enc v = enc t := Prod.ext hv (by simpa [Nat.beq_eq] using hd.2)
    have ev := enc_inj et
    rw [ev, hd.1, sig_tt] at hn'
    have hz : diagram w (t::s) = 0 := by simp [diagram, trs, self_neg_R _ hn']
    rw [cond_true, total, hz]
    cases (parity t && parity w) <;> simp [sig]

theorem total_dw (r : ℕ → G) (h : M →+ G) (hr : agrees r h)
    (b : Bool) (w : W) (s : TS) (c : ℤ) (hw : bounded w s) :
    total r (dw b.toNat (enc w) (te s) c) = c • h (openPart b w s) := by
  rw [dw, total_cuts, openPart]
  refine Eq.trans ?_ (parts_map b _ [] w (fun x => c • h x)
    (by simp) (by simp [smul_add])).symm
  apply parts_congr
  intro p q eq
  rw [List.nil_append] at eq
  have hb := hw.1
  rw [eq, List.length_append, List.length_cons] at hb
  rw [enc_odd, total_newT r h hr q p s _ (by omega), sg_smul, map_sig]

end Verify

/- The coded derivative agrees with contraction on the matrix sequences. -/
namespace Verify
open NF

theorem total_dt (r : ℕ → G) (h : M →+ G) (hr : agrees r h)
    (b : Bool) (w t : W) (s : TS) (c : ℤ) (hw : w.length + t.length + wt s ≤ 12) :
    total r (dt b.toNat (enc w) (te s) c (enc t)) = c • h (rotations b t * diagram w s) := by
  rw [dt, total_cuts, rotations]
  refine Eq.trans ?_ (parts_map b _ [] t (fun x => c • h (x * diagram w s))
    (by simp) (by simp [add_mul, smul_add])).symm
  apply parts_congr
  intro p q eq
  have ha := hw
  rw [List.nil_append] at eq
  rw [eq, List.length_append, List.length_cons] at ha
  rw [enc_cat p w, enc_cat, enc_odd, enc_odd, total_single r h hr _ _ (by
    simp only [List.length_append]; omega), sg_smul, sig_L, map_sig]
  simp only [diagram, word_append, mul_assoc]

theorem tp_more (w : W) (p : TS) (t : W) :
    ((parity w != tp p) != parity t) = (parity w != tp (p ++ [t])) := by
  rw [tp_append, tp, tp]
  cases parity w <;> cases tp p <;> cases parity t <;> rfl

theorem pending_cons (b : Bool) (w : W) (p : TS) (t : W) (s : TS) :
    sig (parity w != tp p) (pending b (diagram w p) * sc (trs (t::s))) =
      sig ((parity w != tp p) && parity t) (rotations b t * diagram w (p ++ s)) +
        sig (parity w != tp (p ++ [t])) (pending b (diagram w (p ++ [t])) * sc (trs s)) := by
  rw [trs, map_mul, ← mul_assoc, ← sig_L, pending_scalar, add_mul, sig_L, sig_L,
    mul_assoc, diagram_append w p s, tp_more]

theorem total_ds (r : ℕ → G) (h : M →+ G) (hr : agrees r h)
    (b : Bool) (hk : ∀ P, h (pending b P) = 0) (w : W) (p s : TS)
    (n : ℕ) (c : ℤ) (hw : w.length + wt (p ++ s) ≤ 12) (hn : s.length ≤ n) :
    total r (ds b.toNat (enc w) c n (parity w != tp p) (front p) (te s)) =
      c • h (sig (parity w != tp p) (pending b (diagram w p) * sc (trs s))) := by
  induction s generalizing n p with
  | nil =>
    have hz : ∀ n' q f, ds b.toNat (enc w) c n' q f 0 = [] := by
      intro n' q f
      cases n' <;> rfl
    rw [te, hz, total, trs, map_one, mul_one, map_sig, hk]
    cases (parity w != tp p) <;> simp [sig]
  | cons t s ih =>
    cases n with
    | zero => simp at hn
    | succ n =>
      simp only [wt_append, wt] at hw
      have ht : t.length ≤ 12 := by omega
      have hh : hd (te (t::s)) = enc t := hd_put _ _ ht
      have hl : tl (te (t::s)) = te s := tl_put _ _ ht
      rw [ds, nb_false (te_ne t s), cond_false, hh, hl, total_mx, front_te, front_more,
        enc_odd, tp_more, total_dt r h hr b w t (p++s) _ (by rw [wt_append]; omega),
        ih (p++[t]) n (by simp only [wt_append, wt]; omega) (by simpa using hn),
        pending_cons, map_add, smul_add, sg_smul, map_sig, map_sig]

theorem der_correct (r : ℕ → G) (H : G →+ G) (hr : agrees r (H.comp applyM))
    (b : Bool) (w : W) (s : TS) (hw : bounded w s) :
    total r (der b.toNat (key w s) 1) =
      H (contract b (applyM (diagram w s))) := by
  let h := H.comp applyM
  have hk : ∀ P, h (pending b P) = 0 := fun P => by
    simp [h, pending_end]
  have hd := total_ds r h hr b hk w [] s 12 1 (by simpa using hw.1) hw.2
  have hw' : w.length ≤ 12 := by have := hw.1; omega
  have hp : (parity w != tp []) = parity w := by cases parity w <;> rfl
  have hw0 : diagram w [] = word w := by simp [diagram, trs]
  rw [hp, hw0, one_smul] at hd
  rw [der, key, hd_put _ _ hw', tl_put _ _ hw', total_mx, total_dw r h hr b w s 1 hw,
    one_smul, contract_applyM, D_diagram]
  change h (openPart b w s) + total r (ds b.toNat (enc w) 1 12 (oddU (enc w))
    (front []) (te s)) = h _
  rw [enc_odd, hd, map_add]

theorem cert_step (b : Bool) {l : Pairs} {F : G} (hl : cert l F) :
    cert (step b.toNat l) (contract b F) := by
  intro H r hr
  rw [step, total_steps, finish, total, add_zero]
  apply hl (H.comp (contract b))
  intro w s hw
  exact der_correct r H hr b w s hw

end Verify

/- Build the ordinary word sum, its trace times the identity, and their
combination four times the sum minus the trace times the identity. -/
namespace Verify
open NF

def rawW : ℕ → ℕ → W
| 0,_ => []
| n+1,k => (Nat.beq (Nat.mod k 2) 1)::rawW n (Nat.div k 2)

theorem raw_len (n k : ℕ) : (rawW n k).length = n := by
  induction n generalizing k with
  | zero => rfl
  | succ n ih => simp [rawW, ih]

def flipW (w : W) : W := w.map Bool.not

def twins (k : ℕ) : M := word (rawW 12 k) + word (flipW (rawW 12 k))
def combo : Pairs → M
| [] => 0
| (k,c)::xs => c • twins k + combo xs

def traceSc : M →+ M where
  toFun m := sc (Matrix.trace m)
  map_zero' := by simp
  map_add' a b := by simp

def selectM (q : Bool) : M →+ M := if q then traceSc else AddMonoidHom.id M

def atom (q : Bool) (w : W) (c : ℤ) : Pairs :=
  cond q (newT (enc []) 0 c (enc w)) [(key w [],c)]

def both (q : Bool) (k : ℕ) (c : ℤ) : Pairs :=
  let w := rawW 12 k
  mx (atom q w c) (atom q (flipW w) c)

def build (q : Bool) : Pairs → List (Option Pairs) → Pairs
| [], a => finish a
| (k,c)::xs, a => build q xs (accum (both q k c) a)

def initial (q : Bool) (l : Pairs) := build q l []

theorem total_atom (q : Bool) (r : ℕ → G) (h : M →+ G) (hr : agrees r h)
    (w : W) (hw : w.length = 12) (c : ℤ) :
    total r (atom q w c) = c • h (selectM q (word w)) := by
  cases q
  · rw [atom, cond_false, total, total, add_zero, hr w [] (by simp [bounded,hw,wt])]
    change c • h (diagram w []) = c • h (word w)
    simp [diagram, trs]
  · rw [atom, cond_true]
    change total r (newT (enc []) (te []) c (enc w)) = c • h (sc (tr w))
    rw [total_newT r h hr [] w [] c (by simp [hw,wt])]
    simp [word, trs]

theorem total_both (q : Bool) (r : ℕ → G) (h : M →+ G) (hr : agrees r h)
    (k : ℕ) (c : ℤ) :
    total r (both q k c) = c • h (selectM q (twins k)) := by
  rw [both, total_mx, total_atom q r h hr _ (raw_len 12 k),
    total_atom q r h hr _ (by simp [flipW,raw_len]), twins, map_add, map_add, smul_add]

theorem total_build (q : Bool) (r : ℕ → G) (h : M →+ G) (hr : agrees r h)
    (l : Pairs) (a : List (Option Pairs)) :
    total r (build q l a) = h (selectM q (combo l)) + total r (finish a) := by
  induction l generalizing a with
  | nil => simp [build, combo]
  | cons e l ih =>
    obtain ⟨k,c⟩ := e
    rw [build, ih, total_accum, total_both q r h hr, combo, map_add, map_zsmul, map_add, map_zsmul]
    abel

theorem initial_cert (q : Bool) (l : Pairs) :
    cert (initial q l) (applyM (selectM q (combo l))) := by
  intro H r hr
  rw [initial, total_build q r _ hr, finish, total, add_zero]
  rfl

def project (m : M) := (4 : ℤ) • m - traceSc m

theorem project_cert {l t : Pairs} {m : M} (ha : cert l (applyM m))
    (ht : cert t (applyM (traceSc m))) :
    cert (mx (scaleP 4 l) (scaleP (-1) t)) (applyM (project m)) := by
  have h := cert_mx (cert_scale 4 ha) (cert_scale (-1) ht)
  rw [project, map_sub, map_zsmul, sub_eq_add_neg]
  simpa only [neg_one_smul] using h

end Verify

/- Each checked transition replaces a contraction by its certified list.
The two branches of each node cover the two possible colors. -/
namespace Verify
open NF

def annihilated : ℕ → G → Prop
| 0, F => F = 0
| n+1, F => ∀ b : Bool, annihilated n (contract b F)

def closed (n : ℕ) (s : Pairs) := ∀ F, cert s F → annihilated n F

def transition (b : Bool) (l s : Pairs) :=
  ∀ r, total r (step b.toNat l) = total r s

theorem trans_eq {b : Bool} {l s : Pairs} (h : same (step b.toNat l) s = true) :
    transition b l s := by
  intro r
  rw [same_eq _ _ h]

theorem total_step (b : ℕ) (r : ℕ → G) (l : Pairs) :
    total r (step b l) = total (fun k => total r (der b k 1)) l := by
  rw [step, total_steps, finish, total, add_zero]

theorem trans_split {b : Bool} {l s t : Pairs} (n : ℕ)
    (h : transition b (l.take n) s) (g : transition b (l.drop n) t) :
    transition b l (mx s t) := by
  intro r
  rw [total_mx, ← h r, ← g r, total_step, total_step, total_step, ← total_append,
    List.take_append_drop]

theorem trans_cert {b : Bool} {s t : Pairs} {F : G} (h : transition b s t) (g : cert s F) :
    cert t (contract b F) := by
  intro H r hr
  rw [← h r]
  exact cert_step b g H r hr

theorem closed_node {n : ℕ} {s l r : Pairs}
    (h : transition false s l) (g : transition true s r)
    (hl : closed n l) (hr : closed n r) : closed (n+1) s := by
  intro F hc
  rw [annihilated]
  intro b
  cases b
  · exact hl _ (trans_cert h hc)
  · exact hr _ (trans_cert g hc)

theorem annihilated_zero (n : ℕ) : annihilated n 0 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [annihilated]
    intro b
    rw [map_zero]
    exact ih

theorem closed_nil (n : ℕ) : closed n [] := by
  intro F h
  rw [cert_unique h cert_zero]
  exact annihilated_zero n

theorem trans_nonzero {b : Bool} {s t : Pairs} (h : transition b s t)
    (g : ¬ cert t 0) : ¬ cert s 0 := by
  intro hc
  have e := trans_cert h hc
  rw [map_zero] at e
  exact g e

theorem scalar_leaf (c : ℤ) (hc : c ≠ 0) : ¬ cert [(1,c)] 0 := by
  have h : cert [(1,c)] (c • applyM (diagram [] [])) := by
    intro H r hr
    rw [map_zsmul]
    exact total_single r (H.comp applyM) hr [] [] (by decide) c
  intro g
  have eq := cert_unique h g
  have he := congrArg (fun F : G => F [] 0 0) eq
  rw [diagram, word, trs, map_one, one_mul] at he
  change c • (((1 : M) 0 0) vacuum []) = (0 : ℤ) at he
  rw [Matrix.one_apply, if_pos rfl] at he
  change c • (1 : ℤ) = 0 at he
  simp [hc] at he

end Verify

/- Interchanging the two colors preserves the candidate, so it suffices
to check the subtree beginning with the first color. -/
namespace Verify
open NF

def entry (i j : Idx) : G →+ Space where
  toFun F l := F l i j
  map_zero' := rfl
  map_add' _ _ := rfl

theorem entry_apply (m : M) (i j : Idx) :
    entry i j (applyM m) = m i j vacuum := rfl

theorem entry_X (m : M) (b : Bool) (i j : Idx) :
    entry i j (applyM (X b * m)) = ∑ k, gen (b,i,k) (entry k j (applyM m)) := by
  funext l
  rw [entry_apply, Matrix.mul_apply, sum_R, Finset.sum_apply]
  rfl

theorem entry_contract (b : Bool) (F : G) (i j : Idx) :
    entry i j (contract b F) = ∑ k, del (b,k,i) (entry k j F) := by
  funext l
  rw [Finset.sum_apply]
  rfl

theorem entry_traceSc (m : M) (i j : Idx) :
    entry i j (applyM (traceSc m)) =
      if i = j then ∑ k, entry k k (applyM m) else 0 := by
  rw [entry_apply]
  change sc m.trace i j vacuum = _
  rw [sc, Matrix.scalar_apply, Matrix.diagonal_apply]
  split
  · funext l
    change (∑ k, m k k) vacuum l = _
    rw [sum_R, Finset.sum_apply]
    rfl
  · rfl

def swapL (e : Lab) : Lab := (!e.1,e.2)

def twist : G →+ G where
  toFun F l := F (l.map swapL)
  map_zero' := rfl
  map_add' _ _ := rfl

def revS : Space →+ Space where
  toFun s l := s (l.map swapL)
  map_zero' := rfl
  map_add' _ _ := rfl

theorem entry_twist (F : G) (i j : Idx) : entry i j (twist F) = revS (entry i j F) := rfl

theorem swap_swap (l : LS) : (l.map swapL).map swapL = l := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    have h : swapL (swapL a) = a := by simp [swapL]
    rw [List.map_cons, List.map_cons, ih, h]

theorem twist_twice (F : G) : twist (twist F) = F := by
  funext l
  change F ((l.map swapL).map swapL) = _
  rw [swap_swap]

theorem rev_gen (e : Lab) (s : Space) : revS (gen e s) = gen (swapL e) (revS s) := by
  funext l
  induction l generalizing s with
  | nil => rfl
  | cons a l ih =>
    have he : e = swapL a ↔ swapL e = a := by
      constructor
      · intro h; rw [h]; simp [swapL]
      · intro h; rw [← h]; simp [swapL]
    change gen e s ((a::l).map swapL) = _
    rw [List.map_cons, gen_cons, gen_cons (swapL e), if_congr he rfl rfl]
    have h' : gen e (del (swapL a) s) (l.map swapL) = gen (swapL e) (del a (revS s)) l :=
      ih (del (swapL a) s)
    rw [h']
    rfl

theorem entry_ext {F P : G} (h : ∀ i j, entry i j F = entry i j P) : F = P :=
  funext fun l => Matrix.ext fun i j => congrFun (h i j) l

theorem twist_word (w : W) :
    twist (applyM (word w)) = applyM (word (flipW w)) := by
  induction w with
  | nil =>
    apply entry_ext
    intro i j
    rw [entry_twist, entry_apply, entry_apply]
    change revS ((1 : M) i j vacuum) = (1 : M) i j vacuum
    rw [Matrix.one_apply]
    split
    · funext l
      change vacuum (l.map swapL) = vacuum l
      simp [vacuum]
    · exact map_zero revS
  | cons a w ih =>
    apply entry_ext
    intro i j
    have h : flipW (a::w) = (!a)::flipW w := rfl
    rw [h, word, word, entry_twist, entry_X, entry_X, map_sum]
    apply Finset.sum_congr rfl
    intro k _
    rw [rev_gen, ← entry_twist, ih]
    rfl

theorem twist_twins (k : ℕ) : twist (applyM (twins k)) = applyM (twins k) := by
  unfold twins
  rw [map_add, map_add, ← twist_word, twist_twice, add_comm]

theorem twist_combo (l : Pairs) : twist (applyM (combo l)) = applyM (combo l) := by
  induction l with
  | nil => simp [combo]
  | cons e s ih =>
    obtain ⟨k,c⟩ := e
    rw [combo, map_add, map_zsmul, map_add, map_zsmul, twist_twins, ih]

theorem twist_proj (l : Pairs) :
    twist (applyM (project (combo l))) = applyM (project (combo l)) := by
  have h : twist (applyM (traceSc (combo l))) = applyM (traceSc (combo l)) := by
    apply entry_ext
    intro i j
    rw [entry_twist, entry_traceSc]
    split
    · rw [map_sum]
      apply Finset.sum_congr rfl
      intro k _
      rw [← entry_twist, twist_combo]
    · rw [map_zero]
  rw [project, map_sub, map_zsmul, map_sub, map_zsmul, twist_combo, h]

theorem contract_twist (b : Bool) (F : G) :
    contract b (twist F) = twist (contract (!b) F) := by
  funext l i j
  rfl

theorem annihilated_twist (n : ℕ) (F : G) (h : annihilated n F) : annihilated n (twist F) := by
  induction n generalizing F with
  | zero =>
    rw [annihilated] at *
    rw [h, map_zero]
  | succ n ih =>
    rw [annihilated] at *
    intro b
    rw [contract_twist]
    exact ih _ (h (!b))

theorem complete_half (l : Pairs) (n : ℕ)
    (h : annihilated n (contract false (applyM (project (combo l))))) :
    annihilated (n+1) (applyM (project (combo l))) := by
  rw [annihilated]
  intro b
  cases b
  · exact h
  · rw [← twist_proj l, contract_twist]
    exact annihilated_twist n _ h

end Verify

/- All the constructed matrix sequences alternate in the input labels. -/
namespace Verify
open NF

def Alt (s : Space) : Prop := ∀ (p : LS) (x y : Lab) (l : LS),
  s (p ++ x::y::l) = -s (p ++ y::x::l)

def AltM (F : G) : Prop := ∀ i j, Alt (entry i j F)

theorem Alt.add {s t : Space} (h : Alt s) (g : Alt t) : Alt (s+t) := by
  intro p x y l
  rw [Pi.add_apply, Pi.add_apply, h, g]
  abel

theorem Alt.sub {s t : Space} (h : Alt s) (g : Alt t) : Alt (s-t) := by
  intro p x y l
  rw [Pi.sub_apply, Pi.sub_apply, h, g]
  abel

theorem Alt.scale {s : Space} (h : Alt s) (c : ℤ) : Alt (c • s) := by
  intro p x y l
  rw [Pi.smul_apply, Pi.smul_apply, h, smul_neg]

theorem alt_zero : Alt 0 := by
  intro p x y l
  simp

theorem alt_sum {s : Idx → Space} (h : ∀ i, Alt (s i)) : Alt (∑ i, s i) := by
  intro p x y l
  rw [Finset.sum_apply, Finset.sum_apply, ← Finset.sum_neg_distrib]
  exact Finset.sum_congr rfl fun i _ => h i p x y l

theorem alt_vacuum : Alt vacuum := by
  intro p x y l
  simp [vacuum]

theorem Alt.delA {s : Space} (h : Alt s) (e : Lab) : Alt (del e s) :=
  fun p x y l => h (e::p) x y l

theorem Alt.del_swap {s : Space} (h : Alt s) (x y : Lab) :
    del y (del x s) = -del x (del y s) :=
  funext fun l => h [] x y l

theorem Alt.genA {s : Space} (h : Alt s) (e : Lab) : Alt (gen e s) := by
  intro p x y l
  induction p generalizing s with
  | nil =>
    simp only [List.nil_append, gen_cons]
    rw [h.del_swap x y, map_neg, Pi.neg_apply, show del x s l = s (x::l) from rfl,
      show del y s l = s (y::l) from rfl]
    abel
  | cons a p ih =>
    rw [List.cons_append, List.cons_append, gen_cons, gen_cons e a s,
      ih (h.delA a), h p x y l]
    split <;> abel

theorem AltM.contractA {F : G} (h : AltM F) (b : Bool) : AltM (contract b F) := by
  intro i j
  rw [entry_contract]
  exact alt_sum (fun k => (h k j).delA _)

theorem AltM.add {F P : G} (h : AltM F) (g : AltM P) : AltM (F+P) := by
  intro i j
  rw [map_add]
  exact (h i j).add (g i j)

theorem AltM.scale {F : G} (h : AltM F) (c : ℤ) : AltM (c • F) := by
  intro i j
  rw [map_zsmul]
  exact (h i j).scale c

theorem alt_word (w : W) : AltM (applyM (word w)) := by
  induction w with
  | nil =>
    intro i j
    rw [word, entry_apply, Matrix.one_apply]
    split
    · exact alt_vacuum
    · exact alt_zero
  | cons b w ih =>
    intro i j
    rw [word, entry_X]
    exact alt_sum (fun k => (ih k j).genA _)

theorem alt_combo (l : Pairs) : AltM (applyM (combo l)) := by
  induction l with
  | nil =>
    intro i j
    rw [combo, map_zero, map_zero]
    exact alt_zero
  | cons a s ih =>
    obtain ⟨k,c⟩ := a
    rw [combo, map_add, map_zsmul, twins, map_add]
    exact (((alt_word _).add (alt_word _)).scale c).add ih

theorem alt_project (l : Pairs) : AltM (applyM (project (combo l))) := by
  intro i j
  rw [project, map_sub, map_zsmul, map_sub, map_zsmul, entry_traceSc]
  refine ((alt_combo l i j).scale 4).sub ?_
  split
  · exact alt_sum (fun k => alt_combo l k k)
  · exact alt_zero

end Verify

/- The inner product sums over all lists of a given length. Alternating
insertion has adjoint deletion times the number of positions. -/
namespace Verify

def dot : ℕ → Space → Space → ℤ
| 0, s, t => s [] * t []
| n+1, s, t => ∑ a : Lab, dot n (del a s) (del a t)

theorem dot_symm (n : ℕ) (s t : Space) : dot n s t = dot n t s := by
  induction n generalizing s t with
  | zero => exact mul_comm _ _
  | succ n ih =>
    rw [dot, dot]
    exact Finset.sum_congr rfl fun _ _ => ih _ _

theorem dot_zero (n : ℕ) (s : Space) : dot n 0 s = 0 := by
  induction n generalizing s with
  | zero => simp [dot]
  | succ n ih => simp [dot, ih]

theorem dot_add (n : ℕ) (s u t : Space) :
    dot n (s+u) t = dot n s t + dot n u t := by
  induction n generalizing s u t with
  | zero => simp [dot, add_mul]
  | succ n ih => simp only [dot, map_add, ih, Finset.sum_add_distrib]

def dotL (n : ℕ) (t : Space) : Space →+ ℤ where
  toFun s := dot n s t
  map_zero' := dot_zero _ _
  map_add' s u := dot_add n s u t

theorem dot_sum (n : ℕ) (s : Idx → Space) (t : Space) :
    dot n (∑ i, s i) t = ∑ i, dot n (s i) t := map_sum (dotL n t) _ _

theorem dot_sum_right (n : ℕ) (s : Space) (t : Idx → Space) :
    dot n s (∑ i, t i) = ∑ i, dot n s (t i) := by
  rw [dot_symm, dot_sum]
  exact Finset.sum_congr rfl fun _ _ => dot_symm _ _ _

theorem dot_neg_r (n : ℕ) (s t : Space) : dot n s (-t) = -dot n s t := by
  rw [dot_symm, dot_symm n s t]
  exact map_neg (dotL n s) t

theorem dot_sub (n : ℕ) (s u t : Space) :
    dot n (s-u) t = dot n s t - dot n u t := map_sub (dotL n t) s u

theorem dot_gen_rec (n : ℕ) (e : Lab) (s t : Space) :
    dot (n+1) (gen e s) t = dot n s (del e t) -
      ∑ a : Lab, dot n (gen e (del a s)) (del a t) := by
  have h (a : Lab) : del a (gen e s) =
      (if e = a then s else 0) - gen e (del a s) := by
    funext l
    change gen e s (a::l) = _
    rw [gen_cons]
    split <;> rfl
  rw [dot]
  simp only [h, dot_sub, Finset.sum_sub_distrib]
  congr 1
  rw [Finset.sum_eq_single e]
  · simp
  · intro a _ hne
    rw [if_neg (Ne.symm hne), dot_zero]
  · simp

theorem dot_gen (n : ℕ) (e : Lab) (s t : Space) (ht : Alt t) :
    dot (n+1) (gen e s) t = ((n : ℤ)+1) * dot n s (del e t) := by
  induction n generalizing s t with
  | zero => rw [dot_gen_rec]; simp [dot, gen_nil]
  | succ n ih =>
    rw [dot_gen_rec]
    have he (a : Lab) : dot (n+1) (gen e (del a s)) (del a t) =
        -(((n : ℤ)+1) * dot n (del a s) (del a (del e t))) := by
      rw [ih _ _ (ht.delA a), ht.del_swap a e, dot_neg_r, mul_neg]
    have hd : dot (n+1) s (del e t) = ∑ a, dot n (del a s) (del a (del e t)) := by rw [dot]
    simp only [he, Finset.sum_neg_distrib, ← Finset.mul_sum, ← hd]
    push_cast
    ring

theorem dot_nonneg (n : ℕ) (s : Space) : 0 ≤ dot n s s := by
  induction n generalizing s with
  | zero => exact mul_self_nonneg _
  | succ n ih =>
    rw [dot]
    exact Finset.sum_nonneg fun _ _ => ih _

theorem dot_lower (l : LS) (s : Space) : s l * s l ≤ dot l.length s s := by
  induction l generalizing s with
  | nil => exact le_rfl
  | cons a l ih =>
    rw [List.length_cons, dot]
    exact (ih (del a s)).trans
      (Finset.single_le_sum (f := fun e => dot l.length (del e s) (del e s))
        (fun _ _ => dot_nonneg _ _) (Finset.mem_univ a))

end Verify

/- Matrix inner product and the norm argument. Vanishing after seven
contractions gives orthogonality to every word of length twelve.
The projection has trace zero, so it is orthogonal to itself. -/
namespace Verify
open NF

def pairing (n : ℕ) (F P : G) := ∑ i, ∑ j, dot n (entry i j F) (entry i j P)

theorem pairing_zero_right (n : ℕ) (F : G) : pairing n F 0 = 0 := by
  have h (t : Space) : dot n t 0 = 0 := (dot_symm n t 0).trans (dot_zero n t)
  simp [pairing, h]

def pairingL (n : ℕ) (P : G) : G →+ ℤ where
  toFun F := pairing n F P
  map_zero' := by simp [pairing, dot_zero]
  map_add' F H := by simp only [pairing, map_add, dot_add, Finset.sum_add_distrib]

theorem pairing_add (n : ℕ) (F H P : G) :
    pairing n (F + H) P = pairing n F P + pairing n H P := map_add (pairingL n P) F H

theorem pairing_sub (n : ℕ) (F H P : G) :
    pairing n (F - H) P = pairing n F P - pairing n H P := map_sub (pairingL n P) F H

theorem pairing_scale (n : ℕ) (c : ℤ) (F P : G) :
    pairing n (c • F) P = c • pairing n F P := map_zsmul (pairingL n P) c F

theorem sum_sw (f : Idx → Idx → Idx → ℤ) :
    (∑ i, ∑ j, ∑ k, f i j k) = ∑ k, ∑ j, ∑ i, f i j k := by
  calc
    _ = ∑ j, ∑ i, ∑ k, f i j k := Finset.sum_comm
    _ = ∑ j, ∑ k, ∑ i, f i j k := Finset.sum_congr rfl fun _ _ => Finset.sum_comm
    _ = _ := Finset.sum_comm

theorem pairing_X (n : ℕ) (m : M) (P : G) (b : Bool) (hp : AltM P) :
    pairing (n+1) (applyM (X b * m)) P =
      ((n : ℤ)+1) * pairing n (applyM m) (contract b P) := by
  simp only [pairing, entry_X, dot_sum, entry_contract, dot_sum_right, Finset.mul_sum]
  rw [sum_sw]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  apply Finset.sum_congr rfl
  intro k _
  exact dot_gen n (b,k,i) _ _ (hp k j)

theorem pairing_word (n : ℕ) (w : W) (P : G) (hp : AltM P) (h : annihilated n P)
    (hn : n ≤ w.length) : pairing w.length (applyM (word w)) P = 0 := by
  induction n generalizing w P with
  | zero =>
    rw [annihilated] at h
    rw [h, pairing_zero_right]
  | succ n ih =>
    cases w with
    | nil => simp at hn
    | cons b w =>
      rw [annihilated] at h
      rw [List.length_cons, word, pairing_X _ _ _ _ hp,
        ih w (contract b P) (hp.contractA _) (h b) (by simpa using hn), mul_zero]

theorem pairing_combo (l : Pairs) (P : G) (hp : AltM P) (h : annihilated 7 P) :
    pairing 12 (applyM (combo l)) P = 0 := by
  have hw (w : W) (he : w.length = 12) : pairing 12 (applyM (word w)) P = 0 := by
    have g := pairing_word 7 w P hp h (by omega)
    rwa [he] at g
  induction l with
  | nil => simp [combo, pairing, dot_zero]
  | cons a s ih =>
    obtain ⟨k,c⟩ := a
    rw [combo, map_add, map_zsmul, twins, map_add, pairing_add, pairing_scale, pairing_add,
      hw _ (raw_len 12 k), hw _ (by simp [flipW,raw_len]), ih, add_zero, add_zero, smul_zero]

def diagSum (F : G) := ∑ i, entry i i F

theorem diag_proj (m : M) : diagSum (applyM (project m)) = 0 := by
  simp only [diagSum, project, map_sub, map_zsmul, entry_traceSc, if_true, Finset.sum_sub_distrib,
    ← Finset.smul_sum, Finset.sum_const, Finset.card_univ, Fintype.card_fin, Idx]
  rw [show (4 : ℤ) = ↑(4 : ℕ) from rfl, natCast_zsmul, sub_self]

theorem pairing_trace (m : M) (P : G) (hn : diagSum P = 0) :
    pairing 12 (applyM (traceSc m)) P = 0 := by
  have hf : pairing 12 (applyM (traceSc m)) P = dot 12 (diagSum (applyM m)) (diagSum P) := by
    unfold pairing diagSum
    rw [dot_sum_right]
    apply Finset.sum_congr rfl
    intro i _
    simp only [entry_traceSc]
    rw [Finset.sum_eq_single i]
    · simp
    · intro j _ hne
      rw [if_neg (Ne.symm hne), dot_zero]
    · simp
  rw [hf, hn, dot_symm, dot_zero]

theorem pairing_self_eq (l : Pairs) (h : annihilated 7 (applyM (project (combo l)))) :
    pairing 12 (applyM (project (combo l))) (applyM (project (combo l))) = 0 := by
  let P := applyM (project (combo l))
  change pairing 12 (applyM (project (combo l))) P = 0
  rw [project, map_sub, map_zsmul, pairing_sub, pairing_scale, pairing_combo l P (alt_project l) h,
    pairing_trace (combo l) P (diag_proj (combo l)), smul_zero, sub_self]

theorem pairing_definite (n : ℕ) (P : G) (h : pairing n P P = 0)
    (l : LS) (hl : l.length = n) : P l = 0 := by
  funext i j
  let f := fun a b => dot n (entry a b P) (entry a b P)
  have hf (a b : Idx) : 0 ≤ f a b := dot_nonneg _ _
  have hi : (∑ k, f i k) ≤ pairing n P P :=
    Finset.single_le_sum (f := fun a => ∑ k, f a k)
      (fun a _ => Finset.sum_nonneg (fun k _ => hf a k)) (Finset.mem_univ i)
  have hj : f i j ≤ ∑ k, f i k :=
    Finset.single_le_sum (f := f i) (fun k _ => hf i k) (Finset.mem_univ j)
  have he := dot_lower l (entry i j P)
  rw [hl] at he
  have hz : P l i j * P l i j ≤ 0 := he.trans ((hj.trans hi).trans_eq h)
  change P l i j = 0
  nlinarith

end Verify

/- The vanishing norm forces scalar output on every list of matrix units. -/
namespace Verify
open NF

theorem gen_vanish (e : Lab) (l : LS) (s : Space)
    (h : ∀ v : LS, v.length + 1 = l.length → s v = 0) : gen e s l = 0 := by
  induction l generalizing s with
  | nil => rfl
  | cons x l ih =>
    rw [gen_cons, h l rfl, ih (del x s) (by
      intro v hv
      exact h (x::v) (by simp only [List.length_cons]; omega))]
    simp

theorem word_vanish (w : W) (l : LS) (hn : l.length ≠ w.length) :
    applyM (word w) l = 0 := by
  induction w generalizing l with
  | nil =>
    have hl : l ≠ [] := fun e => hn (by rw [e]; rfl)
    funext i j
    change (1 : M) i j vacuum l = 0
    rw [Matrix.one_apply]
    split
    · change vacuum l = 0
      simp [vacuum, hl]
    · rfl
  | cons b w ih =>
    funext i j
    change entry i j (applyM (X b * word w)) l = 0
    rw [entry_X, Finset.sum_apply]
    apply Finset.sum_eq_zero
    intro k _
    apply gen_vanish
    intro v hv
    change applyM (word w) v k j = 0
    rw [ih v (by simp only [List.length_cons] at hn; omega)]
    rfl

theorem combo_vanish (s : Pairs) (l : LS) (hn : l.length ≠ 12) :
    applyM (combo s) l = 0 := by
  induction s with
  | nil => simp [combo]
  | cons a s ih =>
    obtain ⟨k,c⟩ := a
    rw [combo, map_add, map_zsmul, twins, map_add, Pi.add_apply, Pi.smul_apply, Pi.add_apply,
      word_vanish _ _ (by simpa [raw_len] using hn),
      word_vanish _ _ (by simpa [flipW, raw_len] using hn), ih, add_zero, add_zero, smul_zero]

theorem proj_vanish_scalar (m : M) (l : LS) (h : applyM (project m) l = 0) :
    ∃ c : ℤ, applyM m l = c • (1 : Sq) := by
  have ha (i j : Idx) : 4 * applyM m l i j =
      if i = j then ∑ k, applyM m l k k else 0 := by
    have he : entry i j (applyM (project m)) l = 0 :=
      congrArg (fun z : Sq => z i j) h
    rw [project, map_sub, map_zsmul, map_sub, map_zsmul, entry_traceSc, Pi.sub_apply,
      Pi.smul_apply, zsmul_eq_mul, Int.cast_id] at he
    rw [sub_eq_zero] at he
    split at he
    · rename_i hj
      rw [if_pos hj]
      rw [Finset.sum_apply] at he
      exact he
    · rename_i hj
      rw [if_neg hj]
      exact he
  refine ⟨applyM m l 0 0, ?_⟩
  funext i j
  rw [Matrix.smul_apply, zsmul_eq_mul, Int.cast_id, Matrix.one_apply]
  have hh := ha i j
  have h0 := ha 0 0
  rw [if_pos rfl] at h0
  split
  · rename_i hj
    rw [if_pos hj] at hh
    rw [mul_one]
    omega
  · rename_i hj
    rw [if_neg hj] at hh
    rw [mul_zero]
    omega

theorem combo_scalar (s : Pairs)
    (h : annihilated 7 (applyM (project (combo s)))) (l : LS) :
    ∃ c : ℤ, applyM (combo s) l = c • (1 : Sq) := by
  by_cases hn : l.length = 12
  · exact proj_vanish_scalar _ _ (pairing_definite 12 _ (pairing_self_eq s h) l hn)
  · exact ⟨0, by rw [combo_vanish _ _ hn, zero_smul]⟩

end Verify

/- Extend from matrix units to arbitrary rational matrices by multilinearity.
Taking each variable equal to its indicated matrix unit recovers the
original value. -/
namespace Verify

abbrev MQ := Matrix Idx Idx ℚ
abbrev Env := Fin (Fintype.card Lab) → MQ
noncomputable def addr : Lab ≃ Fin (Fintype.card Lab) := Fintype.equivFin Lab
def rat : Sq →+* MQ := (Int.castRingHom ℚ).mapMatrix

def shift (e : Lab) (F : G) : G := fun t => F (e::t)

noncomputable def extendM (A : Env) : LS → G → MQ
| [], F => rat (F [])
| e::l, F =>
  ∑ i, ∑ j, A (addr e) i j • extendM A l (shift (e.1,i,j) F)

theorem extendM_zero (A : Env) (l : LS) : extendM A l 0 = 0 := by
  induction l with
  | nil => simp [extendM]
  | cons e l ih =>
    rw [extendM]
    have h (a : Lab) : shift a 0 = 0 := rfl
    simp [h, ih]

theorem extendM_add (A : Env) (l : LS) (F P : G) :
    extendM A l (F+P) = extendM A l F + extendM A l P := by
  induction l generalizing F P with
  | nil => simp [extendM]
  | cons e l ih =>
    have h (a : Lab) : shift a (F+P) = shift a F + shift a P := rfl
    simp only [extendM, h, ih, smul_add, Finset.sum_add_distrib]

noncomputable def extMap (A : Env) (l : LS) : G →+ MQ where
  toFun := extendM A l
  map_zero' := extendM_zero _ _
  map_add' := extendM_add _ _

theorem extendM_mul (A : Env) (l : LS) (F : G) (B : Sq) :
    extendM A l (fun t => B * F t) = rat B * extendM A l F := by
  induction l generalizing F with
  | nil => rw [extendM, extendM, map_mul]
  | cons e l ih =>
    have h (a : Lab) : shift a (fun t => B * F t) = (fun t => B * shift a F t) := rfl
    simp only [extendM, h, ih, Finset.mul_sum, mul_smul_comm]

def units (e : Lab) : Sq := Matrix.single e.2.1 e.2.2 1

theorem rat_units (e : Lab) : rat (units e) = Matrix.single e.2.1 e.2.2 1 := by
  change (Matrix.single e.2.1 e.2.2 (1 : ℤ) : Sq).map (Int.castRingHom ℚ) = _
  rw [Matrix.map_single, map_one]

noncomputable def unitInput : Env := fun i => rat (units (addr.symm i))

theorem extendM_units (l : LS) (F : G) : extendM unitInput l F = rat (F l) := by
  induction l generalizing F with
  | nil => rfl
  | cons e l ih =>
    simp only [extendM, ih, unitInput, Equiv.symm_apply_apply, rat_units, Matrix.single_apply,
      ite_smul, one_smul, zero_smul, ite_and, Finset.sum_ite_irrel]
    simp [shift]

theorem sum_units (A : MQ) (b : Bool) :
    (∑ i, ∑ j, A i j • rat (units (b,i,j))) = A := by
  funext x y
  simp only [Matrix.sum_apply, Matrix.smul_apply, rat_units, Matrix.single_apply, smul_eq_mul,
    mul_ite, mul_one, mul_zero, ite_and, Finset.sum_ite_irrel]
  simp

theorem extendM_scalar (A : Env) (l : LS) (F : G)
    (h : ∀ v, ∃ c : ℤ, F v = c • (1 : Sq)) :
    ∃ c : ℚ, extendM A l F = c • (1 : MQ) := by
  induction l generalizing F with
  | nil =>
    obtain ⟨c,hc⟩ := h []
    refine ⟨c, ?_⟩
    rw [extendM, hc, map_zsmul, map_one, Int.cast_smul_eq_zsmul]
  | cons e l ih =>
    have hh (i j : Idx) : ∃ c : ℚ, extendM A l (shift (e.1,i,j) F) = c • (1 : MQ) :=
      ih _ (fun v => h ((e.1,i,j)::v))
    choose c hc using hh
    refine ⟨∑ i, ∑ j, A (addr e) i j * c i j, ?_⟩
    simp only [extendM, hc, Finset.sum_smul, mul_smul]

theorem rat_ne_zero (a : Sq) (ha : a ≠ 0) : rat a ≠ 0 := by
  intro h
  apply ha
  funext i j
  have he := congrArg (fun u : MQ => u i j) h
  change (a i j : ℚ) = 0 at he
  change a i j = 0
  exact_mod_cast he

end Verify

/- Under multilinear extension, creation is left multiplication by each
eligible variable, summed with the alternating deletion signs. -/
namespace Verify

def create (b : Bool) (F : G) : G :=
  fun l i j => ∑ k, gen (b,i,k) (entry k j F) l

theorem create_X (b : Bool) (m : M) :
    applyM (X b * m) = create b (applyM m) := by
  funext l i j
  change entry i j (applyM (X b * m)) l = _
  rw [entry_X, Finset.sum_apply]
  rfl

theorem create_nil (b : Bool) (F : G) : create b F [] = 0 := by
  funext i j
  simp [create, gen_nil]

theorem shift_create (b : Bool) (e : Lab) (F : G) :
    shift e (create b F) =
      (if b = e.1 then (fun l => units e * F l) else 0) - create b (shift e F) := by
  obtain ⟨a,p,q⟩ := e
  funext l i j
  change (∑ k, gen (b,i,k) (entry k j F) ((a,p,q)::l)) =
    ((if b = a then (fun l => units (a,p,q) * F l) else 0 : G) l i j) -
      ∑ k, gen (b,i,k) (entry k j (shift (a,p,q) F)) l
  simp only [gen_cons, Finset.sum_sub_distrib]
  congr 1
  by_cases h : b = a
  · subst b
    by_cases h' : i = p
    · subst i
      simp [units]
      rfl
    · simp [h', units, Matrix.single_mul_apply_of_ne _ _ _ _ _ h']
  · simp [h]

noncomputable def putVar (A : Env) (b : Bool) : LS → (LS → MQ) → MQ
| [], _ => 0
| e::l, f =>
  (if b = e.1 then A (addr e) * f l else 0) - putVar A b l (fun t => f (e::t))

theorem putVar_sum (A : Env) (b : Bool) (l : LS) (f : Idx → LS → MQ) :
    putVar A b l (∑ i, f i) = ∑ i, putVar A b l (f i) := by
  induction l generalizing f with
  | nil => simp [putVar]
  | cons e l ih =>
    have he : (fun t => (∑ i, f i) (e::t)) = ∑ i, (fun t => f i (e::t)) := by
      funext t
      rw [Finset.sum_apply, Finset.sum_apply]
    simp only [putVar, Finset.sum_sub_distrib]
    rw [he, ih, Finset.sum_apply, Finset.mul_sum]
    split <;> simp

theorem putVar_smul (A : Env) (b : Bool) (l : LS) (f : LS → MQ) (c : ℚ) :
    putVar A b l (c • f) = c • putVar A b l f := by
  induction l generalizing f with
  | nil => simp [putVar]
  | cons e l ih =>
    rw [putVar, putVar, smul_sub, Pi.smul_apply]
    have he : (fun t => (c • f) (e::t)) = c • (fun t => f (e::t)) := rfl
    rw [he, ih]
    split <;> simp

theorem extendM_sub (A : Env) (l : LS) (F P : G) :
    extendM A l (F-P) = extendM A l F - extendM A l P := map_sub (extMap A l) F P

theorem extendM_create (A : Env) (b : Bool) (l : LS) (F : G) :
    extendM A l (create b F) = putVar A b l (fun v => extendM A v F) := by
  induction l generalizing F with
  | nil => rw [extendM, putVar, create_nil, map_zero]
  | cons e l ih =>
    have he : (fun v => extendM A (e::v) F) =
        ∑ i, ∑ j, A (addr e) i j • (fun v => extendM A v (shift (e.1,i,j) F)) := by
      funext t
      simp only [extendM, Finset.sum_apply, Pi.smul_apply]
    rw [extendM, putVar, he]
    simp only [shift_create, extendM_sub, ih, smul_sub, Finset.sum_sub_distrib,
      putVar_sum, putVar_smul]
    congr 1
    by_cases h : b = e.1
    · simp only [h, if_true, extendM_mul, ← smul_mul_assoc, ← Finset.sum_mul, sum_units]
    · simp [h, extendM_zero]

theorem extendM_one (A : Env) (l : LS) :
    extendM A l (applyM 1) = if l = [] then 1 else 0 := by
  cases l with
  | nil =>
    have he : applyM 1 [] = 1 := by
      funext i j
      change (1 : M) i j vacuum [] = (1 : Sq) i j
      rw [Matrix.one_apply, Matrix.one_apply]
      split <;> rfl
    rw [extendM, he, map_one, if_pos rfl]
  | cons e l =>
    have hz (u : Lab) : shift u (applyM 1) = 0 := by
      funext v i j
      change (1 : M) i j vacuum (u::v) = 0
      rw [Matrix.one_apply]
      split <;> rfl
    simp [extendM, hz, extendM_zero]

end Verify

/- Realize these operations in the given free noncommutative polynomial
model. Every word in the support has the prescribed length. -/
namespace Verify
open OMA.S_arxiv_2601_07750

abbrev Poly := NoncommPolynomial ℚ (Fintype.card Lab)
abbrev NCWord := FreeMonoid (Fin (Fintype.card Lab))

def Rep (n : ℕ) (f : Env → MQ) : Prop :=
  ∃ p : Poly, (∀ w, FreeMonoid.length w ≠ n → p w = 0) ∧ ∀ A : Env, evaluate A p = f A

theorem eval_add (A : Env) (p q : Poly) :
    evaluate A (p+q) = evaluate A p + evaluate A q := by
  unfold evaluate
  rw [Finsupp.sum_add_index' (h := fun (w : NCWord) (c : ℚ) => c • FreeMonoid.lift A w) (fun _ => zero_smul _ _) (fun _ _ _ => add_smul _ _ _)]

theorem eval_scale (A : Env) (p : Poly) (c : ℚ) :
    evaluate A (c • p) = c • evaluate A p := by
  unfold evaluate
  rw [Finsupp.sum_smul_index (h := fun (w : NCWord) (c : ℚ) => c • FreeMonoid.lift A w) (fun _ => zero_smul _ _)]
  simp only [Finsupp.sum, Finset.smul_sum, mul_smul]

theorem eval_left (A : Env) (p : Poly) (i : Fin (Fintype.card Lab)) :
    evaluate A (p.mapDomain (fun w => FreeMonoid.of i * w)) = A i * evaluate A p := by
  unfold evaluate
  rw [Finsupp.sum_mapDomain_index (h := fun (w : NCWord) (c : ℚ) => c • FreeMonoid.lift A w) (fun _ => zero_smul _ _) (fun _ _ _ => add_smul _ _ _)]
  simp only [Finsupp.sum, map_mul, FreeMonoid.lift_eval_of, Finset.mul_sum, mul_smul_comm]

theorem rep_zero (n : ℕ) : Rep n (fun _ => 0) := by
  refine ⟨0, fun _ _ => rfl, ?_⟩
  intro A
  simp [evaluate]

theorem rep_one : Rep 0 (fun _ => 1) := by
  refine ⟨Finsupp.single 1 1, ?_, ?_⟩
  · intro w hw
    have h : w ≠ 1 := fun e => hw (by rw [e]; rfl)
    simp [h]
  · intro A
    simp [evaluate]

theorem Rep.add {n : ℕ} {f g : Env → MQ} (h : Rep n f) (j : Rep n g) :
    Rep n (fun A => f A + g A) := by
  obtain ⟨p,hp,ep⟩ := h
  obtain ⟨q,hq,eq⟩ := j
  refine ⟨p+q, ?_, ?_⟩
  · intro w hw
    rw [Finsupp.add_apply, hp _ hw, hq _ hw, add_zero]
  · intro A
    rw [eval_add, ep, eq]

theorem Rep.scale {n : ℕ} {f : Env → MQ} (h : Rep n f) (c : ℤ) :
    Rep n (fun A => c • f A) := by
  obtain ⟨p,hp,ep⟩ := h
  refine ⟨(c : ℚ) • p, ?_, ?_⟩
  · intro w hw
    rw [Finsupp.smul_apply, hp _ hw, smul_zero]
  · intro A
    rw [eval_scale, ep, Int.cast_smul_eq_zsmul]

theorem Rep.sub {n : ℕ} {f g : Env → MQ} (h : Rep n f) (j : Rep n g) :
    Rep n (fun A => f A - g A) := by
  simpa only [neg_one_smul, sub_eq_add_neg] using h.add (j.scale (-1))

theorem Rep.left {n : ℕ} {f : Env → MQ} (h : Rep n f) (i : Fin (Fintype.card Lab)) :
    Rep (n+1) (fun A => A i * f A) := by
  classical
  obtain ⟨p,hp,ep⟩ := h
  refine ⟨p.mapDomain (fun w => FreeMonoid.of i * w), ?_, ?_⟩
  · intro w hw
    by_contra hn
    obtain ⟨v,hv,rfl⟩ := Finset.mem_image.mp
      (Finsupp.mapDomain_support (Finsupp.mem_support_iff.mpr hn))
    have hne := Finsupp.mem_support_iff.mp hv
    rw [FreeMonoid.length_mul, FreeMonoid.length_of] at hw
    exact hne (hp v (by omega))
  · intro A
    rw [eval_left, ep]

theorem rep_insert {n : ℕ} (l : LS) (b : Bool) (s : Env → LS → MQ)
    (hs : ∀ v, Rep n (fun A => s A v)) :
    Rep (n+1) (fun A => putVar A b l (s A)) := by
  induction l generalizing s with
  | nil => exact rep_zero _
  | cons e l ih =>
    simp only [putVar]
    have ht := ih (fun A v => s A (e::v)) (fun v => hs (e::v))
    by_cases hb : b = e.1
    · simp only [if_pos hb]
      exact ((hs l).left (addr e)).sub ht
    · simp only [if_neg hb]
      exact (rep_zero _).sub ht

theorem rep_word (w : W) (l : LS) :
    Rep w.length (fun A => extendM A l (applyM (word w))) := by
  induction w generalizing l with
  | nil =>
    simp only [word, List.length_nil, extendM_one]
    split
    · exact rep_one
    · exact rep_zero _
  | cons b w ih =>
    simp only [List.length_cons, word, create_X, extendM_create]
    exact rep_insert l b (fun A v => extendM A v (applyM (word w))) ih

theorem rep_combo (s : NF.Pairs) (l : LS) :
    Rep 12 (fun A => extendM A l (applyM (combo s))) := by
  have hw (w : W) (h : w.length = 12) :
      Rep 12 (fun A => extendM A l (applyM (word w))) := by
    simpa only [h] using rep_word w l
  have sca (A : Env) (F : G) (c : ℤ) : extendM A l (c • F) = c • extendM A l F :=
    map_zsmul (extMap A l) c F
  induction s with
  | nil =>
    simp only [combo, map_zero, extendM_zero]
    exact rep_zero _
  | cons a s ih =>
    obtain ⟨k,c⟩ := a
    simp only [combo, twins, map_add, map_zsmul, extendM_add, sca]
    exact (((hw _ (raw_len 12 k)).add (hw _ (by simp [flipW,raw_len]))).scale c).add ih

end Verify

/- A nonzero contracted example gives an actual degree-twelve member of
the set from the question. -/
namespace Verify
open OMA.S_arxiv_2601_07750

theorem degree_witness (s : NF.Pairs) (hn : applyM (combo s) ≠ 0)
    (ha : annihilated 6 (contract false (applyM (project (combo s))))) :
    12 ∈ centralDegrees ℚ 4 := by
  obtain ⟨l,hl⟩ : ∃ v, applyM (combo s) v ≠ 0 := by
    by_contra! hg
    exact hn (funext hg)
  obtain ⟨p, hp, he⟩ := rep_combo s l
  dsimp only at he
  have hw : evaluate unitInput p ≠ 0 := by
    rw [he, extendM_units]
    exact rat_ne_zero _ hl
  have hcentral : IsCentralPolynomial (n := 4) p := by
    refine ⟨hp 1 (by decide), ?_, unitInput, hw⟩
    intro A
    rw [he]
    exact extendM_scalar A l _ (combo_scalar s (complete_half s 6 ha))
  have hlen (w : NCWord) (h : w ∈ p.support) : w.length = 12 := by
    by_contra hne
    exact Finsupp.mem_support_iff.mp h (hp w hne)
  have hs : p.support.Nonempty := by
    by_contra h
    have he' := Finset.not_nonempty_iff_eq_empty.mp h
    apply hw
    simp [evaluate, Finsupp.sum, he']
  obtain ⟨w,hw'⟩ := hs
  refine ⟨_,p,hcentral, le_antisymm ?_ ?_⟩
  · exact Finset.sup_le fun u hu => le_of_eq (hlen u hu)
  · exact Finset.le_sup_of_le hw' (le_of_eq (hlen w hw').symm)

end Verify

/- Concrete integer certificate. The seed stores one word from each pair
interchanged by swapping the colors. Each load gives key width, signed
coefficient width, count and packed data, with the first term in the low
bits. Even coefficient codes give half their value. An odd code gives
minus half of its successor. All transitions are checked by reduction. -/
namespace Verify
open NF

structure Checked (p : Prop) : Type where
  valid : p

def weights : Pairs := load 12 17 459 0x25a83e408d03f1097bdf8423417c125a7fd411c75e904316f4427b4fa11adffcc0aab5e507855f241c4cf91076e7c61109de28457ef1246fc7861556fc28177fe0c4681ee023417681d05fb20ffbdd8801d5ec22aad758001dfaa07c19d481874ea23961f4c16c27a50bf3fd24d22ce8c100d7451e42fa19813dce02b0be68587cf32302a3989c391cb10117e546427f29074579307a0bc94a746e4673bdf1c3d89b8d039e3c641058e2c11847151a0878998ecbc38a724e1a514670b12c9f8383a05bc015e6dd029576e411533710f97bb8464fddb00a3a6d40dbb36901187b44cfc9d9837286ca179eb6482e3fb18618ed8a3908ec316c7b5c10943ad06e50d6416066b138bdf5600bb9aa8c356d524276ea612943528abbba8d5866d38602be9a1e7df4c95d87a58365bd2a9154693278ab4706f0fa34b889d16174b6874957f3c112099d02be7ce419dde710880b36022eb9a8be06cd200dbe661106f328365d98c9e58cb81da5e5a029772c8d6b19584fddcaa142c6532a43f270e9159347fb0c964859e470646b1e193d58e812cdc72581fe36096b31a86c738ccea60c5c4963e2d2c4771591af189c2be7c3c2d98e1d0b33f0d879d985c34c2c1e23415f014c06f4003ab7904f8dbc43be25e10e266ec030e9750246cba41f67dd12f442e602309728ce7bb923b35dc60d0eee2998b170c0239b702e03db423d0ad910d876c47cffb58529b5aa31e72d4844f36983924b4a5aeeda30b97ace0af1f66900a4b322db6d960e05aca8b99164c0dc5b1c468cd8d38cdec58e27d61c583baf0106957411efab9067075c40f02ad8167456a0e772b4928e75984074aca1132d6308f02ae0a78756838ceab228a6d560167eaa800f954c6f8ca9c0aefd4d019daa58207151c113ca7828abd3a231869c984054d815dfa6a05f7d33004be9700b194b48722a56280dd270d99a8f022ff47441c3a360689d1706fea879e2e13e061639e863b8cf216f02789850d3b09cdd9d49506ce910a9a7309f2b39484f89c66e28cdc25e226d060a136448a09ac0f4e4d51f6ce69848a33385d8099a1a9f4cb08db263839e72f0b7d197463fbcb94bda25b0492d2d45a31966265acae2950a569f7e92ac5e4394e1f6449e09cee4e8c5d126c97ff92e1a4fc8f11e3e3e13fcd1e8b55e8f223c5c7603e023a810591cc47308dc4c45c6d1e60e358be0119c0cf38bc06e5c5d1ae1e2d827d915c018689e5412c3e19a4a1e87f210ec018686e2e5dc2f170720f83a02fc009657d0123bbe4083cdf101f70f841d1e7b01da3bd41dac1e904270f44531a79855fcbca14bf5e481750f1807f078a3de13c305d85dc05044ed01757764110a3b129141d604284ea822157524d64ba60bf85d28f914e8c6b677383ea539a02c75cc91dbce5813da72a2d4eb9330625c70962ce34372a71640c3b8719e91bc07890dd01dbc6e414c1b711c9c5b60f4a0da8149d6d21557b6625a09b294a12d8c43466b84fb8b5a07eadaca7442d58059f6aa30ed3533f231a70a706d340b0469629353472e8cd9e0fa86ce8032c6726b8133622da59a8194eccc1a9c65c04d332d2a6499587ebac9c9de663c537a31d294258d8a024c5c87dd61e05742f809c857a0285ebc814705e232d32ec084257509ddeba43cd95cc08f22e517cf17180bd0b7023de5b431a72d90e5cd6b00b3eb5489615a653e92ce22afd668ae36b2c665658e2407abc084255d0147cae4cadc56c02cfab535ae55984c6cab8059f55a02cfaab0cac953934a6a7811e453a4d0d29b044254b84660a3c0a784f81a1d27a00b913c862209d809864ea251627325d4d37035bc9b41ccb4d6188ea6704e212f09f4e97435fa4b601faa5703d09278922a8f85b7047a0ebe23b02c6d1b817ee8bc19df43e28ef9f80fde8fa055da7c820ed3e25e5f9ec16f30f51a4a07a53c183cc35d99e528504f18256a77016763b411ed9d9276a0eb0130c75491833a64acd9ce22c88e69304872cc69138e5c4e1bc0b9f0dd02a306e5a6bb36c316e1b52dae8d98abe06b8a17335aab689ab37158d383a70678a14133a21e399b01664cba4b0063c3afc2f80b9997a03f94bc805785d821c12ea08ba17317404b703f1c5b458712d62ba516705eacaf04382574c1502b61fb115723764a781dea4f8366827a325e13b1121c9b80ac04bc4e2323e08dd8fc032ec7d081ae3e44a4b1ec01440f52d9d07987cea3b84ce81da45230eb270bc73822ae37864ee1ba3b608db1dc806b8bd7a33c5b7217c12208bd0ee405d80a1a2dc64df15e04f789f174803f07b0e1f4b7f30f6224887731c58378297417c011e07e
def candidate := combo weights
def polyList : Pairs := load 16 17 918 0x12d41f21a4681f88d4bdefc2691a0be0b4023df03a969ff50d471d7a4690c5bd1349ed3e85a14baf41d35bff9869556bca34f0abe49a3899f22d638b790e876e7c635109de29a457ef12d2248f88ea37e3c334aab7e15ab7f3f09d05dff8368f61fc174ba41e07a4681ee0d234176869d05fb234ffbdd89a01d5ec2d04f7f60e9556bac3400efd51a3e0cea4d0c3a75169937fa874e587d31a5b09e94d2fcff49681437a475a459d19a201ae8ad1dc8744e9e42fa1b44883d0ba5b72e83d604f73868ac2f9a3561f3cc9ac0a8e62d2f5ef30eb87239636022fca9ac84fe52d3b90728e8745793347a0bc95a76c1e49d53a37236993bb917422afc87ae77be38d7b1371a6873c78cb5385fc63a1058e2cd11847156a291b8a74d043c4da4ce8e25d1f3af11eb1d9787354e49c35ab674e19d514670b680a2385749497c27a4b27e0ed206bf06e832ef82f42377c0fa1d02de0d0af36e8694abb72348a99b89a7cbddc2d2711ee0e993f76c3428e9b51a36ecda4d0461ed168158368759f93b31a6e50d94d2f3d6c969121f64742e3fb19a618ed8ad325e6c4e9c84761b46cd1b0ba0ef5d83d2d8f6b86a12875a34dca1ac9a2c0cd62d46eceb0eb8bdf56340bb9aa9ac356d52d1fb16a8ea13b7533494a1a95ac150d49d2aeeea368870751742f57a87b5866d38d602be9a69e7df4cb4ae95a63aaec3d2cd1b2de956961c74a764551a4da1f8ed25d2e80e91ea78ab47346f0fa35a1174d19d5c44e8b68870745740579a27a2e96d0ed07f2e86e85ccf42f475f9a0fb255fcf0d448267468af9f393467779c5b2580ce1d110166c6845d735357c0d9a5a0599cd1d00dbe6669106f32b4878f993a1b2ecc6d50a0e62e874e330f53cb1971a3b4bcb4d052ee596b715b2c74d6b1959a4fddcaadab68e54e8a16329b542e794ba55f0ca3d5487e4e69d22b26b56d75933a7fb0c96d316e64aee9aef24f5216791da1518c8dd173e645eae27321f432358f1ac9eac74d0966e396b1a471c75607f8d9a25acc6ad4c12634e8d8e719b516458cba959bc63d753062e6a4b1f16b523078b3ab11dc56d04c362aea76a314f51af189da23dbc4dd0b3b625e84ad711f457cf879a5b31c3ad50a0e1ce8b33f0db4d76786bb3c18c33d1e766176b49430b74b799857abcbfc27d1a6160f6883b7077455db837a3f7ac17d28efe07e91a0af834a6037a1a01d5bc8d27c6de269df12f0b433bf783a3899bb0d0c3a5d46891b2e9347d9f745a0bf7ba1d5e885cc684612e5359cf7725a0b1bb91d3b35dc668d0eee2b43af9713acc58b86d2db85c2e92456e0f404736e1a5c07b68d47a15b26a1b0ed8b41e856c3a7cffb58d529b5aa6b1e72d4b407eb6a3a2279b4cd1c925a568d7ead2756bbb68da4fa7b45d09c45a1e8b97ace34af1f669b00a4b32d188ed98e96db6cb34702d655a1ccbb29d2e64593686b7ac9752ea7647a0dc5b1cd468cd8d6928b2c675c66f62da0986b15d1888589e9c4fac3b405c961ba343ab0bd053c583e960eebc3441a55d1a47beae4d19c1d71688cc2b8741e055b1a2ce8ad4d1cee569684426b47528e7599a4074acad4d0d564e88996b1b423c958ba9a53ac3d11e055c694f0ead34719d565a32b2ab1d28a6d5668167eaab40b3f553a007caa6d02cfd52e898daa8f4df19539a15dfa9ad6b5cd4ce819daa5b40b3f52bacadca93d081c5476828faa3744213517a480fa87d089e53c69455e9d3518c34e5a6656a71d610153668577e9ab4ae374d3a0befa66d455fd32ea9f4a98f4025f4b9a058ca5ad44b0d2cea1c8a95b40b3f4aba3973a53d280dd27698d3a937447bd497a05e8a47d1b3351e6845fe8eb4be79473a41c3a36d08f251ae8f3668cf41a2745da4eefa2dd1084d15e9969a89f437f543da1470a1dd0a17d0de89c8685f415d141faf1709f0d30b1cf46b1dc67934b7813c5a87dd9e1d61434ec6a73767536541b3a5a50129d1d21534e6693e5672b54a13393a84f89c6d537a4e2ea779a70f5b8a3371a97889b4d18284d968fd766c749141359a1e9c9aad54c94d4e9f6ce69b4134d34ba1a9c9a3d1228cce69760266b4194f333a353e996d45b4ccaeb5c0a64f446d931da032c98dd3ea1cc5eae8ce61f439e72f1ab7d1974d63fbcb96949aa5c765ed12d9a249696ad05824b4e968c659b4a7072cbafc8c963d265acae6a950a56b4c3b52b3afbf4956d02cfcaaece88654f4bc8729da1fab94dd4fb8ca5e90d1a51f47d91279a273b93ad5284c9ce98ba24db52d0526ba2aaf933d4bffc976852764b74f4a1257a7271927d1a4fc8f68a60e47743b79237a3c48917d33d2487e91e3e3e353fcd1e9ab55e8f2d40c3c78e91e2e3b341f011d5a372a8e9d0416473692c5a397583131c7a47308dcd4c45c6d696a763674f3071ada13da8d5d476f469e97c0233b4163b19ba7d4a8cbd35b3c63e833ce2f341b97175a7c8a8b9d35c3c5b68bf862d753593167a13ec8aed110ac56e8850a2af548a114fa018689ed110a44ee85d5e26f4504512fa176188fd5412c3e699a4a1eb4f7850f3a3f90876d03f843ae82ea21cf4030d0dda52fd86dd55fcc35e94c6a19f4b9770bda213885dd3b5842de8ed1e15f43a3d09fa5c1c83ed07dc41ee883ce0ef448ef06fa096582fd0e80c0fe87405f83412cafa1a24777c8d1079be2683ee1f0b4b838f83a1d1e7b0d1da3bd469dac1e9344270f45a5cbb7a1d298d3cc6aafe5e534a5faf25a0186791d05d43c6681fc1e2b47f20f13a7bc2786d33493c2eaa095e0f42ec2ee1a2822768d0babbb2688851d8b4030cec3aa450758d10a13aa688855d4b427d8ea3a9ac974cd17f0ba569ae1dd274f914e8da0dcb745d0679ba1e9ad9dce34fa94e69a0b1d732d2f80398ea3b79cb3427b4e55a7983729d2d4eb936a622dc9748e60e47ac18971cd258b38d6820b1c6746e54e2da0f80715d23c5b89ea061dc3b56abce1ba9fe670bd23c7b83e99e91bc347890dd1a1dbc6e4d14c1b7168d27db874e4e2db1a7a506d4d0a4eb696a5ffdb474555ed99a96826cad3174364ea9425b1b44e76d8ba3ec86c3d21a335c6a7dc5ad343f56d65a5e436b1d9d10b5668167daab5f7e8d53a61da6a6d52a1352e932d5a8f5f918d39a538369ad2d18b4ce82c11a5b4492cd2bb2f68693d29353476b1fdda3756fa2d17a1cf3687d5d19b3c69f50d9d340658ce5a236c671d6b813366a2da59ab46a7ccd3a0ca7666d2ec0332e8914598f43538cb9a09a665ad3ed9b2ceaa64995b43d38caba48a0653d1faeb2768c14193752f10c97adc51647d4ef331e6a9bd18eb509f0c73aa509636d27cab1ae90a998cf4a024c5db2a0d62dd4e6eb15eb0a1989f50fbac3da5bc061dd63b8b0de9858d85f5e2e0c1fa0ae85f0d1390af46850bd793428e0bc5a1bfa5e1d32d32ec68842575349ddeba5a0d135d1d1e6cae668479172b48386b93a5f3c5c6d08bfae2e8d99970f40bd0b71a23de5b4d31a72d969406d6c7472e6b59a059f5aad43912d4ea258569b40b18b4ba012f5a3d53e92ce6a2afd66b417deb33a571b596d0aefacaeb080964f4ccacb1da8c6158dd28abac5e844f161f4901eaf1a2109574d051f2b96840e15c7595b8ad9a059f56ad033b2b4eb5ae559b42bbeacba6f8c563d131b2ae68167d56b400f8ab3a059f556d02cfaaae9453554f46564a9da38ce54dd29e1aa5e88f0151f534a6a79a11e453ad1132a9cea68694db480e8a6ba9473533d0884a9768e7714b7459d0a57a0f02527d119828f68ce0d47748f7ca37a20d2517d2c1da87e829e13e3468749e9a02e44f2d389f278e8c4413b34130c9d5ae3374e9d25162736a346539741b8a9c7a97534dcd0d6f26d697321367439969ada38164d5d2db6a69e8c47533b6014899ba578f4cbd172f263e84e212f349f4e975ab5dd4b9d1afd25b68e4912d7444f2967a03f54aed63ce256ea94d92af4f9fe94fa0f4249ed4361a4eea3d0926f4b80e92fa023948fd248aa3e696dc11eb598b08f3a1d7c476d1a1da3ae9d9ad1cf416368ddace7b46dd08c2235eaf44119f417ee8bda3ecf45dd123622de861d115f4713289fa19df43ed3be221ee93e350ef403aa86fa530142fd234120fe9477cfc347ef47d1a2aed3e4d10769f168d308f875797e7b1a5bcc3d4d69281e968f3b0f4767830799a6bb33cad16679e4ea8504f1b4b66278ba2be73c3d095a9dc6859d8ed3447b6765a8d783b1d4ed41d6682618eab5623a753a91833a6d49639d2eba980e8f52b36739a8b2239ad1b1c9ccea6090e5b44b5872bab03f393d63489c7684b34e37593d4717a191a387d5c4e1bc68b9f0dd342a306e5a90b3371dd35d9b6698b70dab4ff606d3ab6ba366d3a451b2eaa43cd8f4abe06b9aa17335ad142c1aced5b44d5b49fba6aba6b58353d6e2b1a7682974d3747696697a9e58347d0e9c19e6a8504ceb4365c673a43c7336d220d99ae806dcccf40b3265dabe0632dd08ba995e88808c9f64b0063da33bb31dd15f398dea2410c5f64abe61fa3afc2f8d0b9997a683f94bcb45d2c5e3a02bc2ecd10e09756ae224ba7422e85cda37872e5d4f15171e97404b7343f1c5b5b22a82d9d2c3896b68d96cb5755d865a7a574a2ced3cfb966eb015cb2f6b0cc58fa17ab2bcd10e095d695774ae7582a056da4a502b5d4276959e8fd88abb586ac55ba05dc2abd717b953ea3764a7b4581853ba6e5029bd425094be96c78a3f41dea4f9a366827ad390893ce992f09db4c31c4eba171f273d22439376979e89b74dca04d7acfc9267d02b012f68230c97746dd84b7a1474257d327e927e9388c8fb4f97a47ba454c23bd295711be857988bf43a0443fa11bb1f8d065d8fa69035c7cb4964e3e3a4a4b1ecd01440f56a8a307a756ce83cdaa7241e5d63b28f1e8f9d4773499d03b5a68211d9d45230eb688c20757420b03a7a9c2f1ced0e788e6ebd89872f5cef638fa11571bcd32770dd6a9d186e74ed8236da3d051b5d0e8a8d9e9dc806bb5909e35bb01171abd70e40d3e97af467b5815033bab0f919bd15858cbeb027863f4b6e42f9a244117ad3c858bce8ee405db440342ebad22c173d02868b7697e7c5b74b6122d7a72c3167d326f8af6861d057747c182b7a0077157d2aad0a7e827bc4fb403aa27ba7fde13bd3a0b89be91a084bf48d0223fa5d200fcd1ec387d682efc3e756fe61eda555b0f5d46fc079e912443bb48afc1dba884e0ebd0edc873eb1c5837b471321bba78550dbd2aad06be9adfc33f4297417da4f690bdd218b05dea38e82df52d3e15fa011e07ed234103eea5ef41ef48d020efa96a006fd
def traceList : Pairs := load 18 15 64 0x5be1aae88230d374411866ba2578333d160416ae88460b4f4423059ba208c2cbd160415ae88230acf4581055ba2b7c2abd104614ee8822fa5f441184eba208c26dd1045f2de8822f95f4445fc9fa271c1e9d13d40f2e895e0767441183aba24ebdd3d1275ee6e893af72f44af0373a208c1b5d10460d6e893b069f44c0833ba24ec197d11a40c7e89c705e744c07ae7a208bd6bd12760b3e8822f56f44117aafa27a7d4fd138de9ee895df4ef44aefa6fa271bd2fd11a407ce8a52f3d7463001e7a271bcedd13d3e75e88d2039f44e379bba222fcdbd13d3e6be8c60033f4517f97ba271bcbbd138de5be8a52f2bf4469013fa208c07dd11a3e3de88d201bf441178bfa3c7003fd1
def projList : Pairs := load 18 19 982 0x16f7eaba2008bf4dd10045f9ae8815dfccf44180fdaba20117ed3d1008bf66e88022fb2f44180fd6ba2008beb3d10603f56e882defaaf440117d3ba2008c297d10045f3ae88022f9b74401184b7a2008c257d10118127e881c6f7a7440f4fbcba20577dd9d10045eeae8813b074f4409d839ba204ec1cbd102bbedce88022f6d7440117b5ba204ebda7d10301ecee8813af65f44068fb1fa2071bd79d103020b9e8802305af4409d7acfa2008c15bd100460abe881ea053f440e3827ba2057813bd102bc09be881c704bf44068f9f3a296a00f90d2340e7c46a5ef73e1348d041f05a011e0f81d04a607ae8a5a7f3d4351c741e91a43160f44d27b4e7a16852e83d07422ff9e7a26b7fcf30d2aad079469e1573c93471339e45ac7160f21d0edce78c6a21383c5348afc1e25a4491cf11d46fc078669556f3c2b56fe79e13a0bbfcf06d1ec3e782e974803c0f48d039dc1a071c0edd12341076869d05f3b234ffbc1d89a01d5cec2d04f7e760e81ea03af44aab41d61a0077cea8d1f0607526861d03a8b4c9bf9d43a72c3ce98d2d84e74a697e7f3a4b40a1b9d23ad22c0e8cd100d074568ee403a274f2179d0da2441ce85d2db90741e80d1f39f45813c1ce1a2b0bce68d587ce7326b02a0398b4bd7b9cc3ae1c80e58d808be72a6b213f394b4ee401ca3a1d15ce4cd1e82e72569db07392754e8c1c8da64ee0e45d08abe721eb9def38e35ec4c1c69a1cf1ce32d4e17e718e8416038b3446101c55a8a460e29d3410e7136933a0389747ceb9c47ac765ce1cd5392070d6ad9d03867545181c2da02880e15d2525e709e92c9f383b481af9c1ba0cbbce0bd08dde703e87408378340e381bba215e60dd0d295706e469153037134f97b9b85a4e23cdc1d011806de8993f736c3428e81b51a36ec0da4d0461e6d1681580368759f939b31a6e500d94d2f3d06c969121f364742e3f9b19a618e0d8ad325e06c4e9c847361b46cd01b0ba0ef5cd83d03d406be896c7835c3509439ad1a6e500d64d160606b16a376735875c5ef9ab1a05dc0d54d61ab06a968fd883547509db9a99a4a500d4ad60a806a4e95777351b443839a8ba17abcd43dac33069c6b015f34d34f3ef9a65a574a0d31d5761e69668d96f34ab4b0e39a53b22a80d26d0fc70692e97407348f53c541a39a3787cd1ad08ba068ceae227345b443839a2ba02bc0d13d174b0687683f97343742e679a17a3afc0d07d08bfe67e8c957f33c35120819d1a2be7cce4d19dde6716c960033874440419b1a1175ccd4d5f03066968166733474036f9999a441bcccad21e3e664e86cb8331b54283998ba1d380cc3d4f2c065c68ed2f32d3414bb9965adc560cb1d35ac0656693f7732ab6ada39953a28580ca6d50b9e652e957c0328f5521f9939a748a0c9ad5b5d064ce9fec0325b4c5b8192bba6bbcc93d4859e647685460323745cf81917ab89c0c87d0c8d063c6b27a831d34259b98e5ac691cc71d581fe6366896b031ab5304818d3a3639cc66d45910632ea566f318f5d4c018b9a92c7cc5ad48c1e62ceac477315b4130c18aba9da80c53d46bc0627688f6f313742cec1897a12b5cc47d15f3e61e696cc730eb542839873a2ccfcc36d35d9e61aecf06030cf479d8185dad2500c2dd2de60615eaf2ff309f46984183da20edcc1dd1576e60de8fde8305f4a3bf981fa46820be0d046005ee894c072f43403ab9791a4f8dcbc4d3be205e168677f2f0740e38177a23899cbb0d0c3a05d46891b02e9347d9f9745a0bf7cba1d5e8805cc6846102e5359cf79725a0b1bcb91d3b35e5c668d0ef2e2b43af81713acc580b86d2db805c2e924572e0f40e3816fa20239cb70d2e03e5b46a3d082d9350d8796c5a0f420b61d3e7fe5ac6a94d82d5358f3816a5a03f5cb51d113ce5a668e4902d2b46bf41693ab5ddcb46d27d3e5a2e84e202d0f45cbc1671a578fcb34d8052059968c4772cc74b6db9659a38160b2ad0e65e594e973202c9b435bc164ba9753cb23d06e2e58e6a34672c6b494581633ae337cb16d04c3058ae8c4402c4f4e27c161da02e40b0dd1a1d0585e829e02c1f4129815fa2583bcaf0d10690574691ef82b934670795c5a23300ae1d0781056c68b3a02b53473b815a5a1109cad1d4a39e5666901d02b2b534341593a2265cac6d08f20562ea694f2b0f447801571a53c3cab4d1c67055968cac82ac74a29b9559a059fcaaad02cfe554e801f02a9b40b3f954ba26360aa3d37c6054e68577f2a6b5ad739533a06760a96d02cfe54aeb2b702a4f42070151da0a3e0a8dd1084e545e9203f2a1f4227814f1a5157ca74d4630e53969995829c75840414d9a15dfca6ad2b8de534e82fbf299b5157f94cbaa7d20a63d0097e52e681630296b512c394b3a87220a56d02cfe52ae8e5cf294f4a037949da634e0a4dd11ef0525e817a0291f46ccc1479a117fca3ad2f9e051ce9070f28db423c8146ba3cd9ca33d0689e517693bbf28b7442139457a65a60a27d0dfd050f6851c028774285f9437a2721ca17d05740507e80d1f27f45e2e013e1a6163c9e8d63b8e4f2696f00278b50fbb93c3ac28609d8d4e6ee4ea6ca837274b4a02413a3a42a609ccd27cae4e56a94272727509f0138daa6f409c5d4ef304e1eb714726e352f101369a305009b2d1faee4d8e9228026b343d381355aa99209a9d3ed9e4d36826982697435381347a2451c99cd2ec004cd68329f266746a7c132da8b69c995d6b8104c9e88db0263b40658131ba7d43c98bd5d19e4c3e873cf25e356fa392e9ac7f7c972d293504b8ecbda025b34492c12d5a0b040969d2d18e4b3694e0f25975f91812c7a4cb5c95cd52a104ad69876825675f7e812ada059fc955d9d10e4a9e9790f253b43f57929ba9f71c94bd21a304a3e8fb2024f344e779275aa509c939d3174049b6a5a0824d74555f9267a97ffc92ed0a4ee496e9e94024af4e4e3924fa349fc91ed14c1e48ee876f0246f47890122fa67a4090fd23c7e47c6a7f9823d356abc11e5a8187c8f1d23c5e476683e0023ab46e5411d3a082c08e6d258b0472eb0627238f48e6011b9a988bc8dad2d4ee46ce9e60f235b427b411aba8ede08d3d2f800467682c7723374fa941197a6b67c8c7d0679e45e68372f22eb4f9141173a6b87c8b6d17f0e45aea6b2722cf427d8115da2215c8add10a10455ea9140229f4030c113da2214089dd0babe44de8a088225f42ec3911faa825c87cd3349043d69ef0821e747f2010eda07f00875d05d40439e8061821bb4a5fb90dbaabf9c86bd298d0433e972ef217b4427010bba76b0085bd1da3e42be87478213f4b838107da0fb8083dd1079e41de891df20df412cb905fa1d01c81fd0e80e3f068022f1f74412cb8fa1a2477c7c8d1079e3e2683ee01f0b4b8380f83a034807bd10e8f03d868ed1f1ea34ed600f49a213807a2d2e5de3d0e94c681e63557f38f29a52fdc792d00c303c8e82ea01e3340fe00f15a3f900789d3de103c3699a481e175504b8f07a1761c770d141103b4685d5f1d93444280ec5a01860761d522803ac6885081d534442b8ea5a13ec0751d4d64e3a668bf871d2b4d70f8e93a7c8a0746d06e5e3a2e833cf1d0f4d6cf8e71a7d4a0734d058ee399697c001cc751dbc0e59a13da072ad3cc1e394e96a771c9b531178e4ba47300723d60c4e38e692c581c6b410580e33a372a0716d07c0038ae91e2f1c4f5030f8e1dab55e070dd4ff30385e91e3f1c1f4068f8dfa267a406f0d1e2403746876f01b93453078dc5a349fc6e1d3938e36c69e9401b534293b8da5a97ffc6d1d1557e3666a5a081b2b4c5d00d93aa509c6c6d139de362e8fb201b0f4868c0d71a9f71c6b4d0fd5e35969790f1ac7674438d59a059fc6aad7dfa0354e987681a9b54a840d4ba4cb5c6a3d7e46034e694e0f1a6b4b4638d33a0b040696d124b034aecbda01a4f4a4d40d1dac7f7c68dd5be8e345e873cf1a1f574678cf1a7d43c674d01960339688db019c75ae040cd9a8b69c66ad1a9f0334e8329f199b4bb000ccba2451c663d0d4e032e682698196b4fb678cb3aa9920656d0f4e032ae92280194f47ebb8c9da3050064dd4bc40325eb7147191f53bcc0c79aa6f4063ad427c031cea942718db49f2b8c6ba42a60633d280903176ca83718b7539bb8c57ac2860627d43eee30f696f00187758ee38c37a6163c617d78b80307e8023017f4415d00be1a2721c5e8d0a17e2f26851c0178b437f40bc3a65a605d8d1084e2ea693bbf174b41a278ba3a3cd9c5ccd08f202e569070f17274be780b8da117fc5c5d1b3302e1e817a016e3447bc0b69a634e05b2d280de2d8e8e5cf16b340b3f8b55a872205a9d44b0e2d368163016974025f8b47aa7d2059cd455fe2cd682fbf16674ae378b2da15dfc595d610102c9e99958163b518c38b1ba5157c58bd089e02c3e9203f15e3442138ae9a0a3e0572d081c02b8eb2b7015b340b3f8ad5a06760569d6b5ce2b368577f15974df180ac7a2636055cd02cfe2ad6801f0156740b3f8aada059fc555d28a6e2a9e8cac8153b4719c0a9ba53c3c54bd11e002a3ea694f14f3423c80a75a2265c539d4d0d029b6901d014d7528e78a67a1109c52ed1cee0296e8b3a014af41e040a4fa2330051ed19c1e28ee91ef8146f441a40a2fa583bc50fd053c027c68d0e813d3405c809e5a713e04f1d1888027668261813ab5c66f89d3a4a2c04e6d468ce272e83717138f52ea789b9a1ade04dad2e64026ce8732f135b4702c09aba5b6dc4d3d188ee2676c029013374af1f8997a2e5e04c7d09c4025e693e9f12eb56bbb8973a35fa04b6d1c92025ae889e712cf407eb895dac79c04add529b0255e9f3ff129f41e84093da86c3c49dd47a1024de9701f125f40473891fa4915c47cd2db8023d6b316011e743af808eda343bc475d3b35e239e82c6f11bb59cf788dba1184046bd5e880233e82fdf117b47d9f88bba246c045bd0c3a022be8e267113f433bf887da77c4043dd27c6e21de8075710df4a603885fa4682041fd0e37e1fe89477f0fc347ef407d1a2aedc3e4d1076e1f168d3080f875797f87b1a5bcc03d4d692801e968f3b00f47678300799a6bb3c3cad1667e1e4ea85070f1b4b663878ba2be7c3c3d095ae1dc6859d80ed3447b78765a8d7803b1d4ed401d66826180eab5623b8753a9183c3a6d4963e1d2eba9800e8f52b378739a8b22039ad1b1ce1ccea60900e5b44b58072bab03fc393d6348e1c7684b370e37593d40717a191a0387d5c4e01bc68b9f00dd342a3006e5a90b3c371dd35de1b6698b700dab4ff6006d3ab6ba0366d3a4501b2eaa43f0d8f4abe006b9aa173c35ad142c01aced5b470d5b49fbb86aba6b580353d6e2b01a76829770d37476978697a9e580347d0e9c019e6a85070ceb4365c0673a43c7c336d220de19ae806df0ccf40b33865dabe06032dd08bae195e888080c9f64b00063da33bbc31dd15f3e18dea24100c5f64abf861fa3afc02f8d0b99e17a683f970bcb45d2c05e3a02bc02ecd10e0e1756ae2270ba7422e805cda3787c2e5d4f150171e974070b7343f1c05b5b22a802d9d2c38e16b68d96f0b5755d8785a7a574a02ced3cfbe166eb015f0b2f6b0cc058fa17abc2bcd10e0e15d6957770ae7582a0056da4a5002b5d4276e159e8fd880abb586ac055ba05dc02abd717be153ea37670a7b45818053ba6e50029bd4250e14be96c780a3f41deb84f9a3668027ad3908e13ce992f009db4c31c04eba171fc273d2243e1376979e809b74dca004d7acfc9c267d02b0012f68230f097746dd804b7a14740257d327ee127e9388f08fb4f97b847ba454c023bd2957011be8579808bf43a04043fa11bbc1f8d065de0fa69035f07cb4964f83e3a4a4bc1ecd014400f56a8a3007a756ce803cdaa72401e5d63b2e0f1e8f9d70773499d003b5a6821c1d9d452300eb688c200757420b003a7a9c2fc1ced0e78e0e6ebd898072f5cef7838fa1157c1bcd327700dd6a9d1806e74ed83836da3d05c1b5d0e8ae0d9e9dc8006bb5909f835bb0117c1abd70e400d3e97af7067b58150033bab0f9c19bd1585e0cbeb0278063f4b6e402f9a2441c17ad3c85e0bce8ee4005db4403402ebad22c0173d0286e0b7697e7f05b74b61382d7a72c3c167d326fe0af6861d0057747c1802b7a0077c157d2aad00a7e827bf04fb403ab827ba7fde013bd3a0be09be91a0804bf48d03823fa5d2000fcd1ec3e07d682eff03e756fe781eda555bc0f5d46fc0079e9124703bb48afc01dba884e00ebd0edce073eb1c58037b4713381bba7855c0dbd2aad006be9adff033f42974017da4f69c0bdd218b005dea38e802df52d3f815fa011e007ed2341003eea5ef701ef48d0380efa96a0006fd
set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000000 in
def check_buildPoly : Checked (initial false weights = polyList) := ⟨same_eq _ _ (by decide +kernel)⟩
theorem buildPoly : initial false weights = polyList := check_buildPoly.valid
set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000000 in
def check_buildTrace : Checked (initial true weights = traceList) := ⟨same_eq _ _ (by decide +kernel)⟩
theorem buildTrace : initial true weights = traceList := check_buildTrace.valid
set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000000 in
def check_buildProjection : Checked (mx (scaleP 4 polyList) (scaleP (-1) traceList) = projList) := ⟨same_eq _ _ (by decide +kernel)⟩
theorem buildProjection : mx (scaleP 4 polyList) (scaleP (-1) traceList) = projList := check_buildProjection.valid
theorem witnessPoly : cert polyList (applyM candidate) := by
  rw [← buildPoly]
  exact initial_cert false weights

theorem witnessTrace : cert traceList (applyM (traceSc candidate)) := by
  rw [← buildTrace]
  exact initial_cert true weights

theorem witnessProj : cert projList (applyM (project candidate)) := by
  rw [← buildProjection]
  exact project_cert witnessPoly witnessTrace

def t1 : Pairs := load 15 15 374 0xe381f830117fd0c1a41f23068ffc2c0461f0706907b0c4a5fea30e37fa4c38dfe8b117ffa1c8c01e630f4ff94c117fe4b0e37f91c1a41e330f4ff8ac38dfe272300786c4a5fe170690783c38dfda30aeff64c2bbfd8b0e37f61c3d3fd630117f54c045fd4b09d874cc045fd2b0c07f46c38e1d0f0690738c2761cd30c08731c2761cb30118729c0461c970af0723c275fc6b09d7f19c275fc5b0118715c2bc1c4f068ff0ec3d41c370e3870bc1a3fbc30e37ee8c2bbfb930aefee2c38dfb87045fed8c045fb530117ed2c0461b2701186c5c1181b0f0f4feb8c045fad301186b1c5be1aab18106a9c0461a9b18106a5c0461a8f09d7e9cc08c1a6b0230699c08c1a5b1810695c0461a4f09d7e8ec0461a370e37e87c8c019e30c07e74c275f9c7011866ac08c19a720d0666c046199709d7e5cc08c196b0230659c046195b16f8655c045f92f0aefe47c1a3f8f309d7e3ac275f8e70c07e2ec045f8b70117e2bc2bbf89f230061ec3d3f877045fe1bc38df85f068fe0fc04617c3117fde8c38df7930e37de2c4a5f7870e37dd8c302173301185cac046172709d7dc6c04617170f505c3c38df6e301185b2c04616c701185acc60416ab18105a9c08c169b18105a5c046168f09d7d9cc08c166b0118599c08c165b16f8595c275f63b0117d8bc3d3f61f1297d78c04615cb0118571c04615b3181056ac60415a70118566c5be1597011855cc604156b16f8559c5be155b16f7d53c5bdf537180fd4bc045f51f0f5053cc04614eb16f7d35c045f4cf0117d2ec603f4b7180fd2bc045f49f0f4fd1ec045f4770117d1bc4a6143f06904f8c38e13d304604f2c3d413c70af04ecc04613ab01184e9c276138f0af04dcc046136b16f7cd5c08bf34f0117ccdc08bf32f09d84c7c38e12f30117cb9c045f2db180fcb5c08bf2cf0117caec603f2b7180fcabc045f29f045fc9ec045f2770117c9bc38e123f0e37c7ac3d3f1e70aefc76c045f1d709d8473c2bbf1bb0117c6dc045f1af0c07c67c38df17b0e3844fc1a3f0fb129843dc38e10ef0e38437c46010bf0117c1fce37efc301183e8c1a3ef9306903e1c1a3ef6312983d4c38e0f4b0e383d1c8bfef330f503cac1180f27068fbc6c3d40f1722ffbc3c38e0ed30af03b2c2bc0ec70f503acc0460eab01183a9c275ee9b01183a5c3020e8f068fb9cc275ee6b09d7b96c2760e3709d838bc1a40e1f0690378c38e0dd30af0372c2bc0dc7046036cc0460dab0118369c3d40d73011835ac5bded570117b53c2760d3b022fb4dc08bed2f09d8347c8bfecf30c0833ac045ecd720cfb33c2760cbb022fb2dc045ecaf069031ec2760c770c08317c8bfec3f0117af8c4600bd30e382f2c38e0bc70e382ecc301eb9b0117ae5c2760b8f0e382dcc045eb670117ad6c603eb57022fad3c2760b3b022facdc08beb2f09d82c7c4a60af30117ab9c045eadb180fab5c045eacf0117aaec603eab716f7aabc3d3ea7b0117a9dc0460a5f0f5028fc1a3e9f30e37a7ac117e9e70aefa76c045e9d70aefa6ec045e9b70e37a5ec046096f0118257c118093f0e3823dc2bc08ef0af0237c38e08bf069021fce3807e301179f4c1a407cb06901ecc4a5e7ab0e379e9c8c0079b0f4f9e5c1a4078f0e379dac2bbe7670f4f9d6c045e75709d81d3c1a4073b09d81cdc276072f068f9bcc38de6eb0aef9b9c117e6db01179b5c3d3e6bb01179adc275e69f230019ec301e67709d7997c1a3e63f011817cc45fe5eb0e37979c38de5db0c08173c38de5bb011816bc275e59f129795ec046056f0118157c3d4053f069013ec38e04f70af013bc2bc04df0e3812fce37e3f301180fac1a3e3e7068f8f6c4a603d722ff8f3c38e03b70f500ebc1a3e39f06900dec38e037704600dbc3d4035f22ff8cfc045e2fb11800bdc38e02ef0e380b7c4a602bf068f89fce3801fb011787dc1a401ef068f86fc046017f38df83fc
set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000000 in
def check_nextt1 : Checked (transition false traceList t1) := ⟨trans_eq (by decide +kernel)⟩
theorem nextt1 : transition false traceList t1 := check_nextt1.valid
def t2 : Pairs := load 18 18 623 0x8bfed0603483ec860347fec26008c3ec16071bfa6880577fa6480577fa628071bfa61807a7fa588008bfa548008bfa52804ec3a4c8008bfa4a80603fa468071c3a43803483a38804ec3a34806043a31804ec3a2c8008c3a298008c3a25805783a23804ebfa1a804ebfa19804ebfa168008c3a15805783a1380347fa0e807a83a0d8071c3a0b8008c25f0a08bfe5e8a071be5e4a071be5e2a094be5e1a071be5d8a060425cca008c25caa008c25c9a04ebe5c6a008c25c5a07a825c3a071be5b8a008c25b2a008c25b1a008c25aca0c0825aaa0c0825a9a011825a6a0c0825a5a008c25a3a04ebe59ca0118259aa008c2599a01182596a0b7c2595a04ebe58ea008be58ba07a7e587a094be578a008c2572a008c2571a008c256ca0c08256aa0c082569a008c2566a0b7c2565a008c255ca0c08255aa0b7c2559a0b7c2556a0b7be553a0b7be54da0c07e54ba008be547a07a8253ca008c253aa0b7be535a008be533a008be52ea0c07e52da0c07e52ba008be527a07a7e51ea008be51da008be51ba094c250fa034824f8a071c24f4a023024f2a07a824f1a057824eca008c24eaa008c24e9a04ec24e3a057824dca008c24daa0b7be4d5a0117e4d3a008be4cda0117e4cba04ec24c7a071c24bca008be4b9a008be4b6a0c07e4b5a0117e4b3a008be4aea0c07e4ada0c07e4aba008be4a7a022fe49ea008be49da008be49ba071c248fa071be47aa07a7e479a0577e476a008be475a04ec2473a0577e46ea008be46da008be46ba0603e467a071be45ea071c244fa0347e43ea094c243da071c243ba071c2437a08c0242fa008be41fa03481f78503481f7450347df7250347df71502bbded86008c1ed4603d41ed260347decc603d3dec9603481ec66008bdec5602bc1ec3603d41d78701a3dd74704ebdd727008c1d717022fdd6c705781d667008bdd63703481d5c70577dd59704ec1d5370347dd4e702301d4d701a41d4b703d3dd4771067dbe4302bc1bc4402bbdbc140b7c1a78801181a74806041a72801181a71802bc1a6c80d201a6a80dac1a69810f41a6680c081a65803481a5c80dac1a5a80c941a5980c081a5680c07da53804ec1a4e80c93da4d80dabda4b80117da4780d1fda3c801a41a3a804ebda3980c07da35810f3da33801a3da2e80dabda2d80d1fda2b80603da2780d201a1e80347da1d802bbda1b80117da1780b7bda0f802bc17c4402bbd7c140347d77c5034817735057816dc60ec416da60c9416d960d2016d660c93d6d360d1fd6cd60ec3d6cb60577d6c760c9415c640c93d5c34008c157e5008c157d501a3d57c7008bd57b5008c157a7008c15797008bd5775008c15767008c15757008bd56b7008bd5677008bd55b7008bd557701a4154f703d413f8901a3d3f4904ebd3f29008c13f1901a3d3ec9008c13ea9008c13e99060413e69008c13e5901a3d3dc9008c13da9008c13d99008c13d69008c13d5904ebd3ce9008c13cd9022fd3bc9008bd3b39008bd3ab9008bd3a790578139e9008bd39b9008bd3979008bd38f90348137c90577d379904ec13739008bd36b90603d3679008bd35b9008bd357904ec134f90347d33e90230133d901a4133b901a41337901a4132f903d3d31f96e77cfe430577cfc4405780fc140dabcf7c5189c0f7a510680f79536afcf765189c0f7550dabcf7351fb80f6631fb80f65338540f5b117840ee6317840ee5302bbcedc629040edb10f4fceda6094bced9610f3ced66094c0ed3610f40ecd60f500ecb602bc0ec7616f7cec6416f80ec342cd80ebb117840de6317840de5329040ddb10f500dc640f4fcdc3406900dbb1166c0d7e50d1fcd7d503d3cd7c70e37cd7b52cd80d7b1120c0d7a709d80d79715540d77501a40d7670c07cd757117fcd737120c0d6e70c07cd6d70c07cd6b709d80d6770ec3cd67321e7cd5e7120c0d5d701a40d5b7120c0d57703d3cd4f77737ccfb1117fcce731fb80be631fb80be5334800bdb116f7cbc6416f80bc3429040bbb115540b7e50e37cb7d50d1fcb7b529040b7b1166c0b775117fcb67338540afb10ec3cae7321e7cade601a3cadd601a40ad7621e80acf602bbca7c816f7ca7a810f3ca798120bca7680117ca7580af00a738120bca6e80117ca6d80aefca6781783ca5e801180a5b801180a57810f40a4f817840a3d8120c0a3b8120c0a37816f80a2f802bc0a1f803d3c7db1120c07c64120bc7c3416f807bb1008c077e5008c077d5008bc77b5008bc777502bbc767316f7c6fb1227406de601a3c6dd601a406d762273c6cf603d405fb11c7005f8a008bc5f4a034805f2a034805eca094bc5eaa071bc5e9a02bc05e73118005e6a07a7c5e5a034805e3a071bc5daa0577c5d9a07a7c5d6a008bc5d5a04ec05d3a034805cea04ec05cda04ec05cba0347c5bca071bc5baa0577c5b9a022fc5b6a008bc5b5a07a7c5aea008bc5ada04ebc5a7a1180059ea0603c59da04ebc597a0347c58fa008c057e7008c057d7008c057ca08bfc57aa071bc579a071bc576a06040573a008bc56f7071bc56ea008c056ba04ebc567a008bc55f7094bc55ea008c055ba008c0557a07a8054fa0348053ea071c053da0578053ba05780537a071c052fa1c6fc4fca008c04faa0347c4f9a0347c4f6a094c04f5a117fc4f3a071c04eda07a804eba0347c4e7a034804dea071c04dda023004dba07a804d7a117fc4cfa008bc4bea08c004bda071c04bba071c04b7a094c04afa0347c49fa1c70047ea008bc47da0348047ba0347c46fa008c045fa1c6fc43fabb07c3fb171c003f0b022fc3e8b1c6fc3e730d2003e4b0d1fc3e1b0d2003d8b252fc3d4b1c6fc3d2b1c6fc3d1b460003ccb1e9fc3cab08bfc3c9b0d2003c6b1e9fc3c5b460003c3b1c6fc3b4b15dfc3b2b15dfc3b1b1e9fc3acb022fc3aab022fc3a9b13b003a6b022fc3a5b180fc3a3b0d20039cb13b0039ab13b00396b13afc38db13afc38bb0d1fc387b1067c37f50d1fc378b1c6fc374b15dfc372b15dfc371b08bfc36cb022fc36ab022fc369b1e9fc35cb022fc35ab2df00355b02300353b13afc34eb0460034db0460034bb13afc347b4600033cb180fc33ab02300335b41a00333b13afc32eb0460032db0230032bb0d1fc31eb13afc31db180fc317b4600030fb023002f8b22ffc2f4b1c6fc2f2b1c6fc2f1b1c6fc2ecb181002e6b023002e5b13afc2e3b1c6fc2dcb023002d9b023002d6b302002d5b046002d3b13afc2ceb046002cdb046002cbb13afc2c7b252fc2bcb023002b9b023002b6b302002b5b023002b3b023002aeb302002adb2df002abb1ea0029eb0230029db022fc297b1e9fc28fb1c70027e8008bc27d80d20027cb0348027b81c70027ab08c00279b15e00276b02300275b0347c26f815e0026eb0230026db008c025f81c70025eb022fc25bb022fc257b08bfc24fb1c6fc23f81c6fc23db15dfc23bb15dfc237b1c6fc22fb0d1fc21fb71bfc1f8b023001f4b0d1fc1f2b0d1fc1ecb253001eab1c7001e9b45ffc1e6b1ea001e5b0d1fc1e3b1c7001dab15e001d9b1ea001d6b023001d5b13afc1d3b0d1fc1ceb13afc1cdb13afc1cbb0d2001bcb1c7001bab15e001b9b08c001b6b023001b5b1ea001aeb023001adb13b001a7b45ffc19eb1810019db13b00197b0d20018fb022fc17cb2300017ab1c700179b1c700176b180fc173b1c70016eb022fc16bb13b00167b2530015eb022fc15bb022fc157b1e9fc14fb0d1fc13eb1c6fc13db15dfc13bb15dfc137b1c6fc12fb71c000fcb022fc0fab0d2000f9b0d2000f6b252fc0f5b460000f3b1c6fc0edb1e9fc0ebb0d2000e7b0d1fc0deb1c6fc0ddb08bfc0dbb1e9fc0d7b460000cfb023000beb22ffc0bdb1c6fc0bbb1c6fc0b7b252fc0afb0d20009fb71bfc07eb0230007db0d1fc07bb0d20006fb022fc05fb71c0003fb
set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000000 in
def check_nextt2 : Checked (transition false t1 t2) := ⟨trans_eq (by decide +kernel)⟩
theorem nextt2 : transition false t1 t2 := check_nextt2.valid
def t3 : Pairs := load 21 18 397 0x8c1f690407a83ec9860aeffd8a080460fb0a88045ff614406903ec2480117fd8450045ffb04900461d2586008c3a4a8c01187494980460e9263008c1d24a6008c3a492c02307491980230e922b00461d243602303a3488181074689008c0e8d0a008c1d156301183a2aa60347f44f140460e89d2808c1d13950c083a26ca0230744d54068fe899a841a1d0d630833fa1aa6068ff42b481c6fe85320117fd0a54071bfa1468068ff41b4808bfe82d30045fd059602bbfa0acc022ff41558022fe829b03481d04e602bbfa09ac045ff412d8023090be400d1f217a8008c242f300347c85da0023090bac008c12173801a3e42dd00118485b60046090b5c008c121678022fe42bd001184856e0023090abc00461214f806902427d0045fc84f60068f909dc00d1f2137801a3e425f001184847e00460904fb03480fbc8306901f72820d1fbee28c1a3f7dc498045ef694407a7ded2480117bda4502bc07b341008bef655107a7dec9c60f4fbd934c23007b1490301ef616401181ec2a80c07bd84d01ea075e81815deeb2c50af01d64ca0577bac8d4275f7569184ebeead130af01d53c815dfbaa6d0419f7535906040ea533071bdd45ca07a83a8b540f507515a838deea2750577dbc4840aefb784c415e06f0290117ed25c6008bda4b2c0118349598022f6929b04ebed24e6008c1a49ac045fb491d82def689f28045ed13d5008bda276a16f7b44dd441a06853a00d1ed05e604601a0bac0af03416d81180682bb00d1ed04f60577d7c4840aefaf84c415e05f0290347ebbb41069017716615dfadba08022f5b4b20045eb693407a7d6cea202302d9a48117f5b27985780b61740118157e82022faaf2cc022f559728045eab2d5008bd5656a0117aac9d408bf5569981a40aa2f502bbd3978e0117a72e9c022f4e5cb8045e9cb67008bd396ae022fa72cdc022f4e55b8045e9ca770af01393ce0117a726dc022f4e4bb815de9c8f70578134fcc0aefa69bd81c6f4c5f381ea098bd7034813176e0690262ddc0f504c57b838de989f70af00fc48415e01f84c42bbf3f029041a07bca30833cf792620cf9ee9c815e03b74103d407696407a80ed26811801d9d443d3f3b34906040764f30577cec2e802301afd04045f35e59841a06b2e50833cd64ea20cf9aa7d0045f2dfa0808c05bcb30347cad2e80d20149798045f292eb0117e525b60117ca4aec0d201493d83020289fa82bbe505f60118077e82022f8ef2cc0d1f1b4ba008be2b2f50af003ed0a1a4007d914347f0fb128577e1f6150d2003a70e117f874d1c577f0e993811801d3170aefc3a58e045f874a9c4ec00e9338117e1d2370d2003a38e275f87465c08c00e8ab8af001d1370d1fc3a1ce15e007435c23000e85b868fe1d0770f50025f120d1f84bd244ebf097948118012f19068fc25d92046004baa408c00974c8c08012e690230025cb20d1f84b72408c0096d48118012d990230025ad2046004b5644ebf096748118012cd908bfc25792045f84ace408bf0955c8117e12a7915e00253d2045f84a6e408bf094bc8117e128f90d20024f922bbf849e644ec00939c8117e126b9180fc24cf2045f8496e408bf092bc89d80124f90d1fc247d21180048f641a40091dc834801237906900245f21e9f8487e4690007dd20c07e0f6c5023001ed4a045f83d954604007b1a811800ebc6068fc1d74c046003ae5822ff075b3011800eb361a4001d5cc117f83ab581a3f0755b011800ea760af001bc4615df83784c1a3f069e3857800d3a7046001a72e15e0034d9c1180069ab834800d2e7045fc1a56e08bf8349dc1a3f068eb8577e0d1b70aefc1a2ee0d200343dc2bc005f118577e0be130d1fc177c81a3f82eed0578005b72834800b6d5068fc16d6a2bbf82d9d41180055fa0347e0abe602300157ac08c002aed808c0055bb0347e0aaf60230013f900d1f827ea008c004fcc0347e09f680230013eb008c0027ce01a3f04f740118009ed80460013d7008c00279e022ff04ef40118009db80230013af004600273e0690004df4045fe09bd8068fc137700d1f826de01a3f04d7c01180099f815dfc0fc462bc001f84e904003df25207e07bb40aefc0edca0d2001db541a3f03b5a8578007675046000d7e8f0a001af99e13f0357b022fe05bf40aefc0a7ce0460014f5c08bf0297b85780051f704600077e808c000afd9b58000fc50045e01f4a3480003e541067807c6808bf00f65143be01eaa0dabc03d348d180079a838df00f2d00d1e01dca2903c03b541a3f807668aa9f00eb5045fe01d5a071c003a7466d00073a808bf00e6d038e001cba068fc0379450ef806ea8324f00dcd1a85e01b6a0833c036b42aa8006ce8a1df00d750347e01ada071bc034f4abb80067a8347f00ced0aa9e019ba071bc032f40460005f289faf00bd5038de0179a26d3c02ed41a40005ce89b4f00b7503480016ba0230002cf44fd78057a820d000add046000157a0e380029f46d60004fa81c70009ed064a0013ba0d200026f41b58004be820d0008fd324fe00fca36afc01f341810003da89fb0007ad2aede00f3a26d4001db450f0003ae8cd9f0073d0603e00dea26d4001bb46a180036e8aaa0006bd2345e00cfa27ec0017b450f0002ee8a410005bd143c000afa347fc013f4c940001fa808bf003ed03480007ba01a4000ef40460001be80230002fd36afe003fa
set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000000 in
def check_nextt3 : Checked (transition false t2 t3) := ⟨trans_eq (by decide +kernel)⟩
theorem nextt3 : transition false t2 t3 := check_nextt3.valid
def t4 : Pairs := load 24 20 131 0x8c0fb48420577ffb2621008c0e92164008c0e92154008c0e92134008bfe8d2420833fe8d13102bc0e8d052008bfe8ab21008bfe89ca3008bfe89c9301a40e898b30117fe8525204ebf7de421008bf7b4852057807b27210577f75e821023007590b30690075692101a3f692174008bf689cb3023004e42f508c000fb2620347f0fb0a3034800fb0930347f0e8d23034800e8d13023000e8ab2057800e89e4023000e89d4057800e89b40347f0e82e5034800e82750347f090be7034800909f70690007de420d1ff07dd31068ff07dc520348007b4a30347f07b49308bff07b27208c00075e820348007596403480075934068ff0757510d1ff0756920f5000754f3068ff075174034800692e50347f0692750d1ff0689f40348004e5e60348004e4f607a8004d3f5068ff04c5f60dac000fb440dabf00fb140dac000e9c6071bf00e9a614c7f00e996068ff00e96614c8000e9360690000e8d6071c000e8b60dabf00e8760c0800097c8094bf0097a81553f0097980833f009768143c00097380833f0096e8143bf0096780833f0095e8155400094f8083400093d8083400093b808340009378094c00092f80c07f0091f80d1ff007de30d200007dd30dabf007b640dac0007b340dabf0075e5008bf0075d5008c00075b50dac000757508340006f91008c00069d6008bf0069760e37f004fe70117f004fd701180004ef70e380004df74d1bf003f919b500003df371c000035f515e000017e8011800017d8023000017b8022ff0016f80117f0015f815dff0013f86b300000fc90117f000fa92f080000f991b580000f692647f000f5925300000f390347f000ee92417f000ed921e7f000eb92f080000e7924180000de92417f000dd93137f000db921e7f000d7925300000cf90577f000be92647f000bd92417f000bb92417f000b792647f000af92f0800009f9a0c7f0007e90577f0007d9241800007b90347f0007791b5800006f90117f0005f96b3000003f9
set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000000 in
def check_nextt4 : Checked (transition false t3 t4) := ⟨trans_eq (by decide +kernel)⟩
theorem nextt4 : transition false t3 t4 := check_nextt4.valid
def t5 : Pairs := load 23 22 37 0x11807da421008c03a48598045ffd1a484022ff0fb48400d2007d93101c7003ec290045fe1d2590022ff0e9268038e00746920069003a27980e3801d05d0008c0090bec0275f83ef21013afc1ed290034800ebd0402bbf075966015df8349740022fc1397a808c0001f68c045ff00fb26023000074e50117fc03a6a808c0001d2d4045ff00e8ea0117f804be7008bfc025eb804600012bdc023000093ee09d80003ef202bc0001d7a004600009fda56d40000fd0046000007d800af00003dc00577e001be008bff000bf12b69f8003f8
set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000000 in
def check_nextt5 : Checked (transition false t4 t5) := ⟨trans_eq (by decide +kernel)⟩
theorem nextt5 : transition false t4 t5 := check_nextt5.valid
def t6 : Pairs := [(1015,4838400)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000000 in
def check_nextt6 : Checked (transition false t5 t6) := ⟨trans_eq (by decide +kernel)⟩
theorem nextt6 : transition false t5 t6 := check_nextt6.valid
def t7 : Pairs := [(502,19353600),(4853,-4838400),(7475,-4838400),(8033,-4838400)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000000 in
def check_nextt7 : Checked (transition true t6 t7) := ⟨trans_eq (by decide +kernel)⟩
theorem nextt7 : transition true t6 t7 := check_nextt7.valid
def t8 : Pairs := [(245,33868800)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000000 in
def check_nextt8 : Checked (transition true t7 t8) := ⟨trans_eq (by decide +kernel)⟩
theorem nextt8 : transition true t7 t8 := check_nextt8.valid
def t9 : Pairs := [(116,135475200),(1203,-33868800),(1857,-33868800)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000000 in
def check_nextt9 : Checked (transition true t8 t9) := ⟨trans_eq (by decide +kernel)⟩
theorem nextt9 : transition true t8 t9 := check_nextt9.valid
def t10 : Pairs := [(51,406425600)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000000 in
def check_nextt10 : Checked (transition true t9 t10) := ⟨trans_eq (by decide +kernel)⟩
theorem nextt10 : transition true t9 t10 := check_nextt10.valid
def t11 : Pairs := [(18,1625702400),(289,-406425600)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000000 in
def check_nextt11 : Checked (transition true t10 t11) := ⟨trans_eq (by decide +kernel)⟩
theorem nextt11 : transition true t10 t11 := check_nextt11.valid
def t12 : Pairs := [(1,6096384000)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000000 in
def check_nextt12 : Checked (transition true t11 t12) := ⟨trans_eq (by decide +kernel)⟩
theorem nextt12 : transition true t11 t12 := check_nextt12.valid
theorem trace_nz : ¬ cert traceList 0 := by
  apply trans_nonzero nextt1
  apply trans_nonzero nextt2
  apply trans_nonzero nextt3
  apply trans_nonzero nextt4
  apply trans_nonzero nextt5
  apply trans_nonzero nextt6
  apply trans_nonzero nextt7
  apply trans_nonzero nextt8
  apply trans_nonzero nextt9
  apply trans_nonzero nextt10
  apply trans_nonzero nextt11
  apply trans_nonzero nextt12
  exact scalar_leaf 6096384000 (by decide)
theorem candidate_nz : applyM candidate ≠ 0 := by
  intro hz
  apply trace_nz
  have h : applyM (traceSc candidate) = 0 := by
    funext l i j
    have hu : ∀ k : Idx, candidate k k vacuum l = 0 :=
      fun k => congrArg (fun F : G => F l k k) hz
    change (sc (Matrix.trace candidate)) i j vacuum l = 0
    rw [sc, Matrix.scalar_apply, Matrix.diagonal_apply]
    split
    · change (∑ k, candidate k k) vacuum l = 0
      rw [sum_R]
      simp [hu]
    · rfl
  exact h ▸ witnessTrace

def sxA : Pairs := load 19 21 926 0x3a047da0708d03fd90703a03fd88708d047d8471489ff48a905043f48990a633f48690769074859048f07483908f2074709039e8746891b8a4746491850bf46290c2c87461902277f45890477ff454901e03f4529041a3f451905cbbf44c90fa00744a90b8107449917a1ff4469030e7f4459003ac7443903233f438913caff434904403f432911207f43192b0cbf42c91c5f0742a9109447429919f9474269028e7f42590a55bf42391cef8741c91c38ff41a905618741990e58874169000f0741590e8307413903b74740e90aab3f40d911c73f40b908d047407904427ca27b0f783ca1eb00fdfca1db0a5fc4a1bb0426fca17b01f6fca0fb0b837c9f0b0b97849e8b0030bc9e4b07f1fc9e2b0cd23c9e1b0030bc9d8b027d7c9d4b0d71049d2b01b9849d1b0bdffc9ccb0f30849cab1311849c9b01057c9c6b01effc9c5b16abbc9c3b0694049b8b1300049b4b0c5cfc9b2b04e7849b1b0bc8849acb1f7e7c9aab14a83c9a9b0b46449a6b0492bc9a5b18ff049a3b046d7c99cb06a7bc99ab0baffc999b0fb684996b03d37c995b0609fc993b109efc98eb09f2c498db2541c498bb0b77fc987b037f3c978b01a284974b083884972b023004971b0a038496cb10e43c96ab00b17c969b017e04966b02bc04965b118c44963b0206fc95cb00cebc95ab02bc04959b000f7c956b00b404955b0719bc953b044cc494eb080e7c94db073b7c94bb067084947b0e27bc93cb1c670493ab11a344939b0b98fc936b0702bc935b20147c933b16bbc492eb07247c92db18f37c92bb10d884927b198afc91eb06878491db19cf8491bb07da04917b0ef87c90fb06983c8f8b079d7c8f4b059a048f2b0b66448f1b11aefc8ecb1623c48eab1259048e9b06c7448e6b04b57c8e5b0259c48e3b1216848dcb0ff5fc8dab0e913c8d9b050afc8d6b09fbc48d5b014bc48d3b0365bc8ceb0883848cdb17c0bc8cbb0677848c7b05d2bc8bcb1711448bab06f1048b9b2454fc8b6b06cb848b5b0f3f048b3b0abbc48aeb0949fc8adb186abc8abb05817c8a7b0e424489eb0c31bc89db0bcf3c89bb011884897b0f97c488fb09650487cb14517c87ab14e47c879b0d0444876b0460fc875b039e44873b14e8bc86eb07a0c486db190a0486bb1814fc867b0f218485eb04033c85db0bf40485bb030e7c857b003ac484fb01780483eb0aab8483db08afbc83bb071344837b09ed4482fb08d03c81fb0c707bef062f1c03ee8603437bee462f1bfbee260fb403ee1603a03bda2703a03bda170c7083d98708d043d92708d043d917052ffbd8c703a043d8a703a043d89708d03bd86708d03bd8570fb3fbbc84148a03ac58155203ac3809ee03ab880ff07bab4820857bab2803577bab1812047baac80fb403aaa805a003aa9836f603aa680ad47baa5802fa7baa38005e83a9c801a1fba9a81ee303a99828ef83a9680c9bfba9581362fba9382bcc7ba8e8146e03a8d80e497ba8b8037efba8783d847b7c8408127b788524fc8378452899fb78250724fb781529d7036e830a64fb48790745bb47890c393b4749157f434729001c43471911afc346c9174cbb46a92be03b46990590bb46692219bb4659163f43463910843b45c910a0c345a90aa0bb45990fa1c345690b91c3455908c33b45390a168344e908048344d909947b44b911a5834479250b8343c9073d8343a901b1fb439910467b4369276b03435911338343390f02bb42e927b24342d910d63b42b915e53b427912c63b41e917b4bb41d91a1bc341b925babb41790feb0340f90fb402fc8419e542f8850d3ebaf84517283af8250ffbc2f8150946c2ef1615ec3aeec61f67faee962bbd3aee83192fc2ee6606383aee560fb402ee362bbd3ade8319f582dcc436f5fadca43167fadc943ce07ad9c7347682d9a733357ad9973aaec2d967057ac2d9571be77ad9374001bad8e751b9c2d8d7353202d8b73a6d3ad877541102be830243fabcc40fb3fabca406a502bc943a0302b8651216fab8552f9a82b8355e37fab762008b3aaee60546c2aed60207faaeb6383d7aae930384c2ae76048782acb40bd442abc80d70faabc10442c2aba8158cbaab9817b7baab68155c42ab581d1d42ab38046c7aaae8016582aad80207faaab812d3faaa78021042a9e81389baa9d80235c2a9b802b8baa978149382a8f802a60270fa098c826f8a0fbe7a6f4a0a90826f2a06f4026f1a0411ba6eca06c0426eaa0774ba6e9a0d43c26e6a11abba6e5a085d3a6e3a01637a6dca106c3a6daa06733a6d9a07d2fa6d6a2032826d5a00d5ba6d3a0408026cea1815026cda10eb3a6cba043f7a6c7a00f1426bca083b826baa0a74fa6b9a166d3a6b6a1198426b5a0fda026b3a00bf426aea0182c26ada00c3826aba06893a6a7a0dcb4269ea1d97ba69da083d4269ba0cc6ba697a0e1d0268fa0ab60267ca12ac7a67aa07dc82679a162a82676a17547a675a182b7a673a14b97a66ea039a8266da19398266ba178e02667a07cf8265ea12d8fa65da20634265ba06837a657a150f3a64fa0149fa63ea14008263da16a13a63ba084b02637a0a993a62fa06390261fa14fe81fc8411d2b9f88517bdb9f8453fc241f82508d6b9f8153b8a79f68317a6f9ef16224b81eec632d9f9eea6224e01ee966bc1c1ee834d91f9ee6630a681ee561303f9ee361bf239ecc421af81eca4096801ec9455c981eb6226d079de831ab639dcc42454b9dca4192839dc9426b879db62394041d9c740e6f9d9a726c501d9973aaeb9d967057ab9d957131741d9374531c1d8e74c89b9d8d738d239d8b7433d81d87730ceb9d8650979c1d855285bb9d835215ff9d76219ca79d6a31aa341d6931e2679d5c11ab739be83005fb9bcc404ecb9bca4101939bc94086381bb62159c01b8650f59f9b855286e01b8358140f9b7620d4ac1b6a3017e01b69375e139b5c101f7f9af622e8501aee6284979aed61ccfc1aeb6157f41aea310e381ae93015d01ae7660da01adc1049941acb42af9f9abc8d12c01abc11717f9aba8354601ab980ac741ab685c94b9ab58114341ab38047d79aae8070c79aad8415581aab8178ac1aa783bc841a9e8595541a9d870c6b9a9b828ff81a9784d5639a8f8721339a7c1534e019f620bd8399ea300fbf99e938993419dc10fda019cb43289f99bc13b8a797e830a11b97cc40d6c797ca40adb017c942155017b6230ceb978650979c17855285bb978351704797762092b3976a3539e81769332500175c10c114173c11817816f622f9b816ee64cf6796ed606c0416eb60ed5f96ea32b54f96e932e92816e76195c796dc146b7f96cb42219016bc133523967c127d6795f620769015ea31aa3415e933250015dc141c3b95cb4b4a2395bc10a1cc159e715414159d726fbf959b7162b415977074cb958f723ed8158751e267957c14c0e014fc1148a014f72095bf947c907657947a91fae41479901883947690262f947591a25794739080d0146e90649c146d923ac4146b90ad581467903873945e90fa1c145d906e1f945b900d2814579150b7944f902e34143e92d60f943d910023943b909a401437900ef7942f913178141f91f68013f62134cb93ea310d3f93e935a2fb93dc1124d013cb41e63b93bc10442813b723858c13875205d4137c102eaf937722352412fc10504412f72266d80fe83213c38fcc4178e00fca415dd00fc94055878fb6241f200f9c111fe80f8650e7d80f8550750f8f835806700f7620bdcf8f6a322d7b8f69302b4b8f5c1d1a0b8f3c1126480f3723ecff8ef62008b38eee6070b40eed6004378eeb603d378eea31ca878ee93000438ee762afa78edc14fd8b8ecb48c7178ebc100fe00eb7280ca80e7c1017500e772222ef8df62045e40dea3102a80de933708b8ddc1220100dcb4da4980dbc10a5fb8db72067c78d9e711a0f8d9d7336c80d9b7162b38d977021cc0d8f74fb0b8d8754db078d7c1157f38d772296340cfc10a6340cf721a0f78bf620cc440bea309fb40be931dd780bdc1006cc0bcb43708b8bbc1042700bb724fb0b8b87513c680b7c10ed600b7723c0c40afc10768f8af72063838aef609fd00abe8068080abd80c00f8abb80534f8ab78034f80aaf80296f8a9f81504c0a1fb0331009fc103a0409f8b0373009f72012cc09f4b048f009f2b041e809f1b03a3b89ecb0769009eab0ed5f89e9b0a63389e6b157f409e5b0174f89e3b02ec409dcb0504389dab02eb009d9b1489f89d6b0428389d5b1359409d3b0d6d009ceb0fa9389cdb11dbb89cbb1831409c7b0cf4789bcb0788f89bab03b7789b9b0e4e409b6b0f49f89b5b0556009b3b0868b89aeb13ee409adb2744409abb1f91789a7b17468099eb0fa88099db1ae03899bb035378997b13bcb898fb015cf897cb04e44097ab028600979b0cb4b8976b042140975b079b40973b00bcf896eb047bb896db072e8096bb14fa38967b09020095eb04214095db195b7895bb04c6b8957b134a8094fb014ef893eb06873893db0621f893bb12ea80937b0270f892fb0922c091fb0a3c008fcb07ef388fab055dc08f9b1798008f6b0b79788f5b2782f88f3b0256c08eeb02ceb88edb13b4f88ebb12b3808e7b1713788deb05cf788ddb34d7808dbb0abdf88d7b03a6f88cfb075f788beb02e6808bdb0057788bbb0ba0408b7b02f5808afb01dec089fb02378087eb01978087db09498087bb07cec0877b022b0086fb0b6e3885fb0ba3f883fb3408f87f620d21807ea30089787e93038df87e0c152d807dc10011807d0c792d007cb40011787c1c63b2007bc10adb387b720068f87b0c431b4078750068f8783c29c30077c10c107877725890f86fc104bfb86f720069006f0c1e2ff86ef600690060fc2993785fc10a6ac05f720011785f0c03a03859f703a04047e9012cc047d903a3b847b902ec4047790cf47846f9015cf845f900c30044fc0a3c0043f95412f843ec33490043dc1fc80043bc00c300437c2e5df842fc2e1f8041fc103ef83fc12428783f720af2f83f0c04c4783e8c123bf83e4c1079f83e2c07dc003e1c0ef8003d8c1da3f83d4c3b58003d2c109c003d1c298d003ccc55fcf83cac297ef83c9c05d4003c6c03f8003c5c3de1003c3c0bb0f83b8c1411003b4c0babf83b2c110a003b1c5228003acc10a1003aac110af83a9c4d64f83a6c17f0f83a5c3e45003a3c35b3f839cc3ea50039ac058ef8399c476f00396c09ed00395c2d4ef8393c60c4f838ec258b0038dc1b950038bc40c3f8387c336900378c1e2400374c0ede00372c14c1f8371c3938f836cc3d280036ac0a4ef8369c1557f8366c4b4100365c5284f8363c21a30035cc4fb8f835ac0fd5f8359c9d10f8356c02cff8355c30ed00353c7e460034ec29c1f834dc05820034bc293500347c5d19f833cc3ea1f833ac019600339c6b8100336c45b4f8335c0653f8333c0d4e0032ec04d30032dc54c90032bc1faef8327c4ef30031ec537a0031dc5284f831bc280900317c43eef830fc0585802f8c1390f82f4c0a17f82f2c0a38002f1c32d3002ecc1084f82eac2777f82e9c1e6cf82e6c08f2002e5c2f9e002e3c02f4002dcc11ef002dac31a7002d9c1cb9f82d6c02cff82d5c44b0f82d3c53e9002cec455ff82cdc2b8df82cbc332b002c7c2407f82bcc1084f82bac051f002b9c656e002b6c02cff82b5c6b5cf82b3c131b002aec02cff82adc02cff82abc1959002a7c4d29f829ec08f20029dc4d0d0029bc0884f8297c11980028fc053c0027cc1a1d0027ac017200279c188800276c04c300275c251600273c4ba9f826ec0d6f0026dc0e65f826bc188ef8267c09c40025ec27d3f825dc1afd0025bc01faf8257c07a10024fc248af823ec2db80023dc0ebe0023bc058df8237c05fbf822fc0ceff821fc2c7df81f8c1fce801f4c1576f81f2c1076f81f1c5ec8f81ecc2de6001eac6928001e9c9e0c001e6c35d9f81e5c50a0f81e3c095af81dcc0b3b001dac11edf81d9c4ed4001d6c04c3001d5c48c1f81d3c4acdf81cec4591001cdc4c12001cbc6348f81c7c5cb7001bcc173e001bac0a8c001b9cd35df81b6c316e001b5c5b5d001b3c2af8001aec50b9f81adcab68f81abc6e2b001a7c0e9c0019ec50a0f819dc21e3f819bc02ccf8197c92c00018fc1d6c8017cc0b99f817ac07f2f8179c015e00176c10e0f8175c08ba00173c2e80f816ec0fc70016dc2c38f816bc2ba500167c0bd5f815ec10e0f815dc60a80015bc1fb100157c46ecf814fc077af813ec1b340013dc325e0013bc2243f8137c02b00012fc2711f811fc054ff80fcc066f780fac206bf80f9c24bcf80f6c0144000f5c5b3a000f3c1f3af80eec2674000edc4523000ebc4e17f80e7c0914f80dec3277000ddc3b60f80dbc3b90000d7c2f5ef80cfc2dca800bec1220f80bdc1dc8000bbc0286f80b7c326ff80afc04f7f809fc2b020007ec1eb27807dc5c62f807bc2248f8077c63f40006fc0a4b8005fc041d0003fc
set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000000 in
def check_nxA : Checked (transition false ((projList).take 491) sxA) := ⟨trans_eq (by decide +kernel)⟩
theorem nxA : transition false ((projList).take 491) sxA := check_nxA.valid
def sxB : Pairs := load 19 21 1082 0x237874e09075f7f4d0917137f4c890256c74c491798074c2907ef3f4c19014eff4b090902074a8900bcff4a490cb4bf4a2904e4474a1917468749890868bf49490e4e4749290788ff49190d6d0748c90023bcbe0b02973cbd0b18e2bcbc8b089244bc4b16fe84bc2b07b104bc1b013e04bb0b0c9c04ba8b00a1c4ba4b0771fcba2b048844ba1b0bd7c4b98b0ee3fcb94b0ed844b92b0c9dbcb91b138604b8cb1148bcb8ab099cfcb89b16ce7cb86b0050fcb85b081b04b83b09c484b70b00abfcb68b089104b64b0c977cb62b06ccfcb61b11bb44b58b07ec3cb54b1829fcb52b043844b51b0ae93cb4cb0b0e44b4ab03f1bcb49b022e7cb46b043844b45b01fcc4b43b24affcb38b00b344b34b087904b32b142844b31b1b8abcb2cb2ada44b2ab142e84b29b16d73cb26b0c5b7cb25b02a2fcb23b18d244b1cb13047cb1ab11643cb19b123084b16b0130bcb15b047b84b13b142844b0eb0d7684b0db1a49fcb0bb041dc4b07b033c04af0b017f04ae8b016384ae4b03af7cae2b0b6dfcae1b01e83cad8b007ec4ad4b06bf3cad2b09f504ad1b0623c4accb039984acab035bbcac9b09457cac6b0130bcac5b005c7cac3b0465fcab8b022144ab4b13433cab2b023c7cab1b06563caacb00b404aaab00b404aa9b1ad744aa6b00b404aa5b0147bcaa3b0ccabca9cb0ae384a9ab115804a99b112c44a96b00b404a95b0c69bca93b0be77ca8eb023c7ca8db09de04a8bb028dfca87b10fbc4a78b0a023ca74b14a144a72b14de7ca71b07ebc4a6cb15323ca6ab0134bca69b019504a66b116d44a65b00657ca63b0a4d3ca5cb01607ca5ab0a7084a59b0c3b3ca56b00b404a55b03f584a53b14a144a4eb12d03ca4db0293c4a4bb053084a47b103104a3cb06e53ca3ab0962bca39b0b53c4a36b027b3ca35b0163c4a33b0f913ca2eb05fc44a2db0442c4a2bb053003db070c707bda4700aa03af08027683ae8825fd83ae481b4ffbae281064fbae1813037bad88059ffbad4812ae83ad28089a83ad180ba5fbacc8242a03aca80d2bfbac982a59fbac680ae87bac58027afb4f09083b834e891f5b7b4e490b36034e290b58fb4e190954034d8911e9834d491ca67b4d291af2034d190d1b834cc90465834ca91886034c990816834c69013e034c5914727b4c391bd63b4b891e3fc34b4903f5c34b291514434b19155ac34ac904223b4aa919763b4a9902243b4a690901bb4a590d97434a39393a3b49c90b2e4349a9101abb499909dabb49690879c3495919d73b49390dc90348e905267b48d926c68348b91155baef8607da02ef461dc642ef260ae87aef160f9882dcc41fd47adb87271dc2db4733553adb2728f8c2db1725f5c2dac7057ac2daa721c73ada970e5882da671b8efada57118142da370460fabcc40a4982b8c50262fab8a5578bfab895040ffaafc6029342afa6165742af9602fa82af8805d1faaf66088b7aaf481540baaf36143e82af28053c02af180564baaec80d823aaea8383d7aaea30abd42ae980ba4baae680a32baae580caec2ae3811f582adc811197aada803a6faad9805d1faad680e9bfaad381ed142ace80b2c82ace4029ebaacd80f033aacb80772c2ac7808ac7a7f0a0c84827e8a1ff6027e4a1141fa7e2a0c52fa7e1a01033a7d8a0faa7a7d4a0b52427d2a036ec27d1a23ecba7cca27ee027caa07377a7c9a0fe7ba7c6a0ce7c27c5a01ea027c3a05d3427b8a01c4827b4a14603a7b2a0065c27b1a173cba7aca107e7a7aaa0ee0027a9a1a28427a6a0442ba7a5a091f827a3a2b278279ca1873fa79aa000a82799a1cd682796a20de7a795a084602793a16787a78ea0e4f0278da00288278ba08c1fa787a12347a778a065b02774a186c02772a0a3702771a12c0c276ca19723a76aa00653a769a26383a766a0a9c3a765a1ae8c2763a0ad68275ca095cba75aa0b34c2759a00c37a756a181b3a753a1e570274ea08277a74da11ddba74ba0e1782747a1c73ba73ca2f440273aa0aae7a739a0df5ba736a115ec2735a0d44fa733a234c4272ea03323a72da086cfa72ba0fb9ba727a26dcba71ea04f54271da07bdc271ba114ac2717a3cf201ef861b8cf9ef4638fb01ef262488f9ef161ef341ecc40516f9dcc4170441db87237d79db472e2541db272e28b9db171d2579dac7057ab9daa721c741da9701e7f9da6727ff81da570de0f9da372a89b9d8c5192dc1d8a5610cc1d895346dc1d6a3091479bcc416f001b8c5005a01b8a52daaf9b8950bccb9b6a30bc8b9afc62c05f9afa6225ff9af9635d981af88053041af66138b41af562d6341af481d0b01af360bde39af280a0839af180317f9aec8210179aea8049bb9aea33abf79ae98088341ae683df841ae5834f8b9ae38352ab9adc80e1e41ada82657b9ad9834cf79ad6804be79ad58399c01ad382013c1ace8121cc1ace406ebc1acd8133141acd44f6441acb8290d79ac78010181ab720adc419ea3173c019ce4022b819cd42720019b721b53c17cc42a89b978c5192dc178a5610cc178955cc9c176a337e7b96fc6170cf96fa600aff96f962af3c16f66138b416f5606d1f96f361c7ef96ea330fd016ce40178016cd4187ef96b722720016772133a415ea319a9c15ce41331415cd40fa1815bc71068415ba74308415b97187ef95b72392f795b673661f95b570f92c15b370f09015ae73188f95ad72a66b95ab74293015a7721360158e5104ff958d53cb47958b501018157721fd38156b30a03c14f890ade014f72010cb94f4902c4b94f291127394f190e82f94ec91b56f94eb301cc014ea917f7014e9909e2014e692a49014e5907a0794e3910b2c14dc90670f94da91108394d990190394d692112794d591c60c14d3918bb794ce914deb94cd912d5794cb901eec14c7901cab94bc904cb814ba91902814b9902f7f94b692d1b794b590efeb94b3906ed394ae90ab7394ad902f7794ab90eec814a791e720149e92edb4149d9110f3949b925ac0149791a777948f90278c13ea30541013ce407d9f93cd44cdef93b722bb7c138e52cf23938d54f6d3938b502eb0137722b54f936b31a9fb92f72017e012eb32f1bf92cf4038540fcc433da00f8c5305278f8a53ce278f89516fab8f6a32a7bf8f3720086f8efc600cec0efa61109c0ef96079678ef660ff338ef3618d4f8eea313b3c0ece411b938ecd41a7e78eb724aeb78e772268280e6b30bcc40dea314f500dce407da00dcd40fa178dbc70797f8dba73a37f8db971ffb40db72358f40db6732c1c0db570a62b8db3717d938dae728b8c0dad72a66c0dab74f0378da77422ab8d8e53ffcc0d8d551dec0d8b509e8b8d77204c0c0d6b33f1340cf72017178ceb314a0c0ccf402c8f8bea312d3f8be4b08d040be2b12f7c0be1b12d400bd4b11c738bd2b0862b8bd1b227fb8bce411b940bcd40d7000bccb0aab38bcab0f0ac0bc9b03b740bc6b1109b8bc5b11bef8bc3b08d040bb8b0426f8bb7208d038bb4b0e8300bb2b0ffbb8bb1b0aab38bacb000f00baab07c178ba9b0e5880ba6b0b6140ba5b1a4578ba3b1813b8b9cb056180b9ab161f40b99b1c38f8b96b202300b95b03a2c0b93b1cef80b8eb422ab8b8e51ec4b8b8db3ffcc0b8d5020af8b8bb51dec0b8b518ecc0b87b03a038b78b39c680b77202bcb8b74b0a55b8b72b08a978b71b0c9fc0b6cb275280b6b3028e78b6ab06dd78b69b19f940b66b0dc9f8b65b02e400b63b0b63b8b5cb109440b5ab0dc9f8b59b1c5f00b56b00bb78b55b109dc0b53b2b0cb8b4eb180b00b4db15d880b4bb13c538b47b24ac00b3cb112078b3ab057d00b39b044038b36b022ec0b35b003700b33b13caf8b2eb076980b2db0d6af8b2bb152200b27b032338b1eb193d38b1db160800b1bb1d4bf8b17b057d00b0fb07da00afe6178df8afd612d3f8afc801a1b8afb6032000afa8064000af9808d038af8b178e00af7620e980af721d7b80af6807d9f8af580a6040af4b34aa78af38003ac0af2b09f1c0af1b042700aee8061380aed8071340aecb072180aeb804c0c0aeb3030e78aeab048d78ae9b148a00ae7817a1f8ae6b023078ae5b0ecd80ae3b1beb78ade807da00add8004740adcb302a00adb80b8100adab11e838ad9b0fb400ad780fa000ad6b14a6b8ad5b044f40ad3b293578acf80fb3f8acf405cbb8aceb0af200acdb0b6dc0acbb01b8c0ac7b0b0780abcb041a38abab08f7b8ab9b01e038ab6b059cf8ab5b128e80ab3b0477f8aaeb0a7880aadb0a29c0aabb0df178aa7b022778a9eb0a2b00a9db184038a9bb002600a97b06ccb8a8fb1e2df8a7cb0c2c80a7ab18ee40a79b1850b8a76b139bc0a75b0854b8a73b1b8a40a6eb12f0f8a6db0913f8a6bb048a40a67b039e80a5eb16fa40a5db25ecf8a5bb0996c0a57b07d8f8a4fb08f200a3eb13fcb8a3db08f180a3bb08e5f8a37b019e80a2fb2a2b789f720650789eb314a0b89cf412d50098f50daaf87ea3763cf87ce41732f87cd44ae7007c8c2340f87c4c4b75f87c2c2341007c1c2c30407b724a26787a8c4800807a4c226e807a2c269cf87a1c37eff8798c2ba200794c3be4f8792c1b6978791c3767c078e542b73878d50f45f878cc179bb878b5451c0078ac23a280789c44cc00786c298478785c05dff8783c1aa7f877722340f8770c38333876b3242480768c395cf8764c409e00762c000778761c2ba200758c002a78754c1f1780752c0c3a00751c39ff7874cc2d737874ac2fcff8749c69d680746c100d00745c3d6978743c5fe600738c162378734c587cf8732c5f9380731c70468072cc808bf872ac643978729c0e8af8726c1e9478725c52f400723c73bdf871cc7bb08071ac0ddb78719c08c980716c117280715c34bff8713c6349f870ec529d0070dc50628070bc2593f8707c03c0786fe65a75006fd6162d006fb64eb1786f761cd7406f720e81006f0c47b2806eb30bd6806e8c2a06006e4c2355006e2c3d7b786e1c3238f86d8c0a4b806d4c1b87806d2c0461f86d1c2989806cf467e4f86ccc3728006cac2f2b806c9c0b8ff86c6c30b5806c5c394ef86c3c2e84006b8c423f786b4c3728006b2c15f4806b1c717bf86acc017e806aac602a006a9c4288786a6c23a7006a5c2b00786a3cacd08069cc604ef869ac3d1ef8699c5784f8696c1caef8695c914280693c4fb28068ec1bd57868dc5c44f868bc182e80687c94dff8678c454280674c15f3f8672c194078671c11010066cc08cc7866ac5ee000669c02e8f8666c221f78665c0d9700663c4fc98065cc1dc8f865ac0551f8659c359a80656c295e78655c142c00653c5487f864ec3a450064dc3fe98064bc47aaf8647c0cf60063cc65928063ac08c978639c581ff8636c12d600635c1b1cf8633c75f08062ec49527862dc587d7862bc476b00627c1823f861ec2ca3f861dc1621f861bc1f5980617c1a610060fc16ea405f722341005f0c6506385eb32868f85e8c0007785e4c26e3785e2c3d0b805e1c1b69785d8c0c3a005d4c1236005d2c1f67f85d1c1546785cf45dc7805ccc08b0805cac674f785c9c3a98785c6c1a2f785c5c6537005c3c08d0385bb70039785b8c03a0405b772e03f85b4c478f805b2c4373785b1c08d0405af73e91785acc511a005aac624d005a9c115ff85a6c1b11005a5c5b00785a3c17cc8059cc2beaf859ac804080599c2dd9f8596c1a9b80595c2e6400593c0579f858f506457858ec468cf858dc718a7858bc399400587c2af478578c106900574c23cd80572c19d378571c076f8056cc14f30056ac1b6d00569c4a4b78566c1eca80565c1132f8563c11ce8055cc2b62f855ac1af780559c2a1678556c02cff8555c01ad80553c37c60054ec09807854dc04bc0054bc082d80547c07a90053cc28bd7853ac4630f8539c610100536c098078535c05e678533c00867852ec04470052dc45120052bc27fc78527c1c280051ec08ae7851dc20d07851bc0689f8517c0cd38050fc12d3f84f99784f004f8c12d4004f593195784f4c0d70004f3963fef84f2c2ceb004f1c08d0404ee908d0384ed96094004ecc0aab384eb94e80784eac9518784e9c1813b84e792153004e6c27caf84e5c41de804e3c03a0384de902bcb84dd96ed7f84dcc0c9fc04db94bb2804dac1828004d9c0b63b84d792450004d6c10bd804d5c3eb6f84d3c24ac004cf91228f84cec2ed1804cdc1ac2004cbc1118804c7c08d0384be90a60404bd90f5d784bcc0713404bb95be8f84bac63ea784b9c0047404b7997c5804b6c13cc004b5c2cf5f84b3c0b07804af92649784aec5422004adc7f7b004abc2f10784a7c1e2df849f91faa0049ec138c7849dc31858049bc4bfff8497c1b337848fc23c7f847cc50d68047ac5ba400479c2316f8476c07d180475c037880473c24470046ec4c347846dc3cb07846bc304080467c05967845ec06e5f845dc35c3f845bc09f600457c00e37844fc00690043ec01297843dc00e37843bc00e378437c0117f842fc2428803f722b4d003eb30069003e4c0068f83e1c0129783d4c00e3783d2c00e3783d1c1f68003cf40230003ccc00f4f83cac0045f83c9c0069003c6c00f4f83c5c0230003c3c00e3783b4c00aef83b2c00aef83b1c00f4f83acc0011783aac0011783a9c009d803a6c0011783a5c00c0783a3c00690039cc009d8039ac009d80396c0d5af838f5009d7838dc009d7838bc0068f8387c00e378374c00aef8372c00aef8371c0045f836cc00117836ac001178369c00f4f835cc00117835ac016f80355c001180353c009d7834ec00230034dc00230034bc009d78347c02300033cc00c07833ac001180335c020d00333c009d7832ec00230032dc00118032bc0068f831ec009d7831dc00c078317c02300030fc0117f82f4c00e3782f2c00e3782f1c00e3782ecc00c0802e6c0011802e5c009d782e3c00e3782dcc0011802d9c0011802d6c0181002d5c0023002d3c009d782cec0023002cdc0023002cbc009d782c7c0129782bcc0011802b9c0011802b6c0181002b5c0011802b3c0011802aec0181002adc016f802abc00f50029ec00118029dc001178297c00f4f828fc00690027cc00e38027ac004600279c00af00276c001180275c00af0026ec00118026dc00e38025ec00117825bc001178257c0045f824fc00e37823dc00aef823bc00aef8237c00e37822fc0068f821fc0068f81f2c0129801eac00e3801e9c022ff81e6c00f5001e5c0068f81e3c00e3801dac00af001d9c00f5001d6c0011801d5c009d781d3c0068f81cec009d781cdc009d781cbc00e3801bac00af001b9c0046001b6c0011801b5c00f5001aec0011801adc009d801a7c022ff819ec00c08019dc009d80197c00690018fc01180017ac00e380179c00e380176c00c078173c00e38016ec00117816bc009d80167c01298015ec00117815bc001178157c00f4f814fc0068f813ec00e37813dc00aef813bc00aef8137c00e37812fc0069000f9c0129780f5c0230000f3c00e3780edc00f4f80ebc0069000e7c00e3780ddc0045f80dbc00f4f80d7c0230000cfc0117f80bdc00e3780bbc00e3780b7c0129780afc00690009fc
set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000000 in
def check_nxB : Checked (transition false ((projList).drop 491) sxB) := ⟨trans_eq (by decide +kernel)⟩
theorem nxB : transition false ((projList).drop 491) sxB := check_nxB.valid
def sx : Pairs := mx sxA sxB
theorem nx : transition false projList sx := trans_split 491 nxA nxB
def sxxA : Pairs := load 22 23 1099 0x262f0fb140c0296ffd85440a8263ec2850248b1f6122803bd8fb08940b6e3fd842a01d01fec161078b7ff6091802b9ffb044c25ac074292a056ac3a14650034a1d0a2a813480e850d44f037f41b460b159fa0d93063b31d05c38278a7e82d1c1522074164e0ea5ffa0b1705e381d0579029140e82b900fb407415a800dc63a0ac7014d3fd055a01be2fe82a9c0026074152e024523a0a670265b1d052b811cbfe828dc1831474138e0fc8bfa09a700d4dfd04cb829f47e8259c04c6bf412ae097543a093704ace1d04738157bfe8235c0ba0474116e03e763a087713ac5fd0379007408e816cc1813bf409ca05b1dfa04d50011d1d025a805d88e811d412f7c485f1204315e42f4903c2b12179482213790bc640ffbbc85d9203e0be42ea902d8512174c82c3e890b9a420230485cb20f625e42e39022a5f216e480dbaf90b6a40dc9fc85b3206e4fe42d69002edf216ac83016090b4e4057d04859d201176242cd901da612165c8327a790b1e409f1c4857920246be42ba9008c1f215cc823d0790ada414a6bc856b205790242b39023def2157480b39f90ab640a78848557205158242a79063b91214f482737890a76412f0fc853720b7d224297904ff2f2147c8083d0909f240ed5fc84f520abfa24279900bac1213b4808507909d640fa93c84e7201dbbe426e903d27f2136c827dc8909ae40fa88484cf2014302425e9010851212ec808f779096e404214484af203439e424f9015771211f4816f2f908f6402cebc8477202e7be4237900b9a12117c8032f09087e412d3fc827ce096a02413d702340f209db805797904ddc0a6044825ee009662411f700a5befb9410052df7dc5441b5ffbee2880fb401f71240549c0fb88a039a1f7dc248290083d8a4607803dec51301d020f61b083c4ef7b0b14029703d85640b71bdec2a502659ef614a81602f7b0994024b83d84aa04c7c1ec23507e2c0f609983533f7528d038d83ba8da4105e3dd45c6065e80ea2d307b8307516580f5503a8ae6038461d4566024aaeea2ab041b9f7514d80cf6c3a89cc153f5dd44d607f9deea25b0428607511d81f08fba84e82b3cc1be44203cc00de0a083d3d76f028c1a5f3b781261f5501b742107842ed0a3a83e22f682f1c008bbb4174e03c661a0b9703c4d0d05b3858828682d5c01da7b4166e0f847da0af402c13ed05738016ef682b5c0b11434156e0684dda0a770269c0d04f380ab1f68275c045a434136e007c1da097706d91ed047b8408806813d417217af828208c5a17c0a302ddc0be0498580075dd084548742ee5240101fd7716400c720bb8aa0348ef5dc4d02c003ade8421cf01d6e45205e10eb61728b43685b0b541cda02d856a1f9dbd6c2750b81c0afa10841fa057914825d682b8166100a015717401979eaa2f3016a485517580b3b7aa8b6c006f0154576038590aa27b0144f04c5f2009648262f500cdb0131798079fae98bb400fa0f4c5d6010bdc262e7000d621316e80113be98b6c03cbc74c5ae0169d8262cf004db81315e8005fbe98aec03ad274c56e004dd7a62af00660e1314f8001c1e989f402c7df4c4f6007ef426277001e8c13137800978e9897c01a9a04c47e012d3fa613ec245cbcfe44201fc607e0a081a2703f028c0ee841f8126062f7cfb4210767307ba10834eef3dca4812e441ee2c817ed00f715403d62e7b89a0095873d91483a9c81de8421c25a0ee4520de2a07617288ec3f3b0b541164b9d856a1f6760ec2750e513e760598d1b8737d084174e41bc8a4216c60dc0b30bfaae6b8ba02e21f3517982b87b9a8bac01cbfcd45b60c84106a2bb0284103513d80c5ef97e8420119dcbe4520e513e5e059806f572dc5d00b9d79585ea176d9ca4a7707eb8e524f3804c6029275c0649b94936e07d0dca49770b58405247b84e278289bd808f401417ce03aafca0bd702923e505db82b77f282ddc148cc1415ee099b20a09f70435004fa9080fb3f2799483858b938e821679209c4b3046f3e3fa1082bba01f990801b0f8fca6211ac1c7e4520f38a03e25181cfaf1f124c192af8f86820647fc7c2720a7fce3e059845af81ed484000438efd040884e07796401c2d03bc9a00fab81ddd441789b8eed240e544077521040ec03ba7983647f1dc5d011b938ecca408153c6f52101f680373290747001b4b9432c1b8da5aa145c5c6d2b50468403693a8bbdc71b34cc329ff8d93e827d8606c7410fff2e3625980d4e01b0bd409fb38bea4208dca05e65213ec302e3a087ff971712cc178df8af2e8032000565e601f67e2b2eb00c2701596d807da00acaec034040564f600c8002a9fa83700f1517d80089807ea42170fc03ed0603563e1f64304e23f0fb118048ef87d84c0525c03ec1605ccbe1f3290863670f1d0442b7407896612c9fc3a708060ba01d34408f55f0e9920476b0074c500facc03a6180e65001d2c40105b00e952027fc7874a500344fc3a5180446201d26405e20f0e92a04bfff8749301820403a468027d801d22c00040f0e90e0412cf874710144bc03a34807ebbe1d19404e9100e8c60328d80745900cac803a2a802259e1d14c0311df0e89a0020c78744b0031e7c3a23818d23e1d0e40dd9100e86a0022f78743301621403a16807e7e01d0ac045e5f0e84e04daef8741d01d4d803a0d800da9e1d05c04491f0e81e05a75006f2e81197c025f0a09a73e12f45036d2f09792823a2804bc5414c23c25e1a0001de12ec50187400975282fcff84ba5408068025d1a17e4e012e650c872f0972a81e94784b93406edbc25c6a045ca012e2d0a53a00970e83d7b784b7140230fc25b4a0bcae012d950616b0096c6815f4804b59430150025aaa08e9c012d4d07a3df0969a81caef84b4b40deabc25a3a06501e12ce50bdc000966a8221f784b33402a8fc2596a0a579e12cad0748a00964e808c9784b1d4096b00258da12549e12c5d05947f0961e83d0b804af140fb3fc2574a19d3de12b950345ef095c684373784ad94312680256aa06c44012b4d1008100959a81a9b804acb423467c2563a0674de12ae5036da00956a81eca804ab340d7bc02556a00b3fe12aad01300f0954e84630f84a9d404c03c254da0111c012a5d0115cf0951e82ceb004a7944a8c3c253aa09f2be129cd030500094da810bd804a6b41768c02533a18fa9e12975027980094b685422004a57409c63c2527a16e900128f500fa300947684c34784a3740372fc2517a0c87e01287d00ee60093e280fb88049e9414e27c24f2a00c0c01278d020b60093b28111c7849d540c013c24e9a0163be12735013da009396824ed8049c740ab87c24dca02981e126d50968200936680fd5f849ad400b03c24d5a0a67be1269d0032c00933a845a378499b4027b0024cba14b7201263d012a90092f282777f8497540481c024b9a0c6e20125b50029df092d68453cf84967402984024aea0053be1256d0029df092ae8090380494f400dc00249ea013520124ed01b0100926e827d3f8492f4166a40248fa041dbe123e50d4170091ea834e4f848f34089f7c2476a013520123ad089e70091ce80b3b0048dd418bfc0246da142a1e1235d09fc0f0919e8070f7848bd408707c245da03f1c0122dd021c1f0915e81a5080489f410017c243ea0006a0121ed04b210090ee8319380486f4099c7c242fa07ac9e120fd188b4007de14369a003ee8a2da5fc1f7250c91fe0fb8a8418cf07b618070d783da8c14c83c1ed260e1abe0f68b068d6007b31811e8003d94c0186c01ec960ae8400f6330398d007b15805bc783d86c08d0801de430ffc200ebc3811d70075d1c0738803ae4e0fad3c1d7171ab5c00eb6387ba9f075a9c6840f83ad2e1ba8801d6670d07fe0eb2b80714f0758dc298e003ab8e422a7c1d5a71f10fe0eacb8751ff07559c063e003aaae2729401d53707a4be0ea7393b38007535c95f1803a96e2688bc1d4770cea400df218d1d4f06f1102959f837848216e401bc143fbdfe0dba1029fd0069e203c7a0034e9012ea401a72806a0fe0d38c02852f069b2049e1f834d500e87401a69805dc5e0d334040d000699606066f834c700837801a5c81453de0d2d40364b00696603cb3f834ad0159c7c1a5581466800d29c076cd00693a009a978349b03f4dc01a4b805f33e0d23c092a20068f20274578347501255401a3980726fe0d1b40dae5f068d60219680346700d2bc01a2e818a15e0d16c00e35f068ae0432180344f00af6801a1e802cf800d0ec08c76f0686e006a5f8342f01c63c01a0f804683e0bf2184601005f1103fff002f8480b4ebc17c141f5e7e0bbe28690df05de944908f82ef2a092c8017765008a3e0bbaa95762005dd0846ca002ee6a55d88016f4251317e0b7318ba89f05b94d38ec002db8ca64ebc16da61a28600b6cb1ee81f05b5985d0df82daac6529c016d363448400b6732246bf05b3587cb0782d96c78920016c762cf2fe0afa10d9ae005798c171cf82bca654a9bc15c6400df7e0ae2a139f0f0570d0044ff82b76248ff40157e5078b5e0abea8dd40f055f1c367e782af6a1ec040157a7187de00abcb80d44f055dd40672782aece11144015757417a800aba9032a5f055cdc22dff82adce1b047c156d70275e00ab5b84d6b00559dc2adcf82ace62cfa80155e70a247e0aaeb81c5500556dc1988802aaee31fa3c154f71ba96009fc489216f04fd24207b8027e5210bcbc13f1910295e09f64825baf04faa4025c7827d325c084013e690714a009f2c91317f04f8e460d07827b920ff4bc13da901ff1e09ecc84266f04f5a45eab8027ab211980013d3900d31e09e748cf59004f36418770027972372dfc13c7918fbc009de48633bf04eea46ffff82773245817c13b69044cc009dac95857004ece43da0f8275d2033d0013ad91196a009d5c83ae6f04e9e490ea00273d2234bfc139d90ce29e09cdc81002f04e5e40acd80271f20bf680137c90aaefe09bd485a5a004de641cb60026ed210d5fc1375911345e09b9c8473ff04dba44776f826db21ffa40136b9103e2009b3c828a0004d7a416f2f826bb20fe4c0135b9056d6009abc83290f04d3e4056900267d21d7e00133d907575e099dc819ccf04cde4037280265f20cc9bc131f91d91c007f2188bd4003f11016a4f81f848161f7c0fc140d730007da1033b4f03df14609b801ef4a0de5000f79534583e07bb28a45cf03dd546ffaf81ee846266c00f7350556c007b3183498003d94c215d781eb627760fc0ef420ba52007731826caf03b94d3f37781db8c0863400edb15a3540076d307b1ef03b658f9bf801dacc3733800ed56259dde0769b21435f03b398e816801d9ac3a8a000ecb6449e5e0763b1c840003b1900be1001d8a85aa9000ec34073540075d88141df03ad49a9e9001be8427f1bc0de63037a5e06f29825dd00376c44653f81b8c80472800dc541ce5be06e1a1af2c0036ec425d6001b6a400993c0d7e51d76c006bea8fbfaf035f1c6b2ef81af6a0f22800d7b12c5bde06bd3a6bfe0035e5c296d801aeea6267bc0d7672e877e06bab973abf035d483d5ef81ae6eb273400d6e73a9fbe06b6b84a360035add1638001acee5b86400d67323d58006af39d937003575c6c4b781ab6e530a400d5776d6e9e06a7b91e35f033ec4eca00019ea4217cfc0ce730d730005fa10d4a5f02f98c6f43f817ca617c9fc0bdb139080005e32017c2002f150b552001786808bf400bbb140807e05da9117a5002df94259bf816faa6b01fc0b7b504e9a005bd886aa9002ddd4d9220016ea41eacfc0b67309c75e057d88141df02bd484d237815ce6177b800ade60b925e056eb179b8002b6d85a5e7815aec31067c0acf6401b7e0563a0970ef029f2043d20014f5015d63c0a79801ce60053b40564e0029d600f0cf814e7007efc00a6e8085c400536c015ba0029ae0160e0014cf00b10400a5e8003dfe052ec053cff0296e01a630014af03454bc0a4f810127e051f401b930028f60110c80147701b19400a378091b3e0517c00a0900287e07f100013f6242b3fc09f5231200004f3993be1f0271d03e54000fe843ce87c07e631c720003f29842e0f01f6c40930780f8c86f397c07c5404869e03e1a3005e001eec4d3adf80f6a445b53c077e522be2003bea8a225001ded4fe1ff80ef621cac3c07775210afe03ba90f574f01d9cc02fef80df624215fc06f523c6bc0037398c544f01b7980be9800dbac0690fc06db604741e036bb0ed93001b3d89ca8000d8e82ecfbc05fb100e37e02fc51a75bf017d480011800be9400347c05f2a001a3e02f65002530017aa800e3800bd343775bc05e73008bfe02f35001ea00179680068f80bc740071c005daa002bc002ecd001ea00175a80011800bab4004ebc05d3a001a3e02e750013af017368009d780b9744e540005c74001a4002de5001c70016ea800af000b73400230005b6a00046002dad001ea0016ba80011800b5b4004ec005a7a008bfe02cf5001810016768009d800b2f4003480058fa05d1fe02bfa895a4f015f9c559b800afae0008bc057ca0a0e3e02bdb802300015ea800e3800af3419027c057770038e002bb500180f015ce81ca2800adee0071c0056ea00045e02b5d0013b00159e832d2800abee0094c0055ea00045e02add00022f0155e800f4f80a9f400347c053ea0038de029ed0015df014ee800aef80a6f40071bc052fa00e380027e500022f013ea800690009f3400348004f6a004a5e027ad004600013ce800e37809db4007a7c04eba001a400273d000d1f0137a800e37809bb40022fc04dba003d3e026bd0046000133e8001180097d4008bfc04bda0038de025dd001c6f012de8012978095f4003480049fa00e37e023f5000230011f680068f808f74003480046fa00045e022fd0071c0010fe89568f807f629c580003f5207fb3e01f8584549800fa2d0947f807ce6b8f02003e4b30aade01f15b2022f00f86c5ca60007b16613ebc03d4b4598e001e959bc20800f46d3e76f8079963eb06003cab1a9b1e01e4d83f91f00f1d0904338078d696896003c5b256d6001e1d8370b800ee2c266478076964f697c03b2b0ed40001d8d8d709f00eb2c2fb6f80755626ad4003a9b1bec5e01d358c785700e96ce0d10007476b1a2e0039cb32f34e01cd5a0026700e66d14b5c0072d6e92c7c0395b0ed81e01c9d9fbd2700e3acfbf140071b63bf620038bb64374e01c3d81671f00dfd47deef806f160eb87c0374b33f46001b959b86f000dc6c87510006d9617e900036ab0d760001b4dad084700d9acd077c006cb68134000363b0d470e01ae5913f1f00d6ac9c404006b369908dc0356b014fa001aad9e769700d4ee453d40069d6aa449c034db41b02e01a5d9d1a7000d1eccb46b80679655abc0033ab0ec65e019cd92411000cdac1c4278066b60ba09c0333b27d0d001975890cff00cb6ccdbfc00657697b03c0327b27fa9e018f597c69800c76c530c7806376a073600317b2f2b800187d86a9ff00be2c2db27805e9630157c02f2b0a1dc00178d80a9d700bb2c33c10005d560615fc02e9b1803600173581207000b96c3f12f805c7600477c02df60747ce016e5829d5700b6ac8cbe8005b3647bb3c02d6b4bf050016ad8cfca700b4ec7bd080059d6296d9c02cdb1686de0165d8ea99700b1ec596e38057961dc24002bab164530015cd92d76000adac4e2f00056b6761c5c02b3b1b7ef00157594626f00ab6c9e3038055766c804002a7b18a55e014f587cea700a76d63e9c00537600f7200297b04c3f00147d8071bf009fa000118004fb09b12a0027cb001a3e013dc27e22f009ead4694b804f367409200276b37829e013ad8eed48009cec00690004df0bc1c7c026eb3d4b900136d94f280009aec7d9cf804cf60008bc025f8009ade012f5a65fb700976df08c8004b765487dc0257b0297ae0127d8071c0008fe07cf3f8047d6670220023db29153e011dd892808008dec0e3db8045f683a41c021fb0e16e000fc583bdb7007d2c0dfa7803e563bb61c01f1b1b22ce00f658fb3df007aac72e64003d3603254001e6b48188e00f2d831c300078ec93444003b9620415c01dab0284ce00ecd8803780075ac3bb2c003ab67c867c01d3b030f3e00e7590715000736cbea580039761a38bc01c7b0df4c000de582d20f006eac74f0c0037362f298001b6b3ad67000dad8393af006cec57c300035d683c7bc01adb933fee00d5db7b7080069eca5d138033d649999c019db5c48b000cdd85e0380065ec4b2b40031f610d99c017cb14bdee00bd583b80f005e6c60ce8002ed617287c0175b21507e00b9d848a10005bac3c5e4002db635b9bc016bb4e1dd000b3d86cd8f0057ac3d203802bb6be5140015bb11fad000abda3fbff0053ec39d700027d6164c1c013db08eb70009dd9d0f37004dec557a80025f62ceb1c011fb15d19e007e590ed80003eac14b20001f36555b9c00f6b202bb0007adaf0d20003cec4828b801dd606a8bc00edb27bf600075d932b370039ece35b8001bd616a8e000ddb8f4fbe006dd8ae8b00035ec501b40019f61fce8000beb028e5e005ed85cb47002eec970f38016f60a27e000afb13f14e004fd83b96f001fac15770000fb6532fbc007bb03228e003bd8b115f001bec9c37c000bf6754dc0003fb
set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000000 in
def check_nxxA : Checked (transition false ((sx).take 900) sxxA) := ⟨trans_eq (by decide +kernel)⟩
theorem nxxA : transition false ((sx).take 900) sxxA := check_nxxA.valid
def sxxB : Pairs := load 22 23 1261 0x4681fed205018e41f64c2011a07fb140c0c7087d854401d01fec285023411f6122807408fb089408d03fd842a01d023ec16100e80ff6091811a08fb044c0c0d074960e03b91fa4a87032e61d2523801838e9289c0b8fff4942e0bd23fa498702a2b1d24a380aaf0e9249c0ae8874922e0bcc03a48c705856fd24538074e0e9225c1d767f490ce018ebfa4857046fa1d241b817f37e8d2142c1b474688a117d1fa342510a94fd1a0a846cb8e8ab1025827f4554810d31fa2a940a124fd13c303f610e89d182590ff44e4c106843a2716080f71d1363011867e89a9810e5bf44d2c0556e3a266604938fd132b053cb0e898d807a9ff435880f0d63a1aa40dbc1fd0d4a09da58e8568c04710742b2608085fa14c505de81d0a52803470e852540f65ff428ca053943a14550a4af1d0a1a82eac7e8368c2374c741b26011bbfa0b8701d7e1d05a382e270e82c9c0256bf4162e07da03a0af201873fd057200fb40e82b50014f074158e1e3483a0ab402407fd05538017a0e82a5c17467f414ce043463a0a57035b3fd051b811e3fe8271c039e7f4134e0dc51fa09970089e1d04b3808f00e8255c05cbc74126e0191a3a08e704f2c1d046b856198e822dc1cef7f410ee008d3fa06f2031ce1d02d98046efe81394075f87409aa00a783a04b5023c7fd023a80047890be2402974485e920c716242f2902248f2178c8027bf90bb240c9bfc85d520050de42e9902f5ef2173481dc8090b9641385fc85c7204e23e42dc9002b01216d481121f90b66411bb3c85ad203f62242d5902ba512169c84960090b3a400b33c859b20dc56242cb906348f2163c80677f90af24017efc8575200b1be42b99007a11215b4800fd790ad640623bc8567202330242ae900884f2156c80cac890aae40ccac4854f2087dde429e9028091214ec80fd7790a6e40a4d44852f208187e428f902e0e1213e48172ef909ea40030c484f3200186242769009f61213ac817c00909ce40693fc84dd2097ffe426d902f21f2135c808db09099e4037f4484bd200d13e425d90280df212dc8040e09095e40e27c4849f2034c22423e901e761211ec8235e0908ee412167c846f202e962422f902593f210fc800478904f9c029744827ae009efe413b702711f209bb80677f904bdc0b8384823ee0af681f790420f640fba6184556f7dca080c7083ee2a206383df71440bc700fb89200686f7dc4500c707bee124044a1ded2850248aef6922806a287b48941d0ec3da42a0a473decd0302765ef655100c71f7b27100638fbd9348031c7dec9940c88c0f629182340f7b144c07407bd86c20297fdec2c5031c1ef6159018e107b0a540c707bd84ca029801ec235014bfef609981f67f77910808b603af40803a881d6586017660eb2a306401775949816a9c3aca2c0cbfbdd64c601bc30eb2530022e8759258490483ac8cc06dc3dd64560009deeb21b0960a075750c4f817bab488212781d5a240ea5a0ead0a04b04f75558c25827baaaa6136401d53c504274eea9d28be427754e543de6c3aa6ca084e9dd53550dcb60ea99a8a0cf775358c7deebba9aa62d0ae1d4ad204ba60ea53204786075295033cd7ba9468158b7dd46d2002a80ea2e3004ed075169825fd83a8b2c173901d457304c0deea2b300b3ff7515580ba5fba8a6c04f701d44e603fc1eea26b02408f7512d8005e83a88ec005501d42740f611edf22101a6b06f120c25b483784c4056141bc1410204a0de051849f8f6f024c29d6fb6e84201d5bda4b8705baded25a387cb77692c9c143d434962e0ff37da4ac70cee70d255381cf08692a5c22b783494ce0805bda4a5703d8b0d251b8337af69271c4b92c34934e13f961a49970819c0d24b38240df69255c3ab4bb4926e030ec1a48e7084b9ed246b86bf976922dc23f643490ee0bd27da27c615a760d13d3030bd0689e5804cd3b44ecc17195da275609493ed139b044507689b9802f64344dac081e3da26b608913ed133b0981206853941676fb429aa3b2dfda14b502588ed0a3a804f60682f1c083b7b4174e0fadc1a0b970254fed05b3823d2f682d5c0d1b7b4166e1f12fda0af406f590d057383c7f7682b5c155abb4156e1c9d21a0a7701d170d04f381872868275c11afbb4136e084221a09770942ded047b804f606813d40fb402fc8840883c17c4830843f0be131028d685f050419e53af8146069f617c093023c70bbca206470f5de49013e83aef22812a14177682013b2ebbaa8883d8f5dd38c41ec7aee9a615dea1774210100eebb949022ab75dc59007da02ee2a80af61d771340aef50b7a10810f085b99083f6e42dca6214c7016e452040a50b6e8186fa1f5b4b14462c82da54a00ca9d6d29519e950b6932829ddf5b49546bfc3ada46a2179216cea209c8a0b669180c0485b344c49973ad95642724c16c9e412d9deb64ea0b11df5b26d075c602d8d6436c49d6c53307f520b617284e3b75b0b5425f5bad856a1e70416c27515043eafa10834aff5799080aa3fabca6203527d5e4520f4d70ae25184c24757124c04b7fab8682397dfd5c27202925eae05983196755fa0815b3baaf2c81078e157934043c4eabba881ced755da48093cfaaea4201b201574f30103feab8ba02c67855971803e742acb4c20b43d56596021c4eab2b30480185594d826ad3aac9cc182401564d6054170ab25b05cc5f5591d80c503aab4c80ca6bd55a5403fd30aad1a0069f05555cc2a08baaa7ca123da1553d5071220aa9da86476f554dd4672b42a9ae61cb60154a7400bea0aa2f301116f5517580564baa8b6c08fac15457602f510aa27b03740f4e5e200f690272e901156bd397280524e09cb8c00c6084e5b202b424272d5009a15d3969802ee709cb3406f1474e59600fef4272c70013c41395c80413c09cad402322f4e56601c3b8272ad000d97d395380d0b8e9ca7404ab884e5360089ec272970013be1394780084f09c9e40265874e4ea00dcaba727300568a1393680ac2309c9ac0261984e4ce0107d7a725d010e581392d80143609c95c050b6f4e49e00da8c2723d00d8f9d391d8013fd09c8dc045f274e45e0136d82721f002778134fc701f8de9a7d385e4af4d3e5c14c60269ece0faf4134f57061fa09a79b81c69f4d3b9c190d0269dae0a48c134eb70e7c9e9a73b80738f4d379c0e34fa69bae04fc8134db704ac1e9a6bb8351204d33dc08ac7a62f90064241317a807fd8098bcc0020674c5da00faa7a62eb011f65d317380174d098b740038904c5b60173cba62d701593c131678048d1e98af400cb604c576012c0c262b70056b4131578071cee98a7c0131904c4fa00fbe7a627b00208dd313b80058de989bc001e284c4be00ab602623f004563d309f6053fa07f22103c79f3f120c46c439f84c40f96dcfc1410474b07e05182f7b83f024c3b8a81f684207ba5cf794408f5de7bc92073f183de450409801eed0463ab00f755116be2e7ba718ee8683dd34c6bc1b9ee8425a8d3cf73511d7b1e7b949079e403dc5901b8cf9ee2a81125c0f713401cd107b32102e1673d94c4030101ec8a4136840ef42100767e7732100aa3f3b94c41fcd39dc8a402f0fcedd03149610769628703273b4a940a14f9da52a2c81bced2650274d07692a8a8d903b48d43918b9d9d443bff5cecd23093980766898a6e183b2ac8481079d93c828d040ec9d417b200764da0eb8bf3b1ac828bf81d8a662fe95cec4a30a1c507624981ae3f3b0d04170439d85ca11bec0ec2d50749607615a8728073b09d4789001d84e41544e0ec0b30607de75a908356e837d084283201bcc8402a900de531025d0e6f22908bc6837128c03ab01b892605123cdc341147b0e6e13902ddff3702cc0a6979b6a420e755cd7e82017ca06bcb203ed0f35e5500156f9af2685e0d5cd7751115d306bb4903a6c035d484116b41ae9e605e45cd717403b89e6b3290640883597183d8bb9acb4c1139a0d659604fbce6b2b304fcf73595580e11c1aca6c005720d64e60b9ace6b26b0276d83592d830dfc1ac8ec0b385cd5a640fa6a06ad2a031ab83568d0090d79aa7ca2871bcd53d507f4406a9da874400354dd405d479a9ae6103fdcd4a740d76606a2f305ac683517580317f9a8b6c1a955cd45760abe7e6a27b0750ff33d4840939f99cca41dc540bf421018bb05f32102e1682f94c41142017c8a42fe95cbc4a30a1c505e24981ae3f2f0d04789001784e41544e0bc0b304c77e5da908475a72dfa08227c796f2c80fb43cb795409ef3e5bc9a1a52272ddd449abb416ed240534bcb75210b6d6e5ba7986fcf72dc5d009e0f96cca40c0fbcaf52103b89e573290bc9572b4b9421a0815a5aa152ac0ad2b50581105693a8e6d682b34cc5be601593e807e700ac7410b31205625981f42f2b0bd43869014978e0d1f7ca4ba70dbc9e525cb80c698292d9c053481496ae1919a0a4b3709af1e52573861a00292b5c08a7394956e051fbca4a77053d3e524f38195a029275c0b8a814936e060580a49770258b05247b81802f289f9815418144fac0e669ca27b60f4d40513bb0038c0289bd80a03b9417ce008660a0bd703a0c0505db821657282ddc01cac1415ee075d009f52112b7404e3a084321f2712cc05a140fcc8402d0a07e53100157e3e25183ffb71f124c42eb80f86820fd3dc7c2720462703da9083cc201dfa08444300ef2c80cf8fc779340798403bba885c29f1dda48054880eea42152880774f305aeb03b3290643701bd484040c80da5ca056c406d2d50123a03695a84410f1b49d4250580d9a6617bf7c6c9f41748ae363a080c3ff1b12cc3e5cc0bea420b5d5c5e6521748ae2e3a080c3ff1712cc0fb3f8af2e80913c0565e603c1e02b2db00fb3f1595d810a878ac9ec0c3040553f5137f5e1fa9081d0200fb4182340f87d90c07407c3ec4608d0401f61303b2400f99483bad0078e8208ae403c4b30237801d38403afbf0e9a205c4df874c9004ad803a6281798001d30c00a77f0e962024080074a900179fc3a5280cb4be1d28c0ba3400e932021a2f8749501c9c803a4980d6d001d2340a44ff0e9160298cf87487011e4003a388039e801d1a40dc5200e8ca06142f874630044efc3a2c80477fe1d15400f01f0e8a60172ef8744d01f40003a25817a1fe1d11c01919f0e87204f2bf87435008807c3a1982b0cbe1d0b40e2f800e856067e5007427039df003a0e81c38fe1d06c072c400e82e00edd00740f011a6c03797402f1f01697a8011df097c280a5cf84bd1431c57c25e4a08924012f150b7f4009786804f8004bb1419380025d4a00a1c012e9503b8ff0974682f5f004b9941dc7fc25caa0ed84012e4d09c3000971a84522f84b8b42d9cfc25c3a09c48012dc50055ff096d282244004b654192efc25b1a11bb4012d6503f61f096aa860a7f84b53415d27c25a6a0b0e4012d2d01173f0968e892bff84b394016680259aa08790012ccd0dc55f0965a8ab69004b2b42dae7c2593a18d24012c7509823f09636848c2004b1742850802587a033c0012bc500bf80095d28058e004ae54075efc2571a01e83e12b65003f60095aa81afcf84ad340c47802566a03998012b2d04a2bf0958e81197f84ab94044280255aa13433e12acd032b1f0955a802d0004aab435ae802553a0ccabe12a750571c009536844b1004a97417cefc2547a10fbc0129e505011f094ea85285004a7340fd7802536a15323e129ad00ca80094ce82934f84a5d402c0fc252da0c3b3e1295d0a50a00949e840c4004a3d40dca7c251da0b53c0128dd07c89f0945e83de0f84a1f41706fc24f8a0b9780127a500185f093ca81fc7f849e3400617c24eca027d7e1275506b880093a682f7ff849cd41e610024e5a01057e1271d034a000937284c000049b5418b9fc24d9a0bc880126b50fbf3f0935682d190049a7408dafc24cea06a7be1266d07db400932e8427bf8498f406fe7c24bca01a280125d5041c40092e68280e00496d421c87c24b5a017e001259d01037f092ba8033af8495b4001efc24aba044cc01253d0713df0927a8719c00493b41731fc249ba16bbc0124bd0cc57f0923e81a60f848f940f3afc247aa059a00123cd08d77f091da8588f0048eb40d8e802473a1216801237507faff091b68142bf848d7406cb7c2467a05d2be122f50b88a00917689153f848b741577802457a0e42401227d04b280090fa85145f8487b41a0880243ba14e8be121bd0790c0090be805e000483f418e0fc1f7852f1c000fba281a1bf07dc94bc6ff83ee2a0a60001ed860c707e0f69301d01f07b45831c2003d98c11a0801ec96052ffe0f63301d02007b1582340f83d86c1f67fc1de4300aa000ebc3813b40075d1c97f6003ae4e369ffc1d71713037e0eb6382cfff075a9c4aba003ad2e174bfc1d667242a000eb2b952cff0758dc27b8003ab8e1fe0fc1d5a720857e0eacb89023f07559c3ed0003aaae6dec001d537005e800ea7380d0ff07535ca3be003a96e5798fc1d4773d847e0df2184093f06f11093f200378485133fc1bc1429d7000dba1013d7f069e2020ee0034e903eb6fc1a7280b36000d38c04aa00069b2047a60034d50394cfc1a6980d1b800d3340232c0069960205a0034c7037ac7c1a5c81e3fc00d2d401fae0069660556b0034ad008447c1a55802243e0d29c1c9d1f0693a02cb900349b013b57c1a4b80dc9000d23c03a2df068f2030e4f8347502afe801a39811afc00d1b40ba65f068d601642f83467021087c1a2e810a0c00d16c07d0e0068ae0285a00344f04a17001a1e8073d800d0ec08233f0686e03c0af8342f0258c7c1a0f80fb4000bf218cf2a005f11034faf82f8482e507c17c141155be0bbe283ed0005de947719002ef2a2bd87c177652bbd3e0bba10c97e005dcd4aef4f82de84531c0016e6336f5fe0b7298fea3f05b7189c77002db4c66aa7c16d9625f5c00b6b302bd6005b5583962002da6c79c0fc16ce63476800b66b1d576005b2d90006f82d8eca8220015f4206a4fe0af3187d9ff05794c2926002b8c804c5fc15c543a03000ae1a2f1bff056ec4103ff82afca052680157d502fa800abe382e8ff055ed4222df82af4e287d0015797008b3e0abba82b25f055d9c3608f82aeae707afc157520ba4be0ab9b88fac0055b9c4465f82adae0ba3fc156b71ed1400ab3b8596400559cc2f51002abce088580155d717b7be0aadb82363f0555dc0841002a9ee1158fc13f890c848009fa48ffb0004fca44507f827e3202067c13ec90faa7e09f5485a92004fa648fb2f827cd24fdc0013e590fe7be09f1c82e9a004f72407120027b5228c07c13d99173cbe09eb4883f3f04f56468a10027a72564f0013ce91873fe09e6c8e6b4004f2e459e1f8278f22468fc13bc9065b0009dd48c360004ee644b0300276d232e47c13b5926383e09d9c856b4004eba42572f8275b20186fc13ab91e570009d3c8e39df04e7a4bd1000273b21beb7c139b9234c4009cbc936e5f04e3e426320026f921f7cfc137a90a908009bcc8208df04dda41b010026eb21a87801373901637e09b7488361f04db641f4bf826d720810001367900f14009af4841dc004d76459b4f826b72017e80135790dcb4009a7c855b0004cfa44ab1f8267b22c5500133b914b97e099bc83e7c004cbe40527f8263f229fd000fe4311d2be07e220bdedf03f090ff09001f8287714fc0fb423cf20007be28dc67f03de94e3ec001ef2a4497000f76532d9fe07baab5e0e003dd093647f81ee6a0602000f66321af8007b29aae4c003d6c49b41f81de843f9a7c0ee632454be077298b822003b7189ae1f81db6246fafc0eda62e2540076cb0e92bf03b59815eaf81daac03cffc0ed363940400767320737f03b358eabaf81d96c8a63800ec762a89be076320c96e003b150c33af81d86842bffc0ebb11aa340075a90d5b9f037d0825d0f81bcc609d97c0de5308638006ed88b78000371900168001b8a82b38000dc348140fe06dd880bf00036d482f22f81afca580bfc0d7d535d98006be3829820035ed407dff81af625ac6800d7a70bde3e06bcb974280035dd40c5ff81aece4202fc0d75710e38006ba90441a0035cdcd4aaf81adce1c3c800d6d734cf7e06b5b9009e00359dc4873001ace655f3fc0d5e71717fe06aeb8563a00356dc11f5f81aaee7790800d4f7534e00067d8807dff033d485cf00019ce67714fc0bf4211420005f3186b63f02f94c85540017b6255137c0bc64192dc005e2a18675f02f0d05c11f817762a73d000bb5237e7be05bf28b867f02df54abcf0016f6a302f000b7b12f9b8005bba95aa7f02dd48c3f40016ce64facfc0afb11aa340057a90cd4e002b9cc3e860015bcc20d0800add6392f7e056db07848002b5d8287300159ec426c000ac740a03c0053e400865f029ea00b12f814f301d05fc0a76801cc00053ac04f100029ce042cb0014dd00ce1fc0a6d801903e0535c0c5dbf0299e0072af814bd00997000a5d802f7fe052dc03769f0295e079c800149f00501e003e2b04ac1001f0d80219700f4ac0d913807a360f15e003cab04c64e01e4d84964800f1ac09c740078b61600bc03c3b03a0be01d9581aff700ec6c3618c0075563e5ca003a9b36ada001d35911fd000e96c2896780747604e8dc039ab14326001ccd84b5e700e5ac4cfac0072b6003e7c0393b0156e001c7582c78f00e36c2069c007176048ba00387b042cb001b95815bf000dc6ccc33f806d562949bc0369b03bb7001b359e157f00d96c0c064006c760aafe0035ab01407001acd9256c800d5ac5e4ab806ab62a22bc0353b2521de01a7591b3b000d36c2eac00069760a10bc0347b0ce030019d58e6e8700ce6c28a578066d657e1800335b12910e0199d8759f000cbac185738065b67b6e7c032bb04887e0193d84881700c7ac0ece80063b6375480031bb0abdce018bd8661af00c3ec01cab805e560834e002f1b0dd120017558b057000ba6c0cbbf805cd610f4fc02e5b03c7600171d88b6e700b6ace913f805b3629122002d6b253b6e016ad866ba800b4ec86ca38059d67385a002cdb007a0e0165d81fecf00b1ec81538005756097a5c02b9b42e62e015b58c5c1f00ad6ce25cc005676043ce002aeb1053be0156d8d370f00aaec0af338054f64d6860029eb018a4e014ed992d2700a6ecaf3700052f6093920028fb388770013d5a6a070009e6c34367804ed61f7dbc0275b40bc1e0139d8b9388009bacf0fc7804db625e6e0026bb342fc00133d9834180097acaf054004bb686c31c025bb2ae6c0012bd88abbf0093ec84f138047d620ff40023db16c750011dd825308008dec4d0d40045f615afbc021fb02631e00f8d946208007aac6c044003d3623860001e6b023a1000f2d8398080078ec282c3803b561d975c01d9b0e6f2e00eb5879ee700756c61e30003a7636c52001ceb2c582e00e6d9553b70072ec37cbc0038f612091c01bab1c28be00dcd9b2527006dac117178036b64593e001b3b2d67ce00d759c6640006b6d5cffc003576857c1c01a7b2b687000cf581307f00676cfecf780337631f2600197b01fed000c7d8fef28005eac0fcef802f3624383c0176b19dc4000bad83782f005cec2516b802dd64e5ce0016db08fcc000b5d9675c70059ec2c423802bd653f3e0015db21f7be00add8169400055ec006af8029f61a9920013eb1a569e009ed8c88b8004eec1cd640026f6164f1c012fb0de19e008fd8c0dbf003eac3c7b7801f3672b12000f6b08fb80007ad8aae87003cec3f418001dd615c40000edb2d608e0075d81a0f70039ed1abeb801bd60d24bc00ddb81cee0006dd95d57f0035ec323040019f61285c000beb12ce00005ed828437002eecb08ff8016f61793a000afb076a20004fd821e9f001facad40f800fb6099d40007bb13ed40003bd874bf0001bec3aa17800bf60bc0bc003fb
set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000000 in
def check_nxxB : Checked (transition false ((sx).drop 900) sxxB) := ⟨trans_eq (by decide +kernel)⟩
theorem nxxB : transition false ((sx).drop 900) sxxB := check_nxxB.valid
def sxx : Pairs := mx sxxA sxxB
theorem nxx : transition false sx sxx := trans_split 900 nxxA nxxB
def sxxxA : Pairs := load 21 24 544 0x31a50fb48201ebb87d930c02823fec5040cb49ff6151000d1ffb0920001187d84500008c3ec1240e1321d254607df0fe92930452b074945808303fa498c068d9fd24a606635fe924b05d7787491980d06ffa48ac0883e1d243603eadfe8d2206b7b7f46890215883a3428287e9fd156300facfe8aa98c83e0744f142df43fa274a214bdfd13950a230fe89b2818b27f44d542fe643a266a65a1bfd0d631283cfe86a981e3a8742b48267003a14c8005481d0a5406c64fe851a011d08741b48004ebfa0b4c00275fd05960640a0e82b98009d7f415980008c3a0aac002bc1d0536000d1fe8273000f507413580071c3a096c0038df217a8001e9f90bcc000aefc85da00008be42eb0002761217380015df90b74000117c85b600008be42d7000301f21678001c6f90af402b6b7c855e038dec2429f009c0ff213e807e800909ec0107b8484ee002e142426f000e41f212f8055d2f908fc000117c827d812ea7df790668b67efba622016607dca08922efbee28c79507df712617ef9ef694401bca07b4920126383da450119a01ecd04130c80f6551014a9f7b27180a54fbd934c523dfdec52402e75ef616400e3df7b0aa0668483d84d0169781de4423f10e0ebd0311935075962837ac03aca942d5281d652a1eb200eb265055d1f7592a8f1a47bac8d4c0e2fdd5d44371a80ead231619ff756898c0e303aaac991a67dd53c810ae00ea9d40d399f754da0890d03a9ac860e97dd4a66108bdeea2e502616f7516a81efd7ba8ad42865bdd44ea311d80df22109c6bf6f1210303403784c444c5fdbc0a4049500d25c60ab16f692d3031fe03496581598bda4acc27cf3ed255600bc2f6929b0483003493983708bda49ac029700d24b607a89f6923b04eb08344f943ed5bda27aa212620d13b51b9a10689ba8002303429d0065b41a0bcc173fc0d05d60219e0682db05f0cfb415d8156541a09ec0b4bbebf2211166ff5f1210724bfaf84c4451f017c0a4170080bbca31187605de49900b2faeed0468b681774e4309a00bb8b30a33805b99080ee2fadba083259bd6d2c835ee3eb695400af4f5b49a16a00fad9d4410ddfd6cd240d0480b64f3171d605b0ba0d9e102bcc84422afd5c4a40233e0abf41027c1055e598b2f17aacb9409f041565aa0fca20ab2b50f29105593a8ac0602ab4ccd29881553e818a080aa2f50cd0304e5e382aec7a72e9c5e053d3972e165f609cb6703962f4e5ab805dc7a72cdc072801395ce03e77e9cad706676f4e55b8716382729dc24d5fd393ce0fdfc09c9d70c2ab04e4db840d882725dc2d2e3d391ee41b53e9a7e60f8e804d3eb040a5fa69ed804f10134eec3049409a6f609714f4c5f3816b38262f5c223f013176e1253c098b77036a2f4c57b83da47a627dc5e38fcfe442365b807e2420843003f098800b1f9f8148b5c93cf794624c7207bc930d88403dda083e5d01ee9c86c1bfcf71662a7c7e7b3211c78403b9908024d81dba083d82c0ed2c8407d807695407bd7f3b49a11dcf01d9d445a4f00ecd240a6f3e764f3233e003b1290e2cef9d85d011a6fcde64234191e6e2521c702f35fa083a3d01af2cc8342fcd65ca4f89006b2d50a500f3595a8487e79ac9d51a2700d5a6617afbe6a9f40b1dbf3517a8a5f0017cc8468cd40bc4a43cf09e5bf41103a002de5981357815a5d01b5fbca4bcc0c95c0525d600f5a0292db0123601495d80b8000a49ec264dbe513f504641f282fb0884cf8fcc849e01fc7c4a40e56203bf41115f0f1de5980be980da5d02acdbc565ea4ca9f01f685122b980fb228321cc07d89430cb1c3ec2a61f1801d3871a963f0e9a3941828074c9c8af7bc3a62e2150d01d2c719c1a70e9538b1253874a5c2990fc3a4ce00a2ce1d2570b7b0f0e91b8035a387471c595ffc3a34e24b99e1d19710991f0e8b385335387455c65d1c03a26e2998601d0e70aecd00e86b9479f40742dc21955c3a0ee5f585012f891a0fdf097a487d85c04bca49b6cfc25e320b740e12ec9194277097548253bb84ba6457a4e025cd261579012e591cb6970971c8e716f84b7240e5dc025b52080d1012d9914283f096b48590c404b5646375e025a722ba37012ce912700f0966c860bf404b2e466819c258f20e382e12bc9097fef095d4818e6804ae642e2ac0256d23d932012b5939e1c00959c8f3cdf84aba4523d00255b23ab72012ab9341a2f0953c9d4f9404a7a4ebbffc253b236ca90129b93610af094bc9619d404a3e40cb99c24f92065be0127a90dab40093cc883a20049da43582bc24eb229996e1273901e5c80937482c95c049b6450c6c024d72170dd012679035db0092f48bcd7f84976447010024b721d9d5e1257908b5270927c883967848fa444dca0247b25f889e123b9276978091bc8ba687848be4570700243f2e3f8400fbc4172b8007dd233fc8f83ee50fa0f3c1ed8a603e9e0f6a547cb6f07b4a8d53a803d9940becc01ecaa22bf600f6350264b7077910c888803af183fe25c1d74c0a60b00eb961e21c8075b30d635f83ad585139601d66c2951c00eae62683a70756b06460383aad86e917c1d4ec3b8e1e0df22465e2706f118622ab83784cc3571c1b742422cbe0d3c705a498069d388c30b834e5c57da401a6ce8ddc800d35704ed7f0699b9861d7834b9c3ae2601a5ae3d91f00d2b7362b2f0693b94569c03479c674d3c1a3ae09440e0d1b709ec0f068bb8a62f80343dc0992e017e442816d00be23114fe005f09a249e782ef901405fc177a850cda00bbb403f34005dd08698fc02de849241dc16e64b515000b6e5096cf005b6a9b8b3782dad406107c16cea7de6400afa10a1fbf05799000f6f82b8cc3d9d00157e83be31e0abe6118480055eb00c17c02aed807f600156ec3a0b300aaf60d629004fe40a0bdb827ea0b41de013f300de8ee09f68104d7f04fac0c7cb4027ce08fbd9c13dd007122009ed81c57d704f5c117e000279e083a54013bd01ff37e09dd820366f04edc0bfd3f8275e063e740139f0215f7009be81dabd704dec055290026ee032e3bc136f00190c009af80e479004cfc67920001fc88c94b000fc460a150e07e134d3c0703ed0d78c5c01ef90e0495c0f7a839899e07bb4a3df5803dd0811ccb81eccaff84fc0ef4282f9fe07732308c9703b729c1e8c01db55a96fe00ed6a2bf9ee0767509df8003b19c5e56801be84d3e21c0de644a78d006e3313ab9f035fa179f5c01af986bf69c0d7ac0e3bae06bb62d8b18035bb1d572781abd98447fc0bf42ace9be05f320195ef02f19a34af7816fd0071d000adea0d91b0053e7049b87029eb8255fb814edc2fc01c0a6ee24a760052f70a88df028fb8fa14800fe8477401c07e645ace2e03e333ff18f01dfa1775af80dbd408da8005f920897ae02fa92e7087017cc85e49f80bda46391c005eb24d6dc002f390370b701774829f2800bb6437ac8005d72593a6e02e790ff260016f4820ff000b764431c7c05b720e3c1002d791850d80167c8a0c7f80afd81a8500057d20c84a002bd9011b98015dc820ad400ade42f0a20055f24df24e029f905446f013f481da7c009f643717a004f7224d10e02779072edf0137c821f940097e4248740047f2ccef7e01f8a3804f000fa5580e80007ca8d26fbc03e343f777e01eca2530ff00f55474318007a69b4683c03cd478414001e5a0cf89f00f1d326d18007728cfc03c03b548f167e01d9a564fff00eb514743f80756841694003a75b3b80001cead8445f00e6d028de80072e80eb400038f41702fe01bca3b4c1f00dd53ee5f8006e68293d40036d43afd9e01b5a5541cf00d9d35b09f806ba83913fc035b458d0be01aba65489000d3d2570778067aa268c00033b417679e019ba3e0c5000cbd11c3e00063e859d57c02f94020cde017aa564b8f00bcd02e2d8005da8e4fe8002eb43fe5800173a227a2f00b752b2f00005b682c0c0002d74dc98fe0167a366d2f00af526ec9000576886e2c002b742fff000157a0f7a2000a7d011b50004fdf651200027d549bb9e013da4a2110009dd26f8af804de89c8840025f4f4435e011fa0b4b40007e525e730003ea8b2618001f346999be00f6a3261ef007ad24c9d7803ce998190001dd4357f5e00eda4012ff0075d21a4800039e8cc9ffc01bd418c3a000dda500050006dd0a92b00035e8f5893c019f432f80000bea2b4bcf005ed005e90002ee84c3740016f413c77e00afa1a809f004fd37537f801fa8d0a00000fb47efafe007ba454650003bd039b3f801be8660dc000bf444d280003fa
set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000000 in
def check_nxxxA : Checked (transition false ((sxx).take 716) sxxxA) := ⟨trans_eq (by decide +kernel)⟩
theorem nxxxA : transition false ((sxx).take 716) sxxxA := check_nxxxA.valid
def sxxxB : Pairs := load 25 23 570 0xe82ff6908300e4d1f690410ae1dff64c4206927ff628210197f1d242c503a81fd242a507005fd2429506d3cfd2426504406fd242550256c1d2423500e3ffd2413303f661d1a4830937c1d1a262269ee1d1a1410dd19fd1a0a30d849fd1a09307ed41d156420b2331d155310e6151d154520481c1d139440741b1d139240a99f1d13914201501d134e302a381d134d32d799fd131640c6381d13154088881d13134092a8fd0d6420fb3ffd0d53101805fd0d4520807cfd0ad2104eda1d0a4a304c721d0a493049bdfd0a2720dab21d0a0b3009081d06d2107da01d0565210c55efbc84235e49efba62100e830f690a300e830f690930d2500f668210ae1e0f64e420ae1e0f64c520940f0f629211c60beebd0423688ceeb216405e7b0eb2154053860eb21341232deeaea210c8640ead24216465eead1310061deead052091970eaab213ecbd0ea9ca303e8d0ea9c931d717eea9a72239720ea98b3020ee0ea6b21181660ea525203844ede242108e400d242e509a8e0d242d50851c0d242b508bd80d2427521b630d139641b7f2ed139541a641ed1393422b87ed134f3188da0d131741a0bded0a4b302a580be24210862b0bbc8521af250bba72106fb2eb6e821193930b690b30883eeb669213b6baeb64e5215b460ab21741e288eaad2523325deaa9cb325b57e9c85e61180409c85d601dbae9c85b60005409c8576160bb09c84f61999a09a72e51778de9a72d50ebb5e9a72b504e5a09a727509d07e9a69f407b5009a62f500ded07e242115efee7bc8520de6207ba7210068b076e8211a215e7690b3074f7e7669213089d0764e520a18ae6b21740aaaf06ad25233a2c06a9cb311ce0e5242f502303e513974063d5e1f6904011f601f64c30721e01f62820381a01f6151208ca01f614405cc801f612407e5be1f611412a61e1f6092227c201d258615c97e1d25460807c01d2526114abe1d251626231e1d24c60684e01d24a61474601d249612cbe01d24660e31201d24562b08be1d24360ef47e1d1a441617601d1a240d72fe1d1a142586201d15631843de1d15531d0c5e1d13c51c15601d13a51615de1d139501df5e1d13650ea75e1d135502057e1d13350b541e1d0d631f5ac01d0d532438e01d0ad2056f1e1d0a640974001d0a540e53c01d0a343cfc9e1d06d20f87c01d05c60db99e1d05a60337401d05960e007e1d0573101dc01d05660be61e1d055608d0601d053607e6001d04e6156b9e1d04d60856de1d04b6061ebe1d04762178be1d02741bc3a01217c81209fe1217a80830601217980ffd9e12176804b2fe1217582e042012173818085e1216e807f5fe1216d8084cde1216b800d31e1216781934a01215e80c677e1215d822c51e1215b80491be12157807f2801214f80fa2001213e81a6d7e1213d8031bc01213b80a4b7e1213780605401212f80bf6001211f80a081e1209f615ed000fbc8383d9000fba6225427e0fb94127d07e0fb8a34e84000fb89308943e0f69440922be0f69240351400f6914148e7e0f668209d97e0f65510638fe0f64e30638fe0f64d35b23800f629223577e0f616416e37e0f61541771fe0f61340fb3fe0ef22120b8de0ebd03147a7e0eb2c505d9800eb2a53200be0eb295197f7e0eb26506f0c00eb2554904800eb2354b05000eaea24f817e0ead23424f000ead1325827e0eaab226c8000ea9e4109d3e0ea9d43de6c00ea9b45067be0ea6b212e9800ea53320127e0ea2e51bf0800ea2d50bfabe0ea2b516e4c00ea27518f5000df2210d35800de24225b4800de131168c3e0de05204a73e0d25c60886e00d25a639b91e0d25961fe6fe0d256633b9c00d255622b7800d253619bd7e0d24e64b92c00d24d62067000d24b6061d800d247617a4fe0d13e5569d800d13d504cd3e0d13b522283e0d13754c09000d0a741c967e0d05e608c73e0d05d605bf400d05b610d1400d057610ecc00d04f60fb4000bf2211107800be242210fc00be1310859fe0be05208f1c00bbca332387e0bbc932542800bbb4141ec7e0bba721359be0bb8b30878400b7321040bc00b6e82456c7e0b6964462c800b695467a5400b693442f2400b67512722800b66924e49800b64f30850400b61741a57fe0af3213d35c00ae252099d600abf41054f5e0abcb3313a000ab2e508547e0ab2d508713e0ab2b526ad3e0ab2750c503e0aad332a08be0aa9f40363fe0aa2f5207dfe09cbc7174c8009cba70c780009cb970e95be09cb670be3c009cb570cc05e09cb3710ad8009cae7104f0009cad71c3b8009cab7342e3e09ca770213c009c9e7132c3e09c9d70ad14009c9b7107d7e09c9770da8c009c8f704ef0009a7e607e37e09a7d614c60009a7b60e34fe09a776039c7e09a6f6017b00098be715e900098bd71f81fe098bb7077f80098b77087d7e098af7091c000989f733bafe07f2211e3cfe07e24246c43e07e1311ee64007e0520f74be07bca323d77e07bc9340980007bb415af8be07ba724fd64007b8b307344007b32101d9fe07732104fa60076e82660e2007696438193e07695459037e0769343918be07675177febe07669248107e0764f35977be07625220864007617428320006f32158a86006e252036dde06bf410160fe06bcb33c576006b2e50605fe06b2d526b45e06b2b500ae4006b2751670be06ad33090d7e06a9f41ec88006a2f5062ec005f32147625e05e2521d966005bf4121ff4005bcb334f79e0569743a0de00525e61b287e0525d60bf87e0525b6024a4005257634a33e0524f60c017e0513f5010fbe0505f61b7e4003f32134490003e25206146003bf412b002003bcb30ed2a0036974000b6002b2f5279ef001f68528fd2e01f6452f2b0e01f625182f9001f61538d39e01d38711766e01d34799f0ae01d32748e12001d3172e203001d2c74bcc5001d2a722e7ae01d2973f425001d26744bdae01d25754d0c001d2372e4fbe01d1c7382c7001d1a72351e001d1972d565001d1672ee9d001d1571beade01d137607d3e01d0e743484001d0d760769e01d0b700cc7e01d07735d1b0012f891e694e012f4988b0be012f293ec640012f192cdf6e012ec9430c30012ea9173c4e012e99c2ce40012e6970384e012e5901118e012e3951465e012dc905d900012da92e7af0012d994c2c60012d693330b0012d593a200e012d39ad018e012ce98daed0012cd928b60e012cb9058e8e012c793c3b70012bc905b2ee012ba94ffeee012b996bfbce012b6925336e012b590f48e0012b3921cdf0012ae91b0b8e012ad911b75e012ab92f0f20012a7902ff0e0129e92b9e700129d92cb02e0129b934f2a00129792afd7e0128f930e6800127c9173afe0127a90b4a8e01279912845e0127690bdf1001275910de900127390682be0126e9344dae0126d91ba78e0126b91baf400126790403de0125e90e2cf00125d9144cae0125b90fa7200125792793300124f91cb3600123e911f1300123d90c6c800123b93725fe012379065e7e0122f90874ae0121f9266ee000fbc407d9fe00fba41e94de00fb940d64c000f6c50e99a000f6a51b840000f6950e04be00f665011a5e00f655001a8000f63503ed0000ef221ec84000ebc641d0de00eba681f79e00eb9635b47e00eb6607da0000eb5692e5e000eb360638e000eae643c76000ead643720000eab645a35e00ea76063d3e00df2200d99000de2312c76e00de130534c000dba13f672000d3c70e9c6e00d3a74721d000d3972da80000d3671f5ace00d35704d2ce00d33706387000d2e731728e00d2d735f5be00d2b75af9a000d27702efbe00d1e70f09ae00d1d7093fce00d1b717cf3e00d1772ba2de00d0f703ecfe00bf2202c40e00be2302c40e00be130f4a6e00bbe403ecfe00bbd413377000bbb40010be00bba10010be00b7a10bc6fe00b73204234000b6e502965000b6d50315ee00b6b506510000b67509827e00afa103ecfe00af3222744000ae3329422000abe60bc70000abd60947ae00abb60fb3fe00ab7623e76e00aaf6215820009fc8321f3e009fa84f8a5e009f98208da0009f681f6800009f584bdea0009f380b0dce009ee81fd46e009ed820bea0009eb848917e009e781f8f2e009de80fb3fe009dd806dc10009db81b7afe009d786b1480009cf81ad680009be83e52b0009bd80e3050009bb827c7be009b78185f5e009af827325e0099f80ceec0007f2201ea80007e23158b80007e130bcae0007da11d232e007be42de70e007bd4056cde007bb413893e007ba1062da0007b32185b400077a104cafe0077320b200e0076e5167d7e0076d512061e0076b5013150007675252f4e00763313893e006fa104cafe006f321cec20006e33283b90006bf412518e006be6471aae006bd600f9d0006bb61ab730006b763dbb40006af60bcae0005fa109865e005f32252f4e005e33283b90005bf41773de0056f530ddae0053e71358ee0053d705c1800053b726525e00537718ec900052f72f55b00051f7046f3e003fa107da00003f320afe40003e3324f3200036f523c480002fc917402e002fa9059c0e002f990770a0002f69145fee002f59036430002f3920b81e002ee90f8980002ed9097730002eb90ccf2e002e7946ab00002de9054c90002dd922646e002db90acdd0002d79124f4e002cf907da00002bf62093ee002be901531e002bd902c96e002bb909f620002b790d41e0002af90290600029f91953de0027e91d4b6e0027d9352ec00027b90196600027791994100026f924a1fe0025f90ae8200023f90981c00013f7
set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000000 in
def check_nxxxB : Checked (transition false ((sxx).drop 716) sxxxB) := ⟨trans_eq (by decide +kernel)⟩
theorem nxxxB : transition false ((sxx).drop 716) sxxxB := check_nxxxB.valid
def sxxx : Pairs := mx sxxxA sxxxB
theorem nxxx : transition false sxx sxxx := trans_split 716 nxxxA nxxxB
def sxxxx : Pairs := load 28 26 201 0x59a5fe89c85200b34c3a269c8402b9c00fb48420906cfc3ec98841264600e92164033c37c3a485501c9b7f0e9213400ae6fc3a349082b7bc00e8d1310c426fc3a341481ca4e00e8ab2107293803a2728c1ca4e00e89c9307035003a269c85012bf0e898b315e0c7c3a1ac8419e1c00e852520c455fc1f7908402b9bf07b48520906d001ec9c845411ff075e82117433fc1d642cc1ac840075692113a10001d53948172800069217405b24001a272cc2d163f04e42f509d0800134e5d012740800fb48308bcb0003ec988295a2800fb14106dcb9c03ec28c085fd800fb0930887aa003a4b1400c0d700e92a5041d35c03a4a54450f1700e9265080a35c03a495431c94800e92350ed58dc03a348c3610b700e8d1311d91fc03a2ac86064e800e89e41f969fc03a275057038700e89b4115a5dc03a1ac838b37800e85330bf969c03a0b94121cc000e82d5003057c03a0ad426701800e82751a763bc0242f9c1170980090bd7051cae00242edc29e6780090b770b9ff600242bdc1470af00909f709eff0001f7908b8113f007dd310602efc01f714808fee0007b4a306b4f7c01ed24c52b44f007b34108bcafc01ec9c8131310007b0b314ba60001d7a086ad5a800759640acbbfc01d6550063838007593428feafc01d5d443bdf80007569240c987c01d53cc5d6cdf00751740b8a3dc01bc4845396f000692e500e76dc01a4b541fd23700692b5033fa4001a49d474f92000689f401f973c01a0bd44196d7005f12101f67fc017794839ac10005b7410c019dc016d2cc0bc70000559741be0a2001397981b7aff004e5d6026b30001396d81b7aff004e5760bd3e1c01393d837331f004d3f504ba6fc01317d86fbfd0003f1212a0855c00f79481051e7003b7410bd9dc000ed2ccfa0a17003597406a7f7c00a4bd47eb5e0000fb440b8be7c003ec902a919f000fb1424ca280003a7185cbbbf000e9a62334bfc003a658082dbf000e966089ad80003a5589c8080000e9360549d7c003a39879eec0000e8d613b7f00003a2d848a1df000e8763f12b000025f202e84ff00097a817aaefc0025e606218ff00097680bc6ffc0025d6106b040000973807ef4fc0025ba03b443f00096d808fd97c0025ae03f1a9f000967811e09fc00257a01f67ff00095d80cfe17c00256e00fb3ff0009578203628000253e0338e4000093e80490cfc0024f60195d8000093b80c1287c0024de038eb1f00092f80c7210000247e0bb633f0007de304adf00001f74c50863f0007b6415090fc001ed5058c1400007b3406420fc001de4548b3ff00075e518a8a80001d75401d92000075b51e3c800001d5d4047b000006f911bb0e7c001bc481917bf00069e628abefc001a75801d17f00069b61b870fc001a5d86b053f00068f606421000017e441da0df0005f12151570000177cc605fdf0005b740d68c8000157d508c83f0004fe709fb7800013f5c482d600004fb71fa51800013ddc2501600004ef702ba2fc00137dee506800003f912319200000fc4a0d16800003df32195200000edd0b1400000035f532d7500000a7d837fb3f00017e80064dfc0005f603aee3f00017b802676000005de076250000016f802027fc00057e0033b7f00013f84b8b77c0003f2455a3c00000fa95a2bf000003e643431470000f690d550fc0003d64e887970000f390d81ebc0003ba46106af0000ed9218e4fc0003ae5e89ec00000e792afcd6000037a46e52af0000dd9094f38000036e4b7dabf0000d79536711c00033e439421f0000be90d4d3800002f6470b22f0000bb9029c2bc0002de44755400000af9744130000027e4d011e000007e9253db800001f64041d5700007b90aee7400001de43aefe800006f90b9acfc00017e59929df00003f9
set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000000 in
def check_nxxxx : Checked (transition false sxxx sxxxx) := ⟨trans_eq (by decide +kernel)⟩
theorem nxxxx : transition false sxxx sxxxx := check_nxxxx.valid
def sxxxxx : Pairs := load 23 25 43 0xaa1c07da4210aa1c07490b30aa1bff469210aa1bf87da423b1b4007d9311e87c007d8520aa1bf8749640aa1bf8749341e87c00746923b1b400744f31e87c0074174015d7f8485f61b360003ef2113e5ff83da523b1b4003af4125d7c003acb309443f8349743079800272f51bdd00007da33dc5ff807d931bdd000074e53dc5ff8074d51bdd000074b53dc5ff80747504083f804be733243f804bd7069980004bb728827f804b77113b40004af71de0bf8049f7207c00003ef221e900003db33926ff803af443d2000034f592c9ff8027f665bb00000bf75dbabf8007e89d75000007d841273f8007b843d2000007782493bf8006f815d0ff8005f808003f8003f8
set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000000 in
def check_nxxxxx : Checked (transition false sxxxx sxxxxx) := ⟨trans_eq (by decide +kernel)⟩
theorem nxxxxx : transition false sxxxx sxxxxx := check_nxxxxx.valid
def sxxxxxx : Pairs := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000000 in
def check_nxxxxxx : Checked (transition false sxxxxx sxxxxxx) := ⟨trans_eq (by decide +kernel)⟩
theorem nxxxxxx : transition false sxxxxx sxxxxxx := check_nxxxxxx.valid
theorem closexxxxxx : closed 1 sxxxxxx := closed_nil _
def sxxxxxy : Pairs := load 18 27 24 0x2e56d01f610972b680e8d04b95b40741665cada0242f52e56cfef690972b67f692ccb95b3f87d845cad9fc3a642e56cfe1d1a172b67f09798b95b3f84b6c5cad9fc24f68b047000fb8972b68007b4972b68003ae6b95b4001a742e56d0009fac582380017da2c11c0007ce5cad9fc03d75cada0001dbae56cff00ddcb95b40005ef1608dfc01f7
set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000000 in
def check_nxxxxxy : Checked (transition true sxxxxx sxxxxxy) := ⟨trans_eq (by decide +kernel)⟩
theorem nxxxxxy : transition true sxxxxx sxxxxxy := check_nxxxxxy.valid
def sxxxxxyx : Pairs := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000000 in
def check_nxxxxxyx : Checked (transition false sxxxxxy sxxxxxyx) := ⟨trans_eq (by decide +kernel)⟩
theorem nxxxxxyx : transition false sxxxxxy sxxxxxyx := check_nxxxxxyx.valid
theorem closexxxxxyx : closed 0 sxxxxxyx := closed_nil _
def sxxxxxyy : Pairs := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000000 in
def check_nxxxxxyy : Checked (transition true sxxxxxy sxxxxxyy) := ⟨trans_eq (by decide +kernel)⟩
theorem nxxxxxyy : transition true sxxxxxy sxxxxxyy := check_nxxxxxyy.valid
theorem closexxxxxyy : closed 0 sxxxxxyy := closed_nil _
theorem closexxxxxy : closed 1 sxxxxxy := closed_node nxxxxxyx nxxxxxyy closexxxxxyx closexxxxxyy
theorem closexxxxx : closed 2 sxxxxx := closed_node nxxxxxx nxxxxxy closexxxxxx closexxxxxy
def sxxxxy : Pairs := load 27 26 134 0x75601fe89c84233ef1f87490a303607803a484993eea7e1d1a0847560200e89c841a450b8744d31242513c3a26290b4b8c01d0a48415437f07b48420d9a1783ac8523dc30c01d539088a31c00d242cc1b34300689ca42d15f802721741035820134e59855ac7e01f610867de4000e92882d2e300074924036077c03a48a0e93e0001d1a08b7691f00e8aa2b9cb8f80744e31e7ba7c03a2698b37e3e01d0d4458d73f00e8524a69bef807416404bb88003a0aa02e4e0001d04d07d7b5f0090bcc2fe45000485d62c378fc0242db1aa518001215d803dcbf00909ec448720003ee21100670001ed210ec6cfe00f64c412393f007b0a4173d3f803aca342949fc01d6499f1378000ead0548a8bf00754e4d39b80003a8b3281030001a4b20da94fe00d25504ebdff0069268bba7a000344f33984d0001a0ba0bf7a3e00bbc8401851f005b4a42e865f802acb3083e27c0139729f9a13e009cb549658bf004e56ab9185f802727509e007c0134fa58abf800098bd5447f5f003de4200c28f801da5233c7cfc00d6598b7c2fe00525d14da450000fb0615a15800074c5502397c003a528403540001d254f3e530000e8ca438d90000745542e9c40003a1a9f5fe600012f1c23f75f000974e3163af8004b970eff93c0025b387481400012d5c5ea590000966e0b3abf8004ae715515fc00256b8fca77e0012adcbd23bf00094ee04927800049e711f0a000024eb894136000126dc201bbf00092ee93556800048f742643fc001f7130abc9e000f68cd2184f0007b27af51f78003ae484d8800001d6a0dccc1e000ead059bf1f0006f020b29bf80034e515bb1bc001a6a845da9e000d2d60b1b5f00068ea6169a78002f811913200001779012c01e000b6cd15fb0000055e92648ff80027e69e98a000013eb3c6293e0009edb740b000004eec4c996f80026f647249c0000fc0af5cf800007bc91332600003b66a209480001af44274940000a7a90b50de0002f9c5eacef00017ae2798200000bb734572800005bb8bc22600002bdd65beaf00013eff1e39f80007c83c37a800003d42cc92400001e60b5301f0000ed0091ec000007589ace47c00039c05614400001ba1332b800000db0338ccf80006b8595850000033c2d8534000017a0793e000000bb013d0d000005b87679c000002bc371457e00013e2cc5a8000007d03e096f80003d83575f800001dc17180fe0000de05ab2ff00005f10155bf80001f8
set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000000 in
def check_nxxxxy : Checked (transition true sxxxx sxxxxy) := ⟨trans_eq (by decide +kernel)⟩
theorem nxxxxy : transition true sxxxx sxxxxy := check_nxxxxy.valid
def sxxxxyx : Pairs := load 18 28 24 0x35ebbfffb084d7aefffa34135ebbffe82ccd7aeffe42f535ebc007b484d7af001a4b335ebc000fb08d7af0003a6435ebc000e8d0d7af00025e635ebc00096d8d7af00024f6a1c33ff07dc4d7aeffc1ed26bd77ff075cdaf5dffc1a7435ebbff04fd6870cffc05f6a1c33ff00f9cd7af00003d76bd77ff00eddaf5e000037735ebbff00bde870d00001f7
set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000000 in
def check_nxxxxyx : Checked (transition false sxxxxy sxxxxyx) := ⟨trans_eq (by decide +kernel)⟩
theorem nxxxxyx : transition false sxxxxy sxxxxyx := check_nxxxxyx.valid
def sxxxxyxx : Pairs := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000000 in
def check_nxxxxyxx : Checked (transition false sxxxxyx sxxxxyxx) := ⟨trans_eq (by decide +kernel)⟩
theorem nxxxxyxx : transition false sxxxxyx sxxxxyxx := check_nxxxxyxx.valid
theorem closexxxxyxx : closed 0 sxxxxyxx := closed_nil _
def sxxxxyxy : Pairs := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000000 in
def check_nxxxxyxy : Checked (transition true sxxxxyx sxxxxyxy) := ⟨trans_eq (by decide +kernel)⟩
theorem nxxxxyxy : transition true sxxxxyx sxxxxyxy := check_nxxxxyxy.valid
theorem closexxxxyxy : closed 0 sxxxxyxy := closed_nil _
theorem closexxxxyx : closed 1 sxxxxyx := closed_node nxxxxyxx nxxxxyxy closexxxxyxx closexxxxyxy
def sxxxxyy : Pairs := load 22 28 76 0x3cc2bc0e89884f30af01d64213cc2bbf689c84f30af01390b33cc2bbf0e89883d80b003a14126117400e828c5ac51fc3a0932611740090b945ac51fc242d52611740090ad45ac51fc242751ec058007b084f30aefc1d642b6483400754c4f30af001d452261173f06928c5ac52001a4933cc2bc00689c83d80b001a0b30f602bf05b484f30aefc139643cc2bbf04e4d0f30af00134f3798578004c5d03d80afc0ed210f602bf0292cc9845cfc03a440f602bf00e8905ac520003a14261173f0097183d80afc025a616b14800096589845cfc02566261173f0094d83d80afc024e616b14800093583d80afc024b616b14800091d87b015fc01ec288e5a4000758da8952fc01d5316b14800069903d80b0001a54261173f0068d0b882100017710f602c0005b483d80b00015739f96ec0004f954dd00fc013d562d4300004ed640daffc01375798577f003dc43d80b0000ed23cc2bbf0035cc7b0160000a744c22e800017981d446fc005d60f602c00016d8d5c6800005762d628ff0013d9308ba00003c744d1cc0000e9d4dd00fc0039716b147f000d9c1d44700003573cc2bc0000cdd6e0c500002e73cc2bbf000b5cd5c6800002b762d42ff0009dde615dfc001e71e0264000075c9845cfc001b7080f0ff0005dcb58a400000f7
set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000000 in
def check_nxxxxyy : Checked (transition true sxxxxy sxxxxyy) := ⟨trans_eq (by decide +kernel)⟩
theorem nxxxxyy : transition true sxxxxy sxxxxyy := check_nxxxxyy.valid
def sxxxxyyx : Pairs := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000000 in
def check_nxxxxyyx : Checked (transition false sxxxxyy sxxxxyyx) := ⟨trans_eq (by decide +kernel)⟩
theorem nxxxxyyx : transition false sxxxxyy sxxxxyyx := check_nxxxxyyx.valid
theorem closexxxxyyx : closed 0 sxxxxyyx := closed_nil _
def sxxxxyyy : Pairs := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000000 in
def check_nxxxxyyy : Checked (transition true sxxxxyy sxxxxyyy) := ⟨trans_eq (by decide +kernel)⟩
theorem nxxxxyyy : transition true sxxxxyy sxxxxyyy := check_nxxxxyyy.valid
theorem closexxxxyyy : closed 0 sxxxxyyy := closed_nil _
theorem closexxxxyy : closed 1 sxxxxyy := closed_node nxxxxyyx nxxxxyyy closexxxxyyx closexxxxyyy
theorem closexxxxy : closed 2 sxxxxy := closed_node nxxxxyx nxxxxyy closexxxxyx closexxxxyy
theorem closexxxx : closed 3 sxxxx := closed_node nxxxxx nxxxxy closexxxxx closexxxxy
def sxxxy : Pairs := load 28 26 406 0x2eb083a27210810be90e89a6210b4a501d5390840611bf689c85204e2efda269c8412a8904d390b3075c5fd34d394804290f0e9214400796bc3a484901d6f900e9211406cb0c03a4824804dcff0e8d0420a773003a2a8840b782f0e89c8307118803a2698800a4600e898a302a00803a2624c3c7f800e86a2100f2d803a1490815bddf0e8513106bcd803a141480b782f0e82b2100ae6fc1ed2108241b4007b2621043d53c1d6428c07198f075909300162001d5a08409dbc00754e420dff9801d534c444a8400754c520b5e4401d4a4840c559f0692164031567c1a485500111a00692134047443c1a2728c1baccf0689c930e14d7c1a269c844ee4006898b306390401a14948188ac005de4210cf5dbc16d2148529f4f05b27210ea37c015642cc3b096f055692113a0ffc15539481b3f9004e42e5035a9401390b542470cf04e42b50a374c013909d42e2c9f04d396409d07fc134e55026a70004d39340597b80134d3cc0785a004d31740f58e800f7908436913003b48520ba10400ec9c841bcce003590b306c0e800d5a4848123600354e52000e3400a485d0171caf0289cb3039c5e003ec20c58e2d700fb041013265c03a4a1418c72800e924502da52003a4894318f7700e9215055d9a003a340c20761f00e8aa20c0c21c03a271028891f00e89a417328a003a26503be17700e86a233f58a003a158412efe800e852304134a003a144cff5ed700e83610729ca003a0b14287d3f00e82b2021374003a0a941f187700e82950b6f53c03a099410ca8f00e825503a8da003a08d45016ef00e813315260800242f1c35fb880090ba7198c6fc0242e5c44f5670090b6704f2d600242d5c3347f00090b3700af05c0242b9c121f570090ad701233600242adc2aa1df0090a7709bdb20024279c0182f700909d7070451c02426dc0162770090977031c28002423dc56d07700904f50cc23fc01f710820e57f007b48308bcafc01ec988e14e60007b14103405c001ec28c16d14f007b0930b5a41c01d6510018a5f00759240cee2a001d645011fd3f0075682147f58001d554455139f00754e30b6927c01d534c405f88007535129523fc01d4a481c65df0075164025918001d45504ffbbf007513412dc4dc01bc08452c35f00692c5038b29c01a4a9465e660006929513a6fe001a499449bbb8006925506919fc01a48d407ab3f00689e4147038001a275022c28000689b4251512001a14cc38ae0000682e50047c8001a0b5408e8a000682b5025d18001a09d489a728005f021016928001779085c08a0005dd3109629800177148309698005b4a32e117e0016d24c66a168005b3411169680016c9c824b770005b0b32513740015c4842b2f000055e5203ef8bc01565900dbd80005595402f2a8001564d09057e0005569230bbcc001553cc60351000551741d3ad1c013971839be2f004e5a6284fc60013965817dec0004e56612a5bfc013955807ecb7004e5360244c80013939808c260004e4d6007aac001392d8216568004e47600a18e00134f9417ee38004d3d5099959c0134ed4432418004d375078d440013179830fbd0004c5d61acae7c01316d834ba90004c576017583c01313d83e35ef003f021095b55c00f7908e8f8c7003dd3151718c000f71482b23ff003b4a323c027c00ed24d1e959f003b34108acb7c00ec9c8e9b7ef003b1210a5641c00ec2ccdc5e20003712112f3efc00d794835a8c800359641c1a5a000d655051bc7700359342052bc000d5a4855755700354f3296d18000d45d0e9b7ef002f1210b19efc00b7948cfbb17002b4b30f3e1bc00a4b942d300f00292d504d133c00a4ad44a420f00292751c3a27c00a27d022222700282f518b0fc0007c4848579ff001de52307a2a0006d2cc75c5ff001597407b7b80003ec10426b30000e98613293fc003a518793e9f000e926065ccfc003a45821400f000e8c6067f500003a2980c2e5f000e89624203c0003a19827bd3f000e8560b295c0003a0d82665af0009788116663c0025d2080143f00097281e52abc0025c6009d56000096c812d84800025aa0a0aeb000096982a3218000259a000ae9f000965808b6e0000258e0282f4f00095c81a2354000256a061a0a00009598174b00000255a05e3800000955808bea7c00254e078aadf00094e80a46b7c00253608214cf00094b81bb38bc00251e080dd8f00093c80ebd9bc0024ea012c71f00093981a12a000024da067704000093581636b7c0024ce03163ef00092e813520400024b602cfedf00092b80558f0000249e01627b000091e8157043c00247608463e000091b80e0f83c00245e043aa5000090f81cdfcfc001f70c9d94bf0007b4403d4300001ec900bb2c00007b1402c7cfc001d7141bcc8000075a5323ce7c001d6540fa3ff00075650d42c00001d554534d4000075351303d00001bc0867aebf00069c61e647c0001a69870097000069960f641c0001a5986b6a2000069560d9d03c001a4d87416bf00068e60930c3c001a35889540f00068b61331cfc001a1d82effbf0005f0225dc500001778c3063c00005dd31a8d67c0016e441c75af0005b6413b5e7c0016d50af086f0005b34530b6800015e44fa28df000571212dcf0000157cca3d56000055e5078ca8000157542c006000055b51e34c7c00155d45697800004fc72bb9e000013e9d442d9f0004f970fed7fc0013d9cd2e2c00004f571e018000013cdc118aff0004ee70ba20000013b5c0c237f0004eb73a1197c00139dc548a400004de70ef09fc001375c1ec9bf0004db728602fc00135dcb26b800004cf70743dfc000fc085523ef0003de3420143c000f74d031b0f0003d9107a40bc000ee448bdad00003b643076b00000ed507526100003b3492bf880000ec4951b58f000379151b25fc000dc48cf76cf00035f30a87cc0000d7948c3d2f00035d519dc2c0000d6d4b692af00035751c696bc000be455f72200002f1207e2540000b7cdbf89200002b7407b75c0000a79829d70000029d6050037c000a6d8242e8000029763b3f4c0000a3d9b5b87f0001f915a5f77c0007c490f85df0001df3811727c0006dd00eec0000017c81701bc00005ea00ed3f00001798119e03c0005da02906a0000175812ea2c00005ce03432cf00016e824af97c0005b603be13f00016b80c9c0bc00059e0aad85f00015f5031eec000057a0069aa000015d81d627fc00056e01e56e00001578338974000053e03b378000013e811bc2c00004f6035d5f000013b808eedbc0004de00f082f00012f8207fbfc00047e10cc18f0000f8954ff8800003d24c17cb00000f2906f79000003c6419c6980000ec916cdd000003aa493ecff0000e99653be1c00039a4a9d9bf0000e5910cde7c00038e46baf200000dc92b0f9bc00036a443d6880000d9909ac88000035a4898ec00000d590c6960000034e4a4da100000ce93bd47a000033645261ff0000cb93ba2b8000031e473bd680000bc916e50c00002ea43d4f0f0000b990a0d6fc0002da43a52700000b59311a4e00002ce47326d00000ae907217400002b64930c200000ab9381f57c00029e4b0697f00009f62f7d4dc00027a55fd0af00009d91157d9c00026e54a181f00009791a53f0000023e41241cf00007c9053af7c0001ea4159918000079912b597c0001da5548f8f000075929ea9bc0001ce43df88000006e91e4bc800001b64c17c8000006b922d52a000019e478faff00005e91690bbc0001764a946f000005b90c6068000015e54c084f00004f908c2d3c0000fa49d553800003d92fea37c0000ee55e804800003793cb817c0000be572e8f000001f9
set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000000 in
def check_nxxxy : Checked (transition true sxxx sxxxy) := ⟨trans_eq (by decide +kernel)⟩
theorem nxxxy : transition true sxxx sxxxy := check_nxxxy.valid
def sxxxyx : Pairs := load 27 27 134 0x7641c1d13908400289f87490a3076e43e1d2424c31219f874682107641be1d139086203200744d3115679fe1d131481de1b0074292102a86fe0f69084732eef83ac8521ad53c00ea9c84133ff003490b31ccbbc00d1394890bf5f8272174111cac009a72cc6d51e0007d842000a28001d25101de1b00074924076e44001d24509e73800074682041c63e01d1544391b1000744e30d532be01d134c3ab06f8074351179f67e01d0a489f757000741641065e3e01d0550802b3f807413427f1ac0012179805fccf80485d60c097fe01216d8238d3f8048576112e47e01213d88cb9df803ee2118ac07e00f69083b1b3f803d93122f667e00f61481bdbe0003aca308ed78000eb24c1a381f803ab4171386fe00ea9c88049bf803a8b32cb77fe00d259023b5e0003495413cc90000d24d03ee99f80344f300f168000d05d038c1f0002ef211026fc000b69480d7020002acb300774be009cb9405fcd000272d506ecd00009cad4238d40002727546692fe009a7d073d99f80262f5001c1c0007bc84409bf0001da520747ffe006b2cc22ba4000149743e748fe001f60cc7aeaf80074c50e10000001d29440bc8000074954d20abe001d194b7a0c00007455031547e001d0d4c75d6f8004bc71d0b0000012e9c7c06000004b97392983e0012d9c7c06000004b57020f8000012cdc5672f00004ae717933c00012b5c564a500004ab7178914000129dcf961cf80049e717933c0001275c472e2f80049b7178914000125dc47c73f80048f7752be00000fb88ddf5400003da34de6100000f64d307b100003ae421bf5fe000eb500ade700003ab40eac1be000de05a8146000034e50345dc0000d35488845f80034b531bf440000d1d48955d00002f813ea56fe000bbc8668aef8002db30f669fe000abd00a240f80027e604064fe0009f5822039000027b61fa03fe0009dd90984c000026f613a957e0007e04e5ed700001ef22d4c13e00076cccaff600001af446eecfe00053d5decea00000be72e890be0002f5d0e259f8000bb70cd903e0002ddd32a27f8000af73a71b0000027de569dc000007c8365babe0001ea0224aaf80007987f3f3c00001da1e83dff800075809d51c00001ce170eaaf80006e8092c2800001b6051a8f000006b80060a0000019e0f34ad000005e85c566fe000176080805000005b85a374fe00015e0c0828000004f8a7b457e0000fa0631f1000003d810d8bc00000ee0e7756000003781747f800000be0bbba6000001f8
set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000000 in
def check_nxxxyx : Checked (transition false sxxxy sxxxyx) := ⟨trans_eq (by decide +kernel)⟩
theorem nxxxyx : transition false sxxxy sxxxyx := check_nxxxyx.valid
def sxxxyxx : Pairs := load 18 29 24 0x398e0807d842731c100e8d04e638201d0599cc7040242f5398e07fbda42731c0ff692cce6381fe1f611cc703fc3a64398e07f87468731c0ff09798e6381fe12db1cc703fc24f6acaa18003ee2731c10007b49cc704000eb9b98e08001a74398e080027eb5954300017dab2a860001f39cc703fc03d7731c1000076ee6381ff00ddce638200017bd6550bfc01f7
set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000000 in
def check_nxxxyxx : Checked (transition false sxxxyx sxxxyxx) := ⟨trans_eq (by decide +kernel)⟩
theorem nxxxyxx : transition false sxxxyx sxxxyxx := check_nxxxyxx.valid
def sxxxyxxx : Pairs := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000000 in
def check_nxxxyxxx : Checked (transition false sxxxyxx sxxxyxxx) := ⟨trans_eq (by decide +kernel)⟩
theorem nxxxyxxx : transition false sxxxyxx sxxxyxxx := check_nxxxyxxx.valid
theorem closexxxyxxx : closed 0 sxxxyxxx := closed_nil _
def sxxxyxxy : Pairs := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000000 in
def check_nxxxyxxy : Checked (transition true sxxxyxx sxxxyxxy) := ⟨trans_eq (by decide +kernel)⟩
theorem nxxxyxxy : transition true sxxxyxx sxxxyxxy := check_nxxxyxxy.valid
theorem closexxxyxxy : closed 0 sxxxyxxy := closed_nil _
theorem closexxxyxx : closed 1 sxxxyxx := closed_node nxxxyxxx nxxxyxxy closexxxyxxx closexxxyxxy
def sxxxyxy : Pairs := load 22 29 76 0x3020c1ff44c42604183f759084c083080d1390981060fd390b33020c200744c44523bbf0e8504a5653fe1d0518363b9003a09329594ff8485ca0d8ee40090b54a5653fe1215a8363b900242754523bbf83d842604184007590a418917e0ea98981060fc1d45229595000349460d8ee3f06924cc08307e0d1391148eefc1a0b32291de002da42604184004e590c08308009c9a181060fc134f3604183f8262e84523bc003b4848a477800525994aca80003a442291de00074480d8ee3f00e850a565400012e31148ef00025a606c771f804b2c52b2a00009598a5654000129b1148ef00024e606c771f8049ac4523bc00092d81b1dc7e0123b2291de0001ec282d361f803ac67b5f4c000754c1b1dc7e00d321148eefc01a542959500003468cf6b33f005dc48a4777e00b691148eefc01573899ad3f8027ca6dd0680004f5565e847e009dab3847b00013756041840001ee24523bbf003b48c083080006b9a291ddfc00a7452b29ff800bcc3794d7f0017588a4777e002db25f596fc005760d8ee400009eca5653ff000f1db9f42fe001d39b741a000039706c77200006ce3794d80000d5cc08307e0019bbaa23efc002e73020c200005ae97d65bf000add65e84800013bb020c200001e71502fa00003ae52b2a000006dcf971280000bb86c771fc000f7
set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000000 in
def check_nxxxyxy : Checked (transition true sxxxyx sxxxyxy) := ⟨trans_eq (by decide +kernel)⟩
theorem nxxxyxy : transition true sxxxyx sxxxyxy := check_nxxxyxy.valid
def sxxxyxyx : Pairs := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000000 in
def check_nxxxyxyx : Checked (transition false sxxxyxy sxxxyxyx) := ⟨trans_eq (by decide +kernel)⟩
theorem nxxxyxyx : transition false sxxxyxy sxxxyxyx := check_nxxxyxyx.valid
theorem closexxxyxyx : closed 0 sxxxyxyx := closed_nil _
def sxxxyxyy : Pairs := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000000 in
def check_nxxxyxyy : Checked (transition true sxxxyxy sxxxyxyy) := ⟨trans_eq (by decide +kernel)⟩
theorem nxxxyxyy : transition true sxxxyxy sxxxyxyy := check_nxxxyxyy.valid
theorem closexxxyxyy : closed 0 sxxxyxyy := closed_nil _
theorem closexxxyxy : closed 1 sxxxyxy := closed_node nxxxyxyx nxxxyxyy closexxxyxyx closexxxyxyy
theorem closexxxyx : closed 2 sxxxyx := closed_node nxxxyxx nxxxyxy closexxxyxx closexxxyxy
def sxxxyy : Pairs := load 26 28 230 0x3a3f40d13908401c6b0269c8520853a3f9a69c841e0cf8074908307833e01d24104145a5c0744c42080dc401d0a084145a5c03ac84221302900ea9884040117c3490a304a439f0d2424c22ea2bc344e4208f7c270d134c43a99f80344c520519fa00d0a484349ef7c2da42105814500ab21487c1713c2aa721118639009c8590394673c272154094091009c84d0477845c269ca306ab2e809a724c2315400269a720168d3709a62cc39efd801da4211322f2006b214857b36801aa721008a85f05242cc2c0a27c144e520f067bf01d241007f54800744c30d8c2ff01d0a080c7667c0741511e8d71f01d05100f548800741241a21fa001d04500c96b7c0740922d93edf01217186c6b7000485a61d74d4001216582818380048566089a02001215589a71c7c04853603ae1bf01213980920a000484d600e099f01212d82c6df80048476122c29f01209d02bf35fc03d8420d0929f00eb20c47b18fc03aa6216c3b9f00ea5043b4278003a8a3177621f00ea24c9c43d8003494401cf5e000d249037ea07c0349140e18be000d138c312cb800344d3285a62000d0a486e748000341640b6f88000d05503d908fc03413404832c000bb8844a98a8002da420d2e37f00b64c434a6b0002d8520741f2000abc8404b68fc02aca31856dc000ab24c428978002ab412f8994000aa9c8038967c02a8b306e9b60009cb14691207c0272a517c93e0009ca54419bb8002726518c47e0009c95426bf97c027235253eca0009a7900c7ae7c0269d4038c8a0009a6d014fc3800262e5286a01f0098b5448693800262b50cca21f00989d59bad08001ee2108fd89f0076908524680001d93101a42400076148a8dee7c01af210b65e20006b28c76a7a7c01ac930cf2000006ad040eb4ffc01aa7222d9fc0006a2cca1e67fc016f211a5169f0056948704b7fc014964111407f00525502d29c0001493414fdd5f00513cc4d04d7c01417419a753f003bc84335f48000da52122415f002b2cc8640c3c00748522791a0001d114581fc80007425217ac8f001d054fe74a3c004b8741421200012d1cc282180004b27079e34f0012c5c01ffbbc004ac70818d200012a9c670d480004a972530caf001299c1a7fb7c004a57300aeaf00128dca7f16000049c7098eeff001269cc078dbc00499710a15df001259c9ff9b7c0049572f3dd6000124dc3a12d000048e7021db8f001235c4ce9c000048b7036dd0f00121dc29800c0003d8348d23cf000eb10413f200003aa444a62d0000ea5055630800034c51889250000d294e3c7000003495212f08f000d19481906bc00345503bcf5f000d0d453f9bfc002ee217bc3af000b68c48e50bc002d9349d73bf000ae044c3de00002af2242ea90000ab901854bfc002ad427b5b0f000aad07667d7c0027c65bbeee00009e981d503000027960347b7f0009d9836bcdfc0027562f3de9f0009cd8533e77c0026e601adddf0009b586790dfc0026b618c44a000099d9c461bfc001ee210d7d80000768c0082000001d9389069c000076051366dbc001b8125805000006bc8b28c93c001ae42095a500006b50864e53c001ab457760e00005e045cafd800016f228bfba000056cc80a063c0014e5150d46f000535474fd1bc0014b5269117000051d5472edbc000f81197661f0003bc8688a5bc000db321e596f0002f1c10b2dc0000ba75441f900002e5c6eef1fc000b671e2a4af0002d5cbc9d53c000b37001027f0002bd016b0b80000ae716fb01f0002b5c1fbedbc000ab75f5727000029dc0124b400009e71ff8400000275c1217cfc0009b7030cf9000025dc96957bc0008f70cb5c800001e20f9c79fc00074848905bf0001ca18c54c0000071822002600001b216d6dd800006a8589529f0001a6094dbd80000668342dc5f00019603754f800006381e4aa7f00017208ffc3800005a82eb1f2000016605b181000005680cc2380000156104764fc00053814e9f1000013d5de316fc0004e834918c00001360ef1277c0004b85c80e2000011e085bd7800003c8376003f0000ea1600befc00039816b8ae00000da0fab0b800003583a8c8600000ce00199f800002e81e687200000b609d964000002b871e5b3f00009e09797f800001e82b23b5f00007605e9c3800001b82f6e51f00005e096e1a000000f8
set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000000 in
def check_nxxxyy : Checked (transition true sxxxy sxxxyy) := ⟨trans_eq (by decide +kernel)⟩
theorem nxxxyy : transition true sxxxy sxxxyy := check_nxxxyy.valid
def sxxxyyx : Pairs := load 22 27 76 0x37bf801d13109bdfc00759084defdffb44e426f7f001390b337bf7fe1d1311e9827f0e85040ae19f87414674efcfc3a09302b867e121729d3bf3f090b540ae19f84856a74efcfc242757a609fe0f6109bdfbff07590a9cfa0003aa626f7f0001d45202b86800d2519d3bf4006924cdefe000344e47a609fc1a0b33d305000b6909bdfbff04e590defdff8272686f7f000134f36f7f000098ba1e9828003b484f4c1400149660570d0003a443d3050001d121d3bf4000e8500ae1a0004b8c7a60a00025a63a77e80012cb015c3400095980ae1a0004a6c7a60a00024e63a77e800126b1e982800092d8e9dfa00048ecf4c140001ec2324eb0000eb1d657a7f00754ce9dfa00034c87a609fc01a5402b868000d1a5bc877f005dc4f4c13f802da47a609fc015736cc6980009f2b91bb3f004f54d41c6000276b53edcfc013756f7effe007b89e9827f003b48defdff801ae6f4c13fc00a740570cfe002f33bd41bf001758f4c13f800b6c7fd16fc0057674efcfe0027b02b867f000f1df4641f80074ee46ecfc003973a77e7e001b3bbd41c0000d5cdefe0000066e85423fc002e737bf7fe0016b9ff45bf000adcd41c5f8004eedefdffc001e7b220200000eb815c3400006ded362200002eee9dfa00000f7
set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000000 in
def check_nxxxyyx : Checked (transition false sxxxyy sxxxyyx) := ⟨trans_eq (by decide +kernel)⟩
theorem nxxxyyx : transition false sxxxyy sxxxyyx := check_nxxxyyx.valid
def sxxxyyxx : Pairs := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000000 in
def check_nxxxyyxx : Checked (transition false sxxxyyx sxxxyyxx) := ⟨trans_eq (by decide +kernel)⟩
theorem nxxxyyxx : transition false sxxxyyx sxxxyyxx := check_nxxxyyxx.valid
theorem closexxxyyxx : closed 0 sxxxyyxx := closed_nil _
def sxxxyyxy : Pairs := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000000 in
def check_nxxxyyxy : Checked (transition true sxxxyyx sxxxyyxy) := ⟨trans_eq (by decide +kernel)⟩
theorem nxxxyyxy : transition true sxxxyyx sxxxyyxy := check_nxxxyyxy.valid
theorem closexxxyyxy : closed 0 sxxxyyxy := closed_nil _
theorem closexxxyyx : closed 1 sxxxyyx := closed_node nxxxyyxx nxxxyyxy closexxxyyxx closexxxyyxy
def sxxxyyy : Pairs := load 25 28 114 0x366f9fe69c8420f3e1001a262103cf8400ab21084e631f84e428c45adb002721261b37d00134e420d9be7f09a69886cdf3f84d31485ead7fc1ac8420f3e0fe0a272122602c001d041913016000e81048980b0004858a01d0d000242a50ab4cc001214a855a66000909941ada7fc0484aa44c058002423522602c0012099913015f806920c1e7c1fc0344c4258997e01a1410b9d34000d05181ff160006824c139a50002d842079f07e0156420b6e8c000aa9881e7c20005514827319000272880f3e0fe013924116b6bf009c8a0bb425f804d38c7c1d5000269a61398c7e013164079f0800098aa08b5b60004c4d13dd490001d8422f56c0000d642038c700006a988bd5aff8035148139a4fc015a42173a67e00a4a303fe2bf00524983cf84000289c88980b000141669eea47e006d2144c057f001d0222602bf800961803a19fc004a8c173a67e0025260ab4cbf00128b168a7bf8009318139a4fc00494c07fc57e0024962d14f7f001233035b500000915913015fc00486c8980b00001d4316c2f80000d2207cdaff8006890798800000342809cd27e0016c204e6940000ab887b65c0000558c00baa00002aa631279000013c50144f3f0009d292f64e00004e5497b27000026ca3f8227e00135510f4c0000099aa7ba91f8003b08c0aaf00001ae21bbdf7e000d63063ff400006a99fb465f8002dc4139a5000015a42d85efe000a640f9b60000052a0f30fff80028d1fb2f900000ee29eea4800006d244c05800002e300743400001698b453e00000b2c8980b000005730b9d3400002b302734a00001558b453e00000a6c15699800004e603fe2c000026b035b4ff80012d913016000008ed13016000003872177c3f0001a396feb000000c9ce82e2fc00062e5bfac000002c7116c30000015386e54800000a5d13016000004e86dc2b800002671d089ff00012b9d05c6000008dce82e2fc00038e1b952000001a73e8063f0000cb8e844ff800059c08b87fc0002ae4cbcafe0001373a0b8c0000073932f2bf800035ca45b30000016f13015fe000077
set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000000 in
def check_nxxxyyy : Checked (transition true sxxxyy sxxxyyy) := ⟨trans_eq (by decide +kernel)⟩
theorem nxxxyyy : transition true sxxxyy sxxxyyy := check_nxxxyyy.valid
def sxxxyyyx : Pairs := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000000 in
def check_nxxxyyyx : Checked (transition false sxxxyyy sxxxyyyx) := ⟨trans_eq (by decide +kernel)⟩
theorem nxxxyyyx : transition false sxxxyyy sxxxyyyx := check_nxxxyyyx.valid
theorem closexxxyyyx : closed 0 sxxxyyyx := closed_nil _
def sxxxyyyy : Pairs := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000000 in
def check_nxxxyyyy : Checked (transition true sxxxyyy sxxxyyyy) := ⟨trans_eq (by decide +kernel)⟩
theorem nxxxyyyy : transition true sxxxyyy sxxxyyyy := check_nxxxyyyy.valid
theorem closexxxyyyy : closed 0 sxxxyyyy := closed_nil _
theorem closexxxyyy : closed 1 sxxxyyy := closed_node nxxxyyyx nxxxyyyy closexxxyyyx closexxxyyyy
theorem closexxxyy : closed 2 sxxxyy := closed_node nxxxyyx nxxxyyy closexxxyyx closexxxyyy
theorem closexxxy : closed 3 sxxxy := closed_node nxxxyx nxxxyy closexxxyx closexxxyy
theorem closexxx : closed 4 sxxx := closed_node nxxxx nxxxy closexxxx closexxxy
def sxxyA : Pairs := load 21 25 823 0xe37ff61040038dffd820802f061d250603957874921814d65fd24460294cff490980634a1d241601251874681016ece1d1543090a58744e1407791fd1345022b07f44c9407aee1d13150c699874350c0e6681d0ac20111e7f42910091b41d0a24005047f428501db25fd06c200068ff4161805d201d057101ca27f4158c0cb49fd0553000f507415180038e1d05260022fff41318004a61d04a600068ff41258001a3fd046600011874115800e37fd043600b390740dc40023c1d02d200068ff40990000461d02540038dff408d0001a41217880009d8485d20002761217280009d7c85a6000275f2165800068fc858e0003021215c80645984856a0260c81215980240384855a0006c012155807866fc854e02f1c9f214e8038860485360230eff214b809c6804851e00b2dff213c801a1d7c84ea00d5dff21398041e58484da0081041213580124ffc84ce008029f212e805aaa0484b6000707f212b80374ffc849e012ffa1211e8057fafc8476014cb01211b801e48fc845e00080c1210f8000690482798001a3f209b60001184825d80a8a3f208f606be803ee20c23c27efb84103e41fbda41002953ef64c30ae1203d8a08130c80f6151057c47bd85100577c0f612401a5d83d845002227ef60920297e7baca140a351eeb24503455fbac8940a7580eb2151f0ecfbab40c3038c0eaaa219bbd03aa710430d00ea9a4026e2fbaa6511fa1c0ea6a20ed1dfba958422b260ea5231e46483a944c4e5400ea36109ba07ba8b14313e7eea2b20532b83a8a94024cdeea2950c2ed83a8994205e20ea2550212183a88d40fa3feea13306e03037810810033ed25860575f83495182cb440d252604a67fb494580df980d24c60406e8349298133560d2496067bd7b491980474a0d2456020587b490d8497f5ed13c5066857b44e94289820d13950631b7b44d9407e4a0d13550ddbe7b44cd429651ed0a640085e83429501c0ac0d0a34055f57b4171800d09ed05a601e6c0341658366cc0d0573026dd834159805e7c0d05560a786fb414d815947ed04e602bb583413580973ded04b60ae0083411d803be00d0274010d382f810808c25ebbc830d16d02ee988158d60bb9410132382ee28c10d720bb89309e5982dc88466e320b69440802902da49004d300b69140ec9182d9a08415da0b65510a0bb82d938c2b9da0b64d35eccc02d8d4429ab1eb62920b172fad85901854feb615401fb67ad84d015513eaf2210cf8c02b89085bce80ae13108363fab814805a05eabca305b787aaf24c16675eabb4102765faae9c820b59eab8b3001d4faacc8411f980ab2c5016817aaca940a391eab295070457aac9940af21eab25506d8182ac8d40021feaad2309385faab44c0bccbeaaab203dae02aa79036f23eaa9d403dc1faaa6d0a0f27eaa6b2078d57aa94cc07091eaa2e501b3382a8b5409837eaa2b508a5dfaa89d4324ac09cb8708bd0fa72d1c22f43e9cb270c83e0272c5c20c61e9cac7044eafa72a9c0fe0409ca9701080fa7299c058e809ca5701f85fa728dc22e0209c9c70bf4efa7269c284ebe9c997064bafa7259c06943e9c95708f7302724dc1e84809c8e700220fa7235c11c3809c8b703800fa721dc24eb409a7c609ad80269e9828dd3e9a79601495fa69d98032c7e9a7560575d0269cd804c67e9a6e605ff9fa69b5803867e9a6b603ff6fa699d8274b9e98bc7050a40262e9c0a247e98b97018a30262d9c1f50c098b570a660fa62cdc05d3a098ae703f1c8262b5c04476098ab701f957a629dc1a08e0989e700d527a6275c0a2ce0989b70193e7a625dc0b285e988f704853fa613d41fb59e7e0421945b81ef20c526fbe7ba621513ff9ee5040249c07b8a304fb801ee24c090b1e7b22104c2f01dc884482a7e76944072e9f9da49002a2de769141ac3d79d9a08546a1e765510966679d938c29085e764d35eccbf9d8d442bac20762920ccd3f9d8908360d20761640839701d85500aea7e761341cca4f9d84c40df240760520744501bc8841549e06e2420fcee01b84c405eb606e05201d8281af28c4b215e6bc9319b6081aed040d96806ba7202f9501ae2cc48fa3e6b32101b5201acb14444e006b2a51531879aca54041ba06b26515bb7f9ac9545c92806b2350765901ab48c27edfe6ad130acfd01aa79031627e6a9d40774c01aa6d00230006a6b21057779a94cc0197be6a2e50d0a381a8b5424b51e6a2b50217e01a89d41f67fe673210202a817c8843334fe5e2421cca4f9784c40df2405e052076cf816f28c52aa9e5bc9309add816ed043542005ba7204fc4016e2cc14d77e5b32100d54015cc8409f87e569640ab97f95a55025a19e56934078ed8159a485e3bbe564f307b95f9589481ab4a0561740187b0149718012700525a604cdff9496582688fe525660346a01495580cab00525360013a79493980a863e524d6028bbf9492d800b100524760d0770144f941c36c0513d500ea58144ed4088ee05137503dfb01417980d193e505d6050af01416d80342e0505760442f79413d80db95e4f32109df0f9389481f6da03f221074f480f89084b48803e131003db78f81480c0d203bca3047b680ef24c1827603bb4108df9f8ee9c823f2a03b8b30ebcc00ecc8437321e3732100d21f8da5900fbf3e369540bec900da4d01bd5de3669216e9a00d93cc272a003625205c1278d85d022dd202f32109ca800b894805d2002bcb30283900acb940c81402b2d501ca278acad40fe8802b2750c953f8aa7d013b6c02a2f50d319f87d814347e201f32101fc8f87894822681e1d30702581f874a1c13ef301d24703ecf787489c4ca9f01d21705326787461c4812c01d147028dc387449c2457301d1170824b787431c10ddbe1d0a70321cc07425c078ae01d06706196387415c34c67e1d03700b39006f2cc0023be16974069b3f84bc242e0e9e12e8903bdd804b92426157e12e29187c6004b864439b8e12d89147fa404b52436053012d290d4b1f84b46418616012cc90291d404b2a45060a012c9901b9c784b1a4457bde12c59089a0784b0e40bfd6012b89034d8004ad2440027012b2912948b84ac642bcb7e12ac9107e8c04aaa42e593012a990124a784a9a41caeb012a59106b3f84a8e44d9b90129c92038fb84a6a4205d00129990a9de384a5a42292301295914b9ec04a4e401758e128e90d76e784a36454dede128b9103a1c04a1e42a2d6e1278910e300049d2441ad101272908003c049c6401d58e126c910d69f849aa42935fe126991f35d38499a41f166012659011a478498e4522660125c90cbff78496a460773e12599106eb78495a4165a4e125591892500494e45473a0124e904815804936428e3f0124b90540138491e4673a2e123c918c12c048ea489a8e0123990035e7848da44efade123591f8297848ce45c0300122e90be94b848b64093040122b917f82c0489e42c623e121e91235b40487641a849e121b90439dc0485e44d98fe120f92cdd7f83ee105ecf6e0f6850daf7403d9145386d00f625090ba403d8541645e00eb860dc50f83ad182c622e0eb260032e403ac591f571e0eac614020003aa989405c00ea9628558803a998ef7c300ea56383c7b83a8d808446e0de0303c2cf834e1c59f8ce0d347077c1c034c9c492a1e0d31707ebf8034b1c21b3700d2a709606c034a5c2c11d00d26703e7f003495c2e1d900d2371a31f403471c6e178e0d1a704fe1803465c4436ce0d16701f2c383455c5339000d1370a205803439c70bdde0d0d716deef8342dc441a600d077277bbb82f80c18411e0bbc410a3e002ee90c1b4200bb940e6edf82dc88b92b4e0b6c509c77002da94f758200b69501181b82d9942a24c00b65514983782d8d4404c800af2215ef0802b88c6939a00ae1300c2c382af9041d2fe0abd421c06c02af18127cee0abb4033f4f82ae98ff3ec00aba116aefb82ae583d119e0ab661074bf82ad5871f5f00ab3605819f82acc80253a00aae602e46f82ab580afe200aab60f12f382a9d802194009f88065e8c027d201ef15009f28146697827c600b356e09ec80b9154027aa012175e09e980418f80279a03d1c8009e5818fc978278e0295dfe09dc807a3238276a03b14f009d9801bb838275a013697e09d580f2c840274e0023f9009ce808db7782736034641009cb8030adf8271e001c51e09bc80224f7826ea0338b5e09b980cfe17826da02f083009b5809fda4026ce0122b8009ae800dcfb826b604c101009ab808d69f8269e00ac670099e81144fc0267604d319e099b80671800265e038fdde098f8298cd801f80cd63d1007bc464de6781ee9023678007b941ad29f81ec8858b3fe0772242edfc01db140ea5e0076a5248f0f81da545b692e0766516a58781d9540526800763509d4e001d88c278a7e0761305b5fc01d68494370e06f220786ff81b88c12158e06e130d553801b6844aa86e06be416c71781af514070e006bc61e786001aed19de33e06ba61b3cd781ae84553a5e06b9628017781ad98bb461e06b5666270801acd87f40d006b3227beb401ab98060af006ad61a2f4c01aad898664e06a7652d5ac019e84341e700673211849b817c8852292005e2300d2c801784c48d0ee05da115931b816f902e637e05bd44bee90016ed02c56b005ba114d98c016cc850d130057a11634e4015cc80ad9d0056e5089497815b5421d80e056b50a76178159d493442e05633045724014f1c191ae0053a70838f0014e5c1420200536701ae38014d5c2620ee05337068de3814b9c00c24e052d70aed1b814adc20c98e05277060aa781479c17b7b0051d70d74c00146dc1bbcae0517706c2400143dc0d92ce04fa115e970013cc8400bce04e33099bb780fc88b31cbe03e230cb92b80f84d6d5ede03da117159c00ef9052c1e003bd419f06b80eed0d786fe03ba105750780ecc8a70cfe037a1171bcc00dcc8345a9e036e50da1ab80db541a37fe036b520d56400d9d4524860036335dab7f80be842e29f002f89111c8b80bd241b73e002f32097b8780bca41a7b4002f190b012000bb240186ee02ea906d7af80ba6434ca4002e690f17c780b9643e237002e3904e20000b8cc37720e02dc909ca8000b6a456552002d99074df400b5a427d6e002d591ae3fb80b4e436f58e02ce906962f80b36435e72e02cb90c5cf400b1e4388c8002bf400d8d380af9801e9fe02bd606583c00af241840ce02bb606b05780aea41594de02b99114fe000add816a88002b6903d0c400ad64035bf002b3900202800abd82f35fe02ae907497c00ab641daede02ab903c0f380a9e4165970029e90b697b80a764463830029b90c2c3380a5e4407950028f900f9e8009f240a85ce027a9044967809e641948400276900a32f809d6417ea4e0273903714c009ba41e6f90026d905a084009ae4003be002679030e178097a406fafe025d9002c7b8096e41782300257906d6538093e409adfe023e903c4ef808f640239d0023b9039074008de4193b9e022f903cf880087e6120de001fa102a424007cc94fd65e01f0a327348007a28203fe001e4a1b5fe80078cca2874001e2a06b0878078688fcd8001d8a0a32100075280b146001d2a3da518007468ee67de01cca2084478072a84050e001c9a10cd100071a880a58001c5a4fef978070e81aae1001bf4286948006e280f65a001b4a0ae84f806ca83d42c001b1a3975e0006b28257c7e01aaa5d61bf806a682fb85e01a6a2994d7806968d596a001a3a4e4cf7806728d554a0019aa16b8f78066684a6d800196a0db6178065690b33de0193a039cf80063a8a92400018da2e18300062e80f91600187a2a4810005e280a3a1e0174a0a073f805ca8b2a7600171a0bf350005bd408ddc0016ca136ddf805aa8e328de0169a090dc00059a8ae795e0165a0aa4500058e8491be0015ca14dbef8056a85cdb1e0159a11d77f8055a8e75dbe0155a00ee280054e82a0c3e014ea22e9d0005368589fe0014ba3152c00051e80897ae013e705e49f804f5cacd43e013ca01b85b804edc96347e013aa028008004e681fe4c0013770c436f804da8c9f8000135a0964e7804ce80d4280012f706aba0004ba89c0f40012da0fa898004ae8018d400127a02a2378047dc82a020011ea0ebb40004768956100011ba1762a00045e951ff1e010fa1f43f7803e28820ee000f4a17e12f803ca80b7cde00f1a2baba7803b283f44fe00eaa112658003a6838a9fe00e6a0e8fb800396823be1e00e3a1976380037284c72be00daa1ebae78036682a07c000d6a040a2f803568c5a00000d3a1218678033a8b8e3a000cda213bb80032e86415be00c7a12c090002f281e3bc000baa0a5a27802e6806833e00b6a08efe0002d68e9be0000b3a1030c0002ba80ae54000ada081f60002ae8b1851e00a7a0152d80027a845423e009da2ad8878026e812b79e0097a09171f8023e81dc1fe007ca2c9cf8001ea88f16e00079a170d48001da85fa3be0075a2ba897801ce8622fc0006ea179cc7801b683b4340006ba154d200019e865f860005ea19ca5f80176897693e005ba0140080015e87a70de004fa36f047800fa84b9b80003da0dd6e7800ee850d73e0037a0f6418000be8d6efa0001fa
set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000000 in
def check_nxxyA : Checked (transition true ((sxx).take 716) sxxyA) := ⟨trans_eq (by decide +kernel)⟩
theorem nxxyA : transition true ((sxx).take 716) sxxyA := check_nxxyA.valid
def sxxyB : Pairs := load 25 23 934 0xcccb1f60821034641d2428502ef91d24245110261d242250408d1d24215007911d24123013ba1d241132e3ec1d1a0830cdf9fd1a0410722efd154420c3441d139040de13fd134c303b731d1314402cb71d131240687bfd13114025f91d1309223a691d0d44205f53fd0ac21191a8fd0a483049bdfd0a26210368fd0a0a3105d0fd0a0930c2f71d06c211a4711d056421efef1d0553111416fd0545205555fd02d210c4021d020b30972f12082f500e830f690830be7e0f690410ae1e0f64c421fd38ef62821131480eb2144127f70eb212403cd4eeb211412d620eb20922aa6a0ead042091970eaaa2137aabeea9c831d717eea9a620af210ea98a32ff0eeea98931b525eea6a2100850eea5242354550ea51311f256eea50520afc1eea2b2107cdbed242c510a07ed242a5004eaed242950d1e1ed2426502b7eed242551761eed242350b6f70d24133146d2ed1394416415ed1392410466ed139141233bed134e30b3dc0d134d326f700d131640992eed1315404cc2ed1313425ceb0d0a4a3286360d0a493021910d0a27211d7ded0a0b310df9ed056520862b0bbc8421af250bba6210b49aeb690a30db7deb69093074020b6682147aa5eb64e423ce41eb64d31348c10b64c52183f20b629210753f0ae2421058a5eabc852063c9eaba721087a70ab21640a976eab215409f53eab21341b115eaad2422a221eaad1310a0310aad05201cdaeaaab2109098eaa9ca331d970aa9c931d7180aa9a7200b3e0aa98b30ca1c0aa6b21200b40aa52520550409c85c621e4d09c85a617af2e9c85960574809c856604c5809c855603b42e9c853606f40e9c84e603e6ce9c84d604a5be9c84b6068b0e9c847609fee09c827416f09e9a72c50c333e9a72a524df409a7295058fa09a7265113e409a725510d43e9a723502a6209a69e409d0809a69d402a61e9a69b403faa09a62e507b3fe9a62d506e3a09a62b50adf3e9a627514c70e7bc8421d3a7e7ba6210a61807690a30ccfb07690931200f07668213cc880764e423ce420764d313f6dee764c5204e6007629210be13e76242109f9706e2421145d306bc852031e7e6ba72103e2b06b21640390d06b215402a5306b21341a7bfe6ad2420fb4006ad13122262e6ad0520f6b7e6a9ca31447de6a9c9304023e6a9a720fef5e6a98b30dd9a06a6b2118fba06a52520be13e5e24211659d05bc8521272e05ba721011fce5690b318a7ce56692143a820564e520e54305242e50095c05242d50fffb05242b50f3d405242750eff4e51396424e2e051395422dc1051393414d7405134f31892be5131740675203e242101d6603bc8520d9d5e3ba7210208003690b302153036692138c63e364e5209a21e2b217409a2202a9cb30c91fe1f610404b33e1f608215fb5e1d25060e48be1d248614e3801d24460a60601d24260ce3801d24163935de1d1a0405467e1d15430ab91e1d13850a26a01d134531f4c01d132512cf801d13151ce13e1d0d4332c9201d0ac229fd801d0a441399401d0a2419f5401d0a1423333e1d06c20b713e1d0586133ae01d057111ea401d05632a34801d055309d91e1d0546022d5e1d0526032a201d05160b3f3e1d04c6018f801d04a60cc6c01d049610f4201d046616b0e01d04560b9cfe1d04368bd9be1d03711234001d02d205581e1d02640eac401d02540d5efe1d023408211e1217880092be1217480714a0121728223b9e12171801ff1e1216c8174f001216a808c34012169819e6c01216680615001216581b6f9e1216381c045e1215c815257e1215a804ce4012159807be3e12156810cec012155816f5c01215381d9e001214e81adcbe1214d82147801214b8242dbe12147815b0001213c801aabe1213a803c93e1213982249fe1213680825c0121358141600121338027ec01212e80e7f3e1212d80628401212b807a08012127803dbfe1211e80ee0401211d817e5fe1211b808b94012117807cd7e1210f8092cc01209e608d21e1209d6121b9e1209b619a3201209760cb0401208f611e3800fb88329417e0fb8411d0ec00f69040638fe0f64c320a0fe0f628209d97e0f615102da000f6144024b800f61240ebf800f61141a5b000f609216a9c00eb2850117400eb2450db87e0eb22500277e0eb2153a96800ead0325827e0eaaa25f213e0ea9c4109d3e0ea9a4372d800ea9947deebe0ea6a25a15c00ea56123c3000ea5234e677e0ea51363ef3e0ea36163bf000ea2c53dc7000ea2b20ecabe0ea2a52c82fe0ea2953a6f3e0ea26531ebfe0ea25521a1800ea2351e5efe0ea1333f5bbe0de0420c10800d25860e78400d2546100b7e0d25260f62c00d251627f2c00d24c61206fe0d24a63ab4be0d2496212e7e0d246635fcbe0d245623f6400d2436185e800d13c52e32be0d13a52524fe0d139502f6400d1365103c7e0d13552244fe0d13351676fe0d0a64765bfe0d0a542772fe0d0a3426e8400d05c61a57c00d05a60ef5fe0d05965d2efe0d05731ef73e0d05660a497e0d05562c30800d053606e0400d04e60d557e0d04d60f8c000d04b6406ffe0d047622bf000d027418b5c00be04213e83e0bbc8341ec7e0bba625083800bb9410af6800bb8a33033be0bb89310523e0b722101953e0b694414eefe0b69246bfc3e0b69140602400b668249973e0b65514b677e0b64e3588efe0b64d375c6000b63516d893e0b629232fd800b6164091bbe0b6154025afe0b61341a58000af22126123e0ae24272fbfe0ae1311b8d000ae05220f1c00abc930e76be0abb410364000aba721c04000ab8b3101e3e0ab32139511e0ab2c52400c00ab2953048000ab2651505c00ab2552e62fe0ab235194d7e0aad230ff4c00aad13034f800aaab2247b400aa9e41c48800aa9d4323b7e0aa9b4672b400aa6b2396c000aa53302c6c00aa2e510a03e0aa2d512d3800aa2b519ea800aa2750867be09cb870ad0c009cb4705d7a009cb2714ff9e09cb1711917e09cac701b2fe09ca97255c4009ca67089ec009ca570277c009ca370dcabe09c9c72b08c009c9a7130cc009c99721cb0009c967050d8009c957285b7e09c9371b1f3e09c8e704ff4009c8d722f93e09c8b7136d8009c8772f257e09a7c61f5e8009a7a6187e8009a796190d0009a76614918009a75639f27e09a7360e34fe09a6e609f90009a6d612b07e09a6b61a890009a67639ac00098bc7177afe098ba7132efe098b97028a7e098b67359afe098b5741c500098b3704dc00098ae70aa87e098ad705f900098ab70fb1fe098a7725fd7e0989e703dd800989d7026e000989b7016cfe0989771803000988f71b807e0984f526a60007e04239f8c007bc8377434007ba629063fe07b941144d0007b8a312f2c007b89301ab3e07b221187e000772210a14fe07694409d340076924546c8007691424e6000766825370c007655151a0800764e35ec8000764d375c5fe07635128bf8007629228714007624223e47e0761640bc0c0076154058e800761347890000761310ebb3e0760520dda0006f22103ab0006e24251ec3e06e1312be8c006e05225c37e06bca30156fe06bc934574c006bb41116b4006ba723bb37e06b8b311ce0006b3210c1b4006b2c527e7be06b2a50e11c006b2952e6b3e06b26513b6c006b25530dfc006b2353e9a8006ad2318d5c006ad1350e37e06a9e41fd10006a9d43a200006a9b405d47e06a6b2207fbe06a53301db8006a2e506affe06a2d5031a7e06a2b516d97e06a2751a91800673210f0e4005f22128714005e24278900005e1310ebb3e05e0524a9dfe05bca327bcfe05bc939abb4005bb412db5be05ba723b627e05b8b302050005b3212bc33e0573210a48a00569644920e0056954160440056934736b400566925be6000564f32b1b800562521b3efe05617439efde0525c612e1de0525a644d70005259643952005256608a73e052556391abe0525360f10000524e60540c00524d60396be0524b636c3c00524761541800513e51ccd3e0513d53d35000513b528d9c005137506493e0505e6043a000505d6266ebe0505b61657800505761336400504f61c143e04f3210e58a004e25223583e03f2212e7b3e03e2422c37be03e13129ff3e03e0521cba3e03bca312e6be03bc93459ebe03bb413a8c0003ba721b23fe03b8b30605be03b32111ccc003732115c83e03696419a89e03695410677e03693438e8be036692621efe0364f345b27e03625206a70003617427e55e02f32145b27e02e252053c5e02bcb30e77e002b2e5042ae002b2d50aa4de02b2b50a27fe02b2751b808002a9f41b807e02a2f50eade001f6051b3b9e01f32151f0e001e25290150001d30733f4de01d28701d52001d24710374e01d2275d284e01d2171ce53e01d1870ff79e01d14737e99001d1275065ae01d1171593c001d0c752da9001d0a724fdd001d09749918e01d06718c03001d05701e39e01d0378a176001bcb311030001697402153e012f0918f9ee012e89203d10012e4911963e012e29149e40012e192dec10012d892f6ffe012d490ead70012d293661fe012d190e06ee012cc95f4770012ca924c2fe012c9921f5ee012c69039040012c591a44f0012c392e756e012b891727a0012b491ae930012b290d8d5e012b19140560012ac92b77be012aa90987c0012a992e90be012a690435be012a5905e8be012a392ca6500129c905083e0129a90df52e012999151b9e01296901adc0012959018e2e012939178a000128e91f5c9e0128d91316900128b90cc5800128790fe9f00127891507ce012749118bde0127290bb1800127192f55300126c9140b500126a90e493e01269924042e0126692d6b9e01265926e4d00126390fc73e0125c9117b600125a917457e0125991672d001256926f940012559058c4e01253909073e0124e90853300124d914e1be0124b91734ae0124793bf7ee0123c90e4bae0123a92451600123993836b00123690856300123590c626e01233909977e0122e91184100122d90283d00122b90c65700122791581ae0121e921f2be0121d91289700121b91a375e01217924fc800120f927420000fb84109f3000f6850bff2e00f6450aca4e00f62502201000f615351ea000eb861e0cc000eb4613f5e000eb26098a2000eb168bd9a000eac646a9fe00eaa65115be00ea962d5c1e00ea66761ade00ea5636d7c000ea3613372000de0318bb3e00d3871af08e00d3474fd48e00d32714a4e000d3173c90ae00d2c71eb8ae00d2a745fe1000d2970a5e0e00d26730203000d25704e47e00d237350e9e00d1c7249ab000d1a719a7c000d197144bd000d1671eb8ae00d1573530de00d137196c8000d0e70f447e00d0d72d32e000d0b745d30000d0770bd84000be0326d86e00bbc40fb3fe00bba404568e00bb940dbd8000b7223335ae00b6c51c51be00b6a526d4d000b6951602b000b6651477be00b65501dc7000b63503ed0000af220e9f8e00ae230ab28e00ae1305a75000abe407da0000abd47ee69e00abc6061fb000abb41fb33000aba6024f3e00aba14a325000ab9618870000ab6623550000ab56739ece00ab360f062e00aae604382e00aad60ebb0000aab659215000aa764674e0009f883e8e7e009f484d755e009f281277a0009f18578440009ec80a8390009ea832976e009e98138330009e6839480e009e58509e40009e383c1c8e009dc846c3a0009da80a73ce009d982a5c90009d68527100009d58318a0e009d384a291e009ce82c6f50009cd83096ee009cb824585e009c7844a62e009bc818276e009ba833a920009b982d9680009b680c7a0e009b582ff50e009b3820540e009ae807c060009ad818b20e009ab8421080009a7834b4b00099e8289bee0099d81ef5200099b80b701e0099780794a00098f81f0f5e007e033e7ea0007bc47a4bb0007ba44beace007b94078fde007b2200ddfe0077222a33500076c5121a800076a53df66e007695039b8e00766519f480007655026b7000763502d2d000762306bfd00076130607de0075a108b7fe006f22058b5e006e23019e5e006e13029a5e006da13d85ae006be42583a0006bd446fde0006bc61900de006bb416ea60006ba6074d80006ba115bffe006b963441fe006b660f043e006b5638d940006b3603b8a0006b321754ae006ae624e110006ad63afd6e006ab6104a2e006a760ea1fe0067a1024e80006732043720005f2202d2d0005e2306bfd0005e1304c77e005da15e216e005be415cfa0005bd40ff31e005bb4029a5e005ba1027840005b320607de0057a103b8a000573232c7100056e50ebd800056d51a033e0056b5022c50005675170ba000563332f2000053c738a5200053a751589e0053971997b00053670a1f800053573d0bf00053372301400052e70394c00052d70ccefe0052b760d51e0052770d2a4e0051e72c36e00051d716824e0051b708cd0000517728c57e0050f707e380004fa101f680004f3210bb80004e3305e37e003f220e8550003e23012eae003e130d1860003da1144530003be407da00003bd4087e2e003bb4087c40003ba101405e003b32087c400037a101f67e003732302c9e0036e500c7500036d52abcf00036b50e10fe0036751b9cae0036330d1860002fa10d5e0e002f890ed8b0002f49014060002f3213ac00002f29322320002f19040f30002ec91ef200002ea91f9c7e002e991e17ae002e6922bc5e002e59154b6e002e391b9cae002e33115c4e002dc925530e002da92e1830002d99149c8e002d691b3dee002d590b224e002d390bc6c0002ce907a2ae002cd918d59e002cb958ce80002c7913a0fe002bf42c7080002be609d080002bd608935e002bc9044600002bb615b160002ba91e912e002b9911aa7e002b7605b3ce002b6915cb00002b5908cb4e002b3930b67e002af61642b0002ae90f8cc0002ad923f5c0002ab90f8ace002a79118bae0029e90aadee0029d91b9bd00029b91284ae00297912086e0028f90f5e9e0027c901a1f00027a90f137e0027990e72c0002769046c8e0027591ffa3e002739063ace0026e926d6200026d9015ea00026b919ab000026790a65e00025e90b86200025d921fb700025b9161ace0025791fc52e0024f91472c00023e90dcde00023d92b1cfe0023b910cd800023793573ce0022f9229a900021f9135cfe001fa10197be001f3208a81e001f0a0c3e80001e8a1fbd20001e4a0f7240001e33117ade001e2a0c9d5e001e1a013c1e001d8a0faa7e001d4a0b5240001d2a036ec0001d1a23bc9e001cca27f260001caa07331e001c9a100f1e001c6a0cec20001c5a17afc0001c3a1c6860001bf4059a60001b8a01c480001b4a145bde001b2a006a20001b1a17385e001aca101e3e001aaa0f4040001a9a1a3100001a6a03e27e001a5a0d1f80001a3a2b00200019ca186b3e0019aa000ee000199a1cdf4000196a20829e00195a8340c000193a169fde0018ea0e4f000018da3c705e0018ba674a5e00187a127ede00178a065b0000174a18706000172a0a3b6000171a091cde0016f512c5200016ca2741fe00163a21281e00153a2034600014ba2b05c000147a2362ae0013e702b92e0013d70242de0013b709dd2000137752a5de00133a1cf7b00012f73c86a00012ba0e154000127a07f7ce0011f74c775e0011ba36258000117a2c867e0010fa160bc0000e3a294d1e000d3a3adb7e000cba2b7be0000c7a1f739e000b3a059abe000aba0c11a0000a7a23ce800009ba2d569e00097a8854400008fa53e08000073a17b55e0006ba0e646000067a5ff4600005ba6cd49e00057a0f42400004fa1c8b3e0003ba28b6c000037a4ed81e0002fa01b2a00001fa
set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000000 in
def check_nxxyB : Checked (transition true ((sxx).drop 716) sxxyB) := ⟨trans_eq (by decide +kernel)⟩
theorem nxxyB : transition true ((sxx).drop 716) sxxyB := check_nxxyB.valid
def sxxy : Pairs := mx sxxyA sxxyB
theorem nxxy : transition true sxx sxxy := trans_split 716 nxxyA nxxyB
def sxxyxA : Pairs := load 24 25 345 0x2e040e82b2115fc5407d8418272fe03ec1045e2c501d250a00133f0e92450eb048074912813551c3a48550243901d1a061266570e8aa20845c38744e207615fc3a26900221ee1d13286cec070e86a24055878742b08cdf2dc3a148c4caece1d0a26ab58f00e836107255c07416292c37003a0ac81ec6c01d054a2c7ce70e829512e57007413286d677c3a09542a0e701d046a21f57f0e81331a48280485e38181aa0242e9c8e4fee12172e4d0e68090b67057d678485ab858abbc242cdc11adfe1215ce005838090ad7111e3404855b9652b7c2429dc05f59e1213ce1abebf0909d705f1840484db87ba7fc2425dca1ec401211ee011b480904f50c0f0003ee210f66c3c1ed20c17ca9e0f64c43e45cf07b14119ee6003d851880e73c1ec24c2e7f400eb288172d7f0759241a59b003ac8a0730e401d5a087008500eaaa21fae000754e30dd7c003aa69e4f581c1d4d4476309e0ea52496cb8007516401f24003a8aa0a777fc1d44d08599200de0421f334f0692c5336ffb834952813735c1a4a54ba552e0d24ca344bc8069255066c0383491a8238c801a2790d623000d13a845a5600689b44c337c0342998106b201a0b94136b500d05aa26ba180682b512b70383413a893738017c0841e8b8e0bbc8469b1f805dd311f761b82ee294acd9dc16d28c237fde0b69269280d705b3416ab72402d93912567c016c2cd23159e0ae242161dbf055e522f00ff82acb20390efc1565501130000ab26803f627055692160cff82aa798e8d6fc1545d06f18c009cb8c7a77f704e5a60e872b8272cb104541c13959860660009caac50aab804e53601143f827273034bc2013935851ebce09c96c3adca004e4760427ab8269f28faef5c134f54086a1009a76a106c8804d37529dba80262f30faf53c131758cee530098b6c4a484f04c57617702382627b19ea5bc0fc086571b2e07bc8409445803dd31671c6c01ee29423f0800ed28c873850076926f1a89003b34164c47b81d93934fb8400ec48511eb0e0761668c0a870371211b053001af290d7075c0d65912e63ce06b2a8a9a108035934137e0781ab492eb81e00d53ce04a32006a2e8b29c1002f12100a10f816f2919c2da00ad2cc9e8d500525ca0a92d70292d50925d001495a88cd2800a49d514effe0513e81fc5e70282f5347a6380f890a3d4b00077948d6676e036966c73bc0015974100ff0007d822bdf50003a6180504be01d28c3359e000e9260500d000748b1feaabc03a3183af90001d14c3b5de000e8960de7180074331403d8003a159303b3e01d06c33cec00097881f7457804ba423ea9c0025ca072da1e012e30646b5f0096c832b2af804b540afd100025a604269a0012cd0a7253000965835795f804b1c0d4de0002572082085e012b5067815000959840f8ff804ab411aa7fc0255606a4e1e012a711e83200094e85b104f804a6c1018bfc0252e0a850200128f03a218f0093c84e55f80049d41ea0640024e6034f8400126d066b2bf0093586acfe780499c1b61740024ba062527e0125b0511d7f0092b83a1bd000493c3c8de3c0247a0be53000123b05237400091b839e3300048bc1aa6d7c0243e00c3d0000fb868e8fef007b4401d660003d9202e91c001ec511987a000eb8a6489000075a512f5bf803acab9ebbfc01d594d0bbfe00eaaaa7a81000753523ba4f8037812b660fc01a719b0ac9e00d34c9fc8ef00699653cd3f8034b3280807c01a55852c12000d26c6163a00068e61bf06780346b04fb54001a2d8a9870000d0ecccc28f005f022722f0002ef182008fc01774cd395de00b722d8a2bf005b64149fff802daa22dd880016cd06880fe00af229adfc000571205d3cf802af9a10394001579429c35e00abaa79762f0055b511ae68002aba8f45140013f1c3876c0009f4e07ff9f004f976a1b300027b389b10fc013d5c8e9a9e009e6e64ad6f004ee702dab800276b9089d40013adc7f719e009cee62d2af004de7003c480026eb89000bc0136dc80469e009aee6d47c0004cf78a1b98001f81226314000f78e21e29e007ba691bfff003d9179a537801dc8d0d984000ed911817400076a8bae72f003b343463df801d892a0d73c00de4480551e006e249094df0035f3ddd140001af2ddd803c00d756733b7e006b6aab24100035757498ff8017c8c20310000bc492966fe005be6c94c40002b746eb9080014f34e10f0000a758c5b92000536c663ee00029761f919f80147b1901740007e45f3f35e003e246f662f001df369406f800dba1cd62fc005f2008241e002f5000a0df0017984fa0a0000bb411d9400005d60c7b7de002e703995af0016e8062178000b6c1e21840005ae1c3bd9e002cf04d9d7f0015f53675e8000af40303e3c0057605f75a0002b700d58af00157826674f800a7c155d7bc004fa05e7f600027b007e14f0013b82100980009bc0877080004be00d51000023f1715d6f000f896678d40007a49e64440003ca4d6e970001e323ce7f8000ec95569780007548ae76c0003a658e181e001cd2caf58f000e5948ec0380071cc0183e000372483be10001b527b96f7000d993466e80006b48b38e3c0035645cce10001a727f21bf000ce973e6b000066ca2f1c200032e48747f00018f22a97e8000bc9210a1f8005d48d99200002e640689700016d2238180000b59188a4800059ca810840002ba40f6fde0015b241f620000ab929786f80053cc10cffc0027d9bb717e0013d28c1bef0009d95217ab8004dc8550c7c0025e4e86a0e0011f26ab8d00007c9043a8b8003d4924c8fc001e656eafce000ed22eba7f0007591aef2000039c82f1ddc001ba4393dae000db28c1c7f0006b92543e800033cbe89a9c0017a48a8a5e000bb20183a70005b90f94500002bca26eac00013e515e0e00007d225dee70003d956c34c0001dc86b27a0000de4b55f2e0005f2c677700001f9
set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000000 in
def check_nxxyxA : Checked (transition false ((sxxy).take 497) sxxyxA) := ⟨trans_eq (by decide +kernel)⟩
theorem nxxyxA : transition false ((sxxy).take 497) sxxyxA := check_nxxyxA.valid
def sxxyxB : Pairs := load 28 25 348 0x3227f44e42100ca25fa2698840d6afeea9c84205feb0689c852002db4344d390854aebd34e42cc3ae3009a69ca40317ef0e9214401c527874909205d10c03a48450062fde1d241242a2d800e8d0420880ef874551085d95c03a2720c3bc3fe1d134c40e861f0e898a302e5900744c4986b12003a1a8842773be1d0a48415bddf0e8513101b71007428290bd4ec03a0ac8405737e0f69084241b4007b262106abc803ac851886a3401d6424cec2b800ead0423a32bf0754e4215422f83aa69885144fc1d5314815301e0ea52420bc21f0692164039daf83490aa02386801a484d04b085e0d1394639d56f0689c9300ea600344d3916337001a262cc25bb9e0d0a4a4188ac005de4211860d802da4292dce1bc16c9c842e0ca00ab21663dd6ef055692116db4782721728f572c01390b5474322009c856a1ca8ef04e42750c7d2f8269cb20107bfc134e4d04bdabe09a69e60a289f04d31742c172f81ef2108b81fbc0ed2149263a600764e420afbdf03590b31e5f5001ab490a33097c0d539480d0c1e05242e8081e8f0289cb3170f03807d8418131c9c03ec10442252e01d250a070d5f00e9245127b7800749128079c1c03a4854cae61e01d1a0626de3800e8aa20efb0c00744e20570ac003a2690ad09b001d132817b6f800e86a23fb25000742b090d41e003a148c6710d001d0a267bb38700e8361137717807416283a920003a0ac821851e01d054a0df20800e829501d6338074132852688003a095414257e01d046a007b5800e81330b0adb80485e3814c1600242e9c38eed0012172e0f6b980090b671072d400485ab8d67c000242cdc5b69de01215ce0b95500090ad70b8ef7804855b8b1ff3c02429dc3a683001213ce0c543f00909d715b75b80484db85c2abc02425dc4ba95001211ee1488a000904f52cdd80003ee210b531a001ed20c2e1ade00f64c405dd38007b1410b223b803d851867fd6001ec24c0f723e00eb288213c0f0075924095237803ac8a262733c01d5a0833f27000eaaa22fb7b000754e3427d98003aa69cd6f34001d4d4503b5a000ea5245c71d80075164091277803a8aa09e34e001d44d08f6bfe00de0420ed53000692c50c527800349528b2554001a4a5489c8b000d24ca0079c0006925535c073803491a9bbbf1c01a27909f2ade00d13a83c52e700689b444d85b803429988ebc4001a0b9444376000d05aa11031f00682b513aa9f803413a8e75500017c0847b0d2e00bbc840da957005dd310902cc002ee292e35d60016d28c4e206000b692685ed50005b34111e993802d939042925c016c2cc3e96f000ae242055d3f0055e521e4afb802acb2048c300015655001433000ab26822cf7700556921ad270002aa79821a77c01545d04f7420009cb8c23a32f004e5a603a5e000272cb1bf5dfc01395985c0a00009caac021e20004e536264238002727313f8e3c0139358577c7e009c96c53c960004e4760a32b000269f294b77800134f5412057e009a76a0b5c40004d3750eea4380262f302b3bfc01317588953700098b6c28f6ff004c5760e4b48002627b037830000fc086910590007bc843b09c0003dd311de560001ee2928704fc00ed28c807bce0076926835247003b3411d704c001d93906de07c00ec484760f80007616636e678003712122b28b801af290f9166000d65907d2bd0006b2a866e587003593460cd4c001ab4911d8fbc00d53cc0a2a90006a2e81b781f002f121371d4b8016f29055bf3c00ad2cca30eae00525ca2f96e700292d52117e0001495a8aa6a4000a49d4e1350000513e815716000282f50fa0d7800f89086ddafc007794838b910003696602f1bf0015974078e700007d820ff013c003a618589c3e001d28c15abbf000e9261e1d9f800748b1c60800003a31829313e001d14c455eff000e896173baf80074331ac767c003a158dbcfa0001d06c09e70f000978806b8700004ba4054c63c0025ca03b787e0012e301c506000096c814ebff8004b54010ff3c0025a6007d7600012cd03dca900009658061a1f8004b1c040ea3c00257200620c00012b5015dc0f00095980d705f8004ab411aa80000255603d4c200012a70772fdf00094e81197500004a6c1f803c000252e04e963e00128f0109c7f00093c813f97f80049d4167863c0024e607f373e00126d010fc7f0009358354588000499c0d43a7c0024ba045826000125b07c6e6000092b801a4df800493c32abd0000247a00bf0e000123b08c103f00091b817414800048bc11ebbbc00243e0ba2e7e000fb861f62af0007b44025cef8003d920413e3c001ec506f55de000eb8a3be62000075a50887500003aca95a2b00001d5940fea3e000eaaa7e3eef000753508f6c00003781061507c001a7193d8640000d34cf919c0000699669c9e800034b33e73480001a5590e3f7e000d26c344e3f00068e6076aef800346b0dde7fc001a2d8979740000d0ec0e754f0005f021d74100002ef18a88b00001774c174420000b72340c6500005b643b14400002daa3f5cb3c0016cd00506c0000af220e3cc0000571208c68f8002af984798bc001579408c81e000abaa1e0bf000055b50618a80002aba8dcb9bc0013f1c6820000009f4e258ec00004f970b703f80027b3a21f3fc0013d5c0444de0009e6e413bd00004ee7017997800276b9217d3c0013adc46a4600009cee7b85700004de73051c800026eb9097fbc00136dc32a1600009aee4efb1f0004cf701bc178001f8119c3a7c000f78ce2a6be0007ba6055b2f0003d910ae2700001dc8caf1a7c000ed90ab263e00076a9035f600003b3401276f8001d89055d680000de441f235e0006e242ebe7000035f39676f78001af2cab8e00000d7563e34a00006b6b84189f000357505c63800017c88093b7c000bc489274e00005be656ca5f0002b743ed6df80014f32e864fc000a75862595e000536c936bdf0002976217aa8000147b007d53c0007e440be5600003e2422426f0001df30566d00000dba04e16fc0005f2032a27e0002f500d6b6f00017980b54380000bb400c5e800005d606531c00002e702bc06000016e805e9180000b6c084c5c00005ae01f753e0002cf0150bdf00015f5084ab00000af40756a3c00057600690600002b70013a900001578004de78000a7c03075c00004fa05c2e0000027b02d383f00013b80e852f80009bc00c2dc00004be0585ffe00023f073a90000009f6
set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000000 in
def check_nxxyxB : Checked (transition false ((sxxy).drop 497) sxxyxB) := ⟨trans_eq (by decide +kernel)⟩
theorem nxxyxB : transition false ((sxxy).drop 497) sxxyxB := check_nxxyxB.valid
def sxxyx : Pairs := mx sxxyxA sxxyxB
theorem nxxyx : transition false sxxy sxxyx := trans_split 497 nxxyxA nxxyxB
def sxxyxx : Pairs := load 27 26 134 0x244be0e89c842266e4007490a30a242803a4849a003b801d1a084244bdf0e89c841ca1578744d310bedb803a26290eada3e1d0a48415437f07b484205b58003ac85237da3fc1d5390915613e0d242cc0b6aff0689ca40c706f82721741763a3c134e598985d8001f61084cdc7f00e92883ab68f80749240a2427c03a48a167ddfe01d1a0812a29f00e8aa2110d6f80744e3082ce8003a2698f99ebe01d0d443b6fc000e85248e7d90007416402f238003a0aa0bdf08001d04d08342200090bcc491a6f80485d62e95e000242db16d017e01215d80dd70000909ed6a56a0003ee210dbacfc01ed210ec6cfe00f64c4893e3f007b0a4700fdf803aca303086fc01d6498a1e27e00ead0501aa0000754e4d858c0003a8b3115b7fc01a4b20d3488000d255054490000692683a679f80344f37132efc01a0ba30b193e00bbc8439fd60005b4a44407df802acb32de3c7c013972838ddc0009cb5493433f004e56a205d600027275288f1000134fa1196b800098bd434379f003de421cfeb0001da521620dfc00d65995ed50000525d00364a0000fb066a188000074c5005c2fc003a52829c280001d254796abf000e8ca0bcd9f800745503d937c003a1a874f0000012f1d39277f000974e084e400004b970bb44000025b390cc5000012d5c9d1ba0000966e884b6f8004ae70e4b48000256b98774be0012adc8609a000094ee18697f80049e72bbcc800024eb87eaf7e00126dcfbcfa000092ee20de3000048f77c083fc001f710763d3e000f68c7827600007b266d8b400003ae4063e400001d6a28656fe000ead07ccf5f0006f024887bf80034e5157abfc001a6a8778b3e000d2d51bf6e000068ea77aa5f8002f8135e52000017791ac917e000b6cc60b50000055e899f47000027e604e0dfc0013eb148ec400009ed82f4b000004eec67493f80026f65b09080000fc083ac3400007bc895db600003b6664f3f00001af4101b57c000a7ac32b1c00002f9d534ebf00017aec0a7400000bb7a0c8d7c0005bb961cf400002bdd4092df00013ee9f7d3f80007c86397d800003d41601c3e0001e603cb1200000ed00de3000000758314f97c00039c29ece400001ba01e53ff0000db08d707000006b85a134fc00033c083dd4000017a010b67f0000bb0136a3000005b80166e000002bc107bd7e00013e161f63f00007d063b19000003d8361e67c0001dc28faa000000de016a07f00005f028ec6000001f8
set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000000 in
def check_nxxyxx : Checked (transition false sxxyx sxxyxx) := ⟨trans_eq (by decide +kernel)⟩
theorem nxxyxx : transition false sxxyx sxxyxx := check_nxxyxx.valid
def sxxyxxx : Pairs := load 18 22 24 0x4cf1ffec214cf1ffa3414cf1ffa0b34cf1fe42f54cf201ed214cf201a4b34cf2003ec24cf2003a644cf2003a344cf20025e64cf20025b64cf20024f6e6d5fc1f714cf1fc1ed299e3fc1d7399e3fc1a744cf1fc13f5e6d5fc05f6e6d5fc03e74cf20003d799e3fc03b799e40003774cf1fc02f7e6d60001f7
set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000000 in
def check_nxxyxxx : Checked (transition false sxxyxx sxxyxxx) := ⟨trans_eq (by decide +kernel)⟩
theorem nxxyxxx : transition false sxxyxx sxxyxxx := check_nxxyxxx.valid
def sxxyxxxx : Pairs := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000000 in
def check_nxxyxxxx : Checked (transition false sxxyxxx sxxyxxxx) := ⟨trans_eq (by decide +kernel)⟩
theorem nxxyxxxx : transition false sxxyxxx sxxyxxxx := check_nxxyxxxx.valid
theorem closexxyxxxx : closed 0 sxxyxxxx := closed_nil _
def sxxyxxxy : Pairs := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000000 in
def check_nxxyxxxy : Checked (transition true sxxyxxx sxxyxxxy) := ⟨trans_eq (by decide +kernel)⟩
theorem nxxyxxxy : transition true sxxyxxx sxxyxxxy := check_nxxyxxxy.valid
theorem closexxyxxxy : closed 0 sxxyxxxy := closed_nil _
theorem closexxyxxx : closed 1 sxxyxxx := closed_node nxxyxxxx nxxyxxxy closexxyxxxx closexxyxxxy
def sxxyxxy : Pairs := load 22 26 76 0xe0b803a26210e0b801d64210e0b7fda27210e0b801390b30e0b7fc3a2622bef3fc3a1410ef1dfc3a0a31cfd5fc3a0930ef1dfc242e51cfd5fc242d50ef1dfc242b51cfd5fc2427557de7fc1ec210e0b7fc1d6422a228001d5310e0b8001d4520ef1e001a4a31cfd6001a4930e0b8001a2722bef3fc1a0b32bef40016d210e0b7fc139640e0b7fc139340e0b800134f31c17000131742bef4000ed212bef4000a4b30ef1e0003a442bef40003a241cfd60003a140ef1e00025c62bef400025a61cfd600025960ef1e00025660ef1e00025362bef400024e61cfd600024d62bef400024b61cfd6000247657de80001ec20fd83fc01d6348063fc01d531cfd60001a642bef3fc01a540ef1e0001a3483cdbfc017712bef3fc016d22bef3fc015730d25200013e52b08dfc013d500e65fc013b539145fc013751c16ffc00f712bef3fc00ed20e0b7fc00d7357de7fc00a741de3bfc005e648ec9fc005d62bef3fc005b63ae11fc0057639fabfc004f61de3bfc003c766d05fc003a72b08dfc003971cfd5fc0036748eca00003570e0b8000033749d2ffc002e70e0b7fc002d73ae11fc002b700e6600002771c16ffc001e765ea000001d70ef1e00001b774dbe000017739fac00000f7
set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000000 in
def check_nxxyxxy : Checked (transition true sxxyxx sxxyxxy) := ⟨trans_eq (by decide +kernel)⟩
theorem nxxyxxy : transition true sxxyxx sxxyxxy := check_nxxyxxy.valid
def sxxyxxyx : Pairs := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000000 in
def check_nxxyxxyx : Checked (transition false sxxyxxy sxxyxxyx) := ⟨trans_eq (by decide +kernel)⟩
theorem nxxyxxyx : transition false sxxyxxy sxxyxxyx := check_nxxyxxyx.valid
theorem closexxyxxyx : closed 0 sxxyxxyx := closed_nil _
def sxxyxxyy : Pairs := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000000 in
def check_nxxyxxyy : Checked (transition true sxxyxxy sxxyxxyy) := ⟨trans_eq (by decide +kernel)⟩
theorem nxxyxxyy : transition true sxxyxxy sxxyxxyy := check_nxxyxxyy.valid
theorem closexxyxxyy : closed 0 sxxyxxyy := closed_nil _
theorem closexxyxxy : closed 1 sxxyxxy := closed_node nxxyxxyx nxxyxxyy closexxyxxyx closexxyxxyy
theorem closexxyxx : closed 2 sxxyxx := closed_node nxxyxxx nxxyxxy closexxyxxx closexxyxxy
def sxxyxy : Pairs := load 26 26 230 0x144510344e42101e4b0269c8522d2b70269a721146057c749083146057c749041037813c744c420c150fc742821037813c3ac842ce8f6bc3aa6211b20c803490a306dbb8034909310ccfbc344e421b73320344d311baf700344c522a47c7c342921365cd802da42103b53002ac85264535002aa7213497dbc2721643b79d402721541734bbc2721345afad60269ca32e6c29c269c932b46bfc269a72256089c2698b3310bf7c1da42147ab57c1ac85263b9d7c1aa721084b47c1490b3076a5fc144e5228c0b000749043d405800744c307ea000074282434c4800741510e01d7c0741440b2607c07412426b99800741141dd1d800740921abed800485c61c953fc0485a65aca80004859608d597c0485662ce8d7c0485562165d7c048536093a5000484e63c056fc0484d61f2db7c0484b64f7a480048476469288004827408561fc03d842660108003ac83c42730003aa62042bf7c03a94195cef7c03a8a33c3888003a893217f47c03494416d677c03492441f5a7c034914282c2800344e326f197c0344d35a05a7c034292253710003416420657fc034154391b5fc0341346bb76fc02ee213231c7c02da426643b0002d93106453fc02d8520fa188002af2139ba40002aca32e4e3fc02ac9310c957c02ab415933bfc02aa723e31d7c02a8b32080e800272c5be29d800272a53345a7c027295121927c02726511e727c027255655d580027235684d77c0269e40eeb2800269d43ab34800269b4966fa7c0262e55cc45800262d5a5da87c0262b50b00780026275f695e8001ee21353708001da4248b60fc01d9311ddf40001d852315817c01af216df107c01aca33d7428001ac9335a3a0001ab41184520001aa727a6590001a8b367100fc016f213ca2180015a5201caffc0149644262000014954484260001493420ed47c0144f335fbf80014174806d50000ef214eeb37c00da526c0cf8000acb317fa04000748517e0bfc00744532668000074255ffafbc007415697b640004b873db04fc004b475508300004b27690b1bc004b1731869c0004ac74121180004aa7501fe7c004a972d3653c004a67100e980004a57687f0c0004a372c4117c0049c7569e37c0049a74b4783c00499727442fc0049674ede9800049570f8af0000493746c6d800048e7119c4bc0048d75ace8800048b7b17c5bc00487754423bc003d833912dc0003ac4434a600003aa4288d9bc003a943ff62fc0034c5061f4400034a53ac200000349539245bc0034655bfbc40003455117c0fc0034355f36400002ee251d6940002da309fccbc002d932af5b00002b814c439fc002af21243100002ae44dcdffc002ad428d3d00002ab406fcf800027c69a31cfc0027a680dc9800027961539580002766a5e5dfc00275600518fc002736c425c800026e67bab6fc0026d6694e6800026b657d767c002676efa5bfc001ee2105a280001da33f5c080001d931ea607c001d81419453c001b81312d980001af21f8803c001ae40afcf3c001ad458f9a3c001ab4ac7ca000017815865d000016f2335e2800015b34e6a0400014e515c8dbc0014d50bdc3bc0014b51536e400014757737f3c000f815dd4980000ef276abe3c000db37e6e63c000bc751bebbc000ba7af81dc0000b97406df80000b6717a5740000b57a2f75bc000b374af4dfc000af442751fc000ae7272d180000ad763cb3bc000ab773eb940000a776d482c00009e7036717c0009d734dfc800009b7436a0c0000977389683c0008f794e160000078845385000007488b68ffc00072853ef20000071824bf4800006c899c977c0006a8099f07c00069887dbd800006687ecf37c0006584e1a18000063803382000005c837c467c0005a81d64f7c00059809a84000005684fee5fc000558283670000053826c703c0004f50ae29fc0004e8014ff000004d8039dc800004b8012757c000478469f5800003c828460000003a8ef5b3fc0003982d33a7c0003682a154800003588d47380000338668b57c0002e81d292800002d824bed000002b855445fc00027835bf67c0001e84ea96800001d815b7a800001b858a997c000178963ca000000f8
set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000000 in
def check_nxxyxy : Checked (transition true sxxyx sxxyxy) := ⟨trans_eq (by decide +kernel)⟩
theorem nxxyxy : transition true sxxyx sxxyxy := check_nxxyxy.valid
def sxxyxyx : Pairs := load 22 27 76 0x72047fd1310839023f7590841c8120344e420e408fd390b307204801d1311b8fc400e85045ffe800741463e3fd003a09317ffa00121728f8ff40090b545ffe8004856a3e3fd00242756e3f1000f610839024007590855835f83aa620e408fc1d45217ff9fe0d2518f8ff3f06924c1c811f8344e46e3f1001a0b3371f87e0b690839024004e5901c81200272680e408fc134f30e408fe098ba1b8fc3f03b484dc7e1f8149662fff3fc03a44371f87e01d120f8ff3f00e8505ffe7f804b8c6e3f0fc025a61f1fe7e012cb0bffcff0095985ffe7f804a6c6e3f0fc024e61f1fe7e0126b1b8fc3f0092d87c7f9f8048ecdc7e1fc01ec228def8000eb1a2b00c000754c7c7f9f8034c86e3f10001a5417ff9fe00d1a52af4c0005dc4dc7e20002da46e3f1000157309bf100009f29320180004f54437d6000276a5ac0f00013750e40900007b89b8fc40003b481c8120001ae6dc7e20000a742fff400002f32b1fb80001758dc7e20000b6c9e3e500005763e3fd000027b17ffa00000f1e18fac000074e4c80600003971f1fe80001b3ab1fb7f000d5c1c811f80066ece3d900002e707204800016ba78f940000adc437d5f8004ee1c81200001e7755f57e000eb8bffcff0006de357bdf8002ee7c7f9fc000f7
set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000000 in
def check_nxxyxyx : Checked (transition false sxxyxy sxxyxyx) := ⟨trans_eq (by decide +kernel)⟩
theorem nxxyxyx : transition false sxxyxy sxxyxyx := check_nxxyxyx.valid
def sxxyxyxx : Pairs := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000000 in
def check_nxxyxyxx : Checked (transition false sxxyxyx sxxyxyxx) := ⟨trans_eq (by decide +kernel)⟩
theorem nxxyxyxx : transition false sxxyxyx sxxyxyxx := check_nxxyxyxx.valid
theorem closexxyxyxx : closed 0 sxxyxyxx := closed_nil _
def sxxyxyxy : Pairs := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000000 in
def check_nxxyxyxy : Checked (transition true sxxyxyx sxxyxyxy) := ⟨trans_eq (by decide +kernel)⟩
theorem nxxyxyxy : transition true sxxyxyx sxxyxyxy := check_nxxyxyxy.valid
theorem closexxyxyxy : closed 0 sxxyxyxy := closed_nil _
theorem closexxyxyx : closed 1 sxxyxyx := closed_node nxxyxyxx nxxyxyxy closexxyxyxx closexxyxyxy
def sxxyxyy : Pairs := load 25 28 114 0x8b6efe69c842796aefe1a26211e5abbf0ab21090443bf84e428c70b3ffc272126045b780134e42022dbbf09a6988116ddf84d31488ef2afc1ac842796af000a27211339ac001d041899cd6000e81044ce6b0004858a6216efe0242a51082fff01214a88417ff80909942ea80000484aa26735800242351339ac0012099899cd5f806920cf2d5e000344c4b34247e01a141418e77f00d051826c7ff806824cd791dfc02d8423cb57800156425b1033f00aa988f2d5df80551488221e00027288796af000139241c2d000009c8a115b19f804d38c67fd0fc0269a64110efe0131643cb577f0098aa0e167ff804c4d057c160001d842477958000d6421f6133f006a9891de55f8035148d791e00015a42831cf0000a4a304d90000052499e5abbf80289c84ce6b000141662be0afe006d21267357f001d021339abf8009618c42de00004a8c831cf00002526108300000128b015b55f8009318d791e0000494c09b200000249602b6abf00123305d4fff800915899cd5fc00486c4ce6b00001d4354c8240000d222333bc00006890604ab000034286bc8f000016c235e477f000ab8aff499f800558c6606f00002aa61a9d97e0013c58e4967f0009d28613c3f8004e54309e1fc0026cac918f000013552f66ac000099a8af82bf8003b08bba4900001ae2066867e000d633fe9ac00006a9a540e600002dc4d791dfc0015a4a99047e000a64466777f00052a0c0955f80028d175a6c00000ee22be0b000006d226735800002e31885bbf80016980adab00000b2c4ce6b00000573418e77f0002b31af23bf80015580adab00000a6c2105ffe0004e604d8fff00026b05d500000012d899cd6000008ec99cd600000387444523f0001a3972a65f8000c9cdbd95fc00062e5ca997e0002c7a87e67f0001538dd7bc00000a5c99cd6000004e8467e4800002675dbb78000012b9b7b2c000008dcdbd95fc00038e375ef000001a719765400000cbaeddbc0000059cbc4de000002ae1cc157e00013736f6580000073873055f800035c1e3eb0000016e99cd5fe000077
set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000000 in
def check_nxxyxyy : Checked (transition true sxxyxy sxxyxyy) := ⟨trans_eq (by decide +kernel)⟩
theorem nxxyxyy : transition true sxxyxy sxxyxyy := check_nxxyxyy.valid
def sxxyxyyx : Pairs := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000000 in
def check_nxxyxyyx : Checked (transition false sxxyxyy sxxyxyyx) := ⟨trans_eq (by decide +kernel)⟩
theorem nxxyxyyx : transition false sxxyxyy sxxyxyyx := check_nxxyxyyx.valid
theorem closexxyxyyx : closed 0 sxxyxyyx := closed_nil _
def sxxyxyyy : Pairs := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000000 in
def check_nxxyxyyy : Checked (transition true sxxyxyy sxxyxyyy) := ⟨trans_eq (by decide +kernel)⟩
theorem nxxyxyyy : transition true sxxyxyy sxxyxyyy := check_nxxyxyyy.valid
theorem closexxyxyyy : closed 0 sxxyxyyy := closed_nil _
theorem closexxyxyy : closed 1 sxxyxyy := closed_node nxxyxyyx nxxyxyyy closexxyxyyx closexxyxyyy
theorem closexxyxy : closed 2 sxxyxy := closed_node nxxyxyx nxxyxyy closexxyxyx closexxyxyy
theorem closexxyx : closed 3 sxxyx := closed_node nxxyxx nxxyxy closexxyxx closexxyxy
def sxxyyA : Pairs := load 24 26 441 0x3e4dfe82a2102ec981a0ac840467501de421011663c6d214804ef4f1b27210409fbc5642cc0f573f154e5201c1b403a4814087c080e89840ec7e5c3a140c10166f0e82a209cb8203a0a1434687f0e8245121587c3a089439efb00e8215021fc403a058433c7c80e812303e5c603a044c3041e0090b87176c9bc242d1c5c25c7090b271663ec0242c5c302d7f090ac7020771c242a9c0a4a60090a971cf806024299c01d127090a57030b8e02428dc3402df0909c708e5fc024269c5d61300909970859c0024259c1657b809095710d15bc2424dc3ece170908e70309f7c24235c508d770908b70e779402421dc1ef2200904e507ee2c02413542659200904b500f85a02411d44be07707b0830a583e01ec10421537707590403ded201d530c08162f07528203681bc1d45447d4bb70751440204cfc1d449057f0f007511411ff2c01d42485512970692850b77e001a49143723a8069225159d0dc1a48540e87670689c4065d2401a26904a1ccf0689940fd01fc1a148c1306f00685130d405dc1a0b1419658f0682b202e17001a0a94064d1006829515c5b401a099429f6900682550c2a45c1a08d413d1ef0681330369b0017710841c56005b48306e4c4016c9880f03a005b1410b240a016c28c31b0f805b093086c28015c08419c870055e4206cad3c1574c4071aef055c52151068015651025ee480559240fd105c156450101ae005568206267dc1555440e6e880554e3080642015534c7c1a7805535106d407c154a480ebbf805516400b26e01545500563ff055134058c55c1396182b622804e5460cf40801394984de84704e5161150f8013931837a28004e4a6024bb9c13925856201f04e4660c46d7c1391581baf6004e436040253c134f140dcc8004d3a50a1d600134e5414780004d365024ea00134d5411818f04d335148a43c1317181e634804c5a605a34e01316581e283804c5660d2290013155842859704c53609edf3c1313981bacb804c4d600f95dc1312d819b84004c4760b479a01309d0c7c19f03dc4206ef6000ed20c0fadbf03b2621a9127c0ec50440851703b0a3039c2a00ec24ccc474f03b02127471a00dc085002cc8035e4207476600d74c49a01c7035c5259478400d6510b7f050035924577517c0d64509a2f08035682148c95c0d538c526fe70354d39304cc00d4d440646ef0352925a7041c0d459052dc2703515407991600d44d0f719cf02f02148588600b790832c6e802dd312268c5c0b714891007002b4a30225b800ad24c0c9e2002b341159bf3c0ac9c8ec126002b121204505c0ac2cc444de80292c50de41600a4a94442e180292950b13efc0a499421f9370292550da7b400a48d411c4b80289e4025333c0a2750011d500289b407e78fc0a0b9407df080282d5062645c0a0ad4079f870282752400cc009c48504941801f0211040fbc0779086c38af01dd31206e6c0077148e17da701b4a306f159c06d24c7bbc4701b3410f6660006c9c9454f2f01b121200328006c2ccf92aaf01712109d07fc05794824a6af0159640ff2cfc0565501592880159341f5739c0553cc0930a8015174370fe4003c484e03f8f00e906098847c03a2182d72b000e84601fba7c03a09801031f00e816430bd8003794813ad2000b4b30fed880025c205e770f00968804d06c0025920575c9f0096280bda080025860eda91f00958818428800255206d5c00009528155c7bc025460174d1f0094c821851800252a0aa844000949820a34fc0251a04678bf00945802e237c0250e0608d30009388083543c024d20085f3000932812c0a00024c608a544f0092c80babd00024aa066c02000929803c62bc0249a007fd4000925802fddfc0248e12e93900091c81ee09bc0246a0e30d2f00919815ff2bc0245a01c821f00915828bd3c00244e03e4b500090e80dae53c0243601dc7df0090b809ee5800241e02663200082f5108747c01ec101635000075852116f8001d5147401e00075252aa8b7c01d4540231e0006986510dc8001a5191873400069262ad38c001a458b88af00068c606707fc01a29827b4ff0068963b17dfc01a19878e4bf006856287520001a0d8475180005dc3b254380016d105bfa00005b2419be37c016c50a8e580005702303147c01578c012c5f0055d32acd5bc01571486f2ff0055a52b3120001565484ee7f005591005bb7c01559436342000555513d833c0154d45fb5bf004f8734ed37c013d1c57aaff004f270d7ac00013c5c0815ef004ec70b83c80013a9c7129c0004e9723e170001399c484aa0004e57213853c0138dc39aff0004dc70a0100001369c70a5a0004d97076e90001359c4bcd20004d5706094c00134dc24fc6f004ce72f329bc01335c49e52f004cb70c36f400131dd6f33ef003dc38630ebc00ed103da97f003b241f546c000ec501a859f003b02177f9bc00dc08532ba00035e3736968000d74da7440f0035c54b287fc00d69723eab00035958d39f0000d644ff5fd00035653f86f0000d5560348ef0035350f4187c00ce44450f20002f022ea5b0000b78de8d0c0002dd381adf8000b645e5f540002b915867bbc00ad9171295f002b5407925bc00acd25c777f002b123e9f1fc00a71844f06f0029a60a0e6bc00a65884f9df002966292797c00a5599fc1af0029360ccc00000a3980ddea00028d6017d2bc00a2d8766b600028761f2a640009e45474bcf0027121d5c23c007c09786d40001de319832fc00774c6fcde0001d912032c00006e450889d0001b644adcf00006d501c17e0001b34ac94f80006c48630f200017913685a40005e206ac32f0017483ad197c005ca05eac70001718735dc80005c48e8dc100016c80066dfc005aa0f8282f001698069f7400059a069d33f00165845357c00058e093fe700015f311ee9000057942bd53f0015d51c089bc005720774ab00015b508d01800056a0073cc00015981301f400055d42fad8000156805c84fc00556052235f0015382ef07fc0053a0ab21200014d81e44efc0052e09e31d00014781c0d27c004f202d951f0013a8230787c004e606452000013681131500004d600f9cf0001338060d080004ba03f51600012d808cc100004ae073974f00127815ab8c00047a023abcf0011d81bcda000046e06a62af001178028bcbc0043e284751f000f91389f9fc003c492f16c0000f094aa9620003a24383f5f000e4916afbe00038a4396bdf000e19587927c0037cc82a2a8000d8983f75fc003525bb93cf000d2912af31c003464e7db40000cc956b0fbc0032a538f60f000c991031a600031a500a0a7000c5988d29800030e4f651f8000b891623280002dd1341a57000b4952ad45c002ca5a9fe87000b1930504bc002b259b8d9f000aa90b82a7c002a65602cd8000a6959f96800029648407b8000a390d9b9c00027983500100009d654b2a7c002724a723800009b681db5800026a4f78d9000099927f14400025da21576800096996d9180002564570b7f00093918e253c0023d82237b70008e906ec3e0002364192e480008b97688bfc0021e55491e70007890b0c2c0001d244165700007291def5e0001c656faec70006c91ab8b80001aa4de165800069926222400019a57f35980006597ce561c0018e48c1a200005c93da9c800016a44143100005993674d800015a4a32b60000559097eb3c0014e42ea1800004e9284531c0013641ddc500004b92edf09c0011e5b37ee00003c90c3f23c000ea40eebcf0003993770f1c000da543050f000359748e680000ce40b70d00002e92a4629c000b645760000002b90fa23bc0009e51814770001e90bfae9c000765d78ef70001b93b0c81c0005e5d260c00000f9
set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000000 in
def check_nxxyyA : Checked (transition true ((sxxy).take 497) sxxyyA) := ⟨trans_eq (by decide +kernel)⟩
theorem nxxyyA : transition true ((sxxy).take 497) sxxyyA := check_nxxyyA.valid
def sxxyyB : Pairs := load 27 25 437 0x5a3e7e89c84206cafbe89a621099cefd54e4210499f84d390a3035867cd390930242204d34e4201ca984d34d3102421fcd34c5204c040354e42102d6b8289c852083194289a7210559080e921040559080e920820c2c678e898830a591f8e8984109541f8e85042122e478e82a210dc6680e810520dc668090417408e0a007590830ab3e807590412741ff8754c42254ed7875282101b887869214402a10786921241fb2e78692114039cbf86920920635c80689c8300cdf00689a62131d4806898a30406c80689893215678068524234c94006851312f2fd786850520516578682b2107595785b484231ae1805b262106d3bf855e4210388df85590a30b141f855909307b34805568211fb6c00554e42035e7f8554d31078b400554c5219fd0805529210f5b1f84e42c50fa25004e42a510b82f84e429508f45004e426505502f84e425509be3f84e423510658784e41331714c004d39440927c004d39240decff84d3914092fe004d34e301689f84d34d303570004d31640a794004d31540c7ebf84d313408b63803b484243bbb783b26210152d0035e42121420f83590a318d99003590932ba1ff835682102ca100354e420b751f8354d310305700354c52001f8f83529210c129002de4210a411802b485241302802b27210832b802921641599f802921540ead280292134012bc80289ca31042480289c930d38b00289a7233010782898b3047c9801de42109712f81b48522caadf81b272112192781590b307aba00154e522452f000e920519676400e898411468400e85031eadd800e82a200083780e8285094e6800e8245032ee000e822513349b80e821511026800e816112622800e81230b597f80e81131d262b8090b8707ea480090b47068b1b8090b271adaf38090b172ed3e00090ac703d3100090aa705b08f8090a9704339b8090a6706d4938090a570ed1500090a370a50df80909c70779d400909a70d64480090997095ab400909670347bf8090957060d6800909371032ab80908e70547bf80908d70c4fdc00908b707a09380908770438f400904e511159380904d521b1cc00904b5060cb000904751fca30007b083153e88007b041067cfb80759041e22a400754c3382438007528209c97800751512842ff807514409b3df80751242ccb9c0075114294d7780750921578d3806928536b3838069245494c5f806922515c66c006921504feb780689c41239b780689a451b60380689946a4a6f8068523014f67806851315d5f000682c5228a5780682b204333400682a501a6e380682950c260c0068265021383806825522c190006823519f96c006813316875f805dc427f239f805b4833978d7805b262912497805b141134b57805b0a308aaaf805b0930720fb80570210884780055e420804a78055d310614378055c521c5f9c00559440df7f40055924169e87805591418b0ef805568208f0ab805555118bbeb80554e33fbe2b80554d3369ecf80553511333d0005529202c0ab805516406e48c00551540e3e2780551340158a3804e58626d8e0004e546234a1c004e526192a23804e51605e434004e4c603dcb0004e4a600b68f804e49628a1a3804e46614aa8b804e4560c7488004e436015118004d3c510a758004d3a51137e7804d395226427804d36516f4a7804d35503c9e8004d33524b7d3804c5c60c4c3c004c5a600d8c0004c59617685c004c5660cb6f0004c5561b8b5f804c5360a5dff804c4e61922d4004c4d60954ab804c4b601bbe4004c476294e1b804c2741a605c003dc425fc240003b48344ff90003b26255a520003b14115b268003b0a30d1027803b093022f50003b0212f55c400370214d3fff8035e421e3a200035d312ab6f38035c524b3d27803594448975780359248dc0100035914048c3f803568213807f80354e356ce0800354d3002e178035351681c8780352921b1790003516428a05f80351540617a00035134022f50002f02175cae7802de420c28f8002dd3121db0b802dc52354edc002b4a309736b802b4938b7cac002b341133fc7802b2720c3600002b12104ba5b802b0b328d9c400292c52d350c00292a51b83ab80292951378e00029265028424002925525b91000292351b6c8c00289e42ada9800289d4328e0800289b426cd3380282e51709ef80282d5064cb780282b515df9f802827519239f80271212c9367801f021046077801de4213a628001dd31007598001dc520eb6db801b4a300854b801b49300854c001b3410e3190001b27208a194001b0b3048e6780159640178df801595410f644001593419a7bc00154f30f599b8015174220eb0000e906175790000e886115b57800e846128f30000e8260475d7800e816040007800b4b3027b8780097080a7797800968810439f80096480d507f800962803bf400009618097e27800958815b4900009548245a8800095281458e0000951801ad2800094c839dd9000094a82280ff800949812a50800094680a3898000945823f0df80094380467e00009388194a3800093483463100009328012a17800931839bc5000092c801638000092a8399c8f8009298252c1f80092682ad10780092580b853f800923820351780091c84276df80091a8549d600009198326db780091681ef58f8009158271f7f8009138046ad000090e80e015000090d803deaf80090b835260800090781b8cb000082f505ff3f8007b04145eb000075850bb84f8007545014f30000752515304000075151062e780069861badb780069461ef82780069262337d800069164e361780068c6176e6f80068a61fa2a80006896234e0000068665d718800068565bc28780068360ef5400005dc37892c78005b4422699f8005b2485bee80005b14093f8f80057020c3cff80055e306b29f80055d31824e800055c518fa0f80055a50e9a1f80055950424df80055910ff95f800556507723f80055550aeb580005535253b000004f871f48a00004f4702ea2f8004f270c6c7f8004f17166c480004ec72e57bf8004ea7014dc00004e970ca83f8004e67031ccf8004e572c36880004e370846478004dc742ebaf8004da71d30b00004d970f762f8004d671cb6ff8004d571313180004d37092f378004ce7278c578004cd721c8080004cb723ff980004c770834378003dc386b4f00003b442337600003b247f264f8003b14040aa00003b020ae96780037022b3af000035e317f52000035d397908780035c5791c0000035a578b16780035950dcb0f8003591ac4dc800035653f3da0000355520e117800353501359f8003391040aa00002f022705300002de311c2c00002dd304b49f8002d910a1b8f8002b911d5f8f8002b6433abef8002b543c7ea00002b34030d7f8002b12860b6800029c60a5b7f80029a658e8478002996284c4780029666f1c8f800295687499800029362cb94000028e6097c3780028d63fe25000028b631ca3780028760a736780027910648e800027120c13b80001f0209c5bf8001de30b9c1f8001dd30566cf8001b640566d00001b543613078001b3406d46f80017880b143800017480074f800017280de61f80017180071f000016c800350f80016a8099db8000169826c85000016681231478001658078367800163812c9a800015f30441af80015e50a85ef80015d506a83800015c80d801800015b501ad9800015a82399980001598186ca800015750c37df80015680d2a7f8001558008168000153821506780014e8060d4800014d8146b9f80014b805c84f80014780b4cdf80013c80bdad780013a80942b800013980a0c4f80013680c8f1000013581b9a6f800133813c8f780012e806bf6800012d80103e000012b812ac00000127821583800011e815740780011d828a84800011b81870e80001178100d9f80010f866c89f8000df30dc1d00000b741827ff80009e62c3a9800009d62156df80009b62abd7800009762465cf80008f6
set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000000 in
def check_nxxyyB : Checked (transition true ((sxxy).drop 497) sxxyyB) := ⟨trans_eq (by decide +kernel)⟩
theorem nxxyyB : transition true ((sxxy).drop 497) sxxyyB := check_nxxyyB.valid
def sxxyy : Pairs := mx sxxyyA sxxyyB
theorem nxxyy : transition true sxxy sxxyy := trans_split 497 nxxyyA nxxyyB
def sxxyyx : Pairs := load 26 27 230 0x2fb65fe89c84200ab8fe69c8520328e7f34d39083bfb1f1d2420c1dfd8f8e92082048d980744c4209dda7e3a141081236600eb210802abd00754c42042407c3490a309db9401a484984d36600d139084561c78689a621a53f00344c52056b4be1a149087a47a00b69084322f2005590a4006cf002aa72103622fe1390b20b5eda009c85504fc1c004e426813cbf3c269ca3001579e134e49816990009a69c812426804d3166194107c1da42109831400d6429093332006a9c840979100292166322f1fc144e520efec8003a4820093ddf01d130c223dff80e8504053f87c07415102eca3e03a0a206b4b1f01d04904ad94f80e82280d8317c0740920c122400242e311c8d3f01216986ed8df8090b2c35e0d7c04856612854400242ab15eb0e001214d817a7ff80909cc21c94000484d6083054002425b01dbc5f01211d820f4f000904e849b49fc03d8420dd70c001d6418314b8000ea98802e98f8075282105c37c03a8a30b1fdbe01d44981405df00d2510167f50006924802b6b8003491408dbabe01a27185323a000d134cb416500068524764d6fc034164248fc0001a0aa1a25c0000d04d06ece5f805dc42064868002da421e43d00016c9896b014000b61481026100055e420f6410002aca3051037e01564984883e000aad0495b38000554e402b5c7c02a8b300aeac001396282845e0009ca94085bf0004e52a317c180027265147bc3e01392a85a8fdf009c8d40675a0004d3c841725000269d40fcb1800134da038621f0098b9432a430004c5aa1f5bb800262b509eaf3e01313a9769e9f007b8847c36b0003b4841ef9ffc01d93100e3e7e00ec2914de1a0006bc842b12d00035946224987c01ac931e4608000d5a0841bdff006a9c862e20000351661704f00016f211e1733e00ad291b5b38000525907318bf80292a8599c5fc0149340e65c4000a279867ce2000505d04f79a0001de42177937c00da520c5f0400056598c4e000001d21451e9b0000e88a19adc8000742523bb180003a0a9b4cc800012e1c24b4ef800968e24a287c004b27043d08000258b840bce00012b1c4e5aff800954e56497fc004a97325f7c00025339fe07ff001295c015db0000946e19f61000049c731b37800024d381cbc60001265c93721000092ce7b94ffc0049572fe20be00249b8a2b240001239c1d7cff80091ae0286dfc0048b705bd88000243b9f03fe0000f60c170d7000075880f099fc003aa41b6bdbe001d4a0ad86ff000d314cd532f800694a9e44bfc0034953afcb40001a32b19525f000d154ae405f800686a3727bfc002ee20cb4e7e0016d1a2f5dbf000b64c919e900005702341b600002af232e00fe0015720d12300000ab50913d00000556815f96000027c61adba7e0013d3088283f0009e5876dbaf8004ecc3fc2a000027562295fc000139b04d0e600009b984d88df8004dac2789e7c0026b60b097fe00133b15231e00007b88a96f4f8003b460f1b87c001d9330a4d7e000ec094694000006e04b6504f80035e42d2fdfc001ae4105da3e000d6a12839ff0006ad09c870f8002f0273b36fc0016f2408a380000ad992768bf00053959eea2000029aad7a11000014b500c037e000a3a85463c00003e046c9fcf8001de40bf0080000db317f69be0005e39c2589f0002e9cd179cf800172e10dc37c000b6752ade400005ab93f5f400002cdc210e3f80015e85d80ffc000ae74b7484000056ba1461e00002adc83f6df80014ee66dcefc0009e707258c00004eb8ac87e000026dc303de000012ee0f6db7c0008f70cfd57e0003c4138297f0001d204af1400000e509c677fc0007181d07bbe000364152d61f0001aa09144700000d304d95c7c0006684cf47c000032c1d5632000018e0a8d25f8000b90708287c0005a8125b6400002cc1fd2e3f00015a2f11c000000ab07348a000005381fa06be00027aa316b8000013a0758fdf80009b034d957c0004b840d26be00023c06bb5e00000f2185b340000075086321000003980c1bd3e0001b40eb5e5f0000d60a81a4f8000670b49b7800002e83c3b8be00016c28fe33f0000ae03295e000004f02dbb5800001e8289c93e0000ec0f2631f00006e06fbcef80002f025a1b000000f8
set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000000 in
def check_nxxyyx : Checked (transition false sxxyy sxxyyx) := ⟨trans_eq (by decide +kernel)⟩
theorem nxxyyx : transition false sxxyy sxxyyx := check_nxxyyx.valid
def sxxyyxx : Pairs := load 22 28 76 0x27a7bfe8988409e9efdd6421027a7c0689c8409e9efd390b3027a7c00e8988e3d08fc3a1411db74ff0e828c6cf34fc3a0931db74ff090b946cf34fc242d51db74ff090ad46cf34fc2427571e847f07b08409e9f001d642076f73f0754c409e9efc1d4521db750006928c6cf35001a493027a7bf0689c8e3d08fc1a0b338f424005b48409e9f0013964027a7c004e4d009e9efc134f304f4f7f04c5d0e3d09000ed2138f42400292cc76dd40003a4438f424000e8906cf350003a141db7500009718e3d0900025a61b3cd4000965876dd400025661db75000094d8e3d0900024e61b3cd40009358e3d0900024b61b3cd400091d9c7a120001ec23de91bf00758ccffcafc01d531b3cd40006990e3d08fc01a541db75000068d2ab71afc0177138f423f005b48e3d08fc0157322ac47f004f9463095fc013d52031cbf004ed4591f6fc0137504f4f80003dc4e3d08fc00ed2027a7c00035cdc7a11fc00a743b6e9ff00179950c3dfc005d638f423f0016d95aadcfc005763679a7f0013d8edba7fc003c78f9f97f000e9c63095fc003971b3cd3f000d9d50c3e0000357027a7bf000cddd18b0fc002e7027a7c0000b5d5aadcfc002b72031cc00009dc13d3e00001e76f6dcc000075c76dd400001b78d251c00005dcd9e6a00000f7
set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000000 in
def check_nxxyyxx : Checked (transition false sxxyyx sxxyyxx) := ⟨trans_eq (by decide +kernel)⟩
theorem nxxyyxx : transition false sxxyyx sxxyyxx := check_nxxyyxx.valid
def sxxyyxxx : Pairs := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000000 in
def check_nxxyyxxx : Checked (transition false sxxyyxx sxxyyxxx) := ⟨trans_eq (by decide +kernel)⟩
theorem nxxyyxxx : transition false sxxyyxx sxxyyxxx := check_nxxyyxxx.valid
theorem closexxyyxxx : closed 0 sxxyyxxx := closed_nil _
def sxxyyxxy : Pairs := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000000 in
def check_nxxyyxxy : Checked (transition true sxxyyxx sxxyyxxy) := ⟨trans_eq (by decide +kernel)⟩
theorem nxxyyxxy : transition true sxxyyxx sxxyyxxy := check_nxxyyxxy.valid
theorem closexxyyxxy : closed 0 sxxyyxxy := closed_nil _
theorem closexxyyxx : closed 1 sxxyyxx := closed_node nxxyyxxx nxxyyxxy closexxyyxxx closexxyyxxy
def sxxyyxy : Pairs := load 25 29 114 0x9cfd604d39084be724001a262117ce480055908486787801390a30dfe72004e424c273f57e134e4209cfd6004d34c4273f580134c5228a3c000359084be723fe0a272112f0cdf80e820c4bc337e03a04112f0cdf8090b14dd444000242a515b2f200090a5456cbc8002426507b480000909544bc337e02423512f0cdf80904cc4bc338001a4832f9c8ff8068989f57108001a1414d04020006828c759dc8001a09354b8820005b0845f391fe015642476ad8000554c45f39200015452219e1df804e510be723fe0139240dfe71f804e450adb7d000134e3042e9c0004d34c86787800131642f9c900004c55037f9c80013134102ea9f803b084a28effe00d642150414000354c4a28f00000d45254b881f802b485341007e00a4a31d6771f802924cbe7240000a27212f0cdf80282cc40baa80006d2125e19c0000e810978670000258637510ff8009519341007e00252615b2f1f80094580b088fe0024c654b881f8009298759dc7e00249602c223f80091981ed1ffe00245625e19c000090d897866fe001d435ff4cff8006911a9adcfe001a2430583ff800685152e207e0016c254b882000055c5934928000156305992a0000554c3ab54000013c5888bbe00004e94084d18000139502134600004d94d79a07e00135520ef3ff8004cd440baa80000ec2172779f80035c41c16880000d6336a231f800354d204697e000b7154b88200002b497fd3400000a646a6b7400002950c161000000a34617629f8001dc440baa7e0006d225e19bf8001718dd444000005a602c2240000165897866fe0005734d04020000159952e208000055602c224000014d856cbc800004e61d6772000013581ed20000004b625e19bf80011d92f0cdfe0003874a41de00000d1ce84cd000003273b948e00000c5ce84cd000002c7d90d9400000a9c10daafe00029725e19bf80009d07b6fe7e0002675b0273f800095cee5237e0002373b948e0000071c10daafe0001a710c095f800065d6c09cfe00016779d473f800055c29da8fe0001373b948df800039c29da8fe0000d71aa54df80002dd2f0ce00000077
set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000000 in
def check_nxxyyxy : Checked (transition true sxxyyx sxxyyxy) := ⟨trans_eq (by decide +kernel)⟩
theorem nxxyyxy : transition true sxxyyx sxxyyxy := check_nxxyyxy.valid
def sxxyyxyx : Pairs := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000000 in
def check_nxxyyxyx : Checked (transition false sxxyyxy sxxyyxyx) := ⟨trans_eq (by decide +kernel)⟩
theorem nxxyyxyx : transition false sxxyyxy sxxyyxyx := check_nxxyyxyx.valid
theorem closexxyyxyx : closed 0 sxxyyxyx := closed_nil _
def sxxyyxyy : Pairs := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000000 in
def check_nxxyyxyy : Checked (transition true sxxyyxy sxxyyxyy) := ⟨trans_eq (by decide +kernel)⟩
theorem nxxyyxyy : transition true sxxyyxy sxxyyxyy := check_nxxyyxyy.valid
theorem closexxyyxyy : closed 0 sxxyyxyy := closed_nil _
theorem closexxyyxy : closed 1 sxxyyxy := closed_node nxxyyxyx nxxyyxyy closexxyyxyx closexxyyxyy
theorem closexxyyx : closed 2 sxxyyx := closed_node nxxyyxx nxxyyxy closexxyyxx closexxyyxy
def sxxyyy : Pairs := load 26 27 230 0x5ff9fcd39084058b0fe69a62102be6bea27210820b7bf1d02084105bdf89041660552280349083016de3e1a4820855bf7f0d1310830464006850420ab7efc2ac842121e3801553108097a0f09c851010bc4784e42482d5043c272114140cf1e13904901b5db709a720c05168004d34c40720d202698a30d60e90134c4985f9a5f06b2108318caf8354c421afee7c15a421061373e0a485181aa83f052424c35d9700289c84158e5e0144d3116cb5de0a2629056b82003690845033c781590a40ce59bc0aa72109a074003a08208e732001d0208939f8f8090b0c4890e8004854620a0e4002429307dd89f01214590956f0009098c0024dfc0484a617f5b7e02424b1ccd1df01211988748ef80908ac425fc800484361cb9f3e02413205d20df0120950a57750009046815f798003a8831329bc001d42087794df00d241085cc4f80689862b7097c03428218cb2be01a0a89eb400000d051006c6c000682487d15bfc03411413aa67e01a049012648000b61083534400055c4231c107c02ac8322321fe015531024957f00aa50454f120005514610f410002a8931e203be0139428e0c95f009c914a4535f804e44a13c730002721502d3dbe0134e20a9031f009a6907c75af804d32836edb800262c517a070001315281e4fff0098a5452bac0004c4ca03c81fc0262550b345c001311a865812000984cc74cbe0003b0850090afc01ae216f62e8000d64181b7d80006a988a5f7af8035282b3f5b7c01a8a341a463e00d449cd02a5f005b8842ccb90002b4845084cfc0159311fbbf7e00ac291a55bbf00525101edb3000292488911f8001491402fc67e00a271847c440005134c9b917f80282c82a192fc01415421f1d4000a09a03726a0003b884a027ef801b48432f730000d93107657fe006c2913d59df002bc847a3e8f8015946081fc7c00ac9335b407e00553902411a0002a2cc97f6f7800e80bd6a5c00006f212479080002d29418736f0012c1c452648000950e0c95100004a4701d8ec0002513b09fbb0001285e3836f8000930e4d8e4bc00494739784be002493a41a160001245e87b6d7800918e9826c3c0048a71ae60c000244bc056470001219d4d655800090aeaa393bc004837082df000020ba015b57f000ea11121478000690a4efd03c0034452c1c49e001a12ba9adb0000d0558735e00005b061600ffc002ae239073000015620e024ff000aa90adc5ff80055288027c7c00278641831800013a30d840c00009c9834b53f8004e2c56931800026c62a7d7fe0013530797ec00009a590b85ff8004ccc34349000026562e33d8000131b3b1074f000760e70ffd000035c440582bc001ac49fce520000d5205918af0006a524df6400002dc4b7cf2bc0015a31635c5e000ac9d59481f000560424184f800298a1935f3c0014a57cee79e000a4a9de39600005194507ad800028aa0d515fc001435973975e0009c0971a5e00003b89a50f200001b4673f5700000d93de08a800006c08432e8f0002e1f48557000017029218980000b474139ee00005938c8fde00002c5c3c293f80015e47742b3c000ae40b5750000056a353f4800002b1d78a1680001568378ae80000aa76dc103e00054bad195ef000299dd7a70f80014ae3b06400000a37102c0de0004e3821bba0000269dbb7d47800132e20c997c0009670e6e4be0004ab8800d3000024dc6245b800011ce902e5800008d733b140000045b92867ef00021ddb6ee278000f030691e00000708c338fbe0003793ba9a9f0001a20dd9c100000c90d7cb9fc00062819e920000030c0e66d8f00016ce9c603f8000b10708900000054882789800002944c7ab7f00014601fd83800009ca2a118800004d5906b4c000026410cd0c000012d693ae2000009508791d000004983568dde00023ac74e15f00011a1ccffff80008b03559b0000043844438c00001c438d3cdf0000d20a8f4c000006514c559fc00031889d72fe0001640094e7f0000aa2ad28200000530b7140800002687cbe88000012c230a09f00008e10e58700000390e84d67c0001a89b37cc00000cc0f6da5f00005a09872c000002b0609740000013807a1f0000007456ada5f0000361cce90f8000170df27500000078
set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000000 in
def check_nxxyyy : Checked (transition true sxxyy sxxyyy) := ⟨trans_eq (by decide +kernel)⟩
theorem nxxyyy : transition true sxxyy sxxyyy := check_nxxyyy.valid
def sxxyyyx : Pairs := load 25 27 114 0x7ac0ff34e4212baa3fe1a262115d51fe1564211d812fe1390a30e290fe13909307ac100134e4207ac0fe134d3107ac0fe134c522bbee7e0d64212baa4000a272133b778003a08333b778003a04133b77800242c515889fe0242a507f890002429507f89000242651621a0002425533b778002423533b778002413333b777e01a4832baa40001a262232d57e01a1410d900fe01a0a31e1a30001a0930891900016c2115d5200015642417f5fe01553115d51fe0154521d813000139442baa4000139240e29100013914252d3fe0134e3067cffe0134d31d812fe0131642baa3fe0131540e290fe0131346f6780000ec212bbee8000d6421c66c7e00d5312bbee7e00d45208918fe00ad210d9010000a4a31e1a2fe00a4932baa3fe00a27233b778000a0b36f677fe006d21676eefe003a04676eefe0025861588a000025460d9010000252607f88fe0025163bb007e0024c608918fe0024a61e1a2fe0024963bb007e00246616219fe002456676eefe002436676ef00001d434147880001a44108a1fe001a24159d480001a1408918fe0016c2089190000157123652fe00156333ef50000155316364800013c55eb40fe0013a51750b000013951750b000013654ff4f0000135541e08800013356f677fe000ec26f52d80000d710e3db7e000d6339e7f80000d5317fe57e000b710891900000ad2414787e000a64108a200000a54159d47e000a34c6e55000007716f678000006d2676ef000005c615889fe0005a63bb0080000596676ef000005730d900fe00056608919000005563bb008000053607f89000004e61e1a3000004d61621a000004b6676ef00000476cedde00000387494017e00034726276800003275f765fe00031726276800002c71a871fe0002a73b9b600000297676ef0000027459313800002671bb92000002575f766000002375f765fe0001c73b9b6000001a72d86f7e0001971bb92000001673ccd5fe00015751d1a7e0001375f766000000e751d1a7e0000d71d95d800000b7cedddfe000077
set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000000 in
def check_nxxyyyx : Checked (transition false sxxyyy sxxyyyx) := ⟨trans_eq (by decide +kernel)⟩
theorem nxxyyyx : transition false sxxyyy sxxyyyx := check_nxxyyyx.valid
def sxxyyyxx : Pairs := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000000 in
def check_nxxyyyxx : Checked (transition false sxxyyyx sxxyyyxx) := ⟨trans_eq (by decide +kernel)⟩
theorem nxxyyyxx : transition false sxxyyyx sxxyyyxx := check_nxxyyyxx.valid
theorem closexxyyyxx : closed 0 sxxyyyxx := closed_nil _
def sxxyyyxy : Pairs := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000000 in
def check_nxxyyyxy : Checked (transition true sxxyyyx sxxyyyxy) := ⟨trans_eq (by decide +kernel)⟩
theorem nxxyyyxy : transition true sxxyyyx sxxyyyxy := check_nxxyyyxy.valid
theorem closexxyyyxy : closed 0 sxxyyyxy := closed_nil _
theorem closexxyyyx : closed 1 sxxyyyx := closed_node nxxyyyxx nxxyyyxy closexxyyyxx closexxyyyxy
def sxxyyyy : Pairs := load 21 27 76 0x144d8ff39083144d8ff39041144d8fea2621144d8fe5642133babfe242851f6d2fe2424533babfe242251f6d2fe2421533babfe241231f6d2fe241135327efe1a0835327efe1a041289b20013904144d8fe134c3144d8fe13144144d8fe13114144d8fe130925327efe0ac215327f000a483144d9000a26233babfe0a0a31f6d2fe0a0935327efe06c21144d900056423ce8afe05531144d8fe05452a64fe0002d216775800025067295200024865327f000244686e2b00024263eda60002416a64fe0001a045327efe015435c55dfe013850b1f9fe0134548084fe01325092df0001315144d90000d435327f0000ac21f6d2fe00a445327f0000a2433babfe00a145327f00006c233babfe00586f977cfe005717bc30fe005632a8ccfe005535327efe0054633babfe005265327efe005161f6d2fe004c61f6d2fe0049633babfe004665327efe004561f6d2fe00436289b2000037167757fe00307a64fdfe002d2da0a9fe0028733babfe002645327efe002541f6d2fe002471f6d2fe00234ba9d6fe00227289b200002170b1f9fe00187729520000147144d90000127920250000117144d8fe000c786e2afe000a733bac0000097480850000067c5bd100000573eda60000037
set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000000 in
def check_nxxyyyy : Checked (transition true sxxyyy sxxyyyy) := ⟨trans_eq (by decide +kernel)⟩
theorem nxxyyyy : transition true sxxyyy sxxyyyy := check_nxxyyyy.valid
def sxxyyyyx : Pairs := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000000 in
def check_nxxyyyyx : Checked (transition false sxxyyyy sxxyyyyx) := ⟨trans_eq (by decide +kernel)⟩
theorem nxxyyyyx : transition false sxxyyyy sxxyyyyx := check_nxxyyyyx.valid
theorem closexxyyyyx : closed 0 sxxyyyyx := closed_nil _
def sxxyyyyy : Pairs := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000000 in
def check_nxxyyyyy : Checked (transition true sxxyyyy sxxyyyyy) := ⟨trans_eq (by decide +kernel)⟩
theorem nxxyyyyy : transition true sxxyyyy sxxyyyyy := check_nxxyyyyy.valid
theorem closexxyyyyy : closed 0 sxxyyyyy := closed_nil _
theorem closexxyyyy : closed 1 sxxyyyy := closed_node nxxyyyyx nxxyyyyy closexxyyyyx closexxyyyyy
theorem closexxyyy : closed 2 sxxyyy := closed_node nxxyyyx nxxyyyy closexxyyyx closexxyyyy
theorem closexxyy : closed 3 sxxyy := closed_node nxxyyx nxxyyy closexxyyx closexxyyy
theorem closexxy : closed 4 sxxy := closed_node nxxyx nxxyy closexxyx closexxyy
theorem closexx : closed 5 sxx := closed_node nxxx nxxy closexxx closexxy
def sxyA : Pairs := load 22 23 1453 0x5d1ffec205028f01f6081834eefe85214150b7f4288a0077bfa142504c5e1d0a0a804398e8360c057d074160e031c1fa0ae20a4d5fd05620069f0e82a900296ff4152803665fa0a8701f63fd05238033d0e8289c1504c74142e09de5fa098704d2a1d04a3804e1fe8249c0922c74122e01d37fa08c700bd61d0453803bd8e8225c022b07410ce05b71fa085702e8ffd041b83c5ffe81b8808d04740b4601d01fa0593015e7fd02c0849580e813140b07874094a0f16ffa0495033d1fd0232802b9fe811540a3c074086a06ad7fa0381046fbf217848348af90ba2403a2c485c9201057e42e29063b312170c805c8090b624109dc485a920aec4242d2904f14f2168c8006e090b3240d6afc859520a910242c990582012163483a97f90b164057d04858720766c242b890113d1215a4816db890aca401b8c48563209474242ac9028a712155481be2f90aa6418403c854d200130242a5901b32f2151c810a9790a7240913fc8535202452242999097b3f214b48132d890a56407d8fc852720478c2428e902397f2146c8033d090a2e41504c4850f200ba7e4278904d651213a4823b77909ca418314484e3202ab02426c909d1112135483f22f909a641ae03c84cd201a9be4265904ef2f2131c80f368909724072e8484b520a7d1e425990656df212b48098d7909564134a8484a720310fe424e904baa12126c804e1f9092e40922c4848f213c17e423c904ed3f211d4825670908e6434d784846d2055efe4235900e9bf2119c800aef908ba40ba044845b2017ac2422b90077b12113c8129309087a407cec4843b2011582421b902db8f210bc81747f9083e40d70048278e05559e413a70604ef209cb8193f8904d9c0b63bc826ae1256024133701c4d1209738008e8904b5c0b07848256e0f16fe4127700e8ef208f3805d8890475c0cf47c8236e00ae7e41177028f012087b81f67f7dc4100fb403ee10418e5bdec50300a5c0f6151012c177b0a14028143d848a04e2a1ec22505c490f610a8074087b058413f203d8246046f7dec1131965a0ea522035bb0752890169dfba94282a5e1dd46c2125b7eea2c300c7077515c4034f83a8ac601a7c1d4553092e30ea2a3085bf07514982ec63ba8a2c07f761d44c603ed00ea253027a887512582e517ba88cc0b1ee1d44560086aeea21b00d51f750dc40c7083a85a40b8ffdd4264031920ea12a0083907508d05170c378106089ec1bc041077300d0a4a864060685194053883428aa1d3ffda143500f80ed05c3805ad8682d1c19cc7b4164e032c3da0b17045700d0572038310682b501094034158e023e41a0ab4040a90d0553820797682a5c007abb414ce05aa1da0a5700864ed051b8282ff68271c32c9c34134e060761a0997007d70d04b381870768255c0df83b4126e0a167da08e705fd20d046b809a0f6822dc0d1883410ee04681da05b302aaced027280c85868135408a3434096a0094a1a047510c4cebe04181d1905f010416427aee50400a5c177151056280bb8a200fb3f5dc49002b97aee2280347417709219847eb722103d4a85b144cb3d882d86c20c99bd6c2c5097da0b61590121585b0a94148d7ad852a1956e16c265003f1eb612a824a8f5b08d400a77ad82660fb3fd5e442049c40ae05182b36057024c2416c2ae84200e9815716404660eab8aa01722755c4d000ca7aac8a402814154a340e9670aa369035830551718114fbaa8b4c09a7a15459602be7eaa2b98404f75515980182baa8aac03b7a154536003700aa27300f81f55135800c2faa896c01c51d5447604b500aa13a02981f4c5e2002f73a62e901e2e01317280eed0e98b8c04f8674c5b201d1a7a62d50218be131698019bc098b340366904c59601619fa62c700ab8c1315c80911ae98ad40217b84c566003bcba62ad0077841315580314a098a9c057d904c53a02e7b3a629b009ade1314b8073bae98a3c03fc504c4f201061c2627500e8b1d3139807660e989b4038ae04c4d60079dfa62670086b01312e800efae9896c009c174c4ae005383a624f01188bd311e801495e988ec0228804c46e00a4602622f0004ffd310f804b500984f302340f4c275800e3826136c09984130976009cde9847b01cbaf3f020c1fc9f9f80822fc4bcf72821be49e7b8a889ee573dc51022fb01ee24810f5dcf71141829007b8490670c03d91081818c1dc8840787a0ec5132ec63e761b08576e03b0b14288d79d8564011a60ec2a504a0007614a866a073b09940cf2f9d84aa016f7cec2350bb6d0760a08294ef3b04cc038a79d8146022a7cec09304ed8e75a1086f018379108110f39b82820f8b7cdc0a308804e6e049811d6f36d0842d20c1ae842011e00d71640a94006b8aa04634835c4d0344181ac8a420d3bcd4a340395ce6a2e3012b5f35169823a641a8b2c359cfcd457301b7b06a2b3050dc0351558272039a8a6c13f240d44e6048d4e6a26b020da03512d83a3cb9a88ec102200d427404022e67a10844e2f3391483a65f97c88412d600bc14100e29e5e051808a9f2f024c076341768421adf3cb742105d5e05b8b202e6902dc55014d0b96e26804e5c0b645204ed8e57a1086a58f2b9148096181585ca12243cac2d50033a05615a8279c02b09d41a3341581660887a0a4a67096afe5252b834ef02928dc1a25814938e11d61ca49a702b55e524cb80dc4029259c00d279492ae0a85c0a49370400905247381347f29235c00ef814916e098bbca48770bb6d05139b001b57289b9801c33944dac099480a26b60c110e5133b0239f0282f1c125db94174e01b680a0b9700ccf0505b381132f282d5c1908814166e00445ca0ae70187fe5056b80414f282adc06ecc1414ee01d59ca09e70096d0504eb84083f2826dc099481412ee0263a0a08f704b4fe5027a8b348027d084124d013cc84068d7c9e5310ef1504f22909eda827128c3858b9389262853e09c341162a7e4e1390291902702cc2b550136a4200befc975210bc6fe4b32909d0801f9108075100f890601c07c7c26207b8e03e0a08881b01f028c0311c0f81260d7adc7b42103fcce3bca200086f1de490000438ef228031e40776820033ae3baa880f2d01dd38c079680ee9a60657e077421067b5e3b9a8822a301dca4804c540ee2c80214e07715403c6203b89a09fb171d9908256cf8eca620afbdc7645209a09e39a908195f81bd084220100dcc84068d7c6e53112de5037229014c581b4b142a66b8da54a2781c06d2950cdb1e3693282c5681b4954021cb8da46a1da31c6cd2306d3be366898059af1b2790409200d93a805923c6c9b40556de363590a2e301b14cc51deb8d894627d8606c49313ec2e361a082c5771b0b94185bf8d85aa0b9cc06c2b500502e3613a9044f01b09c8010640d816602605c6b521005c6033a908294181999481af5b8be8420036605e6420d0e402f2988c15a717914851deb8b894627d8605c49313ec2e2e1a09044f01709c8010640b816613a93c5b52100686e2bcb202f1c015e550063838af26808aadc5769201302e2ba9083ecff15d3cc031c80ae2e807d9fc566520d2a9e2b2e300e430159698148a00acb2c1815005656603ed002b2ab0526af1594d80c00f8ac9cc029a7c564d600d3e02b25b0052df1591d8255578aa7ca00f640553d508f1602a9da806f8f154dd40973f8a94e80fac40545e604a8ee2a2eb00d6d81516d800fc00a8aec038c80544f601942027a9082941713994812d4f898e82096a7c4c4b305c9201fa108083a00fb018792d007cc842f85003e53120bcfe1f22902f3780f128c431b38789261175a03c3411e87be1e13901f2c70f02cc38334076a420d65003a6080334e01d28403666f0e92200020787489017bafc3a4280b87e01d20c0837df0e8c2010a3007451003ad803a24801b7de1d11401ab1f0e88609329007431023f0fc3a1480073201d09404e23f0e84602d2ef87419019ccbc3a0a80123be1d04c0c7e800e81a00a4b80740b0020e803a038058b401bcb209d62f0de5501e2ff86f2683670c03769211ec9e1ba908bc6b00dd3cc1ebe786e2e814c4c03665219419017a9082a8cf0b994808d0405a5ca01d01c2d2d502340e1695a8074080b49d4057a0058966047a002c2f501923e12f0507ad2f09742852f4004b9141a5ffc25c4a1418a012e1504b27f097068394ef84b61415803c25a8a2450a012d250b889f0968a8182e804b43406cb802598a050b0012ca507fd300964a847aaf84b2340d8e7c258ca161f5e12c5508ed600962681621f84b0d40facc02585a06b28012c1d0ca6e0095c285b00784ad141732002564a1c629e12b150732800958681132f84ab1400d6c02554a012f0012a950105b009546805e6784a994228900254aa09ff1e12a4d041a0f0951a80689f84a8b40669c02543a1077a0129c507d6df094d281ac2004a654088c402531a0b3d7e129650fef60094aa82f10784a53418c2c02526a12fffe1292d03666f0948e80378804a3941e583c251aa0c1020128cd06b87f0945a809f6004a2b400103c2513a07b9201287500040f0943682f75f84a174170fc02507a1004401278507b090093a282d4ef849c940d7bc024e2a104b3e1270d0a509f09362830fe8049a9402d28024d2a0a25e01268d0088df09332854da80499540fd77c24c9a14a13e1263504e91009316841bef84987417804024b8a11237e125a5056d5f092ca8328d804963435a5bc24aca00581e12555032b20092a684d0d00494d4044b3c24a5a0428c01251d04a2c00927280e65f8493540c477c2499a06bae0124b500418f092568075b0049274070780248ea018f3e1246d00dbef0922e80d58f8490f42884fc2478a1257de123a5096e90091ca86348f848e342dae80246ca2ada3e123550dd910091a6821e3f848cd40117bc2465a24ca401231d00ff300917282c4a7848b541621402459a1825a0122b503f3f009156847e1f848a7418d780244ea08bcbe1226d0039900912e82711f8488f42eb500243ca110b80121d509b5df090e683ba6f8486d41d4d802435a0b4bbe1219d039c90090ba8036a78485b419ccbc242ba0123be1213d0b8c5f0907a82248f8483b431fa00241ba0292e0120bd0083a00903e86942f83ee0a15a67c1f5210c8f1e0f68301278007b21822f5003d88c0039001ec26039a1e0f60b03ed0007994820fb803ae0e0547fc1d6872c2efe0eb2387cd5007589c66c4803ac2e3f10001d587001abe0eaa389ee6f07549c3d13803aa2e1e4bfc1d4c711cade0ea53864daf07525cb0ea803a8ce30a93c1d45703e69e0ea1b81ab600712cc0f00f8378081fdac01a7080a19fe0d34404b4d00699202bdf7834c502d74fc1a6182f973e0d2c406603006952048d28034a5006ab7c1a5180ddaa00d26415aa700692a03da30034930324efc1a46810901e0d22c0054bf0690e020dff8347102cd7401a34819a0400d19409dc30068c601d5c7834590083e801a2a80276e00d14c097c0f0689a00240f8344b00b2c401a238114c400d0e41a048f0686a06558783433025107c1a1681142400d0ac0883700684e04a8380341d009943c1a0d80ddd800d05c0a026f0681e0288c802f80816c5bc177850655200bba28c48f005dc944dc5802ee2b1ac94016e432061de0b6c30f038005b5192345802da4c29a9fc16d161012e00b6630a1f8005b2983826802d92cc2c43c16c660d693e0b62b07d59005b0d83afd002bc868cd44015c440822fe0ae120758cf0570502091f82af8a0be17c157a517cf800abca8d47bf055e1c3e76f82aeca079b001575510e8000aba394bc6f055d082a3af82ae6a05cabc1572714af1e0ab8b88d0d0055b1c2893002ad4e0f9e80156970ebd3e0ab338a7d3f05598c6fb5002acae08f7fc1565312413e0ab1b86aaaf05571c044e782ab62273500155a701903e0aacb8267bf05559c0f36002aaae0b15fc1553701d27e0aa73832bc005535c065ef82a96e034500154771b941e09f848b392f04fa2410097827c9204548013e292d79c009f0c8788b004f624662f8027a921d6b0013d291ae1fe09e8c83e6cf04f3245ef8f82795247668013c991abd8009e3497e85f04f164147ff82787210348013b890b1c4009da4890eb004eca440477827632348b0013ac909d1a009d548828cf04ea646a8178274d20266c013a5909359e09d1c8923bf04e72413927827352207d401399920fe5e09cb48f4d7004e56433367827272157440138e91c1ede09c6c8029ef04e2e485c980270f2019cfc137890d314009ba487c3ef04dca485b28026e32304c80136c926ec2009b5494e8ef04da64b1247826cd203dd3c136590114a009b1c84d60004d7241b598026b524c443c1359919b39e09ab4828f6f04d56455388026a720a313c134e9161ee009a6c864f6f04d2e4515f80268f268607c133c912bd1e099d492055004ce65049780266d23e4abc1335917131e0999c82644f04cba43d6480265b2031a3c132b9088d200993c849af004c7a444cb80263b21d5440131b91040de098bc89368f04c3e4198b781f808535efc0f7850f916007ba287a04f03dc94a1b2001ee2a98f03c0f6430569e00772194cd6003b6186cf1781da8c7acbfc0ed2623f7000768b0e132f03b3185ec6f81d94c1b8b7c0ec9657812007633039f7003b159b613f81d8881a697c0ec3606e2fe076120589a003b0505606801d6841b7b3c0de43594d6006e2208fff003709028d7781b82812eb000db4215616006be28c5af0035e941967f81af2a51b5fc0d7872508c006bb28d67cf035d55d2b7001ae8e5af97c0d7423da8de06b9a8675a0035c9c52c2801ae2e061afc0d6c708a6c006b538321af035a5cea06f81acce1f873c0d6631c0b9e06b2b8f70cf03594c58dc781ac6e528bbc0d5c701981e06ad89fd27003569ccc47f81ab2e2bc6bc0d5673ecb3e06aab81f9800354dc9144781a9cebff8800d4d70a8d0006a5b939b400351dc30580019e8410f6000ce631097400672988ef7f0336c4dce88017c86db09fc0bc4406e2fe05e120589a002f050165f78176841666c00b7c508136005bd280554002de543bfb0016eca11453c0b75536488005ba1065b2f02dcd40ff40016cc6412f000b65308264005ad8885f1f02cec456068015e84163cc00ae63269e6005729ae3f4f02b71821020015b623d1c000ada618d0a0056cb1d007002b59883610015aacd07c3c0ad36046f3e05673152cd002b3584e9df81596c3712400ac763166e00563222068002b15049ed78158680292bc0abb113f41e055a9005560029ec459788014f1090c37c0a75225d0be053a40e8fdf029ca005e8f814e3000c8bc0a6c803f4de0535401ec50029a6067148014cd01657400a6581a6fc00531c001aef02972074d58014b503611000a5980df3e0052b4002c6002956067457814a701c34000a4e813ce9e0526c07101f0292e01ed480148f014df800a3c811c680051d40c85af028e60125e00146d027df400a3581b581e0519c070f30028ba02a3000145b0169dfc0a2b80c741e0513c0f663f0287a04e8478143b05351c00a1b8020740050bc0413700283e174ed7813e844985bc09e6319de1e04f299fa6ef0276c479b978138c831383c09c541161e004e1a004830026ec42bce00136a43f2a3c097b10af38004ba907512f0259cc33ae780fc86031ffc07c441266a003e120247ff01f050780a000f6843ba63c079b143b58003be280914001de9518a5f80ef2a07457c0776512bb3e03baa84ff2f01dd084b93000ee6a2e03c0076630be39e03b2986fb5f01d6c4af96f80e7625e06c00735209fe5e037a10cbb8f01b98c3a49780dca645a48006dc61ffe20036d8860f5001b698bbfc780db2c25ddfc06d66043100036ab059e3001b4d80016000d9cc25270006cd601a3de0365b090f1f01b1d81273000d8c81b357c06c541e2bfe0361a0fba9f01aec4881c800d6a4537d00067b11fc9fe033a90473f00199cc780a000be8400348005f0a0038e002f4516ea9001798c2bbe800bca600230005e4a003d4002f150045ff0178680796800bb6200578005d8a00046002ea50002300174a800c0800ba34004ec005c6a049cc002e320013b0017168366af80b8a800348005c3a1e2bfe02e1a1fdb70016ec400af000b71406a73c05b5200046002da5002def016aa80011780b53400117c05a6a0008be02d2d0013b00168e80011780b35401067c0599a0008be02cb500022f016568009d800b1d4006040058ba008bfe02c3d0f2d4f015f94363b780afaa4e86c0057c71ddda002bda88e100015ec45e11f80af4e48517c057970038e002bc508e7b0015dd434e9000aece3ab87c0575722072002ba9251fc0015cdc0011780ae54004ec00571a055b6002b7380fb50015b5c0011780ad941e4640056b700603e02b5500045f015a68bdd0780acee28f380056730008be02b3500045f015968009d800ac741f3fbc055e702e42002aeb80022f0157284e9c780ab6e00c07c055aa00045e02acd00ebf00155dc0180f80aad400b7bc0555a11d66002a7b80022f0153a80011800a974007a800547a00117e029e500022f014ea80011780a6d40008c0052da0004600295d0008c00149e800e3800a3d4005780051da002bc0028dd001c700145e80069000a1f446b1bc04fb12f0360027a9001c6f013d2800f4f809e5400348004f1a002bbe0276500022f013aa8009d8009d34515abc04e73002760027350013b001396800aef809b940008bc04daa00045e026b50013af0134e800c078099d4004ebc04cba001a3e0263d1537a00131d000e3780979400604004b9a000460025ad0013af012ce8001180095b40008c004aba003d400253d001c700127a800af00093b4005780049ba0038e0024bd000d1f011f2801298008f540117fc0479a0038e0023b5001ea0011d680068f808e740071c0046ea0011800236d001ea0011ae8022ff808cf4008c00045ea0038e0022ed001c700116e801298008af400347c044fa00045e021f5000d20010f680068f8086f40008c0042fa00e37e020fd0de74f00fd0827bbf807cc69a780003e5329c14001f058a6fd000f6c506f1b807a160452a003c8b0be1fe01e32163c9000f150d998c00789633080003c344f968e01e1587c75f00f06c86d3780776282eafc03b523638e001d858bed6700ea2d90c578074960df8a003a2b10e21e01d0d8c8df700e62d61c9f8072964d1c9c0392b4ef7e001c8d8f4a5800e32c9063800715672e07c0389b4e42f001c358f9a8000e16c24f938070761cdc80037e5106ba001bea87742f00ded470bc8006f621a467c037753b3e6001ba924851700dc2c8e1d0006d160c5e3c036731e05c001b259ea0b800d8accdc7f806c36202e800358b602a0001aa591d38000d4ac32397806a3690b71c034cb1caefe01a55babdd000d26c8c31b8068d664b6bc0345b142cf001a1d916f3800ce2d502b0006696443efc0332b13f1ce0198d82793f00cb2ca579f8065562858000329b37871001935a7423800c96c75b77806476642e40031cb087410018d591bf1700c66d32cd78062d69d54bc0315b51a1800189d90d27f00c3ac6c88f8061b62a843c030bb10f4c00183d8b003000bec505d5f805ea45a760002f0b23f30e01745829a1000b9cdfa977805c9624d52002e2b5034e00170d80d7af00b7981b23f805bac1c908002db628dd20016c586850000b5d989340005a9636220002d2b4ee21e0168d87224f00b3d9b194c00599635370002cab10b1400164d915acf00b1d039acc0058d6fdd73c02c5b5a0c700161d8dfa3f00ae2c6db400056963d950002b2b3710ee0158d8d7bc000ab2c0b3ff805556035b0002a9b09807e01535825e0000a96c6062b8054768874fc029cb09807e014d582f33f00a66c111c00052d68a24000295b56db0e0149d92b2d700a3ac8caab8051b60fb200028bb0870600143d800d1f009f2001298004f500117fc02798089cee013c5801c70009da000f50004eb0ee751c0274b001a3e0139c13e57f009cacf0bcc004e360071c0026e80011800136c09f218009b2c00f50004d70217b00026ab3eb6fe0134d8045ff0099e0bb460004cd63584000265b577a9e0131d8023000097a000e38004bb0aa313c025cb0038e0012dc09e6000096acb3d7f804b360094c002578542200012b5bfbd8000956cbc41f804a7600347c024f82d4c8e012759cce6800936d224938049762a63dc0247b00045e011f4000d20008f60598c40047964355fc023ab114d80011cd800d1f008de040ecf8046d6afed3c0235b4cf6f00119d800230008be052a0b8045d63d567c022db1f59300115d869baf0089ec038df8043f09556a0021eb187d00010ed861a1f0086ecbc1b38042f644ff40020fb029d5e00fd88553d0007d480cd70003e163c4cfc01e8b03a21e00f39815b3700792c1d783803c56855e2001e1b082f2000ec588da9f00752c6009f803a56484e2001d1b01fdd000e6584f6800072ac9f0ef8039360f733c01c7401ab5000e358a723800716cde0e78038761073fc01b8b08ce0e00da5a5a080006cacf07b38036360dd5dc01acb01607e00d55987f40006a6ca67bf8034d60b4a0001a5b06191000d1d8023ef00672d168df803356088dfc0199b04f60000cb5aa6d4000656c7c3eb80327609d7a0018eb17f37e00c6d8ace380062ec4cb0f8030f6020e80017f51623e000bc591c7c7005d2c240e0002e564f29e00171b30000000b6580a77f005aad1237f802d368a79fc0166b2b6afe00b2d98e9600058ec15948002b96029dfc015ab6b4b7e00acd80a77f0055ac0581f802ab632b2000153b09038000a75a6868000536c2259f8029760ca3c00147b07bfde009e5826a40004eac945800027361b01000136b0e65fe009ad8c477f004cec9f4ff8025d635d700012db020c7e0095d8d9ff70049ec0d5e80023d617b480011db0768ce008dd84cc880045ec2ad700021f610ae1c00f8b482750007a59a727f003caced353801e3639b0fc00ecb04d48000755a4afbf003a6d13ce0001cd696e90000e5b458d0e0071d8071bf0037d856ed4001b9662ff0000dab5b5d00006cda8543f0035aeada3f801ab6dd910000d3b4fe07e0067590f1ff00336c08bdf80197681ede000c7b018930005e588707f002eac1fe600017361f8e0000b6b2c4a7e005ad962140002cec4383f8015d6c12d0000adb1f9f800055da3f0ff0029ec0f1240013d6542c20009db1adbae004dd8550880025ec2363f8011f625353c007cb0092ae003d59480e8001e6c6b478000ed64223400075b2d7c5e0039d91e8a8001bac14527800db64e5dc0006bb22d62e0033d85e18f0017ac3c894000bb6030e40005bb24966e002bd820ba00013ec6af4f8007d646b97c003db278c3e001dda2a200000dec1a74f8005f606b33c001fb
set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000000 in
def check_nxyA : Checked (transition true ((sx).take 900) sxyA) := ⟨trans_eq (by decide +kernel)⟩
theorem nxyA : transition true ((sx).take 900) sxyA := check_nxyA.valid
def sxyB : Pairs := load 22 23 1420 0xe811f6081807407fb01840685ff4940e07999fa4907067b61d244381c907e9211c1bb4874904e08d03fa48170a2991d1a02861b70e8aa1014724744e0c115843a26860c65bfd1323031c57e8989808297f44c2c1acedfa1a8406698fd0ac1818428e8521415553f4288a00f33fa14250185ffd0a0a85f5a0e8360c1797ff4160e03473fa0ae20d619fd056200914fe82a901d87ff41528065a63a0a8703938fd0523829140e8289c0a63474142e0c2863a0987007811d04a381f3ffe8249c17a2074122e022023a08c70717bfd0453833f27e8225c1c3907410ce072c3fa085700edcfd041b821fc0e81b8800da8740b460dfb3fa059302253fd02c082e270e813140901ff4094a0ba33fa049500e79fd02328044f0e811540323474086a0bec3fa038103ecffd01790046efe806cc16fe7c85e1203b90242e8903b60f2172482291890b8a416ce8485c32064bc242d89060a81216a48161c790b4a4022e8485a32043c7e42cc90ab68f2165482dae890b264130484858d209183e42c59050a0f2161c8075f090ae2406bf448569201ccbe42b290251612158c82686890ab2400b3fc855520d6b9e42a9902b8df2153482258790a9640be784854720a509e429c9054c91214d480329f90a664016084852d2061da24295905284f2149c80dca890a3a40b53bc851b207c8a2428b903de112143c80fe40909e240d70fc84e9207983e427290041612138c818ba0909b241f7e8484d5205a31e4269901a9f12133481f6cf909964109f0484c72041c3e425c9043911212d4802fbf90966400cec484ad20007c24255901132f2129c838cdf9093a40b9904849b20b5dde424b90662c12123c80b33f908f241623bc8475203639e4239903fd81211b480a160908d640365c4846720b889e422e90915412116c815777908ae40e423c844f20a28c2421e903410f210ec829d189086e40f217c842f200bbfe420f90638b1209e381937f904e9c0bd7bc8272e00560241367046ecf209ab849600904cdc017efc825ce00f422412d70119812095b821f779049dc0b977c823ce001862411d701a4ff208db806fe89045dc069844821ee0011e2406f50bc6fefb88205e3807dc208147443da40a031c7dec98400841ef6281818e0f7b0a8803a043d850a04681dec24500e80ef6112811a087b08540e8103d82c206383dec113055160eb28301645075921820ef3bac88c18385dd6426055de0eb20b0d4d9f75681025827baaa8634ad41d5385208c5eea9a28ee357754c94747143aa62a2e3e21d4d43089550ea56102633f752910034f83a94480ecfc1d4a140a2360ea3610369ff751618014b83a8ae201a7c1d456300d3e0ea2a98255d0751518242a03a8a4c152cfdd451608215eea26301f68075129836f603a892c00d0fdd44660a3be0ea22b05798f7510d8581883a86e2014b7dd42d2009da0ea13202606f75095009ee03a8468144d01bc0830204a0de0208378e8692c1c11dd3b4950e0f1e01a4a470b062ed25138089d069285c0856434930e011cfda4947000e10d2493815b2f69245c23d67b4918e03115da48a70309a0d244b81cb3769219c3ccd03490ae063b9da483703b65ed13c3005177689d182a018344e4c168c9da27160455ced136300214f689a9809a13b44d2c1fe601a26661303b0d132b011b276898d86a76bb4298a062f1da14a5172630d0a4a862fa86851940a8443428aa154b7da143502cd7ed05c38394d0682d1c04657b4164e040b3da0b17100b80d0572096690682b5003f5bb4158e0d2b3da0ab4010890d0553804488682a5c0b2e3b414ce04ed61a0a5703723ed051b82afe768271c174cc34134e02c861a099704282ed04b381f43768255c0a167b4126e039ebda08e70411a0d046b81e0586822dc12c643410ee0cdf01a05b3020eded0272812a7f6813541bd6434096a03a2e1a047505ca10be041833ca75f0104147182ef20820f63d774c30d550ebb94100c7075dc5441dc642ee2880c97e17711404556ebb84906debf5b9108054efada50a02cd616d2451757beb691289ed385b485411abfad9a0616db7d6caa200b66eb64e205f0e75b26909ab902d9328476edd6c6a21dc17eb62b08853ff5b148c3b9f82d8a262779dd6c3610cd550b61629468085b0ac8057abad854a072c3d6c2950d1d9eb61328755d75b09544001c2d846a0fea416c13303ecfeaf22107eca757120c2987fab84c409363d5c1410098c0ae05187405f57024c00a582af28807c821579240228ceabc8a04b24055da080aef02aeaa20fa221574e307d110aba698707b055d0840d92faae6a20701fd5729200a4d0ab8b200ba3f55c550008b3aae268125d015664207a0a0ab2c303196f559518055202aca6206775d5652602f730ab28b03fe3055931800853aac94c1b1edd564960709e0ab233025fcf5591580b2c82ac8a412420156436029eb0aad220143bf55689010e9c2ab428088cc155563044660aaaa980df0f554f140f2ec2aa74a1faa9d55395176cb0aa9b281e5d8554d541a41faaa66a03051d54d63042e50aa6a984596755299034b1faa94a802badd54a3400f6f0aa3690287d05517180d823aa8b4c05d25d5459606a21eaa2b982232f55159805d1faa8aac0f68a1545360110b0aa27302f6f7551358046c7aa896c0108215447600bea0aa13a030cf04e5c200f864272d100960e13964804ce2e9cb1401ee774e586022fd8272b10191f3d3954808957e9ca9402f8504e546002934272990024121394a80dcace9ca4c00c2274e51a026d842728b0089021394380251ee9c9c40215d74e4d2024753a726500b2921393180446009c9640030e04e4aa012e47a725300669c1392680aa9be9c92c05c5f04e48e023a83a72390142021391a808ddd09c8cc0970784e45a01a893a722b017c19d391380a019e9c874049a904e43601dbdfa7217007b641390780733e09a7c383cd5f4d3d1c3db4fa69e4e1263c134f1706e7009a7638018704d3a9c267e7a69d2e0faa4134e67099f9e9a72b857a404d38dc1eef7a69b8e1402c134da70503409a6cb8500b04d359c00c38269aae15b17d34d370b5fbe9a673830a804d335c1aa87a6996e0aa54134c7704507e98bc4016a484c5d2027ee0262e5007f3dd3171805180e98b64020fcf4c5aa01a284262d300c39fd316680735a098b2c02cf0f4c58e0186c0262b900cb91d315a8098e0e98acc012b974c55a000c37a62ab00f2b81315380bd10098a7401beb74c5360234c4262970136e5d3147802a420989e400d8084c4ea00d43c26273008361d3136801f4be989ac0081004c4ce0083b82625d00b369d312d8002fd09895c01b9684c49e012ac7a623d00b1541311d8052e5e988dc00f9f04c45e00149fa621f0064241309e60040ce984eb00ba684c26d812347a612ec04c641308f60ff08e7e041823a583f0104181201ef2081a3ce0f74c3046fe07b94119b53f3dc54438fb01ee288196cfcf712413647e7b88a079e403dc24821af81ec884122a5cee442008fd07694281037f3b49144e69c1da44a3c0e3ced21513f3d07668186f2103b2a880912c1d93881ae020ec9a4251ffe764ca11dbb83b1a8864e4c1d8ac20888a0ec52307c78e7628986cb683b120c441301d86c217129cec2c525b3ee7615900af583b0a9401e801d852a207380ec265029880761310755d83b09544531b9d846a10b49cec14105c10e760998325b73b028c30cec1d81260d519ceb421013b2e6f2210b491737120c087839b84c4130edcdc14100167e6e05182b37f37024c017df9b6842029720d794403d3106bc9200b36f35e45036e381aed041be600d7551091b606ba7188960f35d34c10e379ae842603d80d73511bc85e6b9490580bf35c590053041ae2a8174280d71340337b06b321030ee7359618021cb9aca8c0a4dfcd653112b5d06b293032d3735945802c541ac98c1ac420d64a6072eee6b24b0939073591984fcfc1ac8ac090e60d64520e1cae6b21b07a8f8356910178301ab448364720d5a141300606a9e2830b60354e942a3c79aa72a2da77cd53650bc7a06a9aa81bdef354cd45f9881a9ac62ce1fcd4d5307cb3e6a5320e87073529500ccbf9a946805ef1cd45c608405e6a2d301106835165806a039a8ae6070f20d45660d33de6a2ab0402783514d81717f9a89cc0563a0d44d6011f5e6a25b0779083511d835d981a84e8007e00cf421047a1e6732104028f3394c4173c019c8a406b63cbe4420d96d05e241814c402f09881839f9782820c96dcbc0a30c33b05e0498a73cf2ed08408ac416f288062c20b792408c3a05bc8a0483102dda083e1a816eaa20108c0b74e319c31e5ba69856aa02dd0840b60796e6a245b93cb729205c33e5b8b2055e782dc5502f9b816e2681f253cb66421193fe5b298861fa02d91481aa3395e84226d81cae642039d40572988335382b91482c46c15a58a0db060ad2a50f3b6e5694a81634f2b49941b29f95a4aa148840ad235122080566918a8c572b344c480ef9595640ad7bcac9e4118fae564ea018d372b26d01917c158d64116bbcac5330f37605625188cacf2b124c0756815868208341cac2e50e4be05616a81e11f2b0ad40a1cb9584ea1a57fcac272084d7e5605980cfa72ad484635cc14ea42002060a4b87080b5e525a386ca70292c9c0d85394962e0ab020a4ac7007dae52553801088292a5c0e7b39494ce009e9ca4a570005be5251b82cc4029271c285e394934e0b629ca499701e48e524b380033729255c1fe2814926e0b66e0a48e7031c2e5246b8305f02922dc1fd0f9490ee0e9860a27c60e175e513d302d358289e58313a3944ecc047240a275605940e5139b0098c7289b981842f944dac00a41ca26b600067e5133b005898282f1c01cbf94174e04f0fca0b97019c40505b3803208282d5c18bb814166e0265bca0ae700be005056b80dda8282adc1e71f9414ee0501dca04f505fff04f32101e8472794c410adc13894605e7fc9c49308769e4e1a0805d482709c835be7936a420475bc9752119847e4b32904b4d01f120c20bd40f84c407e9007c1410fccae3bca20178071de4902b9880ef2280be93c7768203f58e3baa8807cc71dd38c03e638ee9a6449a7c7735105f4a03b94904014f1d99081198f8eca6204b31c7352105fff03732101e8471b94c4458cb8da58a064b606d2a5014e203694a8771281b49941bbe80da4aa01dffc6d2350682f0366918366981b344c124400d93c800461c6c9d4045550364da0077871b1ac81364f8d8a6605d7806c4a30ee560362498ba4581b0d0400ca80d84e40f88dc6b5210864d033a90830317199948348c78bcc840d9d005e53102ebc02e2518772b017124c5d22c0b86820065405c2720a36b02da9080573015e59007da00af2a80ac4fc579340590a02bb4903e23715d484228478ae9e60fb3fc566520d8c6e2b2e3005758159698311280acb2c098da05656605e3802b2ab088fb71594d80e0438ac9cc0ed840564d60039ae2b25b0098e01591d8168ab8aa7ca085ba0553d50296a02a9da839cef154dd41972f8a94e81b1c9c4f5210de03027329040daf131d041e83389896604fd7c3e6420b65801f2988506970f128c48f1f87892639f97c3c34100554e1e13900a4300ed4841fbcf874c1009c8803a5080788fe1d24402821f0e91201da40074850091e003a4180c2c801d184020d1f0e8a202e040074490061cfc3a228003ac01d10c08903f0e862042510074290051cfc3a1280a55be1d08c02b0c00e8320003c00741501d06003a0980aab3e1d03408e39f0e81602341007407003f3dc3796407e7c01bcaa0400d70de4d00fe3786ed240639c037521035c4e1ba798670c00d994827b1785ea421d32fc2e65202e4801697280375f0b4b5408fef85a56a0a707c2d275018e40164fa00a1b80b12cc1ec4004bc1409108025d0a0c9dbe12e4504ce7f0971280143f84b85410360025c1a06ccfe12d85021c20096a280fc6f84b49408708025a2a01fcc012d0d0a142009662850ba004b29418b6fc2592a02a2fe12c8d08b21f09632804c2f84b15408f7002589a0d768012c350d24ff0961681077004b07416dbfc2570a09f50012b4501addf09592804c2f84ac5400b8fc2561a023c7e12ac5005a0009552802d0004aa54028f7c2551a11580012a65005a000952a831a6f84a9340478fc2546a09de0012a2d0146ff0950e85379f84a71402697c2534a116d40129950032bf094c6829c2004a594016800252aa03f5801294d09681f0949a80a4f004a4b40a61002523a0962be128e5013d9f0946a8058f004a3340bf8802516a0442c0128ad02213f0944e803f7f84a1d414bf80250da0426fe1285d00fb7f0941e83348f849e1403730024e8a1311801272500f7ff0938a85aaef849c3409cf0024d8a14a83e126a502495f0934a863fc0049a34175ffc24cca03d37e126550304ff09326827cb00498d44a838024c5a0b77fe1261d011800092e2802c5f84969405780024b2a118c401258d015e00092b2802d000495540e337c24a9a080e7e12535039dbf09296819c20049474234680249ca0702be124d5100a3f0926681c91f8492d431e6fc2495a10d8801249d0343c00923a8673e00491b40fb400248ba0ef87e1243d05b320091e2849640048e94096afc2472a0259c01238d07489f091b2827ef0048d540297802469a088380123350be05f09196819de0048c740de200245ca06cb80122d5079f800916682527f848ad430d57c2455a05817e1229d0618df0913a82f3cf8489b4023100244ba0f97c01223d0a723f090f281183f848754073c802439a07a0c0121b50c8500090d686053f84867408067c242ea0bf4001216d01873f090ae800eb00484f4155700241ea08afbe120ed0389a00906e827b500482f411a07c240fa0fb4000fb8284d7f007d4840e80f83da0c11a0801ec8603a0400f62304681f07b09836f6003cca420c9fc1d707089a800eb438695ff07591c2686003ac4e2aa4001d61703577e0eac382d00007551c2b51f83aa4e05f4fc1d5171ee3000ea63864dff07529c4d8bf83a92e28dc001d4670e497e0ea2b81bf7f0750dc197580389660e49fc1bc040b58fe0d3840d7900069a2062180034c90027c001a62814727e0d30c0a8a2006962065d8f834a9012037c1a5280d97400d28c080d5f06932021e7003495033ae7c1a49805267e0d2341363400691602993f8348700038801a3882be03e0d1a4110cdf068ca058fd003463015417c1a2c80b91c00d15404619f068a60201200344d01328fc1a25811a5800d11c00d8ff0687209dac00343502267001a19827b2400d0b4086b1f0685605794f8342702f697c1a0e81a1bc00d06c12dd5f0682e03fac00340f01ff78017c0403ed000bcba00d0df05de147d9ff82ee8a0c707c177250fb4000bb8a98b3ff05b90ca3e3002db0c438e7c16d461b8efe0b69308c0a005b458ccd5f82d98c0af58016ca61be77e0b64b28dce005b198d4c8002d8ac74da7c16c3606a5000af21abc5ff057110485bf82b8485f350015c141657400abe28aa05f055e5414f0002af0e0a8d80157650207fe0abaa855ea0055d1ce0f5f82ae84070980157350a32be0ab93865760055c5c0e9bf82ad8e1d37fc15697029ebe0ab3387819f05595c121e002aca60ee58015637158cbe0aae38aae2005569c7475002ab2e02cb00155670207fe0aaab8969ff0554dc4e26f82a9ce046b80154d702b8be0aa5b8a49c00551dc314bf827e1206dd8013e8907377e09f248673e004f8a407a80027c3200cb8013d890ee00009ea482215f04f4a4247e0027a3200150013cc920de7e09e5484230004f264393c00278d200510013c5908c1fe09e1c851b8004ee240194f82769215387c13b291ae8c009d8c859a6004eb24606cf827532104efc13a6911ddbe09d2c870bc004e8e42ab9f82739222bd80139a90d44fe09ccc81991f04e5a421b3f8272b21f737c1393904f54009c7483dee004e364452b0027172054c001387906f40009bc483ba5f04dd2446aef826e5210ba7c1371906733e09b6490194004daa40356f826d32302a001366910eb3e09b2c821fbf04d8e429d3f826b92233080135a90fda0009acc80c16004d5a4030e0026ab20d127c135391d97be09a74841ea004d364331af8269721c3a001347907dc80099e48baa3f04cea460adf82673207350013369193980099ac8bc70004cce44b63f8265d240c680132d906837e0995c8a879f04c9e4500200263d22d427c131d9084b00098dc854c9f04c5e418e400261f211ad7c0fc043c2ffe07bc291270003dd14c29a001ee4a2607fc0f71509680007b218c941f03b90cb8a2f81db0c438e800ed4627ff800769306f07f03b4589b14001d98c0af57c0eca61317400764b2644df03b198e348f81d8acc219800ec44433d800761b04bce003b090a16ef81d8283546800eb4210193e06f2196d57f0371103d67f81b84850dc000dc14017e0006da1112fff035f144e2d001af4a3a16000d7950a083e06bc39424bf035d94733f001aeaa757efc0d74710e38006ba100ae80035cd4f7e1001ae4e69f17c0d7172657be06b63825f3f035a9ce670001ad2e0dd7800d66713314006b31a7b22003595c1265001aca6521afc0d63735460006ae38080c00356c57252f81ab4e2286800d597070c7e06ab3a0aac003555c5e2b001aa6eb2aa800d4e770c6be06a6b947fc00352dd3558f81a8ee01f7fc0cf42022b800673187ed0003394c9c800019b6215b6000be43610cc005e2204bce002f090a16ef817828a73d000bb4200affe05be289c5a002de941b47f816f2a99ecfc0b76506c04005baa95aa7f02dd08ba4a0016e6a02f0000b66346b7fe05b298c3f7f02d6c49c8000167623546800af4213314005731a0e1df02b94d0c210015b8c30fdfc0adb13661fe056d307c96002b658c623f815acc54cd7c0ad564293000569b0aa0a002b3989beff8159ac2c56800acb6074cbe0563b0827ff02b190f2d1f8158a847db000ac34010180055d88fe9c002ad487da00014f62224e7c0a7881b56fe053a90bfb80029d20a9240014e500f40fc0a71811083e0536410893f029aa071830014d3029bd7c0a66812d57e0532c00f7600298e0640a0014b905a36fc0a5a80efebe052cc055b9f0295a00bddf814ab01dd9000a538004ce001f05811c1000f42c044e800791620077c03c4b0771c001e158761f000f06c0e48380761600a13c03a8b01bc0001d2580713000e8ac3a27000743607197c0398b43d5d001ca5959d0800e4ac37d778072362a7900038cb019fa001c5580598800e26c4b30b8070d632081c0385b099bf001c1d84095000dc2c05587806d1629777c0364b11b5ae01b1580121f00d86c0711b806b16224c7c0354b02191e01a95815bf700d46c72930006996378fe0034ab2ab6ce01a4d83ee2800d1ac2cc480068b61a945c0343b0490fe019c59efd3f00cd2c6c00f80665614e3800331b1f762e01965882a6800caac5b33800653601a4e00326b11d93e0192d8188a800c8ec5c6338063962863e0031ab057ab0018cd8b90c800c5ac799f00062b652ba5c0313b14082e0187584b12000c36c1a9678061761739000307b0430ce017858194b000ba2c7705c005c960ed2a002e2b171bbe0170d81bc1000b62d1d8b3805a96297ffc02d2b0d94c00168d95fa3700b32ce0c178059561ed97c02c9b0fb680016358efa1000b16c34727805876003e5c02b8b1ddde0015a588115700acac21b1380563657ef0002acb11813e0155585f82000aa6c632ab8054d646fc8002a5b03a8e00151d8aa30f00a72c4cffc00535681b9200299b1db9de014b58014a000a56c5a8fc0052761cb4c0028eb00c6900146d81ac4000a2ec0f6e38050f6097d000278b597ce0013a58dee78009cac2e04f804e3639e43c026cb031ca00135588d418009a6c2db2f804cd64755000265b0df8000131d893a9800972c86de3804b563416c00259b62830e012b59f535f00956ce20ec004a76455ba0024eb13a92e0126d9aa2300092ec1b2000048f60ece00023cb162060011d5915f67008e6c180bc0046d61b8b000235b0ea7900119d8e38d0008bac15a780045b6038c1c022bb187c4e0113d815e080087ac3fc478043b61087bc021bb1182e0010bd800d7f0083ec01f6f803e1602137c01e8b0fdda000f258330300078ac3f11f803c3602213c01d8b06254000ea596e5a80074ac2197b803a3649151c01ccb0cdb3000e5598b38000726c0db3f8038d60c835c01c5b11d62000e1d80a610006e2c1ddd400369661499c01b2b0857a000d8da30ac0006b2c5edd000355691b21c01a9b17ef6000d358a9e4700696c2cfcf80347639261c019cb46ea4000cd593c56000666c74e2f8032d676239c0195b00117e00c9d8788270063ac459600031b630a93c018bb11f26000c3d8051bf005e2c6d0c4002e9608719c0172b04b46e00b8d9210f7005b2c7cfaf802d5628e6400169b262e4000b3584eb7000596c419d7802c7604315c015cb1f3ebe00ad5950be800566c5edd0002ad623027c0155b123c3e00a9d8974800053ac9da5b8029b63a21c0014bb0e2e0e00a3d8715e7004f2c5727b8027561387fc0139b06a6e0009b58d5f20004d6c3827c0026764897e0012eb1af5ae0096d898ae8004aec686b80024f627cd00011eb029f1e008ed84fd600046ec424878022f6117d9c010fb010770007c59dabe7003d2c05e68001e56361d0000f1b2188800076582b5f8003aacf0f30001d3663e51c00e6b231ece0072d87d0080038ec18018001b9657787c00dab589f6e006cda43a100035ae17fd4001ab679abfc00d3b334b70006758c456000336c3d4a38019763fd5fc00c7b139d3e005e58299a8002eac2bb3c00173616e84000b6b146500005ad800930002cec373438015d6d13ebc00adb14b9600055da1ff280029ec841280013d64b8dbc009db06fc2e004dd84c63f0025ec1af400011f6292980007cb2d3830003d580011f001e6ca3a1b800ed6439ffc0075b100f000039d8422df001bac43e73800db6172a5c006bb29dcb00033d83f15f0017ac1fa77800bb609c0c0005bb13fb20002bd8614d70013ec080578007d65bd3e0003db0de35e001dd901bc7000dec478af8005f6134f80001fb
set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000000 in
def check_nxyB : Checked (transition true ((sx).drop 900) sxyB) := ⟨trans_eq (by decide +kernel)⟩
theorem nxyB : transition true ((sx).drop 900) sxyB := check_nxyB.valid
def sxy : Pairs := mx sxyA sxyB
theorem nxy : transition true sx sxy := trans_split 900 nxyA nxyB
def sxyxA : Pairs := load 21 24 820 0x71c0fb0820038e07d8208249d83a490c05d33fd2446007480e9213032007f490580833c3a34081635ffd1543120c2fe89c2889d37f44d14190443a264a1ada21d1315130fe0e86a1850f17f42b080f6a3fa14880c7421d0a2401039fe850a048790741b08011803a0b0c11cf5fd057117ba10e82b18075f7f4154c007a7fa0a8c00117fd0526001c6fe828b000690741318007a7fa094c0038dfd0496004600e8233001297f41158003483a086c0d2341d03710684ffe81690023007409900094bfa04a8001a41d023400460090bc4000c07c85d20004ebe42e30000461216a800046090b4c0020d04859a00008c242cb000275f215c800046090ad40002304856600008c242ad0005be12155800022f90a5c000aefc851e000347e4279000275f213a80013af909cc037000484ba023b2be425b0181b3f212b80d5e809093c02140fc847a000783e423b0083481211b8045b40908bc0096f04843e0011802413cc003d3f209d60008bf904db000e37c825d800347e411ec09b940fb88304dca07dc2082ac8fbda410052a7dec9860159bef62820986407b0a88444b7bd851014ac01ec2480b75a0f6114088b9f7b0490bc0c7baca142d0c7dd648a0f8000eb2251ec6c07590a86e1003ab40c607181d554404d800ea9c453f160754d21055403aa6516f9b7dd4d448273c0ea5610d7bbf75291820a903a944cdece7dd46c20742a0ea2c535c33f75159016e4fba8a9472d901d452a1bf33eea26502a3ff7512a842b67ba88d40e6b01d42660bbffede04215967f692c302906034951814dcfda4a4c163660d251610bd006926304ae4fb4929805e77da492c1b223ed24660cc6a06922b0612a83490d819eabda278a2f9f00d13a509d97f689ca972a80344d94106bfda26aa3ad3ded133516491f685320441603429501db501a1468042b60d05c6086110682d3087f3034165894f1fda0ae61a98ded056605fcdf682ab008eefb414d810d4fda09cc1548ded04d608ea6f6825b03cf983411d8087101a04e818ab00be0420010ff5de418d16d02ee9885d587d772820d6940bb8a30cbbc05dc4996fbdfadc88406a77d6d28807c3beb6924205bc05b48a06437fad9a083afffd6caa22ba33eb64e314383f5b26986f2bfad8d44aecb016c524087840b616401541f5b0aa08bc9fad84d029477d5e44224e080ae24214ceff5709883eb7fab8148051d7d579461b97feabc93002b4055da08536f02ae9c81bb67d5716610ea3eab3210400305596281b3302aca9419d3fd5652a1386e0ab26505c13f5592a8001282ac8d41caf7d55a46002dc0aad130162a0555590383102aa79056dafd553a867623eaa9b42562a05535905b4302a94cc2af5c1545ca1b521eaa2d506d18f5515a88c3782a89d45ec77d3970e11c2809cb4715fc9f4e5938bea10272c5c15adbd3958e286ce09caa70855304e54b80be67a7299c2c5bbd394ae1461209ca370c87af4e4e38aa9e827269c09c8413932e3c96809c967019e004e4ab8e7e07a724dc60fe7d391ce43c8409c8d70892cf4e45b85c267a721dc40a38134f8c1c353e9a7a6324b004d3cb00d570269d98647cfd34eac09807e9a7361d21804d3731c718fa69b585d6d7d34d6c35f0c09a676138ef04c5e384cbd8262e9c1673c13172e0f771e98b67140a2f4c5ab81d110262cdc244afd315ce0a5f7e98ad7128f2f4c55b873e982629dc0b9bfd313ce0590be989d708d74f4c4db803e482625dc56fac1311ee2710c0984f506757f3f021083e1f9ef20cc13b7cf74c42d233e7b94132cef03dc518cb9779ee24c839000f6442136280772210b0b003b4a2018d501da49086cb3ced228160140766820539c03b2a88b8e201d938c560b80ec9a61bcb007635114431f3b1490761bf9d8908074c3cec2c8065ac076154059e103b09a153e601d84c41947fcec0a41cba806f2210d5ec037121118c3f9b84c4571900dc0a416b0fe6bca30ba2b035e49959a501aed0405f200d74e40d14806b8b31b7e50359908812081acb1466b13cd654a33589e6b2950f45a035932869e479ac9544e93c0d646a5aefe06ad230ab5d035689b5759f9aa7914a0280d53a84885006a9b434363f353591faddf9a94cc65ac40d45ca39b9be6a2d514cce03515a831ea79a89d43b487cce64242c87e5f2210ec37f2f121153e601784c41947fcbc0a40627805bca30be8f02de4985cccf96ed049c1b00b74e409be7e5b8b30902402d990831b4795cc8450c6c0ad2c8098e7e569540ee03f2b49a18b54f959a48934900ac9e6075880562520cd33f2b0ba0246af9497184072c0a4b4c07a9de525960604e0292b300a7af949558279d3ca4a6c190b5e524e609f7d02926b0194081492d816a2bca48ec497fde513e5121250289ea8047c7944ed450d43ca26ea057420505e607094f282eb045c3f9416d8315340a0aec0acba0504f6187a002799086270793894817e4807e442048ffe3e2421d11ff1f09880a59f8f81488c53007794616f0403bc931772a01dda0970d4f8ee9c88977fc7716620d8fe3b3210718601b9908bbfc78da5900862006d2a83929c0369341c2e401b349130e6f8d93cc1b357c6c4a42234c03617405e990179908366af8b89481b1dc0579662428c02b2e50eae201596a807da78acad405c83c564ea1b77402a9f41419ff1517a81938787d8148dbcfc3e6422c79201e2520e489f0e983812533874a1c1cd3e03a48e25b3b01d2270ec1f80e90b804e7807461c0fb8603a28e0125101d127037c880e88b8842fb87431c07c7603a14e01148e1d09703833f0e8338426d407415c4a18dc3a06e106b9e1bcb303647f0b4ba08529784bc240c8ac025d1244eefe12e491e55180971482877b84b86453c44025b120f465012d492562670969489ca9004b46400681c259922af8de12ca91e55970964c8513d804b1a4608540258b2080be012c3911c0cf095c490535804ad240288fc2565260f78012b191fbea00956483676f84aaa450747c255323af60e12a69229d9f0952c88990804a8e48c8adc253922d0ed0129a91f363f094cc84baa804a5a481a87c252b225f39e1293913846809474928c4804a3643282c0251721e235e1287918e397093c486f047849d2413467c24e520ea2be1271919e3980936485f6a4049aa41f2f2024d322343be126690ce4570932c890aff8498e429c00024b9217391e125a9008c90092cc87c9f38495a428a28024ab2072f7012539282880092748db24f84936403389c249721ef1e012479010767091e48349d0048ea42091a0247321e5a70123692f0827091ac8260d0048ce421ae20245d206c900122d921bbb00915c80d9cb8489e43c085c243d2336860121d9038ac7090dc8167c40485e4763d9c241f200347e105f63b118007dc221c65383da141ce7e01ec8a2b3cf00f625020da707b0a8ef36c03ae180bc9001d68caff59e0eb26004f700758b1d75b403ab1806eb001d54c8975fe0ea96425ee80753326ccb783a95978eaa01d46c20384e0de0317d9e7069c39fb5e8034d1c5a2cc01a64e16a8a00d3173a12ff069638915af834a9c7274801a52e214f1e0d26749aa100692ba01b438348dc0f451c1a38e2f651e0d1a702255f068cb8a29ff83459c6841801a2ae41c90e0d1371c7fb0068738db33b83435c49fb001a16e17f2d00d07729975805f01ab436782ef10a479fc177482ce7a00bb9485d14005b91264c6c02db145aac5c16d4a7ddc300b69543087f05b3292741402d95408294016c6a11c8800af221b84ef05711922a9782b84c432420157c841c9800abd43a6ac7055e3097a8382aed090a3a01574d4e9c0e0aba110aa30055cb02de0782ad98ca3d00156ac1add9e0ab36009dc00559924eb7b82ab98fbd960155ac0eae5e0aab61baddf0553b1610a3827e20ac8b1c13e900f6ec009f281116d704f8c08515f827b20e1b6a013d507576e009e980a499804f34279c1b827960d3110013c70688a4009dc80e612f04ed40f37780276608f87e013ad049358009d582cf46f04e9c0dceff8273a01e00dc139b095c18e09cb81c6b6804e3c131f90026f2039d4a01375091f36e09b9803cbaf04db43b924c026d605da6fc136701af1d009ae82916b004d6c205a5b826ae0bcf41c134f09e226e099e85fd4d704cec43fef40266e07fe4bc132f0713390098f8197b2f03f01c47ccb81ef10ef31400f74869f06007b9485b5ff03d911bfd7f81dc883cb65c0ed8a8b63b0076a507c4c803b4a93a45001d994a3ef9c0ecaa29051e076352164c003b118a262001d84d8ff9600eb427cf50e06f22221dd0037118b490401b84c6aa9c00db42875e4e06be4495110035ea2685ef81af18178afc0d76893504006ba64aa687035d0a25d9801ae586f353c0d6cc56cda006b568b9f3f0359b013a9001acc840369c0d5cc1030ee06ad60459c80355b273d5401a9d8af74000cf42684e70067322d078802f91062f7001788c02e67c0bc2739c6e005da11e3c4702df2216158016f513873bc0b7682c56b005ba12a89c802d991abbdc015e84d8ef000ae644914ce056e5794a8f02b6a9f7b0c015ad41402000acea09a6ce056331bb460029e3896204014e9c0727e00a72e46f1fe053677ab467029ab910a44014cdce253e00a5ce1f864e052d7023e880295b8c59740149dc2aaa1c0a3ce212010051d7166fe0028db8646b40145dc68ae9c0a1ef67d0ee04fa12fdedf0279929e3038138cc62fc4007e4468b8fe03e2305cf7701f098bd5cc00f686dd43a0077c848503e03bd425173701dda007ddc00ee849ddba00766464950e037a12d7a2701b99022d7780db94e2e46006daae2461e036b513992801b3a8507a800d8cd7a1d2005f4229a51e02f892033e8017a4858a1c00bcc805eddc05e52256d6e02f1918fbe701764860f3c00baa4c50dc005d321ca8b002e690a4e580172c8ccceb80b8e4fe420005c6641a69002dc9110fcf016d482527f80b6641ca59c05ad250733e02d5915c9e80169c87935b80b3a42c437c059b22445b002cb90d30670163c970fff80afd20f19e0057ccb292fe02bd6141357015e490c80780aed84193600575260d2f002b9905b3ff015bb0b19af80ada438d65c056b24093be02b3910e0180157b07008c00aba47597bc055b2486ffe02ab92cb7900153c80e61c00a7a43b5860053b208fc70029b92151b8014bc8739a380a3e4056ffc04f921e4cc0027a9070e17013cc81f35f809da416fd0004eb2232a4002739031f7001374805150009b647e781c04d721c1a70026790b31ef012f482132000976417bc1c04b72034c6e025790b67980127c81b9a8008fa4174bfc047b203cc7e023b90d6c17011bc84cb04008be404173c043f264269e01fa1039ae800f992bca30007c29132dfc03d145c9c5e01e4a0ef9a000f198625b00078a949253c03c348ef6a001d8a154b1f00ea55d0b878074a87eaa4003a340354fe01cca1877df00e5511cce00072690b9c40038d4cdae2001c5a38f35000e1d21063c006fd139597c037145f7fe001b4a28ac8000d951920e0006c685a05800359535480001aaa360b2000d4d0885778069a8dd733c034b4c033be01a3a16acef00ce519ef880066a9933afc03334067b800196a4f2f7f00cad3054000064e8498b00031d401ab80018da2b56df00c5d2935978061e8b8384002f147deb9e0174abb0bef00b95154e1f805c68b02e4002dea7cac20016ca2e806000b55024207805a6a68f08002cd451b85e0165a63e04000b1d2c0eb780572a5acd8002b5453a7200159aa1d62000ab502bc1f8055681dccfc02a758d559e014ea1cc9b000a6d2701178052e9bb72bc028f42a771e013e72056e8009eb9fde00004f2863869c0276e52829e013aa037020009cd1076c4004dddaa4c3c026d483b7a00135a340de00099d09fc8b804bdd3b543c025d443cfde012da7e777f0095d34b6800049e80592fc023ee41335e011ea128ea0008ed084b4f8046e818b5bc022f54f7ce0010fa2c7be0007c51e650f803d28e1e70001e541001a000f1a3fa88000765297daf803aa93248bc01d3479f6be00e6a3dd8d00072d0b1e700038e89a55fc01b94171d7e00daa08392f006cd1edba00035a831670001ab4102bbe00d3a4e589f0067518ef50003368c0a040019744a2d1e00c7a15787f005e52225df802ea8d98f3c017342b490000b6a002da0005ad1d2437802ce81ee480015d4344f0000ada65a1800055d161ba00029e8e2a000013d45b47a0009da17e900004dd02eb080025e982f27c011f402d100007ca0dee1f003d5150d10001e688af38000ed43996200075a353a900039d1873c0001ba988d63c00db4673440006ba6183ff0033d1ea2d00017a925bd3c00bb4f8671e005ba37dfff002bd57c3b80013e856f57c007d45e5e60003da36b060001dd105267800de92463fc005f4119b3e001fa
set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000000 in
def check_nxyxA : Checked (transition false ((sxy).take 862) sxyxA) := ⟨trans_eq (by decide +kernel)⟩
theorem nxyxA : transition false ((sxy).take 862) sxyxA := check_nxyxA.valid
def sxyxB : Pairs := load 25 23 867 0x6600ff60821005c41d24285035291d2424509691fd2422503c451d24215000ed1d241230376e1d2411314d0bfd1a0830cdf9fd1a0410c7e11d15442113abfd1390401244fd134c3185f51d13144133cd1d1312410975fd131140900efd13092130d2fd0d4420e0effd0ac21086d31d0a483049bdfd0a262115131d0a0a3112ab1d0a093011c71d06c211df66fd0564210838fd055311ca1efd054520dd761d02d2113769fd020b313c40f2082f500e830f690830744def690410ae1e0f64c4219b2b0f628211768a0eb21440f4fd0eb21240756eeeb21140985deeb20920364a0ead042091970eaaa2112df20ea9c83585480ea9a628ee64eea98a321c2b0ea9893361bdeea6a2111808eea524205c2d0ea51310343eeea5052115fe0ea2b210546bed242c50cb500d242a502dfd0d242950cea60d2426502d66ed24255034e10d2423516184ed241330ba64ed139440943bed13924173830d139141ef0aed134e3017f2ed134d301dd80d13164142b6ed131540b2deed131341e7f8ed0a4a313fa5ed0a493243a90d0a2720a3ce0d0a0b332be60d056520862b0bbc8421af250bba62105fc2eb690a3105adeb6909314065eb6682139cc20b64e421ef190b64d310647b0b64c5206009eb6292112440eae2421091b00abc85214e1feaba72107e830ab21640afcaeab215406989eab2134098b20aad242056060aad13101c290aad05208e4aeaaab211e9db0aa9ca31c454eaa9c931d717eaa9a7224c640aa98b31a0680aa6b210ff1beaa52522120409c85c61a86ae9c85a60fbd509c85960ee8809c85661caa7e9c85560d76d09c85361033709c84e625b34e9c84d600d1be9c84b60045f09c84760799c09c827408409e9a72c51825c09a72a5054bbe9a729509aea09a7265054bbe9a725507473e9a7235189f209a69e409d07e9a69d404fe1e9a69b4332d5e9a62e52a51009a62d50328a09a62b502013e9a62750bfc707bc8420c89fe7ba6210514007690a30f72b07690930c3ece76682144adfe764e421ef18e764d3111298e764c5216607e7629211a82c07624210f9e8e6e2421040a4e6bc8520370fe6ba7212c24ee6b21642047706b215415f6306b21341c37c06ad2420fb4006ad131148d906ad05205bae06a9ca30f027e6a9c930300206a9a722a5b1e6a98b322a6a06a6b211db81e6a52521a82c05e24210dfdd05bc8520214e05ba72103ca4e5690b30597f05669210f89fe564e520e9e4e5242e50235be5242d50d9a4e5242b50b0fbe5242750754ce513964120c605139540bced05139342194305134f30277205131741322de3e24211a0e3e3bc8520e47403ba72104b2803690b31d5bb03669211a6be0364e520c073e2b21740c07402a9cb30a9cbe1f61040ee3801f6082124ebe1d248605d3401d244600e8fe1d24260c80201d2416319b201d1a042e7e801d154328fda01d1385245b601d13454395de1d13250153e01d13154d617e1d0d432bd25e1d0ac207c03e1d0a4424eade1d0a241a6fde1d0a144398401d06c21357be1d05861fea5e1d057140e71e1d05630db9201d05530e01201d0546247d1e1d0526111c201d05160050c01d04c61539401d04a604b93e1d04961443001d04661acdbe1d04561879c01d04362c67fe1d03710a04001d02d23a82c01d02640a1ea01d025414d63e1d0234229ebe1217881da59e12174803163e121728078f3e12171805a53e1216c8223fe01216a82b29201216980f4c001216681f0bbe12165810e100121638205cc01215c801bc9e1215a81011801215981f48801215680a952012155813455e121538215cde1214e804c43e1214d825597e1214b807522012147809af001213c81702e01213a8194e7e12139801f9401213683e5a2012135820fa3e121338009d3e1212e81812c01212d8188cbe1212b82288fe1212782d1cfe1211e829d8be1211d844cd801211b81768be1211781d9b001210f82c71801209e622195e1209d607d4fe1209b61374001209760c093e1208f63ecffe0fb8833ed0000fb8411474400f69040638fe0f64c333dbfe0f628209d97e0f615105c07e0f6144064efe0f61240625000f611413f2000f60923277600eb2850b22800eb24520ef3e0eb2253070be0eb2156a6cfe0ead0325827e0eaaa2695a800ea9c482317e0ea9a4771abe0ea9945c7c400ea6a22255400ea561527c800ea5231e2d000ea5132c2ebe0ea36164bdfe0ea2c5069f000ea2b23767400ea2a56709800ea2951096be0ea2651f68000ea2552ff37e0ea23514a97e0ea1337a0ac00de0421b7ca00d2586104efe0d254636b3800d252627199e0d25160856400d24c60239fe0d24a60038400d249623d67e0d24660622be0d24560e59be0d24360ed97e0d13c5028bbe0d13a52a01800d139511573e0d1365010a7e0d13553fcc000d13356a76be0d0a640c5e3e0d0a546380400d0a340f163e0d05c61f7d400d05a61e31fe0d0596518a000d05730c9e400d0566144c800d05560ba8fe0d053629973e0d04e64a16800d04d60eaafe0d04b61b6a7e0d047612e6be0d02742beafe0be0421471800bbc8341ec7e0bba624b96be0bb9413350400bb8a307d9fe0bb8939d07fe0b722112b9c00b6944059ac00b69245d5efe0b691411abfe0b66822db6fe0b655102d9be0b64e32f873e0b64d38eddbe0b6351429ffe0b62921a21c00b61640390000b615401c8be0b61342f1bfe0af2213f653e0ae2422987fe0ae13114d4000ae052192cfe0abca30f90400abc932592000abb411f44400aba720466400ab8b324ba000ab321235f000ab2c522887e0ab2a53dedbe0ab2950e8e600ab26500853e0ab2551c27800ab2350a7ac00aad230a1dfe0aad131119800aaab206f87e0aa9e40f2ec00aa9d45db2c00aa9b4060a3e0aa6b222cb3e0aa5332f00000aa2e51ed1fe0aa2d531413e0aa2b5051ec00aa2750355e009cb872a67a009cb47056ade09cb271a6da009cb174e996009cac7335dde09caa74ab75e09ca9711a9de09ca6723df1e09ca57190a0009ca37350c9e09c9c7159fa009c9a735d85e09c99711180009c96701870009c9570cd38009c93723a83e09c8e728404009c8d74b83c009c8b728067e09c8771ccf8009a7c61e6afe09a7a63db4fe09a7961b9c0009a76600c38009a7561f548009a7361eef7e09a6e628058009a6d628058009a6b62d7efe09a6762602fe098bc7085b00098ba7644a00098b973c237e098b672d98fe098b571204fe098b372ddd80098ae73db8fe098ad70d197e098ab75b3080098a772a73000989e71722000989d72e047e0989b719118009897735bdfe0988f71f58800984f54e1fbe07e04218120007bc833479c007ba624dc9fe07b9411677be07b8a30fdefe07b89355358007b2210c3bfe0772210eb15e076944081bfe0769244e69c00769144fcf400766823790800765510912c00764e335c0400764d38eddc0076351111140076292365b40076242026e3e07616407af800761540d96c00761340a62000761311cb83e07605232940006f2215a48be06e24208783e06e1311f70fe06e0521a3da006bca30f4c4006bc9336e38006bb41246d8006ba7229c9fe06b8b304762006b3214416be06b2c52f420006b2a556ab6006b29509fc7e06b26535884006b25549c83e06b2353d47c006ad2317830006ad134c018006a9e4185b0006a9d45b4efe06a9b45f988006a6b21f2cfe06a5331a357e06a2e52a5c7e06a2d514fd0006a2b510cc8006a2751eaa3e06732147d27e05f221365b4005e2420a620005e1311cb83e05e0521a65a005bca30c584005bc9324188005bb4102118005ba72004a8005b8b34173fe05b3213c4d1e05732122dbe005696414934005695410eb7e05693448820005669215af7e0564f318ca800562520706be0561740490200525c635bbbe0525a62e08e00525961cade005256605bcbe0525560887de0525364af2e00524e6639d3e0524d600b03e0524b626d0000524761d30c00513e5385d7e0513d5313a3e0513b505a0fe0513751494400505e61429be0505d609a4c00505b605543e05057603ab3e0504f6228f0004f32143902004e2524e840003f2212cf78003e2421d3c4003e131440d8003e0524af0fe03bca30c03be03bc931195fe03bb4103b04003ba7204c54003b8b35dd8fe03b32149ba8003732138bcfe0369641e1efe036954017360036934213a7e0366920f76800364f315e8fe036252162bbe03617438ed9e02f32115e8fe02e2522400e002bcb39eda1e02b2e54ba46002b2d583e98002b2b54f26fe02b2753be03e02a9f41f588002a2f50710e001f605995b0001f32130889e01e2521b30a001d3071e5c9001d2873c215e01d2471e9d9e01d22707d8d001d21730d54e01d18701cc6e01d1472adec001d12715c13e01d117674e9001d0c721c79e01d0a70baaf001d0971a5e7e01d0674f7ffe01d057557da001d0373bbb1e01bcb31b64800169742b3660012f09413e9e012e89318bc0012e49563c1e012e29449f80012e1946de8e012d8915114e012d49c44340012d29354b0e012d197b8560012cc90f1690012ca91ef7a0012c994eaebe012c69696f4e012c5921db30012c392dcdb0012b894916be012b491c8cc0012b2984144e012b1932b560012ac907341e012aa939251e012a990991c0012a69617be0012a59036d40012a3911f08e0129c920a30e0129a95cbde0012999028fbe012969a3bee001295961d2fe0129392f483e0128e953693e0128d91261300128b9216970012879368d2001278943ce700127491ad22001272917a7e0012719643afe0126c922c7b00126a9011780012699413d3e012669315ed001265918aeee0126391814c00125c9215dbe0125a900391e0125992f336e01256917789e0125591fad2e0125391b8a100124e916593e0124d909a1de0124b94d0b900124792fac4e0123c9582dfe0123a9091b30012399426370012369023ece0123592c1ce00123392ad74e0122e9341c600122d92d13a00122b91cb52e0122793a9e700121e916bd9e0121d9114a400121b906bb300121793b8e1e0120f91f67fe00fb84120db000f6850a90ae00f645095bce00f625038e9000f6153a942000eb860bc57e00eb462f301e00eb261b909e00eb16115a1e00eac6178dfe00eaa603ee7e00ea9640c32000ea6617a22000ea5617767e00ea36317eb000de031dca4000d3870f2c5e00d347153f8e00d3272f41ce00d3170d9dee00d2c70913e000d2a733c41e00d2973edbb000d26706b43e00d2571a518e00d2371a11f000d1c745644000d1a7397fc000d1970bd56000d16706a01e00d15722e1be00d13709142e00d0e734493e00d0d733924e00d0b7297ce000d077137d4e00be0303836e00bbc413a10000bba41efe7000bb9427420000b72204d5b000b6c504c83000b6a568ba3e00b6950ba0c000b6650ca23000b6551d42b000b6350bc70000af220099e000ae2303531e00ae1300fd4e00abe403ecfe00abd41e1e5e00abc60ac9ae00abb426fd7000aba617151000aba133715000ab9617f38000ab6603ed0000ab5618574e00ab3603ecfe00ab320f09ee00aae623106e00aad6083f7e00aab6025a5000aa7646a640009f8816ce00009f48145dbe009f2819813e009f182c5cfe009ec81b1c50009ea80257d0009e98279410009e68355d90009e58566b9e009e381da98e009dc80f9f60009da8237870009d9825784e009d680bc6fe009d58049b30009d381110de009ce80b008e009cd809526e009cb8156760009c7834c5ce009bc82ae4ee009ba8036ade009b9825199e009b68464b4e009b5833d0d0009b3805cb50009ae81f7ca0009ad8218b50009ab82ca420009a786422900099e820acb00099d8353c9e0099b832b7c00099785b17fe0098f81e015e007e0321436e007bc437e4de007ba47182a0007b94154d5e007b22030f000077220f468e0076c5106dee0076a5502a200076950557e00076650893ee0076551a694e00763503d18e0076230be2700076130b965e0075a10ca4fe006f2215a77e006e2319947e006e13029a5e006da15659a0006be415190e006bd4117c60006bc641134e006bb41fc4a0006ba6070f50006ba102e6fe006b964b08e0006b6620fd20006b565ca4be006b360c708e006b3269f84e006ae6178830006ad63ecd50006ab62a186e006a7603c32e0067a10ad28000673211f4a0005f2203d18e005e230be270005e13130ece005da11ff1e0005be40d3f0e005bd40ce270005bb4029a5e005ba102e1e0005b320b965e0057a10343700057321d6ace0056e543b8c00056d5379d200056b531606e0056750d40f00056332d3c7e0053c724332e0053a71db2ee00539729f68e005367358eb00053574343c00053371bbaee0052e756e9100052d75744f00052b751262e0052772fa3ce0051e704cf4e0051d70f980e0051b705ff70005177398ae00050f7166900004fa107d9fe004f32264660004e3313a0fe003f221cb0c0003e230522c0003e1306bd6e003da13442ee003be403ecfe003bd4287bf0003bb4032bf0003ba1133f70003b32032bf00037a10bc6fe0037322173c00036e532c56e0036d52574ee0036b526ea400036751d1e6e00363306bd6e002fa12c8d2e002f89011f90002f49044e90002f322a095e002f291828a0002f1904684e002ec921d8f0002ea92cdff0002e990e0f7e002e6927844e002e5939e550002e391d1e6e002e331c1cf0002dc900a330002da9039e8e002d9910dcbe002d690bab3e002d59182efe002d39170050002ce920c35e002cd92474fe002cb92d91b0002c790fb400002bf43b0abe002be601f67e002bd60f5f40002bc930903e002bb625c1b0002ba92b6d20002b9909d080002b762e19e0002b69101590002b590e4eee002b395be700002af60a995e002ae932082e002ad92c5d6e002ab914213e002a794ec31e0029e90fe33e0029d9141b700029b90693de00297948b8a00028f91f6abe0027c92598f00027a93aadde002799124b900027691e31c000275904eace00273904f0100026e9424ec00026d94142ee0026b910f2be0026791acb8e0025e91e86f00025d94de8600025b902eb6000257935c2ee0024f916b5a00023e907a35e0023d927d46e0023b91f217e0023792725c00022f905d5d00021f905c920001fa1026afe001f3206b590001e33381cce001bf40a8b5e0016f5528b900013e70dcaae0013d71a43fe0013b70b89c000137731416e0012f70e46ee0011f7
set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000000 in
def check_nxyxB : Checked (transition false ((sxy).drop 862) sxyxB) := ⟨trans_eq (by decide +kernel)⟩
theorem nxyxB : transition false ((sxy).drop 862) sxyxB := check_nxyxB.valid
def sxyx : Pairs := mx sxyxA sxyxB
theorem nxyx : transition false sxy sxyx := trans_split 862 nxyxA nxyxB
def sxyxxA : Pairs := load 24 26 345 0x29058fe82b210060ee03ec20c08e9970fb0410442d5c3a4a143d62d00e9245055657c3a4894259f780e92150e290603a340c2b01170e8aa20d909c03a27103650f70e89a40367f603a2650802fa80e86a200e817c3a15840f3ddf0e8523008623c3a144c1b98b00e836102923003a0b141567ff0e82b20570c403a0a9434e3800e829507586403a09940338670e8255100789c3a08d42762b80e813302e619c242f1c653008090ba7000f740242e5c0809f0090b670aca6fc242d5c591b37090b37103e800242b9c02461f090ad71be0d5c242adc32ff78090a7709b1ffc24279c00d1780909d70e80fa02426dc0310a709097703ce3802423dc147b900904f503e15fc1f710813261f07b48302f953c1ec98806251f07b14117946c01ec28c0a3b2007b0930888ddc1d651067933707592417ea4fc1d64504df9100756820e010a01d5544efe9080754e300b52201d534cc712f80753513330e3c1d4a482d150007516406bfae01d45509444380751340967b801bc0841885e70692c50166f201a4a9450907f06929517df59c1a49944bc07f0692551424a201a48d4251f5f0689e40564ae01a27504fc0080689b42307d7c1a14cc0a26600682e51af28fc1a0b54141f600682b507ffcc01a09d42e913f05f0210122fe017790869b1f805dd310ac69dc177148467ce005b4a3271d95c16d24c282bb705b3410519bdc16c9c8b8f32705b0b308f4f0015c4845acc80055e5206ef6a01565904d0f0005595406fa0401564d0751a5805569221f281c1553cc6ff8b7055174030c92013971807e84704e5a60d5c83c13965810f8a004e56601e3dfc139558040daf04e53613b101c1393983f055804e4d615641c01392d81d491f04e47606d7fdc134f940a147704d3d50daf2a0134ed443b1d704d37501c3e601317980aecb004c5d60721d3c1316d8484ab004c5760e9ee9c1313d808f26003f0210a592600f7908e7e25803dd313eae3dc0f7148932c2703b4a328f76800ed24c4f32c003b34108131200ec9c804933003b12113b8a800ec2cc2a1a170371210d631c00d7948c1ed5803596434524e00d65500912c70359344505efc0d5a488d80870354f32ac93bc0d45d025e53002f1211ccedc00b794857e6a002b4b304f56c00a4b9492b6600292d508e015c0a4ad412f84802927513712bc0a27d00174ff0282f5090c81c07c4847613ff01de5233bc2fc06d2cd11d2bf01597401d207c03ec10552c6f00e9860ed34bc03a5180dfe2000e92601ffac003a458844d6f00e8c60e15b0003a2985dddb000e8960ac050003a19873a7df00e85618dbb3c03a0d833006f0097880e4acfc025d203637af00972819d7480025c605bc3ff0096c81def540025aa0871fc00096980df89c00259a09fbbff00965824dd63c0258e04f6f0f0095c806c83000256a033451f0095983bdffc00255a02f1bff00955814bd7bc0254e0af039f0094e8123c5c002536012f40f0094b800020000251e02ea2900093c8095f47c024ea0893c2000939812f48fc024da0819e400093581e7533c024ce00cf8700092e81c4007c024b60828eff0092b841567c00249e0101ddf0091e81e509bc0247605f46300091b819b8a3c0245e03f25700090f836d630001f70c6727ef007b440ac530001ec90330c70007b142d0894001d714b6d8000075a52a5e77c01d654f3f20000756513cb37c01d55462c6b000753526e6efc01bc08ca6f500069c60db538001a6984463e000699608adabc01a5985e64e0006956148030001a4d83bf9100068e61b7e58001a3585e1b8f0068b6352638001a1d8ad55a0005f020715cfc01778c729f5f005dd35b5b580016e44f97af0005b642c2f300016d5054578f005b340338400015e44962e000057122a2a7fc0157cca698ef0055e503276c00157543e65cf0055b52d26e3c0155d48ffa6f004fc712a7800013e9c426820004f972c0457c013d9cb35660004f570fb03bc013cdd263110004ee713529bc013b5c28488f004eb718fa13c0139dc01080f004de7056303c01375c560c6f004db713d88c00135dc3bf77f004cf7046e77c00fc0997285f003de317e45fc00f74db1fb0f003d9134ae6bc00ee44b61f9f003b641d5647c00ed5002817f003b34103b6fc00ec48c8c68f0037914d4ef8000dc4829aaef0035f3501bafc00d794f791100035d50cd6b0000d6d434b44f0035750dc244000be45b1c1bf002f121ceddc000b7cd2a687f002b7417fce7c00a798ad0ddf0029d615c8bbc00a6d879bfff002976219053c00a3d84b00a0001f9109d1680007c4ad9f4e0001df347e7680006dd04aacbf0017c80e75600005ea083e10f00179807d01bc005da05ee0a00017580863180005ce06d30a00016e804ce3bc005b6027ddbf0016b80951cbc0059e15cb3c00015f500e033c0057a04e20f00015d8106f1400056e0354bcf00157815a657c0053e017c99f0013e812c0500004f6054a4a00013b8040de7c004de077d75f0012f80f284000047e1a1a600000f8938251fc003d24f326bf000f29278a200003c65384878000ec923c127c003aa59819df000e990f86fa00039a47965e0000e59397d0c00038e505fd0f000dc903372600036a46ada20000d991db78000035a40a67e0000d5920efcdc0034e4b78648000ce929244c0003364813840000cb9338655c0031e4042d07000bc933b4800002ea602be3f000b99342aa00002da4145fc0000b591848c60002ce48f4097000ae928845a0002b64a57098000ab96ca759c0029e4a7d7800009f649a2d3c0027a458cc680009d915dc7dc0026e500d958000979222299c0023e43efe000007c954333dc001ea478803f0007992092080001da4206d3f0007591e8b720001ce4d99dbf0006e93fcc17c001b64a0bab80006b941577dc0019e44554280005e9006c0a000176442faa70005b921e50600015e4c6f0500004f914efa40000fa4c278d80003d93d5f2e0000ee489f8970003794ee44a0000be52422cf0001f9
set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000000 in
def check_nxyxxA : Checked (transition false ((sxyx).take 495) sxyxxA) := ⟨trans_eq (by decide +kernel)⟩
theorem nxyxxA : transition false ((sxyx).take 495) sxyxxA := check_nxyxxA.valid
def sxyxxB : Pairs := load 28 25 348 0x33400744e421049623fa2698843c923eea9c84200cd9f689c85207c5b0344d3908b9ab4134e42cc2741fe9a69ca40425ef0e92144029c1807490920327d3c3a4845009a2201d241241e027f0e8d0420472100745510940523c3a2720c5722401d134c4851a600e898a312ca500744c4982efdfc3a1a88420bc401d0a48415bddf0e8513113c310074282910775fc3a0ac8405737e0f69084241b4007b262150f04803ac8519096b401d6424c8493800ead0423d82400754e422bfa7003aa698a3018fc1d53148e7c61e0ea524213769f06921640edb1003490aa0900a801a484d0a3555e0d139460ddb100689c9323cf2f8344d3916a70fc1a262cc86a59e0d0a4a4188ac005de42102c2a782da4294bb924016c9c84872e5e0ab2166455a10055692146dc9802721729e6093c1390b543e6ade09c856a3814d004e42752056200269cb2128837c134e4d0c3fdc009a69e61dcd5f04d31741554f001ef210820fc400ed214aa5ff9e0764e4290505f03590b331a15001ab490b771e800d53948456a1e05242e843d1700289cb304f133807d84187177e003ec1040d4eae01d250a0eeb2000e92450f6907807491283961e003a48549b646001d1a062a51f800e8aa209af0400744e202f14fc03a2690b44f8e01d132844fce700e86a243927f80742b0859089c03a148c4c146e01d0a26abfb3800e836102ae9800741628314cfc03a0ac8172b6001d054a489d0700e829508ea13807413284936c003a09548a94e001d046a77527800e81330d566b80485e38fe9cdc0242e9c0b5a0e012172e20eef70090b67180c8c00485ab89ef8400242cdc990b2001215ce10c76f0090ad7180360004855b8db9c3c02429dc3985b001213ce2790a000909d70124c400484db889928002425dce98d0e01211ee42607000904f53516bf803ee21024432001ed20c2e1ade00f64c45d9227007b1411d400b803d851828f11c01ec24c019a2000eb2881e7fbf00759241d0967803ac8a27e113c01d5a0833f27000eaaa297d34000754e3036860003aa69b46c3bc01d4d44db952000ea524d7a6a700751645009e0003a8aa134d45c01d44d1b92b0000de0424dd9ef00692c512d5380034952961e68001a4a5501b93000d24ca2371cf006925543aa4b803491a90b3f1c01a2790d75e8000d13a895e1a800689b49d886b803429985b333c01a0b949d57a000d05aa26297f00682b5331f1f803413a899fffc017c08448db5000bbc840da957005dd3139fcec002ee2907b38e0016d28c4cca5e00b69265f772f005b3413f87b3802d9391304d60016c2cc7c570e00ae2423193ff0055e522bea84002acb20ddddfc01565509ab79000ab2680b4b770055692205628002aa799cb9cc001545d0e8079e009cb8c7e7350004e5a639676f80272cb268d30001395983b77fe009caac2478cf004e536608f77802727332a134001393597f9940009c96cc878cf004e47631be9800269f291d493c0134f549961e0009a76a00c0f0004d375104b0380262f30f188800131759508c2e0098b6c5b96e0004c576204470002627b2d855fc00fc0842f966e007bc845e8cff003dd315248a0001ee290720e0000ed28c62e6300076926c58198003b3414b0e6c001d9390fba78000ec4840516e0007616686e5c70037121056b74001af2907700dc00d65908821ee006b2a81118e800359348f273c001ab4948ff6bc00d53ccd78710006a2e83ee9e0002f1211c88740016f29266498000ad2cc54e16e00525ca1b83c700292d51f1bf0001495a92fca4000a49d4d8643e00513e8466ef000282f5239ec8000f89080eadfc007794833150e003696610af4000159740966ef8007d821753e7c003a6181af220001d28c12cb80000e9260ff7e8000748b00913fc003a3181db100001d14c27d7f0000e896252537800743315fb500003a15879a6fe001d06c3272df000978840e2e80004ba405406bc0025ca02f39e00012e301d493f00096c81bc3980004b54081d73c0025a605ae7de0012cd02159e000096580444a80004b1c0aa3e7c0025720098d600012b500eacbf000959814fb078004ab40bc700000255603750200012a703f3ca000094e818c9d80004a6c10d4b0000252e041f52000128f01c286000093c814bb0780049d41f69d800024e60008dfe00126d0b982df00093581e6c08000499c06acc800024ba04a085e00125b001e28000092b8027a47800493c0b1e54000247a0c7f20000123b0c4d16f00091b8022db000048bc0adfb0000243e0a48500000fb860288100007b440e98700003d920466cc0001ec50bc85de000eb8a548a4000075a55cde400003aca9fa347c001d594aa2280000eaaa4d046f00075351b92af80037810252ac0001a718e0d420000d34c4d471000069962b9c1000034b317cbffc001a5592dee1e000d26c37dab000068e665a857800346b0759afc001a2d89e9e40000d0ec09a0000005f020e625f8002ef18b6287c001774cf8f77e000b72271041f0005b642bcf700002daa2a42b800016cd043bfbe000af22270000000571205eb1f8002af997e7ec00015794e7e45e000abaa5b3a4f00055b517ce680002abaa1fe7c00013f1ca9f2400009f4e5630e00004f973a0caf80027b397cbc7c0013d5c608c5e0009e6e726e500004ee74a3857800276ba6299bc0013adce3caa00009cee023aef0004de70ab33780026eb816944000136dcc62e200009aee1303e00004cf716c2b00001f810578e3c000f78c918e1e0007ba64b7ec00003d9101c9a00001dc89906440000ed90b1e87e00076a8c5090f0003b340d7fcf8001d8909e9d00000de44428dc00006e2424986000035f304ef380001af2b5888fc000d7547f8e9e0006b6aa50260000357522a6bf80017c886bfe7c000bc484cadbe0005be64edebf0002b745293c780014f31eb1200000a75837a620000536c277a2000029762e2970000147b0b4ec800007e44248f3e0003e241aeec00001df326e5800000dba04def000005f204a46e00002f5062957f0001798000c900000bb410449fc0005d60b98cde0002e7045fdaf00016e87d60e80000b6c0447f000005ae083b3800002cf03a95c000015f5197e200000af409fefc000057610181e00002b7007b78f00015787881678000a7c03e287c0004fa14e741e00027b002bdef00013b831cf1800009bc0d2f8c00004be03019fe00023f046a8ff00009f6
set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000000 in
def check_nxyxxB : Checked (transition false ((sxyx).drop 495) sxyxxB) := ⟨trans_eq (by decide +kernel)⟩
theorem nxyxxB : transition false ((sxyx).drop 495) sxyxxB := check_nxyxxB.valid
def sxyxx : Pairs := mx sxyxxA sxyxxB
theorem nxyxx : transition false sxyx sxyxx := trans_split 495 nxyxxA nxyxxB
def sxyxxx : Pairs := load 27 26 134 0x455ce0e89c842045b7f87490a31384f7c3a4849930a47e1d1a084455cdf0e89c846a35900744d316a71d003a26290ad95c01d0a48415437f07b4842b2353003ac852362fe801d53908830ec00d242cd646a5f0689ca48f86c0027217423c3900134e598c0497e01f610808b70000e92882b657000749241384f8003a48a0705b0001d1a08283c8000e8aa2c7832000744e370e5cfc03a269a39077e01d0d443a9e7f00e85243a581f8074164094d70003a0aa1c735fe01d04d063423f0090bcc650a4000485d62856e7c0242db1096f4001215d847733f00909ed700f9f803ee211d5a10001ed210ec6cfe00f64c4231540007b0a4ad8bb0003aca33884a7c01d64998d5efe00ead07547f8000754e4e1617f803a8b30a9c78001a4b20f8013e00d255053ffc0006926820d2bf80344f33d8180001a0ba2a9b34000bbc841c2c5f005b4a43f83b0002acb34340e00013972a604cfe009cb55526060004e56a7564cf8027275003c4000134fa14acd7e0098bd491c9ff003de420e162f801da5235c9b7c00d6598e5ee7e00525d0edc940000fb066c9ee000074c512a9400003a52ad32dfe001d2542eba7f000e8ca1a654000074555c4fe00003a1a9d557800012f1d00f1c0000974e6b131f8004b9702b37800025b38e0287e0012d5d175720000966e596ef00004ae7490e87c00256b9544dc00012add2cf11f00094ee2dffa000049e72f8a07c0024eb898098000126dcc6df1f00092ee6a8be000048f76fec400001f7124b067e000f68c723d3f0007b267a11c00003ae41fbf200001d6a02aba00000ead11c83bf0006f0296711f80034e535c6b00001a6a9140efe000d2d4fbc37f00068ea4629400002f8140151fc001779019c600000b6cc8b177f00055e8331c4000027e687578000013eb03c5d7e0009ed9353f7f0004eec054a1f80026f6240c500000fc0c6e157e0007bc89d14400003b6647a0200001af42a7dd00000a7adfa6ffe0002f9ea4398000017af22c09f8000bb764b12000005bb806cf7e0002bdc43ad0000013ee7648ff80007c836d01fc0003d4029a5000001e60b651000000ed05aae80000075847f49fc00039c12047800001ba0b776bf0000db019a6a000006b83344afc00033c1f8ae7e00017a253be800000bb00afe7f80005b827e0a000002bc06e9f8000013e2392a8000007d15a679f80003d892cfb000001dc14bde7e0000de0d2f04000005f0f64d3f80001f8
set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000000 in
def check_nxyxxx : Checked (transition false sxyxx sxyxxx) := ⟨trans_eq (by decide +kernel)⟩
theorem nxyxxx : transition false sxyxx sxyxxx := check_nxyxxx.valid
def sxyxxxx : Pairs := load 18 27 24 0x4555e7ff610a2aaf3fe8d0515579ff41668aabcfe42f54555e80f690a2aaf40692cd1557a007d848aabd003a644555e801d1a22aaf40097991557a004b6c8aabd0024f6d001b7e0fb8a2aaf3f07b4a2aaf3f83ae715579fc1a744555e7e09fae800dbf017db4006df807ce8aabd0003d78aabcfe01dbc555e8000ddd15579f805efa00370001f7
set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000000 in
def check_nxyxxxx : Checked (transition false sxyxxx sxyxxxx) := ⟨trans_eq (by decide +kernel)⟩
theorem nxyxxxx : transition false sxyxxx sxyxxxx := check_nxyxxxx.valid
def sxyxxxxx : Pairs := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000000 in
def check_nxyxxxxx : Checked (transition false sxyxxxx sxyxxxxx) := ⟨trans_eq (by decide +kernel)⟩
theorem nxyxxxxx : transition false sxyxxxx sxyxxxxx := check_nxyxxxxx.valid
theorem closexyxxxxx : closed 0 sxyxxxxx := closed_nil _
def sxyxxxxy : Pairs := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000000 in
def check_nxyxxxxy : Checked (transition true sxyxxxx sxyxxxxy) := ⟨trans_eq (by decide +kernel)⟩
theorem nxyxxxxy : transition true sxyxxxx sxyxxxxy := check_nxyxxxxy.valid
theorem closexyxxxxy : closed 0 sxyxxxxy := closed_nil _
theorem closexyxxxx : closed 1 sxyxxxx := closed_node nxyxxxxx nxyxxxxy closexyxxxxx closexyxxxxy
def sxyxxxy : Pairs := load 22 28 76 0x4c73920e8988531ce481d64214c7391f689c8531ce481390b34c7391f0e898816ff1803a1412919ac00e828c8d6797c3a0932919ac0090b948d6797c242d52919ac0090ad48d6797c242750b7f8c007b08531ce47c1d642e55ab600754c531ce4801d4522919abf06928c8d679801a4934c739200689c816ff1801a0b305bfc5f05b48531ce47c139644c7391f04e4d131ce480134f398e724004c5d016ff17c0ed2105bfc5f0292cca466afc03a4405bfc5f00e8908d6798003a142919abf00971816ff17c025a62359e60009658a466afc025662919abf0094d816ff17c024e62359e6000935816ff17c024b62359e600091d82dfe2fc01ec29ea6ea000758e4c9d77c01d532359e6000699016ff18001a542919abf0068d044fd4800177105bfc60005b4816ff18001573c200d00004f95bf35dfc013d5758d3e0004ed6f10427c0137598e723f003dc416ff18000ed24c7391f0035cc2dfe30000a74523358000179876687fc005d605bfc600016d8bb65c800057646b3cbf0013d948cd600003c73499380000e9dbf35dfc003972359e5f000d9c7668800003574c73920000cdd5fcc780002e74c7391f000b5cbb65c80002b7758d3df0009de639c8fc001e740f406000075ca466afc001b717da5a00005dd1acf300000f7
set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000000 in
def check_nxyxxxy : Checked (transition true sxyxxx sxyxxxy) := ⟨trans_eq (by decide +kernel)⟩
theorem nxyxxxy : transition true sxyxxx sxyxxxy := check_nxyxxxy.valid
def sxyxxxyx : Pairs := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000000 in
def check_nxyxxxyx : Checked (transition false sxyxxxy sxyxxxyx) := ⟨trans_eq (by decide +kernel)⟩
theorem nxyxxxyx : transition false sxyxxxy sxyxxxyx := check_nxyxxxyx.valid
theorem closexyxxxyx : closed 0 sxyxxxyx := closed_nil _
def sxyxxxyy : Pairs := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000000 in
def check_nxyxxxyy : Checked (transition true sxyxxxy sxyxxxyy) := ⟨trans_eq (by decide +kernel)⟩
theorem nxyxxxyy : transition true sxyxxxy sxyxxxyy := check_nxyxxxyy.valid
theorem closexyxxxyy : closed 0 sxyxxxyy := closed_nil _
theorem closexyxxxy : closed 1 sxyxxxy := closed_node nxyxxxyx nxyxxxyy closexyxxxyx closexyxxxyy
theorem closexyxxx : closed 2 sxyxxx := closed_node nxyxxxx nxyxxxy closexyxxxx closexyxxxy
def sxyxxy : Pairs := load 26 27 230 0x1801a0689c842043a58269c8521e25e3f34d390872d0201d2420c3968100e920820cdb740744c42137c7803a14108336dd00eb21083531e78754c42008eb7c3490a30647c3e1a4849863710f0d139084ff0838689a6253282fc344c52016cac01a14908a7491f0b690845f28ff85590a42cacffc2aa72109b049e1390b20f7004f09c85501a5b6784e4268679535c269ca32489e50134e49902188009a69c82aef4b84d31662f232801da42132e023e0d642947e636006a9c841489cf82921665f29000144e521cb407e03a4821144dbf01d130c2b331f80e85047f532fc07415139b738003a0a20e5302001d049032c6af80e82285afed000740921d033000242e300a95e001216989903cf8090b2c21146fc04856619c027e0242ab143a04001214d839300000909cc047b6fc0484d626c16c002425b14b2d9f01211d8432d8000904e822bec0003d8423f3dbfe01d641904ad4000ea98952b7bf8075282120a07c03a8a3022643e01d449958aebf00d2510585b8f806924842a6e800349141f1bd4001a271b51d3a000d134dad0adf80685243c406fc034164340a07e01a0aa04cd14000d04d095c440005dc421872e8002da422680cc0016c98a5ef85f00b6148550ee00055e4222af28002aca33f78540015649a8c796000aad04c420ff80554e40e9cc8002a8b34101bfe01396297702bf009ca955e53a0004e52abdd16000272652d6128001392a91ef93f009c8d4dbcd40004d3c81f3ea7c0269d4228217e0134da0643f9f0098b9406aa50004c5aa38acb7c0262b51ccb63e01313a8f5db7f007b88481050f803b4842f73f7c01d93142219c000ec2910171e0006bc84c377000035946581d0fc01ac932ec85c000d5a0e37373f006a9c8bfe630003516672acc00016f2136f5e8000ad29117da800052590b5eba000292a8157eefc0149345805bfe00a27983433c000505d1aade8f801de4255200fc00da525c5d9fe0056599da8ad0001d214360180000e88a8c3f17c0074250c05ce0003a0a80f4a500012e1c021c70000968ef60437c004b271d8492000258b8ea50cf0012b1c4d0e8f800954e6ab9b80004a974f7b120002533843bf1f001295c8619f8000946e37b4c800049c728124c00024d381aa58f001265c1cb36f80092ce3831c7c00495714a828000249baa3cc7f001239c3faf7800091aebd29efc0048b7456dde000243ba3b6d8f000f60e95ab98000758888eea00003aa404deea0001d4a34b0e3f000d314a62d78000694a3c4f37c0034951ff9d60001a32988170f000d154560c4f800686a16c3ffc002ee20e084200016d1955b690000b64cbfb050000570298733fc002af24e4913e0015723f2567f000ab507c6a2f8005569305c2000027c612802000013d329d737f0009e5926cc5f8004eccdfabbfc002756295dd4000139b1217f3f0009b999e873f8004dacaff1d000026b64851b4000133b08effe00007b890172c00003b461a8ac00001d933475bc0000ec0948dfd00006e041c58a000035e5140e4bc001ae41a10d20000d6a1ac5fd00006ad21f459f8002f0202e387c0016f205c4000000ad99210d300005395510cf800029aa1fbdec00014b543b3fe0000a3a82d630f0003e07ec1fd00001de4896ee3c000db33db60de0005e3a4556f00002e9ca96147800172e70a5b00000b670d3f8e00005ab83b858f0002cdf69480000015e843fe600000ae70fa938000056b8abd6f00002addc2d3b780014ee162a6c00009e702740800004eb8936b4000026dc67c3a780012ee3c78f400008f7eba64800003c415fcdbf0001d223754f00000e50f83e67c00071812eeb8000036451f8a1f0001aa1dc88ef8000d302a09f7c00066863e3f0000032c36a026000018e058373f8000b90c9664fc0005a82fdaefe0002cc0a8811f00015a009de400000ab0302187c0005385625ade00027ab8cc64000013a0fa2e6f80009b161dd8800004b89213afe00023c114127f0000f21ce2b6f8000750102548000039837ea7fe0001b414650e00000d6029ef9000006703a120800002e82f6498000016c01aefe00000ae0f4557f80004f0207c1000001e8285d3c00000ec03423df00006e1b63f6000002f0437bbfc0000f8
set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000000 in
def check_nxyxxy : Checked (transition true sxyxx sxyxxy) := ⟨trans_eq (by decide +kernel)⟩
theorem nxyxxy : transition true sxyxx sxyxxy := check_nxyxxy.valid
def sxyxxyx : Pairs := load 22 28 76 0x4f139fe8988413c4e7dd642104f13a0689c8413c4e7d390b304f13a00e8988b12d6803a14113ad1000e828c62792803a09313ad100090b946279280242d513ad100090ad46279280242755896b4007b08413c4e801d6420ed3adf0754c413c4e7c1d45213ad0ff06928c627927c1a49304f139f0689c8b12d6801a0b32c4b59f05b48413c4e801396404f13a004e4d013c4e7c134f309e273f04c5d0b12d67c0ed212c4b59f0292cc4eb43fc03a442c4b59f00e890627927c03a1413ad0ff009718b12d67c025a6189e49f0096584eb43fc0256613ad0ff0094d8b12d67c024e6189e49f009358b12d67c024b6189e49f0091d9625acfc01ec22268e6000758cd8b738001d53189e49f006990b12d68001a5413ad0ff0068d21388380017712c4b5a0005b48b12d6800157309ca9c0004f94763e100013d50ebbd60004ed48a02f800137509e2740003dc4b12d68000ed204f13a00035cd625ad0000a74275a20000179913a6900005d62c4b5a00016d8ffe1a8000576313c9400013d89d68800003c76c43c40000e9c763e10000397189e4a0000d9d13a68fc0035704f139f000cdd4e95e80002e704f13a0000b5cffe1a80002b70ebbd5f0009dc2789d00001e75d87edf00075c4eb43fc001b77134fdf0005dcc4f24fc000f7
set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000000 in
def check_nxyxxyx : Checked (transition false sxyxxy sxyxxyx) := ⟨trans_eq (by decide +kernel)⟩
theorem nxyxxyx : transition false sxyxxy sxyxxyx := check_nxyxxyx.valid
def sxyxxyxx : Pairs := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000000 in
def check_nxyxxyxx : Checked (transition false sxyxxyx sxyxxyxx) := ⟨trans_eq (by decide +kernel)⟩
theorem nxyxxyxx : transition false sxyxxyx sxyxxyxx := check_nxyxxyxx.valid
theorem closexyxxyxx : closed 0 sxyxxyxx := closed_nil _
def sxyxxyxy : Pairs := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000000 in
def check_nxyxxyxy : Checked (transition true sxyxxyx sxyxxyxy) := ⟨trans_eq (by decide +kernel)⟩
theorem nxyxxyxy : transition true sxyxxyx sxyxxyxy := check_nxyxxyxy.valid
theorem closexyxxyxy : closed 0 sxyxxyxy := closed_nil _
theorem closexyxxyx : closed 1 sxyxxyx := closed_node nxyxxyxx nxyxxyxy closexyxxyxx closexyxxyxy
def sxyxxyy : Pairs := load 25 29 114 0x714ee04d39085088a27e1a2621211144f855908467f15be1390a3282632f84e424c1c53b7e134e420714ee004d34c41c53b80134c52140897f8359085088a2800a2721058b25000e820c162c94003a041058b2500090b14a1e727e0242a50e7d72f8090a5439f5cbe02426519a8c000090954162c940024235058b25000904cc162c93e01a48342228a00068988c55c53e01a14136f73cf806828c2cad34001a0931d4e7cf805b08484451400156426333cef80554c4844513e01545219fc570004e511088a2800139242826330004e4504b9da3e0134e32f3b20f804d34c67f15be013164422289f804c550a098cbe013134036728f803b084502260000d642223273f80354c450225fe00d4521d4e7d0002b484dbdcf4000a4a30b2b4cf802924d088a27e00a272058b25000282cc0d9ca40006d210b1649f800e8102c5927e0025862879ca00009518dbdcf400025260e7d730000945823c93800024c61d4e7d000092982cad33e00249608f24e0000919866a2ffe0024560b1649f80090d82c59280001d433c826200006910af2fc00001a2405a027f80068507539f400016c21d4e7cf80055c5602207e0015632c3c920000554c51c4c7e0013c58498aaf8004e94729d3be0013951ca74ef8004d960fc5f400013552db15800004cd40d9ca40000ec22ab2c9000035c417cefc0000d633c2ecb0000354d66492c0000b711d4e7cf8002b48f20987e000a642bcbeff80029501680a00000a3424aa0700001dc40d9ca3e0006d20b164a00001718a1e727e0005a608f24df80016582c5928000057336f73cf80015987539f3e00055608f24df80014d839f5cbe0004e60b2b4d0000135866a30000004b60b164a000011d858b25000003872e04eef8000d1cc5b05fe0003271993bcf8000c5cc5b05fe0002c77cbf83f8000a9c949e9000002970b164a000009d044282400002675f1d700000095c664ef400002371993bcf800071c949e9000001a73118810000065d7c75c0000016707858ff800055c42d9c7e0001371993bd0000039c42d9c7e0000d7141d9af80002dc58b24fe000077
set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000000 in
def check_nxyxxyy : Checked (transition true sxyxxy sxyxxyy) := ⟨trans_eq (by decide +kernel)⟩
theorem nxyxxyy : transition true sxyxxy sxyxxyy := check_nxyxxyy.valid
def sxyxxyyx : Pairs := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000000 in
def check_nxyxxyyx : Checked (transition false sxyxxyy sxyxxyyx) := ⟨trans_eq (by decide +kernel)⟩
theorem nxyxxyyx : transition false sxyxxyy sxyxxyyx := check_nxyxxyyx.valid
theorem closexyxxyyx : closed 0 sxyxxyyx := closed_nil _
def sxyxxyyy : Pairs := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000000 in
def check_nxyxxyyy : Checked (transition true sxyxxyy sxyxxyyy) := ⟨trans_eq (by decide +kernel)⟩
theorem nxyxxyyy : transition true sxyxxyy sxyxxyyy := check_nxyxxyyy.valid
theorem closexyxxyyy : closed 0 sxyxxyyy := closed_nil _
theorem closexyxxyy : closed 1 sxyxxyy := closed_node nxyxxyyx nxyxxyyy closexyxxyyx closexyxxyyy
theorem closexyxxy : closed 2 sxyxxy := closed_node nxyxxyx nxyxxyy closexyxxyx closexyxxyy
theorem closexyxx : closed 3 sxyxx := closed_node nxyxxx nxyxxy closexyxxx closexyxxy
def sxyxyA : Pairs := load 24 26 442 0x11b6ffa0a884001a3fe8105200068fe4105d0382110682b210e78a3c6d21484548b01b27210e3abc05642cc61a480154e5214e3c3c3a481403b20f0e898405b82fc3a140c3c43300e82a204978003a0a14257bc70e82450b06b803a08941297980e821506cd2803a0584397daf0e812303d16003a044c1021c8090b870cc333c242d1c0dd980090b2709b2080242c5c351577090ac70bff71c242a9c3b5918090a97021584024299c15da58090a5706823002428dc0688480909c7176427c24269c37d4580909970f5426024259c26fd180909571159d9c2424dc0fb2e80908e71356f1c24235c2a29080908b7031a01c2421dc0887070904e50d4c28024135431bfd70904b502bacbc2411d4216b8707b0830f05a201ec104539a7007590452c113c1d530c130df007528218e033c1d4544339d37075144002fe001d449043214807511423539401d42485a74d00692850f04a601a491450027806922500414001a48544927470689c40f9b8801a26904c9f8706899430048e01a148c3481f70685130ac70bc1a0b1405496f0682b2169eb9c1a0a941eeb3706829508f765c1a09942a40780682550a2727c1a08d4106ce8068133085e2001771081fc08805b4832a001c016c98893722f05b1410fa553c16c28c5acca005b093234777c15c084373eaf055e4206282bc1574c43acfcf055c5204693e01565100f40d0055924094939c15645023a3ff05568200c877c1555445390d00554e3367194015534cb15a070553511201bfc154a481a569805516408ccb3c1545505e76a70551340289f2013961803d45f04e546099087c13949826a2c004e51610228e01393180a551f04e4a61d5a6fc1392580cd91804e46608f56001391580b160804e43614a743c134f140d917004d3a505c97c0134e546a577004d3650a1d9c0134d54327e8f04d33504cdf9c13171827845804c5a60191e801316580d95df04c5660b7e27c13155808536004c5360226f2013139805da0804c4d60f180001312d83572bf04c47600d9b3c1309d045d74003dc4204d35a00ed20c9c1b1f03b26200042000ec504002b7003b0a31147fbc0ec24c9bd81003b02119480dc0dc08400fe88035e4214e16dc0d74c447c097035c52505183c0d651054b990035924006bffc0d645052eca703568205164dc0d538cb817f80354d352cf87c0d4d44e6d4c00352922a0aaa00d459071178703515409f55dc0d44d0713c4002f021107eadc0b79083b33c702dd310822d5c0b71487dfd8702b4a318706200ad24caf13f002b34101be0400ac9c82e988002b12126337800ac2cc22d8af0292c50bf813c0a4a9406dc3f029295004d45c0a499414ee2f0292550d122dc0a48d43399200289e41000f800a2750152b6f0289b41238f600a0b945023880282d50c92a000a0ad40ef8e0028275097ddc009c4841ad63701f021098fd80077908712fef01dd313e9b88007714876e90001b4a304f597c06d24c0e502701b3412318f7c06c9c873a67f01b1210da4c9c06c2cc6a5caf01712113a10000579485ff22801596436b730005655057b3d70159344ce95bc0553ccb044b0015174032eafc03c484f277f000e9061f933fc03a218c4b43000e84631b897c03a0985814c000e816031407c0379480f4f4f00b4b31d6e380025c2074b33f0096880950380025920ad377f0096280c55ffc0258603fe730009588328c7fc0255201580ef009528107cb3c02546070b0a00094c811d77000252a0a6203f0094980d322fc0251a055e31000945820c12400250e00602e00093880652100024d205f5450009328205f77c024c6038886f0092c817d4b00024aa004c43f0092982096ffc0249a010a64f0092581dcf9000248e06802900091c8234107c0246a009bc40009198019a33c0245a0a936000091581bd3ac00244e07005e00090e8030edbc02436046f1bf0090b8333a4fc0241e03f8c5f0082f506ad47c01ec1007ae000075854df807c01d5154982df0075254de540001d4543dbfbf0069863b3dc3c01a5182a0b4000692652237bc01a4587e18100068c638a0d8001a2984b20cf00689634f813c01a198a586df00685634c064001a0d8234b9f005dc3320507c016d10fe3460005b24116b400016c502c7d7f00570211f018001578c02125f0055d3099f34001571435eb600055a5012cd00015654a57f3f0055913368400015594169da00055550fd26bc0154d48203ff004f873252e00013d1d2492ff004f27026d37c013c5c026baf004ec70b1c57c013a9c38d920004e971e1b38001399d113adf004e5733e92c00138dcafe86f004dc747a790001369c8a31e0004d97337748001359cad4ddf004d571bac03c0134dd43ebcf004ce7489854001335ca12a2f004cb71c48ec00131de9734c0003dc3544e54000ed11074bdf003b2415af0bc00ec5061459f003b0211adb0000dc085af8af0035e305e5abc00d74db8aad00035c50ee937c00d6960cd9af003595152147c00d644557aef003565180008000d554cf85d000353538cdf8000ce446beee0002f021f3e3bc00b78ce9bb6f002dd32a19a7c00b644341660002b911afe7fc00ad90723100002b542d30ffc00acd09682ff002b120ab1a7c00a7189883bf0029a631cf40000a658d717e000296647fb60000a5582595ef00293609d0e3c00a3980031f00028d6147ce3c00a2d827fba000287620c02fc009e44fb6f7f00271209389fc007c0955545f001de31edc17c00774d048520001d911b0b27c006e44108ce0001b64338af7c006d50cc5140001b340878d00006c48b887a00017910329dfc005e2064b6900017480f91c7c005ca0564ed00017186c43b00005c480edb600016c807663fc005aa015beb00016980e7acbc0059a002df200016580e312000058e041de600015f34e693fc0057942b34df0015d5175d0c00057206136400015b505754800056a003893f0015980e227800055d442f4bf00156811f12fc0055603c0f0f001538036bdbc0053a030634f0014d80a528400052e0370a70001478164697c004f200065200013a8001f1fc004e607b994000136830d1afc004d6038093f0013380256c80004ba099b9200012d801bdc00004ae0053f7f0012780d2037c0047a03484ff0011d810c2f7c0046e0b1e940001178038a3fc0043e2421620000f9106dcffc003c49001e1f000f0903b5040003a2496e66f000e49452ca800038a4cbb3a0000e19322a4000037ccde2630000d8921a8b60003524625bb8000d29654ea3c003465c965e7000cc9294223c0032a4de1b28000c9914d12600031a451c0a7000c59251e9bc0030e5496837000b890bd1a00002dd01e5270000b4924fbf1c002ca4f8f410000b191f4b9c0002b241a035f000aa9357ca80002a6486fa00000a690ca4f7c0029654e134f000a39083eb0000279850934f0009d66650c200027244c73400009b60a191800026a47ed9c800099921164bc0025d8c80d6700096918d697c002564ba1bf00009390296c000023d82d485f0008e9438abdc00236425b06f0008b96c6e5400021e4c7a7a80007891fa96a0001d244ea9a000072905aa900001c64823ac80006c90c2b57c001aa4628e97000699004dc9c0019a47ffb38000659282543c0018e49a58370005c9091ef7c0016a5549137000599447177c0015a52fbc2000055957d5c400014e4ec11e80004e92dd4d200013645242080004b94fcd15c0011e55aec0f0003c92924340000ea53bb510000399038f000000da4d00a6f0003593da64dc000ce4a0c2e70002e9343e5bc000b6480a8370002b976c3aa00009e5182ee80001e9181b3400007649ed8470001b93dcbabc0005e4315adf0000f9
set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000000 in
def check_nxyxyA : Checked (transition true ((sxyx).take 495) sxyxyA) := ⟨trans_eq (by decide +kernel)⟩
theorem nxyxyA : transition true ((sxyx).take 495) sxyxyA := check_nxyxyA.valid
def sxyxyB : Pairs := load 27 25 437 0x90a0fe89c84200cd00689a62103b807d54e421102407cd390a31065a7cd3909304fe1fcd34e42089be7cd34d311d87604d34c520b11e8354e421063ce0289c852009998289a721059d000e92104059d000e92082115c5f8e8988304ee8f8e8984108b7e00e8504202c4cf8e82a21273a5f87590831acc8f87590414e84000754c4203bc30075282101757f869214407463f86921240e051f869211415a8bf86920923f22c00689c8323eb9f8689a623182ff86898a306adff868989301f59f8685242248990068513129cd3f86850522418c80682b210379c005b484236891f85b262107d7e0055e421109d9f85590a304cce005590931464bf855682139197f8554e4223fccf8554d31156a7f8554c5218766f85529210db08004e42c52b932f84e42a537d09004e42953699af84e42650f750f84e42551595c004e423510628004e413309311f84d39441932ef84d39242ae13004d39141debaf84d34e31e432f84d34d319244004d31640e0f0f84d3154000eb004d3134021cdf83b4842247b8003b262127e5ff835e42128550003590a311ecc00359093185fff835682138139f8354e425815100354d317761df8354c5213618f83529210c20bf82de4211a918002b485249a71f82b27210c50f0029216403653002921540160a00292134120f100289ca318c5ef8289c9331f2400289a7221840002898b3144d1f81de4210102e801b485239106801b27210c201781590b344f3c00154e52115d6f80e92051cf09c00e89841b82cb80e85030f3df800e82a20b202000e82850304d000e82450decb780e822517ccb400e8215006fd800e81610ac83800e81231261cf80e811310379b8090b8735bcb00090b471646fb8090b27076d8c0090b170239d80090ac70239780090aa70123278090a97013db38090a6721defb8090a57033e700090a37162c3f80909c72e4c8400909a7154df78090997007b8c00909673ff1f78090957060420009093722123380908e74bfda800908d70ea36b80908b7213a6c00908772a28f380904e50cdc5380904d50f138c00904b50b5b8f80904750dac60007b08304abf8007b04111cc5c007590403730380754c32c28180075282608f8780751518f4c9000751442bca8000751244f24ab80751140fd577807509207d994006928505b5cb80692451f641800692251855bc0069215033be780689c404fef780689a4031714006899406160000685236d5c280068513052e7f80682c5059e9780682b20405ab80682a50c890380682952a9f1c006826525a50380682551ed2bf806823512cfe380681331a72c0005dc420cb44f805b48356f1ff805b262134558005b14108fa50005b0a31ba2ef805b09309b704005702111403f8055e422ee7800055d31072e3f8055c524dae638055944199afb805592425108800559140afaef805568211a594005555121f7fb80554e30f68bb80554d34b3ca0005535107fe0f80552922c418380551644379438055154322b600055134514ef4004e5862debff804e54634b553804e5262ef96c004e516371953804e4c60f8cef804e4a6453def804e49680817c004e4664a6ca4004e45654de17804e4363730d0004d3c5418677804d3a505c888004d3952da1f7804d36516bcb7804d355141d70004d3356841ec004c5c62bfd8b804c5a6185db7804c59669fc93804c5661fde6f804c55668ee98004c53623b7b8004c4e651a3a3804c4d63a2984004c4b6170ab3804c476418efc004c27442e843803dc42008f3f803b4836278b8003b2621d0d1f803b1410b8a90003b0a31805e8003b0932ffcef803b021100324003702125b5600035e42268a400035d311db8138035c520c002000359442b5fb000359240a1d1f803591429cdb00035682c4380800354e3129d9f80354d3002a57803535196767780352928219d780351645952f8003515412016f80351342ffcef802f02124af58002de4250a438002dd3105f48b802dc5205bc44002b4a33011fb802b49318ed43802b34137d780002b272202300002b1212a45eb802b0b3265fb400292c514f15380292a530fc8b80292955798cf8029265038144002925517d840002923508e5c400289e42f3e8780289d433030780289b415cc1b80282e5028e1000282d529548800282b51d310000282752af4000027121463fb8001f0210e7e50001de4254f32f801dd31467a4f801dc5200bbf3801b4a30756eb801b4930756ec001b341069af7801b27200574b801b0b314096000159640857a000159541220db80159340960db80154f3187b438015174094c98000e906184c6f800e886132cf8000e8460957c0000e826347c7f800e8160a6188000b4b30c261f800970816028f8009688389ff000096483718e000096280cdfbf80096182fe778000958808c35f80095480f61f780095281e555800095180d86f000094c81f99df80094a80c7e800009498093f1f800946806e6e80009458018458000943805c7e000093880c3bbf800934812efb8000932800fbb0000931806d75800092c806716f80092a81fc370000929806bcef80092680503880009258162a1f80092380f3ba780091c81f7f8000091a845e06f80091980a909780091681bd70f80091581bb4a800091381bf3af80090e807bd8800090d81100a000090b80a50c000090781b820f80082f50af6200007b0415d46f8007585502fd000075450905e000075254e2cef80075152bd2b000069864457878006946113a3f800692622f2e800069160936e780068c60fb47000068a648b1d8000689615e6a80006866076a70000685632d93800068361ce12f8005dc31600100005b443060af8005b2418d1cf8005b140e284f80057020f933000055e306783000055d308f06800055c50de4df80055a50e0290000559504f3f000055910c82cf80055651af94f80055552c6ff8000553514e1cf8004f872a1bf00004f47147a000004f2707fc2f8004f173563278004ec717a50f8004ea75b9bf00004e971171700004e67043cdf8004e571b0af80004e372e63d80004dc734fd5f8004da7049caf8004d9713983f8004d6731eecf8004d573aa1680004d370ac5678004ce713d3b80004cd715e9b78004cb70f18078004c772bfdef8003dc318d3478003b442039100003b240e75080003b1411a1d00003b0203c77f80037022e0ff800035e32cf79800035d323cdd780035c54c12a000035a55522c800035950edcb0000359135d1b7800356501d65f8003555123b1780035350f139f800339111a1d00002f021f64580002de30c43d80002dd30bdbdf8002d91122e8f8002b9129f4800002b64255e9f8002b5404d2300002b340808bf8002b1236661000029c644cc7f80029a67b6baf80029960287cf80029661921900002956223ce800029361dae5780028e6199ed800028d636096780028b64841bf800287614e0c000027910abcff80027121153cf8001f020fff4f8001de30a0ef00001dd31fac7f8001d9115fad00001b9126e57f8001b6426e5800001b541963600001b341541c00001788405e7780017484d1f8000017280b3da8000171804d7b000016c82bf42f80016a8108c980001698032b18000166816249f80016580bc6df8001638254b4f80015f31528df80015e51d4ae000015d52a46a780015c824035f80015b561efff80015a82c4a3000015980b35b000015754986c0000156805558f80015582e7057800153838b0a800014e843495780014d826244800014b81648e800014782f0c1000013c808d64f80013a81f34ff800139839378f800136853c420000135814b72f8001338183f4000012e82ec30f80012d8063bcf80012b8065b5f80012780b0e6f80011e831a0b000011d8393ac000011b82dc90f800117800da5000010f817738f8000df302447f8000b7428aa2000009e61a4fd780009d639cd7000009b6053da7800097613453000008f6
set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000000 in
def check_nxyxyB : Checked (transition true ((sxyx).drop 495) sxyxyB) := ⟨trans_eq (by decide +kernel)⟩
theorem nxyxyB : transition true ((sxyx).drop 495) sxyxyB := check_nxyxyB.valid
def sxyxy : Pairs := mx sxyxyA sxyxyB
theorem nxyxy : transition true sxyx sxyxy := trans_split 495 nxyxyA nxyxyB
def sxyxyx : Pairs := load 26 27 230 0x403edfe89c84213d8c8269c8521397b4134d3908af56201d2420c57ab100e920821030f80744c420fa95803a1410840c3e00eb2108886d100754c42299377c3490a304ba03e1a484983fb9e00d13908cc38af8689a624fd387c344c521fc52c01a1490802ee1f0b690842fb41785590a4580873c2aa7213457e801390b20a6fc3f09c85507ca8df84e426821a1c80269ca333e29be134e4984d5a7f09a69c8004d1004d3166060c6801da42111ab33e0d64293d8fe1f06a9c841905b002921662fb4180144e522bd587e03a4820e8c78001d130c5d451f80e8504d3d4a0007415129b2d0003a0a21133fdf01d049089ee5000e8228438a0000740920222b7e0242e3072c41f01216982e7c8f8090b2c03984fc048566211a7fe0242ab12467c001214d82507ff80909cc2e320000484d6159fa4002425b04acf9f01211d828421f80904e81e9fbfc03d8420ebc97e01d64184e8e7f00ea989ea1de00075282a6f4f8003a8a32946bc001d4498080d8000d2510efaef000692480fad97c0349145d407be01a271945692000d134cbc29ff806852441244fc034164406f37e01a0aa1e354c000d04d0fe64c0005dc42100b68002da423aa73be016c9881040e000b6148a1897f8055e427717c7c02aca3039aa3e015649b56abdf00aad0420f4a000554e4245667c02a8b3336d98001396293c2fff009ca94d120ff804e52ae7e32fc027265485c80001392a9738700009c8d4b58090004d3c81c646000269d40ab8bc00134da23706e00098b948bf0ef804c5aa07b6f7c0262b5119a1c001313ab0c91bf007b8841286f0003b48492dc18001d93114e9b4000ec291ed6160006bc84726fff8035946e05df0001ac93323c94000d5a0aacde40006a9c8c5986f80351666c06600016f210265dfe00ad2902c380000525909bade000292a88ecc0fc014934264138000a279813928000505d01b9aef801de4223c6ffc00da523e14c80005659a3b7600001d2150d7d3f800e88a82961800074254b4583e003a0a881e27f0012e1c65944f800968e4e7f980004b27379fefe00258b83028200012b1d6c737f800954e24f8bfc004a970102c7e002533a173300001295c2b5130000946e03386800049c72af7ac00024d3a85f7e0001265d1a8db000092ce3748c00004957764117e00249b81d83bf001239ca7e0af80091ae194eafc0048b70c658c000243b905db40000f60c54553f800758983225fc003aa40980ffe001d4a095a420000d3168079af800694a41b5080003495550c400001a32ad11aa0000d1548460bf800686aad21ffc002ee21a5f2be0016d192f3f20000b64c5dfb6000057025590800002af23601a600015720c1d880000ab518b5de800055688e5de7c0027c614c13c00013d3187fd7f0009e59a5f4b00004ecc1b517fc00275623f524000139b20a6bff0009b9918c7d00004dac18e377c0026b639815fe00133b28b0a000007b88026c100003b46ac2997c001d93c076c3e000ec0a5af4e00006e0496674f80035e40ffe000001ae43eb36fe000d6a06f9b7f0006ad111dd200002f023cc2dfc0016f21cb803e000ad98302c9f000539557b71f80029aad3be2000014b5502f1be000a3a8c910400003e04f082900001de48bdb580000db336821000005e39203bff0002e9c1573b0000172e375727c000b671e84b3e0005abab694600002cde412a7f80015e85ba5480000ae7007d30000056ba24a6e00002add2c217f80014ee795c8fc0009e743d59be0004eb87be5e000026dc239a4000012ee4a729000008f755165fe0003c4241d1c00001d218f114f8000e50ca07680000718179b17e000364440abe00001aa0a32b500000d3077d397c0006681b245fe00032c10409df00018e1214cbf8000b9026748fc0005a84cfa27e0002cc0b0341f00015a03c3a000000ab12936d8000053826a670000027a9ad314000013a0865c3000009b04df097c0004b82979a7e00023c05a55ff0000f22570cf000007503474b80000398288eefe0001b41ee215f0000d616cd16f8000670400117c0002e809dfb7e00016c421d55f0000ae2e92b2000004f03d4c1000001e876866c00000ec156791f00006e0778aff80002f07babafc0000f8
set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000000 in
def check_nxyxyx : Checked (transition false sxyxy sxyxyx) := ⟨trans_eq (by decide +kernel)⟩
theorem nxyxyx : transition false sxyxy sxyxyx := check_nxyxyx.valid
def sxyxyxx : Pairs := load 22 28 76 0x2ce3560e89884b38d581d64212ce355f689c84b38d581390b32ce355f0e8988a0e237c3a14102556400e828caa37c7c3a0930255640090b94aa37c7c242d50255640090ad4aa37c7c2427550711bf07b084b38d57c1d64286aa0200754c4b38d5801d452025563f06928caa37c801a4932ce35600689c8a0e237c1a0b328388e005b484b38d57c139642ce355f04e4d0b38d580134f359c6ac004c5d0a0e23800ed2128388e00292cc09558fc03a4428388e000e890aa37c8003a14025563f009718a0e2380025a62a8df2000965809558fc02566025563f0094d8a0e2380024e62a8df20009358a0e2380024b62a8df200091d941c470001ec2318e1e000758e07fce7c01d532a8df20006990a0e237c01a54025563f0068d1e2a6a7c0177128388df005b48a0e237c015735c1c100004f955dc51fc013d52f38ba0004ed6115277c0137559c6abf003dc4a0e237c00ed22ce355f0035cd41c46fc00a7404aac800017994b19ffc005d628388df0016d8978ca7c00576551be3f0013d812ab200003c74e1bb7f000e9d5dc51fc003972a8df1f000d9d4b1a000003572ce3560000cdc8e3717c002e72ce355f000b5c978ca7c002b72f38b9f0009dd671aafc001e77d5472000075c09558fc001b77aff0e00005dd546f900000f7
set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000000 in
def check_nxyxyxx : Checked (transition false sxyxyx sxyxyxx) := ⟨trans_eq (by decide +kernel)⟩
theorem nxyxyxx : transition false sxyxyx sxyxyxx := check_nxyxyxx.valid
def sxyxyxxx : Pairs := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000000 in
def check_nxyxyxxx : Checked (transition false sxyxyxx sxyxyxxx) := ⟨trans_eq (by decide +kernel)⟩
theorem nxyxyxxx : transition false sxyxyxx sxyxyxxx := check_nxyxyxxx.valid
theorem closexyxyxxx : closed 0 sxyxyxxx := closed_nil _
def sxyxyxxy : Pairs := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000000 in
def check_nxyxyxxy : Checked (transition true sxyxyxx sxyxyxxy) := ⟨trans_eq (by decide +kernel)⟩
theorem nxyxyxxy : transition true sxyxyxx sxyxyxxy := check_nxyxyxxy.valid
theorem closexyxyxxy : closed 0 sxyxyxxy := closed_nil _
theorem closexyxyxx : closed 1 sxyxyxx := closed_node nxyxyxxx nxyxyxxy closexyxyxxx closexyxyxxy
def sxyxyxy : Pairs := load 25 28 114 0x6486ffe69c842322ac7e1a26210c8ab1f0ab21092d638f84e428c325c3802721263243800134e421921bff09a6988c90dff84d31485742bfc1ac842322ac800a2721283076001d04194183b000e8104a0c1d8004858a269957e0242a5125fc6001214a892fe3000909941722e000484aa5060ec0024235283076001209994183af806920c64559000344c421e9bbe01a14100ece5f00d0518c143f0006824c136f48002d842191564001564225a015f00aa98864558f805514896b1c80027288322ac800139240c970df009c8a1f6718f804d38c96e33800269a64b58e3e013164191563f0098aa064b870004c4d18b02c8001d8422ba160000d6421c72d00006a988ae857f8035148136f47c015a4201d9cc000a4a318287df0052498c8ab1f80289c8a0c1d80014166c58163e006d215060ebf001d02283075f80096184d32b00004a8c01d9cc0002526125fc5f00128b1d481df8009318136f47c00494c3050fbe0024963a903bf00123302e45bf80091594183afc00486ca0c1d80001d43291d5c0000d220b9dcbf8006890401fe0000342809b7a3e0016c204dbd20000ab886bbcbf800558c92ccc00002aa605080800013c5520e81f0009d2a251a300004e55128d1800026ca248e1c00013551b9968000099ab16058f8003b099815980001ae21fb7840000d630939a200006a999ed4ef8002dc4136f4800015a4523ab7e000a64173b98000052a0803fbf80028d23988480000ee2c5816400006d25060ec00002e309a655f8001698ea40f00000b2ca0c1d8000057300ece5f0002b3026de900001558ea40f00000a6c24bf8c00004e618287e000026b02e45c000012d94183b000008ed4183b000003873b7d21f0001a393a1c800000c9cf80497c00062e4e872000002c70f5dbff0001539eea7800000a5d4183b000004e8c0795c00002670baa27f00012b9f0093000008dcf80497c00038e7ba9e000001a7472749f0000cb85d513f800059c8b341fc0002ae80b1e7e0001373e01260000073a02c79f800035c899ef8000016f4183afe000077
set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000000 in
def check_nxyxyxy : Checked (transition true sxyxyx sxyxyxy) := ⟨trans_eq (by decide +kernel)⟩
theorem nxyxyxy : transition true sxyxyx sxyxyxy := check_nxyxyxy.valid
def sxyxyxyx : Pairs := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000000 in
def check_nxyxyxyx : Checked (transition false sxyxyxy sxyxyxyx) := ⟨trans_eq (by decide +kernel)⟩
theorem nxyxyxyx : transition false sxyxyxy sxyxyxyx := check_nxyxyxyx.valid
theorem closexyxyxyx : closed 0 sxyxyxyx := closed_nil _
def sxyxyxyy : Pairs := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000000 in
def check_nxyxyxyy : Checked (transition true sxyxyxy sxyxyxyy) := ⟨trans_eq (by decide +kernel)⟩
theorem nxyxyxyy : transition true sxyxyxy sxyxyxyy := check_nxyxyxyy.valid
theorem closexyxyxyy : closed 0 sxyxyxyy := closed_nil _
theorem closexyxyxy : closed 1 sxyxyxy := closed_node nxyxyxyx nxyxyxyy closexyxyxyx closexyxyxyy
theorem closexyxyx : closed 2 sxyxyx := closed_node nxyxyxx nxyxyxy closexyxyxx closexyxyxy
def sxyxyy : Pairs := load 26 27 230 0x33b39fcd39084366af0269a6210163b40a272108c2b3001d020846159800904166669687c3490831af4e3e1a48208c59b1f0d13109f111df868504218b363c2ac8422b978de15531084244cf09c851115add784e4248b156cc0272114250e6e01390490ecf7f809a720ca0897f84d34c4522db602698a31b9ca4e134c498f22ba006b210902196f8354c42647da8015a421252e7400a485191e5600052424c5d3ec00289c8458f9d20144d3126722200a26291a73a1f03690849439b801590a557fba400aa7210a1fe4003a08213466df01d0208547e600090b0c2d4110004854622385fe02429308b3f400121458521d10009098c382e4fc0484a62f910fe02424b04f10e001211980678d000908ac2210b800484361b8d27e024132141124001209507e918f809046853c8b8003a88306c863e01d420ae3b52000d241005d890006898761ba080034282240583e01a0a8983783f00d05103020bf8068248a85b7fc034114226c2fe01a0490b298c000b6108bc1b1f8055c423e2850002ac83068a7800155310701c6000aa50523f61f805514622188fc02a893345a700013942aacbcff009c9160c7910004e44b2a1057c0272155beb5be0134e22972d5f009a6918e57d0004d32841fbd800262c52c8957e01315286e74c00098a54e52e5f804c4ca86b25000262551ab7fc001311a9aff4a000984cc3177ff803b0849fd097c01ae210836a4000d641bc52d00006a988f5d1df803528266884fc01a8a311033fe00d449812fb80005b8852247af802b4847a936000159312ac788000ac29140557f0052510f3c40f802924805d087c014914103e84000a271ab3d05f005134c87deb000282c8e236f800141541c7cbc000a09a38a5be0003b885051510001b4849820ffc00d9313c5e8fe006c2919d0c60002bc8559e3e00015946f5268fc00ac933cd287e0055393355aa0002a2cc14b1e7800e80a25b7980006f210eee980002d2908697700012c1d35a768000950e7d653fc004a473cdaf400025139a1f88f001285c434fa7800930e7e0b8bc0049474ba2bfe002493b389d00001245c3f4687800918e4e0c0c00048a704d113e00244b90c6b30001219c12f8e800090ae25fad3c00483730acbfe0020ba1fc477f000ea10e9ccf7800690a13cd93c003445220ee9e001a12c3b0e10000d054a948d00005b068ab3c00002ae2206bea00015622700d00000aa908a42a78005528e38fc7c00278616b30000013a339adf9f0009c9b14ec300004e2c8a936800026c60664a0000135311497000009a590db9400004ccc8621f7c00265640b63be00131b10ac88f000760dea0c9000035c4a337240001ac489b2de0000d5237121ef0006a5011b2000002dc442db1c00015a35cf6c1e000ac9a956a7f0005604e0ab90000298aa202ec00014a560c275e000a4a81ac93f0005194cba66780028aa273da7c0014356e32a9e0009c0dd1a31f0003b88c577bf8001b46c6de400000d936b91fc00006c0a0123d00002e1e1830c00001702067e980000b470f89dde0005938d27d9f0002c5d281dbf80015e53d06dbc000ae4745ee0000056a0cafae00002b1c7f0a078001568a637e7c000aa76ac0d3e00054b91e636f000299d04136000014ae7c39280000a3711c3f5e0004e3853db9f000269cfa71f7800132e95ce98000096723a54c00004ab82ab18f00024dc097b5800011ce5c587800008d7358fe8000045baf22fef00021dcc2f8c78000f029ae0dfc0007085cf8a7e00037928d621f0001a20ba49b00000c906d00b7c000628509c2c000030c003f71000016cc64143f8000b10b777000000548702be400002942523a1f000146084d41780009ca5a2ed800004d53e81cc000026404a545f00012d406e54f800095095c9580000498031382000023a9516dff00011a0efc11f80008b06b7787c00043808264c00001c411e2ea00000d21eb52e00000650cfe6afc0003185abbdfe000164087a97f0000aa2d6b4a00000530713918000026823a253e00012c2664cbf00008e066f85000003904afc57c0001a837d8dc00000cc521781f00005a00239cf80002b02b0f480000138353f1000000744cd25bf000036097733f80001713ccac00000078
set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000000 in
def check_nxyxyy : Checked (transition true sxyxy sxyxyy) := ⟨trans_eq (by decide +kernel)⟩
theorem nxyxyy : transition true sxyxy sxyxyy := check_nxyxyy.valid
def sxyxyyx : Pairs := load 25 29 114 0xc49e604d3908487a3b7e1a262110f476f855908412aa43e1390a31d3e5cf84e424c312797e134e420c49e6004d34c43127980134c522ac6a00035908487a3b800a27211e6744f80e820c799d13e03a0411e6744f8090b141ed32800242a50c5f5b00090a54317d6c0024265299db800090954799d13e0242351e6744f80904cc799d14001a48321e8ee00068989a1e1f4001a1411414250006828cd7f44c001a0933db1dd0005b08443d1dc001564232dd64f80554c443d1dbe01545204aa910004e51087a3b800139241d3e5d0004e4501e7d5400134e3298842f804d34c12aa43e01316421e8edf804c55074f973e013134306f2ef803b084ab1a7fe00d6421232d4000354c4ab1a80000d4523db1dcf802b484505093e00a4a335fd12f802924c87a3b7e00a2721e6744f80282ccc1bcbc0006d213cce8a0000e810f33a28000258607b4c9f8009518505093e0025260c5f5af8009458481fa800024c63db1dcf8009298d7f44be0024961207ea00009198a676dfe0024563cce8a000090d8f33a27e001d43327b69f80069112844dfe001a24546457f8006850f6c773e0016c23db1dd000055c40c7eb8000156346f18a0000554c8c4757e0013c51edeb4f8004e9430d1c3e0013950c3470f8004d95a3140c00013550128e7f8004cd4c1bcbc0000ec21c405f000035c4bdc4c40000d630d8842f800354c9e45f40000b713db1dd00002b48c9eda80000a644a1138000029515191600000a3485fc6ef8001dc4c1bcbbe0006d23cce89f80017181ed32800005a61207e9f8001658f33a27e00057314142500001598f6c77400005561207e9f80014d8317d6c00004e635fd1300001358a676e000004b63cce89f80011d9e6744fe000387261c0f00000d1c294c7fe000327492de500000c5c294c7fe0002c7597acc00000a9cea9e9000002973cce89f80009d0357563e000267092a380000095d24b793e000237492de50000071cea9e9000001a72f46470000065c24a8e000001679d4ca7f800055c5e5737e000137492de4f800039c5e5737e0000d74804fcf80002dde674500000077
set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000000 in
def check_nxyxyyx : Checked (transition false sxyxyy sxyxyyx) := ⟨trans_eq (by decide +kernel)⟩
theorem nxyxyyx : transition false sxyxyy sxyxyyx := check_nxyxyyx.valid
def sxyxyyxx : Pairs := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000000 in
def check_nxyxyyxx : Checked (transition false sxyxyyx sxyxyyxx) := ⟨trans_eq (by decide +kernel)⟩
theorem nxyxyyxx : transition false sxyxyyx sxyxyyxx := check_nxyxyyxx.valid
theorem closexyxyyxx : closed 0 sxyxyyxx := closed_nil _
def sxyxyyxy : Pairs := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000000 in
def check_nxyxyyxy : Checked (transition true sxyxyyx sxyxyyxy) := ⟨trans_eq (by decide +kernel)⟩
theorem nxyxyyxy : transition true sxyxyyx sxyxyyxy := check_nxyxyyxy.valid
theorem closexyxyyxy : closed 0 sxyxyyxy := closed_nil _
theorem closexyxyyx : closed 1 sxyxyyx := closed_node nxyxyyxx nxyxyyxy closexyxyyxx closexyxyyxy
def sxyxyyy : Pairs := load 21 29 76 0x36635304e420cd98d4c1390413663530289884d98d4c05642114fb910090a14859f07e2424514fb910090894859f07e2421514fb91009048c859f07e241130c6c30f86820c31b0c3e1a0416cc6a5f84e410d98d4c0134c3366353004c510d98d4c013114366353004c24831b0c3e0ac210c6c31002920cd98d4be0a26214fb91002828c859f07e0a0930c6c30f81b084d98d4be05642a329f900154c4d98d4c00545218d862000b484a7dc87e025062dd3f3000921831b0c4002446088f5ff8090990b3e1000241618d862000681031b0c3e0154381c2370004e155f2c53e013454b5ee40004c9638b99fe01315366352f80350c31b0c4000ac22167c1f80291031b0c4000a2414fb91000285031b0c40006c214fb91000161895124be00571605a75000158de4cb5be005530c6c30f80151853ee440005260c6c30f801458859f07e004c62167c1f80125853ee440004660c6c30f801158859f07e004366cc6a5f800dc4a7dc8800030718d861f800b480f7343e0028714fb91000099031b0c3e002542167c1f80091c859f07e002341d8af1000089db31a97e0021757cb14f80061cb74fcc000147366352f80049d3ceed4000117366353000031c223d800000a714fb90f80025d2d7b8fe000673a4024000015d0b3e10000037
set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000000 in
def check_nxyxyyy : Checked (transition true sxyxyy sxyxyyy) := ⟨trans_eq (by decide +kernel)⟩
theorem nxyxyyy : transition true sxyxyy sxyxyyy := check_nxyxyyy.valid
def sxyxyyyx : Pairs := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000000 in
def check_nxyxyyyx : Checked (transition false sxyxyyy sxyxyyyx) := ⟨trans_eq (by decide +kernel)⟩
theorem nxyxyyyx : transition false sxyxyyy sxyxyyyx := check_nxyxyyyx.valid
theorem closexyxyyyx : closed 0 sxyxyyyx := closed_nil _
def sxyxyyyy : Pairs := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000000 in
def check_nxyxyyyy : Checked (transition true sxyxyyy sxyxyyyy) := ⟨trans_eq (by decide +kernel)⟩
theorem nxyxyyyy : transition true sxyxyyy sxyxyyyy := check_nxyxyyyy.valid
theorem closexyxyyyy : closed 0 sxyxyyyy := closed_nil _
theorem closexyxyyy : closed 1 sxyxyyy := closed_node nxyxyyyx nxyxyyyy closexyxyyyx closexyxyyyy
theorem closexyxyy : closed 2 sxyxyy := closed_node nxyxyyx nxyxyyy closexyxyyx closexyxyyy
theorem closexyxy : closed 3 sxyxy := closed_node nxyxyx nxyxyy closexyxyx closexyxyy
theorem closexyx : closed 4 sxyx := closed_node nxyxx nxyxy closexyxx closexyxy
def sxyyA : Pairs := load 21 24 824 0x3e480e9203030d08744c14104dbfa140811d65fd0543000d1fe82830006907411180008bfa084c00e381d0416072250e81610006907409100008bfa044800e381d021400839fe80b88038e074034800347e42e1000275f2168800180f90b14002300485860004ebe42b1000045f21528001e9f90a8c000117c852a00022fe42930002bbf21468001c6f90a2c00068fc850e0004ec24269000276121328054a1f9098c01fdd7c84b2000af02425500af781212980563ff9093400289fc84960141682424700e41e1211c8108ddf908d40025a048466008fffe422d00e914121158002a209089c032aa04843a00e5d7e421b0033181210b805c4df9083c000690482718007a7e4134c008c0120996001c6f904b3001297c825580034824126c001a41208d606f5e09045b01fe2fc821d801c702406e808b3bef6104058fa07b041043fcfbac81577757dd5308123200ea5031e29c075151064f07ba8a143d62c1d448a1e6b40ea22520521f7510a84c31fba85840be43dd42461c2c1eea11305873f69283044c7fb492181bd001a488c16379ed2426033d6f6920b0a0fd0344e143d1181a268a24c81ed13250a2bcf6898a8ebd383429102bdd3da1448039e40d0a140508af682c301e657b4158c8af641a0aa60932e0d054619e2f06829307b797b414581043fda098c0fa840d04a605c1ff6824b03496fb4119828e481a08ac0529bed043601ad5f6816904141834099036757da04a808319ed0234092ccf5dc418341282ee104a5f1bd6d20804fd7eb64c32068af5b14109981fad85445a84c16c28819aca0b6124085bcf5b08a01e1e82d82483473fd5c0841765a0abc831faebf55d3105e5f82ae5040bea41571460a5b60ab893056740559428261282ac9140fd67d5644a14fa80ab2210268205590a878a682ab40c4e627d5554427f9c0aa9c40bcd3f554d21083d02aa65067d3fd54d44040b3eaa5230fbc3f5528988e5882a8d841a30415458a3038c0aa2b205102f551528458182a8a5451e4bd544ca036e60aa2550aa7905511a8551982a84cc1bc4013960e04e1de9ca870e43b04e523843db7a7289c4830bd3942e3ced409c98711ad5f4e4a380162827249c287fbd3922e18d1fe9c8c70ba6ef4e4538210f7a7225c300941390ce22bda09c85703afb04e41b962d2fa69e18243b0134e8c3a5e809a72612083f4d38b005690269b1827ab0134d4c410c809a69625561f4d33311d78026995845497d34c6c0f11fe98b8705395f4c5a38e2848262c9c5267bd3162e07811e98ac704e69f4c55388b310262a5c18eb7d314ce24350098a5707de3f4c51b884ce826271c8e347d3134e146440989970c351f4c4b3860d5026255c4546813126e2a1600988e72273df4c46b85e5202622dc3a2f7d310ee130800984e507cf3f4c26a849797a612d40c0dbd308ea20e29e7b8833331603dc20991d081da4100f2580ec9861b0d207628209aa003b0a885599f9d85103a733cec2480c0b007611401bd2f3b04900a5b01d8108054bc0dc084087a3e6bc832f45c035d311dee979ae504579ebcd71460296206b8931fa250359428e2f081ac914d684bcd644a02f77e6b2210e25c03590a9684679ab40c9d5080d53885bef006a9a461237f354ca198f201a9a881e747cd4a46364a006a513252bbf35162a285d01a8ac8070ffcd454a3388e06a2950e5090351328717e01a895469cafcd446a3301e06a133050d3f3391080a5b01781083582fcb79065482005ba621cfd4f2dca086cd6796e28c7a88c0b712604e8fe5b2210eecbf2b910896ac795a5104c8080ad2482240e0569141ab0d02b341042267959544160e40ac9c60465a0564d3afb3ff2b1a8811058158a48696300ac484176f5e561640477002b0aa043f701584d00a2f00ac262217b80560520e2f40292c302b9379495181c407ca4a4c07b5205251606b12f29263034be014929812ef40a492c254380524660e784f2922b0234f81490d80facc0a278a0cba5e513a50a332f289ca87b477944d9409dfbca26aa55b1a0513350694a0282e30929c79416980adc00a0b2c0f78be5056601d2d0282ab038bf81414d8239e80a09cc04c7a0504d60713902825b079c279411d80b2580a04e824c2e04f22117e55027121086aa01384c43be7bc9c0a40ea2604b3210933501f0210f4e878ef20c96b100774c416f6de3b941008f0f1dc5180e9c80ee24c2dd7fc7644219772037221059e301b4a20adeaf8da4904cb77c6d2280b36de3668206ce2f1b27181beb78d934ebed0006c6a20c029e362920cf2df1b12102f5100d859026d2fc6c2a800105e361340f17df1b09880f9400d814811cfbc666422deafe2f2212c888f17121078bef8b84c407ca005c0a41ddd9e2bca30ea24015e498647b78aed0468b680574e41e40602b8b30a3cdf15990928fdf8acb141e463c5654a2f74202b29509d39015932812c580ac9545b323c5646a2dd6fe2a9e403d49f154ea1317800aa6d029d57c54a661788e02a2e506b0cf1516a815a1f8a8ad41f7d00544ea28ad60273211537a01312902b4a007c88429acc03c484159d801e13105a8cf0f02908992787481c03eddc3a20e021c001d0870409380e82386200007409c0c9c3c3a02e0ee8601bca3020aff0de4992d49006ed0546ec7c374e40e00de1b8b30317900d990814d0785cc841c90802d2c80d0a001695407224f0b49a00a5500593cc456b3c2c4a401c53e16174084b100970481b8af84b42434b9202591228444e12c490df3e0096148eae5f84b06499df9c25612146fd012a89201b900952482cc5f84a8a409299c254324982a01298904b997094a484d37c04a4a41cd3e0252325b9e7e128c90ec98f09454896cec04a26428f040250d21d83f01285905d4df0941c896b60049c240a4c6024d1218b5ce126495f83d8093149b9947849864aea64024b120a2abe125491cff6f092948c904c0494651cb7dc2499276e3ce124a925f1080924c979bc40491a43f0320248b24b31ee1243911fa7f091c4908140048d249f60dc246528bfb10123191e74d0091649d9917848aa4b4089c2453230581e12269028cf80912c865a400488e443913c24392832950121a94a44bf090cc897f800485a45e705c242b2046e701213907cc2f0907496cd2404836495010024172244ebe120790008c0082f3000348041758001a4020b6c000d201057600022f0827b0b2b0803d814b400401e6426e25300eb060ccdc0075431f61c383a9192d39fc1d44c6431600ea160f8b70071291257c3834c1cae87e01a50e31c0ee0d247265f28069139b6d4783485d7692601a30e6f3bee0d1471b0507068938e78d403445c2dcbc01a18e0bf1ee0d0a70d5cff0684b8d0bec03419cb2de1c1a0ae3739900d03707566005e5987aa6002ee109ca6a016d0a5800ce0b6453d958805b12b3991382d85519a6c015c063735200abc40a6100055d212f48782ae50d9d43c1570c2048d00ab464133e8055930a429f82ac88d3c0fc1562c86b5f00aac60a610005553110b9382aa5811efdc154cc1d79ce0aa5615ba100551b22124c027c20a6083c13d10b436b009e485ca8e704f1404e6b3827860a77b5c13b10572e0e09d480e025004e94020bac0274604ddc8013990a7ecd009ca820c58f04e4c245f538271a045a160138b04b860009c383a50f804dc42a219b826d2032b81c136500914fe09b182dd2ef04d640eaddf826aa08995201353071a16009a68310c4f04d2c1ef4200268e089a2801339034e4ce099a80a93a804ccc22f4380265a0133a9c132b052827e099380430a704c740a8ea0026360a1145c131700984ae098780ade1003dc20392c001da143e23c00ec8ad0e2fe0762554025003b0a9fba7f81d80c8426400dc068402c006bc44e15d8035d231da0b81ae502b6ee00d70c12279006b465abef803593034e1001ac88d0009c0d62cce381e06ac61faed00355307833801aa581ff6000d4ccba514006a56676d9f0351b141f8c019c88d325bc0bc065e08be05bc434fc9802dd209150c016e5011c6600b6444799a0057223d015002b62a3ecdb815a9524711c0ad2a054c70056653fe6c802b2a9486800158d49a0c9c0ac461c1a3005613675ccf02ad0dfd793814e848a6efc0a70e62be90053470616ff0299395f64c014c5c180d400a58e4ab67e052a70b642f0294b8b3df781499c55f1400a4ae1e066005237310617028e38485f001469cea201c0a32e6efa9005167189c80028ab8990578144dca0a45c0a1ce826700050d7097c280285b8dc0eb8141dd389e1c09e442a5cde04e23221d58027098b15ac0136846aa9c0097428d8f8004b320ccb3001f01b8416780ef10fee8fc07748c1ed8003b94125ab801d9146b97800e6852f0b3c06e44ca5e1e036c52e107801b528bd37400da54b95ca006cca4d2b0e0365501573f01b1a80550000d88ccf75fc06c27005920035a1816fff019d095498400ccc8cf81e005e4445f4d002f09038f1701744812aef80b9244a35fc05c5214ccfe02e231d86df0170c9f76ff80b84c92b76005b422b8bbe02d8910cfaf016a480310400b4a4379b4005a323b12c002cc90c7c18016548e165f80b264394bfc058d236525002c5919be980161c9a9f8780af90294d00057a84c40be02bc637bb90015da19650f80ae994637800574354608002b960c9b2f015c4944bbb80ad98878c00056ac0673fe02b494d89df0159b0f756000acc83ae3c0056521d842e02b190092d70157325da2f80ab581d729c0559207a87002ab60970e0015548892cc00aa64dd4a60054ec09bf6e02a690cc2300152c86001400a8e417dc200539213da1e029a911b25f014cc837f4400a5a41ce520052b20ae4c002939061cd00147482b9d400a3640dcbdc051724cfe5e028796393e0013d08059ac009e242a569c04e9297c4fe027320b15570139480706c009c6435385c04d921656be026a90889100134c8051af8099a42f4a8004cb209bb800263966e1e00131981028b809724413e8004b521e714002599104fa0012b48595af80956435eefc04a7211a470024e909bc2f0126c811ae40092e42e7c3c048f2313b60023c904a5b7011d484da7b808e640afa7c046d2092960023590d32880119c83244c008ba434af3c045b21fd790022b91299170113c8b0f1f8087a41c2d20043b21bf48e021b909dbb0010bc864c280083e53f2d2003e448adc3001e2342a11000f0983df3f807828b07b1c03b4227c58001d0a0bf8b000e4522f6af807128b9fd000385447139e01c1a0e2b3800df20231b3806f5164ad3c0376872ab8001ba16281a700d9934729f806c288da13c03514b8bd0001a4a344ecf00d15293d90006868a1c9000331485ff600194a2aaec000c951cfa678064683fa30003194f1da7e018aa12bb9000c4d1c52ef8061a83b5bc0030b4ad5d400183a15d52700bd084e998005cc9cfbe4002e14274fb0016e52b53f800b6a8e77bc005ad4dfcd7c02d145bae4e0167505767000b2500026c0058cda812fc02c549588400161a8e7dbf00ac5018f68005528fe2e8002a5463ec1e0151a681d0000a652f86d00052a87e8e3c0293473eb9e0146a0e904000a2d073b480050e80ad9dc0278e192070013a70e1fd8009cb903b80004e2843d63c026ce0d5dce013573549cf009a5081f5b804cde870c0002654b5bc5e0131a10d698009738adc6f804b5dc9997c025941d3d30012b745c74000955293e88004a6806eae0024ee0210a00126a0b249f0092d3602978048e83f3280023ce071e7e011d73fb050008e501a1380046de584fbc02354b144000119a0ab76f008bb9ce05f8045a8a5b580022b451be3e0113a01e0d00087bc28a300043aa04597c021b421e0a0010ba11bc900083d33de33803e8482bdbc01e6472364000f0a36ea000074504fe3800392988329c01c6633ca6000e2a12068f0070d24a3ef8036284cbc3c01a940fdca000d2a1f7adf0068d1d66b0003328e3a08001954309c5e00c9a2acc3000635395bb7803168089a3c01874011d0000bf439da30005c517dcc7802d28f828bc0165496846000b1a53da3f00565017bb0002aa83cbc7c0153465be0000a6a23507f0052d1915bf8028e854e1fc01394454e40009aa4bc370004cd11c18f8025a8d82800012b46bad1e0093a021fff0047508f65f8023689b643c01174ac6e400087a4c41ef003c5019457801d288cc27c00e54aadc9e0071a16ce0f0037a850fb7801b2819abfc00d5443e2600069a21f69f0033519be980019688caac000c74303220005ca16d260002d54259080016695231fc00ad4f0e0400055a24fc300029d13c3c78013a8ca313c009b4a9a3fe004ba0c08b00023d2774c0000f284efd8000754ed311e0039a4c0500001b52027bf800d68ec9d40006740fed7e002ea78ac800016d1416b7800ae8098f00004f446325e001ea65aadf000ed1e3d480006e880aa3c002f431e400000fa
set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000000 in
def check_nxyyA : Checked (transition true ((sxy).take 862) sxyyA) := ⟨trans_eq (by decide +kernel)⟩
theorem nxyyA : transition true ((sxy).take 862) sxyyA := check_nxyyA.valid
def sxyyB : Pairs := load 25 23 942 0x77cefd2420507589fd24103010ab1d2406113c8dfd131040b3d41d130820cb6ffd0a0830cdfa1d0a0410ec621d054420025e1d02c2100f8a1d020a30549c1d02093011cf12082e5008bf12082d5033a312082b5056e11208275066c9ef6082115bf5eeb21040946c0eb208250a260ea988324c1beea984102e45eea504218969eea2a21140520ea105203da70d24285013ad0d24245001c4ed2422500502ed2421507c960d2412307efe0d2411318cf60d139040f0590d134c3084d9ed13144023f5ed131242ae800d13114049bded13092075a80d0a483187ffed0a26208b280d0a0a303f3ded0a0930b16bed056420e7b5ed055311f1d40d0545203726ed02d2100f420d020b31366e0b690830e7e60b69041122f6eb64c42134fd0b628210bf34eabc842002c50aba6210a5edeab21440607eeab21241071d0ab211400b710ab209214213eaad0420198f0aaaa2115eb5eaa9c831d717eaa9a6219a8f0aa98a3213a0eaa989328b720aa6a21185f20aa5242199e90aa51310b60ceaa5052091970aa2b210fcbce9c85860eb87e9c8546020e309c8526066a709c851607ec2e9c84c6065f809c84a61153409c849607b2ae9c84662033109c8456123b3e9c84360866ce9c826407a7309c8254007de09c82340045e09a72850305de9a724512d91e9a72250de4209a72151174be9a69c409d07e9a69a41174c09a699421f1409a62c506a0c09a62a52dbd7e9a629506a0c09a626516d0be9a62551d10809a623513b2ee9a61331156e0984174144f0e76908314062e769041074d90764c42069c6e7628210605006bc842077b906ba6210e82b06b214419bf906b2124325aee6b211405ee706b209210995e6ad04206a7be6a9c830102206a9a621058606a98a329f2206a989330803e6a6a21076ed06a52420fb3fe6a51310f19006a50524f5f5e6a2b2102c5a05bc8422248f05ba62103092e5690a309c3b056909313b87e566821152bd0564e421df290564d3133862e564c520ff1c056292109296e56242103ffa05242c50016b05242a5030dae52429500755e5242650251e05242550a4030524235020e1e52413307c8e0513944047a9051392425548e513914110f705134e30c620e5134d30f23be513164026dfe5131540c573e5131340bceee4e24210fd5303bc8421b9c2e3ba62103f1603690a308db7e3690930d97a03668210a49ee364e421df28e364d313e6810364c5219f6ae3629210ea1803624210ea1802e24210862b02bc8521af2502ba7210004302b21640f81302b21540624002b21341951ae2a9ca32191502a9c931d71802a9a721de8fe2a98b31af29e2a5252084a9e1e242107c8fe1d240625af9e1d1305079d201d0a04472bde1d05431af3801d05061bfe601d04861a35de1d0446269e1e1d042601097e1d04161e559e1d02c243ca5e1d024400d9001d02242109001d02141776c01d017103743e1d00d21eba8e1bc8521bde5e1ba72100e82e1690b30ae1de164e524382e0121708246fbe1216882f982012164846cc9e12162806bd3e12161812951e12158826e5be12154800f2401215280555de1215181b13001214c83664c01214a822e91e12149825e11e12146809bb001214582b38201214381e04a01213882e013e12134801a6de121328031dbe12131816783e1212c804b73e1212a80efdc01212981e8380121268192cbe12125822adc01212380bec401211c805b2fe1211a800413e1211982ff54012116807c63e1211580c637e12113805357e1210e81713c01210d81a8fbe1210b80d1bfe1210781bcc3e1209c623a6de1209a660ea001209960a9b9e12096608e44012095633909e1209361437a01208e623423e1208d60222401208b610d4401208760642801203741fe2800f6104154f7e0f60821577800eb2057471400ea9840701800ea503069f000ea2a259203e0ea2854aca400ea2453f2d400ea2252de73e0ea21509d9800ea161069efe0ea1230e0a800ea1130340400d25060ad97e0d24860c26800d24463ccd000d24260c773e0d24162d193e0d138509a13e0d13454c0ec00d132508d93e0d13157a64c00d0a440fbcc00d0a246516fe0d0a140e6efe0d0586674d000d056315d9fe0d05530e187e0d054601797e0d05260fe23e0d0516119f800d04c61bd9fe0d04a6180ebe0d0496283b000d04660a32400d04561fdec00d043610edc00d02d203113e0d02642479800d0254086f000d02341676400bb8830ac73e0bb8414f69c00b69049ab9000b64c35a44c00b6282c936c00b615122e5fe0b61443bab3e0b61242dad400b61141f2d000b60922467fe0ae04208a33e0abc831f44400aba620e03fe0ab941176a3e0ab8a30c1c7e0ab8932444600ab285363dbe0ab24512fe7e0ab2250a62000ab2212484000ab21510e9c00aad031119800aaaa23f553e0aa9c40f2ec00aa9a41a41fe0aa99410b9400aa6a234b1fe0aa52300733e0aa5133e35800aa36107aa800aa2c525827e0aa2b20754be0aa2a52640800aa2951f78be0aa265052f7e0aa2550179fe0aa23515ce800aa13329d55e09cb072a6ea009ca8741289e09ca47350d4009ca2714bcc009ca1716524009c98712e47e09c9472aa6fe09c9272e2f8009c91723774009c8c71a893e09c8a72f833e09c89724d48009c8671dbdfe09c8570f6c8009c83724c78009a786267e7e09a746267e7e09a7262bd20009a716140d0009a6c600c38009a6a62b62fe09a69618540009a6661aa87e09a656154a8009a6364b9bfe098b875d4000098b47380b00098b272c927e098b17157a7e098ac70e2d00098aa72aa980098a973c70fe098a6736a800098a5743cb7e098a370fd27e0989c71484000989a70395fe0989971a2bfe09896704217e0989570893000989371105000988e703757e0988d71215800988b701e9fe09887712a3be0984e506b6c00984d500fc000984b50719000984756f7dbe07b8839d960007b841781c7e076904947ffe0764c3100efe076282bf5d3e0761511468000761442dbbc00761244810be0761142babbe0760922c79c0076042379d3e06e042059b7e06bc8344b07e06ba626f217e06b9412f804006b8a3519f4006b8932c381e06b2851cbbbe06b2454fcfc006b225465e4006b2213872be06b2156c8e4006ad032a3c7e06a9c42f1e8006a9a40def7e06a99459c3fe06a6a274383e06a5234e737e06a5132c298006a2c571da3e06a2b20c617e06a2a5070c7e06a295076dfe06a2650bef8006a255018b8006a235561d8006a1330b357e0672212c79c005e042230e8005bc83670c7e05ba628b727e05b94142284005b8a31acac005b8933ac88005b2211b82be0572214c80de0569441b29fe0569242910800569145462be056682480efe056551463ebe0564e30c69be0564d31917c005635122d77e0562924c277e05624214e7000561640e3a7e05615409b14005613434affe0561310702be0560520ba0200525860ae9be0525463ee05e0525262718a0052516263c1e0524c600ec3e0524a634ee000524961614be052466191f0005245632e87e052436169ac00513c508e4800513a5188b000513951a063e05136511e0c0051355305e3e0513350674fe0505c607093e0505a631c4000505960327fe05056604e2c005055617853e050536025b400504e62041fe0504d60994800504b604c7400504761cd7be0502743bc54004f2213f24be04e24255bfbe04e131148c8004e052cf0e3e04b3210311c003e0422b944003bc8303b04003ba6229240003b9410429c003b8a30f188003b89315f7be03b2214b79400372215d9a8003694431e9c003692405dcbe036914001a3e0366824005c00364e30630c00364d31917be0363513e0c800362925706c0036242185bfe0361641739800361540140be03613482f200036131010640036052133a5e03332160ad3e02f22196322002e24282f20002e13101064002e05241ec8002bca328519e02bc9304ecc002bb4141ec7e02ba72031c8002b8b30e1efe02b3212f1b6002b2c52dcb4002b2a58e6bfe02b295461b0002b2650268c002b25502300002b23512a3c002a9e42e200002a9d42063fe02a9b422e6fe02a53312a3be02a2e506b6c002a2d500fc0002a2b507190002a27511a5600273213597be02625282f3fe01f22168483e01e2427b743e01e1310f963e01e0521dc2d001d2071a928e01d10748ff3e01d08742c0a001d04722766e01d0271f911001d0170dbc1e01bca31115be01bc935cfe0001bb4150c44001ba721ebe7e01b8b35ad58001b3214f6dfe01732100bf200169640b963e0169540b21fe0169340639000164f3109c0001625208f4000161741eedee012e09031000012d0923319e012c89629080012c494e33be012c29308d30012c19837430012b091ed4a0012a89a362ee012a492554e0012a290e4ff0012a1923403e0129891be89e012949825a4e01292921d3f00129190facb00128c92571c00128a90f178e0128996c233001286954ac8e012859204650012839a5119e0127095965200126891f967001264917970e0126293aa67001261915cbde012589062f70012549220ec00125290692f001251902bf7e0124c90b0fd00124a907ae7001249914e5de012469148e8e0124590516c001243912016e0123891dc04001234906227e01232935698e01231908dfd00122c93877100122a922bafe0122991b2ee00122690abe800122593f9fce0122391ca8000121c92c55200121a91e622001219936b4be01216916abfe0121591f93300121392c8eae0120e92c85000120d9395e1e0120b91eae7001207907563e00f60505a13e00f32114c45e00eb061f67fe00ea8636ff9e00ea4627420000ea264bc40000ea1601d4be00e25201c1de00d30717cec000d2870382d000d2472550ee00d2274435a000d217096de000d18702c78000d14702d3b000d1270439f000d11756192e00d0c738b2c000d0a70c3ef000d09711a09e00d06733e32000d057404d1e00d03744eebe00bcb303ecfe00bb8438d4b000b685120c0000b64529b17e00b62504f13000b6151ed66e00ae030e8d7000abc40aa06e00ab941dc32e00ab861cbe6000ab46045e5000ab2607d9fe00ab22127c8e00ab16120bee00aac62b2f0000aaa614542000aa9601d4ae00aa6624da3000aa5649339e00aa3628009e009f08432d7e009e88286d7e009e480082ee009e286cec30009e181a03fe009d881f68d0009d482d5be0009d28231f6e009d183622f0009cc81cd26e009ca81c1940009c982d36e0009c684c24ce009c58011550009c3807e8fe009b8858c5d0009b485cfad0009b281ac27e009b180a50d0009ac83ae300009aa815984e009a983f5dae009a680b90a0009a5867b12e009a381e3e600099c84ce86e0099a80805900099987edfce009968093170009958219d2000993814b2a00098e827861e0098d8398d400098b82cc9a000987834c2ae007b84467ffe0076850318ee007645376fb0007625041d5e007615138bd0007603267b7e006e030c868e006bc406d20e006ba423ccc0006b941e0fce006b864284ee006b463309ce006b26085eae006b2255e350006b16081a80006ac61a6aa0006aa61f2c7e006a965ec7e0006a6625573e006a5600f200006a36038afe006722138bd0005e03240e10005bc406d20e005ba414a1de005b9402015e005b22170950005722228f2e0056c50123000056a5100e2e0056950b5d1000566506b6fe0056550cdcf000563503e1000056230fbffe005613019f4e0055a118d7300053a11244de00538712ca4000534744a9a000532716085e005317427b200052c70ac5de0052a73d3e9e00529700876e0052675283be005257204f400052373270400051c757799e0051a736871e0051970a0dde0051670ac5de00515748a9100051370f57600050e72cc2700050d700dd700050b728a29e00507711aa7e004f220e4a20004e230556de004e13029a5e004da1029a5e004ba1254b80004b321e3a50003e03333530003bc42f482e003b940e3750003b220bfa2e0039a115977e003722289db00036c50620600036a5243bf000369520b80e00366501b99e0036551418ae003635128d10003623262e1000361308f49e0035a108c1300033a100de0000333220e4b0002f2227abc0002f090e7d20002e89193160002e490a977e002e29128d10002e23337bde002e19262e10002e13006210002da10315e0002d8908467e002d4901d9de002d2902cec0002d1915285e002cc93871d0002ca92cbbce002c9952423e002c6940dbc0002c5918b5e0002c3913376e002be407d9fe002bd4b015c0002bc60f4a70002bb4587abe002ba608f49e002ba161b7fe002b9628b25e002b894fc27e002b66565dfe002b5623e23e002b49e34800002b360bc700002b321f6e2e002b292e8e4e002b1906c1c0002ae6002640002ad615a36e002ac9033500002ab62beb6e002aa93056e0002a99354d7e002a764bdd80002a693282f0002a5908802e002a392231f00029c91ec7800029a904496e00299945bee000296923725e00295931b8b00029391a6fae0028e9384dd00028d9272dfe0028b95c648e0028790bfa2e0027a1295ee000278924ac9e00274908b7fe0027321a913000272912bc0e0027190376700026c95136ee0026a914204000269923f2100026690ed37e0026590943d000263932c7ee00263312998e0025c933c56e0025a900a7000025993c1d100025690ef79000255928121e00253926a1700024e90edf4e0024d9400cc00024b9314afe002479393a400023c919d1700023a91e575000239976b1fe0023691d7f700023593bde400023390477c00022e96308be0022d933aa700022b90a30600022790bf9ce0021e91832be0021d954bffe0021b92177f00021792f04400020f9075b80001f2237453e001e2337453e001e13061ebe001e0a0f5530001da10ad220001d0a081f3e001c8a16cd00001c4a13c79e001c2a014a00001c1a0dbc20001be41fd6be001bd42dcf10001bb40ecfbe001ba11743de001b321520c0001b0a0687e0001a8a205ede001a4a12d900001a2a08085e001a1a178dfe00198a19397e00194a039ede00192a148dc000191a182b800018ca1750200018aa16563e00189a07edfe00186a1273a000185a0719fe00183a0f55300017a113eb200017320ddfbe00170a0059700016e50c90ee0016d50dc5ce0016b50ccb2000168a0ed890001675083d3e00164a0d2d300016331d936000162a0e087e00161a06894000158a011f5e00154a01e2fe00152a00c39e00151a0fde5e0014ca11f87e0014aa1668e000149a0a70a000146a083b7e00145a18f23e00143a290cbe0013c70922f00013a7590a300013970466e000138a142a8e0013670af33000135710e28000134a5d4dbe001337181dbe00132a03e09e00131a19ee7e0012e71352fe0012d700cd000012ca0bdf5e0012b72092be0012aa07cea000129a59c8a0001277066ee000126a106c4000125a2c9e0000123a1eda000011e71719be0011d70884a00011ca2386e00011b711a7600011aa0d73de00119a08aa5e0011770774c000116a06c03e00115a136fc000113a0c5dfe0010f706bb1e0010ea0a579e0010da1d62000010ba39d57e00107a0331fe000f0a111a9e000e8a07bdbe000e4a1be6a0000e3304cdde000e2a26f700000e1a0fb9c0000d8a0868a0000d4a032980000d2a2324de000d1a0cc1c0000cca11631e000caa0cc9c0000c3a0bc700000bf4002b7e000a3a28073e00093a0e53200008ba09528000087a0629000006f53afd3e00063a042cc000053a0652200004ba3c4ec000047a11bec000033a2686200002ba281dbe00027a2af53e0001ba2d9d2000017a22aabe0000fa
set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000000 in
def check_nxyyB : Checked (transition true ((sxy).drop 862) sxyyB) := ⟨trans_eq (by decide +kernel)⟩
theorem nxyyB : transition true ((sxy).drop 862) sxyyB := check_nxyyB.valid
def sxyy : Pairs := mx sxyyA sxyyB
theorem nxyy : transition true sxy sxyy := trans_split 862 nxyyA nxyyB
def sxyyxA : Pairs := load 24 26 436 0x1a43a0414800069090417403dc67c3a4814233f280e89841738bbc3a140c7723b00e82a2149823c3a0a1415ffcf0e8245057c2e03a08940ad1df0e8215087111c3a058430eff00e81230031f7c3a044c3018e7090b87044de40242d1c2e201f090b27079c3c0242c5c414b6f090ac703ebb40242a9c579990090a9709be11c24299c082e00090a5711e4de02428dc3734e00909c7072b1dc24269c00f890090997044ddfc24259c01b1ef0909570dd87802424dc2071e80908e707238dc24235c6194e70908b7009f71c2421dc41d0d80904e5002d0402413543aa48f0904b50c257c02411d42d7c5f07b083003897c1ec104ae89a807590429feaa01d530c045df007528200463c01d454417be800751441dad6fc1d4490d8b9e70751140bd7b401d424843c76006928505f787c1a49140e864706922501a1abc1a485448f60f0689c40c25d401a26902fce0706899403336e01a148c87aa8806851313f33a01a0b14acc96f0682b205d25a01a0a9454cbd806829510c755c1a09943f63f806825507fe0601a08d435954706813301130fc177108dd994805b483348fa9c16c988e375c005b141050ba9c16c28c55263005b09312d127c15c0842f34b7055e420d797dc1574c424e638055c52176c89c1565102376680559240aa4c4015645039bc3f055682071213c155544dbc8d70554e318cfd5c15534c6661880553510eac300154a4832749f05516414430601545507284b8055134102e22013961815ac7f04e5460f3b0c01394980d4b4f04e5161fe0d9c1393183ffb4004e4a60d1b90013925864c8a804e46607e7bbc1391589178b704e4362264c40134f1432289f04d3a5161187c134e5433bb1f04d36505e0d80134d544f7d1004d335042e2e01317183b3fb704c5a60556c3c1316585bebef04c566067cd00131558153ad004c5360aeb0201313981e7fb804c4d603e2d3c1312d82ebb8004c4761669e201309d099190003dc42279e9fc0ed20cde23f803b2622ffb2dc0ec5041e2a5f03b0a30cda29c0ec24c1bae7003b021153e3fc0dc084252790035e4232d1ebc0d74c416a580035c521c1535c0d6510bab7f703592428cea600d645013439f03568213da7600d538c7cc9c70354d3403543c0d4d44a72bb803529227b85400d45906cfd0f035154224437c0d44d0711cc002f02110fa1c00b790825deff02dd3120cf97c0b71480567a702b4a3144a4fc0ad24cc7d3ff02b34107472a00ac9c8c268ff02b12103dd8bc0ac2cc21fe770292c502973600a4a941e4f9702929524c53800a499404c53702925509d4b3c0a48d41a4d800289e400fc03c0a27504b17570289b4064743c0a0b9440f40f0282d518dcd9c0a0ad40b67ef028275265601c09c48413727001f0212ed946007790873b6a801dd312690e5c077148261e4801b4a3077254006d24c83691001b3410a407dc06c9c9499e0001b121136384006c2ccf42fb00171210e980fc057948aef4b8015964172e0fc056550e50e3f0159347cbb0e00553cc191248015174388329c03c4841471cf00e906087358003a21863966f00e84620fec0003a0981d48df00e8161aaac7c0379480e66b700b4b3100073c025c205aa9a000968807acd7c025920688b8000962817501bc0258609668a00095880af7840025520da0cdf0095280fdcc80025460023ecf0094c800a7fc00252a0e1073f0094980db117c0251a02cbdb0009458161f4400250e0ea6d0f00938813b4ec0024d2017403f00932833dda00024c610337a00092c805c96fc024aa05330bf009298384253c0249a0a19dff00925822eee000248e0eb8a9f0091c8447f8000246a07828af009198397cf800245a0036a7f0091581737b3c0244e056aa5f0090e83b8ac400243608190100090b8420a1bc0241e04e30200082f50635efc01ec108006df00758517ca88001d514f8391f00752516b4dfc01d45413843f0069862d75f4001a518b0e12f00692607ee98001a458f199100068c63ee6e7c01a2989dc00f00689604c2f7c01a198a477d0006856102c8c001a0d870bb9f005dc3029d700016d108857df005b24165cf80016c5133b7800057021f0520001578c5c96a00055d324012bc0157142e6f800055a53547f8001565413afc00055911199800015594599a200055550913bc00154d42133a0004f872ba8b7c013d1cc36c40004f273e9b2fc013c5c132f6f004ec7381f1fc013a9c284080004e97186e4fc01399d371b40004e570ffd1c00138dc907d30004dc7368467c01369c3eb8c0004d9706576fc01359c11cf7f004d572368ec00134dc60f630004ce736cf93c01335c87c1d0004cb729282bc0131dd07dc90003dc31f3484000ed107d6300003b241b181bc00ec511bff7f003b024512a4000dc084f52800035e31636f0000d74c937bd00035c512a748000d6941d71ef003595243f37c00d645594caf003565027148000d554d917d00035353d53a0000ce455d3cbf002f021264bfc00b78c0fca80002dd3072830000b64452ff1f002b91302148000ad908fe2df002b540fbcefc00acd0b3f100002b1239f23fc00a7195ad5500029a62822e4000a65886e0200029662709d7c00a5584ef18f0029361009c7c00a398c148bf0028d629d5f4000a2d8fdbd3f002876371e33c009e44e1a5b00027120c4e8c0007c09ce55ff001de31cddf7c00774c17921f001d9131692bc006e4524004f001b640d17d80006d5075acf0001b3481bc8fc006c482e30600017912c14500005e202bb4c00017480d22ec0005ca096547f001718716d3fc005c4898cd3f0016c81cfc07c005aa04a037000169814881400059a0d936f00016582adc93c0058e024597f0015f30f6e74000579496714f0015d5090c83c00572070024f0015b5218e93c0056a002a0cf0015980cc413c0055d4d3f29f0015680be10fc005560e469f00015381c5da000053a016fdcf0014d80d5e0000052e01a12900014782341ac0004f2045532f0013a803baa40004e606fb67f001368378587c004d608684e00013380324ac0004ba05605ef0012d81967980004ae05b5340001278222a5400047a01de3500011d8409f7bc0046e03a2af00011780860c7c0043e1f33080000f919ddbf80003c493e55df000f090aa3800003a255f3fa8000e4921aaebc0038a41907d7000e1927632000037cdb2fce7000d8921d236000352539e850000d293e879e0003465973697000cc94c5dc800032a4071ef0000c9938afe7c0031a42877a0000c594d1613c0030e59b57a8000b890bee180002dd03c7777000b4909e2ee0002ca43882a7000b196787f7c002b24df255f000aa928e4080002a646ada88000a69105337c002964880eb8000a3919f27fc0027985dcc000009d68c8ee00002724ca86cf0009b64152d1c0026a47f27580009991f1da000025d937df770009695ffd77c0025642ec7980009392d1ab400023d93c5af00008e91287c3c0023644d2cb70008b96ad01a00021e4fb2490000789160613c001d24dd23380007291cf6d3c001c643658600006c9048097c001aa4b046f80006990a105200019a4dbd2df0006593df83e00018e4964b400005c90074b7c0016a4435500000599218f77c0015a4076d5f000559364777c0014e42c405f0004e90958220001364c4104f0004b933755200011e61966af0003c91acc1dc000ea4b932b700039903805e0000da5fe5ba00003594e05c1c000ce4c50e500002e93ae88e0000b64e6b3770002b915d39fc0009e4d2d8600001e92cff97c000765a02a600001b9037237c0005e553901f0000f9
set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000000 in
def check_nxyyxA : Checked (transition false ((sxyy).take 497) sxyyxA) := ⟨trans_eq (by decide +kernel)⟩
theorem nxyyxA : transition false ((sxyy).take 497) sxyyxA := check_nxyyxA.valid
def sxyyxB : Pairs := load 27 25 447 0x301d7e89c8420ac094689a621093fa8554e4210a69c7cd390a30235c7cd390930c8c804d34e4206d1504d34d311174bfcd34c520fd227b54e4210034a8289c8520959fba89a7210d9cdf8e921040d9cdf8e920820b8b4f8e898831a26a00e89841030abf8e8504226d5300e82a2116a9b78e8105216a9b7890417430b62f87590830b043f87590412741ff8754c420b518f8752821113bd006921440cc5f00692124084a70069211409e61f869209227e2e00689c8306d78f8689a622fbecf86898a30a248f8689893241dff868524238b5ff86851313183f006850520a7d9f8682b210c43c005b484243d43f85b26210d497f855e4211372ef85590a300a5cf855909322c64f855682112cd200554e420b5c1f8554d313bb6e00554c5214c13005529210e0daf84e42c5065e7f84e42a50b970004e42951b951f84e426520898004e425512aa4f84e42351db2a004e41330aa63f84d394413740004d39240927bf84d3914147c5f84d34e3098c5f84d34d31ca6af84d316413ce0004d31541cd3b004d31340ae6df83b484231c6a003b2621125e40035e42138acc003590a314f960035909307827f835682133cabf8354e424c9fef8354d310b48200354c52243f0f835292104640002de42120850f82b48520a0f6f82b27210732af82921641261cf829215415c13f829213421b9b00289ca303e08f8289c9314de300289a721d655002898b301578001de4211f283001b48521c1d1001b27212a613001590b34e83ff8154e5206145780e92051cf73780e898405f03800e85035cb3c780e82a21a155000e8285144c1000e82451345cf80e8225223d8780e821510078780e816146a9df80e812303e02780e81133897940090b8723ab778090b472d6b4c0090b2740b5478090b170cb5138090ac723f3c38090aa7024b478090a97144a380090a673523840090a571dfe2f8090a37102a4000909c724d3ab80909a700fc33809099715485b809096706bddc00909570299a400909370cf65000908e7238a1780908d737c8d400908b70643e400908771f743b80904e51ee6e780904d507d96b80904b5101c6800904751c0038007b0830bcb67807b04102f30800759044eb23780754c319ec9800752823cccd800751515d32df8075144629ce000751244edc7800751140861f780750920023ff806928512269780692451647b800692252219280069215044d2800689c417f88000689a41ec8b00068994b786400068523010ed780685131d98df80682c55b8b2800682b204390f80682a5257db8006829509ba08006826505826f806825517e78000682350ea3200068133041ca0005dc420c2960005b4839a475c005b2621e4754005b14105886c005b0a32246b7805b0933ea1ff805702111bf340055e42200e2b8055d311180338055c522edaf0005594422d8ff805592415b9ef8055914341bb0005568215b18380555510a899f80554e304662000554d31902f780553513c4caf80552921c183400551641c507f80551544f52b380551341b635f804e586205cdc004e5462c3f77804e526212a6c004e51650dcec004e4c6224c9f804e4a62f1afb804e49607f73b804e466304867804e45646b8c4004e436491027804d3c5006410004d3a519ec50004d3950cbad0004d365295e10004d3553c2777804d3352fb187804c5c63c8768004c5a65f1580004c5960154c7804c56619635f804c5562a765f804c53613b430004c4e62eca27804c4d63f5857804c4b62bde98004c4760df178004c27490605f803dc4227c0c7803b4838ec0a3803b262095704003b14100a89c003b0a31055d8003b0932f1080003b02134f75f80370210f96ff8035e421bb9e40035d3101d1fc0035c521ed0d800359440394580035924088198003591416a2f800356822494d800354e3911bf800354d30058700035351834bbf803529232a7df80351642494e780351541ed06000351342f1080002f021079b98002de4209f843802dd311e6064002dc5276eabb802b4a3043fc8002b49323ef3f802b3413d4f5b802b27219c05b802b1210f474c002b0b327b2ec00292c518892b80292a544fd2b8029295385dcf80292650385f4002925514913000292351e4d1000289e418915f80289d431c44780289b408d36400282e51d631380282d50ecaeb80282b51555540028275124ddb8027121157860001f021159b2b801de424821b4001dd3109f2ac001dc527050e4001b4a30d4848001b49307eb37801b34131c8a4001b27240c960001b1211f87ab801b0b340c96000171211b39a00015e5235b9ab801596415d2e0001595460e6f4001593435051780154f31a4c580015174558487800f12129a6d8000e906020110000e88601be78000e84602d55f800e8261b33c0000e8160ea63c000de5201a1d0000b4b305042780097082410e0000968849f70f800964820c06000096281951d800096180cce80000958804c18780095482f4bc000095281843bf800951843330800094c87c387780094a8272aa000094983b381000094683424a780094580c8e7800094382b87578009388216f78000934800f64f80093283144af80093180aaee000092c808921f80092a82ad61f80092981e0488000926866c3b0000925815d1af80092381dd6ff80091c8213c4000091a82400f800091980c60ff800916821cec000091580461f80009138319c3f80090e82074e780090d821980800090b81ac13780090780ab51f80082f501d8800007b042850af80075850343af80075452c22e00007525168cff80075150733ff80069861bfac78006946256157800692636b4df80069161149f780068c603b46000068a60e714780068961363c00006866135a07800685606d477800683602b5300005dc348541f8005b442ad8600005b245bbeaf8005b140fa880000570201f84f80055e309fb0000055d33b45a800055c526052f80055a51343ef800559507d72000055910a6eff8005565065eaf80055552805e8000553516604f8004f873167300004f470ff5300004f272f83000004f1707e4880004ec714582f8004ea707b93f8004e9708808f8004e67022e700004e5702b6b80004e3719cd578004dc70dc9300004da7335d8f8004d972db5700004d670c56500004d57313f478004d372b6b278004ce734abb80004cd77531180004cb72d8aa78004c779ee2780003dc34e9e880003b4431e25f8003b245a7f880003b140bc41f8003b020d3dd8000370238cabf80035e32b205f80035d3aad0d800035c5705bcf80035a5767bc7800359510d9b000035915712b800035655eb5af8003555772e1800035350553ff80033910bc41f8002f02279e9f8002de316b4df8002dd30d77e00002d910e570f8002b91494c6f8002b644412e00002b5454a9a00002b340547f00002b1225b25000029c64464d780029a64075278002996410d3f80029660c5d90000295695b8a8000293603ca2f80028e6651e5000028d6330ae800028b623614f800287618220800027910f5f280002712055e178001f02054e300001de30a86ff8001dd30b38ef8001d91193c180001b914833880001b644af69f8001b544e38f78001b341a6b5f8001b1223a60f80017911e085f800178802e3400001748179587800172833a8f000017181a6b5f800171219787f80016c812963000016a80a80b7800169809e2c7800166829720780016582e31f8000163806af0000015f331ae3780015e51a881800015d524f24800015c82fda6800015b508887800015a80495878001598351f4780015750443df80015680334df800155823c8378001538216f1000014e819e01780014d828a5df80014b82fff58000147818ac6800013c82704c800013a83b92280001398201bf000013681176f000013581f186f800133800f12800012e827385780012d831f9ff80012b83afe6f80012785f04a780011e801e85780011d806769800011b8053a180001178775ad000010f81e085f8000f9105b1800000b7451ab4000009e61256ef80009d61310f780009b6028c4f800097640370780008f6
set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000000 in
def check_nxyyxB : Checked (transition false ((sxyy).drop 497) sxyyxB) := ⟨trans_eq (by decide +kernel)⟩
theorem nxyyxB : transition false ((sxyy).drop 497) sxyyxB := check_nxyyxB.valid
def sxyyx : Pairs := mx sxyyxA sxyyxB
theorem nxyyx : transition false sxyy sxyyx := trans_split 497 nxyyxA nxyyxB
def sxyyxx : Pairs := load 26 27 230 0x34d45fe89c8421b12efe69c85207c8a8134d3908aaa39f1d2420c5551cf8e920824e0d1fc744c42067cb7e3a1410938347f0eb2108a5cfbf8754c42199f8803490a31a04dc01a48499a1dd400d139084d94378689a62285267c344c5235ac5be1a1490868c2a00b690840de83785590a42a491c02aa72137e12be1390b20a067a009c85500c3a9004e4268076e0c0269ca3061979e134e498aa90ff09a69c80f360784d316614dfc7c1da42138980c00d64291087e9f06a9c843b5eef82921660de8380144e522aa8e8003a4820c5986001d130c1ef06000e8504424c37c0741513133c3e03a0a20d26f4001d049091e6bf80e82286c4467c074092068adbe0242e305e3a4001216983344ff8090b2c139c07c04856610eeb400242ab038b61f01214d802467000909cc091d17c0484d6050140002425b03179c001211d82de52f80904e804fd80003d842435bf4001d641a5cfdff00ea98833e34f8075282831fcfc03a8a30eea98001d4498787c6000d2511048a1f806924815bf3fc034914465077e01a2718dd4b4000d134e6a4170006852403b90000341644f8da0001a0aa0d6010000d04d002dc80005dc421caf67c02da420971a80016c989cb224000b614828bdef8055e42112affc02aca31a3fffe0156498f3970000aad047e4adf80554e434e780002a8b31d2ce40013962844ae60009ca944b94cf804e52a19ef5800272651abf33e01392a81f9260009c8d515509f804d3c82cded000269d41a7f1800134da1eb473f0098b94cbb9e0004c5aa230d0fc0262b51f1718001313aac65fbf007b88424c210003b4840aaa50001d931344117e00ec2911e4780006bc85211e000035946617e90001ac93332a64000d5a0ba5d680006a9c94c45ef80351669b86780016f212c4bf3e00ad290ce58000052590a2e3ff80292a81c38f0001493420bad4000a279949461f00505d137a000001de4253a268000da520982cc0005659a25059f001d2141e937f800e88a83b307c0074252fbb480003a0a88588e00012e1cadffcf800968e716f67c004b2707665c000258b83f33ff0012b1cc44000000954e2f17000004a972e4fb400025338cc1000001295cbb015f800946e981427c0049c7123eebe0024d39ae8d40001265ce932d000092ce46a50000049571c7537e00249b8145d80001239c16113f80091ae2e70cfc0048b7259687e00243b8f12ddf000f60d8244ef8007588ce82400003aa4498a73e001d4a0b4bde0000d315f54ec0000694a7ef84800034955e830c0001a3295de27f000d15468745f800686a060e000002ee26a512000016d1931de80000b64d90e7c000057026cf6e00002af2204b91e00157225c7400000ab501006480005568e67c27c0027c616284be0013d300f35c00009e58251a900004ecc6bfaa0000275608645c000139b266dc800009b9817850f8004dac09d767c0026b626e9bfe00133b536c8c00007b8914d08f8003b462f0f27c001d93461453e000ec0abecd400006e043837ef80035e4f686680001ae48d13bbe000d6a0caa3df0006ad26aba1f8002f02ab2befc0016f261b4bbe000ad9aeac0ff000539474fb0f80029aa89f917c0014b50e5807e000a3a9257a200003e07a3a52f8001de49812800000db34a1af400005e3881e1e00002e9d330d9f800172e173137c000b671b84afe0005aba2fc4800002cdca7e0bf80015e89c9b87c000ae706410fe00056b8047d800002adc85887000014ee38162800009e705af23e0004eb8742a2000026dc88c60f80012ee39da1800008f7cfc38fe0003c4238b2200001d22af8a900000e50345be0000071809229fe00036403a37bf0001aa1ec76500000d30b2ea87c000668454cb4000032c2c9115f00018e25c69b00000b9071c30000005a829076be0002cc45b173f00015a215bfff8000ab0402c500000538403e14000027a82c42c000013a11eee3f80009b045c5b7c0004b87611dc000023c20138800000f209075df8000750edcdd800003982c80ffe0001b41da2a3f0000d614189cf800067050ca5000002e854d2bfe00016c10cbabf0000ae0f7938000004f065a88fc0001e816b79000000ec079425f00006e1981c9000002f00ed3cfc0000f8
set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000000 in
def check_nxyyxx : Checked (transition false sxyyx sxyyxx) := ⟨trans_eq (by decide +kernel)⟩
theorem nxyyxx : transition false sxyyx sxyyxx := check_nxyyxx.valid
def sxyyxxx : Pairs := load 22 29 76 0x351f72ff44c426a3ee5f759084d47dcc0d13909a8fb97d390b3351f7300744c411ef5e00e8504584f87e1d0518f85c8803a0931613e1f8485ca3e17220090b54584f87e1215a8f85c8802427511ef5e003d8426a3ee6007590a7d7963e0ea989a8fb97c1d4521613e200349463e1721f06924cd47dcbe0d139047bd7801a0b308f7aef82da426a3ee6004e590d47dcc009c9a1a8fb97c134f36a3ee5f8262e811ef5df03b48423debbe052598b09f10003a4408f7aef8074483e1721f00e850584f880012e3047bd77c025a61f0b90f804b2c2c27c40009598584f8800129b047bd77c024e61f0b90f8049ac11ef5df0092d87c2e43e0123b08f7aefc01ec2614736f803ac6e66d2a000754c7c2e43e00d32047bd78001a541613e2000346835ce1a0005dc423debc000b69047bd780015738052c7f8027caa856080004f552ccd53e009dac4a53b80013756a3ee60001ee211ef5e0003b48d47dcc0006b988f7af0000a742c27c3f800bcc500680000175823debc0002db068e197c005763e172200009ec584f87f000f1c10920fe001d3aa158200003971f0b9100006ce50067ff000d5cd47dcbe0019b91980a7c002e7351f7300005ae1a3865f000add2ccd5400013bb51f7300001e7470ed0f8003ae2c27c400006dcc3ebbbe000bb9f0b90fc000f7
set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000000 in
def check_nxyyxxx : Checked (transition false sxyyxx sxyyxxx) := ⟨trans_eq (by decide +kernel)⟩
theorem nxyyxxx : transition false sxyyxx sxyyxxx := check_nxyyxxx.valid
def sxyyxxxx : Pairs := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000000 in
def check_nxyyxxxx : Checked (transition false sxyyxxx sxyyxxxx) := ⟨trans_eq (by decide +kernel)⟩
theorem nxyyxxxx : transition false sxyyxxx sxyyxxxx := check_nxyyxxxx.valid
theorem closexyyxxxx : closed 0 sxyyxxxx := closed_nil _
def sxyyxxxy : Pairs := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000000 in
def check_nxyyxxxy : Checked (transition true sxyyxxx sxyyxxxy) := ⟨trans_eq (by decide +kernel)⟩
theorem nxyyxxxy : transition true sxyyxxx sxyyxxxy := check_nxyyxxxy.valid
theorem closexyyxxxy : closed 0 sxyyxxxy := closed_nil _
theorem closexyyxxx : closed 1 sxyyxxx := closed_node nxyyxxxx nxyyxxxy closexyyxxxx closexyyxxxy
def sxyyxxy : Pairs := load 25 28 114 0x1c8770269c8423490e801a26210d243a00ab2108a230b004e428c18097802721260e43b7e134e420721dc009a6988390ee004d3148a009b001ac8423490e7e0a27211f2ac9f01d0418f9564f80e81047cab27c04858a3a3b7000242a508d7a2001214a846bd1000909940b551000484aa3e5593e0242351f2ac9f0120998f95650006920c6921cfc0344c4a19a14001a14125f55a000d05185d6730006824ca32a78002d8421a4873e015642276cae000aa9886921d00055148511857c0272883490e7e01392406025df009c8a0db3f90004d38c047df7c0269a6288c2c00131641a487400098aa03012f0004c4d0d5f7c7c01d8425004d7e00d64219beb40006a9894013600035148a32a77c015a424beab3e00a4a30bace5f0052498d243a000289c87cab27c0141666afbe40006d213e55940001d021f2aca000096187476dfc004a8c4beab3e00252608d7a1f00128b0b299400009318a32a77c00494c1759cbe0024961653280001233016aa1f8009158f95650000486c7cab27e001d43452023f000d2218d11ff8006890ab5ebfc00342851953be0016c228ca9e0000ab8998cca0000558c05dd4fc002aa615c967e0013c54bac4200009d282b60af8004e5415b057c0026ca3aeb1be001355252d27f00099a9abef900003b089f0fe7c001ae22778ac0000d632e04c9f0006a9866676f8002dc4a32a7800015a48a40480000a6431a240000052a156bd8000028d2160b27c000ee26afbe3e0006d23e5593f0002e30e8edc00001698594c9fc000b2c7cab27e00057325f55a00002b314654f00001558594c9fc000a6c11af4400004e60bace6000026b016aa2000012d8f9564fc0008ecf9564fe0003873c488200001a383654800000c9d1cb4d8000062e0d952000002c76bddb00000153844c97f8000a5cf9564fc0004e855327be0002672bf7b7f00012ba3969af80008dd1cb4d8000038e11325fe0001a71050ca00000cb95fbdbf800059cdd331fc0002ae26fbc80000137472d35f00007389bef20000035c880037c00016ef956500000077
set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000000 in
def check_nxyyxxy : Checked (transition true sxyyxx sxyyxxy) := ⟨trans_eq (by decide +kernel)⟩
theorem nxyyxxy : transition true sxyyxx sxyyxxy := check_nxyyxxy.valid
def sxyyxxyx : Pairs := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000000 in
def check_nxyyxxyx : Checked (transition false sxyyxxy sxyyxxyx) := ⟨trans_eq (by decide +kernel)⟩
theorem nxyyxxyx : transition false sxyyxxy sxyyxxyx := check_nxyyxxyx.valid
theorem closexyyxxyx : closed 0 sxyyxxyx := closed_nil _
def sxyyxxyy : Pairs := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000000 in
def check_nxyyxxyy : Checked (transition true sxyyxxy sxyyxxyy) := ⟨trans_eq (by decide +kernel)⟩
theorem nxyyxxyy : transition true sxyyxxy sxyyxxyy := check_nxyyxxyy.valid
theorem closexyyxxyy : closed 0 sxyyxxyy := closed_nil _
theorem closexyyxxy : closed 1 sxyyxxy := closed_node nxyyxxyx nxyyxxyy closexyyxxyx closexyyxxyy
theorem closexyyxx : closed 2 sxyyxx := closed_node nxyyxxx nxyyxxy closexyyxxx closexyyxxy
def sxyyxy : Pairs := load 26 27 230 0x29e7d04d390840070f7e69a6210176ebea272108afcb7f1d0208457e5bf8904166225538034908304ced3e1a4820912a7000d13108ebdc6006850422254e002ac8424f041001553108e743f009c8510fbd39804e42485fa4a3c272114083f460139049097771709a720c2ac9c004d34c42b0a1a02698a30bb48d0134c498f0ee2006b2108f37eaf8354c42216a57c15a42115a1b3e0a48518a1563f052424c8377cf8289c8419a7960144d3106c85a00a262907065e0036908420fd1801590a4fff78bc0aa7212eda2fe03a0820173a7f01d020843b06f8090b0c025207c04854619e0740024293001d9600121458470a7f809098c0f8777c0484a6165de4002424b0305cc0012119880cee000908ac558befc0484361b06c400241320c6e11f012095004b3a0009046859c760003a88358d690001d42086427c000d24105325ff80689860fa34000342823f2990001a0a896abd4000d05100a1adf80682489951800034114035ecfe01a04912557a000b61081e91ef8055c42640267c02ac831b84bfe01553129b1bbf00aa504d13170005514657c447c02a89325f833e0139428cfeb20009c9160a799f804e44a59ca00002721524cc4800134e20edda60009a690cc47bf804d3283f1e7000262c56fcc3c001315298fcd5f0098a541734f0004c4caa12187c02625542f798001311a906fb8000984ccb211ef803b0843b03f0001ae2125be5be00d641a304c40006a988f9891f803528238dcbfc01a8a3025388000d44990a2c1f005b8844fd71f802b484a89af7c0159310f4527e00ac290345abf0052510b14cd000292484ea6b7c01491413f408000a271976863f005134c42517f80282c885513fc01415428f74fe00a09a0c133ff003b88479df00001b4848b0d58000d9310f7cc00006c2905a041f002bc849fa96f80159469fa448000ac9398b99800055390589b7f002a2cc5853a8000e80a7b1927c006f2102e007e002d2928f88900012c1d80c6e7800950e023d17c004a4726bc4fe00251382213ef001285c42be97800930e06bb94000494745a2c00002493a58921f001245cb78c88000918e4917ec00048a729e020000244b9338baf001219c0b0f9800090ae1bd8f400048372bf2e000020ba5bbddff000ea10630a47800690a200013c00344558b0e60001a1290ec40f000d05453006f8005b06589ee00002ae22b0c540001562057877f000aa9220dc3000055281f7d480002786091d0be0013a336e77000009c9885cb0f8004e2c5e201fc0026c62ccc6fe0013531186c600009a58bb882f8004ccd6eb6a000026567df583e00131b2e4d310000760d38f63f80035c486c4040001ac424da0de000d521a8fb100006a50355d700002dc47b6613c0015a30134a60000ac990e49800005605370f80000298ae9dd03c0014a5020d39e000a4aaaa6e3f0005194c133b800028aa0185d000014354683e200009c0a84cc1f0003b884479ef8001b46733ad7c000d93cc419fe0006c09433e4f0002e1c83c66f800170214be9fc000b47185e360000593867f2800002c5c3e424000015e48aaf740000ae459a00fe00056a1fed3800002b1dda5c278001568480a580000aa715bbb0000054b8c71a4f000299c59d10f80014ae13e6afc000a3725bef600004e3a201a9f000269c942258000132e8419a7c0009671647ac00004ab843aaef00024dc0a334800011ceb8411fc0008d713f273e00045ba753f7000021de1398a80000f032d85ffc0007082d0e080000379450d0000001a211867ef8000c9039fb500000628455ca3e00030c1fb003000016ccd2ab1f8000b1095c20800005482ff183e00029458c67000001460bdf7d800009ca7017bfc0004d544694be0002641d8b6c000012d41508000000950145da7c000498093dd1e00023a98d260000011a1131d1000008b0978b27c00043824ff9fe0001c42a21a200000d2129320f8000650c518f000003181bc273e00016425e1a800000aa0e6e96f80005304407d000002682319abe00012c1c7cb2000008e151d66f80003914e1c5000001a80b1e6be0000cc278556000005a259161f80002b0a3ecc7c000138642d43e00007447b80800000360fca18f80001701c21dfc000078
set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000000 in
def check_nxyyxy : Checked (transition true sxyyx sxyyxy) := ⟨trans_eq (by decide +kernel)⟩
theorem nxyyxy : transition true sxyyx sxyyxy := check_nxyyxy.valid
def sxyyxyx : Pairs := load 25 29 114 0x98efdfcd39084e5808801a26211cb011005590844c844c01390a3263f0f004e424c263bf80134e42098efdf84d34c4263bf7e134c5211e5b800359084e58087e0a2721103a5af80e820c40e96be03a041103a5af8090b145331c000242a501ab5d00090a5406ad7400242652493b1f809095440e96be024235103a5af80904cc40e96c001a483396021f80689880f274c001a1411677cd0006828c8ba153e01a0930e1be4f805b08472c043e015642561033000554c472c0440015452132112f804e510e58087e013924263f0ef804e45026485400134e32fce0d0004d34c4c844c00131643960220004c55098fc3c00131341ec958f803b0844796dfe00d6422503b4000354c44796e0000d4520e1be50002b48459df33e00a4a322e8550002924ce58088000a272103a5af80282cc7b25640006d212074b60000e81081d2d8000258614cc6ff800951859df33e00252601ab5cf80094583a3bf800024c60e1be5000092988ba15400024960e8efe00009198924ec800024562074b6000090d881d2d7e001d4326b227f800691031c2200001a2412adfa00006850386f9400016c20e1be4f80055c4cc9f7800015633f9865f800554c0b9ae000013c5614da500004e94532564000139514c95900004d9610cb8be001355367969f8004cd47b25640000ec24643c2f80035c404ed6be000d633824c6f800354cb1f203e000b710e1be4f8002b489ac8a00000a640c7087f80029504ab7e7e000a344294c8f8001dc47b2563e0006d22074b5f80017185331c000005a60e8efdf800165881d2d7e0005731677cd00001598386f93e0005560e8efdf80014d806ad7400004e622e854f8001358924ec7e0004b62074b5f80011d903a5afe0003872506cb00000d1c18f5c8000032722201300000c5c18f5c800002c71d285800000a9cd8259fe0002972074b5f80009d086c043e0002673cb6dbf800095c88804be0002372220130000071cd8259fe0001a717b010f800065cf2db6fe0001675597ec0000055ccc8ac00000137222012f800039ccc8ac000000d7145957000002dd03a5b00000077
set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000000 in
def check_nxyyxyx : Checked (transition false sxyyxy sxyyxyx) := ⟨trans_eq (by decide +kernel)⟩
theorem nxyyxyx : transition false sxyyxy sxyyxyx := check_nxyyxyx.valid
def sxyyxyxx : Pairs := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000000 in
def check_nxyyxyxx : Checked (transition false sxyyxyx sxyyxyxx) := ⟨trans_eq (by decide +kernel)⟩
theorem nxyyxyxx : transition false sxyyxyx sxyyxyxx := check_nxyyxyxx.valid
theorem closexyyxyxx : closed 0 sxyyxyxx := closed_nil _
def sxyyxyxy : Pairs := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000000 in
def check_nxyyxyxy : Checked (transition true sxyyxyx sxyyxyxy) := ⟨trans_eq (by decide +kernel)⟩
theorem nxyyxyxy : transition true sxyyxyx sxyyxyxy := check_nxyyxyxy.valid
theorem closexyyxyxy : closed 0 sxyyxyxy := closed_nil _
theorem closexyyxyx : closed 1 sxyyxyx := closed_node nxyyxyxx nxyyxyxy closexyyxyxx closexyyxyxy
def sxyyxyy : Pairs := load 21 27 76 0x33f1d413908333f1d413904133f1d40a262133f1d40564213b48740242850756a00242453b48740242250756a00242153b48740241230756a0024113429f1401a083429f1401a04167e3a7e1390433f1d40134c333f1d401314433f1d401311433f1d4013092429f1400ac21429f13e0a48333f1d3e0a2623b487400a0a30756a000a093429f14006c2133f1d3e056429bd57c00553133f1d4005452853e27e02d217690e7e0250649f5b3e02486429f13e024467de787e024260ead3fe02416853e27e01a04429f14001543a32c1c0013852c9b33e013456f3a48001325608d07e0131533f1d3e00d43429f13e00ac20756a0000a44429f13e00a243b4874000a14429f13e006c23b4874000586c7dd3c000571aa82bc000563254493e00553429f140005463b4874000526429f140005160756a00004c60756a00004963b4874000466429f140004560756a000043667e3a7e003717690e8000307853e280002d2c0869c0002873b4874000264429f140002540756a00002470756a0000234b92ffc00022767e3a7e002172c9b33e0018749f5b3e0014733f1d3e00127514c53e0011733f1d40000c77de7880000a73b4873e000976f3a47e000678c94c7e000570ead3fe00037
set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000000 in
def check_nxyyxyy : Checked (transition true sxyyxy sxyyxyy) := ⟨trans_eq (by decide +kernel)⟩
theorem nxyyxyy : transition true sxyyxy sxyyxyy := check_nxyyxyy.valid
def sxyyxyyx : Pairs := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000000 in
def check_nxyyxyyx : Checked (transition false sxyyxyy sxyyxyyx) := ⟨trans_eq (by decide +kernel)⟩
theorem nxyyxyyx : transition false sxyyxyy sxyyxyyx := check_nxyyxyyx.valid
theorem closexyyxyyx : closed 0 sxyyxyyx := closed_nil _
def sxyyxyyy : Pairs := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000000 in
def check_nxyyxyyy : Checked (transition true sxyyxyy sxyyxyyy) := ⟨trans_eq (by decide +kernel)⟩
theorem nxyyxyyy : transition true sxyyxyy sxyyxyyy := check_nxyyxyyy.valid
theorem closexyyxyyy : closed 0 sxyyxyyy := closed_nil _
theorem closexyyxyy : closed 1 sxyyxyy := closed_node nxyyxyyx nxyyxyyy closexyyxyyx closexyyxyyy
theorem closexyyxy : closed 2 sxyyxy := closed_node nxyyxyx nxyyxyy closexyyxyx closexyyxyy
theorem closexyyx : closed 3 sxyyx := closed_node nxyyxx nxyyxy closexyyxx closexyyxy
def sxyyyA : Pairs := load 24 26 354 0x8bfa041080006909041640001a4241055000022f90413400008bdd420840015e068105200008bd3082cc2915a80e820507c8dc03a040c1168a70e806105bd73c37908403ec500b485202cc3bc2c9c843f3f88090b07015467c242a1c55d4e8090a4706be51c24289c94ff1f090a17128e29c24261c158cbf09094716098a024249c4909270909171582c8024231c48b7a80908a700bb11c24225c90197f09086708bcc2024215c422df80908370e9ec3c24131410f34f0904a506df7602412541a3fc70904650bf40fc24115416ad08090435032369c2406cc32518007510415539fc1d420832e4380692050a0247c1a26105178f806850328d41bc1a0a8810411f06828511b39c01a091422cb1f0682251ab2c3c1a0854551be006816112975dc1a048c3d3827068113180b0bc16c20c6565ef05b0410e9e10015710889910f0559041271cc015530c784ae80552820e010a0154544336c78055144097700015449005ab1805511415eb69c15424835944f04e506054edbc13921805f1d704e44609854bc1390987392c804e416075e4a0134e144465d704d34501ab9dc134c9404ce7704d315058832013161829a4e004c546044bd40131498096d9f04c5160538a6013131831f7ff04c4a6050b3bc13125810856804c466102f07c1311581d35b804c4360c50d1c1309905a228f04c2540201ae01308d0ad906003b0830cc6d800ec1041f4b8f035c42050543c0d64101721b80354c3067fd7c0d4a083121f703515118247a00d45103ddcd70351243417b600d445079e8b703509202073c00b71087fec6702b48306a41e00ac9885b2cd802b1411cfbb200ac28c3fd23f02b0931c067000ac08435e6570292851978d3c0a4914445c77029225127b9800a48546456f00289c40c0e1bc0a26907749c002899404c791c0a0b14355c000282a507dbd000a0a540a0f970282650df3cbc0a09546371e80282351811fe00a04cc233f380270212cb4cfc07710820e5d001b483099d71c06c9881ad0f001b141185f63c06c28c01d31701b093053033c06c08414c0cf017021048cae005790869b1f8015d31075cedc0571484df02801594402c3e40056490bdbbe80159140c0094005538ce0672f0154d32dd91c0054a484fe6670151641a6ea3c0545503a31270151341b57efc04c4849fa71700f0210e88a0003a01943918700de42035989c0374c4ae5d6800dc5200862c002d28c207a8000b493076074002c9c851b12f00b12103f4a3c02c2cc63fc3000960808fdebc0254200ac59000948803844000251202d6baf00942800c4ac00250603b0b6f0093080fd9c00024a205d46d000924802725fc0248a00b698f0092182cb3c40024620d26c0f0091480c7e03c0244a0223d8f0091182a1203c024320a0b2bf0090a80d9608002426166f560009068045a13c024160268b700090380355fdc020b9406ea280082d5092e5dc020ad409df970082753b3f48001d414d561f000712123044bc01a418487e40006886322cbbc01a11810b38000682607f0c7c01a0582b2eff005e5243ebcfc016c102e09ff0055c3115b27c0156144c517f0055451c17a000154948f8ddf0055154089480013c1c094e80004e8714847fc01391c096b60004e2732c1afc01385ce5329f004d87020d40001351c5382df004d27061c78001345c8fcd90004cc7330938001329c6ccf7f004c9721baefc01319c52a960004c570bbccbc0130dd4a8440003b045b298fc00d70c1b504f00358522648fc00d51538fa100035253793afc00d454c3371f002dc314af8bc00ad1054e120002b2439a5fc000ac5049f500002b020e7ad8000a618063def0029460d4cf7c00a4988545b00029163f85efc00a318132bbf0028a627805c000a2596fb9a000286636d240000a158d33c4f00283628e0d40009c08a1d1500025916010b8000770c5686df001b441afa5fc006c90f5a89f001b142b0fafc006c0836f7100019912afd2bc005c2197cabf00170204959c0005a20a14b4f0016482045bc00058a037f5a00016180abe90000578c2b4ddf0015d3699edc00057140859bf0015a52c6747c00565516be000015913cd803c00562136a51f0015650d5ce00005554e3de400015482262bc00054d4ee2000001528056f4fc0054604657c00014c802df9000052a07d7aa000149801b57fc0051a0922e3f00145837a0bfc0050e164892f001391029d9fc004e2053e7d00013481076840004ca050cad0001318495a180004c480026500012c802f1bfc004aa053343f00129808820fc0049a0656d8000125824cc8fc0048e00d55df0011c811b9a800046a08a900000119838fb97c0045a05277800011581762cbc0044e00078ff0010e8255907c0043606267e00010b81b542400041e123a5d0000f0247ab4bc003825258bd0000de30b5913c00374d72e98f000d914a38e20003424888f28000c894aa7be00031246af107000c2911ad9c000306401d72f000b912096f80002d907cc6e0000b54020227c002cd070e2e0000b124f1d3c0002c241db227000a8915df39c002924a59f08000a2907f31dc002864f27cd00009c6093e67c002698deeb1f00099687f1bdc002624af174f0009661a1f5fc00255886b4070009493749a400024d833c0000009290b6357c0024640e13cf0008e604ab200002358b889880008c9009613c0022d9185ae00008a911ed0fc0022645d7aaf000876535bf7c0021a44c95a80008593393f7c0020e4c263ff00079166f7dfc001c48374e070007092c0dd9c001a24448eb70006490131adc0018a47e835000061919cbdfc0017ccc0885800058932b729c001524d262b7000529170cedc0014640d09980004c919e8e7c0012a433d55f000499371d9800011a494015f0004592604b600010e4473d37000389166d07c000dd0f3fb6000034917aeb3c000ca4058df700031967b60a0000b24f46ea00002a931914fc000a6552b39f000269325449c0009648a7a3000023922b09bc00072456da5f0001a927de7a00006657ef960000169041a17c0005643645380001395c13d7c0003a47f2e200000d915d60800002e44c5360000079
set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000000 in
def check_nxyyyA : Checked (transition true ((sxyy).take 497) sxyyyA) := ⟨trans_eq (by decide +kernel)⟩
theorem nxyyyA : transition true ((sxyy).take 497) sxyyyA := check_nxyyyA.valid
def sxyyyB : Pairs := load 27 25 338 0x60ab84e4105215f3d84d3908300fab3cd3904109d07fcd34c4208d7e8289c84202614ba89a621041550154e4210180af8e8104200b8b00904164053430090415402fad00904134056daf875082102a6d80692104012510069208229141806898830adeef8689841082c5806850420db8c78682a210a640006810522787f805590830ad71005590411e984805528210b996784e42851b51b804e42452de8c804e42252715f784e42150138ff84e412321e55f84e41130368cf84d390429383004d34c3002b7004d314410639f84d311423013f84d3092056daf84c20b33fbfaf835908305ff4f83590416914500354c4225c240035282107074782b484236a1a802b2621085a4f829214402c2bf82921241163600292114163ac002920924b27bf8289c8314faa00289a6212883802898a30e2427828989305aa6801b484224940781b26210c4560015e42100117801590a3209ae781590930695a00154e4232b7700154d312dd79f8154c52145adf8152921039cd400e8205235a1000e810302d36b80e8061136a7800de42100994780b48520c752780b272103c14f8090b0701621c0090a872a91338090a470be2a80090a2726f0340090a1708da978090987145704009094718ba8b809092730f3cc009091704d67400908c710a27800908a71f334f80908970fd5a4009086708cef3809085726e46b8090837585b9c00904c510712400904a53509f780904951b1b4780904651357e0009045500a92c009043507ee0400901b366b17f807510415005f8075082107dfb80692051960c7806898465c21f80685032ec7f800682a228ca0b8068285243c1b80682451a66d400682251a089c00682150cb6640068161062570006812301be9780681130ebc18005b083231508005b04104b2df8055c422c378c00559041a014c00554c31f9be380552820cfc9c00551512e6d6800551440f00ff80551241d170c00551142b42a400550920f5bc3804e5062619c0004e4864393ef804e446133760004e42611cbb4004e4160120ff804d38511af40004d345319c10004d3250d5bef804d3154b50eb804c58639a5f8004c54639cf14004c5263969a3804c516022d9b804c4c60b543f804c4a63d2a08004c4961f8c0b804c4662c4e8c004c456235247804c4361f3253804c264076f1b804c254006f18004c23433777b803b0832a2493803b0415795840035c422fcd538035904d54c5f80354c31df2338035282046528003515150398400351444970a400351245c573380351148a9afc00350926152c4002dc424c9fe4002b48301aa34002b2621a99af802b1410c7d9f802b0a31d2c34002b0931cc31c002b0212385a4002928541a500002924504dbdc00292252cdff780292150ea72000289c40c507c00289a4249b8400289942cfbcc00282c509376000282a504462f80282951b54f380282651bb73c00282552822df80282350d19bf80281330673a380270210fcde0001dc42284d4f801b4830d30eb801b2622b8c34001b1410f07c4001b0a3028027801b0930142e0001b0210142e0001702104508b8015e4206d4ab8015d3123758c0015c5258311b801594411457c00159244206a780159142b3c3c00154e330bf7c00154d331151780152920c826b80151640d60c400151541d4f7000151340b287f80131210212a8000f02112dcdf800e80606f797800de4206f797800dd3107aea3800dc52039513800b4a300dc9b800b49302b878000b272005674000b0b303c63780096080b999000095081abfaf80094881df3e7800944801c84f80094281d05480009418097c500009308033def80092883326378009248103f2f800922813437f80092180a001000091883a09b800091483a1a6780091280f5320000911806217f80090c81b39b000090a804ea2800090980cf38800090680a9d2000090581d11f7800903808401c00082e5063c6b80082d504ef2400082b503b7ac0008275040870000750518112f800690611d0b000068860f4cc800068460634af8006826068768000681648ab600005b0401f0bf80055c312df000005585229e1f80055451d402f800552525c0a000055152023ff8004f072a41800004e87231d4f8004e470700700004e2710a7e00004e17490c300004d8737285f8004d4707ff5f8004d2733b5000004d1704be578004cc72913100004ca761f79f8004c973480c00004c6745c2e00004c572eb5278004c374c130f8003b0436c5a780035c344a4c00003585341737800354599778f80035255565a8000351533eaa78002dc366f6b00002b4429529f8002b245ca81f8002b1406089f8002b0200b5f00002986576c4000029464ef6d8000292608bd88000291638d6c800028c603cb2f80028a64e27af80028963fe247800286648b517800285617b5880002836092ec78002702301af7800259113e4000001dc36bb1e78001b4431ebd00001b245f76780001b1409e8500001b0207088f80019911b1d60000170809e850000170205d21f8001688528f2800016483da5af800162830623780016180092e000015e307cfcf80015d34c9bd780015c557455000015a524c41f800159508a62f80015910a7c78000158866c980000156525a7c000015550effdf800154867e1a780015350844878001528060c4800015181a977f80014c857276000014a80adbbf80014985b2a6f8001468447c18000145820def800014380e94b000013910352678001388345cbf8001348133f57800132814a287800131802ca20000131229305780012c805e38000012a84350500001298316030000126802f74780012583d8188000123824773000011c801a55f80011a850fb3f80011983963d8000116825d38f800115839ca680001138137ac780010e838135000010d84f836780010b83d3c9f800107814dc780000f020118000000b6405b1800000b540e597f8000b347bb43f80009c617e3c000009a67329c8000099601cad8000096610b84000009568f8daf800093600235780008e607be4f80008d600e22780008b65a1a60000087610d3a000005f300230f8000374
set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000000 in
def check_nxyyyB : Checked (transition true ((sxyy).drop 497) sxyyyB) := ⟨trans_eq (by decide +kernel)⟩
theorem nxyyyB : transition true ((sxyy).drop 497) sxyyyB := check_nxyyyB.valid
def sxyyy : Pairs := mx sxyyyA sxyyyB
theorem nxyyy : transition true sxyy sxyyy := trans_split 497 nxyyyA nxyyyB
def sxyyyx : Pairs := load 26 28 230 0x1f96e09a72108306ee7e69a6210a4c9a051390840fc98fc74082103f263f12082cc0dd2280349083007dd9f0d24104394e900344c420c2fb000d0a0841ca74802ac84201ab6e00aa9884172acfc27214409406e009c849014ab6fc27211405bc2bf09c82483045fc0269c830e1528009a69884589dbc2698a310f749009a624c60dfd7c1ac84244e49a006a988432b627c15a42100c8ba0052428c260f7fc14909318a03df051390857cbac0144d3104906e005131482d654800da42105bc2bf02b214826a4b000aa7210d9c40001d04105604200074082175bf600121618025c07c048546081951f0121498093c27c04851618773bf01213180f3b3800484a6050662001212586fd680004846601b9500012115868f72fc0484361f40be00120990068d680048254125903f01208d0c3c4ffc03a883290c77f00ea10452154fc0349041a521ff00d130cd1c2ffc034282231237f00d05442195cfc03414402da83f00d04900d081fc03411407f1a7f00d0248402467c02d8420fd05e000ab8841f6c18002ac8313d208000aa988897690002a941160982000aa28c34d108002a893033cc5f009ca140a5c47c0272450c25500009c8940e96700027215017fb20009a71026ae7000269a4242d11f009a6508b42efc0262c5040b3200098a9488899800262951d8fb200098994367d37c026255235383f00988d47b3f3fc0261331c73f600076108cf7a60001ae214c7e31f006b20d843dafc01aa6220eb3ff006a504c51860001a8a30499740006a24d02e9a80016e211cb6a4000569084371280015931142157f00561482c451000149440b95aa0005249040e9c800149143844380005138c1a16bfc0144d31c1714000505901c5f2fc0141541fcf47f00504d0d38e8fc00ee2127cd47f003690860fec7c00d93103e584000361481dcf38000af210053260002b28c0e6767c00ac931addaff002a9c89ad25fc00a8b30f3d820001d01603ac37c006f210ee79c000169488af3b80004b070458d600012a1c148197c004a47088debf001289c0c06bfc004a174b1c35f001261c4cd8f000049470ab9340001249c08b6c7c00491743aa5e0001231c1b488800048a711847ff001225d8f4817c0048670e6b7df001215d7bc668000483707e4c8000105d1f46c000003a841cf287f000d214301d8000034451561b7f000d0944d57bfc003415488067f000b60c7f65dfc002ae22294b3f000ab1098611fc002aa422efabf000aa51529330000278604a75e00009d18d95a9fc002726243a6df0009c58064ff7c0026c6102cc7f0009a98416d77c0026960728d800009998121f7fc002656331958000098d8e163f80001d833df63bf0006b88232b600001ac43f1ff9f0006a91951e400001a94534a0df0005b8868d86000015a32d84400000564d1468880001581038ebc00005314bac80800014a513d72a00005254dbd74fc00146510d81a00005154b834b000014353a1f8c00004e06071e180000ee20d8a4df000368c569057c000d933eac81f000360421fd100000b879b97f7f0002e04272687c000b4713039ff0002c9c1e3d17c000b171dcf37f0002bc95d07e80000ae4068d6800002b5117f777c000ac70373ce00002ad070d3100000aa723382a00002a5d06a8900000a670839e40000295d065eb7c000a3712f5080000271c516b1000009a719ba500000265c340eefc00096703333bf000255c18c3b7c0009370fbcc60000239c213207c0008d741ada3f00022dc74169000008775b0acc00001e041bddd000007088c636600001bc873a4700000688097f99f00019208e8b10000062843f2b1f0001860519227c0005b3a0a2a000001620ce13d7c000548432b61f00014a07c4d0fc0005181848d4000013942e06a7c0004d53e3a29f0001320f69527c0004b54b6d2ff00012a0157487c0004980d3c14000011d5cf3e6000004681de2e200001160227847c0004382b978bf0000e20079dd8000034814dc25f0000ca10e3e40000031849b36200000b2081623fc0002a837b609f0000a60bf771fc0002680bfefdf000096121a6080000238412cd1f000072022f41fc0001a84a5f21f0000661cda168000016811c298000005603138e7c0001382ad635f00003a11de2a000000d88b8c4e000002e23bdd2fc000078
set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000000 in
def check_nxyyyx : Checked (transition false sxyyy sxyyyx) := ⟨trans_eq (by decide +kernel)⟩
theorem nxyyyx : transition false sxyyy sxyyyx := check_nxyyyx.valid
def sxyyyxx : Pairs := load 25 29 114 0xcfe3fcd390847fac1801a26210ff583005590843c967c01390a310c567004e424c033f900134e4200cfe3f84d34c4033f8fe134c5231bc9df83590847fac17e0a2721280827000e820ca0209c003a04128082700090b1415c4a000242a509b476f8090a5426d1dbe0242651a79ddf8090954a0209c0024235280827000904cca0209be01a4831feb05f806898941e72be01a14104434ef806828c90b953e01a0931ebd2cf805b0843fd60be0156422fe089000554c43fd60c00154520f259ef804e5107fac17e01392410c566f804e4503956ec00134e311954b0004d34c3c967c00131641feb060004c55043159c0013134465bd70003b084c6f278000d642301cd5f80354c4c6f277e00d4521ebd2d0002b484110d3c000a4a3242e550002924c7fac18000a272280827000282cd196f5be006d2150104df800e811404137e002586057127f8009518110d3c000252609b47700009458794ebfe0024c61ebd2d0000929890b95400024961e53aff800919869e778000245650104df80090d94041380001d432c4b7600006910a1c6900001a244c367c000068507af4b400016c21ebd2cf80055c42ec8d000015633423d7f800554cdcb71800013c53481cd00004e942052bbe0013950814aef8004d952ca92be0013551742c000004cd5196f5be000ec20b4bccf80035c50388f3e000d6320f7370000354cd228fbe000b711ebd2cf8002b48b12dd7e000a642871a3f800295130d9efe000a34a9d51300001dc5196f5c00006d250104e0000171815c4a000005a61e53b000001659404138000057304434ef80015987af4b3e0005561e53b0000014d826d1dbe0004e6242e54f800135869e777e0004b650104e000011da80827000003872296fef8000d1c8f1360000032759c4c4f8000c5c8f136000002c71d8f53f8000a9ccd4fcfe00029750104e000009d03cb84400002670c8217f800095d671314000023759c4c4f800071ccd4fcfe0001a72f1916f800065c32085fe0001675d65600000055c0f6747e00013759c4c50000039c0f6747e0000d7428205000002de80826fe000077
set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000000 in
def check_nxyyyxx : Checked (transition false sxyyyx sxyyyxx) := ⟨trans_eq (by decide +kernel)⟩
theorem nxyyyxx : transition false sxyyyx sxyyyxx := check_nxyyyxx.valid
def sxyyyxxx : Pairs := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000000 in
def check_nxyyyxxx : Checked (transition false sxyyyxx sxyyyxxx) := ⟨trans_eq (by decide +kernel)⟩
theorem nxyyyxxx : transition false sxyyyxx sxyyyxxx := check_nxyyyxxx.valid
theorem closexyyyxxx : closed 0 sxyyyxxx := closed_nil _
def sxyyyxxy : Pairs := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000000 in
def check_nxyyyxxy : Checked (transition true sxyyyxx sxyyyxxy) := ⟨trans_eq (by decide +kernel)⟩
theorem nxyyyxxy : transition true sxyyyxx sxyyyxxy := check_nxyyyxxy.valid
theorem closexyyyxxy : closed 0 sxyyyxxy := closed_nil _
theorem closexyyyxx : closed 1 sxyyyxx := closed_node nxyyyxxx nxyyyxxy closexyyyxxx closexyyyxxy
def sxyyyxy : Pairs := load 21 28 76 0x50211df9c841a8108efce4105408477d44c42a0423be5642141aabdf12142873b30009091506aaf7c4844a1cecc002421541aabdf12091873b30009044cccd177c341066668bbe1a041a0423c009c8228108ef84d30d408477c26288a0423be1311450211df09849199a2ef82b084ccd178014906a0423c00a26241aabdf05051873b30002824cccd177c0d842a0423c005642f06359f02a98a8108ef81514999a2f0005a4306aaf800250624bdfe001243199a2f0009119d37c7000484c39d97fe024166668bc000d02199a2ef80550f87b3e7c0270abd2efc00134591cbdbf00992d75c4e0004c55408478001a866668bc000ac20e7660000522199a2f000289106aaf7c014286668bc0006c241aabdf002c34cce8cf8015c74dda67c00ac6da1bbc00055333345df002a320d55ef801498ccd177c00a2c1cecc00004c60e766000024b20d55ef801198ccd177c008ac1cecc0000436a0423c0001b8c1aabdf800c1d99a2efc005a55026f3e0028741aabdf00132199a2ef80095039d98000048e1cecc0000234b689d9f00113d0211e000085d7a5df800030e497bfc00014750211e0000938b23cf000045d408477c0018ee9be37e000a741aabe00004bc8e5ee000019d5fc9700000ae39d97fe00037
set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000000 in
def check_nxyyyxy : Checked (transition true sxyyyx sxyyyxy) := ⟨trans_eq (by decide +kernel)⟩
theorem nxyyyxy : transition true sxyyyx sxyyyxy := check_nxyyyxy.valid
def sxyyyxyx : Pairs := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000000 in
def check_nxyyyxyx : Checked (transition false sxyyyxy sxyyyxyx) := ⟨trans_eq (by decide +kernel)⟩
theorem nxyyyxyx : transition false sxyyyxy sxyyyxyx := check_nxyyyxyx.valid
theorem closexyyyxyx : closed 0 sxyyyxyx := closed_nil _
def sxyyyxyy : Pairs := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000000 in
def check_nxyyyxyy : Checked (transition true sxyyyxy sxyyyxyy) := ⟨trans_eq (by decide +kernel)⟩
theorem nxyyyxyy : transition true sxyyyxy sxyyyxyy := check_nxyyyxyy.valid
theorem closexyyyxyy : closed 0 sxyyyxyy := closed_nil _
theorem closexyyyxy : closed 1 sxyyyxy := closed_node nxyyyxyx nxyyyxyy closexyyyxyx closexyyyxyy
theorem closexyyyx : closed 2 sxyyyx := closed_node nxyyyxx nxyyyxy closexyyyxx closexyyyxy
def sxyyyy : Pairs := load 26 27 134 0x17b4c04e410420f8c0004820a301d8d0024104984cf6800d020841f6ce784e4208276b33c2720821f6762e134c4192aa49709a610417b4bf84c20a4188e80014908315e61000a482086e434f05131083721a7815908471c32bc0aa62102a870002d2108c9a63f01214182cc510009090c3eba57c048446111e7400242130df56e00121058a3031f8090488008cb7c04822418393c002410a0c3a3800120348007a9f806820826b88fc034082000f54001544184c7bdf00aa10512f740004e40a6de71800269842e8643e0131428c11de00098914d1cdcf804c44a246d1800262154226a3e0130918e1c0e0009844d1c84d000351069a1cc8001a84109bd77e00ac210c37ebf0052410d2d560002898629670fc014144095874000a092132ca600050450b96a000028124137aefc00d84209bd7800057108e04180002b20c3e216000154c443cb90000a9412cad73e0054518cfe460002a24d04d010000dc4221a5000005a420ec6d00002c988d8e7000016148004eb7800940e1af1dc0004907016b2c00024439b8a4c0001211c0e6e88000904ec5decbc00481707c5ffe0020b204cf67f001055007633f800826812cb6bc0034050cad6fe001790801ea7f000aa1042720f8004e0c12e020000268647cb43e00132333e76800009898f6265f8004c2d0cce5bc001a842306f60000ac1947ede00005214657898000288a29a37400014255556afe000a0a963655f000360cca52b7800160e4debbfc000ae23f18b5e00056212b0e800002a902f9f1800015281115b7c000a870cc68600005238531d5f000289d012238000142e35944800009874d0e6400004c084456df000251c63c550000124e14c757c0009173bf849e0004638914d5f000229d126088000112e2256a800008671229abe00042b8230f0f00020dc968cbf8000dc49866c00000608105cf600002d18305e4f000164c0994f80000b0230ad1fc0005084220ade00026291c73df0001295308bb8000092a8becdfc0004881ede840000232817662000011551e89ef8000890016083c0004350f0aec00002142658a0000010613dce8780007023e3d900000308560ac000001790094c7f0000a2045c48f80004903a369fc0002283627e3e00010c0075baf00006cc473ea000003102fbc17c00014833108fe0000941dbdd600000461fe25d000001904aa36000000a8807f4be00004c13f139f00001a0a651f000000b038a8f00000038
set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000000 in
def check_nxyyyy : Checked (transition true sxyyy sxyyyy) := ⟨trans_eq (by decide +kernel)⟩
theorem nxyyyy : transition true sxyyy sxyyyy := check_nxyyyy.valid
def sxyyyyx : Pairs := load 21 28 76 0x2c77a9f9c841963bd4fce4104b1dea7d44c4258ef53e564211c9039f1214287f3b800909147240e7c4844a1fcee00242151c9039f1209187f3b8009044c32a327c34106195193e1a04158ef54009c82163bd4f84d30cb1dea7c2628858ef53e131142c77a9f09849065464f82b08432a32801490658ef5400a2621c9039f0505187f3b8002824c32a327c0d84258ef540056428566fdf02a98963bd4f815148654650005a427240e8002506033ea5f012430654650009118a4e41000484c3f9dbfe02416195194000d02065464f80550dd5fe37c0270a78be340013454907e3f00992b46b620004c54b1dea8001a86195194000ac20fe77000052206546500028907240e7c014281951940006c21c9039f002c312fd2ef8015c5966077c00ac6988d140005530ca8c9f002a30e481cf80149832a327c00a2c1fcee00004c60fe77000024b0e481cf80119832a327c008ac1fcee000043658ef540001b89c9039f800c1c65464fc005a46bc39be002871c9039f00132065464f8009503f9dc000048e1fcee000023445c93df00113ac77aa000085cf17c6800030e067d4be001472c77aa00009389930af80045cb1dea7c0018e527207e000a71c903a00004ba483f2000019c25a8900000ae3f9dbfe00037
set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000000 in
def check_nxyyyyx : Checked (transition false sxyyyy sxyyyyx) := ⟨trans_eq (by decide +kernel)⟩
theorem nxyyyyx : transition false sxyyyy sxyyyyx := check_nxyyyyx.valid
def sxyyyyxx : Pairs := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000000 in
def check_nxyyyyxx : Checked (transition false sxyyyyx sxyyyyxx) := ⟨trans_eq (by decide +kernel)⟩
theorem nxyyyyxx : transition false sxyyyyx sxyyyyxx := check_nxyyyyxx.valid
theorem closexyyyyxx : closed 0 sxyyyyxx := closed_nil _
def sxyyyyxy : Pairs := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000000 in
def check_nxyyyyxy : Checked (transition true sxyyyyx sxyyyyxy) := ⟨trans_eq (by decide +kernel)⟩
theorem nxyyyyxy : transition true sxyyyyx sxyyyyxy := check_nxyyyyxy.valid
theorem closexyyyyxy : closed 0 sxyyyyxy := closed_nil _
theorem closexyyyyx : closed 1 sxyyyyx := closed_node nxyyyyxx nxyyyyxy closexyyyyxx closexyyyyxy
def sxyyyyy : Pairs := load 18 28 24 0x307cfc090814c1f3f024103307cfc090184c1f3f00a083307cfc028104c1f3f002c219176f3f09018c1f3f00130560f9f7f0281183e7e000543307cfc001418c1f3f000446307cfc001058c1f3efc02c2307cfc000910c1f3f0002149176f400081e45dbd000171307cfbf0041cc1f3f0000d260f9f800021d83e7dfc0047307cfc00009e45dbcfc0017
set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000000 in
def check_nxyyyyy : Checked (transition true sxyyyy sxyyyyy) := ⟨trans_eq (by decide +kernel)⟩
theorem nxyyyyy : transition true sxyyyy sxyyyyy := check_nxyyyyy.valid
def sxyyyyyx : Pairs := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000000 in
def check_nxyyyyyx : Checked (transition false sxyyyyy sxyyyyyx) := ⟨trans_eq (by decide +kernel)⟩
theorem nxyyyyyx : transition false sxyyyyy sxyyyyyx := check_nxyyyyyx.valid
theorem closexyyyyyx : closed 0 sxyyyyyx := closed_nil _
def sxyyyyyy : Pairs := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000000 in
def check_nxyyyyyy : Checked (transition true sxyyyyy sxyyyyyy) := ⟨trans_eq (by decide +kernel)⟩
theorem nxyyyyyy : transition true sxyyyyy sxyyyyyy := check_nxyyyyyy.valid
theorem closexyyyyyy : closed 0 sxyyyyyy := closed_nil _
theorem closexyyyyy : closed 1 sxyyyyy := closed_node nxyyyyyx nxyyyyyy closexyyyyyx closexyyyyyy
theorem closexyyyy : closed 2 sxyyyy := closed_node nxyyyyx nxyyyyy closexyyyyx closexyyyyy
theorem closexyyy : closed 3 sxyyy := closed_node nxyyyx nxyyyy closexyyyx closexyyyy
theorem closexyy : closed 4 sxyy := closed_node nxyyx nxyyy closexyyx closexyyy
theorem closexy : closed 5 sxy := closed_node nxyx nxyy closexyx closexyy
theorem closex : closed 6 sx := closed_node nxx nxy closexx closexy
theorem first_half : annihilated 6 (contract false (applyM (project candidate))) :=
  closex _ (trans_cert nx witnessProj)
end Verify

/- The conjectured least degree at order four is thirteen. -/
theorem OMA.disproof : ¬ (type_of% @OMA.S_arxiv_2601_07750.main) := by
  intro h
  have h12 := Verify.degree_witness Verify.weights Verify.candidate_nz Verify.first_half
  have hle : 13 ≤ 12 := (h ℚ 4 (by decide)).2 h12
  exact (by decide : ¬ 13 ≤ 12) hle
