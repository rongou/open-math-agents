import OMAReductions.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H4_R1_H1_R1_H1_R1

/-!
# A packet case by compact linear resolution

We assume a packet table on sixteen labels with the fixed values listed in `pins`,
and that the table has no cup-cap witness. These assumptions give a set of clauses
over the variables `turn a b c` (the value `h a b c`): the packet stripes, no positive
five-chain, no negative six-chain, no (4,4) witness, no (3,5) witness, and the pins.

Every clause is named by a 28-bit code and rebuilt by `premise`; `premise_sat` proves
it once for all codes. Clauses are pairs of bit masks. The certificate is a stream of
references: each derived clause is the linear resolvent of the clauses it names, and is
computed by the kernel, not stored. Derived clauses live in a binary trie. The last
derived clause must be empty.
-/

namespace CC8

abbrev Lit := Nat × Bool
abbrev Clause := List Lit

def flip (l : Lit) : Lit := (l.1, !l.2)
def Holds (v : Nat → Bool) (l : Lit) : Prop := v l.1 = l.2
def Sat (v : Nat → Bool) (c : Clause) : Prop := ∃ l ∈ c, Holds v l

abbrev P := Fin 16
abbrev Table := P → P → P → Bool

def turn (a b c : P) : Nat := 256*a.val + 16*b.val + c.val
def digit (n : Nat) : P := ⟨n%16, Nat.mod_lt _ (by decide)⟩
def value (g : Table) (n : Nat) : Bool := g (digit (n/256)) (digit (n/16)) (digit n)
def lt (x y : P) : Bool := Nat.blt x.val y.val

theorem lt_sound {x y : P} (h : lt x y = true) : x < y :=
  @Nat.le_of_ble_eq_true (x.val + 1) y.val h

theorem value_turn (g : Table) (a b c : P) : value g (turn a b c) = g a b c := by
  have ha := a.isLt; have hb := b.isLt; have hc := c.isLt
  unfold value turn
  congr 1 <;> apply Fin.ext <;> simp only [digit] <;> omega

def stripe (x y z : Nat) : List Clause :=
  [[(x,false),(y,true),(z,false)],[(x,true),(y,false),(z,true)]]

def quads (a b c d : P) : List Clause :=
  let x := turn a b c; let y := turn a b d; let z := turn a c d; let w := turn b c d
  stripe x y z ++ stripe x y w ++ stripe x z w ++ stripe y z w

def trueRow : Clause := [(0,true),(0,false)]

def pins : List Clause :=
  [[(1656,false)],[(1929,false)],[(1383,true)],[(2202,true)],[(3294,false),(2748,false)],[(3294,false)],[(1691,false)],[(2492,true)],[(564,true)],[(1724,true)],[(1400,true)],[(1111,true)]]

def premise (code : Nat) : Clause :=
  let tag := code % 16
  let a := digit (code >>> 4)
  let b := digit (code >>> 8)
  let c := digit (code >>> 12)
  let d := digit (code >>> 16)
  let e := digit (code >>> 20)
  let f := digit (code >>> 24)
  if Nat.beq tag 15 then pins[code/16]?.getD trueRow
  else if Nat.blt tag 8 then
    (if lt a b && (lt b c && lt c d) then (quads a b c d)[tag]?.getD trueRow else trueRow)
  else if Nat.beq tag 8 then
    (if lt a b && (lt b c && (lt c d && lt d e)) then
      [(turn a b c,false),(turn b c d,false),(turn c d e,false)] else trueRow)
  else if Nat.beq tag 9 then
    (if lt a b && (lt b c && (lt c d && (lt d e && lt e f))) then
      [(turn a b c,true),(turn b c d,true),(turn c d e,true),(turn d e f,true)] else trueRow)
  else if Nat.beq tag 10 then
    (if lt a b && (lt b c && (lt c d && (lt a e && (lt e f && lt f d)))) then
      [(turn a b c,false),(turn b c d,false),(turn a e f,true),(turn e f d,true)] else trueRow)
  else if Nat.beq tag 11 then
    (if lt a b && (lt b c && (lt a d && (lt d e && (lt e f && lt f c)))) then
      [(turn a b c,false),(turn a d e,true),(turn d e f,true),(turn e f c,true)] else trueRow)
  else trueRow

theorem trueRow_sat (v) : Sat v trueRow := by
  cases h : v 0 <;> simp_all [Sat, Holds, trueRow]

theorem read_sat {v} {db : List Clause} (hm : ∀ c ∈ db, Sat v c) (i : Nat) :
    Sat v (db[i]?.getD trueRow) := by
  cases h : db[i]? with
  | none => exact trueRow_sat v
  | some c => exact hm c (List.mem_of_getElem? h)

def Packet (g : Table) : Prop := ∀ a b c d : P, a < b → b < c → c < d →
    (g a b c = g a b d ∧ g a b d = g a c d) ∨
    (g a b c = g a b d ∧ g a c d = g b c d) ∨
    (g a b d = g a c d ∧ g a c d = g b c d)

theorem quads_sat {g : Table} (hp : Packet g) {a b c d : P} (ab : a < b) (bc : b < c)
    (cd : c < d) : ∀ r ∈ quads a b c d, Sat (value g) r := by
  have pa := hp a b c d ab bc cd
  intro r h
  simp only [quads, stripe, List.cons_append, List.nil_append, List.mem_cons,
    List.not_mem_nil, or_false] at h
  revert pa
  rcases h with h|h|h|h|h|h|h|h <;> subst r <;>
    simp only [Sat, Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
      exists_eq_left, value_turn] <;>
    cases g a b c <;> cases g a b d <;> cases g a c d <;> cases g b c d <;> first | decide | simp

theorem clause_of {v : Nat → Bool} {c : Clause} (h : (∀ l ∈ c, v l.1 = !l.2) → False) :
    Sat v c := by
  refine Classical.byContradiction fun hn => h ?_
  intro l hl
  obtain ⟨i, t⟩ := l
  have hne : v i ≠ t := fun e => hn ⟨(i, t), hl, e⟩
  cases hv : v i <;> cases t <;> first | rfl | exact absurd hv hne

theorem premise_sat {g : Table} (hp : Packet g) (hg : ∀ r ∈ pins, Sat (value g) r)
    (n5 : ∀ a b c d e : P, a < b → b < c → c < d → d < e →
      ¬ (g a b c = true ∧ g b c d = true ∧ g c d e = true))
    (n6 : ∀ a b c d e f : P, a < b → b < c → c < d → d < e → e < f →
      ¬ (g a b c = false ∧ g b c d = false ∧ g c d e = false ∧ g d e f = false))
    (n44 : ∀ a b x y u v : P, a < x → x < y → y < b → a < u → u < v → v < b →
      ¬ (g a x y = true ∧ g x y b = true ∧ g a u v = false ∧ g u v b = false))
    (n35 : ∀ a b x u v w : P, a < x → x < b → a < u → u < v → v < w → w < b →
      ¬ (g a x b = true ∧ g a u v = false ∧ g u v w = false ∧ g v w b = false))
    (code : Nat) : Sat (value g) (premise code) := by
  unfold premise
  dsimp only
  split
  · exact read_sat hg _
  split
  · split
    next h =>
      simp only [Bool.and_eq_true] at h
      exact read_sat (quads_sat hp (lt_sound h.1) (lt_sound h.2.1) (lt_sound h.2.2)) _
    next => exact trueRow_sat _
  split
  · split
    next h =>
      simp only [Bool.and_eq_true] at h
      obtain ⟨h1, h2, h3, h4⟩ := h
      apply clause_of; intro hc; apply n5 _ _ _ _ _ (lt_sound h1) (lt_sound h2) (lt_sound h3) (lt_sound h4)
      simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq,
        value_turn, Bool.not_false] at hc
      exact hc
    next => exact trueRow_sat _
  split
  · split
    next h =>
      simp only [Bool.and_eq_true] at h
      obtain ⟨h1, h2, h3, h4, h5⟩ := h
      apply clause_of; intro hc; apply n6 _ _ _ _ _ _ (lt_sound h1) (lt_sound h2) (lt_sound h3) (lt_sound h4) (lt_sound h5)
      simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq,
        value_turn, Bool.not_true] at hc
      exact hc
    next => exact trueRow_sat _
  split
  · split
    next h =>
      simp only [Bool.and_eq_true] at h
      obtain ⟨h1, h2, h3, h4, h5, h6⟩ := h
      apply clause_of; intro hc; apply n44 _ _ _ _ _ _ (lt_sound h1) (lt_sound h2) (lt_sound h3) (lt_sound h4) (lt_sound h5) (lt_sound h6)
      simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq,
        value_turn, Bool.not_true, Bool.not_false] at hc
      exact hc
    next => exact trueRow_sat _
  split
  · split
    next h =>
      simp only [Bool.and_eq_true] at h
      obtain ⟨h1, h2, h3, h4, h5, h6⟩ := h
      apply clause_of; intro hc; apply n35 _ _ _ _ _ _ (lt_sound h1) (lt_sound h2) (lt_sound h3) (lt_sound h4) (lt_sound h5) (lt_sound h6)
      simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq,
        value_turn, Bool.not_true, Bool.not_false] at hc
      exact hc
    next => exact trueRow_sat _
  exact trueRow_sat _

/-! ## Clauses as bit masks -/

/-- A clause: bit `i` of `p` is the literal `value i`, bit `i` of `q` is its negation. -/
structure Cl where
  p : Nat
  q : Nat

def CSat (g : Table) (c : Cl) : Prop :=
  ∃ i, (c.p.testBit i = true ∧ value g i = true) ∨ (c.q.testBit i = true ∧ value g i = false)

def taut : Cl := ⟨1, 1⟩

theorem taut_sat (g : Table) : CSat g taut := by
  cases h : value g 0
  · exact ⟨0, Or.inr ⟨by decide, h⟩⟩
  · exact ⟨0, Or.inl ⟨by decide, h⟩⟩

theorem tb_or (x y i : Nat) : (Nat.lor x y).testBit i = (x.testBit i || y.testBit i) :=
  Nat.testBit_or x y i

theorem tb_and (x y i : Nat) : (Nat.land x y).testBit i = (x.testBit i && y.testBit i) :=
  Nat.testBit_and x y i

theorem tb_one (u i : Nat) : (Nat.shiftLeft 1 u).testBit i = decide (u = i) := by
  show (1 <<< u).testBit i = _
  rw [Nat.shiftLeft_eq, Nat.one_mul, Nat.testBit_two_pow]

def addLit (c : Cl) (l : Lit) : Cl :=
  cond l.2 ⟨Nat.lor c.p (Nat.shiftLeft 1 l.1), c.q⟩ ⟨c.p, Nat.lor c.q (Nat.shiftLeft 1 l.1)⟩

def ofClause : Clause → Cl
  | [] => ⟨0, 0⟩
  | l :: ls => addLit (ofClause ls) l

theorem addLit_mono {g : Table} {c : Cl} (l : Lit) (h : CSat g c) : CSat g (addLit c l) := by
  obtain ⟨i, hi⟩ := h
  obtain ⟨x, t⟩ := l
  refine ⟨i, ?_⟩
  cases t
  · show ((c.p).testBit i = true ∧ _) ∨ ((Nat.lor c.q (Nat.shiftLeft 1 x)).testBit i = true ∧ _)
    rw [tb_or]
    rcases hi with h | h
    · exact Or.inl h
    · exact Or.inr ⟨by rw [h.1]; rfl, h.2⟩
  · show ((Nat.lor c.p (Nat.shiftLeft 1 x)).testBit i = true ∧ _) ∨ ((c.q).testBit i = true ∧ _)
    rw [tb_or]
    rcases hi with h | h
    · exact Or.inl ⟨by rw [h.1]; rfl, h.2⟩
    · exact Or.inr h

theorem addLit_hit {g : Table} (c : Cl) (l : Lit) (h : Holds (value g) l) : CSat g (addLit c l) := by
  obtain ⟨x, t⟩ := l
  refine ⟨x, ?_⟩
  unfold Holds at h
  cases t
  · show ((c.p).testBit x = true ∧ _) ∨ ((Nat.lor c.q (Nat.shiftLeft 1 x)).testBit x = true ∧ _)
    rw [tb_or, tb_one]
    exact Or.inr ⟨by simp, h⟩
  · show ((Nat.lor c.p (Nat.shiftLeft 1 x)).testBit x = true ∧ _) ∨ ((c.q).testBit x = true ∧ _)
    rw [tb_or, tb_one]
    exact Or.inl ⟨by simp, h⟩

theorem ofClause_sat {g : Table} : ∀ (cl : Clause), Sat (value g) cl → CSat g (ofClause cl) := by
  intro cl
  induction cl with
  | nil => intro h; obtain ⟨_, hl, _⟩ := h; exact absurd hl List.not_mem_nil
  | cons l ls ih =>
    intro h
    obtain ⟨x, hx, hv⟩ := h
    show CSat g (addLit (ofClause ls) l)
    rcases List.mem_cons.mp hx with e | hx'
    · subst e; exact addLit_hit _ _ hv
    · exact addLit_mono l (ih ⟨x, hx', hv⟩)

/-! ## Resolution on masks -/

theorem pow2_of_and_pred : ∀ R : Nat, R ≠ 0 → R &&& (R - 1) = 0 → ∃ u, R = 2 ^ u := by
  intro R
  induction R using Nat.strongRecOn with
  | ind R ih =>
    intro h0 h
    rcases Nat.mod_two_eq_zero_or_one R with hk | hk
    · have hR : R = 2 * (R / 2) := by omega
      have hk0 : R / 2 ≠ 0 := by omega
      have : (R / 2) &&& (R / 2 - 1) = 0 := by
        apply Nat.eq_of_testBit_eq; intro i
        have := congrArg (fun x => x.testBit (i + 1)) h
        simp only [Nat.testBit_and, Nat.zero_testBit] at this ⊢
        rw [Nat.testBit_succ, Nat.testBit_succ] at this
        rwa [show (R - 1) / 2 = R / 2 - 1 by omega] at this
      obtain ⟨u, hu⟩ := ih (R / 2) (by omega) hk0 this
      exact ⟨u + 1, by rw [hR, hu, Nat.pow_succ]; omega⟩
    · have : R / 2 = 0 := by
        apply Nat.eq_of_testBit_eq; intro i
        have := congrArg (fun x => x.testBit (i + 1)) h
        simp only [Nat.testBit_and, Nat.zero_testBit] at this ⊢
        rw [Nat.testBit_succ, Nat.testBit_succ] at this
        rw [show (R - 1) / 2 = R / 2 by omega] at this
        simpa using this
      exact ⟨0, by omega⟩

/-- the lowest set bit -/
def low (c : Nat) : Nat := Nat.xor c (Nat.land c (Nat.sub c 1))
/-- `x` is a power of two inside `c` -/
def single (c x : Nat) : Bool :=
  Nat.beq (Nat.land x (Nat.sub x 1)) 0 && (!Nat.beq x 0 && Nat.beq (Nat.land c x) x)
/-- `a` without the bits of `x` -/
def drop (a x : Nat) : Nat := Nat.xor a (Nat.land a x)

theorem tb_drop (a x i : Nat) : (drop a x).testBit i = (a.testBit i && !x.testBit i) := by
  show (a ^^^ (a &&& x)).testBit i = _
  simp only [Nat.testBit_xor, Nat.testBit_and]
  cases a.testBit i <;> cases x.testBit i <;> rfl

theorem single_bit {c x : Nat} (h : single c x = true) : ∃ u, x = 2 ^ u ∧ c.testBit u = true := by
  unfold single at h
  simp only [Bool.and_eq_true, Bool.not_eq_true'] at h
  obtain ⟨h1, h2, h3⟩ := h
  have hx0 : x ≠ 0 := fun e => by rw [e] at h2; exact absurd h2 (by decide)
  obtain ⟨u, hu⟩ := pow2_of_and_pred x hx0 (Nat.eq_of_beq_eq_true h1)
  refine ⟨u, hu, ?_⟩
  have h3' : Nat.land c x = x := Nat.eq_of_beq_eq_true h3
  have := congrArg (fun y => y.testBit u) h3'
  simp only [tb_and, hu, Nat.testBit_two_pow_self, Bool.and_true] at this
  exact this

/-- resolve on a variable that is positive in the first clause and negative in the second -/
theorem resolve_core {g : Table} {ap aq bp bq u : Nat} (_hau : ap.testBit u = true)
    (_hbu : bq.testBit u = true) (ha : CSat g ⟨ap, aq⟩) (hb : CSat g ⟨bp, bq⟩) :
    CSat g ⟨Nat.lor (drop ap (2 ^ u)) bp, Nat.lor aq (drop bq (2 ^ u))⟩ := by
  cases hv : value g u
  · obtain ⟨i, h | h⟩ := ha
    · have hi : u ≠ i := fun e => by subst e; rw [hv] at h; exact Bool.false_ne_true h.2
      refine ⟨i, Or.inl ⟨?_, h.2⟩⟩
      show (Nat.lor (drop ap (2 ^ u)) bp).testBit i = true
      rw [tb_or, tb_drop, Nat.testBit_two_pow, h.1]; simp [hi]
    · refine ⟨i, Or.inr ⟨?_, h.2⟩⟩
      show (Nat.lor aq (drop bq (2 ^ u))).testBit i = true
      rw [tb_or, h.1]; rfl
  · obtain ⟨i, h | h⟩ := hb
    · refine ⟨i, Or.inl ⟨?_, h.2⟩⟩
      show (Nat.lor (drop ap (2 ^ u)) bp).testBit i = true
      rw [tb_or, h.1, Bool.or_true]
    · have hi : u ≠ i := fun e => by subst e; rw [hv] at h; exact Bool.false_ne_true h.2.symm
      refine ⟨i, Or.inr ⟨?_, h.2⟩⟩
      show (Nat.lor aq (drop bq (2 ^ u))).testBit i = true
      rw [tb_or, tb_drop, Nat.testBit_two_pow, h.1]; simp [hi]

/-- Linear resolution step: the first clash, positive in `a` first. No clash keeps `a`. -/
-- The first test reads all four masks, so the kernel evaluates them here and no chain of
-- unevaluated clauses builds up.
def resolve (a b : Cl) : Cl :=
  let c1 := Nat.land a.p b.q
  let c2 := Nat.land a.q b.p
  cond (Nat.beq (Nat.lor c1 c2) 0) a
    (cond (Nat.beq c1 0)
      (let x := low c2
       cond (single c2 x) ⟨Nat.lor (drop b.p x) a.p, Nat.lor b.q (drop a.q x)⟩ taut)
      (let x := low c1
       cond (single c1 x) ⟨Nat.lor (drop a.p x) b.p, Nat.lor a.q (drop b.q x)⟩ taut))

theorem resolve_sound {g : Table} {a b : Cl} (ha : CSat g a) (hb : CSat g b) :
    CSat g (resolve a b) := by
  obtain ⟨ap, aq⟩ := a
  obtain ⟨bp, bq⟩ := b
  unfold resolve
  dsimp only
  cases Nat.beq (Nat.lor (Nat.land ap bq) (Nat.land aq bp)) 0
  case true => exact ha
  cases Nat.beq (Nat.land ap bq) 0
  · cases hs : single (Nat.land ap bq) (low (Nat.land ap bq))
    · exact taut_sat g
    · obtain ⟨u, hu, hcu⟩ := single_bit hs
      show CSat g ⟨Nat.lor (drop ap (low (Nat.land ap bq))) bp, Nat.lor aq (drop bq (low (Nat.land ap bq)))⟩
      rw [hu]
      rw [tb_and] at hcu
      simp only [Bool.and_eq_true] at hcu
      exact resolve_core hcu.1 hcu.2 ha hb
  · cases hs : single (Nat.land aq bp) (low (Nat.land aq bp))
    · exact taut_sat g
    · obtain ⟨u, hu, hcu⟩ := single_bit hs
      show CSat g ⟨Nat.lor (drop bp (low (Nat.land aq bp))) ap, Nat.lor bq (drop aq (low (Nat.land aq bp)))⟩
      rw [hu]
      rw [tb_and] at hcu
      simp only [Bool.and_eq_true] at hcu
      exact resolve_core hcu.2 hcu.1 hb ha

/-! ## The clause database: a binary trie keyed by `index + 2 ^ D` -/

inductive DB where
  | e : DB
  | n : Cl → DB → DB → DB

def DB.get : DB → Nat → Cl
  | .e, _ => taut
  | .n v l r, k => cond (Nat.beq k 1) v
      (cond (Nat.beq (Nat.land k 1) 0) (DB.get l (Nat.shiftRight k 1)) (DB.get r (Nat.shiftRight k 1)))

/-- A node whose new left (right) child is evaluated before the node is built: the trie never
holds a chain of pending updates. -/
def DB.nl (v : Cl) (l r : DB) : DB :=
  match l with
  | .e => .n v .e r
  | .n a b c => .n v (.n a b c) r

def DB.nr (v : Cl) (l r : DB) : DB :=
  match r with
  | .e => .n v l .e
  | .n a b c => .n v l (.n a b c)

def DB.set : Nat → DB → Nat → Cl → DB
  | 0, t, _, _ => t
  | f + 1, .e, k, x => cond (Nat.beq k 1) (.n x .e .e)
      (cond (Nat.beq (Nat.land k 1) 0) (DB.nl taut (DB.set f .e (Nat.shiftRight k 1) x) .e)
        (DB.nr taut .e (DB.set f .e (Nat.shiftRight k 1) x)))
  | f + 1, .n v l r, k, x => cond (Nat.beq k 1) (.n x l r)
      (cond (Nat.beq (Nat.land k 1) 0) (DB.nl v (DB.set f l (Nat.shiftRight k 1) x) r)
        (DB.nr v l (DB.set f r (Nat.shiftRight k 1) x)))

def Good (g : Table) : DB → Prop
  | .e => True
  | .n v l r => CSat g v ∧ Good g l ∧ Good g r

theorem get_sat {g : Table} : ∀ (t : DB) (k : Nat), Good g t → CSat g (t.get k)
  | .e, _, _ => taut_sat g
  | .n v l r, k, h => by
    have h' : CSat g v ∧ Good g l ∧ Good g r := h
    unfold DB.get
    cases Nat.beq k 1
    · cases Nat.beq (Nat.land k 1) 0
      · exact get_sat r _ h'.2.2
      · exact get_sat l _ h'.2.1
    · exact h'.1

theorem nl_good {g : Table} {v : Cl} {l r : DB} (hv : CSat g v) (hl : Good g l) (hr : Good g r) :
    Good g (DB.nl v l r) := by
  cases l with
  | e => exact ⟨hv, trivial, hr⟩
  | n a b c => exact ⟨hv, hl, hr⟩

theorem nr_good {g : Table} {v : Cl} {l r : DB} (hv : CSat g v) (hl : Good g l) (hr : Good g r) :
    Good g (DB.nr v l r) := by
  cases r with
  | e => exact ⟨hv, hl, trivial⟩
  | n a b c => exact ⟨hv, hl, hr⟩

theorem set_good {g : Table} {x : Cl} (hx : CSat g x) :
    ∀ (f : Nat) (t : DB) (k : Nat), Good g t → Good g (DB.set f t k x)
  | 0, t, _, ht => ht
  | f + 1, .e, k, _ => by
    unfold DB.set
    cases Nat.beq k 1
    · cases Nat.beq (Nat.land k 1) 0
      · exact nr_good (taut_sat g) trivial (set_good hx f .e _ trivial)
      · exact nl_good (taut_sat g) (set_good hx f .e _ trivial) trivial
    · exact (⟨hx, trivial, trivial⟩ : CSat g x ∧ True ∧ True)
  | f + 1, .n v l r, k, h => by
    have h' : CSat g v ∧ Good g l ∧ Good g r := h
    unfold DB.set
    cases Nat.beq k 1
    · cases Nat.beq (Nat.land k 1) 0
      · exact nr_good h'.1 h'.2.1 (set_good hx f r _ h'.2.2)
      · exact nl_good h'.1 (set_good hx f l _ h'.2.1) h'.2.2
    · exact (⟨hx, h'.2.1, h'.2.2⟩ : CSat g x ∧ Good g l ∧ Good g r)

/-! ## The certificate stream

A block is a number whose top set bit marks its end. Tokens are read low bits first, as groups of six
bits: five value bits and a continuation bit. Token 0 ends a derived clause, token 1 is a new premise
whose 28-bit code follows, token `v + 1` refers to the entry `v` places back. -/

def rdv : Nat → Nat → Nat → Nat → Nat × Nat
  | 0, s, v, _ => (v, s)
  | f + 1, s, v, sh =>
    cond (Nat.beq (Nat.land s 32) 0)
      (Nat.lor v (Nat.shiftLeft (Nat.land s 31) sh), Nat.shiftRight s 6)
      (rdv f (Nat.shiftRight s 6) (Nat.lor v (Nat.shiftLeft (Nat.land s 31) sh)) (sh + 5))

-- The test on the resolvent makes the kernel evaluate it at once (a tautology is replaced by `taut`).
def join (acc : Option Cl) (c : Cl) : Option Cl :=
  match acc with
  | none => some c
  | some a =>
    let r := resolve a c
    cond (Nat.beq (Nat.land r.p r.q) 0) (some r) (some taut)

def KEY : Nat := 262144

structure St where
  db : DB
  n : Nat
  acc : Option Cl
  last : Cl

def St.ok (g : Table) (t : St) : Prop :=
  Good g t.db ∧ (∀ c, t.acc = some c → CSat g c) ∧ CSat g t.last

/-- The tokens of one block. -/
def inner : Nat → St → Nat → St
  | 0, t, _ => t
  | f + 1, t, s =>
    cond (Nat.beq s 1) t
      (match rdv 8 s 0 0 with
       | (v, s') =>
         cond (Nat.beq v 0)
           (match t.acc with
            | none => inner f t s'
            | some c => inner f ⟨DB.set 20 t.db (Nat.add t.n KEY) c, t.n + 1, none, c⟩ s')
           (cond (Nat.beq v 1)
             (let c := ofClause (premise (Nat.land s' 268435455))
              inner f ⟨DB.set 20 t.db (Nat.add t.n KEY) c, t.n + 1, join t.acc c, t.last⟩
                (Nat.shiftRight s' 28))
             (inner f ⟨t.db, t.n, join t.acc (DB.get t.db (Nat.add (Nat.sub t.n (Nat.sub v 1)) KEY)),
               t.last⟩ s')))

/-- All blocks. The test on the counter makes the kernel finish a block before the next one. -/
def outer (blk : Nat → Nat) (NB F : Nat) : Nat → Nat → St → St
  | 0, _, t => t
  | f + 1, j, t =>
    cond (Nat.blt j NB)
      (let t' := inner F t (blk j)
       cond (Nat.beq t'.n 0) (outer blk NB F f (j + 1) t') (outer blk NB F f (j + 1) t'))
      t

theorem join_sat {g : Table} {acc : Option Cl} {x : Cl} (ha : ∀ c, acc = some c → CSat g c)
    (hx : CSat g x) : ∀ c, join acc x = some c → CSat g c := by
  intro c h
  cases acc with
  | none => simp only [join, Option.some.injEq] at h; subst h; exact hx
  | some a =>
    simp only [join] at h
    cases hb : Nat.beq (Nat.land (resolve a x).p (resolve a x).q) 0
    · rw [hb] at h; simp only [cond_false, Option.some.injEq] at h; subst h; exact taut_sat g
    · rw [hb] at h; simp only [cond_true, Option.some.injEq] at h; subst h
      exact resolve_sound (ha a rfl) hx

theorem inner_ok {g : Table} (hprem : ∀ code, Sat (value g) (premise code)) :
    ∀ f t s, St.ok g t → St.ok g (inner f t s) := by
  intro f
  induction f with
  | zero => intro t s h; exact h
  | succ f ih =>
    intro t s ht
    obtain ⟨hdb, hacc, hlast⟩ := ht
    rw [inner]
    cases Nat.beq s 1
    · simp only [cond_false]
      generalize rdv 8 s 0 0 = r
      obtain ⟨v, s'⟩ := r
      dsimp only
      cases Nat.beq v 0
      · cases Nat.beq v 1
        · exact ih _ _ ⟨hdb, join_sat hacc (get_sat t.db _ hdb), hlast⟩
        · have hc := ofClause_sat _ (hprem (Nat.land s' 268435455))
          exact ih _ _ ⟨set_good hc _ _ _ hdb, join_sat hacc hc, hlast⟩
      · cases ha : t.acc with
        | none => exact ih _ _ ⟨hdb, hacc, hlast⟩
        | some c =>
          exact ih _ _ ⟨set_good (hacc c ha) _ _ _ hdb, (fun _ h => by cases h), hacc c ha⟩
    · exact ⟨hdb, hacc, hlast⟩

theorem outer_ok {g : Table} (hprem : ∀ code, Sat (value g) (premise code)) (blk : Nat → Nat)
    (NB F : Nat) : ∀ f j t, St.ok g t → St.ok g (outer blk NB F f j t) := by
  intro f
  induction f with
  | zero => intro j t h; exact h
  | succ f ih =>
    intro j t ht
    rw [outer]
    cases Nat.blt j NB
    · exact ht
    · simp only [cond_true]
      have h' := inner_ok hprem F t (blk j) ht
      cases Nat.beq (inner F t (blk j)).n 0
      · exact ih _ _ h'
      · exact ih _ _ h'

def empty (c : Cl) : Bool := match c with
  | ⟨p, q⟩ => Nat.beq p 0 && Nat.beq q 0

def start : St := ⟨.e, 0, none, taut⟩

theorem refute {g : Table} (hprem : ∀ code, Sat (value g) (premise code)) (blk : Nat → Nat)
    (NB F G : Nat) (h : empty (outer blk NB F G 0 start).last = true) : False := by
  have hs := (outer_ok hprem blk NB F G 0 start ⟨trivial, (fun _ h => by cases h), taut_sat g⟩).2.2
  generalize (outer blk NB F G 0 start).last = r at h hs
  obtain ⟨p, q⟩ := r
  simp only [empty, Bool.and_eq_true] at h
  have hp : p = 0 := Nat.eq_of_beq_eq_true h.1
  have hq : q = 0 := Nat.eq_of_beq_eq_true h.2
  subst hp hq
  obtain ⟨i, hi | hi⟩ := hs <;> simp at hi

end CC8

namespace CC8

def blk (j : Nat) : Nat :=
  (cond (Nat.blt j 24) (cond (Nat.blt j 12) (cond (Nat.blt j 6) (cond (Nat.blt j 3) (cond (Nat.blt j 1) 0x40127087510804012a07651080400e4087410804013804321080406403fb714101700fedc10405403b72d4101300edcb30404403b7294100f00edca3040000007f04032ea54101e00dcb800400a400ea9800400a200ba9820400a000ba980040000005f0403b71dc101900cba750405c032e9c01001e8032e9941003b403ee5941003ac03ae5941003a403ae58410039c02ea59c10039402ea58810038c02ea580100306c00cb865040542fc02e6184100900db7650401c198032dd94101100d97650403c0325d94100d0b500b97610402c02a5d941001c80361d8c1001c00321d8c1001b802a1d8c1001b04009876504006a000001f040261d8c101100cb6540400a400b96570400a200b96550400a000b9653040075009765004007306e0087650040000003f0402a6108100000027c100cb6460402c7008764004028029d5101008009754004018180021d510100478021d50810000002fc1060007654604006700b963704006500b963504006300b9633040000000f04021d8cc1010008753604038021d4d0101100765340403c01d94c8101600b96250405002e588c1004008752604000000af04021d49010040076524040000002f0401d9488101100843240403c0210c88100400b9615040000006f0402e584c1008004321604018010c84810040043204040000008f04010c8081 (cond (Nat.blt j 2) 0x1007f47c02a615201007f83f5d5201007f03b5d5201007e83b1d5201007e0371d5201007d869032dd5201007d0369d5201007c8329d5201007c02e9d5201007b8365d5201007b0325d5201007a82e5d5201007a02a5d5201007988803e1d520100217c0078c7f4361d520100217b007807e8321d5201006f87e02e1d5201002178006ec7d42a1d5201006b032d952010069c32a60e01003f832e5ce01003f032e54e010069032d94e01005fc32a60a01003d832e5ca01003d032e54a01005f032d94a01003c032e50a01004b432e10a01004c432dd0a01005d032d90a01005fc6e421d50a010039832e4ca01005ac2a60ca01005b032d8ca01006c421d4ca01005882194ca01006c81d94ca01007883710ca010078032d0ca01006f83690ca01006f03290ca01006e83650ca01006e03250ca01006d83210ca01006d02e10ca01006c84f021d0ca01006c04f81d90ca01006b84f41d50ca01004b832d946010038432e10601004dc5c421d50601004a032d8c601005b421d4c601003f82194c601005b81d94c601002ec32dc86010059421d48601003d821948601005981d9486010048021d08601005d0210c8601003d032d94201003fc4e421d50201003c032d8c201004d421d4c201004e01d94c201003a832d88201004bc21d48201004c81d948201003b021d0820100580210c8201 0x100e82e594c641007dae5d0c64100aa3b72c864100debee58864100de3ae58864100cdcbbe61d88641004dfadd4864100dcae5948641006aae5508641006a3d95086410069b9950864100692d95086410068a9950864100d9ae58c86410049edd4c8641009bbfb72c241009b3b72e8241009abb725824100cf3fae5824100cebb6e5824100ac3ae5d824100abaea5d824100bd4ab6e61d8241008fbb72d4241008f3b719424100cbbee59424100cb3ae59424100793ae5502410078bf995024100783ed950241006fbad950241006f3a9950241006eae9950241006e0bfae5950241008a3b72cc24100bebee58c24100be3ae58c24100adc9be61d8c24100bd2e594c241007fbb72c824100bc3ae588241007ebb71482410049ae5508241004939950824100ba2e58c8241007cbb72c424100b93ee58424100b8bae58424100b82e594424100582e5504241004fb99504241004f2d950424100ae2e58c424100adae5884241001dedd484241003b2d5084241003aa55084241003a195084241008d03faa6201008c83f6a6201008c03f2a6201008b83b2a6201008b0372a6201008a83aea6201008a036ea62010089832ea6201005f432e5d601005ec32e612010088036a61201007f832a61201007f02ea61201005cc32e5d201005c432e552010088c3b6152010088437215201007fc32a15201)) (cond (Nat.blt j 4) 0x1010abb6e5da41010a3b6a5da410109bb2a5da4101093eea5da410108baea5da41011a49fbfb61da4100323b0023a8011949f4ec3b721da410118ca83faa1da41011849fbeea1da41010fc9f3aea1da41010f49eb6ea1da41010ecfcfee61da41010e4fc7ae61da4100e8bfb72d64100e83b72e964100dfbfb72564100df3b72a564100debb7259641011b3fae59641011abb6e5964100dd3fb72ce4100dcbb72e8e4100dc3b72a4e4100dbbb7298e4100db3b7258e41010fbfae58e41010f3b6e58e41008c8d9bb71d8e4100ec2ea5d8e4100fdc8b3b61d8e4100fd48caea1d8e4100cfbb72d4e41007cffadd4e41007c7b6dd4e41010b3ee594e41010abae594e4100a83fadd0e41009fbb69d0e41009f3b25d0e41009ebee5d0e41009e3ae5d0e41009e0cabb7190e41009dbfad90e41009d3b2990e41009c8fe3ae590e4100c8bfb72ca4100c83b72e8a4100bfbb7258a4100fc3fae58a4100fbbb6e58a4100eb478bb61d8a4100eac7a2ea1d8a4100bd3b72d4a4100bcbb72cca4100f93ee58ca4100f8bae58ca4100e84ce661d8ca4100efae594ca4100ba3fb72c64100b9bb72e864100b93b725864100edbfae5864100ed3b6e5864100afbb72d4641005cfb6dd464100ebbee59464100eb3ae594641008b3ad95064100ad3b72cc64100e9bee58c64100e93ae58c64100597add4c641 (cond (Nat.blt j 5) 0x1017a2596cc6c1011a1952cc6c10179258acc6c100ff150acc6c101782596c86c101182552c86c1010f9952c86c1016ea58ec86c100dedd6e98681010b9d0e586c100fb950a586c1010a9d0e546c1010c95258c681010c152588681010b9524c8681015f10a1d4681014b50a194681015f4ff90dd94681015ed09d94681015e4c9d9468100ee95098c6c100ee1509886c100ff9518c8681014ecdce1db2c2c10148d4f2d8281014dcdc61dae82c1015d2596e82c1010b1952e82c1015c258ee82c100cc5d4ee82c1015b2586e82c1015aa596d42c1015a2596cc2c101082552cc2c10159258acc2c100df150acc2c100fea552c82c100fe1952c82c1014f258ec82c1014ea596c42c100fca552c42c100fc1952c42c1014d258ec42c1014ca58ac42c100ec9506582c100fa15259428100f995258c28100f915258828100f89524c828100f815258428100ef9524c428100ef152484281013dcc9d94281013d4c5d94281013cc85d9428100df15058c2c100de9505882c100cc1509842c100eb9518c828100eb1518c428100ea95188428100ca10854c2c100c99085442c100db1054c828100c89094c428100fcbfb72ea4100fc3fb72a64100fbbfb729a4100fb3b72a5a4100ad8fabfb71da4100ae4fa3b729da4100adfb6e9da41010c3fb65da41010b8f8bb725da41010b3fae5da41 0x101a9d5d1d32d8e81015c9d3298e81015c1d3258e81015b9d32d4e81015b1d3294e81015a9d3254e8101ac53ae1dae8ec101bba596e8ec1015925d2e8ec101599952e8ec1015829d2d8ec1014fa5d2d8ec101582952d8ec1014ea9d2d4ec1014e25d2d4ec1014e1afa592d4ec1011fdd6e98e81014c9d2e98e8101ae25ae94e81014b9d2e94e81019d52ca1daa4ec1014aa5d298ec1014a1d2a58e8101499d2a54e8101491d2994e8101489d2594e810149152594e81011a6dd798ac1016c372f8cac101a8ae5b8cac10118edd78cac1018fd1de1db2cac1011d61cf2cac1007d614f2cac10188d1c61f2d8a81018847c6172d8a81017fdd72d8a81017f6132d8a81017edd32d8a81012a153258a810079e172cca81018ad1961dae8ac1019a2596e8ac10199a58ee8ac10109dd4ee8ac10198a58ed4ac1018850ee1daccac1018fa596ccac1011d9952ccac1018ea58eccac100fedd6e98a81018da5ae94a8100fddd6e8ca81011b19528cac1011a95298ca81017bd69e1da4cac10119952594a810168e1e58ca8100f861658ca81011815258ca81018b5795da10ca81011e9d0f2c6c1016add72d8681016a5d32d86810169d0b2d8681017ea596e86c1017e258ee86c100ee5d4ee86c1011b1d0ee86c1017ca58ae86c100ecdd4ae86c1017ba58ed86c1017b258ed46c1017aa58ad46c1))) (cond (Nat.blt j 9) (cond (Nat.blt j 7) 0x725fadac101e8ea5fadac101fa97ff61fadac101ccf727a9ac1017f5cc771fa9ac101def65fa9ac101de725fa9ac101ddee5fa9ac101ef97cf61fa9ac101ef17d321fa9ac1017db69fa5ac101ee17b761fa5ac10036ed0026ee01df9ed17a61f72da8101ec979e1f729a8101ec17961f725a8101eb978e1f6a5a8101dd9d8ea5f2dac10045a000336500dca800407717a75e4a87cb6b0400cd840372600101db5e8dcee61f2dac101e856e61f2e9a8101dfd6de1f2a5a8101df5cd661ee9ac101b9bb73ed6c101ee2e5bed6c1015e7adfd96c101b8372bad6c101afb727ad6c101ec2e5bad6c101aeb72fa96c101ae3727a96c101eaae5ba96c101ad371f996c1015a76df996c101ac373ad968101abb73a996810158edfa9968101ca6a72d968101c9e9f2d968101c965f2d968101a93b73ecec101ddae5bd4ec101a8372bacec1019fb727acec1019f372fa8ec1019eb727a8ec101db2e5ba8ec1014b6dd7a8ec1014aedd798ec1016fadd398ec1019c372f94ec1019bb71b94ec101d82e5b94ec1016db1d394ec1016d2dd394ec1016d2d9394ec1016c1d3718e81016b9d3714e8101bd54b61db2cec1016aa5d32cec1018c5d72e4e8101699d32a4e8101ade9f2d8e8101ad65f2d8e8101ace972d8e8101ac6572d8e8101abc9fe172d8e8101ab5d72d8e8101aae932d8e8101aa6132d8e81 (cond (Nat.blt j 8) 0x5e7d78559dd43b4cb175da9e65b043f6dd2010ca954804fc8fa3b6d84241eda610905f969d2d86c174ba61a043f6e9e0106093b6ea5a41674003f129d0fd9fc99ca6f04b552300e6535058d1899691efdeddd258c681749621a05d258ca81edb631907b6d886411ed2797a03398c842410119448c3d11fd0dd9dc8ffb6d94e416f74fa5342d0b1ab8c0ca740804329d0a0139d2588281742961b07b69d4a4137b6d8824176f270e6521090421084201010ec3e43a94ad0b59b4ca51d48d528c3f72a2014226a40fdc84804032a108122c84a963a05d6a58e810fda74804210c420173dda7e65b07994c424100380fe58b43f29d2013f42c8910f11e03f6e6201002ff72ffaac101eefb73eeac1002edee772fb6ac101edfb73ee6c101ed772bae6c101ecf73ae9e81019ef63ae9e81019f323ae9e8101eb773ae5e81019d763ae5e81019cf63aa5e81019d323aa5e81019d2e3aa5e81019bf71ff9ac101f876dff9ac1001834669d87fe6b04077dedcfb6b040664ed7fb6b040665dc7fb6b040060b198761fedac1001869eb9fa6b04063fdc7fa6b040060998e21ffb5a8100182463687fec6a040060898d21ff71a8100182063287feb6a0407fe63087fdb6a0407fc62e87fda6a040765dcaeb6b040763dc9eb6b04062d761dc7eb6b040630da7eb6b04062eca7eb6b0407a7d97eb6b0407a5 0x5ec1bf4b8418ac0069432595201240325950162cb97e65b041b5c94195be418a895ba63a04af077ab602cdad00321650b042ad9919a2e5798ec100c96560432594e010c95328041a404eb1ad17a17c577582cce4d184767f5f75a157d0065201051f9c060c5bc14a0ce89f8346274018c8041060d805aa220076321807a8c842410069d39418a81740ad00cb84204f43e3ba18b06580bda13258a810a64149c580036e9941060dcd83a98c864184ba63a0404bf1a116e56b1caec02595001242997e8f88eb96f9a816b96a8cf102f445b903f715201060a818721bfea63209054c9842c12a37a0012e85f05e1ee5ddc5a4ec1598025951c133100954250402550d4107e47f7210fdc988041f9fb41ec018840c1eb62109059d8ba03f71d201132ea621090487e3521630b05486582c163c5fa5f632e00dba950613258e8100a632505acdf981862532961b049d1dc4013a75a962a04bd9d060fdac004a91380710f02003f6e9014b0060d01e97c95e14f93c13891e9c6ba1a6db9e65b04a8403f6dd016ba6e44244203fe3fa376324501a4d7f932c2b822c0fec748041a9ef81833653210905f769d75e63b04016077d1310690720e967c476332bf6e6810fdb9780459832a5ce010ca974807b6a58e410097431048ebb6a50e41edb63090530ca9418050658c28139fac04771351260e06710be)) (cond (Nat.blt j 10) 0x45981853fc325cc601015dc213f0ea07f015d88e089489c3844f9c899d98e16f96e8ab83a1df18996d1698ec0ca8d881d8c82010af097bc9bc183e0610028032594a014770c1d88420113767e0b0002b0384f8418a2015c08c8884299e902ed4f9f804e00326108106f5ff5ad4cbd4389695ad58ed88612594e810c1833975ba3b05ff1dfcb008b95b07ec4d0bc82dc18254ee8ac1eb6532907b6d8ca4184c953a07276d96810001d4c8c1066b421cc820100182865d4e586c117ad8c8641eb632090402d8c941062d13e42b018b20f600ee03d818a9061d53e93d13595007fc7b81938755b418f20737710a852b7ad066e418aa061d81955cda8c6e8025d80c1241873121321760b04d0ddb4cd43cc2e01edd254ca8106903ae5d4e41b97ea5b065ee94e817fbea53209040064bc182f1b162067a56a00874310419b1008732604ec8186b0097633053fde84f071007632005fcc325cca0120325d0a013285b23fc006532305ef03e9fcbad8c4241753960b05ca58c6814e008721080400e9427631a05ce7a98c4241eb973190421cc4201006817bd4e53c5dccbb45c9db74a05fdc01b04eb7270cba748042ccbd0094ba63a04ba1ecdedd0a5946810be72feb97519065ee99681061aba9944241006ec18320619819750644e776913c2a50c96328041985dd8202f420069825ef5313f7069 (cond (Nat.blt j 11) 0x7ad4c82413a00b416506301784a8c9fc6a16a48904b06a440678dae58ed7dcad52fc18ee0ea1341ae068f418faeb53109043c06953805fced0e8baea596416805be27c2a02231295ac060b869569869850e71310f20eb068e8192b063dc1fda7f008491e8151330619c05a50609c18a20f2346a1361687aea58641eba9609045a12ac680c17634e016e89e09f07fc4956a0182a1a21a306c1a17206a666c1cd806901b55f84061feea5d4e410ca9728044ec1d802795b726617f33d1225a50609c2add4e58ac106d07607806e062fc192b123070539621a041b802722760ff6666a06fa1f917b57c7fe5a2060901a300648418ed2002e5d541060f1f9c18627e5532960b050c12881877070177a75b63b045f0c86582c116b2d5d032a4ca01ba9e63b04026b26f0639818fa0f863f6796f31f21745757f757b7fd72714b24183c7bf10187206b0097533045dea56d8ec156f1380003ae55410638818f6068949eb9532904512516d16916737e36aba9e65b043fae9e01001b82cc186ae6532090402612650ee5717f316a061b0182e0a9653804df3ad4c86415657b31240a6a97b53b0418ef072eb6510905284057e26022f22d1e30e956c7ee16641698192a0feb988042cdec4807d396b419646715f327b1ac063b018be131fe6510907f994c24100db97404187b478edb65090435af3018e6 0x12fd2266a523a3250c200bbc198fd0186467c00bec1a652ee2246a323832300a9655041a6000a9633041aa706a9402194d010659c192306a881d8c4201a95310904d00feb5507fad4c64160183c6664220db9a94c8424147316f009dc19a9003210004ca18c68112112afe5320904dcdcb18c6810fdc72804ab803a94c4100ea6350402ee17700eb65504bf49e8ef45e402ec62a2e81f15f2061d07c87cc5d42b4182e601a6966e20bc19a98f8894fe9ed9ca9bb0db82d8593ae4c824184a932a05d6a4ca81064e04068a5a84196a063c3ae54c241e53210904fec7a87903fc00b21301745281e900b949a110699003ad8d4116d666fba963907aea58e41a96b53b06ea58c241ba9631906ea58ca4100feba6041d83faea2017f26b466a0a61340eea594e415c18e26005f82b61bf5e0061887802984913f04168eb32109041928a75b32b0400a41baba96219044c802b15f32b523813e5e10618c6ec2946e9300eba95043fae5e011ec00feba405fa0b08dd858c28dcd9af1a89a062d58645cc2b80067a82fd6f4183f064f0192821cd5aeda8450af00763220438025c5c4fa02b0388056a5fad6c106d062c4b00183b3a916eba97519044a97b63b0419380bb06b4eb003c43d02a5b88e9aa5ed96c116a01798aa0ab04c56d06b97f002594d41ba9650906a5bad6c10ec136062b019300a4567)))) (cond (Nat.blt j 18) (cond (Nat.blt j 15) (cond (Nat.blt j 13) 0x1feb6319046849632a05d658ca81064ec192b066e56b07e09b406a73691f224bd1ce5dcdfb5af5bad9d418f726f677064d818b94a1090b43c459403353686a636426d26e26f207c5ba9af1fb052f3359d818b84a0feb653904192806084e8c4d818a935dc55cc193473766d063bd9cc18f5066f89c83066b8014c854116242c0f41f22a100c34192c38066a063b0032a588126b26c12027c067b81966f653209043bcb064a4067f33d266667063a499ce42b1f200ca7460419eb065bc40ca9638049a09e019a606589f95dadad43b10ea586811b0064949a461c033d33967b32a2909c7a4ba803fad9412f91a32621ed0679c6fc4ec19b3261662063907959a18f867e27686b266a1a61ae062b1fd95a0de099c4ac187efeba969049d83a419a2531960b07d94c424106483ae7d96c100b90bd018e52780ab44187b061b41a2a97ba63a045e859bfa99464157500cc08e5ae09b4ce030803220754fd061ddcec067033232e2376b626b33600a9635041ab01ba2374402594d010fc17a0065313055c4197606690807c0700725fd575ba93209053881e06f0197d0818b02bb26906b07501d7258a8175c932a06a5accac137afeb32090403282f706a94aa5bb01a731b1634062d803aea401061ac183d7a96f56a34a33f90f90f1268932ba0b046c8032dd00174c932a05d2e8ca81377fea3209040 (cond (Nat.blt j 14) 0x123e001aaa0668855f7066c0ad8371d0a014e04ee2f3feba6590403b63b2066dc1a33068b41a6106dc1148196806591ba8ddc18f42396bc14197ffeb651907fad942415f02232bf2b70063101057c419aa2b076d4ad1800659019b3068f41960373235064e8b066d5af81a2906db08d81c49b7fad842413bd2b4112ae9d6d86c12ad19d0ad86c11c600193c36f6ba0658126403fae941063c7fa984241069fd6d92d10a5d4681c9eb74a0437250a01004d92b93069ec18ec00e9ce8cdd819fe06d843fb2a2010fec98805869300eb63304387adbf8ec1feb3219048064d019306b63630638003a98dc16a7064a46065c819625e32a422f16ffe321090419ef6fca75e32b043a018e3ba9ea7b0727ae9e810019b736b0c1afd067cc1a2706cd960b01019e70668c29452c9fc6d019732794a847c6ea1c18e00019b4066d8da894002190c4106bec6981b361a7067c41a2506cd0b502bbadbe96c10679019a00a2fa5320904727b1ae1b01ad065bc19654a447a6e60a974280418bb00ba97507b2a5d641475062cc9c99ec06b237437006ab49e87f49e49eda80192222a0a951bd9ba1fe0cbcbfc689167630606cb819ff067ac427adbd4ec110d065e92afd4c842411a32751aa00dc47e99f419724371f41fd6c0064c419610c41475b2066fc9cc7f8036f13f433160feb630907fad8ca41 0x1068c71fad9681c7eb63a04014c40412e60dc7328059aa5cc84241fb6510904192a0dc9738049e7727edac10108419a9069f01bbf0a007f068993acafc1c1d06006bd002e9d5c14fe065a05327273f632109041c019ec2be06898a1b1066af2bae5e81062a3ae7d8ec11b0067f804e60c02d94d4106b63d2fc068725064f4fd82a53ed4dcd81dd403fa06984015084410680e2078067b819e6066f91945d7f9948641061c0a436081aa522d6e84f806c33d06ef03958a8196e003067fa5d6d8ec1065a8cecbe41826010941a7006a909f6e94c864106806ee01a9898bdca065a819682b90e1975b61b04cc037294e012c0329d44142a751a0403ef066d018673ff066f12e41a6a069f81b81975700371d1014b2067ec19f527606206ec96e01916d14cad86c15ff2f00fec428072badd281069f019612b0c4eb53a042dcc9d0cbfad442410dca428050aa5468100b9513040069801a7406e8c9b298c842413a52eb065a91c7ea65a0589418614c19a80019700679c1a3d069c41ba008ba48d53066bca8419e92ef4a64ec065a01ab9321064a82b004ab341fc9066f0306ae06224742a61b0403b200a65350432e98e014e72250618c19e4064c4994b818dc000ba61307fae9864138be49881960067851f804a34e500ba742041aaf4ee064802884d0bdc02a5d081064f4447b2ba066faea584241)) (cond (Nat.blt j 16) 0x106cbc1c3e00c974204ad01d4cf50b81dc40c5c4690aec1aaa3a6b532109046b07896b019e67f0001bb04a50e73ba6801712eab653209058941aa2177c75eb3b04047b47d4794770feda88044a43dc3e03fb6620107706dc90a10b90c10b019fd0689c1ad3da9eb6b0425603340e306e6b8063c81f102e45b242506c001ab606ac91e51d43d01b7042a45b066dd08909819fb0f542e2a5070d4a981b24008543105b2ae48214c42012b23a26b3349066ed1e475af11a8ee994c64106bfc2f43299520176100dccda82eee98c82412f775ca63a041a750018c36a5d2013fb1e82ba063a0006df10f93063c41877732ba0b058cae82c163b27d069925cee86c1362066f0043aba96519058c819ae061c8012b57b3a20dca7480403f4067a433f253175c963a04c802bc1ae506ab5a6a4711065a0ae004654614340e03f60e13fa3f24385c3725ca01279631ba0b04018c40c106393b2584241463360ba6310904cf42a55c94a32a7adac13e8065f4006dac1a7700b763704fc81ab406ba0196f003210104197073036dcc84241067f00258c9012a126a3e52fd0dc954804bec9530904025d4c41069f81a3ab653109045c15bb25394ec1ec96509042b1085942c100964200404310ad3e606aa01beb06fd01aa633433c12d8c842412773263bb0dc974804042e3bb066c02a8f8d3d13b8ba01aad (cond (Nat.blt j 17) 0x1067955c402d8c0c1621b30b04badf94187906eb81a613f21f400e56c0dc96580406f6197c81901b69ba321090559dd728ca81001ab8009654204d82d9484241061dc706d902f550097523072578cac1174001b2b06cb53845e41c731f806df419ec1e332406bd4bf81cae2ff73406acccf01f81874ec963090725ba8ec1c96eb3b042b14dd8c28161f88c91ca594681a65b31b053b818683fd65ba31a07fa8c4241011e93b42a5952014214b90a110196072acaeb65a07b298c641399e0006cf01c7f06ce8fa1d2a58a815819f0ca6eb3b07b298c24100feb3505ea45881b72ca6e32b05d2988681012e81afb06bdc18622ea071e8bac1b3506713906688b1bf0648019ac4e206c941a0fdc029d4cc14ae0760dca7280418a4eca653904029950010dca54807297acec1feb3109044d9ac58edca99468174a652a04bac1b2a7a9012d12c01bf406cfc19ae060e04bc4c01aff06aec9212e0fb52941b57a3b2a54641ca9eb5b05b886e8ef4a066f329394ec1ca6e53b04395d298ca8142a631a041b23001ae806fb41b3806ad2e54c824106bdc4cc1c2d06c8c1c6617a1b220ebcb903d55f0547fc96eb5b0725b94ec11b2fe5310904047706bcc1b294be4b8ea5310907fad4c2415b01e67f4067a80474106bc7956bc19e97f3001abf4a44a0473431068983fd0d44810e4182812b070941afb 0x106ab81b6d0fc62a001b3256006bed6c44eddd41a69eca961904fb02a58ca0106da8d9989c04e92b4328341c30062a8e06a914f41af85ae138662066a8de51c4009e9c406c9800668bb258c641294d8006e954c41ca0066d0599397ad948641275067fc99cde46a875e35b7141bac00965310418f83aa07906389f264069f90ac18e0203b3aea54e4106a8c18bb470076fea6539041d13fc1c83ec052c2bc0b5629dcbfe5b0402a92fddcfeb9a041c2452d061fb73faea81069dd4c181e30a96528058ebb2594e412b606e80053406dbc1b71071bd4946f41cb7362073c8d8c1bad073c02f02e8025d8dc1072d018b9447a07a878c9cbadbe8ec11b223a07e1b3207b89a3adbf96c106df81b3afeb5329042a87856c365f94ec143436736972cb31a04365d0a010fec728058c16c91bc5dc05294fc06e901ce71a806bf81aee76f7f543006efbe8c842411ad3ba06dedae818a8069c09e4306ab919d1b49d65d6ccac106acc1abd060c4183f069a404f9668678c75e32b0403ad89413e2feb210905d32c86810148d4954853fc1b6006cf93d06b01ca606ec02a419ff276062a41ca2072901b7c072fc2a86c86806842ad2c92e12d12e92d81aa706ac41aab0da732804029d0c410a00666fb2a58e412261f00698018a2228441b77425749652a06e4c842412870f43ba6721fd145fdd32cca81))) (cond (Nat.blt j 21) (cond (Nat.blt j 19) 0x10750730ab06ba45f568bb25d4e4106cf0006f881bec57852c3b507594ed81c341ad2401d084413be0dc7418045b01abb06adc187b06da03fad5201eb6530907ad48424106fbc1bab00b53250419d9bd8ac1a3306df002d940c1170016855f41bbc524228074887f07f5d28ad4418ee4ed81b781ea06db830658c03ae5d4156322a626062d01901abe06fac1a018b806b901c734b12018c0361066071a44f018e3064f419c8a41abd062cc05214a911ee8bb0d80194cf819e2071a05c01c2b0638bb25d464106506cbc1abb062c4006bf8ebd9898f07941bfb7ba17233c001bb84fe1241254a6eb6531905ed819b033a6b20709c1aea53d3bd06cb018ae06ae018818b206af81c6d4ab00ba65204994006be93ec1c2306d841b397ba4c3062901b2633206ba024a37a4069e019a23fc13306dec01363aa069dd8f51d8780057657206dc41b377b8453d41b67006542107b1908641072fc1b7f067a019ea067b81b3d06bd93dc1bff1ef1f0567144cce9c4d18e98d1e890b86f41bf31ae47316a06b93b1d4424132d1e906c947ac18a706ac50f818796ccac1afb06add293a9fd96c11e7c9ea74a046b8006eb41ba906ce53cc1bfb37c0f90fa3ab47b201aae574061d9806be2e9f996c118032a5c0152f00ec975047e3b1d4c64106ac01b6f070fd1f4fc10ee986811e0004f1dd81a6a2ed3ee (cond (Nat.blt j 20) 0x419390bd001dae071ad3dd18c05f35e15ef06926eeca9659042b09b82e54ad79461bf4fa076b01c694f5461017c41b392c193b0b8001c6534f94b84233c1c05eb07190c3e472706cfffad94a4123b063f03074d81b3a0dca8480549803bd849652a041c624ee43a27a06fb09e405b85e672206ce81809943064d01a7406cc8eec1da4071853b4fb8c92e5f94ec11018fd064841b270b1016d97a1e2647203aa0af335069d8372612011b90af3b806c941da1070f96f93a8facc842a5cca01c97e53b0405b15b25e45e006a881beb27e4bf1e6695a49808fcbe571c1c6918e982ac1cae072b16dc1928ec96529042ac3f01b212ca5ba07ceca9609041b74ec9752904025d49411b23bc016b01be62794bad9482410718c02d94941b65ea2b052dd584bc6d97a8ec11bd069e419730f4301b2b181aff0c24b13ba3b9062cc1c6e071b11992c005a85b6408d4be42e42881af80169d6d4f234eba962907b2a58a4107f06bd405a50669019324e765ba32a04ad3fa8c8641062b01c6707197fa884241749651a0596e88681015f96b15f52ad4d4b94622beb97529055c81b610638c1aed0770639c1af3072893817072015f16a95ec1bb54a95332e3108a41bb1070d4014c80810819650ad06bf4d9d5c01b3f063841aeb075063941af1072812f95070015e96b003fb2d4122736d072071d55f818ef 0x10748939c21cc8601fa52109041933fe5210904c81cee94a817f7072e36df94ac172e84db73a04372102017c1861258828106262c5aafea6209065ee98a81018c58cc1a327be073ac19bc57406b9818b21fa066c81d37072e50990959f15d7faa59641fea531907fa948241141ca2070d83fae12015a9974a52b041baf46897ba52a05a64187e064901cf101d9c1cb284ba53a0612e94a81072c81a14f94c42e98ca012e906eaba9bd4ec15fc018998958c81cad07542d0728c1de0074c403ad94c100e965704da819c30ac00fedb50571ba2e2018c18b81941cf5072a41c50a41dbc3682a00672a1123066a81ce3077a41cbb268feb52090530d4e9f0670eda848041974064e15ad5947a81b7e1c4018ac50669c1d7943eea59641346d7b6a5964111bccb8caf4258c86012e42bd531001de707291a530070b8af0aec0065a8037210810dc84180437210a010fed848055adca86e6a5ed4ac13e6849721a06125cca81063ac1865072e005f3065c14dea5b2d6c106d8400bc52a3c05fd07680d85e84abd8951e4ac14e9490fb9584a962a05fe005ed5ff5ee073801d49eca2486230bc32537e1c5dc03fa55410e3dcafe9b065b2d4e815ed5efa6cb53a0438819fb47384a632a04cd13f405e75f906f27567b1700e05ec00ae82c94806141aae017957cc1b49c8637706cd42fc05f20cba848049)) (cond (Nat.blt j 22) 0x41d2284da63a0613694e8153a621a0769bacac101ac1a95ad08e12bc1d2d66f0af23c66984d973a04025cc8c10759c0194c9411bf07489c06a841bf7070feea5d4a4163f84dc73a048d9accd4e36343f423884d963a04986136a4e81141bed63823b73ca62a041bb6062d2e9884241074f869d68b65bacac1019e81de9a93cb2b041b7a653b20b04192b074a0843cca9532904007489a9d9d9a852634070a401950141064e8d218c4380c06fa9aa07073f51dee994ca410065305048c01d2362d753cb2b041be1069bd9e88a01c3522a4360da954806ea54ca4101a819bc606f90b1d8ac2e82a594201b65321905ed91bc9c01e38074a568419601fd0c19ea97cb53a042e19d019b306eed6c0067a67622222162f223188b50ec067b66a67918325942016250b4075b41a68067a0197600eba600594ee8ac11fe6377b046906fa01e320748c1cef57b064e8e88365cca014a0019959901ceb0600b346b7c1d3e06f901bba075a419e45ab0fe15eb82a119c1be60ec438078c01d21073b41cad63932357900532030403a995c15a537e53fa9942415c0661066bdb06ed8196e067801a6006bd01d6506ec81bb406f801d3a075bc1ce70af467077f01df8072f41dfa22806381fb01ce53cbe858019e82e60661018b2fa5321905ded600db842041c6506932606c6355b34ee33b018f019ad (cond (Nat.blt j 23) 0x4ac88b406f36f47236a800ecba3041ba606a801a20378065d0aa926b7072c13d81c742245fa170d96ea3b045c006fc003210305a91bd87a88e88b41bbd063f418a7075c09afecc842410ca95abf6a7acec1072950dc06ed06df99c5da0c872c2c1071edd770ca8101bd5ba9a901c396f2072b4032a58416a50ca849fc1a74975cb3b0432eb5ef01b9dbbc1caa078d8aa47e17b8892a5b2cec1075981bbd06bcc8901973a95b32b041d406f36f7070e59e01bb7fba653904365952016262796a6071fd1e4a907cd7a6996ccac1d96eb3b04fa406f06ee6bf07b07acc1a85bc1ba01c1b6e073075bd2b5588182867b2e212a4e107aa818ae5fb5f32e626f07419b9da9c1c2e070999e432994e0107d081e5ab89d419eb622070cc1a2501af53f4192e327651ba0b06e994424106db8cb006e56ba12627c4ef272064cc9c01b6b01ba81d61094f12ed9d449006b86e5075801d7c676071ac9afed94ca41593e81c53841dbd1f406ad81d37070b003eea541201b6706acd8e98e17e97f8194182d07195d7718a81070903e9ae41d2d621cb0b05af258f2cac12af84a973a057ad3faa5b2cac1739621a0406ba6af075cce1ec074bc9892e53c81d3766d0718998d9e41db72650b966f0719a1369ce8100a75230496e21f773a962a057d819610638c1be96ae06eb46ddba63cb2b07697acac1 0x127a001dea2fa0e51c0760761075e4dd01bc1bf406d80f9819e2621ba0b04c9418ed975ba2b041f81a68073801e2166466563ba21a0765ba8ac11bc01c801cf90053212041dbb095321804214c8601077f41d6d6f7073b1c8c1cbe6ed072b9db13c12b4bee17658e810c3a0b0729dbc8be042f70bd069841dfa63d63ea63b21b042f49880736077e9bd01ce96ea067a4196b065f41c6b070dc9842f81df80bc072958f1bc02edd7298a8101d95d85cfdcd01d81d6c367075a03c1bc81ce76fe07a8c1dba799a01eff341be100b632307ed8c8641632ba1b04bf41b3e06da9bb5d905f2e98c8641849532a04bbdba41c7e174a95cb3b0599c42e41382e684da92a042f419e8067f81c3aa92cb1b04072b06d89abdab58cb2c6c1072e5d7718e8101ce55071f5cec85a32722646e41733ef429427477ba932190418ec525085b806ba0df94c52143d42f2a1062b44085210804072472f06dbc1b3106abd94acc6c12b9095210804ae9e0b201c85cb9cb1ad5bac1e2906fb8192e062e019be068901a200789c03ee994106dad0a41c2d19cd59a8595c884e04ca98b2c6c1962cb1b048d5998ad04a369bacec184da62a0407286e547709ad41c6a160581e743e201ca5bf0032a594163d071d8ac048cf8213658a816406b5072a9ee8ca9aac8003210504be08a060c1c6b35be01de42ae4c32994a01))))) (cond (Nat.blt j 36) (cond (Nat.blt j 30) (cond (Nat.blt j 27) (cond (Nat.blt j 25) 0x41cb33641b812ca93c52b04d944c007b97ac76007ad1f85bd87c5b94a064f4032a54c100b5203046a5fac1cab7ae0f801ed9ea5ed01e3b009652304193306e9c1cfdba9652905ef1eb5bc47b1ea612994e81a65cb2b041ca606e8a54ec82c133a84a953a07b6a54a4101e85eb0862a079941c7673507aa41db9076d40194c80152b4b206d9c19350096525041caa7b406eb01cbc06aa1ba65972cec107981e81e8a9972cec16e50da654804cc9cf01d3320d98bbdd29946810f6066b8a98077a07ccc183906ebc1ba7060064bc1dfc01de44d41dff0bb076b41981e3d7c1dfd1019f06222e3061f0183806c981ba6073b9eb196cc86810b80af0ca65180407a57a1776701dfa1eb077d9e078e81dae3a9076a9d801cfb72a079f81ee506406e8c432d32c1a073a736074cc1d2d5a9d72cec151ea8afd8edafc1a2a072b819ac072c9ddccfc1c76078dca803acba03c217698e8101dcddc5df41841ba00769dcc41d2673d073e01aa0fedb329041ce740cfa16a58e8169cb4a1c1a7a078cc5081d3477906ae01ce06b501dc01c210a9975db3b04dc803b65d01073f59d0a0bb6f00ba01db41a7a073881b6afba9629042f1ac01cbb01dac1bfc218cb2c2c16ec85dc63a040768581b75075f01aa307494287b67edac1fed962904da7ed884241fb63209059a81a6d07898076306d801b720b16ab (cond (Nat.blt j 26) 0x13b822c7e2388a41db9341e3a078d802d94cc15330096533041be1060d41826eda953905da418211437335fd23184a652a041a2d0a2071a407fd061521b30b045073ccf982a007fb076c828c1f6a07a8402e548c184cb52a05d2a54a8172c3e20a4a7cb52a041cee381aa206bb80060841b657f61b27e02201fd00da84204eaded41e2707e858d41f6407d5c1f6a7a907bf41e7bb953219057f81c8d060a5fe9cfbb6a54641da9eb5b07b6a542410097513054a4bc0025940c107ab54b98434061fb6a794ec1072be4cad46c174a932a054d0ed9c801ae3321b50b04369c8601a7cb32a0407f71a47b21f237f62807cdc1c0a77c079b823755396fc5e62e85644c3c407f637e77b6ee0d96328045f112e601f8dfd01e7d7797af201c7206600653270402594c0160ea81ea3068d17b43074e07947c4de87b4a165632b51b04d42701efdf85eac4071d01aee3a61eb2007e056c068fc1d35071cc07bd7bf77377d7a900edb63041ee607a881e66065667781bf307de41f751a2581e760798ae54842410095325051301d2b776081ae91ea074c46f807ea06ca9eecdc879478a136d8e8113b5e284ca63a04584cb53a05cf2d4a812b739fe365bad6c1072ddee84e049007b506f81fea98ed4ac1ea5210905f998ee94a8106cc407be7b17bc77b7b9fca9659046fc3f2a120100dcb55041b2b0fd 0x10053213040254c90107ad402594dc156a5a597acec107390186c3ed060c5e841dee060e5d698ca810ba13a0bb001835061802f47c41f3d07e901ebb07ae4b0a0801e7b769081e6d079a5556759306fd8186a060ecfaddfdfd57077b1b640060d0a07ffdda01ffa07e8c7c02f01d93d0406d841da909ad0d060e1ab1df018b1001833073901cf8965cb0b05de8183600183c07e807b42e41cc1ee91c1ffc7650c1d6406a881f393e77f133f102072f89bcfe81c80060fc183b07dfc7b02e01c8607fedd90f99fc01ee80052101041d6206a80cf4207ad4f99fcc7a8457a07fd41f37079841a01fbb0619018353617790623f906400182e579062f4efa9f2d4e81073b8af418c1b2406506400182c56707ce81da106d3b906eadab1ccd9981dad001b7906de8182b07de879c2cc1b5fd419c307ce41da053d071901baa06ce01fe40798d4cae86c12346251ec231220073665061bc006de018361e50b107de01ac1941fef07cc481c1e61582060b5a85dc41baa0629818646314e9148c989d5e81ca2060f88eddcc9b80060a02c06079801ba507ddc02ea55c11e3069108a403ee95412f1fb53219048ec00609018310ac081e3c06e841c3b07dcc7801988c9da0bbc9a48e8ed1ce18888d849c00608c1bae06fa8299dac182700182d06dc418221be0aa07dc4191e07a981fe87ec07ca81ea8)) (cond (Nat.blt j 28) 0x7b258ca410019754bc078ddfd80062b818b00c18b87ed7b907f8c1e664390686b2106daeb97a051b01e39063e40062b818b67eb2e67b7066079cded41ba42b31c05ee065063e41ea207c997e65d2ccac13a64a207bfcdddcf958c0062a418ab07ac17b0282a369062cdfa1ed01fac5fc062910d018c1e7007bb81f2407ffc1c6b3ec00dca76041e300c1ba00065211057d41efc5f66667ea60a980061e818ac0a0ebfad88641321372527061fbb25886410018a306f9c1878061e8187e42e07ab1d079a81e7a07bf81862060d8182c060e01dfd2a2078ac1e2f27f065a4193b063bdec9188f9850749543fb07cb81ef8006520304019484c106c941b37076cc1d6d0768dea85e2132cca8117a52517900187407ce01aeb13c076c41ca7075fc0258c84106df3b6a4ca4107cd1d2a4c6813e400b9313048181d7d0c1aa9a63cb1b04de83f07a80061b81b6f74a631a064c6c82c11e2075b401802cc404106a8d684000b31050402cc41c157e00b2103041a7f0018720619428220619ddeca078dc1cf2181d3c072c372ff8ec1378069cc1b3d06d9c1f26921b30b053d5d2a48681da9e32b040061801ee63e3141e3206cfc18ff75cb32a0401d8c9014ee171162073370932b10b05dc58ec1d6a16213f00183c0619c1fab1f807d91fc03901d3107e2019f1072f42d53b01c6907af0014c8441 (cond (Nat.blt j 29) 0x56a1bc019b2079d1a060f4196c640063802941eb2201be37f4321061d01fe4071b41822067dc26ef76f066c418ae079cc0063d9ac82901eb107d941bbe5a6074b81966fea9639041bbf5ee426069fc1a7d5ed84ba32a058ae8c681849752a0482ad07dbdcc0192e060d4a9c1e3c974a62b040062e41f81eab07aec506589d8c1a7a064b03078b81fbd07199fec19f0fea630905adc00c19627e107ba41f3d32f7be078e026ef079e818bf070801e263b000186a6345cebc1e790789418be0018b4062d4780186933c07cece0feb748041e6706695589889b918b433e8076acf9ddff1d7a8ec173d5e2071801e2832b7ba078d0d958c543ac079d81e22062ec0062c418e3062c8ce54fc1dc1eb407ce1dc41f32101d159019353bb6b177d377070fd1841e277b932a0018af07b941d81ea307acc1fe107ed4c07ee41c2c2c707b8cdf14fd7fc1c68071981dac7f25f72ed158a9dc01f310c6563281a22079902a588601068bddb00062bc03f98d4106b060a81c01e61001c81e7f7e106ec0afc1d2801dad4f81f2c067fc0062e01fb3074e1ae8018c84c17e4065ec1d250798c1e3d06f85f80bbc18262bcfe6321905ef419344b8dcfeb7a052e41d3f07ad99a00062c41afe16f072e04dc0062cc18a5062dc1fe6079a418bb07ae81ac1e787f07bc2eb3c3101f2e06bf5efd5accb4df94cc18aa 0x15f20019757fe001cb2061e80065bce9c0065c03b661201001cae368001cad366001cac32700193a33900193a3e200193a00dcba50400658c03b6a101001f2600ba875040064c85dc007bf40371d94100193000ecb5304007b9002e5d5c1001c7c334001c7a2ee00283d7b700193513600192900dcb330400a1bc02618cc100286f764001f6e7f8001f714bd001ead00985230400a294021d09010028a300874220400a1ec02190881001f26006542504007c90ed400a1f0021d0481002874008641204007d9d4a0007ee96c00063c418e7071f81ff54418330729bfa988641061901aab6f3580063f82d01ee106fc92981f7507fed7999ac7070981c2207aa01e6c5b6072918917b81ca006fc042f9062e41863060f41da5d2d8ac1a75b62b05efd3676001c3b2f31f584ca62a048b298acc6c14650018f4063d818e947f0ae07dbc1e3832e063c4193e0a1896c01c7e7bc2244ab279074d01cf606b06ee8183da92b31b04bc86f00063c81c360639d1f42b1bd93a46dc18b147f7fb07480bc428b2078f018fa2ee1bb26a1b812f1e1062841e36064f09dc1bb806ec86f18cac42c1077cc0063c01e7a063c9547b07be41ef7066d81e78060c53cda9019f4079f81e7c06ff01e3432a43e063b419b007aa0036a5d0184a532a04183b6a582417f66a24f107bc13cc0061d4c8897f5081e36339))) (cond (Nat.blt j 33) (cond (Nat.blt j 31) 0x1001d240600ed842804590007a0e3105f0282713c0a0dc2073b1e07da85e4006dbc018c85810780e10064211045e42824006531104282b07e941c2a07ed5107106d99ec4296306b1233bd6e8062983cc19a9065f41f2e6f6677849621a05ec5ae9a07c9c072a2e36ff14197b2e53bb002d4617507e881cb30a4f802ea4dc14e807ffc4d0282f078f01fb134293f84ca32a04369c9cb801a2d00fb635041efc2e12e80fd002c4019084c117007fec4c0282b07df4293b137060492fc18c3ec1ca4061f9acc286d06fc018b133b07cb01a2000ba977041ef9724073841f6302a58c86410600b706314ec81f4207bf564018ea06ea43b0ac5098adc007b06ca04b8196507ce802d884c106116b07ea1c882e1be0abc18654bb4b12e70a099b00eb3250459c016907e980194c84107eddb0b20e366a074e0187607dd41ca207ed4282907580196d0b3063ddbc599c4a81ef80b66ac06c902d559419885d8c281a97b32b04eb400668019e500197f068880066a08b80065f41caa00197c073e40065ec1cfa00197a074940065e41d26001978074e40065dc1d74001976075d40065d41da2001974076ac0065cc1dac001972076cc0065c41dbc0019700779c0065bc1e2000196e078840065b41e2e00196c0798c0065ac1e6c00196a079dc0065d13fc0065d57d00065d0187d0019754fd001976 (cond (Nat.blt j 32) 0x1069bc1cb7070c57882bd5ac6aa58f2c6c136f067ecdc93bd48800a7b06ec1fe8071b41e2706e8c2841f6b76a068ac1960067e029692b40ae00963230419fb1a40b0ed9632904292e07ec459029a2b97532904196517207e981faa3a2069a82916f41c2c1a31a6001e7f0829ab07bbc1af506ac41835201e81f81e41f6706e942a81dad7f0073dc6dc5881fe406395be81ceb5b40a2d018f8001e7e0a5fc29a11b47ef2c2a460fa17c06f0670a1c45846d9c9818e407f8c5073a828b30c1f6606352a081f5da8cb1cfc1f60066bc1a7007e914ac06f8070d418f63a007dc41a6506707cfdda81d2707ea400a2077321ba0b05fb41c1cc46c019bc07e840071c1cfc2801f6200297c079e46bdfa860a70f307fb86c41881cf110282407bac0194c0c132aed9630904057957606bf82a590a0100018c8441073ec1e01ac1f790c286617107fa06ac182f073ad981d4f2c2c106b881ff9575001cf907ddc1ac698bd982f8002973101bc1aa20cfb43b61060106c0ee06cddf80f1a70a4d428322a0167061ac286248006d06a8029710aa077a019ab0f07bf72f73a061a81df26a64b90a7067941f44f4006dcc1b797be282d883ea075f419bc066d819aa061a403a58cc1670061a424048c1f3406700361086010fd8428052070c41ce106590193c07f981faefb65309044b81a7407fcd9b40394c8c1 0x16fc06da4187f6f1003187e858c1d3a074f15c820a5d54bc1f3407da0286d07291795e801b5bc18d01b68072f83a41b326af06ba019a7002147e41d395e10680a1b01a806428f70063212041f6f00963250400a08828320a780c0728c96f60819ee0e807f8c3001e7c0bc065dd9068cc00a0802830281ca1079f5cb41a63065e01a300a5b81ff106a9c1a34070cc0258c4c107da01eba0ab0a1841d2c0a6efb6a4c641181fe306a8d7d830e31be753cb1b056b81d360a394000b6103047b41d2623e0a38c0079ddc9c1a3d065c83883b93d83900079d9c981a3c065c438429b70679f6bb25e816ec4f4001eb20a30a0e4b24773a182f44d018f816507e801f419390639028a55c1f7a068e1dd4ea8507dd00372a581068b0cfc036a5c810b800dc976054dc1fb506e840074e01db207ee8bb41fb4066fc196d1a81350029c290cec1f7507dbddbc1964001eac07d0c50a6bc1a3416f074b82b02f82064cd0c41e783220659c1a2301b062f4287e001ef6445b42bc1965963cb0b041a2000a0a7c4780296e0a1ac1fed071c81e2c07c981ba82b90a7cc2982d81f7021dbc293516b07ee030a2f4010c4001073cc1f35072c41a02c028723a9201fad065b002029ef1be07fac1c70078a81ba60a407db9db41a2e0658c19fb0a5b0adc2c44a01ff30a28428bd5c3c040a2a4287184a753a04e6fb)) (cond (Nat.blt j 34) 0x55a81b7206ea01b281290fa931b50b044b0a9c7cdcaa4c6810da74280432e9ca0106e880081aa50a4f819ba06abc5fc1b23565010741808d029be07bf1db860a8a028eb0a29ddc4e061a9e9818b8b953109044f9ba11f41b6b06dbc1fbd531ba0b041aae06ab04801a7106db25b2e9681ba532090402019fe06b12576961b22f07bcddf0ea4eac20fa5e506ca5e84077b06a121064f1768ff4287d1241c1a2d0a098607ef818200da972805422d1760a6dc1eeb3f8ba95219045982a28062b96b01a7a5ad365a95b31b04dc89dc1a200a4901fb5651b30b04e803e800650ff49522907bb5dd8e8cdccfe02878081a280a0843f05cdd8d007bc43b0dc419a606d9c186716577b0a18818ab5ac5a95ab001903ec5c843d1508a05c5ea14d02a2b0a89818aa09cb84a52ec3fc3f01fb85300eb06d9800630fa1717610d04c89c29fb0a2f9de418ab7f26bc7b306cfd4dc1fb70e300ea5330439c1b7c00e441df9075d419fe0f87a516f067b019e600fb6530403e995c111cf5dd430a2ebe94c42417ed06de1eb838c1fb2002075c43d05ac19fa068a8a35c9d2d01fb10a580197e4f5530001d700f316a24c220169067e54b03d84a4297b535102873726ed96539041e2353200dc966040189067d90cc1d6d0f0167066d003f99541066f403ed954107b8c1def060c47ec29e623277506ba51bc19a8 (cond (Nat.blt j 35) 0x106acca57f07b07e27207cd97dcaac594abc1ae2079d819f70a8f402d94c411350781ba07cb42a740a9bc18f30a7ec1a6c6c60a5b05161951b30b041d3c72a951a069f2d52815ff00207607926d07cc5a5f214a985801a680a0fc1abd079c419f206aa90f028bc0741b607ca42a700a9ac18ef33432c5fe624001d41e09b01f30657c442a513f0699c283e068ec1efa0c2961076c81fe206af01e70067c41aa907ee81cb20a5944dd889d698c68132a3aa32b01706ae81cc1d89a81f2e5ef081e6e067bc1aa72a313d4390a2e46cc1f26073d13cc1cb0069944d4283c33132966f622001c81d49a41f2d597b81aaa06ae429f30aa07c841f31063902a340a8f428bc061fcac467bb07bcc1cab07d076067b84cdda84f01a640a0ed6c85073cc1fb700965130429612b106fa19b69d72c6c1276139532b10b0400a8e427b70721380a8c01e5d981ca712f06e0710a7bc28b82ad0a3f1206a98185be8b06df5ee8006d0704429af00ba6570428b66b80a7b4aac28fa0a4c02a3726307c9d7a01aa40a6f9f07ee418e76f873906dfc1b7d3c4e0a16e7e306afc1b7b06a8802d4c0c1fb53109054c6c42c1c96fb5b044bc4c41b3b532cb1b04413106acbb7f25e8106cd43b5d0a0100a941a3606eec50070a6d5cc166ef06106306623a1a307bf96fc1ef60a8f42a38062f029a50a5e41a7b0a88c1825 0x498800a0cc1aec0a29c68d306ce41b3d28296a2440a5b0d8820a99c28650a19c18fc062b028f800283206ce01aeb0a2981b3c20025d09411001a717a1a617b0828f5231221005fc282f066b019f42340aaad6a8cf819a40110a0b81b341a517806b9c28a21a60a0d05f85e429a30a59ccf419f85385a952f0cc9018a7061e4197f0a1883a0293f074901b36065ec03729d01070f4287100f3a5063a81bac00e1a21750a0ac1ae40a1fc68c283117b176060ed6d1aa9afc1be90678c7bc18eb0a6802964065e0ce819f55355a652c061dc18e90a4d0187600d0a0a81ae30a1f8a06cd01b300a2b46845dc5e82a341750aac41d2e143fae5601062b56c96981f3d984b63b05ac9a9daf0cdc18e8ec9531905ac818ea0091828a907cf82aad17d1700a0981abf0a1e85d85c419340a0e02066f819e707fa168419f00a5cd580196c068cc8c028eb22f06d8800a0941abe0a1e450a2a01f3d064cc2837074a42aac06cac5f05d45c029700a2f81db307f9c1cf50a0e42063e4b8ccd14fc1a3222f22e06d8c0073d028380a0901abd0a1e05bc28e90a953280418e2064d41dbffe63109055b81a2f00417816b16e0a0841aba16c2776e5062e15a94fc2aa852006385db418e40a2c15941ea50031ab0021ac001f42001fc9cc1f3706006b8d7e0b079dc19f816809de45d16985a81ab25a90090a59df)))) (cond (Nat.blt j 42) (cond (Nat.blt j 39) (cond (Nat.blt j 37) 0x1001bc790286c1b71bc0a1c81b251428f72e20abcc41e3081d6c0a495ee01c66538068d97a16981a7927627506ea800c7886d46e040a3d829ae06bf86ec6d818edeca651905c88dd96bc006c0828f42bf2285eb0ab882abd0abc02932060fc18e90a1a41b2277777807bc41d690a491ed5be41c63070b4196107a8428f8065801a6c7e077406fc4006b0a1a01b210a2f06e02a721e00a1b818a459f9028eb06db860a6f429a1075c01a327bc7be7f01ed1bd1bb06fa212a54a813e0104841b6f6db8828ab0708c1a665221aa3aca96cb0b0538819b7feb6209042976071d40272062bc1ef800286345efc1b6906bf028b73c50a4a01849c41be507adffae54e4107cc028a60a2902876078a1600eca71041d3100eba77048b4034b0a5984ac9dc2aaf101bfd0a0fdeec1b6506be028b31af066f060c2abb522071c4db879019b407cb6a5b2c6c10698c5f13e4006006fec1be5061e46c01a227b10a6a819a376f0aafc1d2d067f828717687e80698007c283c06bd428b029ee01b661ac0a1b9d91bc03b25d2016b606d8c81dc9029200f5066e3d94c86410aad829a76f8b97f65b0419fe065fc03fb2541068c5daba5fd96c11a0723dae974a05c94292572d06ee806037b10a0d41aee0a2a46942a3f063d5ea1eb4009ec0283406bb5cf1abc1b3c0a1981e240a2dc28a81a40a5b41d3c0ee7aa (cond (Nat.blt j 38) 0x428ae07a8818ed068a81d78068d58b0192273406494296d0070a7c82b320a5802b2e59c0a89899d8c41ead0a8cc192b0a8f01a7a071c440a7a0296c16ea6532190419ec2a0b9ea65a0428670a4b819fa0040a4f42a39071b990a88c9901a771e31e80a7bc8d9362e07aa82a30064a01dba074c81e3a07980197c086065e41b230709828e800298197a0769c29320ba6548041b276270028c2910582a2026162b079a428eb065ecf0a4901fbd142966069b01e651028a70a8d87801a74071a5d0ae86c1fea6319049f41ba3001e780638c1a21068fc00a030b0a4801fb548293007ecc70ac9029fc23d62707a8c2a29064855bc7cc197107ef4193d849753a041c22066a88847bc28ae537842961b06a5d0864106a8420a7f418bf5670699000a8e0287ffea9619041a6b001e419712360a7d88dd8841e7d0a88c18fb1ee078fc28e12260a7916c41af606a90a841fa70a6fbf99482415ea0c293b066f02838068dc28a8063c85f8287c0a8ac1a695e77ad07589dd5ebae7a9d2810a4a8006ec01f760736e000192a5720070a7c48c97f01e780a7f818f61e91bf5640a7cc29b50a3f4ba13f82075c818f407da9ca819255b7001d028fc2e70abe0293a1e81be0a7c08c558c1e392250a4a81a301e40719445ab0649019e453dc96ea5b042876ea53219046981c3d001a7b2780e906edbf94c8641 0x1072a429a6081ae60679c186e061bd5fc1de3001ef807eb81973068d429c2969061ac00740a8f89fc8d96c41b983350aaf4f0a9d02a621fe06ac82aa00cac029e80a690cd819b368d9c1a3c0a6075cc1aa40acecad8ee419e51028f106da0d072c41ae8067281a340ba95380400720a8f09f4d06ac02a600a9c963330a580297006c5af2340a8c829f607794a0a7981881871241c632310fec848049dc1b650a0f8a0819e20a3b8006d902a7c072b41ae4fea960907faa58a41069c01a280749429ea068abd94842410ba952807aa7d96c1001a82a3427506aa07c444295e5002dcd32a0a4dc1dbc0a8a41a42a33274101aa71f00a9a58f81eba0a9801938073d01c7c42dfea6329041c3306ce01974b63ea2b0428e4079b17882a25426069a00281982a3027163b07adc2a3d064d489c28b707aac29250829762b2065e8a896f018f6063dc29600a38c29800b30650a8bc9c18e828b607aa95f5f079e028fa2029fd065ac1a7a4b00c18f50a895cca586c1002c418c2a2d26e5a00a2d18e15ec1e760a3e1d1829fb069e16e41e7207aa12b819694bdeba932906132a4e812201ac1ff063c853220a4fc19f90829bd069c019fd064981980072ec28ef06ae0ad7f9884241072a000ac0a2bc19265fd0648c19aa071fc1c7d063e018ef002ad7742a27268632079c080a7cc1a670accc1c7c079b02)) (cond (Nat.blt j 40) 0x1328338074b019f86c292606f91289407298a94427c068842aac073d0292a062a01afd06bfc29645bb072881af50a797eea586415b2069d019b2073d439aea7d96c101f061ccc94cd41d29067d580a48c1be147f441ca32702a2074ad2a82c81ee50a59ee9d48641065b029e11cdc829a70e366d481af15b7181a62060b82b7ea72b61b04182e069c363a9ca810a68c36084201062901af406bf829a6064be0a5d46810708806419b21461c80a5f81afc06907f9402aa602ac1ebe0a5801df2077c0b06093ee9d4641fea75190419af06ba6e9cc86415aed8ea73a04360c820108297806bd818c1fbf0120a507b82e5cc864106ba81a710a5d01929839752a0400a207ad429370ada42a3a06ac87072a41aac08193d0a6c80381dec7fa0a5dc2841eb40a4d82cc1a3206eeae9fd96c17fd06b802b6d7bd7ff7fe23706ab0a0a3f429be07aee5cad86c1a94b53b041ae4064c832a50a01064881820003a891ef7e40a3bc020bb8bf81cf4473060f01c6e0a9ec2a770a9a48a88947ec28f6075e88c86071b01cf80a8cc1aab081b650c292a7f10a3e01c68077981aa70a6adfd01dfe0a5c41a2c0130c1cad0a6a80181b6306d95fbc29320779019ea7f20a0802967003982a30141839071ad1072b5f81fb42a81a2906ec5feb67add281076b829b57fa0679429770099829b823457c2b806da0f (cond (Nat.blt j 41) 0x418af072fcaf82be03af0ee281f210a68c2ab80aae8186f40f0a4ec1f97d01b3a066a42f81973081b3406cf81abc073dc013b082a7107a5ed062b81cbe2ac0aefceb829eb0aab43b4907c8029a20a2801fec2383702fd0a9a41aa90a10a7a418e3007080139067d81db008b068b801380ea1419f56b107be41dc1934061d81875062a81fbd0a7c01efd0a5fc2ab4421630b048658c281061d82a6a3a90ca921804e8c1aea0a795e941aa20a98ceb8193d1f5061fc2938004d0398207307be4297b0a7d04301a62060b018600a6f01aae0a7d81afc073e41cb3066842ae60a5d4293706cb818b9002aaf2f00a4f8293adcafb9b041f390038c2aad101c02aaf15aec1cb42a1081ef60a5e0186407306cbc197e0a7cc2a351fa3662f32b35e90a4c0c941bc1c3806ca41b3306590006f3a3060ec1e29004b44bc4b83842aab1c03fb694106d0aab003fb29416b706180292c0a4881ef2064a419ea06285a980218c881181a2007bb429ea735065c829372403aa5d41062801aed181e2c068881dea0610a6ac1ae7a7eb54a05f0628c19a70a7b801291280680bb07bb81f280aab870a7a5a881da0b6e983a04187c061d41ee9067f4258c42010a4c819fb061f0196d06ba50a58c6810789c19fd7029a60a6f0187f061b7adbed6c1061a42a2f1771380098431041cef648e029270048c1882d41876 0x4384426d0a9e4eb8aed5d82aaf074d81b3033c060ac0318c9414e40aac213718e8106ea40084f55c41b6a0a5d4b941c7b12f0130a788dac1be92e5001c7d13b0609c1b6c00a34fa02bf907ca022b52a8079f08fc80a8dc187d7b307480040f9c2bf853307c9c2aa2149e42ab83f42bd2ba06f981be20a6fee5d4c2410a9e42a357fd7b1074c8369d06011af6aa141e6fb9721090428bc0a4c86e019ed7b700c0a5cc296f0ac88ac4a98a8803ae99c1079e81d242b806fb429ba720069c9085d82c1a65210904f8029fd0040a6b4010297e00606eb00141bb500406f8000cb880082afc005943dc2913302be90a9ed7dcee018b80a9f41ce2073a12ecb9ca202149a829680abdc9f89dc1da25fd0e706fa41a685b20059072c2a7a0a35f6062dc1ce72b50aad83d9207ca429ab07fd41b7c261379fa621090420a9c41ab7075c01ab60a690296406cf418e80028428a7242be63b50a7c82ab406ac02a029f0063a801611080a9dc2817cc18b407390ac8b8c2be53b40a7c42a750aacc3ccf07c99ee01b6306d857e429a22734a307c801b330a5901c22068fc8fbeea58241fba6219052e42a6d06ab4294fd9f004f850a9d01f57c018b107384b802be23b10a7b82ab00f0301f230a6942aec066ac40a5843801b36065d41abe073e41b605f606cc3ee9d4a410700a9ac28c013c0c2a7207b5ee))) (cond (Nat.blt j 45) (cond (Nat.blt j 43) 0x41d2706ec01c704791f60a6efb27edac10dc9538041c72952cb1b042a2c150b828f207ae080dc6548045f59472c2c1975cb1b042b24001b0ba41c7856606ea429b4071b42a282f2185752cb1b0429b900fb65205e06006ddee5d08641006cc1a02b2553d428078b02a75074c94dd4c000671b206e4c297f36e425072bd02e40a6d4adcb1c2ae818806de494f400c975004037254010d96218041ea22c3b65520100afcbe99e01b7f07eb80149dcec42a6c00180b8c2ae15204b75e8072b898829a806f06df401aa2e20749654f2cac12740d8ec0741db54f20c1bba0a79407018c18370a5d0d8cfe82ba8076d13f538c06cb981db34f05a106ed968006869432b70a6a06fb97529055f41b762f1063e829713603f7072ac1b7a060d41d3f060d02aba06dad39829a10729d2c01db14eb4ec2604ee0aaa819ed01c7868df10297033f3f63232ec2e963b06fd767ad968106fc029ed0a79c18f87374f20729caf0aedfe429a50718dfa019b97f2074f418320aae13bd6c96ce13654e814fa5e05bf0196c681c3200aab91c91428ba5210904b0a8bc29ff00a65210429710aac832e72e463606fc01bec3200a7a429e3066d41ca37f57e47ee0da9528041d3806cc81ca0060b41aee0a5e82ab306f951cc00aaa880a8b0388d0870a7b41c3207dc4297906db8017b1c29fb0a5b8bec2aa946d302a2b (cond (Nat.blt j 44) 0x430acfa5d6e86c106894cb429f40179178c1cb1331002a02ac7bcce01c610a8e81cf64627a007bb029260aee5a9cdd0cd4183f060d41bb67687e70ace65972c6c13333b707cd41d6507dbdba000ad8460a8f85076a020ae841bfd06f8c1c7f061f91073d118029243d4002902842a05101da706db01fa9071f01d6b0aab81d71063d02a3d6cc901def069e0180c9c2b3e0c187d070d81be25b21b10a3cfee5d46416ab1af0acdc1bad0a9cc18a307ba00073c5343d0acd81ee70628800a51e9082a3a742bf032460c06bbc193e070cc1bab14306df81ee6061e81cf04818a10acd402fa0a7ac1c7e07ef429e506ee8007c0a31e70acbca0c1aed070c5d8163225520b0e01abc2f90a7a8bf02a38064c01d360a19818635e006aec1bb96a3fb631090429e3076f41f7f1a606adc1aa20aaa001e50a132051306bac1c2f07980186c2d90afb0193a06e9dcf8bdc1ca632506fd55d0406edc29e2071ec6942a360c37194e012c1ab50a3ec1ee50aa98e141aa00acb01f7d001e01fc78cbd41ca457206ed429e0071e5cf19fc1bf30dc6328042b3606ba064560afa4193706e901c2c2fd40d0b0cc1ab72f732210f074c41db90aca8183e653cb1b041f7a06ad58c72c2c1002a302fa2ff064a06881ebc2070acac034c2f0071fcbe4bf82b320acc0cf958d4ec2b7256206fb95b41bf006ed02aa0 0x41dac0acec2b6f0aadc2aa7074a8ccc1fb207ca02a240aba7b6584241071b81ae2061d01fbf0629818a30739cd9c010ec00142a330040a9c800c2aa60020aab402200bb0b80bc0ba3a050da4d981c72071b82a6b0a99450aa801d25061dc1866101db50ccd82b680acd019280a88c1ce10b2a029b507c852a18f81d230a7f41c68cadb65a041da6076b0187f26307ee02ae12c00ba0b91fe081db948d901c6c0a98c30748c187506d0adc01ac1bb33e6002e02e47f42c91363071ac2a62081d22061d018630aa94a366071bc2a6806c0adbc18ae061b41c67068d018770a8802abf0aebc5d41b20002d42e02dc7f0940d881c6a0a985ad0df91bc29330c1a41ef9062b41c6606db01b250ad9818710a6f418730ada29f258e812287b736007df01f62002c87e82d81a4e363071b02a6546d3b6b975219042c6a06bb8de4292a18cfc1c670ad8419217aa236076881dae077a81c6332f060fc1875072e98de5cacc6c106bb0cd83729531a041fb0578061dc29f4075f81c3f002b87d82c82b4dd8a33f071a1e9c1dab32c0a7e51f81db732d33c071908cc1de7063f82a610650ada2e5d4c641066f42ab7637062f41dec07689ac81ce20a7c800b020cf41c660a8fc1cfb4670c1841d63076d42b3c33732b07cce5f2d5281002b8633b071902a3d073e519429297a307bbc4072a029ef070e8183d)) (cond (Nat.blt j 46) 0x41c2607088200196907de02a663a4002c63062dd2d41f3f003e83f49843f1e0603a7072bc2aa66f93e606fd81c28062e02bab075992d0297806ffc1f3e060e42cbe0a8882bad26e3a600b9103050a5cca442c1076d1fec023e0fa08e905072b01e2f27b003d43c88f5d065941de20adc42ba53ec37d378082aff2e132707fd81ff006cc81b3107807e071b57841f000f50f423c70196436f0779cddc1ebb07784fb4cccfac9c9398187a0748c1b310769e13714e8106cbc9cc1c25076071b400f20f65d8065881dbf0ae882ce20adb8e8018a00d6e149d08cdd8ddcdfc1cfb5bf5b9077841ca20a8ddbdc7e81e3107c9d9e2a5718ec1074f01aab67b0abec00f05d80f423837e061f8e841960076f42b6c0ae80f9d4841eb367648d0a8ec1cf91818e1ba9531906ea54c24107fbc1fe906cac1b2a062bc02d8c4c1070062d4dcc1dbc5b6ecafb6b042a2f003ac3bd00ea3c8ccdf13f0de4187907ab99c4d202a3600963220436a4ca01064e41db60ad942b790adbc2af3673078a018a652a0adfc186b064901dbc166a93b51b04dc836a50a0112a429310a058c6d42c1003908b03a09064d01db5071d8ddc2ae236d36006ff01df7142b6a653ba0b07fa94c2410788765ba96c1003808a08364369064c01dad0acf02b703b707acc1f3b07f841fbb062941afd06bf000bf2270e3142f13c0192f (cond (Nat.blt j 47) 0x5edd7f00545802c6311af0186207df1af401624059114c5842984f4d0a52a87600683ee063b9ae4fc449c4a1ae15f41ee506bc1b94f87b65882413eb3e60aaa828306e6a93b21b042bf66e4070e42823631b20b04034580c13d3c373c3ed1231240643ea063a94e58428107ff82be16e107b81b88ef02aa6004ecb13c34a884e4e00963140443ea3e773906143e5766b17c1bea0096214057c9ad01839a96b21b042aa23b8071bd7c1eb00249f83c93071940144e41d7a0040abf000c2b230020aca80193b00142bac0052777290040aeb000c2be70020b3e002730705893ae0e7182b35141c3a0aef4407dc0206ed81e6a0a5982981c6907494006f543070c083b2961cb0b042a2e0748c1c67009c060e4081c370b3a430acc938c1c320abe01bea001b020acc4548e079984070b41be90c1c310b3a0006b26e1231110708c1ded5f25eb001a900c2070ad380c07990dfc2a700e123106efd5e41d7016d0a9a81c3f00df82a6f3a722c16b0a9a41c3e009ac4904941a049c1ace07080018c85413b007299c8bb58c86413eb00db63604fb88062b87078fc54305e607098e9060a9ac1d290639979c467953e5f0072c0025cc8410a99089ceb10c01aff07f80254c82016a45e7003e8fc42baf062b90b81ba83aa0ac9cba400fd0f90fe0611c40c1e3b6fc0778d4e42b260b2f42bae06ef81ba7 0x1003082a0a060a400dc519b400c9799ac00c3d85072b4008be03d41cab0020b19c00de0a2b401530a166400507f07e1b05e2004341ce300342b0024320020abcc007907d2871915cbbc6ad63c69084040b2a42c6f63c0ac801fe0082aec074dc193d669065bc19c286c001f0bb81b434828690a18c02d8c1417d0c81fe207ef9c8c1890c4286a0690020770dbf400c69cd064c401868de880150bc0110c40110c80150800141bc9071344fc01c6801d2e00706d06e880181b18f80182bef0062e01766370052bf3f00051732be064e00105c81e3c00406a6300030696310020adf0016e2b90670610640651cfc44b41ee06f6072802cfc0aefcdc17edcac1dbe1840a1d81dbc0dca73805791cea54a8106c801c251300af9402b60640b506116e0b37418840cfb81ebd0b3e5ca1b884a81c7d5f83e80aae42ab3072a3eea4ca41078a089dfb90941c6912e0af8c7ec1c231b526c00ad1f128071ecf982ab73f426c1750aac41ca6005b05b572b375e65b16b16f71f3fc3f976b073132470063e50d56a1b8c1e44cdb901c2306dc81cfd40c0afc42bb984d753a041fbb0698c0254c4c1d7eb65a0402d840410fed74804fcc0371d081a93cb1b0654f2c6c10aaa01932073cdd3298a81082aad3eb3e3071e97e57ec1f7d))))))

theorem ok : empty (outer blk 48 700 49 0 start).last = true := by decide +kernel

end CC8
theorem OMA.solution : OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H4_R1_H1_R1_H1_R1.H1 := by
  dsimp only [OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H4_R1_H1_R1_H1_R1.H1]
  intro h hp h678 h789 hl hr c0 c1 c2 c3 c4 c5
  refine Classical.byContradiction fun hc => ?_
  refine CC8.refute (g := h) ?_ CC8.blk 48 700 49 CC8.ok
  apply CC8.premise_sat (g := h) hp
  · intro r hr
    have v564 : CC8.value h 564 = h 2 3 4 := CC8.value_turn h 2 3 4
    have v1111 : CC8.value h 1111 = h 4 5 7 := CC8.value_turn h 4 5 7
    have v1383 : CC8.value h 1383 = h 5 6 7 := CC8.value_turn h 5 6 7
    have v1400 : CC8.value h 1400 = h 5 7 8 := CC8.value_turn h 5 7 8
    have v1656 : CC8.value h 1656 = h 6 7 8 := CC8.value_turn h 6 7 8
    have v1691 : CC8.value h 1691 = h 6 9 11 := CC8.value_turn h 6 9 11
    have v1724 : CC8.value h 1724 = h 6 11 12 := CC8.value_turn h 6 11 12
    have v1929 : CC8.value h 1929 = h 7 8 9 := CC8.value_turn h 7 8 9
    have v2202 : CC8.value h 2202 = h 8 9 10 := CC8.value_turn h 8 9 10
    have v2492 : CC8.value h 2492 = h 9 11 12 := CC8.value_turn h 9 11 12
    have v2748 : CC8.value h 2748 = h 10 11 12 := CC8.value_turn h 10 11 12
    have v3294 : CC8.value h 3294 = h 12 13 14 := CC8.value_turn h 12 13 14
    simp only [CC8.pins, List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · revert h678
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v1656]
      cases h 6 7 8 <;> decide
    · revert h789
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v1929]
      cases h 7 8 9 <;> decide
    · revert hl
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v1383]
      cases h 5 6 7 <;> decide
    · revert hr
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v2202]
      cases h 8 9 10 <;> decide
    · revert c0
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v3294, v2748]
      cases h 12 13 14 <;> cases h 10 11 12 <;> decide
    · revert c1
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v3294]
      cases h 12 13 14 <;> decide
    · revert c2
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v1691]
      cases h 6 9 11 <;> decide
    · revert c3
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v2492]
      cases h 9 11 12 <;> cases h 2 3 4 <;> decide
    · revert c3
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v564]
      cases h 9 11 12 <;> cases h 2 3 4 <;> decide
    · revert c4
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v1724]
      cases h 6 11 12 <;> cases h 5 7 8 <;> decide
    · revert c4
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v1400]
      cases h 6 11 12 <;> cases h 5 7 8 <;> decide
    · revert c5
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v1111]
      cases h 4 5 7 <;> decide
  · intro a b c d e ab bc cd de hx
    exact hc (Or.inl ⟨a, b, c, d, e, ab, bc, cd, de, hx.1, hx.2.1, hx.2.2⟩)
  · intro a b c d e f ab bc cd de ef hx
    exact hc (Or.inr (Or.inl ⟨a, b, c, d, e, f, ab, bc, cd, de, ef, hx.1, hx.2.1, hx.2.2.1, hx.2.2.2⟩))
  · intro a b x y u v ax xy yb au uv vb hx
    exact hc (Or.inr (Or.inr (Or.inl
      ⟨a, b, x, y, u, v, ax, xy, yb, au, uv, vb, hx.1, hx.2.1, hx.2.2.1, hx.2.2.2⟩)))
  · intro a b x u v w ax xb au uv vw wb hx
    exact hc (Or.inr (Or.inr (Or.inr
      ⟨a, b, x, u, v, w, ax, xb, au, uv, vw, wb, hx.1, hx.2.1, hx.2.2.1, hx.2.2.2⟩)))
