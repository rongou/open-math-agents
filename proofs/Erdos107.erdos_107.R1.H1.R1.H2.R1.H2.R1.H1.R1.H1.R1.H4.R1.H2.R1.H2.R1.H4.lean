import OMAReductions.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H4_R1_H2_R1_H2_R1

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
  [[(1656,false)],[(1929,false)],[(1383,true)],[(2202,true)],[(3294,false),(2748,false)],[(3294,false)],[(1691,false)],[(2492,false),(564,false)],[(2492,true)],[(1724,false),(1400,false)],[(1724,true)],[(1385,false),(1387,false)],[(1385,false)],[(888,false)]]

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
  (cond (Nat.blt j 18) (cond (Nat.blt j 9) (cond (Nat.blt j 4) (cond (Nat.blt j 2) (cond (Nat.blt j 1) 0x400ef00eb9650400ed00ba9670400eb00ba9620400e900ba960040144c8032e194100900c98610401c38c02e6184101c12c00cb7650401002a1d84100000003c10b700987650404c03ee554101100eb9550400cf00b98510400fe0af00987550403c03ed954100d00eb6550402c02e995c1002c4032594c1002bc03259441002b42a002e5954100324008a002a429002e594c10029c02a594c10029402a594410029802dd94810029002dd9401002881fc025d940100398032e5181001c40261d1c1001bc0261d141002f4032d9181001c002e591c1001b802e59141002d8021d5141002d0021d50c1001b4025951c1001ac02595141001a4025950c1001a801d95181001a001d951010019801d9508100300b9835040395009873504031300987330405802e58d4101900965370406801d94d01004008743604000000df04021d0d01001e4032e49010040098727040000001f040261c94100400b9627040000006f0402e588c1004009652504000000cf04025948c10000000bc1007652404006400b432504006200b43210400600094325040780250c84101c0084323040680210c84101800743230405801d0c8410140064325040480190c8c10100064321040380150c84100c004321704028010c84c1008004320504018010c80c10000002bc1000009f040000008f0400001fc1 0x4022bb9641090401a2b953109040227b96210904017eb952109040170985210904026eb43210904026c943210904026a643210904026854321090402670ecb9880402650dcb9880400fb0fea9880400f90fca9880400f70eca9880400f50dca9880400f30eba9880400f10dba9880400ef0cba9880402320fecb680402300fdcb680401eb0ed76580401e90dc76580401e70da765804022b0dcb9480402290cb98480402240dcb6480401bf0d765480401bd0c765480401bb0a765480401b90d765380401b70c765380401b50a765380401f90cb94380400e30cb84380401f20cb64380401ad07654380401f10cb98280401a90d765280401a70c765280401a50a765280401e90cb94280400b90cb74280401e20cb642804017d076542804017b07653280401790d765180401770a76518040175076541804017307653180401b40cb621804016f076521804016d0c7650804016b07654080401690765308040167076520804016507651080405003fb714101200fedc10404003b72dc100e00edcb50403003b7294100a00edc970402003b72541005ec0372e501005e4032ea40100000017c100edc8704006000cba8704078032ea14101c00cba8004018032a610100400ba982040000003f0402ea6001003d002e61d410058803b2d901005800372d881004f8032e9941003c403ee5941) (cond (Nat.blt j 3) 0x76d50ca4100ea32d50ca4100e9ae950ca4100e90ac2e550ca4100e88a8a6150ca4100e80df61d50ca41008abfb72c641008a3b72e86410089bb72d464100cc0cafee59464100cb8ca7ae59464100cb2ea594641007fbb72d0641007f3b725064100dacbf261d5064100c90bfee595064100bc4be2e61cc64100c80beee594c641007cbb72c864100bcae61c864100bd7ee588641008dee6188641009abee548641008f2e614864100bc8bb6e594864100b9a61d0864100ba6e590864100982e550864100baa5950864100aaae60c864100ad4af261cc864100afee58c8641008dae54c864100ca3ed0c864100c9bad0c864100c936d0c864100c8b2d0c864100c82e50c864100bfa610c864100bf2d90c864100bebd50c864100be3950c864100bdad50c864100bd2950c8641005fbfb72c241005f3b72e8241005ebb72d4241007f3b6d9424100a8bb659424100a809efee594241009f89e7ae594241009f32a594241009eaea594241005b3b72d0241006fae615024100ae49aa61d50241009c89b6e5950241009c09aee594c241009a6e590c24100782e550c241004fbb72c8241006f3ae54824100998986e5948241008fee5908241006dae54c824100aa3ed0c824100a9bad0c824100a932d0c824100a8ae50c824100a83950c8241009fad50c8241004a3b72c4241008c88b6e5944241 0x404b1462e9875490404af460d9875490404ad43eb98754904033aedc65490403bcfeb6549040462ed96549040460ec9654904043edc9654904043c437fb9654904043a435eb96549040438433db96549040436ba96549040373b9865490403f6326edc97390403ff324edc87390403fd424ed987390403fb422fb987390403f9420eb987390403f73fedb987390403663fcb9876390404693fab9875390404223fdeb965390402f4fedcb290402f2edcba2904033c3f2b9876290402eeedcb5290402ecedc952904043b3ecb9875290403f4ed965290403f23edfb965290403f03ebeb965290403eeba9652904032bb9865290402beedcb4290402bcedc94290403bcb9874290403bffb964290403bdeb964290402ffb9864290402fe3b498764290404213b298754290403ba3b5b9654290402acedcb3290403a53ace9873290403a33aad9873290403a13a8b9873290403abeb963290402edb9863290402ec3a298763290403ef3a098753290403a83a3b9653290403eefeb43290403ecedb43290403eaecb43290403e8ec943290403e6eb943290403e4ba943290403e2b9843290403e036e98743290403befb643290403bceb643290403badb643290403b8ea643290403b6ba643290403b4367b9643290403b22a998643290403b0fe543290403aefb543290403aceb543290403aa)) (cond (Nat.blt j 6) (cond (Nat.blt j 5) 0x1015bdce190a81016857990dd94a81017910dd50a81015ea5972c6c1017810cb2c6c1015d95c6596e86c1015be58ae86c1015b6592d46c1015ae58ad46c1016d90cad46c10159e58ad06c1016c90cad06c1014fa61ec86c101599586596c86c1014fe592c86c1012da552c86c1014ee58ec86c1012ca54ec86c1014de58ac86c1011e618a546c1013ea0ca546c1015f90ca546c1014aa1ca506c1011c618a506c1013ca0ca506c1015cd4921d6486c1013ed48a1ce486c1011a618e486c1011c214e486c1013f21e54c681013ea1e588681013920e588681013da1e548681013d21e508681013adce194681014fdd61886810139dce188681014edd61086810138dce108681014e90c9946c1013c25972c2c1014d90cb2c2c1013b139e596e82c1010fa54ae82c1014c10cad42c101399386596c82c1010e254ec82c1010da546c82c10109a146c82c1010ca54ec42c1010c254ac42c1011f20c6482c1012ba1e508281012b21e504281013f10c9442c100e9bfb72ea4100e93fb72a64100e8bfb72d64100e83b72e964100dfbfb71964100df3b729964101298debb7259641012911fffae59641012891f7b6e5964101283faa59641011fbb2a59641011f372a59641011ebeea59641011e3aea5964100dabfb72d24100da3b72e924100ec91a2e61d924100d93b72d524100d8bb7255241 0x101aa261ed92c101a9a61ed52c101aa65ae9528101bc61d6a52c101bbda821d6612c101bb59fa1d6592c1019d61f658e81019ce1f654e8101b9e1d72cec1019be1f258e81019b61f2d4e81019ae1f254e81019a61f194e810199e1f2d0e81019961f250e810198e1f190e81019859a261ed4ec1018fd99a61ed0ec1019b99a6596d0ec1018ee1ea58e81018e61ea54e81018de1e994e81018d61ea50e81018ce1e990e81016898e21da50ec101a958da1d650ec1015f619650ec1018ad8ca1e590e81018a58c21e550e81019f5d6190e81014ab72bacac1014a3727acac10149b72f94ac1018aee5b94ac1018ba5972cac1017ee1cf2cac1019ca50f2cac1019c210f2cac1019b990f2cac1019b150f2cac1019a2132d8a81018817ee596e8ac1017e6592e8ac10199190ee8ac1017d6592d4ac1017ce58ed4ac1018fa50ed4ac1018f190ed4ac1017c97b6596d0ac1017ae592d0ac1017a658ed0ac10158254ed0ac10179658eccac1018c10ee94a81016d61cea4ac1018b210ea4ac1018a990e94ac1018a10ea18a81018990ea54a81016ad6ca1ce58ac10188a10e58ac1016ba1d254ac1013d619254ac10168d6aa1ce54ac1017ea10e54ac1013c169a1da50ac1017cd6921d650ac1013ae19650ac1015e56821ce50ac10139e18e50ac1013ba14e50ac1015cdce194a810179dd6190a81) (cond (Nat.blt j 7) 0x406b8dcaeb6b0406b6dc8eb6b0406b4dc7eb6b0406b2dc8e96b0400608b63b2da8101abb73aa5a8101be1eba61f6dac101ff2a372da8101fea9f72da8101fe1bca1f72da8101bc21f725a8101bba1f6a5a8101fc9bb2a1f2dac101fc1ba9e8261f2dac101ba21f2a5a8101b99df261ee9ac101bf36dbf96c101e89df6e5bf96c1019d3b73ed6c101dfba5bed6c101df325bed6c101bcbadbe96c101de1dcee5bb16c1019ab72bad6c1019a3727ad6c10199b723ad6c10199371fad6c101ecf21fad6c10198371bad6c101dab65bad6c101da325bad6c101d9aa5bad6c1018e372fa96c101d8b65ba96c101d81ceee5ba96c101e8ea1f6d6c101e85cca61f6d6c101cea5b72d68101df61f72568101dee1f6a568101cd2a5b2d6c101dddca261ee96c101893b73ed2c101a9ad97ed2c101cb2597ed2c101c96e5bd52c1017f372fad2c1017eb727ad2c1017e3723ad2c101be261fad2c1019e2d97ad2c101bfa597ad2c1017c372f952c1017bb727952c1017b3723952c1017ab71f952c101bbee5b952c101ba261f6d2c101cd61d76d2c101cce1d7652c101b8a61f552c101cbe1d72d2c101ba25972d2c10189a1db252c101cb6a32e528101cae9f2e528101ca61f2e528101c92a32d928101c8a9f2d928101c821f2d928101ae1ace596e92c101ad9ac6596e52c101ad1abe596e12c1 (cond (Nat.blt j 8) 0x5577a4eb47343522d00eba950418ac0feb9480403fae9010619da807a054e00730c5d21ffad28106100187c5ba072070001a01853bd6941901819c400ec3919139018a80c9742805fe93ec18a50618879508d1adcb5bedbad7fd4e58fd79d4c429cc820106c7bf12e12000a743406d50842415a9f2552810764218041883f729e014af0fd0ad07900c85440432190e010ca9648043210c2015fd003803f7262010fec98805cc90e99f1cb0f98036e618100fdb94043f6e52010fdb9880403f6e1010fd9848052c10f0fe8fc07c93a12f8182d87fdb4a046c46bc036d51414f27f6d281c9fdb5a0466e46b4061e14898a13e92da1f25528151ea03fb21e01392b9cb81e83f618e01d86eb5b04b007a4183d3f14354634a747f4254845a163357b1e30752108044e8a56607a0c86528040007321204d0753218043e1c860134e4ab00eb645061f250a810c86538041b83f721e010018323a80fc9638043f2592014e0076430804b0763208055981cc84201199fd1bc1d508601eb4210906e50842411200fc94280405b8eb54309043f2552010ae0179d78c3f250e010fa01bcbb73faec101bc3b73eeac101bbbb73ee6c1001861edfcb9a0406eadcaeb9b040060f76bb2e681001a7b7f2628101b9372ba62c1001976bb2628101b8373ae628101badafb73aa628101af3b73edac101c9a1ffb1a81 0x132f00589c81ec11a829428d2468084884801dd3d93a09f12e12a01d84a801610a34657210bd0fdc8480481419220c96428041876098c4a9c9cc3807bc78dac558c52af27b47b77126d2fd01c063210804a9438818ef01180998be188bfad0864100b4213046f97989b8ae0af018ec0bc062bc2fc890043d2630648444e92650cbe4bd54ad3e49847e42c02f14effad4ca4152877c16e7382665a63fe0a6678062b4ae80063fc18f9541c89fc7ed5840060dc02d948c12e77734c018c850100532100418a600653130407cc7fe4eb4b977776f33d062919cc18a83231818f935008f2e3004c1e2c5e93a9db8cf018a777667232214c41ff4f326063e029cc860125be4c9dcac1c50cdbbc8e42ac7a7c963a041a9284ba52a05242b4d601399dc99b8c891f1cb1cf1f88356227a1e2e542109058942b404e477066c3205a66367387285cf882b00479729061b819104f11bb295ac02d90cc112e400127543fae62014e0332061f5db19a0be1bc0bf91d9c98186b4ae061e5d905c1ef1fcc1a10a9b992063b81d0842010a7421805f076321807ad484241ea52109053a53ecb8c32590e0187c964a069f2592813fc53407a6b2b6e62810ca8438045a84b52b0432108601c8db64a046ac3fd4ec06b40cba878043faea201234428012bdced8dcbad5c5885eac806e7236f3421650b04eb01d800f3)))) (cond (Nat.blt j 13) (cond (Nat.blt j 11) (cond (Nat.blt j 10) 0x12e10a022907c063e17dcd1eb23f4ff56b061b8299fddf9dee419ab6356336e362b0e51695e3120304896c41e02a1952012803b2a4417750ea954805de818e9dcafb5b07a9bed6c187ca54a044c323aa5a81c8ea64a06ea590a415fa0bf006f53d43e01c95856d41977064d0addae42ed6e437218e015be060804f98818a83fcbd97801d47f818ed5ec0dc8438053841e87fd612a0dc87180723a5528100ec86504fe9a953eb2b07213acac16c2a10860132a325528124032a59810ca954807aa7ed6c1083c17bc02832990e01a64eb2b0773fa9a81005801a4372a1e012eb0018a51e0dc6fb5b04372592010dc64380579401a657e0658018fd2a06a21285f40e92e05aa7c7a12f82a03d06a1790025908c100ec955046ebb254c241076431804ae2a3725a81543b21b07fac84241c94eb2b07257acac1c64eb2b0437250e01439521a07b14842411c0329d941a64c52b04af436990e010fda878076bfb1a8100032a1c0134acb2a7ad6c1005c02cc6cb21bad6c10be0710bd5ad1a50d86438045a02fc3fb61e01005b11c8b00dc984053944ac4a538d58d3fd3c528ca94192756f0a10c87428047c87c01879264262dcfe98a055e403ad51410e10a81ac17e13007c5264be7a67787686645ac0ea685d0285ba29f210e810a233b0feca7804291a8b2ba592810a40f900ca9530437290e01 0x4d9849c79cac02a019ad7a663e5e45e22fa601d5082011f01a17b307b22151fc485d502811f10a016a13e1e30c97218059b419e70a8653806e60842410dc82180480773780a0a7c653a046d82b9700dca640448723a58a81a6c642a072a3adac17e187a621a042e002611a406688c0fec638048918f250a8163c952a046d8b89ef900be061f110da65a942a043a430ea0124d45436994e0154023a6325ee5e03740639819f60619802e5d1c117c067cc19b03330f227b063816b55ed8a46f16bc5b419dafc1d5042017700a75408041976675065e3257ad2c17f463e0f51b81a97286f87206ee6ec0dc8328042a194a010d865280437214a0144684d80da0d99beb71bed2c12b5ec942190418620622a2a7dc95a042bde0feda780763fb1a810fd872804700a9646072a7ad2c1da6eb4b043fb29a011a9972d2c1021ea50a8165a943a042c036994a010b000888ab9aa1ce819631652640e123e06bc8e943a07217ad2c10dc872804198e0a8540805ca1506813c29c8420100dc9640773fa5a81a7c652a049f7a57ed2c1fe94109042c8032a50c1ca8e95b061ea5068106a002c81847d4589473197ad2c1145d0595b91af1aa832a50e010ca65280437194a0114806300197c772173fb421090459032a50a015eeea9fb4b0432994e010dc653806997ad2c17001e712a3215eb5bf06684193e) (cond (Nat.blt j 12) 0x429c2e88a8fc4fbc2accfc2b03b4cb42b44ec3a82b82bc2c02d82c42c82cc2d02e42d40069b1eb08fc14c8420100ae0187606498eab6ebad2c1061c58acae489819f67736f53ab1fa621753852fd0a4394006706190ea17b0187262a067d5dc8ea819f716b1756b86b638490ae03b48943bc7143dc3fdca95eb4b043912fd2f432a54e010ec0e247277c12800b9433048d438c39c3a400dc864804b18f0b221b4b50019356b200ca8600432a1920100dc86404021950410e40ad65ca94a055ba94219052b806ab06284186759a060dcded6fc18655fd13e5af23d24037218810dc8658069f721a81079daeb98a041a8036a1981865a94b041a4372a1a0107c481ec06a3060fce06781cf5c9dee44d892982c63b31f01c28b23ad0e814aa06c328541a04b221c8eb42a048615028158067e060e89113066edce0d060a84c56881a2a1637280c83fa4a61ebc86eb4b04027a67c060e07865cb4b0402194c810dc8538046e819b80626fd7fb005321305cf9cb8e903ac7941e060bf0771310a507a07e07b015ec8a59dc19e8675060cc03b2d0c11418223665aa060c17a0da04cc5c87a87d85987e42a0029d4d014c2882acd063384ba997192c1caeb98a04ecc39c0270066f44955d84bc6cc182e063f018f76686245f65f45b23aa068b01a2a067f99e19d0187c0679c025d0d01c97eb4b056368 0x1013a1390196a062b818ac3c0068b0cacff4ffc1a88801a24067ad9dcfb59bc37260a01cb42109041ab74e54e14630659c18b766363f3ab060ed8f418e5187219f53261b2d4a8146600862160492310faba865490428836a18601001a253f82a95243f60631f92a82374e04bc43e065881a41926062c818a463e63a063819e134622b817a1c19fd3e6668060d98e002e500c1521b40b04c63cb52a06a32d4a81269f718e8107b0f200fc018ac634062e99c90f0d2b2174064819b01836068fc3b258e011f02ffb25524100dca7204aaea3254a810ed0760da85280436a0860107c821940b06a17252c1fec94090402f43e82794f43e6068d47a48dc463e2782274b04b242e1e70dc96380418a11ae62f6290a3062bc5a199c32a58e0100bc4f8cf94f9c8d18ec1a321e6062bc193f1b0064ec03ae114107d0bb6803ae9141379062a598cd6f16ef6818e7dcfeb9a047a597fad281dcfeb8a0773faea81dcfeb6a069ffada810dc953805dc18f803d94d01061f42b83fc3e9d4e017ae060b801cc840107c0f63208049a43cc29002e30679018a1064c4ed4d061f58dcdb402d950c117b2250688c2b41bc1a217203b662c1b71a1064b018f476c3fe250b10b801d4c9010753208048dc29d4ca010753108047c81aa8060a01862004310104a9462302717750aa0ab0086522042ac0214c801)) (cond (Nat.blt j 15) (cond (Nat.blt j 14) 0x11c1872066f018340c5f57068301eea3250e8101690bec1860066c16a01b3a06206042c00a7324052ee17250e811ab1a8728531a04042e6fa17217106b952a88e003b61941d8ec96a07597ad2c10a6a8c953a052b836a0ca011a1da8eb6b04182c1711a3a7d652a040062d01b2e4e657c06698230b23f26e0c1c80066b4bc92dc18ff001a7b0b900fb545041ab87b73f7062c419a32c1b2b4e357557937706795aedac52cdbbc31d5020112d0a76438041b252aa2ab063ef71fed6c10a87218041b5085f2ec26706bcc5bdddcd12d13b12c0c5a36a3a5ac1481f419419c0323287cdc00197c062a8c85502c12345712630675733ef066f5dcc1967dc7f96b04196857400fb945041b2136d264063f49a8cb419372fed2c100feb43046c83dd086c42c10f45818e2123166a86cb1b044c431cbefb6be5ac11ea4c000dca70069f725a81a7c943a04fa80544e00258c9410e0daec96a0418e15002188401541ac0069883a43e002d9514100fb64505ab50c59d418fb00fba95050c8b8c1af02ee2ec060f8ee06f818f4421cb0b0597710a81ecafb9b043b594e01183b2a1e010eda87804032a19c1edafb6b044c03f0047747912fca9fb4b07b7f29a8100b984f46a11d80423062fd99c18ed6a567f069c81aa255f0605bb27ed2c12e01a585c942a06a3250a81121442a818ae5c02148481 0x69db6d2c10b43370a731080419614004ee37f76a7ea37d73c3b800b94230419a77b94b91fb00874210435d086016ab3f5069f12e41b380095427041976068d1d90e9818f67a0ed7fb4b06a532cac10ed751805d76a528175dc94a07b6bee6c1570942cb0b04032509410b7538536921cb0b049b41cdfbc1a271a4315420a061972cac10763108048bd9a8006ae81a3506ca8026151c17b8009842304306c36a2ee673729dc8fb4b048b419744a6079001af006ddd4b41b26009754704025d08c15bd5bf5e3068bd0fd185cc5cccf84d94afccd81d88420154187a065c0e8070753723a4063892903c037250a011f30629cd88300c8652046b42a81b86e86f800619459d4ac37218a01067c18d89941cb0b040068a0196a06f47e2b707037a43a5b832f061d019e206d067916f0cf8186206bec1b6e206bc1d84dc1d1180590bcd64f01211a91e100dc870046f46aaa1b2d2c11be728641a049b54d85eb4b0419320d8532804c9504281001a210658c1a11dcac1bec19bd060ec1b673b3da7eb6b044c0036a1c01267113fc021950c10679045b60da85380400f517e0b83ea172d2c10a01311d1001afb42c067e96a933210619819b47d6b8cc01aef066e01801b600097431041b244f73ab4e7723061bc18632e02e1061f4187b17a439077dc8f96b051b91906985ec6a9a0fed98807657ad2c1) (cond (Nat.blt j 16) 0x428419c1b40061a55fc18bb1276377bf068ac183d0678c186b0076540047dc1ec8921932cac107b5ed067cc8a429d4c6017280a00af0002e484c1943b21b05bd57843f4187906ac5be42b039c2b81f47cdb84da86944c109c9a802a10a3060e019b60648818201306ba26906afbb6a50a4173d0da951804000a9425055c0ba1099d72a528184ca92a04371d4601723018d0b3403720dca84804720942028b00dc86605932a4a812e401ab5eac19f7063d418e51e50638c7e72bee62815d175da84a04036a108100864320610e486c100d864506ea4842411bf2eda64cb2b075fb29a810fed758041c04b5936a4a810ed6438040060b0d0ae48efddf9eb07b019ea7aa060a29db2d2c10d6421804bd7b3ee6281199f418e52036a10e0165da84a056e43fb59601d6ec84a040069f01a686fe76da84a041973a84cb2b0405256418213b63b4773066fdfc4215086010a27a03ee4f000dc87405e84dd803f6d0c14e84f03290e206db4186c06dbdb8952e2441dc197e009543704e0699c182f16e57f0086423041ccd9ca1ff1a80da85180436a19601658421a041a71068f5460c82816f2d76fb4b0419670fd751806a0f2cac175da83a040229d76d2c1068e029d44201065e406b610197c070185f29f614e811f201ad1fb8e85d81db81b3d5680a4060801a38067d94e10868106d1791f0 (cond (Nat.blt j 17) 0x1d84eb2b0418eca5d843a04294c8601001c32060dc18294a55a724dec1c22139065b4015084010a8521807617acac10b606ff56996e0980500da876044cc2e4188021d904106aa05068c84a429c2e438c2e81afc06ca81af6063902ef5dbad2c12220bd0a30be001c2b47e5a000dc87204dcc2c41bfa5a123b5b1069b5fd41a7b5b3149bc4c5712f6290098531045919f1b88036d094100eb42505185b001bac06fe818f933a47957b0ad2375ad069a5fc41a7706ff03d16bc2071b418e94605b93f633106f46f06e06b32106d06973707a001c2506fe418f8511e15e82b0c84af16b01a687f0069d8182e5ae062a819f269890c8058018bc16a06bd0ee0d290fc1a0fd41e76a7acac1ca9eb2b0419fe7360da9438041a6d0ec0d7310806a53acac16290ec00d753404673475d864a04be219328ac10019e9161062cd5cd68c1a3f7e7069b4182546f7ff6b16b373d3a32f61be1a623917700feca504b9072e52e6d8ea96a04006fbc1a62176a95cb4b057bd6ae1ea54a812a60b9068b363b29a8106ba436194e016a8001be40fb0f906fa018e732857d070ecb42e3e4081f82b57ec7b0006de55f01c3a42d3e306f9c18e6007643404c9890be0d76438041be70bf075781bc1c01800194c5c10086430061b594e8106522006426927d001bed0098431042901a81c00574b94310906610c4241 0x106d9c290588ad4590dc9eb40071cc187c418a9380e880071c8187b061b53a41ab95ff133063ad7ac1b4efc3f57b52c0187d0edb988050958a81c6576e06dc81b3e48a9912c3e2132c8681205ec3e05e43fc3e44b54610828106d88014c4081feb420907b6d082416610a6069bc0210c4010fd0da8318043fc0241c69061c818644e006ac17d84a818e25e20f406b997d0183806af82064c066204b6378001c68061c57d5299d941b350618d2fc876dc84a041aae128063817803c82b81ae43225f2060d81abc063b99a99a0698192206ce81cc676a137135ba9420904025080c176ca94a07b2a48241001c62060f41aa95ef123062ed6f57b4183106adc186f061ac8a48a818bd1ea001c61061a8183c4b806aa17b848818ba5ba0ec5bc0d1fd7b0183006ad8186e5fc064e01868063a01c350743794350a4069819902886805b018fc06cd04bc4c5d908a08a418bc1e901cf41b2f071801869060ed2dc1aa75ed121062e56e43ad6ec1ca9063ac02e5094147d5fa064d81866063981c330feda8804ba80372a0011af1680bca76cb3b04dd10c01f41a3b001c330096427041a710638d79d1e0295086010fa0618818344b05b250e98fb56d018640fedb9804192fedb210904dc9454a2e30feda580697721281670105e10a49a46a01c81d1991df82a190e01a86c92b040072cc3a43c1dfc1ae3))))) (cond (Nat.blt j 27) (cond (Nat.blt j 22) (cond (Nat.blt j 20) (cond (Nat.blt j 19) 0x61ea5528106ea019b03ebda9eb5b0419253e80da96480419a6001c687b306bd41af346206a9dafc5073bd0cc1aab2818f72dec45f90c5482c1531b20b04f925b2d4e8106688ef528c18f63b9001ba906e8402d480c1fe52109072fad4a8100feb550406e8063e818ea06be8026c67b4f13b3001c3c0728c1c771c192a061f818ac62e06ba93e81876061c81af818032d4901069ec19e721ffddfc1b7906dec1ba36f3060941823063ec02d080c15fa0dc870804e80182b0610602b512f1ab3819670e56a36a17c3986fde8eea54ca4116f7bc16d001c37071f98a4187906b94186d06bcc18ab061dc6b4187f00b754304187006ce18a818a6069b09073a1cd9a819f86f07990a10d04069a018f6188d1bc9bb89809959d29f658e8106dcd3a4ca002d484c13aa2b023523d001c7a0628c18754f1181ce567b069a59f46e478d0c5cd4de1ccd094b850b81879064d41b294fd737071ba9d72d2c12ba107acba4690c946d468800738d9e41a6767b1b71e142f731423061cc1abf071e018a1066c418f100b4210048f48988940081ce1677069959e46d46fd0b41931071d8187f061c53b57bccc41c4dd8f8c1fc2880071d5880187006af0186406ba818a014187e4ec429622063f01c67136063b97b81c0480f881af211f3b06c1cd9601bc1b761bad2c108193b3c2f19dd9d43b06cc192f 0x5ab54e019e35364ee0668c197d06ecc1a21067e419f7072a17b484290fca87804032a1c81401c235655775e51f74200ca6548051901a044ef067b93b918f236a5a8112152b3ff2e500feca704cfc00703f05f106fadbec1b3d56d1819e93ec3f3207240066901d660748c192e0bc6e6066c9990889a981bac067c97b019f0067e81976064c88c819ae6e4b53cb2b07b6d4ca41070cc1c2b5ae622064a81c315f66ec0610b4062207ba96329041b0fb17b57fdab41be76f706ce55a41b3f43dba521090419e43e73ee5bcd8ea64a0613294a810d8421804006e9019f2065f01d3e073edb67e067a019ea065b81924070ad2ccf5a0067890e10ddba83d85912e4fd03e90d03d41b3a3352ba01a06fed5ec0372e9010dc9548050d41b374315f70feca8804190bec9fb5b0658f2cac1066f07f50c4057d073801cf700b9421048068a3b2c84241070ac1bf306d8c1b29573070a43fb6da010dc9848053f95f50b76ebb1ac1066a13ed2cd5980372e981073b01967065850a81b2d3ed67106ddc19b587a964a057b019e0001cb843c4f84b0074e41965074dc197706eb41b75065cc1baf7bd0c18f76ad7b71c297b6d4c641201f9780006c841aff35bac192d061e56941bb100fecb504fe9243100cb5260772ff96c1001bf806fd819676a77b1074ac02d4c9410ca87180421d0860166a1ed52c1) (cond (Nat.blt j 21) 0x4192b06f9c1bab0e0070ec1b7d7f5072bc1bb9064bc1b2d52a2419235bb13f4634644b11ea52d4ac1a96b52b050ac18a17afba621090763ae528184ca62a041d000ba070d56093d80072a01bb206c9948c1ced073e58a81a8006e8c1c65063f54f1394cac0076d81ba20719018fc53b06ef81cb0072987068c81a30074cd4cc1bf4116a019ae063e819ee070e93913f41b3632adcafb9b05fad7ed3e01a35ba8e54b040074c01c21076d419f34670dca64805cc81ee9972cac107599fec0072a01db0067b01bb8074c41bec73c00764320431d90e0146bb6421090419b377b075895b93996a42bc19bb243d81beb5b50f517f068e45f90c450c1ba14610a27310a3a95cb2b051e86a9799ef91f91f45800076ac19e77377790c19b1072941ce000edca1055f17a90bc8b95911f05240feb52090403ad49410a04671fc060bc0068c9cc819ac57843306dd81be2feb6429056a5dcd7dc60689fed48424118186c531fea9529044c80068b90bc1c7a0768819be5b013243a4731777b416617fba95209050901e8183f1f6001da0066f10b9152dc8eb54a050fad50c424143e1f3a95eb2b050b18e54868164ca52a052001d25701d6c0097327041cfa074801c63071801c3e066bc193d064ec193762f5bbb932109041c374e5075c81d700c73218052cc1be10097424041d2b00c753404dec1ce2 0x10eda96807b7f2ea81fcb2109059372ca8122c23033a019adee430738c1c3706fe43cc1a7f66f069ec03ee9941076fd7e1d901c204e006ad1b803d407b7065941961067cc1c25074841aa5097dc1963065e56a0006ff81e1af80078a57b15d0019084c1070b81b7006f901b665f632306480dd00071cd6801d7a5ea002b41bf006fc81c2e0e8071127072881be4060f040897b27f04a7067c01c20001d660659403299081441d7500490186d076e01cb1065a41bf700dca84052d89b5adaa5b2cac106db4196b4a57a306d8c19ef56c0e07f30ee72987db94a0419644a54f2066063902e9886d42c17e5001a7a070981bea0ff071e81bbc060d01c38061a01db3072b0196400db98204ac41a77069d41823a6421090402ea594100ea965054e3e948424100a5213041bf206fb97d9a819fbae88424147b53087d964a05f8956644e80b0d8eb64a040074d4193406ff01be00f5071c01bb2060a81c2e060f81da9071e0014840410065427041ca0064e15dc036e610100a6540061f2992814432e9920187ba64a041b2d064a4036e1c81063a12f94dc8064c19d13e83fae1e01529dcbfeab0487ea064cbfa9442410708432d0c601b8ea94a0650e946c1001bb1064841bed06e8dfec1bff5e1469101fcbd8ea54a0652e94a81521001b22521ba0b0418fd84cb52a053c99913f800748018ff)) (cond (Nat.blt j 24) (cond (Nat.blt j 23) 0x41b700798c1cfe748652a04bd819a5a86cb5b041c2c1ea952cb1b040219094123a1340086213050b998ea0b2c6c14a542e00da86405cf6a0a8153b0fed738049bc9c00077c5a3dff03881e250c45a3069d81908420100d072a81de1070e81d35074cc1aa4069c01d2d62e5a812b06df908d489fc00077b97302fc1e227f91b962b2c45a7054210804187c069e81caa06be10d4842811d3e05818f53fc05097f61b6201deb0bc077fc1ca6076f58a01b64942b21b041b613fe0764208041b3200754260650ac42c15f706fe81b3c358e12d01b763eb62606a981a7c061e818aa662ba95219061b2a56814f13f606bc12e81ca23f8001d3b070f45901af7078b018b72e0001e60202079a0193806d995d418b416406bd81afe070f00075f07078fc1a7d06af588400c84081061d0ad402e548c1068b43073dc1d35081ab9631100068d81bbe073880076e16e93a84f81ce10bd064ec1c3706df40070c13c136f07b806c9818e4001c650709c1b6f069c57ec0070b93b8a95ef01b6a439210a057e6a4b2c6c1060e80076e1148f5f8069941c7506b8cb06acc1a3b060942a53d01dec10196d06dd419ff070c4ce188c1c2b4eb2a27bb12c7b92350ac4fc521cb0b042cd9f8564dc52a04d848dc0201ab006b801c20073ec1cf976c073cd2d41abc06ad93cc3c41c284e87b8129a9dcb5a072a7ed6c1 0x106ef019f606ae019c1c7e0741a8676575075f9ae09a94abb65486415bb21aa41c2306fec1befd8eb54a04bbd5b128a10b2c6c14f84a0a7d953a069f610a8186cb54a058e549c19f8071e819ba728651a048d41b001a06b04b0074901d2806f9019260a32108041a99c0786c954a0437218601478008621104369d0a014ee06a6354775b606c2e306dd7ec86a0404690da864805c474a3d862a043fb68e010019210648c1bad0054213040077c01ebb43b67506bd41aeb063a41d3707707806a8dac440dc874805ff8187053b210a041b7d001db807ae19c81ae8063981d5ab819c1ae0073c01b600758019f85f45ec06c8972d180a0a74308047070cc1ba706a9c014840010852108041d35064c41b79a74cb2b041868a85cb2b04fc559036a1520167a4664bd001de607ac59ac18bf06d069e57941e74074bd3328066dd4070fdd2a18a81300077901daf07abd9a41abf062f41b1a94026190c1436060d17841a81a76062d01e69741ab6072d81ce65aa0a42108057850d88428170193206dd3fad8864106deffad4864106db9ab01d28321d32cac1863cb2b04c9819ae2c36a18e01070d50ee58b2c6c1862cb1b054d818a766d0eda438055c293618a8162c001db707a898f01ab2062c1f46a678781a6a441aaa072e81b28072a01cac0042102041d904201316d01af6069f818fe63806d910) (cond (Nat.blt j 25) 0x4ec1b901c295c025508810768149029d50a0107ab002e5514106fd250ad02c10ea375536071fc1ce3edb4219041ce609ca81b64062981ae26ee070e1b81fd9cd00681ab9075cc206d8c18a506b85bb41c37538070b41c3d7f53e3061fd7c4fb4ab55b41de16fb3ee297fd4f8e01937206ae01d6e075c98fd9949951e8cc886ec065c13ca1976d2c106d4e407006e0b81bb7ee62816f800ed86405977252810ed65280405370b64e00b501206ac41be9075ad8e01c27070dc1c353bb061dd7a4a955941db96f35f7ed942190455354be32b3e4a84cb1b04ca1906814e23a73b252d3b0062b14ca106c1075c404b9a7d943a05394ede9f6196815612303a4001eb206963006fec1d3b09be43001b32060d1af01c36001e3606706fe41bf1075841eb006fcc01d9098137744192e6ba101bb0942b51b041d3100b95130419aa001d35064adadc1c2d070c41eac07998192d06306fbc1dba62a6e9a8cb54a04bf52c040098641041927481e6a7b30ae4ae070942c14981ca96e3942cb1b056e0007aa01d316b3070b61f2d5281532070a12807a7cb54a050d54881ba3115a83061f65b2d52817ae5ae6be001eed067941bf306e9c193d43b6bd001de1972c6c123f0678c06ac66200a7424059814b819ff0728419e1248f41d00078957f588c1be8074a01be607bb01be0074c01d6e06f881e390ac (cond (Nat.blt j 26) 0x47d47e49cdff0fadbf59bbb1bed6c1d8ec64a04007c881f6d337066bc19a73b306f8c1d37074d54cc1df50e00ee2b5073ec60ed207300079f81eb3075901e2606af9ae9ed01eed061f0187ea7db94a043c1885bc43729c60107db002a1c481401def068e41f342c19ab137074cc4e01b63077c41cf7296994bc2f03a85073ccebea1b2cac10e82b0438621a04c614828114000b920306486c82c136a0743108041a7c2682aaa8cb53a04006d881b3473a0649988c0074dcdc82079d81b630648c1de72696a87b123a386b17bc0074d9d994917b95ec1aa41ab080081e7206cfc7981de5001d3406cc01ca67dcd885ff064881de41331e584dc52a05ebc0074c81d2207ca8197436d1dd894817a95dc192c84c652a041ca3fb62109041aa2621cb0b041e3584dc62a0590ed8438040075e81cfc07c901dbc078d01aa4eb621090419255e3dcfb98a052c5e92e1394ac123b001e7707af4513607cf03b59bdbfda9f650842411330a513400b9547041d72060f83fb6520107bb81cf5073f41c7f07aa018714340659419676693602634f356a01dd86077b81d3e07491db87f81b6e06ca81b24062c01ba607cc9be1ba4ed41c6607bad9c81c68070b81c28757f253218a81075d559bf25086414fc65dcb4a0418355613cfcbb7f25a81626001e6e0e407ad01de107f66607d07ba01ea2070ada0ed 0x107ef41bf907d3e484dc92a059e90b8cb819ee3a0952cb0b058f8ad01a7943001fd8f9c39402190841070ec2a18860107ba4032a19416753b54be6a04e001fc9189691bbc1da2079901afc6f8071881c645e76a85706a012b00fdca4044a433bc6603e20e026f3e8070e41c3767400d8644059a59d0da11c59dcec89d19f59fc0067a50e148681075c00075f41e3f06bddbcc1b79074bd50ec82c1843b20b042e82fced93cd5a57800075e81e3c06bd1bc06c81fa86e907ed1af81e26077b0193a113ca9f659281062e569419a106dec2f41c31060a4182ba7dc64a05180196e06dd0007cd81937075dc1f7d23307e948d81ef87e70d2c96f1dd41b7306006bbc196d0789c1d69067841898d50a8dc64a041ae8001f3407ba019350779c1c3707e841fa36e407dec8c48d01ef648bc01d73075d460749c1c73064fc56e25632a56b306ddc264ec00062c990ec86c10b26802d50d412a0001d71064ec1e3306badca81b7d06ba5fd41e216b366b2a3273274001f2f07aa9f810c019300fd075c01e3206ba9ca41f7622c07df88bc1ef107df01de2070c81e673ef307079e01cee06ba01bee06fe1ac82a50c60100a94320418ac431650b0402a10d8162a0a8310805a541a6501ef0192a065801d6a07985add4e0e9418a8a8c964a06a31952813a9065c01bee064d88d81b6a079b81e20077e01830)))) (cond (Nat.blt j 32) (cond (Nat.blt j 29) (cond (Nat.blt j 28) 0x10709c19370729c1ca50728c18b3062ac909ef5af0dc5bc01c1af81d7d2e31f1060d41831060ad499bc47c0006ee81c7a2f5101be646d060c818ac0eda718043b6592010a87ec069f07b80071dd2bc187906f62c7ef2bf069ec1d436a1c6010a8431806a3659281001e35064bc1c7b07ca81c7d0628c1eba071fc18ab071e41bb57e906ecc1833066ecd071cc19b92ee0ea964805da494aa061d08841a9ba189cbb076ad7b307a6ab5673fd00a8432057912d9bc403fb25c166d060f81bf0dae964a041e6f0da4218041db0a4c952a040060b81f27066a81870079b1dc5fa81dae0763f784a952a041d8aa407bc060d90f5a953d419a8060eaa3715281079a5f8d9dc2b429e1372ca811b7074a80078a41c6d07bf01eae071cc187f071bc1bf306e9c1c770609c19776a833d6bc2daa953e90ea643805acc03aa590100da96405cec27b64f16a64ef001ba50608c37ff2a56a56b96b14a4dafeb9a04a996d4007aa1edc183953667073d6a53ec529964eb2b052bd7d4007db81fb526b07ef49b81f306fe07fa5bcc1fbb078841c6f071c41e3b077cc6f41fe306ffc1daf079c41b291e772506c00b9846055070f8cb81be8066c01be67a067f075f9bedef81bb04a5932cac10d1d4ced9642905490ba92e1ce08e01834001dab071ac1cfd0b67ad27d199a43067d4ee803254941430001c6927b 0x41d7c078d81daa33e0659836a10a015f566c060a41d796f206ccc007f941878078981ee806e808f828360096421041ffd07ad41cb50a0a53ac1fee06c8c365086010a94218043250860100d96440402a5910100c9644041b757276b8065841a27067fc1ca507085dc01bfd07c9418e7062c41e2d5340789d39dffc007db41fb31e30fb22c0a0c81c6e0f77f30a0d01c60071c81e70079881eaa073814071a01c66071901a66068f81dfe060a87d0f077c07d41dee070801eae060b81db4381cb0072b978039d3981c260c19ee067b12985fc2d9aac1ca26bc0bf06c88232b0e04764390e9495d80078e59102e82942e59880060b01dfc061b01dae073e8384388a141b3e32a0ab065e83904ec5f4db18072817aa132d4e810a74318058fe9f721281012842fc290c420106acc1c7ba4d963a0436a1d2010feda4805788006b8c1ca3078bc0190c4c10a02ff42106ab8193046a6b042d3300bd001f6007c941a390778c1ea10769c1c3b077c479c1bf31e800b9525041e602767e26e100b864704bf0207307685de42d519c1abf001f3d070e01a2e076f81dee068d87901bf0077801e7e1e57fe0c1da42fb070d1fe81e2a066f01b55996ee9cf2cac13e546537306bc42b8006fd81dec078a01be8062066e8007ea81e2f078f47e4183b07af01ee207fc4a9c1ff92aa2f273a07db1d064d41c6d) (cond (Nat.blt j 30) 0x7fad042415e84f00768819f4a8cb43a041ee906aec1d7f0da95380426a9632526538528638001c2306ac41828075b41aaf4f44e6415f9a89cd40067a019e6064e01da0001ff60644c1a2172f22e53d06acc286552da7cb42a055a8eb40076841de3074c419ed1c1aef07b8e9f658a81532b40b05ad019bb06c95ac40281eae074d19dc1e3c07bf81ff17ce067f1ca9fa5e8cb07cc76eba62c10619c186b06a9d3b01aad060bd4dc1eb70a0fc19f907afc86a01b85b362800dba32058d01dbe074b2506d02c1532b41b068cad06c1066d69f2d4e8100a732605aa5ab01afd001bf4060d81da606ee93998b93a93a41afe001ff207fc01fe8585067cdc85f81de803ae6081060f81862078c81a7e4e306a90182652e0a0d8a4be0a18019ec4f80065433041cf1075fc1d7b1700648cb5ff1731a24e66e85fe06bcc1aa56760609018330768c1b79323951cb0b04007fb81fec07e8828331d2ed3d41ff806a84283d073841cbf07f801ea110250842012210608859c8a1dd41f25075d81b38060f81834065b002d944c11c1cf75fb16f001feb072f01fbd079f8283c0a0c13c81ff5081976065e0ad01cb6073a01ce424a061c0c3418ee062f818f44f407c8c8d8007fa01fea0a0bd3c41a7d07895dbded402590c41072e8283a0098436052d41e2907bac47707a82b1076941b39076869f6d9281 (cond (Nat.blt j 31) 0x41bf5ba53219041eb2156e4ee81dbc061dc1bec3cd101dfa075b81bb806cc01a2896cb43a0457418715e4dc9f54b0400a1802901cc1a61a96b54b0428a45660a1a478d0d1bd1e98807aa1c9c32a58a0176006caeea544241feb5109041b3fa9eb54a04192253146086ca53a043618ca0100282e07c06b068e5d9c18267e0061fc57616e7001be6061e13ec1ea00da9428043001f3a5b13f2079f81a2c06f92a72d52810018e607f8c2829077066068d1d8818217bb0629087e1079c81e7406b814941ae6061a01ee407bc0700ecb53041de9074f41bff06f84e9c6c01b2106bfc1afd00b6541054e81b3622d07bf2506d42c1fe54109041970d96e54b0419f32db8d58c1b3763d6e66b4480063802823071060068b9cf1feded4187e00dc980041e6d06ae53f81abf061841ee96c1ebf07595aa04067ec1ef10c1df1074fc1bf355653506ce44d41c275610a8320804e63a6b1001b81abd060fd907af42067e41eef07695d068ac1d636a6078dc28202f27397f87b27b80708c18a7070ac1a2d68187707d88187b06ae41830075d4286f065fd0c44061b41bf929afc363941ac1aa978d490b5256e2001fff06d701a2a7387f7076a01da65ec4f40028263fe53c52b53d52d63d00197c07581a8c18b807ff41ada068a1cd9fd5ebc18787b5079a01ab44f906ae8183c5645740dc9628041af7 0x15a8079c57d8a7bd07cece0668dc8d7dc7946dd1079fc1b3b00307af9cf4192a479062d91a9cf9ef11e800b806c8c187a076fc1b2156606c9c18a90a1a829c1a757a306189ff028b9069bc1eb50608818e5062402868076b41c75067e5bc01c3d07b8d7a81c7b3eb077b418a8103b2a5a0107af1ced6064a018b4241b6446806df8c06f7ba5696ae6366f4477478fea954905ced9c81def079b41a6107cdc00a0942d428b6069b01b2406299f0a19c2901a727a0060fdfe4d07ac819f6070e81ee0071e0fa01dea062941daa6ed663070f82865063890bdffc1b20061dc1dbc06bf958c18b85f377a069a06068c0442e081f36077b01ec1a64291e000a1902d01aff061d81dbb06c8c18a50a19828c1a7177f060f828b5068fc1a6f077bc1df3077b5bc58cf6a7ad2c1067911d97cc19765a17b6001c6f0a1881eaf1ba062c41e21070d41bbd0678d1d41a33063ec1a61077ac3b61ca01079a0197a5ed141f3221be86f17b80067c41c3507aeeea50424106dd95841c720a0fd181c821ea58a8187a652a041b3adcb41090419002d040c146e6a26f46f1079c01a3a6e806cb01e6247007cb1eb81a360779019745e765dc43a0579c6d400a0ec2a41e01a66774060cdfb418b64d08dfcc1ea606bc94dc1af8061e828aa069801f2807be028bc0095423041df3077d41def077c419f3065dc19a5))) (cond (Nat.blt j 34) (cond (Nat.blt j 33) 0x10a3a4186e061bd2c9dbc19e70649d5cd462a066fd8b019355ba7ef0030a1f43ac2e81aa87b6061d428ec06a881aa4497811060e01b3a060b199d8c01a2c06cf01d3c060bc1ee8063e18bc1c7077f76e062f98c81ef66e200fba45055c41cad4b0498a019bd62a064cd6e1fb400a28c28a50e90a3a96b01b3806a8905be3ce90031d0d01060a4186f069fc183506ce4287a0b706a95ecc1872060b028ae4b707dbc1f67005421104186f14182c181a30066d819ea068c81ee4063d01c3477b07bc81957e4b0c89c8a08d51e1ce17bc36190a017e97284a76b14fe2223f906b06081da818340680028a10a0c43942d01aa20a1ddec0186f30182a0a3996a028abd5421090419f1061b3d5084241066c81a7a069f16e09060c01b340609c1a2c063c1ddc1ee0a542109041a2d070bc1eed5f41969c1c418019bf07ccc1b310608c1e350738402e540c1421b50b05fea086542c13fa3f2721a8cb42a05aa58d800a1e428be5a00a28c1a2607ae82b01a7a7a8070a018bc0631ff22b0650a8642805eac05ba07ad01e6207ca800a1d8286c0ba0a9069dde9418647fe0a2ed5f428a0069c41b2506ca418ab061f01de10c1fb00729c1a631f05ec077d41b69077e41df307ca41a79066d58e419eb076bc1c7f06e071f5bc8187d6f73ed4018f5077bc18aa0818bd5f847d77f066b57e81a69069b41923 0x400b7765002e81ab2002e41ab3002e189800b7624002c95a000b3665002d138400b306ac400b106ac800b0777002be197252c1002b95f000ad06ba40074260001cc1af5001cc1b3a001b43ac00a05fb002858c00073073e000a1073fc00a3074a80070075ac006f07680006d0778c006a077900065077ac006b078c0006a078ec006806280006526e00181cbc006d079cc006507ad8006407cac00620fd01b0b6001a01f2c001a589c0066c018f201c7f401957201a7af0120da9628040402e80597b0055fbc0511bc00602fd01200dc8760404139400a3b539407002550c010105a701c5a900e00b94130400dc073bc008c63d00207cd401c8072b80194072c40301db400e251b00347064c80306061b802c1f200120698c0441a64010072f403c1cbe00e072fc0381a6c00d069b40301ca800b072a40281caa009074d40201db8007077a4018286442f0050a1b8025d50c10030a1f000828a700193f0a2883c028f106cfc1aa906a9c2fc1aad7bb061e975e5075856060f418b5060c41b612028a0072b41a3166cba42109058d04063b9fd19b019387a3963a42b041af90d87218041ff67706345ff574063a81ef27b24b06284b162307af07a81f7a5fc0040a1f83b02ec1aa97b7061d828ed06a8c1aa54d7852060e41b3b060b59a18c41ca9074f4183006cdc207f881a75072c57f81caf) (cond (Nat.blt j 35) 0x1063806ec284183d6ec06e001e42842bc7800102c800c2a2d0030a50030e00030b40026000a2b01801fc1c81cc2eddc0d2420a7d01cee641bac06ea818766e806ff84e4196000806207e0710bf2428237c1c9dbc29b00ac0a10a7d52b05066e01bab07a06f861b72528176dc94a041a8be4fed9b42c81cbb64dc92a059c8007a201ac40e007ef55e4287b07d681ff366a781b42ec506e0a86c1e3f078f40214c8410a6bc2876158e019c1a19bd9b9b6700770eda838059c818bb072edfc82b59c406c1dc1a82e003b61d0107e5c2d03328064062fc3b5d4e014c1e38002068d41d1407fb419150687650a28429e9070dce06dfc19b907c841efd06dcc19b80a1a41cc1f7f2068800734c1fec0630660b006707b7b5062b028fc06c06dd81e8ca94cb1b041b7f070d41c31070bc1d290819b7066a19d01efd07bb44776001c41902b5107fa8185ecc28fa065062a81a8a073801e01b7c06df82a16a41b740a1f9ae84ac1fb4078d81bf2064c82872061a01c363029800e00b90ba12c003cc2fc3803844d000ed177003c42f42fc5f000bc0e00f00e42e50039c384bac00e00b34f1003b93c400ba5b6003ad98800b80ea6e9002edbdc00e8737002dddb400b8061e800ab066c800b5066cc00b4633002d019b5002c82e4ae400b10b85e7002d419b8002c02d9de400a256e002a1dd800b87e5 (cond (Nat.blt j 36) 0x4009b0e10025819280020b100264394018f0dc75380401428a10040a29000c28ef00307aa80081eab0110623140660643d00a2e828dfc01fe207cc81be406fc81bf0062e01f6c0a7530805fa9f9dfa029c01d8c981431b10b04010c40c1067dc2a70063e9b8c3c03cc1f3c0760040a50050f60060fd006701e801c2c00182b80182cc01829801970e2005583880102e801140e10035133360020f80134540a89c1c75071c41bbf067dc19e807cb420a29ded81bb106f841fe30b70b807cfc18630a606f07e06306c064a41b9bd1d98048f4c1c6e6b3071d019f607cf0c0e81c2c826f50c29a10ba07bd81cb2073a81cee061e5bd87941e01867011182c41c73067d41f3b071b5ac81bc50ea072c40450142c01c72067d0a0e607ce81c6e067941f2a0a1e81d41881d818657780780a1a7c953a0428c029d49010669c183d061d42b1adc2fdae0034e082b41c6f067c470ed0648c1f37079c41c696ae0a8841bb706306b07cd418a47bc067c02ac2f02f41af30770739c1d039d798288030d071b819f0183b0192207cd81c72079c01c6a067841f260a1d81c686ad0a8801bb60bf6ae7a7102d01fddf1ca01f340618419ef0720aa6be0bb07c0756ed5e50a00e6073982f3f25042410a30628b72bf26c1063880246281c6b067b430bf07195aa83bc1ca91e2073841ce50e00a5061c00372a5c1 0x10030880687310031370030a5063b000df12200325cfc0088067ec0081f01ced0040d1a86c94b0400d8061dc0101ac1ea10040660f00047c775206377500345e776002403840081e418ad0020bd00319ca000c4dc0084d40381b8d74a4c90741032c1cc1f7d076841a37121072fdbf0186c0e70bb3bc062a02a02e5091c954e084281))))))

theorem ok : empty (outer blk 37 700 38 0 start).last = true := by decide +kernel

end CC8
theorem OMA.solution : OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H4_R1_H2_R1_H2_R1.H4 := by
  dsimp only [OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H4_R1_H2_R1_H2_R1.H4]
  intro h hp h678 h789 hl hr c0 c1 c2 c3 c4 c5 c6 c7 c8 c9
  refine Classical.byContradiction fun hc => ?_
  refine CC8.refute (g := h) ?_ CC8.blk 37 700 38 CC8.ok
  apply CC8.premise_sat (g := h) hp
  · intro r hr
    have v564 : CC8.value h 564 = h 2 3 4 := CC8.value_turn h 2 3 4
    have v888 : CC8.value h 888 = h 3 7 8 := CC8.value_turn h 3 7 8
    have v1383 : CC8.value h 1383 = h 5 6 7 := CC8.value_turn h 5 6 7
    have v1385 : CC8.value h 1385 = h 5 6 9 := CC8.value_turn h 5 6 9
    have v1387 : CC8.value h 1387 = h 5 6 11 := CC8.value_turn h 5 6 11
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
    rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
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
        exists_eq_left, v2492, v564]
      cases h 9 11 12 <;> cases h 2 3 4 <;> decide
    · revert c4
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v2492]
      cases h 9 11 12 <;> decide
    · revert c5
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v1724, v1400]
      cases h 6 11 12 <;> cases h 5 7 8 <;> decide
    · revert c6
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v1724]
      cases h 6 11 12 <;> decide
    · revert c7
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v1385, v1387]
      cases h 5 6 9 <;> cases h 5 6 11 <;> decide
    · revert c8
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v1385]
      cases h 5 6 9 <;> decide
    · revert c9
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v888]
      cases h 3 7 8 <;> decide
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
