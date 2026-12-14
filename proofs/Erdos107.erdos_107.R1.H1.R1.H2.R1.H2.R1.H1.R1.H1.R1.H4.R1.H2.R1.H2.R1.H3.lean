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
  [[(1656,false)],[(1929,false)],[(1383,true)],[(2202,true)],[(3294,false),(2748,false)],[(3294,false)],[(1691,false)],[(2492,false),(564,false)],[(2492,true)],[(1724,false),(1400,false)],[(1724,true)],[(1385,false),(1387,false)],[(1385,false)],[(888,true)]]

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
  (cond (Nat.blt j 17) (cond (Nat.blt j 8) (cond (Nat.blt j 4) (cond (Nat.blt j 2) (cond (Nat.blt j 1) 0x10019803ee55410019003ae554100500fb8550400c03ae154100f7802e61441001ac0325d541001a402a5d541004b00361d4c1004a80321d4c1004a002a1d4c10049802a1d44100490000007c100987550404003ed954100e00eb65504030036d9541003d803659541003d0032594c1003c803259441003c02c802e595410022800ed0af00b96530400eb00a96530400e900a96510400ea00c76540400e800b76520400e60e300976520400e40e100976500400a100b964704007f00b964504007d00b96430400be00875450400b700965470400b500965450400b300965430400b400765460400b20076544040000003f0402a60c81001ec0361cd01001e40361cc81001dc0321cc81001d40321cc01001cc02a1cd01001c402a1cc81001bc02a1cc0100288032d8d8101c00b96330401c03218d0100a00d763004020029d8c01006063008763004014029d4c0100314008601d07100875350406c021d4c01001ac01d94d81017008743504054021d0c0100400b9625040000006f0402e588c100188021d49c101b009652504064025948c101a007652404018021cc981004008732404000000df04021cc8810160084321040500190c9410120064323040400190c841006009651304030010c85c100000033c10096503040000002f0401d941010000002bc1000009f040000008f0400001fc1 0x429d94e01009e032e50e01004a032dd0e01009c432d90e01009b01d950e01009c032e5ca01009a035d94a010099831d94a010099029d94a010099432d90a01009801d950a01008b0361cca01008a8321cca01008a02a1cca01008e01d94ca01008d81d95060100888361cc601008802a1cc601008c01d94c601008b81d948601007e821cc8601006ec1d8c8601006e81d4c86010089829d94201008901d950201007c03e1cc201007b8361cc201007b0321cc201007a82a1cc201007e81d94c201007e01d9482010079021cc8201007d01d9442010078021cc4201006841d8c420101400edcb70404803b72d4101000edcb30403803b7294100c00edc970402803b72541007a00372e50100798032ea5c100790032ea40100000017c100edc8504006900dcb8404006700dcb8004006500cba8504012500da98404012300ca98404012100ba9820400ff00ba98004006300cba7004006100cb9700400a700c98710400a500b98750401a600ecb620401a400dcb640401a200cba6504013c00eb96504013a00db96304013800db96104013600ba96704013400ba9600401403ae194100317400cb865040544b802e6184101300a986104007b00eb76504007916c00cb7650400a200d97650400a000c976504007e00a9765040200321d94100600c8763040100321d84100000003c1680261d941) (cond (Nat.blt j 3) 0x403ade5432190403abc5432190403a9b5432190403a7a5432190401e6fedcb090401e4edcba0904026327cb9876090401e0edcb5090401beedc9509040378276b9875090402a5feb65090402a3edb650904036ded9650904036bec9650904036932bfb96509040367329eb96509040365da96509040363ba9650904022ab9865090401a8edcb40904026eeb9540904033b2fdb9654090402fbeb963090403372f9b965309040266b95430904017cedcb20904017aedc5209040260eb9520904022fb98520904032b2edb9652090402ebb96420904032fe54320904032db54320904016cedcb1090403212e3b9651090402e1b96410904022eb95410904022cb9531090402bbb962109040228b9521090402f596521090402fbb4321090402f964321090402f754321090402f60dcb9880402600fea98804023e0fda98804023c0dca98804023a0cba9880402ec0dcb9780402e70fecb680402e50fdcb680402e60dcb9480402be0c765480402e20cb983804022c0ca98380402be0cb97380402a40fe87380402a20fd87380402a00ed873804027e0fc873804027c0ec873804027a0dc873804027813a0cb87380402760fa87380402740da87380402720ca873804022e0dc863804022c0da863804022a0ca863804022c0ca853804022c0dc75380402780d765380402760c76538040274 0x51efae595241012deea59524100dfae619524100bf3fb72ca4100bebb72e8a4100de4ecae61d8a4100bdbb72d4a4100bd3b7254a41012b8eb2e61d4a4100bc3b7194a4100ee7fad94a4100edfb6d94a4101287b6594a41011ffb2594a41011f50ffee594a41011ed0f7ae594a41011e76a594a41011deea594a4100cfae6194a4100af3b72d0a4100aebb7250a4100dcae61d0a41010bfae590a41011ad0b6e5950a4100acbb724ca4100ac3b718ca410119509ee594ca41011affad0ca41011a6ea10ca410119ee610ca4101196e9d0ca410118f25d0ca4101186e5d0ca41010ffad90ca41010f6e990ca41010ecfd6e590ca41010e7f950ca41010dfb550ca41010d7ed50ca41010cfad50ca41010c72d50ca41010bfa950ca41010b6e950ca41010accd2e550ca41009abfb72c641009a3b72e86410099bb72d464100993b72946410098bb725464100ff0beae61d4641008fbb719464100c9ffad9464100fc7b659464100fbfb259464100fb4ebfee59464100faceb7ae59464100fa6ea59464100ac2e6194641008bbb72d0641008b3b725064100aaae619064100efce86e59506410089bb72c864100afae61c864100defee58864100de7ae588641009fae618864100eccdd6e594864100dcee590864100b82e550864100dbee58c864100ecee50c864100ec6d90c864100ebfd50c8641)) (cond (Nat.blt j 6) (cond (Nat.blt j 5) 0x405ab962b51b0405ef432b51b0405e55a7965b41b0405a5962b41b0404f2952b41b0405bf5a1965b21b0404ee954b21b04057d963b21b0404ea953b21b040579962b21b0405bd432951b0405b6437651a0405b4427651a0405b2327651a0405b5432651b0405ab965cb0b0405a956b965ba0b0405a7569965b40b0404b6951b40b0405a3565965b20b040563963b20b0404b0953b20b0404ae951b20b04057b53d965b10b0404aa952b10b04057a327650a040578417650a040576317650a040574217650a040577432650b040575432510b0403b4fedcba90403b2edca7690403b0fedcb590403aeedcba590403acedca9590403aaedca75904047f3a8edc975904047deda97590405603a4edc875904053e2b3edb875904053cfba875904053aeba8759040538436ed98759040536434fb98759040534432eb98759040376edca65904052bfed9659040529fec9659040527370edc96590405254e7feb96590405234e5edb9659040521fea96590404ffeda96590404fdeca96590404fbdca96590404f9fba96590404f7eba965904033efedcb4904033cedcba4904033aedc76490403b9ed876490403b73f0b987649040334edcb549040332edc95490404ec3eab98754904032eedc65490403f7feb65490403f5edb65490404bfed965490404bdec965490404bb47dfb965490404b9 0x58f65f72d68101c821f72d68101bfa1f72968101bdea5b2d6c101bea1f2e968101be17da61ee96c101acee5bd52c1014e372fad2c1014db727ad2c1014d371bad2c1014cb72f952c1014c3727952c1014bb71f952c1010f6e1f952c101a8ee5b952c1014a373ad92810169e1db2d2c101b821d72d2c101ae65972d2c101af21d7252c101afa9f2e528101af21f2e528101ade5f2d928101ad61f2d928101ab59be596e92c101aad9b6596e52c1016b261ed92c1016aa61ed52c1015ba61ad52c1015b4ff61dad52c100fee1ee95281019865ae952810159d6821da552c1019b29361ce81019e58ee596d0ec1019de597acac1019f550facac1012f372f94ac1018cee5b94ac1014e61db2cac1019ca1d72cac1019ae5972cac1019c610f2cac1019bdd0f2cac1019b590f2cac1019a69f2d8a810199e1f2d8a8101996132d8a810198dd32d8a81019860f2d8a81019850f194a8101484ec61dae8ac1018d57de596e8ac1018ed50ee8ac1018c57ce596e4ac1013e4ea61dad4ac1017be592d4ac1014f2552d4ac1017ae58ed4ac1018bd90ed4ac1014a261ed0ac10188d796596d0ac100dee1ee94a810189d0e994a81014821d258ac1013fa1d254ac10138a19254ac1017e97fd0dd94a81017ea1d72c6c1017ce5972c6c1017c56ce596e86c1016c6592e86c1016be58ae86c1016b6592d46c1) (cond (Nat.blt j 7) 0x1daec98a040678dceb98a0407a2676dcea98a040674dceba7a040672dceb97a0405a1b8ea97a0406ef87fdc6a0406ed87fdb6a0406eb87fe96a04073dd97ec6b040666dcaeb6b040664dc8eb6b040662dc7eb6b040735d97eb6b0406bfd87eb6b0406bdc87eb6b0406bba87eb6b04072dd97ea6b04072bb97ea6b0406b5d87ea6b0407efd9ecb6a0407edd8ecb6a0407ebd7ecb6a0407e96ad87ecb6a0406ab87eda6a0406a987ed96a0406a787ea96a0406a5a87db6b0406a36bc987db6b0406a1a87d96b0407bba8dcb6a0407b9a7dcb6a0407b767b87dcb6a04067987dca6a04067787dc96a04067587da96a0407af6e7a97cb6b0407ad671a87cb6b0407ab66f6a8987cb6b04066d87cba6a04066b87ca96a0406b3db6fe5b04077dd96fe5b04077b73db96fe5b0405e2edcfb5b0406b7c97fb5b04077a678987fb5b040773e96fb5b040771c96fb5b0406a3eb6fa5b04077287feb5a0405b4dcbed5b040769d96ec5b0405b0dcbeb5b0405aedcaeb5b0405acdc9eb5b0405aadc8eb5b0405a8dc7eb5b040762d87eb5b040760c87eb5b04073e63c987eb5b0405a0dc6eb5b040735d96eb5b040733c96eb5b040731a96eb5b040578dcbea5b040576dc9ea5b040574dc7ea5b04072ed87ea5b040727d96ea5b0407256e7b96ea5b040723a96dc5b040726a87db5b040724622987db5b040 0x10752610667ee1a5a7feb6a041e41e80061e002194cc16720dfac6d03b05903f71ce01060f8013e7356620653a446e2ec0c97438050b59e5add3ed6850cdcd9ce1d80eed2dea1ed52c1a97b54b05a0ca973804e904f83f720e01a96b54b0432590e0136d32f6e9973b52b07ad48424107621080420c84201ba96219060f258a81006936a7ad6c1129004b83fb262016ef37f5f16e73793af00fdb94043f6e5e016c03f6e1010fd983805c914ed4d4f84dfd7f4036ea14100fdba40578cd6e706f3ad36f0ca96480432a5d2011290ca9638051d91c003721c816ad5fb0c8743804182d076430805bb5b0076300047fbb6d8c24116756deb543090723f6da816390c8653804fb000fb37d2d2a54b43f7262010fdca88043f729e010f67fb6a466e6665f84801d4c40156540652a3f6da817a33f83baedb531904a8d8c402d50d410a87438047c403740fdb9880548cb53f6255354213e12ff6a127f62d0a832080401d0c08153f983b52b07b6d4824177ac9fdb5a069ff6da81a7c954a043e9d0e01013e99d001d4c0015355e737f3650fc964806a3f25a814370a86538042a190e013b34a71e36350764108055abad5042410fc95480448806acedcfebb0406aaedcfbab0406a8edcfb9b0406a6dcaeb9b0406a4edcf98b0406ecedfcb8a0400b3edfc98a04067edcaeb8b04067cdceba8a0400ad))) (cond (Nat.blt j 12) (cond (Nat.blt j 10) (cond (Nat.blt j 9) 0x49006ec8ed29dbdd4e5394da5bcdcd55d57e43890e4b84afcb0a50ba3b34250a313a948424131d2e94a813404e2064982942996982a001b7343fae62012d380d902f4ff0032a5d810ca743805eadae018264a06f052e064895b90c91881f43fae9e010feba880432590a0107b0763a90b03fb079081f81fc28028404ba72a5ee060881f1085942c1a74b52b0421d08601017a819321b00a97365f80ad006ac2c90a5e916f529d08419d376b0f31c66254b90c75208046b81868062a5cd1a881b03931f6a5a815f7402b832994e013bb6994a41006982b5090ff0e0ee00ca96605d94185df818818d8fd1ede81ea1bfcccc32194a010d865280432994a0115af949032a552010c182c072d8feb6a059d0017f0a63e50637766a33fd4f906406507e0663e91a30675e153b0680693b537773106a06b06c06d06e06f011b3b69952411a1679675c8da96a0723f69a81dafeb9a040550dd1d56ac2843f728e010fdca48045d5c8dbb5b959dc2c57942d2a3f71a81a8feb6a0418203028c29c9cc1e003ad51416b05be53a4ae434327541a041d5086011a8f194a810a321080485d50281142a1c86012ee014fcbbc1d484201eb421090402f85e453c468317520a050dd48681a4c653a04290c420100594187c3bb73e00eba950403fae9015fd06a111cd0cd9dcbc59fd39430ab06b06c1616ef071 0x53b418284af748b44dc5dc263376b5f54fd0bd23377b00182732c0f712d23200196522d1344ab0f70076430052b1bc8689ca03d051742300c3e440fc0fa09bb03d53e98c1da004bd46b3233317676310019783785384fe6ea003e0f85ba56bc0228065852a05f9cb818730f072412f4a66ee1300b1226064aded1ca9ca04d801d4c081daeb98a059d03fb68e014c2d800c840816c2a0c420119ede0f1946810052100059ec196f0ee3ef3e33bd5e95e1feb5109045189889b872040ab5f62b813d768865c94b0406fa724065f4f90ef96a97996fa1f255281335874cb2b068f2d0a8157d0b0074210807fad086417355eb865cb4b068f594a810a8652807597ad2c1a8fed6a0401f3064b0192b761007632205da001d4c4810f846f3e70053211057a168978803258c8117b0fdc638042c15f9cf194a81007b03cd1a9ac818975a64b8728490b1ab161823e45ec0b62b0007ad3d419390b85b94b776f6333790f246907c528f258a810b2073434cadb98a050ac3a1bb61ea552810079c3b9195ab5d48d4276a744032a58c14f077663c4b27223746247f1182a590a010a964380565321c18e30e30a636e0c74218071f6d92812a21e8536012b5ca418b74f92a507642180795084241006f9a9142443fe67e213a1db98d0db17f1d803950f01937530421f259281443ac6ec394ffcfe5d2a54a81) (cond (Nat.blt j 11) 0x17ff5231aa769065d4197300b6545056f0de94f8f5341647620668c19a1615c019af7302a67fc1ea6fc4241aa0053201056cc9fcdac2a819a47a10754208046f46c5bf3fad0824112a83c642a04ce0073372f7b93a96e77ed321540b0400658d15372bd009654104e8803fad54145ed57b4fc5cf2d4a81336076420805a95cf250a81942b50b040528220536feb642907adbd52c17ba0b3f5421090402701774b63fe1347b27ea4f04ee736443804e954819ed724063c02d16b9fb05f819794c9b85e06e09d031321fc1ec2b66a42038a5d2d4ac10e301bf13b00325cc0100cb73005cf254a8173c962a04b88ab02c7fad48641973a52b05cee94a81a96b52b0432ea5e014a5009905ad389ca8c5b6146243104c90f19817d97d0ca8ec03f710e0101af18d01883ddfd8de90a18a80261256cc192f1684bf066f0032590810fdc648055f403258d810c24a812612e4be724066b0fb04ad7586984e405390f262f3eb24023c064b1c9858d2e8325902014bb064e9cdc3f46c479d4effad902413e8336139008e419711604b73848cd5354f10ee0c76438058a8a07321080449424c842015721ddc96e02064d44d43e0cd07896c018e1008d5f944f11fc3f403260c0183c652a0459bfad482412742a0586c83e1d0e010018294b05204fe4f26c2b46f06e83c9cb01908d13c05e02ec4e1cc08b80 0x490b5060c40329d0815003729d4100da974076bae5e812275a50630a96218041b10c807ad4ab7ab4a71fc56722b2fb00dca800590a9743805d2ef065e421d0c6010e8743805d3194a8174c952a041a6500764200402d484c14d7b4787ed484241521b10b05aedbf4cd4d85dd65d32cac13a22ea48d925932cac140cc5ebcdfcae44b990f2c6c118369d0e01daec97a043fb6a2016f5ed7fb5b04be0718801ded1e5de51d4d2bf130a7dc64a046ec3fb69e0100eda7405bc0bd03b5d0e01521cb0b05d3714a8101dd11c9dc91b862b82e07a215486e82c11af6ed32337374ca52a06e948424101dc11b819018606207f42bc77e4fc12d76e46a0d8743804acdfdc613233500ba97504495df84993f80dc7fe5b04f0dc743805d32d4a8100ae418be061cc1964627067edb642906d9394ac11a10d964380403fb2d4100fedb504a8019651a8396e8182e1a0fe5210904aef71bf96c100fd9840437190e017a464cb52a04a8f72ff96c1003f5ce590a8152a0dc9738040065f1f99fc8ec9e986a4880ea1892d5084241064d03a88cd0d432190e0100a9ddac186152976d1ae17a0bc0642c18270608d79dffdee457e362908182161cd4197135416900a994986b5db019f23f65a65a057a2327661680fdc748056cc19a42a90a91ed1ad2a31b33e374c953a059b11c002a3064ec70608d78ded41831)) (cond (Nat.blt j 14) (cond (Nat.blt j 13) 0x110ae0af03fb662013773e36617b5062ec7943ac36590a0123b01fff2d48424123c07d067801a3c60790361d0a010a874280419f0db5210904fc5486d02c13607b23cb0e8742805fec3bc18e7060a4d84fe4ccc3729ce0173a652a05cea54a8173a962a069972d2c12377f2062b8ca8019084c10bda6db54a05ce990a81029f2d52810b9062a5ead0b47ccce4a9ce8c1d69f254a8118369c860100cc838818be67e061c019e92ea0ca742804369d0a017369fad6c17f906f3e92a17633335354271ad0628c5dc2ce5b2d528101fa539df9d38c8e019b908895d37f07f01fa1399f993881e8cb0998cd819ba237066e0187010695557c7f626033407c782983aadd394ac12b3dcfeb7a056d807e54e37e34bf23457f263333681dcca46a08081ec1f035735bb06901f91389f892f81d8ca08cc19b4061b0eb8ab85ed7885f1fd15d007e34e17e14bd075327688c8186b47b07007a65d84ea4025d08c1405e45e95c9fcaa52d4ac10ec0da9438050e5886810019e61a1064adef05cc2c818ac4aa7be069f194a64bc4b822d57823c32c4c1c0c8819ae5419613320da9638045a9d2a58a81064d55b81a6f0cba738048cc03729d0106e07007807173856800b650306486d42c1710c5942c1da9e52b0418bc73a921a0407b44b27b24ae22356e23232224198be01a8806b562611b1cc9886d42c1060 0x11818a5060cd2dd2e47d89fc9acfd8fc96a061f2d0a81075c95fb4b07ed08424100183206ae818be061d818786a66b827a266295a01cb2d08424127d4b3c95eb4b058001ae406384a9ccef723edac16b42e90074e1062fcce40741abf0ef2ae0730ee0aa781866061c1f060007421204d547421a05f0600d8721804035d510106ac818fa1ff56a261f2d5281114bcc00cba25051a91b0187a0fc3fc87ca52a040062c01ab7ecb210907f2c84241d7ecb5a04c8d000186451607e0d74218044e419356f50639ca841a603610e23e54210689c186556306ad018b112c2772ffdcfe98a05c98d3e6d7e964a0400629818a8068f541b64203f424372592017230d86438044848c763b25a81feb210907b27ed6c1c64eb2b0763fb1a8100ea818a006a9cff0ef82e89f8be079fb1bed6c10fed738053a35fb19281004a819266e6062e09c81a313320b3067d9a6d70e40b20052103041829060ccde4b76d7af7eb061950d51b4394a005421004015084811e40065415040255094100a5425061f1952811a387ca54a04fb0f80efa1f719281375060ed2f42b50ac6e80120063f1af018ae0689cca003721c0146587db54a0419ec063d83c818e20a75428041a6b7e346566722b37137d3bb2e1a95cb4b061f254a81408a8e3fb00a87430550093fb0a20679498419e70b3747a4736977f060d403eea541) (cond (Nat.blt j 15) 0x1065d81b3006d411064d933611221be066d86c0025cc8c1324063ece2ad27a07752f5b10619d9dd2bd1cc6b16dc02d90941642b50b043949f9eb46946889d04d592e94a81568d96e52b041aef675063063d50dc19eb066ac19a9a93b52b06992d4ac1a87d54b061f2992811656a96b7063be1f6a52810da931806a532cac1319420a04042c06b91f1b0066a0688bdc18ee00b542504037261010649819a85a60dc9638040372608132f0f0062e16d819a8768064f06e09aa95084241dcbf54b044b642109049dc3853ec3f588418395ff062c42e01833060bc182da8dc97a0418e41380619964280be13636c0e40bb001abb2469c19a3763064dc197f065a45dc6c83a94a418316616630fb421b50b042c018e2636625b2d0a81d96e54b04ba4acc2e83aa58a013ed00eca97044c83b29ce013e9f2d0a810be005fc1977060d725b952c126c16e001ab130fb402d950c16b24f06aa062e1b981a3d0a97218065f2d4a816e233e17a065c85fdb805d41ae8062901976736064a0192a1a36b80dc73180453ed16b4e196cb52a04183a6a4739621a042b449d886d02c10a9114d02d00065c5cc41925065b4cddab4494032a54c1da7eb6b042a02c42982c00061f95f022ed07a005c4196d72d063fcae41a783790fa069d81a3f0a207e061ec187d06806384c2c594193506afc1837241a34 (cond (Nat.blt j 16) 0x106bc1dd55e4e85cf7fb2d0241fec6549044e5aa50c5afc365c860100306bb01a230054211058a819fa0e25740129dbb43726120106ba48a81a267e6067f9906bad30b9541a200648178057a27647ec0d7521804cd1efc19e10d4bc372d5201067e03ace33c14006b9819fd5bd063d4186b24c106a4cf004a206b956f1891eb1ba01aa34a600dca95041ae607a064e5ecc18f3061a5dcd5b599c4bc19bd7a52869d9cc7068e4210c420133b66aa4d963a0612a58e810feda4804372a120127747a065f8067d1dab65f2d4e810a973180407e25150ec86c13a40743108054c6c82c1001b2c597a86067b85fcad43c801d508c106d9c04721f6067c9ec848dda819ec064a9199de1e8819683660d8653807fb2d4a4142e001b2706ad115e75fd2ac1755ed563011b9ad037260e01069b9adc1a6c06aa061419a9341a6217243d062b5de53bc0372a40146a061e9a8019fc06382a5b14ac106db819e12fe67d5af269169839621a04006c841c9cddc8c1a620648404f606498032a5c811020649dcedbe56dd4fc19e10668c4bd6e4b0c07747340678019ae12e07929c97cb54a040063f13b00372e981068f2ea765ec101ef42063e50d41a3a53f76f1a35ef001af87bc1e4066f1ce19f92d802d948c132a1737bd066e5b9449c36a5ce01097421804c8e5ee95281063f19f0043b063ac01950941 0x106ad9ff139819f000ed98405ff41bf4065cdfd41a6d3b1409f5f069e41839060a42a50d9edc1afc6697ed066e4182767b07195e0f00ad0743003725981067d260ec86c100b98450418620dc6538053e418bd23707562f3c59ea3725a81067d93c8cb50061d81a30060b8e8d612c3aa65c942a060ea50a81ec9fb4b0550feca88040509cc1a6f060bc1a6b069b41ab5066dc19b10669d38c3725d20126406ba5eb01be90698819e4060e8ee6e5cc4241973b42b041abf973b21b048b43f8360c420100dcba4041a63739521a0419a6070c9fe019744250784b84a6067a84c139aa572cac100cb42504372a0e012fe83a621a041866a6dcb2a0419ff0da653805ff05f4dc437298e01d8eca6a06e508424137563a942a072a7ad2c1012f0981c881c140ef0c19744b03ef06edc360c8601012e81b7211251c802ccf8418e87746f822d1b20b90e31682286ee32c0688803950941067fc9a55d65f2d0a810e23c1b3406bf52d11991b81b74065d899dcc0819d987065e09012dcf0ea17f6fd0b02c9067fc2b41cc306bf12cc197508594fedbc5d8c1977012d8e17e0e92019fe0ac0720a97428041b3106dc52c4197372d0d97428041af506be4e26421be8eec18ec46246a326067e832990a01262ea6f54b0773faea81dcbfeab05cf81970012bc70e20ba0ecb52804372d4a016f30a606c9c1b60))))) (cond (Nat.blt j 26) (cond (Nat.blt j 21) (cond (Nat.blt j 19) (cond (Nat.blt j 18) 0x58081d4ae14e818ae67c62e066d0192a069f81e01af8343b89a51bd9800061ac206184300188ed800708cb8c1abf061fc19b9072a419eb060ec18350716af060cc19ff06d8802ea5dc1061992901caa060e01b22061881868061b14069c13a87915892981afa061814a93b83fb6120100d98420418a2314c819d351fe9af81a7006ae06069e018767cae8facfbc1f85d14ab727ed2c126f00ca943045b1cea50a811fb1f0a7c942a040061841a5a9c182b067dc186553b47f06bec183b0728c1831060fd1f41ca10678c19b12bb06adc1877069ac18b933b23e465431520b054901aec26a16826846d1ed73a621a069cec86c1063f069e9972cac1da6eb2b041c40071a41a6506aa4c9818792c18a30dca748042c42a10c601066e4f9ea3659281a7c953a04984369cc60113e001bef2af06aac186b060ed0c11a01c770097527041b2db97210905f9dffc182506c91b6797fd067a41837071cc19b5060c418330668c1ae57757ab070901a7d067f45acf85080181046f0608cc069c41a6500954210418aa060f09060a12c81a244ba32c26a437621a040210c4813e1061b0186a63000c9840042a43fb21201da8eb6b041a25527ecafb9b054803b2a120100cd773fae681001bb66a0060a0a881a7e060f81a3027d060e17e0eb41804d8ed003ed914100eb645056d12a21f250a81137013e8c 0x13f3062a14d01abc06cd819fa065c1eb9ea9176e32574a953a054dc1b3b0dc7418041dc1a9eb9ed81e80372108132132546810a8410805ed41d81e0adc6d40070e81cba062b02d1bc818760698818b00614f8069f96993a8fb418a206cf818a456e164061e9bd839cc981b22063881afa0b52f83d33770738418ee063d07c9af019f4065a8187400b920306486c82c122e743921b0418a3214bc18c612b731920b065b2d4e8106bcdd2a58e8117906d2b0a7cb53a049f41c0006cc83edd9213658e81001cb077a4ee069d15f13801b2006bb00361d101007630205ea03610c6017794300f867f0fa0f9573370069dc00a66f606298187e4d3a81a7063e069e8be01af4062d018ae66e66037d42356c00dc9640448c2d46ad0a41a690699c1fc37250a01c65eb4b0478c28479c0070a0289b801864068c0187e6f206288187a3d3981a6c6382c2d4b995d12e04c81868067a81cbc06ab1b06c9862b20874308051f55a559c5b1aa419e1064dc1861543b20b05cd0290a881b22270eda952905dd49fdcea5468122c223001c2306a9c18ed067941aef00542010401950981061cc84bf069941a6f07b6b9060f41a29061dc4ac18611a70f30638c18e1064c5a8e1932cac136d5600d74208046d800074312041d90c60126b06ae818b687a964a0400746e4061d019bc0a72e606b8818a206ae81b65) (cond (Nat.blt j 20) 0x5af51c84940063b14a818ea00dca64056dc3b41ab706ad7197acac11212360bf001b3979d8418e907e42a2c8c803ad09416766ec068e14d01aba35bd801d4808100752120429d48201343b5cac18af069ec18e95bf0749c18b51ec06dfc18bf0638d48548c18ed6a5062ec2a492b12720a506bdc2a550e01063d1ad02f51a43e1c860146c0fb1f153d5a70a2e95fb4b04bb0369c8201da7e95b040101b2f0e7725062a41a750638dcdc18e7062fc1d14ac1ab167d1c1c01d215018af5b94fd67f420062d41a2f00b421305de918c18ee06c981af077c07f3b806da8bd96a81f8288aa9ce994681001b2c0e4722062981a7206381cd018e4062f01c54a01aae67a101b56d81cfe4418ac1e34fa67c3fd062c81a2c06890197a00b420305ddccc81b65063adee41b2306bb40255054107b3b406d98bc8195698a981e8006ca418b906e52506aac38424687a16e7775065dc00739818b80e06fe062881a6e062f01b54901aaa5b24f606efce8c18fe0dca64804c06dc418b1073e418a7062d53ccfe018ad06acc1cf7068e41a2733106cb418ed19b95b8e1972cac107a4e974a653a0432e9d20107a6e684a653a04512e06d5a753906bfc1aab4610a746412d6b3001ce037d063e81ce70ba6f8061f01a68062d818b20674fe06a916b01cf41c18a21b906db018ac062c13b93c0cb01b28063a01aba 0x143a46d7716f743d4be0b752906bd55c55bd5ac187d061e418a742e06ae45a8032c06be8187638b804a81bb613d37c06dd0608d90dc83e81a3643836c46a46c0b600187547310506ccc1b3f348a8afcdec1b77064dc1b2b061dd4fc300eb52404df8d90196a2f16b428ab48228181a2a1d1a0e981b3c3a5001873471061d54f40372a44100ca961041b2f06cec92bb37706dcc193306c9dc8f6a7acac16b018aa44224da7e54b041a250a7421805188e801b3637f00186d148881b37769073941a7f77d321526a7c964a05af819fe766075c50bc18221302b00b70032200ff37106da4a9cba41d30069e4b982e419fba6cb52a04006ba43f41ba7061b4dbc1b6b064ac1b65074dc1d35063d418f373b069dc18bf06aac036ea541063e02a55810d41af006b9818ea5ee06953006391c65f17a588f490b812920c069b8706db81b26005410104196b0b33ed00ba87005fa8dba7a0421d0420174a621a04be42d0006cf83d9cd018b806a9018f2063b828d4e81ae05e806376642f408dc767c0ab6f24dbf09068f8a06ea018e8063b14a94b018f66ae36806d801cb6063f9af839d1ccc4771261fc5685b20ac34be09ecf0ad2a6001b3d062765063b42890b8f236199ec3d5ccc18b706a8c18f1063d54e41abf6ab541f8d9c1b630648c1af50638d5bdab41a3d06cfc1b791ef0ae36e06bfc18fd)) (cond (Nat.blt j 23) (cond (Nat.blt j 22) 0x152f57a06eb81ae0074904063b898cbacba41bb2065c81b6606fb818b406fd818f80fd9638054984c818f3ca7eb6b0418fa069e81bee06cc89818b818644e2161060b9be869400739d8bcecc1bad0652627ab1c585c9c18e106bbc18fd52c238063a5ca418fb17406eac898e943725ca0122606ca93e5bea1f2d4a810feb978041a7200b940305c86502c14bd26c227232018a5f2f116e3ad06e94322006c942070d01a6746937d47b37147d6ff01e23b3ac06e905b4237e4f3070ac1b704731ee001b6f16c3ab06e8c18a5081b2924f56d3b70698daed1e4dec006c9018a4708e41b6e1fc073f0bb84e01be2061c818a83aa06e88036ea00100ba877069ced4ac1091911dd42ddedc85606c9cae90ec0608d47e03060d9df01ab27b006ac04d01bbe1673a606df9191b811d01d7b06da0dd81ce8db6e54b0518458d7acde049d2d00072e1606ac1eb84c81bbc2f8068f81a36068b97a88f94b80061f41b67548c8e8c1b7b06c8474616bd0d1ec85fb1a74ea091c4aec1a3d06aad5eced88ac01633a206de81b64372073910f85815e8ea48a801f74c8c1ddc7cce841b7b77906ab5eac1aab12f16206de43075d8dc50f5c8cdd0183d5ff06af698ed4ac14e513c4f956400dfc1b79448b9ddc4b69908424146c06e068e1fd95881a244f706ae81a3c00f22c06d847bc1cef2e112b06ed4187b 0x41bb1061ad1b4c8c19f55635a842d6e56b583d962a04bdc3fb60e013b562300467200dc980040081c61004062e400c1cb5002072d80076941d6b06fd81b684665e406ae81b7e401c775f85f65e252e571065f0193c7fa06ea15ac19ee76a0679044a5620ea9fb5b0773faa281002341c7e075b81b6d3205b9001da1441b64301c735be06fc91881ab65f256d064e01ba4065e1fd959dd9819e26ac06fe01ae0101a32a7c852a0429c8420101994e075f8906fbd0fc1ab306de5606d841c705bb5ef56a064d41ba1065d5fcd591d8c19bd06ec41a23060ed3d81bad23c062e56ac1b775f106cfc1dad00c87220402150941a3c872a068f71ca810feca38050f3b23ed6c1271a7c854a04dc0063d06ce48d01ce8141b79066dc2062cdcec3f94f0193d7eb001b38070ac1bf8062f95b16c81966062f1fa91c54ef73ee6281dcfeb8a05991bf019ae018e48c01925063ed6bc3e803bc06ee01bb6065e05a81bf4062e81b89aded1006490a06ff018fe214b44e418fa081b345ae5e2064a14f40073bcf16906fcc18b90648c93bb06ed41b49a9ecc1bfb063f4752c138063e4ed81bb7065dc1b693e4074a418f306ecc98018f13e0063ec1aa106b941bf52e15e91aa371ce816200a83218053a20f2d4a81061a13983fb20e01060c5bf46a002818fe3b606ec01a0995eb8591ca818e406bc81920) (cond (Nat.blt j 24) 0x1628064889801afe069e8196006cd8193e063b818b64f52305290c8320804192f83a952a0432ea0e01001b81c42941b7447b061a81bf4071b11073841c76064f97b01ba806706fa01d600648130655c18b206fe16a875274f122c73c065a81b7c063f08b41960fea52090403fa954152283ba52a041a2d243fae0e01b97e54b058d41ba7470001ac1fc1a01b6e28b07585106fc81a30077ad306106f881d3a063e8d7c18ac5a4071a81d70064b81960475061901df70dc8438041e235a206e841935feb6219052d4e7f87fa7fe3f6087210804210842015018a6839742a05fd8eb97a049d65cad46c1063bc32a5ca0106db95d000639d7c41b6d064e40781801841d5706ee01d30063c00329cc810ca7328041dbb076fc1cb56366325f256c06de1ab9406d893d41c664694a100edb630418375764a1481c3d061fd5dc33eb6390818e35ed06da4193501733658901c089dc301df81974064e01b66001b9a47c57247d060b52b01c2906f8402950d417a832706391b901a2e642a51b041b63feb5409060e590a8156a01200dc83204c83db62a060f298a816ed6fb47ea62b51b0432e98e01062ec7b18ae94681fea5109040060b01a34067f81b3800918180c072896fd9ec1b65072d00372a14106de81c71071bc1972065b1ca01c69ba8eb7b0418e30668c1963068c54a95886b47956e41823 (cond (Nat.blt j 25) 0x12c1ba91019716396f507a0c18e75bf06537f06c070b52c01e3f5be4e9076ac187f06ec5e856e81a71069ac1a6976576173106eac1f8dd3a9bed6c107e4326aa00290906e9c2065bd8ddbcc1a81c2b072841c6b06dbd3956e01baf0028c2dc806e992b41e3c5bb394e41b2c066e81abc070a823a807280192406db14adec800a20b61d4e019b9070a5db41a6b06a9c1ca106e941ca9065bd7f54888f52b0187b070941c7d341df4077941da7065ec196506eb41af7064b48f9fcdfc419710754dd2e94681534061c049da092d96e947152b166a06ef12940066dc1c2706a941ae90638c1c250ca643805906e82c1238729641a05a801c26001e41d81e01f01c81beb0729c1ce200db98304193c5bf064d98b9ba8196c06e8978024fb236001dc1d01e82b81ce0072e07f4193b62d6e9060070841b81c79067855e81ab7061cc1c01be9064cd8a4dcc1cbe073a03078d56cd306ba41ae3062f52e01bff4304747356734e60d974380565aa5c00ac07506e06f9c1cbe064c589d28019b95b00c1dea076ec1e37983b62b041b0f001cc1d82a81b01bed07594192506f958581d6c081ce4072f01cba066f419b7064dc1cb4064c55d98a47e41ab306ebdb94186f06a7018b706ff56bd58d7d08c51e400720750a9541ce5071e8196206b06fb01d6406491706f901b785f047f071c05073cdb901ce9 0x14bc5251220a9d8eba7a0429c2c429400b10eb0b7701bba4e1062c027f8464115066899a9c981d8ec01e705ef4fa77276a0af0b0003a82c02d81841e28077e4c0c285b06ee54066859a5c941f01c3d15ec41aa10753af4e0079bd7b93e418af071ed2bc24b97717610ae3a40af4636b1002d41801e27077e0b0828047224c19a0668724076e819782ee061f97002b82d03a0372106efca641bb748197f6677230733ad07a070ec2a01cb3076e419774be062b41e6f5ed06d06c8c1afd063dc1c3946a592b9dbdab5481ca64b51b057917071002b02c8398841706ed4197d6657210714ba3ab078070e42981cb14bc062ac193d26e0c1e6d5eb06b06c8c1afb063d41c374684ac77b6ab0a56992e946812e1541c3a002c0391506ecc1aa1192e81e695e838197b6636ff4f3062a5b078881df307b0d0f418a37f1522642ba1b0400ae0e20aa31306ec419796616fd06d4b626a064e41d01c354b80629c1c31072a59078801df10c1a777d5841841a4036e0c812bd0a6069003802b0299106ebca065dd8fdbec1ace952d81e655e44ef7757730a40a5002942fc2ac9401bae065d98f9be81a92cce901c41c32071a01c7a077b12d41e645e34ee07f062901a685f62018ec5e4181b20069f01936267543ba0b0418ab7fb634fa5410907fa950241729dcbfa5b05dc0cd81fd0d0281a8800a00ba0a6)))) (cond (Nat.blt j 30) (cond (Nat.blt j 28) (cond (Nat.blt j 27) 0x14a9060f418e54b26df2a3765071a418390679c1c3d07aecbec37258a016795610c1cea0e53aa06bb819a400b651305584193b157d8012d068b81830edfb98a041b2353f00b9413068f658a81832941b057c4073f128074941bf72f3068ed9c97d13dc01270f34fd07ab018ec62b4a00648018fa06bf81ae6060a0e897affad50641248004943c590ee075a41d6b7307324fb07aa81cb6063a98a4907a841b28063f818f806ca81ae418e829b2d528152b6696bd73927783a642a0424f20a7127367062c82f0ea9a81ba83a000ee12273972d4f807a9d8981b27073dd2948e98b5cc7b2588641003b1cac1af7060841ab15e4071cc1afd0608c1d50420172efeb4109056807d800fd4110e97284f3063881cae0e10838819e4065c99d9f893b0c27073266237832a071f019fe060819e9cb000fc0e8079990733075803f658a016270086322040258c9417244ef062f81cee6e0067986069f98c11ec4209b1cb98fb61f952c1081c6b067ec19f147b230623327067dc00e306aa01aa23724b64a1563009202a1eed7d81c69cb543090400f41038081dbfd3a818b943106085ffd8e763b25e8172826683a962a0419b156423a06694011c9000c1cef002073c00081be3003b42e42d8191e06ef138c1e72071f818b25f15c19a466c728076f82b41e0197c072e0806f91c9819b2181e7811fe91983 0x4021d09010097421040134168061d4187d064a41c6b5a60ff642b51b040132166201aa1064ac1a63072e41af71c1eeb66aed96219041e2b074b3b6548241737074d419fd067d539d3d403f72d410dde1aa01870061e01b4192407199794ded6841da50faeb642190400750742b42a9070068800070bddac18754b9001ead77607213f0730085322041ab5072941da200edb94059079c41c682d384fb5cd13819a0a328101c2c069c019ea6a7198a45ecb5219041b652f0064841aed4b5072bc1aa90698d5e95f97c7b2d08641762141c7442d77018ab8012277112613a06d06e075f96207325071959a14c018ff4b3181cad068f41a395bccafeb9a0660ed0ac1068fc1aa157a5ed27cd8fca6a041c7042976c83a652a04aa40121061881d7906b99f3b0061a81a645b7063a818304b7003f04d04801c3f662074c419e926c52a068dc18f90729d2b5e5af060bc00ff0671333c1cf207af8c529341cfa063e14e52b19f01860063a12d5e0622a6768071b04081a28066f818686b006b90e072997e01a2c068e97ed5d4a268566001984c83f8338b301cf1528063dd9ec1cf95384ab060fc18e74b474184a95d9c1c6b067a41c3f070d559025fa2559419a71ceb41a330e8073b40078803f4a07af0193e24406ca81af0060d8eb17d8c00191d9c3f01dff130309281cef526063d59e41cf7536) (cond (Nat.blt j 29) 0x5acc1d2106f8c18e7074a41f35133008632604218842015fe1c1bf106dac1fc02e544c1065f819a0066e019ba066c836a58a01073edaac1cf7da9e54b055bc197a3f26ff22506d42c125caa506811c0079c81e7507bd06982e45c82e97e0f2cc06ebc196b06756507cd04b0f981d25fe542190418786aa073e01bba075b16ac02e548c1073fc1f2b1293ff4fd7b17b50a1181d6f066c419b35bc073d5a94197956a065d4fb5ca9906810da7328043729ca01a7cb43a040079b82ccefc1cf2065901cfa07cd41c3a06da3b6a54641067b4f9c1d674e746e47546c001eeb079b05f45a5a88ef41cf006ec80214c9810852108041ba406581c068b01b36067c0fd93d027aa6f806da81866066a93f400658d1e019a94fc005e44fc2b0267e075d10f8ae01ca67a47a806cd01a60067b81962061f0183e066a01d345ed12f477005902a02ac5e04f84075cd0f4adc1ca57a37a756e068fc19ed6f1074fc193d061ec183d57e4b5073ddea4e94ef003b6a5413f236a0a60eda83805aecea8013e0a90a51750a807c817078ec1a7206ac01b6006899fa01ce807be81d3c07498193a075801b26679491414d16b41b203ad393b88f9ae9ea92c4ba154e00a483a972a07fb148641fec5109041a2f5e436c0da9718041a24973c52b041f84d60f6a4a81a92c51b050e4842810097211051d03c6a5314ac1 0x10fc07215ff949477286ee076f81dbc0a756c06a89bd0cc41aa8101db2075a83a03067e18f423217f806ba109c1d3c071f8006bac18e3074ec1c7d001bb806ed0bfc2e401e60fa1af7fd07cd41bc27fb522101dbb5696f1076e41a7f7250a46eb62c067cc1bf506edc1bb32fe3f5007946c5ba81eff075a9cb419f2068a81ca006898c9d4428106ea419ab072cc1c7d0078c1b1ba0906dd02f81d3606b90306ad0452e00eda84041aa973f073bc18e57f1001cb07ec06ad81d626a6001f2e1e01ac0bb6a406906506606fa41da75e636b0819b706edc38c18e10e2003c41f2d1bf07aac3cc1b70074c81ab806806406506fa01d3a4286a306ce0192207693fad4c24106b8c1ee707d9458db8c1da9067ad7d81d3f7547ef27beda954905d72a951a04007ca46ec1ea707aa83b818c1901801841be407689785857a066801f691616e03fb07c074e81d2e5c1bf406fc1f52638206280ffd2e5262f7419ea001f2407ca06e81ea907a983b83b43b018ad7c1801be3074d41f6113f38f6bf06ffc1b790ad4019ad066bc19e7067a419e196cb43a06a72d0e81076841d29074955f90857658201a75a96c54b052fc36a4ca01329641a06a52d46c1641b50b04ca5042810086250a9632804806684c9904281248001ef807bf06b83841e7d079e838974d406edc197306f56d07cf04d0fb81d2d2818a1)) (cond (Nat.blt j 32) (cond (Nat.blt j 31) 0x418c5804f48b163c1ee506184dd074fa070a41b7d345079a81cfb060dc372e9e0106b06cc81dac074da9ced0ac10532108059a01ba036c3f02f04b6004edf13c2281f407094b07b84183d3700c2a1a201faf1ad06d081929072941bff068fc19ff077cc022713b791281ee0060f0dbf29fad6c10a607eb46adca95068172a6ea127076981832063a329bad6c1ca5eb4b05ca994681125067e405181341ed2211351eb2d7dc1fa672506dc8150842010c1835368373073ec4063948944bc3ad89419f9eca6549041bf6060b0763f074a98f9ad12b0b980060d41f6e4551ea1fe207a1ca418a7073e403b2d4c122207ce41de0074d81d34658bb6bfb22812200728480759c18251d7c818750778c1dad067858860f254a8152b210a05cfc19f506fe58d41bf163606ece0f2d0a81637075b18e18e4b818eea3fb1a8100b07d9c182e38c061986679076d01d202ef6287f0071f15e81d62722062829f725a8110182b07cc81d2f0fda738076bfae281006fc8060a8907d8c71f3126299d4186206c99afc1bfc066e17e81b60631076c18901c782eb00feb84041cfb7eb5756fd061ec1821073f5aa8ee41af9075c41bff66d06ff436190a01074c8ce61aa55281ca9eb5b040146e8186f004079d800c1e7900207ab4007ce07a81cc1bdbbc1c01bf3066bc20ab281b7b06f9c1d3d007a43f46c81820 0x418ab87dc54a04007d23217a266061cd8f01a2b078e527ab06484c76b101db9441a73070d425b107085f8cf068bc4e0017823126507c06f1792dda818720c1db8401a72072818ec1a2a7aa07bf818ba064a81876078b158839d6b81aa853c073f94ce9972c6c1533005d88bc98c1e85dc907fa87a1da01e363d8e41a287a8063f81efc062e019285a2061896841f66061c01c60065d0595ca01c74116b9581dac388500b4315041a39066941e2d077a54cad06c12fe0e10600a6533069e01cbe001b6106c9def490658c4c8023f22b06917307d981cfc061b18d41c361625310658836994a01061b769bad2c1064b02ee9f250e810bc005b88ec89c5bc1c98c41a207a0061c0eb81e2e1c18f6062c0192057a060e818ba061a01fe073f078885a849842205a6763286d60f698a81069f698b2c6c1073c8022423862e07ef5cf01c3b06fcded658b2c6c106198016922223606d16a078a403b6d4c162b067e9de818f007bb95d018aa063e81fe007ef81dfe077a06e81cec06a904c81cf006991aa436990e0196db54a0418300b757e530da6eb5b055ed15290b2005907f48c45941a1407ba81866379063313fc6076901bea6a11189c19f65aa060f8e067b948037290e01077e72bad528107398016213e0651614418633760600c1da106f9d9f81ee724cd802a5d08107498183806ec16980) (cond (Nat.blt j 33) 0x418f8679069a105fc4fe076c01dfe077d81c3c070c9af818fc381828063b818e80ae0c3883b69ce014b607ef802a126d0b807fc46d0e07981ac81d26076b818f6677069997e93f01df4070c01f6133b63edac14670788401d4c881078e952c84281071f41c376b9953cb2b041f2407ca3b6bee2c1edafb9b041dba0da953806a1b2d6c1ca9fb5b07b7f2a281006a48f01989d89882b46a818eb66c068ec35ef4f1070941c2f6b1521078d5efc5074bc1cb177b73e0768ced418fd07ea81ffb77a064ec1ded526d7ec96a05f1a416c3e86a8062a81820076b8027426023a0ab66a07fe5de018e9063ccf4ef2d4e48e418fb87d964a041bfc0c1fa007799ea89543b10b041d2b008f48dc6909c42a069418e6064d818a2214d803b6a441061f59981e210798dc071b549028280c1ff77750ac1f507ca4192b5bb56d77808f0699c19b3078ec1a7d077dc3bd032d0f006f0b556206a9c1ced009bc2988ec20ab07ca0607989b064a96e95b0a065e1dd01ca007fd87d01c6c071981970171734443b802340a523726e23a2380781a2664078d41cef00542000418ec108c88994c818f4061e81ff277123183d652a041a650718d4f9ab01d04ddab9894efdabc18a16b00768c023726b0a2070901ca66a6770063908bc187a5400a123626a062fc54e5070941b732da981de96a8fb542190550b2c6c1 (cond (Nat.blt j 34) 0x100607eec01932e673500622c066f801d24029c0191074c8018c402b8014b07488010a3b2d508641003079940081e700185dd3da0645930620600e0224441d7106fdcc5d50281327540a05cc12d50f019c18f50638d19a60ed06c10789bfb2d0641064856f90fc6dc008badca400dc070dc0152060c801196610036c6a0011a063bc0181aaa005078ec0101e3e0040759c0153073a00141ce90080a0bdbc00287c42b8fd002caf5f8402caf1ea00301de800b078ec0281e64009079dc0201fe900707fa801c1b6000606ea40141be000406f9401018e847c004062ec00c1d7e00207aac02730e42792ad6a30a0c81a727b1681dba6263ec066d8193428511b80206e8819ae076c01ca41a306a98694691dd402782720e32ac0b62436bf641fe007fc83fb58e01241ca8076e0fa81932078b1a8428307af1ad7707731a26ec06a91bb86b8007fe86f82f8380214ff418bf0778c85c1e696bb074bdaf0efc1bb17fe001ff92a92750b31c1ca6581e2a2c1fbb7ae0d8320805db41ab5325410a0419a8069f86a81974002f4a989c86e41d8406e9cef19f01dfd4c1fba0d4db5fb29a810a0a9ea418fa065a86d05c01a7e577071f0007fd06dc1d09c09b8a906e0206e94ee81ca1441e636b5074a41db1078959e81b6b0608419a50669db91da5b991adea4fa0ff01dbd576062e45bcfdc02a326f0ba 0x400830610036400c19790032000c1e7b00310008c01f5077406c5310581801e671dd343a190a013900ca0061d54c00a10e50028018bf01d063900781f82e40074064b800736838800a9064f007c99c2f4078197e01de86fb5b040742e000682fb7aa01a13f012548f0007306c73a862a04006e0f401f074d00443e3fb2c4241001a43b2a0e01001bd6d007828800614e90018436a18a010019403b61dc10040ed216a0018bf01821))))))

theorem ok : empty (outer blk 35 700 36 0 start).last = true := by decide +kernel

end CC8
theorem OMA.solution : OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H4_R1_H2_R1_H2_R1.H3 := by
  dsimp only [OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H4_R1_H2_R1_H2_R1.H3]
  intro h hp h678 h789 hl hr c0 c1 c2 c3 c4 c5 c6 c7 c8 c9
  refine Classical.byContradiction fun hc => ?_
  refine CC8.refute (g := h) ?_ CC8.blk 35 700 36 CC8.ok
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
